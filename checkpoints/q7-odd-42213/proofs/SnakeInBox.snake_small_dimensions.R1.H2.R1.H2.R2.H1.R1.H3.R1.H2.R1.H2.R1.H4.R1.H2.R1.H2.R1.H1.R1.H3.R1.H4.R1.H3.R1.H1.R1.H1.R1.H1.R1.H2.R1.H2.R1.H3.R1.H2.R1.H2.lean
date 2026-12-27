import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2750553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (lf 10551960982613777399830) (lf 1630403) (lf 15235342503)) (node (node (lf 92919001325703) (lf 3473785) (lf 92919001325703) (lf 92919001325703)) (lf 1433767) (lf 14027432133) (lf 62129856700463)) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (lf 11745419407) (lf 1531274456545656852) (lf 1153060609606910172)) (node (node (lf 14429642899) (lf 1597547) (lf 14429642899) (lf 14429642899)) (lf 104465551376534) (lf 139103053717661) (lf 3375385))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (lf 88521223381137) (lf 125907840311429) (lf 15638241449)) (node (node (lf 24740957921293) (lf 92368640737296) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (lf 62125695639569) (lf 122609976533143) (lf 140753462083774)) (node (node (lf 101715094462601) (lf 125358687682646) (lf 101715094462601) (lf 101715094462601)) (lf 12819341499) (lf 123710025162959) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 15637995657) (lf 16712016041)) (node (node (lf 25840603766799) (lf 98966247473176) (lf 25840603766799) (lf 25840603766799)) (lf 1532067) (lf 62128917192781) (lf 2056371)) (node (node (lf 99516339658901) (lf 98967321215016) (lf 99516339658901) (lf 99516339658901)) (lf 1466515) (lf 16846151899) (lf 3227907)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 1585320401457348688) (lf 3260715))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 1794253) (lf 110016824881924623630434348)) (node (node (lf 10035389090457605750796) (lf 98966515908636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11611185293) (lf 16174948497) (lf 16980599003)) (node (node (lf 17044108140551) (lf 123157382692916) (lf 17044108140551) (lf 17044108140551)) (lf 846777897163571364) (lf 68725718556701) (lf 3293449)) (node (lf 10478164998020038557708) (lf 12819325087) (lf 59930162274341) (lf 3277119)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 105014166282395) (lf 55531042086981) (lf 127558517047462)) (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (lf 26940786647049) (lf 15906480325) (lf 16175194287)) (node (node (lf 14161207443) (lf 15771877406) (lf 14161207443) (lf 14161207443)) (lf 16040452239) (lf 120960574963908) (lf 1153060608667254972)) (node (node (lf 14429642887) (lf 16644595832) (lf 14429642887) (lf 14429642887)) (lf 12416524441) (lf 9298167940976811278492) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (lf 725166411895472272) (lf 1468216364241534982) (lf 2040041)) (node (node (lf 9887797121271134789636) (lf 116557896908816) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 385069) (lf 16040730831) (lf 141303419363537)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849705) (lf 122060220711062) (lf 17249050849)) (node (node (lf 6789122479188201341064) (lf 136353804124246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124085) (lf 15101321375) (lf 3227943))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (lf 55528088969221) (lf 1044949476048404616) (lf 1958123)) (node (node (lf 113809185431687) (lf 117657945423896) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 12396716465226540220432) (lf 137454121795762)) (node (node (lf 117110136316053) (lf 117659019165736) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 53332555817045) (lf 3318163)) (node (node (lf 120409073885339) (lf 16644923512) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971885) (lf 123710025113761) (lf 3178801))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 1794243) (lf 132507057823917)) (node (node (lf 7674566190327676371080) (lf 117658213859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 14698586323) (lf 16846119099)) (node (node (lf 47830836371463) (lf 131953475846196) (lf 47830836371463) (lf 47830836371463)) (lf 846777897163456660) (lf 123709890977949) (lf 3244301)) (node (lf 121506572181645) (lf 12819226783) (lf 13134568226422339960868) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (lf 8191210140627843104918) (lf 14295867589) (lf 66528037642341)) (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (lf 10920940892388331929636) (lf 15906480269) (lf 1958063)) (node (node (lf 15944596496403) (lf 11274616867) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688745) (lf 120960574849172) (lf 17248936159)) (node (node (lf 1261021641035644936) (lf 123159530176596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 53332690034719) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (lf 1335331) (lf 1761479) (lf 16175145189)) (node (node (lf 95118293082253) (lf 131951059927056) (lf 95118293082253) (lf 95118293082253)) (lf 876591) (lf 16040845519) (lf 9445818464107210014928)) (node (node (lf 83418980840616371454885892) (lf 1335403) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030833297) (lf 6241869851) (lf 141304224751857)) (node (node (lf 828750302635278472) (lf 15772418144) (lf 828750302635278472) (lf 828750302635278472)) (lf 4094074925) (lf 14967038159) (lf 3408169))) (node (node (node (lf 2617434119) (lf 3424613) (lf 2617434119) (lf 2617434119)) (lf 88253503491431971867082756) (lf 647245) (lf 68727060930661)) (node (node (lf 113810124955783) (lf 15771828248) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 132506252353743) (lf 25233924200)) (node (node (lf 117110136283269) (lf 15771959336) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 53332555767885) (lf 3449251)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 1135011022429913260) (lf 1153045214564941984) (lf 3506485))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 13745036271621) (lf 13745036271621)) (lf 8412526040113556504708) (lf 6241787981) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 15771861020) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 14698569875) (lf 208915598770236)) (node (node (lf 118207768879251) (lf 14228676692) (lf 118207768879251) (lf 118207768879251)) (lf 12819308695) (lf 123709890928845) (lf 3522833)) (node (lf 8117414155484147122316) (lf 21475344444) (lf 1062977070778040484) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 14295801989) (lf 1621361843598295080)) (node (node (lf 11342651529) (lf 3383707) (lf 11342651529) (lf 11342651529)) (lf 92919941079177) (lf 6376005711) (lf 62129454063665)) (node (node (lf 46731190509587) (lf 1597475) (lf 46731190509587) (lf 46731190509587)) (lf 3288702993) (lf 1540282755446259734) (lf 16040845503)) (node (node (lf 88520954929301) (lf 131955623329876) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 12913148743045081579550) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3162463) (lf 11074117765) (lf 11074117765)) (lf 1368227) (lf 13893165191) (lf 15638241449)) (node (node (lf 112711552966797) (lf 86871619387416) (lf 112711552966797) (lf 112711552966797)) (lf 1417379) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 99516339626131) (lf 16643981347) (lf 99516339626131) (lf 99516339626131)) (lf 1482931) (lf 14832853203) (lf 1157563659344281824)) (node (node (lf 50029859676187) (lf 15301697636) (lf 50029859676187) (lf 50029859676187)) (lf 8389107757) (lf 8265145767599913156766) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 95119098552453) (lf 876623) (lf 68727060930605)) (node (node (lf 26939175837705) (lf 86871887822876) (lf 26939175837705) (lf 26939175837705)) (lf 12685025453) (lf 132506252353741) (lf 16712007864)) (node (node (lf 7822230220957683957892) (lf 12080144436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447589) (lf 53332555702301) (lf 3383707)) (node (lf 10478020865789331144716) (lf 4228243487) (lf 1876195) (lf 3309885))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11745435815) (lf 7315497029) (lf 8855504637150434525356)) (node (node (lf 1812127763) (lf 10603487262) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 186923151433796) (lf 141304224768221)) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (lf 104465954128038) (lf 123709890863261) (lf 3277077)) (node (lf 52231030431771) (lf 1597507) (lf 15638225095) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (lf 10551960982613777399822) (lf 1728707) (lf 16040648871)) (node (node (lf 10268778631) (lf 3506553) (lf 10268778631) (lf 10268778631)) (lf 1368199) (lf 14832771277) (lf 1648378493627121710)) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 121510330785989) (lf 1153060609606910140)) (node (node (lf 10671546503) (lf 16107044931) (lf 10671546503) (lf 10671546503)) (lf 12416622761) (lf 139103053652125) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 125908377182341) (lf 16712081641)) (node (node (lf 42333143965709) (lf 98965710602256) (lf 42333143965709) (lf 42333143965709)) (lf 8560118005452542083208) (lf 6375989263) (lf 13577312604388730732592)) (node (node (lf 29138736029701) (lf 14362001443) (lf 29138736029701) (lf 29138736029701)) (lf 7583703057) (lf 122060220809414) (lf 137454927200446)) (node (node (lf 88520954912905) (lf 14362173526) (lf 88520954912905) (lf 88520954912905)) (lf 12685107355) (lf 15101321431) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357437477) (lf 15638077577) (lf 893035)) (node (node (lf 43432789811215) (lf 10201096216) (lf 43432789811215) (lf 43432789811215)) (lf 1053944579064430754) (lf 53331750395921) (lf 1859795)) (node (node (lf 117108525703317) (lf 11274838056) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 14698569883) (lf 3252619)) (node (node (lf 102815008792731) (lf 16107044971) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 193520556818512) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 1695939) (lf 110016824868412175078228012)) (node (node (lf 10035389090457605734408) (lf 10469531676) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 15906218149) (lf 132506252353681) (lf 16980598971)) (node (node (lf 47830836387863) (lf 125356405981236) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571348) (lf 105181121517887267174711324) (lf 3326217)) (node (lf 88521223397517) (lf 12819226783) (lf 1603340847951945796) (lf 3326271)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (lf 122606352326811) (lf 55531042021381) (lf 130857454583974)) (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (lf 57727649128485) (lf 13758931085) (lf 16175194319)) (node (node (lf 14161240211) (lf 131951999451166) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715618958) (lf 120960574963860) (lf 17249034479)) (node (node (lf 7895918115861830975622) (lf 16912449603) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622825) (lf 9298154428528259072156) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (lf 1008894837821505688) (lf 14430101703) (lf 16712016041)) (node (node (lf 86321394720901) (lf 117657408552976) (lf 86321394720901) (lf 86321394720901)) (lf 368675) (lf 14966972615) (lf 141303419363505)) (node (node (lf 46732801187861) (lf 15301640227) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849681) (lf 999917328870719638) (lf 17249018097)) (node (node (lf 720660063086346376) (lf 138552827412566) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094124061) (lf 14967070935) (lf 3260711))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (lf 29140078338053) (lf 127556637982856) (lf 1925347)) (node (node (lf 96217938927759) (lf 123155503644696) (lf 96217938927759) (lf 96217938927759)) (lf 3288702989) (lf 15101206735) (lf 991319)) (node (node (lf 99516339626117) (lf 123156577386536) (lf 99516339626117) (lf 99516339626117)) (lf 169328817643556) (lf 68725987057755) (lf 3326211)) (node (node (lf 837756402579759250) (lf 16912449643) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 141302345474209) (lf 3391797))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 13745036271623) (lf 13745036271623)) (lf 6641602578041397330052) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 7674638247921714299016) (lf 123155772080156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 14295916691) (lf 2072701)) (node (node (lf 10256777027746147745798) (lf 136351522422836) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12416606375) (lf 139103053766869) (lf 3326221)) (node (lf 6936696433977169445004) (lf 4228358193) (lf 130307766132933) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 8191210140627843072142) (lf 15369609413) (lf 62129454227497)) (node (node (lf 92919001391241) (lf 3473789) (lf 92919001391241) (lf 92919001391241)) (lf 10920940888539839889416) (lf 8707854109071898083468) (lf 16040714415)) (node (node (lf 29138736029715) (lf 11275624488) (lf 29138736029715) (lf 29138736029715)) (lf 3288719377) (lf 1761367) (lf 17248936127)) (node (node (lf 153933305790484) (lf 125358553464916) (lf 153933305790484) (lf 153933305790484)) (lf 136901614280857) (lf 53332690001999) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3244381) (lf 11074084997) (lf 11074084997)) (lf 303139) (lf 14430036103) (lf 132506789388457)) (node (node (lf 112710479126669) (lf 136349106503696) (lf 112710479126669) (lf 112710479126669)) (lf 876603) (lf 14966972559) (lf 9445818464107210014896)) (node (node (lf 86321931657363) (lf 1925283) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 6376087579) (lf 141304224751841)) (node (node (lf 828750302635262088) (lf 131956428636256) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094074909) (lf 122609976598687) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (lf 88255274378863047984037892) (lf 630851) (lf 62129722662989)) (node (node (lf 927837190414786694) (lf 131951596797976) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234829) (lf 15101206733) (lf 17181909224)) (node (node (lf 6641530511650192507012) (lf 131952670539816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 68725987057749) (lf 3514795)) (node (node (lf 51131384569883) (lf 138555109113976) (lf 51131384569883) (lf 51131384569883)) (lf 1135011022429847708) (lf 9445746397716005126304) (lf 3522869))) (node (node (node (lf 22541666164741) (lf 3539313) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 7315529805) (lf 139104127590573)) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (lf 4228243471) (lf 8043744303020015894674) (lf 208915598639164)) (node (node (lf 10671562903) (lf 14362001475) (lf 10671562903) (lf 10671562903)) (lf 12416508055) (lf 139103322218709) (lf 3391763)) (node (lf 8117414157133615890572) (lf 175926021685296) (lf 1044961022799544484) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (lf 88521357598865) (lf 15369543813) (lf 16175145189)) (node (node (lf 6198790635083801870468) (lf 83572547584016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716168319113) (lf 7449747535) (lf 13577312605488510992464)) (node (node (lf 46732801122323) (lf 1335363) (lf 46732801122323) (lf 46732801122323)) (lf 7583703085) (lf 122609976631495) (lf 140754267521246)) (node (node (lf 84122774184073) (lf 136353669906516) (lf 84122774184073) (lf 84122774184073)) (lf 4228358203) (lf 123710025195735) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (lf 1466531) (lf 14430036103) (lf 16712081641)) (node (node (lf 918828891648401540) (lf 10200834072) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 62128917192783) (lf 9445818463007429755056)) (node (node (lf 117108525670547) (lf 16644333688) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 16846135515) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 15772450916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389107741) (lf 1843297) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (lf 125905692598437) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 44533509398537) (lf 10469269532) (lf 44533509398537) (lf 44533509398537)) (lf 11879686285) (lf 132505178579089) (lf 140754200363192)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 68725987057693) (lf 3408135)) (node (lf 10478164980977407000588) (lf 1432179320012783646) (lf 1876069) (lf 3326269))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 84122371432583) (lf 84122371432583)) (lf 11342766215) (lf 5167947789) (lf 9298240007368015970476)) (node (node (lf 1234000593027235859) (lf 92369580261406) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11879702671) (lf 186923151433748) (lf 141304224768189)) (node (node (lf 14429659287) (lf 15301640259) (lf 14429659287) (lf 14429659287)) (lf 104465954128022) (lf 139103322218653) (lf 3227927)) (node (lf 52231030431767) (lf 565315) (lf 16040927431) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (lf 10551960982613777367054) (lf 1859779) (lf 130857454813382)) (node (node (lf 11342520455) (lf 3539321) (lf 11342520455) (lf 11342520455)) (lf 1384489) (lf 15906513101) (lf 1974511)) (node (node (lf 10403111059) (lf 125354929586206) (lf 10403111059) (lf 10403111059)) (lf 12819226767) (lf 117112149942421) (lf 1153060609606779068)) (node (node (lf 118208171532423) (lf 16107724912) (lf 118208171532423) (lf 118208171532423)) (lf 12416622745) (lf 9298167940976811344076) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 8412670172895966150788) (lf 1974505)) (node (node (lf 9887797112474236461060) (lf 9664225296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034123400) (lf 14027448519) (lf 141303419363565)) (node (node (lf 46730922074117) (lf 14362632278) (lf 46730922074117) (lf 46730922074117)) (lf 91882494582086001678942224) (lf 122060220809366) (lf 17249050873)) (node (node (lf 101715631349909) (lf 15772336214) (lf 101715631349909) (lf 101715631349909)) (lf 9224227824150620029082) (lf 15101321423) (lf 3326245))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 29139809902597) (lf 127557309087940) (lf 909419)) (node (node (lf 43432789794823) (lf 13087473688) (lf 43432789794823) (lf 43432789794823)) (lf 1417261) (lf 62128917192721) (lf 1859763)) (node (node (lf 99516071190661) (lf 13087604776) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 9224371956933029675162) (lf 3260675)) (node (node (lf 120407194837147) (lf 16108052592) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 193520556802128) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 1794255) (lf 139104396091621)) (node (node (lf 97316511015053) (lf 13087506460) (lf 97316511015053) (lf 97316511015053)) (lf 15906349229) (lf 8855446076609906966672) (lf 2056411)) (node (node (lf 47830433718279) (lf 12080472116) (lf 47830433718279) (lf 47830433718279)) (lf 828761849185206420) (lf 123709890978005) (lf 3178765)) (node (lf 103914654638235) (lf 1564847) (lf 1603340847951945764) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 87421577519247) (lf 11953868503918561476612) (lf 130857051930790)) (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128457) (lf 15906611405) (lf 16175194287)) (node (node (lf 7748434236364146507923) (lf 136350046027806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 117112082825364) (lf 17249034463)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 1826911) (lf 3277083))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (lf 1008894837821505680) (lf 1695943) (lf 1908905)) (node (node (lf 95117487743109) (lf 123154966773776) (lf 95117487743109) (lf 95117487743109)) (lf 483373) (lf 16040714439) (lf 141303419347153)) (node (node (lf 46732801122309) (lf 15302156388) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 1794139) (lf 17249018081)) (node (node (lf 828750302635278484) (lf 125359358771296) (lf 828750302635278484) (lf 828750302635278484)) (lf 8389107771) (lf 122610245099679) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (lf 55528894341157) (lf 127557309087880) (lf 2056427)) (node (node (lf 113810124972175) (lf 125354526933016) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 16174948559) (lf 25099698262)) (node (node (lf 117108525670533) (lf 125355600674856) (lf 117108525670533) (lf 117108525670533)) (lf 169328817643540) (lf 53332555816989) (lf 3350935)) (node (node (lf 981886983952629915) (lf 16913358972) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905906333) (lf 1153045214564942032) (lf 3424565))) (node (node (node (lf 22541129293831) (lf 3457393) (lf 22541129293831) (lf 22541129293831)) (lf 8412490009117514285188) (lf 1679437) (lf 139104396091565)) (node (node (lf 7674638256168252850316) (lf 125354795368476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 14698602707) (lf 68726792364093)) (node (node (lf 10256777031044682629126) (lf 138550545711156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416606359) (lf 121510733455517) (lf 3457297)) (node (lf 8117288054694580748428) (lf 175926021685296) (lf 128108474179749) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 13758931077) (lf 66527500738601)) (node (node (lf 10268844169) (lf 3506557) (lf 10268844169) (lf 10268844169)) (lf 10920940892388331929608) (lf 1695823) (lf 1974385)) (node (node (lf 46730922074131) (lf 12080021539) (lf 46730922074131) (lf 46730922074131)) (lf 7583703087) (lf 52232641372183) (lf 17248805055)) (node (node (lf 153933305790472) (lf 14227955796) (lf 153933305790472) (lf 153933305790472)) (lf 136901614182553) (lf 53332690001951) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 319523) (lf 1630343) (lf 16712016101)) (node (node (lf 95118293049477) (lf 138548129792016) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318609442) (lf 16040714383) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 16107044899) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328744) (lf 1558297154291458074) (lf 141304224686305)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 8389107765) (lf 14967038111) (lf 3457321))) (node (node (node (lf 79187223900077411688054791) (lf 3539301) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88255274414894044026257412) (lf 745549) (lf 62129722662957)) (node (node (lf 927837191354318991) (lf 136349643374616) (lf 927837191354318991) (lf 927837191354318991)) (lf 90673421238059478307602444) (lf 16174948557) (lf 140754200363192)) (node (node (lf 7822122132367603810436) (lf 136350717116456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973740197) (lf 53332555767837) (lf 3547567)) (node (lf 51131384569877) (lf 1564735) (lf 1153045214564843680) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 3228023) (lf 22541666230281) (lf 22541666230281)) (lf 1324083581831888902) (lf 5436448781) (lf 130307497500845)) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 118208171548823) (lf 14362894422) (lf 118208171548823) (lf 118208171548823)) (lf 12013854871) (lf 123709890928797) (lf 3178773)) (node (lf 1302559) (lf 21475344432) (lf 1062975421309026468) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3375445) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954585) (lf 125908377247941) (lf 16712016101)) (node (node (lf 1155085) (lf 9663963152) (lf 1155085) (lf 1155085)) (lf 6789194545579406164104) (lf 5436465167) (lf 13577312605488510992432)) (node (node (lf 15944596496389) (lf 1597603) (lf 15944596496389) (lf 15944596496389)) (lf 3288670225) (lf 122609976631447) (lf 140754267521214)) (node (node (lf 88520954929289) (lf 138552693194836) (lf 88520954929289) (lf 88520954929289)) (lf 4094124059) (lf 15101321435) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3293535) (lf 11074183301) (lf 11074183301)) (lf 1859747) (lf 14027382981) (lf 136905372803241)) (node (node (lf 918828892453707908) (lf 10939990040) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 53331750412305) (lf 2056419)) (node (node (lf 117110136283283) (lf 16912449571) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 14832853147) (lf 3187075)) (node (node (lf 10404369013426366930962) (lf 131956697071716) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570810909) (lf 53332690051153) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 1695949) (lf 68726792429613)) (node (node (lf 10035244958226898321416) (lf 10940022812) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 15906250925) (lf 16175079633) (lf 140754200363192)) (node (node (lf 17044108140563) (lf 116560312827956) (lf 17044108140563) (lf 17044108140563)) (lf 101716973625493) (lf 68725718556749) (lf 3178761)) (node (lf 10478164998020038606868) (lf 12819325087) (lf 59930430971973) (lf 3162431))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (lf 1384615) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 10134659219) (lf 98966650126366) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 186922681532436) (lf 141304224653533)) (node (node (lf 10671546515) (lf 15302418532) (lf 10671546515) (lf 10671546515)) (lf 101167016493206) (lf 139103053717709) (lf 3277079)) (node (lf 10551816850382935736334) (lf 581699) (lf 16040927399) (lf 3342661))))) (node (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (lf 88521357615255) (lf 1613893) (lf 130857454813350)) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663433) (lf 14832738501) (lf 16175194319)) (node (node (lf 12013723795) (lf 10604077086) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 121510330671253) (lf 1139548160517701820)) (node (node (lf 14429708439) (lf 16643981379) (lf 14429708439) (lf 14429708439)) (lf 16711622837) (lf 8265136760400524181660) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 1630279) (lf 16175145129)) (node (node (lf 9887797121270329483268) (lf 13087408144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034107016) (lf 14966989007) (lf 132507192107217)) (node (node (lf 46732801155093) (lf 15033172003) (lf 46732801155093) (lf 46732801155093)) (lf 97318524493969) (lf 118211594469526) (lf 17249050865)) (node (node (lf 101715094446217) (lf 131955757547606) (lf 101715094446217) (lf 101715094446217)) (lf 1548349) (lf 123710025097375) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (lf 55528894308389) (lf 114362498449544) (lf 1941739)) (node (node (lf 87420906365063) (lf 116558433779736) (lf 87420906365063) (lf 87420906365063)) (lf 3288703013) (lf 12396644407632502292496) (lf 1728691)) (node (node (lf 117108257235077) (lf 116559507521576) (lf 117108257235077) (lf 117108257235077)) (lf 33538661720085) (lf 1810525) (lf 3293443)) (node (node (lf 120407060603027) (lf 16643981419) (lf 120407060603027) (lf 120407060603027)) (lf 103915996946589) (lf 123710025212065) (lf 3391789))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905692565637) (lf 1925327) (lf 132507057823949)) (node (node (lf 6493974569610265067656) (lf 116558702215196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 14430150867) (lf 2056379)) (node (node (lf 47830836371475) (lf 15772057652) (lf 47830836371475) (lf 47830836371475)) (lf 846776247694688404) (lf 139103322218715) (lf 3195149)) (node (lf 121508719763613) (lf 1564831) (lf 1603338648727093284) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (lf 122608365592719) (lf 11953940561512599404548) (lf 1908841)) (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (lf 10920688686960707141640) (lf 14832738445) (lf 1958095)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 990909030104334484) (lf 17249034431)) (node (node (lf 1261021641035644936) (lf 117661971955796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973658265) (lf 53332690034775) (lf 3293467))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (lf 1008894837821472912) (lf 13893165191) (lf 136905372803301)) (node (node (lf 112709673787525) (lf 125353990062096) (lf 112709673787525) (lf 112709673787525)) (lf 876589) (lf 13893165199) (lf 141303419314385)) (node (node (lf 83417800140907063963435012) (lf 1925155) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833321) (lf 6376104027) (lf 17248952545)) (node (node (lf 828746454143238280) (lf 15033262176) (lf 828746454143238280) (lf 828746454143238280)) (lf 68723570860085) (lf 14967070879) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3391845) (lf 2617368583) (lf 2617368583)) (lf 55528894275589) (lf 127557309071496) (lf 1941613)) (node (node (lf 113811198713999) (lf 10201423896) (lf 113811198713999) (lf 113811198713999)) (lf 4094009381) (lf 14027448465) (lf 2039929)) (node (node (lf 117110136348821) (lf 11275165736) (lf 117110136348821) (lf 117110136348821)) (lf 169328347742228) (lf 68725718605909) (lf 3416479)) (node (node (lf 981886983952621714) (lf 136355548954736) (lf 981886983952621714) (lf 981886983952621714)) (lf 851282596235411612) (lf 1013431976714698912) (lf 3473717))) (node (node (node (lf 22541666164743) (lf 3482023) (lf 22541666164743) (lf 22541666164743)) (lf 8412526037914533249156) (lf 5436448837) (lf 132507057627309)) (node (node (lf 7674638256168252850312) (lf 10469859356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243495) (lf 14430134419) (lf 208915598770268)) (node (node (lf 10268893331) (lf 14227767363) (lf 10268893331) (lf 10268893331)) (lf 12819308711) (lf 139103053766813) (lf 3490065)) (node (lf 8117414157133615939732) (lf 175926021685296) (lf 1062977070778040516) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (lf 88521357631633) (lf 15369674949) (lf 66528037642281)) (node (node (lf 11342585993) (lf 3539325) (lf 11342585993) (lf 11342585993)) (lf 10920940892388331913224) (lf 5436465223) (lf 62129722499121)) (node (node (lf 29139004465171) (lf 12080930868) (lf 29139004465171) (lf 29139004465171)) (lf 3288703017) (lf 6376054807) (lf 16846282943)) (node (node (lf 153933305774088) (lf 15772319828) (lf 153933305774088) (lf 153933305774088)) (lf 1116994424494424216) (lf 53332689936415) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3293533) (lf 10000375941) (lf 10000375941)) (lf 1351843) (lf 14430101703) (lf 136904835899561)) (node (node (lf 112710479093893) (lf 85772107743256) (lf 112710479093893) (lf 112710479093893)) (lf 1433773) (lf 8781650092566125265038) (lf 9445818464107209818288)) (node (node (lf 117108257235091) (lf 16107462768) (lf 117108257235091) (lf 117108257235091)) (lf 1080961229026328720) (lf 14967087323) (lf 141303956250849)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 4094009373) (lf 14966972575) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (lf 99517413531813) (lf 745551) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 138548666662936) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686309) (lf 14027432081) (lf 17181909176)) (node (node (lf 7822230218758660702340) (lf 138549740404776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 99517816152213) (lf 68725987057741) (lf 3358983)) (node (lf 51131384569869) (lf 4228341791) (lf 1153045214430625952) (lf 3277117))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745435815) (lf 6241755205) (lf 139104127393965)) (node (node (lf 1812111379) (lf 138548935098396) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 51132995510293) (lf 1711436585126035516)) (node (node (lf 10268893319) (lf 15033172035) (lf 10268893319) (lf 10268893319)) (lf 12819161239) (lf 139103322218701) (lf 3227925)) (node (lf 34636696870935) (lf 21475328048) (lf 1062977070777794724) (lf 3195205)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (lf 123705863954577) (lf 117111747289221) (lf 1908965)) (node (node (lf 15944059559941) (lf 10939924496) (lf 15944059559941) (lf 15944059559941)) (lf 8560118009301034123428) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 29139004497941) (lf 14227767331) (lf 29139004497941) (lf 29139004497941)) (lf 7583703081) (lf 118211661586583) (lf 140754267390142)) (node (node (lf 101715631349911) (lf 123159664394326) (lf 101715631349911) (lf 101715631349911)) (lf 4228341787) (lf 123710025195679) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 13356277897) (lf 16175145129)) (node (node (lf 1171471) (lf 92369177608216) (lf 1171471) (lf 1171471)) (lf 1532079) (lf 62127843434513) (lf 2056403)) (node (node (lf 86321931657349) (lf 16912769148) (lf 86321931657349) (lf 86321931657349)) (lf 1532083) (lf 14967070931) (lf 3219847)) (node (node (lf 10404369013426501148690) (lf 136354743648356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 95509714816837451367415836) (lf 193520556818524) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (lf 125906229469349) (lf 1679555) (lf 110016382146554406048989228)) (node (node (lf 10035389073414974177288) (lf 92369446043676) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12684992677) (lf 15101206673) (lf 2072827)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 51132995575837) (lf 3211529)) (node (lf 10478164998020038606860) (lf 1564859) (lf 57731139018789) (lf 3211583))) (node (node (node (lf 9731907719) (lf 3449251) (lf 9731907719) (lf 9731907719)) (lf 11342766215) (lf 7315496973) (lf 1957999)) (node (node (lf 10403094675) (lf 116558836432926) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1531274456545656852) (lf 139104127525053)) (node (node (lf 118208171532435) (lf 1925187) (lf 118208171532435) (lf 118208171532435)) (lf 104465954029718) (lf 121510330736797) (lf 3293463)) (node (lf 10551960965571011592206) (lf 1614019) (lf 15637995687) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc383858111e9 0x14742dc49d5874e 0x275e363853f0702 0x1e144ecc87f1089) (w 0x98c1e3836893b7 0xce41bd49dd8296 0x1d4444886ee93bf 0x18b422449e190a2)) (q (w 0x213e447884e93c7 0x20a428c49e590d2 0x6544f3c7810eb2 0x2ea4f5c59513d3) (w 0x165428c40bb8916 0x27b6093834c8917 0x20a24f7c5b10a45 0x223c44649f19132))) (q (q (w 0x1bbc4fac84313e7 0x155c4fcc5bf13ef 0x1cc00449fb8cb6 0xc2406949fd80de) (w 0x2806362860693ff 0x73a501c6bf0e35 0x28160f681f30746 0x281e2d3859f08d5)) (q (w 0x142c01f813b0039 0x1afc2854a098a12 0x1b7c3804a0b8e02 0xd9c14d8362941b) (w 0x70409c81ea941f 0x168421585289423 0x285620c850c9427 0x286635f8a1782a2)))) (q (q (q (w 0xd3250dc9f310d1 0x287e1d98a1d823e 0x1eaa245c1630915 0x8740d847ab90c6) (w 0x288e0a4850a9443 0x288c4cd83930db9 0x289644787e88dbb 0x1c12513c889100d)) (q (w 0x22644204a298dbe 0x1b7c1e487049457 0xfa41614a2d8e52 0x28c639286d2945f) (w 0x28d64da8a338c52 0x21fc3e64a37936e 0x28ee21980669473 0x1b6a51ec3e706fd))) (q (q (w 0xf9c1bd4a3f8c82 0x290e447881e9483 0x18e42f74a459086 0x28ae5158828948f) (w 0x10c4524c27d0c11 0x293621886089497 0x293e4648a4b117d 0x1fbc424c84b1091)) (q (w 0x1f2a529c5c314a3 0xd241f68a55944a 0x295e3e5834e8693 0x293e45f862d149d) (w 0x208252cc4310a4d 0x13fc3c98a5b90fe 0x223c421479383c2 0x297e208850894bb))))) (q (q (q (q (w 0x14a2530c6df0e05 0x28a2531c5a30866 0x18ec36d4a658e52 0x23840a488e694cf) (w 0x29ae208851094d3 0x1c1a536c4dd0bad 0x1b62537c5470c9e 0x1d243bf4a718c82)) (q (w 0x1e563a987948eff 0x2032539c41712c5 0xad422d87c3107e 0x29de13d837c94eb) (w 0xda253cc4330039 0xe9c3824a7b84ae 0x7660ed81d90a8e 0x1f1615a874d0f89))) (q (q (w 0xdea53ec4e70a15 0xf2c3824a7f8682 0xf9433682c29503 0xf541fa4a8387be) (w 0x1dee43b877a950b 0x29a40a0814312b9 0x2a1e2c0850a94d3 0x2a262b6857f08d5)) (q (w 0xd8a545c21511f5 0xe244a04a8d8672 0x12042264a8f870a 0xb5c1614a918896) (w 0x2a5644787ca9527 0x262649d89890039 0x2a5e2c1866b0e11 0x209454cc84b0fa1)))) (q (q (q (w 0x208a54ec34f1537 0x179c27e885310de 0x2a8652285c4953f 0x1442551c4330a4d) (w 0x10442bf8aa58276 0x234c30888cc954f 0x2aae1a0801c9553 0xd8a556c27d0c15)) (q (w 0xf7c1614aaf8796 0x2ace32888cc9563 0x140255aca5507ed 0x212c4124ab79542) (w 0x29e62008a789573 0x2aee11b82390545 0x21f255ec64f0e11 0x2b063f58abf90fe))) (q (q (w 0xdf2561c2230355 0x1b842a24ac58d8e 0x2b263e182b4958f 0x1752565c57314c9) (w 0xa92566c21d0b52 0x2a02567c62d04fe 0xb5c19b4a818af6 0x10d4555837c95a3)) (q (w 0xf945684aab84fa 0x2b461bf82a50546 0x2b563168ad384fa 0x2b5e27881c70a89) (w 0x2b66336832f0d75 0xdf256dc55b03c1 0x2aba56ec2390476 0x28e44484aaf8672)))))) (q (q (q (q (q (w 0x1bcc56fc34d1473 0x47c2ad83bd15c3 0x28265448a0895c7 0xd4a51cca390de5) (w 0x2a26123831f156a 0x1bca572c6510ded 0x5342884ae78ab6 0x11ac00e857f0822)) (q (w 0x282650484e909d6 0xd32574c57f14d5 0x28e41a54aeb94aa 0xfda577c3b515db) (w 0xe4c4ae4af1861a 0xe1c4604af3918e 0x1c343644af5871a 0x19442f888cc95ef))) (q (q (w 0x28944464af98c9e 0x2bf644787b095f7 0xd2c1488aff8f96 0x2c06123831f0c26) (w 0x22a2581c13f0365 0x21fc3f54b05863a 0x2bac1fb4b078f66 0x2c2e20b85f29613)) (q (w 0x2c3611f8247119a 0xf45858a891199 0x15f44698511021e 0x1b22587c4110e62) (w 0x28e446b46e98dd2 0x43c2a3857d06a6 0x2bb2588c50d0a12 0x235a576c3bd0ab6)))) (q (q (q (w 0x2c345764b138e4a 0x2bb61d98b0f11ae 0x22fa587c3870db1 0x1b64369838b15da) (w 0x13ac5884aed9182 0xecc5868aed003a 0x1004208838b117e 0x230436c80650472)) (q (w 0x2c361b586c895db 0x11ac2748b118dca 0x282445b8b0f15da 0x8e4200842d0db2) (w 0x234430085ff00ca 0x8fc3e5835295db 0x289c4304b158e9e 0x151c2844b1788b6))) (q (q (w 0x2c6e36f871a9633 0x1efc58ec8770e81 0x17bc5594b1f8012 0x17cc171867a9567) (w 0xb8c1534b218bde 0xb0a591c67b05ba 0x21fc3d94b258792 0xa44594c86b164f)) (q (w 0x2c961e18b249657 0x116c0048b1d1011 0x2cb632786f0963b 0xd04364870f06f5) (w 0x1d3c44686f28e1f 0x1bca598c3bb165f 0x2c82599c5c513ea 0xed41a54b358846))))) (q (q (q (q (w 0x1d3c44686f0966f 0x2cee43b88089673 0x13e259ec33906c9 0x15bc2a24b3f948a) (w 0x19c42f74b41838a 0xd0c37186c89687 0x2d161d383628687 0x2d1e1e283cd0585)) (q (w 0x1b223a5c74d0e95 0x207c27c474d8dca 0x4e400e4b498e9e 0xce41b1814b1697) (w 0xeec4608af5116e 0x1b225a6c3a7076a 0x193c5594b4f867e 0x13e420386ef1567))) (q (q (w 0x2d462a9881d1116 0x22343a788430b7d 0x10045a68b538de6 0xbd41f94b558aa6) (w 0x103c309869d0d06 0x1cf439f87f510c2 0x11b422d8805100e 0x1c8c18f86e508d6)) (q (w 0x9f45a683e7117e 0x230c46788d10472 0x13ec203802d1566 0x1fa4434882109f2) (w 0x2234448874f0ea2 0x180c2ff80650802 0x154c469842d0c02 0x164c57688c711ae)))) (q (q (q (w 0x23242ca88b90b1e 0x13c4588473f8862 0x104c36c801d08d6 0x194455988cd0082) (w 0x2d5439f86ef15f2 0x8e420088d70aa6 0x234430085ff00ca 0x2bb446388d3085a)) (q (w 0x218612382908e7f 0xcfc1614ab38c26 0x1cac392873e95f3 0x230457a89de8e7f) (w 0x8fc2f988cc9623 0x101c588834b1566 0x1ec43e6882109f2 0x2234448874f0ea2))) (q (q (w 0x2d3445f86f3063e 0x20a428c815b04fa 0x235c5a887150eb2 0x9cc11c84010e4a) (w 0x163430085ff00ca 0x234c21888c90e7e 0x109c57688c70e56 0x1cfc2a98b128e7f)) (q (w 0x1b2239fcaed118e 0x4ac27d47cd8dc2 0x29743e54aed8aaa 0x27d64fa85c494bb) (w 0x1cfc588c5ff0da5 0x2c4e1da89ec8e7f 0x2c4a522ca450b7d 0x2d3641287530fa2))))))) (q (q (q (q (q (q (w 0x2d46093855309f6 0x1f445aac3b50699 0x49c27d88250ea6 0x297652e834c96af) (w 0xd3452aca5507e1 0x17bc1da896296b3 0x1bbc379864f0ca2 0x2d761da8b5296b7)) (q (w 0x2d7e35c82dd0d61 0x2d862458a2b0b7d 0x2d8e3588b5f0cf9 0x1bc25b2c6e70585) (w 0xed41fb8b6795f6 0x2dae32c86f096d3 0xb0a4f5c16313d5 0x1d543c54b6d96be))) (q (q (w 0xc7c3288b688f17 0x2dc626285c296df 0x22425b9c12111c1 0x2ae427d4b7594b6) (w 0x225bbc6f3112a 0x2b825bcc7430e82 0x1e0c0cb4b7b876a 0x2dfe5a8873e96fb)) (q (w 0x1bba57ecafd103d 0x70c1084b818c9e 0x2e1603a81949707 0x13e2374c4ed0dd1) (w 0x11e43774b878aa6 0x2e2e18683f49713 0x1eca5c6c33906c1 0x1d543dc47b393b2)))) (q (q (q (w 0x276613c82c28f73 0xb0a5c7c127069d 0x1d543e94b918386 0x2c7e58f82b49727) (w 0x2cf25cac2651719 0x207c27d4b3d870e 0x2e664218b978e9e 0x1efc15a4b9b8b8a)) (q (w 0x2e761ea87228f7f 0xb0a5cfc80908b5 0x1bda5d0c3c70782 0x21bc4364ba395f6) (w 0x1a8c5d2c84710db 0x1cac4e84ba78b8a 0x7142a24ba98e4a 0xd0a5d5c6e50b5e))) (q (q (w 0x223c3c1434389de 0xc7c5594bad8f96 0x2ec642787b0975f 0x1fc4351875510e5) (w 0xfd45128a568eab 0x2ece16f836294af 0x2e325b9c12716e5 0x1fac1fa4bb5870e)) (q (w 0x2ee61c389de976f 0x13f25ddc6730be1 0x1e0a5dec5f3080e 0x1cec0044bbf9486) (w 0x7041084bc18e7a 0x2e5e5cb87829787 0x207c3a787e907ed 0x2f1e2aa84fa978b))))) (q (q (q (q (w 0x2ed41b1803d1695 0x2d2e19c83871742 0x7408180fd0e1d 0x1c3e5da8363007a) (w 0x1ed25e4c5ff161d 0x2f2e3c387b590de 0x1c7427086e716d9 0x103c5d78ba913a2)) (q (w 0x2439d873d0fea 0x1cc0af8551116a 0x13ec27e806f00ea 0x1ec441281970326) (w 0x1f443a787530f06 0x24f44e68b8f0f96 0xdbc4ab81271316 0x9cc11c827d0502))) (q (q (w 0x84239dc6030bfe 0x71c10b86c90a82 0x11ac00e88f709e2 0xfdc216841b0766) (w 0x243c03a8289116a 0x1e0c3f4848b032e 0x207c3ac874f1052 0x101c24484fd103a)) (q (w 0x91c4e085f30be2 0xdcc1b7836b12ae 0x8e4213840104fa 0x273430085ff00ca) (w 0x25b439d823f024e 0x1cfc21889ab1792 0x16fa0e3c5ff0db2 0x56c28c473b8aaa)))) (q (q (q (w 0x1d4e5c98b8e8e7b 0x1c3e19c83870e1d 0xfc40ad83d51771 0x1d3c3c187e90326) (w 0x2d823acc4fb103e 0x2424161481d8b2a 0xe1c5dc8a4107be 0x19345b248298672)) (q (w 0x42429f84f29213 0xddc48486c90e46 0x43c59e82df1052 0xce438783a70eb2) (w 0x1fa229fc4f50472 0x20a61fb870f965e 0x223427c840716b5 0x210c3a78b61903e))) (q (q (w 0x258a5b2c5530b7e 0x1bbc5ad86510826 0x27f40b2805496b7 0x13ec08a81250012) (w 0x2d6c44887511042 0x1d6c3f483f505e6 0x1f0c15a8b610e9e 0x20343a187490e82)) (q (w 0x11ac236845b1012 0x164c2c787230dca 0xee41d68b650b1a 0xc7c1f3842d1052) (w 0x259c4b488fd1282 0x14fc4ac8965122a 0x1004395827d0502 0x180c2ff806504e6)))))) (q (q (q (q (q (w 0x109c2a9881d0c02 0x1d061dd87588a7f 0x1d0e27d8bbf0325 0x1c8a3a4c233171d) (w 0x14fa3a8c6e50b5e 0x16342df453f96a2 0x1d6e1dd86f28eb3 0xa045a5874111d1)) (q (w 0x154c03282390802 0x14fc5bf895f134a 0x1cfc21881c71622 0x8e41408b4a8e83) (w 0x257c3a0812111d2 0x100429f89a516fe 0x2c44218873f00ca 0x71423541c7838e))) (q (q (w 0x1d0643f87848a7f 0x1f0e0c987858fd6 0x43c0c9480987ea 0x208639281c6903b) (w 0x29524fec6df0e39 0x207a52ac9ed07aa 0xdbc4fe481f944a 0x71c41086d50c06)) (q (w 0x1c9458841c78bfe 0x289603481949043 0xd325a5c4e70a49 0x17ca3e5c74f0f96) (w 0x1e140ca4b5b8846 0x2d96395899896c3 0x104c23584f10e99 0x265c3008401085a)))) (q (q (q (w 0x10400e8341038e 0x19444c985ef0be2 0x19411c84010c9e 0x17fc3008821133a) (w 0xed4378474d838e 0x2dfe18f8b6896db 0x20844ce827d128e 0x1d340e38bc912ba)) (q (w 0x2efe1f387228e9b 0x2d925e6c123032d 0x71e0e38b110e9a 0x19411c84011411) (w 0x28260e081ee8e9b 0x1e2454cca990699 0x170a5e7c19316cb 0x64a5e8c5191456))) (q (q (w 0x108c2884bd38226 0x1fa458a8b0a97ab 0xc7c54483f71382 0x23dc1d9811f1752) (w 0x18042ff842d0e9a 0x255c4e6873f038e 0x2df258ac82104fa 0x113c44680690e9e)) (q (w 0x151c241810f0de6 0x1afc20885090a1a 0x223642185c28e9f 0x10043a786e508d5) (w 0x17fc216864d076a 0x1d3e58a873f038e 0x2df627583410d91 0x4ec5ebc1c10219))))) (q (q (q (q (w 0x2f6e275834117b3 0x20a25eec3e10e45 0x1cac4b48bdf863e 0x1d34470855b0776) (w 0x1b4c5e489671282 0x17fc36c838b085a 0x1f441a64be1838e 0x2f84571873e97c7)) (q (w 0x20a418f88f28e7f 0x2a244794be58e56 0x113c58584d511da 0x14440878031007a) (w 0x10642358be50a8e 0x2df4364801d09d2 0x1d3439f874f11be 0xe2c30084010472))) (q (q (w 0x10b436983b506d6 0x71c2ff86d900ca 0xc7c4e2473f97c2 0x23c23a7c72b1052) (w 0x151c2ad8511029a 0x2df400e84190e9e 0xed439f864d12a2 0x1804200823917c2)) (q (w 0x1b641c580650da6 0x25b20e3c1c70bfe 0x2f2436981c7162a 0x17120e3c5ff1042) (w 0x21c074473f94a2 0x20861c686d88e9f 0x2bb20e3c5ff038e 0x2b82550c5551542)))) (q (q (q (w 0x1bba570c3bd0256 0x154c5ae4b158ca2 0x209654c882497c3 0x2a662a9859516b9) (w 0x166422d8a271075 0x2f96055874e944f 0x1c8a1e8c3a307a1 0x2f725f3c6e707be)) (q (w 0xc040694bdd8dce 0x209641284fa81a7 0x1b625f4c31d07ed 0x2c025f5c38d0bfe) (w 0xe4c36c4bed876a 0x2fc616f83d297df 0x1bc25a6cb4d09f9 0x194409383b515be))) (q (q (w 0x2d360938b4c95bf 0x14fa5f9c3870da9 0x281c1098211095e 0x12242f8453f8802) (w 0x12942e74a078be6 0x19d420985ee97eb 0x1c8c16186e508d6 0x17fc200823917ce)) (q (w 0x1cb44d886030c02 0xa0421681c71622 0x9ac019844e97cf 0x17cc2f784850cea) (w 0x240c2d7846b0826 0x100411c899f02c6 0xa144d886010bfe 0x2f9c2168beb1196)))))))) (q (q (q (q (q (q (q (w 0x26dc4b08bed135a 0x9cc39589b30e4a 0x2fde0e38b110e5a 0x2fdc28d8b0d0db1) (w 0x18042ff8be70e1a 0x26dc4b08bed135a 0x9cc39589b30e4a 0x18060e38b110e5a)) (q (w 0x17fc300836f0db1 0x2642300c5ff161e 0x47c09388eb0e9a 0xfda386c1c71362) (w 0xed4386874d8f86 0x26cc18f8725136e 0x1cb45f588cb0e56 0x180421681c71622))) (q (q (w 0x18045e489608c03 0x18060e38b110e5a 0xfda386c4e70a19 0x9f44a547c38776) (w 0x158457046018c02 0x2c44396860095c3 0x19443784601838e 0x21fc42885e2961b)) (q (w 0xd3a588c6f11122 0x225c3e9c7f30fa6 0x2f9e5ba86f29793 0x1aca5f5c56116ed) (w 0x35a5fbc6b9090a 0x540c543018602 0x158427d4bf98032 0x3ba5fec12117f7)))) (q (q (q (w 0x6e453a4bff8196 0x176430441b7836e 0x62a601c61d1803 0x7ca602c00d0016) (w 0x1a441614c078162 0x13b42cd85229813 0x303627785269817 0x6044c44c0f8302)) (q (w 0x304e2d4871e9823 0x1fda0c8cb970321 0x305640987f79112 0xd8260bc6350db1) (w 0x306615d833b04da 0xdf260dc14b1311 0xda260ec06300ca 0x17643034c1f847e))) (q (q (w 0x308e31486d89843 0xd92435c87f10d5 0x30960a281b30066 0x175a613c3bd06a1) (w 0x30ae2bb8c2989a6 0x214237acb750de9 0x5ec56e485190fe 0x30b60478b0290ff)) (q (w 0x214a617c0c1036d 0xc40d6485390de 0xe845f84c318362 0xc2a5f8c36506c6) (w 0xa041bc4c338196 0x30de0e183a4986b 0xda261cc4070bcd 0x1c0a61dc0310066))))) (q (q (q (q (w 0xbe45494c3d8cca 0x30fe02d86089527 0x1a8a620c1490a19 0x1c7250dc6ef1436) (w 0x1b141b04c438d7a 0x311e2738c40988b 0x14a23a5c74b0011 0x186c3044c498b46)) (q (w 0x18544de4c4b8bb2 0xa0c1be4c4d8c2e 0x31460658212989f 0x2ac2629c0c701dd) (w 0xafc1e94ab187ca 0x315e134836498ab 0xde262cc67f0e39 0xf9438e8c5b8606))) (q (q (w 0xbfc1be4c5d8dbe 0x113262fc33913be 0x2ecc1b24c61886a 0x21ae435887c9767) (w 0x307a43ec5a30a49 0x207c1f94c1f874e 0xc7c18e88b0903f 0x31963288b6698c7)) (q (w 0x277a3f8c7f30fe1 0xb5c19a4c679562 0x31ae06684b698d3 0x31b619c8c5d1649) (w 0xd94286841704d9 0x31c6030837898df 0x10a639c5730a15 0x4ac5fd4c75880e)))) (q (q (q (w 0x31de2ec860497f7 0xfca63cc0350a19 0x1e7263dc6511746 0x2b041fa479d8fe6) (w 0x1c7c346890898fb 0xf5438f4c7f8e42 0x116c59d87f89903 0x5cc5204b3b881e)) (q (w 0x28bc63f4c838672 0x1c7a517c68517ba 0x2f7648482c307c2 0x321601c82e104d9) (w 0x2ea4ffc4b513fd 0x17418040bb8076 0x34e02e80d28603 0x13ca642c2371909))) (q (q (w 0xffc21244f38806 0x19e63238678884b 0x19f233dc6470cf5 0x8dc136467d8c8e) (w 0x9ae11b826a84db 0x9c2137c23704dd 0xe146414271846e 0x2a4e11b8a929907)) (q (w 0x1982331c6430cc5 0x190c32f46618c86 0x9d611a82748cbf 0x10a2207c3fb081d) (w 0x8cc128442987fa 0x10361fd840c84a3 0x94a341c6450d05 0x8cc12a42538466)))))) (q (q (q (q (q (w 0x2b3e0428ace84ab 0x29c25f2c22117c9 0x191c5914c878716 0x14fe10c853e9647) (w 0x2aaa60cc2c11831 0x1d1c0044aab8802 0x263a280088e8f 0x3ea02ac75700a9)) (q (w 0x1eec15a40fb8ee6 0x1d5e3de82b48e8b 0xb5215ac7c10569 0x201422d42d58f8e) (w 0x1eee403845a8ee7 0x116a3dec80b08b5 0x203c22d47c1901a 0x1f1e417853488b7))) (q (q (w 0x1b3229ac8310a69 0x22643cc46cd90ea 0x15644c80548f33 0x3ea3e3c8990f8d) (w 0x223c16a40fb911e 0x14d6447853485ab 0x1dba3b6c86f0ed9 0x212c3c4476f9096)) (q (w 0x1e5e3f987968f13 0x1f723b8c7f30ee1 0x221c41c47dd910e 0x1d1644387448fe7) (w 0x1d9a3b9c8870ee5 0x222442d47679112 0x1d5e4448756900b 0x1dda3ddc8890f75)))) (q (q (q (w 0x21dc3d0477790ee 0x1ea643b87a88f43 0x1ffa3fcc8770ff1 0x21dc42b47ff90ee) (w 0x1b3643b86cc900f 0x22405c863102d 0x218c15a400990c6 0x1ef643187bc856b)) (q (w 0x1e3a3b0c83f0ec1 0x20fc3fd478f907e 0x200641f88008ff7 0x20da406c83f1031) (w 0x20fc41e480f907e 0x1d1e41f8746902f 0x1f8a3e0c83f0f81 0x1f943d247e38fca))) (q (q (w 0x1e463f287908f4b 0x1d8a3d7c7e50f5d 0x1f943ed47638fca 0x1dae3f2876a8fb7) (w 0x72231c4630039 0xffc00e44038806 0x1f9648c801c87ff 0x7240cc9810039)) (q (w 0x100400e43f987f2 0x1016202801c8803 0x7222fc45f0039 0x251400e446988d2) (w 0x20c64be801c905f 0x7241bc9710039 0x261400e4839931a 0x20fe4ba801c907b))))) (q (q (q (q (w 0x72425c8c50039 0x256c00e485792f2 0x218e453801c90b7 0x11aa00ec8e50039) (w 0x2474235401b8036 0x46008846a90df 0x21ba00bc01708d5 0x8c43f2446b9266)) (q (w 0x206649888188fcb 0x10121fcc91b07f1 0x244c4174405847a 0x20c64968830905f) (w 0x20e241bc921106d 0x24dc41e4839927e 0x20fe492883e907b 0x215a425c8bd1095))) (q (q (w 0x245c42d48579252 0x218e44f886290b7 0xd3a00ec8dd0039 0x193c2fa486f848e) (w 0x91c2f448758dee 0x221e123834a90ef 0x144427584190805 0x23da444c5730a16)) (q (w 0x113a447c3b3076a 0x226626e8631082e 0x262244fca95110d 0x272400880170036) (w 0x231642785e4914f 0x23960bb816f07fd 0x246609583b31611 0x24760bb816f1311)))) (q (q (q (w 0x1ac2499cbf106f1 0x1c124a2c66709b2 0x25c633c895b85ca 0x14444bac4890d7e) (w 0x25e62b98a0b0a16 0x2b3c15182d704e1 0xdea4bec27f0c5a 0x2b041f849819562)) (q (w 0xb3423c8a74930b 0x26362f285e70c86 0x2b0619c825d06c9 0x2b3e4b4861112c5) (w 0x32264c986111331 0x322e1da83bb11c1 0x17324b8c9710e01 0x25c2646c5a509a2))) (q (q (w 0x283436f85090912 0xf7c5494c8f8ae6 0x280415282a306f2 0x324613e86850c4e) (w 0x324e34286271401 0x2c3264ac4070bc5 0x30bc1024c9793e6 0x30e10280c30402)) (q (w 0x816342827d0c0d 0x1a8a617c6330bb2 0x1d426282971652 0x2ad41a54b298642) (w 0x326e203850e9933 0xcec64ec03d06c1 0x1fd42064c199832 0xc7c63283f6993f))))))) (q (q (q (q (q (q (w 0x155409084fa9943 0x15540908ab69947 0x32962608ba6956f 0x1b7c38f4ca78ca6) (w 0xcec60c83629953 0xa5c03480f09833 0x32ae142823f190a 0x32b625d84c108b5)) (q (w 0x1c1a657c139106d 0xd9c33c8cb18d82 0x7cc64280b10166 0x32d6329869a9967) (w 0x1a8a08ec11d032d 0x16fa537c5c514de 0xf6c2a68cb78b22 0x32b43ea87df077e))) (q (q (w 0xe6c3e287450eae 0x195412185e48a9b 0x109265dc54d1973 0x17f4224803f090e) (w 0x1c1c39183810862 0x193c2da818706ce 0x1a7447f823f00d2 0xbd41ec8291052a)) (q (w 0x12e465c854d05de 0xfd453783f707aa 0xd1419c86df063e 0x25bc48f89930dd6) (w 0x22143dc87f1132a 0x220c424887b109e 0x3224368888110da 0x32f64c7899b0d2a)))) (q (q (q (w 0xfda65fc33b186d 0x330e1d38cc1863e 0x1b4444287f1197a 0x32f634a899b1912) (w 0x331632186450d39 0x331e11a82330521 0x70419e86e10749 0x32c4c488a70586)) (q (w 0x2cc05880c7019a 0x24ec07880ef0156 0x13b45a04cc99392 0x4325a0c6e10b5a) (w 0x70419e84ef02fe 0x1fc4c4417f8272 0x332625c8cc90116 0x332e055817f1061))) (q (q (w 0x1df2664c17f1991 0x1443bec16d0012 0x65414a8125022a 0x1ee4663878b032e) (w 0x1f0442e8662999b 0x4540b0874a999f 0x65c0ca8ccd024a 0x1ed44404cd18f16)) (q (w 0x24e4669ccc70da2 0x331443586d099ab 0x184c4df486b938e 0x152427c4cd78c2e) (w 0x336e13a829099b3 0x32da66ec5b51951 0x5740c94cdf8a92 0x1d2c671c11519c3))))) (q (q (q (q (w 0x339e246867899cb 0x151c5cccb990b7d 0x33ae2d588a699d3 0x33b64fe8ca90962) (w 0xa443d682ef04e9 0x13e408a85e10e8e 0x193c383854709f6 0x290c44287b90d3a)) (q (w 0x1b44440886d10f6 0xbd465d83f68f5b 0x3334039806f0f5a 0x22143f886eb068a) (w 0x2124537887b109e 0x1b44440886d1106 0x338c5bc4cbb8dbe 0x32b4668807300de))) (q (q (w 0x12ec3c58cdf173e 0x98c1b34cef8982 0x32c41882c30296 0x84410981c3018e) (w 0xce40c3821702fe 0x241445788ed0b6a 0x33bc65d892d1376 0x21ec52188851946)) (q (w 0x220c4248a6f098a 0x1b7c368888110da 0x8fc1b34cbb87aa 0x33ce19c8cf1821e) (w 0xfec4bd84fd0bce 0x1fc465d83f499eb 0x21ec521884f19ea 0x16fa65dc6d1110a)))) (q (q (q (w 0x1f7c2c687bb0a92 0x19fc17a83db0e46 0xfdc1f387ad0736 0x32ec4d0890107ea) (w 0x33bc666807300de 0x29bc25d84c119ea 0x1fc44358cd50dbe 0x21ec4278a43110a)) (q (w 0x220443688831092 0x1eb666b8cbd0da2 0x21ae33f86550d39 0x31a40638c1b06cd) (w 0x85c0bf8cc90426 0xc0c26288b30d2a 0x16d40c387230702 0x1f1260dc6df0672))) (q (q (w 0x33bc65688551972 0xad43eb4cbb99be 0xfdc65c8cc9877e 0x213442187f1109e) (w 0xf5c1ec8cbb19ef 0x328c47a8c1b121a 0x24e43758285068a 0xf544d48987138e)) (q (w 0x262406382129977 0x23d40a58139042e 0x8fc459855506ce 0x212414880750b8a) (w 0x21cc43887b9199a 0xe0433f82730d42 0x7d42da81870e46 0x33e619c89a9130e)))))) (q (q (q (q (q (w 0x1cc03781150e95 0x7ec3c58cd10326 0x337c2e1887308b6 0x1bac6518cf714de) (w 0x33461ec83d70dbe 0x64c2f0816119b5 0x1f541df8121156e 0x1a8c3df87450f52)) (q (w 0x213c43683f71972 0x211c3f8878b0f72 0x165c2e1884d1086 0x329e2a88ca6956f) (w 0xf5c1ec8ab719a1 0xf5465d8cf9121a 0x271c49c86eb068a 0x2ade65386df130e))) (q (q (w 0x1d040cb8cf1052d 0x33946564cbb964e 0xf9c60d4cd199be 0x1cc0378cd1121a) (w 0x29bc65188f51976 0x1fbc3a0886d1092 0x2adc1fa87eb0fda 0x261c4e38939050a)) (q (w 0x2ade36f83391352 0x121c21885fd0891 0x3346218852a9977 0x32ec2c38cdb89da) (w 0xe0434e864f0e0e 0x306c03482f50e46 0x33342a685b5030e 0x12e46778cb9121a)))) (q (q (q (w 0xfd41fb8a6f07aa 0x1fc4429886d1086 0x2adc41388231486 0x26fc4d483390dbe) (w 0x1eb449c89c7130e 0xa141a285bb197a 0x2ea3d6c6eb19ae 0x7cc2878cb305ce)) (q (w 0x2ee2c0814f0e0e 0x53c0f98c8506cd 0x53c65948238b02 0x2ade45788ed0b02) (w 0x2ee41186c10175 0xffa411c0090ef1 0x306e19e8525030a 0xd9c65582d704d9))) (q (q (w 0x10642df858d1836 0xa14285850d0a8e 0x212444287b909ce 0x56c5514c1b9106) (w 0x1794124840c9957 0x53c2854cb38bc6 0x148a65ec5811977 0xf6421888d90b6a)) (q (w 0xfd41fb8cb90a9a 0x1fc43758345156e 0x1ee4663887b109e 0x29bc2628cc5110a) (w 0x21b444188490dbe 0x139c05d86d11102 0x111a05dc2850d2a 0xd9c38385070862))))) (q (q (q (q (w 0x8fc034864f0672 0xbd414882950d3a 0x1bac1a2854d05de 0x29bc25c8cc5198e) (w 0xfdc1db83f5156f 0x22143dc87f10176 0x21b444188490dbe 0x335c3d686d11102)) (q (w 0x33961688cc88177 0x16d467bc1870a49 0xb1433c4cf989ce 0x1c1c2878ab70912) (w 0x16040a783f507ee 0x16ec0c68cf90456 0x335c36f84e70d2a 0x220c42487f10176))) (q (q (w 0x220443688850f72 0x2ee3d68cd70da2 0x5440c98cab07f1 0xce41b3810f027a) (w 0xfec4bd85e7047e 0x1e2c3d684e70176 0x1b4443d884f110a 0x10bc22340bb99ae)) (q (w 0x141c41f8017156f 0x4f40a8857d0ad6 0x1a432783670e0e 0xa4414a869d047e) (w 0x33e64d282ef05ea 0x33ee16882cf0bc9 0x29bc25c8cf90a9a 0xce41fa83f70dbe)))) (q (q (q (w 0x331405d89731342 0x213c424886d198e 0x220c44087f10f72 0xd14368888510f6) (w 0x2ee3d686eb19ae 0x33b42a6c48d0e09 0x27ba676c6df14c2 0x15f452f4cf98856)) (q (w 0x3fc0a88a7899fb 0x16ac2a2850b0a46 0x33e467e88a70ad6 0x33fe36f84e71276) (w 0x229a680c1510a15 0x26a22d6c5b30b5a 0x2ee3d680bb19fe 0x1b4444287f107ed))) (q (q (w 0x2ec1d38cd70b67 0x328c67f899a8f5b 0x23d41fb87e91486 0xe9c1e587ad1352) (w 0x22c07840bb8176 0x1fc62947ad8156 0x33fe26085c498a7 0x4426b80af01e1)) (q (w 0x13bc27684030116 0x31c06686030a56 0xf9c1c082130e46 0x652681c1870b6a) (w 0x24aa682c06f02c2 0x2ea683c2330bca 0x19442f140bb863e 0xfec4bd898b1a13))))))))) (q (q (q (q (q (q (q (q (w 0x34362a985c49a17 0x343e32186f11395 0xba2688c6511189 0x52c0f98263091a) (w 0x20c466582c30022 0x33406581c50386 0x24b41098211018e 0x170a665c17f1376)) (q (w 0x32b422d86a10942 0x98c0214d13998a 0xb0c08784070156 0x70c27d84f91072) (w 0x84c10880c70196 0x5fc0c3821700d2 0x33bc45a890f199a 0x16fc2e2858d098a))) (q (q (w 0x273449f87b9198e 0x1f6c65c83be9a2b 0xd1468a85491a26 0x331465188f7194e) (w 0xfdc1fa83d50736 0x212452187f11382 0x21ec4278d0b1106 0x1b44440886d110a)) (q (w 0x32e64f98b14994f 0x43c63a4d158aa6 0x13ec27c8c691062 0x84c07282fb018e) (w 0x61c10b80691996 0x33bc4828ccd02fe 0x16fc2c68695050a 0x328c47684c5115e)))) (q (q (q (w 0xe9c2e287b9198e 0x1fc41fa83d507ee 0x290c65385531a2a 0x213c68588831092) (w 0x21b4662888510f6 0x344a072c6d11102 0xbd43e286ef0a96 0x1a741d683b90982)) (q (w 0x19441fb83f50d46 0x3314072899d1326 0x1ee43f8831f198e 0x220c42489f3110a) (w 0x213c685888110da 0x335c05d86d110f6 0x142c0a788ec81cb 0x148a634c5470ab6))) (q (q (w 0x32ac41c4c758862 0x43c09e81510326 0x16342df85470a16 0x2124442878b18ea) (w 0x329e27386d11106 0xa5c2f480730819 0x33be3fa8cb29957 0x1304377854b0ee6)) (q (w 0x213c32886a30976 0x21b4662887b13e6 0x306a68bc6d11102 0x164460dc905042e) (w 0xeb41d387c51a26 0x1ee466387f107ee 0x24b4440886d198a 0x130425c85bf110a))))) (q (q (q (q (w 0x21242e284c5115e 0x23b40a786d11106 0xfd41ec8c1a9a27 0x53c68982eb1742) (w 0x26ec49687f111da 0x131445784b9110a 0x1b4444188490b8a 0x1b44598887a9837)) (q (w 0x2cc627a8d171836 0x2cc432c83b90ded 0x39418f8ca713e6 0x1b4443d884f1a16) (w 0x345c6348cd70176 0x13d4273831f194e 0x21ec4278d0b01ca 0x39666b80bb0da2))) (q (q (w 0x26ac18f8d151a2d 0x213c68580e51342 0x2ec66b86d110f6 0x1eb4629898881cb) (w 0x306e58a89d29663 0x1ce41fa83d50e41 0x1a742df867f0b1a 0x22543f8886d1092)) (q (w 0x16ec60d88971126 0x306e4e986510d2a 0x33e42b6857f114d 0x31a60a784e70a16) (w 0x306a608c1891821 0x2ec07289bf19ae 0x139c65d4c1b863e 0x156c4cd88f5194f)))) (q (q (q (w 0x306c685c5470aa6 0x2ec07289a913a6 0x3961fd84f88177 0xa4c11a80511781) (w 0x49408a85e1032a 0x132427d84f900ea 0x198442c885d101a 0x17142df84730932)) (q (w 0x1ee43c582cd01ca 0x212443d8a43110a 0x2c7260dc6d11106 0x43c0cb4d1382c2) (w 0xce411f828906ce 0x1eec15982b1131a 0x213c442878b1026 0xc7426442b390f6))) (q (q (w 0xd9a159c2b31a2b 0x1441494d178672 0x1ee43c5806f032a 0x1d2c40d8d149a33) (w 0x45468b823f1a32 0x22141e584fb021e 0x213c6838a4301ca 0x306c5a4840b0812)) (q (w 0x17142df849910f6 0x1b4444188490176 0x29c09081e09a2b 0x1d9c3dd82af11de) (w 0xacc1d384c91026 0x21ec52180e50f2e 0x32a2159c885063a 0x346e393876787ce)))))) (q (q (q (q (q (w 0x337c65188f311b2 0x163424c8d150566 0x220c42485c50b7e 0x10244278d071486) (w 0x2ec60d8b490816 0x340a159c6d110f6 0x61c10b852b0d7e 0x337c48784310672)) (q (w 0x22d426488130f76 0x126465188f7063a 0x27342e285bf0b1a 0x1024159893f1396) (w 0x212418680bb1692 0x21ec52180e51106 0x216433042b38da2 0x1cc1494c1b8ee6))) (q (q (w 0x306e3218c1a9a2b 0xb42f44d1d859a 0x13243b988109a3f 0x204c3fb8cb29a43) (w 0xb343304d238992 0x10343a587fc9a4b 0x348a693c3fb005a 0x132440988051a4a)) (q (w 0x23fc1f18c329a53 0x265c16186890502 0x2d2c45489991242 0x11bc23985e28d13) (w 0x1b4443d884f1a52 0x2c6a619c499063a 0x346c4cc4d298e4e 0x65a695c1871696)))) (q (q (q (w 0x2ec6194d2d805a 0x21242df85c50566 0x32a2159c6d11106 0x346c4834c338e4e) (w 0x241e2c68a271386 0x345c68dc23f0bc9 0x241c0fd83f1074e 0x19241818b24920f)) (q (w 0x1b7c3914d2f8472 0x6240c088389a63 0x139c5a58a171a67 0x344e6898a269a6b) (w 0x1bda69bc6430ddd 0x34ee32e8d398592 0x132269ec4091691 0xeb469fcac9101a))) (q (q (w 0x350624c8d370de6 0x17126a1c3ad0de5 0x189435a4d419a82 0x24d4683864f0d0a) (w 0x213c186830f1a82 0x171425c89f31a76 0x21ec69e88831092 0x1bba6a0c31d0da2)) (q (w 0x34dc69f4d458cb6 0x21242e28d450932 0x21ec4f98d431106 0x30542644d3f8da2) (w 0x8cc2f3840d182b 0x34ec1878d3f000a 0x21242e28d450932 0x21ec42789f31106))))) (q (q (q (q (w 0x208c0984d3b8da2 0x350418e8d3a9047 0x345a159c2b30176 0xacc2df4d3b847e) (w 0xace36888831092 0x351e0398125032d 0x34b202ac0550f01 0x3d43a54d2d80e6)) (q (w 0xa241248197032a 0x352e3c588849a93 0x10326a6c5b5121d 0x1a1435c4d4f88de) (w 0x347e1248d1e9aa3 0x217c5e08d491a29 0x1154264485990b2 0x11f460d4d1588ae))) (q (q (w 0xab64c685e5055a 0x263623b847d0bd1 0x306e08a81110ac5 0x2e7c3de8b79106a) (w 0x20d627b85e28f7b 0x1b043824cb39966 0x11f468e4d4986ce 0x34763e2885e88fb)) (q (w 0x16626a9c6431a4a 0x4c40b087750fe6 0x11442a885591046 0x344a2acc0f50a5e) (w 0x3d4297847d1a3e 0x347e27b8d269a27 0x1c82693cd4b0da1 0x352e4e88d4d0d0a)))) (q (q (q (w 0x4443fc88330ac5 0x20ce27b8d1f081a 0x272a68fca7d1339 0x43c689847d120e) (w 0x11f62978195032e 0xd9c1e5872711e5 0x189427086b4920f 0x344e4e888b50d0a)) (q (w 0xd9c2aa83c90d11 0x354c1cc8d13120e 0x241e19c830d0c9e 0x18946a9c4310c09) (w 0x34ac4854d558d0a 0x241c41a8d1f0e4e 0x28ba41ac10f0a8e 0x23cc46c88dd11e2))) (q (q (w 0x23c66a483cb0792 0x352c483c3e7121d 0xf0c2aa8688945f 0x28bc6a488f10792) (w 0x163423e8597106a 0xacc2a3830d0176 0x1fc418b830f063a 0x56c11f887b109e)) (q (w 0xa240ca8197021e 0x11f636888850f16 0x1fdc4028d251965 0x242a3fbc4c91026) (w 0x1c9c39188f18b6a 0xf5419c83811a5e 0x345c1d386fb07e2 0x32ce273850e8df7))))))) (q (q (q (q (q (q (w 0xf541c08d2f13f9 0x352468fc3a707e2 0x34be0ad8a2f0672 0x21ec427831d0fed) (w 0x22143c58289032e 0x353441a4d498da2 0x1bee087815b0df6 0xf5c1f8839d0405)) (q (w 0xe766828b790f7e 0x12741ce86fb1a5d 0x11f42e18d4908b2 0xc7415985470176) (w 0x1e743f88317061e 0x220c424887b109e 0x3d40878249047e 0x1e2c1448195032e))) (q (q (w 0x170a23ec6d1110a 0x65c23e84710ab2 0xd141448249032a 0x2124442878b0566) (w 0xab223ec6d11106 0x1fdc2e142ad8a5e 0x26344418849055a 0x1e2c0c9887b109e)) (q (w 0x306a2acc6d1110a 0x349442e8859101e 0x156422b88330bd2 0x6540c98073050e) (w 0x221468c87b90f16 0x1b4443d884f131a 0x201469285e4850f 0x170c4c684c91026)))) (q (q (q (w 0x85c47942ad855a 0x22c469585551a06 0x1b7c4e289371216 0x115e19c830d0e4e) (w 0x115c689864f0bc9 0xe9c1f84457861a 0x1b7c654870507aa 0x16342cb8457145e)) (q (w 0x213c44287f10a8e 0x1df22acc6d110f6 0x1c9c47846fb873a 0x1c1222bc4571a9a) (w 0x115c51786df1a3e 0x127437d815d0672 0xab422c85590b86 0x1e2c3f883170a8e))) (q (q (w 0x346444188490f3a 0x1b4443d884f110a 0xc74187828702b6 0xab669685e6850f) (w 0xacc05d847d050e 0x21ec42788850f16 0x193c38042878da2 0x341c22bc7270dbe)) (q (w 0x178a23ec93d126a 0xfec4c5898308ae 0x21ec427847d050e 0xacc2a380bb0da2) (w 0x115e32185e4850f 0x11f64b78ca711c5 0x1566273814f1935 0x8cc48f88db0bce))))) (q (q (q (q (w 0x166426485c28df7 0x20161408ba08fef 0x239a344c3c70d11 0x1a2468b48339696) (w 0x29f447f48359066 0x1d141cc88350b6a 0x152c2ab87f708b2 0x151c2a9855b0df6)) (q (w 0x58440587f3047e 0x4c441187750ef2 0x65c0ad810f01ea 0x92418e830f032a) (w 0xc341a282c70512 0x1bec42488850f16 0x220c23e887b109e 0x151c2a9855b0da2))) (q (q (w 0x1de624e85c288b3 0x1df422d8597073a 0x85c45447f78e96 0x32140f98cb311fe) (w 0x1a264198689106a 0xffa42cc0650a51 0x20d434488f18082 0xce41c088590472)) (q (w 0x53c0a588368d13 0xf541c088590d12 0x20cc1cc83ad07e2 0x1bb42f446898672) (w 0x1fd41ed840d07e2 0x115c3ab87450fbe 0x23fc65388d8881b 0x20cc2da86889067)))) (q (q (q (w 0x3cc0ae840d0d13 0x155c05d82850fee 0x1e743c587f10a96 0x1bec441847d1092) (w 0x115c2a385530ab6 0x221468c887b109e 0x1e2c156815b0da2 0x1b44442887b109e)) (q (w 0x20cc0c38688855b 0x156c37d8557081a 0xfc2206c5470aa6 0x7fa344c3ad07ae) (w 0x165c2e1849d893a 0x3dc206868914ea 0x64c039882301e6 0xa141a282ad032a))) (q (q (w 0x1fc42a585570176 0x11f4424879d0f16 0x154c2ad86fb1106 0x21ec42784570a8e) (w 0xc5c36888851a32 0x1164186831d061e 0xa1e05d82b3050e 0x156c4c98ca711d9)) (q (w 0xab62a382870aa6 0x142c219813d1061 0xace2738527142e 0x43c285440d82b6) (w 0x103620684e70326 0x151c36888850f16 0x3bc063883088b3 0x241403482170f5a)))))) (q (q (q (q (q (w 0x3cc08a815d032e 0x20d608783668df7 0x1bc68c8cf1032d 0x138437d48598f16) (w 0x25ec49589b90fee 0x165c1ce46fb9a8e 0x3ac10b80bf120a 0xd9c2708c8501e2)) (q (w 0x1a408787bd022a 0x216437d81950326 0x1e2c3ce88491a8e 0x22bc44288830fe2) (w 0xc7418783170da2 0x24ac4dc830d050a 0xf2c2a4855112f6 0xce44e0855511da))) (q (q (w 0x26f415684591326 0x20c205fc0bb050e 0x139c0c48181142e 0x13ea156c9931696) (w 0x95468c439d822a 0x2b243df87470f42 0x32a4541870288b3 0xfc436f8727074e)) (q (w 0x16344dd892d03f6 0xf2c09088ec8df7 0x1df40378859032e 0x11646a189c10df6) (w 0x24ac4dc8345073a 0x1e2c6a387f112f6 0x11bc27c46fb8672 0x4545bc88150992)))) (q (q (q (w 0x1bec0ca819300de 0xc744de897b1256 0x351c24c8317061e 0x17142c682ad0f16) (w 0x290c4f988490b7e 0x1b44442887b1106 0x6c00b8830855b 0xb3469c46fb8022)) (q (w 0xa1c05f82ac8f7b 0x1d1467740bf8176 0x331c143c87b109e 0xfdc1fa839b0f72) (w 0xab636888850fe2 0x1ce23fbc6bf19a1 0x28be38f87230d0a 0x16d43fb86850e45))) (q (q (w 0x1fdc5a589988fef 0xab41ec88330b6a 0x1fc41fa83d502b6 0x1b42156c6d1110a) (w 0x34ec1484287850e 0x43c143883385de 0x331c3c582ad0326 0xfd41cd83a70f72)) (q (w 0x22143f883f70772 0x15642f142878da2 0x1bb4143899511de 0x213c2a385570ab6) (w 0x22143f883f710f6 0x346413a42878da2 0x1d5c3d582430522 0x1ee466387df0fc2))))) (q (q (q (q (w 0xfd41fb839b07b6 0xab636888850fe2 0x32ac13a87af0ff9 0x92403982968ab3) (w 0xefc0888ce08493 0x1d1456487d50e8e 0xa444c685588f57 0x34143d5824305a2)) (q (w 0x21ec427878b055a 0xfdc1fa839b198e 0x22143dc82490fe2 0x101c28442ad8da2) (w 0x190c4ca85e309ce 0x14bc68a85c28ab3 0x11c42cc85c28f57 0x203c3d5856308a2))) (q (q (w 0x1f5c3ec87f31016 0x2672228c3bf0faa 0x7622b1cd4d1a6a 0x29620ecc6df0e4e) (w 0x7642b147ab89ce 0x242c2da8d2a83b3 0x7540e981d88f5f 0x11440eb85630f5e)) (q (w 0xf64177829500ea 0x1e5c3dc83450552 0xfd41cd88831092 0x1b4444287f107ee) (w 0xedc68e866083a7 0xfec229847d0bc6 0xa1c2ac81d3055a 0x21ec4278547068a)))) (q (q (q (w 0xfd41cd87b9198e 0x1b4444287f107ee 0x90c16885e483a7 0x331c43d884f1992) (w 0x1b4444287b90736 0xf6a0eac5550aa6 0x1f745e0819302ba 0xce43ea84f710b2)) (q (w 0x190c15783bf0bc6 0x213c3c5834503aa 0xe6c1d38cc710f6 0x1b4444287b90492) (w 0x11220eac5550aa6 0x22d421884e10c4a 0x52c41e41d793a2 0x1c1439388f30506))) (q (q (w 0xe040eb86df1a2e 0x64c27e815b080e 0x2f0419c80f3022a 0x1a40378075047e) (w 0xefc66682910faa 0x75415483d905de 0x1e2c2a3834519ea 0x331c43d884f1486)) (q (w 0xfd41cd83d5074e 0x1ee412487f107ee 0x15542a986d1110a 0x74e05d80bf03a6) (w 0xa520eac7890325 0xa5a0ebc7870f6a 0x182a0ecc1971796 0xa0c1c042878d0a)))))))) (q (q (q (q (q (q (q (w 0x65c6798296855b 0x139c0a7850e855f 0x11f611b88f088a3 0x23fa2acc3a70b65) (w 0x1ee41574563830e 0x8fc2f442af8f16 0x4545bc88148cc3 0x1bc03a84fb0992)) (q (w 0x11bc5a447af81ca 0x1ebc2ac82ae8fb3 0x12643ec878b1a8e 0x290c42485c50b7e) (w 0x3354442887b1106 0x1bba3eec0bb0da2 0x1ebc14b84f90bc2 0x23fa3d7c4991a8e))) (q (q (w 0x1f7e5a589990fee 0x56c0c9810f1a2d 0xbbc148823f0fbe 0xe9c1dc83d50eae) (w 0x1fc42d983f51a86 0x22143dc8cc70f16 0x220c42485bf0b1a 0x1b4443d89f31a6e)) (q (w 0x35142648813017e 0x16fc24c887b13e6 0x1b4444188490b8a 0x16ca3efc0bb03a6) (w 0x1d43ef47f78776 0x203e1ec83f48fbf 0x1f7c691865d1a7e 0x331c3f880bb00ea)))) (q (q (q (w 0x126405f88850f72 0x21242e28d450b7e 0x21ec42789f31106 0x5b23efc1d30da2) (w 0x350c17787bf0ef6 0x34dc66387f107ea 0x3d43dc829500a2 0x204e3c58195032e)) (q (w 0x1b4443d89f3110a 0x21640fd83f490b3 0x1fc40ca82970486 0x16fc44287b90f16) (w 0x216636888831092 0x1f7e0e980bf0fbe 0x23c66a7846f1829 0x115c2f482ef19c9))) (q (q (w 0x331c43d884f0522 0x115e1cd88850f72 0x1fcc4058d150b31 0x90c1df87d50fae) (w 0x115e1cd849908ae 0x29c264876b1035 0x114c26440a788ea 0x6fc3c6880b0012)) (q (w 0x29c0ed80f90a66 0x8fc68b810f0326 0x23c422b83b70bce 0xe6c157806f00ea) (w 0xd142d983f5074e 0x213c3cb878b0fe2 0x1ee41248cc710f6 0x17142df8499110a))))) (q (q (q (q (w 0x3e636888831092 0x23c468b823f0bcd 0xabc0c98075021e 0x16cc1fa83a703f6) (w 0x92443d884f0fe2 0x22143c584990f72 0x2fc05d80f90da2 0x220c42485bf0b8a)) (q (w 0x3e63ef81d30da2 0x29820dfc68b1635 0xabe1e481db8cda 0x3e40e980bf0fb9) (w 0x338c1ec845881f3 0x20c20e9c78b1a8e 0x5fc66587ad030a 0x1aac3914185842e))) (q (q (w 0xcc4195890918fe 0x204c03a88af030a 0x12e42c681d3120a 0xee42e285bf11da) (w 0x24b41a285530fee 0xe9c4bd892b1372 0x220c424887b13e6 0x1fc41fa839b07aa)) (q (w 0x6162d986d1110a 0x264a0e9c7271451 0x22143c5840d030a 0xe9c0e989c10da2) (w 0x9cc1c044538b66 0x116600d840088af 0x285c67c8523002e 0x264c273856d0afe)))) (q (q (q (w 0x24b43fb818511da 0x151c2df858d1376 0x1b44441884908a6 0x61461989c0830b) (w 0x114c2a385bf0b1a 0x220c42480bb137a 0x22143f883f507aa 0x2fe07c80bf0da2)) (q (w 0x2c7207cc4730ddd 0x351c66f8d0519c6 0x2c433682e8830b 0x170c25c844c85d3) (w 0xffc422858d00ae 0x285c285852301fa 0x103415985090e82 0x2c7a159c92d09ce))) (q (q (w 0x1a246a38d0519c6 0xc5c18787f10f16 0x3e424c8a74881b 0x17142df8cdf1a86) (w 0xc3c206884d112e 0x14aa206c553062e 0x16d4229c72306ee 0x1b0c4e0840d120a)) (q (w 0x1ae430287270d7a 0x24ac4dc82870d0a 0x1384299c30d12f6 0x264c626831d115e) (w 0x185430784310566 0xf641dc8b1e8d57 0x1a246a38d0519c6 0x1fc43c583f507ee)))))) (q (q (q (q (q (w 0x1ae62a985bf109a 0x74c4fe82ff1649 0x241435c89c10e4e 0x1b0c229858d0b6a) (w 0xa1c34286050d7a 0x24ac4dc89bb125a 0xacc4c986ab12f6 0x18542188c4d0c1e)) (q (w 0x276c0ca42b3817e 0x149c2c6815b0b7e 0x264a355c4e70a46 0x22bc27086ab0a66) (w 0x3134307828d063a 0x22ba146c6150862 0x1a403a844d09c2 0xf5438e45338d56))) (q (q (w 0x1fc44e083f50e4e 0x16fc482884d0d72 0x1b0c229858d0b6a 0xa1c34286050d7a) (w 0x264c4bd892b1372 0xacc2a3828d0a66 0x18542188c4d0c1e 0x325428740bf817e)) (q (w 0xa242f2428d8d86 0x8fc4028d168513 0x181c13982890526 0x1a1435a864f051a) (w 0x53c49289a50c4a 0x22ac270830d11d2 0x213c44287b9063a 0xa2630a86d110f6)))) (q (q (q (w 0x1894159c6850c0d 0xa3411f829104e6 0x16cc1d386ed1a2e 0x156c474814f0512) (w 0x21ec42788850f72 0x27f2144c6150da2 0xe9c34683f107aa 0x26ac0e98727164a)) (q (w 0x1fc449289a50512 0xa2630a86d1110a 0x2c6c146c68d1649 0x34fa299c1d30e4e) (w 0x16fc18e830f062e 0x185436888831092 0x34fc0a788328d57 0xe9c1dc807511d2))) (q (q (w 0x16cc1fa88590fee 0x14cc4d586ab8d56 0x269c14485bf0b1a 0x1fc44918925134a) (w 0x220c42488850f72 0x2b22144c6150da2 0xa223c6c30f062e 0xa2605f89a10176)) (q (w 0x26ac47483cb03a5 0x26aa3eac5530aaa 0x16fc2c68d410a66 0x2ec4d387d50fba) (w 0x220c4248925134a 0x263c4d086150da2 0x1aaa144c0bf0512 0x22143dc87f11246))))) (q (q (q (q (w 0x1b4444188490b7e 0x2ac465445338c2a 0xabc3938925134a 0x14cc355c9ab0e4e) (w 0x16fc2c680bb134e 0x220c42482890a8e 0x2fc4d086150da2 0x1f5639382ae8a67)) (q (w 0x263c3ee8d410d55 0x163405d89a70a66 0x212414485470b7e 0x268430a86d11106) (w 0x5c41f40bf817e 0xa264d2801b0022 0x26a2299c0d701d5 0x2cc2355c0bf1a16))) (q (q (w 0x24340bf87dd842e 0x1384634899b081a 0xc344c389c71272 0x23d2206c31d1166) (w 0x210c4f9840d0eb6 0x2bec344475b8b8a 0x29d451387df9a86 0x2ec20689ce8fe7)) (q (w 0x266a3fbc0bf1352 0x61c52d8b4b1946 0x1644379890d1122 0x261c4e389390fe6) (w 0x20161dd858d1352 0xe7c2cc88170f19 0x1e5c1f881df03f2 0x11d437b88970fe2)))) (q (q (q (w 0xeec24c84550cb6 0x12643fb88f5100a 0x24e418783170eb6 0x2ec4e789a9138e) (w 0x2e420fcc0bf137e 0x2cc410883310656 0x1d445984e1042e 0x2434409817f030e)) (q (w 0x27cc4d489c91276 0xfd41ea83b91086 0x1fc41fb83bb11ea 0xf6453a475b909a) (w 0x34f43ad85910b2e 0x271c49c8c691336 0xfd42c689a9130e 0xee442189f31a86))) (q (q (w 0x1fc41fb83bb11ea 0x20162e287f7909a 0xfd41dc83d90fe5 0x6143a087eb07ee) (w 0x1f841ed4185944e 0x8441988b908fc3 0x272449d82171662 0x14ac36186048fe7)) (q (w 0x202e31284310d0a 0x6142c8890d030e 0x16344c389c71272 0x273c3fb88050932) (w 0x6164d48c691336 0x20ec3f982eb0ead 0x24342cc817f030e 0x16344d489c71272))))))) (q (q (q (q (w 0x2c7a0bfc4990972 0x5fc6828ce307b2 0x351c1d683b907aa 0x1fa43c183f707ea) (w 0x11542618d3d1166 0x24e4634899b030a 0x20144d48987138e 0x285c608417f939e)) (q (w 0x1ebc4cd84e71696 0x27cc3a08b271a8a 0xfdc3f487eb1486 0x24e40bf88f50776) (w 0x273c402858d1352 0x2fc05d89bf03f2 0xeec20688f482ff 0x273c4d4818596a6))) (q (q (w 0x7e605f817f0176 0x1ae448685b50eb5 0x271c49c8c691336 0xeec47a89a9130e) (w 0x16fc42687f107ee 0x2ec4e7817f03f2 0x23d20bfc6ab017e 0x6120fcc99b18d2)) (q (w 0x1af439141859a16 0x202c3028377081b 0x11562188685050e 0xeec0fc45998b1a) (w 0x24340c283f70d72 0x271c49c84550b6a 0x16fc42687f1130e 0x5fc30785991a16)))) (q (q (q (w 0x2fc05d89cf1352 0x4f45d98c6e82ff 0x149a0c2ca17067a 0x111a0fcc4330312) (w 0x15c45384d50822 0x33e429185270b56 0x1c7a2ccc43309ce 0x1b7c39382af1562)) (q (w 0x27f41468cec8d57 0x24ec39382af1562 0xfc2146c9d31392 0x229a35cc7410fd6) (w 0x351a3adc5830ade 0x5fc14647af8f16 0x2fc4d480bb139e 0x2fe31284548177))) (w 0x5fe312868517ed 0x229a146c4e718e9 0x22ac4cd09aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(42,84929621543246900267909127),(83,33852911673054519103692804),(93,74961813346609485027024921),(95,16175055063),(97,3189150858733424164177580376735060671508693009),(105,113260906021007),(114,186923151433795),(124,1711436584052203597),(125,1878015339741216787),(142,1261023840260128773),(191,140753663271088),(194,64383048355751810078883987),(200,3394583729276255895560),(219,17613853160286055090968586459025743899),(223,1153060609002815695),(227,136902553690209),(233,139104395952316),(234,235846922059796),(235,10367538570177045381128),(236,31433842382078812268691464),(237,1153060609002537133),(252,14430126215),(258,132506722255017),(292,89464348029139843910148101),(296,10773132750418941878276),(297,10773348923201055662084),(298,10773348927599370608644),(309,810742502202318980),(310,1026915284316102788),(311,1026919682362613892),(312,1026919682631049348),(314,161631296610310),(323,132506722025638),(324,981902380337037398),(326,14899929301),(342,104465551245447),(343,1153060609002479789),(345,132506722255014),(346,14794766160564486242338),(362,126034501461787381667758092),(372,626470504595802700874704461969),(384,113260906135695),(417,1139534964968611987),(420,2287666510257906286612),(462,1531274456545304595),(488,1135011022027194523),(508,80273342496835),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(518,130857119236286),(519,1459221259950268420),(530,1026937276964839556),(532,179225630400518),(552,8117535783463230546077),(553,75566645376010738036424871),(554,1117025213370474616),(555,104465551245351),(556,579421832443704368047410167940),(557,15053020595190753755202),(559,923326993851793540),(561,932334193106534532),(564,986377388634980484),(565,119860593524899),(574,108312969494662),(581,12618009843414641926169),(590,86441664455166845994090518),(633,981902380739747986),(665,4219251282054889266484086431613062),(666,1878052727834763290),(671,579423947990079194407487381654),(678,9445872513899875115196),(684,103911969849392),(689,968390478251327518),(716,9150670546281929171064),(726,9150589481488032718968),(729,66527433293872),(768,16711737511),(815,13429734148748914294828),(816,13134824933800324931652),(817,13429788191944442740780),(828,1080994217999302828),(829,1135039063399170220),(830,1135037413527748780),(833,201218077605934),(836,175930249535519),(853,9335137997464989507746),(860,18858098748),(870,26643202134),(878,633895425929165597110506029140),(884,1017933926738911410),(890,1535796199658586172),(893,8634103167071704154212),(902,118211795779732),(903,176480005619772),(925,1585320401457291293),(926,1540314091997552710),(927,176478126571600),(928,3449113),(929,414377896640167956),(930,14352044302795457003554),(931,14942159955973048942596),(932,1387155418031349785),(933,15089733908562725355524),(934,270242367599198228),(935,62870046267194771252543621),(936,130856582103199),(937,1950105371452669977),(938,11843318661460032880688),(939,14499618255385133416482),(940,193529012559964),(941,9335169515514481582200),(944,3318025),(945,3350793),(947,140754468716703),(949,3350797),(950,3481873),(951,3514641),(952,3547409),(953,14352044320389790793794),(955,3252501),(956,1585320401457242127),(957,3252503),(958,212945635287622766310694371332),(959,3318039),(962,2629913),(964,3514649),(965,3547417),(966,14905446625006944854050),(967,3318043),(968,3350811),(969,27808430103906763598364684),(970,3514653),(971,3547421),(972,3383583),(974,3547423),(976,3252517),(978,3350821),(980,3252519),(981,14430150806),(982,7674638256169058181253),(983,1950105370647273477),(985,2892073),(986,3481897),(988,3547433),(989,14499618272979467206722),(990,1711436584051941421),(991,14610298719827390726178),(992,14942340130748496445506),(993,175930249445405),(994,15089914065743839068194),(995,1860038329325281306),(997,229252201357332),(998,1139534965237235890),(1001,238047824478228),(1002,139104395632813),(1004,1878051627853291597),(1005,3350845),(1006,614081130122138649675026276472),(1007,68725651234847),(1008,1801474489457164318),(1009,3350847),(1010,80273342496803),(1016,3547457),(1020,3252549),(1021,3318085),(1023,3252551),(1024,3318087),(1027,3252585),(1028,279249566853939220),(1029,132506051076246),(1030,3318097),(1031,175925082054687),(1036,80273342496875),(1038,153941627314198),(1039,187470893776944),(1040,16712007833),(1041,1703885830509216145507382959587332),(1042,414377898989232148),(1044,68725651243056),(1047,756685010740740136),(1048,1026900988382969956),(1050,846776247694688277),(1051,954843394345042004),(1052,1134987379439861884),(1054,1080944183911415920),(1055,963850593599782998),(1060,3514721),(1061,684627416702812184),(1063,3416421),(1064,3449189),(1065,3481957),(1067,1008886589873487968),(1069,810728206269186100),(1072,89464348029142593159110694),(1073,657604719426961424),(1077,111229993457177056514539565),(1078,3481969),(1079,1387164214124421140),(1082,940903649198873063455611125820),(1083,107598382910851808959569961),(1086,123709488251030),(1087,118209849352345),(1091,1387164214594281513),(1092,9335065928322052685958),(1094,228704928907344),(1095,138548934582325),(1100,1085493419378909320),(1103,1878056573977665577),(1107,1117012568181407864),(1122,1878060425221546020),(1138,887298197302730884),(1155,138551283908638),(1156,138000387637410),(1164,46732801343517),(1166,1116976830361927800),(1177,76169115852790163351765140),(1186,77380144857964065217847501),(1197,9445872513899875238061),(1208,77380587633869427754893516),(1210,633901773527709959895014596805),(1212,77380587588826834210037908),(1214,68915560930593838860394628),(1216,8633904986695585251478),(1218,25300549692),(1220,1116972980930379896),(1222,13134550210374026240036),(1258,626473226892776360600414953525),(1259,67708074096648892068446366),(1260,8633913990596103823522),(1261,2892057),(1262,828761848849604741),(1263,104465954152598),(1264,196271215050844),(1265,936857587298934920),(1266,3023205),(1267,1265563178176659478),(1268,3468379737509561810952),(1269,3579060201952221798408),(1270,1387155418501259289),(1271,118211594543302),(1272,3383639),(1273,3416445),(1274,209463475404880),(1275,194072191795292),(1276,563009333559541852),(1277,563005485268844621),(1278,140754468847806),(1279,131401304367238),(1280,130857454428326),(1281,140753462083795),(1282,544759509646406076895413289100),(1283,1044961022799618212),(1284,66497856775239681491239059),(1285,9445872506202152935572),(1286,140754468831452),(1287,6936791021115222950025),(1288,56826191963905616159858828),(1289,123709488226454),(1290,117112082432133),(1291,117112082702469),(1292,138003004956805),(1293,37783101313563760603562032),(1294,1387141674135953433),(1295,169328347684889),(1296,8301863582922177691784),(1297,990909030104211609),(1298,153940822007830),(1299,262472003637517751443241058334),(1300,140754468700348),(1301,2892119),(1302,1139534415548293293),(1303,9298285049410932687038),(1304,16980582632),(1305,2072825),(1306,139103254282336),(1307,123153624793184),(1308,169882935853116),(1309,7932847631706153353351),(1310,101166211129494),(1311,140754199969961),(1312,101167016435862),(1313,3416405),(1314,187473242865756),(1315,1062975421309026473),(1316,127558517047465),(1317,127558517186729),(1318,127558517186726),(1319,1017897084441133080),(1320,2892097),(1321,176478126587984),(1322,860234262098911257),(1323,279252317176627220),(1324,14430126230),(1325,3449173),(1326,194067829268500),(1327,120960574963917),(1328,140754468831420),(1329,123709487759495),(1330,139103322210492),(1331,140754200436920),(1332,689132662241525788),(1333,120960574922900),(1334,1153054010859290784),(1335,61151627840759840220177423281523654704),(1336,16711614633),(1337,959375034605666356),(1338,2150158270771006118241827568320546),(1339,828760199313670279),(1340,968383332164452484),(1341,6936804533563641110676),(1342,120960709206164),(1343,104465953898643),(1344,9445872513899069612189),(1346,21476401200),(1347,1139527817807241364),(1348,4169419057209629024276),(1349,6198831174628346757150),(1350,103366442524820),(1351,101715093651496),(1352,127557107761288),(1353,1053947328648847525),(1354,3416373),(1355,9445872508949925167261),(1356,4612122915425703338015),(1357,2793781),(1358,187470289600532),(1359,3837377677627759034388),(1360,436895898468261917),(1361,118211594076295),(1362,990909029164490899),(1363,117111746961555),(1364,8855464059666629992472),(1365,7342632896587443126404),(1366,130857454583977),(1367,1139511872942481556),(1368,128655679652002),(1369,89464680070535919931039782),(1370,20737130544),(1371,936862535100989575),(1372,3514709),(1373,1044936279962443912),(1374,1153060607593250925),(1375,3449209),(1376,828761848581095557),(1377,8301741982433502462088),(1378,116010826121366),(1379,9335052421375286984858),(1380,14905446625006743552034),(1381,139103322153148),(1382,1153045213624918169),(1383,8855464075059792781364),(1384,594281343343683199175385809032),(1385,72544109294883201950548104),(1386,8855265910630821003400),(1387,9224371956933029240979),(1388,77380587593332631719485609),(1389,85838345315539249942134796),(1390,12349366422),(1391,4612194980716322660377),(1392,68725181423645),(1393,563003283292266521),(1394,14020088508101866258492),(1395,1711436584387575837),(1396,117111746961556),(1397,176475643224084),(1398,1531277205324603421),(1399,68725651185700),(1400,21476286524),(1401,9187433413538822389784),(1402,136901613223960),(1403,1157549364015153330),(1404,1053940730773733538),(1405,3121473),(1406,2793769),(1407,2531625),(1408,4169419057209629024294),(1409,6789122481387425824901),(1410,954842291477291049),(1411,2629929),(1412,32988905996308),(1413,1044961022799683748),(1414,1711436585461653564),(1415,16712007861),(1416,4612172464368527114300),(1417,1387177410411536409),(1418,1711436585461653596),(1419,13540387581146570522690),(1420,117112082825309),(1421,140754468847838),(1424,623994323983129723818510745796),(1425,623994324093810174514053849224),(1426,9335106447525834768546),(1427,3449129),(1428,279807093712985176152765308945),(1429,13614165527149926465572),(1430,208923115102268),(1431,229256563753020),(1433,563003285909930044),(1434,5111761502069798697521240633606277),(1435,169333179719716),(1436,229256563884092),(1437,262473514794756239832709087236),(1438,136901345706132),(1439,194069977014340),(1440,1139531116677685405),(1441,9335097462319832735940),(1442,828761849185075261),(1443,9335106447525364908189),(1444,229254349103172),(1445,122060220833942),(1446,562996687229329433),(1447,137454121795771),(1448,563003285439946777),(1449,563003286044246076),(1450,169333179719700),(1451,563000536660877337),(1452,34088887427092),(1453,8560320698775009263749),(1454,563003286044246069),(1455,9445818464106941382829),(1456,176473294159880),(1457,5192920853161189796119410466488524),(1458,154485410668564),(1459,176480005750844),(1460,68726724927536),(1461,1711436585461317677),(1462,208915598770229),(1463,563012082606710825),(1464,1585329197751713809),(1465,810733700538114069),(1466,3121493),(1467,563000536660934676),(1468,14647012050793696116740),(1469,68725651185684),(1470,137454121820307),(1471,563012083076472873),(1472,208923115102300),(1473,67102393593621030745907350),(1474,1261030437330010129),(1475,1531292599292960836),(1476,1711436584052170821),(1477,21476286526),(1478,103366442524836),(1479,1387155418031357977),(1481,3547445),(1482,1031427681110368429),(1483,154487558414356),(1484,436900847076155412),(1485,436899747094724628),(1486,137454927200319),(1487,14610298737421724516418),(1488,8633927506343123763357),(1489,1445724207111176252),(1490,3023201),(1491,34156139369260889183748144),(1492,141303955292272),(1493,990912328638914717),(1494,2531609),(1495,10920981453922841731110),(1496,2924841),(1497,828761849185280148),(1498,136901815607460),(1499,28186230832),(1500,136901949825174),(1501,9335097462319832473764),(1502,102767254987942251570307092),(1503,137454927200415),(1504,14351864145614343290884),(1505,67102393472023290916814995),(1506,22884614192),(1507,1531277205324406804),(1508,209460522156052),(1509,2433305),(1510,1261037034399662085),(1511,270245116378267668),(1512,3579091736498750930966),(1513,1261037034399776787),(1514,1031445275242299525),(1515,63475173286816934754680979),(1516,64383048328718116948459667),(1517,959354142341644435),(1518,77379886531457549583270047),(1519,563012082002788393),(1520,563003286044188725),(1521,235299515310100),(1522,7674552683927042113669),(1523,187475121897532),(1524,175925887311889),(1525,562996686692261908),(1526,4612194980714175078438),(1527,136904768397465),(1528,76169374120719644240347284),(1529,140754200363189),(1530,8302034753246746697888),(1531,9445818464106941358256),(1532,963859941059395735),(1533,1531292598487392285),(1534,1531292598487195673),(1535,62870636662092569238446216),(1536,127558718374054),(1537,136904567210150),(1538,963857191877664901),(1539,66497856833787026402869393),(1540,1076488966285656226),(1541,123709756727494),(1542,118210788769939),(1543,14430027923),(1544,1117010915222388856),(1545,1153058958661370015),(1547,16711983288),(1548,8412562077158187901096),(1550,109413756452999),(1551,828761847171096613),(1552,130857454837926),(1553,2039992),(1554,6789217068524942598277),(1555,11363757328497979400212),(1556,1153045214430601376),(1557,1153060607928934560),(1558,828750302903738501),(1559,16175112361),(1560,828750302635278469),(1561,139104395968702),(1562,104465954128047),(1563,75564874335441879278280861),(1564,1603389776219381796),(1565,846777897163235461),(1566,9445872513900143747260),(1567,1044959369505087623),(1568,959382182505652377),(1569,140753462124734),(1570,1022420481855627428),(1571,968391031027835033),(1572,123709488152726),(1573,132506520699046),(1574,1080989263015518249),(1575,101167016362119),(1576,67102393539577835217404049),(1577,7674638256169192398983),(1578,1135011021691650204),(1579,8449437547608159715461),(1580,140754267127919),(1581,1076464776895676591),(1582,1153060605177249967),(1583,101167217893526),(1584,127557308579975),(1585,131951059410985),(1586,1445724207446794300),(1587,8633904988344852693142),(1589,71939277558301698171330705),(1590,77380587561783793217347746),(1592,855785096216764551),(1593,1139534415078768788),(1595,130857454837958),(1596,959382179284066437),(1597,37783101282031964128772144),(1598,25300549680),(1599,9445818455308029493410),(1600,140754267390015),(1601,12148007065),(1602,125355601207437),(1603,2039977),(1604,8855464092651978825812),(1605,98966516506685),(1606,1153054010859290831),(1607,77380587588826834210037970),(1608,1085496165406154888),(1609,132503165018278),(1611,1878069771674361916),(1612,32988905996324),(1614,6936804533563976491141),(1615,1747442840008957956),(1616,563012082606768169),(1617,1531277205324406809),(1618,34156139369260889183723568),(1619,990910129817165981),(1620,140754468716734),(1622,123314603042287727034376258),(1623,64079746868077093224218708),(1624,1139540462862303411),(1626,111225344864159682825683021),(1627,1585320401323122719),(1628,1878069771674361948),(1629,990909030104211613),(1630,1139527817807437981),(1631,75564874335441879479607453),(1632,175929444237353),(1633,175934544945193),(1634,1657386792460812336),(1635,1333122667527872547),(1636,2515281252579394438835855339831324),(1639,2515288693821595319438654726225964),(1640,122060220809366),(1641,544992732738035747),(1643,1117018059497611305),(1644,1531277205727518788),(1645,122060489285782),(1646,1153060607257723039),(1647,1585320401255964703),(1649,1261054626988498963),(1651,1080994217999442092),(1652,995348850271756308),(1653,9150589481488167305336),(1659,122060220809375),(1660,14430126287),(1661,1603338648727035949),(1662,139102516822221),(1663,1585329197751697485),(1664,990909030104211589),(1666,1261030437732687879),(1667,1603406818918072355),(1668,13134644792564009181252),(1670,1585335794821406800),(1671,208924121587772),(1672,15385147569556574478372),(1674,1513271053555212304),(1675,103366241058964),(1677,1603372184301797477),(1680,277330608654923736974124138512),(1683,18858582120),(1684,139104396099806),(1688,139104194642110),(1689,1135025313731870844),(1691,208915598762076),(1697,208915598639163),(1698,1711436584656273485),(1699,1261054627659587589),(1702,1135029716073283614),(1703,1459212464192790532),(1704,1153054011328954544),(1705,130857454813399),(1706,16175087831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750553,get4 s2750553 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750553 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4a3f9ca431945 0x177437747f78e56 0x177652189f309f2 0x32a458d830717b9) (w 0x1b7c36442af855e 0x338c6a38b78900b 0x5c23e48139a0a 0x20ce35e8606902f)) (q (w 0x188c39586850e36 0x1c6c35e86049077 0x188c41d8685038e 0x2d9c1f8483b8e56) (w 0x23b637685be90b3 0x1a1c478c42d0c15 0x2c762da88fe9507 0x2902528ca510b7d))) (q (q (w 0x1c945304b1f830e 0x2e465e581949663 0x19443514bcb852a 0x63e3a0818e982b) (w 0x2e6260dc5530b7d 0x130c2e24c698aa6 0x31d62ad85be98df 0x325611d823706c1)) (q (w 0x65c64dc9db0b85 0x14ac36186089947 0x32ce2a98b489957 0x332e0a781510039) (w 0x1162666c84f0bc5 0x328222cc42b0866 0x5c41e4cd58776 0x182a670c9c50036)))) (q (q (q (w 0x3396218828d0e22 0x1702676c13d0801 0x285a677c6a3174a 0x10542274cf189ce) (w 0x2e8c1fb4cf389ae 0x33d61dc86591747 0x2e8a681cafb07ed 0x3416328855b0776)) (q (w 0x1132685c4310a51 0x4f46654d1380fe 0x2ede3a08bb69997 0x1fa2679c08b19e5) (w 0x2a4427247f38fe6 0xd42224d19889a 0x10942224d1d889a 0x348e1c380ba9a3f))) (q (q (w 0x303c291840515ed 0x349609e850c95ef 0x308a695c3a71941 0xd8a05dc0bb1a46) (w 0xe1c36b4c9d993a 0x34b62a68b309a47 0x22c20a84d7088d 0x10cc0c485289a5f)) (q (w 0x34e627784029a6b 0x28325b1c68b16c5 0x3b269dc66b0afa 0x30d269ec32b0196) (w 0x2e841b14d3f87c6 0xc4c4074d41829e 0x352e072896e9a93 0x197c20787fb10b9))))) (q (q (q (q (w 0x355e18c83f690bb 0xa1a6acc5970b85 0x356e31f843104fa 0x16fa6aec5ab0a45) (w 0x18943024d5f83f6 0x189c1024d618d0a 0x2afc2ee86d0840b 0x14022eec843108a)) (q (w 0x181a6b1c40b024a 0x359e3028d658c02 0x9b26b4c8491105 0x5041b14d6b882e) (w 0x35be26585d49adb 0x1b5a6b8c7330dad 0x7a405e4d738e5a 0x3bc16d8037091e))) (q (q (w 0x1994380403781d2 0x30fe02c8c3e83d3 0x254a6bac17b0a49 0x2e626bbc94d0c22) (w 0x2b142934d798aaa 0x1cac36d4d7b82f6 0x35f626286a28db7 0x2e9a6bfc0830805)) (q (w 0x17126c0c323098a 0x32b26c1c6a1174a 0x9442e28cdf0f4a 0x10646b54d858816) (w 0x2f043fa840e9ad7 0x27d64fa86f68feb 0x181a6c3c0b101e1 0x170a0e3c605038e)))) (q (q (q (w 0x17642f84d898b2a 0x36362ec85ee9b17 0xc1c62d4d8f8c3a 0x3646273852698b7) (w 0x300a6b5cd6b0a21 0x31c45dc4d938506 0x12e435b4bb98672 0x365632889f698e3)) (q (w 0x71a6cbc27306fd 0x11126ccc61d0bb2 0x139c2844d9b8862 0x367e20b85089b3b) (w 0x1aea6d0c5730e11 0x1ef41fb4da389ba 0x13742ea47bd8772 0x369e29784fa9b4b))) (q (q (w 0x1f426d4c5d90d91 0xfc28541d583aa 0x1c9436b4dab8a12 0x2c0e0468b029b5b) (w 0x64a6d7c55301c9 0x1a343904db1823e 0x36d626e85cc9b67 0x14426dbc6cb12e5)) (q (w 0x25ea6dcc14d0832 0x138c2e94dbb882e 0x36fe21686049b7b 0x18542f34dc18d1e) (w 0x3716342871a9b87 0x28125fac5a117e9 0x16943904dc7816e 0xfe26e5c68b1b93)))))) (q (q (q (q (q (w 0xd326e6c01b0022 0x91c6e14dcf8256 0xb8c1354dc387f6 0x374e04c81ae9ba3) (w 0x14326eac68f0c19 0x10c42254dd7882e 0x376e2c087069bb3 0x94a68fcd1d1a3d)) (q (w 0x1b7c5404ddd8f42 0x37862ec8b0a9bbf 0x29926f1c39514e1 0x2e4c42a4de58af6) (w 0x37a61c983629bcf 0x1b4a6f5c63b0fed 0x121c2864ded8c52 0x379c1a54def8a16))) (q (q (w 0x37ce44b86f29be3 0x1b4a6fac31d07e9 0x188c3694df78e5a 0x37ee30e86d29bf3) (w 0x37f629180630a49 0x2e4c5894dff89ce 0x380613f86089627 0x17c239bc7370da5)) (q (w 0x1842934e038cca 0x250c5b789589c0b 0x382610c85d09c0f 0x382e1fd812709f9) (w 0x33f2706c3b30699 0x50c5434e0f89ce 0x384e266844e9c23 0x380270ac4350895)))) (q (q (q (w 0x142a700c4350bb2 0x134c2e74e178aea 0x386e20b85109c33 0x13ac2854e1d8292) (w 0x25fc00b8dcc9c3f 0x388617c86b69b9b 0x375a711c2e70cf5 0x17642f94e2589d6)) (q (w 0x38a62cd8ac69c4f 0x1c82715c5a51b99 0x111a716c4a70952 0x10c43054e2f811e) (w 0x2dae1dc8b6a9c63 0x1b5a719c2e50cf5 0xed437b4e35872a 0x38e62778a589c6f))) (q (q (w 0x20c0d08e3b87f2 0x1cc46fc4e3d811e 0x136c05980f09c7f 0xabe39382ae9c83) (w 0x17da721c4170889 0x10b42264e45847e 0x392604181aa9c8f 0x29f2725c5950b7d)) (q (w 0x105c6ce4e4d8292 0x39461ea83809c9f 0x5ec6ec80831c75 0x38ec0478dd89c77) (w 0x13b42d585249c77 0x395636185ee9ca7 0x280a72bc33906f9 0x37442f74e598d0a))))) (q (q (q (q (w 0x113a6e8c6c30be6 0x1b2c4c34e5b89ba 0x25cc72fc38d1cbb 0x38ec6db4e619c76) (w 0x398e13e82a29c77 0x6c2732c1371c49 0x1b644c34e678106 0x6b271dce611c76)) (q (w 0x187c71d4e618446 0x39a60bd8db69c77 0x1314383864f0d45 0x8842d988a5074e) (w 0x19943938700914b 0x308c72e4e6b8dbe 0x1b6e31186da9cbb 0x1b4272ece5f1cb9))) (q (q (w 0x370c4278e5f90f6 0x261c4a18e6d8c2a 0xe141c6838912b2 0x15f45ae898a9cdf) (w 0x14242a385371b9a 0x149c4ac858d0956 0x5ec2738c470a4a 0x2962623ce5d12e6)) (q (w 0x2d1c4714e7182f6 0x15544c5864f0e0e 0x352c6d785e30a8e 0x25fc48d8a43109e) (w 0x39ce72f896f07f6 0x39d630a827d1285 0x2b141bd82ff1ce6 0x5ec73886bf0d8e)))) (q (q (q (w 0x25cc62382ff9cde 0x311e71d897b1cba 0x311c72ecc23130d 0x311e71d897b1cde) (w 0xe346238d7312ed 0x5ec2188c489c77 0x25dc36589731ce7 0x311e71d8987188e)) (q (w 0xed46e182471be1 0x15cc2844df19286 0x39de3948a0c9c77 0x9f41be4e798ae6) (w 0x39f60a483649cf7 0x39fe01a803f035d 0x25ca740c417188d 0x397672e86cb0f56))) (q (q (w 0x39741c283891c0d 0x261a703ce8112f6 0xe341c489591be2 0x1b6c4c34df1870a) (w 0x37c470389831cda 0x39b631e86d89cbb 0xa7c1ea830d07dd 0x179c11f827d06fe)) (q (w 0x221443d87f1109e 0xdf2741c3fb0da2 0x10645558a490d8a 0x261c3138e831cea) (w 0x246c72e89431cda 0x37c47038983188e 0x5245d98c669c0f 0x381c4ac83391cbb))))))) (q (q (q (q (q (q (w 0x381e6f8897f1236 0xeec4ac8a691519 0x381c1d384f5076a 0x3a044bd4a8d9be2) (w 0x16747154a8d951a 0x1ca4506871f0912 0xb9455885730dbe 0x15cc3948a65141a)) (q (w 0x262c623897f1236 0x9f41bf4df1951a 0x370c4a183891c0f 0x213c623841712f6) (w 0x25ea6e1c6d110f6 0x1c1c32786730bc6 0xf5455883f1074e 0xfec4bf891b1b86))) (q (q (w 0x21ec42788850fe2 0x2a344c586df0da2 0x16342928db69b87 0x370c2a385030b7e) (w 0x25dc4418849188e 0x3972281c6d11be2 0x140c4ac8339070a 0x36b2281c97f1236)) (q (w 0x262c2818987071a 0x2aac3044503951a 0x18541be89430d8a 0x105c20c897b1cea) (w 0x311c48d86d9130e 0x36ea4bfc5030c1e 0xe244c389430c2a 0x311c281897f071a)))) (q (q (q (w 0x140c20c88e48a07 0x2082281cc471236 0x10c46db497f8c6a 0x25ca546cc23130e) (w 0xa0c1fc86cb1c72 0x23942ec8a8d0c12 0x308c4c38c471236 0x6c2546cc470836)) (q (w 0x187c5464dbb8132 0xbfc6248976951b 0x1b2c4b9817b0862 0x25ec61189870a06) (w 0x2a3673782ff951a 0x37320dfc5a5037d 0x2fd42e784ed0902 0x311c62485a310fa))) (q (q (w 0x88c27c85471b6e 0x290c27e812b11c6 0x25bc73483fb10f6 0x261c4bb86d10a06) (w 0xbfc1c28959071a 0x370e3d4827497eb 0x1b2c4b98e3d0355 0x39ac4c1831f114a)) (q (w 0x246c36f841b11ca 0x21b41c48943188e 0x151c27e810f1102 0x2bb447183fb09f2) (w 0x36bc4c5838512b2 0x261c368887b1486 0x25bc5fa82ff071a 0x140e546897b0a06))))) (q (q (q (q (w 0xfe2170c2e104d5 0x10c46258c0f0506 0x25ec20d86171306 0xe244a185030c2a) (w 0x311c17f838d130e 0xbfc1c689871b6e 0xfe61f3838085ff 0x1b42281c38306c5)) (q (w 0x24415148a58c22 0xed41f848e38c5a 0x2a3604584469237 0x1cbc22e84d116c5) (w 0x4400d883696c7 0x32fa5fac997002e 0x24245d08c4787c2 0x312e198832b0586))) (q (q (w 0x32fe09a8145106d 0x14a4292843b1a71 0x97c19d83609a73 0xfc28384249b6f) (w 0x15545228aec884b 0x28fe1c58a3e948b 0x31aa6e6c5d91491 0x6c4254c6b899e)) (q (w 0x37c64688011002e 0x38a62b384ed1c51 0x38ae35f87291825 0x38f626584d3002d) (w 0xb0a72ecab113f9 0x1c1438082e50742 0x27140088ce09cd3 0x39b62bf856d19c3)))) (q (q (q (w 0x39be01e80310539 0x2eca6aec4ed1ab9 0xcb41504e75828a 0x3002044c08904b2) (w 0x3a063078c4d0862 0x3732741c17b0a51 0x15c452f4dcd8c42 0x2cde1198b3694bf)) (q (w 0x2442742c28f1221 0xc8c18f889d0126 0x18dc5938e849d0f 0x34141fb892b0fd6) (w 0x341611982350776 0x38c351847f0151 0x1edc3dc876f10e6 0x2cda071c2ab000a))) (q (q (w 0xaae48a83b5156a 0xed4097447f97de 0x1fb43b483f70eee 0x131414787b501c6) (w 0x88404c889d1222 0x11fc3078d0511b6 0x1c0028235035a 0x24f40c6810f0466)) (q (w 0x2cda002ce8700d2 0x2454488828f15fe 0x8cc11a8393072a 0x24d40348e87000a) (w 0x16392893d0e56 0x1e0d783930555 0xc7c4888395035d 0x24d449e8005000e)))))) (q (q (q (q (q (w 0x16087872b0e4a 0x16002872d124d 0x131414787b31b11 0x21c046889d1222) (w 0x8cc11a816f0fca 0x5cc47c805700d2 0x38e0bd8922800f 0x249c3958935000e)) (q (w 0x1cac49a40078e5a 0x1e0038e870557 0x156c37b86970b81 0xc8c44e822111b6) (w 0x1cac49389350b2a 0x1fa444b83f70e5a 0x1f4454a8b931092 0x1c9449e8b37076a))) (q (q (w 0x1c0d9817b1246 0x1e0b988f9071a 0x37a44958d2b1221 0xce43f2826904ba) (w 0xaac0bb816f167a 0x1c9449e8007122a 0x331a002c10f000a 0xeec5a94007863e)) (q (w 0x9f41bc42ab8ab6 0x1a5e213851888ff 0x39ba35cc6b90325 0xe1c611476f85b2) (w 0x19444f08d068eef 0x5ec29347b39256 0x278604187e491f3 0x24e253bc18914ed)))) (q (q (q (w 0x24d255ac7770d96 0x1ee4663831f0c4a 0x24e430786d1110a 0x334e18f8cd295ff) (w 0x3a0a57fc77715fd 0x18b44884d058b46 0x1b2c0714aff95fe 0x37a636889389a57)) (q (w 0x39be427864f1a0d 0x3a1609a81450fc9 0xe0c743c3391cf5 0x97401882a29d13) (w 0xa8c12b8ab09d17 0xddc74587e500ae 0xe0c57f892f0462 0xce4744847f01fa))) (q (q (w 0x2b043f24e8b8706 0x29dc745837d0302 0x248c13e83390706 0xa046104a77956a) (w 0x3a2e69381929843 0x17643658d551245 0x185c49a86151256 0x24e453b8e8d9222)) (q (w 0xa0c7424e8f8eee 0x3a161c2833906fa 0xf547428b4507e1 0x22143f8833913be) (w 0x3a3c3bb89390da2 0x1ddc49c8d2b070a 0x34ae2ec8d54968b 0x29dc488831f126a))))) (q (q (q (q (w 0x3a4626f844e9d0b 0x2ec2f38927080e 0x2ad44918e851256 0x2d1445d8075113a) (w 0x213c663829300d2 0x1b44442887b0f72 0x1ddc49c8233046a 0x3a3c53b891115fe)) (q (w 0x29de03a8196913b 0xd9255ac617000d 0x6c3f24aff8d8e 0x2eea5a2c011002e) (w 0x139c6eb4e8584ca 0x3a4e3618b0a9d1f 0x24d274ac68513f9 0xe9c3834e97956a))) (q (q (w 0x16cc2a3864f1d33 0xc8c26285c50d46 0x1e00389109d37 0x308a74ec5d91aa5) (w 0x1afc29543918722 0x1cb436a4e9f8e46 0x3a8e2a984fa9d43 0x612752c4b1002d)) (q (w 0x1944683418589d6 0x2a5459b4ea79256 0x24d2754c89d122a 0x3aae4958d070ca2) (w 0x3ab630786370c7a 0x3abe44e8b371229 0x3a9a758c4170a1d 0x3aaa753c92b0c22)))) (q (q (q (w 0x1822755c6270c42 0x24d2759c27f086a 0x3ad63078cc10fee 0xc7c75bcdeb1269) (w 0x3ad675a8eb9998e 0x359a75dc4850bdd 0xe2c36c4ebd8d0a 0x3b061d38abc9d7f)) (q (w 0x3b0e24882e70cf1 0x33fa762c0990351 0x1445d4ec78aa2 0x24541198749069e) (w 0x160446d4005913a 0x3b261d383b30e0a 0x2452765c5810e09 0x2ffa764c89d1d92))) (q (q (w 0x2640d54ecd864e 0x3b4625385d69d9f 0x3b4e49586111a0d 0x170a76ac33f186d) (w 0x19e276bc58d0972 0x39bc5984ed985ba 0x2ebc1d3893d0f62 0x24ac4888b0117da)) (q (w 0x8d4307861d0c56 0x1b6c49a889d122a 0x24e436c86cb1272 0x1fa475a4bed8d96) (w 0x2cdc3e78a950f6a 0x244444e8915076a 0x1b2c49c8bed0716 0x2c046fd892a9cdf)))))))) (q (q (q (q (q (q (q (w 0x244444e8915046a 0x24f43928bed0716 0x2c0636589391cde 0x1d2475aca9b09f5) (w 0x1c1448f8547024e 0x1c9458083a71d92 0x2454737893d0dbe 0x2fb41c688bb113a)) (q (w 0x24e475b86cb1272 0x188c75e4b018d96 0x1fde31e87f68c47 0x160449e86350f65) (w 0x47c28588db0a8e 0x24d444e8915021e 0x2c0449184e71bd6 0x8cc369834f0c1e))) (q (q (w 0x24f4392889d122a 0x1ed475c47b39d5e 0x300a3d9c7b30f9e 0x24ac3d5843106e6) (w 0x1ecc30786130db2 0x37ac49a8b011246 0x2fb675f89108f67 0x379c7564c038f66)) (q (w 0x28fc392893d1d5e 0x1ece3d989111806 0x1ecc45d87251c69 0x1ed43e7834a9807) (w 0x244418f83b3198e 0x8cc70888db1806 0x37ac49a889d122a 0x22ec580892309ce)))) (q (q (q (w 0x24f2601c60f0f66 0x39be6018de79d5e 0x1f3c4298ead000d 0x24d475487b11cde) (w 0x300c49e860f1bd6 0x1e3d988bb1042 0x303c225841b0fc9 0x183c03484311b26)) (q (w 0x2ebc663828f1256 0x24541198235063e 0x24d45808923113a 0x1ece3e787b51bd6) (w 0x1ecc488864117da 0x1c002891e8f67 0x1d2448a40058f66 0x1ecc003891f113a))) (q (q (w 0x213c31a8d06800f 0xe9c59887b10c9e 0x244418f834b198e 0x37ac49a82331c6a) (w 0x183c3d9889d122a 0x1e00388bb000a 0x24540038b371279 0x1b4a003c7b3113a)) (q (w 0x2d12002c007000a 0x17645254007925e 0x106c047844a8f67 0x2cde0b88e389663) (w 0x14a454884ed1d49 0x1f940bc8c3f14b2 0x10c43028b31166e 0x2c04491892f0bb2))))) (q (q (q (q (w 0x26414989108fcb 0x8d6119823500d2 0x1a071cb0101c5 0x296429484ed094e) (w 0x8d42268a9101c6 0x2c0449184310f72 0x112c04789e081c7 0x38c42a85e7080e)) (q (w 0x24ac3088431166e 0x2c0449182330fca 0x37a211ac0051272 0x8d449a4293800a) (w 0x39a42418006846b 0x16ac5af83e50b62 0x1a1474a8e5d0e36 0x248c49782310dbe))) (q (q (w 0x247a003c2351602 0xd2c3a483a71d96 0x8d644e89150466 0x24d433686851cb9) (w 0x24bc118864f1da6 0x30823f2c0051272 0x1f945a389e18d22 0x16043f2c7010e0a)) (q (w 0x1f3c429892f0462 0x1c45d86df046a 0x24bc11887e49663 0x245409384fb0a8e) (w 0x2ae4598891f113a 0x8d43e788530fa2 0x8c600388bb0dbe 0x185449a8d5b1221)))) (q (q (q (w 0x24e458089230c22 0xecc1f84235800a 0x168c65483d50fcb 0x47c1a78a950fd2) (w 0x1c45d823111b6 0x248c119889d122a 0x1eac48f492f9602 0x249c0c9815b15da)) (q (w 0x1f443c48ab9125e 0x8c446d811f069e 0x248c11980071176 0x1e44e89151602) (w 0x8c654a887b0525 0x2442149c62d000d 0x1449c829319a6 0xa4e00389350c1e))) (q (q (w 0x1752497c58114f9 0x1a598c22709c6 0x1e49e82930c4a 0x1b4411a8d2b1255) (w 0x1449c8b011246 0x1c7578a9510f6 0x244430787b28527 0x21ec55a8ea70da2)) (q (w 0x1f3c54a87b510a6 0x24d458089231d5e 0x1449c80070526 0xe2413e8ac4800f) (w 0xa4e580892302f6 0x21ec368860f1495 0xa4c45d8749152a 0x245436184e7123e)))))) (q (q (q (q (q (w 0x24e45808923113a 0x1ecc4954293800a 0x21ec368860f046a 0x2c044918749152a) (w 0x227448a80051272 0x214e3078ce4846b 0x1c00289390da2 0x1a495cb011246)) (q (w 0x214e580892310a6 0x2a1c49e8eab19c9 0x43c08f88db10a6 0x21ec5c9884f069e) (w 0x8cc13e892b110a 0xa4c5808923000e 0x8d448f889d122a 0x149438a8e06846b))) (q (q (w 0x8d445d817b0712 0x1c58089230526 0x1c3948de6846b 0x1f3c3da8ab48527) (w 0x1c3978293126a 0x1449c82351222 0x24e411a8e8c800f 0x8c61188293800a)) (q (w 0x1ee407186251d2d 0x24e414986d1110a 0x38e11a8911000a 0x341c2c688ed1279) (w 0x139c6eb828d150e 0x1d2408f891f11b6 0x2c0449180e31176 0x43c1a58007124e)))) (q (q (q (w 0x213c1198231069e 0x1b44441884910f6 0x245400289390526 0xbfc4614005913a) (w 0x38e2488e22800f 0x2ee2118c4870849 0x382c0034233870e 0xa4e3938e94846b)) (q (w 0x2b0217fc149197d 0x1cbc64644258706 0x1ece31087b28e93 0x34b20c2c0190309) (w 0x119c5b148538dbe 0x2276005897c88cf 0x333a45dc729191d 0xc6c67a48c38c86))) (q (q (w 0x214e392885291b7 0x1f6244ec0851139 0x11c46a247d988e2 0x24462ae80f891db) (w 0x24564aa80971165 0x247e4aa80851311 0x116a491c0fd1819 0x205a493c5490aa2)) (q (w 0x3b0c0f948178036 0x24d6127834e9257 0x2c6a3fac0050fe9 0x1cbc6de49398e52) (w 0x25f61c586d4927b 0xe9c27d8a9b06a5 0x292e38087030a8e 0x1bea55ac4890e11))))) (q (q (q (q (w 0xe3c6b646fb9376 0x4c00581589583 0x2d160a88cec9603 0x13b42954b638a16) (w 0x15745c484f89773 0x1a0a5f6c9f31486 0x1dd409742f185e2 0x182a097c0051782)) (q (w 0x1c2c3644c038d22 0x32363488722981b 0x3022515ca2b0a31 0x323e3068c098c92) (w 0x174a65fced10ba1 0x230a663c4d90af2 0x333e34d86a1059a 0x302a281c3390a05))) (q (q (w 0x10645464c0b8862 0x200e4018428951b 0x1c02669c7290ecd 0x143a672c9710ce6) (w 0x58c0ca4ced8d86 0x170c23885be99eb 0x6de00281b688e3 0x225e0c0051781)) (q (w 0x143a54009800a 0x2de60028b788e97 0x2b223a3c0050e8d 0x140614ac9800a) (w 0x1f1600287c48187 0x1d123dfc0050f7d 0x143ab4745800a 0xad600282b48eaf)))) (q (q (q (w 0x29d23bec0050ef9 0x143c64a75800a 0x33260028cc88f1b 0x208a409c0051025) (w 0x12e435d4005800a 0x18dc75f4823861a 0x4cc09f89888c6f 0x34b66f089a09a0f)) (q (w 0x8026a2c61f1d39 0x29d26b6c0f501ee 0xdf218ccd210632 0xe346114d939402) (w 0x9f431086069b7b 0xdcc3054de18bb2 0x25226f3c7ab0862 0x308a6f4c9a1048e))) (q (q (w 0x1ad26f3c6291bce 0x1d72703c2e305ae 0x382e03c875d9782 0x388e2c785491731) (w 0x6c008801710ad 0x13543584e359362 0x6042924e398cd6 0x82c0f94e6f89de)) (q (w 0x121c55a420b83e2 0x3a362418446956b 0x10446f78dab0062 0xa94019829e9d2b) (w 0x3a7636087009d2f 0x3a9617382e503e5 0x317a4ecc23913b1 0x5ec5a54ea7870a))))))) (q (q (q (q (q (q (w 0x3aae13385f69d53 0x1822756c3831719 0x4ba757c27f0876 0x163c5cf40f581ea) (w 0x9dc57c412f8b26 0x315a57cc37f06f6 0x1c8a62bc145070a 0xecc6e74eb79562)) (q (w 0x10640a385109b9f 0x1f4e3e988849d73 0x181275ec61b0c0d 0x10a275fc60700ca) (w 0x6ca3ffcb9f0ffe 0x17ba764c1b101fa 0x3b2e3258647082e 0x6ca768c65914e9))) (q (q (w 0x1d2c4014ed3828e 0x3b6e36589a49007 0x3b76324864b1aa6 0x6ba0d4c13f0351) (w 0x100276fc171026e 0x272207fc03f01fe 0x31f43684ee18d96 0x3b8e2738e3a98fb)) (q (w 0x3b962b984e71b55 0xdfa510c1731441 0x1c8a773c38902e6 0x3ba6324864d0b46) (w 0x1f12775c72512f9 0xf4a776c3a90762 0x3bbe1b083650282 0x3262778c0950899)))) (q (q (q (w 0xee453a4ef3848e 0xf540ad83809deb 0x1de3ae80769def 0x353c3aec54f0ddd) (w 0x3be61f38c129a9f 0x38120bac1750a51 0x1f144334e0580ca 0x3bf61a383f69df7)) (q (w 0x29d236bc38d0dad 0xe2c4a84eff85de 0x2734587896716de 0x1cac4e286d91462) (w 0x3b2c4cb4f018da6 0x26ec587896716a2 0x273439689b11e02 0x1b4c41088d11462))) (q (q (w 0x259e11f835291a3 0x23424cbc1270f95 0x29441fb48d18c52 0x19543298a749377) (w 0x27361d3834c8cab 0x29461218317052d 0x27243258d551db5 0x2f62325c9c511a2)) (q (w 0x2716275834102fa 0x173a5ecc39d0ef9 0xc7c3514ecb89be 0x3c0618f83ee9db7) (w 0x2692770c8d11dc1 0x26c41ea8ee11dd2 0x1b4444287f107ea 0x23444e4864b0c2e))))) (q (q (q (q (w 0x192c4a8831f12a2 0x19243268b9c934b 0x14bc37749b18b1a 0xfdc2a38e98973b) (w 0x1fc4323864d0b7e 0x1b444418849110a 0x27244d289510c2e 0x1c72323c64b11a2)) (q (w 0x1a54324864d0e72 0x192c46889a50b76 0x32b2323c64707aa 0x19262df85c30a96) (w 0x19360af81650e95 0x22143f8864707e9 0x27244a886170da2 0xfd44d8864b11a2))) (q (q (w 0x185c36888850fe2 0x192c46889c912a2 0x26961d786f08c8f 0x192c4a8831f0c8d) (w 0x192e3168edc8c8f 0x191a4a8ccad0b85 0x191e46889c90c96 0x2f52325c7390e35)) (q (w 0x10fc2fb48d1829a 0x9cc5d749b18882 0x2f5604681a89393 0x249a637c55718dd) (w 0x26143684e998976 0x3b760a381ae930b 0x12f66a484bd14e9 0x2f5a770c2d10d45)))) (q (q (q (w 0x4b45bc4bd78682 0x128424c86a09dd3 0x334e2d48cd29e07 0x1a8a782c7291951) (w 0x2362783c9110cae 0x1d8c03c4f0987f2 0x3c2e32e86f08ec7 0x249a786c075052d)) (q (w 0x290447e4f0f8c9a 0x3c4e3218b6c9e23 0x3c5612383b306a5 0x9361d8824d06a5) (w 0x377a785c3b91e15 0x22dc46b8ddf8e52 0x240a78bc8c11196 0x8e46334f199906))) (q (q (w 0x191c1c2833906fa 0x189426e84449e37 0x3c7e3c683ec9e3b 0x2ecc141813510ad) (w 0xce478d837d1cea 0x18942224f1b870a 0x3c8e04188389e43 0x2abe0a08385155d)) (q (w 0xa42792c38506f9 0xeb43784f2784aa 0x3ca618f8cc48de3 0xe02795cdc30f7d) (w 0x320c4854f2d8d8a 0x3cc63a589269e5f 0x235a799c2830c11 0xce47924f35870a)))))) (q (q (q (q (q (w 0x3ce631282869e6f 0x3cee12083b106a5 0x19a79ec6730be9 0x1a1463b4f3f818e) (w 0x88c5364f418c36 0x15742a78b9e9e87 0x3d1e1d7834a9e8b 0x3d261eb83d90f7d)) (q (w 0x13ec27e84770fe9 0x84c25a87229e97 0x17d401c82e09e9b 0x8ec11c837885c3) (w 0x3d46342871c9e9f 0x3af62ec86851d79 0x3d4e20787fb0f45 0x232a7aac1771071))) (q (q (w 0x1af42f74f199e32 0x3d6634889389eaf 0x9aa7adc61b0bdd 0x17647ad4f5d8ce6) (w 0xb0e32382c29ebf 0x2d1a59ac6471669 0x191c5d04b478c8e 0x2c863238b209743)) (q (w 0x2a4a29fc6470a7d 0x191c5584a938c8e 0x2c963238b249563 0x31b25eec64717b9) (w 0x191c6334c6d8c8e 0x2606323898098cf 0x42648c6471921 0x191c00b40118c8e)))) (q (q (q (w 0x6e323801a802f 0xaba355c6470d55 0x191c6a042af8c8e 0x116632384589a83) (w 0x3972734c6471cd1 0x191c6254e5d8c8e 0x38f63238e3c9897 0x3ada40bc647102d)) (q (w 0x191c4ec4eb78c8e 0x191e3238af893b3 0x24da57ccd371395 0x3d8611c892d1d7a) (w 0x1a6c34183110d45 0x3c6678c89608623 0xdfa7b1c01110b5 0x5a407a4f658306))) (q (q (w 0xbbc79540f5800e 0x307e60f86f69e57 0x19e262dcc5b1d6d 0x74c38384911d4a) (w 0x6c41c4f6783e6 0xf2c36f8f669ed3 0x3dae31684449ecf 0x344437b82cf04a1)) (q (w 0x396a7b6c9f30ca2 0x17327b7c0990c7e 0x18fc26e8e5b0462 0x64603481909ee3) (w 0x3d8e00d80171ec5 0x3dce11d823706c9 0x1c7a43ac40710e9 0x5cc1f38a410d82))))) (q (q (q (q (w 0x4400d882e9eeb 0x36ce1f48db29eef 0x3de645c812711f9 0x3da2713c6211c4d) (w 0x2b227b4c011002e 0x237a7bdc3a90762 0x49c4b04f7d8776 0x1a345924f7f9196)) (q (w 0x316e36f8c5a9f03 0x3e0e469812712d1 0x2dcc45b812b1181 0x2c4059867896e7) (w 0x32327c2c1f30e0e 0x2a2c46f4c8d87d2 0x2ecc62d8b249517 0x316e19c85031ee6))) (q (q (w 0xf945588ba114f5 0x3c9613d8f2494f7 0x8345a3832701cd 0x39e05581ed03e6) (w 0x8363948b471451 0x1c7c7c3c3e51cd1 0x3e2e3948f898dbe 0x215a7c6c3d714e9)) (q (w 0xb0a7c7c133027e 0x18fc1508329065e 0x2c40e182c29f23 0x70e5a381f303de) (w 0xb0a7c9c25f1d59 0x374a1eec3e307ba 0x16e27b8c0991ee2 0x3e5665489fd0962)))) (q (q (q (w 0x2832323cab10c8d 0x3ab27cbc7270cda 0x9f451e4f9984ae 0x3e7616f87089f37) (w 0x11227cfc62d089d 0xc345424fa1890a 0x3e9633b87069f47 0x28327d3c0570539)) (q (w 0x3ea6394857b1d4a 0x189c342832f0d65 0x3dde00b8f768c4f 0x18b473d86c51491) (w 0x3eb63168a489f57 0xb0a7b2c27b1ec9 0x4943a54faf874a 0x10147d64fb1822a))) (q (q (w 0xf745c182c29f67 0x3eae5558faa9f6b 0x3b3a7dbc2e30585 0xb3c1294ecf8446) (w 0x3e2a7dcc34f069a 0x3ea43234fbb8af6 0x15841de86f49f53 0xce449946f597f6)) (q (w 0x245c59e893a9267 0x5f44c44b3d846e 0x48446a4fbd8306 0x18ac7504fbf91ea) (w 0x9dc5d085029d43 0x140e19c8a7b06f2 0x2e8413b83e506f1 0x3a86750896a9f83))))))))) (q (q (q (q (q (q (q (q (w 0x140c7504fc38d96 0x10a750c6cb167a 0x3f1e2fb8fc581c6 0x23f47e4c3e708fd) (w 0xbf416b82c29f97 0x19040488e970546 0xd0442d833f06ea 0x3f365d286a09d2f)) (q (w 0x1b043918e971f35 0x23f41f38f651f96 0x140c4b589610b2a 0x16343658b3d1d42) (w 0x3a8616c8ab09d2f 0x9f47e5c379053a 0x316c13e89329f9f 0x25aa499c58d021e))) (q (q (w 0x3b9a62dc6cb1ae6 0x23f4773c3e704fa 0x2dcc62d89610b2a 0x24ce0878e971266) (w 0x316e47581211195 0x3a5e2698415088d 0x11fa7e8c91d18cd 0xce45d9847f9562)) (q (w 0x25aa7eac10f1fa7 0x29227ebc6cb1bc6 0x258a7ecc519084e 0x154c58a8fd90bb2) (w 0x21044f8884313e6 0x3c1c3fa48419836 0x1efc3cf83151eda 0x5945bc8bc111b6)))) (q (q (q (w 0x21b427c8d431082 0x210c4238a4313e6 0x25a44b685531836 0x190436a872b0e4a) (w 0x3f5c4608115024a 0x25641428fc312c2 0x2cf44998fd512d6 0x2c523cfc6cb021e)) (q (w 0x2e847cc484196ea 0x1e4a499c3e307ba 0x28e2af84090146 0x2ac45d0825706c1) (w 0x262413d837907ca 0xce428181390296 0x3f3a13dc6cb1276 0xce448e808d04ba))) (q (q (w 0x102674386cb1276 0x24ec12b825d1fa1 0x157c20483688abf 0x3c944c444098d96) (w 0x10240a28135123a 0x642204c3390d96 0x95c4e98fcb0ac2 0xde41f28ab1164a)) (q (w 0x24ec19c815b04fa 0x11fa0c8ce870d96 0xce40c8836904ae 0x64636588f51276) (w 0x3f40aa8fc91809 0x3a1c19c851309ea 0x9ec20488d50322 0x3f020c8c79f0d96))))) (q (q (q (q (w 0xce40a08ac1167a 0xbe47d3818a84f7 0x2e8413b83791266 0x2cf428142f98672) (w 0xd7c17c44098d96 0x9dc48442f98272 0x101420183790d92 0x8ca23fc18307ba)) (q (w 0x95c23f818b1562 0xce428982f9176a 0x3d3a17cc14b0272 0x144c17c8bf907ce) (w 0x2ed412b8c6685f3 0x317c1be82391742 0x1b2c13d840905f2 0xf7213dc1910672))) (q (q (w 0x3f4a17cc3770ede 0x3f2a204c6cb167a 0x66e1af83390336 0x66c0aa82f90315) (w 0x95c558419b81fa 0xce41bc819b176a 0x102428984f504fa 0x5520cdc19104f6)) (q (w 0xbe607e800b02ee 0xb0464a8dad07a5 0x102417c819b0572 0x64613d819109ea) (w 0x66e1b18b2517e1 0x25aa0c8c1911d0d 0x646365819114e2 0x25aa13dc25b1775)))) (q (q (q (w 0x1b2c0c8838b0706 0xc8c48a82a48323 0x229a17cc285061a 0x2424623435f8ad2) (w 0x1a4441944098586 0x9e613c862d191a 0x16942ce8579114d 0x140e27185d688ff)) (q (w 0x1d0a2afc5a7114d 0x229a2d3c8d51f7e 0xc8c459476f8b5e 0x1e7e2038b488f27) (w 0xb0a0f4c73503d1 0x15542d348338ce6 0x2eec161493391ea 0x2b061918c7a94e3))) (q (q (w 0x2c946db8c4514e1 0x18e415182a705ee 0x19ea538c25f0132 0x2cf62f985f10912) (w 0x21ca5bacb79025d 0x154c3a14bc18fe2 0x2fe632b8ed097e3 0x311e2b485790035)) (q (w 0x317e351849b0d39 0x33d205ac0b50085 0x2eac4534c7b8f16 0x36de01384fc992b) (w 0x1c8a5dbcbb70329 0x229c2db8e878d26 0x24e2768c6c71756 0x1a3c4534f078d1e)))))) (q (q (q (q (q (w 0xd7e2bc835e9e4b 0x3db62ce85a5114d 0x161a3b7c5b70edd 0x188a2c3c48d0a6e) (w 0x15dc7b14f998bb2 0x24740d84fa78ace 0x2641118b031f83 0x2c0c4f688d49607)) (q (w 0x1b2c58688971726 0x64437a88f5076a 0x3f0e36589cf0ca2 0x225c46a8b9313d9) (w 0x273c7e18b0d0712 0x274c4df83b50e5e 0x116a7e4c1910d96 0x1cb47e44fcf8c9a))) (q (q (w 0x1e847a483f29f93 0xac1538253061a 0x1e5c1a881e1047e 0x209c51c86590fe2) (w 0x4ac5fd85610dea 0x26431c8b0311ea 0x176c1428ee7121a 0x1cbc4e78191076a)) (q (w 0x106c2fb402b8d96 0x1d32129c63904c2 0x1b2c0ad827d05f2 0x18e40c88127076a) (w 0x9f44718aaa85f3 0xbe4323825b1b9a 0x1cbc4e7802b11aa 0x1b2c4e9893b1f92)))) (q (q (q (w 0xed40ad8bce8057 0x112217cc191024e 0x17c06880170826 0x3ed202fc989123e) (w 0x112429f867504f2 0x17c048841b04a6 0x84c31c893b050a 0xf9c10881c1038a)) (q (w 0x229a02fc5a90432 0x71402f84cb09a6 0xf9c2d482190422 0x9e60b18bce80bf) (w 0xbe402f853f921a 0x49c5ab856111ea 0x3f24015838911aa 0x64436589d3076a))) (q (q (w 0x106c7e282528057 0x1cb4015405f84c2 0x24741308e628057 0xbe604c86390712) (w 0x43c0958ecf11e9 0x1bd604c8c908cb3 0x235439c8aab8712 0x26d40c889d316a2)) (q (w 0x2d4a767c6cb0056 0x346c7314fc58b2a 0x224442886410ca2 0x1c4c50048518de6) (w 0x346e13e8e7b06fe 0x26ca7e4cde31d9d 0x2e4c3958897161a 0xd147bf89ad069a))))) (q (q (q (q (w 0x6441da8ecf0056 0x360444d4fd39f92 0x234c4288651012e 0x2d44466872b0716) (w 0xed47e48fd30aa6 0x1002428cecf0322 0x18ac68d489b983a 0x2bb454d8dce983b)) (q (w 0xc346be88b49fa7 0x1784731829f012e 0x21b45c784fd047e 0x1e0c3c38a951486) (w 0xe2c68d815b0326 0x49c5d4862b04fa 0x26dc4e08fc911ae 0x3b3c015819110a2))) (q (q (w 0xde2015cecf0c6e 0x98414e48519402 0x3f263108e629d9f 0x29d27eac4af088d) (w 0x26227ebc55d0a9e 0x13142e24fd98682 0x26fc1308fc89fb7 0x2341c48c911f86)) (q (w 0x26d44e986cb123a 0x3dd2648c6cb11aa 0x37747a44fdd8b52 0x3f0c19183f306a2) (w 0x78404f8aab139e 0x209c3f88b930f2e 0x89c5fd85611166 0x2c0c6dd865911ea)))) (q (q (q (w 0x191c1628fdd121a 0xac14283891922 0x6444e983b51276 0x27e36588d5136a) (w 0x24321f0c3e11705 0x3d2232ccfc502e6 0xed432c4b0396f2 0x1b2c4e985530322)) (q (w 0x2e0e1c48f9a8cb3 0x27c32c8a99121a 0x64436589d311aa 0xf8e1f18380813f) (w 0x19660c989970f05 0x134c45386e51df1 0x16a410c85d30996 0x158447a8279121a))) (q (q (w 0xac4da8b570a8e 0x27c09389d3076a 0x27c5a881910d96 0x27e36589d30322) (w 0x1aea2e9c4d90bad 0x1674453499789aa 0xac51f809e9533 0x27e2d48e088057)) (q (w 0x2fee11b8239053d 0x39ea648c6c50c19 0x26d25eacbd51fb2 0x3776365802b0e52) (w 0x13f2704c4c50d41 0x290c1a78f4b005e 0x30245004ef9952a 0x30265588379067e))))))) (q (q (q (q (q (q (w 0x18b413e8e6304b2 0x3d2e04c893b123a 0x18b468d4f9b8d96 0xc8c1fa4d1b9f36) (w 0x151c59f8d889f37 0x22cc383890d098a 0x101c19682d91482 0x17c42fb82a70d8a)) (q (w 0x24ec323867304b6 0x18e47004fc38dbe 0xc2a88b3a9c03 0x290c77c84fd09f6) (w 0x1b2c68d88d49df3 0x13145298f9a9a37 0x1f1471189509fb3 0xe2468d49518762))) (q (q (w 0x6ea68dc6cb11aa 0x1d2c07d834d0752 0x290c3c884fd0816 0x7443c18927152a) (w 0x261c49981930e86 0x2dd207dc127031a 0x210c49a81bb9d8e 0x1e464138a431726)) (q (w 0x13f427d840b1e1d 0x64428b80fa9fbb 0x165468d858f0b26 0x1a8a7efc6cb1bba) (w 0x178453a8fe1862a 0x9341a68b8f0752 0x290c43684fd024e 0x1e1c2a885bd152a)))) (q (q (q (w 0x5940c987430f06 0x64409389871fbe 0x273c68d858f0b26 0x1b2c0158ddd0e4e) (w 0x333c33f8bbe9fbf 0x1e1c2a885bd10da 0x261c37581930e86 0x164c0c8858d024e)) (q (w 0x16544868d1b0b1e 0x377439389cf0dbe 0x3f8e7ef86cb0056 0x13ec0128753104d) (w 0x333c09785bd16f2 0x210c43481971d8e 0xac3758ef90f06 0x163c2c98191024e))) (q (q (w 0x57c0b28bbf0cfe 0x1c9c4e78fdf1fc6 0x37742ca890d0dbe 0x1b2c4c3802b0b1a) (w 0x3c3c2df4ccf9a36 0x290c5c98843126a 0x3be60938fdd104e 0x1b2c0158727139d)) (q (w 0x109c25c8f6a9e1f 0x13f428c85c3080e 0x1e2c52189f1109a 0x3f7e0c987830f02) (w 0xea42f08fe11591 0xd345c784fd0e8e 0x290c436824d126a 0x213442188471726))))) (q (q (q (q (w 0x49c77c84bb0b86 0x3f7c77cc16502be 0x49c36589871e1e 0x346c6ee8ccf0322) (w 0x37344f886969e1f 0x49c7f0c1930f02 0x2e3a7f2c9bf1fc7 0x170c656864d004a)) (q (w 0x1e2c5c98843032e 0x388c4c388271486 0x19c464a4fe7824e 0xfe42f7868f0d8e) (w 0x9f42ec86211bc2 0x13f427d84070a8e 0x49c39389cf1fce 0x56c4df8a4511ea))) (q (q (w 0x3c3c7f28163121a 0x64468d8ccf1bba 0x3e2a64ac6cb0056 0x23d42bd858d1276) (w 0x26d401581910256 0xddc63f4ccf8d96 0x247456c80410546 0x18fc7b884dd1ede)) (q (w 0x16342ed893b0132 0x151c7344ad98712 0x32a41f286df09f6 0xddc6dd4d1b9276) (w 0x3f026eec389053a 0x89c0498ddd04b2 0xfcc18683231166 0xecc68d88270fe2)))) (q (q (q (w 0xf545588fbb11ea 0xe2456c89cf1952 0x325449d802b0322 0x1b2c4da858d11aa) (w 0x15dc4534ad9999e 0x12a44534ccf8ace 0x30ac2e885d50ace 0x1d9c4864ddd936a)) (q (w 0x163456c8f0f8b2a 0x2b663658c950056 0x23d4015893b1f75 0x1b2c4da81910256) (w 0x5bc6e3891c9ee3 0x15ec49d83891f52 0x16942ce88a70446 0x4ac47a8f710b52))) (q (q (w 0x23540158191021e 0x24e27b8c6cb136a 0x26d40158c951bba 0x290c68d4ddd8d96) (w 0x22cc05180c30f36 0xecc1628ddd044e 0x32a447a83d51562 0x24ec4c381911f76)) (q (w 0xac669890d192a 0x26d446a8ad91ee2 0x30ac4da40c38d96 0x8fc3168e629a37) (w 0x101c7cf4ddd953e 0x229c04c84d31bba 0xe2406185a50b3a 0x1b2c46a89b51ee2)))))) (q (q (q (q (q (w 0x24ec1c48fa88187 0x4ac47a822302b6 0x23540158191021e 0x377606186cb136a) (w 0x16747b8c677114d 0x15ec7c58a0d0b4a 0x3e7e49d83890c8e 0x30c0ad83891b75)) (q (w 0x116a6ddc6cb11aa 0x77445381b9092a 0x261c2a385670aee 0x9f4734837e9f53) (w 0x2a7c127874b1f52 0x64427e88270f2e 0x1b2c49d89870056 0x3dbc56a4a9f992a))) (q (q (w 0x28c54f84070132 0xecc6dd82271166 0x5a40b38f9f11ea 0x334c323890d056e) (w 0x325449d81910712 0x56c36589b511aa 0xac36f8ddd0186 0x30e1c48f4a8147)) (q (w 0x151c3278d81139d 0x30c44e8bd4953f 0xe242ed83450d96 0x35f61918d7c95ab) (w 0x1c0c6498a9f1cd1 0x39ec1bf82b7079a 0x22cc13e80c30c8e 0x24ec0c88ad50442)))) (q (q (q (w 0xac36f8c950d96 0x291447a4a9f8712 0x6443658a9f15ab 0x28c56c86cb11aa) (w 0x1a441f489fc8147 0x2b662b788f4953f 0x2352106c57b0419 0x3782649c6cb05f2)) (q (w 0x159c2bb88a70d1e 0x1b7c32386730e02 0xe244da893b1926 0x28c4df86cb11aa) (w 0x324e365802b192a 0x1c145a383e90e3d 0x3c3a6ddc6df1276 0x32540158ddd8b1a))) (q (q (w 0x3b3a6f0cc930d96 0x9dc48e82fd011a 0xf345a386471cba 0x2ac47ca42fd9276) (w 0x298438286730ade 0x24ec77386df05fa 0x644289838915aa 0x26fc46a8c950056)) (q (w 0x324c2dd86cb0146 0x19c43b740a39bc2 0xbf636f8dbb0e02 0x1b2c4da8cd30055) (w 0xd341d38a649927 0x58c0c98783152a 0x15ec649890d1b77 0x64405181270056))))) (q (q (q (q (w 0x36c26f0c6cb136a 0x324c486816316ca 0x1b2c6f088f50766 0x324e0c880a3024e) (w 0x28343358ef9139d 0x16343b785831fbe 0x32544c3802b0ece 0x324c0c880a3024e)) (q (w 0x16345224de18d96 0xac6f088f50ece 0x1b2c6498191192a 0x58c2ca8fde9bc3) (w 0x324c6f0890d1cf7 0x1b2c0c880a3024e 0x104c7ab87009bc3 0x16343b34ecf8ce2))) (q (q (w 0x33a417e89be9dcf 0x3f8a17ec1271dce 0x2b527abc1630b2a 0x3d5c4868ee705fa) (w 0x1b2c6f089bf1926 0x6440518c950056 0x6462aa87428147 0xae01587250145)) (q (w 0x14642e184bb0ffd 0x1e043c589f1109a 0x58c0c942fd8326 0x28c0158a3e8fff) (w 0x2b565a387048057 0x324e34d8ba50b85 0x2a761238a9d09f5 0x1b7c38e84b11951)))) (q (q (q (w 0x209c5c9886e992b 0x3b9e61b82c29bc3 0x2ac27abc5df09f9 0x7ca7b7c2930cda) (w 0x17cc2f780390dfa 0x262404781a89f2b 0xdfc1bd82830682 0x106c09f8f948353)) (q (w 0x17bc7ae85f29f2b 0x3e7e04189889ebb 0x3ea620d82690be5 0x3eee4a586151359) (w 0x244c30a8e031259 0x380e3078237047a 0x26b26bbcc4d1aed 0x2aea7e0c9b30c22))) (q (q (w 0x1a443034abb8132 0x258c30a89409fc7 0x25a430b89409fcb 0x161e2c38a609fcf) (w 0x389e20d82611c4d 0x3b9a7f4ca9510dd 0x9ba773c3810502 0x380c49b4feb807a)) (q (w 0x259a701c617050a 0x2eb41a949679726 0x189e3368626975b 0x3f8e16189d91fc5) (w 0x39725a1c4131685 0x24ec3428a610cda 0x3b9a7f7cded1fdb 0x19b41614ee787ba)))))))) (q (q (q (q (q (q (q (w 0x19b416c86b29fe3 0x24ec3428e5d1fe7 0x2ffe1958bfe9feb 0x3fbc3128df91fe9) (w 0x3e7e0478f9e9bf3 0x36fa6fcc7271bf1 0x3b541614dbf8d0e 0x3fbe0938b989dab)) (q (w 0x2d1c1e6868d1cb9 0x3fe61ea83489fef 0x1d9a7f6c7271fd9 0x3fa43c14ffb8ede) (w 0x6aa7fec1270ffe 0x186c6c54fff82e6 0x400626780e89b17 0x400e72e8691168d))) (q (q (w 0x3972802c36f0c15 0xf3480150078d22 0x762804c7052007 0x2bf427e500b80ea) (w 0x3dea57ec40b0492 0x1fa41f7500d8e8e 0x121c7228a4aa01f 0x6ea525cecf0ce2)) (q (w 0x57c3c588431a8e 0x1d0c4138a4302ca 0x1b8c41941bb89f6 0x19cc1ee8ed49067) (w 0x193474c4e458e0e 0x64c6a385bf0b86 0x1fac3f787411092 0x3b3e03781949d33)))) (q (q (q (w 0x25c276acdfb12c5 0x20cc3844971890a 0xf3a419cb470e0a 0x299467290118742) (w 0x25c438050138dbe 0xf8e14083e292e3 0x2eee3398f9d1775 0x3fba7cec3151ef5)) (q (w 0x7241d250158376 0xb0c55888a7067e 0x405e38386730ce2 0x23d44f090150a8e) (w 0x271c58483a70766 0x1b7c18f893b130e 0x183c66b85d91b82 0x3f4c56c8e68a033))) (q (q (w 0x2a7c453876f1952 0x370436f893b1496 0x205c2f84a9f8bb2 0x3d7437e856f0b06) (w 0x27845a38f951c8a 0x8542ec8dc10dbe 0x17c440b85ee95b3 0x205e37e856f0b06)) (q (w 0x406446a8ad9153d 0x37e44e7895519ae 0x28cc4b5893b0c1e 0x2bb41d98bc495b3) (w 0x24ec4f0883295db 0x27845a390169067 0x151c5e2c6df1276 0x2b6448685951732))))) (q (q (q (q (w 0x183c66b85d91b82 0x273c18f8aed11ea 0x28cc4b589551bf2 0x261c77c82fc95b3) (w 0x3ea77cc9c71c46 0x3be42c989270c9a 0x388c0ec855100de 0x261c4e3901515fa)) (q (w 0x25544b58247063e 0x3be63478bbe81f7 0x15bc2c188a70ede 0x3442724f958dbe) (w 0x111c0338485018e 0x341c0d384350506 0x378427e84071256 0x1c1c0b98215137e))) (q (q (w 0x19e10a81730352 0x19a068c3a71511 0x34436f83e71f2a 0x16ec4df80fb11aa) (w 0x273c18f8aed11ea 0x28cc4b589551bf2 0x2f12033c1f515b2 0x187c54f8dc1102e)) (q (w 0x2bb447a80670bb2 0x25546fc89cf063e 0xbf2033ca3312d6 0x16540b181d900de) (w 0xfd41ec895081a3 0x1edc3da88490fda 0x3d2207dc3a90b2a 0x295c0d3c3d91b86)))) (q (q (q (w 0x3ec5d782970096 0xc7c1238a890762 0x6a66e08bc481f7 0x26fc17ec5d90c3e) (w 0x16545cc854701f6 0x261c4e38067121a 0x273c18f8aed11ea 0x28cc4b589551bf2)) (q (w 0x2cc249406795b2 0x19c4209858309ae 0x205e66989b481f7 0x174468d8cbf1531) (w 0x3ff446a822312a3 0x24344da87290af6 0x17ec2234a57902e 0x167445384d3089e))) (q (q (w 0x1ca46548c9513fa 0x1a42038ff90bf7 0x1ed455c829709fa 0xecc1a987cf0fa2) (w 0x91c3098a5711ea 0x404a52bc9b5063e 0x16742b38ca91066 0x187c5258dc1114e)) (q (w 0x255452b89bf0bb2 0x1ca436f8df9139e 0x28cc4b58067136a 0x20ce54c85d080cf) (w 0x3e5436f892b0e0d 0x292c1d38c989497 0x12c0d34a4b842a 0xfd45d782970762)))))) (q (q (q (q (q (w 0xc7c3f887b907ee 0x179a52bc613048e 0x213442a85bf09ee 0x292c486859514ae) (w 0x2354087831f138e 0x176c09588f5024e 0x21564e78613048e 0x187c6e0875b1789)) (q (w 0x37e442a89bf0bb2 0x25ac09588f512aa 0x294c1fb48559466 0x22cc1d384c51497) (w 0x1d6c33880fb0e0e 0x1b7c2c685b70ede 0x215642a80668eb7 0x1ca4111857b12a1))) (q (q (w 0x235447a8855136a 0x25ac03381270256 0x259c41340679466 0x151c37e84fb0be2) (w 0x42c2a184f290ab 0x150e4368eda8217 0xcfc5a7810b0749 0x25462d58bb8874b)) (q (w 0x2a0a4b3c33918ad 0x1ca40df4a538c4a 0x295e30b8f28837f 0x36fa54cc2271d95) (w 0x16d41574a9f8c4a 0x1fd61fd87f4855f 0x200a03bc00700ed 0x2e8420443fd87fa)))) (q (q (q (w 0x3d60b180f48813 0x29c2401c38b1839 0x24402f438f871e 0x29c63938ff680bf) (w 0x29ea56cc3fb1675 0x190c5fc4a7b8706 0x1956321865495db 0x3b420cdcf730335)) (q (w 0x3c0734b3b8d82 0x2cee1f48b3a81cf 0x39a5dccb471c89 0x6ec5cc40e7842e) (w 0x32a47ac8e688377 0x30763f78a8497f3 0x13f454a85df171d 0x177e0c987831486))) (q (q (w 0x3fc262bc62b1dd5 0x2d1c38287090dc6 0x1c9c7fa8fec9b7f 0x271c051860f1466) (w 0x402447a4dc39466 0x37747f78a450a8e 0x378636f8a331276 0x57c0b287911fb9)) (q (w 0xc5434f47918b26 0x15442de886d14ea 0x1e440c987430f0e 0x16342c98bbf0cfe) (w 0x39161d483b11c46 0x37045d58f711fc5 0x24ec36286c7067e 0x39147ef4ed19f2a))))) (q (q (q (q (w 0x56c7de8e27137e 0x1c1c3278ed107f2 0x28c36f860f1f2a 0xe9c4e3827d130e) (w 0x243451983b311ea 0x391651989cf1cf6 0x56c3838ed107f1 0x29147ef854711ea)) (q (w 0x1b7c051860f1fde 0x271c13e8e7b121a 0x1e4432c4ed19466 0xfe43628fe28cb3) (w 0x23d40ad83c5079a 0x19645228fdf1da2 0x261c051860f1276 0x271c13e8e7b121a))) (q (q (w 0xd0478443c59466 0x3ef442a8aa1178a 0x176434c842d0802 0x2c246e68e271c02) (w 0x24ec13e83c5137e 0x271c0518de10c1e 0xf165198e7b121a 0xf1232cc0ab1f79)) (q (w 0x28cc6e189cf1c8a 0xf1651988d5136a 0x58c3a185471b75 0xf142dd8817121a) (w 0x28cc4b588d500ce 0x1e463608380878b 0x19a2afc59f0abd 0x167e1e281731706)))) (q (q (q (w 0x1e4a40bcdb31b7d 0x1d6e3b7875b01f6 0x21560338aab0789 0x23d45ea822115a1) (w 0x227413e80991e96 0x25ac1c48855148a 0x19c051860f078a 0x24344da8595138e)) (q (w 0x167e2ed8a330b3e 0x167c4df8c2f00cd 0x3d2c7e148559466 0x271c051860f0132) (w 0x167c4df8855139e 0x19c1e289b50712 0x1042fd459f9466 0xa9416b8ab104e2))) (q (q (w 0x24ec2ed827d1cc6 0x96c73142718c1e 0x9c44df82f90c8e 0xe24307893b0132) (w 0x19c1e280a30b3e 0xe92138ca33138e 0x2c941ee82c30dc6 0xce42ec83e31d0a)) (q (w 0xb4434e42f98c3e 0xf746288fb4878b 0x134c26580108b3f 0x3fb47c08e5c8bf7) (w 0x1b8e3ea87271276 0x21565198271139e 0xefa2a6c54d14c1 0x23d43eb8409058a))))))) (q (q (q (q (q (q (w 0x2bf42aa800907c6 0x24ec4c386131732 0x320c46a8339068a 0x1d6c1818bbe8013) (w 0x151c2aa88f51772 0x334c4da86df1276 0xe6c00489bf0376 0x1bac74c83f507ee)) (q (w 0xfe418f8987138e 0x9c464188d50672 0x21545198cd3136a 0x6ec57e8f308013) (w 0xbe44df41bb8c26 0x59400485930376 0x334c46a89b502be 0x271c27a85131906))) (q (q (w 0x255418f893b130e 0x28cc138815b10aa 0x4d414189888013 0x319c1bd819b1cea) (w 0xe145578f371d4e 0x24486816311aa 0x9c4519893b0672 0x1a3c635400982b6)) (q (w 0xaa41df419b8b6e 0x32b43f187db07b6 0x16fc2e185550a92 0x6441df41bb8736) (w 0x1f8c3ed83db0552 0x6ec2c9858f08b6 0x21341fa8ec70736 0x1e243c5874d0fde)))) (q (q (q (w 0x334c46a89b50326 0x271c37581f51906 0xc7c1388345130e 0x33220c8ca3310aa) (w 0xfd412183d707b2 0x23543a68e9901a2 0x15542a888f5155e 0x1bac3098e231732)) (q (w 0x9c41a28987138e 0x24342ca8855063e 0x28cc4aa80090322 0x6a62ec81a881a3) (w 0x28cc4998ce905f9 0x35e447a41bb8b2a 0x3444df81bb155e 0x64448682710b2a))) (q (q (w 0x34651989550012 0x299451690071649 0x28cc49d85a70a8e 0x9c439486df1502) (w 0x298460c8fb68323 0xe1462e8c6d06c2 0x24ec2ed81910377 0x1ca413883391466)) (q (w 0xd841328c668553 0xe144b38c6d123a 0x24ec15489bf0322 0x1ca413883391466) (w 0x2451980d1136a 0x2c9412b8b8c8013 0x9f41bc83e51562 0x34649d83390706))))) (q (q (q (q (w 0x260048a3304e2 0x8420c8cefb0d05 0x32fc4194271838a 0x333c2d28d6e8553) (w 0x26d43948d1b0552 0x6ee19c81ba8553 0x306217cc075176d 0x1b8c03342fd8786)) (q (w 0x81c1718ee68607 0x3e547b381f10e0e 0xce41e5893b0dbe 0x17941688f4886c3) (w 0x213c1fa83f71026 0x213442187f10f16 0x17e469743bf9c96 0x2014136867919e6))) (q (q (w 0x1c1c117810b05c6 0xefc2a38f6703e2 0x271c36f8361121a 0x13d428988d5130e) (w 0x345c64289bf047e 0x240878fbf0796 0xc0c4e78cd7063e 0x19c19c8a3312aa)) (q (w 0xb0c30f89e0845f 0x144c55885d9074a 0xf2c49d86df09ea 0xf2c68b822f04ca) (w 0x19c004810f1f7e 0x2ac461a422f9466 0xce417e8bb30586 0x19c004810f070a)))) (q (q (q (w 0x1cfc7cd42fd9276 0xfa47434303898a 0x28cc17e43618b6e 0x2ecc7e842fd845e) (w 0x24ec1c2833912ce 0xf6e04381aa877f 0xbf22d3c0cd2001 0x19c519822f077e)) (q (w 0x359a117c009021e 0xbf62ec861d0d1e 0x237a117c22f1469 0x8ba2fcc8bf0242) (w 0x6ea39fc0671bbe 0x1cfc7df80671276 0x8bc39480091466 0x49c6ef896a8377))) (q (q (w 0x8bc00488d51f7e 0x43c1df422f9466 0x19c11781bb0012 0x23541c480679466) (w 0x28cc004896b024e 0x49c37a88d48377 0x25ac0338a330012 0x2b4a117c1bb1466)) (q (w 0x43c0618ec50442 0x23d44e380a30c1e 0x49c46a80990256 0x25ac51980670012) (w 0x260dd822f1466 0x28e18d83150f89 0x28cc03380d10011 0x1f5455882928013)))))) (q (q (q (w 0x30e701891280cf 0x2ac43368ff30e05 0x1b7c39382930d0a 0x253c30b89c281a3) (w 0x2636580088377 0x2ac2117c6c506f5 0xefe39382930c4e 0x8161df823d0409)) (q (w 0xefe11c823d0565 0x5c00d80110809 0x1bd635e87048c4f 0x1cfe362833f1fc5) (w 0x1d6e13e8ab106f2 0x1f5e49b86111259 0x3252214c8010851 0x2fd4347842d200a))) (q (q (w 0x1b7c42987050ade 0xe9c1d988e70daa 0x251c4cc8a890fb7 0x244c9899b12ba) (w 0x23d42c08a288fc7 0x25ac54483a70766 0x1b4c4aa89bf139e 0x7541a747e38fc6)) (q (w 0x279c0c941d582be 0xfd41778ab29003 0x3dec7f487e90f62 0x76403780730e8e) (w 0xc7c544883383aa 0x26fc4e7824719ae 0x1c944e3898712aa 0x10a7))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,207993875794555023565875363844),(3,548888),(4,16979255381),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,761166618121920597),(27,66800826099900788803485832),(42,84929621543246900267909127),(47,9298240002965606924421),(51,139104395632802),(59,885524789128048197636),(68,8560068465856640852101),(79,1153045214430224541),(81,1842034377115516977),(83,33852911673054519103692804),(90,59243748473242993550229637),(93,8412530502476195242009),(95,16175055063),(97,1139503075641204841),(104,139104396050594),(105,113260906021007),(113,138554573168781),(114,186923151433795),(115,42041297915282561720822145164371886213),(122,26296055177628833498177540),(124,1711436584052203597),(125,1139536613564719249),(127,7342691439533838475398),(133,117661972979867),(142,1261023840260128773),(151,119687567288493311217205314),(186,999917328065093785),(191,140753663271088),(194,959367887847751827),(199,1896029188494884872),(200,4095654608808867905580),(205,113812742332561),(211,3910993494594822594566),(212,76473708720646877634338936),(219,2150128559605231334346751075393563),(221,1080956277666701417),(223,139104395993295),(225,5131994375935408803559223275454609),(227,1121527164670066785),(233,139104395952316),(234,3209972179398599802899),(235,10367538570177045381128),(236,31433842382078812268691464),(237,1153060609002537133),(244,9335178533710396661980),(252,14430126215),(258,16980517033),(261,67405731857672160349945996),(262,1139534412461129885),(279,124807321944214),(280,125359158239381),(281,136901949825159),(282,186922681524277),(292,89464348029139843910148101),(294,1387164214124453908),(296,10773132750418941878276),(297,129757741392005),(298,10773348927599370608644),(309,810742502202318980),(310,1026915284316102788),(311,1026919682362613892),(312,67103463518288104782012566),(314,161631296610310),(316,3210003713942242926612),(317,9335097462319832473769),(323,132506722025638),(324,981902380337037398),(326,14899929301),(329,16980517054),(340,1139547055904981088),(341,68725987065885),(342,104465551245447),(343,9335137987016877424799),(345,132506722255014),(346,1806001728584532012),(353,102266259734690),(362,126034501461787381667758092),(368,71335072983970160288530573),(372,626470504595802700874704461969),(376,201218077605927),(380,2287612460463764455441),(382,16711983311),(383,815235655193903188),(384,113260906135695),(385,508960090381336593),(392,911234489795985227493329715241),(396,18611342099260499994968268333337944110),(417,1139534964968611987),(420,2287666510257906286612),(431,9150598491985956544632),(432,137452846440607),(455,9335083925128846000281),(456,16711590057),(462,1531274456545304595),(466,75566202618122521378521275),(479,16175136931),(482,111225344864159680141066285),(488,1135011022027194523),(493,5903647236803349586053),(494,105014904504479),(496,8191196629828961018006),(497,97868280225942),(508,97867676246166),(510,351319804805693444),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(516,6678505075586893078685),(518,130857119236286),(519,1459221259950268420),(530,99517144924293),(532,222656339697670),(552,8117535783463230546077),(553,75566645376010738036424871),(554,1117025213370474616),(555,104465551245351),(556,8043748802220791185540),(557,15053020595190753755202),(559,923326993851793540),(561,932334193106534532),(563,9298244508218461790415),(564,986377388634980484),(565,119860593524899),(568,193520556818509),(574,108312969494662),(575,9150598493086474805368),(581,12618009843414641926169),(590,86441664455166845994090518),(606,435579043897361968613270922093486078681105),(633,981902380739747986),(641,9445818456959310102673),(665,4219251282054889266484086431613062),(666,1878052727834763290),(671,614066016483033818049145937940),(673,15680241428791619616809),(678,1153060609606656188),(684,103911969849392),(687,9150598493085333971064),(689,968390478251327518),(707,633901772937351095292698001564),(716,9150670546281929171064),(719,549697367230418014353709252753),(723,7637672709877039988872),(726,9150589481488032718968),(729,66527433293872),(745,9445818456959310471328),(750,13023964332519596982357),(751,31738029390022012227993620),(764,6198808653876867432469),(765,123709689569413),(768,16711737511),(785,16712081634),(787,124809201172684),(795,16711983273),(803,828756900778885270),(804,1010265462141191375150966882370),(805,76171551124783157739258078),(806,15089828501747556081668),(810,279807395833728110513388732462),(812,74959267587870612826202232),(815,13429734148748914294828),(816,13134824933800324931652),(817,13429788191944442740780),(828,1080994217999302828),(829,1135039063399170220),(830,1135037413527748780),(833,201218077605934),(836,175930249535519),(843,1540340480276619286),(853,1139543211775533218),(860,279256163923705876),(870,26643202134),(875,17181909145),(877,16712081592),(878,633895425929165597110506029140),(881,1139547061341298808),(884,1017933926738911410),(888,208915598770235),(890,1153060608063275196),(893,1026940575633997924),(902,118211795779732),(903,176480005619772),(923,136905372795105),(925,1585320401457291293),(926,1540314091997552710),(927,1044933531384750242),(928,3449113),(929,414377896640167956),(930,1751958533056086060),(931,1823994134176776196),(932,132506252443855),(933,1842008532686258180),(934,270242367599198228),(935,62870046267194771252543621),(936,130856582103199),(937,1950105371452669977),(938,11843318661460032880688),(939,1769972931565568044),(940,193529012559964),(941,1044936280163819682),(942,1711436585126027349),(944,3318025),(945,15089616805076205092868),(947,140754468716703),(949,3350797),(950,3481873),(951,1117015316825890936),(952,3547409),(953,14352044320389790793794),(955,2039989),(956,1585320401457242127),(957,3252503),(958,25994340227052891329839108),(959,3318039),(962,2629913),(964,3514649),(965,3547417),(966,1819512527466668073),(967,3318043),(968,138001461330070),(969,1116971880479072305),(970,3514653),(971,3547421),(972,3383583),(974,3547423),(975,229261395591253),(976,3252517),(978,3350821),(980,3252519),(981,14430150806),(982,7674638256169058181253),(983,1950105370647273477),(985,15369691305),(986,3481897),(988,3547433),(989,14499618272979467206722),(990,1711543788650594349),(991,1783483730447679532),(992,14942340130748496445506),(993,175930249445405),(994,1842030525603495980),(995,1860038329325281306),(997,229252201357332),(998,1139534965237235890),(1001,207261498900500),(1002,139104395632813),(1003,1080989265834221673),(1004,229253879308365),(1005,633901773859728826418428616757),(1006,614081130122138649675026276472),(1007,68725651234847),(1008,1801474489457164318),(1009,42540427909028376772585302938771709972),(1010,175926021627933),(1016,3547457),(1017,1445708812404367385),(1018,3689691126247949647876),(1019,16712081577),(1020,3252549),(1021,3318085),(1023,1261055726500126740),(1024,3468379737509561810964),(1025,141303955660950),(1026,139103389237426),(1027,3252585),(1028,279249566853939220),(1029,132506051076246),(1030,3318097),(1031,175925082054687),(1033,119996218156275477900419097),(1035,633901773564535889646083891357),(1036,80273342496875),(1038,153941627314198),(1039,187470893776944),(1040,16712007833),(1041,9445818463007428714545),(1042,414377898989232148),(1044,68725651243056),(1047,756685010740740136),(1048,1026900988382969956),(1049,10323037394719271890130272928741763715161647161364),(1050,846776247694688277),(1051,954843394345042004),(1052,1134987379439861884),(1053,136905372713057),(1054,1080944183911415920),(1055,963850593599782998),(1056,1535796199994204252),(1060,3514721),(1061,684627416702812184),(1063,3416421),(1064,1071984267415191718),(1065,42706581408500280116999114834625896468),(1067,1008886589873487968),(1068,68726725001276),(1069,810728206269186100),(1070,33853944789819434383802372),(1072,89464348029142593159110694),(1073,657604719426961424),(1077,111229993457177056514539565),(1078,3481969),(1079,1387164214124421140),(1082,940903649198728926824843747388),(1083,107598382910851808959569961),(1086,123709488251030),(1087,118209849352345),(1091,1387164214594281513),(1092,9335065928322052685958),(1094,228704928907344),(1095,138548934582325),(1100,1085493419378909320),(1101,7342632901535245418628),(1102,1026921882191208583),(1103,1878056573977665577),(1106,206716307120229),(1107,1117012568181407864),(1117,9335133490567028842706),(1121,307042076661112988414421516332),(1122,1878060425221546020),(1128,1031445275242373253),(1133,68727060791341),(1137,828755251310133381),(1138,887298197302730884),(1142,1711436584656183373),(1144,130857454657702),(1148,118211594469529),(1155,138551283908638),(1156,138000387637410),(1160,1711436583582441549),(1162,1116968032187777040),(1164,46732801343517),(1165,175930249560117),(1166,1116976830361927800),(1167,9150242661430939549736),(1169,118210788761747),(1171,123314344747336099095494722),(1173,594282856124500891624589729940),(1175,1139528917520195732),(1178,1387164214124249093),(1180,139104194666718),(1182,8892344075504718184593),(1186,77380144857964065217847501),(1192,120410953269398),(1197,9445872513899875238061),(1203,125906229338245),(1208,77380587633869427754893521),(1210,633901773527709959895014596805),(1212,77380587588826834210037908),(1214,140754200363177),(1215,16711983257),(1216,828760199515095190),(1218,66527433310268),(1220,1116972980930379896),(1222,13134550210374026240036),(1227,9445818463007429730480),(1234,1711436585125765173),(1240,1062975419496824969),(1245,436900847075950640),(1250,117108659953811),(1252,10921224654903010828329),(1254,169337474686996),(1258,626473226892776360600414953525),(1259,67708074096648892068446366),(1260,102266125492391),(1261,2892057),(1262,828761848849604741),(1263,104465954152598),(1264,15571132591),(1265,936857587298934920),(1266,3023205),(1268,3468379737509561810952),(1269,3579060201952221798408),(1270,1387155418501259289),(1271,118211594543302),(1272,3383639),(1273,3416445),(1274,4612172460519632535612),(1275,194072191795292),(1276,563009333559541852),(1277,563005485268844621),(1278,140754468847806),(1279,131401304367238),(1280,130857454428326),(1281,140753462083795),(1282,544759509646406076895413289100),(1283,1044961022799618212),(1284,66497856775239681491239059),(1285,9445872506202152935572),(1286,140754468831452),(1287,6936791021115222950025),(1288,56826191963905616159858828),(1289,123709488226454),(1290,117112082432133),(1291,117112082702469),(1292,138003004956805),(1293,37783101313563760603562032),(1294,1387141674135953433),(1295,169328347684889),(1296,1013411081899679880),(1297,990909030104211609),(1298,153940822007830),(1299,262472003637517751443241058334),(1300,140754468700348),(1301,1589822351347335190),(1303,9298285049410932687038),(1304,16980582632),(1305,2072825),(1307,123153624793184),(1308,169882935853116),(1309,7932847631706153353351),(1310,101166211129494),(1311,17181909161),(1312,101167016435862),(1313,3416405),(1314,436900846606131229),(1315,1062975421309026473),(1316,127558517047465),(1317,436900846270644272),(1318,127558517186726),(1319,1017897084441133080),(1320,10920940921525658525704),(1321,16174932134),(1322,860234262098911257),(1323,1657391190910001193),(1324,14430126230),(1325,3449173),(1326,194067829268500),(1327,123709354033357),(1328,140754468831420),(1329,123709487759495),(1331,140754200436920),(1332,689132662241525788),(1333,120960574922900),(1334,1153054010859290784),(1335,61151627840759840220177423281523654704),(1336,1139543209560785053),(1337,959375034605666356),(1338,262470492037476332793191841836),(1339,1261030437329993745),(1340,968383332164452484),(1341,7047471480609208246420),(1342,120960709206164),(1343,104465953898643),(1345,132506722099366),(1346,21476401200),(1347,1139527817807241364),(1348,4169419057209629024276),(1349,6198831172421740118044),(1350,959381083127947397),(1351,101715093651496),(1352,127557107761288),(1353,105015844151461),(1354,3416373),(1355,9445872508949925167261),(1356,1013431976714248337),(1357,2793781),(1358,3726656680787848798228),(1359,16175087823),(1361,118211594076295),(1362,990909029164490899),(1363,117111746961555),(1364,8855464059666629992472),(1366,130857454583977),(1368,12819202210),(1370,1153060606586691772),(1371,936862535100989575),(1372,3514709),(1373,1044936279962443929),(1374,1153060607593250925),(1375,3449209),(1376,37783101282031964128772113),(1377,8301741982433502462088),(1378,116010826121366),(1379,9335052421375286984858),(1380,1819512527466643500),(1381,139103322153148),(1382,1153045213624918169),(1383,8855464075059792781364),(1386,77380587633858429014261917),(1387,9224371956933029240979),(1388,32040223973969267557703684),(1389,85838345315539249942134796),(1390,12349366422),(1391,4612194980716322660377),(1392,68725181423645),(1393,563003283292266521),(1394,14020088508101866258492),(1395,1711436584387575837),(1396,117111746961556),(1397,176475643224084),(1398,309519165997544756919495245870),(1399,68725651185700),(1400,21476286524),(1401,9187433413538822389784),(1402,136901613223960),(1403,77681416956056404927496324),(1404,208924121587804),(1405,3121473),(1407,950360688592978068),(1408,954862087519248519),(1409,262463237929012188374643032068),(1410,954842291477291049),(1411,2629929),(1413,1044961022799683748),(1414,1711436585461653564),(1415,16712007861),(1416,4612172464368527114300),(1417,1950127363832848409),(1418,1711436585461653596),(1419,13540387581146570522690),(1420,117112082825309),(1421,140754468847838),(1422,1004420928631373854),(1423,118209849475231),(1424,76171182117838041390874820),(1425,623994324093810174514053849224),(1426,1139514621721690274),(1427,3449129),(1428,279807093712985176152765308945),(1429,13614165527149926465572),(1430,208923115102268),(1431,229256563753020),(1432,9445818456959444263057),(1433,563003285909930044),(1434,623994323909329235074650570885),(1435,14429659283),(1436,229256563884092),(1437,614084757932705243579309858936),(1438,76171182117838041390612644),(1439,194069977014340),(1440,1139531116677685405),(1441,1139538264443338957),(1442,7859209291242790887558),(1443,1139514621251829917),(1444,229254349103172),(1445,122060220833942),(1446,562996687229329433),(1447,137454121795771),(1448,563003285439946777),(1449,563003286044246076),(1450,169333179719700),(1451,563000536660877337),(1452,34088887427092),(1453,8560320698775009263749),(1454,563003286044246069),(1455,9445818464106941382829),(1456,176473294159880),(1457,66498779337645340180627590),(1458,154485410668564),(1459,176480005750844),(1460,68726724927536),(1461,208915598811181),(1462,208915598770229),(1463,563012082606710825),(1464,1585329197751713809),(1465,810733705034899477),(1466,2150175607069896720337864199553028),(1467,563000536660934676),(1468,1787965337157812228),(1469,68725651185684),(1470,137454121820307),(1471,563012083076472873),(1472,208923115102300),(1474,1261030437330010129),(1475,1531292599292960836),(1476,1711436584052170821),(1477,21476286526),(1478,103366442524836),(1479,1387155418031357977),(1480,163279154626568),(1481,3547445),(1482,1031427681110368429),(1483,154487558414356),(1484,436900847076155412),(1485,436899747094724628),(1486,1711436585126060123),(1487,14610298737421724516418),(1488,851279847053607069),(1489,563009333223718960),(1490,3023201),(1491,34156139369260889183748144),(1492,141303955292272),(1493,990912328638914717),(1494,1265544484197007380),(1495,10920981453922841731110),(1496,2924841),(1497,828761849185280148),(1498,136901815607460),(1500,626473226191728006767756697757),(1501,77380587552798587014054061),(1502,102767254987942251570307092),(1503,137454927200415),(1504,3023169),(1505,67102393472023290916814995),(1507,1531277205324406804),(1508,209460522156052),(1509,31433842382079911780335624),(1510,1261037034399662085),(1511,270245116378267668),(1512,3579091736498750930966),(1513,1261037034399776787),(1515,7748348669620493910163),(1516,56494056015493839417948360825565659140),(1517,959354142341644435),(1518,9445732860525622345887),(1519,563012082002788393),(1520,563003286044188725),(1521,235299515310100),(1522,7674552683927042113669),(1523,187475121897532),(1524,175925887311889),(1525,562996686692261908),(1526,229256563695693),(1527,136904768397465),(1528,4612122914322164924436),(1529,140754200363189),(1530,981901280825409620),(1531,9445818464106941358256),(1532,77380587633861181015031970),(1533,1044936280432255139),(1534,1531292598487195673),(1535,72845455265533977341075592),(1536,127558718374054),(1537,127556637810854),(1538,963857191877664901),(1539,66497856833787026402869393),(1540,1044936280163795106),(1541,15101288663),(1542,1157556511042060466),(1543,14430027923),(1544,1117010915222388856),(1545,1153058958661370015),(1546,111225787599528250737033264),(1547,16711983288),(1549,1585335794821480533),(1550,28724158512),(1551,940890047122979238019804659749),(1552,130857454837935),(1553,2039992),(1554,6789217068524942598277),(1555,11363757328497979400212),(1556,1153045214430601376),(1557,1153060607928934560),(1558,828750302903738501),(1560,828750302635278469),(1561,139104395968702),(1562,104465954128047),(1563,75564874335441879278280861),(1564,1603389776219381796),(1565,846777897163235461),(1566,9445872513900143747260),(1567,127558516547719),(1568,959382182505652377),(1569,140753462124734),(1570,1022420481855627428),(1571,1013431426018943123),(1572,123709488152726),(1573,72844459150362295791755409),(1574,1080989263015518249),(1575,101167016362119),(1577,7674638256169192398983),(1578,1135011021691650204),(1579,16980582569),(1580,140754267127919),(1581,8264843990133075779605),(1583,13577312604388730724400),(1584,127557308579975),(1585,131951059410985),(1586,1445724207446794300),(1587,828761848782536854),(1588,563003286044188692),(1590,9445872480361213501602),(1591,1585335794821341201),(1592,9445818464107209556049),(1593,1139534415078768788),(1594,1585335794821480477),(1595,130857454837958),(1596,959382179284066437),(1597,1950106469487812616),(1598,66527433310256),(1599,9445818455308029493410),(1600,140754267390015),(1601,12148007065),(1602,125355601207437),(1603,2039977),(1604,8855464092651978825812),(1605,98966516506685),(1606,137453853073567),(1607,8338820136309062156450),(1608,130855172726950),(1609,34156213174255431157792848),(1610,140754468593854),(1611,1878069771674361916),(1612,32988905996324),(1613,154487894032464),(1614,846777897163571333),(1615,1747442840008957956),(1616,563012082606768169),(1617,3579091732646768836616),(1618,34156139369260889183723568),(1619,990910129817165981),(1620,140754468716734),(1621,8560289167529297100950),(1622,123314603042287727034376258),(1623,64079746868077093224218708),(1624,1139540462862303411),(1625,1878069770600489028),(1626,111225344864159682825683021),(1627,1585320401323122719),(1628,1878069771674361948),(1629,990909030104211613),(1630,1139527817807437981),(1631,1153045214430617760),(1632,175929444237353),(1633,175934544945193),(1634,1657386792460812336),(1635,77380144799411770892746909),(1636,307041168527758110209454997532),(1637,959366236432547868),(1638,1878060425221546052),(1639,9335169517714511872120),(1640,122060220809366),(1641,16980385951),(1642,563012082606612509),(1643,1117018059497611305),(1644,1531277205727518788),(1645,122060489285782),(1646,1153060607257723039),(1647,1585320401255964703),(1648,1080983771162443888),(1649,1261054626988498963),(1650,77380587633869427217891501),(1651,1080994217999442092),(1653,9150589481488167305336),(1654,1022438075987951764),(1655,279807093712985205293581991984),(1656,118211795656837),(1658,1261055726500126728),(1659,122060220809375),(1660,14430126287),(1661,1603338648727035949),(1662,139102516822221),(1663,1585329197751697485),(1664,990909030104211589),(1665,25568968752),(1666,123709488152729),(1667,9150292209824074612856),(1668,13134644792564009181252),(1669,14899929238),(1670,1585335794821406800),(1671,208924121587772),(1672,15385147569556574478372),(1673,1044949476047986823),(1674,1513271053555212304),(1675,103366241058964),(1676,72544109475047531231707272),(1678,127557309087877),(1679,8560316187478465282246),(1680,277330608654923736974124138512),(1681,17181909173),(1682,959382182505652371),(1683,18858582120),(1684,139104396099806),(1685,16175112407),(1686,8560253137630484267094),(1687,112713230590085),(1688,139104194642110),(1689,1135025313731870844),(1690,14899929223),(1691,208915598762076),(1692,999917325649100932),(1693,1153060609002741965),(1694,72845455265533977341075596),(1695,101167016566943),(1696,64382089111547529435299997),(1697,208915598639163),(1698,15973785815),(1699,1261054627659587589),(1700,175925014814737),(1701,186931204554819),(1702,1135029716073283614),(1703,940932357460450251106844975108),(1704,1153054011328954544),(1705,130857454813399),(1706,16175087831),(1707,175925887344657),(1708,1585320400517718047),(1709,16174997673),(1710,14698602694),(1711,12986944727637142265879),(1712,16175087814),(1713,12544240884268098854917),(1714,1121527164670066887),(1715,136905171468514),(1716,3088737),(1717,8117526753722108256404),(1718,10551960982613777358867),(1720,139104932864184),(1721,16711950520),(1722,122060220809369),(1723,1080989266169765993),(1725,968382783885197465),(1726,13577312604388730871825),(1727,7785255666367503343748),(1728,4169450606599229636625),(1729,34156213156237184021954608),(1730,263407994123715282749315435502526718220154642180120607),(1731,62870636653085369849487496),(1732,1585320400987488287),(1733,132506990715044),(1734,129757943210180),(1735,136905037226180),(1736,118211795796118),(1737,1071984267012391062),(1738,1589839395522650204),(1739,104465953898535),(1740,136905171443809),(1741,127557778931908),(1742,120960709206212),(1743,125908847075538),(1744,9445872506202488479932),(1745,9445818463007429894320),(1746,1153054010859307168),(1747,1531276106215890964),(1748,137454323122354),(1749,120960574963845),(1750,16980582584),(1751,1531292599292960835),(1752,1261037034668236822),(1754,1153054010859307228),(1755,1531270603892400133),(1756,120960574529669),(1758,2039961),(1760,15571108047),(1762,140754267545822),(1763,4462669916623847844076646281920645),(1764,1153052361591742654),(1765,1153054010859184318),(1766,15369552041),(1767,169330495365149),(1768,70126147096801536703266948),(1769,828755250437603476),(1770,124258707095718),(1771,125908377288852),(1772,127557778833544),(1773,9335178530960543547549),(1774,77380587624796249010200663),(1775,139103321890973),(1777,16711491737),(1778,139103321948317),(1779,136905171329237),(1780,8412679160296561352741),(1781,2040049),(1782,2097401),(1783,117112082899092),(1784,981897982155882520),(1785,237502900961340),(1786,175926021529617),(1787,16712007905),(1788,16980516984),(1789,17181909221),(1790,122060220809351),(1791,122060220833927),(1794,118211594215559),(1795,8892402627796626940069),(1796,111225344864159682556985361),(1797,19948751844240868136501252),(1798,169328347684884),(1799,139102651064525),(1800,1139527817807241369),(1801,1085495067438252168),(1802,127556503273607),(1803,1013427028240867476),(1804,1013431976714674336),(1805,125908847075476),(1806,1031445275242569881),(1807,120960574455955),(1808,77380144857966262831538351),(1809,436899197473169428),(1810,125908376780947),(1811,15369314437),(1812,1139534415481462938),(1813,1139534414944387231),(1814,140751515803838),(1815,936857587298803845),(1816,130857454723238),(1817,1135039063399170237),(1818,1008926177124515936),(1819,1711436585126035509),(1820,9445872508952140120269),(1821,1139534415078768836),(1822,123709689569415),(1823,16980582641),(1824,72845344589573134576918664),(1825,1044961021927227590),(1827,127557309161608),(1828,720660063086346375),(1829,1585320401323089951),(1830,990910129817165977),(1831,125908847091925),(1832,97867676172351),(1833,14698602646),(1834,1062977070777917636),(1835,101167217819798),(1836,140753663410387),(1837,1085495068646211720),(1838,1153060608801079458),(1839,27918278760),(1840,8301863581822666064020),(1842,125908376821907),(1843,828750302635278471),(1844,77380587633858430155210914),(1845,139104396026076),(1846,8855432568010047725680),(1847,14899929235),(1848,14430126233),(1849,15101255833),(1850,6789217068525815013509),(1851,139104060448988),(1852,139104060448981),(1854,7859141737249454194841),(1855,887310291930628229),(1856,8855405520568055570473),(1857,122060220711065),(1858,9335097462319832539309),(1860,12148088982),(1861,544992731194376212),(1862,995408230879887496),(1863,125908511531156),(1864,1044958821762605192),(1865,1044961021927252132),(1866,959382183109771397),(1867,1013422629388877957),(1869,7464798320405253631385951831597073),(1870,1153060608667254963),(1871,8781650096413811916950),(1872,105016045478050),(1873,1531292599292960788),(1874,8744747577974843482260),(1875,99517547618454),(1876,122060220833945),(1877,8707908163811694452869),(1878,103366241099940),(1879,1044959372793684103),(1880,1031445275242807444),(1881,127558516809863),(1882,169880721203220),(1883,1126030763625906338),(1884,120960574496901),(1885,8560320698774741164228),(1886,16175112358),(1887,130857454813319),(1888,1153060607592603709),(1889,131957302001805),(1891,1585329197751640141),(1892,828750302635253896),(1893,1013431976714305681),(1894,62870599741582824055120008),(1895,1261030437330010119),(1897,7859141725702904152197),(1898,1153058405884919860),(1899,193529013477473),(1900,1080994217999302833),(1901,13577312604388730732585),(1902,7859141721854412128389),(1903,7933059319581075726472),(1904,111225344837124888237309997),(1905,1139534415213011140),(1906,1139534415213011077),(1908,119989023840511190087385094),(1910,1842030525804879918),(1911,623978001639660807331530440857),(1912,1044949476048052369),(1913,454896551270416425),(1914,2535563670948496279326199804018734),(1915,97867675459607),(1916,137453853335711),(1918,1441181021038223381),(1919,2150158270771006118244577152696359),(1920,1441214007326769193),(1921,13577312602189103489072),(1922,139103322226878),(1923,139103322226895),(1925,208915598712877),(1926,89464347790445215033270289),(1927,633901773822790251698073624663),(1928,6789212564924643311646),(1929,208915598762037),(1930,11363649242107258052628),(1931,5608368697541545656344),(1932,1008859096579031064),(1933,1008905832602189920),(1934,132506252263620),(1935,122113314174700370147098665),(1936,132505111412932),(1937,9297848144166145523836),(1938,1117024113858805880),(1939,49187358565167906820731697376048496644),(1941,3910993502291739598854),(1942,124807321796758),(1943,1080963426639806494),(1945,127558517047431),(1946,1135008823070654488),(1948,16174858406),(1949,1387137825308483604),(1950,9335083949869669654692),(1951,59847953106111429574983815),(1952,16175112390),(1953,9445818456959310078105),(1954,119688268305299409180672066),(1955,1387177408666705956),(1956,1783483730783207455),(1958,75566055012632637669105814),(1959,12752191651),(1960,140754267545790),(1961,1319609671501783044),(1962,9297848146915528573052),(1963,12544258903614410760212),(1965,1085497267938148548),(1966,626467786025566774630070681732),(1967,132506990715076),(1968,10939662436),(1969,981897982156111924),(1970,855785095612850311),(1971,76472970796814341418229908),(1972,1135026966690889852),(1973,114362498449577),(1974,1117016417612955768),(1975,139104396091554),(1977,101167217795220),(1978,1153043562746863769),(1979,981897982156013608),(1980,6641539518845151330325),(1981,1819512527668027438),(1982,756690507694317608),(1983,8264952076524132671509),(1985,8855247886883912065045),(1986,42041906563379013144303608042341171345),(1987,9445872513898734149794),(1988,1153060607727730850),(1989,1139534415682830498),(1990,2150158270771006118244576347389983),(1991,8264848494286016135264),(1992,72844643581776435227148424),(1993,125906699329705),(1995,139104395952301),(1996,16712081637),(1997,175929444253713),(1998,14905478176593420918833),(1999,1116976830026424440),(2000,8744801638765108428936),(2001,21476401329),(2002,9335178522163913654445),(2003,9335065932723052249140),(2004,1044961022799421573),(2005,828755251041583236),(2006,15168225449),(2007,619027450555899340452879679642),(2008,15089819494548301324294),(2009,891805644750897284),(2010,549697972062271710891632468118),(2012,93098061459254595310223364),(2013,8412724196295184293984),(2014,1116980128896811128),(2015,9150287705672744869909),(2016,8855464099249048592480),(2018,4612122918174616682527),(2019,5111761501465224958596606862622853),(2020,1031425481080340616),(2021,467996952005378106702003716232),(2022,13023910283276955811888),(2023,2150158273491163044391430960373764),(2026,936862535101046920),(2027,2535563671855448907461402672087084),(2028,508960090515554321),(2029,1585329197751697425),(2032,69217238595820629486911508),(2033,8560307165983143174306),(2034,8412526037911579992116),(2035,8855247895680609230900),(2036,1878056573507805204),(2037,1026919682362613909),(2045,9445872512798148518008),(2047,720663361822556296),(2049,1153060605512663197),(2051,1153060604573221026),(2053,31433842382078812268691473),(2054,262463237855265752722788368388),(2055,228702579818544),(2056,860291444757594268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2750553 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8c429872512d5 0x3fa43f447e39bf2 0x91c18f883290a7 0x261c4df89cf1512) (w 0x20ce3078629138e 0x20ce419862912a9 0x1f8c419862912d5 0x12c13a47e39bf2)) (q (w 0xec417787570f4e 0x2a241fa87578752 0x1ec45d78297063e 0x91c18f8fe90fd2) (w 0x234c46787a78c26 0x1f8c46088bf119a 0xf46b547e39bf2 0x17bc7ae82e30dfa))) (q (q (w 0x20ce20b8b0b0da6 0x1d9a3edc7250fb5 0x1d340b188ff0b5e 0xbf43928bf50fb6) (w 0x176430e8b430012 0x38fc4198999063e 0x1f8c30e85d90012 0x2d3c27488a68ecf)) (q (w 0x21562748b4e8fb7 0x27846e087db0585 0x2c2c2f782e30dbe 0x176430f8b43082e) (w 0x1f6e004899b1276 0x1f6a499ccd31219 0x3dda3b3c7e30ece 0x3dda3edc56b0afa)))) (q (q (q (w 0x2eec33882c310aa 0xbf439287db0e02 0x251c30e86df13c2 0x243b389551226) (w 0x20ca3b3c7e30bb2 0x25ac4ae87db8c3a 0x1f8c2ec80090ece 0x23543ed88c68ecf)) (q (w 0x243f185d90ece 0x1f6e7e685c28ecf 0x1f8e09d84eb150d 0x60c419c07f1e7d) (w 0x64a42ac283086a 0x16540b185c313b6 0x28b601e851093cf 0x392a51ac42316b6))) (q (q (w 0x65a532c7ff13b6 0x256c5064a819a4e 0x1d2c656495b8dbe 0x2aae1d4878c9543) (w 0x20ca3b3c6cb0ecd 0xfd2419c283086a 0x7ca557c3f11f3a 0x84a559c0ab029a)) (q (w 0x15dc5fa4ad1819a 0x187c5854ad38ace 0x10742fa4afd8bb2 0x315c4cd4b098ce2) (w 0x383447a4b838012 0xd325ddca3f176f 0x24325e2c80313aa 0x2f125eac8a71df2))))) (q (q (q (q (w 0x56c5dd86f90dfa 0x28fc6ee46fd8b02 0x1be43928bd49777 0x16fc725858d1776) (w 0x1bf40c9878b109a 0x1bf62a3856b0afa 0x1dbc3918bab1e49 0x2c2459d476f8cee)) (q (w 0x3dec3a3824f137e 0x23d43b782c305d6 0xd3c1a6823f0766 0x1b14363833f0e0e) (w 0x261c4e383810f22 0x59448683e71276 0x9f40ad816302be 0x323c2c686969613))) (q (q (w 0x24ec3b782c3191a 0xcfc36386c50f22 0x109c7d646978702 0x23d434b890d0916) (w 0x1b14383834d0766 0x27c413e83810f22 0x32b234bc1930f02 0x362410087c50a62)) (q (w 0x243418a859514ca 0xea410283e7139e 0xf5435c83f50762 0x1e043cc8987138e) (w 0x1e2c42687890fde 0x25c07346b98326 0x1e4a073c4c51166 0x19fc495869f042e)))) (q (q (q (w 0x163464687231772 0x24ec0a680e70b86 0x193c10289cf0dbe 0xad43f040e79f7a) (w 0x21b40738bb6856b 0x64c3c5884d0f0e 0xa842088ed881cf 0x8fc04b862d0892)) (q (w 0x109c1a788b31b9a 0x362424584b9098a 0x1c1c4e780e7121a 0x1ae434b86df040a) (w 0x1e043c589f1109a 0x1bf46438b090326 0x39e3b38b8304fa 0x1a5e2b5857d114d))) (q (q (w 0x3b32073c9cd01cd 0xb9416183cf042e 0x22cc1c0833f1d3a 0xfdc1f880db07aa) (w 0x151c25c8a29074e 0x170c486806902b6 0x1ffc0cb81930b7e 0x9f45dd8a3f1276)) (q (w 0x200c0ad81928d73 0x16fc2c68ef88dfb 0x1be62a386f90d2e 0x20cc7f180891311) (w 0xd0426288b30c5a 0xfe44e786c5067e 0x24ec13e85c3040a 0x1dbe31682a0840b)))))) (q (q (q (q (q (w 0x1e4e13e82e305ba 0x1c1c16c82df0edd 0x323419f82c30f26 0x8142c686df07f2) (w 0x2434034815b0df2 0x24ec3ff81970326 0x21243f486b90dfa 0x39c3e88a950f12)) (q (w 0x39e3b38b8304fa 0x1d9c0738c571369 0x39c62b896a81cf 0x1ccc51f40e78ece) (w 0x8140b18932840b 0x1be6269844e8d73 0x1bf60048acb1335 0x1ae437e83a7179d))) (q (q (w 0x1d9c073820512d6 0x64c77b83f081cf 0x10142008a48840b 0x8344ad90068d73) (w 0x39a37ec5730e52 0x3dec1a640e78d96 0xeac1db8ac88edf 0x179e01385e68757)) (q (w 0x1b7c39485a917f1 0x1b2c62b88d48f27 0x216a073c76701ce 0x4ec50447678276) (w 0x20ce09d89888fc3 0xec41a982c707ed 0x27362c08ad49267 0x2a1c28889751415)))) (q (q (q (w 0x6c1ff49758b02 0x108c20e846b002e 0x282620c83fe883b 0x25f2505c1651d9d) (w 0xa5a401c62b1006 0x1ed43f7897d9dfa 0x28a60ca87870f12 0x13ac274846b0801)) (q (w 0x10b421a84190822 0x18a4226844f0a16 0x30fc11c8402947f 0x10fc36184eb0c12) (w 0x28fc2858511006a 0x1b2c4da4a3f8c52 0x2b5636588f494cb 0x2c262b98e1b12f1))) (q (q (w 0x25d259dc8eb0e52 0x43c39485811c36 0x401c4e6497581ce 0x273636f858112b6) (w 0x29925c1cad70035 0x43c08f8b3b12ea 0x1b2c4cd497581ce 0x25d600489751677)) (q (w 0x167400b846b1111 0x39e46e281bf0cd6 0x39c0878a650dbe 0x2a5a444c9750e4e) (w 0x222459d497594e2 0xbbc80648898012 0x2b5608f8ad494e3 0x1b1c1418a090a1d))))) (q (q (q (q (w 0x16045ed837b06fe 0x143a504c3e71e9e 0x81c6024bb78822 0xe045a381f303e2) (w 0x229c3898691016e 0x370430384350802 0x1b0c27584e91492 0x9f43168a870d8e)) (q (w 0x2eee49d89cd0b02 0x91c10b8b291165 0x26fc66b864f1256 0x34fc5a38bb91bb6) (w 0x3ef420c850f0d8e 0x24ec2c086df1412 0x143e5dd8955139e 0xf647bd806f0e8d))) (q (q (w 0x1e2c1fa83f7032a 0x6a466b4a098fe2 0xff40378a290c1e 0x21342458d890976) (w 0x24340b18a09105a 0xe5c4aa831f0a1e 0x48c08785131776 0x261c4e385810226)) (q (w 0x39c56a86cb139e 0x19dc16141a99112 0x6a459d43fd986e 0x1c9c4e641a98012) (w 0x47c365893b11ea 0x2459d81a901ce 0x1fc43dc897c81cf 0x143e1df80d08353)))) (q (q (q (w 0x16e622e84610b71 0x1e4a073ca3301cd 0x15f47b146778ae6 0x2226365896a8f27) (w 0x15ac3c9497d81ce 0x25f6519897c8f27 0x221a0e1c2170385 0x1b2c46a49cd874e)) (q (w 0x25f6519897d1413 0xec01a8fff1409 0xc7c19188a08077 0x28a606380e8940b) (w 0x120624084a9002d 0x2b5639a857314d9 0x375a594c2470bc9 0x199420b86311caa))) (q (q (w 0x2eee27485089677 0x1ada5e2c11f179d 0xb66253866d05b2 0x2f5636f83e91cd1) (w 0xecc08f8bad032d 0x2f161d98bc4975b 0x1422311c23d0c45 0xb6458d4bdb8d7e)) (q (w 0x371216cc68b1cba 0x13342264bf98b3a 0x30be07e81529833 0x2eb261bc4d30b99) (w 0x1afc71d4bad848e 0x15cc6d087050bd6 0x314623584028bd7 0x2ac262bc5a51e0d))))))) (q (q (q (q (q (q (w 0x1f043c64c5d96be 0x323619582c298d7 0x113a674c095088d 0x12c03b4cf3812a) (w 0x2f6e5ed87049a37 0x34fe18f86170b65 0x20ba6b5c42f0895 0x314e10b87ad18a6)) (q (w 0x1932601c2811805 0x1cc08e4d6f80e6 0x35e60398bcc823b 0x25a252bca571385) (w 0xc5c1fb4db39e5e 0x50c28843b7876e 0x135c2678f769b77 0x144447281ae9b7f))) (q (q (w 0x35a66b486d09b87 0x1d2a6eec4cf1c8d 0x205a6f0c1230226 0x105c22448178e4e) (w 0x93c2f34df98c72 0x18e4585424f979a 0x9401385e88bcf 0x171441183f68bd3)) (q (w 0x39ac61e8547074e 0x1fc439386df0cca 0x208e4418849110a 0x37425e6c0110805) (w 0x2f547154e01828e 0x13a45d54bd58e52 0x113c02d84449757 0x60e0c183809c07)))) (q (q (q (w 0x42706c1511095 0x3b2a715c4cd09aa 0xc847864e3b844a 0x1b0c3168eb29c8b) (w 0x398e24487069cab 0x3bca0c1c2830305 0x2ad433c4e6b8766 0x1e44301852a9cf7)) (q (w 0x3a1e38f87210d7e 0x253c4e18d5b1345 0x3a6636586150c22 0x26e274ec5a30a45) (w 0x270c0dd86110f66 0x23bc65389948377 0xeec2a3855312ca 0x272c6878af916da))) (q (q (w 0x343e4d186430526 0x272c5b68b9512c9 0x186c75e882306de 0xe9c4988ab10c86) (w 0xf5444287f107e2 0x6ee69581ba9047 0x6ee0dd8e991371 0x1cbc6e286bd1aa9)) (q (w 0x21b452b8b958b46 0x265274cc6d11102 0x49c47789cb125e 0x64c6d88b6d021e) (w 0x221443d878b13e6 0xa72477c6430da2 0xc3413e825d0706 0x270c52b8cc5129e))))) (q (q (q (q (w 0x21b40ca8b9500d2 0x1b4444288810f16 0xe0c7e58368925f 0x331619c827d04ba) (w 0x253c52b8d2b0175 0x6540878069198a 0x22043c5886d0326 0x24bc4d786d1110a)) (q (w 0x233c40c88ef12ca 0x56c0bd81810312 0x20664d181bb1262 0x154c4678e4d1329) (w 0x272c57c80bb0a8e 0x295c68780671046 0x21ec44089f310da 0x253c74c89af0da2))) (q (q (w 0x233e4d189311d12 0x343c4118b291371 0x213c4f9886d14ae 0x26bc368887b1102) (w 0x208e4d186431d32 0x23be218862d0c11 0x253c13e83810d8a 0x32ac38c860a925f)) (q (w 0x24bc218862d1263 0x2594411894f04fa 0x268c0dd8819119e 0x272c5bf89c28377) (w 0x253c32187250e56 0x18a436c86d30716 0x2592392c1bb138e 0x6ec4e387250eee)))) (q (q (q (w 0x379c3888dec8377 0x23c76e4725851a 0x208e27385229033 0x31da467c31d0b65) (w 0x34741ff492f8d0e 0x2ca6093819295f3 0x170263bc6290c09 0x193c5b64cc58b2e)) (q (w 0x144470085089a1f 0x380618f8e6a9b63 0x1a72735c17b0701 0x72a74cc6510c26) (w 0x81c08283a303ca 0x367c4b841cb8e0a 0x3ace2b386e109ba 0x72e71481cb19b5))) (q (q (w 0x266c759c4e91d65 0x38a41038cda9d7b 0x173475e80091352 0x25c2103c5670ba2) (w 0x1b842b384dd1bf6 0x159c2e682071d8b 0x17441048c12840f 0x2f52104c6e10ace)) (q (w 0x8247148545124a 0x159c10386cb0dc2 0x38a44929002840f 0x1b84114870503ca) (w 0x137c00482070ba2 0x72a104c5670b9a 0x72e2b385d10dc2 0x1d525eac3a11951)))))) (q (q (q (q (q (w 0xe3c4a483f70c2e 0xe9c3278bd5079e 0x1c14380897119ca 0x72c49289a70646) (w 0x1b8423082090446 0x137400484b90ba2 0x22aa104c5670b9a 0x173426f82091816)) (q (w 0x26a2104c0090ace 0x159c2e681cb1d8a 0x263a0e5c2090012 0x1b741e742098d96) (w 0x137c75e86350452 0x118467289710e0a 0x1b7626e86e10ace 0x251c3f686170a85))) (q (q (w 0xf3c191838f07ee 0xe9c49088a90452 0x15141d181e50dba 0x266410384b90ba2) (w 0x25c40e584df1d66 0x173426e846119ca 0x159c380864f0e0a 0x1b2c75e41e58dc2)) (q (w 0x7942768dfb131e 0x137475986e112e2 0x72e0e585670b9a 0x79611d823d0d91) (w 0x81e4ae800912bd 0x148a1c7c6cb1249 0x3c721d1c5a10856 0x4467083ff08b2)))) (q (q (q (w 0x2fd21e7c0170036 0x18322a1c2890012 0x148a2d0c5230d86 0x166c0e546dd8d86) (w 0x65c01385008eab 0x290c426878b024a 0x15b45d540279086 0x105c31c85f692e3)) (q (w 0x1a3c21b86049757 0x6240c083fe97ab 0x28761de8a1c9827 0x8e0ca80230325) (w 0x33963de8d430f7d 0x35610784b301a9 0x1c1a107c5a31e09 0x18743024e298dbe))) (q (q (w 0x14e42c44eb38bb2 0x228a75ec5110a1a 0xc546904ec5812a 0x100c29143138626) (w 0x114400e4ecb8802 0x151c2a9855b106e 0x1fc43c5820488a3 0x8ec09086d1110a)) (q (w 0x217c33142058472 0x130465a46638f8a 0xeec5348362996b 0x35ca534c345074e) (w 0x18a45f74ecd871a 0x3b3e30e85f297df 0x1b6a768cb6f1339 0x25fc4c94ed9871a))))) (q (q (q (q (w 0xe346d6899d16de 0x378c4a38bef12ba 0xfba5f7ced91332 0x3f40c54ed9876a) (w 0x2c8e01a8b228317 0x3b7611c823d0c11 0x3d8a773c9250862 0x2be2775c5b10b56)) (q (w 0x10c459b84451c0a 0x3816365895e95f3 0x183277cc56908d5 0x3bba77dc23d0472) (w 0xb0411b823b0572 0x21fe1c6887e9ddf 0x2dbc496861d1679 0x8f411b82b90dd6))) (q (q (w 0x2417f4b3d926e 0x8ec1c983651dde 0x21fc4928237002a 0xe4e311893a85ff) (w 0xe561ca862b1575 0x20bc59e8a33127d 0xbfc42d8393072a 0x3c00c88bd1276)) (q (w 0x19946c542ff802a 0x79627381e48727 0x7921cac5791df1 0x168c49c41e58dbe) (w 0x18ae1dd89848c47 0x39ac0bd87190a51 0x1b2c41f82390476 0x10c400a800f0032)))) (q (q (q (w 0x3c00c86cb107e 0x10c477d487f802a 0x30f243fc87f071e 0x386255dc6df0e4e) (w 0x12d474f4b3d8af2 0x38661098d8b895e 0xbfa74fc11b1dd1 0x2c2a17fc8bd10fe)) (q (w 0x21fe11e82370c62 0x281a614c5711851 0x17c433d823d046e 0x1c846988738940f) (w 0x8dc15c8a069a63 0x79441f4a07847a 0x5400c800f0d96 0x5400c800f1312))) (q (q (w 0x221412387529dd3 0x183c05d86d110b6 0x187c418862d105e 0x3c00c86cb1dce) (w 0x3ba449082ff002a 0x5400c800f1312 0x1b4459c887a8ea7 0x6400789890c22)) (q (w 0x1d4c49f8651002a 0x3ba41d383669dd3 0x43c11b823b122e 0x23141a38b0c9dd3) (w 0x3ba4368887b13e6 0x1d4c49f86110ca2 0x5400c800f1312 0x3bbe2a586ee9dd3)))))))) (q (q (q (q (q (q (q (w 0x49c41b8e8f071d 0x43c00a800f0032 0x105c59685f49df3 0xd9c1d3893f047a) (w 0x2d22596c2370476 0x2cb4490855310ea 0xe9c368887b13e6 0x245c50383670c1e)) (q (w 0xbfc774892d1df2 0x8dc11d8695021e 0x26243a9893f047a 0x21d600a8019001e) (w 0x1d4c34a861f140d 0x3fa472f4b2d925a 0x245c36580ba9693 0xbfc2ed882f1692))) (q (q (w 0x262443a8b2d0c22 0x2d2600a8019001e 0x246a72fc38315b9 0x397c1c0885b07aa) (w 0x1fc43c5819302b6 0x8e411d86d1110a 0x21d4596861105fe 0x3c4c48753127e)) (q (w 0x1d4e5a480150032 0xcda43ac635140d 0xcde1518bfb012e 0xcda596ca310ea5) (w 0xaf411c82370572 0xcde18f81d8857b 0xe9c1da8bb5122d 0xe2c15e4b49846e)))) (q (q (q (w 0x2d2465089130c82 0x1d4c43a8831127e 0x5400780190d2a 0x1d4c3148b2c857b) (w 0x15d428842bd857a 0x21d62d18b4a8ea7 0x18a415e8df71251 0x2d261c58d72965b)) (q (w 0x15cc6d08e7b17b5 0x2f6e6f288dc976b 0x20fc11e823911dd 0x3c59689890d96) (w 0x8125fdc0150032 0x26244908bfb0186 0x5400e82ff165a 0x20fc0f2800f0032))) (q (q (w 0x3c59689890d96 0x1822061c0150032 0x1d542f5841d086e 0xd9c0aa8ee3176a) (w 0xbfc0c680c3074e 0x8dc11d82b90d2a 0xaf4494823d0472 0x2cb44c486cb107e)) (q (w 0x1ca400a8019001e 0x1f5a061c2bd1252 0xf4a0aac60f140e 0x81615c82c10186) (w 0x2cb4160c6cb1311 0x17ae00a8019001e 0x1d5611b823b1069 0x139c745815b10f9))))) (q (q (q (q (w 0x1a540aa82bd1252 0x1d5459689890186 0x17ac41f820505fe 0x5560078019002a) (w 0x1d540aa8beb1241 0x30c49f82050776 0x5400c800f003a 0x5560c383f88187)) (q (w 0x26243688c9710f5 0x5400c800f165a 0x1d5619183f6840b 0x19ec2a3879f0be9) (w 0x89426f8b3d0b9e 0x24b42d1875510c6 0x221443d87f1040a 0x8dc15c86950da2))) (q (q (w 0x30c15e8929047a 0x2cb44c486eb1242 0x81600a8019001e 0xc7c7458ef707e9) (w 0x22143f88ead105e 0x8ec1b3810f0da2 0x2cb44c48239046e 0xe9c00a8019001e)) (q (w 0x377c49f4205840a 0x30c15e8929040a 0x185c4778912840b 0x2cb44c4823d0472) (w 0x8ee00a8019001e 0x8ec1028575194d 0x30c17f82bd1252 0x3c5968989071e)))) (q (q (q (w 0x24fa061c0150032 0xe9c1da83b317b6 0x1b444428b93069a 0x262449082ff024e) (w 0x8ec061885b165a 0x6400785eb107e 0x81615e8929002a 0x43c08f8e1711b9)) (q (w 0x1b444428b93069a 0x139c15e89290476 0xed4596898905fe 0x20fc10281e5127e) (w 0x54061885b0bd6 0x3b2c061c019001e 0x153c37942058b46 0x148c76b84468477))) (q (q (w 0xae63078a30847b 0xaf6201840111f1 0x183c59045eb8186 0x365455f86fb0da2) (w 0xce457b479f908a 0xce440247d79a46 0x26243cf85be906b 0x114429187d70b1a)) (q (w 0xffc20288351072 0x81471a84030802 0x30c234845f08c6 0x2c645ae44518d2a) (w 0x20dc061840307fe 0x16340bd884b16a2 0x100c20085230a4e 0x117c23182051c6a)))))) (q (q (q (q (q (w 0x114442d80c308d2 0x10143078608840b 0x20da3cfc0c30802 0x3a2c08781270a1a) (w 0xdb46d689890f3e 0x10140ad86c906ea 0x1b7c061840307fe 0x114442d82051072)) (q (w 0x30c20184010a4e 0x1d1a102c5eb1096 0x8f21b6c115024a 0x1e2c424819500d2) (w 0x149c442888302b6 0x11463658288847b 0x11a422f8463040a 0x18d459045eb8186))) (q (q (w 0x1e7c5b788308f3f 0x101434a85431072 0x117c231820507fe 0x2c523ebc0c308d2) (w 0x1e7c41882471792 0x117c20286950dd6 0x14242a3850d021e 0x1f5c06183ff0806)) (q (w 0x1bec31a8f5c906b 0x20e42c0801d1c02 0x10143eb8509106a 0xa141a2840307fe) (w 0x30c234845f08c6 0x11a410282890582 0x76061845f08c6 0x20bc06184011f65)))) (q (q (q (w 0x303436a401d803a 0xe1c19c8c770c52 0x100420285eb114e 0x117c23184690806) (w 0x7600e885b0186 0x11220e5c7290395 0x3aec59045eb89ae 0xcc22446d5888a)) (q (w 0x17bc171848504d6 0x121c73146fb9642 0x51c28647d78d7a 0x4d40a2883e906b) (w 0x5bc0bb883e908b 0x23760a4836290c7 0x7204fc72d013d 0x6c47ccce10022))) (q (q (w 0x1674490c4d31c7a 0x1cb42e88cbf0bae 0x24b603f8a288baf 0x330213cc12704f1) (w 0xeec503c6f715f6 0x18a42168d1e9453 0x44c12381d495ef 0x2cb65c882969633)) (q (w 0x24ba5aec5570b89 0x17b4137492f886e 0x105c13745ed8082 0x14425c8c5091b56) (w 0x17b62f686351fd6 0x3742516c0411459 0x2e442f68bb5882e 0x375a137ca2d04de))))) (q (q (q (q (w 0xc7c76c45ed976a 0x194444b8e369723 0x2f262b88b20976b 0x149c29b84ab0839) (w 0x148a5edc4e71a72 0x14a25f5c6050962 0x425fdc4ad0962 0x4263bc57f0ada)) (q (w 0x348e51685710aca 0x309a2e9c5710ba5 0x13ac6924c27823e 0x10d403f84489a4b) (w 0x16fc24c84c89ae7 0xf440f944c98b8a 0x166c66d41ed83da 0xf462ec8ece83e7))) (q (q (w 0x20d22cdc4311e39 0x15b428548358832 0x1d4e0a187529b2b 0x142a6d0c5750b9d) (w 0x1fd26d6c4eb027a 0x14041ce806f08f6 0x2ae408e819703c2 0xe7609087890f2a)) (q (w 0x14062ec8d651d65 0x359601e81010801 0x37b26a8c72f1aa1 0x322c5034de58e5a) (w 0x3d2418783f49c2f 0x1a243de88130f7e 0x210c3f8878b13e6 0x16d460d88fd109a)))) (q (q (q (w 0x154c4b289590b1a 0x398e7a483f49cbf 0x24442e28b89167d 0x19bc4cb4b3f8aa6) (w 0x11742328588932f 0x390e31a8e429713 0x116622c842b0021 0x23bc42d834313b1)) (q (w 0x17647138eaf04f6 0x9ee3078acf1fce 0x14dc25384831ec5 0x23be18f87da8687) (w 0x276623085791b8d 0x35a6e3c13f0355 0x89c2814e278612 0x133c7ea8be48a07))) (q (q (w 0x28cc4b64be5811e 0x3ab600581529cf7 0x2ec62f18bb10529 0x3abe0c4818110b5) (w 0x216a759c5611451 0x12245914ebb9a3a 0x2c8e13085f10be6 0x326e5c284c51935)) (q (w 0x289a621cc43038d 0x15043644ecf8976 0x150607e81010a4a 0x14ec5ed81070d91) (w 0x139c2a0850b0a1a 0x199c7af41078bb2 0x11125edc41d0a83 0x393c14684310686))))))) (q (q (q (q (q (q (w 0x3baa76bc60f082e 0x10c41468f6b0822 0x3ba426a8eea9dd3 0x3b5c5678fe5051a) (w 0x41e00681069daf 0x11842738eeb1bf9 0x36ac29b828c9dd3 0x245c0838ee910b6)) (q (w 0x187c2f7410789ce 0x3d8c20e8509091a 0x41e2ec84e7020e 0x41c21b861f17d5) (w 0x1492083c5d909ce 0x9444624beb9dd6 0x1efc4b187a10ca2 0x1a54375868900be))) (q (q (w 0x250418a831b12ca 0x17e087801f063e 0x7f2128c4b51c4d 0x2b1c53a81b507ae) (w 0x3b1c2e1858d0b2e 0x258429684ed0ade 0x133c26b84df1ec6 0x17c4b680eb0972)) (q (w 0x11c7458b730156 0x25944ac8e0b02c2 0x21243ce87f110f6 0xc5418d830d1106) (w 0x250419188a3012e 0x22143c58ce3063e 0x7c4ae88c10da2 0x170c2cb845a80bf)))) (q (q (q (w 0x3d8c4b0852d1d8e 0x12e426784d709be 0x584055874b01d6 0x17c0cb819516e6) (w 0x2564005801f04a2 0xc34441884912ca 0x250419188a3012e 0x22143c58ce3063e)) (q (w 0x257446088fd0da2 0x7f66b485c480bf 0x13344b0827b0a8e 0x94670284b90996) (w 0x38141a1817b19b5 0x12d612884831ec6 0x258425a8b731735 0x1e4c7d3856f12ba))) (q (q (w 0x151c25c82511ec6 0x302c7b142518906 0xa3470244b58996 0x14e429147a18686) (w 0x257c25a84310b0a 0x120c1a187a10d96 0x32e443d425184a2 0x1e8650189ee8b0b)) (q (w 0x39ea4f7cb7316ed 0x25746458b7316ee 0x39ec2a385650ad2 0x9444b589611d9a) (w 0x280c2658f629407 0x25aa501c9610906 0x65a5bbc2511bda 0xa603880df0052))))) (q (q (q (q (w 0x258c06fc6511db5 0x183c357863512d2 0x9444b58e7b0972 0xd0c41d46af96ee) (w 0xd0e128896b1406 0x14e4304836b1819 0xbf43cf8f63087a 0x120c60b8d990bb2)) (q (w 0x25ac73d86eb1406 0x37a1b5cb7704a2 0x25a41b589630c26 0x321c4a086af0686) (w 0x151c2e2884710da 0x25ac73d8a030972 0x1b0c3cf40df84a2 0x2502128cdd7082e))) (q (q (w 0x3b1422343439026 0x101c0fe84b9098a 0x2f9c27d84f916e6 0x10c42b083bb03a2) (w 0x25821b5c6cb12be 0x257c218836b1a0a 0xeec2b089ef0d96 0x2dcc27d436b83a2)) (q (w 0x371221ec87b1486 0x1c9c3428e391dd6 0x381413d860f0dbe 0x9ee3758e7b12d6) (w 0x245c22c8c191ec5 0x1abe0168ad88a73 0x1b224f7c4f909f6 0x13b4501c95106ea)))) (q (q (q (w 0x18243478b431ec6 0x10c46a285d90c3e 0x1bac73d896b1c0a 0xdd42954b778dbe) (w 0x155421e43758d8e 0x20c223443d91c2 0xf43c98cec9737 0xa8402f868f08fa)) (q (w 0x9f45248fb30c16 0x10c413d81810312 0x1bac73d896b1c0a 0x250404b862d061a) (w 0x61c19188a3063e 0x1bac73d896b1c0a 0x25ac0c38e04807b 0x332202fc6eb1cf6))) (q (q (w 0xf5c1ec872310d6 0x21b41fa83f707aa 0x221444081210fe2 0xa344ae86d11d16) (w 0x2ddc4b1827b12ca 0x1bac73d896b1c0a 0x105460941218dbe 0x14744b088a5047a)) (q (w 0x23f409085a31dd6 0x245c460803d00be 0x10c40ad8b7712c6 0x1bac73d896b1c0a) (w 0x39ec4b58e0502f6 0x74421e403d8dd6 0x3d8a02fc9651992 0x10f43478e290b06)))))) (q (q (q (q (q (w 0x1a742da864f0e46 0x17c1ec82f511fa 0x10c43d5895112ba 0x33ec1d3839b031a) (w 0xfd41ea820f12c2 0x220443687f107ee 0x1b44442887b109e 0x2ddc4b186df007a)) (q (w 0x39ec4b58e0504f6 0x383c5f5405f8dd6 0x39ec4b58e0509ce 0x2fac70241218dd6) (w 0xf43758e7b12d6 0x2ad43888d52847b 0x18b44f1852b0fae 0x381411e84d70862))) (q (q (w 0x1bac73d896b007a 0x228c18f8941012e 0x14761d3805f0646 0x39544f184150805) (w 0x25c48b84d70862 0xc8c451831f1282 0x381428e84ef00be 0x1e4e3758e7b12d6)) (q (w 0x1e4c7b1862d17a9 0x381428e86c309da 0x25043758e7b12d6 0x3eba28ec05f063e) (w 0x3bc5a380b103c6 0x362c349843d01d6 0x1b1c2768f63099e 0x245c775823d0e46)))) (q (q (q (w 0xf4090895d0dbe 0xc7c4a08097061a 0x83c4b083231146 0x1bac73d896b1c0a) (w 0xc2472a80d683c7 0x2cc07880eb042e 0x8f626b845d012e 0xc264708b73178d)) (q (w 0x1c8c10b830113ad 0x2cc11e80f101d6 0x25841ea80970612 0x3e3211ec4d708ba) (w 0x16fc47e84bb0a92 0x25642c685b50b86 0x3344184cec712ca 0x83c4b081e3047a))) (q (q (w 0x250428e898507aa 0xc54191831f1146 0x212402f830d0636 0x1b4443d88831486) (w 0x25ac702827b031a 0x257436f86eb1cf6 0x35fa02fc03d0242 0x342c70241e3811e)) (q (w 0x1bac73d896b007a 0xc6c4248308847b 0x26142d9888307b2 0x121c71483a70da2) (w 0x257413d84470912 0x23f4775803d0242 0x78c11e851b0b6a 0x39ec4b58e0509de))))) (q (q (q (q (w 0x245c02f88c10dd6 0x38a419185588243 0x37c26b84851146 0x8f4775827b0242) (w 0x1bac73d896b1c0a 0x381402f88c11ce2 0x17e3758e7b12d6 0x284c7d383071cd1)) (q (w 0x2584311820f0e52 0x25ac702891700be 0xf436f86eb1cf6 0x23044ac8342807b) (w 0x105405b849280bf 0x1c9c36f8dc4816f 0x38e2090c03d12d2 0xf44b487270d0a))) (q (q (w 0x38140908eeb0c4a 0x25a43758e7b12d6 0x16c4694403d807a 0x186c49741218d16) (w 0xd040c0837c847b 0x2142178df884f7 0xd0e2c789ee8613 0x2a8a21ec4171549)) (q (w 0x37c284451d89ce 0x37f47758411088e 0x139c219851d00ae 0x15660a38c788a3b) (w 0x2b0a349cccd10d1 0x147420047938286 0x2fac6f78147026e 0x139c0bd8527122e)))) (q (q (q (w 0x1d9e0a687668faf 0x37fc5a580fd0801 0x4c756486b9046 0x142407f8544914b) (w 0x24be16483f481ff 0x14424ebc6e515ad 0x278e28e84110ece 0xf4470855b12d9)) (q (w 0x2584775854713c6 0xf6477a49e38b46 0x27be34483f507ee 0x25b2524c7271a75) (w 0x21ac53e4aa5807a 0x3e22435c4e71b56 0x151c4354a7d8e4e 0x1eaa4f1c9e3122e))) (q (q (w 0x276255ac4191826 0x2766111800d027e 0x2b0e43d89f316d5 0x23a2170c2e10925) (w 0x257c5b5c8c9023e 0x2dde50488c896e7 0x2be20f80af0925 0x2c0e0ae81611605)) (q (w 0x2f9e0ae816116f1 0x1d161ec83d70e89 0x1fd25f5c6cb1355 0x11de27e84fb08ee) (w 0xe9260cc4351e65 0xc1c1c04c799562 0x31e2610c2811842 0xce42ec83810742))))))))) (q (q (q (q (q (q (q (q (w 0x13ac35f82bb0032 0xd8a63cc10909de 0xe8619c83a106de 0x122433d8a9f0035) (w 0xf0c1ac85f30be2 0xaec2ec83a513be 0x42427784eb0d7e 0xe8463c410989e2)) (q (w 0x1b22084c1030212 0x176419c81091212 0x42615d82bf0032 0x6a1acc3bb11cd) (w 0x40c3648dc10dca 0x17c424482e506ce 0xa0416182650be6 0x42400c83390bb2))) (q (q (w 0xe0438b86c88743 0x181c19c80fd0206 0xd9a081c5d90742 0xe8613285f105ca) (w 0x40c1d089e10585 0xce42ec80190212 0x4267d484008207 0x181c30282390506)) (q (w 0x3eba54fc1030bb2 0x1a44558810b164a 0x176474288050dbe 0x11f2085ca9f0672) (w 0x19ec59085f11832 0x242436484f308c2 0x42c08183390bb2 0xffa085ca9f0d0a)))) (q (q (q (w 0xe842f9803f1832 0x40c19c85d904ca 0x422085c10b100b 0xa04610860900c6) (w 0x40c19c85d90216 0x42e0618f608213 0x24da084c5db0212 0xffa43fc0c310fe)) (q (w 0x9a454fc5f316b6 0x181c30282830802 0x42443f81030bb2 0x31e600e883c9843) (w 0x17ca54fca9f04d2 0x1b2413283a10a0a 0x18c1c087171562 0x176454f82830c12))) (q (q (w 0x42443f81030672 0x2fcc16043a19842 0x105c41f85ef0d4a 0x30841d08c191f52) (w 0x42608185d90212 0x19ea1d0c43b1e65 0x17c400883c30d0e 0xfc23e842106ce)) (q (w 0x20f21e1c5d907fe 0x17cc13482050d0a 0x201416186e90786 0x18243028edd0502) (w 0x4241d081030672 0x40e08484310bb2 0x1f32084c0c3126d 0x2d8466043c389da))))) (q (q (q (q (w 0x10ee36589ce8843 0x22c2282c6cb12a9 0x2322343c95317d2 0x1b2c4a446a58d96) (w 0xc5418d82b48dd3 0x1f360bb8c4e8e2f 0x2602402c189189d 0x31e241ec3391766)) (q (w 0x3cf25b0c1390296 0x1c641c04bf384ca 0x187c0814c218c1a 0x107620e85ee8207) (w 0x26a2666ce0512d5 0x3752668c99b0012 0x229221cc2830872 0x13a428685090ada))) (q (q (w 0x1416282894899b7 0x3832549c33f1525 0xc743e14cfb827a 0x31e4312844a9a53) (w 0x113a69dc40107fe 0x35a62088d5389aa 0x1bdc176847314e9 0x1ef46a183f707e2)) (q (w 0x11ce5058b7885db 0x1b9c7f1411d823a 0x187428046e78d7a 0x24dc31283be8a03) (w 0x89449e40c38186 0x15942b888a6877f 0x35618280d4926f 0x218a182c57315a5)))) (q (q (q (w 0x16740e5486382f6 0x8de11b8d648397 0x33ea3b3c14f0ecd 0x15c461b4ad38292) (w 0x76e39381da986f 0x386216cc72705b1 0x190c3314cfb8b6e 0x12d626984b48c87)) (q (w 0x167a331c5b10f41 0x11ac1e7459f842e 0x8e611c8af8879f 0x20f2235c45d15ed) (w 0xc7480547a19ee6 0xbe618e82f8907b 0xc4a0eac11303a9 0xfc01d42b18562))) (q (q (w 0xfe15883188077 0xbb2158cd3719c9 0xbec06b42ed9a6e 0x3542189c0f101d2) (w 0x185c4e8431989ba 0x49c4b64af792ae 0x13dc5974af991ae 0x3a940f64ce5876a)) (q (w 0x34dc35740e381c6 0x1502357c4f909f6 0x1b945fc45418826 0x2ac463f4bf98e5e) (w 0x35461dc8d5698ff 0x1aba6abc0c31561 0x18544ab46af97da 0xbdc3034d659382)))))) (q (q (q (q (q (w 0x23e217bc6bd1212 0xf3a6bfc1c50382 0x166c11e8c0b0826 0xadc62a423d8d2a) (w 0x2b363978acc98ab 0x1bca6c5c6cb13a5 0x168c7c5452f8a5e 0x2e433784929bab)) (q (w 0xb1e16385e49bf3 0x37fe30f841b0be5 0x2932706c17b1301 0x387a526c5d90c3e) (w 0x33b42f94e198276 0xe0270fc2610846 0xafc19a4e278312 0x8541384e398576))) (q (q (w 0x1cda734c5af1cab 0x272c01547378c76 0x3a966bf81ee9d0b 0x2f2a6e3c08f1b8d) (w 0x290c5de4ead80ea 0x65c0ec8783047e 0x3423084f2977b 0x18d43618dd10f3e)) (q (w 0x3b7659e84588f3f 0x3ba627485651b3d 0x362a77ac71506f5 0x57c3fa4ef79bca) (w 0x13f45948a0b1a8e 0x1fa43f58a430e82 0x32b4521888c8feb 0x351c0af864d08ee)))) (q (q (q (w 0x22367118b291416 0x101c6c786751641 0x22343c18a4309fa 0x33041d383a50586) (w 0x144c5cc85510fea 0xe962ec85db09ea 0x3b1c46185bd0d3d 0x21b44268f3b09f6)) (q (w 0x1e1c3c58a951486 0x3b1a2dec31f0f06 0x11dc22d8a431086 0x282c6a3815f0c9a) (w 0xe942c985bd1652 0x25b457c88d71c46 0x272c08183e712fe 0x176c4ab893f1316))) (q (q (w 0x1a144e886910cfe 0x3bdc4db8d8b1b32 0x19d42098d8e88ef 0x24fc48486e51ed2) (w 0x1a4423b85bd85fa 0x362c77b89b71b32 0xe943c48c1c88ef 0x40c4b68af91652)) (q (w 0x272c46b8163063e 0x1a144e8893f1316 0x362c6cc86910b7a 0x25fc77b89b70b2a) (w 0x183c4ab8477121e 0x37ac4e843a59b16 0x362c1d289c10c26 0x1ebc41343a592ae))))) (q (q (q (q (w 0x104c2f544778c9a 0x17ae0478f228b7b 0x362c73d838714cd 0x1ebe34a8d8b1752) (w 0x2a547a0886f1381 0x20040c984270f06 0x1cac3428c428feb 0x1b942d7871e911b)) (q (w 0x18ec1f3888c9187 0x1fd40b1888d921e 0x3bdc4db88d715f2 0x362c4ab87af068a) (w 0xe345d48a668f5f 0x1ebe6c586950f5e 0x26dc3d785951119 0x362a3d7cd8b1dee))) (q (q (w 0x2c3c73d47f58c52 0x3f3a446cd8b0fea 0x1d1c3b74a679d8e 0x21344008b9302be) (w 0x23bc2e1849f0d02 0x262c4e585930976 0x26dc3d789d1074a 0x1bc44681271dee)) (q (w 0x1d2a340c95700e6 0x1dbe56c845b1632 0x1dbc2a884791949 0x2ca23b7c1271c46) (w 0x290c3c5884314ce 0x1a043b784fd104e 0x262c4e5806f00e6 0x255c4e8831f074a)))) (q (q (q (w 0x26dc3d781271c46 0x2ef2340c88d1dee 0xcdc12389c10bb2 0xc7c1d281270d02) (w 0x22343fa87af13a2 0x36f446b43a592ae 0x3a141d2cd8b074a 0xe946f188d68d03)) (q (w 0x183c340476f9b16 0x4bc40386188d03 0x262c4e587430aa2 0xe941428d8b0d9e) (w 0x3bdc4db876f024e 0xd0459188388c33 0x56c1bd87af845e 0x243c1f38f650c32))) (q (q (w 0x26dc1c586810b2a 0x3bdc1d28d8b1382 0x29047b287ae8c33 0x56c0b1890f07ce) (w 0xe941c586191fc2 0x27043b781270d02 0xe944e5802b1b16 0x200c0ad85de8c33)) (q (w 0x362c4e586190056 0xae3b78127074a 0xac1d287f71b15 0xac1c88e7a8057) (w 0x3d52015cd8b074a 0xe96212839182de 0x10962ac86c71849 0x6b60d681b30722))))))) (q (q (q (q (q (q (w 0x1b3c6c58d551355 0x15666b285d915ee 0x1bea2efc4311de1 0x18662ec8afd082e) (w 0x1a062098fa10bdd 0x288a37dce4d17d5 0x274a3b7c4e90aca 0x1bee4db8de50df6)) (q (w 0x2faa3d7c18d1e69 0x5240d647f59d52 0x171c3fa41ad8f5e 0x26dc6f289d3035a) (w 0x6142f546fb8df6 0x3cd40a481af1ba6 0x15642d94185831a 0xc3471c86db13a6))) (q (q (w 0x3af406b848301d6 0x2e241168c5507a6 0xe9c6428a2d03ce 0x327473e8bb308fa) (w 0xce40b7817712ce 0x16ec0a483a50722 0x6140ce819f0df6 0x20e20c2cc83035a)) (q (w 0x1e8473a8135189e 0x26ac0bd893f1c1a 0xce40c2899d0056 0x51409a889a830b) (w 0x165c3e0419f8672 0x63479a8184835b 0xe460bc8e66830b 0xe960b884ef10f9)))) (q (q (q (w 0xa147f38d2b1fc9 0x306c2c6852487a7 0xdec55285598d8e 0x17c2ac8f108bd7) (w 0xc3c55285530562 0x22143c587f107ea 0x220c424887b13e6 0x6341cb83d30da2)) (q (w 0x17aa02fc96b050a 0x220c424805f07aa 0x6341cb83d30da2 0x2d2a02fc96b050a) (w 0x278c158c5bf0b1a 0x220c424805f12ba 0x17e4b583d30da2 0x1b4444188490561))) (q (q (w 0x278c0ad896b1dae 0xc7c4dd42b192ba 0x37ac3b389691916 0x16347758def0a3a) (w 0x139c4f182b11696 0x282a158c15b12ba 0x3ec4326806f00aa 0x11dc5f84055824a)) (q (w 0xbbc179805509f6 0x1f0453a878d07ea 0x1562c7859308b6 0x210c44a80f91a19) (w 0x210a07cca431572 0x13e42378d0d17da 0x257c103802b01f2 0x37ac4b440f992ba))))) (q (q (q (q (w 0x1b2c4b5840f1d32 0x16fc17a884710da 0x2b243c6812f07ea 0x3ec41b68b790ffa) (w 0x1fc43c587bd1416 0x13e407c895912ca 0x350c27d8125022a 0x257c103895d0056)) (q (w 0xbd474c834285e7 0x25a43de83f514ea 0x282c3c4883b0fde 0x25ac3e08b790f1a) (w 0x16342c9858f025e 0x21344398c1b0d96 0x25644b28d4305e6 0x13ec092811501f2))) (q (q (w 0x25744af82070056 0x282c5ba8c1a85e7 0x225c44a878b1092 0x13ec08a812505e6) (w 0x81c015895912ca 0xbce07c895d12be 0x145422d8fb10325 0x350c02a85930b1e)) (q (w 0x22543de8a0b1836 0x2ae43f8878b1086 0x3e417988271486 0x25944ae82070056) (w 0x65a02ac95f12b2 0x25aa07cc1931ade 0x19745d142079bd6 0x2d72179c3170772)))) (q (q (q (w 0x164c2c7845b195a 0x163414643438c92 0x212423bc5bf07a7 0x81c76b86d11106) (w 0x14564b4895d13c6 0x19f22acc4dd1599 0x36d2173c2e70922 0xc8c3e145eb8e5e)) (q (w 0x19762d1828c8c93 0x19744b089f708ed 0x1dcc64f467d93c6 0x257433e8e048df7) (w 0x2e1233ecaa50ca2 0x89446088a31a4e 0x14a42e7815b0446 0x154c4b085a3096a))) (q (q (w 0x1b3c66684310a8e 0x1ebc2c286d08f5f 0x184c33e836b11c2 0x1a4c74c436b954a) (w 0x182c284867f080e 0x10d460c82830d86 0x36e43148e1910b6 0x151c4ae86510c26)) (q (w 0xc7c552855b11c2 0x16146f289608b0b 0x25aa2c2c36b12d6 0x35cc3b3467d9bca) (w 0x344a349cae90822 0x101c5d847af886a 0x1134222827300d2 0x3d8c347842d0c16)))))) (q (q (q (q (q (w 0x1ebc3b38a3f0ada 0x131445186290d26 0x2a9432886130972 0x385c50d895d12d6) (w 0x184c2c2867d12c2 0xdac18f8aa50ca2 0x1a4e7eb84f88b0b 0x184c4278d091549)) (q (w 0x21b41788e988feb 0x204c5f387871796 0x86426388fd00ea 0x2a9430989590b76) (w 0x366a178c585063e 0x154c02a47f78c52 0x1e4438f47fd89ea 0x3014396858d07aa))) (q (q (w 0x26c30089e905f2 0x89447e88a302c6 0x257c46082850432 0x3bfa401c069084e) (w 0x2f2c17c83ad0772 0x12fc22d864d0842 0x311c2eb42f9863e 0xbe4451808b10b6)) (q (w 0x113c21a80691006 0x1ff44b0846b088a 0x101c20587f712be 0x176c4ac89650fea) (w 0x12e431484f50d2a 0x23b4328875d1182 0xbe63098aa513e6 0x219440882f10bad)))) (q (q (q (w 0x3d144b087c10ee6 0x151c2a9854f0aba 0x92434a895912ca 0x3a6424d86130f62) (w 0x3acc47082f910d2 0x25ac2c286511182 0xbc618f8aa506d6 0x1b72210c36b0cf9)) (q (w 0x306c0e384310b1a 0xbc4210896100aa 0x210c4348e990cfe 0x230475988e105f2) (w 0x13d418f8aa50ca2 0xdac4b585850c52 0x101c42084f880ab 0x154c2628ec5089e))) (q (q (w 0x12e402a8ecd12c2 0x25ac2c28629154a 0x154c50d405586d6 0x184c18f8ecd12c2) (w 0x398a178caa50ca2 0xc7c50d42f99026 0x108655286510c26 0x23f2235c8131e91)) (q (w 0xfdc1dc846b013e 0xc7c4ac896507ea 0x34344b084210a8e 0xbc44608eb311c2) (w 0x21c43f8878b1092 0x161402a86a310e6 0x184c18f836b12d6 0x353a02acaa50ca2))))) (q (q (q (q (w 0x11bc5648a750ff6 0x154c4f1895c813f 0x18d402a896285e3 0x107c288436b92d2) (w 0x250402a8ed4883f 0xdb61b684fa8843 0x1082237c3311919 0x1cb439b89691692)) (q (w 0x148c36186d48843 0x153e24285f689f3 0x39ea0dac1b50219 0xbc6210896105e2) (w 0x39ea2aec05512d1 0x161621089611cbe 0xac4273881d1bdd 0x2504460858512ba))) (q (q (w 0x16fc426878b190e 0x163421089611dd6 0x1b5a178ce7b05e2 0xe3429386c71dea) (w 0x258a178c2f102f6 0x1cac4b4805512fe 0x175e64389410dae 0x113c3f58069031d)) (q (w 0x238406f86350f86 0xc7c3b3850912c6 0x145428e841100aa 0x25741588def021e) (w 0x3bac2eb88c10b0a 0x250473d842112c2 0x63e178851b190e 0x216a103c6cf040d)))) (q (q (q (w 0x1544b1841b1cde 0x2504219820712d2 0x1572103c18f190e 0xd420a89630a72) (w 0x14a42768c130836 0x250448b82070a46 0x13e201ac18f190e 0x25a402a89630862)) (q (w 0x63c4a08e7b0dd6 0xd66f58035190e 0xd40c7c63b06d5 0x3d8a01acc871282) (w 0x37c25284d71776 0x1d4227844b1146 0xd43fe895d00d2 0x63c21089611cf6))) (q (q (w 0x14241378e92840f 0x37440198b0a84df 0x1fbc3e142b18d86 0x1d9c0cb88e10f12) (w 0x16c158850d021e 0x9bc06f8e43089e 0xa1402a831f12c6 0x39ec01a87fd12ba)) (q (w 0x81c0c7842112c2 0x37e643894080b7 0x15402d8a7312b9 0x10844b08e7b0ffa) (w 0xd606f8969006a 0xee418b8d031e15 0x2bd46f5803480b7 0xd40c786d8806b)))))))) (q (q (q (q (q (q (w 0x28ac725403581be 0x197c3ae40df8b2a 0x238a0c7c85f08b6 0x28041c0420784b2) (w 0xbc64098b9e84df 0xdae25a8c0f1d75 0x3332210c0351111 0x81c7d544b5806a)) (q (w 0x145648b864704fa 0xa7c7e482dd1361 0x3734310875b04b6 0x604702451b84fa) (w 0x1d6c103885b0a3b 0x145428d862d113a 0x9f401a896b122e 0xd428e896a840f))) (q (q (w 0x146e21889308a2b 0xd0428a8381096a 0x381228ac62d04fa 0x306436283810a36) (w 0xd44b5827d0c5a 0x14740c48ccc8a3b 0x1a4c4ae451d806a 0x101c20c82f50936)) (q (w 0xfd4378869d0d46 0x290c4f9886d0086 0x21ec440810f0fe2 0x25943688e8b110a) (w 0x25ac01e896d12b2 0x19fc1374043806a 0x21b41fa869d07aa 0x2214440815b0fe2)))) (q (q (q (w 0x2b3c32886d10086 0xb744b4825312c6 0xa847c8830d05b6 0x147442d82590122) (w 0x245c15d82c50a2a 0xf44b6862d04fa 0x2a3c460803512d6 0x257a021c285040e)) (q (w 0x10c42c682078a32 0x1a446018eb7084e 0x109c1034253922e 0x3adc556858d0a42) (w 0x1cfc1c0815b0dce 0x10c558827d0c5a 0xc5404f4207922e 0x1a6c2f184bb0636))) (q (q (w 0xdac32889610d3a 0x12d43d9843112c6 0x81c33f868512d2 0x21b412982c30732) (w 0x220442789f313e2 0x2594368887b10f2 0x25ac01e896d12b2 0xe040ad86e7006a)) (q (w 0x2ac413e862d0e7e 0x7c00589170086 0x25ac6ad8e04813f 0x2b3c04f4207806a) (w 0x6240c087b3040a 0x81c4b4842112be 0x10c558873f0702 0xd44b589170c5a))))) (q (q (q (q (w 0x147c1c0404384fa 0x81e2ad85c4813f 0x94e1618909169d 0x3472137c48d1641) (w 0x18942188eeb09aa 0x258c02a8969017e 0x2302083c941020e 0x1b0c4b08e711cbe)) (q (w 0x250405f8d550b46 0xf44b6895d0086 0x176421886d486d7 0x258c210c41b0c3e) (w 0xf41b5896900aa 0x1c8a02ac0431282 0x15228ac52b0c06 0x15625a8043020e))) (q (q (w 0x16342d18c1b12c1 0x13d41b584b4820f 0x3abc48b8d3886d7 0x25b228ec4b500aa) (w 0x220c424803d020e 0x3f9c25a851d0da2 0x10c01a896b06d6 0x230402f8960807b)) (q (w 0xf44ae87d710ea 0xd425a80551d5e 0x1efa01ac0431282 0x4fc1ed403d861e) (w 0x15617685c48087 0x146202fc9111a41 0x187c30c410782c6 0xf6e75086b686d7)))) (q (q (q (w 0x169434584d10e42 0x30f42b385770512 0x1b7c49281e90cca 0x19ac1ed870883d3) (w 0x12d630889a087b7 0xa242e485c707b5 0x2fe43428c571b8a 0xf6e36f89250526)) (q (w 0x14662b385770511 0x14762ce85a50511 0x1bea032c0650895 0xe143d0451f805a) (w 0x2ae05580ea8a43 0x112a29cc5b119d5 0x15c420f455d956a 0x16160bc8aa2883f))) (q (q (w 0x39f2212c19d0849 0x26722e3c339070a 0x31e22e4c9ab0056 0x28522ebc14d0276) (w 0x2b5c53c4619829a 0x217231ac6e50b56 0x31e223cc5e108f2 0x18ee59b84311736)) (q (w 0x371c0d5808318f1 0x197e2b88a6a8c8f 0x10bc222467d8292 0x30c459b8c788d27) (w 0x31e21c8c17b0722 0x396a36bc1890302 0x1b7620a808f0c4a 0x1f4a373c42d1e39)))))) (q (q (q (q (q (w 0x1b2c474472b824e 0x303c0f984588e6f 0x189477341f38302 0x6160c288d68eb7) (w 0x1d9e2a9855b11cd 0x14aa3d9c6cb133d 0x1f6469047d388b2 0x1fd636589a08faf)) (q (w 0xe76660839d0fdd 0x231a3fbc3a913d9 0x2df44c747fd97de 0x176460c48039cde) (w 0x12346c748078c3a 0x176451a8b350846 0x106c27c44238c3a 0x31e4211898f0862))) (q (q (w 0x1c2c3888803100e 0x37ec30e85d9038e 0x40c01a8b511f32 0x363c171825289f3) (w 0x108c20d8dff0f3e 0x278431b81090bb2 0x144c081861d1f32 0x48c3a5480389f2)) (q (w 0xd0c63c80f901e6 0x1d044248c191416 0x266466087eb0fde 0x17644b78995128e) (w 0xd45a883b50c3a 0x306463c481d8206 0x13e4401881d16fa 0x17640e3870b0c6e)))) (q (q (q (w 0x13e67cc8dfb0c3a 0x17645be842318f1 0x10c420d86d49007 0x172473782050dab) (w 0x13e44e888071006 0x17640e3870b0e22 0x13e67cc8dfb0c3a 0x94a36ac5d90da9)) (q (w 0x37fc36a879f04ce 0x42408185d90836 0x99e30e89e10c6e 0x13c43cf84131be1) (w 0x31e41a08e6f181a 0x1c44081880304ce 0xbf42ec81c70e16 0x208427c8f991bf6))) (q (q (w 0x176460c86370c3a 0x2d444cc41c78c3a 0x94a133c8d313a2 0x28c40e342fd93c2) (w 0x13bc6d441c78c3a 0x17641d0847d0682 0x1c2c40143a18c3a 0x18742ec8c191bda)) (q (w 0x9c62d7827089f3 0x180404fc6c7013d 0x17644f082531562 0xf4417181090c3a) (w 0xdcc29445af9b1e 0x18246fd8c170e22 0x16bc2ec861d0c0a 0x16bc20d86d68b5f))))) (q (q (q (q (w 0x17c438583a08c03 0xe866fd861d0bb2 0x12246fb8e531c69 0x18042808bfb0742) (w 0xe860e3861d0b5e 0x232c5a684f91321 0x2084518872d136e 0x37ec08180350c3a)) (q (w 0x118427982fc89f3 0x18742ec8b210846 0xb8c135800d0212 0xbf61e881031b1e) (w 0xf464be8733133d 0xbf420384f91acd 0x17644108dfb07a2 0x26da17ec1030c3a))) (q (q (w 0x29fc63c43d19bca 0xbf2211c10911ca 0x18dc7cc81c70742 0x2acc3f0801c838f) (w 0x1e0c4f986f085fb 0x13ce12388c48743 0x13e66dc8e190039 0x140634784370cc5)) (q (w 0x27e22d7c57b0e11 0x313c00e46018b1e 0xce40a2813510c6 0x18161dc87c4803b) (w 0x1876473800911d1 0x210a31bc3e51869 0x28cc13346d5913e 0x3382378c38d006a)))) (q (q (q (w 0x379c74a85370962 0x139c6d58431051a 0x12c436b8a588963 0x215463c44b189ce) (w 0x1a1c67a890b138a 0x3062343c7e90f06 0x227c343470b8d86 0xed44a98bad11e6)) (q (w 0x1cce1da889e8d0f 0x215447989c518f1 0xc5c7a4890b15c6 0x1ccc3f483f71236) (w 0x1bc03a8b791162 0x91c0ea868700e6 0x260c4e18953076a 0x17142a38bba8d0f))) (w 0x10b425c84d719c2 0x112c22788b11086 0x18a403480750e66 0xf3f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,207993875794555023565875363844),(3,548888),(4,16979255381),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,6789217054780308725846),(17,153933305790469),(19,1589821251701121029),(20,84634842762101855451463685),(21,138546787311701),(26,1474612),(27,66800826099900788803485832),(29,544759511011474145549510393989),(30,14610298719827592052777),(31,2271892346101135253292024943034417),(33,5903665252851260727429),(42,63145470000283397004509128841547497532),(45,68726255099945),(47,63140865378314569076675581791762399248),(50,1044942876897771655),(51,139104395632802),(59,885524789128048197636),(68,8560068465856640852101),(79,968389931717607590),(81,1842034377115516977),(83,33852911673054519103692804),(85,62870636581019528467644549),(87,71334740884036637108084869),(90,59243748473242993550229637),(91,8707854109071897763973),(93,8412530502476195242009),(95,16175055063),(97,163),(104,139104396050594),(105,113260906021007),(106,122608365469839),(111,3579082729298824781846),(113,623994324093756118122775158932),(114,186923151433795),(115,9334863232798682423321),(122,26296055177628833498177540),(124,123622995624126564679229460),(125,1139536613564719249),(127,41542878107970445532528149560772698246),(129,1876149),(131,12617996332615759814681),(132,1966243),(133,1335396),(142,983009019209995691254937231378),(144,139104395911375),(151,119687567288493311217205314),(170,118209446723743),(186,999917328065093785),(191,140753663271088),(193,104465551319175),(194,138550612819992),(197,7895918115861831000198),(199,555403963680349886941672969790262272868396),(200,4095654608808867905580),(205,113812742332561),(207,7342632903184512917653),(211,3910993494594822594566),(212,130870057134768111030018056),(214,1002763471934474052088797610015),(218,7748434234164989026331),(219,2150128559605231334346751075393563),(221,876630),(223,139104395993295),(225,626464157218677831915835392145),(227,2040037),(229,16980386011),(233,139104395952316),(234,391842307055493139),(235,10367538570177045381128),(236,31433842382078812268691464),(237,139104395690157),(241,950348592085876873),(242,139102651064483),(244,77380587593330983593230422),(246,623988277361513036796581281932),(249,1013428127349883027),(252,14430126215),(254,544992736026787920),(258,968354193227153521),(259,1585335794821365789),(260,117661972242516),(261,67405731857672160349945996),(262,1139534412461129885),(263,139103322169534),(279,124807321944214),(280,125359158239381),(281,136901949825159),(282,186922681524277),(283,896314743211597958),(284,8560257639583797534873),(285,1711436583985127484),(286,132506520920279),(292,89464348029139843910148101),(294,1387164214124453908),(295,107604728590813164038463493),(296,76171514195260164309352596),(297,1017928976185000098),(298,10773348927599370608644),(307,76171182027723709994508341),(309,810742502202318980),(310,1026915284316102788),(311,623994324093810188260768194756),(312,8080529676185585819798),(314,161631296610310),(316,3210116307782694330393),(317,118209849376915),(323,132506722025638),(324,981902380337037398),(326,14899929301),(329,16980517054),(340,1139547055904981088),(341,68725987065885),(342,104465551245447),(343,9335137987016877424799),(344,574473397090852727759310225545),(345,132506722255014),(346,3910993502291873857566),(348,16980582505),(350,7932829618957179732100),(352,1116972980930379863),(353,102266259734690),(355,13134568226422339805229),(362,126034501461787381667758092),(364,1139543210768965794),(368,4787215711312213236697871265726632),(371,138554371768461),(372,626470504595802700874704461969),(374,7708107968795103873711117114556476),(376,46525130010744942251767831227258888217),(377,563005484932898857),(379,9261337509268737589410),(380,53174799168554637821224831493932834841),(382,4462657532085520261415322724122737),(383,1335320),(384,113260906135695),(385,508960090381336593),(386,1139534415615606868),(388,8449568166842706763911),(392,911234489795985227493329715241),(393,515045321926098099812703469702),(396,132506722246832),(411,34155991511547983381561352),(417,1010265462141191375150966825026),(420,2287666510257906286612),(428,954848891298807869),(431,9150598491985956544632),(432,137452846440607),(437,76171182104318444536496296),(438,122416283436329225825755142),(442,999917328065257639),(455,14362632313),(456,1080982120418246809),(457,139104396026020),(458,1013431426018992285),(462,279804675418570056375554252825),(464,154489773195323),(465,123709488251087),(466,123709487784083),(469,1819512527667970077),(475,175924880678941),(479,8892344075504718160017),(481,1139534965237276850),(482,111225344864159680141066285),(487,8302016736099391078512),(488,138555176222816),(489,14430150751),(493,77380587593328783831343190),(494,105014904504479),(496,8191196629828961018006),(497,97868280225942),(508,97867676246166),(510,344407298506296692558429452282793032933533),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(516,6678505075586893078685),(518,130857119236286),(519,1459221259950268420),(526,71335183677961896652873934),(527,1013427027905249413),(528,1135039062862389381),(529,72542818049827886584610948),(530,64382089111533783996244101),(532,222656339697670),(540,15168299143),(541,136355548889175),(542,1031445275242373267),(552,981902380337037433),(553,75566645376010738036424871),(554,1117025213370474616),(555,104465551245351),(556,981902929958592674),(557,15053020595190753755202),(559,923326993851793540),(561,932334193106534532),(563,9298244508218461790415),(564,986377388634980484),(565,5679337158002905140103077129609241),(567,1085469776657268881),(568,193520556818509),(569,983009019209995691254668738564),(571,1585385280629383260),(572,4132561602806427197444),(574,108312969494662),(575,9150598493086474805368),(576,1076480171736342663),(581,12618009843414641926169),(590,86441664455166845994090518),(600,1121528263040737392),(602,8412679134459850465366),(606,435579043897361968613270922093486078681105),(612,106397868842561390946910224),(633,15385071003414905135145),(636,990909026547056753),(640,17181630671),(641,9445818456959310045329),(642,136353804517416),(647,16980517096),(650,75566055048672431817678998),(652,9335065932723589333078),(653,1044953323869094038),(654,1013432526067826774),(655,262470492258846274375257702421),(656,99516071198868),(663,1711436584253612092),(665,4219251282054889266484086431613062),(666,1878052727834763290),(668,1117015317564457080),(671,614066016483033818049145937940),(672,16175112397),(673,9335034403677772824780),(678,1153060609606656188),(679,8560320689428623818916),(684,132506251944089),(686,8560257641232393846920),(687,9150598493085333971064),(689,968390478251327518),(706,118211594100871),(707,633901772937351095292698001564),(716,9150670546281929171064),(717,132506252402884),(719,67101729398243836627697809),(720,1071978771534889126),(723,7637672709877039988872),(726,9150589481488032718968),(727,9445872506202488275101),(729,66527433293872),(732,1008928926440464542),(734,8560320687229130383496),(739,117110136406169),(740,138552828133500),(745,9445818456958840709280),(747,1080981019094589574),(750,13023964332519596982357),(751,1044953325009838225),(755,1031448573777354916),(756,13134568226422339477509),(757,132506252460252),(758,70126147105799939059515524),(764,6198808653876867432469),(765,123709689569413),(768,4612172460519632625751),(770,15089999660526044921902),(780,117112082505861),(782,1139528367697264668),(785,139104194666711),(787,124809201172684),(789,563016480854622237),(794,66499000721092221556990084),(795,12349489327),(797,8855405543662833311876),(801,37480722248663321169739820),(803,72541452842130601743122578),(804,1441220607818833937),(805,76171551124783157739258078),(806,15089828501747556081668),(810,279807395833728110513388732462),(812,74959267587870612826202232),(814,15101255893),(815,123709353992340),(816,13134824933800324931652),(817,1153052360920654022),(827,1139534415078375583),(828,1080994217999302828),(829,1135039063399170220),(830,1013427027905519769),(832,8560320698774472671368),(833,201218077605934),(835,326706466347260365676872047159756198420505),(836,175930249535519),(841,1044949476652384391),(843,9335169515514951745656),(850,117657945710616),(853,1139543211775533218),(855,8458705741915910259467380671029326),(860,8560050447608498405508),(870,26643202134),(874,1589826197825953833),(875,131955824976004),(877,16712081592),(878,1085491219012984965),(881,1139547061341298808),(883,132506252337348),(884,117659019452456),(888,75264487663030884618862689),(890,1153060608063275196),(892,1044958822367002760),(893,262470492258846274375257702404),(894,1139534415078375581),(901,15570985095),(902,118211795779732),(903,176480005619772),(907,4169441576857368928286),(914,16711868629),(917,1697903792319922201),(921,1878069770868662313),(923,117658214146076),(925,1585320401457291293),(926,1540314091997552710),(927,1044933531384750242),(928,3449113),(929,414377896640167956),(930,1751958533391613983),(931,1823994134176776196),(932,132506252443855),(933,1842008532686258180),(934,270242367599198228),(935,62870046267194771252543621),(936,130856582103199),(937,1013427027301343385),(938,175929444237329),(939,3910993503941611020297),(940,193529012559964),(941,16174571606),(942,1711436585126027349),(944,3318025),(945,15089616805076205092868),(947,954848891298914397),(949,3350797),(950,3481873),(951,1013430326977274009),(952,3547409),(953,14352044320389790793794),(955,2039989),(956,1585320401457242127),(957,3252503),(958,25994340227052891329839108),(959,3318039),(962,2629913),(964,3514649),(965,3547417),(966,1819512527466668073),(967,3318043),(968,138001461330070),(969,8301994186211859808392),(970,3514653),(971,3547421),(972,3383583),(974,3547423),(975,2776769483683977731620686079008271680860790793),(976,101167217688724),(978,3350821),(979,4169441597747754246164),(980,3252519),(981,14430150806),(982,7674638256169058181253),(983,127557308653703),(985,123159664599136),(986,3481897),(988,3547433),(989,14499618272979467206722),(990,1711543788650594349),(991,1783483730447679532),(992,14942340130748496445506),(993,175930249445405),(994,1842030525603495980),(995,1860038329325281306),(997,229252201357332),(998,101167016386695),(1001,67103426737417438857805974),(1002,139104395632813),(1003,8458042135331401508539025821548560),(1004,229253879308365),(1005,34156213156237184156172336),(1006,614081130122138649675026276472),(1007,68725651234847),(1009,139102516387987),(1010,175926021627933),(1016,3547457),(1017,1445708812404367385),(1018,125358687854692),(1019,1387155418434150425),(1020,3252549),(1021,3318085),(1022,136903425425432),(1023,1261055726500126740),(1024,3468379737509561810964),(1026,118209849475207),(1028,279249566853939220),(1029,132506051076246),(1030,3318097),(1031,175925082054687),(1033,119996218156275477900419097),(1035,76473450421188897732288669),(1036,959367885968556165),(1039,187470893776944),(1041,122060220833990),(1042,414377898989232148),(1044,68725651243056),(1047,756685010740740136),(1048,1026900988382969956),(1049,74961259836229473207877752),(1050,117112082473093),(1051,954843394345042004),(1052,1134987379439861884),(1054,3837107434709196111889),(1055,963850593599782998),(1058,7896021699202881994838),(1060,3514721),(1061,684627416702812184),(1063,3416421),(1064,1071984267415191718),(1065,1445711009280237588),(1066,10671497351),(1067,1008886589873487968),(1068,68726725001276),(1072,89464348029142593159110694),(1073,84122774044758),(1077,999920077985456290),(1078,3481969),(1079,1387164214124421140),(1082,123709488275606),(1083,107598382910851808959569961),(1087,15369674915),(1091,1387164214594281513),(1095,138548934582325),(1100,1085493419378909320),(1101,7342632901535245418628),(1103,1878056573977665577),(1106,810733705035423879),(1107,1117012568181407864),(1117,9335133490567028842706),(1121,140752186753183),(1127,544992733543342097),(1128,1031445275242373253),(1133,68727060791341),(1134,7859159753297432559769),(1138,887298197302730884),(1142,1711436584656183373),(1144,130857454657702),(1148,8855419053362740609158),(1155,138551283908638),(1160,1711436583582441549),(1162,1116968032187777040),(1164,46732801343517),(1165,175930249560117),(1166,1116976830361927800),(1167,9150242661430939549736),(1168,1080987620258488526),(1169,118210788761747),(1171,123314344747336099095494722),(1173,594282856124500891624589729940),(1174,7674566198024459092103),(1175,175926021693485),(1177,1441321209106374676),(1178,1387164214124249093),(1179,9150598491986426708088),(1180,139104194666718),(1182,8892344075504718184593),(1186,77380144857964065217847501),(1192,120410953269398),(1197,140754468700333),(1208,120410818732189),(1210,9445872508949924954269),(1212,77380587588826834210037908),(1214,139100301754455),(1216,828760199515095190),(1218,66527433310268),(1220,1116972980930379896),(1222,13134550210374026240036),(1227,9445818460806594298029),(1234,1711436585125765173),(1245,436900847075950640),(1250,117108659953811),(1252,10921224654903010828329),(1254,1387212595857367081),(1258,626473226892776360600414953525),(1259,999920078253432979),(1260,8301958157964865118341),(1261,2892057),(1262,828761848849604741),(1263,104465954152598),(1264,15571132591),(1266,3023205),(1267,3579060207449779937300),(1269,3579060201952221798408),(1270,1387155418501259289),(1271,6490680590218210865775342847918111),(1272,3383639),(1273,3416445),(1274,4612172460519632535612),(1276,563009333559541852),(1277,563005485268844621),(1278,140754468847806),(1279,131401304367238),(1280,130857454428326),(1281,75566202640642170125074599),(1282,92368641335345),(1283,4612194984565083177001),(1284,136349643104280),(1285,1261055727171215367),(1286,140754468831452),(1287,6936791021115222950025),(1288,56826191963905616159858828),(1289,123709488226454),(1291,117112082702469),(1292,138003004956805),(1294,1387177408263856153),(1295,169328347684889),(1296,1013411081899679880),(1298,153940822007830),(1299,262472003637517751443241058334),(1300,4612194984565083021341),(1302,120960574595205),(1303,9298285049410932687038),(1304,16980582632),(1305,2072825),(1306,8560320698775479427205),(1307,123153624793184),(1308,169882935853116),(1309,7932847631706153353351),(1310,101166211129494),(1311,1121517267790200980),(1312,101167016435862),(1313,3416405),(1314,436900846606131229),(1315,1062975421309026473),(1316,139104395894989),(1317,436900846270644272),(1318,15369691302),(1319,1017897084441133080),(1320,10920940921525658525704),(1321,16174932134),(1322,860234262098911257),(1323,1657456612388724777),(1325,3449173),(1326,194067829268500),(1327,123709354033357),(1328,140754468831420),(1329,123709487759495),(1330,136354475016279),(1332,55617266225352479594938429),(1334,1153054010859290784),(1335,61151627840759840220177423281523654704),(1336,2150098845115095135554319323021316),(1338,262470492037476332793191841836),(1339,1261030437329993745),(1340,968383332164452484),(1341,7047471480609208246420),(1342,1139543211775852706),(1344,544992731194359816),(1345,132506722099366),(1346,21476401200),(1347,1139527817807241364),(1348,4169419057209629024276),(1349,6198831172421740118044),(1350,959381083127947397),(1352,127557107761288),(1353,105015374389413),(1354,3416373),(1355,9445872508949925167261),(1356,1013431976714248337),(1357,2793781),(1358,3726656680787848798228),(1359,4868352778273971378819967776604294),(1360,2292174757820739162940198124306436),(1361,118211594076295),(1363,117111746961555),(1364,8855464059666629992472),(1365,14905446626656480796713),(1367,14906410425567597281333),(1368,12819202210),(1370,118211795787938),(1371,936862535100989575),(1372,3514709),(1373,139104396026044),(1374,1153060607593250925),(1375,3449209),(1376,37783101282031964128772113),(1377,207266331369517),(1378,116010826121366),(1379,9335052421375286984858),(1380,1819512527466643500),(1381,139103322153148),(1384,67103020796430335752716433),(1385,959366236432547864),(1386,1139543211977121952),(1389,85838345315539249942134796),(1390,12349366422),(1391,4612194980716322660377),(1392,68725181423645),(1393,563003283292266521),(1394,14020088508101866258492),(1395,1711436584387575837),(1396,117111746961556),(1397,176475643224084),(1398,309519165997544756919495245870),(1399,68725651185700),(1400,21476286524),(1401,9187433413538822389784),(1404,9297969744653746610197),(1405,3121473),(1406,15369674916),(1407,950360688592978068),(1408,954862087519248519),(1409,262463237929012188375112933380),(1410,954842291477291049),(1411,2629929),(1412,9445872508401511735444),(1413,1044961022799683748),(1414,1711436585461653564),(1416,4612172464368527114300),(1417,1950127363832848409),(1418,1711436585461653596),(1419,13540387581146570522690),(1421,140754468847838),(1422,1004420928631373854),(1423,118209849475231),(1424,76171182117838041390874820),(1426,1139514621721690274),(1427,3449129),(1428,1261054628464893974),(1429,13614165527149926465572),(1430,31433842382078812268707848),(1431,229256563753020),(1432,9445818456959444263057),(1433,563003285909930044),(1435,14429659283),(1436,229256563884092),(1437,1139543212245557396),(1438,1013431975707672733),(1439,1711436584387780685),(1440,1139531116677685405),(1441,1139538264443338957),(1442,7859209291242790887558),(1443,1139514621251829917),(1445,122060220833942),(1448,563003285439946777),(1449,563003286044246076),(1450,169333179719700),(1451,563000536660877337),(1452,34088887427092),(1453,8560320698775009263749),(1455,9445818464106941382829),(1456,1080963426908545158),(1457,66498779337645340180627590),(1458,154485410668564),(1459,176480005750844),(1460,68726724927536),(1461,7895909108658213396501),(1462,208915598770229),(1463,563012082606710825),(1464,1585329197751713809),(1465,7896017197252722999317),(1466,2150175607069896720337864199553028),(1467,136353804386328),(1468,1787965337157812228),(1469,68725651185684),(1470,137454121820307),(1471,563012083076472873),(1472,208923115102300),(1473,75566055071188231870718099),(1474,1261030437330010129),(1475,1531292599292960836),(1477,21476286526),(1478,103366442524836),(1479,1387155418031357977),(1480,11806479219254102499369),(1481,3547445),(1482,16175079639),(1483,154487558414356),(1486,1711436585126060123),(1487,14610298737421724516418),(1488,851279847053607069),(1490,3023201),(1491,34156139369260889183748144),(1493,1062975420436390052),(1494,3726481016211514793992),(1495,10920981453922841731110),(1497,828761849185280148),(1498,15938549891767659626549),(1499,990909030104408212),(1500,626473226191728006767756697757),(1503,137454927200415),(1504,3023169),(1505,67102393472023290916814995),(1506,29139004497942),(1507,1531277205324406804),(1508,5111761501465225093738135687962820),(1509,31433842382079911780335624),(1510,65894242622850079749456006),(1511,270245116378267668),(1512,3579091736498750930966),(1513,1261037034399776787),(1514,127558517186767),(1515,7748348669620493910163),(1516,56494056015493839417948360825565659140),(1517,8892362087703735025869),(1518,9445732860525622345887),(1519,563012082002788393),(1520,563003286044188725),(1521,235299515310100),(1522,7637834838364650610821),(1523,14647012049144898576388),(1524,175925887311889),(1525,138552827412601),(1529,9335083949869669720237),(1530,981901280825409620),(1531,9445818464106941358256),(1532,16175079643),(1533,131406069620886),(1534,1531292598487195673),(1535,72845455265533977341075592),(1536,127558718374054),(1537,15570878639),(1538,963857191877664901),(1539,66497856833787026402869393),(1540,1044936280163795106),(1541,15101288663),(1543,14430027923),(1544,1117010915222388856),(1546,111225787599528250737033264),(1548,15571107975),(1549,1585335794821480533),(1551,940890047122979238019804659749),(1552,8338932732897218838678),(1553,2039992),(1554,6789217068524942598277),(1555,11363757328497979400217),(1556,1153045213960839328),(1557,1153060607928934560),(1558,828750302903738501),(1559,6641530511650326749316),(1561,139104395968702),(1563,1153045214564884685),(1564,1603389776219381796),(1565,846777897163235461),(1567,127558516547719),(1568,959382182505652377),(1570,1022420481855627428),(1571,1013431426018943123),(1572,123709488152726),(1573,72844459150362295791755409),(1574,1080989263015518249),(1576,65894242622850078675615876),(1577,515036255277603405470345863208),(1579,16980385999),(1580,140754267127919),(1581,8264843990133075779605),(1582,77380144857964063808282786),(1583,13577312604388730724400),(1584,127557308579975),(1585,131951059410985),(1586,1445724207446794300),(1587,828761848782536854),(1588,563003286044188692),(1589,262470492037476332793191866409),(1590,9445872480361213501602),(1591,1585335794821341201),(1592,9445818464107209556049),(1593,1139534415078768788),(1594,1585335794821480477),(1595,995412629462950021),(1596,131951194325124),(1597,1950106469487812616),(1598,66527433310256),(1599,1153054010657570978),(1600,140754267390015),(1601,12148007065),(1603,2039977),(1604,8855464092651978825812),(1607,8338820136309062156450),(1608,130855172726950),(1609,34156213174255431157792848),(1610,140754468593854),(1611,1878069771674361916),(1612,32988905996324),(1613,34155733495824480477560849),(1614,846777897163571333),(1616,563012082606768169),(1617,3579091732646768836616),(1619,990910129817165981),(1620,140754468716734),(1621,8560289167529297100950),(1622,123314603042287727034376258),(1623,64079746868077093224218708),(1624,1139540462862303411),(1625,1878069770600489028),(1626,111225344864159682825822285),(1627,1585320401323122719),(1628,1878069771674361948),(1629,990909030104211613),(1630,1139527817807437981),(1631,1153045214430617760),(1632,175929444237353),(1633,175934544945193),(1634,12986944727638283509791),(1635,77380144799411770892746909),(1636,307041168527758110209454997532),(1637,959366236432547868),(1639,9335169517714511872120),(1640,1139547059529613432),(1641,16980385951),(1642,563012082606612509),(1643,1117018059497611305),(1644,1531277205727518788),(1645,8080633278769633886343),(1646,1153060607257723039),(1647,1585320401255964703),(1649,1261054626988498963),(1650,15385147554161062486037),(1651,1080994217999442092),(1652,936857587298803857),(1654,1022438075987951764),(1655,279807093712985205293581991984),(1656,118211795656837),(1657,1044949475913834641),(1658,1261055726500126728),(1659,122060220809375),(1660,14430126287),(1661,7933032301282316247190),(1662,139102516822221),(1663,1585329197751697485),(1664,990909030104211589),(1666,123709488152729),(1667,9150292209824074612856),(1669,14899929238),(1670,1585335794821406800),(1671,208923115102261),(1672,15385147569556574478372),(1674,1513271053555212304),(1675,103366241058964),(1676,72544109475047531231707272),(1677,1438954134037080383492),(1678,127557309087877),(1679,8560316187478465282246),(1680,277330608654923736974124138512),(1681,1013427027972497541),(1682,117111143178387),(1684,1441220602986995729),(1685,16175112407),(1686,8560253137630484267094),(1687,112713230590085),(1688,9150666055327424430270),(1689,1135025313731870844),(1690,14899929223),(1691,208915598762076),(1692,999917325649100932),(1693,729663413110751364),(1694,72845455265533977341075596),(1695,66528037273641),(1696,64382089111547529435299997),(1697,208915598639163),(1698,15973785815),(1699,1261054627659587589),(1700,175925014814737),(1701,186931204554819),(1702,1135029716073283614),(1704,175930249420817),(1705,1085495067304034440),(1706,16175087831),(1707,1564844),(1708,1585320400517718047),(1709,16174997673),(1710,14698602694),(1711,12986944727637142265879),(1712,16175087814),(1713,12544240884268098854917),(1716,1085495067840979080),(1717,1044948926157881479),(1718,10551960982613777358867),(1720,139104932864184),(1722,122060220809369),(1723,1080989266169765993),(1724,1261037035473543173),(1725,968382783885197465),(1726,13577312604388730871825),(1727,72543150154257864512987270),(1728,4169450606599229636625),(1729,34156213156237184021954608),(1730,263407994123715282749315435502526718220154642180120607),(1731,62870636653085369849487496),(1732,1585320400987488287),(1734,129757943210180),(1736,118211795796118),(1737,1071984267012391062),(1738,986405430476644500),(1739,104465953898535),(1741,127557778931908),(1742,120960709206212),(1743,125908847075538),(1744,8302034749398522790045),(1745,9445818463007429894320),(1746,1153054010859307168),(1747,1531276106215890964),(1748,137454323122354),(1749,120960574963845),(1750,120960574726291),(1751,1531292599292960835),(1752,574473397349116151990498689177),(1753,1080948030725062686),(1754,1153054010859307228),(1755,1531270603892400133),(1756,120960574529669),(1757,990909029164490905),(1759,981899629007347752),(1760,15571108047),(1761,544757999374593286346489528452),(1762,140754267545822),(1763,720662262310944901),(1764,1153052361591742654),(1765,1153054010859184318),(1767,169330495365149),(1768,70126147096801536703266948),(1770,1139534415548571810),(1771,125908377288852),(1772,127557778833544),(1773,9335178530960543547549),(1774,127557241544840),(1775,139103321890973),(1776,15089733919008555704326),(1778,2040033),(1780,8412679160296561352741),(1781,2040049),(1783,117112082899092),(1784,981897982155882520),(1785,237502900961340),(1786,175926021529617),(1788,72845898136035275568423069),(1790,122060220809351),(1791,125909249327237),(1792,508962286787174429),(1793,127557309071495),(1795,8892402627796626940069),(1796,111225344864159682556985361),(1797,19948751844240868136501252),(1799,139102651064525),(1800,1139527817807241369),(1801,1085495067438252168),(1802,127556503273607),(1804,120960574529683),(1805,125908847075476),(1806,1031445275242569881),(1807,70126147137343278460076165),(1808,77380144857966262831538351),(1810,125908376780947),(1811,968378385436033159),(1812,139104060407996),(1813,132505782591621),(1814,140751515803838),(1815,936857587298803845),(1816,130857454723238),(1817,1135039063399170237),(1818,1008926177124515936),(1819,1711436585126035509),(1820,131953946140840),(1821,1013431976714281105),(1822,123709689569415),(1823,16980582641),(1824,72845344589573134576918664),(1826,89464680084040120937947153),(1827,127557309161608),(1828,720660063086346375),(1829,1585320401323089951),(1831,125908847091925),(1832,97867676172351),(1833,14698602646),(1834,67103463518287554891948182),(1835,101167217819798),(1836,140753663410387),(1837,1085495068646211720),(1838,1153060608801079458),(1840,8301863581822666064020),(1842,125908376821907),(1844,8080529675635695755414),(1845,968378385436033177),(1846,8855432568010047725680),(1847,14899929235),(1848,14430126233),(1849,15101255833),(1851,139104060448988),(1852,139104060448981),(1855,887310291930628229),(1856,8855405520568055570473),(1857,122060220711065),(1859,1153043564827492502),(1860,12148088982),(1861,544992731194376212),(1862,995408230879887496),(1863,125908511531156),(1864,1044958821762605192),(1866,959382183109771397),(1867,1013422629388877957),(1868,111225787599531549271654441),(1869,7464798320405253631385951831597073),(1870,123709488251078),(1871,14647097636781151133702),(1872,105016045478050),(1873,1531292599292960788),(1874,39881302513753237893680934626924855430),(1875,99517547618454),(1876,122060220833945),(1877,8707908163811694452869),(1878,31433842382079911780335633),(1880,1031445275242807444),(1881,4612194984564613259293),(1882,169880721203220),(1883,1126030763625906338),(1884,120960574496901),(1886,76170591736445543856177300),(1887,130857454813319),(1888,1153060607592603709),(1889,131957302001805),(1891,1585329197751640141),(1892,828750302635253896),(1893,8191322731717166416004),(1894,16711950489),(1895,18777495616069006712212121279420448798),(1896,76170148564171179724021801),(1897,7859141725702904152197),(1900,1441220604396478512),(1901,13577312604388730732585),(1902,557140121105158535093331165341),(1903,7933059319581075726472),(1904,111225344837124888237309997),(1905,1139534415213011140),(1906,1139534415213011077),(1908,125909182669013),(1910,1842030525804879918),(1911,1711436585126076507),(1913,454896551270416425),(1920,1441214007326769193),(1921,13577312602189103489072),(1927,633901773822790251698073624663),(1929,208915598762037),(1930,11363649242107258052628),(1931,5608368697541545656344),(1932,1008859096579031064),(1933,1008905832602189920),(1935,122113314174700370147098665),(1936,132505111412932),(1939,49187358565167906820731697376048496644),(1941,3910993502291739598854),(1942,124807321796758),(1948,16174858406),(1949,1387137825308483604),(1952,16175112390),(1953,9445818456959310078105),(1955,1387177408666705956),(1956,1783483730783207455),(1958,75566055012632637669105814),(1960,140754267545790),(1961,1319609671501783044),(1963,12544258903614410760212),(1965,1085497267938148548),(1966,626467786025566774630070681732),(1967,132506990715076),(1971,76472970796814341418229908),(1972,1135026966690889852),(1974,1117016417612955768),(1975,139104396091554),(1978,1153043562746863769),(1979,981897982156013608),(1980,6641539518845151330325),(1981,1819512527668027438),(1982,756690507694317608),(1983,8264952076524132671509),(1985,8855247886883912065045),(1986,42041906563379013144303608042341171345),(1987,9445872513898734149794),(1988,1153060607727730850),(1991,8264848494286016135264),(1993,125906699329705),(1995,139104395952301),(1997,175929444253713),(1999,1116976830026424440),(2001,21476401329),(2002,9335178522163913654445),(2004,1044961022799421573),(2010,549697972062271710891632468118),(2012,93098061459254595310223364),(2013,8412724196295184293984),(2014,1116980128896811128),(2015,9150287705672744869909),(2016,8855464099249048592480),(2018,4612122918174616682527),(2019,5111761501465224958596606862622853),(2027,2535563671855448907461402672087084),(2028,508960090515554321),(2029,1585329197751697425),(2036,1878056573507805204),(2045,9445872512798148518008),(2055,228702579818544),(2056,860291444757594268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2750553 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e43618dc11cd9 0x1e7c5d688f30c32 0x254c31486870832 0x269c07389d11366) (w 0xe3446986f10962 0x26cc3bb80351846 0x379464381c7137a 0x2dbc4be88d68963)) (q (w 0x391a343c8cd1192 0x13e42b68f771b7e 0x250c4508e0b008a 0x21241a146f180d2) (w 0x1d5403587ef0e96 0x47c46f8ae90de2 0x253c08781230226 0x2d444a383b51286))) (q (q (w 0xfdc4d280a28de3 0x21243f488970686 0xed43e88a951726 0x1f141d081948eef) (w 0x269415a43a18c9a 0x210c3c589f319ea 0xc6c1d08343109a 0xed41fb891b062a)) (q (w 0x65432683428743 0x1fac3f787411092 0x2d5409186f10742 0x39c4ab86510eee) (w 0x250c4a688bf1292 0x12c464381c7129e 0x18a41c38035071a 0x1d2c0378b2c8743)))) (q (q (q (w 0x12e451f464d8c9a 0x1bc62df85c30a8e 0x194c4c689e50621 0x164c656845b0b8a) (w 0x219c30986f10b1e 0x282c5388bae8623 0x1e2c3dc8cc107ea 0x1934188884d0fe2)) (q (w 0xc7c07389cb0b92 0x91c0898123021e 0xc4601a8b6f0c26 0x160427c870b0a15) (w 0xc444d58b73131e 0x43c314838d16de 0xc461c38035024e 0x2124505874b0685))) (q (q (w 0x33043f587ef0e82 0x268407389c1076a 0x48c1c683111372 0xc461c380350226) (w 0x25cc5b780e71315 0x243a326c03512f6 0x1ebc42a84b913ce 0x15fc6ee8f688ca7)) (q (w 0x1a432984f90ada 0x20f419b888f116a 0x172412386131512 0xd407386291382) (w 0xd0a329c387071a 0x1fbc3a0884901f2 0xed44dc8cc10fd6 0x193401a865316de))))) (q (q (q (q (w 0x2eba1a1c38d070e 0xd3c3e787b51e56 0x6ec18f885307ea 0x1bc54483b10752) (w 0x37a44d08613066e 0x71c32683110686 0xd41c684b1190e 0xe8434383a1070e)) (q (w 0xd41c684b1038e 0x1d5c14b4311870e 0x1ec466083f5175e 0xc7c30982470fd2) (w 0xd0e18f8ef2866f 0x23345b78a3311ad 0x321c45f84b1038e 0xe361c68387006a))) (q (q (w 0x251a1d0cd1b052d 0x19364ab8b510e4a 0x264a329c7250621 0x101c6ec46879da2) (w 0x764521806909fa 0x27041238613066e 0xc7c3438b51024e 0x71c32686530c52)) (q (w 0xe1c01a84b1190e 0xe3418885130376 0xd20eccc231466 0x14c0d340bb8176) (w 0x69e5b789aa80a7 0x2a22188c55b1451 0x28da19bc3b3023e 0x213c61c438d8d9e)))) (q (q (q (w 0xd45b7838c8c53 0x26b44a58c23070e 0x321c6f284b103b2 0x15a400841c7838e) (w 0x28e478a41d98af2 0x37ac0e3438d876a 0x15bc2c18bf4838f 0x193644f87828963)) (q (w 0x32ba329cb510175 0x3a62343c8e70296 0x244453a46f1863e 0x24751802a8e17) (w 0xcf409e83668e4b 0x10c03d8402867b 0xc8c525407b8356 0x182c240844c8eaf))) (q (q (w 0x5e463c479f8896 0x1f863478dc88f63 0x5c00d82050a85 0x8162bb85730022) (w 0x34e23d8c7b11a71 0x36520b8c7b102e2 0x10b40cd47b189d2 0x200e61f8c608337)) (q (w 0x19444f98c1f1a21 0x160447448078aa6 0x7646238400903b 0x17ee2fd8d1c9043) (w 0x134c2658e3d1799 0x10d461f844a904f 0x20f60088c509077 0x1e7a420cf7d12ad)))))) (q (q (q (q (q (w 0x1f0a030c05700c2 0x28b457f479f863e 0x23a2423cd0102a2 0xb6c05e48538776) (w 0x23e205ec0ef01d2 0x311c2b482db802e 0x6c16d485b8af2 0x1a3c2d88b1a85b7)) (q (w 0x18a631487e890bb 0xfd241ec0171079 0x160c16d485f8fe2 0xea45ac48658ade) (w 0x15ac2be82da90cf 0x267c5a8898e8afb 0x21f66ae8e3490e3 0x222653b89db1fb5))) (q (q (w 0x17342ea82230b15 0x3862446c46508ba 0x28e450e488f8aea 0x209a44ec561077a) (w 0x3ba46cf844f09d6 0x16046dc48a3882e 0x22d616e8eaa9163 0x1b842b580ff0a15)) (q (w 0x1b865c086b681ff 0x2e7c3a58be717a5 0x11623a5c59708b6 0x6046078aa71ca6) (w 0x139c0fc8db9105e 0x33e47bb41819226 0x2306273857f0ada 0x3d32462cc9d0069)))) (q (q (q (w 0x16dc56848e18b6e 0x23be35f850c91c7 0x17e646f85f9178d 0x324247cc6251c61) (w 0x23f621a81830506 0x1b5c3e984ef105d 0x14bc17647d39226 0x32b426287629213)) (q (w 0x24460e389548ec7 0xc6248bc4171b61 0x248c41743198c4a 0x246e2738def1d2a) (w 0x246c28480571d19 0x33e47bb8d910822 0xd248dcd5d09ce 0x388438e414f829e))) (q (q (w 0x845bc49238d1a 0x2b6c0b2815f025e 0x1e540c9819718ea 0x1f2c5f187831086) (w 0xed45b24925823e 0x5060a080349263 0x27d249fca431d45 0x65a4a0c4c10cae)) (q (w 0x152c5a949599262 0x196c26189f492bb 0x76462381568987 0x51c20f41578aea) (w 0x196e1f388c2883f 0x1eaa4afcddf0069 0xd74152496182f2 0x7dc15a49638542))))) (q (q (q (q (w 0xfc40c98315073e 0x1e2c3f888db0f86 0x7de1dd879703ba 0x15846f9879703c1) (w 0xf1e1e38034873f 0xd2131c2630069 0xd9401a425784ae 0x25964ee803486cb)) (q (w 0xd24b3c9df0069 0xe1c01a436386c6 0x5260a48034870f 0xd21b3c3670069) (w 0x284401a436986d2 0x54e1a2815292d3 0x5620a5c14b0069 0x4e401a4159868a))) (q (q (w 0x4d609a80348273 0xd209ec13d0069 0xd6c01a4145828a 0x5460a8803486b7) (w 0xd21aec35d0069 0x283c01a425d84ba 0xe0e1c1803492d7 0xd21c2c3850069)) (q (w 0xd5401a43398672 0xd5e1ab803486ab 0xd219dc33b0069 0x97c01a43c18782) (w 0x996132803484bf 0xd2134c2690069 0xd141cb496d9432 0x9ae1a2826a872f)))) (q (q (q (w 0xd21e5c3cb0069 0x2e3401a43c98792 0x25fe5d0803492f7 0xd24c6cc3b0069) (w 0x310401a49a59906 0x26e65d980349363 0xd24decb250069 0x319c01a49dd98da)) (q (w 0x278e612803493bf 0xd24f2cc450069 0x1aac01a49e9997a 0x1f563ea80348d57) (w 0xd2157c2af0069 0x285c01a49f79a2e 0x28466a08034941f 0xd250acccb0069))) (q (q (w 0x329c01a42338466 0x286670e8034942f 0xd250dc3451ba1 0x312c01a4a1d99e2) (w 0x28ae5b180349447 0x2c0251bcb450069 0x3a9c01a4a3f868a 0x296678d80349497)) (q (w 0x3de2533c3451efd 0x3a2401a4a6b868a 0x1026204803494e3 0xd2539c3451f05) (w 0x3d9c01a4a7f9f26 0x29ee53d80349513 0x3d72371c6e30069 0x3ea401a4a8f868a))))))) (q (q (q (q (q (q (w 0x19e0338034954b 0x4042073c34501cd 0x29a401a4aad868a 0x25f61a2897c94d3) (w 0xd2559c345185d 0x36b401a48dd91ba 0x7b61a281ec959b 0x2be2567cd250069)) (q (w 0x1e8401a4ad1868a 0x2a7e54f80348f43 0x336a170c34505c1 0x2b4c01a4ad7868a) (w 0x2b665b0803495a7 0xd2452c3451149 0x40c01a4af597e6 0x38e1a280e28207))) (q (q (w 0xd23b7c76f0069 0xd141b54af79cae 0xac61a282b086d7 0xd20cfc19f0069) (w 0x7401a45c78b8e 0x6160c28034803b 0xd2422c8450069 0xcf401a45218a42)) (q (w 0x10962128034867b 0x17b2343c6870069 0x19f401a45ed868a 0x201e40380348cfb) (w 0xd2423c8470069 0xd1448b4af99976 0x55e1a28156922f 0x1ae201ac9630069)))) (q (q (q (w 0x9f41a0873f0112 0xd160e3899a8113 0xb6a35cc5d91bfd 0x377239fc56d0afe) (w 0x182a4b1c0970c5a 0x1a3c35e86c308a6 0x10de21b85b117aa 0x3752229c1c711a9)) (q (w 0x3344311868f199e 0x274c3948b090212 0x2a344c44aff9bca 0xeec5ef4b0180fe) (w 0x23d4590863912aa 0x151c2ba86c3139e 0x105c70d8dd704a2 0x94632f8aff0dd6))) (q (q (w 0x1922584ccc112a9 0x23d41dd8c970fd2 0x39443f246499166 0x10644c48a2b020a) (w 0x22437284e90a8a 0x113c22687af04fa 0x258c3168937114e 0x3db464b87e91612)) (q (w 0x19241dd89bf0cbe 0x9444df89cf0212 0x2c22044caff11ea 0x19244df809718ca) (w 0x41647a83bb137e 0x41404484df0c91 0x2bfc4e78251137e 0x325c3f487548113))))) (q (q (q (q (w 0x3db42ba8e3b1166 0x17430641058cbe 0x5c217868f096e 0x13e43d886c3104e) (w 0x4141da8acd0a16 0x3db408480890aea 0x273c12889bf0cbe 0x1944514405d95fe)) (q (w 0x4165758cc08113 0x172128c3bd023e 0x132c490405d838e 0x15161da8104889b) (w 0x29d2306c23f06d1 0x3b6c17a849b11da 0x64224dc6510de2 0x3f5c65c464985ea))) (q (q (w 0x25fc60384088f5f 0x24861918b6891db 0xcee19d83c106cd 0x11320e6c53d0399) (w 0x37f476543c19816 0x139c7728c7301fa 0x181207ec8750b46 0x38bc31d453d875a)) (q (w 0x16d40ba46058862 0x16841bb872282eb 0x148c35f85290d1e 0x155c4a045238862) (w 0x18ee02b8d908b43 0x36e44194963888e 0x28ae2738cf89067 0x38b2566c68f1a61)))) (q (q (q (w 0x256c33888a7155a 0x2b2c73c81cb0b9a 0xc42004aad8e52 0x13ac4138445114a) (w 0x367c20b88a31c36 0x4ec22f48a39dd2 0x1a5416d4aeb9b72 0x2a545aa43cf879e)) (q (w 0x2c266d58ab295ff 0xb1a587c219198d 0x16ac38d42c7859a 0x240154b198dca) (w 0xae08180ba8013 0x23d2591c17b0a41 0x162c65f4b258e6e 0x3d6a59ac45d08ca))) (q (q (w 0x117a333c4130cce 0x26aa099c13f0266 0x4fe1da83b3103a 0x207631c825f0bed) (w 0x2d163188e2b089d 0xed447485af1355 0x26a22d7c3a70766 0x3a843594b49838e)) (q (w 0x339465946b393fa 0x6ca4fec55316f6 0x50c6eb4b4d8282 0x273c5bf89d2969f) (w 0x187c2274b5592aa 0x399443f81e3082e 0x2d86241858896bb 0x42387c70f17d1)))))) (q (q (q (q (q (w 0x12941b54b63894a 0x2d74241883d099a 0x1f2a1b5ce6509d2 0x187c48b4b73877a) (w 0x129441e436b86d6 0x18e4523844b090a 0x78c27486c3082e 0x12965ae8e6510fe)) (q (w 0x112c50d8b4316c5 0x105c1b5861f0d86 0x13a443f8b5d03c6 0x3ada1b5c4a51cca) (w 0x12a4253864b15ea 0x120c0e3883d099a 0x2d74413836b1432 0x21fc35f86c309d2))) (q (q (w 0xb6a1b5ce65082e 0x3ba42b88e3d156e 0x31e40418d9f082e 0x12961b588351cca) (w 0x3852253c4cf156d 0x31e4325c0830c3e 0x105c1b588351cca 0x11140418400904f)) (q (w 0x105c3254917889e 0x162404c8a8e8c97 0x100423484050896 0x245c24184dd0c96) (w 0x367c41a88270c62 0x39941b589b1169e 0x10721b5c41710fe 0x10762c486270cca)))) (q (q (q (w 0x23a44d58ae31191 0x1a9c356871a8c97 0xa6c14c837c8d5b 0x2acc08086ad1756) (w 0x375c01881530136 0x107427485370a76 0x120c26e84e1099a 0xdac20b844b088a)) (q (w 0x8dc6d441018c62 0x8de274853b1bae 0xa6e57e85410b12 0x10c432586651ebd) (w 0x4041b584170d96 0x19962b987b28c97 0x192c332829b0201 0x105c37382888537))) (q (q (w 0xa6c2b886cb1dd2 0xc41588dd68537 0xa6a018c4170122 0x107214dc1010862) (w 0x18c42168937046e 0x2bf414d81010a82 0x22642c44101838e 0x17b436180850cce)) (q (w 0x229456b8dd71676 0xdac20b81010016 0x28d40a941018c62 0x142428886c309d6) (w 0x18c41b584170202 0x21470980168203 0x13a450d84030cce 0x14244688e190d86))))) (q (q (q (q (w 0x404318841710fe 0x100c2668308846f 0x21fc275883d1436 0x1a4a14dc631082e) (w 0x182a158c017099a 0x1384353809b0532 0x112c2228b0b0bde 0x375c09d8401080a)) (q (w 0xac41b5887f0536 0x40411b857f0ada 0x2d1204dc4170c62 0x8dc2b6809b0062) (w 0xc631884170202 0x20f41588aa508c5 0x2ba46eb87b10d86 0x2b3c318887f029e))) (q (q (w 0x107204dc4170062 0x100c222850909ba 0x21fc200845f08c6 0x105c0188acf0c62) (w 0x1354701409b8136 0x1b0c50741018562 0x40404d4237954a 0x18c40188237082e)) (q (w 0x2c2c1ab86c88137 0x375c284853b0bb2 0x105c018809b09d2 0x13a441e40318c62) (w 0x16dc206409b89d6 0x8de558871c8203 0x129a14cc13b1c49 0x15144e9429b80fe)))) (q (q (q (w 0x43c48f85810563 0xa646eb86190a12 0xc44e784170d86 0x2c0438788b28613) (w 0x110c31c844112aa 0x16044e98b21076a 0xc420b85470afe 0xdf2184c2990612)) (q (w 0x15c0428059072e 0xc2428484f90d8e 0xdac01889cf082e 0x2074719896a80af) (w 0x3162184c031082e 0x13141818d8307aa 0x2554580831f1166 0xc2430784430882))) (q (q (w 0x1b0c4da8b210e72 0x151c2ba85810d8e 0x14446eb88ef15d2 0x105c02b814f0532) (w 0x245202bc031139e 0x1fbc1d98cc10eaa 0x1a408f81970f12 0xdac46a805711ea)) (q (w 0x15e0818031139e 0x4c00583391135 0x28dc288429990fe 0xa6620b887f0532) (w 0x105c14c861f0895 0x15f4137429980ae 0x176430f8dc10bde 0x9be0188299082e)))))))) (q (q (q (q (q (q (q (w 0xd40a880651311 0x38cc16e8367067a 0x262201ac48d0cf6 0xcf40a880659ad6) (w 0xa6637f869706ce 0x20742f386c5006a 0xc420b863904be 0x28a447a403580ae)) (q (w 0x274c7198367029e 0xc44e784170532 0xd44aa854700ae 0x19201ac48d0c9e) (w 0x99433d8697159e 0xc420b803504d2 0x2c2a01ac48d00ae 0x3632032c6c506aa))) (q (q (w 0x9bc20b8065006a 0xd7457e40358c3e 0x12a404d406584de 0x10d475f84490d02) (w 0x105c43f861f153e 0x3ac467684eb0062 0xd402b841700ca 0x19c43278b54806b)) (q (w 0x2ab45aa406585c2 0x31e451685f50c9e 0x26c21784ab1066 0x386c36184eb00ca) (w 0x18e422380351b3e 0x26d4774844d089e 0x19620b80570062 0x15cc47a825113a5)))) (q (q (q (w 0x18e44aa80650aea 0x26d4774844d089e 0x235401889cf082e 0x19601a805706d6) (w 0x9462238d5d16c1 0x94212fc9411249 0x105c12f89a90862 0x23544c38031139e)) (q (w 0xd402b89c706d6 0x151c4e980650b76 0x1764590425183a2 0x97e01884170c72) (w 0x1fac097874108e5 0x33044dd81230226 0x271c4a0831f020a 0x26a412f8955130e))) (q (q (w 0x23d439f857f1456 0x273c1b588d504a2 0xd44e980650062 0x282c6f042518a8e) (w 0xed412840f981f2 0x2f72128c03513a6 0xf7439c8d310d22 0x27e42c68595121a)) (q (w 0xd2a12fc9d30b76 0x28bc10583a70eee 0x16ec4e3898707ba 0x1bc550420b93a6) (w 0x58c2ca89eb17a2 0x994105890c84cb 0x3ac44aa86bf03aa 0x31e400f814d1c3e))))) (q (q (q (q (w 0x156c2a588f5087a 0x193c213843504be 0x8fc17186810922 0x187c57e8b210bde) (w 0x261c20b887f0bb2 0xc44e78057138e 0x393c4d4803513a6 0xdac46a806504a2)) (q (w 0x7c0738034803f 0x1a5a01ac36b11aa 0x7e00f8e4f1456 0x7e00f80351351) (w 0xd636f87151f0d 0x372a02bc21f0b9d 0x197437440658e5e 0xf1c131836681cf))) (q (q (w 0x39c573894a83ab 0x151c0c0420b876a 0xed436589490de6 0x2db2105c20b11be) (w 0x87e1da83f7059a 0x1b2c4a488c1142d 0x2104573420b8416 0x39c4a5820b11be)) (q (w 0xf4c155420b8dd6 0x1b2c4a480e71296 0x31dc607882e81cf 0x139c0c081f90862) (w 0x237c368860f086e 0x82c4488abf01ce 0x3fa073c6cb1292 0x246c21984590b56)))) (q (q (q (w 0x39c4ab8cfd1226 0x2444365894909ce 0x60622685cc81cf 0xf2a105c3a90699) (w 0x2442128c3a713da 0x2c4c442425f8d96 0x9be0e3850484cb 0x1114417841303e5)) (q (w 0x8f422685fb1006 0x187c2ec89131816 0x153c27241f38862 0x36fc2548e2b0066) (w 0x8f620d8d1d0896 0x20bc41d84811005 0x187c2ec8c0f047a 0x9bc0f984311a8a))) (q (q (w 0x13b43728a0283e7 0x9bc526843103e6 0xf5469841f38bb2 0x8f60e385bb1f36) (w 0x251a14cc92f1309 0x27ba166c0e70bf2 0x7dc6f9403f807e 0x9a6134836685c3)) (q (w 0xc0e24c83b51211 0x2452189f30d5d 0x371c1d2882e8613 0x298a19ec22302f6) (w 0x361219ec33d02f2 0x32cc68888db1c6e 0xd564f986510aa6 0x5c42918d2f1eed)))))) (q (q (q (q (q (w 0x16fc7ed858d1142 0x10c46ae89531226 0xd760bd8dc686af 0x2a8c36380350559) (w 0xd74417817102f2 0x5d447d835512ae 0x1b4443d88831092 0x244c4a789531aee)) (q (w 0x25540f9894d1286 0x39c4a3833d1296 0x8e20bccb370862 0x16c4361862709aa) (w 0x2fc6ae8f391aaa 0x5e4156c6250862 0x2a5c4918b4682f3 0x3ddc1aec4d50cd6))) (q (q (w 0x5e60e38178874b 0x35f41eb85970ca9 0x21b47cd8d4916e2 0x22042a487f11092) (w 0x1b440fe88851106 0x250c4a98d77098a 0x39c4a381f3129a 0x22840e38955055a)) (q (w 0x7440bc82211516 0xd5a0bcc33d1296 0x35dc36888831092 0x252c0f981c712aa) (w 0xab40bc8547067a 0x1c9c36f83a482f3 0x2fa19ec9130242 0x177460d83a58b1a)))) (q (q (q (w 0x25540f9894d0aa6 0xf1e0738947038e 0x7243468f970585 0x13b42d58b19158e) (w 0x255c393833d0ade 0x198a0e4c913078e 0x3ddc19ec4590d16 0x1cbc2e685790ad2)) (q (w 0x7244a584dd0b46 0x148c42d41c99226 0x1a721e3c5a30392 0xfd46a88c5f0c92) (w 0x22043f8886d0d12 0x19446bb86d1110a 0x8644ab895511f6 0x1ca439688a1140a))) (q (q (w 0xf1c2e68e3b0b9e 0x254c0f9894d129e 0x7241e085a30392 0xbd41cd86548783) (w 0x16cc35186a11e06 0x21b444287f107ea 0x220c42485c31102 0x10c46ae43c78da2)) (q (w 0x15241e38a051b7e 0x25344a18d7703fa 0x252c0e4895303e6 0x12e407389470782) (w 0xd9a1e9c1c712aa 0x98c3e9441d821e 0xe6456c82c313ee 0x337c22d8a751dda))))) (q (q (q (q (w 0x33c064831511f6 0x26141fa88a1019a 0xf5411e84b70532 0x244c4a78acd0d1e) (w 0x22143f883d31286 0x1b4444188491d8e 0x71c4aa81f31aee 0x7244a980e7128e)) (q (w 0x119422e83c11296 0x2e4c128842b092a 0x7cc6bb86d1110a 0x39c4a381c712aa) (w 0x33e0bc88bf0392 0x1b444428b9304a1 0x314c0798e0a847b 0xc34502832311f6))) (q (q (w 0x1d8c2e183c70e96 0x2a0427d80490a92 0x253c0938b29049e 0x1e2c0f9894d1286) (w 0x21ec4278a43110a 0x1b4444188491d8e 0x1eea128c0e7128e 0x1d7c2e1869b0942)) (q (w 0x17a42a480790ec6 0x3a2c54084fb0092 0x21b443d884f1486 0x220c4248ec71102) (w 0x38e429942638da2 0x22c23081cf057e 0x9b433c800d0016 0x2a240f882e3042e)))) (q (q (q (w 0x3b0c131810f13ee 0x3a6c38388a10c9e 0x1b7c0678865047a 0x21244a68943129e) (w 0x1b44440886d1106 0x35dc12880e7128e 0xf4c0e3895503e6 0x7244a983c11296)) (q (w 0x3b3a005c179117e 0x343460d83551dde 0x3b1c43d89f30ca2 0x33e36888831092) (w 0x43c27b866113ed 0x2194383864f04c6 0x16342d88e9b0b7e 0x255c36f823d0016))) (q (q (w 0x21244368251019e 0x21ec4418881109e 0x71c4aa8d770da2 0x253c1e0894b07a6) (w 0x251c0f9894d1286 0x5e445f851301ce 0x2442005c1c912a6 0x24d2067c1f31aee)) (q (w 0x36c1fb4179825a 0x2e005826e81b7 0x72612f8b951291 0x97c4a482ad0599) (w 0x73e0e4894b0016 0x237c42183a50e75 0x251c12f89490016 0x290c0e741f181ce))))))) (q (q (q (q (q (q (w 0x7260e4894b03e2 0x290c42483570bf1 0x1554368887b1106 0x2c46f80e7128e) (w 0x71c4aa825f1292 0x2b920e7c1c9019e 0x7cc4a689571082 0x7c60e489530016)) (q (w 0x7ce12f85231291 0x7cc22682050b99 0x168c0f887290396 0x25240e7894b12a6) (w 0x1b4443d89f304be 0x72406781c712aa 0x1ca40e58180819f 0x15844ab81818b46))) (q (q (w 0x2c46f80e7128e 0x73c4a580cf0a8e 0x2e12f89490392 0x229a067c5670409) (w 0x239429040e7838e 0x171c0a48a2d0a22 0x73e3478e5c8393 0x7c63818ce70e09)) (q (w 0x235c0f9c3b51981 0x3b74294420591a6 0x9461dd8858847b 0x2b6212fc3b5192d) (w 0x98e53d8a710312 0x98c005831f07e9 0x221443d87f104be 0x94445b8695117a)))) (q (q (q (w 0x23241ea88cd0ca2 0x293a128c6d10d96 0x1b4444287f11722 0xf5408185d90d96) (w 0x29fc005425184a2 0x9be4fe887a84c7 0x2aa42ec86cb149d 0x94634a82510c2e)) (q (w 0x381a14cc5470dc1 0x2d7a15fc62509c2 0x254438a8df109aa 0x10c405f843706ee) (w 0x22f4558862511f2 0x234c36588c90d0a 0x10c474e425184a2 0xd5675a89ec859b))) (q (q (w 0x1e60b6800300f1 0xf6a0b6c73503d1 0x12ac28c41e98e6a 0x36945368c2b1a3e) (w 0x137431281e915aa 0x1520b6c16d0e6a 0x21ec4f988850fe2 0x111a02ac8831092)) (q (w 0xa9c00541e99c56 0x12242428446854f 0xe66362836286af 0xf0669d875b18f1) (w 0x221e3c17b1495 0x361c20443d3970e 0x2a1edcbff1446 0xce43e640818102))))) (q (q (q (q (w 0xef42ad86f68857 0x6e60dc8b9e885f 0xf02151c2a30015 0x1eca1e0c513166e) (w 0x11060e389b51ab6 0x16d41fc873d133d 0x23e44cf43f98b1a 0x27c41fc8903020e)) (q (w 0x109c2c686c510f2 0x3eec36886850c16 0x71c4da85d90882 0x1c747d18bf6820f) (w 0xd9c0a7899087f3 0x8fc167846b074e 0xfd41fb886111d6 0x25dc4d787c30522))) (q (q (w 0x91c0a7822a8887 0x12342f280ed19da 0x264432782e70912 0x1efc26d88130d6a) (w 0xc741878317115a 0x26dc3448443061a 0x1ee442783f90e4e 0x221443d87f10f16)) (q (w 0x240c1808e350da2 0x26bc21b85b50b56 0x1af4005868512ee 0x26b42208fbb0d8a) (w 0x9cc0e389b50bb2 0x26d43d988cb020e 0xafc1b340ed838e 0x1efc4098991029e)))) (q (q (q (w 0x37d41fa88ad061e 0x221447587f10f16 0xe9c1da83bb075a 0x1c9c4c286d1136e) (w 0x371448182c507aa 0x3b45df8eb7081a 0x1af436285d91f76 0x1a144bb8929135e)) (q (w 0x71c4da84410016 0xe144ef40ed9196 0x3fc22c410782f6 0x3fe21984e71c1e) (w 0xa22173c66b1c69 0x1c0c3828537091a 0x26ac36f8ca9192a 0x22ca180c3a710a6))) (q (q (w 0x7ba1fcc8ab0d96 0xb9a0f7c1c10272 0x298410785ab0176 0x355c3938c331576) (w 0xb9e28987d50242 0xf12220c6df0a99 0x16443918a750cfe 0x212443685bf0b1a)) (q (w 0x220c44084bb0982 0xb6a1e2c6d103fa 0x3562221c5ab0b62 0xec47768a75195a) (w 0x11960a5826888c3 0x33a2239c5810961 0x30c1ff448189c2 0x121671f893a87ff)))))) (q (q (q (q (q (w 0x31e2244c52f12b9 0xe3c242448d9bd6 0x1d6a0f2c1e518f2 0x31e40f288370012) (w 0xaf615e81e59072 0x20fc3658e3f114d 0x11a42318c79057a 0xaf641c81e508be)) (q (w 0x118c23486cb01cd 0x54a073c1e508be 0xe3e28685090b02 0x18f41c780bb0015) (w 0xe3e39886d30c5e 0x56c42487590a51 0x12163688e8b1106 0x1a42c684b91945))) (q (q (w 0x183c69d828d088a 0x14240878547090a 0xe3c4c484010e1a 0x79420182bd1096) (w 0xffc771885718f2 0x39e073883f1072 0xaf663c84051aa9 0x117c23480e70a86)) (q (w 0x39e41c81e508c6 0x20f20f2c63f0015 0x1374226438f8036 0x117e50a8686889b) (w 0x22231c5a30a39 0xe14215446997fa 0x10e11080428857 0x10920bec17d17ad)))) (q (q (q (w 0x11745ed41a18342 0xe561ca8820884b 0x22242c5b10a45 0x31a400444919836) (w 0xba61e682e88943 0x720cfc385033d 0x4240b8401d870a 0x646322819082e3)) (q (w 0x29a21e6c1c7145d 0xfec37d44a7876a 0xfee1fd851e8953 0x34c217ec21705f9) (w 0x3401d44b1838e 0xee0938742801b 0x1ea266c54b0c01 0x13143ab407b8442))) (q (q (w 0x13b610b88ec89cb 0x36da282c7270d65 0x2b744c0450d824a 0xcb6196800a8a33) (w 0x2a197c32f0015 0x95c005425984b2 0x1476320800a84af 0x2a28fc6330015)) (q (w 0x18b400545218c42 0xe2e1c5800a8a47 0x2a199c3330015 0xc9c00543298652) (w 0x24e049800a864f 0x2a04bc0970015 0x23400540998132 0x1f603e800a811b))))) (q (q (q (q (w 0x2a042c0850015 0xe24005425d84ba 0xe0e1c1800a8713 0x2a13bc2770015) (w 0x9f4005427f84fe 0x96e12d800a84fb 0x2a130c2610015 0xa7c00540918122)) (q (w 0xa7614e800a853f 0x2a152c2a50015 0xa14136400b8542 0x9ae142826a84db) (w 0xe5a150c2850669 0x8fc20e4285850a 0x54c0ab8508866b 0x152c65b41538e1a))) (q (q (w 0x10047a08c7882af 0x17cc171826a872f 0x9f4304441d8bde 0x14de04c844a8a67) (w 0x10042028d6118f1 0x185401888308803 0x227c43d454198f2 0xce41c288dc8a87)) (q (w 0x63417f84008a8b 0x10060e3898885ff 0x42e2ed810b072d 0x91c30a872b0da1) (w 0xbfc42581c71312 0xe5c0858830872f 0x9f40f282b28217 0x42c159c40518f2)))) (q (q (q (w 0x13cc37684768217 0x21240188831113e 0x1504368887b1106 0x39c085883718f2) (w 0x39e159848d1312 0x139c1ff83a302a5 0x20dc073885705fe 0x71c16040e78216)) (q (w 0x39e073810b907e 0x54e1ff859b18f1 0x21ec4f9852f00a9 0x220c42485c50932) (w 0x42e15e810a8583 0x3ce215ec025069d 0x8b21cbc27d086a 0x6cc63b81730666))) (q (q (w 0x3ae440c82a51cb6 0xa8a0d9c4190712 0xe021d1c3890132 0x96415143ff8a36) (w 0x24428d8d5706e2 0xe04363852484b3 0x180c294440587ce 0xf9c67b86bf0e46)) (q (w 0x180c7414405880a 0xeec17044778e46 0x23544e388f51f7e 0x1b040a581d485c3) (w 0xfa434884b083ab 0xcbc19482c2891b 0x10cc13f8d7a8653 0x2640bd81af1a0e))))))))) (q (q (q (q (q (q (q (q (w 0x12ec66244f38712 0x2a1c0fc88328a4b 0x25d2297c4e70b02 0x158417045418e4e) (w 0x1b2c4d342e191ea 0x6c40bb810a8a9b 0x4ec085454f9d92 0x24c0d8413b829a)) (q (w 0x536089834e8127 0x6c650e8acf10ad 0x36e21a7c9291569 0x1ec471a457198ee) (w 0x18d22c4c14f15d2 0x28ac2b88d5d0ada 0x5dc0b7810a8b37 0x20c59b810a8bbb))) (q (q (w 0x17960bd81af011e 0x1b1c3618c210a51 0x179e0bd8e710862 0x1ce42418b471c51) (w 0x10541ab871d0c0a 0x1ec68c8e350bfa 0xa0442b86bf03c6 0x2cdc7388431090a)) (q (w 0x1b3c49485e706de 0x17a62f2817b1ca6 0xa0c71380d51475 0x20c69a86c700f6) (w 0x5ec2f4801303f2 0x5ec52c40139252 0x35624187088107 0x14842ec826116b5)))) (q (q (q (w 0x148c218855c8bd3 0x14245b084468abb 0x357471a8e0f0822 0x17b62188a2b09ce) (w 0x28ac208843f10f9 0x6c4219863a887f 0x6c2219c5ed087e 0x9f456241b1869e)) (q (w 0xd3e1c4817b1ce2 0x10fe20986311aa5 0xda22f6ced30a9d 0x1b622fac14504ba) (w 0x7e40d845f98a3a 0xe2c2fc41b189ce 0xdf454982a48bf3 0x9dc16145fd86fe))) (q (q (w 0x2604558833f06fe 0xd0413f84008c03 0x299230cca41147a 0x7941524621838e) (w 0x1854430462784fa 0xce42538cc08c5b 0x17f4151462f870a 0xde4750829e8bfb)) (q (w 0x9e61da82788c67 0x19ac358850501a9 0x371434285ab1c6a 0x35642e86df1252) (w 0x1c044de84831245 0x110636f866b0882 0x26dc3d9862501a9 0x16ac2b78f8881ab))))) (q (q (q (q (w 0x15be05d81848a0b 0xf3a14fc257053d 0x2c8a1e7c5770ace 0xf3c7c4419f833e) (w 0x1aea2bbc85d0acf 0x147e28f8669065e 0x2512268c4d11119 0x2d7c17b46358c36)) (q (w 0x5c008810a85ef 0x19bc35b40118036 0x1594226401789b2 0x1694008401b8ba2) (w 0x6e00d85d489b3 0x6c2d2859d0021 0x96c2f8401b9852 0x23407345658ce6))) (q (q (w 0xb8c15340818102 0x95c4bd42dd85ba 0x5bc09a87a08b3b 0x9fc03e829c8ba3) (w 0x2c0c3a38aae80fb 0x9fc0c48af68bab 0xf242ce45f18706 0x18844cf459d8706)) (q (w 0x167413181f08c43 0x61c74341f193ba 0x7c2131c5b507ce 0x7c61c181090dbe) (w 0x27bc051c0a308b5 0xb261648ee08c73 0xed42a982c116a5 0x9c4008463b8da2)))) (q (q (q (w 0xb042df427199f6 0x21244b7876706b2 0x1c9c06a463d9106 0x1b1c1b340d5936e) (w 0x190613286d08c7f 0x1cbc03288c30021 0x192606680108c8b 0x64007801502a5)) (q (w 0x14141ae8010801f 0x5636f87270242 0x356200cc3571c51 0x28c1fb41538976) (w 0x2abc1ec83d708c2 0x1fc476381530f82 0x21ec5218235110a 0xd76441884919be))) (q (q (w 0x1d1c7058d491591 0x2a0449981610a1a 0x29cc3fb8b2919c6 0x1e2c3f8835d11a6) (w 0x290c11a88851726 0x3822230c6d110f6 0x1ce413145058646 0x382c6a487be8c97)) (q (w 0x1956671816117ce 0x3d4c7dc46618a1a 0x13ec27e8551005e 0x1fdc11a8660805f) (w 0x7fa330c1271266 0x2aec4d045318a62 0xe9c1da80090b92 0x153e616854e8cc7)))))) (q (q (q (q (q (w 0x199611180990712 0x86c73488e30021 0x231413b89bc8ccf 0x26046ab86d706f2) (w 0x167619c83830b3a 0x67e007819f1a09 0x1d7462f870b0d45 0x19ae4bf83668cd3)) (q (w 0x15e42b4833d0021 0x168c3978db5001e 0xcf61118b4c801f 0x1522b4c63d0da1) (w 0x12241638a750aae 0x21ec4f9884f0b66 0x1ca40f840558da2 0xddc750829c83e3))) (q (q (w 0xb1e31e899c853b 0x94a1bbc5210bdd 0x17642b28d57013e 0x9f42908c0113c2) (w 0x243c0c38404813f 0x2a0432a8e8a8bdf 0x195613086b88c7b 0x35742428a9105b5)) (q (w 0x19be21885230132 0x1bd4383871307f9 0x1b7c304860b0d8a 0x118445c43fd968e) (w 0xba230c8cb1552 0x2a545218b8f1eae 0x3a2c0c98fc10f06 0x118409383ff02b6)))) (q (q (q (w 0x6ec52686c502aa 0x144c291827d0a66 0x3022017c66f0862 0xe241d182a505ae) (w 0xe8e13e85230132 0x30c1d1802f0d49 0x13c432a840288c3 0x15945a182530022)) (q (w 0x1b2c4cf8b510b92 0x17644f08c191b82 0x118401785230186 0x22ac196825289e3) (w 0x8fc74d86910016 0x53436286c71402 0x1240ad877d0702 0x3a2c36f83e700d2))) (q (q (w 0x1724480824f1502 0x2e4c427884910da 0x2204132835d0f16 0x2684442887b1106) (w 0x267c4b989a3134e 0x9f406186cb0da2 0x12d44d3424f824e 0x93c7e08b510012)) (q (w 0xbc291846109e2 0x13bc0308402805f 0x10c41668c490bf6 0x30c1d1424f9816) (w 0x2d0c2318f8884a7 0xdda230c729019e 0x13f45b684070c9e 0x1f445c98ab9112e))))) (q (q (q (q (w 0x11842e483b5069a 0x93c36585d91b82 0xdde09380c30a46 0x25cc669863d1201) (w 0x22143c587f11346 0x9340bc86cb0da2 0x9945c985c90fee 0x268430886d1110a)) (q (w 0x94c464812706ee 0x30c291824f134e 0x23e2017c02f0d96 0xbc126c68504fa) (w 0x204194862684a7 0x364c1bc816f07be 0x79413e8a010712 0x79406840818d0a))) (q (q (w 0x1a920b7c0c30b92 0x5bc3d98b510746 0x5be129802f0186 0x8dc231832f002d) (w 0x9f430386bd0e36 0x8de39781e50d0a 0x30c017816f0d96 0x5be291824e805f)) (q (w 0x17c41bc82590565 0xce41c1827d04f6 0x42129c02f0a46 0x48439384411632) (w 0x974319897a84b3 0x9f413d85f10566 0xaca132c3390706 0x3c213dc0850122)))) (q (q (q (w 0xdde10b80b1065a 0xa8c1b480850315 0x2ac41f382570c66 0x9f41d1837d06f2) (w 0x30c29183390706 0x159a017c253005e 0x15da042c5a30e52 0x27a129c5a30e52)) (q (w 0x27e017899d0186 0x1a7425c830d0155 0x38a404b864f0d36 0x22a436b818901ae) (w 0xffc0aa8b4708e6 0x1b1433f88e71d36 0x14cc601860b143e 0x2644061827d086e))) (q (q (w 0x2e4c4ce86df1332 0x21b44418849110a 0x27c64486d11102 0x19bc46384310a46) (w 0x21240a9409f805e 0xf5c1ec888300aa 0x264c64489850da2 0x9f413188ff149a)) (q (w 0xbc4cc896f132a 0x27c37583b50e72 0x82401789910d9e 0xbc104824d005e) (w 0x27e061816e80ab 0x156017820900aa 0x2ac436b89650ad1 0xde41be8c89133a))))))) (q (q (q (q (q (q (w 0xe0c13e81030b3a 0x15401780c30672 0xbc104802f1322 0x32c193830a8157) (w 0x32e348827707d2 0x1b5c4b2862b11cd 0xde41ea81031912 0x8241c1827d0672)) (q (w 0xde41be899d1562 0xce41c181f104fa 0x2ac01780550186 0x2ac0f282648157) (w 0xa7a02ac0c300aa 0xde41ef8ab10652 0x79419c838304fa 0xbc02a82088157))) (q (q (w 0x31f45558984805f 0x35e74f834c80ab 0x55630b835d0da1 0x16ba0b7c11b09f5) (w 0xf5434e8f010c9e 0xc7c49c8ca90cfe 0x125457641f18e52 0x2a642a3885b1c6e)) (q (w 0xf641eb8be907f2 0x9365c883b50d9e 0x19fc34e864f1c51 0x1a3c43242658962) (w 0x342a132c4b104ca 0x2d1c55e427782f6 0x19fc34887110d3a 0x179c1418f8e853f)))) (q (q (q (w 0x33041d988eb0026 0x1b4444287f102aa 0xbc28981bb0c2e 0x39c40f180188027) (w 0x33041d38431166e 0x4c6e788d910ca 0x22145c987f10186 0x16d401786170da2)) (q (w 0x9dc2d885ab0022 0x554202890e8027 0x5546a6401982f6 0xbc00989b70032) (w 0x7ca009c5130376 0x185c36888850fe2 0x4e01780130033 0x144c0dd8155005d))) (q (q (w 0xe9c1ea826484ef 0x1fc446c85b307ea 0x2e4c6e7888110da 0x2902185c6d1110a) (w 0x61c218852b0d8e 0x2412185c30b064f 0xad46a282ef175e 0xfd43fb8933053e)) (q (w 0x22e453588d90b06 0x16c42da85ab0022 0x1ee43f880c30616 0x144c0dd888110da) (w 0x22145c98dcf063e 0x4c14286170da2 0x243a185c6cf005e 0x9dc367830b0c96))))) (q (q (q (q (w 0x28f436385148617 0xd761f38b1f0653 0x1bac5a8864b1171 0x4c367830b04ee) (w 0xc7c79d82f884ef 0x16d40c3835c8617 0x1b7c142830b1206 0x2e4c3c587f10d9e)) (q (w 0x21ec5218235110a 0x6ec01786170da2 0x9dc53388cb0a26 0x1fc4185435d8026) (w 0x21ec52182350f16 0x22145c985130376 0x299c46586170da2 0x4e13b802f0026))) (q (q (w 0xd74009864b1205 0x1c1a009c6cf04ee 0xd5c4798b4710ca 0x16340088281148a) (w 0x254424285e703c6 0x10c459b8e711a16 0x26cc061817b0dbe 0x15213bc01313a2)) (q (w 0x2de43a389331e92 0x58403987f11726 0x3a2c540888502ba 0xdd41e140558da2) (w 0x2d0c0b0c0110b56 0x3a0462684370bb2 0x260c21880550c1e 0x180c1ba42819386)))) (q (q (q (w 0x2efc1428b1f147a 0xa0448585b5030e 0x29cc46986df0d9e 0x4c01789d104ee) (w 0x78c3078d1884ef 0x39c431d850100f6 0x1ce40878431166e 0x260c06186cf16f6)) (q (w 0x23cc4d985530dd6 0x5ec009827715c2 0x26cc13b86eb04ce 0x11dc73540138026) (w 0x99e739801283c7 0xc7c7808ec10d39 0x221444087f110da 0xf3c33f83d50da2))) (q (q (w 0x1ca462b8623041e 0x9de01786170026 0x3a2c6a38b0307e9 0x1e2c3f8831f1266) (w 0x185c36888851726 0x262c56889cb0503 0x99c017827711ae 0xd5c00c802e86af)) (q (w 0x168c13b85ee86af 0xca213bc3570026 0xca658f81870d82 0xf5419489ed1171) (w 0x22143f88b931722 0x1b3c1da82850da2 0x9dc01786170b46 0x9de1ab82670026)))))) (q (q (q (q (q (w 0x93e061860f049d 0x93c133864111a5 0x4c13b825313a2 0x2d1c7d240138186) (w 0x2384432848d1f6a 0x2d0a133c6df07ce 0x6aa13bc5d90c3e 0x2684123829700d2)) (q (w 0xa7c47e813304ee 0x2384432801104ce 0x30c0b983e71cd2 0x1b7c440886d0f72) (w 0x5544808215063e 0x2e4c6e7861d1346 0x267c30b86d1110a 0x4ce009802f0d96))) (q (q (w 0x267c099826f0b91 0x185c36886cb0026 0x2ee44d04133805e 0xbbc0cd8baf10ca) (w 0x240430e82b505d6 0x373c3fb8f3b07ea 0x30c36f831f02aa 0x2e4c3dc87f11346)) (q (w 0x1e2c4cf8a771156 0x49c30b86d1110a 0x1b2c00981331192 0x3a8c2e44155805e) (w 0x4cc464812702aa 0x267c368887b1486 0x4c01786cb0c2e 0x5563388e768267)))) (q (q (q (w 0x1d1c6a48f7b17d1 0xa5c025811b00ee 0x91c0bc8baf1fd2 0x7c423181551342) (w 0x1fc43dc8b9310da 0x1b44442887b1102 0x1b2c4d189730c2e 0x6346698901063e)) (q (w 0x315c01786cb019e 0x118c05983128097 0x11426f824d012a 0x19a457680d7092a) (w 0xf641eb8f4907f2 0x88c76c8be90476 0x1fc45c989f310da 0x21ec4408ac30e6e))) (q (q (w 0x1b3c3688ae1110a 0xc7c4d189730c2e 0x4cc02585c9076a 0x7d4009802f0d96) (w 0x2cf46e0845080ef 0x2b8439b8e550c3e 0x69c4d085d90b92 0x4cc10e85a90096)) (q (w 0x1dc48083e702e6 0x12e009802f0d96 0x16a40f88aff0b91 0x220448087f110da) (w 0x1b44140888510f6 0x4cc02588c9024e 0x185c36589731346 0x4c2a68013005e))))) (q (q (q (q (w 0x5ec542837a8027 0xc7c025c339070a 0x185c36888850fe2 0x1e8203bc013005e) (w 0x144c1c2817b003a 0x391462f84c6819f 0xb2416782d1102a 0x232c48182f91026)) (q (w 0x1ee43c5831f12ee 0x1fc4660888110da 0x35e30b86d1110a 0x3b1c0a98cdf05e1) (w 0xe6c1ec83c48267 0x22143f883f507aa 0xe8414841798da2 0x233445b85e10232))) (q (q (w 0x4401682770176 0x289c2968cd91b4e 0x21942df8d4b02f2 0x1a7432787070a8e) (w 0x12c425d867f0d1e 0xfd41d383d514de 0x1dc2898cc11d8e 0x22143dc87f1063e)) (q (w 0x3a6c52b887b1486 0x220c424888110da 0x4c01786170da2 0x1c58b402d8dbe) (w 0x1a7405d82f50d06 0x1524714864f0ce2 0x16fc52b84bb0a8e 0x21244368a6f07ea)))) (q (q (q (w 0x220c44083a70fe2 0xc7c3688d3f110a 0x1634221846d0c2e 0x144c009802f005a) (w 0x316c27d402d8dbe 0x193c383854710ca 0x12c433f868f0d3a 0x21b443d8a430dbe)) (q (w 0xf5466083a71102 0x22143f8831f07ea 0x35a08cc6170da2 0x26bc2da844308da) (w 0xb403b802f0232 0x4c289802a805b 0x1dc01688d7136e 0xf64576402d805e))) (q (q (w 0xcd46d340d799be 0x289c15a82ef0522 0x1c7c36086ef01ae 0xe9c1ea858d0932) (w 0x33041fa85bf03fa 0xc7c28988db167e 0x212444287b90fe2 0x34dc5218daf1106)) (q (w 0x1b4443d89f31a86 0x1b3c39c85530c2e 0x4c017802d0dd6 0x34d40a2840281af) (w 0xe146ba85e51cde 0x98c17c89028233 0xc7c66087390772 0x26bc4bb86eb0d9e)))))))) (q (q (q (q (q (q (w 0x22143c587f11196 0x35c01786170da2 0xb600980cf005a 0x3d22067c2fb0541) (w 0x204c66083f50772 0x394c11e40d7863e 0x33c07441798b46 0x1a44019866a819f)) (q (w 0x1afc00887231d2e 0x10c41668c0b090a 0x9447378ad918f2 0x74478b83391a6a) (w 0x168c2dd80130186 0x222074c02d00ee 0x40c46b88cd0ac2 0xb400980c304a6))) (q (q (w 0x1dc07488b7005e 0x1a474b86d680ef 0x14a4008815b032a 0x168c2188c0b090a) (w 0x1dc36888850f16 0xb6017802d0c2e 0x234c1c282210721 0x171424c87d680ef)) (q (w 0x1dc47985550e76 0xfd46fa8cdf18c6 0x220c1ea87f11092 0x1b444b3888510f6) (w 0x31346d9838502f6 0x4c015810311a6 0x26cc4e189830a26 0xb6a03bc02f005a)))) (q (q (q (w 0x18140b88d5d082a 0x3a5a044c431090a 0x100c16d815b144a 0x121469a8e6f1892) (w 0x1e2c21882cd1816 0x30c12786d1110a 0x1dc0cf88d30b46 0xd8a016c02d0026)) (q (w 0xe9c4648385003a 0xce418f85b30056 0xb44cf86170026 0xa4200ec02f0d96) (w 0x5dc13988450c1a 0xce41c2896706f2 0x9541b687a280ef 0xa5414886ed00de))) (q (q (w 0xbd417786f10d3a 0xc7c06b83b9056a 0x257c18040d78736 0x351c06b85c90e52) (w 0xe9c1ea80771192 0x290c4368cc107ea 0x22043f8878b0f72 0x185c368888510f6)) (q (w 0x1b2c18f89a312e6 0xb400e8013005e 0x2662009c02d0a9a 0x7601780131a7e) (w 0x179c021828318f1 0x16345b888a9166e 0xc7c4c883d504ca 0x220443688831092))))) (q (q (q (q (w 0x4c4cc86170da2 0x5ec00e83a7005e 0x741d988e718fa 0x266430b899d063e) (w 0x2de200ec02f0026 0x3d2408981a900de 0x35e43f883f500aa 0xec436888850f16)) (q (w 0x2c74193402d8b66 0x231c142802d11fe 0x25bc4ca86cf003a 0x4c4cc8617063e) (w 0xac463401d805e 0x1fc400e80438096 0x144c30b86d1110a 0xbc4cc831f1322))) (q (q (w 0x117c134401d8026 0x1de19c81890dae 0x22141da87f10085 0x144c30b86d11a7e) (w 0xbc0098999063e 0x760098991003a 0x212021c55719fd 0x78a042c62317f6)) (q (w 0x2144ce8b9107aa 0x5ec6ba86bf0d8e 0x168c4cc80c3033e 0x83c18f8a84810b) (w 0x35c0f9899c81af 0x4c0178999003a 0x31241ca8e3a81d3 0x1d45318a131152)))) (q (q (q (w 0x168c1c08273052a 0x38ec2a3853482e3 0x2e1409888a901ee 0x239c4ca87450eea) (w 0x194424d8b9d0ac6 0x1dc0118e8b1326 0xeb41ea817102b6 0x33041fa83a70772)) (q (w 0x1f0c47380e90672 0x168c4b78995063e 0x21ec4f987b90f16 0x35c4ce888110da) (w 0x22143f88085118e 0x266400e86170da2 0xf3a00ec013005e 0x82203bc18118ae))) (q (q (w 0x103a009c01d0026 0x3a7c00184fd10de 0x7ec028847102d6 0x2e4c3fc877b000e) (w 0x212443d8a43110a 0x1544207401d9106 0x46c0b784fd10de 0x290c4428b930006)) (q (w 0xe940ff400390f6 0x1e7400e8747009e 0x760048007110a 0x2b2400e800104e9) (w 0x63d480090376 0x13f200ec293136d 0x9141a38471081e 0x2fc31682910b1a)))))) (q (q (q (q (q (w 0x22143dc80130002 0xc0de887b1486 0x212466f8f490ff2 0x16cc1d986d11106) (w 0xf64564878f005e 0x600481bb07ae 0x2702027c2930b91 0xbc30a80130526)) (q (w 0x13c0008d2b00a3 0x61ea8013003a 0x61200ecc330025 0x400980858526) (w 0x90464c400187aa 0x4042802f0762 0x8d2000c3d50026 0x1b44016887b1486))) (q (q (w 0x34ac0274085805e 0x4c042805180a2 0x392042c0090376 0xbe466489770aaa) (w 0xfdc43d8a430f16 0x34ca05fc8850fe2 0x23dc19c838108ca 0x26da06bcabb0b92)) (q (w 0x35c05d899f05ce 0xedc167829104e6 0x1ee41fb83a7017e 0x4c36888850fe2) (w 0x21401780090376 0xf5c1ec800100a2 0x2362000c3d50026 0x2163938cdd002a)))) (q (q (q (w 0x243c46b817b0809 0x4205fc0851a9a 0x5cc10a88e10cb6 0x240436f87270a82) (w 0x2fc2e488c911d2 0xecc2d940bf8186 0x146028801281af 0x270411786310be5)) (q (w 0x8fc3318407010a 0xbbc0a6862d09fa 0xad40ad80490efa 0x2ca40cb8235050a) (w 0x49c2d989331a8e 0x2e4c521818d0fee 0x2fc3f8878b0f72 0x1b4406b888510f6))) (q (q (w 0x4c06186cf00a2 0xbc00481bb07aa 0x161c0e940518002 0x742c689bb074e) (w 0x6142aa81d10e4e 0x240098f19017e 0xbc004802a803b 0x26dc1578902810b)) (q (w 0x14400e8085133e 0xf5400980c30002 0xed42d940018012 0x154c414401d8002) (w 0x34ac4d64051876a 0x4c00e8615010b 0x1884000802f00a2 0x6b200ec00100a2))))) (q (q (q (w 0x36bc59f8c1b02ae 0x290c4f988491592 0x16cc43d88830772 0xab446640518da2) (w 0x18540098103017f 0x14406bc02b005e 0x6ec01783d707b2 0x1e9479340e58a26)) (q (w 0x126415a818f05de 0x306c2ed83b9167e 0x194c2d98d471a1a 0x22143dc878b0376) (w 0x290c6d788831092 0x1b4443d89f31a86 0x9423c40e98aa6 0xa4414a8cd90eba))) (q (q (w 0xad424c82ef144e 0x7f43de8b3f0b7e 0x27cc4248daf1a86 0x220c3f887b91486) (w 0x1a54368888510f6 0x6ec2a9802f0026 0x400e80e50a26 0x74017851301ae)) (w 0x4b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67707667876419366585622576),(1,113953212425734460161728531),(2,207993875794555023565875363844),(3,548888),(4,8322211925),(5,8560081975006121230376),(6,66498963746517840032899205),(7,132506252402845),(8,14631420108),(9,16107864185),(10,1139543211305615517),(11,77380144857960215316136109),(12,563016481458528297),(13,140752589594784),(14,67707667862888775017734192),(15,136354811519096),(17,153933305790469),(18,554662125184619125612728541232),(19,1589821251701121029),(20,84634842762101855451463685),(21,436896446344929305),(22,2454434036764687140831155504537625),(23,14228070440),(24,16175112405),(26,1139533316036747426),(27,66800826099900788803485832),(29,414377898519240726),(30,14610298719827592052777),(31,435582201118127718644768872790005134082079),(33,1585335795895246925),(37,1441270088526626864),(39,1085485172169097340),(40,20771641868176076345105069728481001503),(41,3911029533837537632287),(42,2454434036764687140827306542702612),(43,8302034753246813479057),(45,68726255099945),(46,1080987619922444408),(47,63140865378314569076675581791762399248),(48,1044954973606174855),(50,132506252337342),(51,139104395477044),(59,139104328884439),(60,5639163528149288055003540894064646),(61,522459663867091640850098307217),(62,6789194542829217570856),(64,1085456580906229800),(65,1008924524299419700),(66,1085490669927825504),(68,1080985970789712025),(70,84121834528808),(72,9195003944),(73,6789122479188201316392),(75,9731907624),(76,10268778536),(77,117112150016204),(79,15101255720),(81,279806488733480985624857493553),(83,33852911673054519103692804),(85,132502023209000),(87,71334740884036637108084869),(90,59243748473242993550229637),(91,8707854109071897763973),(93,8412152194057900466201),(94,515044717463179285298995593348),(95,1085492868951080984),(97,163),(101,96217938927656),(103,4868293341434057538506059779473449),(104,139104396050594),(105,113260906021007),(106,1085490663821090912),(109,1441196415006154761),(111,3579082729298824781846),(113,623994324093756107127457480757),(115,80273342496821),(116,11419330889195972463298669137458337246043932180505),(118,8892375603451157217376),(122,26296055177628833498177540),(124,123622995624126565484666905),(125,1139536613564719249),(126,1139534415213011106),(127,9335052418626105172130),(128,1071981519777022111),(129,1876020),(130,508939746798805012),(131,968368488757534772),(132,1966243),(133,9798992004),(140,999917325649125428),(142,983009019209995691254937231378),(144,139104395911375),(151,119687567288493311217205314),(153,58491711169031809867253138237641973785),(154,84122639949876),(156,86321663205428),(157,117108525670534),(158,117107988783156),(159,8154424768003639320629),(160,86321931657268),(162,84122639835188),(164,117108257234996),(165,86321663090740),(166,1387137824704372755),(167,117108525670452),(168,117107988668468),(169,1585329197751590943),(170,1139536614907412685),(171,1585335794821455903),(172,7822122130718134927413),(176,76472896987333795291644071),(182,1139543211977130070),(186,118210788843673),(188,8302003196160363438230),(190,945843343459516563),(191,140753663271088),(192,1139542662221365463),(193,104465551319175),(194,138546787024920),(197,7895918115861831000198),(200,499942443484299308),(205,13892837521),(208,7859002109165579575348),(211,76170222351147474696445993),(216,1008924528325951540),(217,40047699419473360399055858550315196456),(218,7748434234164989026331),(219,2150128559605231334346751075393563),(220,980480550526275350749570637851),(221,876630),(223,139104395993295),(225,626464157218677831915835392145),(227,249),(228,990909026882756660),(229,16980386011),(230,995397782834741403),(231,1153060606720704674),(233,139104395952316),(234,1130498624762978356),(235,10367538570177045381128),(236,1013431426018943109),(237,139104395690157),(242,16175145000),(244,8892312537111576248453),(246,623988277066311086771828523061),(247,66497856775239681491230772),(251,1072093857122443868022692323348),(252,14430126215),(258,96723363809130960600244248),(259,1585335794821365789),(260,117661972242516),(261,169328750534676),(262,1139534412461129885),(263,139103322169534),(271,1711543788650274861),(280,125359158239381),(281,136901949448244),(282,186922681524277),(283,1085491216126754856),(284,8560257639583797534873),(285,1711436583985127484),(292,89464348029139843910148101),(299,95118829191208),(300,9335137999663542845492),(301,125905692565544),(302,90718635196456),(303,1878069771674361909),(304,125905155432488),(309,774709854475821097),(310,1026915284114505769),(312,64987289931640292439728278),(315,16980418765),(316,4612077878327770341401),(317,9799016488),(318,1368104),(319,11208286248),(322,1116994422614433833),(323,132506722025638),(324,981902380337037398),(326,14899929301),(329,16980517054),(332,940911810001746966939828617341),(333,113812608000135),(334,472950223541132554774550478888),(336,1080961229026328617),(337,8560118003803140194344),(338,8560118009300832550952),(339,8560118009300698333224),(340,1139547055904981088),(341,68725987065885),(344,76171476761276279192625172),(345,80273342496808),(346,3910993502291873857566),(348,16980582505),(350,1387137823630499845),(351,1085498363691180177),(352,113945870621598623935774780),(353,102266259734690),(355,13909980055241801605204),(358,15101255890),(362,126034501461787381667758092),(364,1139543210768965794),(366,8744801627218558124072),(368,74959156884873877102927957),(372,76473450213997476484194449),(374,7708107968795103873711117114556476),(377,563005484932898857),(379,633901169101698146525691388066),(380,53174799168554637821224831493932834841),(382,544757999522153730336105742449),(383,84122438516868),(385,940931148534572090232270241845),(386,1139534415615606868),(388,126034206458020482953945166),(389,3568538506166218326058950428907607129158000660),(392,4612194984565418565661),(393,515045321926098099812703469702),(396,16175079600),(406,97318390079528),(407,132503030833192),(409,132503030603816),(411,4169419053360532922393),(412,1466420),(413,842263300809064500),(414,8301863581822665949236),(417,508962287257034793),(418,14228062292),(420,2287666510257906286612),(423,14429659176),(426,3394583748519789797396),(428,954848891298807869),(429,103916265185332),(431,9150598491985956544632),(432,137452846440607),(433,846777896961998900),(434,828760198978109492),(435,846774597487591476),(436,846777896022474804),(437,15369674905),(443,62870525909568882736169000),(449,12415565864),(450,12416393268),(451,16711622708),(452,12416393256),(453,16711622696),(454,37782658519620356566917140),(455,119860929085644),(457,139104396026020),(459,16174342184),(460,1022420481855356980),(462,279804675418570056375554252825),(463,4612068857383009550348),(469,1819512527667970077),(475,175924880678941),(479,8892344075504718160017),(480,968358041652084868),(483,118209245290548),(484,139100905906228),(485,139100905775156),(486,1135044560085041342),(488,138555176222816),(489,1531277205459083332),(493,4888575746503794659020376374313012),(494,105014904504479),(496,8191196629828961018006),(497,97868280225942),(509,32039855012066195602448405),(510,42041541430481593707638195538965553309),(512,80273342496888),(516,6420241645857945133108),(518,130857119236286),(526,70126147164355527891656745),(527,1013427027905290373),(528,1135039062862389381),(529,72542818049827886584610948),(530,1085493418909147341),(532,222656339697670),(533,10268762164),(535,14020088505352818434077),(537,8265109736050221908020),(540,15168299143),(541,136355548889175),(542,1031445275242373267),(543,132506520756360),(545,131956362371276),(550,15101280465),(553,10201530392),(554,1117025213370474616),(555,104465551245351),(556,981902929958592674),(557,15053020595190753755202),(559,671110017394835484),(563,9298244508218461790415),(564,1531271707766267929),(565,5679337158002905140103077129609241),(567,1085469776657268881),(568,193520556818509),(574,108312969494662),(575,9150598493086474805368),(576,1085476375002030225),(578,1761487),(580,1711436584387829820),(581,12618009843414641926169),(584,1585320401457307733),(590,86441664455166845994090518),(592,436900846740611092),(594,1080989819751538841),(595,6789203543979815764029),(596,32039855012066195602448388),(600,1080994767486828734),(606,435579043897361968613270922093486078681105),(609,37782658542159797596684305),(612,106397868842561390946910224),(614,563009333559517271),(616,633901471333094497890539790489),(620,123710025187532),(626,508960090515537937),(630,544746211536181795868957089844),(633,9150553420801753677864),(636,990909026547056753),(641,9445818456959310045329),(642,13577312605488242499601),(646,1531270604227944453),(647,16980517096),(652,101167016542358),(653,1044953323869094038),(654,16712015912),(655,9445818459157528158248),(656,15638241320),(657,1908776),(658,12987016787981905813535),(663,9335169512216416460920),(664,86441664509216638592270350),(665,127558517047336),(667,1044943978355695656),(668,1117015317564457080),(670,1842040974185308206),(671,614066016483033818049145937940),(673,1697912588882845737),(674,117110606078004),(679,828750302903738504),(684,132506251944089),(686,968391028745764904),(687,9150598493085333971064),(695,76170738909518935441702953),(696,117111814070405),(702,1139542661952872654),(706,118211594100871),(708,8265100725002743578676),(716,9150670546281929171064),(717,986406530189639837),(719,67101729398243836627697809),(720,563012082338471996),(723,7637672709877039988872),(726,9150589481488032718968),(729,66527433293872),(732,1008928926440464542),(734,8560320687229130383496),(739,117108995465268),(740,138552828133500),(744,101165338615860),(745,9445818456958840709280),(746,3568273057008357681250120187246526333985013764),(747,1080981019094589574),(750,10268893316),(751,1044953325009838225),(754,118209849270420),(756,125908376657960),(757,132506252460252),(758,959367886438342792),(762,6936804518167793008680),(764,2039848),(766,8560118003802200670248),(768,828756900309024808),(780,6789117973938098339880),(782,1139528367697264668),(784,15034138720),(788,1445763789261414436),(791,96719710835868970565140521),(793,574461306762596789910957735976),(794,9445818464106740195533),(795,12349489327),(796,53171655412403580108436261442482028575),(799,950362886475251764),(801,37480722248663321169739820),(802,1085491218946179231),(803,72541452842130601743122578),(804,981896879624298639),(806,1265567024655278121),(812,74959267587870612826202232),(813,17181663391),(814,15101255893),(815,123709353992340),(816,3791562296360821910171568758065473161472958473),(817,72845676793063057752825909),(818,123705595469864),(819,61662227279252760223203473),(820,34714767393885434938667962935482419152891448508460),(823,131955824992296),(827,1139534415078375583),(829,1135039063399170220),(830,1013427027905290292),(836,175930249535519),(843,9335169515514951745656),(853,1139543211775377460),(870,26643202134),(874,1589826197825953833),(875,131955824976004),(877,16712081592),(878,1085491219012984965),(881,1139547061340799028),(888,13577366650333441073193),(892,1044958822367002760),(894,1139534415078375581),(907,4169441576857368928286),(914,1531277205459083284),(921,1878069770868662313),(923,117658214146076),(925,1585320401457291293),(927,1080985420899664029),(928,3449113),(929,414377896640167956),(930,1751958533391613983),(931,1823994134176776196),(932,132506252443855),(934,270242367599198228),(935,62870046267194771252543621),(936,130856582103199),(937,1013427027301343385),(944,3318025),(949,3350797),(950,3481873),(951,1013430326977044532),(952,3547409),(953,14352044320389790793794),(956,1585320401457242127),(958,25994340227052891329839108),(959,3318039),(962,2629913),(964,3514649),(965,3547417),(966,1819512527466668073),(967,3318043),(968,138001461330070),(969,8301994186211859808392),(970,3514653),(971,3547421),(972,3383583),(974,3547423),(975,1441220607818932253),(976,101165137297460),(979,4169441597747754246164),(981,14430150806),(982,7674638256169058181253),(983,567611759503734255396903468784800263159852),(984,120410818715796),(985,123159664599136),(986,3481897),(988,3547433),(991,1783483730447679532),(992,14942340130748496445506),(993,175930249445405),(994,1842030525603495980),(995,1860038329325281306),(997,229252201357332),(1004,229253879308365),(1005,34156213156237184156172336),(1006,614081130122138649675026276472),(1007,68725651234847),(1008,140752589545662),(1009,139102516387987),(1010,175926021627933),(1016,3547457),(1017,1445708812404367385),(1018,125358687854692),(1021,3318085),(1022,136903425425432),(1023,1261055726500126740),(1024,3468379737509561810964),(1026,118209849475207),(1027,69289741610123846512237058394652581940),(1028,279249566853939220),(1029,132506051076246),(1030,3318097),(1031,175925082054687),(1033,119996218156275477900419097),(1035,76473450421188897732288669),(1036,959367885968556165),(1039,187470893776944),(1041,122060220833990),(1042,414377898989232148),(1049,74961518342852483327508600),(1059,990909028358987828),(1060,3514721),(1063,3416421),(1064,1071984267415191718),(1065,963856090553565245),(1066,10671497351),(1069,1080987620459790493),(1071,29058646064),(1072,89464348029142593159110694),(1073,84122774044758),(1074,1139542661952815261),(1075,34088820318228),(1077,999920077985456290),(1078,3481969),(1080,67707742059714627722715161),(1082,123709488275606),(1083,107598382910851808959569961),(1091,1387164214594281513),(1092,34155733486817281222803473),(1095,123709353599123),(1102,562996686222499865),(1103,1878056573977665577),(1105,4706086072595375122592780919177269),(1107,1117012568181407864),(1112,139102516387973),(1114,8560320682279919001733),(1117,9335133490567028842706),(1127,544992733543342097),(1133,68727060791341),(1143,138003005079700),(1144,130857454657702),(1155,138551283908638),(1162,1116968032187777040),(1164,46732801343517),(1166,1116976830361927800),(1167,9150242661430939549736),(1168,563012083076472849),(1171,123314344747336099095494722),(1173,594282856124500891624589729940),(1174,7674566198024459092103),(1176,154489772744724),(1177,1441321209106374676),(1179,9150598491986426708088),(1182,8892344075504718184593),(1183,1878069770600488980),(1196,562979092157333512),(1197,140754468700333),(1198,563003286044237884),(1200,118211795427463),(1201,7933059332778235560071),(1203,104465953898548),(1204,56825417196149820548546612),(1206,138003004563508),(1208,120410818732189),(1212,77380587588826834210037908),(1214,139098422173749),(1215,851275997957562420),(1218,66527433310268),(1222,846777894210412596),(1227,9445818460806594298029),(1234,10671562804),(1244,828760199582089268),(1246,1139514621251829812),(1250,117108659953811),(1252,10921224654903010828329),(1254,1387212595857367081),(1258,626473226892776360600414953525),(1259,999920078253432979),(1260,8301958157964865118341),(1261,2892057),(1262,9445872480361213345844),(1264,15571132591),(1265,6789203547829985910836),(1266,1022420481855488052),(1267,3579060207449779937300),(1268,1139527817807241268),(1269,3579060201952221798408),(1271,6490680590218210865775342847918111),(1272,3383639),(1273,3416445),(1274,4612172460519632535612),(1277,563005485268844621),(1278,1878069770600489013),(1279,131401304367238),(1283,4612194984565083177001),(1284,136349643104280),(1285,1261055727171215367),(1286,140754468831452),(1287,117112082309172),(1288,64382089098034530724585524),(1294,118211795263540),(1295,169328347684889),(1296,1013411081899679880),(1299,262472003637517751443241058334),(1301,14430150863),(1304,16980582632),(1305,2072825),(1308,169882935853116),(1311,954848892909838389),(1312,101167016435862),(1313,3416405),(1316,139104395894989),(1318,15369691302),(1320,10920940921525658525704),(1321,16174932134),(1322,860234262098911257),(1325,3449173),(1326,194067829268500),(1327,123709354033357),(1338,262470492037476332793191841836),(1339,1261030437329993745),(1340,968383332164452484),(1342,1139543211775852706),(1344,544992731194359816),(1345,132506722099366),(1350,959381083127947397),(1354,3416373),(1357,2793781),(1358,3726656680787848798228),(1363,117111746961555),(1364,8855464059666629992472),(1367,14906410425567597281333),(1368,12819202210),(1369,5756068781163868618805),(1376,37783101282031964128772113),(1380,1819512527466643500),(1381,139103322153148),(1383,117111142899764),(1385,959348643239198744),(1389,85838345315539249942134796),(1391,4612194980716322660377),(1392,68725181423645),(1393,563003283292266521),(1396,117111746961556),(1397,66498779315106999467942022),(1399,68725651185700),(1400,21476286524),(1401,9187433413538822389784),(1404,990909030104014900),(1405,3121473),(1407,229256563433492),(1410,954842291477291049),(1411,2629929),(1412,544758000333796956032067608629),(1414,1711436585461653564),(1415,77380144799411770892738717),(1416,4612172464368527114300),(1418,1711436585461653596),(1420,140753462059223),(1421,140754468847838),(1426,136353804419100),(1427,3449129),(1428,1261054628464893974),(1429,13614165527149926465572),(1430,31433842382078812268707848),(1431,229256563753020),(1432,9445818456959444263057),(1433,563003285909930044),(1434,77380550627775895078961308),(1435,14429659283),(1436,229256563884092),(1438,1013431975707672733),(1439,1711436584387780685),(1440,1139531116677685405),(1444,14362280022),(1445,122060220833942),(1448,563003285439946777),(1449,563003286044246076),(1451,563000536660877337),(1452,34088887427092),(1455,9445818464106941382829),(1456,9298167940976811319452),(1458,154485410668564),(1459,176480005750844),(1460,68726724927536),(1461,7895909108658213396501),(1463,563012082606710825),(1465,1878069767647240212),(1466,2150175607069896720337864199553028),(1467,136353804386328),(1468,1787965337157812228),(1469,68725651185684),(1470,137454121820307),(1473,75566055071188231870718099),(1474,1261030437330010129),(1477,21476286526),(1481,3547445),(1482,16175079639),(1483,154487558414356),(1487,14610298737421724516418),(1490,3023201),(1491,34156139369260889183748144),(1494,3726481016211514793992),(1498,15938549891767659626549),(1499,990909030104408212),(1503,137454927200415),(1504,3023169),(1505,67102393472023290916814995),(1506,29139004497942),(1508,5111761501465225093738135687962820),(1509,31433842382079911780335624),(1511,270245116378267668),(1512,3579091736498750930966),(1514,127558517186767),(1516,56494056015493839417948360825565659140),(1519,563012082002788393),(1520,563003286044188725),(1521,235299515310100),(1522,7637834838364650610821),(1523,14647012049144898576388),(1524,175925887311889),(1525,138552827412601),(1532,16175079643),(1536,127558718374054),(1538,963857191877664901),(1539,66497856833787026402869393),(1541,15101288663),(1544,1117010915222388856),(1546,111225787599528250737033264),(1548,15571107975),(1555,11363757328497979400217),(1558,828750302903738501),(1563,1153045214564884685),(1572,123709488152726),(1574,1080989263015518249),(1582,77380144857964063808282786),(1583,13577312604388730724400),(1586,1445724207446794300),(1589,262470492037476332793191866409),(1591,1585335794821341201),(1592,9445818464107209556049),(1594,1585335794821480477),(1596,131951194325124),(1597,1950106469487812616),(1598,66527433310256),(1599,1153054010657570978),(1600,140754267390015),(1607,8338820136309062156450),(1609,34156213174255431157792848),(1612,32988905996324),(1613,34155733495824480477560849),(1616,563012082606768169),(1617,3579091732646768836616),(1621,8560289167529297100950),(1622,123314603042287727034376258),(1624,1139540462862303411),(1626,111225344864159682825822285),(1632,175929444237353),(1633,175934544945193),(1640,1139547059529613432),(1642,563012082606612509),(1643,1117018059497611305),(1647,1585320401255964703),(1655,279807093712985205293581991984),(1657,1044949475913834641),(1658,1261055726500126728),(1660,14430126287),(1667,9150292209824074612856),(1669,14899929238),(1670,1585335794821406800),(1671,208923115102261),(1674,1513271053555212304),(1680,277330608654923736974124138512),(1681,1013427027972497541),(1684,1441220602986995729),(1685,16175112407),(1686,8560253137630484267094),(1690,14899929223),(1694,72845455265533977341075596),(1695,66528037273641),(1697,208915598639163),(1700,175925014814737),(1702,1135029716073283614),(1704,175930249420817),(1706,16175087831),(1707,1564844),(1710,14698602694),(1711,12986944727637142265879),(1712,16175087814),(1713,12544240884268098854917),(1716,1085495067840979080),(1718,10551960982613777358867),(1720,139104932864184),(1726,13577312604388730871825),(1727,72543150154257864512987270),(1728,4169450606599229636625),(1732,1585320400987488287),(1736,118211795796118),(1739,104465953898535),(1741,127557778931908),(1742,120960709206212),(1744,8302034749398522790045),(1745,9445818463007429894320),(1746,1153054010859307168),(1749,120960574963845),(1754,1153054010859307228),(1756,120960574529669),(1757,990909029164490905),(1760,15571108047),(1761,544757999374593286346489528452),(1767,169330495365149),(1770,1139534415548571810),(1773,9335178530960543547549),(1774,127557241544840),(1776,15089733919008555704326),(1778,2040033),(1781,2040049),(1783,117112082899092),(1786,175926021529617),(1788,72845898136035275568423069),(1792,508962286787174429),(1795,8892402627796626940069),(1797,19948751844240868136501252),(1799,139102651064525),(1800,1139527817807241369),(1812,139104060407996),(1813,132505782591621),(1819,1711436585126035509),(1821,1013431976714281105),(1824,72845344589573134576918664),(1826,89464680084040120937947153),(1828,720660063086346375),(1829,1585320401323089951),(1836,140753663410387),(1837,1085495068646211720),(1838,1153060608801079458),(1840,8301863581822666064020),(1847,14899929235),(1848,14430126233),(1852,139104060448981),(1855,887310291930628229),(1861,544992731194376212),(1863,125908511531156),(1864,1044958821762605192),(1867,1013422629388877957),(1868,111225787599531549271654441),(1869,7464798320405253631385951831597073),(1872,105016045478050),(1874,39881302513753237893680934626924855430),(1876,122060220833945),(1877,8707908163811694452869),(1878,31433842382079911780335633),(1881,4612194984564613259293),(1883,1126030763625906338),(1884,120960574496901),(1886,76170591736445543856177300),(1891,1585329197751640141),(1894,16711950489),(1903,7933059319581075726472),(1910,1842030525804879918),(1913,454896551270416425),(1927,633901773822790251698073624663),(1929,208915598762037),(1930,11363649242107258052628),(1935,122113314174700370147098665),(1936,132505111412932),(1942,124807321796758),(1948,16174858406),(1953,9445818456959310078105),(1955,1387177408666705956),(1956,1783483730783207455),(1960,140754267545790),(1963,12544258903614410760212),(1974,1117016417612955768),(1975,139104396091554),(1978,1153043562746863769),(1981,1819512527668027438),(1986,42041906563379013144303608042341171345),(1997,175929444253713),(1999,1116976830026424440),(2014,1116980128896811128),(2015,9150287705672744869909),(2018,4612122918174616682527),(2019,5111761501465224958596606862622853),(2028,508960090515554321),(2029,1585329197751697425),(2045,9445872512798148518008),(2055,228702579818544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2750553 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14430a81031341 0xf5c1ec86cb0376 0x24044d288c880a3 0x4c34a86cb01d2) (w 0x233206bc02f00a2 0x3960818905134a 0x185407286cb0055 0x4012805101ae)) (q (w 0xbe2012c01d005e 0x12c1fb88cb0772 0x26bc4bb87f10f16 0x185408189ac80a3) (w 0x16d440540d78da2 0x267c0288903030e 0x9406b88850d96 0x4009802f003a))) (q (q (w 0x26b469586208003 0xc6431282f6803b 0x137439786851ea2 0x14600980258186) (w 0x31f4000c3d50002 0x39612c856e81af 0x3a64fe83b5201d 0x30c69580d11381)) (q (w 0xbc30a860f0026 0x40c01580be8263 0x144c042813101d2 0x35c30a80010026) (w 0xe4c2e440bf805e 0x267c4d0823f13fa 0x1fa454a86cb0696 0x4009866307de)))) (q (q (q (w 0x601780d70c2a 0x2fc00081030fe9 0x601780d70c2a 0x1a145fc844d18b9) (w 0x4c397860f0186 0x600080d700a2 0x1e742cb87790405 0x1464418849110a)) (q (w 0x203405fcb3f0991 0x27cc2a98d431592 0x249c3ec85c481af 0x337c0de80510f82) (w 0x1e3c441884910f6 0x35a074c00300a3 0xc3c18e86cb0376 0x220c424887b062e))) (q (q (w 0x1ccc4d640d78da2 0x1cec2c686aa82d7 0x5be00980c31b9e 0x17220b8cd2b0025) (w 0x186c0b880d181a2 0x420b8c0130186 0x1c9c0908b1902fe 0x4c3428001061a)) (q (w 0x1446a6840c82ff 0x8d434280031aaa 0x1fec77683a907d6 0x5fc4e088871ef6) (w 0x2e4c0b88a431b9e 0x4c368887b110a 0xbc18786cb0376 0x3a448340038002))))) (q (q (q (q (w 0x3dec77687fb0006 0x270444383eb0752 0x6ec6e7823502fe 0x2e4c000830f0d96) (w 0x1b4443d8a43110a 0x30c0728171005e 0x1b2c0098685005e 0xafc174400382e2)) (q (w 0x22ac558816f0c3a 0x2124001804f0b92 0x1b4444288831726 0xc3401780c3063a) (w 0x1b2c00986850002 0xba001c01301aa 0x4009869501ae 0x176c042404f8006))) (q (q (w 0x8844bf8c0680a3 0x2161e381070282 0x18946aa808301d9 0xc02889ad0e66) (w 0x267c00986d110f6 0xe01786cb009e 0x4c061813101a1 0x177a027c0030c1e)) (q (w 0xac45788cd09c2 0x144c18e8aef0206 0xa2c30a860f0026 0x154c01780010006) (w 0x154c5774051809e 0x4001828b0206 0x18543fa804f005e 0x74028802f0006)))) (q (q (q (w 0x4c01780030c2a 0x418683188007 0x39a000c0130006 0x31c0e080f1010e) (w 0x84405c84db08de 0x199c1f082130b3e 0x31c2001c21702e6 0x23fc4548d8908de)) (q (w 0x2ac41f38df50cda 0x30c1ea83df0e32 0x54473401d8e4e 0xf5400e898f0fca) (w 0x1c9c03382931636 0x355200ec6850186 0x1a144c283d5081a 0x212400e899d076a))) (q (q (w 0x1fc44c880131106 0x401786d1110a 0xac08c88c6809f 0x2644061898f009e) (w 0x13e3658001005e 0xc343128d0f0d69 0x16ac00885b309b6 0x27cc00986850b62)) (q (w 0xed45f488a910f6 0xbc36888850fe2 0x744ce82090002 0x22143f888831092) (w 0xbc4c886d10026 0x2c12028c001009e 0xac463804b010a 0xbc00080c3131e)))))) (q (q (q (q (q (w 0x1442df85470d96 0x74163804f0b1a 0x221444187f11092 0x4c4c8802f0da2) (w 0x3a84384401d8002 0x39741828011002e 0x1cbc0df82931ede 0x82200bcbf90d0a)) (q (w 0xa641df402b8b46 0x22a41ac830d09c6 0xf546fa898507ea 0x22143f8872f0e42) (w 0xbc368887b13e6 0x7400b899d0d0a 0xac00080c30026 0x82200bc01d0002))) (q (q (w 0x4c30a89931a56 0x6000802f002e 0x1cbc5fc86350021 0x3fc41140178d0a) (w 0x760848e0f0886 0x1752015c6890c71 0x1fc44998e8b02ba 0xbe36888851726)) (q (w 0x20642938edf14f1 0x139c1c4817b0132 0x29f42b580108097 0xb02027ca490242) (w 0x21241dd8c750ab6 0x98415340519106 0x2bc2033c0910a42 0x2a9c22c40838fd2)))) (q (q (q (w 0x28ac2b8859b14f2 0xa3400040858186 0x10c0a989ee810f 0x3f2068c157063e) (w 0x51c17f40d58186 0x39670788d681af 0x37bc6d581370565 0x39e27380e50b0a)) (q (w 0x1f143e48cad0649 0x16cc4c283d90e8a 0xed4344821f097a 0x21ec4f988850fe2) (w 0x1b44441884902ae 0x170c2a380e71e26 0x220c4f988490b7e 0x163400086d110f6))) (q (q (w 0x16c42d5801108da 0x2baa073c007010e 0x139c2bf8ae903f2 0x16c42d580110002) (w 0x3002074c0c3010e 0x19bc2188aa904fa 0x22e2073c0e70c1e 0x16d400080e70096)) (q (w 0x366a073c0c3010e 0x39c0f2841109aa 0x16c42d580110002 0x139c73840e7810e) (w 0x3c8207ec00101db 0x156c59740ff8862 0x3a410288b70fd2 0x3f407283b51c1e))))) (q (q (q (q (w 0x16c42d5801101ce 0x3fa072c001010e 0x4420880e789aa 0x404385b10b56) (w 0x2d844b140e581ca 0x14240a78ad314f2 0x383c2088def159e 0x427380e5143a)) (q (w 0x16c42d580110b46 0xa1a072c0c3010e 0x56c3d540e984fa 0x151c288810f1d16) (w 0x1b4444188490b7e 0x4420880e50b1a 0x404385b10b56 0x142c5758ab281fb))) (q (q (w 0x111403080910906 0x139c21887ab0896 0x183c030c0c30822 0x16ac008800101fa) (w 0x3940c680870b62 0x1764210841c81cb 0x442088e0f189a 0x404385b10b56)) (q (w 0x104407e80e70c1e 0x16ac008800101ca 0x42a072c0870b62 0x53c5b08a7912c6) (w 0x10446f78509159e 0x139c0728a1d1c1e 0x16ac00885a30002 0x39606180870b62)))) (q (q (q (w 0x12e061804b0001 0x44025852300c1 0x404385b10b56 0x3a3c0878afe8097) (w 0x21ec0b58e0f136e 0x470789b70da2 0x3942d885ab0022 0x26ca030c0870b46)) (q (w 0x185430b89ad084a 0x442d1800100c2 0x39404385b10b56 0x1624219404b8096) (w 0x168c2d880e50096 0x3ba025c001010e 0x18610b8e410c92 0x9842fb40878666))) (q (q (w 0xe2c1c488d481cb 0x10c413e83fc81cf 0x167c13882b70a46 0xf9c0c385b5042e) (w 0x2f0428240fd8186 0x19fc07e88b31f36 0x243436f85b5177e 0x198459440ff8bf2)) (q (w 0x1fc43c58b931486 0x170c651884d1086 0x14340cb4107824e 0x1fac5f38a430e82) (w 0x28c55788090fd2 0x49c43387c1173e 0x165c25d81068213 0x144c0dd80ff0212))))))) (q (q (q (q (q (q (w 0x1da207fc5f9130e 0x38401480a90d9a 0x1e2c5c987711266 0x21cc51384a30fe2) (w 0xc8c26285050fb6 0x3f439188b30cfe 0x6ec0e8890d0b6a 0x17e436f89870a26)) (q (w 0x46607f83d5024e 0x2f9c54a824b06a1 0x3bb41fb874d0fd2 0x32b45cf80a314ea) (w 0x1d32098c1270976 0x7ec49380a31dda 0x28e09881070b2e 0x3fc08c83d707b2))) (q (q (w 0x6ec2a88549024e 0x151c2fc89870a26 0x3fe2fc84f311aa 0x4662fc84f311a9) (w 0x3fe07f85f9139d 0x3c20a3c51d1461 0x135c05987f11716 0x2454459884d042e)) (q (w 0x41a0aecfd90b86 0x5407f41078b2e 0x3bb45ac40ff8186 0x30c00a416b924e) (w 0x245404388b2802b 0x3d5c321408788aa 0x1ac3be82d3029a 0x65c01480e10d3e)))) (q (q (q (w 0x290c3a0876d10da 0x1fa43f587ed152a 0xc8c7cd84a31012 0x229c459867f02ba) (w 0x16d45a080fd177e 0x125425d8107121a 0x464093816b10ce 0x154437585470a26)) (q (w 0x273c4c389c701fe 0x28a014c6df002a 0x49c2a8854907ae 0x10c413e8caa8147) (w 0x38648685b5030e 0x183c01481190146 0x273c4c389c701fe 0x146c7964029802a))) (q (q (w 0x56c218827d0a66 0x464093860f1012 0x28c1ec80e08147 0x3fc3078029062a) (w 0x3fc15c8015139e 0x29f452485388053 0x266c2a380a38186 0x1a3c25840e18052)) (q (w 0xa400e899a81fb 0x287a014c14701c2 0x28c00e40e19726 0x1002083c99b01ff) (w 0x46627381370b0a 0x151c47a8555020d 0x229a014c1c70052 0x33e42cd883315d2))))) (q (q (q (q (w 0x41e06184e70b32 0x36e40428c111b21 0x156c042c99b11ea 0xa42a389d30aa6) (w 0xcfc1bd40298bf2 0x51e06183dd0586 0x110a0a6cb65032d 0x21ac6ce84111bd6)) (q (w 0x156c04283450186 0x3fa042c5470aa6 0x3fe04289d30a8e 0x5820aec1270f4d) (w 0x187c13b8a4d17aa 0x26fa0b0c4310bb2 0x273c4e3816102ba 0x2144e980ff1336))) (q (q (w 0x155447a80150052 0x2144e980ff1336 0x155400a88f482bb 0x2144e980ff1336) (w 0x142c6d5811881ff 0x23542a3899b09ce 0x21a46be411982ba 0x21dc110884f1166)) (q (w 0x184c2ed864f1256 0xe9c714816b939e 0x5be4e7831f1de6 0x5ba0b0c161137d) (w 0x23d4014810f09ee 0x23540b081190aaa 0x151c04289d302ba 0x5844e387a68233)))) (q (q (q (w 0xa408c815d939e 0x274a014c08513a6 0x3fc0144015802a 0xf5c0984029838e) (w 0x21625d810907b2 0x3fe53b878517d1 0x71c4da865d1335 0x60415841098052)) (q (w 0x60208cc9cf024e 0x151c01489b5001e 0x106c0724131838e 0x24844df864f0a42) (w 0x39bc459840115be 0x4c44e98e3b1a6a 0x168c00789cf0232 0x26d42a388d50212))) (q (q (w 0x5e2072c1c70052 0x394061822302f6 0x39601481c7136a 0x142a084cdcf1335) (w 0x29544cd41199612 0x3561d980d5041e 0x266c273811910e9 0x235406a89d30ac2)) (q (w 0x23d401489b50a8e 0x24a08cc1c701ca 0x30c6ea4093844e 0x1584754899a8263) (w 0x4642d1813113a6 0x71c4da80e511ea 0x4ca014c5470052 0x15b400840e59092)))))) (q (q (q (q (q (w 0x15fc00841198afe 0x30c0838a2b0b36 0x274c0fb8bb4820f 0xa400f89bf003a) (w 0x235408f89cf138e 0x4c41aa899a8263 0x235401483b3023e 0x131448a855c8263)) (q (w 0x26fc1da865113ea 0xa4297801f13a6 0x4ce06189b5139e 0x210c0138a4317b1) (w 0x12e41bb859e804f 0x9c7ed85c51166 0x2ca40cb804900d2 0x7d40c385b5172e))) (q (q (w 0x49c4c380290a26 0x337c04240278186 0x65a042cec70b8a 0x2e4c5218b290cc2) (w 0x213442187f10f16 0x49c013890d010a 0x4c447a81331336 0x261c4e38029139e)) (q (w 0x28a013c9b511aa 0x13a051c1210d2e 0x21344e985bf0b1a 0xa43c1878b16e6) (w 0xc0c2e2404f8186 0x27cc3f7884d0b7e 0x4863c187890f16 0x1a45a58d690a71)))) (q (q (q (w 0x13c0c9819702b6 0x20944cd404f823e 0x47c1d98029009e 0x23d2098c1e5009f) (w 0x52099c131020e 0x4cc4cd801596a2 0x2354013813111ea 0x2dbc4e94027936a)) (q (w 0x273c00f801d137e 0xcdc1ce4131804e 0xc1c15041338766 0x169c10980ef0162) (w 0x116406684cf096e 0x30c10b88a70b5a 0x3ec54e89be819b 0x3ec5a080cc81f7))) (q (q (w 0x2ca40cb815b00d2 0x49c44488b3172e 0xa44e7813311ea 0x266c5a889d3004e) (w 0x3364da88d50262 0x1fc43c58b930615 0x3344868085109a 0x273c098899b024e)) (q (w 0x23544c389c70052 0x28c042c027136a 0xef451c8c268147 0x26fc12380a313a6) (w 0x235401488f5003e 0x41c04240a3804e 0x2a6c78a40a38146 0x13c31889bf09f6))))) (q (q (q (q (w 0x26d404280270052 0x2354051899b024e 0x9c00a88f4804f 0x235404280a31336) (w 0x22d433d4015936a 0x9e29080670bee 0x25fa027c0c30585 0x30c4de40678186)) (q (w 0x28e06189dc810b 0x3972066c0c31421 0x30c64740fb8186 0x4c60618eb6820f) (w 0x832099c0c30811 0x30c2cf41618186 0x5c6061867682df 0x70a0bcc0c30df9))) (q (q (w 0x30c16c417f8186 0x6260618dc2830f 0x31fa0c7c0c314f9 0x30c237419f8186) (w 0x1ee061807a8353 0x13b20d6c0c31145 0x30c01a41bd8186 0x6fe0618816806b)) (q (w 0x73a0e1c0c307b5 0x30c0e441cf8186 0x20606180808393 0x18ca0f1c0c30539) (w 0x30c11b41f18186 0x7de061860083e7 0xa055c0c30155 0x35400a40038186)))) (q (q (q (w 0x52061c8f511aa 0x15ec0c0409f813e 0x266c44e88d481ab 0x274c47a80150cba) (w 0x49c15840c38186 0x235400a865d1336 0x5406a89cf013e 0x54061800f0186)) (q (w 0x5657d8e36801f 0x27e16e825b0bed 0x422061c66f001d 0x26fc3f4836b152a) (w 0x30c1d98e011982 0x3564e788f5001e 0x357436184550471 0x18942188d611e72))) (q (q (w 0x35600780d50213 0x32c432189c90701 0x1c541eb83a70762 0x28346fa8cc11a92) (w 0x213432787f10f72 0xc7c2c685c119de 0x43c3e54181898a 0x1ec0c088b283f3)) (q (w 0x43c0bd8e711a16 0x219413b815d19ae 0x273c59b80290dd6 0x5d448689b50186) (w 0x10c46ae88a708da 0x1ee00780d5090a 0x1ec4e983b517bd 0xa606189cf0052)))))))) (q (q (q (q (q (q (q (w 0x302c22685a30111 0x3c084800f0052 0xa60908196801f 0x101c03dc0971d21) (w 0x3e0e3800e8113 0x15a01cc03903d9 0x215417e40578abe 0x2e433a8492812f)) (q (w 0x30642eb8bb68173 0x1a3c35e86bf114e 0xf9c4b884b10e3e 0x26a42c68595121a) (w 0x135c05740c38b76 0x85c4538c7901c6 0x25c44e2819b10aa 0x2ce43f4802a815f))) (q (q (w 0x127c649402b8ca2 0x194401584bb17a2 0x21340268c7a8057 0x2da2026c5c317a2) (w 0x116c6f0804d0d32 0x3561da8bcf099a 0x1344268e0b18f5 0xac06a84bb02a6)) (q (w 0x48c08980af121a 0x271c4c38bcf021e 0x26fc32884cd16de 0x22cc5a8899b003e) (w 0x26a44e983b509ca 0x2ba015c9cf001e 0x58c48688550bae 0x30c27288b30056)))) (q (q (q (w 0x151c2ab855b11ea 0x148c1da85bb0e72 0x266c00f89bf16de 0x25f44e988d516a2) (w 0xae4e7800f1352 0xc3448689c50fb9 0x21241fb88f51c96 0x225445987f101c2)) (q (w 0x1bdc25c84c5112e 0x26fc328802b13ea 0xed45a8899b003e 0x26a44e7897d13a6) (w 0x26a2015c8d5001e 0x2432026c00f12fa 0x1ffc49b841100ae 0x1e0c6ee84df00f6))) (q (q (w 0x2bfc29188b3122a 0x43c5b786511242 0x26a400f805d137e 0x26d400788d5139e) (w 0x15e02689d30056 0x1ee0ad83e70421 0x241da8127179d 0x2e2057c00f1352)) (q (w 0x13c63c88a70836 0x17644f08c191b82 0xddc0b7404f8c3e 0x194413d89211166) (w 0x113402789bf16de 0x1ec1f081c1038a 0x16a410c80af02b6 0x151c01589b5139e))))) (q (q (q (q (w 0x23545ab856111ea 0x26a402b899b0012 0x9e4486402b801e 0x15c4cd80090056) (w 0xae46a800f1352 0x58c08f83bd179d 0x1c9c5248ffa809f 0xf9c206860680af)) (q (w 0x1a140f2858d04fa 0x25f44e9407b8056 0xa2057c00f1352 0x1912014c11f0ab6) (w 0x30e39783e7161e 0x33442b987351b69 0x1c9c78789b481ab 0xac00789a901aa))) (q (q (w 0x11d469041098b1a 0x1fa456d820701b6 0x2f8c3e587951092 0xecc2c785930052) (w 0x7942334029823e 0x17ac4df8937175a 0x290c234899b0062 0x3c4d481970f06)) (q (w 0x57646a811f0056 0x2c372836f0e3d 0x119c17182dd114e 0xcbc28f8da3132e) (w 0x1cbc0cf84dd03ca 0x22cc19883188017 0x574034800b00ea 0xac39788d5033e)))) (q (q (q (w 0x274c01489b502bb 0x271c4c388f50212 0xac34a800f1352 0x2432014c58d11aa) (w 0x16044da8595037e 0x26a44e98cd101aa 0x297463740d58b1a 0x1c60388b79025e)) (q (w 0x85c3ee83e10351 0x5940af80711166 0x24c40cb819302b6 0x16344e38987138a) (w 0x266c4b88455076a 0xa446a80d516a2 0x3c4d48595121a 0x155c26140718056))) (q (q (w 0x1ec486410988b6 0x1ee00789a90b2a 0x155c7a38c6b07ed 0x1e240908a950fde) (w 0x2efa090c3b50f06 0x11b436088a70d16 0x3e40ad845b1482 0xa141238121032a)) (q (w 0x16344e3898700f6 0x24344b885930b1e 0xc44df89a90b2a 0xa406a8b511336) (w 0x1ee01588d5001e 0x1ae0358de10211 0x116c3f48557165d 0x1bc1868de107ee)))))) (q (q (q (q (q (w 0x1ac459808700c2 0x1154038807b00d2 0x266c0188971137e 0x164c2ca8b51121a) (w 0x26a44e389870b1e 0xa406a83b511aa 0x247a030c00f0056 0x2441af88a713ae)) (q (w 0x147c1978467132e 0x67c26e81e50016 0x53446a400b8e5e 0xac01480d5076a) (w 0x15d42f5406b801e 0x8942a3893c80e3 0x1d40b188b30076 0x1ac061800b121a))) (q (q (w 0x235409380d50dd6 0x1844da80711336 0x26a4015858d0052 0x15c668400b801e) (w 0x2f140b1890d0056 0x235400789a911ea 0x274c52e8c748053 0x47c1d9800b0052)) (q (w 0x57201dc8d511ea 0x26a4027890d0b52 0x26d447a88d5001e 0xa601489d30076) (w 0x21243f480db0b85 0x25641a687d1152a 0x266c4b8802b010e 0x58c486802916a2)))) (q (q (q (w 0x2bc1da800b179e 0xee46a800f1352 0x22cc19f81a90fb9 0xec14280ff1482) (w 0x24344e2897108aa 0x2f3c4cd815b02c6 0xac00789a916a2 0x2bc1da802911aa)) (q (w 0x14fc2d480c28077 0x2354015800f1352 0x26d405783b50052 0x1b0c5db403b8076) (w 0x151c5298607114e 0x7945a9868504fa 0xed4015800b021e 0x266c4b8804d13a6))) (q (q (w 0xa446a803b024e 0x2fa43c28b84809f 0x51c32c81ec80af 0x27143ee832b0662) (w 0x25c422a810f042e 0x2d4c2a382850052 0xec093899b009e 0x274c1da800b0056)) (q (w 0x3262030c8d5009a 0x91c03088b3063a 0x266c01889bf009e 0xed4015803b024e) (w 0x13e02689d311aa 0x9f430386c30a15 0x3a2030c1e50d0a 0x151c030406b884e))))) (q (q (q (q (w 0x43c0f2806b01be 0xac01d81271336 0x2354027890d02c6 0x20aa035c00f1352) (w 0x125c245407b913e 0x116c36a85c300f6 0x2d4c2ab864d01f2 0x2574027890d00d6)) (q (w 0x3c4d489c7130e 0x266c01889bf0016 0xac46a803b024e 0x2e02689d3076a) (w 0x26d432f8f6d00e1 0x43c093899b0016 0x235401580290076 0x182421a89fe8017))) (q (q (w 0x17646e080d30c0e 0x4dc06b40298c3e 0x5fa01dc0c70057 0x22c40c4404d8b02) (w 0x6aa027c5810286 0x266c4e281431f3e 0x1d42035c21502e6 0x1a5a038c65b0d52)) (q (w 0x1b7c0c7871b0d16 0x4bc248407b8e4e 0x246040800a810f 0x1862057cbe10011) (w 0x30e0b983891032 0x26fc47a83b30686 0x2c27a801f00d6 0x3c4d48595121a)))) (q (q (q (w 0x22cc2de88a680d7 0x1a3c30f86031f3e 0x26fc3f4817d17d2 0x2dbc184810f11ea) (w 0x1afc3c88b7b15c2 0x3dd4390871f01ce 0x154c39c83b50cb6 0x1ac4cd8cd10012)) (q (w 0x165448683e702e6 0x6342c6858f0b26 0x3c4d485bb0016 0xb7c658406b939e) (w 0x9fc03e837d05c6 0x6240fb802b065a 0xe2404c8eb9123a 0xac283829a80fb))) (q (q (w 0xcb405680ea818f 0x12b425784ab0262 0x31c0d7891d151a 0x26403e8697099e) (w 0x8b203ec6df0712 0x17b4061807d009e 0x1f1a027c0990712 0x1f142608cad036e)) (q (w 0x1a2429285c107b2 0x22543f888490fca 0x10bc46d88971116 0x151c00a407d8ab6) (w 0x24741918eb907ee 0x50c11081af1166 0x271c4c3807d11ea 0x17b4061890d00d6))))))) (q (q (q (q (q (q (w 0x19441da80990712 0x2c2dd804f13a6 0x5600f89bf139e 0x3bcc1d3816b13a9) (w 0x50c2c08dbb080e 0x274c36f8e0111ea 0x26fc00a831f16de 0x564e7800b003e)) (q (w 0x1ac00a80af1335 0x20400ac00f1352 0x61c34b404f8016 0xa4c6ab803503b6) (w 0xec077403580f6 0xee0b9821b0356 0x138420c862519e5 0x225c3cb81de80d7))) (q (q (w 0x7fc06282ed014e 0x1ec48e81b480f7 0x1ac08584eb0682 0x4a45bc804502d2) (w 0x34541c6810f022e 0x3d243a285c11022 0x138401d890d0b2a 0xfdc459830d012a)) (q (w 0x1e6c4218d2907e2 0x156c1798b2f0fd2 0x271c4c388f50766 0x2c34a800f1352) (w 0x274c00f89bf009e 0x26fa01dc015006a 0xed4027801f113e 0x7e00a803513a6)))) (q (q (q (w 0x13843d6891d0355 0x22cc1868221012a 0x7c3f48be907ee 0x274c01d83b50286) (w 0x54005804f006a 0x1fa444f8308803f 0x164c00188b317d2 0x54005858d0b1e)) (q (w 0x2b8447a83b50aa6 0x7c4cd8009009e 0x2bc1f3800f1352 0x3c4d4801f1336) (w 0x24342ca80ae8007 0x26a400f899b0006 0x1a3c4784003801e 0x256c48e8518802b))) (q (q (w 0x22ec3948eb90d8e 0xfca00fc4a50ae6 0x9fc1bf83d516ce 0xe2404c81af0056) (w 0x2b02015c6510646 0x151c2e588ef1902 0x107c75c84191eda 0x274c015891d0332)) (q (w 0x89c1d988b3003e 0xe2425285ed137e 0x199447a8099139e 0xae0058003136a) (w 0x13fc01dc3d5103d 0x13e2038e7f0846 0xdfa03dc521013d 0x26fc56083d504fa))))) (q (q (q (q (w 0x28fc191804f00f6 0x7dc04981af1166 0xef42b0812b139e 0x23d41c480990012) (w 0x2c00189b50cca 0xac4cd800f1352 0x98437c8026809f 0x2142013c5210836)) (q (w 0x1a7c307867f04fa 0xf640db84bf18be 0xc8c56080a107aa 0x1ee32889c7130e) (w 0x89c18984af0e9d 0x1ec45984df088e 0x13fc04e847b080e 0x296c43681e103ba))) (q (q (w 0x225c44888930f2e 0x9c4df86511c6e 0x2434027891d02ee 0x4ac2b083bd1442) (w 0xac4cd8cd10012 0x273c04c866511ea 0xc4da800f1352 0x9e048800b0712)) (q (w 0x2cc2015c03519a1 0x89c39785d31eda 0x26fc252899a806b 0x50c48e8646809f) (w 0x274c66888b10fc6 0x13a03dc00b001e 0x25e2027cb6f1232 0x1ca4252801f034a)))) (q (q (q (w 0x7e4da8cd10552 0x7c4e9804f1369 0xc01389cf0642 0x23d4459800f0016) (w 0x274c18f804e803f 0x23d400f82270552 0xc4da80270016 0xa4109401f939e)) (q (w 0x2dbc4df817307ce 0x1ec4e780270b52 0xc4da801f0446 0x7e43f440298016) (w 0x1ec45983b517d2 0x26d400f8223004e 0xe2027c00b0006 0x1a843078fc71d56))) (q (q (w 0xdc420d87230cfe 0x13c07181ab123a 0x1b945c18f9f0a9e 0x173c25c844d0996) (w 0x273c1908b6f137e 0xed45f487ed10da 0xaa4013807b1166 0x2c00f8223167a)) (q (w 0x37201cc003136a 0x2de406080a900da 0x1dcc5cf8a750eca 0x125408d812d0cae) (w 0x41450388db1a86 0xc840e8854710b6 0x27cc11d87ed0eda 0x1b61da8be90fd2)))))) (q (q (q (q (q (w 0xd0430784570529 0x6ac32385f700d2 0x355c135804f01c6 0x276420980b9123a) (w 0x1b401c8f6d09a6 0x24345f487eb164e 0x261c45983210052 0x12944cd83b5138e)) (q (w 0x273c1548b6f137e 0x9c00f822300f6 0xa60058003136a 0xde68380c9006d) (w 0x6ac48e841b17c9 0x137c111885b006e 0x33c0784037812a 0x3db405984130172))) (q (q (w 0x137c04a80371c76 0x1ec5b789bf0052 0x9c4e7801f0446 0x7e00189b50016) (w 0x1cbc01884d1002d 0x1ed46cb88608053 0xd243e7860f07aa 0x8c41238f151cb6)) (q (w 0x6640d28029137e 0x23d41d98027021e 0x1cbc2e6800f0056 0x26d4005801f09ba) (w 0xec38f40298006 0x4ac203853b09fe 0x10fc4cd8e5b0b16 0x23d41d980310c62)))) (q (q (q (w 0x137439785cd0a8e 0xde00189b5003e 0x183c1f6862911dd 0x1a2c23383d50e36) (w 0x1cbc2e6893700ca 0x9201cc9bf09ba 0x4ac1a4803b87aa 0x91c01c804f9336)) (q (w 0xecc0148037137e 0x23d4013831d0056 0xc4da801f001e 0xd0472c810c801f) (w 0x3c7cf819d0346 0x67c2e682bb039a 0x7c2ac872f09ba 0x3e00189b50016))) (q (q (w 0x1b1c1a08a5f02b1 0x6941a483d506f6 0x197c0274029821e 0x24741d982470052) (w 0xc740078f6d0dba 0xc4da801f004e 0x26fa014c00b11ea 0x3c2d28029002e)) (q (w 0x3e00189b5003e 0x1cbc6d285a5002d 0xc7401d83ec802f 0x91c1a98a950fd2) (w 0xef40958017137e 0xaa400d89d31336 0x7c3978027001e 0x3e47a8003136a))))) (q (q (q (q (w 0x120451f80631c91 0x3db424784870626 0x140c59882a9166a 0x22cc04a8227006a) (w 0x2c2ac84dd001e 0xc4da801f0e5e 0x3d0c23f8da4801f 0x7c397800f0446)) (q (w 0x71c0058003136a 0x2e5af8d568007 0xa007c58f12b9 0x12c3d940178d96) (w 0x9e0258002803f 0xc014c04b1191 0xd627a80008057 0x240201bc04b1355))) (q (q (w 0x12c4cf40398096 0x13e09f81d28077 0x2a02036c04b12e5 0x22143c581930092) (w 0x2a0403c80498da2 0x1b44442878b0326 0x22ac065817e80f3 0x1e203dce9b0b02)) (q (w 0x22143f882b51f36 0x2b243bf87610da2 0x1f602589a080f3 0x12403c82bd005d) (w 0x22145c9820b1502 0x132017c0030da2 0x10f408540498196 0x14c42df404d8bd2)))) (q (q (q (w 0x268465a87c10b22 0x1140ca8047009a 0x1efc0c8874717ce 0x2612022c1531592) (w 0xe402283a907ae 0x267c74d88ab0092 0x1b7c474858102f2 0x48c08980130096)) (q (w 0xdc070802f021e 0x22143ce878b0d2a 0x220443688831092 0x4fa017c0030da2) (w 0x193c38380130096 0x56c34e827d0f22 0x64c1ea82f5074e 0x1fc434a83f50b66))) (q (q (w 0x220443688850f16 0xdc18a80030da2 0x1ec4cf40458006 0x12c36f817111d2) (w 0x114087811f0026 0xc5401b880f0072 0x1fc4424886d005e 0x1b4444288831102)) (q (w 0x269a009c6950006 0xe9c027402f8096 0x11614983d5130a 0xbc00180270002) (w 0x4e0098003006e 0x4a023c65d1331 0x1b400140138376 0x176460c804c8093))))))))) (q (q (q (q (q (q (q (q (w 0x30645be810a809b 0x184403e85d90bd2 0x1b7c307850f134e 0x9c4d5804f8002) (w 0x4e00180490026 0x17640268dc10e7d 0x402024c5230062 0x182026cdc10d1e)) (q (w 0x294c1cb81190276 0x1b2c009406184fa 0x8fc69640138006 0xc6c2d9800280db) (w 0x355c14989a70762 0x4c162897d009e 0x9c5f58003004e 0x25c45540138006))) (q (q (w 0x4fc01c807511d2 0x15454083a70766 0x268c4b986171a7e 0x143a027c0030002) (w 0x391445540558c4a 0xd1c5b58039012e 0x13c01683a7027e 0x44d189731a7e)) (q (w 0x1b4444287b9063e 0x1544d380030c2e 0x4e013801312fa 0x2faa016c61f0359) (w 0x4e00180270026 0x1b201cc04b11d1 0x2e4c1d78f47161a 0x1c5c43d89f3110a)))) (q (q (q (w 0x184436885b3130a 0x18402489a700fa 0xe42dd802710e2 0x148c00983b515c6) (w 0xfea027c0030376 0x2bfc424848902a6 0x2c4443d888313e6 0x168432886110da2)) (q (w 0x18402489a700fa 0x2d44027804b10e2 0x16ec0dd8039076a 0x12e001801315c6) (w 0x13e02689710021 0x12e00186cb0095 0x248458880891155 0xed400186510c22))) (q (q (w 0x105c5e440558cba 0x15403e85d9005a 0x269c00986eb0a46 0xc025803b0cba) (w 0x5c01d81f3002e 0x40e880030096 0x15403e402d8006 0x7cc4d385230092)) (q (w 0xe4000865d0006 0x12c00b803b005a 0x42a016c0130006 0x19400840399786) (w 0x16a432d83e7186e 0x150c36840498e5e 0xc018807d0c2a 0xc01783b50002))))) (q (q (q (q (w 0x4c00c802d0026 0xc3658003005a 0x106408540138056 0x4e00b80128033) (w 0x218c0cc8a830365 0xd3c2f685fd134e 0x5e13e83890132 0xae310816d1355)) (q (w 0x1822016c0810025 0x20a017c27f00c6 0x9f400b82a504be 0xc1da807d0712) (w 0x5e00985230132 0x258429b84190781 0xc629180990862 0x54431857d1d71))) (q (q (w 0xe2413e802d0bfa 0x148c00b80311356 0x4c1b580130132 0xc00080030d96) (w 0x9c01589a6802b 0xc02289a6802f 0xae013898f1356 0x3e12016c36b0025)) (q (w 0x88401687f5139a 0x21244368e9b1156 0x221444188811726 0x1cdc0a185810da2) (w 0x1b7c34a80130c42 0xc01389ab131e 0x1fd2018c02b002a 0xecc69f404586d6)))) (q (q (q (w 0xc00a802b0062 0xe041f281608057 0x218c085879300b2 0x38443d8800d0d8e) (w 0x88c0a18753111e 0x263c4d585730026 0x1fd2006c02b004e 0xa240aa8c99048e)) (q (w 0x39e40e582e5039e 0x23a41d98acb0e52 0x15cc00b831f001a 0x544c7802b0b76) (w 0xd401389ab0006 0x233c00a400d8006 0x5e00683b50006 0x218c20c8be50ae1))) (q (q (w 0x8840a180950356 0x9c47480171156 0x5e00180010026 0x26a015c36b1341) (w 0x14436840318e92 0xc009818d000e 0x22aa003c017001a 0x1cbc69485470a06)) (q (w 0x91c44f87e915de 0x544d3802d1342 0x18840068017077a 0x1e0098027000e) (w 0x4c00381a70055 0x343758027002a 0xc36580030002 0x9c0228012800f)))))) (q (q (q (q (q (w 0x5400180070c2a 0x376a001c0030002 0x40a003c0030796 0x18fc4f4400d8006) (w 0x4e001814f0796 0x6c200ac047134d 0x2be200bc0030cba 0x70a013c0030aea)) (q (w 0x392015c003042e 0x22c085402d8f12 0x276c17c403580fe 0xc7c01687ef01a2) (w 0x266a016c55311b6 0xc1b240458002 0x12e0018966808f 0xd9a028c00306c5))) (q (q (w 0xc1b440558006 0x186001896880b3 0x4d2031c003029d 0xc09e40658006) (w 0x1e6001814480db 0x54203dc00306b5 0xc19c407f8006 0x20e001896c8103)) (q (w 0x2bca044c0030791 0xc033408b8006 0x246001898c80cf 0x26e2049c0031349) (w 0xc04240958006 0x25e00180a2810b 0x279204cc00313c5 0xc002409d8006)))) (q (q (q (w 0x27e00180ba800b 0x8ca050c0030199 0xc50740a38006 0x2b600181328153) (w 0x1b8a057c00301e9 0xc3d040b98006 0x30600185c68177 0x682061c0030309)) (q (w 0xc22f40c58006 0x326001867c818f 0x1dba065c003100d 0xc09c40cd8006) (w 0x3460018384819f 0x502069c003070d 0xc0a440d58006 0x36e001884681af))) (q (q (w 0x6f206ec0030295 0xc19d40e18006 0x396001839881c7 0x972073c0030855) (w 0xc0f740e98006 0x3be00181c881d7 0x95a078c0030705 0xc2a240f58006)) (q (w 0x3fe00185f481f3 0x18ba080c0030679 0xc2e841038006 0x42600181d4820b) (w 0x42a001c0030155 0xf444e940ab81ba 0x17240e38cd081bb 0x44e01d89b4821b))))) (q (q (q (q (w 0x29da08bc0011351 0xfd208dc07503ae 0x11ac4098689007a 0x27cc42680be807b) (w 0x204c05fc7830f16 0x154c3c687bf101a 0x1f7c18e8317061e 0x31bc25e411f8aa6)) (q (w 0x1e2c4268d0d02ae 0x2e12090cd51007a 0x1fbc3a088491abe 0xf5c2a981210fd6) (w 0xbe440d80be8243 0x154c1fb83b90a7a 0x55c24c805e817f 0x27cc4248d0d0b7e))) (q (q (w 0x48405f87e90fde 0x274202fc55307b2 0x21b433440bf9466 0xf5c37683b913e6) (w 0x1d343c1878707b2 0x58c3ff88090e86 0xf9c03884548243 0x1b403f810a80e3)) (q (w 0x1fe06780aa80db 0xf63f487830079 0x2ae61681e701b5 0x3982067c09504d9) (w 0x33c02340d581aa 0x2c1c1db40cf801a 0x104404d40db94a2 0x1264053409b8a22)))) (q (q (q (w 0x16fc16580d90042 0x210c3e18197040e 0xe7c3f982e10f06 0xeec0c68fbf127e) (w 0x8602288f50ac2 0x3a415181f10121 0x24613e80f10102 0x177404681e301fd)) (q (w 0x148c048408d81e2 0x9f41be80030dae 0xba001c0f10102 0x16404e818b0a46) (w 0x3d404683e70006 0x9f41be83791aae 0x7c2001c0f10102 0x355c07a80030a46))) (q (q (w 0x204078827d06f2 0x14441b081188007 0x22c36d402f91de 0x235202cc0451332) (w 0x17fc227408b8052 0x2a42748e2b03d2 0x3146ab89a706f2 0x33c04a804102f6)) (q (w 0x35c06880c10176 0x10604580030102 0x8b2045c0590d96 0x273c04c80ab00d6) (w 0x24c07c80cf0116 0x16404080d701a2 0xd4015406b8006 0x1ac504402b89c2))))))) (q (q (q (q (q (q (w 0x1060e380590082 0x32422684d91b41 0x1f82035c223019a 0x348c04c8d570b96) (w 0x30407780cf012a 0x10406b808101a2 0x37ac5bb408b8006 0x10404588d30cba)) (q (w 0xc74756404180b2 0x1b2c04f40598006 0x26d46f589b28117 0x104426a8df8811b) (w 0x13402780ad0232 0xf9c040862507c6 0xc0458040809f 0x274a00fc01f001a))) (q (q (w 0x273a045cdeb0172 0x62045c08b017e 0x189479c84490506 0x34843ce849c8033) (w 0x122c5e8854b105a 0x27ec00c842701be 0x1a427080f301ee 0x33d401188b3000a)) (q (w 0x22c5058b850ffe 0x37ac4c389bf138e 0x10404f859502c6 0xfa00cc00d0006) (w 0x36240ab8471092e 0x1fbc426848b0d12 0x1e043c4878b13e2 0x10404f85950032)))) (q (q (q (w 0x37ac4c389c70116 0x13a00cc00d0006 0xac4598b8502b6 0x8e0018deb138a) (w 0xad411f82ef051d 0x35441d383ad00aa 0x1ed43f78df517d2 0xc7401187870f12)) (q (w 0x271401588b300ea 0x7440318019121a 0x37ac4e380410102 0x348200cc0030116) (w 0x13402b801108da 0x18942c985170ea2 0x156c1558b330d0a 0xc04f83bb001e))) (q (q (w 0x3f1448683e7001a 0x6447a855b0776 0x27c6f589c7130e 0x34001808b0082) (w 0x10640178c04801f 0x18c05080cf0176 0x273a00cc0030102 0x23400f800f038e)) (q (w 0x197c018400f803e 0x7e0318575004e 0x9418c83df0351 0x6c020818d0452) (w 0x3c024801f0e5e 0x6c21d80148037 0x2662007c00f1bca 0x3e00780451bd6))))) (q (q (q (q (w 0x560228ecd118d 0x3400181c719ad 0x3e431b80848037 0x30c365802901a2) (w 0x129c632401f8102 0xa403e810301a2 0x340018081001e 0xf3200fc01f0d96)) (q (w 0x355c0428ebd0b72 0x18dc23e80ab0106 0x39c07680cf012a 0x344049810501f2) (w 0x71c46a80d70182 0x8e0018081003e 0x8e01187fd0089 0x35c03d8d711411))) (q (q (w 0x30c3948acb12f2 0x335447a4029801a 0xc766806b137e 0x2d240148453001a) (w 0x3c34a801f0cba 0x5601180150046 0xc006809f0075 0x26da00fc0150d96)) (q (w 0x3404f899f003a 0x71c4e9401d8006 0xb8c1364023803e 0xc00988b1000e) (w 0x11c40dc4007801a 0x212408e820102a6 0x1fbc08887990e82 0xfd440487e70fd6)))) (q (q (q (w 0xc0b18595063e 0x15f404d850a8027 0x2f2c02989ea8053 0xbe001816301b6) (w 0x2a3425884b30179 0x1174216868f099e 0xeac25d84288063 0x43c3a689e71002)) (q (w 0x1a403780310052 0x4c1ea83d9005e 0x58c64d88b30456 0x6c34a81f50b2a) (w 0x271c4da818d063e 0x1c47a8987137e 0x340018a330dbe 0xa42db80fc800f))) (q (q (w 0x24341f3818300da 0x28cc0408695000e 0x1fbc6618054800f 0x6545968789047e) (w 0x4e001831f0036 0x7400f80070045 0x1e00a800f0d2a 0x1f9c00287991ad9)) (q (w 0x3c18f83f51012 0x3404f81630b2a 0x29416a40058006 0x1dac29e87e90486) (w 0x130465689ef14ea 0x1944188831f0976 0x2e946c4401d8006 0xf641eb801d182a)))))) (q (q (q (q (q (w 0x4c0378073000a 0x6c2ca81631936 0x13341888081063e 0xc0078651013e) (w 0x12a42f14005801a 0x21241248c5f0086 0x1fbc4278b2710da 0x6c3f487eb0fda)) (q (w 0x3c328809f099a 0x3a62009c00d0006 0x8fc17a82ef1656 0xe6c1dc8055056a) (w 0x4c66083f5074e 0xc4447a8063000a 0x271c4df89870ca2 0x1c00f831f0036))) (q (q (w 0xc00a8081001e 0x23aa002c1c7001a 0x5c069801919aa 0x63400289ad136a) (w 0x3c003801f002a 0xda002c00d0006 0x1a4407d40079596 0x1c3948089010a)) (q (w 0x1e00286cb006e 0x1ca4565807b012d 0x1c2dd80dd00ba 0x1e00780050d2a) (w 0x23d41dd8b670f3d 0x26fc02e865100c6 0x1b0c21c8010802f 0x9c3d88ae909f2)))) (q (q (q (w 0x328200cc0630aea 0x19744d0801910a6 0x5a00cc00d0006 0x1434a80190d96) (w 0x34001800f000e 0x112002c0051bca 0x142003c0051466 0x20406980a3018e)) (q (w 0xfd466083d5074e 0x1c4ce8cd50026 0x54007831f1322 0x140228993132a) (w 0x1146f2800d0006 0x27c0894005800a 0x12003c003001a 0x123c075400f89ea))) (q (q (w 0x34f4033401380c2 0x42a009c0b30026 0x179403c8065100a 0x26a400388d501a2) (w 0x1e00780010102 0x109c1d380e51ac1 0x242a980df16a6 0x142ca84a1021e)) (q (w 0x1d1c1ea8f1e802b 0x2bc0b3804b0776 0x102c00a815b02d2 0x290c4f983d31a86) (w 0x128442688430fe2 0x24c48685951c96 0x26fc4c389c701a2 0xc00485530002))))) (q (q (q (q (w 0x56007800d000a 0x47c426805f10bd 0x1400485531c96 0x212404340178006) (w 0x59409287b716f2 0x16408d829502be 0x37d41d682b505de 0x2403a831d17d2)) (q (w 0x4a00cc003000a 0x2dd2009c02b042e 0x358c5058491022a 0x290c3a088490e4a) (w 0x763f487eb0fde 0x11b400988b30032 0x18943a8804d0022 0xbcc4c389c70d0a))) (q (q (w 0x26fc2a9801511aa 0x24341f380710012 0x3c00180050002 0x381c02a4019801a) (w 0xeb415a82eb015a 0xbcc5f48df5074e 0x2040c1807f0aa6 0x13400880131166)) (q (w 0x6434287510c1e 0x5c486807107ce 0x844e389870d2a 0x26fc4da801511aa) (w 0xc00080070012 0x74006800f000a 0x1343a8801108da 0xf9c00c860f0d0a)))) (q (q (q (w 0x23540108017121a 0x26fc4e38695002a 0x1c0048553130e 0xc0028001136a) (w 0x32a009c00d001e 0x392c2508843021e 0x344049890d0b2a 0x242a98001137e)) (q (w 0x3c00680050036 0x2d42438d7e802b 0x7ac07082d70b4e 0x1fc3ee80350216) (w 0x2b4058892d00c2 0x85c1d3853d05d6 0xb40108a07121a 0x12e4656801511aa))) (q (q (w 0x36042668ba71166 0x273c00d831f0ca2 0x26fc4c389c70026 0x26d400380090aa6) (w 0x1400780030002 0x3a5c1c74007801a 0xb342188c0b090a 0x4e5ca80068013)) (q (w 0x2dc02a82e5020d 0xcc02380e306e6 0x3124226801103b2 0x302c24280090d86) (w 0x23d403f82cd0862 0x1dc06e86511d66 0x39bc0858013139e 0x26fc2d180811a6a)))))))) (q (q (q (w 0x1400080070b76 0x26006800f0006 0x1bc2008c1d91d49 0x12540c887af10d2) (w 0xc1d383b90022 0x4243914013800a 0x44175868f015a 0xeb42d483a70026)) (q (w 0x1a14312800a8023 0x1c39784dd004a 0x35404785dc8017 0x2c52009c0d10202) (w 0x213c4f985e309ee 0xf400286510036 0xc7c00d812100b6 0xe200ac0050006))) (q (q (w 0x328400140179f7a 0x15e449580b68033 0x641d3801109a6 0x8640c1807f002e) (w 0x5448685a907ce 0x26fc4e3801311aa 0x2040868117130e 0x3c0068001139e)) (q (w 0x447598b248023 0x43400589cf0ca2 0x1c00089bf0012 0x3400780050006) (w 0x38e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h91 h100 h108 h115 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2750553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z747 u16 16),(R u101 (R u65 Z1698 65) 101),(R u115 Z2636 115)⟩,⟨⟨Z175,Z3862,Z175,Z175⟩,(R u115 (R u91 Z980 91) 115),(R u101 Z1932 101),Z2816⟩,⟨⟨(R u65 Z440 65),Z3971,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨(R u91 Z554 91),Z4093,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R u91 Z1393 91) u123 123),Z2374,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,Z814,Z1757,(R u115 Z2677 115)⟩,⟨⟨Z261,Z3900,Z261,Z261⟩,Z1038,(R u37 Z1972 37),(R Z2884 u64 64)⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,Z1201,Z2214,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z599,Z4125,Z599,Z599⟩,(R u85 Z1475 85),Z2413,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,(R u100 Z1854 100),(R u100 Z2693 100)⟩,⟨⟨Z308,Z3923,Z308,Z308⟩,(R u85 Z1069 85),Z2025,(R u121 Z2941 121)⟩,⟨⟨Z497,Z4017,Z497,Z497⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2316 101),Z3321⟩,⟨⟨Z645,Z4146,Z645,Z645⟩,Z1532,(R (R Z2459 u16 16) u64 64),Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,(R u101 Z1891 101),Z2777⟩,⟨⟨(R Z377 u16 16),Z3944,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1108 85),(R u100 Z2056 100),(R u121 Z3137 121)⟩,⟨⟨Z517,Z4041,Z517,Z517⟩,(R Z1336 u122 122),Z2348,Z3357⟩,⟨(R Z697 u16 16),(R u127 Z1595 127),Z2560,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z753,Z1729,(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z179,Z3868,Z179,Z179⟩,Z1001,(R u101 Z1937 101),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1171 85),(R (R Z2164 u108 108) u122 122),(R Z3210 u122 122)⟩,⟨⟨(R u91 Z558 91),Z4098,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1428 91),Z2379,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z824 u96 96),(R (R Z1788 u36 36) u51 51),(R u115 (R u100 Z2681 100) 115)⟩,⟨⟨(R Z272 u5 5),Z3907,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z2893⟩,⟨⟨Z476,Z4000,Z476,Z476⟩,Z1215,(R (R Z2221 u108 108) u123 123),(R u127 Z3293 127)⟩,⟨⟨Z612,Z4130,Z612,Z612⟩,(R u32 Z1501 32),(R u127 Z2418 127),Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,Z899,(R u100 Z1867 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z333,Z3930,Z333,Z333⟩,(R u21 Z1078 21),(R Z2034 u36 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z501,Z4024,Z501,Z501⟩,(R (R Z1309 u25 25) u28 28),Z2330,Z3326⟩,⟨⟨Z654,Z4157,Z654,Z654⟩,Z1544,Z2470,Z3545⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,Z929,(R u101 Z1898 101),Z2792⟩,⟨⟨Z401,Z3951,Z401,Z401⟩,Z1128,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨Z530,Z4046,Z530,Z530⟩,(R Z1340 u122 122),Z2359,Z3375⟩,⟨Z715,(R u127 Z1599 127),(R Z2567 u58 58),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,Z773,(R u100 Z1749 100),Z2658⟩,⟨⟨(R u100 Z183 100),Z3876,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1011 u28 28),(R u101 Z1941 101),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z460,Z3981,Z460,Z460⟩,Z1189,(R (R Z2169 u108 108) u122 122),(R u127 Z3245 127)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4115,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1435,Z2386,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,Z830,(R u115 (R u100 Z1799 100) 115),(R u100 Z2685 100)⟩,⟨⟨Z287,Z3914,Z287,Z287⟩,(R u21 Z1052 21),(R u101 Z1998 101),Z2906⟩,⟨⟨Z484,Z4007,Z484,Z484⟩,Z1224,(R u37 Z2285 37),Z3301⟩,⟨⟨(R Z616 u108 108),Z4136,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u32 Z1511 32),(R u127 Z2425 127),Z3509⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3778,(R u1 Z102 1),(R u1 Z102 1)⟩,Z904,(R u37 Z1873 37),Z2764⟩,⟨⟨Z344,Z3935,Z344,Z344⟩,(R u21 Z1085 21),Z2045,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z505,Z4029,Z505,Z505⟩,(R (R Z1313 u25 25) u58 58),Z2340,Z3333⟩,⟨⟨Z671,Z4163,Z671,Z671⟩,(R Z1548 u96 96),(R Z2484 u108 108),Z3569⟩⟩,⟨⟨⟨Z152,Z3831,Z152,Z152⟩,Z934,(R u37 Z1907 37),Z2796⟩,⟨⟨Z405,Z3956,Z405,Z405⟩,(R u21 Z1142 21),(R u121 Z2109 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z542,Z4082,Z542,Z542⟩,(R u91 Z1373 91),Z2366,Z3399⟩,⟨Z722,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2589 u122 122),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,Z807,(R u100 Z1753 100),(R (R Z2671 u36 36) u51 51)⟩,⟨⟨(R u100 Z187 100),Z3881,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1018,(R u37 Z1960 37),Z2878⟩,⟨⟨Z466,Z3990,Z466,Z466⟩,(R u32 Z1196 32),(R (R Z2192 u41 41) u44 44),(R u127 Z3257 127)⟩,⟨⟨Z592,Z4120,Z592,Z592⟩,Z1447,(R Z2408 u63 63),Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z868 65) 85),(R u115 Z1810 115),(R u100 Z2689 100)⟩,⟨⟨Z293,Z3919,Z293,Z293⟩,(R u85 Z1061 85),Z2011,Z2910⟩,⟨⟨Z491,Z4011,Z491,Z491⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2307 101),(R Z3316 u96 96)⟩,⟨⟨Z622,Z4142,Z622,Z622⟩,(R u32 Z1515 32),Z2430,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,Z921,(R u37 Z1880 37),Z2768⟩,⟨⟨Z365,Z3940,Z365,Z365⟩,(R u85 Z1104 85),Z2051,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z510,Z4036,Z510,Z510⟩,Z1325,Z2344,Z3341⟩,⟨(R Z692 u16 16),(R u32 Z1561 32),(R u121 (R u115 Z2516 115) 121),Z3603⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3858,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u115 Z969 115),(R u37 Z1911 37),Z2802⟩,⟨⟨(R u1 Z417 1),Z3961,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1157 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3187⟩,⟨⟨Z547,Z4086,Z547,Z547⟩,(R (R u91 Z1389 91) u123 123),Z2370,Z3417⟩,⟨Z740,Z1659,(R u115 Z2623 115),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z748 u16 16),(R u101 (R u65 Z1703 65) 101),(R u115 Z2639 115)⟩,⟨⟨(R u100 Z176 100),Z3863,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u115 (R u91 Z982 91) 115),(R u101 Z1933 101),(R (R Z2832 u51 51) u63 63)⟩,⟨⟨(R u65 Z441 65),Z3972,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1168 85),Z2148,(R Z3206 u122 122)⟩,⟨⟨(R u91 Z555 91),Z4095,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1422 91),Z2375,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,Z816,Z1758,(R u115 Z2678 115)⟩,⟨⟨Z262,Z3901,Z262,Z262⟩,Z1039,(R u37 Z1973 37),(R Z2885 u64 64)⟩,⟨⟨Z473,Z3997,Z473,Z473⟩,(R u32 Z1202 32),(R (R Z2217 u108 108) u123 123),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z602,Z4127,Z602,Z602⟩,(R u85 Z1481 85),(R u127 Z2414 127),Z3495⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,Z896,(R u100 Z1863 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z309,Z3926,Z309,Z309⟩,(R u85 (R Z1075 u69 69) 85),Z2026,(R u121 Z2942 121)⟩,⟨⟨Z498,Z4020,Z498,Z498⟩,(R u121 Z1280 121),(R u101 Z2320 101),Z3322⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,Z1533,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,(R u101 Z1894 101),Z2778⟩,⟨⟨(R Z379 u16 16),Z3947,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1109 85),Z2057,(R u121 Z3138 121)⟩,⟨⟨Z519,Z4042,Z519,Z519⟩,(R Z1337 u122 122),Z2354,Z3359⟩,⟨Z699,(R u91 Z1596 91),(R (R Z2562 u49 49) u58 58),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,Z754,Z1732,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u100 Z180 100),Z3873,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1002,(R u101 Z1938 101),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z450 65),Z3977,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1180,(R (R Z2166 u108 108) u122 122),(R u127 Z3239 127)⟩,⟨⟨Z560,Z4099,Z560,Z560⟩,(R u91 Z1429 91),Z2380,Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z826 u96 96),(R u100 Z1796 100),(R u115 Z2682 115)⟩,⟨⟨Z284,Z3908,Z284,Z284⟩,(R u21 Z1045 21),(R u101 Z1995 101),Z2894⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,Z1218,(R Z2222 u123 123),(R u127 Z3295 127)⟩,⟨⟨(R Z613 u108 108),Z4131,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u32 Z1503 32),(R u127 Z2420 127),Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,Z900,(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z334,Z3931,Z334,Z334⟩,(R u21 Z1079 21),(R u100 Z2042 100),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z502,Z4025,Z502,Z502⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2332,Z3327⟩,⟨⟨(R Z665 u69 69),Z4158,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1545,Z2477,Z3564⟩⟩,⟨⟨⟨Z146,Z3828,Z146,Z146⟩,Z930,(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨Z402,Z3952,Z402,Z402⟩,Z1129,(R u121 Z2100 121),Z3158⟩,⟨⟨(R Z536 u27 27),Z4047,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u91 Z1369 91),Z2361,Z3380⟩,⟨Z718,(R u32 Z1608 32),Z2579,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,Z775,(R u100 Z1750 100),Z2660⟩,⟨⟨Z184,Z3877,Z184,Z184⟩,(R Z1013 u28 28),Z1957,(R u127 Z2852 127)⟩,⟨⟨Z462,Z3982,Z462,Z462⟩,(R u32 Z1190 32),Z2170,(R u127 Z3246 127)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4116,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1436,Z2387,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3745,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1800 100),Z2686⟩,⟨⟨Z288,Z3915,Z288,Z288⟩,(R u21 Z1057 21),(R u101 Z1999 101),Z2907⟩,⟨⟨Z486,Z4008,Z486,Z486⟩,Z1227,(R u37 Z2291 37),Z3302⟩,⟨⟨(R Z617 u108 108),Z4137,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u32 Z1512 32),Z2426,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,Z906,(R u37 Z1874 37),Z2765⟩,⟨⟨(R Z349 u69 69),Z3936,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1086 21),(R u100 Z2048 100),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z506,Z4030,Z506,Z506⟩,(R (R Z1314 u28 28) u58 58),Z2341,Z3337⟩,⟨⟨Z681,Z4165,Z681,Z681⟩,(R Z1550 u96 96),Z2485,Z3570⟩⟩,⟨⟨⟨Z155,Z3832,Z155,Z155⟩,Z936,(R u37 Z1908 37),Z2797⟩,⟨⟨Z406,Z3957,Z406,Z406⟩,(R u21 Z1143 21),Z2112,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z544 91),Z4083,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1375 91),Z2367,Z3403⟩,⟨Z723,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2591 u122 122),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,Z808,(R u100 Z1754 100),(R u115 Z2674 115)⟩,⟨⟨Z188,Z3895,Z188,Z188⟩,Z1029,(R u37 Z1961 37),(R Z2880 u64 64)⟩,⟨⟨Z469,Z3991,Z469,Z469⟩,(R u32 Z1197 32),Z2207,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z593,Z4121,Z593,Z593⟩,(R u21 Z1449 21),Z2409,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u65 Z873 65) 85),(R u115 Z1811 115),(R u100 Z2690 100)⟩,⟨⟨(R Z296 u69 69),Z3920,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),Z2019,Z2911⟩,⟨⟨Z492,Z4012,Z492,Z492⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3317⟩,⟨⟨(R Z642 u5 5),Z4143,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u32 Z1516 32),Z2435,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z372,Z3941,Z372,Z372⟩,(R u85 Z1105 85),Z2053,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,Z1326,Z2345,Z3342⟩,⟨(R Z693 u16 16),(R (R Z1579 u27 27) u63 63),Z2541,Z3604⟩⟩,⟨⟨⟨Z172,Z3859,Z172,Z172⟩,(R u91 Z970 91),(R u37 Z1912 37),Z2803⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3963,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1158 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3188⟩,⟨⟨(R u91 Z548 91),Z4087,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R u91 Z1390 91) u123 123),Z2371,Z3425⟩,⟨Z743,(R u37 (R u1 Z1666 1) 37),(R u115 Z2626 115),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z749 u16 16),(R u101 (R u65 Z1704 65) 101),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨(R u100 Z177 100),Z3864,(R u100 Z177 100),(R u100 Z177 100)⟩,Z989,(R u101 Z1934 101),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R u65 Z443 65),Z3973,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1169 85),Z2152,(R Z3207 u122 122)⟩,⟨⟨Z556,Z4096,Z556,Z556⟩,(R u91 Z1423 91),Z2376,Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,Z1763,(R u115 (R u100 Z2679 100) 115)⟩,⟨⟨(R Z269 u5 5),Z3904,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1040,(R u101 Z1985 101),Z2887⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,Z1205,(R (R Z2219 u108 108) u123 123),(R u127 Z3291 127)⟩,⟨⟨Z603,Z4128,Z603,Z603⟩,Z1496,(R u127 Z2416 127),Z3496⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,Z897,(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z318,Z3927,Z318,Z318⟩,Z1076,Z2031,(R u121 Z2943 121)⟩,⟨⟨Z499,Z4021,Z499,Z499⟩,Z1288,Z2325,Z3323⟩,⟨⟨Z648,Z4155,Z648,Z648⟩,Z1536,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,(R u101 Z1895 101),Z2790⟩,⟨⟨Z382,Z3948,Z382,Z382⟩,(R u85 Z1111 85),Z2061,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z521,Z4044,Z521,Z521⟩,(R Z1338 u122 122),Z2356,Z3372⟩,⟨Z700,(R u127 (R u91 Z1597 91) 127),(R (R Z2563 u49 49) u58 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,Z761,(R Z1734 u36 36),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z181,Z3874,Z181,Z181⟩,Z1008,(R u101 Z1939 101),(R u127 Z2841 127)⟩,⟨⟨Z455,Z3978,Z455,Z455⟩,Z1182,(R (R Z2167 u108 108) u122 122),(R u127 Z3240 127)⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,(R u91 Z1430 91),Z2382,Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z827 u96 96),(R u115 (R u100 Z1797 100) 115),(R u115 (R u100 Z2683 100) 115)⟩,⟨⟨Z285,Z3909,Z285,Z285⟩,(R u21 Z1046 21),(R u101 Z1996 101),Z2899⟩,⟨⟨Z479,Z4002,Z479,Z479⟩,Z1220,Z2276,(R u127 Z3296 127)⟩,⟨⟨(R Z614 u108 108),Z4133,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u32 Z1504 32),Z2421,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,Z901,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z335,Z3932,Z335,Z335⟩,(R u21 Z1080 21),(R u100 Z2043 100),(R (R u59 (R (R Z3024 u27 27) u51 51) 59) u63 63)⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2333,Z3328⟩,⟨⟨(R Z668 u69 69),Z4159,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1546,(R Z2482 u108 108),Z3566⟩⟩,⟨⟨⟨Z147,Z3829,Z147,Z147⟩,Z932,Z1905,Z2794⟩,⟨⟨Z403,Z3953,Z403,Z403⟩,(R u21 Z1131 21),(R u121 Z2102 121),Z3178⟩,⟨⟨(R Z538 u27 27),Z4048,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u91 Z1370 91),Z2362,Z3395⟩,⟨Z719,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2583,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,(R u100 Z1751 100),Z2662⟩,⟨⟨(R u100 Z185 100),Z3878,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1014 u28 28),Z1958,Z2859⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,(R u32 Z1191 32),Z2188,(R u127 Z3247 127)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4118,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1440,Z2389,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z842 1) 21),(R u115 (R u100 Z1801 100) 115),(R u100 Z2687 100)⟩,⟨⟨Z290,Z3916,Z290,Z290⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z2908⟩,⟨⟨Z488,Z4009,Z488,Z488⟩,(R Z1230 u96 96),(R (R Z2299 u41 41) u61 61),Z3304⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,(R u32 Z1513 32),(R u127 Z2427 127),Z3512⟩⟩,⟨⟨⟨Z113,Z3783,Z113,Z113⟩,Z908,(R u37 Z1875 37),Z2766⟩,⟨⟨(R Z350 u69 69),Z3937,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1102,(R u100 Z2049 100),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z507,Z4031,Z507,Z507⟩,Z1316,Z2342,Z3339⟩,⟨Z690,Z1553,(R Z2486 u108 108),Z3598⟩⟩,⟨⟨⟨Z158,Z3853,Z158,Z158⟩,(R (R Z962 u27 27) u51 51),(R u37 Z1909 37),Z2798⟩,⟨⟨(R u1 Z408 1),Z3958,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1144 21),Z2117,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z545,Z4084,Z545,Z545⟩,(R u91 Z1381 91),Z2368,Z3412⟩,⟨Z724,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2592 u122 122),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z810,Z1755,(R u115 Z2675 115)⟩,⟨⟨Z247,Z3898,Z247,Z247⟩,Z1036,(R u37 Z1962 37),(R Z2881 u64 64)⟩,⟨⟨Z470,Z3992,Z470,Z470⟩,(R u32 Z1199 32),Z2209,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z596,Z4122,Z596,Z596⟩,(R u21 Z1455 21),(R u127 Z2411 127),Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3755,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R u65 Z875 65) 85),(R u100 Z1845 100),Z2691⟩,⟨⟨(R Z298 u69 69),Z3921,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),Z2020,(R u121 Z2939 121)⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3318⟩,⟨⟨(R Z643 u5 5),Z4144,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1519,Z2437,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,(R u101 Z1889 101),Z2771⟩,⟨⟨(R Z374 u16 16),Z3942,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1106 85),(R u100 Z2054 100),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z513,Z4039,Z513,Z513⟩,Z1328,Z2346,Z3351⟩,⟨(R Z694 u16 16),(R u91 Z1591 91),Z2553,Z3606⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,(R u115 (R u91 Z971 91) 115),(R u37 Z1913 37),Z2804⟩,⟨⟨(R u65 Z434 65),Z3964,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1159 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3198⟩,⟨⟨(R u91 Z550 91),Z4088,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R u91 Z1391 91) u123 123),Z2372,Z3427⟩,⟨(R Z745 u16 16),(R u37 (R u1 Z1672 1) 37),(R u115 Z2627 115),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,Z751,Z1712,(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,Z995,(R u101 Z1936 101),(R u115 Z2838 115)⟩,⟨⟨(R u65 Z446 65),Z3975,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1170 85),Z2161,(R Z3209 u122 122)⟩,⟨⟨(R u91 Z557 91),Z4097,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1424 91),Z2377,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,Z821,Z1765,(R u115 Z2680 115)⟩,⟨⟨(R Z270 u5 5),Z3905,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1041,(R u101 Z1986 101),Z2888⟩,⟨⟨Z475,Z3999,Z475,Z475⟩,Z1214,(R (R Z2220 u108 108) u123 123),(R u127 Z3292 127)⟩,⟨⟨Z605,Z4129,Z605,Z605⟩,Z1500,Z2417,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,Z898,(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z331,Z3929,Z331,Z331⟩,(R u21 Z1077 21),(R Z2033 u36 36),(R u121 Z2944 121)⟩,⟨⟨Z500,Z4023,Z500,Z500⟩,Z1305,Z2329,Z3325⟩,⟨⟨Z651,Z4156,Z651,Z651⟩,Z1543,Z2465,Z3528⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,Z928,(R u101 Z1896 101),Z2791⟩,⟨⟨Z400,Z3950,Z400,Z400⟩,(R u85 Z1112 85),(R u121 Z2093 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z525,Z4045,Z525,Z525⟩,(R Z1339 u122 122),Z2358,Z3373⟩,⟨Z713,(R u127 (R u91 Z1598 91) 127),(R (R Z2565 u49 49) u58 58),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,Z770,(R Z1735 u36 36),Z2647⟩,⟨⟨(R u100 Z182 100),Z3875,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1010 u28 28),(R u101 Z1940 101),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R u32 Z1187 32),(R Z2168 u122 122),(R u127 Z3241 127)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4114,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1434,Z2383,Z3447⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z828 u96 96),(R u100 Z1798 100),Z2684⟩,⟨⟨Z286,Z3910,Z286,Z286⟩,(R u21 Z1048 21),(R u101 Z1997 101),Z2902⟩,⟨⟨Z480,Z4006,Z480,Z480⟩,Z1221,(R u37 Z2278 37),(R u127 Z3298 127)⟩,⟨⟨(R Z615 u108 108),Z4135,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1507,(R u127 Z2424 127),Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3776,(R u1 Z100 1),(R u1 Z100 1)⟩,Z903,(R (R u100 Z1870 100) u108 108),Z2753⟩,⟨⟨Z336,Z3934,Z336,Z336⟩,(R u21 Z1081 21),(R u100 Z2044 100),Z3052⟩,⟨⟨Z504,Z4028,Z504,Z504⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2335,Z3331⟩,⟨⟨(R Z670 u69 69),Z4162,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1547 u96 96),(R Z2483 u108 108),Z3568⟩⟩,⟨⟨⟨Z149,Z3830,Z149,Z149⟩,Z933,(R u37 Z1906 37),Z2795⟩,⟨⟨Z404,Z3955,Z404,Z404⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z541 91),Z4081,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1372 91),Z2365,Z3397⟩,⟨Z720,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2588 u122 122),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,Z805,(R u100 Z1752 100),Z2665⟩,⟨⟨(R u100 Z186 100),Z3879,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1015 u28 28),(R u37 Z1959 37),Z2875⟩,⟨⟨Z465,Z3984,Z465,Z465⟩,(R u32 Z1193 32),(R u59 Z2189 59),(R u127 Z3252 127)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4119,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R Z1446 u96 96),Z2391,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3747,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R u65 Z862 65) 85),(R u115 Z1808 115),Z2688⟩,⟨⟨Z291,Z3918,Z291,Z291⟩,(R u85 Z1060 85),Z2009,Z2909⟩,⟨⟨Z489,Z4010,Z489,Z489⟩,(R Z1232 u96 96),(R u101 Z2304 101),Z3307⟩,⟨⟨Z621,Z4139,Z621,Z621⟩,(R u32 Z1514 32),(R u127 Z2428 127),Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,Z920,(R u37 Z1879 37),Z2767⟩,⟨⟨(R Z352 u69 69),Z3938,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1103 85),(R u100 Z2050 100),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z509,Z4032,Z509,Z509⟩,Z1322,Z2343,Z3340⟩,⟨Z691,(R u32 Z1556 32),(R Z2487 u108 108),Z3602⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u91 Z967 91),(R u37 Z1910 37),Z2799⟩,⟨⟨(R u1 Z411 1),Z3959,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1156 85),Z2135,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u91 Z546 91),Z4085,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1384 91),Z2369,Z3415⟩,⟨Z736,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2593 u122 122),Z3633⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,Z812,Z1756,(R u115 (R u100 Z2676 100) 115)⟩,⟨⟨Z258,Z3899,Z258,Z258⟩,Z1037,(R u37 Z1970 37),(R Z2883 u64 64)⟩,⟨⟨Z471,Z3995,Z471,Z471⟩,(R u32 Z1200 32),Z2211,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z597,Z4124,Z597,Z597⟩,(R u21 Z1461 21),Z2412,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,(R u100 Z1848 100),(R u100 Z2692 100)⟩,⟨⟨Z300,Z3922,Z300,Z300⟩,(R u85 Z1066 85),Z2021,(R u121 Z2940 121)⟩,⟨⟨Z496,Z4014,Z496,Z496⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2313 101),Z3320⟩,⟨⟨(R Z644 u5 5),Z4145,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1525,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,(R u101 Z1890 101),Z2776⟩,⟨⟨(R Z375 u16 16),Z3943,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1107 85),(R u100 Z2055 100),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z516,Z4040,Z516,Z516⟩,Z1331,Z2347,Z3352⟩,⟨(R Z695 u16 16),(R u127 (R u91 Z1592 91) 127),Z2557,Z3608⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3861,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u115 Z972 115),(R u37 Z1915 37),Z2806⟩,⟨⟨(R u65 Z437 65),Z3970,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1166 85),(R (R Z2142 u41 41) u58 58),Z3204⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,(R (R u91 Z1392 91) u123 123),Z2373,Z3428⟩,⟨(R Z746 u16 16),(R u101 (R u65 Z1692 65) 101),(R u115 Z2630 115),Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
