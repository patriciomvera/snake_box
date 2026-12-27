import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2610841 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 118211594469526) (lf 3424567)) (node (lf 774704907479523460) (lf 4094074925) (lf 123710025162959) (lf 3506545)) (node (lf 100615582834835) (lf 98530627489893313900199942) (lf 15638257865) (lf 15771861020)) (node (lf 123705863938201) (lf 5436465223) (lf 68726792364093) (lf 138550679928886))) (node (node (lf 1122437) (lf 169328817643556) (lf 68725987057755) (lf 3293509)) (node (lf 7674566190327676371080) (lf 851282596235411612) (lf 123710025212113) (lf 3441023)) (node (lf 1253401) (lf 44535120453701) (lf 16980484301) (lf 136350046027806)) (node (lf 10773132750418740527108) (lf 1712209) (lf 141304224751841) (lf 16912449603))) (node (node (lf 9597689991) (lf 101717107957927) (lf 123709890977949) (lf 3211601)) (node (lf 14295441555) (lf 21475344444) (lf 129757943185572) (lf 136349106503696)) (node (lf 120407194820755) (lf 1044949476249747592) (lf 7449976913) (lf 15033720928)) (node (lf 1035923583015338118) (lf 114912724066449) (lf 3547567) (lf 138552693194836))) (node (node (lf 40133852209157) (lf 136351858475188) (lf 9298167940976811278492) (lf 3473761)) (node (lf 954862087519223940) (lf 11953868503918561476612) (lf 1071984270166999206) (lf 15771828248)) (node (lf 88521357615255) (lf 7315529805) (lf 1024085) (lf 123157382692916)) (node (lf 1925307) (lf 121510330785989) (lf 3309863) (lf 16643981419)))) (node (node (node (lf 1597573) (lf 11745419407) (lf 14967087323) (lf 3391803)) (node (lf 113809185431687) (lf 8389107757) (lf 122609976598687) (lf 3424633)) (node (lf 118208171548823) (lf 113812943986823) (lf 1925227) (lf 10940039198)) (node (lf 1008894837821505680) (lf 5302181903) (lf 141304224653533) (lf 14228676692))) (node (node (lf 11074117765) (lf 12685090997) (lf 68725987057749) (lf 3375433)) (node (lf 7674638256168252833928) (lf 4228309023) (lf 141302345474257) (lf 83572547584016)) (node (lf 153933305790472) (lf 12101424440460528091144) (lf 1135037413930401964) (lf 12214255651)) (node (lf 810742502000967812) (lf 53331750395977) (lf 141304157634784) (lf 123158724870216))) (node (node (lf 10134610055) (lf 105015642841255) (lf 123709890928845) (lf 3424599)) (node (lf 10537345157) (lf 2621500) (lf 1892455) (lf 10200834072)) (node (lf 981886983952621714) (lf 1695949) (lf 202317522337872) (lf 1335403)) (node (lf 162734700544008) (lf 941365585509941392) (lf 3522833) (lf 15772336214))) (node (node (lf 4899086345) (lf 1414164371881811994) (lf 53332690001999) (lf 3359079)) (node (lf 47830433718291) (lf 117111478853765) (lf 1908841) (lf 10469269532)) (node (lf 8191075032088930599054) (lf 6241755149) (lf 25233924200) (lf 136351522422836)) (node (lf 7315234853) (lf 120960574963908) (lf 3457321) (lf 138555109113976)))) (node (node (node (lf 1335443) (lf 16040452239) (lf 14967070931) (lf 3408193)) (node (lf 113811198828687) (lf 95509714816837451367415836) (lf 1008928926440472734) (lf 3539321)) (node (lf 100615985488019) (lf 127008023109831) (lf 1958123) (lf 13087522846)) (node (lf 319523) (lf 14966989007) (lf 1139548160517701820) (lf 15033983072))) (node (node (lf 13221798021) (lf 1499191) (lf 68725987057693) (lf 3539273)) (node (lf 1466515) (lf 4228341815) (lf 1153045214564941984) (lf 9664225296)) (node (lf 12416458905) (lf 12101532530700077006856) (lf 7449927727) (lf 1597603)) (node (lf 6912663591) (lf 53331750363153) (lf 3252619) (lf 136352864600136))) (node (node (lf 13355901063) (lf 828762948696850582) (lf 123709890863261) (lf 3277149)) (node (lf 14295441541) (lf 1614019) (lf 1612349146718330918) (lf 10201096216)) (node (lf 10805813403) (lf 1794255) (lf 2056371) (lf 16912449571)) (node (lf 1433773) (lf 14698586323) (lf 3473689) (lf 15033262176))) (node (node (lf 110511187370119) (lf 16845889723) (lf 6510338079) (lf 3539303)) (node (lf 47830433718279) (lf 14295801989) (lf 66527500755017) (lf 10469531676)) (node (lf 8191210140077751713934) (lf 14832738501) (lf 17181909176) (lf 109963377180726)) (node (lf 11879686285) (lf 188022797295638) (lf 3260715) (lf 11879686285)))) (node (node (node (lf 2483101701) (lf 12550856883) (lf 16846119067) (lf 3522881)) (node (lf 1225023080250834952) (lf 103915996946589) (lf 193520556818524) (lf 3416479)) (node (lf 118208171532423) (lf 7896134315035445444742) (lf 8389501005) (lf 123155906297886)) (node (lf 1859747) (lf 13893165199) (lf 25636487230) (lf 1597547))) (node (node (lf 4764803079) (lf 170428463505430) (lf 105181121517887267174711324) (lf 3260747)) (node (lf 12013756563) (lf 105015642808479) (lf 1892579) (lf 123154966773776)) (node (lf 87421711769747) (lf 1044949476249747652) (lf 7449927727) (lf 14228414548)) (node (lf 127005875364007) (lf 123709085573321) (lf 3416479) (lf 126458065109076))) (node (node (lf 1677795335) (lf 136901614297269) (lf 139103053717661) (lf 3318163)) (node (lf 14295670941) (lf 1613893) (lf 1612349146650951718) (lf 117657945423896)) (node (lf 12684894365) (lf 1053962173398220994) (lf 137454121795762) (lf 13087703092)) (node (lf 1433763) (lf 14698569875) (lf 3227941) (lf 15435915366))) (node (node (lf 900803497552822404) (lf 1548349) (lf 6376054815) (lf 3375473)) (node (lf 30238650327047) (lf 56630687899719) (lf 991337) (lf 117658213859356)) (node (lf 88521357598865) (lf 14832738445) (lf 16980598971) (lf 126456051843126)) (node (lf 15906218149) (lf 122609976631495) (lf 3473717) (lf 15906218149))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 122060220711062) (lf 3473719)) (node (lf 918828892453707908) (lf 4094074909) (lf 123710025162911) (lf 3539313)) (node (lf 118207768879251) (lf 98531217785703672605851654) (lf 136904835915977) (lf 136349911810076)) (node (lf 123705863938193) (lf 6376005711) (lf 1711436585126035516) (lf 13422362691))) (node (node (lf 11074084997) (lf 101716973740197) (lf 53332555816989) (lf 3342661)) (node (lf 7674638247921714299016) (lf 1564735) (lf 141302345490653) (lf 3473791)) (node (lf 153933305790472) (lf 44535120453641) (lf 16980484269) (lf 138549069316126)) (node (lf 12148121765) (lf 53331750412361) (lf 17249042680) (lf 16913031292))) (node (node (lf 10134560903) (lf 101717107957911) (lf 139103053766869) (lf 3375445)) (node (lf 12147990675) (lf 21475344444) (lf 127558517031076) (lf 138548129792016)) (node (lf 837756402579759250) (lf 1044949476249731208) (lf 1657385143260479568) (lf 15435874339)) (node (lf 7046733833) (lf 123709085556881) (lf 3383707) (lf 123159664394326))) (node (node (lf 4899020805) (lf 136351858475160) (lf 1826911) (lf 3490145)) (node (lf 1237015) (lf 117111747322053) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 122606352326799) (lf 6241755205) (lf 1024053) (lf 126455917625396)) (node (lf 1053944579064430754) (lf 14832804051) (lf 3375401) (lf 16644923512)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 14832853203) (lf 3277117)) (node (lf 96217938927759) (lf 8389107741) (lf 1008928926708973774) (lf 3449251)) (node (lf 100615582834823) (lf 127008023060679) (lf 893035) (lf 98966650126366)) (node (lf 1008894837687255184) (lf 7449862223) (lf 1153060609606910172) (lf 14362001475))) (node (node (lf 13221601413) (lf 12416622757) (lf 53332555767837) (lf 3424585)) (node (lf 1204243) (lf 516151) (lf 141302345474209) (lf 86871082516496)) (node (lf 18790686728) (lf 99135754491495030974873608) (lf 1957999) (lf 12215148598)) (node (lf 1368103) (lf 5436448841) (lf 3187075) (lf 126457259802696))) (node (node (lf 11208351879) (lf 100617327796375) (lf 139103322218709) (lf 3473751)) (node (lf 12147990681) (lf 1597507) (lf 61029942616135) (lf 10939990040)) (node (lf 1286173) (lf 1679555) (lf 202317388120144) (lf 1925283)) (node (lf 162734700527624) (lf 1008921229322158224) (lf 3375385) (lf 136353804124246))) (node (node (lf 4899151881) (lf 12819341499) (lf 6510338135) (lf 3424615)) (node (lf 30238650343447) (lf 13490495621) (lf 8121032807) (lf 10940022812)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 141303956185273) (lf 138550545711156)) (node (lf 7315365933) (lf 1761367) (lf 3506473) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 11879694508) (lf 16846151899) (lf 3440961)) (node (lf 927837190414786694) (lf 103916399665309) (lf 1843297) (lf 3187075)) (node (lf 118208171532435) (lf 118211393151111) (lf 1925347) (lf 109961766567966)) (node (lf 1351843) (lf 16040730831) (lf 1153060608667254972) (lf 15435874371))) (node (node (lf 1105927) (lf 34638307581975) (lf 51132995575837) (lf 3162443)) (node (lf 1728659) (lf 4228309039) (lf 9445746397716005126304) (lf 109960827043856)) (node (lf 12416393353) (lf 114912455614661) (lf 909391) (lf 13422362659)) (node (lf 6912532487) (lf 5436416017) (lf 3293443) (lf 138551887888456))) (node (node (lf 13356032135) (lf 855785096552431766) (lf 139103322218653) (lf 3293533)) (node (lf 14295670937) (lf 1630403) (lf 13208364209916567142438) (lf 13087473688)) (node (lf 103914654638235) (lf 1925327) (lf 1859795) (lf 16912769148)) (node (lf 1417379) (lf 14295916691) (lf 3490073) (lf 15772418144))) (node (node (lf 110510650499205) (lf 12550824091) (lf 6376087639) (lf 3309933)) (node (lf 47832447000599) (lf 7822338331541218279556) (lf 8121032807) (lf 13087506460)) (node (lf 88521357631641) (lf 15906480325) (lf 16712007864) (lf 116560447045686)) (node (lf 15906250925) (lf 188022327394326) (lf 3309867) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 12282388627) (lf 9224371956933029675162) (lf 3547567)) (node (lf 114908697059465) (lf 139100905971885) (lf 1585320401457348688) (lf 3359103)) (node (lf 118209782210711) (lf 8486430125394151096454) (lf 8389500973) (lf 126454441230366)) (node (lf 1351717) (lf 16040845519) (lf 25636356158) (lf 1925315))) (node (node (lf 2617434119) (lf 170427993604118) (lf 105181121531399715324264476) (lf 3293515)) (node (lf 14161240211) (lf 105015844192430) (lf 15906709701) (lf 126453501706256)) (node (lf 102815008792731) (lf 936859236700815496) (lf 131407143362735) (lf 14362001443)) (node (lf 127005338427527) (lf 114912858284177) (lf 3449251) (lf 14227955796))) (node (node (lf 40133852209159) (lf 136901614297241) (lf 139103053652125) (lf 3375457)) (node (lf 14295670917) (lf 46734412161093) (lf 128108608413863) (lf 123155503644696)) (node (lf 14832345229) (lf 1679437) (lf 1024121) (lf 109963242962996)) (node (lf 1532079) (lf 8043744303020015894674) (lf 3309861) (lf 15772467302))) (node (node (lf 9887797121271134789636) (lf 4094124085) (lf 105784551419033653416149022) (lf 3441009)) (node (lf 47832447049751) (lf 47833655336967) (lf 860233) (lf 123155772080156)) (node (lf 123705863954585) (lf 15906480269) (lf 1135045110511911098) (lf 12214689846)) (node (lf 15906349229) (lf 118211661586583) (lf 3506485) (lf 15906349229))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 999917328870719638) (lf 3506487)) (node (lf 1171471) (lf 8389107765) (lf 123710025097375) (lf 3252619)) (node (lf 87421443301511) (lf 118211393167559) (lf 16712016073) (lf 138548935098396)) (node (lf 123705863905425) (lf 7449747535) (lf 141304224768237) (lf 13423370312))) (node (node (lf 13221568645) (lf 12416622771) (lf 51133398294557) (lf 3227975)) (node (lf 7674638256168252850316) (lf 516155) (lf 123710025113761) (lf 3506559)) (node (lf 18790686742) (lf 44535120437257) (lf 15906480301) (lf 12080021539)) (node (lf 11611185285) (lf 5436465225) (lf 17249042656) (lf 116561655005256))) (node (node (lf 11208302727) (lf 105015777091735) (lf 121510733455517) (lf 3391829)) (node (lf 14295474323) (lf 21475344444) (lf 129757540286628) (lf 85772107743256)) (node (lf 981871590655615122) (lf 745549) (lf 202317522370664) (lf 15436374118)) (node (lf 162734700544036) (lf 123709085524113) (lf 3293453) (lf 126458199326806))) (node (node (lf 1677860873) (lf 136351858458776) (lf 53332690034775) (lf 3514795)) (node (lf 17044108140563) (lf 13758963909) (lf 1071984270166769830) (lf 138548666662936)) (node (lf 122608365609119) (lf 7315497029) (lf 696373) (lf 12080472116)) (node (lf 1417261) (lf 14295916741) (lf 3408169) (lf 16912449643)))) (node (node (node (lf 1335431) (lf 12819226767) (lf 16846135515) (lf 3350935)) (node (lf 113810124972175) (lf 33538661785629) (lf 1008928926708973726) (lf 3473785)) (node (lf 118207768879239) (lf 118210990497927) (lf 909419) (lf 100066161770526)) (node (lf 1335331) (lf 100949364644900102929432590) (lf 1153060609606910140) (lf 14362894422))) (node (node (lf 1351813) (lf 12685058213) (lf 68725987057741) (lf 3457353)) (node (lf 1237139) (lf 516143) (lf 1153045214564942032) (lf 98965710602256)) (node (lf 12416393367) (lf 12101532526851584983048) (lf 909415) (lf 1597475)) (node (lf 3691372583) (lf 6510223437) (lf 3195139) (lf 13422649416))) (node (node (lf 13355835527) (lf 855785096552530086) (lf 123709890928797) (lf 3490135)) (node (lf 14295474329) (lf 565315) (lf 61029808136231) (lf 98966247473176)) (node (lf 51131384569869) (lf 1794253) (lf 2056419) (lf 16643981347)) (node (lf 385069) (lf 1008921229187940496) (lf 3408153) (lf 138552827412566))) (node (node (lf 84122371432583) (lf 12685107355) (lf 53332690001951) (lf 3457383)) (node (lf 47830836387863) (lf 14295867589) (lf 7047274569) (lf 98966515908636)) (node (lf 8191210140627843104910) (lf 14832771277) (lf 17181909224) (lf 12214362166)) (node (lf 7315234829) (lf 52232641372183) (lf 3522857) (lf 7315234829)))) (node (node (node (lf 873787397950718084) (lf 12282405043) (lf 14967070875) (lf 3473729)) (node (lf 927837191354310790) (lf 139100906021045) (lf 53332690051153) (lf 3219847)) (node (lf 118209782145171) (lf 127007486173319) (lf 2056427) (lf 116558836432926)) (node (lf 1368227) (lf 14966972615) (lf 7449862207) (lf 15436636262))) (node (node (lf 1543577607) (lf 1396149973036613654) (lf 68725718556701) (lf 3195211)) (node (lf 10403111059) (lf 4228309023) (lf 1153045214564843680) (lf 116557896908816)) (node (lf 828750302635278472) (lf 110514274869385) (lf 909359) (lf 13423108168)) (node (lf 88859811120685952352403462) (lf 6510223377) (lf 3326211) (lf 117661971955796))) (node (node (lf 7305658333200028598407) (lf 855784546461073558) (lf 139103053717709) (lf 3342685)) (node (lf 12147990661) (lf 1728707) (lf 1612345848116068390) (lf 109961363914776)) (node (lf 12684861595) (lf 1794243) (lf 1859763) (lf 100067638165556)) (node (lf 1532077) (lf 14698602707) (lf 3522841) (lf 136354475212896))) (node (node (lf 110511187370117) (lf 16845856923) (lf 6376087583) (lf 3342701)) (node (lf 30238650327059) (lf 1630279) (lf 7047274569) (lf 109961632350236)) (node (lf 88521357631633) (lf 13758931085) (lf 140754200363192) (lf 117659958689846)) (node (lf 12684992677) (lf 1540282755446259734) (lf 3326251) (lf 12684992677)))) (node (node (node (lf 4630814725) (lf 6863008549520194945170) (lf 1810525) (lf 3178821)) (node (lf 114909770817679) (lf 139100905971869) (lf 193520556818512) (lf 3383707)) (node (lf 118209782145159) (lf 8486466157489704943750) (lf 7315497005) (lf 10604077086)) (node (lf 3557138469) (lf 16040714383) (lf 210014103650366) (lf 16643981379))) (node (node (lf 4764917767) (lf 1396149973036613654) (lf 123709890978005) (lf 3342667)) (node (lf 10537345171) (lf 105015844126878) (lf 15906709669) (lf 9664552976)) (node (lf 120407194837147) (lf 8560226109437932765320) (lf 131407344877774) (lf 14362632278)) (node (lf 127005875298439) (lf 123709085573265) (lf 3482023) (lf 15772319828))) (node (node (lf 4899020807) (lf 136901614280857) (lf 9298167940976811344076) (lf 3408225)) (node (lf 810733705035399300) (lf 46734143692805) (lf 127008828350631) (lf 126454038577176)) (node (lf 8117414157133615939724) (lf 5436448837) (lf 991317) (lf 116560312827956)) (node (lf 1925295) (lf 1744981) (lf 3326245) (lf 136354877866086))) (node (node (lf 86321394720901) (lf 4094124061) (lf 123710025195735) (lf 3457393)) (node (lf 47832446984199) (lf 56630687948871) (lf 8121032777) (lf 126454307012636)) (node (lf 123705863954577) (lf 8707854109071898083468) (lf 2072701) (lf 15772074038)) (node (lf 15906218125) (lf 122060220809414) (lf 3522869) (lf 15906218125))))) (node (node (node (node (lf 1335429) (lf 12819226791) (lf 1794139) (lf 3522871)) (node (lf 87420906365063) (lf 4094009373) (lf 122610245099679) (lf 3375481)) (node (lf 100615985504407) (lf 127007486189767) (lf 136355080093896) (lf 10603487262)) (node (lf 725166411895472272) (lf 6375989319) (lf 141304224768221) (lf 14227767363))) (node (node (lf 1155205) (lf 12685058227) (lf 53332555767885) (lf 3293511)) (node (lf 7674638256168252850312) (lf 4228309039) (lf 141302345490593) (lf 3539327)) (node (lf 153933305790472) (lf 12101532530700077023300) (lf 139104127393965) (lf 12080930868)) (node (lf 12148056197) (lf 6510223439) (lf 17249009888) (lf 117661166649416))) (node (node (lf 13355786375) (lf 101717107859607) (lf 139103053766813) (lf 3359063)) (node (lf 14295670931) (lf 2621502) (lf 129757942939812) (lf 86871619387416)) (node (lf 981886983818403986) (lf 12175328519692063703106) (lf 202317522370640) (lf 1925155)) (node (lf 1333122666856742920) (lf 1008921229322191048) (lf 3457297) (lf 14362173526))) (node (node (lf 40133852274697) (lf 4228358203) (lf 6510338139) (lf 3539297)) (node (lf 30238247673875) (lf 14295834821) (lf 1071983720075411622) (lf 86871887822876)) (node (lf 7010483411371519295630) (lf 7315628109) (lf 2039929) (lf 15772057652)) (node (lf 4094009381) (lf 14832804037) (lf 3424553) (lf 16913358972)))) (node (node (node (lf 1597575) (lf 16040583343) (lf 14832853147) (lf 3375425)) (node (lf 113810124955783) (lf 68723570810909) (lf 1008928926708908190) (lf 3506553)) (node (lf 118209782161559) (lf 127007083520135) (lf 1941739) (lf 10603749406)) (node (lf 303139) (lf 14027448519) (lf 1153060609606779068) (lf 15033172035))) (node (node (lf 1613957) (lf 846777897163571364) (lf 53332555702301) (lf 3490121)) (node (lf 1269907) (lf 516127) (lf 1013431976714698912) (lf 100065222246416)) (node (lf 101715631349911) (lf 12101532530700077023240) (lf 7449927759) (lf 1335363)) (node (lf 6912598055) (lf 6510223433) (lf 3227907) (lf 15772221512))) (node (node (lf 11208417415) (lf 855785096552530070) (lf 139103322218701) (lf 3539287)) (node (lf 12147957893) (lf 581699) (lf 1612349146718330950) (lf 100065759117336)) (node (lf 1279072875734867980) (lf 1695939) (lf 2056403) (lf 16644333688)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 3424537) (lf 126458870415456))) (node (node (lf 110510650499207) (lf 12819325083) (lf 6510338127) (lf 3506535)) (node (lf 30238247673863) (lf 13758931077) (lf 860263) (lf 100066027552796)) (node (lf 8191210140627843072142) (lf 15906513101) (lf 140754200363192) (lf 13087719478)) (node (lf 11879686309) (lf 188022797295686) (lf 3244331) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 14698569883) (lf 3506497)) (node (lf 1225023080250851336) (lf 139100906021021) (lf 1585320401457348688) (lf 3391869)) (node (lf 100615985488007) (lf 127008023044231) (lf 1941613) (lf 117658348077086)) (node (lf 1466531) (lf 16040714439) (lf 25636487262) (lf 1925187))) (node (node (lf 2617319431) (lf 170428463505446) (lf 105181121531399715726983196) (lf 3244363)) (node (lf 14161207443) (lf 105015911309471) (lf 1153045214430625952) (lf 117657408552976)) (node (lf 32437673631771) (lf 128107132035271) (lf 7449927759) (lf 14227767331)) (node (lf 100617059360903) (lf 101553310987325458780586000) (lf 3350935) (lf 123159530176596))) (node (node (lf 1122313) (lf 101717107974297) (lf 121510330736797) (lf 3211615)) (node (lf 14295474309) (lf 1859779) (lf 13208364209916567142438) (lf 116558433779736)) (node (lf 10805813389) (lf 1925339) (lf 1728691) (lf 12080144436)) (node (lf 1925293) (lf 14430134419) (lf 3522845) (lf 138553498501216))) (node (node (lf 110511187435657) (lf 9224227824150620029082) (lf 6376054863) (lf 3285391)) (node (lf 47832446984211) (lf 47834058006599) (lf 8121032777) (lf 116558702215196)) (node (lf 123705863954589) (lf 15906611405) (lf 16980599003) (lf 123157516910646)) (node (lf 11611185293) (lf 1540282755446259734) (lf 3391797) (lf 11611185293)))) (node (node (node (lf 9463472261) (lf 1482805) (lf 53332555817045) (lf 3227973)) (node (lf 6493974569610265067656) (lf 139100905906333) (lf 193520556802128) (lf 3408255)) (node (lf 6715326495144419672198) (lf 1646665) (lf 13429788191944845393964) (lf 15771877406)) (node (lf 3557072901) (lf 8781650092566125265038) (lf 210014103650366) (lf 16644595832))) (node (node (lf 4765048839) (lf 105015777091763) (lf 139103322218715) (lf 3359055)) (node (lf 12147957907) (lf 21475344444) (lf 129757943185604) (lf 15771762704)) (node (lf 120407060603027) (lf 1044945627757707400) (lf 131407344681134) (lf 15033172003)) (node (lf 819750800901554310) (lf 123709085556937) (lf 3514795) (lf 136353669906516))) (node (node (lf 1677795333) (lf 101717040857240) (lf 8265136760400524181660) (lf 3440993)) (node (lf 954848893111255172) (lf 11953832472922519257092) (lf 1071984270166999238) (lf 10201423896)) (node (lf 1302559) (lf 6241787981) (lf 991285) (lf 117659824472116)) (node (lf 1532067) (lf 186923151433796) (lf 3211559) (lf 138553901154406))) (node (node (lf 112710479126669) (lf 8389107771) (lf 123710025195679) (lf 3482023)) (node (lf 87421443301523) (lf 56630687883271) (lf 16712016103) (lf 10469859356)) (node (lf 88521223381137) (lf 1695823) (lf 8389500989) (lf 136351656640566)) (node (lf 1433647) (lf 122060220809366) (lf 3359031) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfba3f5c2a90585 0x1a2c32f47ed85f2 0x85412747ef8b9e 0x1fce15a859a8fe3) (w 0x172c2e1864707e9 0x11b41fa47f58252 0x1fe634e86468fef 0x19b426a47fb8c52)) (q (w 0x17fa3fec64b0b7a 0x20062e587ff8d3a 0x201609288038472 0x1a5a403c4710fe5) (w 0x155427048098d32 0x203607981249017 0x28a407c52d0b31 0x20461ac80830112))) (q (q (w 0x5460a880af0285 0xfc4409c7f90b95 0x16ec350859a902b 0x11fc1ac48178c92) (w 0x31400a4819890a 0x8e240dc3e9005e 0x1a7434d481d81f6 0x3fc0828014903f)) (q (w 0x208e07d83f29043 0x11e4412c81707e1 0xc14201482781f6 0x8640a348298902) (w 0x3b43fb482b8436 0x20b60bd81348fef 0xf7c323869d0c85 0x1a64308482f87de)))) (q (q (q (w 0x20ce34a86349063 0x1a6c41ac69d0cb5 0x152241cc49d106f 0x19fc325483b89d6) (w 0x1a64322483d8cda 0x1b8a41fc65d0c8b 0x191a420c6d50a0a 0x210e1f78835906a)) (q (w 0x185c422c6650cc5 0xb14424c49d108f 0x213641885f69097 0x213e35288450935) (w 0xffa428c30b0801 0xb8c1f448538906 0x215e186840290ab 0x183a42cc2ab0b35))) (q (q (w 0x15e413b485b8d3a 0x217e3ff860e90bb 0x1bda430c2c7046e 0x5a2431c6ed01a6) (w 0x1a7433c486582e6 0xb1a434c66910cf 0x34c3b5486b90be 0x196c24e486d8f82)) (q (w 0x17cc32c863a90df 0x52438c1cf068e 0xe241f74873818e 0x21d618680148713) (w 0x17d60e785b70be9 0xb1a43bc29d0b1d 0x3343ae48798546 0xd62431c8630196))))) (q (q (q (q (w 0xb1a43dc44508ae 0x21fe24e887d908e 0x220619f836b0681 0x52441c6990bed) (w 0x10023cfc74f0f3e 0x86c00a4885861a 0x216e42d869a910f 0xb4c43a4889858e)) (q (w 0x222e2ab840090eb 0x22360c081730e31 0x184c344c68b0d11 0x22462418402911f) (w 0x942449c69d0cd1 0x15dc20d48958aae 0x22662238358912f 0x1a6a2f9c5f3039d))) (q (q (w 0x103c258469b90ce 0xf6409f841a90cf 0x170c33484ce827f 0x227642d880e9137) (w 0x1c4638487110029 0x1e2439c88210e29 0x227e42f82c29043 0xbc450c02d0985)) (q (w 0x21ee43d881a9147 0x6a2439c0db10e5 0x12fc26181f9005a 0x654439819505ce) (w 0xf4c06b8014914b 0x5243dc87b114f 0xb4c454c0d10182 0x218615588609157)))) (q (q (q (w 0x22b61d080570685 0x7740ed84130af5 0x8d642f8234915f 0x22c636b825d0eb9) (w 0x22ce36682590d9d 0x22cc12d825d0ea9 0x22d60ca88a89167 0x22d445bc5630dc9)) (q (w 0x96c3b948b59166 0x161c2ac48b98dae 0x22f617683e89177 0x8da45fc2ab046d) (w 0x1302460c2ab113e 0xa0c46048c38a2e 0x1a5e4188696918b 0x17962fb86990bc9))) (q (q (w 0x20c62f3868b0c25 0x59c1ca84150915 0x170432748c782de 0x22aa464c60707ee) (w 0x130a455c053032a 0x21ec36248cb85ce 0x232a466c6e10506 0x65443948cf805a)) (q (w 0xfa422a88b690e7 0xb8c467801507a6 0x1b34029819505a6 0x233e2bb88b685c7) (w 0x90436788cd1181 0xd641e888cf0ab2 0x15cc43986cd05c6 0x6ac0ca82d3060e)))))) (q (q (q (q (q (w 0x1b8426e84db00a6 0x233630782c885c7 0x11ac1f786470b86 0x234646086ce919f) (w 0x882467c2f5119d 0x234e2dc819b0bee 0x52467c283119d 0xfa41ff802f015a)) (q (w 0x23561e7840d0826 0x23542ac824104bd 0x1b6418883cf06b2 0x14c0ca82d3119e) (w 0x136c2b986e109ba 0x6ac46848cf8d9a 0x115445e48d18506 0x15cc4688231116a))) (q (q (w 0x233c1a48319079e 0x136c171805305a6 0x66c46142e38d9a 0x22da45ac1c50a96) (w 0xb4c2a7881b08b2 0x1b143668053032a 0x66c0e2481b85c6 0x136c12f85729187)) (q (w 0x9044538558919f 0x14c0ca82d3119e 0x206c26d857309ba 0xfba171c2e30d8a) (w 0x8dc30285bf0c9a 0xb2240dc2ab08d6 0x6ac43048a78516 0x235e345864891a3)))) (q (q (q (w 0x236e1f788d98d42 0xb8c10f88d11165 0xb22171c4db0ae6 0x5d436288d18506) (w 0xabc16348dd82de 0x237646e86c711bf 0x23862e1864707dd 0x16f42f3867d1169)) (q (w 0x238e30986150b76 0x197c472c68b0c55 0x23a624e832f11cf 0x1a2c30048eb80d2) (w 0x166c11b86018d42 0x23be03486a891db 0x17bc478c6850b5d 0x7e429448f38002))) (q (q (w 0x78a47ac4bf0986 0x1a2c2f3429b8536 0xa6a47bc67b0bcf 0x23c431b429b852a) (w 0x1272478c3470002 0x17fc11d48f9908a 0x11ac1f748fb8b86 0xb6428b84be91fb)) (q (w 0x24062b086e491ff 0x170c43749038dae 0xebc482c3ef0c8e 0x2372483c2f508d6) (w 0x92c10a86cd11c6 0xb1a124c1ab0492 0x2184367424b8c1e 0x137426d81ab0492))))) (q (q (q (q (w 0x4f43624249875e 0x127c20e842b0836 0x18ac36385bb0cbe 0x1a4475832f08e2) (w 0x1b5c17a82490d52 0x15dc2ac83af05c6 0x1b84188835907aa 0x137448386d905a6)) (q (w 0x4f4223841a8493 0x92627d824891bb 0x13ec19388ff0a95 0x16ec2de862b0cfa) (w 0x136c17a865f0cc2 0x12fa2dec3af09ba 0x23ae16c88e38a42 0x22d247fc2ab058d))) (q (q (w 0x16ec2df867b0bd6 0x13ec193862b0c5e 0x242629084c0916b 0x136c0d582f51169) (w 0x136c12488eb09ba 0x5ba124c3af09ba 0xdbc25f48b582ea 0x78a475c3c706d6)) (q (w 0x23aa14bc297053e 0x226214fc31f0926 0xbc1be489988b6 0xd640f180150a4e) (w 0x57409e813b015e 0x4fa485c899052e 0x1f41ac80150aee 0x4fe44c890b00fe)))) (q (q (q (w 0xebc21585bd093d 0x4fe0ba813e8b7b 0x25414f85bd0d8a 0xb4c12482090126) (w 0x137426d8053032a 0xc4417186d70dc2 0x166a04ac9070db2 0x11c443f4249906e)) (q (w 0x9bc15d429f855e 0x16d22dec16f02d2 0x30c00a45b58b6e 0x21fe10c85588b6f) (w 0x201e4038471109d 0xb8c36b80951201 0x2266332864c812b 0x206a480c46b0931))) (q (q (w 0xa8c2cd490785ea 0x444363490d849e 0x166c15182af049e 0x1594459490f8436) (w 0x16ec350890f1223 0x243e36783ef0c92 0x52489c21903c5 0x11ac483890f1146)) (q (w 0x14c0d5819505a6 0xc2c36c84dd09b6 0xb8c36b80950daa 0xaac476409585ea) (w 0x118c2b285731166 0x1b5c26d81ab012a 0x15dc2ac409585c6 0x1046245841105c7))))))) (q (q (q (q (q (q (w 0x15b2245c5610dad 0x210c24c48a389b6 0x241e1d7849e9087 0xfca487c5630eb9) (w 0x8f430285bf0c9a 0x16fc302823a922b 0x8040df464d8c9a 0x16fc2f581c8922f)) (q (w 0x13ec1d7832f0c5e 0x18ba48dc06b1233 0x247e2f5891d8cca 0x4ac2eac5c10ba9) (w 0x248e07181289243 0x2492c3b50939 0x5aa2d7c5b10b5e 0x19409445b18276))) (q (q (w 0x24a601881a8924f 0x6540dc8913049d 0x24ae10a822e9227 0x181a2f6c5c10bd9) (w 0x13ec19746078b82 0x24be035892d875e 0x73a2fec5c10bf9 0x68c49548f391e6)) (q (w 0x24ce473849e9263 0x73a49ac3af064d 0x1ac19645ef8bde 0x18de31b8346926f) (w 0xa4e14c829303c5 0x198433ec67f0cf9 0x24ee24f854b1273 0x24ce1d789331259)))) (q (q (q (w 0x173249ec13d0835 0x1d6a49fc5f70d32 0xc2c12c891b0aca 0x250604a82f50356) (w 0xbd448d88610ee1 0x2540d5830b1282 0x152c2e086829283 0x8c03c45c18c32)) (q (w 0x136c4a085729287 0x170c2ff88be9283 0x18b633f862c928b 0x2e410e49478ba2) (w 0x25264a3812a8173 0x12724a5c4db0ae5 0xed4359494d91ce 0x964495494f875e))) (q (q (w 0x254e30982c692a3 0x25560d582f51235 0x252603589491259 0x255e09587ef093d) (w 0x13024acc2590fe1 0x2004094495b8a46 0x257632285cc9003 0x1eca4afc5650ed5)) (q (w 0x4a24aac30b12aa 0x258632385c30b96 0x19341f9496387e6 0xbd43c0864d81e6) (w 0xb42db49658356 0x15ca149c29312a2 0x259e26d85b784b2 0x25043e6809512ca))))) (q (q (q (q (w 0x17a633f85e892cb 0x204c1f949698ba2 0x130a409c0f3101a 0x25944af496b8336) (w 0x25b6215849892cb 0xa4a4b2c56112c9 0x4a2149c1950372 0x4f41ac496f81de)) (q (w 0x242c0ae83c112e3 0x173a485c29702ea 0x25ce30985cf8d16 0x221c2084975824a) (w 0x1ab4485813f00fa 0xed4183870b0dda 0xabc20e842b0742 0xb1c24c849d0eb6))) (q (q (w 0x170c307865b1236 0x23f43aa86470372 0x1d7c3b3881b08d6 0x65424982f505a6) (w 0x221e26e80530356 0x2564485c0e30249 0x172c30782c70546 0xbd447e86470b86)) (q (w 0x25e640d86ee92ef 0x29c46380571245 0xe841da86af02ea 0x170c2e5865b093a) (w 0x206c47e870d0c8e 0x25ee24982f508d6 0x170c4bec60f11bd 0x8044bd87f70c8e)))) (q (q (q (w 0x25e40df8209040e 0x6ac0ca82f512ee 0x25942b2888700a6 0x210a3fbc0951282) (w 0xbd43fb842b08d6 0x15944b388868fef 0x210e04a89651282 0x6ac42188bf0ee9)) (q (w 0x210e2ff89410fee 0x18cc2d5861d05bd 0x119c1d682df868e 0x127c00d832508de) (w 0x196c09583df0932 0x210c2e185cb0c86 0x1f1c3c580950856 0x1dd200dc9410fee))) (q (q (w 0x1be414985ab90c2 0x221c3fb87c90036 0x14c0d582d30aca 0x6e04a894112ca) (w 0x1bba321c195122d 0x22d437a47f78856 0xb2415782830e26 0xc1c1ca86b3058e)) (q (w 0x18409548438732 0xebc4a6892c90c3 0x22d648d87a6910f 0x245e2e1864711f9) (w 0xe8448249418cb6 0x2502482c46b05ea 0xbd447e494185ea 0x1c5409f86f6929b)))))) (q (q (q (q (q (w 0xb1c16482af0506 0x253432385c30c1e 0x250424e83b50d6a 0x1ed4208846b120a) (w 0x246c3d2830b060e 0x1d7412f81b90482 0x65424982f505a6 0x1ef426e80530356)) (q (w 0x1e9209fc0950036 0x104648d87b50616 0x964482c7731036 0x2540d582f5027e) (w 0x4fe26d85730036 0x11ac0d582f51169 0x8740f083589283 0x161c22a84430ab2))) (q (q (w 0x2b400a802f07d2 0xb4c18883cf07fe 0x259626e8053032a 0xb4c4b288a51281) (w 0x118c26e84db00a6 0x246c45287a69283 0x14c0d582f505a6 0xffa452c4dd09b6)) (q (w 0x91c4528965879e 0x25044b3c4db0ae6 0x210a4a0c46308d6 0xb1c24e82a3076a) (w 0x1d6c48b860f0cb6 0xfac18c82f51236 0x22f41ac484385a6 0x156428a85770b0e)))) (q (q (q (w 0x259c45a839507f2 0x6ac17a82d31086 0x4fc4a084dd00a6 0x90412380951146) (w 0x12721fcc4db0ae6 0x196c2e5812b115a 0xc2c452891705ce 0x250426d82f507f2)) (q (w 0x233c04a88a3027e 0x14c169887287f3 0x4fe09f83f91087 0x19242dd86a110b1) (w 0x16ee23583f507f3 0xfca324c2f10985 0x25cc09446478c8e 0xfca451c2c910e7))) (q (q (w 0x198c48048a581c6 0xa2c16486170b7e 0xbd420885bf8862 0x210c3e080950356) (w 0x492208c13f0036 0x170e32385c30b96 0x104437b82931209 0x14c0d582f505a6)) (q (w 0x6c42187bd012a 0x4fc3e0890f0527 0x158c3c0401b8036 0x654169887a8823) (w 0x5d4357464780a6 0x21ee09f84109087 0x252456c91b0f65 0x1f3245ac13f12aa))))) (q (q (q (q (w 0xbd42b188b50c9a 0x21ec09f80950356 0x21ee4a381288c9b 0x6ac17a83071159) (w 0x232a456c13f012a 0xa0c164861111a6 0x22b432383190e0a 0x137426d805305a6)) (q (w 0x22b609f87e70036 0x17dc11082ed12d5 0x23542e683590b72 0x90414185590256) (w 0x191c2b9806b0e0a 0xc2c18883cf0f66 0x65416987e7115a 0x4fc26e84db00a6))) (q (q (w 0x16e604a864d0036 0x86c2ac45f78ac6 0x246c3ad464d87a6 0x25417a81ab0bee) (w 0x17de18380958526 0xb22456c9210ccd 0x198e33186650c2e 0x16fc37648b58932)) (q (w 0xa4c3af87670c8e 0x6c04a830b0bee 0x16e43b5401b8ac6 0x6e09f82930036) (w 0x1fc1e340959156 0x4fe0bf809f014e 0x10ac1638847093d 0x1a4356813f0dda)))) (q (q (q (w 0x1d6c1d7891900ae 0xaac3af830b0622 0x190c0df82091036 0x96c459825d1162) (w 0x14c17a81950356 0x25400d81210926 0x1f0204ac4db0ae6 0x96c4a5413f8aca)) (q (w 0x96c2b942938036 0x242449484be8b73 0xbcc26145bf8a42 0x156410e80050352) (w 0x17de2df83590aee 0x16fc2fb83d506b1 0x17de34e85e28b7f 0x22a42df45ff8bfe))) (q (q (w 0x6fc0e881db03ba 0x14c16981950622 0x87c00d84dd09b6 0x212a26ec293012a) (w 0x25e43868283055e 0x1abc053817f02f2 0x24641d7805700d2 0x16ac235881b0ee2)) (q (w 0x8041cc838f05ea 0x6c0ca81ab037e 0x137418c8293012a 0x209a0bfc05305a6) (w 0x15943b944dd856a 0x15943da45ab9036 0x22ac18580950b7f 0x22ac17a85ab0036)))))))) (q (q (q (q (q (q (q (w 0x6c04a829302fe 0x124c2d2401b8356 0x6e26d856d0036 0x25603b81790269) (w 0x166a0bfc0af02d1 0x15843b94293855e 0xd1c41986568b57 0x195e331849e8c8f)) (q (w 0x29a331c25d0ae5 0x15843ae482782f2 0x212e34d85449067 0x11ac42c48a98b2e) (w 0x8d611a82c69157 0x15ba458c5650f6d 0xe644b848cf84b2 0xb4c40c816f02d6))) (q (q (w 0x130c1b984c09033 0xe541c784ae91a7 0x23dc0e44905889a 0x245e4ba82c891ef) (w 0x93a149c4790525 0x4aa48cc25b020e 0x1ac27d81c912d2 0x24a603581c89237)) (q (w 0x14b42cb494189f6 0x252e34d8548928f 0x1a2c35049558b2e 0xaf40ea821292cf) (w 0x75415e496b8406 0x12e4271497183a2 0x12041fe497589fe 0x25e6016895092ef)))) (q (q (q (w 0x25ee1ea847d07f9 0x25fe08a83d70801 0x260603580650d65 0x1ab24c1c6650cdd) (w 0x14142b949858766 0x135c41e83f2930f 0x18be4c1862e9313 0x260e028805304a1)) (q (w 0x133a4c5c3970a7d 0xcb24c6c54510d2 0x12e4270498f8ff6 0x264e28185729323) (w 0x7024cac68b0cf5 0x155c44a824f040e 0xacc2398870932f 0xe0c1b0851b0562))) (q (q (w 0x15242a285990b2e 0x1a7434586790d42 0x6c426b86690cd6 0x19e42a442b38a5a) (w 0x266e02281349333 0x167a3f9c4790fe5 0x167e335868b0d42 0x26760b3847f028d)) (q (w 0x13124b3c9670cd5 0x19fc336422d845a 0x267e24184b48cdb 0x268623e84410961) (w 0x139a2fbc5f70cd1 0x268e295866985ea 0x26963e684790e45 0x15ca4d3c0210269))))) (q (q (q (q (w 0x265431549a989fe 0xecc198854b0c57 0x4ec13b499580d2 0x236646c83f09357) (w 0x1eaa4d6c52b09bd 0x1f024d7c4fd09e6 0x26ce2ad89b18aba 0x1ee24dac58d0fcd)) (q (w 0x23643f949b78a5a 0x26e602384e28fe7 0xcc24ddc46302dd 0x16d400049bd8766) (w 0x26fe03483308b6b 0x5ba4e0c1bd04a1 0x21c05349c38116 0x271e105824c938b))) (q (q (w 0x8543f8820704a1 0x272e42d859c9393 0xcba4e6c52d058a 0xecc29685490c56) (w 0x27461878340939f 0xfde352889907ed 0x11e44e9c2af1399 0x275e296854493ab)) (q (w 0x18624ecc4a70269 0xb1616286198c36 0xa8c12649db8d4e 0x94c104816e93bb) (w 0x236414949df8572 0x7bc10949e188f2 0x2796046839e93c7 0x262629682f91311)))) (q (q (q (w 0x279e005800301bd 0x19aa4f4c04f0499 0xbd44d6466b8d16 0x26b625c84de8d17) (w 0xb1a4f5c4bb0b15 0xa2c377488f911e 0xa2c37e49ed8f02 0xa2c37a49ef8fbe)) (q (w 0x186416349f18f66 0xa4c157888893e7 0x1c8c07d878093eb 0x162c2a684c493ef) (w 0x8760cb821c93f3 0x14f22bdc5150af5 0xb4c18e453d8a22 0xc6e169831a863b))) (q (q (w 0xf6a18cc2d30631 0xb4417943db85aa 0x6fe0ca81be85e7 0x14fa0e0c1950381) (w 0x143c294453f8a22 0x6a60c981a88a53 0x262a05cc2730171 0x142c28f498b8a22)) (q (w 0x6d60c881b48a3f 0xc02170c2cd05c1 0xb3c1814301859e 0x6860c781a08607) (w 0xe2240cc1771031 0xd5446a438988ee 0x2626276898891ab 0x20424e7c4ed139d)))))) (q (q (q (q (q (w 0x13bc1594811801e 0x16ce2d980008567 0x73a000c5ad0001 0x182413441cf8be2) (w 0x16b6319834684d3 0xd1a2f8c635068d 0x18ec1a346098c72 0xd1e31e83468c67)) (q (w 0xe3634e863f0719 0x171a134c69904d1 0x19942e945c78cfe 0x175e30d85d68ba7) (w 0x16b22e4c61b0b91 0x1a5400045ad8d26 0x17c634a85f08003 0x187a2ecc6850bb1))) (q (q (w 0x1a14312461b8d0a 0x73e33b81ce8c3f 0x1712304c6770c11 0x196431045c58cb2) (w 0x189632c86268c43 0x16ca313c6590ca5 0x196431945b38cb2 0x177630685dc8c67)) (q (w 0x52306c79b0029 0xb5400a434f869e 0xb46168801485ab 0x5231ac72d0029) (w 0xb2c00a46398f32 0xb4e16980148597 0x5216bc2d70029 0xd5400a434b8696)))) (q (q (q (w 0x18ee3c2801486ab 0x5231ec7890029 0x1e3400a463f8f46 0x19663b780148ca7) (w 0x52332c7950029 0x1e4400a46778da6 0x1a163ac80148cff 0xd6200ac6f30029)) (q (w 0x1cc41ac40138026 0x2600483588d27 0x1a4a007c00f06b1 0x1d2c30643598e96) (w 0x2e60cb80b88c1b 0x18e20c6c18d0c69 0x1cbc16546358e92 0xb5e0cc82d68597))) (q (q (w 0x18f231cc7350c75 0x1d4c31f463b8e72 0x18fe39e86528c7b 0x1992329c72b0cb1) (w 0x1b2c33b46598e8a 0x19de3a0867e8ccb 0x5233fc7270d09 0x244c12940158dd6)) (q (w 0x1a4e27d89948d0b 0x207234ac0031021 0x1c1234cc2a9113e 0x1e7a34ec283050a) (w 0x1f8c004800f0026 0x42c08082d08da7 0x42c080879e8dd7 0x1cae154881c8de7))))) (q (q (q (q (w 0x1a9c396c6070471 0x1d6c17c87628e63 0x1d6629687628e97 0x1dbe142828b0dd9) (w 0x19fa34cc2830d31 0x16623c2c10b0202 0x1e262a684e70a56 0x8ba3c6c2790591)) (q (w 0xebc1984791805a 0x1e664ae83de8f2b 0x1e8e215879b8256 0x20460d781b311e5) (w 0x145c44fc52b0a89 0x244e0d581c491e7 0x13424aec0e70b5d 0x27ee29689958362))) (q (q (w 0xd1a4fec4670b35 0x10024ffc3a7075a 0x8cc0e44a018a9e 0x165424e42338252) (w 0x14342a24a038a92 0x63c0e24a058a16 0xf5446e4a078322 0x1a0a46ec577090e)) (q (w 0x17541194a098baa 0x1a0c50142338bda 0x19cc28f4a038cce 0x20dc24c46738c66) (w 0x282e20f846713fa 0x1262506c0e70471 0x6d40e24a0f88ce 0x278e10289e29423)))) (q (q (q (w 0x182a509c5790b1d 0x5ba0e7c291039e 0x108c5074291810e 0x283e29684d08c17) (w 0x167250ac1b109a9 0xb2a50bc2b508e2 0xcea50cc0c701b6 0x115442a4a1b8612)) (q (w 0x122424386d2943b 0x288630c88de943f 0xb22511c52d099d 0x15a43488a258c32) (w 0x1f403980a8944f 0x271603789c480fb 0x150a514c3ad093d 0x2572515c50b0a1a))) (q (q (w 0x1ac094495d81de 0x28be0758238945b 0x166a42bc11910ad 0x10a424f4a31903e) (w 0x221608c88848853 0x1e7a519c4890805 0x1e7a03ec07d138a 0xff24e2c1130232)) (q (w 0x82c14d4a358616 0x4aa51bc1950a22 0xe2c2674a3980be 0x17543484a3b870e) (w 0x28fe03581c6947b 0x165a520c3a30c6d 0xa942cd4a438a1a 0x28f651e8568948b))))))) (q (q (q (q (q (q (w 0xcba523c30b09bd 0xc41684a4980d6 0x2936035812a9497 0x21424b7c05912dd) (w 0x25a40e54a4f879e 0x1a3a529c12b14a3 0x6f412a4a55923a 0x292e0c98a4a94af)) (q (w 0x166a52cc11b04a9 0x6ac12a4a5b88de 0x297e00982d294bb 0x4a2530c5791355) (w 0x299624c8a638fde 0x4c004800f0c7d 0x239c1984a678f92 0x28c430748e7893a))) (q (q (w 0x1f60ba807c9463 0x29a616388310391 0x29ae186811d0801 0x2162536c8ad0939) (w 0x25cc0954a6f903e 0x29ce4e582c694e3 0x265253ac5790b21 0x28c416349958b3e)) (q (w 0x29e63ff823894ef 0x100a51ac3cf1469 0x9642b84a7b85ea 0x66c13c895094fb) (w 0x2a0616c832c94ff 0x166a541c2ab0471 0x181c3384a8588e2 0x11bc2338632950f)))) (q (q (q (w 0x11bc23386369513 0x2a3640f85989517 0x7244b4c9690251 0x186411982c6951f) (w 0xf1a119c49d0cce 0x1fbc24e43c7871e 0x10142a984e29523 0x2a5618b84009527)) (q (w 0x5606c80db0029 0x297e182830d14bd 0xb4a53cca790c1d 0x24e424d4a97818e) (w 0x2a6e4ff85489533 0x2a76186806f0681 0x6fa00ac0c70029 0x2a7e27184df0416))) (q (q (w 0xce2550c5cf12a5 0x92a012c341004a 0x2a961558aa394de 0x22fa553c1b114d1) (w 0x6c44fd86710c0e 0x2aae021833a9553 0xb1a556c2a90469 0x2a1c11e4aaf913a)) (q (w 0x1036206857a9563 0x165a559c3d705a9 0x248a41bc499106e 0x16942b849238baa) (w 0x2ade1578a72956b 0x19ac3094ab988e2 0x3ac38b4abb89a2 0x2afe1c9853e957b))))) (q (q (q (q (w 0x2b0607582a90471 0x1272561c2f507f9 0xfc1804a3b9476 0xe141c084ce8603) (w 0xc9c3c143859476 0x1b4a51dc2cf059a 0x241694ac586d6 0xfa4224843d015a)) (q (w 0x9c42bd4ac780a2 0x2b2e422868e9593 0x294053801f0105 0x12141dc84b4803f) (w 0x5a41068092959b 0x8361a8847f02d6 0x15c2567c52d1151 0x56c0414ad18b42))) (q (q (w 0x29c0f8802706f2 0xc2c4bf40278142 0xde617c89ce82b7 0x26e2569c10910a5) (w 0x20d41f849b9808a 0xf1c05148358932 0xaf41a680830406 0x59424789710312)) (q (w 0x14c026821904a6 0xffc53589830626 0xffa041c3cf0802 0x2b2c24e43c7821e) (w 0x43c44a840095ab 0x2b6603882d495af 0xffc56dc3950635 0x2b7e1eb840115bb)))) (q (q (q (w 0x1b40bc81050269 0x2b8e296859c95c3 0x127a572c2af08e2 0x20d2573c5491272) (w 0x148c2c84ae9883a 0x137c00d84e095d7 0x2bbe236849c95db 0x12fa578c2b91231)) (q (w 0x271a579c4ff0972 0xf3c20049c7841e 0x2bde0de897495eb 0x27a610a89e912b1) (w 0x70257cc96709a1 0x6ac1294afb809e 0x13fc25c8aec95fb 0xbdc1c4838c95ff))) (q (q (w 0x133a1c4c7f90a66 0xfa21c6c3f5107a 0xb9c1f4483d879e 0x2c0e03383789603) (w 0xcba582c7f907e5 0x112c2c94b078c52 0x94c025816e9613 0x259e4b385989617)) (q (w 0x2bd214cc2991261 0x2aac4144b0d823a 0xf9c224800f0772 0x8da555c30d087a) (w 0x3cc1f94b0f8322 0x2c4e25c85589623 0xba41f44b158636 0x105c20785650f0e)))))) (q (q (q (q (q (w 0x2e420c8351162a 0x10541fe82cb043e 0x158c3d04b17882e 0x1e1a58dc5a11633) (w 0x2c7e3d08b1d8ac2 0x105c1ff80b5162d 0x2d41ff4b17882a 0xfa2590c415082e)) (q (w 0x12e418d4b23805e 0x152a592c35105d6 0x145c27784d510d2 0x14141a184c70742) (w 0x1e4c11580210362 0x15645928b150616 0x130a58ac351059e 0x180c33684d509d2))) (q (q (w 0x2c9616781b10476 0x1e3c3d085a10961 0x1ac3cd87a3086a 0xbac5924b27859a) (w 0x2c9c3c1830b0f26 0x1e1c58a85550446 0x58409e86f101b6 0xffc1fe80e3023e)) (q (w 0x105420b84190eda 0x1b4459082cb081e 0x2c5658b875704ba 0x49258bc5610f41) (w 0x2c5a3ccc42b0f32 0x1e643c78b2195a2 0x48408f813d0de2 0x1e1c0718b15059a)))) (q (q (q (w 0xffc05a82cb1646 0x47e20b840f082a 0x103c5918b210f0d 0x11c45524799882e) (w 0x42438787990f1e 0x2d4165811f0da2 0x105420b876d07fe 0x15943ab411f962a)) (q (w 0xb1c582860e8f33 0x2c5607982cf0556 0xf7a590c2a9058d 0x2bc1654b258856) (w 0x2c9e20784171646 0x1e2a1fcc46b07f1 0x14142b64b29962a 0xb3c27489349657))) (q (q (w 0x1c3a596c62d059a 0x974150813d0e56 0x2cb42b74b2f84da 0x193c3258607165e) (w 0x1e0c2c7858b03f6 0x23f420c840f1656 0x158c3ab456f859e 0x15c4597c25d165b)) (q (w 0x2ca4368856f0f42 0x15be3b6811f0f16 0x60438786990de1 0x974258875702f6) (w 0x10542b785710f1e 0x2ca4368878b081e 0x2c5a2b7c76d023e 0xfe447e4b298b42))))) (q (q (q (q (w 0x15bc594878f1663 0x2c9c3c3878b059e 0x2bfa08fc76d023e 0x11e41fb456f8a56) (w 0xfde16780fb0526 0x25b2593c2cf1621 0x1cb43274b2988d6 0xb3c27b89348e5b)) (q (w 0x15743c34b33859a 0x2cde1738782966b 0x286459cc55f0ead 0x2c043c14b3b966a) (w 0x15a42ae84f70f0e 0x47c59d879c967b 0x208e1678822823f 0x223c59dc4f90ad1))) (q (q (w 0x23f42358816967f 0x2cfa5a0c2cf102f 0x2d0e3b68b3f8556 0xfca5a2c55b0f41) (w 0x29541964b47859e 0x4c00482ca9693 0x1e8422587869697 0xcb25a6c55b0aba)) (q (w 0x2d3e16682cf09fa 0x28525a8c1f90351 0x29542b44a15859e 0x1ac27e8b4f14ab) (w 0x2d4e185833e969f 0x2d5605780d70595 0x2d343fc86871679 0x133a59ec2cf1622)))) (q (q (q (w 0x1e2a5a6c52d12ce 0x2012429cb3d10a6 0x2424483ff01c6 0x2c8c22c8455028a) (w 0x1e5c5a0878b079e 0x51a402c2ab0596 0x153c2c7826d16aa 0xb2c2d0844b1646)) (q (w 0x201406886d0967b 0x20161658b3d0f1e 0x241b685210b21 0x14141a1833f071e) (w 0x15c035878305d6 0x1e4412e86d10f46 0x9b413a85650eae 0xb343cb86f1028e))) (q (q (w 0x1e8c06a87988f47 0x1e7440287870596 0x1e8e3b6811f1686 0x12dc242836f0011) (w 0x51c14e8798967b 0x2cf42584b4184da 0x3cc3968b26967b 0x5240bb8b3c8e5b)) (q (w 0x114c2c9858f0af2 0x2cf65a085a10f2e 0x1e0c1de86930d61 0x12141668acd096a) (w 0x1e0c033879a96ab 0x1ac4409878b1052 0x5ec0be81610da2 0x113c28b800916aa))))))))) (q (q (q (q (q (q (q (q (w 0x9d42c7858d083a 0x2d0459e8147028a 0x1e1c3d1878f0b42 0xb343cb82cf100a) (w 0x2d0c3ce811f0eda 0x27cc31842758596 0x20162b584c08f47 0x2e413980d5028d)) (q (w 0x47e165811f04ea 0x1002139c3bd0969 0x2c9213ac3ff072a 0x1e1c3788499107e) (w 0x113c22a845b0f1e 0x15b241fc2cd083a 0x9743cc4b3d8a06 0x2d5615582c29683))) (q (q (w 0x285208fc0af023d 0x29e41614b5789ea 0x158c331875694f3 0x2d325acc4e90f42) (w 0x26a43c94b4d859e 0xaac5aecb4d16b7 0x1e845978b5916bf 0x1db45a1879d023e)) (q (w 0x2cbe1558598823f 0x27ca5acc4ff0ad9 0xc2c3c54b618556 0x8f44a080f30f06) (w 0x183c30987ff0bce 0x14ac27081ab058e 0x2a7c5b086a70b32 0x1e4c5ac856b0972)))) (q (q (q (w 0x1b445af82ab169a 0x1db45a1879d023e 0x2d8e2318aa496bf 0x15ca593cb270f15) (w 0xaac4074b6589d2 0x2da65b0864e96cf 0x12e454f830b164d 0x13bc27d87930f06)) (q (w 0x1b445af8b6909d2 0x12d208fc76d023e 0x1441ff4b2782fa 0xb3c49a4b5f87fa) (w 0xc4c2014935859a 0x5140078b698232 0x2c229844f16d7 0x2dbe0d888be96db))) (q (q (w 0x28543388b718c0e 0x13fc3c984e9142b 0x215c3874b738eda 0x1e3c49a8ae50f06) (w 0x1a8c337891d0b42 0xf3c5af49358cda 0x13bc49a84d896eb 0x6c42b682cf0a5a)) (q (w 0x24d62778b4c89b3 0x2dd43c384d9162d 0x2d362cf84ce89b3 0x13bc167852d0556) (w 0x47c3b684d908c6 0xe6c29f44d996e6 0x2dde27184df0376 0x100c1c883d5001d))))) (q (q (q (q (w 0x13c1a088810802 0x4642024881808a 0x154c5b18b5e96f3 0x13c5bb840296f7) (w 0x2dfe18b8b7d89c6 0x2df25c0c2f30985 0x13643c9831716f6 0x136608f876d16e6)) (q (w 0x12c25bdc04f0801 0xb9c58e4b7d8302 0x149629281a89707 0xb3c5984b858986) (w 0x2e1e55f83409663 0x25d44dc84df0376 0x2e26281830f0972 0x1ac19687fb1621))) (q (q (w 0xb3c12e86d109f6 0x13a45ae4b8b859a 0x2e243c18b8b0ae6 0x1e8415585630eae) (w 0x2d76598878f0b42 0x2d625c6c1770961 0x1e2c08f876d16ba 0x13b450a44d989b2)) (q (w 0x2d761558934942b 0x136626c87930eda 0x295240dc1b11035 0x1e0c52acb3309ee) (w 0x216042816e9667 0x28725c7c489001d 0x15743ce4b91879e 0x15e420c81469727)))) (q (q (q (w 0x124c26c85a6972b 0x10545c78144972f 0x2c1868b910806 0x2e66598878a971f) (w 0x1e725cdc6870ad1 0x2cca5cec4d9168a 0x4642a78405061a 0x106400585790292)) (q (w 0x118c55141498f3a 0x2cd20a4c2ab0292 0x5542c7441988b2 0x20fc2c741558832) (w 0x51c244826d001e 0x118c20a8155028a 0x2daa20cc00b0f2e 0x163c2c6840f06ee))) (q (q (w 0x2cd241fc00b0f2e 0x46452a8783171e 0x1e5c41f826d0286 0x2e740a484190016) (w 0x13643ce876d172e 0x47c0a48155023e 0x1db426c879d172e 0x5263b68b99173a)) (q (w 0x157c0aac0d30ead 0x20fe26c879d0833 0x1b4252ac30f067d 0x1db4155872d107e) (w 0x1cb626c879d166a 0x20fe20a84830289 0x2c41f840f16d9 0xc4c290800e9547)))))) (q (q (q (q (q (w 0x46413684030b22 0x20fc5ca8145028e 0x2a8e3cb8aa30016 0x105c005883f16bd) (w 0x36459c483f9546 0x2d7a551c55d0f0e 0x2a8c41f4b338a9e 0x5243c7872d0f16)) (q (w 0x47e08f84d90f3a 0x2d120a4c48310ad 0x47e26c879d023e 0x38c0868b470f15) (w 0x105620a886689b3 0x1c3a396c3bf095d 0x2c4441186d102f6 0x3c5a5483f859e))) (q (q (w 0x34c3c348678f2e 0x2aac1f44aa38aba 0x204c3c54aab879e 0x1e5c1678a191556) (w 0x1b442ae878705ce 0x225a551c76d1546 0x214c3874aab88fa 0xf3c09280e301d6)) (q (w 0x17543fc8b110f16 0x1b442b486910d0e 0x1e0c27b82cf01a6 0x214e3b68aa3166a) (w 0x2a8e23e848110cd 0x2cd6242847f10cd 0xb4a429c8531671 0x23243954b3996be)))) (q (q (q (w 0x153c2c5472b81f6 0xdac1b783e91193 0x2d1e2828662968b 0x2c7e224844f163d) (w 0x1e0a5a5c25d0ae1 0x26a43c98a15168e 0x4c42b84b6b84ba 0x2dac3ab8b1b096e)) (q (w 0x23fc3b64b6b963e 0x183c3ff8ac096db 0x12ba5b6c76d16da 0x23025c7c45102ee) (w 0x12e427f84e10356 0x203c2cc87930a56 0xa2c161860f103e 0x2db43878b8f0de2))) (q (q (w 0x1b442d087a10556 0x214c3ce8b6316d6 0x2c7c2564b6b8eda 0x2c7e3b68b6316d6) (w 0x1e725b1c0f31505 0x15225b5c8530ada 0x2dcc5b54b6d8766 0x1c3a5b5c8530f3a)) (q (w 0x118c167847f0e56 0xfdc59a870e8e57 0x14a21fbcaa30f16 0x2e0c3c14b3583f6) (w 0x1e5c25c88f51716 0x1e4c3d084ff0ae6 0x2c6c3ab82ab126a 0x2dac2d0876d163e))))) (q (q (q (q (w 0x2c7258dc8530f3a 0xc44433872f11aa 0x13fc25c8b7f153e 0x1e2c15589350f26) (w 0x2dac2d087a11636 0x1db458f88530f3a 0x106c21e8b1c91ab 0xc4443383d511aa)) (q (w 0x2c6c3c58b7f153e 0x24d43c984ff0972 0x16843d082ab07ee 0x47c3b68b1f16d6) (w 0x2cb21fbc8530f3a 0x23562b087871432 0xca249ac3d516bd 0x24d43c58b110ff6))) (q (q (w 0xb34167806b11aa 0xca61fb83a10eda 0x1c3c0b480870791 0x1fe441f84d91046) (w 0x28ea26cc76d023e 0x1e2c1d084d90c52 0x13661a883f7126a 0x2c8c387c0c10595)) (q (w 0x15c2411c43d07a2 0x2c7241fc4a91682 0x1b4427d84d91046 0x2a7a26cc7830652) (w 0x1e4c47a8b890666 0x1e5c26c850516ba 0xfdc429879d0eda 0x139c3c944d98afa)))) (q (q (q (w 0x224c0e48b570356 0xcac31886290bda 0x1e0c35884fb00d2 0xee41de8393071e) (w 0xb3416784d910ce 0x13661fb83a10eda 0x2d5c0d589750f25 0x18a42f688930392)) (q (w 0xcae034832b0c62 0xe3c3c186b109f6 0xb3c43383b9077a 0x1e0a411c3a1059a) (w 0x20fc36883290a0a 0x10f425487870ada 0x13642a685530836 0x1e741fb8823023e))) (q (q (w 0x1ac2194c76d10a6 0xef41c787830656 0x10fc195c8670772 0x13a41d082cd059e) (w 0xcaa26cc5a10ada 0xcae1d082cd059e 0x1b44358c1850791 0xf543c58b150a0a)) (q (w 0xcac1a885770836 0x15b427484d90962 0x16841fb811f0eda 0x214c3ce83290f42) (w 0x1e2c3958866823f 0x1db408f8aa30722 0x247451d411f87ee 0xca627684cf0cde))))))) (q (q (q (q (q (q (w 0x1e0c50a8af30f25 0x47c1df836b06de 0x214c3ce876d07ee 0x47c598878e823f) (w 0x1fec51d432b8eda 0x1e0c1d787ed09da 0x13662be85a487ef 0x2a7a395c89309a9)) (q (w 0x1e5c25c89751102 0xcac281878b0616 0x1fee1eb88508657 0xc2c54f888109c5) (w 0x20fe25c88238a06 0x1db41958b5d0f25 0xb3c29683288657 0x2cbc3b643298f06))) (q (q (w 0x28ec314881f0ade 0x1e0c1d783290f26 0x47e195811f0f1e 0x47a194c0e30471) (w 0x47e195878309f6 0x2592195c0d10e1d 0xb9c19c470f8212 0x21461c8833a8edb)) (q (w 0x214e086840300e2 0x1e72433c31b07f9 0x1e7208fc11f1686 0xb9c41e48818abe) (w 0x24d6151825491ab 0xffa50ac1ab0391 0x86c1284a1987aa 0x130c5a884be9477)))) (q (q (q (w 0x22043ab4aa38aa6 0x47c440c25704b6 0x42c0388134962b 0x157c0aa87869637) (w 0x15cc3ce41558aba 0xfda58acb1502aa 0xfde568878f08d6 0x1e84338828f0589)) (q (w 0x6ac15183f709aa 0xf3c44a824f0f16 0x47c08582cf0aae 0x20e0418134851f) (w 0x2c345ba80470946 0xfdc58c4b1d8216 0xa3c1f48b1d0f16 0x33416587570de2))) (q (q (w 0x13a406080d101a6 0xa3e3c9811f0ae2 0x29ca1fbc3f7162d 0x94c1518b178a5a) (w 0x118c1ca831b00a6 0x43c3c9840107fe 0x14b45a64b19823e 0x93c20182a308c6)) (q (w 0x2c644cb85571306 0x1e1c1fb878b021e 0x26a42828793051e 0x13a408f872f059e) (w 0x5543ce428f962a 0x21e412a4155851e 0x47c4408154851f 0xcae029832a82ab))))) (q (q (q (q (w 0x2b5a43cc44b07d1 0x20c440c045008e 0x2b5e15189f28107 0x295a58ac0d31659) (w 0x13545ad4a578546 0xb3c47e864b0cda 0x192e0d5811f04b6 0x1e2c1e7832b0801)) (q (w 0x1e84568878f0c96 0x10643ce825b162a 0xb14327432b823e 0xa0c041878b11fa) (w 0x86c37887570596 0x94406682a3042a 0xbc3c7832b04a6 0x10643ce825b15a2))) (q (q (w 0x1e840aa811f059e 0x13f459b4083962a 0x5542b982c58f3a 0xb12165c08309d2) (w 0x47c04182cb04b6 0xbc4375408382aa 0x55408f872f0106 0x26a41fb87928107)) (q (w 0x123a162c0830f0e 0x100c09a8165094e 0x265c1278983008a 0x15c458c8557112a) (w 0xbcc1a4834d1352 0xb143c5810f005e 0x47c04181550e5e 0xb1628285b882ab)))) (q (q (q (w 0x1e1c5c9811f02aa 0xb3c51141558106 0xcae0fb81a88597 0x47c0aa82570f31) (w 0x1b42041c0830f0e 0xcea0aac083169e 0x4c31d43f780e6 0x10663de800f0012)) (q (w 0x192e05f80cf0c75 0x100c1ff83171565 0x1bae01881a88c9f 0x29d23ccc3bb13c9) (w 0x15a24f2c1e3052e 0x4c3324a2389ee 0x29d63708009001e 0x2aaa0bfc0ad02fd))) (q (q (w 0x78a555c43f07aa 0xae415b829b15d6 0x9be13781469567 0x2bae1dc83bf001d) (w 0x154c2a7822d0b21 0x9be1378168845b 0x215258ac10f0805 0xe0418148558892)) (q (w 0x2c6623583f08607 0xbe426a85f7140d 0x64427484ff0e86 0x2c7e2b18724963b) (w 0xa4a596c87d1249 0x2cc63078293903e 0x42c08080cf0319 0x179c5b28a06966f)))))) (q (q (q (q (q (w 0x96415182c70c26 0x25e413c89169683 0x38c4f480ad031a 0x2d044ac8b370d92) (w 0x17dc2684b3784b2 0x55c0514b419282 0x64451f4157814e 0x17b45034a3f831e)) (q (w 0x27825a1c5690d22 0x6e44c849e181da 0x2d3651e81249323 0x2d3e59b84f90e99) (w 0x2d0a5a8c46b0b2d 0x2cde59b874d169e 0x283a5a1c0650255 0x4c0c64b4f8322))) (q (q (w 0x23520c6c009001e 0x68c4ad4b578896 0x2d762a988ca96b7 0x291a5b2c2790b21) (w 0x159c2d34b6b8972 0x203c2968af896e7 0xb1c42f8b0e95f3 0x1ca659b87290556)) (q (w 0xbca2cfc59f09a1 0x12240c64b0f86e6 0x251a0c6c747090e 0x2c743994b3788c6) (w 0x15bc3a14b1d8a0a 0xc625c1c597128e 0x2e2e2708b89872e 0x229258fc729163d)))) (q (q (q (w 0x2d3c3a148a585ea 0x28a62138a289727 0x2e5e39485650e49 0x163a5ccc25b15a1) (w 0x16842b64b9d88a6 0x2e8658f8751173f 0x11ac32d881f1705 0x2a8a5c1cba10e7e)) (q (w 0xb9c1f483430042 0xe841d7841d0e66 0x1ca45c1849d0932 0x1cfc2358b970e6e) (w 0xfe458c4b839742 0x2e0a5cbc0f307f3 0xe4425b4b1d963a 0x2e8615782c29707))) (q (q (w 0x2c743a6c55f0e99 0xfc258ec7290e4a 0x280c1634ba381c6 0x168439f83af174b) (w 0x15b427f8b928e7f 0x2e4e50385e31126 0x1c1c08d818d12c9 0x1ccc5c882c7055e)) (q (w 0x17b430a8b930e7e 0x2c7439d8a070bd2 0x1d44090872904be 0x1624579418d963e) (w 0x1ccc3a182e711aa 0x13a427d84ef0ada 0x1cec58f8751031a 0x17dc5a7418d963a))))) (q (q (q (q (w 0x14143a18733147e 0x6342b984e909fe 0x13fc5078742831b 0x64450385e31126) (w 0x334374419189d2 0x1c940c782210506 0x20fc3a1418f8e52 0x281c27d84ef0e66)) (q (w 0x96c0c785f90bd2 0x63436481910ae6 0x63658e873b0e8e 0x1c940c685650e6d) (w 0x40c3fd418d8e52 0x1c940c6874c831f 0x20c368418d8e52 0x64612c89e88107))) (q (q (w 0x2d122fcc0d30c95 0x13bc4fd464b86da 0x1b460058ade8d93 0xe22339c50b0ce5) (w 0xd241e5438988ee 0xd4424843cb879a 0xe941c443cd891a 0x107c21383468713)) (q (w 0x260447786d4891b 0x1ba60d8823a8923 0x1c1e2bb844710ed 0xfca392c3730b25) (w 0x492394c2f901d2 0xbe42674733902a 0x1cee07981268e6f 0x38239fc0e907e1)))) (q (q (q (w 0x23c2070c00b0006 0xfc41f780e905fa 0xbe41f94743831a 0x1d3606d8a968e8f) (w 0x5bc0b88173028d 0x1d465c184b0828f 0x29e23fdc839128d 0x14c20148158556)) (q (w 0x11c2014839809e 0x44c32748ef8086 0x23c600880050906 0xfda4a5c94b0b39) (w 0x11cc2cb42e985d2 0x26060be816887ef 0x634239847710e1 0xf0c1de800893d3))) (q (q (w 0x281e076812893f7 0x283e24e835f0931 0x2042159c18d0565 0x6340004811831a) (w 0x16d60c685b48003 0x16ca2d7c18d0b5d 0x6342f945b3831a 0x17d60c685f48be7)) (q (w 0x21c22f7c18d0bdd 0x6340e74871831a 0x6360c6895c839f 0x19424aec2af1509) (w 0x14045b546098c12 0x28fe12d89928ca3 0x257615789db12b9 0x1522542c3af1295)))))))) (q (q (q (q (q (q (q (w 0x11ac2ce4a97875e 0x24007867695bf 0xd1a58ec7d30026 0x4541ff4b1f8b6a) (w 0xdc43924b4587ae 0x1c962a8858a86e3 0x25925a7c2571391 0xc6c2014b6b821e)) (q (w 0x3b43994b838c9e 0x11a423286369727 0x8e442f87ea974f 0xb6c58f485f8552) (w 0x2eae2f386a09753 0x13bc0d88599038a 0x6ac3344bad8a5a 0x143c28a858c8cd3))) (q (q (w 0x2ec60d584e6975f 0x144452486691281 0x14c26f4bb38a26 0x144c2888bb589c2) (w 0x2ee64c184e6976f 0x7225bcc31716f1 0x6c411b4bbb8bfe 0x1ebc28284c0977b)) (q (w 0x143c0e289410336 0x15743de4bbf8a26 0x2dd41e788669783 0x29ee53d84d690cf) (w 0x15d228dc51b10e1 0x17dc5df45758a0a 0x17de29684ef09ae 0x93a5e1c1c10499)))) (q (q (q (w 0x2f0a57dc24d15f6 0xc9a5e1c191042a 0xf3c2ac4bc585f2 0x2f1e10a85130a2a) (w 0x162a5e4c55d0fc5 0x12fa5e5c50f0a2a 0x75c375c4c10dd6 0x51a5e6c5130a1e)) (q (w 0x2f3e0058051009a 0x2c027804b028d 0x51e027899a8097 0x2a924cdc55b0fcd) (w 0x2bc1694bd188d6 0x157c3b340af805e 0x13840d5823697a7 0x2f5e1e7887897ab))) (q (q (w 0x2f6622583cf1645 0x94a5edc89507fd 0xa042fa4bdd8236 0x21341604bdf84f6) (w 0x9fc1448870909b 0x2f8e12d857097c3 0x1fd22ecc5d90bdd 0x207c4074be581da)) (q (w 0x1c7c5ee877c97cf 0x2f7615182af0556 0x26d25f4c06b0395 0x143c28a8279050a) (w 0x204640881c4936b 0xc6a5bdc05316f5 0x143c2604beb80a6 0x2edc0df4bed8a26))))) (q (q (q (q (w 0x144c0ee851109c2 0x2fbe2b18766976f 0xb1c30985e7177d 0x3cc46c8b50977f) (w 0x9745e648d988d6 0xebc3fd4b518ae6 0x2efa5f8c46b0ff7 0x2bb43ed81b109de)) (q (w 0x144c28885a10fa6 0x15b41558b510dc2 0x1df412c8bcc8a23 0x1cda288c5730a22) (w 0x13344764b519126 0xaac46c846b0b76 0x2eb43ed45bb81e6 0x9643be8bb70556))) (q (q (w 0x2fbc5f6819b0ae6 0x2622288c5110fce 0x2f6a46cc1b101e6 0x14c4cb498997d6) (w 0x2eb65ed83ff0806 0x125e1d7846b092d 0x11825dbc8690e6d 0x2f3a5dfc3e9019a)) (q (w 0x155c18d89830576 0x1c7c08483ff0806 0x7840ee846308e2 0x20da15dc35706a6) (w 0x2f3623583578a5a 0x2e925e7c5050a21 0x2e962f485ed0c2a 0x14b4198862b152d)))) (q (q (q (w 0x13fc26287db05b2 0x1ac5d281cb0336 0x144427485130a1e 0x144e5e787af075e) (w 0x2a5c34082bb11f1 0x1f6c5f8852d0f92 0x1ebc1d7851109d2 0x13fc28986e1179e)) (q (w 0x216c4a342bb8a22 0x1d9c3f382850592 0xaac3be8bc315a2 0x7742968a730546) (w 0x13fc3ed82bb0fa6 0x38c4b145138a22 0x1df455782a304a6 0xbe42fb81ab0362))) (q (q (w 0x1f6c28287af00d6 0x7022fbc51109fe 0x1f245578bdd1072 0x13fc3ed81dd0bee) (w 0x17de28984630a22 0x216242dca710591 0xaac398c0f30e62 0x1454229858a92c7)) (q (w 0x236c4a34ba58a1e 0x28ec30648db85f2 0xde435f8ae10382 0x41c41689a700ae) (w 0x236c23c871f02f6 0x77417c82b30efa 0x7763ed87970a12 0x2c52159c2ab155d)))))) (q (q (q (q (q (w 0xacc3be810f1312 0x14141a9851308c6 0x1b8428884ff0fb6 0x7743e443538bee) (w 0x1b8456887e706a6 0x13fc15d87d30bee 0x77628885050f5e 0x1ffc5de84ff0fb5)) (q (w 0xaee4da82c10c1e 0x241a1a9c2ab154d 0x24e454b4509915a 0xd4c3be4513920e) (w 0x1f4c5d282a104b2 0x1ebc296806b0a26 0x107427f85050fb6 0x14540eb8baf0b16))) (q (q (w 0x15ac274850f03c2 0x75e370851103ba 0x25020f0c4ff0a21 0x17de0d8880f1756) (w 0x1864501460d8556 0x1afe1d782c9155e 0x2fba456c9db101d 0x1ebc306877d04b2)) (q (w 0x1f6c28886e10a0a 0x7740eb87e703c2 0x786026831a83af 0x1df43b382ab0575) (w 0x15ac0eb825b04ba 0x6a20ebc51103ba 0x14dc2cb41dd805a 0x188c17042bb88de)))) (q (q (q (w 0x75c5e445118b6a 0x183615285988a6f 0x9321c0c38107dd 0x112c5e049898356) (w 0x1f8c28785150b22 0x1f4c164827903ae 0x13e42b486910c32 0x1f8c4cd81d70fc6)) (q (w 0x1941db450f83ae 0x4ac02f85b2876f 0x1f4e03583308a2b 0x2f2a4cdc3c5095d) (w 0x124c24c841d0b4e 0x28ee3f381d7136b 0x1f6c46a8bb30f5d 0x152424f852d083a))) (q (q (w 0x211448e86910bda 0x15a4346867d0d1e 0x75c3f184f90dc2 0x11640a787008dc3) (w 0x19cc46a81ed03d6 0xebc1d684950f5e 0x1a442eb87970dc2 0x1f2423784670fce)) (q (w 0x1a3c4228a3b08d6 0x75c3f184f90ad2 0x53e28785370f7a 0x15a434788451369) (w 0x1f9c0eb87e309f2 0xebc51a87ae83db 0x1f244eb854b0fb6 0x1ef40f6846308d6))))) (q (q (q (q (w 0x1a3433e814f0a6e 0x1f8c27c850f0ad2 0x75c3f1855b03ae 0x3a407885b4829f) (w 0x75c2af87e283db 0x17be29a85ee8baf 0x1272370c2f507dd 0xa942f9479793fe)) (q (w 0x224c5cd47af855a 0x41c12b87f08fb7 0x6ac26b47e7829e 0x1f8a51dc253136b) (w 0x1a1a553c1d709f2 0xa8c3f34b9b94de 0x1c7c5cd877d14ee 0x15a4348861911be))) (q (q (w 0x143c23581d70fc6 0x2e9640f89468fcf 0x2f4a5d5c5690d0e 0x1f9e0eb87e30fce) (w 0x12325d7c88f0ad1 0x32c380448d874e 0x53c5e387bd12da 0xaac44747018a1e)) (q (w 0x1f24380877d111f 0x1d9c34788450fce 0x175c0eb87e30ad2 0x14dc4b287bc83af) (w 0x75c23187e70f92 0x143c238871e8a6f 0x1f2429b810903ae 0x53e553814f0fce)))) (q (q (q (w 0x15220ebca5d0389 0xfca1c5c38b0706 0x143e0f685b505fe 0x72a181c30307dd) (w 0xfc0e3453780ca 0x175e0de84e2807f 0x1c060ce82810441 0x1bfa38fc5350b39)) (q (w 0x1b9a3b3c7d108a6 0xe401f477d82f6 0xec01a81c68073 0xcaa01cc03907e6) (w 0xee26280298052 0xfe0cb81950499 0x71e0ce828d0441 0x176a126c1b109ad))) (q (q (w 0x42c31e428d8c42 0x188607b82388657 0x78a3dec5230351 0x53c34a41e3829e) (w 0x1a160a786848d2b 0x23d214bc14f052d 0x53c40c47c9829e 0xa6e0a7829a8fc7)) (q (w 0x3a004c14f0011 0x53c009400f829e 0x1f9e0a78ac68027 0x2aca40cc14f14bd) (w 0x53c41148f5829e 0x20fe0a7883e9047 0x27924b6c14f15d5 0x53c4fd49e5829e))))))) (q (q (q (q (q (q (w 0x27ee0f38a10829f 0x194a508c0090cfd 0x152252ec0090026 0x4c31e4a5f8a5a) (w 0xee44b68009154f 0x3c32c4ab3877e 0x2842563c0090026 0x1512508c013001e)) (q (w 0xd942a14aeb8cfa 0xdbe1b7858a9767 0x414047826f02dd 0x240078aa69783) (w 0x9ec14085f2954f 0x3f417d83f29787 0x22343be86fa978f 0xcc64c283308efb))) (q (q (w 0x223615c82b703c5 0x19924c2c29b0b1d 0x2f2636280c301aa 0x2972195c32b0f01) (w 0x14c42a44a5d801e 0x2f3e056867e9797 0x2ea25e9c29b1255 0x45c33b4ba985ba)) (q (w 0x12145084bdd8222 0x16c40f14bed88fe 0xa8c51d45b1911a 0x2fbe29a85449477) (w 0xc9a4c7c98f07dd 0x4443cf435f86be 0x2e2c2714bf3822e 0x2fd64c584e09717)))) (q (q (q (w 0x18f249cc9390a91 0x2fde08581011732 0x2b4001810b01bd 0x2264352894697f3) (w 0x2e762d08b9c97f7 0x1e7a5fec52d0b3d 0x5ba5ffc0ff020a 0x1b4a104c209040e)) (q (w 0x2c42600c3bd0786 0x50410647fd8ffa 0x10ac43b87028283 0xbdc583420d883a) (w 0x148c0f142f78712 0x2c4607f865290ef 0x1302601c3730a51 0x1a0a602c4c3161e))) (q (q (w 0x14ac2704c078c32 0x1f3c21584969813 0xbc58744978dfa 0x146a587c4c30982) (w 0x301c163451b8a32 0x30362b0876a9817 0x303e3b187590e6d 0x4a2608cb970ea9)) (q (w 0x174c4064aa19542 0x181607982390c0a 0xcba609c2f30f91 0x114c5c64c158c5a) (w 0x305e05f879e971b 0x306621f844f1421 0xc7244fc89f09c1 0xc7619f8343071e))))) (q (q (q (q (w 0x2c4260dc1ed068d 0x259c2684b11820a 0x307e4c182d2983b 0x308608881170c79) (w 0x2c1e17c8b05160d 0x952611c3b5093d 0x4041284c258572 0x1cde2968736984f)) (q (w 0x1522236c46d1725 0x16cc3d74b93876a 0x30ae1578ae29853 0x30b61da89391249) (w 0x30be3bc8b990f9d 0x170e07882ff0b85 0x16f2618c0ed0249 0x16f629d839b073a))) (q (q (w 0x83c10888c712e9 0x26f2619c53f0416 0x14143b849bd80d2 0x1d8c5f88760986b) (w 0x30ce2de8c32986f 0x12fa5c4cb89153d 0x4e4291895b1496 0xe741cd88650b62)) (q (w 0x41c25c84ff0a76 0xc64105897490cb 0x262a432c8650a7e 0x6f457b82530572) (w 0x2a5a432c10710ca 0x1fbc5a1495b8cfa 0x25841f84c39924a 0xbd40d589749877)))) (q (q (q (w 0x1d1e4b08746987b 0x78a4b0c2cd1751 0x7d40d449ab9356 0x231e10888c683eb) (w 0x1c0a61fc1bd0f3d 0x1ef42614c418856 0x69c26147bd897e 0x13c2714c4385d6)) (q (w 0x8161028990988b 0x20aa623cbf509c5 0x20ae0b7816708fe 0x26ae12a81b91355) (w 0x202c0f188c709c5 0x18e2405c2190482 0x231e0098009001e 0x238a49fc93f0441))) (q (q (w 0x22344d548e385ca 0x31262b287689357 0x2bf60e2888d15f9 0x7be37581ef0981) (w 0x312e2bb84470b21 0x1b72626c2f91035 0x1a9c5714c4f985e 0x145c4544b7196e2)) (q (w 0x223434248a98b26 0x22342aa880a8d0b 0x6e44f2480b8d0a 0x202c4d582550b0a) (w 0x96c08381349017 0x21de2bc88769357 0x2796290845b0b15 0x1b72628c6330f5d)))))) (q (q (q (q (q (w 0x314e295852d15fe 0x18641638a391851 0x16461d4c298baa 0x30cc57f4c3b81e2) (w 0x1e5e2fa879698ab 0x1de262bc3610ce5 0x3166295852d15fe 0x126424e81ed0919)) (q (w 0x173c42281251472 0x1d6a246c6130c2e 0x4a262dc5651656 0xaac4ca412980b2) (w 0x19c426749958eaa 0x13bc07483ed1852 0x5d40f2880a98bb 0x107421586ed039e))) (q (q (w 0x1d843b287270afa 0x15bc41b480b84f2 0x11ac1f585031016 0x1d0a405c5a10ec2) (w 0x294c33c805f0ff2 0x73c0f581e70a8a 0x10ac213841f0e87 0x1d643b1883709de)) (q (w 0xa8c15282ad1016 0x1ab407182c70592 0x30ec399848d0e16 0x15f460889e11872) (w 0x1d8423587570eca 0x5e462a480b8b42 0x2cb438580e30d5a 0x22cc15584dd07f2)))) (q (q (q (w 0x11ac1f58993147e 0x265251fc6cd0ec2 0x1ab403b81791356 0x2ae4277870b185a) (w 0x1b3451f87590ec6 0x1d84235875b1016 0x202e2b28c5b0b42 0x2e224cac06b14d9)) (q (w 0x17f43804a3f8006 0x163c43b85928bfb 0x9ac1504297852e 0x21de1d7899484d7) (w 0x1522608c5170a95 0x6e46124c5798ae 0x317e17987bc98b7 0x317a630c06b10b5))) (q (q (w 0x2edc3ec4c63800a 0x31825dbc50d140a 0x16542a44c658506 0x290c34d8a0498cf) (w 0xe2429989988d37 0x28544ba4389874a 0xfbc2a482f50646 0x1a8c2f688d70cfa)) (q (w 0x13ec1fb86a70d42 0x2ca443286ec8647 0x5e442287551166 0x1ab438586810556) (w 0x30b455c8a97150a 0x26543668aff0a56 0x11ac393831f07d6 0x13ec2498c37075e))))) (q (q (q (q (w 0x237c4238aee90cb 0x1e5648f8794908f 0x2d6248fc453052d 0x21943b08a158b42) (w 0x113c5f64aef8aca 0x5ec2d084b7096a 0xcb43178c0e97db 0x1d1c07880e91752)) (q (w 0x13ec3ab876500d6 0x18be18f874b0ec6 0xe8412688690a91 0x21a65cc8bed0eaa) (w 0x1c2c434862f0d99 0x1d2c46d847908e6 0x1d8457787590ec6 0x159427d838910ca))) (q (q (w 0xdf2317c80b063e 0xb9422d83c100fe 0x18bc624480b8a42 0x21a642482c890cb) (w 0x11ac40b868b14e5 0x205e42682208d17 0xf6a426c2eb1141 0x152a05dc0bb082e)) (q (w 0x2ec13b44178cfa 0x2c4213bc21910fe 0x13e450248a1820e 0x266e0c2899a95df) (w 0x502588c4eb13ad 0x13ec4de41418016 0xb3616682de937b 0x146a16fc00b1781)))) (q (q (q (w 0x1544486451b8a16 0xbde1d282f6921b 0xb7a1c0c3830701 0x13b435f42df86a2) (w 0x1afe12c89a88707 0x2cf25d4c06b14a5 0x9744c94bc18b42 0x1cee035873a97db)) (q (w 0x93a607c4ff0cc5 0x68c06f888d015a 0x85412c892b12f2 0x245c07189c8986f) (w 0x312661b82790536 0x196a47dc8fb0b95 0x1cae215849f0e56 0x15e443f80b3069d))) (q (q (w 0x65451b81e312f2 0x262c29f8af712ea 0x12e457f8b5b138e 0x28de12c821509fe) (w 0x15cc56885030f51 0x28de3178259146e 0x68c4468b170e35 0x654151829b1256)) (q (w 0x38c4e4825112b2 0x85412c846d0e66 0x196c5944af788d6 0xb1436e4b17974a) (w 0x25ac0ab4c698f56 0x6440378089111a 0x202c6258bc914ea 0x145c1d0829d0532)))))))))) (q (q (q (q (q (w 0x2ca42a285490d8a 0x30b432d86790d52 0x1b2c2778c53174a 0x22612c846b0daa) (w 0xb140658b170de9 0x11ac57b8c690112 0x2f7444689588113 0x1d0412c80d50532)) (q (w 0x4843a087191892 0x12f42c9415784b2 0x25ae14e84531256 0x1ea457bc259130d) (w 0x96451b808915a2 0x30e442140898c5e 0x20dc21586ef18aa 0x1c340718aff0a56))) (q (q (w 0x1b3c235846d0e66 0xfac5e08bed0eee 0xab43a1446d8ee2 0xb24213841f054a) (w 0x14b4246883714e6 0x30ec2be814b09de 0x87c3bd846b023e 0x10ac62c8836883f)) (q (w 0x1de420f84278dde 0x198a20fc46b08da 0x107e20f86cf186a 0x2caa236c51715d5) (w 0x107c3bb87438b42 0xaac302441f8ee2 0x1a2a421c41f0c0b 0x2f045f686db0972)))) (q (q (q (w 0x167a345c2ab0a06 0x28de29684ef08d6 0x97407180950d75 0x1c6c23583f9165a) (w 0x25615587cf0dba 0x6c43318a370db5 0x2cac2d084dd012a 0x107c155868b0a0a)) (q (w 0x25631780891086 0x2244218b4b0da9 0x3152345c0950c5e 0x5e41fc80e307d6) (w 0x11ac1558b2d0d66 0x137438985a10f52 0x1eac0d88a3695d7 0x1a2c2d087a915d6))) (q (q (w 0xaac42180950daa 0x2263178089083e 0x25614d89311119 0x1ddc20fc46b10ed) (w 0x1a2c20f81568d17 0x233a0abc9e107ba 0x1a2e0ab85a109fe 0x1c6c61b827918c1)) (q (w 0x24a2421c1210e8a 0xcb40d586310bda 0x3a4078896104a2 0x236c3a3847301c6) (w 0xbdc5db884305f2 0x233c274868b12d6 0x1ac1ee8259042a 0x55e0ab85a113c2))))) (q (q (w 0x130433e88f309c1 0x246c0cd85d10356 0x13fc25c8ba90256 0x18a2345c4fb00d6) (w 0x3c44b0832d16a2 0x1d1c296847301d2 0x1a2c3bc82f911b6 0x55c3bd84fb05ee)) (w 0x200c39d415780d6 0x55c39dc2ab01e6 0x1b8637084de82af 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,117110136160284),(13,1121523314164293729),(15,515044718053547161499015979150),(18,1044949476249747589),(19,8154397717272777048200),(20,12080947341),(28,12618906069087478382599),(29,1062973770028187789),(31,104465954168995),(37,549711270910478348705445650567),(62,5030552625516973389041000359534712),(65,548888),(66,8191210140627843072015),(68,1139547600761561160),(74,626455392875515095016453456031),(87,896324638614970502),(92,100067639189659),(93,117661972979867),(112,116560313417863),(143,1491011),(148,153933305790471),(159,138552693194805),(160,68010157747890537482051728),(163,828754151395762311),(164,1013428127148531847),(167,1013429776952729733),(168,102265387204763),(170,8120770627),(171,76473745384373369671589913),(173,1040449724912951443),(191,999887088877985934),(198,14647012062339038109700),(199,1040449724912705683),(200,1121500773102297223),(208,1315079681447600132),(212,98967590576260),(218,10847144912193109417990),(223,100067236438150),(224,126455515504774),(227,169328347815965),(231,307041168527758110209454997532),(235,89467521238487166968725540),(238,12081004709),(240,1035941177416278159),(241,102266259734690),(246,15089828501747556081668),(247,1062977070576337073),(250,103915929772164),(258,1044962119425335471),(260,8191142590481790394518),(262,5192923331761720157141988404863061),(270,837769598330101906),(278,9335115471769533186229),(281,31435650401713007324504072),(282,34088551759894),(292,23690199102),(293,3375166),(294,13208364209916567142455),(308,1878035133500973082),(309,860291444757594268),(311,4503234731599910820776388678795406),(313,9445746397715132317841),(314,118211594543254),(315,619038331847659695132846284983),(326,2662693),(327,1441252498019238038),(328,67102393472023290447011975),(329,27716673567),(331,9445872497402972487837),(332,828762948898234525),(333,1139514621721690274),(335,6510215199),(345,843831),(349,210013633912911),(354,136902688039065),(357,196819561537603),(358,32039854985043498058162180),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(367,67103020661321796974485639),(368,1459212463857246212),(369,1139534965237235890),(372,7859249834636969386117),(377,954875284611965060),(379,468422195304538120),(384,12027664488512367419431),(385,846849518089057877544653094918),(396,963883583378350214),(397,1035941177416278150),(398,70126184003803232857030790),(401,75264155162220362103185481),(404,170434436251703),(405,76167972019532010070442038),(408,812143072746222826373022908424),(419,15053020595190753755202),(421,923326993851793540),(423,932334193106534532),(425,57181517307912),(426,986377388634980484),(427,56631359160412),(428,119860593524899),(431,99135754550044025355288644),(439,9445872513898734297293),(440,1153060606586691772),(444,463918595274055688),(448,188022327484495),(449,56631358988348),(450,13209454081026391023695),(452,57180443762761),(453,202317119610959),(454,33249297426092078395867158),(475,831924723608170158330560585737),(483,999917328870596761),(485,123159329702032),(486,123160269340830),(493,981902380739747986),(507,210014103625815),(508,53332152868886),(518,138555311235258),(520,138550679355445),(522,1153045214363123867),(523,233653469511760),(524,981901280825409620),(527,53332153016345),(531,75262347588468370894921782),(532,1585335794821406800),(566,233662126604392),(581,116558434115608),(582,794789545334525660657453907993),(584,109961364504585),(587,871579309156379517351210164297),(620,17248813181),(622,5838921759),(644,436899746288967688),(647,1012738319093439244299231444996),(648,25390246427791075900964868),(649,495453140125712457),(650,14943123743885962133510),(653,37782953658532082238308398),(655,1639378441399271468),(658,1067465823709601924),(660,138554371571884),(667,1333122666722435089),(670,16040902862),(671,16040706222),(695,136904700715105),(698,140754200109240),(701,138555311210682),(719,4058752127208505458726),(725,116560447381558),(726,14352044320389790793794),(727,1787965337157812228),(728,4503148070659668846165739286274198),(729,1823994134176776196),(730,1842008532686258180),(731,136904768413877),(732,136904768413849),(733,463924093772029977),(734,72241841050081336164081814),(735,117661971955765),(736,176478864867408),(737,56630687506439),(738,3318029),(739,3481873),(740,3547409),(743,3449113),(745,3514649),(746,3547417),(747,8560329705973257527431),(748,1319612968828518444),(750,3350821),(754,2531625),(755,3449129),(756,3481897),(758,3547433),(759,1783486482448072748),(760,14499618272979467206722),(761,1819512527466643500),(762,1842030525603495980),(763,463910897954775065),(764,99516071067732),(766,29058572333),(767,2548009),(768,3137847),(770,5838921753),(771,3547447),(772,12876304794493026664514),(773,193520556793885),(774,25636487227),(780,3547457),(781,3252549),(783,3252551),(784,1396163717401862163),(786,3318087),(787,3318109),(789,3023177),(790,3481929),(791,1139547607002701909),(793,14942340130748496445506),(794,80273342496875),(795,14610298737421724516418),(796,900800198816596040),(797,954843394345042004),(798,1134987379439861884),(799,963850593599782998),(801,100067437764742),(802,3416405),(803,12950091770787864870978),(804,1044959372659425413),(805,1153060607123661005),(806,1126024165952250003),(807,8523395679379461947524),(808,130857387614409),(809,819735405523927094),(811,53332488618044),(812,1035908187637710950),(817,136904768397465),(818,684627416702812184),(820,1071983720074371111),(821,3449191),(822,3481959),(825,37480722203628425615786028),(827,1008886589873487968),(830,3481969),(831,810728206269186100),(834,69822255308817260636004502),(836,3449209),(837,136904700403737),(841,59378527404049),(842,4422080338314117699579800034803847),(843,3121473),(844,391843407708020765),(845,7181500510),(846,138548934582325),(856,68009789020199388517245081),(863,136904701305013),(868,24025817143),(872,1035946125218201747),(873,1117012568181407864),(880,103371939272192002494283863),(884,170431214968854),(885,1062977070576337068),(889,9150409303414520447096),(896,20669964333),(899,1153060607526084765),(903,999917329071726745),(904,711649014467035166),(911,210013029646383),(914,1153060608667254963),(916,12618036865012607426579),(917,257522661590265374133409071133),(918,8302034753246612496544),(920,423386197889835033),(921,51682885181462),(923,1612345848116207689),(925,47833655205913),(927,1540282755445891091),(929,139104932864201),(933,8486403092793753395252),(934,959376134184910982),(936,1153045214430617760),(940,126455917699124),(947,1139532208941039644),(950,1044952225498603718),(951,98966516506685),(958,725163659088871452),(962,6752319063033396625460),(964,14094443002827449352254),(966,2621629),(968,846777897163571333),(970,10957834407475933642760),(971,7139670653093636008748580189093932),(972,71939277553794800009076881),(973,414377899525873672),(975,1116972980930379896),(977,2695230),(983,222108462866476),(990,9335097460668551823492),(996,1135034664614461636),(1001,12101532530700077006873),(1005,24093073512),(1009,68009604521225754697244822),(1011,557137400726875964603970633879),(1013,175925887426591),(1014,1540287703718486089),(1015,2892057),(1016,855785096552554646),(1017,423386197419876374),(1018,3468379737509561810952),(1019,6715317457704702353462),(1020,3383639),(1021,56631359160393),(1022,31435871731111196889497625),(1023,3383607),(1024,170975736021000),(1026,9482747979951464980644),(1027,436899746758975519),(1028,3416445),(1029,1139523419156750481),(1030,153937466810393),(1031,25636429886),(1032,49183586036982534820951424218995769348),(1033,47833453879321),(1034,4026982422),(1035,34088887427108),(1036,65894390187793823386845316),(1037,463924093772152887),(1038,1396163717401862175),(1039,3383679),(1040,7822108621017824526366),(1041,9187519004480523280566),(1042,51682885484566),(1043,62870636590031125970272392),(1044,1013428127551529110),(1045,4564012633351515192303627992744078),(1046,8301863582922177691784),(1047,3468402264857574424644),(1048,2629929),(1049,116560313163828),(1050,436900847076171798),(1051,60479649857628),(1052,122060220457095),(1053,1657391190708641872),(1054,120960709206212),(1055,1121523315238314166),(1056,1049422284114690072),(1058,3514721),(1059,53332153073695),(1060,176478126587984),(1061,210563859578984),(1062,127558517072005),(1063,1724931989905834064),(1064,8228180212511533465736),(1065,64987400661665223802036359),(1066,1013427028241260745),(1067,999917328266420359),(1068,25636356151),(1069,4026736648),(1070,9334908288592877338778),(1071,32989040074774),(1072,153936527040517),(1073,84118277095452),(1074,1139509669825011797),(1075,8486502191235465855176),(1076,53332622835772),(1077,2547774),(1078,1134991227059077172),(1079,226505905651792),(1080,262470492037476332793191841836),(1081,176473294159880),(1082,7933005284632488460420),(1083,53332622778393),(1084,1139534415078768836),(1085,180871340670984),(1086,2891838),(1087,1126024165750956215),(1088,7932928714642126086279),(1089,3416373),(1090,968389382095757447),(1091,436900845800964104),(1092,3137598),(1093,118210789007510),(1094,860288145685758111),(1095,3088439),(1096,1013428126947205270),(1097,3383655),(1098,950360688727212182),(1099,9335052421375286984858),(1100,3514711),(1101,1860047126223708230),(1102,21542789182),(1103,111229735734251855182397544),(1104,716156463525953590),(1105,32987026735112),(1106,188029844250711),(1107,21475860509),(1108,77380587498732843711660126),(1109,210013231177783),(1110,6912720956),(1111,138555311251631),(1112,123159530176565),(1113,1121498015665127448),(1114,53332622934076),(1115,138548666081304),(1116,9187433413538822406168),(1117,9482765988852080984242),(1118,120960574963917),(1119,20804198438),(1120,4026982438),(1121,162738794725414),(1122,30240126844957),(1123,981897982156275784),(1124,1153060608667254995),(1125,1044959372659728548),(1126,3375164),(1128,21475270685),(1129,127558517104804),(1130,120960709206217),(1131,3449175),(1132,463918595274367001),(1133,56631157776457),(1134,1139531116677685405),(1135,2621471),(1136,227055460081734),(1137,1139538264241840329),(1138,3449161),(1139,31435650401713008532815880),(1140,31435650401713008532832264),(1141,8560307186876347433160),(1142,51681207705638),(1143,122060220211335),(1144,1040455223410417811),(1146,626473225859556014000868442271),(1147,202866874957832),(1148,235851754487888),(1149,154485075001366),(1150,188022998622278),(1151,2621495),(1152,193520556802135),(1153,138552693424152),(1154,8301994213702737592477),(1155,193520556802121),(1156,1139538264241840292),(1157,18791718937),(1158,14094442976987919335518),(1159,116560313163860),(1160,1121498017745518616),(1161,162738928943140),(1162,3210048754887929675798),(1163,4026736662),(1164,9187334333253817720985),(1165,4899258393),(1166,3514697),(1167,9445872500151751557277),(1168,29058342920),(1169,238054401056776),(1170,193520556818449),(1171,153933305790481),(1172,1333122669205569561),(1173,846777897297813668),(1174,1477234008990990344),(1175,1477234008990990361),(1177,436899746289336328),(1178,824256599484973119),(1179,12101532526851584983065),(1180,194071185129552),(1181,486445940870971472),(1182,75566055071195379098968221),(1183,154485410668580),(1184,162732620169241),(1185,900810645385060486),(1186,27716411430),(1187,25636429918),(1188,53331213467673),(1189,495453139924287550),(1190,188029843808343),(1191,109960827248721),(1192,1121499673590669476),(1193,3440702),(1194,60480119619664),(1195,436899746758729736),(1196,1121500773102297238),(1197,1914090321752105033),(1198,6510051359),(1199,138550545711189),(1200,262470492295739760873408970758),(1201,51682885427225),(1202,122060220833942),(1203,24092983358),(1204,163279154626568),(1206,1013429776953188487),(1207,153935319080967),(1208,12819210398),(1209,2629913),(1210,136904701427878),(1211,1013428127752904902),(1212,1121499673590669445),(1213,123709756727494),(1214,3375135),(1215,118210789040275),(1216,68010268423848631332905102),(1217,896317493198864519),(1218,77380587633858429484122274),(1219,16711753912),(1220,855785096552529959),(1221,16040648878),(1222,495455339618820166),(1223,31435539689719520391888904),(1224,1071984270166646959),(1225,136904701452472),(1226,436900846270750745),(1227,69521019982603230599364742),(1228,226506778148944),(1229,8302034753246343667857),(1230,37389060829265809130654960225495433358),(1231,9445746393866908729503),(1232,9445746396066401747101),(1233,1040455769877504071),(1234,1135024764445753439),(1235,828750302635278469),(1236,16711999672),(1237,9187302795410767290504),(1238,130857454854342),(1239,126457259958377),(1240,138552693194873),(1241,16913170553),(1242,13208620918393929523270),(1243,126458065182804),(1244,1044962122310688903),(1245,7010483411371250794591),(1246,180324806459409),(1247,12101532530700077006865),(1248,8523224525002509566087),(1249,67102393539577835217404049),(1250,9150553421901131186296),(1251,1076461478293684399),(1252,828762948898250902),(1253,176478999003198),(1254,56631157571644),(1255,463910898491334664),(1256,8560329696077853819015),(1257,56631157555231),(1258,56630687793183),(1259,202317388120167),(1260,77681785949476976015360136),(1261,25703202876),(1262,828762948696850495),(1263,67102172214685994126139542),(1264,5838725145),(1265,16040468645),(1266,1153060609606656157),(1267,116558702772359),(1268,262472003526792244406432153644),(1269,9445872513899606802629),(1270,1135007172124975158),(1271,1135033560404377661),(1272,1135017067729715261),(1273,3547198),(1274,712735),(1275,9297978755151536250903),(1276,9445872506202152796324),(1277,6004321182859828969610689527521286),(1278,210013231210558),(1279,15053020599039849799746),(1280,138003139313814),(1281,1945612220138913855),(1282,24696938600),(1283,1261055726500126728),(1284,3023129),(1285,53332421550142),(1286,1396149973036507155),(1287,193520556818509),(1288,981897982156111924),(1289,1153060607593251003),(1290,139104932913377),(1291,1720435537305067551),(1292,122060489285782),(1293,7674777890300112208007),(1294,1139527817807634633),(1295,9150589481488032718968),(1296,3547167),(1297,25233924169),(1298,3547196),(1299,8121024572),(1300,193520556744781),(1301,202317321011280),(1302,153936527040534),(1303,1396149973036556313),(1304,21542715454),(1305,968387732626989206),(1306,1040453574143418569),(1308,18790686725),(1309,7261558255355645797758816974585919),(1310,18858582120),(1311,591805464999363113124680351877),(1312,980480551227314684194674253890),(1313,25636462686),(1314,25636356155),(1315,8781695141208057897161),(1316,12101532530700077023257),(1317,108312969494662),(1318,18791079961),(1319,1040449725718405270),(1320,154488363319304),(1321,57177020768264),(1322,8560329692229227577479),(1323,8523220018652223955007),(1324,7932955736241568268447),(1325,210013231112254),(1326,981897982156128310),(1327,202317119676496),(1328,76471568700152851159310493),(1329,194065480204296),(1330,3579091739243838619656),(1331,981902380337037398),(1332,57178765705224),(1333,968389382095954055),(1334,436900846270357512),(1335,27716730935),(1336,21542150152),(1337,7382745150),(1338,981897982155882520),(1339,770110),(1340,34088887443478),(1341,886432171444096440866301599782),(1342,140754199961781),(1343,1121496924676399141),(1344,12101951378659562012680),(1345,20804198422),(1346,4058752123909970665534),(1347,2941239),(1348,14942340134597927993410),(1349,14610298741271156064322),(1350,27716862014),(1351,468395253645361160),(1352,154487894032464),(1353,70126220933327874010955926),(1354,1040449725516660871),(1355,1657385142991986761),(1356,1661881595122647120),(1357,1010270297291035985159475904578),(1358,8560257638483815964807),(1359,8560329705973257519238),(1360,34086538362888),(1361,1044951125181497476),(1362,770103),(1363,1135026966690889852),(1364,6980165687),(1365,1139534415481462938),(1366,30239120154646),(1367,843838),(1368,1616826354777767958),(1369,9298172442926567202940),(1370,138555177042104),(1371,7382745119),(1372,7382769695),(1373,1445715960505622566),(1374,7895918079571503816727),(1375,16040730798),(1376,170427993546777),(1377,122060220809287),(1378,9150566960191495512184),(1379,1035947774888738918),(1380,138555311210687),(1381,3088737),(1382,9445746389468392456351),(1383,59380608065630),(1384,139104932864184),(1385,1013428127752511641),(1386,207264452165712),(1387,3547327),(1388,63778253305456582278062212),(1389,1035950523265114246),(1390,69521167673658758919274630),(1391,1720435537305329726),(1392,828749752879423623),(1393,210013633888318),(1394,210013633912863),(1395,495453140125712464),(1396,995348850271772694),(1398,9187550532977523703905),(1399,24697053291),(1400,9187302805307445731481),(1401,136905037242564),(1402,118211795796118),(1403,136902688039093),(1404,57181517365286),(1405,8486358059002946273454),(1406,6004048859930054122430750962548772),(1407,136905171460193),(1408,120960574963913),(1409,463918595274121233),(1410,227054990180374),(1411,31435871731116695655464968),(1412,9445872506202488479932),(1413,549702808208366602769535254663),(1414,968391031162069127),(1415,1044959372592611492),(1416,202318260568167),(1417,137454457340082),(1418,999917328065290393),(1420,188022998622230),(1421,7416419880578728534151),(1422,1008926177124515936),(1423,262470492037476332790507159556),(1424,21475287071),(1425,120960574963845),(1426,1531277205324726301),(1427,9445746397715199418513),(1428,1585320400987529245),(1429,17181909193),(1430,53332622688273),(1431,25636487223),(1432,21542658079),(1433,138003609215111),(1434,138554371571901),(1435,25637412967),(1436,67103316034428948330987652),(1437,3080313),(1438,140754200355017),(1439,991287),(1440,4058752127207095975961),(1441,18790686737),(1442,122060220588179),(1443,136902688022681),(1444,13909313446075121041416),(1445,140754199945369),(1446,66527433007126),(1447,824258249356419222),(1448,15237506058024617959497),(1449,8560329699926145007752),(1450,21475328055),(1451,1139534415213011145),(1452,17181909223),(1453,1139538264241643693),(1454,1044952225699930276),(1455,122060220809351),(1456,3547191),(1457,170430141227033),(1458,1139548160517701693),(1459,25636429879),(1460,999917328669073543),(1461,999917329071923353),(1462,1657385142991790097),(1463,20804591671),(1464,56631157571639),(1465,17248813177),(1466,122060220833927),(1467,8560329705974935371911),(1468,8523395679382683246727),(1469,118211594215559),(1470,9445746397716004708505),(1471,1044962122311327879),(1472,70126036420845093461983364),(1473,549710364806472495737670254724),(1474,71637415119343208715681924),(1475,8818588612860923199624),(1476,591805464999363113124680351878),(1477,70126220951341722898841734),(1478,9445872500154972758173),(1479,8302034746649542385821),(1480,1139528917520589001),(1481,1657385142991986705),(1482,1139548704904274066),(1483,53332152868889),(1484,1139547610023387289),(1485,25300811831),(1486,9335178538108174434461),(1487,139104932921569),(1488,21475328031),(1489,188026622558295),(1490,27716804702),(1491,119687567288493311217205314),(1493,66527433646174),(1494,69521425950584991823184022),(1495,8121024574),(1496,1071983720075411495),(1497,13577299091389214728261),(1498,1071984270166999175),(1500,589329282504680839952236593287),(1501,170981037752328),(1502,170431215026231),(1503,623989487689469876103349305497),(1504,1139547610426384585),(1505,1819512527668027438),(1506,99135754595085519656919108),(1507,1540278906215915527),(1509,1657381844389855279),(1510,56631359144023),(1511,810730955048255540),(1512,6510272567),(1513,76471347316702669704560802),(1514,93700532715274969096372279),(1515,1139534415213011140),(1516,1139534415213011077),(1517,8191322743814277611670),(1518,8264965591174996852832),(1519,1842030525804879918),(1520,309517049676330112222436499502),(1521,140754199961753),(1522,3468379737509964488712),(1523,27716804670),(1524,1333122669205553177),(1525,1035941177416278183),(1527,202317388120111),(1528,56631359103049),(1529,9150409306713055330424),(1530,8560329705973324562598),(1531,75263934130086690006532220),(1532,954863736786706567),(1533,23019184222),(1534,468430992404103206),(1535,9150301217023463555192),(1536,9150598490336890331256),(1537,138554371514540),(1538,8560307180278673342596),(1539,3023169),(1540,1044962122310926447),(1541,3022910),(1542,138550545391668),(1543,136904701288601),(1544,202326045163600),(1545,76170886942901916948562052),(1546,15680200880999730036744),(1547,9150400296214124855416),(1548,9335065932723052249140),(1549,2150158273491163044391430960373764),(1550,495453140528119846),(1551,60150848751903525773131908),(1552,9297983259302731743356),(1553,193520556802065),(1554,6752310067929776644246),(1555,6789226075724599992467),(1556,130870130980289000927019014),(1557,210013633888287),(1558,495453140125728785),(1559,76473745605086036437499958),(1560,153937466613785),(1561,5050911796471775535294510624137366),(1562,1121524412534292534),(1564,53332622385169),(1565,51682885181447),(1566,136904700387367),(1567,74961924036119613473325176),(1568,9150287688079015387221),(1569,1044959371854258309),(1570,8560329705973257265287),(1571,1044962122310992038),(1574,463924093772177463),(1575,76473745605057998487994392),(1576,32039854985043497655459884),(1577,1121479877548843032),(1579,7464233776523039388354978947547180),(1580,1121496370223259702),(1581,8523220018653901873302),(1582,18279035132504943620527200151412072454),(1583,626467785914823264192418971780),(1584,4899438617),(1585,626467785914823264192418971795),(1586,40135731421209),(1587,1657381843852984383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610841,get4 s2610841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1e36d8bf10db9 0x125c48c8ad70ccd 0xebc5f888470e36 0x246457880949007) (w 0x1d0446d84790e32 0x1d1c0658803189e 0x87c45982151352 0x32c213409582ae)) (q (w 0x254367877708d6 0x87c4598ad102ae 0x314c4a5409582ae 0x1b6c23583af09f6) (w 0x18c58f44278556 0x2a12401c3ab0e8f 0x244a421c46b0ade 0x14ac35384e10bda))) (q (q (w 0x130c191819b10b2 0x12e427f82d912c2 0x3dc07e84fb0712 0x1d1a191c2ab104a) (w 0x20bc4c78433084a 0x29cc29584df05ea 0x209407e80f70646 0xe2425c84ff0556)) (q (w 0xe44b0432389f6 0x181c2f687f90c42 0x258201cc6830cf2 0x1ffc3fc8621178e) (w 0x152c19281cb0bc6 0x130c28b819b0072 0xe627d82d9097e 0xc961638a8d0c1d)))) (q (q (q (w 0xcb435c8057104d 0x8044f98631137a 0xc640df838f0732 0x137c27082f500a6) (w 0x11cc01c83250a56 0x1f4438c86fb0646 0x32c27d83891086 0xc7c1f584ff0972)) (q (w 0x137415582310106 0x10960ab8095084e 0x3134065887d092d 0x2abc3e744338556) (w 0x55c21384250866 0x1f8a212c0950556 0x14ac27084df040e 0x247c2c988a90a42))) (q (q (w 0x1b14071829d08a6 0xaac0418323104a 0x1b7c36584b90b42 0x198c26e86c709f6) (w 0xef4354432389fe 0x145c290869314ea 0x1c1c0bb85930966 0x7a213c29d08a6)) (q (w 0x18c44de86a902fa 0xd241c7809113e6 0x14c18c8643037e 0xc9429584e109be) (w 0x118c2398039084e 0xe2426e86c70646 0x198c5ad86df09f6 0xc7c1f584ff0972))))) (q (q (q (q (w 0x254155823102ae 0x1b7200fc4250b42 0x2d2c01cc2ab155e 0x25421285a1003e) (w 0x7e317808902ae 0x1d8a044c0670255 0x11e461540918aca 0x6ac61984e0812b)) (q (w 0x12e454188bf01c6 0x2074300809482af 0x154412a40958556 0x10962a685908647) (w 0x2ca41438c290ccd 0x1f741068356884f 0x78c1008c5b0646 0x59c09c813b00fa))) (q (q (w 0x202c36983bb011a 0x1c1c0ba82150e9e 0x1f443b87b080fb 0x109c38181cf03ca) (w 0x1b041518267055a 0x30e424682c70592 0x1c8407180e90b4e 0x1b8c4f08c3b0e66)) (q (w 0x87c3ce87e10afa 0x1f54235877f10ca 0xa8c3f8407d803e 0x196c071881f0b36) (w 0x1c0c2158b29106a 0x11ac43282570196 0x1dfc3ea807d003e 0x2fc61f407d803e)))) (q (q (q (w 0x2d3c14d82510f22 0xfc43f680e30fba 0x4e612b82150e9e 0x22340f1857904ed) (w 0x12e462d8b5b0536 0x151209dc501042a 0x806164816783d6 0x1a8c30c8c290cfa)) (q (w 0x14b427785970d4e 0x38c074813b0fba 0x1f841ee83eb0e66 0x2784390874f0f3a) (w 0x1b8c432877f1876 0x270c2d8420d803e 0x19e41004267911a 0x133c33888930c32))) (q (q (w 0x14b42e183ed18ba 0x7ac628420189de 0x15242a282c706c2 0x17442e9867d0c2e) (w 0x13bc1008125122e 0x80623984770a5a 0x140409d8c4317e5 0x83410087dd0972)) (q (w 0xf741f589e10e42 0x21943a7879d0fc2 0x4ee00f86e30efe 0x185c100c1ab051d) (w 0x1ccc2e9891b01c6 0x8363d88215149a 0x79c2a483ab13d1 0xb2415282ad0b2a)))))) (q (q (q (q (q (w 0x294c33e8617058e 0x1ac27d85d10ba6 0x9de3ce87e1149a 0x1b8c432877f041a) (w 0x4ee00f813b0f62 0x5ec4d38b1b182d 0x1b82106c257020e 0x1f743fc84b90a02)) (q (w 0xb1c295852d0c1e 0x83439082af14e6 0x21943bf813b00fa 0x8343908479003e) (w 0x1f400f877f10ca 0x6f416a420d8276 0x24341288559017e 0x1a9406784b90de6))) (q (q (w 0x4e446d88990fba 0x4ec12b82150e9e 0x8343d888650efe 0x22345854139803e) (w 0x1e4405f879f0346 0x5ec4ef829b045e 0x118c23c8721020e 0x1f409d82570272)) (q (w 0x21943a7877f042a 0x1814371407d803e 0x267209cc01f00fa 0x84c4cd81db0406) (w 0x29c01380a103e2 0x2fc067879f010e 0x9e0bd8077078a 0x1c1c40585bd0da5)))) (q (q (q (w 0x140417a870309ca 0x21143ee83ef1652 0x1a940d581b111ae 0x5e442c88ed0d42) (w 0xfe459680e30d82 0xaac3ea85a708d6 0x4e443284dd0e42 0x1de00f807d0462)) (q (w 0xb9422783bf06f9 0x1e7c0a080130a42 0x2134183830f0102 0x12e428084e516b6) (w 0x16640d587dd0a56 0x1ffc40f8237101e 0xaac01382c70c1e 0x2ffa013c0cb02f6))) (q (q (w 0x1c8403b8027019e 0x1f4432813909ba 0x2a1c26a4027803e 0x1f2040c23700ef) (w 0x200c19640a7954a 0x25843d184fb064e 0x3de07b80fd07da 0x3dc07ec86b0471)) (q (w 0x13ec1c480a708e6 0x1f4155879d0fc2 0x7e00f80270f62 0x2302013c13d02d5) (w 0x6ec4ba407d8362 0x2ac436440a7861e 0x19455040f78362 0x4ee2958a728273))))) (q (q (q (q (w 0x1ff209ec7950395 0x2dc20a0c1b105f2 0x14d453941f18556 0x6c403b88be8407) (w 0x8365ac876280ef 0x8e6199836b05e5 0xc8e21f847f0961 0x78a00fc55d003d)) (q (w 0x163a193c29b1426 0x13ac3b143338a9a 0xfb62b687b086af 0x17ca1fcc9ff11f1) (w 0x1cca101c7af0406 0xa04101442781d2 0x1894181443384f6 0x123607883f08607))) (q (q (w 0x125e3df8bc10f6d 0xfb63d485a107d9 0x1ef201bc0370369 0x6d617388cb005a) (w 0x165c3d785fd0d4d 0x11ac2138a730b66 0x1e5a02cc05f00b2 0x207c333870107ee)) (q (w 0x17342e585d51106 0x29cc09582a5055a 0x1eec02cc46b00b2 0x12e400f81b50f0e) (w 0x12ce57f852b09fe 0x13564a48c3d1235 0x13543c187ad00b1 0x12ce57f852b0966)))) (q (q (q (w 0x13fc25c81b5092d 0x14d617a8a80892f 0x12cc24b868b07d9 0x6d224bc4ff003e) (w 0x2e8a259c4b90a02 0xb1c151825304ee 0x174c0d587f90c2e 0x1ec4526891b0b96)) (q (w 0x1dfc00f87bf0966 0x1d8213bc49704ca 0x6d45cf875b09aa 0x9dc3b4875d09fe) (w 0x127213bc4b9003e 0x1524340884508d6 0x2bfc27d83af0a56 0x6d45cf86d50db6))) (q (q (w 0x9dc37186d709fe 0x127213bc01f0972 0xb432444979272 0x170e28b89f88b63) (w 0x1ac27e8a3d0255 0x18062af87548b9b 0x942310c55f0eb9 0x1b32312c197032a)) (q (w 0x15042cb462f8abe 0x190e3d782c68a83 0x30a2340c55f04ed 0x2cec342869103ca) (w 0x1a043b287570e16 0x3b407480f10c4a 0x9dc2b3826501c6 0x1a442ea81250c02))))))) (q (q (q (q (q (q (w 0x5ba300c2771676 0x232a340c485011a 0x1312342c4b90a02 0x18ba345c52105da) (w 0x1b4a13bc2770c02 0x2e82300c44308aa 0x30542e8462f9662 0x22604480670766)) (q (w 0x1a4e22584530ded 0x1a9613e82870be5 0x2f0a364c7f91631 0x190e32182c9039a) (w 0xc0c32146e18b66 0x45c62d470788d6 0x1e56062867e8e8f 0x9da140c2810591))) (q (q (w 0x1ffc5b14797901a 0x9dc3cb85cb0fdb 0x1ff625987b08f2f 0x1e5c366855f0dc5) (w 0x8c412f8ad09007 0x235c4a68974904f 0x181c45f81ab0d42 0x209c36d88ab0d4e)) (q (w 0x9de13b87971006 0x9523cbc55f0fa9 0x157c38148038aae 0x3c00982d0904f) (w 0x20be17882ed06b2 0x16e02d82fb0fe9 0xbee51183af15a9 0x16a094c0f10251)))) (q (q (q (w 0xb3c47e405b81e2 0x1fd627d87d2859f 0xb24143827d0405 0x110c22a8a108407) (w 0x152428e85ee906b 0x147631b83ab0a96 0x283c24e860b1481 0x211e21788708bdf)) (q (w 0x20aa426c3af10d1 0xf44589482b810e 0x5bc6008b95047e 0x21c22584af1302) (w 0x12bc1e48ae10f3e 0x11e4390817b05be 0x1bcc22580cd08c6 0x1bce06880c10f3e))) (q (q (w 0x1bcc2cb89a307dd 0x12e4110819b0d16 0x18443fc881f1106 0x1e7c0de82c90c1e) (w 0x344141831f0abe 0xfbe06688270182 0x1e5c1f7855f0ff9 0xe7402a43ef84ee)) (q (w 0x1e2418a882e80ab 0xa8c589839d8aee 0x139a379c1bd04aa 0x1ab202ac31500aa) (w 0x1bcc4de823f1056 0x1a1c40f887905b2 0x1da4511868f123a 0x149c5b282c08de7))))) (q (q (q (q (w 0x15450882a3111a 0x155c2a983d104aa 0x27d438586f30a9e 0x112c39381330262) (w 0x34433f81bd019a 0x1a4430c82770182 0xcc202ac7691446 0x1c2a036c05700da)) (q (w 0xb64036882d13ea 0x247402a889510f2 0x1da427b8a230d1e 0x304068867f037a) (w 0x12cc3ad405584ee 0x1561f7876100aa 0xfbc02a80d10f09 0x1b6130805584ee))) (q (q (w 0x1a2c16f83c9095d 0x216403884630972 0x5ec570882d103e 0x205c390860f0336) (w 0xaac14186990582 0x157c3bf879f0e06 0x112c06080d1019a 0x1b613b805500da)) (q (w 0x1b43b48b3f0ea9 0x157c3cf406d80aa 0x1c84141885e8267 0x4142af877f0e06) (w 0x30406880cd0266 0x1b402a827701c6 0x414068867e84c3 0x1d5426e870b01fe)))) (q (q (q (w 0x15413b806d04c2 0x1543cb876080ab 0x1b662d81e280ab 0x3fe0e585e50441) (w 0x1bea130c4ff0b71 0x55a16fc283019a 0x183c38c87ff09fe 0xaac40a82c101f6)) (q (w 0xfac16f82610eee 0x14ac27d8b6c81f7 0x13fc0da84e10f52 0x6ac0bc86b90972) (w 0x19f440e88bf0e32 0xb1c30786150ffe 0x3ec13087770556 0x9dc02a8a150ec2))) (q (q (w 0x15431087be80ab 0x1543db8a15003e 0x15e403640fb803e 0x164c2c785230aa2) (w 0x55e1e883e880db 0xf9c26243318886 0x1b0403387b087df 0x12ce14186ee80cf)) (q (w 0x1484009800901b9 0x179649f812a8a4f 0x281a379c87b065d 0x1d823c2c7b100d6) (w 0xc5427347898abe 0x12b23cbc53b0376 0x2b406e47fd8772 0x209e2a78878902f)))))) (q (q (q (q (q (w 0x20ae2bb89eb0661 0x2c242c784bb104d 0x232443c48278896 0x149e225882f0a4e) (w 0x3c432c35905a9 0x31406b854f13ca 0x149e417852710f2 0x1eaa43bc827173d)) (q (w 0x2f9243dc4fb09de 0x23c1cf489988f2 0xe7e35282c8811f 0xea4454c42f093d) (w 0xe7c15382c69183 0x14562138514854f 0x18ca464c2ad058d 0x80e50782030c16))) (q (q (w 0xc0c0e785e113f5 0x23f41f8803d0e0e 0xc0e27c8a26807b 0x2c4401e43f184f2) (w 0xaac1d385410406 0x232417d8a77093a 0x17b430c857d0606 0x19f434788450d22)) (q (w 0x29143fc82cf0d1a 0x15a4343881f1486 0x1e2201ec46b09f2 0xcfa101c6fb01b2) (w 0x19f458845418612 0x1e5c2b487cf0d1a 0x36c1938b1d0cee 0x148c2908577018e)))) (q (q (q (w 0x164c2c783330a2e 0xaac5d743278e82 0x165424685148667 0x232416485450d4a) (w 0x17543fc867d058e 0x1a44343868d0c32 0x145c06986db0ad2 0x75a246c7d10f1e)) (q (w 0x1a444468bdd0bda 0x1b6c4f085690e32 0x69c199877701a6 0x15441f7819b0346) (w 0xc9c246858d0a9a 0x13e43a0855f0ec2 0xf4101803d07e2 0x75e1d688a8807b))) (q (q (w 0x7b2101c6090871 0x7b41f9432780be 0xfce14382c887df 0x131426384b90a0d) (w 0x72c16c85170336 0xc7c03489bf0a96 0xf65b9803c891b 0x108c4ff45078926)) (q (w 0xfda28ac49d0932 0x2e6c2b4454d8a5a 0xa9e31982a68b1b 0xa9a2f0cacb0ad1) (w 0xebc515460983ae 0x1c1e2af87628cef 0x1d6a3c4c2770db9 0x2416a48a989ee))))) (q (q (q (q (w 0x1d8c278875a919f 0x23b617c893689e3 0x1a1c479c52d16a1 0x7ac16448f98ad2) (w 0x1442486c67311fb 0x72c1d581b3003a 0x2a8a0d9ca491282 0x13e447c451181a2)) (q (w 0xd841c0890c91f3 0x19f41fb8b110a92 0x1a3430c87f9103e 0x14b42b486910d0e) (w 0x15f447c8783121b 0x34c38388f989f2 0x1eac2e688f90dba 0xedc0e548f991f2))) (q (q (w 0x19cc2f881e90c82 0x2c442a483610702 0x19f43fc86910bda 0x207c29683f70d1a) (w 0x16420f4c5690d0e 0x3c290868b03ea 0x1c44b6833b0612 0xcc406880d30cfe)) (q (w 0xf4c2a9854f05ce 0x24321c0c44b1602 0xede275857d0106 0x7a22f8c11704a9) (w 0x121404741e98596 0x7a2047c52b0612 0x1a34449867d15de 0x13ac1db85690d0e)))) (q (q (q (w 0x23e418f85070afa 0xb2e2af838083d3 0x1514563896d011d 0x36c28b852105aa) (w 0x1c6c2af8763045a 0x1a342ea867d1862 0xb2c36e85690d22 0xb9c580833107a6)) (q (w 0x1f3c27c87450896 0x23e28388f903d2 0xfd20f4c0db0cc9 0x2fba165c0f105fe) (w 0x250a0e6c1cd18ae 0x10605480a50082 0x1312052c1bd0be1 0xa8c47a839d0b0a))) (q (q (w 0x23c283805485ff 0xe063a386c680ab 0xe021cec6190f19 0x405586650526) (w 0x13240ff80370bbe 0x12f444f40018d9e 0x78c2bc85910a2e 0x18c02e81ab0002)) (q (w 0x1b3c10a81cb038a 0x66c225808f0972 0x19f434885ed0d0e 0x69c0aa85690d1a) (w 0x2ee2000c0550346 0x1b3c33281b9138e 0x89c114829b0b9a 0x36c063808f0972)))))))) (q (q (q (q (q (q (q (w 0xbfc12a403780aa 0x27d4363811700da 0x43328215037a 0x36c06384b90d9e) (w 0x13e42b48687103e 0x1540698b3f006e 0x173401e844b011e 0x42e686ca8003)) (q (w 0x295a000c05501a6 0x49431c82c701c6 0x18642ea80c701b6 0x85427c85690d22) (w 0x436a8b3f0ee2 0x6047805501a6 0xde2b487ed0d0d 0xb544b6830f0671))) (q (q (w 0x112c5808331018e 0x64c02a81a7007a 0x434282e70a02 0xa944384001811e) (w 0x1562da8514807b 0x17a430b82011281 0x1eea02ec5d10ba6 0x15743dd40638ac2)) (q (w 0x1d92047c96500db 0x2fac12940ab8abe 0x7fe2b287ba82ab 0x3c00480130c69) (w 0x89e2b187648403 0xff2149c55d0fc1 0x1fc405542ff879e 0x1a2459d4381821e)))) (q (q (q (w 0xe0415185990d42 0x95c05543818a1a 0x2812055c77b0702 0x118c2ce438189d2) (w 0xede1298bdb0546 0x118c3ec84db0805 0xfd6286859d101e 0x122400d82c517d5)) (q (w 0x1c742ab83ff0802 0xfd415182af049e 0xe0433c881f076e 0x14345cc87d10b72) (w 0xc6a00dc25b021e 0x2dec1ca84db058a 0x155c2dc83ff0802 0xe0612d810f049e))) (q (q (w 0x13a42cf89a90fb1 0x198c11343f58a1a 0xa8c0d5825b07ea 0xfd600d87e50702) (w 0x136c3ec896709a5 0x100c17a85b909d2 0x43c28683f508c6 0xe061c082a30356)) (q (w 0xe041288215044d 0x43c12d801b0fca 0x6c05587e08037 0x31943b2401b8ef6) (w 0x1eec2ae87e114fa 0x2ae24987670896 0x46c34042278962 0xa8c15786bd0e3a))))) (q (q (q (q (w 0x207c33e859916da 0x13dc51186870d1a 0x143411385a10fc2 0x1eec2d08292844f) (w 0xc141dc82ff096a 0x1f82113c2270f5a 0xc1417f806d0e86 0x100c49186828527)) (q (w 0x12b4035838f0a8a 0x16842b680ab09d2 0x1c72055c50d0a16 0x2db415786bd02fa) (w 0x1a3440f867d0b32 0x13dc2868a230d0e 0xa4c3d680ab0fc2 0x1f1c00d86df044e))) (q (q (w 0x2dd43a640ab8ef6 0x158c3dd876505fe 0x1d2405587e50ac2 0xbc431a40ab8f8e) (w 0x259417f8b750fce 0x2d140318749079e 0x2ac3bd87c70fca 0x10fc227820080c7)) (q (w 0x18d45ec806c844f 0x1f1c047811d022a 0x802036c0630ef6 0x28642a7808f86de) (w 0xf54047420187fe 0x1ac379408f8a9e 0xff417a83370f5a 0x13a410080e3011e)))) (q (q (q (w 0x1684256856d0742 0x18c113806d0fc2 0x1f1c00d86df0156 0x1b62868ab680c7) (w 0x1c72047c82f17ad 0x18c231848300da 0x47431a40638f8e 0x46c127406d822a)) (q (w 0x166423882a30e3a 0x1a9a055c50d1486 0x1eb403580ab1242 0x8543e3825915ee) (w 0x1b440c84008157 0x235406d8b910886 0x19da036c3cf0e92 0x13dc2b4868d0cfa))) (q (q (w 0x1f943dd806d0f5a 0x2ac3f0855b0aba 0x1b636f87d10f8e 0x118c591841d14c9) (w 0x10041fe863501c6 0x7fc1e7897f161a 0x7fa055c76500d6 0x11c438e811b12ca)) (q (w 0x221a100c76508c6 0x1eb410082f500d6 0x2632055c7ad0156 0x1434285820189de) (w 0x89e18587d905ea 0x11c4201811b0e39 0xf3c0ff429388c6 0x7fc485840083ff)))))) (q (q (q (q (q (w 0xa4c52186a70baa 0x1b43b280ab044e 0x6c36f80630fa2 0x137a00dc77b0f8e) (w 0x1a6439140638a06 0x1b63c087050f9a 0x1d8c29584b917a9 0x207c154880f0b32)) (q (w 0xa2c3f5860f0ffe 0xb9c483875a8157 0x6c428b876315e6 0x202442282370b06) (w 0x183c30886170ffe 0xaac2b0875d0586 0x10c412e81211166 0x38c10441ff8516))) (q (q (w 0x6ac029823d037e 0x14ac25c84df09c2 0x207c42c859908c6 0xb043b1860f0ffe) (w 0x1d840bd82ab115a 0xa2c055870b03fe 0x484376876b1166 0x2ae12e825b0ad6)) (q (w 0x167410782111375 0x25d4270852b1316 0x2a0c45f80e30356 0x1c8c3ef84b902f6) (w 0x207c2b585630fae 0xb0430787ff177a 0x4ea104c0ab0d3a 0x6ac4b284e108c6)))) (q (q (q (w 0x1f0454188bf01c6 0x1f7c3e684b90aca 0x183c3ff881d0ad6 0x8242b1869d0582) (w 0xb0430787ff177a 0xfa209dc0ab0d3a 0xaac09d42098a22 0x4ee055825b0822)) (q (w 0x1ecc113c4fb152d 0x1f7c57f883f0a56 0x18543ff867d177a 0x1b415487eb0c1e) (w 0x104434e85630e46 0x1b609d825b0156 0x6fa11bc21504a1 0x6fe27084df00a6))) (q (q (w 0x2d413681530285 0xf220a1c58f02c2 0x10fc580834d06a2 0x2aac0a18a1882c3) (w 0x50e21f84b10aee 0x5863df83d102c1 0x7c149c1430f95 0x12c40be84ad02c2)) (q (w 0x2cac1e442a9887e 0x12b4154834d06a2 0xaa621f84b102fa 0x10fc2bb83f10b1d) (w 0x91c27042a98552 0x1a0c30c8ba085e3 0x1f14276852d0a86 0x162c13c851716b2))))) (q (q (q (q (w 0x1f2c38b87a70b1e 0x12b41d085770286 0x157400f82a9087e 0x163c0a9818686df) (w 0xf1459587cb1556 0x12b4258857706de 0x157400f82a9087e 0x7c595829282a7)) (q (w 0x54c0c283c90aba 0x12b4258834d06a2 0xd443584153887e 0x10fc25684b1069a) (w 0x106c14a8150830b 0x15dc00083d10ebe 0x27843da4187887e 0x61c38a86d70527))) (q (q (w 0xaa40c285770b1e 0x54c0a1843f0962 0x9b40a841858abe 0x10fc2bb83d10836) (w 0x2d644ea87b882a3 0x1ed43df858f04f2 0x6142c781510e2a 0x10fc25885770286)) (q (w 0x105a0a1c1530552 0x584164861509f2 0x162c13c85171656 0xf141d085770b1e) (w 0x54c21f84ad0286 0x65c0cc85588287 0x54e029825482a3 0x5863ae801f0ebd)))) (q (q (q (w 0x616000801f0c75 0x3720c3c30507f9 0x12043fe426d97b2 0xbfc5a28b38852b) (w 0xf3c5ec85270902 0x13040fb86ea8553 0x61e240818683ef 0x10621b7c02505a9)) (q (w 0x19fa1c0ca67003e 0x3c18d43c58aca 0xb445eb43f1871e 0x1064007801306b2) (w 0x9ca0a7c3c3029e 0x11f40a142738902 0x105e2ae862087eb 0x2f12269c06b14c5))) (q (q (w 0x2fcc12a450789da 0x158c3f44511842a 0x167e2d385928ad7 0x177e25c84ff09bd) (w 0x20bc2f8c44907d1 0xd1e21083468c43 0x108616982d507f9 0x1dca31ac55b0c79)) (q (w 0x1232320c775003e 0x19d428f448d8766 0x51c2fc46778bea 0x1c54410817b04a2) (w 0x96c10a80cf13ea 0x1a2628287a48d03 0x17e441c84a7028d 0x1a043da810f04a2))))))) (q (q (q (q (q (q (w 0x1a0610a825b14fa 0xd241c882130d29 0x59424789710312 0x2dec440814707aa) (w 0x256406585f91072 0x85408782511392 0x62634087b504b6 0x6f43dc8bf10d11)) (q (w 0x32c2fc8bf904a2 0x1edc10a825b0cc6 0x25720c4c1890d02 0x13fc26142138506) (w 0x1f040c4890e8d03 0x1a2e5d687b48d13 0x15140ce83ad0ced 0x178c33c81c50a92))) (q (q (w 0xab412981ab174a 0x1eec53982a3054a 0x11ac34541c589de 0x1edc4db81c508c6) (w 0x96c39c87c11732 0x9843dc81890eba 0x7160c4875d0ac6 0x1d7410980c90ded)) (q (w 0x18ec08387150312 0x6260e281010216 0x6243db8b990d11 0x7c00087b68313) (w 0x6540cc84e2838b 0x1a2639e830b04c3 0x1a2e3af800102c1 0x1a560cc819509cd)))) (q (q (q (w 0x1ac62618c030981 0xfc31288a10579 0x1c008865304b6 0xacc0ef81d9001a) (w 0x25d215ec6cb0e9e 0x1d14312c4ff17ea 0x6640ca874f057a 0xf0c5c742bd83b2)) (q (w 0x6540068b8a8d7b 0x157439c471d8332 0xd7e1b1835e8e8f 0x11ea3b3c55b0ea5) (w 0xc2c34a447b8c8e 0x2dac56d84008c8f 0x1c9a34ac3cf021e 0x17e6006855f0bf2))) (q (q (w 0x1cb23c6c5210989 0x15742fc472d88a2 0x2b0a15ec6cb057a 0xe3c18d45f988c6) (w 0x6640c988d28d97 0x1fae6058a968fcf 0x1fb627682ab0a5a 0x1ff626087e70a51)) (q (w 0x2a5a404c7a3125d 0x1a3433e82fb0b2a 0x1c3cf84f70ad2 0x1faa2cac00d0022) (w 0x1c32c852d09da 0x202240ec00d0022 0x6640ca84e705ea 0x13a43f54821857a))))) (q (q (q (q (w 0x221c4c58260910f 0x76440e88210a56 0x194c52c8708903b 0x65c00882ab055e) (w 0xa8c0ca800d000e 0x1c72384c81d032f 0xc7c3a2870909fe 0x16565f8881d0b2a)) (q (w 0x1c2ca81970c7d 0x165640e800d0022 0x6640c981d30ff9 0x5600a87268e13) (w 0x219c0a883510af5 0x2ae238ec3cf03be 0xe6c51a47fd8a5a 0x107446a46478c8e))) (q (q (w 0x19642968463106e 0x442ca87350c8e 0xc141fe800d000e 0x18fc1e785950e6a) (w 0x340088007030a 0xd6422188d48c8f 0x165439a8b910c8e 0x1c3cf81850c7e)) (q (w 0x133a1acc00d0022 0x1d1a180c4d10602 0x44003879f06b2 0x1c3cf8767001a) (w 0x1c221acc00d0022 0x1cd42be86478a0a 0x1ce240ec3590b2a 0x64c28288cb0aca)))) (q (q (q (w 0xd642ca87350332 0x6c402f8a689043 0x196412c86530556 0x1ce400f8689130e) (w 0x1c00885051196 0x1cd40cc8193001a 0xd6440e87530b2a 0x194a40ec8210e4e)) (q (w 0x1c2b9825917a2 0x20861ac800d0022 0x219e28182770d11 0x165439a864706b1) (w 0x219c4108688910f 0xd642ca87350a06 0x14b454d45958242 0x16d43a4872f13fa))) (q (q (w 0x39c077881f0cfa 0xb1c07e860f0c2a 0x196440e872f0556 0x1c00888870b2a) (w 0x203c32c40e7801a 0x183c40f88870b2a 0x340038011058e 0x14b402c873c81df)) (q (w 0xfc12c867f032e 0x39c32980ef0546 0x4444385950cb2 0x1d24397800d000e) (w 0x1c2201fc2bd06b2 0xaf427787450b2a 0x15ea01fc03f09d2 0x5440ef871d08fa)))))) (q (q (q (q (q (w 0xdb42584059879e 0xdc40ac84b681cf 0x6640ca862481df 0x15843a940fd83b2) (w 0xa2c00a41518e72 0x80200ac00d050a 0xe240cbc4730a36 0xbe446d82a5055a)) (q (w 0x16439e852d115a 0x18e42748151002a 0x1cbc3a986470e12 0x3f432c803f0e82) (w 0x5600680070022 0x149c15081590ea1 0x9645cf88271056 0x21da02cc44b0b42))) (q (q (w 0x97a0a8c5a10452 0x77c0e9815100b2 0x5456882bd0242 0x1ce202cc03f0e82) (w 0x440038059078a 0x14b44254151801a 0x114c2c9880f0a2e 0x15b42748659053a)) (q (w 0x168453e86530556 0x1d0400a815101fa 0x340038011007e 0xaf4090805901be) (w 0x18e200ac0070022 0x61431f88d50b9a 0x4400380150f3e 0xfc3a0844b001a)))) (q (q (q (w 0x4415e812101be 0x10f4258403f800e 0x1e7c01f876680b3 0x340088007002a) (w 0x543a3879e807f 0x3640068011000e 0x157c33f403f807e 0x3400a879f007e)) (q (w 0x1962006c011000e 0x224200ac1ab09ce 0x158431d403f8212 0xb54169840081fb) (w 0x3f431e4151801a 0x2b8c295801481fb 0xb4c16b8a73128a 0xb1c307881f001a))) (q (q (w 0x118c21040158556 0x5600680150333 0x5420ccc00d0331 0x29dc15787110236) (w 0x5600a86530332 0x138c26f820b0a7d 0x6662818a9e82a3 0xfa20e9c5050f91)) (q (w 0x158c31e41d9889a 0x18f428287bc83bf 0x87c16882d70ac6 0xd544638133001a) (w 0x4ce006834b069e 0x3f20efc87903bd 0x61431a42018702 0x119460d42a18f3e))))) (q (q (q (q (w 0x74c3694359874e 0x231c16882d70ab6 0x341a5834f06aa 0x22ec53e41d38afa) (w 0x199c4804371842a 0xdc4329880d0baa 0x21e420e8665163a 0xe0436983e901a6)) (q (w 0xb5c0e9863d030a 0x5453382d505a2 0x341a5834f06aa 0x13ec099c1330cfe) (w 0x15ec0ed8afa830b 0x96410a85591592 0xb5c26481410ca6 0x1afc27f8a9e8283))) (q (q (w 0xb5c43c81410cb2 0x34c332818505a6 0x299c09982d105aa 0xd541a5834f002a) (w 0x13fc0a84141801a 0xd3c16982d7030b 0x2fc432c41d3801a 0x299c0a08b1d03a6)) (q (w 0xd541a5834f002a 0x541008133001a 0x341aa834b069e 0x77a0e9c3c50283) (w 0x19fc00682d505a2 0x74e0e9863b0282 0xb5c5f881850cb1 0x2c7400a8a6705a6)))) (q (q (q (w 0xd541a5834f03a6 0x299c1508133001a 0xd541a7834b002a 0x12045af4185801a) (w 0x77e23e8b5e83a7 0x80600f85610fd1 0xa863a7888d0a21 0x1ec43c2806b14a1)) (q (w 0x1f2a16bc4e90a02 0x8043df434b93c2 0x2fc067863e86ab 0x404085863e86e3) (w 0x160c34b82c8878b 0x25a40e544658516 0xea4216849e8397 0xb9c5518b008a23))) (q (q (w 0x165601685050b07 0x88444186110591 0x191e2438a188c6b 0x100a32cc4fb0fd5) (w 0xe6c1fe466590a2 0xe6c201468989be 0x311454f4697872e 0x1c2618889768d7f)) (q (w 0x2a605181630151 0xb820b1c4fd17d1 0x11f450c42e186ba 0x1a0625c868086bb) (w 0x2e0a388c487105d 0x26a43ef471d8906 0x25656880950e5f 0x1cd6350866b0e6d))))))))) (q (q (q (q (q (q (q (q (w 0x13a44d487df15c6 0x1ecc04a87810b72 0x2565688479055e 0x1ce64b2888113b1) (w 0x189430788f30fbd 0xa8c39182b9058e 0x94c3d980950aaa 0x13a40a38b1b04a2)) (q (w 0x2fdc39c87cd0b72 0x344060863d17c6 0x25439142b995a2 0x1f3415c817b058a) (w 0x18f45f18bf70e72 0x25656880d10182 0x1ffc4d48bbd0fbd 0xaac34e82bf0c1e))) (q (q (w 0xf74568886d019a 0xafe4c987de8573 0x2b4415c80950f01 0x2c8c40b835c812b) (w 0x17ca15cc3d5087a 0x1daa2f9c8c91512 0xfac34587398ab6 0x1d1e282876c8e7b)) (q (w 0x1d2618582770ebd 0x1d9e40c83050011 0xe4c02780b706dd 0x25d40a886970d12) (w 0x13e1858aff0972 0x2de3b484e90e4e 0x1d8405b84ef0ec5 0x13e43b4856d0b42)))) (q (q (q (w 0x284205bc4e902c2 0xdbe204839106da 0x3032269c4d30939 0x14143ad476d803e) (w 0x1db63b6875e8f0b 0x28422ecc5d90341 0x1d523dec3c3077a 0x2d643b18be30566)) (q (w 0x4bc1c78402901b 0x20662408751095a 0x1c2a39ac735101d 0xa8c1578253020e) (w 0x146a39ac1ab0e6a 0xfdc1d282ad054a 0x1a8c2a48545101e 0x135c449866d0cf2))) (q (q (w 0x13243ab874b0e6a 0x2b4a28dc75b0a5a 0xabc127870b0aae 0x1d7c557810f0546) (w 0x16e416284e90a36 0x48415987551166 0x146e40685a10ed6 0x2dfc06480bd0029)) (q (w 0x26a405584ff0972 0x20342d0851b0ec6 0xc6448282f28e6b 0xcd64dc8a9f066a) (w 0x6fc1a0839302a1 0xbcc33f80a7061e 0x1f2419a80cd017a 0x60427f85b90972))))) (q (q (q (q (w 0x146c3b189a90156 0xcd639a880d0b42 0x1bac02981d10c49 0x13fc17283730632) (w 0x2bca172c3490972 0xd240a882e5170a 0x1d8c25c84ff066a 0x2ac06487350a36)) (q (w 0x168428d87631352 0x40c33f40ab901a 0x92424d42e5821a 0x29bc12387548493) (w 0xb1c295860f09ca 0xcd615784711572 0x1414027875914e5 0xf740b08727055e))) (q (q (w 0xd06238876b0eb6 0x97c2a981090801 0x139618589931046 0x207c272880f0ec5) (w 0x8c415582c70c1e 0x251a272c76b02c2 0xe9c180861f1516 0x207c33e8549075a)) (q (w 0x1d5c30786151126 0xf7405b801f0eca 0x952180c76b0eb6 0x133c0d582f51116) (w 0x17cc4a344d189a2 0x15242a283ad03d6 0x1d5c26888930cf2 0x2abc15282a30eca)))) (q (q (q (w 0x1dac0b082c9016e 0x1a8433584d083d7 0x2abc151830103d6 0x46c05b87630eb2) (w 0x1c2c3ad84e50eaa 0x1dac1ee81610682 0x2dc281804e816f 0x1d6c1ee81610e4e)) (q (w 0xabc192404f8ed6 0x306419b84ac816f 0x120c08d88290806 0x1d6412f80b70e16) (w 0x16845688b3d0ada 0x58402787610156 0x13e3ad876b07ba 0xbd41d082e90d59))) (q (q (w 0x11ac1c68497185a 0x45c088875f0266 0x13bc3ad80e30236 0x121c3b384008267) (w 0x7ae1e78b9112ca 0x37402b800b0639 0x131c0cd802d14a6 0x4cc2c4845903d6)) (q (w 0x2e7c2a9876107d2 0x141417381b50ada 0x1dac393875909de 0x1b34027875d0eb6) (w 0x7aa099c76304be 0x4cc13b875f0236 0x13c3ae825f0e4e 0x293a099c76b0eb6)))))) (q (q (q (q (q (w 0x1d243af8761066a 0x1dac13b8bc10a06 0x7ae027875d0eb6 0x1c2c0f58759016d) (w 0x1c3c3af40b78266 0x2ae4231846b0e16 0xaac3ac84ef17fa 0x1d8c0d880ab0ec2)) (q (w 0x484459804f0eba 0x29bc3074133816e 0x4845e888b283d7 0x293a174c0ab0ec2) (w 0x4cc174875f025a 0x13c3ae875b016e 0x2de4c3875a809f 0x181c517404f809e))) (q (q (w 0x4b61558a170d4e 0x4ce5f889a90ec5 0x2fc402742e9809e 0xaac27d8a848603) (w 0x2bfc090852b1166 0x13c180876304ee 0xba6174876b08d6 0x193c08c81130841)) (q (w 0x38c17a86f28603 0xc761e7896507fa 0x2a5a19ac00301b9 0xcde3b184f50eb2) (w 0x13fc2dc88ff0ea9 0x175452686cc8683 0x18641a0838d8d06 0xebc27d85490d06)))) (q (q (q (w 0x97a1a0c56f009e 0xcda272c1090236 0x22cc5ed451b871a 0x135c12681ab0eaa) (w 0x251c231840305ea 0x207c572870b0212 0x146c33c81211126 0xba43af8759066e)) (q (w 0x13c1a0876309ea 0xcde20e879a85d3 0x12b43de8b030d59 0x112c46d84630286) (w 0x1684027875f02c2 0x1d8405586cd0ed6 0xaa412f414385d2 0x1b2c25a416187ea))) (q (q (w 0xaa624081d307fa 0x9f414382dd0bb1 0x1bb45298c61066e 0x1b34035876508a6) (w 0x174423689f885bb 0xcde529812b0336 0x216a1a0c2af155d 0xcdc25d859304f2)) (q (w 0x2d040d782dd09d2 0x1ac264875909d2 0x5843ae86cd009e 0x16840a18ad10ada) (w 0x1dac17487610156 0x1d842d0820d0e4e 0x1ef2027c76b05d2 0x50e25884b708fa))))) (q (q (q (q (w 0x110413984511421 0x11920a1c1830286 0x2c9c3564161886a 0x15245b684830742) (w 0x1854157867d0e16 0x1bb43b788a7115a 0x13940bb808484e7 0x118c2e4870b012e)) (q (w 0x255434182a3055e 0x1ab41d98b6d155e 0x1ac3ac82730286 0x1b340278b590ec6) (w 0x61c50840858156 0x201204bc3cf10aa 0x22342108997034a 0x1f8c50885530626))) (q (q (w 0xd740a1c3ff0806 0x5dc08d8b8f096a 0x229c37688df0e16 0x1a9c1d08b450c32) (w 0x251c4aa87550a2e 0x13c39381f1159e 0x6963b184ef0eb2 0x2e3c25a84070285)) (q (w 0xe8423d8b450236 0xe2c3aa85170a32 0x19f45b785450a92 0x1d943ab87270d46) (w 0x1d641f5804f0926 0x5dc0d2876309de 0x1cb45f541438e16 0x155c3f1839904aa)))) (q (q (q (w 0x46c1ff840302de 0x5dc15182ab0eaa 0x1a9c3038142834b 0x1c2c3b181a5101e) (w 0x224c08d84d08287 0x183c3aa82a3034b 0x1dbc453807d115a 0x13c38581430dda)) (q (w 0xd043b184ef0eb2 0x46c4b241438ec6 0x249c1da8a9084e7 0xc74214875c85bb) (w 0x134c2ea84630cce 0x13c27d806b145a 0x93617a824c85d3 0x1cc2174c3af05d1))) (q (q (w 0x1884508431d88d6 0xffc2098558866f 0xf3c058c0ad0162 0xdbc19c438b8972) (w 0x23541ab8a350616 0xd5e27488a905ce 0xd740ef8b23179d 0xf3c3848337087a)) (q (w 0x14fc0ed821c886b 0x104c2738b0d0ab2 0xf3c5bd8b5f062e 0x1b342e6875a88a3) (w 0x2c8c20480d1146a 0xf3c1c584510cfe 0xb9420044518972 0x11b633f80dd062e))))))) (q (q (q (q (q (q (w 0x11b406085cd0d99 0x1314280802d0eb6 0xfa422b8377097e 0xf3c2288a11105e) (w 0x134c36644518972 0xb9606882e488af 0x14043ad83af08ae 0x38c1fe868908c6)) (q (w 0x1d8422882750622 0x114625c83cf086a 0x1d5222bc11b0809 0x178424f446d965e) (w 0x1d8427c841d08f7 0x13c2268c3a10772 0x1d8226bc4e9135a 0x135c20b844b08f6))) (q (q (w 0xe841c9838f09a2 0x20d420b447b883a 0x83223dc73908f6 0xee4356875b1606) (w 0x12a41b68a110f7a 0x11ec3b480ab0d9a 0x135e21e883289a3 0x11ec3b4804f09a2)) (q (w 0x135e26b804e89a3 0x15c42b684e90109 0x135c50883b90eb6 0x1da41b684d10ebe) (w 0x12a63b084a908f6 0x92623882af0491 0x11143ae887d0851 0x1d5415588150ede)))) (q (q (q (w 0x38c124870b0236 0xdbc20e83a11432 0x11ec2548769009e 0x10a62358ae88493) (w 0x2740c584451065 0x10a4071816b02e2 0x1c2c40f859b0546 0x11ac24d829f0cb6)) (q (w 0xe8409082490ebe 0x12a4249836f083a 0x11ec3b4804f081e 0x22ac5f18754813b) (w 0x5ae32d881f0d9a 0x1d5408488070e15 0x5ac3af83c71432 0x28620b8c6cd093e))) (q (q (w 0x2740b8418b8212 0xdbc20e83a10816 0x27623d87690952 0x11ec3b4816b0951) (w 0x12a420e83a1093e 0x5ac17f875e82d7 0x12a4249845d06de 0x11ec3b4804f0afa)) (q (w 0xdb404e8a11071e 0xeec526875a82d7 0x284424f86670baa 0x2740b583a1083a) (w 0xf2a04ec36d0952 0x27428284a90926 0x27623d87690ada 0x12a4027849309b1))))) (q (q (q (q (w 0x27604e847b0ed2 0x28420b5c561009d 0x105a0b8c4870912 0x13c3b4868b06ae) (w 0x19443ac42498afa 0x1d9c19c436f8a56 0x1c2a1e3cb9105ce 0x118c23884030236)) (q (w 0x1a2c41a88d48797 0x102e2be804f0ed2 0x13c3b4836f0d15 0x82c271436f8afa) (w 0x14fc18584b90a02 0x102c20b44298a7a 0x13c3b4868b060a 0xf2c236440b8afa))) (q (q (w 0x15f402787690d16 0x15a4343881f0b2e 0xdbc12487610816 0x9262be804f0ed2) (w 0x1a2c1248b57082d 0x9262be804f0ed2 0x1e6203ac07515b1 0x16bc2f7436f8d2e)) (q (w 0x11c41578a768797 0x86c08a82508817 0xbd423188e8882f 0x1d6a22ec40107fe) (w 0x156c3b5824905f6 0x20bc231847d0ec2 0x156c3b5883507d2 0x1d64267446d879e)))) (q (q (q (w 0x1f6c228876306ae 0xb94236840305ea 0xb941e7827506ae 0x1d540f8820c88a3) (w 0x118c2be85a517c6 0x13c05582e512ca 0x50a172c4510ed2 0x1d6c59e809708fa)) (q (w 0x15c42b684e9010a 0x1414174875a810b 0x38c17286cd0ada 0x25e042876112ca) (w 0x118c10687fb0f09 0x15b40428761012e 0x21421a85a4810b 0x169204bc04f0afa))) (q (q (w 0x13c2be80850286 0x120419b4097812e 0xf3c2d2809708fa 0x216042804f0afa) (w 0xb4a04bc0d70f29 0xbfc5ba8965015a 0x8362248a108287 0x2143b484550e71)) (q (w 0xba41e788bc85d3 0x2844222893c85d3 0x4642018b330626 0x25c205870b02e2) (w 0xcd2189c2e9079e 0x2bc20d43358016 0x38c4b2433787d2 0x1da41ab86cd169a)))))) (q (q (q (q (q (w 0xf2a205c2e5010a 0x394124875b00c2 0x5c42ad870b0ed6 0x4ac01a840b08c6) (w 0x211418986ed169a 0x15a4348868f0baa 0xb9436687650eae 0xba4042876906ae)) (q (w 0x11f42408a10806b 0xba401a87610816 0x39654585ee806b 0x5c61e78b230285) (w 0x14fa106c43d0419 0xdd417942e5841e 0x40431d402b8056 0x156c3e042e98216))) (q (q (w 0x7242958bb08627 0xec1be43578a92 0xbd44da8a588077 0x46c1ff84030aae) (w 0xf2e34c87cc86fb 0xd1621d8345086d 0x18f2205c30f0bad 0x12e42058c43018e)) (q (w 0x10d62ae87e88837 0x68c26081fb12a2 0x140420d87c10972 0x106e25c81a3180a) (w 0x6e44c8820f04a9 0x1fc411586b0886f 0x15642bc8271015a 0x85425c81d50166)))) (q (q (q (w 0x1efc0b087028167 0x31c20d855b02c3 0x145c0fd89510186 0x78c0d18b5b0982) (w 0x4400284b90372 0xb9412a40118166 0xe5c10a80ad0167 0x12e400884e109c6)) (q (w 0xc5421b853e8023 0x138c27081fb80a2 0xc5625c8215037a 0xc5431d801f0c7d) (w 0x15843e643158022 0x310c587441b8f6a 0x12e418a843b834e 0x6f421d82d2862b))) (q (q (w 0x12e427084df032a 0x102c16841958022 0x68c261802f161e 0x138a21dc0110972) (w 0x65425c81bd1316 0x3f618a801101fa 0x130c26082ef0a51 0xc5425c80fd034e)) (q (w 0x310c18c40fd8876 0x10dc271805105a6 0x12e407e81b90a76 0x340ca8011042a) (w 0x130c32482d081fb 0x6f416981a7032b 0x4425c84e109be 0x61218ac0fd001a))))) (q (q (q (q (w 0x138a0cac195034e 0x12e40ca81bd03f6 0x3f40068011042a 0x440ca40fd862a) (w 0x2d2451141fb8972 0x7ea18ac06b09fa 0xc5c2eb41fb801a 0x111601782d08877)) (q (w 0x111426181a70029 0x3f421d801104c2 0x69c58742618972 0x10ec0fd801105a6) (w 0x3f4130830b0972 0x64c3f38b808023 0x9841858011000e 0x12e407e843b03f6))) (q (q (w 0x461ea82e2800f 0x69c00482ef0f19 0x1ac3d1832c81fb 0xb642ae86e30f62) (w 0x237c4188be88327 0x2ebc37187b10e42 0x13140cd81a3111a 0x95429082a30326)) (q (w 0x105c08a801304ae 0x12e400880fd002a 0x13fc28084e9042a 0x1c26d82f5001a) (w 0x2d0a0c9c311062e 0x7ee2b486910baa 0x3406180d505a5 0x5843f44261862e)))) (q (q (q (w 0x145c171c55d02c3 0x69c17784c5088b 0x12e412a811505a6 0x136c00684ff042a) (w 0x64c1308317000e 0x1c27f844488a3 0x1312130c19304c2 0x1562222c1a705de)) (q (w 0x111400a83d71592 0xc5c10a84b904c2 0x9862288193069a 0x1e440178b350989) (w 0x12e420b8c1f034e 0x1c26d800d042a 0x11b663087b088a3 0x131223dc06b1145))) (q (q (w 0x126e25c81a7005e 0x126c179822b0989 0x114400385010972 0xb8a130c19304c2) (w 0x35417144518186 0x98428b845105a6 0xc5c003800d09fe 0x105c00a41938326)) (q (w 0xb82130c0cf04ae 0x740f381a1051a 0x247416081631492 0x1a4434786190bda) (w 0x95415183150ad2 0xa3610a821f022a 0x16b420380fd0625 0xb841d583a50c3a)))))))) (q (q (q (q (q (q (w 0x15a4347891d1492 0x5c3c384b9062a 0x1b5c3df828d05a6 0x6c13081930f4a) (w 0x8c41f583170622 0x3427f850109d2 0x64e00384db05ea 0x7417083ef0c45)) (q (w 0x1fe448e81631492 0x1a44343868f0bda 0xbd436b83150ad2 0x9420b1c7b50f0e) (w 0x58c067825705d2 0x13a410a87a50f7e 0x1c26d84ff0a02 0x309c60f41638326))) (q (q (w 0x98610a80cf04ae 0x15743e5801f02c1 0xbc262851702c3 0xb4c146c1a701aa) (w 0x1c82171c051001a 0x13fc3e586e305ae 0x2b417142d78aba 0x64c00384ff0972)) (q (w 0x30c0b040ad82c6 0xd2417984c50a2e 0x16002800b0632 0x27a06fc28d01bd) (w 0x7f43ea86c102ee 0xa84404808903e6 0x1b8c1a587b10e42 0xbd427f850109d2)))) (q (q (q (w 0x1c00684db04c2 0x2b412a82a30aba 0x354169804d008e 0x64c0b1800501be) (w 0x140427f84db04c2 0x1c00684b9042a 0x1f2c18a87a6813f 0x7c2bd41618db2)) (q (w 0xf6c2ac827102c2 0x131416c82f3069a 0x95417a80d5013e 0x58c00280df015a) (w 0x3426d82610326 0x854003850109fe 0xd2c39040058972 0x223416b409f8dc6))) (q (q (w 0x954002819b0346 0x98410a8163015a 0x64c003800d09b6 0x1a1c3fc88a4800b) (w 0xa3c00384e90ad2 0x8542b486910c32 0x2b600384db09d2 0x2fcc02ec05d0255)) (q (w 0x1ec4035809f01b6 0x140410a80ad0dc6 0x136c130800509fe 0xb2204fc007001a) (w 0x188c2ee81a103ce 0x2fa4524801d05c2 0x1a3c30c85ed123a 0x1e9c0b085690d22))))) (q (q (q (q (w 0x87c04f86d90f96 0xbd427f850109d2 0x136c130800507ba 0x1d3200ec007001a) (w 0x34002801d062e 0xb9200ec97f000b 0x101427382550736 0x5204fc11d037a)) (q (w 0xf3c04f80db003a 0x7600282150972 0x1c5c000855b0e45 0x15a45468686813f) (w 0x14ac1518324815b 0x1425c81bd09ce 0xabc23c8a7281bf 0x58e3e5872102c3))) (q (q (w 0x58c05682af013d 0x12e427384e90a56 0x1c27f801d000a 0x8540de80df014a) (w 0x27e08589c0803b 0x31c00e80db0309 0x95c04f8184803b 0x26ca04fc215019e)) (q (w 0x15fc16040a5803a 0x95429582a30a8a 0x2fc04f40ad89ce 0x58e0718b4c81bf) (w 0x64e06180d50309 0x13120f9c87311bd 0x151405085170056 0x14ac0c180430092)))) (q (q (q (w 0x1c0c27387d50326 0x6ac1d083af0336 0xd5c5f488a70d82 0x19f430b848d1252) (w 0x17442e985e90c5a 0x1ac25c80e3024e 0x6ac05640498f62 0x17a433e86171252)) (q (w 0x4ac10a85d10ba6 0x37c371806b0092 0x12e405287b10fd2 0x1c27f850109d2) (w 0x172024c01d000a 0x1ec410a805d80d6 0x140427f80df0dc6 0x7cc39040a5800e))) (q (q (w 0x1ac05280e30236 0x37c00f86e30f96 0x13fc28087bf0f62 0x296024801d000e) (w 0x2b60dc824717a5 0x1314291885d03c5 0x64c0178245028a 0x139c29d829b045e)) (q (w 0x6140d380fd015a 0x12e4008811d0236 0x124002800d042a 0x1b5c00f86d8805f) (w 0x51652687a4815b 0xbc0b1c1630159 0x7400384e9013e 0x58a017c0a50092)))))) (q (q (q (w 0x13a401781150202 0x294024801d000e 0x2b42ae8144805f 0x27e2b486910baa) (w 0x7405280df12fe 0x1c2748501000a 0x2cc27341458092 0x4407e8185037a)) (q (w 0x29401780df013e 0x13a42808005003a 0x12e410a8049000e 0x120420140b3828a) (w 0x29401780df013e 0x13a42808005003a 0x5160598049000e 0x6f44c2819308bd))) (q (w 0x280434b84e70372 0x2cc1a481450b4e 0x37c04f8011001a 0x1400e80a5005e) (w 0x1c274850109fe 0x1625c82150092 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(2,15503646901),(4,119860593524869),(6,163),(7,119860593524871),(8,1139534965237276850),(9,119860593524883),(10,118207298977924),(13,7181353014),(15,16979255381),(18,1044949476249747589),(19,67103463518288104782012566),(20,12080947341),(21,116561655931021),(26,118211795648564),(27,544992735355396121),(28,126454038192152),(29,71334962276490719014715572),(30,262470492037476332793527386156),(31,1013428126947205273),(32,515043509127696021672181244044),(37,549711270910478348705445650567),(39,136901278269492),(42,7139670653093635900641845482405892),(44,9445746397715938058400),(45,423386198627786759),(46,824256598410600473),(49,9187550532427432140998),(51,9150485859658302169097),(54,77682782190751096734187673),(58,7785431311701242953865),(59,57181517430839),(62,6912704567),(64,3837386676580274069542),(65,548888),(66,1121514519010902068),(68,468414498118770705),(71,9335065931074389057742),(72,126455917625429),(74,9187491975733852708988),(75,959365687213604916),(78,121510062096436),(83,1121523314298577031),(84,67405289081771194986889352),(85,1121520014354227252),(86,1139528367697231896),(87,896324638614970502),(88,1017933926739099795),(91,1121497474365194292),(92,100067639189659),(93,117661972979867),(112,116560313417863),(114,980554900497293899664101752861),(115,9445746397715266904224),(119,633901772974231065493939724445),(123,56629010030614),(125,1139537711398125655),(126,9335070434673412186245),(127,468407350152429576),(143,1491011),(148,153937466564615),(150,495449289015943193),(153,75262421483531056320159796),(156,34086538362897),(157,77682782190751096599945312),(158,3837359656632179785736),(159,138552693194805),(160,1121495822816559236),(161,999917329071751300),(163,828754151395762311),(164,1013428127148531847),(167,626465669999504546960073957460),(168,1044962122311254214),(169,7342659925882862485639),(170,569514685130579030131716055190),(171,120960977641668),(173,1040449724912951443),(176,7382687775),(179,1657385142991691821),(181,136901277950004),(184,999920077985456290),(191,999887088877985934),(194,9798992004),(195,1013428127752904905),(196,1121512867729973332),(197,999919528229200025),(198,14647012062339038109700),(199,1040449724912705683),(200,1121500773102297223),(201,12147990662),(202,70126036425336046155350150),(203,20771418754240075488957591670374219822),(204,75264155684696749931675782),(208,1315079681447600132),(210,1022603459223115387544812716135),(212,98967590576260),(217,3657725124163509827741672981059496995748724744),(218,9335097460669692846260),(223,8781695141208057626798),(224,126455515504774),(226,1139533859148005463),(227,169328347815965),(229,468394154133733384),(230,911161349673200055890777489455),(231,307041168527758110209454997532),(233,1013428127752904839),(235,193520556679197),(236,1013427028241186973),(238,12081004709),(239,1013430327111729287),(240,1035941177416278159),(241,102266259734690),(244,7859128210505505751064),(245,21542715447),(246,15089828501747556081668),(247,1062977070576337073),(248,6912983095),(249,17044108132360),(250,103915929772164),(251,1062977070576337037),(253,66527433007121),(255,75262458255437407633965085),(256,136347495620693),(257,2515281262251981731506388558430236),(258,1044962119425335471),(260,8560280159230396629145),(262,8302030245798761365556),(265,53329870970909),(270,837769598330101906),(275,202317522280521),(278,9335115471769533186229),(281,31435650401713007324504072),(282,34088551759894),(283,828762948898177174),(284,954878033323925636),(292,139101711269940),(293,3375166),(294,13208765033582005379127),(307,4503148070054836992469201363058833),(308,1878035133500973082),(309,860291444757594268),(310,626465669888815059372287918226),(311,4503234731599910820776388678795406),(313,999917329071923359),(314,118211594543254),(315,1139537711398584407),(320,21475270701),(328,67102393472023290447011975),(329,963886874127228953),(330,9445746396616157946057),(331,9445872497402972487837),(332,828762948898234525),(333,1139514621721690274),(335,6510215199),(339,792313664997628419433094897693),(340,633894821650745764477694181536),(345,843831),(348,68010157995618205814718616),(349,210013633912911),(350,1335320),(351,9298280519970096906342),(354,136902688039065),(357,12618036868861837647879),(358,32039854985043498058162180),(359,188022998622275),(360,887298196832829572),(362,950348591616016516),(366,436900842579345425),(367,8265100695861591515189),(368,1459212464192790532),(376,71939646596776408280129687),(377,954875284611965060),(379,468422195304538120),(381,66526963810377),(383,122060220833990),(384,8523395679379462021252),(385,991292),(393,138552693170260),(396,963883583378350214),(397,1035941177416278150),(398,436896996771946521),(401,9445872500154771439775),(402,901182),(403,15089828501747556081673),(404,170434436251703),(405,76167972019532010070442038),(408,139102919499972),(409,8121024567),(410,98966516727943),(411,5071152112789361026919940131930246),(416,843807),(418,12839492374438441811996),(419,1010196854899879905402200621122),(423,932334193106534532),(425,57181517307912),(426,136353669906519),(427,911213337948105049312913391624),(428,17614238573116594117520286645661917188),(430,123709756727446),(431,12101532537847171063878),(439,549710364843370507276530139281),(440,963869836328353878),(444,463918595274055688),(446,7261652348471514111895649307656295),(448,9335034403677772824780),(449,56631358988348),(450,13209454081026391023695),(452,57180443762761),(453,1040451924875976851),(454,1661927228747358260),(462,3547325),(463,1819630178432040989),(475,115460348701911729183047790),(482,7896030706402270937174),(483,626467785619688874760287625378),(485,76170222400661779615309853),(486,123160269340830),(502,76473745614119075423453256),(504,8486484173537817460935),(505,21475205149),(506,1153060607929049303),(507,210014103625815),(508,129672347174268019105546306),(517,8560329705973458854023),(518,138555311235258),(520,138550679355445),(522,1153045214363123867),(523,968375087236694163),(524,981901280825409620),(525,138552828133462),(527,53332153016345),(528,8191322731717166416004),(530,1139540463332327612),(531,51682885181459),(532,131406069612745),(537,1819512529882685493),(538,138555109113941),(539,8560329682332415287446),(541,8560329705974398378119),(546,1062973770632175749),(555,8191322758108935544991),(558,532377691032734936044090761224),(562,68726725247005),(566,1117002666804215833),(573,40136201150486),(581,116558434115608),(584,109961364504585),(587,495453140125728848),(601,819740898182479925),(617,3579091732649990103062),(618,1121523307318419481),(622,5838921759),(643,12101528030949210136644),(644,436899746288967688),(647,1012738319093439244299231444996),(648,1585335794821341257),(649,495453140125712457),(650,123323420585954960468361245),(654,8032745358955347075687294297456698),(655,1639378441399271468),(658,1067465823709601924),(659,633901772974222061043531022488),(660,138554371571884),(666,12101960436988187844616),(667,1333122666722435089),(671,16040706222),(672,8560221605838170685575),(678,210013633863767),(693,138555109081141),(698,140754200109240),(701,138555311210682),(705,8560280159230732173444),(710,66527433572407),(714,9187469457736856928421),(719,9335169523762027266236),(725,116560447381558),(727,1787965337157812228),(728,127558517170309),(729,1823994134176776196),(730,1842008532686258180),(731,136904768413877),(732,136904768413849),(733,463924093772029977),(734,72241841050081336164081814),(735,117661971955765),(736,176478864867408),(737,9445872497404448899181),(738,3318029),(739,3481873),(740,3547409),(742,8120770585),(743,3449113),(745,3514649),(746,3547417),(751,136905171460294),(754,270245117116489736),(755,3449129),(756,3481897),(758,3547433),(760,1013427028241260740),(762,1842030525603495980),(763,463910897954775065),(764,118211593625671),(766,29058572333),(767,2548009),(768,9335169515514951745656),(770,5838921753),(771,3547447),(772,7140200494150643926110192521371677),(773,193520556793885),(774,25636487227),(780,3547457),(781,3252549),(784,8302016735000147902669),(786,1121523315976290470),(787,3318109),(789,3023177),(790,3481929),(791,5838962719),(793,14942340130748496445506),(794,4026966052),(795,14610298737421724516418),(796,900800198816596040),(798,1134987379439861884),(799,963850593599782998),(800,1139528367697477686),(801,222122824515637),(802,3416405),(803,120410952949910),(805,1153060607123661005),(806,1126024165952250003),(807,8523395679379461947524),(808,130857387614409),(809,819735405523927094),(811,53332488618044),(812,60479649685566),(817,136904768397465),(818,64987400661665223802011784),(820,1071983720074371111),(822,3481959),(825,37480722203628425615786028),(827,37480722275684918933962796),(830,3481969),(832,136904701411492),(834,127007888842916),(836,70126220951342273326080198),(841,1139534415614607388),(842,69521167687169556727668870),(843,131406069620886),(844,391843407708020765),(845,7181500510),(846,138548934582325),(850,1819512527667970077),(862,8302034744997187920017),(863,8560329705973257519255),(868,227055661408278),(872,1035946125218201747),(873,1117012568181407864),(880,96717976576180674074034180),(884,170431214968854),(885,1062977070576337068),(889,31435023117833409453539336),(896,20669964333),(899,126455917781094),(900,1040455223410835663),(904,8228216247906159075487),(910,4564074537305577696359785356640388),(911,210013029646383),(914,1153060608667254963),(916,12618036865012607426579),(917,257522661590265374133409071133),(918,8302034745000006516893),(919,1135044007644069990),(921,51682885181462),(923,1612345848116207689),(925,47833655205913),(926,98964167385140),(927,1540282755445891091),(929,139104932864201),(931,1121513419163902150),(933,8486403092793753395252),(934,959376134184910982),(936,1153045214430617760),(940,126455917699124),(947,8043748802220925706402),(950,117659824463924),(958,725163659088871452),(964,9334863232799689334808),(971,1040455772629491847),(975,1116972980930379896),(983,222108462866476),(996,1135034664614461636),(1001,12101532530700077006873),(1009,68009604521225754697244822),(1013,495453140125556798),(1014,56631358988343),(1015,2892057),(1016,855785096552554646),(1017,423386197419876374),(1018,1477224663142137881),(1019,6715317457704702353462),(1020,3383639),(1021,56631359160393),(1022,6913007647),(1023,3383607),(1024,170975736021000),(1025,950363987262095510),(1029,1139523419156750481),(1032,49183586036982534820951424218995769348),(1033,47833453879321),(1034,4026982422),(1035,810733705035440260),(1036,77379554481079565893968025),(1037,463924093772152887),(1039,3383679),(1041,9187519004480523280566),(1042,51682885484566),(1043,9445872504553221038268),(1044,1013428127551529110),(1045,9445872504552885543125),(1046,8301863582922177691784),(1047,119861063303365),(1049,116560313163828),(1051,60479649857628),(1052,122060220457095),(1053,1657391190708641872),(1054,120960709206212),(1055,1121523315238314166),(1056,1049422284114690072),(1057,75264155135200413337854014),(1058,3514721),(1059,17614238568165740544017971682778382365),(1060,176478126587984),(1062,53332622778428),(1063,1724931989905834064),(1065,64987400661665223802036359),(1067,999917328266420359),(1068,25636356151),(1071,32989040074774),(1072,153936527040517),(1073,84118277095452),(1074,65894242622850078675615876),(1076,53332622835772),(1077,2547774),(1079,226505905651792),(1080,262470492037476332793191841836),(1082,7933005284632488460420),(1083,9445872513349314060476),(1084,1139534415078768836),(1085,15436677225),(1087,1126024165750956215),(1088,7932928714642126086279),(1089,3416373),(1090,968389382095757447),(1092,3137598),(1094,860288145685758111),(1095,3088439),(1097,3383655),(1098,950360688727212182),(1099,9335052421375286984858),(1100,391851652568784904),(1101,1860047126223708230),(1102,21542789182),(1105,32987026735112),(1107,21475860509),(1109,210013231177783),(1110,6912720956),(1111,138555311251631),(1112,123159530176565),(1113,1121498015665127448),(1114,53332622934076),(1115,138548666081304),(1116,9187433413538822406168),(1119,20804198438),(1120,1585320400316342301),(1121,162738794725414),(1122,30240126844957),(1124,2621487),(1125,1044959372659728548),(1126,3375164),(1127,65894242622850079749456006),(1128,21475270685),(1130,120960709206217),(1131,3449175),(1132,463918595274367001),(1133,56631157776457),(1134,1139531116677685405),(1135,2621471),(1136,227055460081734),(1137,1139538264241840329),(1138,3449161),(1139,31435650401713008532815880),(1141,8560307186876347433160),(1142,99135754595085519187116057),(1143,122060220211335),(1144,1040455223410417811),(1145,1860043827621584969),(1147,202866874957832),(1149,154485075001366),(1150,21475729453),(1151,2621495),(1153,138552693424152),(1155,193520556802121),(1156,1139538264241840292),(1158,4575337523016398200898),(1160,1121498017745518616),(1162,3210048754887929675798),(1163,4026736662),(1164,9187334333253817720985),(1165,4899258393),(1166,3514697),(1167,9445872500151751557277),(1168,29058342920),(1170,193520556818449),(1172,1333122669205569561),(1173,846777897297813668),(1174,1477234008990990344),(1177,436899746289336328),(1178,824256599484973119),(1181,486445940870971472),(1184,162732620169241),(1187,25636429918),(1188,53331213467673),(1189,495453139924287550),(1191,109960827248721),(1192,1121499673590669476),(1193,3440702),(1195,436899746758729736),(1196,1121500773102297238),(1197,1914090321752105033),(1199,138550545711189),(1201,51682885427225),(1202,122060220833942),(1206,1013429776953188487),(1207,153935319080967),(1208,12819210398),(1209,2629913),(1210,136904701427878),(1212,1121499673590669445),(1213,123709756727494),(1214,3375135),(1217,896317493198864519),(1219,16711753912),(1220,855785096552529959),(1221,16040648878),(1222,495455339618820166),(1224,1071984270166646959),(1225,136904701452472),(1226,436900846270750745),(1228,226506778148944),(1231,9445746393866908729503),(1232,9445746396066401747101),(1234,1135024764445753439),(1235,828750302635278469),(1236,16711999672),(1237,9187302795410767290504),(1239,126457259958377),(1240,138552693194873),(1243,126458065182804),(1244,1044962122310688903),(1250,9150553421901131186296),(1252,828762948898250902),(1253,176478999003198),(1254,56631157571644),(1255,463910898491334664),(1256,8560329696077853819015),(1257,56631157555231),(1259,202317388120167),(1261,25703202876),(1262,828762948696850495),(1263,67102172214685994126139542),(1264,5838725145),(1265,16040468645),(1267,116558702772359),(1270,1135007172124975158),(1271,1135033560404377661),(1272,1135017067729715261),(1274,712735),(1275,9297978755151536250903),(1278,210013231210558),(1280,138003139313814),(1281,1945612220138913855),(1282,24696938600),(1284,3023129),(1285,53332421550142),(1286,1396149973036507155),(1287,193520556818509),(1288,981897982156111924),(1290,139104932913377),(1292,122060489285782),(1293,7674777890300112208007),(1294,1139527817807634633),(1295,9150589481488032718968),(1296,3547167),(1297,25233924169),(1298,3547196),(1300,193520556744781),(1304,21542715454),(1305,968387732626989206),(1306,1040453574143418569),(1308,18790686725),(1309,7261558255355645797758816974585919),(1311,591805464999363113124680351877),(1315,8781695141208057897161),(1317,108312969494662),(1318,18791079961),(1319,1040449725718405270),(1321,57177020768264),(1322,8560329692229227577479),(1324,7932955736241568268447),(1325,210013231112254),(1326,981897982156128310),(1327,202317119676496),(1328,76471568700152851159310493),(1331,981902380337037398),(1333,968389382095954055),(1334,436900846270357512),(1335,27716730935),(1336,21542150152),(1337,7382745150),(1338,981897982155882520),(1339,770110),(1340,34088887443478),(1341,886432171444096440866301599782),(1342,140754199961781),(1343,1121496924676399141),(1345,20804198422),(1346,4058752123909970665534),(1348,14942340134597927993410),(1351,468395253645361160),(1353,70126220933327874010955926),(1354,1040449725516660871),(1355,1657385142991986761),(1356,1661881595122647120),(1358,8560257638483815964807),(1359,8560329705973257519238),(1361,1044951125181497476),(1363,1135026966690889852),(1364,6980165687),(1366,30239120154646),(1367,843838),(1369,9298172442926567202940),(1370,138555177042104),(1371,7382745119),(1372,7382769695),(1373,1445715960505622566),(1374,7895918079571503816727),(1375,16040730798),(1376,170427993546777),(1378,9150566960191495512184),(1379,1035947774888738918),(1382,9445746389468392456351),(1384,139104932864184),(1390,69521167673658758919274630),(1391,1720435537305329726),(1392,828749752879423623),(1395,495453140125712464),(1398,9187550532977523703905),(1401,136905037242564),(1402,118211795796118),(1403,136902688039093),(1404,57181517365286),(1406,6004048859930054122430750962548772),(1407,136905171460193),(1408,120960574963913),(1409,463918595274121233),(1410,227054990180374),(1411,31435871731116695655464968),(1412,9445872506202488479932),(1414,968391031162069127),(1417,137454457340082),(1418,999917328065290393),(1422,1008926177124515936),(1423,262470492037476332790507159556),(1424,21475287071),(1425,120960574963845),(1426,1531277205324726301),(1429,17181909193),(1431,25636487223),(1433,138003609215111),(1435,25637412967),(1438,140754200355017),(1439,991287),(1441,18790686737),(1442,122060220588179),(1443,136902688022681),(1445,140754199945369),(1447,824258249356419222),(1449,8560329699926145007752),(1450,21475328055),(1452,17181909223),(1454,1044952225699930276),(1455,122060220809351),(1456,3547191),(1459,25636429879),(1460,999917328669073543),(1461,999917329071923353),(1462,1657385142991790097),(1463,20804591671),(1466,122060220833927),(1467,8560329705974935371911),(1468,8523395679382683246727),(1470,9445746397716004708505),(1471,1044962122311327879),(1473,549710364806472495737670254724),(1475,8818588612860923199624),(1476,591805464999363113124680351878),(1478,9445872500154972758173),(1480,1139528917520589001),(1481,1657385142991986705),(1483,53332152868889),(1484,1139547610023387289),(1486,9335178538108174434461),(1487,139104932921569),(1488,21475328031),(1490,27716804702),(1491,119687567288493311217205314),(1493,66527433646174),(1497,13577299091389214728261),(1498,1071984270166999175),(1501,170981037752328),(1503,623989487689469876103349305497),(1509,1657381844389855279),(1510,56631359144023),(1515,1139534415213011140),(1516,1139534415213011077),(1518,8264965591174996852832),(1519,1842030525804879918),(1520,309517049676330112222436499502),(1521,140754199961753),(1523,27716804670),(1524,1333122669205553177),(1528,56631359103049),(1533,23019184222),(1536,9150598490336890331256),(1539,3023169),(1540,1044962122310926447),(1543,136904701288601),(1544,202326045163600),(1545,76170886942901916948562052),(1550,495453140528119846),(1551,60150848751903525773131908),(1552,9297983259302731743356),(1553,193520556802065),(1554,6752310067929776644246),(1557,210013633888287),(1558,495453140125728785),(1559,76473745605086036437499958),(1562,1121524412534292534),(1568,9150287688079015387221),(1569,1044959371854258309),(1571,1044962122310992038),(1579,7464233776523039388354978947547180),(1580,1121496370223259702),(1583,626467785914823264192418971780),(1584,4899438617),(1585,626467785914823264192418971795),(1586,40135731421209),(1587,1657381843852984383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f32003c82f097d 0x158c3d9401d8ac6 0x1262ae8768805f 0x27e3df801f0f95) (w 0x20bc00385250d01 0x2bca052c4ff0972 0x89a059c37b06ea 0x1b54248892d0c56)) (q (w 0x37c4f180a281bf 0x76c2bd40df8a56 0x3441a741459316 0x31c0f441638182) (w 0x28e409485ae83d3 0x10f422486d283fb 0x8be0798914844f 0xf12100c55d0401))) (q (q (w 0x120c1394245821e 0x62e243818a84c3 0x7a204bc0d9012d 0x168443b41e981a6) (w 0x77e1ea81de84e3 0x53a139c4431055 0x142c33b414f877a 0xa3e1888688851b)) (q (w 0x1cda150c4f511d9 0x5d413342d389da 0xb5e2b383ec84cf 0x1892171c4ed11e5) (w 0x13b458342e58972 0xc5627d851c85d3 0x1eca1a5c4eb0fbd 0x240c2437589ee)))) (q (q (q (w 0x1dc4002875a86f7 0x14ec55f8338878b 0xc1e2818aed060e 0xf6e28082eb0985) (w 0x1e921f6c44116f9 0x1ecc06983ef8ac2 0x9742b8875b0b42 0x276c59744418eb6)) (q (w 0x39c4cf44518556 0x11c38e40e78906 0xfc0bd89a7026a 0x43dc445f8212) (w 0x26840a74487803e 0x53e0c18453096e 0x12363dc80d90e0d 0x163c38d82790c5d))) (q (q (w 0x12c4563857708fe 0x1f742d084530ea2 0x9c2248c7c5090e 0x192c248849b82b2) (w 0x1ee424387dd0b42 0x12da248c7c5003e 0x114c2d084910936 0x7c3dc84870fba)) (q (w 0x192c07744918f8a 0x2f5c0b88481158e 0x16841fa84530e8a 0xfc41fe40ef8922) (w 0x2b1c2408295095a 0x1ee414e8090852b 0x148414a409181de 0x2445ce85930a9e))))) (q (q (q (q (w 0x124422985a107ea 0xff41df831a8123 0x153c1a484ad1666 0x1f742ae848c81df) (w 0xb8419640918122 0x5cc0134295865e 0x5ce5a5804e804f 0xf2a02cc47f00b1)) (q (w 0x2a9c382838f05fe 0x12841b6843d089a 0x1c141e783ca853b 0xb861b580cd07d2) (w 0x3344fb869d10bd 0x1d44553847d0f9a 0x25412e876b0962 0xdae3918be30f02))) (q (q (w 0x129438289650795 0xb841b58181025e 0x2f8c3c08723053a 0x60604a825d0ed6) (w 0x1cba14ec73b0dc9 0x502034c06906f2 0x13743918ae1017e 0x1b0a0a0c25d019e)) (q (w 0xa7412e814100d2 0x50646c872e80d3 0x6c427a82f90101 0x124c09d8b590fbe) (w 0x1f0414e80cd0556 0x1594034804e8103 0x2540a086e480d3 0x20603487c10102)))) (q (q (q (w 0x257a0a0c449154d 0x112425b429d84ba 0x1f0402c8ab3154e 0xa760bd8acd053a) (w 0x39c4cf838f154d 0x39e0bd803f0316 0x1ecc0408be30f01 0xb8655980e70f9a)) (q (w 0x39c3e680810f65 0x39c14e857481cf 0x38404d809281cf 0x29f44d589df02d2) (w 0x39c3c0810704b6 0x11fc1f6841500b2 0x24e0bd82e106a2 0x2a9c224895f0f81))) (q (q (w 0x12dc25a847f090a 0x5ca049c17b0126 0x1fca049c093043e 0x2f8c391878113ee) (w 0x26e04987cd134a 0x9d2070c131096d 0x2a9c38482a9025e 0x1414070843d0892)) (q (w 0x24c1e7856d0302 0x1dac09f809b0ae2 0x1eca049c57104ba 0x1f3404081f1057e) (w 0x414086832b134a 0x18f2040c00b0006 0x97404080bf019e 0x1f32040c565009e)))))) (q (q (q (q (q (w 0x1c8c41c852d02c2 0x6f441684a70fbe 0x33c31e8045028e 0x24c10a8251017e) (w 0x1594027825d0102 0x1ffc5b7872e8103 0x13c12e82c70c1e 0x2043c082ab0aca)) (q (w 0x254066813a8103 0x124c04980810f82 0x20430286e48103 0x5c421e81408127) (w 0x1f7c3848a6f08c6 0xb1c30787ff16de 0x1d4c04987cd079e 0x25f439140938556))) (q (q (w 0xff4231848314de 0x8c4411830b0aa6 0x5bc05a816c812b 0xc3c045820f0c7a) (w 0x140c27182e509c2 0x16f2045c4b902fa 0xbd40a880630d7e 0x310c04581ab045e)) (q (w 0x8c404086e50972 0x1b0c231817d0a06 0x137409c88250e46 0x25412f87cd01e6) (w 0xaac15987df1326 0x18e11880810dca 0x97a045c065151d 0x26a41808681034e)))) (q (q (q (w 0x1f7c0d88af8812b 0xbd419682d9012a 0x3ac39184830806 0x1ac118875301c6) (w 0x20437284fb0556 0x1ecc03487cd123a 0x26e04987c100c6 0x2d64a085ff0479)) (q (w 0x1f7c04a853512e9 0x120c05a81ab0362 0x13ec04d81f30e46 0x1ac1188753123a) (w 0x1ecc03487cd0556 0x1b9404987c100c6 0x185c47f40638102 0x17c4553406380c6))) (q (q (w 0xa644f34069905e 0x94439181c1111a 0x38c07687f11392 0x1410a86e50ea6) (w 0x29cc23181428127 0x1d4c1308723055e 0x143ef852d01b6 0x250204ac0630f02)) (q (w 0x9440d582e30bc6 0x236c4d28c210137 0x36c3ef80950f9a 0x1b9412c8215000a) (w 0x18c3c087b30102 0x9ec1b2828c812b 0xb041508545039a 0xb8c30786290cf2))))) (q (q (q (q (w 0x21c0f2816f0546 0x86c10c863d03c6 0x11cc0be89df0136 0x14b446d86c308c6) (w 0x26a43ef837905ee 0x13ec03587530f42 0x1b943d980950ed6 0x18c3c08c210102)) (q (w 0x1b0c0be8290810f 0xbe446d89cf08c6 0x14a417684c28137 0xb940e886eb0352) (w 0x18f404d87df09fe 0x155410d823f0482 0x1b943d9809500d6 0x1e040438c210102))) (q (q (w 0x1a74630408780c6 0x10dc0de82e48137 0xe844cc40b589fe 0x2fe23184af05c6) (w 0x2d43ef852d11b6 0x113406281770c7a 0x1dac27d80870136 0x20437287b3012a)) (q (w 0x21e03187811842 0x1dac04380d70135 0x20437287b3012a 0x1c8c07681f2810f) (w 0x204372806b010e 0x11f455340878f66 0x7640b882ed0902 0x2d61e78753089a)))) (q (q (q (w 0x48c071827500d1 0x184c2e780b50572 0xf3c130872311be 0x1ac04a80870f9a) (w 0x1e0404086e50f66 0x29fc529406980c6 0x1ac04d8c61009e 0x17410a895e810f)) (q (w 0x1a43e086e50f66 0x17604080630f02 0x1b943d9806b03e5 0x25602e80e30102) (w 0x30844af80d5010d 0x1f0402e80950e46 0x20437284fb00d2 0x17603187810f66))) (q (q (w 0x145c034c4ef13ad 0x1a1426387df0103 0x220c33e82210336 0x1a7416486110c2a) (w 0x35c551408785ce 0x87c173808703b2 0x21e09f805d0a0a 0x1e040438af7009d)) (q (w 0x1d9a031c05d00c6 0x10f458040878e5a 0x86c48c409587a2 0x2d603184348137) (w 0x1cca070c00512bd 0x1b944af82590126 0xf7427a87b3058a 0x80405a87d708d6))))))) (q (q (q (q (q (q (w 0x24c07087de8127 0x303c37240938f02 0x80405a87d7172e 0x39e5b086a681c3) (w 0x1f7c40d84cb0b3a 0x1f5c23582ab01c2 0x24e049895f016a 0x2d4070c5a51679)) (q (w 0xc60941058402 0x12e40a88a9f0692 0x4ee18c8a9e825f 0x41415588430f65) (w 0x80404980b50fae 0x2e5c3eb41058fbe 0x2d1c372413f816a 0x5064af8201027e))) (q (q (w 0xebc065872b0e09 0x5043d982f90126 0x4140d8813f0dca 0x24e05a87d712be) (w 0x1e041008a7d009d 0x24e05a85a50126 0x2d63ef8bf10f65 0x772049c5650125)) (q (w 0x2e9c28a41058e9a 0x50640f8b66827f 0xa320b0c0d31361 0xfcc1ef827d05b6) (w 0x197430c86450592 0x2b9c24f85310cce 0x26a43ef83af1276 0x1f5c21587b309d2)))) (q (q (q (w 0x974065870500c6 0x1fa406987c10cc6 0x5860b087e9168e 0x21144fe8a5b0c11) (w 0x1a1c3478619103e 0x47c15585690d22 0x1584049416d8462 0x494193812a82e7)) (q (w 0x14145ae8b0082fb 0x35c2c141818b2a 0x3720e6c6ed089a 0x1d1c1cc802d02fe) (w 0x119428b82e7098e 0x27410684a30956 0x7340a58181083a 0x2143af89e10e16))) (q (q (w 0x1b34124876b0ada 0x5fe3b480858156 0x26a20c0c0ed1145 0x1d8c09081cd84be) (w 0x30720ecc75511b2 0x76405b41dd8362 0x1d6a0ecc12104be 0x173c27f8a4d02fe)) (q (w 0xb1c55786130ec6 0x14d4340417f8ace 0x2fa40d5819b12ea 0x1ac47285e70392) (w 0x83e0b5875c841b 0x5fe05586cd02fe 0x7bc0fb81830081 0x145c35683a10982))))) (q (q (q (q (w 0x13ec2a28b6d0a92 0xe240cb88da8083 0x13c277875705f2 0x60e0bf82a5055a) (w 0x1d6c28280851065 0x1d8c02787590306 0xc641a487e28307 0x177c27081bd048e)) (q (w 0x229c37680410a56 0x13ec10686130cf6 0x13c05586cd063e 0x83a020c4ff0972) (w 0x1c2c020875b010a 0x1b340ec89a9055e 0x60c27f83eb0546 0x20ca020c0ab02fe))) (q (q (w 0x13c020875f006a 0x21601a820e8083 0x1ac02089330ec1 0x199c2ea8a4c8157) (w 0x1d840558321093e 0x7f45d340ab8082 0x1044a4876082ff 0x1d2c19083568307)) (q (w 0xc7c274818305ea 0x19f42f483e90aa6 0x2ac20e812b0ba2 0x1ac3b6875d05b2) (w 0x35c55180850ebe 0x107421883e90dda 0x1db43ae82d90156 0x1043b0804f010a)))) (q (q (q (w 0xf040ab8a108157 0xcfc356809d071e 0x1d7402b80650686 0x60e28280850eda) (w 0x65e1f4859516b9 0x154c55180231195 0x174c30b88a683b3 0x11c04b812b0dda)) (q (w 0x65c04e87470686 0x13c042876d0eba 0x1d6c04bc1830a0a 0x289204ec2d90156) (w 0x1f4c2a586310b02 0x484027838d09f6 0x1043b083af013a 0x197c47287f48157))) (q (q (w 0xebc04e80ab120e 0x1d7204ec0410ec2 0x2143b6809705ce 0x195a04bc09d0eb6) (w 0x2d6204ec28b0862 0x60e2be80ab8b4a 0x25c366816b10c5 0x104099876082d7)) (q (w 0x7fc05b80850ebe 0x1b34020876102d6 0x1562020c04f012e 0x122027c0bb0172) (w 0xe8c24e40498082 0x1d7401a875e810b 0x1043b4873d0092 0x1061cc81e0806b)))))) (q (q (q (q (q (w 0x3a024c2ab03b9 0x9a204bc1df03a6 0x1afc20240b78562 0x65405cc31716ee) (w 0x2ee25c800d079e 0x612099ca950309 0x2a520b5cbd90182 0x24c3e041d3821a)) (q (w 0x3140c241dd8f9a 0x11419d41e181ae 0x4540c241f780a6 0x10c12941ff823a) (w 0x584372420f808a 0x8f624387c4845f 0xd20e2c1c50f85 0x158c01a423f8822))) (q (q (w 0x130417685288493 0x9a627f84b90d02 0x1a1213dc5ab0f01 0x1bba148c9a90456) (w 0x83430988a701b2 0x13ec4d4821f1166 0x1e0413d82910ee2 0x31c052423f847e)) (q (w 0xa3c329838b14ba 0x12e427f83cf0172 0xa7627f84b90b62 0x20fc3b884d51221) (w 0x16843bb83dd0c82 0xaa611f8b591352 0x1dc427d83af092d 0x12e4459821f036a)))) (q (q (q (w 0x1dd423589a918b2 0x1ddc1548773053a 0x13fc11f8b590b42 0xc1c1988a5c853b) (w 0x13fc25c82e711c6 0x2d6411f85a10eee 0xa72154c2a90ee6 0x1ddc154877109aa)) (q (w 0x8fe5ac823f0b42 0xa7629f81d10dd5 0x1baa154c5650069 0x14a417984c1034e) (w 0x6ec18c83490f92 0x6fc27084df03a2 0x62436b41bb8972 0xae626a87a68563))) (q (q (w 0xafe27f84b90b61 0x2c4a055c4930155 0x14a437542db87b2 0x8c5a985be85c3) (w 0x13fc13b82eb07b6 0x1401a84b90156 0xd413b85be860f 0xc1c0c2815b000a)) (q (w 0x12e427f840b0156 0xc1e123869682b7 0x26a457684e302a2 0x1c4a18bc4ff0972) (w 0x19f42a343199572 0xc641d7849d0cc2 0x90c50c864708c6 0x148462f80090022))))) (q (q (q (q (w 0x262c0e886eb0a2e 0x2bb429583170622 0x1405584ff0972 0xae405643179352) (w 0x2ac13b815b062e 0x13fc2dc823f000a 0x16c40c2415b847e 0x74437585850c9a)) (q (w 0x10ec1e7828f0a7e 0x12e427f80050ada 0x9dc15c86d8862f 0x6d418b80050156) (w 0x2bb4002815b0b72 0x8fc05584ff0972 0x86c1eb8b128157 0x13fc25c843b1496))) (q (q (w 0x16942b1805c82b7 0x8c5a9803516b2 0x1457981f90352 0xfd202ec4ff0d02) (w 0x22435c42b98b42 0x23ac27d80a30113 0x84415c86db0f52 0x21fc0f182051322)) (q (w 0x1484004857707aa 0xa42dc800d0972 0x7e40d4802316a6 0x13fc340800515e6) (w 0x17602e831105ea 0x137c0a883071351 0x13fc25c805d09c6 0x262c0e882e080bb)))) (q (q (q (w 0x25d418880090022 0x12e44d48243048e 0xbc40ff800509fe 0x12e40ff82ef1352) (w 0x1692051c05d09fe 0x220d4c01106ba 0x2a404441f985de 0x1b6c3d4848f09f6)) (q (w 0x1bac0ea857b0b42 0xf5c1b9855903de 0xbcc03c82390c9e 0x20bc01581f9030a) (w 0x2d644d482410352 0x142dc843b001a 0x138452380a300ba 0x13fc26f831105ea))) (q (q (w 0x262c500402b8972 0x1304375815b03a2 0x1e600284ff0972 0x118c044cab70e31) (w 0x2a658e8a190c8e 0xb840a881d11315 0x1e41b980a90b42 0xac2958b590d2e)) (q (w 0x13fc25c805d0146 0xae11f80ab000a 0x142d0824900c5 0x9dc2d2405d96b2) (w 0x16e45ac805d0f86 0x1f5a02ec00509fe 0x7c3e1407980c6 0x2ac015805c8147)))))))) (q (q (q (q (q (q (q (w 0x158c03c402b847e 0x2a62b1806280bb 0x190a055c5610f69 0x114c2c9415b9512) (w 0x100c2a986be8353 0x75618884810e12 0x5ca0f7c21f04bd 0x46454a4173803e)) (q (w 0x8e614485f4840b 0x8fe37b801f0df1 0x1bca099c1ff0265 0x117407184d30bf2) (w 0x90e1d7824180d6 0x1192120c3cf0481 0x15943d242478862 0x82c0228b868513))) (q (q (w 0xac11889750332 0x303c01a41998972 0xb8623e882e8417 0x2a4a177c28b08f5) (w 0x2a0c45f80e30356 0xc1e086818485e3 0x9a2051c0a30f6d 0x13840e881ab1186)) (q (w 0x179c2cc852b037e 0x8c43078613103e 0xb1c01584ff0972 0xa4415586d509f6) (w 0x8c450a89a904be 0x262c0cc425f8056 0x12e40158231037e 0x97c481431789fe)))) (q (q (q (w 0x97e36d8a150db6 0xc660e8853f037d 0xd2190c2ab0055 0x7c3db866305be) (w 0x24327432789fe 0x1bac23185211432 0xc4429581d10b3a 0x12e44ba84e1188e)) (q (w 0x13fc33188bf0356 0xc9c3e1886b0652 0x2bca193c02b1112 0x193c0fc8b1d0a42) (w 0xbc419483111432 0x1672178c4ff0056 0x3ea194c1ab1812 0x22fa195c4ff0cc6))) (q (q (w 0x1f0c17884630652 0x1ffc25c84ff0656 0xc9c160860f103e 0xaf40c180790056) (w 0xe020c1c32104be 0x240078013002a 0x17200ac44f0896 0x193a0c1c183142a)) (q (w 0x60c10542c1860e 0x74c168418384be 0xf3c41e8b230182 0xb04081864e84bf) (w 0xbc60848a328583 0xb42183c0e304e9 0x2e4147882f0162 0x8c41e7883d0b62))))) (q (q (q (q (w 0x2c627f84b90056 0xac118821f0399 0x19e440f88aa8173 0xac36a84fb152e) (w 0x60c57f852b0db2 0xa3c148848a851f 0x82a05cc0b9006a 0x2e605c820b8ac6)) (q (w 0x122a147c9b913a1 0xac11884ff0176 0x124c07040b98172 0x289205dc57d0306) (w 0x152436286830516 0x2bfc05c852b0186 0x1b5427d8183075e 0x2e6124820b0176))) (q (q (w 0x37a05dc6590da9 0xb6427d813d00ae 0x23ac0cd821105ea 0x14fc0a88af30daa) (w 0x148447189090166 0x13fc25c84930692 0x2e4372818315fe 0x2b441f82f28167)) (q (w 0x2e4372802b0462 0x37c17380ba81bf 0x14ac01582ab0062 0x2b2018c18315fe) (w 0x196436a883f1196 0x12e415582310062 0xac05c86e509fe 0x2cc0c18aff0a56)))) (q (q (q (w 0x29c08280ac8063 0x54432c86d5107e 0xaf411883510a7e 0xac27f84b90556) (w 0x1a040c18aff0a56 0x1b940188af30a46 0xcf405d40df8172 0xe4c6238a9f008a)) (q (w 0x37c53a853b072e 0x2bfc29580b30062 0x60c11884b909fe 0x1962018c02b0556) (w 0x14ac01581830556 0x11ac18087a68167 0x13fc54f800314e6 0x2ae405987130972))) (q (q (w 0xac15582bd0462 0xe5c1cd852b0306 0x2efa059c18315fe 0x1c1e7858906ee) (w 0x60c24980b1105e 0x2d6427f84b9057a 0x1f04290829c800f 0x2e433180070832)) (q (w 0x13fc25c80b30062 0x2b7a003c18315fe 0x14ac15587b501ce 0x2c6015818315fe) (w 0x3c05886630149 0x8c4003813b0006 0x12e405980310056 0x198c14e400789fe)))))) (q (q (q (q (q (w 0xaa2052c4ff0972 0x1c27f80310cc6 0x2a9c0da8380800f 0x2c447185a48163) (w 0x20fc5ac8199072e 0xac11884b915fe 0x140c05c81830926 0xc400385030cc6)) (q (w 0xb9c0da87c8800f 0x118c53940b1869a 0x13c29582ab112e 0x162401582310aee) (w 0x77459e8351014a 0x12e427f86630162 0x2bfc01880b9000e 0xb41ed404f8306))) (q (q (w 0xc3c02783d905aa 0x12e400382bd0332 0x13e0c18aff09fe 0xf440ed821d1625) (w 0x8c42bb8c5f0a7e 0x12e41a683510056 0x2d6433185a509fe 0x60c57f80310926)) (q (w 0x13c09d80030016 0x1c1a884b909fe 0x872027c02b0462 0x16240ed825f18c6) (w 0xaf405280110a7e 0x12e4003834d06a2 0x8c441f818315fe 0x2d6427f86630056)))) (q (q (q (w 0x2d642d28031009e 0x1be2003c1830926 0x8c441f401188b2 0x85c16d40318056) (w 0x14ec1c081850aee 0x310c18b88e3014e 0x28c28184b915fe 0x106c59e85a10062)) (q (w 0x1c302802a809f 0xc60188035009e 0x8d2027c0f31579 0x13e02780a58556) (w 0x233a053c28b08a1 0x2c61df83b912da 0xc2059c00910c9 0x1cca018c0350522))) (q (q (w 0x16142d240b988d6 0x8941158b130982 0x2ee25c85730ada 0x2ec1f2822b0d01) (w 0x9a205dc4ff0ae6 0x14c17281d10456 0x3406384b9032a 0x37e27f8b9f1352)) (q (w 0x292053c0a70df1 0x13a053c0a701e6 0x6ac25780a702ee 0x25d45bb83930a56) (w 0x1e406f81510bbe 0x13fc0ca8b7f173e 0x31c003802b0972 0x13e05d800d0926))))) (q (q (q (q (w 0xd205dc28b0df1 0x76c206404f809e 0x2e2410b81bf1626 0x12e40158231030a) (w 0x29c01540df89fe 0x12e45da852b000e 0x1e5c17281ab09fe 0xf84417870901be)) (q (w 0x12e427f82bf0f92 0x1e42268449087a 0xdea053c4930896 0x88c58940df801e) (w 0x162457984c107c2 0x169427f84b90b0e 0x13c4d480a716b2 0x37a027c0350062))) (q (q (w 0x28fc60940138026 0x772053c4b90376 0x38602780df8ac2 0x1c07084d50f6d) (w 0x13c0ee83ef009e 0x2e5c3d340e18062 0x39c26a800681cf 0xac00380e10146)) (q (w 0x1bda070c031009e 0x118c38a86b50d7a 0x137409c82ef014e 0x1ed415580f312c6) (w 0xc40158231000e 0x3840278b9f03ba 0x2e7c06f40a789fe 0x13fc07080a7009e)))) (q (q (q (w 0x3845cf81dd07de 0x29e27f804f0062 0x37e0d381f90d01 0x2c4c4578145037d) (w 0x6145c1821707ae 0x754006835d01be 0x12e45bf802b0462 0x15ec0ed81be81c3)) (q (w 0x85c1a68b13028a 0x4bc25c81851826 0x14a2073c02b0462 0x37c260834d0632) (w 0x3841fd80e7034e 0x169409781d516fe 0x15b401582310972 0xc402784ff014e))) (q (q (w 0x28a458f40a7806a 0x38651c896f01bf 0x173c422846f141a 0x184c30b8a730ffe) (w 0x282c163852b0c1e 0x1e943d482ab15fe 0x8c4003811f0f5a 0x8344a940e78056)) (q (w 0x1684073800709f6 0xaac018804f0ada 0xc627f80a70056 0x4a007c00f0165) (w 0x4a027c44708b6 0x732053c44308aa 0x1c090802b0462 0x4a003c031043e))))))) (q (q (q (q (q (q (w 0x1fbc611402b877e 0x44c1ff40319686 0x16845c640b387ae 0x1d9c244836e81cf) (w 0x15dc2218336820b 0x4be41783e88227 0x20f209ccb4b0069 0x4f6053813b905e)) (q (w 0xbc2093c061024d 0xc144294145860a 0x60e173820882a3 0xd206cc0d90069) (w 0xabc51840cb8196 0x256401a41999742 0x6d64bc8034834f 0x1a4430c8c67058d))) (q (q (w 0xd20ddc68d0cfa 0x1fc401a41bf84ba 0x75612c8034839b 0x372069c0d30069) (w 0x35401a40dd843e 0x31e063803481ab 0xd20edc2290069 0x8ac01a40db81b6)) (q (w 0x7e612b803483bb 0xd2104c2150069 0x87c13241a38346 0x83649580348417) (w 0xd2108c9510069 0xa6c01a42158cc6 0x8764e48034842f 0xd2061c0c30069)))) (q (q (q (w 0xa6401a41918322 0x89611680348447 0xd2114c21f1545 0x2d3c01a422b8e9a) (w 0x33e0678034845b 0x9aa11ac21f04ed 0x87c07d4249843e 0x95e10f878881f7)) (q (w 0xd212cc21f0a4d 0x87c40b425d94fa 0x99610f826c84bf 0xa20fac21f03e9) (w 0x111401a4029843e 0x6560ca803484d3 0xea07ec0fd0069 0x7a401a403b843e))) (q (q (w 0x64e0c9803483d3 0xd2135c21f0669 0x8dc01a4005800a 0x5860b08034846f) (w 0x7620cbc21f032d 0x16dc01a41d9843e 0x8be117803484db 0x60a01ac3710069)) (q (w 0x1c3dc4183843e 0x19a4197421f8f7e 0x44431f42778392 0x18640ad4291822e) (w 0xa660a3863e82b7 0x51e12881470381 0xa6e10f801f0f89 0x652015c3b90055))))) (q (q (q (q (w 0x12e42808339061e 0x11c1154195818e 0x952023c3390686 0x8ea14ec5630412) (w 0x8ee07981b11776 0xa74154c2a3155d 0x1f743e5823b0efe 0x11c37184e9032a)) (q (w 0x1efc17380950056 0xa763a785630ac2 0xaf606380db0f3d 0x1ec215fc46b1749) (w 0x9fc11c42d1949a 0x9fe0218af48473 0x36c3cf830d0676 0xdb43f48563018e))) (q (q (w 0xf9c3e587b11722 0x15c4008ac085ab 0x1c841c8833b01d6 0xb5450f86d30ece) (w 0x1f2c3d8874f07ce 0x7e40e642d58812 0xb1c14182a3039b 0x7d426242d98592)) (q (w 0x7d61f4855301a2 0xb6e3cf80d70e05 0x15aa172cb2304bd 0x61c00942f38abe) (w 0x2354224843d079e 0x1f341308780861f 0xc5e3e087d70e46 0x20ba049c01f0125)))) (q (q (q (w 0xf3c5eb827506ba 0xc8621486508633 0x1f32193c28314f1 0x4614282830022) (w 0x72194c19b0c69 0xb9c28284c70b12 0x442b683290f6a 0x1ed428282e7032e)) (q (w 0xd20cbc7a70023 0x1f3201ac0d10b7e 0xa0c14286f90352 0xc01a41a984f2) (w 0x1c15987c4806b 0xcae5f183298eea 0x2ee14280cb0175 0x1c5c10d817b0531))) (q (q (w 0xa8c157824f04a6 0x91412d80bb115a 0x13bc29680490eea 0x1f1419585a10f9a) (w 0xd63e58035000e 0x1f2c00387fd0f89 0x231205dc0350f86 0xb143d342458362)) (q (w 0x12c31f42858f96 0x1be423180c9004e 0x94c16c89470432 0x186440f824f0136) (w 0x41c34186790546 0x14b438b85490fd6 0x1f1414280bb075e 0x96c01a87c3000e)))))) (q (q (q (q (q (w 0x2aa43ba40278f96 0x1f2c00387c5004e 0x1f2c00387c509de 0x23241f9803c804f) (w 0x15743da40358586 0x12e01380d3007b 0x1d419d830902c5 0x26e17380c1001a)) (q (w 0xf8c01d852105e5 0x141404d800f01a6 0xf442a982e70686 0x26e060800d00ea) (w 0x15aa05dc36d08c1 0x2c405d81830a0a 0x3406083d10136 0xe3c00440c9819a))) (q (q (w 0x58e21188468013 0x22064c55f0191 0x154c19f822911c6 0x60e0fa85908013) (w 0x14b42358a990a91 0x7d601387d50fba 0x153c0c1841d0abe 0xafc33c4183879e)) (q (w 0x9c3ea87dd0a96 0x14040c185170abe 0x32400484e90a0a 0xe8403a83cf05ce) (w 0xf44006809b0162 0x4a004c0d30182 0x254224896d1436 0x6140388b0105ce)))) (q (q (q (w 0x1d600480d10182 0x295204dc3bb1435 0x102405d40b18a02 0x544201833b014e) (w 0x2ee038810d061a 0x15aa064c55f01a5 0x1b42b541519656 0x1b6098816902a2)) (q (w 0x1b44c385a902a1 0x29c0098409081e 0x34c1c78051009a 0x344060818500ea) (w 0x2c041b680c9019a 0x29c2b5404d8012 0x13a428281f480db 0x10741d0804d067e))) (q (q (w 0x2ec06480710162 0x344060818500ea 0xb9c00480cd1602 0x1414184806c809b) (w 0x32402683430676 0x34c060818500e2 0x2458080d105ce 0x13622581c48013)) (q (w 0x3a036c55b0fad 0x1b2007c3d307a2 0x1440a9406d838a 0x1d6037809a80e3) (w 0x48a05dc4590ad5 0x1f7407981b111f6 0x76412885010efe 0x155c02180450416))))) (q (q (q (q (w 0x23541f481e10f96 0x1b8c02b82e70176 0x152a05dc0d90012 0x185c46840c98ce6) (w 0x1c0c02b812b0ba6 0x54600486e30176 0x54e30985cf1685 0x17440a685c70131)) (q (w 0x54c164812b0062 0x31c3cf414d876a 0x534360807300de 0x1b8c05d870300ae) (w 0x1fa2037c1510012 0x2402b844b053a 0x1ce03787d5061e 0x53630a867d00d1))) (q (q (w 0xa8c26282c70a2e 0x154c44a825503ba 0x1dfc10480731602 0x1143ee84e90476) (w 0x6140ca80470086 0xb9c006802101ba 0x2ec02b80090dc6 0xc3c3e580950056)) (q (w 0x15aa010c06f0faa 0x8406383d310f2 0x8603787d505ce 0x15e06d80c70309) (w 0xcec11383090579 0x8417380950056 0x1ce0d880a480df 0x307c052c77f01e6)))) (q (q (q (w 0x2c0406d87dd0aae 0x31c3e5833b032a 0x254187802b00de 0x2437182e7001a) (w 0x204c3bf40bb8042 0x14402983e9112a 0x1b8c46a87cb05ce 0x3411582f50012)) (q (w 0x22d428c835880a3 0xa2c123809d122e 0x167c02f87e90862 0x1e740cd84bd14a6) (w 0x14e27487d50fc2 0x14e029820d0149 0x1dfa052c1d7027d 0x245c07180f3043a))) (q (q (w 0x27413c87e9042e 0xe8438187dd00a6 0xcfc19d80d90a02 0x3446a87cb00a2) (w 0x8400486e305ce 0xf8c028c0bb0faa 0x3a42e7817e80a7 0x22d448b86130a32)) (q (w 0x1fa414588a7048e 0x1e7c360809b014e 0x36c06380310e06 0x1f843ce82e701b2) (w 0x107405d87d50042 0x26e00486e300a2 0x215c0718aad0e41 0x1dfc16a81b10806))))))))) (q (q (q (q (q (q (q (q (w 0xc340588a6b0fba 0xc7c04d87cb00ae 0x8400486e305ce 0x1e7a028c05300a2) (w 0x180406380db0a82 0x364232870280a7 0x8417380530fd2 0x2272029c517083a)) (q (w 0x1ff4390409b8546 0x14c0ee84c68163 0x1f52029c05105ce 0x14043ee841d179a) (w 0xff2029c06f00a6 0xc34535877f05aa 0x14c3e583cf00ae 0x14e00486e3063e))) (q (q (w 0x229c3f480810b3d 0x17442e9867d0c2e 0x9f4408406f8926 0x17ac1f982c90342) (w 0x292040c4ef0c2e 0x16cc2ed8081108a 0x4940be80e903fa 0xcc3ee806f1472)) (q (w 0x76c381879f0d0a 0x36406d80c703ba 0x1b8c02887e10f3a 0x14c46a87cb0012) (w 0x229c04d807080df 0x3c29087e904c6 0xc243ee8703098a 0x154c06c81dd0456)))) (q (q (q (w 0x2c0419d81950aae 0x1bc3ea80950056 0xb9c006805100a6 0x15aa028c0210012) (w 0xb2201dc03b0a42 0x145c1418053829a 0x61416d802d098a 0xf4c01d800f0612)) (q (w 0xcec0288b010aa6 0xac1a185010fba 0xb9c01087d5012a 0xb6225856a801f) (w 0x3e02887d5001e 0x238201dc56b00a1 0x294a037c46905fa 0x13bc038c05f033e))) (q (q (w 0xec02882350fba 0x1992040c0090dc6 0x180422c830504be 0x5c04087cb11aa) (w 0x144010800905ce 0x282409140818076 0x14b403280e30a92 0xe443ee86c10806)) (q (w 0x13a428083a10776 0x1804182833f0676 0x2437182e711aa 0x3a04dc03b0042) (w 0x1b8c04d87cb0172 0x4a052c0e30012 0x99c36040bb8776 0xa5c492877f03a2))))) (q (q (q (q (w 0x342d3846b0b76 0x8d43ee800f0926 0x1b8c028809b0f96 0x116432d80a50012) (w 0x1f7400780b10076 0x26c3e5803b046a 0x1c0a052c00900a2 0x183c02880a511a2)) (q (w 0x1f2c364800e814b 0x185a058c0a50136 0x14b432183f707f2 0x7b42d9846b0247) (w 0x207c05880f101d2 0x2043f0879d014a 0x1f2c11a87dd001e 0x1b8c01d80510136))) (q (q (w 0x1f8409140a58012 0x1cfc2d985b5103e 0x1fe4165879d0102 0xec02882350fba) (w 0x26c3e580a508c6 0x20600486e3001e 0x202c10184070025 0x2c62be83dd0296)) (q (w 0xa403485a70b85 0x2c40ba808d0142 0xf340be85150e06 0x107436083a1074e) (w 0x12645078925093a 0x2042e5865b0cf2 0x8d43ee80a508c6 0x124c01d809b0f96)))) (q (q (q (w 0x1f840108051001e 0x24173879d0dc6 0x864278c2a801f 0x85c0f181a30421) (w 0x1c7a014c1d5043a 0x77c18d403b855a 0x3bc1f8408192f6 0x2362a783fd095a)) (q (w 0x24a04dc3ad1511 0xd4404040a18ac6 0x207c15d4081800e 0x2c62828214814b) (w 0x2b1a00ac43f0029 0x288a077c6d3000e 0x28e43704123911e 0x4740db8c24829b))) (q (q (w 0x5463fb8772823b 0x13240038c41043d 0x5a62ae877282a7 0x159410f417d8efe) (w 0x60e2b0821e82ff 0x1f720cac3130f7d 0x17920d0c7cb11b6 0x63407241a380be)) (q (w 0x4ac09288c100c2 0x280a030c5d3108a 0xebc03586591242 0x125c0ad868281cb) (w 0x261c3d341258a92 0x1f14277852d01ca 0x159c01386d9000e 0x1e9c2b2801081cb)))))) (q (q (q (q (q (w 0x14b42778ae7075e 0x65a008c0070f8a 0x14b42778497075e 0x56e00387c50aca) (w 0xd8c47287f5032d 0x12542a481250cf6 0x1f1c008856502b6 0x9c36c84ef0f16)) (q (w 0x1c3e2852d0ace 0x1742008c0e503aa 0x246c09584cd12b6 0x396277806b1292) (w 0x1f14138827900a5 0x1ed400887c3000e 0x97c12a40538aca 0x24a40ac82a30356))) (q (q (w 0x179c3d387510b32 0x2c8c5808259103e 0x15dc30786130a5a 0x162c39282c90a9e) (w 0x14c28b81a91612 0x13bc2b287b50896 0x9c36c80070f8a 0x443e185a10ace)) (q (w 0x1f0c2d0825c80a7 0x4619480530022 0x8b201ec03d0f95 0x15840b04053821e) (w 0xebc4248b20824b 0x1ea41bc86b882b7 0x40c36841618f9e 0x243b84103800e)))) (q (q (q (w 0x3be31080ee831b 0xf3c5c881130ecd 0x2f7c1644113861a 0xd8414641979192) (w 0x6de00387c48353 0x71627684f70fb9 0x4920ecc55b0dc5 0x1f52051c7b70146)) (q (w 0x2f643d441258aba 0x2d7c1fe84210226 0x15743d24113879e 0x1dd4000864083bb) (w 0x7f62ae877e83eb 0x82e1f4845901b9 0xa42106c48916d1 0x8f414d42158236))) (q (q (w 0x86600386d0842f 0xb02113c007185d 0x13bc5e5422d801a 0x91e00683c68477) (w 0x21a2129c4f30091 0x1c3ec4255876a 0x15943df425d8fc2 0x167c1d78c1084c7)) (q (w 0x35c3df42858faa 0x1ed424187148523 0x179c39481b28533 0xa8403582f911ae) (w 0x43d241b391ca 0xa7605e81848537 0xf3c57a827502a9 0x4d4440829c82ab))))) (q (q (q (q (w 0x61214ec9a7021e 0x10a41c9828f004a 0xc2c32885010972 0x5560878154851f) (w 0x9fa150cadd15e9 0x6ac53d427f861a 0x207c4a383b708c6 0x5ba15dc52d1126)) (q (w 0xa3a0b7c4030082 0x2c340c2418f831e 0xa8c12542bd983e 0x75408d81a70576) (w 0x15a125c26d09d2 0xf3c15042bf94d6 0x93c10381c08543 0x45610d8115082e))) (q (q (w 0x81e00481730f6d 0x40608581010309 0x28e1f580d30145 0x1f3c17c84f500ed) (w 0x67457e4077800e 0x158c051410b83ca 0x15241d58672833b 0x86e29684f500d2)) (q (w 0x14b44498a3b17cd 0x19e4085821a849f 0x1c64083824f0bc6 0x236c1c4847908e6) (w 0x1dc3bb825b033a 0x1ea427a82f90146 0x1e3c00387cf040e 0xfac03640778e82)))) (q (q (q (w 0x1662036c0770faa 0x3fa03bc2ad0a72 0x22b202fc05f033e 0x18440a640a38f5e) (w 0x1c042fd88830ba6 0x13bc02f85b30146 0xb9c11483e880bf 0x1b43e140a38a0a)) (q (w 0xf0c1de801281ff 0x3fe07f86da8217 0x7320a6c3ad0519 0x3440c2419d821e) (w 0x1b945c886d481a3 0x81e08d86c6839b 0x81a114c3af14bd 0x14b45424207821e))) (q (q (w 0x199c3388384849f 0x148421288e28583 0x19c1d88a6c8597 0x196a033c7b10d82) (w 0xe8c237849d014a 0x14b43f587b0814b 0x186432142d58fba 0x10e4160862705b3)) (q (w 0x23941af42db8406 0x150c22b867b05ea 0xb6c1ad8367143e 0x1dfc16a82af0e42) (w 0x52c3ee87ed0a5a 0x1efc1e7879d0fc2 0x1b5216ac7b1075e 0x185a16dc6dd09da))))))) (q (q (q (q (q (q (w 0x217a030cb5500c2 0x1ec2075c28301d6 0xbf60e282f3801e 0xf3c06081d30309) (w 0x9ac46a82a0860b 0x7ac5aa425f84be 0x22140c241eb8506 0xf3c377870d018a)) (q (w 0x1bf406686dc84d7 0xc4e24487108617 0x80e10183a3053d 0xd8c1d484fb11cd) (w 0xa5c0dc877e8637 0x12e42d3815b09ce 0x343d887dd0926 0x101c247839b0622))) (q (q (w 0x124c0af831b0406 0x1c0c1ee879d0fc2 0x158c3f484630fba 0x56e3d8806b083a) (w 0x2bd20afc84d0f61 0x5741f48205015e 0x9e4033817500fe 0x287c14889c502be)) (q (w 0xf3c1ee815b0e42 0x107423187dd0e06 0xa7a033c00f001a 0x28d43d8807f875e) (w 0x782057c7dd00ce 0x19c057872116f2 0x19e38183cf0fba 0x2be03387fb0f61)))) (q (q (q (w 0x13d4057846705a9 0x1c0c1ee85630f62 0x19e00780670992 0x293a057c28308d9) (w 0xf3c09080af05ca 0x3943d840af8296 0x19c05787dd001e 0x19ca033c263083a)) (q (w 0x71c2a585490a5e 0x184430a88830cfa 0x13d414183af0592 0x3c3d8879d015f) (w 0x108c3ee80cd0e06 0x2c8c3818305085e 0x10743df83cf019a 0x19e03386e30ac6))) (q (q (w 0x19e03383dd04c5 0x9e4330867d0509 0x13ec249884d093a 0x1c04064415b875e) (w 0x184430a88830cfa 0x19f429785488193 0x32627786150192 0xc2c10983130e35)) (q (w 0x5c441e8463132a 0x57600683af000e 0x5fa0afc25b0539 0x1c20e87ab02ba) (w 0x23540bf417580ce 0x4a0bac41d02ea 0x3446e880b020a 0x39446a87b2820b))))) (q (q (q (q (w 0x5fe3e080cd0dca 0xc4c38980e50d8d 0x29ac13541b98ffa 0xf3c15987fd0372) (w 0x20f459180cd03c2 0x10740a583cf02e2 0xda403d41b9801a 0x14dc04c85c5033e)) (q (w 0x17b42e485fd0c86 0xed45c986830c32 0x1e9408286b500ca 0x1c54158811b01ca) (w 0x13bc1598ab90ee6 0x5fc0dc87bb136e 0x196003841d0296 0x1b9c203842f015d))) (q (q (w 0x1ff4189882f0e26 0x484041883d02e2 0x43457a830d04ea 0xf3c59180c1030a) (w 0x2c8c12f800d083a 0x1ee20e8007079e 0xec30681c710e1 0x207c44183a7092a)) (q (w 0xb2430786110192 0x1bdc21784230506 0x1ec3dd8787136e 0x19c003856300ca) (w 0x43c0af403b82ea 0xee2b2803a80cb 0x1c1e78b2304bd 0x1ee04887ce80cf)))) (q (q (q (w 0x7bc09e83951619 0x2462b6857104e6 0x1684189852d0111 0x784048808988c6) (w 0x1c03d8171107a 0x301c0cb4099801a 0x1e941d989b70a92 0x16840a787430d6a)) (q (w 0x2643dd87b709de 0x1dca04cc00700f6 0x334057c1890566 0x1954003807b0132) (w 0xec20e857d068a 0x26601d805d0296 0x1df2064c69f128d 0x96c03282bb12fa))) (q (q (w 0x52c1598777021e 0x159404c406589de 0x1a0c1ce858e8133 0xe840158549011a) (w 0x2c08a408d895a 0xabc386400b800e 0x30aa082c8ad00fa 0x183c2318299103e)) (q (w 0xfac4db82c9011a 0xa0c15c85a1000e 0x2e7c27480670dee 0x1e4033821f0f6e) (w 0x4561be8714821b 0x1594086c5630219 0x26604c803b083a 0x1f3c18989d30e31)))))) (q (q (q (q (q (w 0x20f423182df000e 0x53e00687b702e2 0x4ea0afc2b30ddd 0x2b442d088190572) (w 0x5d6159821e8277 0x484568813b1172 0xb820a7c14f00ba 0x53a0bfc83d0902)) (q (w 0xec20e80990aca 0xaac2198a788133 0x2d7c3bf80e308c6 0x6140998627152a) (w 0x15f45ec80c5068a 0x1efc1e7814b0fc2 0x31601d80990faa 0x4ce5ec81ff0631))) (q (q (w 0x1f7409982b30efd 0xec3ea87bf018a 0x31604c856b0132 0x53e163897305a1) (w 0x922062c5650189 0x664390419792e2 0x1c0c14184630906 0x2d1413282628333)) (q (w 0x3ae39080eb0efe 0x23c43bf82450fb9 0x98c381826504c2 0x66438186e301d6) (w 0xec3ea80c501d7 0x66604c856b0132 0x11f4240808f04c5 0x1dfc03e87dc811f)))) (q (q (q (w 0xf3c0b58b6b03a6 0x1c0c04782830f7e 0x664062808f8aca 0x15ac01d80990faa) (w 0x18b413b403b8132 0x145c4c640998bd2 0xd0c17a8023098e 0x226a011c2eb004a)) (q (w 0x15244bd867905ea 0x141401183a10056 0x3160078262804b 0x5ae3d8806b0a11) (w 0xec37187d5001e 0xd74009419984c6 0x340f141b99052 0x74e006834e838f))) (q (q (w 0x8aa0f1c00d0ecd 0x344464203801a 0x8ae006891e840b 0xc02122c00d04cd) (w 0x340a14249801a 0x5c600681708287 0x117a12fc00d183d 0x340434263801a)) (q (w 0x11e0068046810f 0x21d2014c00d0051 0x340894265801a 0x3600682bc8227) (w 0x3ae2b580eb0331 0xf3c0bf8b5f03c1 0x15940cc84530f7e 0x4ba075c56b01d6))))) (q (q (q (q (w 0xf3c13a8647014e 0x66615d8678825f 0x1fa43df8109025d 0x84c2b185650e42) (w 0x99e3ea870301d6 0x99c2b1808f0fd1 0x6642a4408f81d6 0x11c401041998a5a)) (q (w 0x99e06687be8043 0x23e2b2808f01d6 0x3ae07c80f50b5d 0x144a04cc52b0131) (w 0x1e9400389b710f6 0x8ec0d788f681eb 0x3d62b280f481f3 0x1ee20e4c1af0391))) (q (q (w 0x8ee003856501ca 0x4ba135c5630fbd 0x90a08cc1e10232 0x90411d41e1879e) (w 0x8ee003887b075e 0x1b3c3638207025d 0x1c36e82b30042 0x8ec45b823b075e)) (q (w 0x3d6047803b01ea 0x1224336824d05fd 0x19c37480a70c06 0x1c4c097811901c6) (w 0x14b436a887b025a 0x3d404780070f56 0x1c4c08d812e80cf 0x1eac03387710ffa)))) (q (q (q (w 0xa2404780f5000e 0xbe07a802f01ea 0x38c08d81f30e31 0x244044820a80cf) (w 0x259410c82a10006 0x1f3c159877700ce 0x50a001c3cf000e 0x19e5ec844b02fe)) (q (w 0x112400940038006 0x172044c48102fe 0x1ac047802f0006 0x5c4225805c8007) (w 0x1b6c04086db0112 0xe047802f0006 0x1c048c5650f71 0x118c55b829881eb))) (q (q (w 0x1c1f58693011a 0x224c08a408d8b42 0x183c15182af0902 0x4341648325002a) (w 0x1594046814b0506 0x3d40f7852d011e 0x1c43d808f15a2 0xbc00188b10102)) (q (w 0x23c017805d011e 0x9841a087128007 0x1eac3d482b30ee2 0xbc0018289000e) (w 0x6243b94003811e 0x29c1838326802b 0x1c066815d0dfa 0x1c155826b079e)))))))) (q (q (q (q (q (q (w 0x2cdc4b2402f8566 0x1c3433c8109103e 0x1c3bc80210452 0x12ec2c84021875e) (w 0x29c2a8819702ae 0x260c066812f027a 0x55457a82750b4a 0x96c34a85b917c6)) (q (w 0xf3c0178021021e 0x3d2010c00710f6 0x52017c0210566 0x84017808d8aca) (w 0x96c15d88cc8043 0x1bec3bb8283021e 0x843e780650566 0x4ea010c00710f6))) (q (q (w 0x244017c0a90896 0x23c00182b3000e 0x194017808c80cb 0xec04780030042) (w 0xee1418b548043 0x5e457089a70c71 0x1963fe894f0e26 0x1943d4802f0511)) (q (w 0x1dc4087825b0332 0x1eac43d81030566 0x23c0018021000e 0x78c1c882fe8007) (w 0x235419880a7048e 0x861e78a1d05ce 0x7bc4c3402f9162 0x23629681a480cb)))) (q (q (q (w 0xa042a4814d0a89 0xab4046860f0cf2 0x13bc19282a3054a 0x15943fe87150a5a) (w 0x169401080f50afa 0x1942498b2b0a0a 0xba010c08f0006 0x1742828b2b0b42)) (q (w 0x8604780030042 0x19c2017c00901e9 0x100417a84cf144a 0x62c00988e30aa6) (w 0x1ff43868109028a 0x141416282b318b2 0x13c165406589de 0x1c340a2818b0026))) (q (q (w 0x9e415984b30ffa 0xb1424985a500ca 0x1dda027c5051656 0x13c03c87430566) (w 0x840178563058a 0x1c32001c08f0006 0x84c37e40218ffa 0xb64338402f8e36)) (q (w 0xc3e587e105a6 0x1ec446d84770c66 0x1f2c3f482350fba 0x13e3ce87e10006) (w 0x247433c8bb30a0d 0x133c1d5866f1126 0xbf417c852d009e 0x8d43ee87b1013e))))) (q (q (q (q (w 0x13e00187cb0fd2 0x13c001800f013d 0x236c179400f8fd2 0x27c3ee800f08e6) (w 0xc3e587e9046a 0xe9c437400f8ac6 0x1ac0c0404f80de 0x1be2e082c880cb)) (q (w 0x7aa01dc8490075 0xa0c426408d88d6 0x11640ad408f88d6 0x27c3d887cb08d6) (w 0x23c38185630fd2 0x24600187cb0f62 0x24204fc0c101a1 0x30041e44091818a))) (q (q (w 0x112c25b87510c96 0x1c840bd80590ad6 0xc3e587030d32 0x2a600780910faa) (w 0x71405fc52d017d 0x112c07d87dd0342 0x2843df80a90b46 0x1a64390817b0f62)) (q (w 0x3c00187cb0e06 0x2b12054c0910faa 0x16602c84b70ea2 0x1f2c05480a104cd) (w 0x286001877f001e 0x1f2c0bd862f0e41 0x2443ea800f0006 0x1f7405f81a08153)))) (q (q (q (w 0x1f5427d87cb01f6 0xc14180a90122 0xa8c40140bf8f62 0x29dc04f83e9037a) (w 0x12c402c84630342 0x1f5405080bf0b46 0xa0c054800f0122 0xb43d887bf0006)) (q (w 0xb63df80910faa 0x16600189f50f95 0x16439081070059 0x1c0a016c0a1001e) (w 0x1efc007802d019a 0x1bd2007c0c50aca 0x1aca016c6fd17e2 0x1adc35d86b917e2))) (q (q (w 0x1b745f886d480b3 0x145400c850e8123 0x172c32d82210256 0x3245fd8ba51106) (w 0x11ac39980e90506 0x23c3c187ad0f56 0xb40038091000e 0x3c0018011000e)) (q (w 0x1ea463286fa8033 0x66001801901fe 0x3c00385630169 0x174047c003003a) (w 0x16200cc00f0032 0x2fc4017817904aa 0x1c016828308d6 0x64001802700da)))))) (q (q (q (q (q (w 0x16e43b8402f801e 0x253c616803b09d2 0x1c4c296817900b2 0x11ac109802f0f56) (w 0x3c003806d005a 0xbe0018019004e 0xc013846b1099 0x3c003802d0506)) (q (w 0x9a01dc003004e 0x273202cc003011a 0x26ac04f820f0546 0x1c4c02c877104b6) (w 0x1eac3d2846b0426 0xb4141801f0076 0x3c0038003004e 0x64013806d011e))) (q (q (w 0x7200cc003005e 0x7600780030022 0x37200fc19f0345 0xb9c00b83e907a6) (w 0x47c02786370b5e 0x1c3bc877b0242 0x108c20e80930ee6 0x109c0788837085e)) (q (w 0x258c3bc852d0e66 0x95a017c00f000e 0x1c00182170012 0x3c00387df001e) (w 0xaac4e58b548077 0xbc01d82830a5a 0xee00c801d08d6 0x1dcc027c18d0d9d)))) (q (q (q (w 0x24c18f802f0076 0xbe00c801d08d6 0x3a40f685af027d 0x281416781d701e2) (w 0x2114110812b0386 0x1fe444185cf0cfa 0x184430986150c2e 0x7c16489170c1e)) (q (w 0x2436e401f8506 0x183c40f846b128e 0xac414180070592 0xbc0078093003e) (w 0x762b1801d0032 0x17c21980710b65 0x13bc05c842701e2 0x1bfc378801f88d6))) (q (q (w 0x1bda017c0070dfa 0xc37c80930012 0x3c01785630d8a 0x7400186f90032) (w 0x3a4078805e8013 0x1f3c3e8878f122e 0x3fc3e18283000e 0x2437d800f0006)) (q (w 0x6601386d88013 0x3c001801100b9 0x315c034401d8926 0xdfc013c52d0a9a) (w 0xb5c3d2827304b2 0x1c0463087830f56 0x185440f88830cfa 0x21ec164860f0c22))))) (w 0x1c03c80930b42 0x3c09082830926 0x760048563003a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,14429388853),(2,15503646772),(3,2040039),(4,123155772276789),(5,1121514517064769683),(6,64987621946024667106132100),(7,16643981365),(8,139104932773974),(9,14631420108),(10,1121512865716142134),(12,117655797940248),(13,7181353014),(14,7379400256999945117721),(15,32040334685963854337712153),(16,819742000513032246),(17,70125372288479805313974375),(18,616562149574477948135955824743),(19,7748791629944389936569607359316012),(20,9335173999871111905332),(21,123709689569481),(22,8486403079600285081628),(24,53332488167441),(26,792313664997628419433094938653),(27,544992735355396121),(28,126454038192152),(30,136353804877910),(31,1013428126947205273),(32,126457260597391),(35,8560248631284561641524),(36,60480119693367),(37,117658012532788),(38,9335047914476721348704),(39,959366781020323864),(40,1117009819066105908),(41,968374536943902772),(42,7139670653093635900641845482405892),(43,14295285812),(45,423386198627786759),(48,262472607473148178362142007321),(49,138555177050236),(50,391853303782432793),(51,139103322169557),(52,24696946791),(55,59380607877180),(57,6912663574),(58,932355636938809479),(59,25636429871),(60,138555176222816),(61,1139537160098857056),(62,6912704567),(63,6510157855),(64,1121520016971981000),(65,548888),(66,1585320401457242185),(67,557140121105158536195325821085),(68,1013432526336352469),(69,468395253645361169),(73,8322211925),(74,123709756711113),(75,1013428127752880263),(76,1052318857197084256554424279048),(77,14942340134597928034370),(78,68725986951197),(81,9187469457736856535093),(82,56631359037513),(83,139103053717710),(85,117661972275286),(86,1139528367697231896),(87,1121512865716297812),(88,136902687793204),(89,122060220391571),(91,1878034033922203674),(93,981899631423725713),(97,10537295924),(99,14295392308),(101,10537345076),(103,10268745780),(105,14295441460),(106,10537181236),(108,14295474228),(109,14295277620),(111,58488181990141857073435361134482866180),(112,479164097754709434170648748361524084678674),(114,56631358988313),(115,9335174021314205966493),(117,14647012062339440762884),(119,68010121093121211617968230),(123,56629010030614),(124,468430991464456200),(126,9335070434673411792948),(127,123159664394264),(128,100615582834820),(129,1121514518138265747),(130,100066162171964),(133,123709689569425),(137,76472749413385050012778568),(142,7932924208295196221575),(143,1491011),(145,8120770615),(146,136354475016277),(147,1261048029516054533),(148,153937466564615),(151,1139528917520212118),(153,1139534415213011127),(156,140754199715892),(160,27716804663),(163,569508035411287266775251755158),(164,1013428127148531847),(167,1117002666804232217),(168,7822239228153448603702),(169,8523350610944776216669),(175,100066027954204),(176,69521499669985296179191816),(177,2150175606465101724096830399414301),(179,1657385142991691821),(180,116560447348790),(181,9150485846462619680793),(182,4464589504579327418397),(183,569519521387264314457717989526),(185,712789),(186,116556286296119),(190,136353670414390),(191,1013432526470570197),(193,116556622135398),(194,9798992004),(195,1013428127752904905),(199,127008023060633),(200,1121500773101920308),(201,10537189428),(202,138555109834836),(206,968378385771470900),(211,1121500773102043188),(212,4575283467173465800748),(217,1042376948950021310359741677593),(218,1121499673590276148),(219,136903559790678),(220,1013428127350202518),(221,207264921935952),(223,136901614051380),(224,126455515504774),(227,12483674284),(228,1333122671218909192),(229,468394154133733384),(230,64987622040583213226197016),(231,307041168527758110209454997532),(233,113809252466820),(234,136901614297140),(235,193520556679197),(236,136349643415576),(237,12685090868),(238,116561655308360),(239,123709756727431),(240,7933059275596851912729),(244,117106981371928),(247,101717040627765),(248,6912983095),(250,1139528365683712054),(251,936859236566360199),(252,101717107744820),(253,66527433007121),(254,136351656353846),(255,118209782145156),(256,16643711061),(257,117111344119860),(258,105015642783903),(259,968374535332282392),(260,12282388532),(262,118211392823431),(264,1121499673590530100),(266,824246153117728854),(267,1139537163924963430),(269,911161349414882581866655268908),(270,828762948495392820),(271,116556286443604),(273,828762948361232436),(274,9335115471769533186100),(275,9335173981723733786678),(276,1657381844389994569),(277,1153060607928680605),(278,1040453574142926980),(279,138546787024920),(281,31435650401713007324504072),(283,828762947891413044),(284,1842040974185308206),(286,1139537163924217958),(287,1139528367697264668),(289,7933045764797969801241),(290,67102135271649454511538321),(292,1040453574142976132),(293,9187446923243226456116),(295,3837386691425828675646),(297,66527836299319),(300,633901772974222061043530793013),(302,8053940326),(303,7342632904285098229892),(305,68010010381126072934850713),(306,968384434159108228),(308,1062973770631782452),(310,136904768413748),(311,4503234731599910820776388678795406),(312,1139547610023633084),(313,1153060608465920213),(317,138552693669942),(319,968391031363018887),(326,4575283464424686731308),(327,127008023060626),(329,963886874127228953),(330,812186592599899355134134648836),(333,9334953287748799856712),(339,792313664997628419433094897693),(340,1564775),(344,1121512867729408024),(345,843831),(351,7933059333877948407860),(352,1945612220541706319),(358,32039854985043498058162180),(359,188022998622275),(365,1035937875659399192),(366,436900842579345425),(369,227056064061513),(372,3800421136337113104392),(375,562990087542087702),(376,968387732626989209),(379,468422195304538120),(381,66526963810377),(385,991292),(389,1035945019128905752),(391,123709488275657),(394,980559736200540834082920611898),(395,76166901860644766840438814),(398,436896996771946521),(400,127008023101641),(401,9445872500154771439775),(404,136903560446038),(408,139102919499972),(409,8121024567),(416,843807),(419,1010196854899879905402200621122),(421,1135033558257049705),(425,57181517307912),(426,136353669906519),(430,123709756727446),(442,1135017065582633065),(449,56631358988348),(452,57180443762761),(463,1819630178432040989),(482,1040441469917642804),(527,53332153016345),(531,51682885181459),(544,9187491968584946090036),(587,495453140125728848),(648,1585335794821341257),(655,1639378441399271468),(710,66527433572407),(729,1823994134176776196),(733,463924093772029977),(742,8120770585),(743,3449113),(745,3514649),(746,3547417),(756,3481897),(762,1842030525603495980),(763,463910897954775065),(770,5838921753),(771,3547447),(773,193520556793885),(774,25636487227),(780,3547457),(781,3252549),(793,14942340130748496445506),(795,14610298737421724516418),(800,1139528367697477686),(801,222122824515637),(802,3416405),(803,120410952949910),(805,1153060607123661005),(812,60479649685566),(830,3481969),(844,391843407708020765),(845,7181500510),(850,1819512527667970077),(896,20669964333),(900,1040455223410835663),(927,1540282755445891091),(929,139104932864201),(936,1153045214430617760),(975,1116972980930379896),(1014,56631358988343),(1020,3383639),(1022,6913007647),(1023,3383607),(1034,4026982422),(1039,3383679),(1043,9445872504553221038268),(1046,8301863582922177691784),(1051,60479649857628),(1052,122060220457095),(1053,1657391190708641872),(1056,1049422284114690072),(1058,3514721),(1067,999917328266420359),(1068,25636356151),(1072,153936527040517),(1085,15436677225),(1089,3416373),(1100,391851652568784904),(1107,21475860509),(1113,1121498015665127448),(1120,1585320400316342301),(1124,2621487),(1130,120960709206217),(1132,463918595274367001),(1133,56631157776457),(1135,2621471),(1143,122060220211335),(1150,21475729453),(1151,2621495),(1158,4575337523016398200898),(1165,4899258393),(1178,824256599484973119),(1184,162732620169241),(1188,53331213467673),(1189,495453139924287550),(1195,436899746758729736),(1202,122060220833942),(1213,123709756727494),(1219,16711753912),(1220,855785096552529959),(1235,828750302635278469),(1239,126457259958377),(1243,126458065182804),(1262,828762948696850495),(1264,5838725145),(1267,116558702772359),(1270,1135007172124975158),(1271,1135033560404377661),(1272,1135017067729715261),(1274,712735),(1278,210013231210558),(1285,53332421550142),(1286,1396149973036507155),(1296,3547167),(1297,25233924169),(1308,18790686725),(1318,18791079961),(1321,57177020768264),(1324,7932955736241568268447),(1325,210013231112254),(1328,76471568700152851159310493),(1331,981902380337037398),(1333,968389382095954055),(1336,21542150152),(1345,20804198422),(1348,14942340134597927993410),(1358,8560257638483815964807),(1364,6980165687),(1367,843838),(1370,138555177042104),(1372,7382769695),(1373,1445715960505622566),(1376,170427993546777),(1384,139104932864184),(1395,495453140125712464),(1408,120960574963913),(1409,463918595274121233),(1410,227054990180374),(1418,999917328065290393),(1426,1531277205324726301),(1429,17181909193),(1439,991287),(1441,18790686737),(1442,122060220588179),(1455,122060220809351),(1466,122060220833927),(1480,1139528917520589001),(1483,53332152868889),(1484,1139547610023387289),(1487,139104932921569),(1490,27716804702),(1493,66527433646174),(1515,1139534415213011140),(1516,1139534415213011077),(1518,8264965591174996852832),(1520,309517049676330112222436499502),(1528,56631359103049),(1533,23019184222),(1562,1121524412534292534),(1580,1121496370223259702),(1584,4899438617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d44325810b0791 0x1c6c0988323096e 0x85c34c844b15a2 0x124c00386dd044e) (w 0x3c2d080030032 0x162c28b806e805f 0xe8432580130826 0x4c425b84b10ea2)) (q (w 0xa0c2258ad103de 0xacc320403b8b42 0x1e443d802f0076 0xc249800f000e) (w 0xee00e80090ac6 0x220c33e8701004d 0x183c3088615103e 0x9cc12c837f0592))) (q (q (w 0xbc15882db0ada 0x1e404985a11732 0x20c1418493000e 0x158c00780030032) (w 0x7600e80090076 0x24249874300f1 0x762b1801d001e 0x9e40d986130591)) (q (w 0x16843788b9f104e 0x1c37e86f509de 0x1bf45cc815e804f 0x2cac013402f800e) (w 0x8fc2d0802f0d8a 0x1be424980790126 0x74004800f0006 0x443e640098ac6)))) (q (q (q (w 0xcc403a80128023 0x1cfc43085b28027 0x18642ea87f90c86 0x16c24e86670cb6) (w 0x1f643c983af08d6 0x35c051401d800e 0x1c00e87ab004f 0x2fec167401d88b2)) (q (w 0x13bc235869b003e 0x44004801d003f 0x1f7a00ec00f0006 0x44003801d003e) (w 0xa5200ec003001e 0x18a431b81270c36 0x2c1423983ab0b96 0x13bc46d838905d2))) (q (q (w 0x1e3c017c06b05f2 0xee00387cf0fa2 0xec02cc0270f51 0x116400180110126) (w 0x86a01dc00f00f2 0x9140f282e30cf2 0xe240b0846308e6 0x1f3c277878f11b6)) (q (w 0x164003806b063e 0x3cc07687770e32 0x1e422c803b01c6 0xc0088009003a) (w 0x1c185401d801e 0xee004814b001e 0x116401380cd0da9 0x2fc400e800f0012))))) (q (q (q (q (w 0x3fc00780110076 0x1b92013c003003a 0x2400e8027019a 0x1c00f8216803b) (w 0x24c00e87b70f82 0x7e001800f0022 0x7c013c0af0159 0x1c00e87c1042e)) (q (w 0xc00780110126 0x5643a88258803b 0x1684229827104e6 0x18c090801f973e) (w 0xee0078009003a 0x118c35a82450e29 0x236c581889901c6 0xbe43c387bb005e))) (q (q (w 0x190411581d100d6 0x124c03d87a511b2 0x18c2d08009000e 0x44049803b003a) (w 0x16845958003001e 0xbe00e800f00c6 0x9c03180cd003d 0x124c031807b005e)) (q (w 0xc0088093003a 0xe004800f000e 0xa004c1110309 0xf7405540038ac6) (w 0x190413d400f8022 0xe2af8002803b 0x1e0200fc23d0fbd 0x214319402783ea)))) (q (q (q (w 0xbe460860b1512 0x1dc201dc3c10175 0x1e9a02cc7a50266 0x10b41a3405b8536) (w 0x17e08d81b880bb 0xc8414783d7030d 0x23bc05e81d280db 0x21c41689a704c6)) (q (w 0xfc084835d0906 0x1c618882f080df 0xd601786a50069 0x5b203ac00301a5) (w 0x1c1414787810696 0x15c06c80c714d6 0xc3e683cf0fca 0xebc0dd82fa80f7))) (q (q (w 0x1ec3d983750ad2 0x7c1a58baa80f7 0x11ac5cb8027000a 0x1ec1f580750dca) (w 0x288418b407b8006 0xdd42b483330d22 0x1f5c1ee87cd061e 0x13e401b407b80f6)) (q (w 0xde03a86e500f6 0x1400f834b1219 0x1ec1f58037004e 0x147a01bc0030f42) (w 0x2304153407b8756 0x296c4fe80d90d8a 0xaac36f80830db6 0x5fc5af40858006)))))) (q (q (q (q (q (w 0xf3c042844b03d2 0x1a4430c80010db2 0x1a3c4228687103e 0x44a042c0031446) (w 0x21e22580c702fe 0x23600180d90df5 0x14b415a84711295 0x1aa436e86c7076a)) (q (w 0x4c27c828f041a 0x15c36d80c7014e 0x73418788d505ce 0xc01b80750daa) (w 0x5b406c86f4811f 0x1aaa048c0030f5a 0x29c009820d1686 0x2e4446a82e700ae))) (q (q (w 0x175456080910006 0x13e42b486910c0e 0x4c0fd86b88123 0xc3c5c882e700ae) (w 0x21c3d4409f8006 0x23c27c8091013e 0x13a043c003006e 0xc1e786d5057e)) (q (w 0x27c01886ae811f 0x13e420e8a6b0026 0x2e4446a82e700ae 0xa32009c003079e) (w 0xc0c03483ad02ce 0x186430685491192 0x19f4343881f0d22 0x24629685690d1a)))) (q (q (q (w 0xf143d489af0f56 0x21c047801300b2 0xc01b807507ba 0x1b14017839e8027) (w 0x1b7c04188c901b2 0x1a3c42286910c32 0x4c00184fd0ad2 0x214367402f80ea)) (q (w 0x1d401786db0266 0x1bba017c013006e 0x1734017405981b2 0x24400f40138026) (w 0xc00984f9000a 0xbc59f8026805f 0xc06c402f8026 0xb1c02189348107))) (q (q (w 0x1a0c18486190676 0x14840fb806914ce 0x36c11281850a2e 0x254580802b018e) (w 0x10e001820905ce 0x7c02185cd00b5 0x13459f8027000a 0x4c36c802f0f86)) (q (w 0xdc000807507ba 0x9fc19f40018006 0xb9c02b830d0a0a 0x78437240138006) (w 0x1ecc27a807900ea 0x1fa400387df0026 0x2c006401f8002 0x8240ea80db001b))))) (q (q (q (q (w 0x1e7c1768096804f 0x1f545ec8bd7018e 0x1b1c12586ce805f 0x1c36e87fd0fda) (w 0x19c36d40378006 0x1b8c00986d5006e 0xde00f800100ea 0x72430588c10069)) (q (w 0x17a430b86670582 0x13d42e885d30baa 0x196404c8614806b 0x143bf82ab11fe) (w 0x1ac07287dd0972 0x1443d883af09f6 0x6b40b140438006 0x255c13e8287070e))) (q (q (w 0x8cc63089491236 0x13627d83af00d6 0xbc01b80010085 0xc00f83cf0002) (w 0x1dc40718072805f 0x1ff4389824b025e 0xc00980070f56 0x4c43d83cf0486)) (q (w 0x9c3bb4043800e 0x1ea43e7806b06a6 0x4c43d804300ce 0x7c01b802f000e) (w 0x23f410d401f8006 0x11cc309867b0a8a 0x1f7446d81b30a5a 0x1ac17b879d000a)))) (q (q (q (w 0x1dfa013c00309f6 0x1f2c1ee80270c0a 0x1b8c02887b1003e 0x9e001800100ea) (w 0x16ec3c081d51569 0x1d4372801f0022 0x1c3ef806300f2 0x13a017c003004e)) (q (w 0x2fc40f8884104da 0xc00386dd08d6 0x2b440ed8270806f 0x401b40438006) (w 0x10c07f80750022 0x600f802f004e 0x11c27783a1092d 0xc3b88c5905ce))) (q (q (w 0xc2dd846b04da 0x28e40948054806f 0xb42e5865b084e 0x1e0c3d680d9174a) (w 0x11ac00380370a0a 0xb7435d402d8006 0xcc43bc803b01e6 0xb9c282804704da)) (q (w 0x1c235802d0f56 0x22c35c402d8006 0x1ddc01d80f30362 0x1414023826d0662) (w 0x1ea43e784ef05ce 0xc0218007005a 0x69c15b8028805b 0x1ddc38c80db17ba))))))) (q (q (q (q (q (q (w 0x1f3c46d88d908f2 0x4003802d083e 0x9c021801f0022 0x1f2000c003005e) (w 0x156c000401f8516 0x403a81d8804f 0xb611c805c8053 0x2f82017c00301b5)) (q (w 0x1dc4fe82c30a22 0x175440f86170cce 0xde05285cb0ba6 0xee4b2835d0111) (w 0x8c408f80370255 0x1c0a01bc2ab00d6 0xc013804381b2 0xa4028816a809f))) (q (q (w 0x9c02780010862 0x7c00040558006 0x80c4bd404f809e 0x1f7438480ef03be) (w 0xf3c02a87d5009e 0x13e00180270f96 0x3cc04182ef0e05 0x9c02887b1009e)) (q (w 0x13e00180290002 0x12e001804b0db1 0x15601d802f03fd 0xe0c052802d15cd) (w 0xebc07c83af0a5a 0x1ac3ce87e10002 0x143ee87b109ea 0x1dfc3e580550faa)))) (q (q (q (w 0x9c0288029009e 0x229c021402d8006 0x41ee81b30c26 0x1f743d884f50f3a) (w 0xb4027877f000a 0xc014802700a2 0x4e422085a4804f 0x9c000857d0daa)) (q (w 0xa601380130006 0x34c3678aa90db9 0xa4013800709f6 0x9c2b380190006) (w 0x20c4f8807c8033 0x122014c57d0f56 0xb627a80370a1a 0x20c37e89ef00c1))) (q (q (w 0xb62be802d04ba 0xb43e7801f0119 0xd4095401f8052 0x1ddc03580830dde) (w 0x7c3bd87790ee2 0x4c08f8567000e 0x27ba00fc001004e 0xaac40a89f10bee)) (q (w 0x27b408240298afa 0x61405980290ef2 0xec04480e316ea 0x15f400f808101b2) (w 0xbc00980070002 0x641948003004e 0x11ac0f84013804e 0x11c04a802a8033))))) (q (q (q (q (w 0xc01382e70a0a 0x7c43d8aa8803f 0x9c003801901fe 0x1b7200cc01307d6) (w 0x9c003801901a6 0x3cc07b40198006 0xbbc06c86fc8053 0xa43e7801f0f56)) (q (w 0xc740798027000e 0x6400182ab0002 0x34c36740198026 0x162014c0030032) (w 0xb9c02383a1013a 0x9c0008771186a 0x1de407280030032 0x640148027000e))) (q (q (w 0x184c45380588057 0x1ddc00f87710366 0x1de401484ef0056 0x1c00083dd0032) (w 0xc009811f004e 0x4e4c380268003 0x3200cc2150e2d 0x3600181d50412)) (q (w 0xa8c1578019034d 0xc00387c5155e 0x9c00080db001a 0x240d3400d8006) (w 0xa8c38980098322 0x1b543d58aaf13c2 0x1b1a00cc003000e 0x2abc4fa82a30012)))) (q (q (q (w 0x2600180070dba 0x250416381ab13b9 0x17442e985e90c2e 0x64004806b0256) (w 0x4c10480db001a 0x4013807503aa 0x32c37e40018006 0x32a004c0030856)) (q (w 0x2cfc0b4400d8006 0xacc3ee40138002 0x1f2c371877f031e 0x23fc3bf40198026) (w 0x340a9849e803f 0x19f442282290fba 0x1b8c00f86150c2e 0x1ec41d7800109f6))) (q (q (w 0x163200cc0130032 0x640b4846b09f2 0x6400083550002 0x296c51c80de8033) (w 0x207c2e78845141a 0x184c30b80330ffe 0x23fc50581930c1e 0x43df811f0556)) (q (w 0x4c3bf80190fc2 0x75c166401f8006 0x211452d8b251472 0x185c40f86450b9e) (w 0x282c30786110c26 0xc7c3f082ab11fe 0x643bf801f0e06 0x9e00980010f7e)))))) (q (q (q (q (q (w 0x47c00f804d0e05 0x9c3d8877f0fc2 0x2c200cc0130032 0x1fb410f401f8006) (w 0x7c3d285670002 0x6400086d70002 0x1c0588038804f 0x1fb436a40298006)) (q (w 0x2424f402b8dba 0xac0a087ab075e 0xb1c3078617108a 0x9c00382ab0052) (w 0x22cc4c340098032 0x9e00180090032 0x3164573800d02a1 0x1dc427683af0002))) (q (q (w 0x6401380070ef2 0x5d2004c0090d9e 0xa62b380278002 0x21145068a5b01c1) (w 0x185c3ff881f0b9e 0x23fc505860f0c26 0xa4159825d0556 0x24c00840298ace)) (q (w 0xa2015c5610023 0xa60048019023e 0x125c23188570325 0x1dcc0088c5909de) (w 0x1c3bc80210002 0xb600180290032 0x8c3578a9d0309 0x30c01683a1076a)))) (q (q (q (w 0x43b9801109de 0xa43bc850518b2 0xb60018019000e 0x2a74017c0b30309) (w 0xe8435784630046 0x5445738031106e 0x440108c59005a 0x2428280010ee6)) (q (w 0x1c014877909de 0xa43b985610032 0x3943bc40118002 0x1dc40048019000e) (w 0x822004c0290022 0xc10840118006 0x8600181a68033 0x872011c0030369))) (q (q (w 0xc06140298006 0xc600181ce805b 0x33a019c0030445 0xc13440358006) (w 0xe600180fc806f 0x8da002c0030009 0xc117403b8006 0x11e00181f88087)) (q (w 0x6fa024c00303a9 0xc06a404d8006 0x1460018052809f 0x672029c0030495) (w 0x13456840038006 0x1f3c003812480ab 0x2400087b70566 0x16600081dc80af))))) (q (q (q (q (w 0x15743dc89b704a5 0x1543ee405b8002 0x15c02182b30dba 0x29c447f405580b6) (w 0x1f7c3a187ab00d6 0x16c02b82b30fba 0x191c01c405580aa 0x42424180710492)) (q (w 0x1b402c40398972 0x16602a812300ae 0x2a0a02dc137016d 0x8b418a801701d6) (w 0x1ffc42c846308ea 0x185433e860f103e 0x152200bc2ab058e 0x17627d83a50a66))) (q (q (w 0x17400b827d00b5 0xb1c30886150cfa 0xe4390800d0e06 0x1643f087b10dc6) (w 0x1b4003811f0086 0x36155805700aa 0xaac0068059029d 0x15c02a806d000e)) (q (w 0x1ba00bc55b001b 0x60a01cc177009a 0x3400082b3002e 0x5cc0db87ca801b) (w 0x3459f80270566 0x5e2ae87ca801b 0x9ba013c0010079 0x7c0fe403d8082)))) (q (q (q (w 0x3436780010ee6 0x1c1a08778803f 0x40be404183fa 0xf40b74043801a) (w 0x1c04081030072 0xfc084817b0086 0x1dcc020870d0906 0x243bb86cf0002)) (q (w 0xba00fc00d003e 0x5242ae877f004a 0x1dcc1a0870d0906 0x1de429684ef0002) (w 0x34004877700da 0x152403d8068804b 0x17442fa867d0cea 0x4ac0d781e704fa))) (q (q (w 0x1bbc48d8c6114a6 0x13ec3bd878101ce 0x1dfc2b0852d00d6 0x1dcc01287710026) (w 0x1c34241801f0002 0x2400687770682 0x1de400381fc8013 0x3400087730012)) (q (w 0x1e0068001003a 0xe00382a90005 0x20ec03481670351 0x19f416488c90c1a) (w 0x1a1c3468619103e 0x15a429684ef0d22 0x43dc84ef0f7e 0x1e92004c007000a)))))))) (q (q (q (q (q (w 0xac44c387b701ca 0x1f04004804915a2 0x1c00280010f72 0x15f400081948013) (w 0xabc38a40098012 0x1ee40048053155e 0x3600380050002 0x29840e340138aba)) (q (w 0x440168185023a 0x154c01b8264803b 0xffc2018b450a42 0x120c003811b00be) (w 0x1455787dc803f 0x13c00e4025800e 0xfac00d803103ca 0x52c00387e90462))) (q (q (w 0x2b9c04d8836803b 0x74381842b0d4a 0x3411883eb0036 0x2ae439084ef0f3a) (w 0x143ee852d0faa 0xa9415682a3000e 0x2aea00dc013004a 0x6a00ec52d09de)) (q (w 0x6ac00e82c904f2 0x4401282a314b2 0x14b43ea8ab90e42 0x4c00380050fba) (w 0x29640d5891a8037 0x7c3d8814f0546 0xc37183410e42 0x4c3ee87e90036)))) (q (q (q (w 0xe00380050022 0xd4023825f1629 0xa009c0070022 0x812001c00d0ac2) (w 0x436389e70066 0xcc4f3400d800e 0x6e01482050382 0x408d80210076)) (q (w 0x760038049000a 0x14400984a7028d 0x1400880350202 0x1fc3d54013800e) (w 0x1244c380050ffa 0x1f3a00fc0070006 0x1c002801f0682 0x1c6c1278712803f))) (q (q (w 0x20e423181650e32 0x7040068045026a 0x8401d80290546 0x261c002887b040e) (w 0x7c00380030092 0x1c6c0728712801b 0x34090801d0e32 0x1244c38005003e)) (q (w 0x1b72006c0070006 0x29343d5401f8682 0xabc3098aaf0b9e 0x4c00f898711be) (w 0x124006800b0ae2 0x7e00380050006 0x2abc15189891235 0x7c363871b0e26))))) (q (q (q (w 0x342b88013003a 0xc02489870016 0xe00380050022 0x2e00189f50095) (w 0x2c1498003002d 0x2c4f080010006 0x9e40cd8018801b 0x1e9403580650396)) (q (w 0x1ed427780ed130e 0xc00280010f72 0x1c00680490016 0x2e001800d0056) (w 0x942006c003004d 0x4400080210036 0x160038049000a 0x43da800f0019))) (q (w 0x80400440038006 0x261c3d24009801a 0x8c13c82b118c2 0x1408b8111030a) (w 0x2c38a8231002a 0x1c00480490002 0x302e6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h44 h56 h58 h63 h64 h74 h108 h114 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610841 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),(R (R Z2220 u108 108) u123 123),Z3575⟩,⟨(R Z294 u69 69),(R u32 Z1511 32),Z2413,Z3831⟩,⟨Z541,Z1787,(R u114 Z2676 114),Z3956⟩,⟨Z816,(R u37 Z1959 37),Z3178,Z4063⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z1309 u10 10) u25 25) u28 28),Z2332,Z3639⟩,⟨Z401,(R Z1547 u96 96),Z2463,Z3883⟩,⟨Z565,Z1819,(R u114 Z2796 114),Z3978⟩,⟨(R Z908 u50 50),Z2011,Z3302,Z4099⟩⟩,⟨⟨(R u65 Z115 65),Z1369,Z2359,Z3690⟩,⟨(R u74 Z489 74),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u114 Z2589 114) u122 122),Z3915⟩,⟨Z657,(R Z1869 u108 108),(R u56 Z2862 56),Z4000⟩,⟨(R Z985 u84 84),Z2050,Z3339,Z4122⟩⟩,⟨⟨Z156,(R (R Z1442 u84 84) u96 96),Z2379,Z3761⟩,⟨(R u74 Z510 74),(R Z1737 u50 50),(R Z2642 u123 123),Z3935⟩,⟨Z751,(R u37 Z1908 37),(R u58 (R u57 Z2952 57) 58),Z4041⟩,⟨(R u85 Z1073 85),Z2148,Z3505,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1167 85),(R u101 Z2304 101),Z3591⟩,⟨Z333,(R u32 Z1515 32),Z2426,Z3860⟩,⟨Z545,Z1798,Z2700,Z3962⟩,⟨(R Z827 u96 96),(R u37 Z1971 37),Z3198,Z4082⟩⟩,⟨⟨(R u65 Z67 65),(R u74 Z1326 74),Z2341,Z3652⟩,⟨Z405,(R u32 Z1559 32),Z2475,Z3895⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1840 u44 44),(R Z2803 u120 120),Z3985⟩,⟨(R Z930 u84 84),Z2022,(R (R Z3316 u96 96) u120 120),Z4105⟩⟩,⟨⟨(R u65 Z125 65),Z1378,Z2366,Z3719⟩,⟨(R u74 Z496 74),(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),Z2594,Z3920⟩,⟨(R Z670 u69 69),(R u101 Z1889 101),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z4007⟩,⟨(R (R (R u20 Z1014 20) u24 24) u28 28),(R Z2060 u120 120),Z3399,Z4128⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z1470 u25 25) u61 61),Z2387,Z3784⟩,⟨Z516,Z1753,Z2647,Z3941⟩,⟨Z772,(R u37 Z1914 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4047⟩,⟨(R u21 Z1083 21),(R (R Z2164 u108 108) u122 122),Z3512,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1171 85),(R u101 Z2313 101),Z3615⟩,⟨Z346,Z1525,(R Z2433 u127 127),Z3864⟩,⟨Z550,Z1808,(R u101 (R u85 Z2742 85) 101),Z3968⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),(R Z3209 u122 122),Z4086⟩⟩,⟨⟨(R u65 Z71 65),Z1341,Z2345,Z3660⟩,⟨(R u74 (R u65 Z440 65) 74),(R u63 Z1566 63),(R Z2484 u108 108),Z3904⟩,⟨(R u74 Z603 74),(R Z1844 u44 44),(R u56 Z2813 56),Z3992⟩,⟨(R u20 Z945 20),Z2029,Z3322,Z4111⟩⟩,⟨⟨(R u65 Z129 65),(R Z1391 u123 123),Z2370,Z3746⟩,⟨(R u74 Z500 74),(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u49 49) u59 59),Z3926⟩,⟨(R u74 Z698 74),(R u101 Z1895 101),(R u121 Z2941 121),Z4013⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3436,Z4135⟩⟩,⟨⟨Z176,(R u85 Z1488 85),(R u63 Z2392 63),Z3792⟩,⟨Z521,(R u114 Z1758 114),Z2655,Z3947⟩,⟨Z776,(R u101 Z1936 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4053⟩,⟨(R u85 Z1105 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3522,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1274 121),(R u101 Z2322 101),Z3619⟩,⟨(R (R Z379 u16 16) u24 24),Z1543,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3875⟩,⟨Z556,Z1813,(R u56 Z2767 56),Z3972⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4093⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2354,Z3666⟩,⟨(R u65 Z449 65),Z1596,(R u121 (R u114 Z2516 114) 121),Z3909⟩,⟨Z645,(R Z1865 u108 108),(R u63 Z2824 63),Z3996⟩,⟨Z980,Z2042,Z3331,Z4117⟩⟩,⟨⟨(R u20 Z149 20),Z1424,Z2374,Z3756⟩,⟨(R u74 Z504 74),Z1712,(R (R Z2620 u49 49) u59 59),Z3930⟩,⟨(R u74 Z709 74),(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4037⟩,⟨(R u85 Z1065 85),(R u121 Z2109 121),Z3491,Z4148⟩⟩,⟨⟨(R Z191 u84 84),Z1500,(R u63 Z2401 63),Z3826⟩,⟨Z529,Z1773,(R u56 (R u20 Z2665 20) 56),Z3951⟩,⟨Z808,(R u101 Z1940 101),(R u121 Z3138 121),Z4058⟩,⟨(R u85 Z1109 85),Z2207,Z3568,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),(R (R Z2221 u108 108) u123 123),Z3577⟩,⟨(R Z298 u69 69),(R u32 Z1512 32),Z2415,Z3832⟩,⟨Z542,Z1788,Z2681,Z3958⟩,⟨Z818,(R u37 Z1960 37),(R (R Z3182 u61 61) u64 64),Z4079⟩⟩,⟨⟨(R u65 Z64 65),Z1316,Z2333,Z3641⟩,⟨Z402,Z1553,Z2464,Z3884⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z1825,(R u114 Z2797 114),Z3979⟩,⟨(R u114 Z927 114),Z2016,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4100⟩⟩,⟨⟨(R u65 Z116 65),Z1370,Z2361,Z3707⟩,⟨(R u74 Z491 74),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u114 Z2591 114) u122 122),Z3916⟩,⟨(R Z665 u69 69),(R Z1870 u108 108),(R (R u56 Z2880 56) u64 64),Z4003⟩,⟨(R u20 Z1005 20),Z2052,Z3341,Z4124⟩⟩,⟨⟨(R u20 Z157 20),(R (R Z1445 u84 84) u96 96),Z2382,Z3762⟩,⟨Z512,Z1749,(R Z2644 u123 123),Z3937⟩,⟨Z759,(R u37 Z1910 37),(R u58 (R u57 Z2953 57) 58),Z4043⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u74 Z2150 74),Z3508,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),(R u101 Z2307 101),Z3602⟩,⟨Z334,(R u32 Z1516 32),(R Z2429 u127 127),Z3861⟩,⟨Z546,Z1799,(R u37 (R u21 Z2710 21) 37),Z3964⟩,⟨(R Z829 u96 96),(R u37 Z1972 37),(R Z3205 u122 122),Z4083⟩⟩,⟨⟨(R u65 Z68 65),(R u74 Z1328 74),Z2342,Z3654⟩,⟨Z406,(R u63 (R u32 Z1560 32) 63),Z2477,Z3897⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z1841,Z2806,Z3986⟩,⟨Z936,(R u56 Z2023 56),Z3318,Z4107⟩⟩,⟨⟨(R u65 Z126 65),Z1381,Z2367,Z3721⟩,⟨(R u74 Z497 74),Z1659,Z2600,Z3921⟩,⟨Z671,(R u101 Z1890 101),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z4008⟩,⟨(R (R (R u20 Z1015 20) u24 24) u28 28),(R Z2062 u120 120),Z3432,Z4130⟩⟩,⟨⟨(R u20 Z161 20),(R u85 Z1475 85),(R u63 Z2388 63),Z3787⟩,⟨Z518,(R u114 Z1754 114),(R u56 Z2652 56),Z3942⟩,⟨Z773,(R u101 Z1932 101),Z3096,Z4048⟩,⟨(R u21 Z1085 21),Z2170,Z3514,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1230 u84 84) u96 96) u120 120),(R u101 Z2316 101),Z3616⟩,⟨(R Z349 u69 69),Z1532,Z2435,Z3866⟩,⟨Z551,Z1809,(R u101 (R u85 Z2745 85) 101),Z3969⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),(R Z3210 u122 122),Z4089⟩⟩,⟨⟨Z88,Z1358,Z2347,Z3661⟩,⟨(R u74 (R u65 Z441 65) 74),(R u63 Z1571 63),Z2485,Z3906⟩,⟨(R u74 Z605 74),Z1845,(R u63 (R u56 Z2814 56) 63),Z3993⟩,⟨(R u20 Z946 20),(R u56 Z2030 56),Z3325,Z4112⟩⟩,⟨⟨(R u65 Z130 65),(R Z1392 u123 123),Z2371,Z3747⟩,⟨(R u74 Z501 74),(R u101 (R u65 Z1698 65) 101),(R Z2617 u49 49),Z3927⟩,⟨Z700,(R u101 Z1896 101),(R u121 Z2942 121),Z4014⟩,⟨(R u85 Z1061 85),(R u121 Z2100 121),Z3437,Z4136⟩⟩,⟨⟨Z180,(R u85 Z1490 85),(R u63 Z2394 63),Z3816⟩,⟨Z522,Z1760,(R u20 Z2656 20),Z3948⟩,⟨Z804,(R u101 Z1937 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4054⟩,⟨(R u85 Z1106 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3524,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1277 121),Z2325,Z3620⟩,⟨Z386,Z1544,(R (R Z2459 u16 16) u64 64),Z3880⟩,⟨Z557,Z1814,(R u56 Z2768 56),Z3974⟩,⟨Z883,(R u101 Z1998 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4094⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2355,Z3668⟩,⟨(R u65 Z450 65),(R (R Z1601 u96 96) u127 127),(R u114 Z2579 114),Z3911⟩,⟨Z647,(R Z1866 u108 108),Z2851,Z3997⟩,⟨Z981,Z2044,Z3333,Z4118⟩⟩,⟨⟨Z150,Z1430,Z2375,Z3758⟩,⟨(R u74 Z505 74),Z1723,Z2630,Z3931⟩,⟨(R u74 Z715 74),Z1905,(R u58 (R u57 Z2947 57) 58),Z4038⟩,⟨(R u85 Z1066 85),Z2112,Z3495,Z4149⟩⟩,⟨⟨(R Z272 u5 5),(R u32 Z1501 32),Z2404,Z3828⟩,⟨Z531,Z1774,(R u56 (R u20 Z2666 20) 56),Z3952⟩,⟨Z810,(R u101 Z1941 101),(R Z3155 u127 127),Z4059⟩,⟨(R u85 Z1111 85),Z2211,Z3569,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),(R Z2222 u123 123),Z3578⟩,⟨Z300,(R u32 Z1513 32),Z2417,Z3854⟩,⟨Z543,Z1796,(R u114 Z2687 114),Z3959⟩,⟨Z821,(R u37 Z1961 37),Z3186,Z4080⟩⟩,⟨⟨(R u65 Z65 65),(R u74 Z1317 74),Z2336,Z3645⟩,⟨Z403,(R u63 (R u32 Z1557 32) 63),Z2470,Z3885⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z1831,(R u114 Z2798 114),Z3983⟩,⟨(R u114 Z928 114),(R u56 Z2017 56),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4103⟩⟩,⟨⟨(R u65 Z117 65),Z1373,Z2362,Z3708⟩,⟨(R u74 Z492 74),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R (R u114 Z2592 114) u122 122),Z3918⟩,⟨(R Z666 u69 69),(R u37 Z1875 37),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z4004⟩,⟨(R (R (R u20 Z1011 20) u24 24) u28 28),Z2055,Z3378,Z4126⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z1446 u84 84) u96 96),Z2383,Z3763⟩,⟨Z513,(R u114 Z1750 114),(R Z2645 u123 123),Z3938⟩,⟨Z760,(R u37 Z1911 37),(R u58 (R u57 Z2956 57) 58),Z4044⟩,⟨Z1076,(R u74 Z2152 74),Z3509,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1169 85),(R u101 Z2310 101),Z3613⟩,⟨Z335,Z1517,(R Z2431 u127 127),Z3862⟩,⟨Z547,Z1800,(R u37 (R u21 Z2716 21) 37),Z3965⟩,⟨Z830,Z1983,(R Z3206 u122 122),Z4084⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u74 Z1331 74),Z2343,Z3656⟩,⟨(R u74 (R u65 Z434 65) 74),(R u63 (R u32 Z1562 32) 63),(R Z2482 u108 108),Z3901⟩,⟨(R u74 Z594 74),(R Z1842 u44 44),(R u63 (R u56 Z2811 56) 63),Z3990⟩,⟨(R u20 Z941 20),(R u56 Z2025 56),Z3319,Z4108⟩⟩,⟨⟨(R u65 Z127 65),(R Z1389 u123 123),Z2368,Z3722⟩,⟨(R u74 Z498 74),(R u37 (R u1 Z1666 1) 37),Z2613,Z3923⟩,⟨Z691,(R u101 Z1891 101),(R u121 Z2939 121),Z4011⟩,⟨(R u21 Z1044 21),(R Z2063 u120 120),Z3433,Z4131⟩⟩,⟨⟨Z172,(R u85 Z1481 85),Z2389,Z3789⟩,⟨Z519,(R u114 Z1755 114),(R u56 Z2653 56),Z3944⟩,⟨Z774,(R u101 Z1933 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4051⟩,⟨(R u21 Z1086 21),Z2188,Z3515,(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1265 121),(R u101 Z2317 101),Z3617⟩,⟨(R Z352 u69 69),Z1533,Z2437,Z3868⟩,⟨Z554,Z1810,(R u101 (R u85 Z2746 85) 101),Z3970⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1995 101),(R u63 Z3231 63),Z4090⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1362 u25 25) u28 28),Z2348,Z3663⟩,⟨(R u65 Z443 65),(R u63 Z1572 63),(R Z2486 u108 108),Z3907⟩,⟨(R Z616 u108 108),Z1848,(R u63 (R u56 Z2815 56) 63),Z3994⟩,⟨Z962,(R u56 Z2031 56),Z3327,Z4114⟩⟩,⟨⟨Z139,(R Z1393 u123 123),Z2372,Z3749⟩,⟨(R u74 Z502 74),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u49 49) u59 59),Z3928⟩,⟨(R u74 Z703 74),(R u101 Z1898 101),(R u121 Z2943 121),Z4034⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3439,Z4138⟩⟩,⟨⟨Z182,(R u85 Z1493 85),(R u63 Z2398 63),Z3817⟩,⟨Z524,Z1765,(R u20 Z2657 20),Z3949⟩,⟨Z805,(R u101 Z1938 101),(R (R Z3104 u108 108) u122 122),Z4055⟩,⟨(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3525,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1282,Z2329,Z3632⟩,⟨Z388,Z1545,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3881⟩,⟨Z558,Z1817,(R u56 Z2769 56),Z3975⟩,⟨(R u20 Z894 20),(R u101 Z2000 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4097⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1366 u28 28) u59 59),Z2356,Z3670⟩,⟨(R u74 Z486 74),(R (R Z1603 u96 96) u127 127),(R u114 Z2580 114),Z3912⟩,⟨Z648,Z1867,(R (R Z2853 u120 120) u127 127),Z3998⟩,⟨Z982,Z2046,Z3335,Z4119⟩⟩,⟨⟨(R u20 Z151 20),Z1436,Z2376,Z3759⟩,⟨(R u74 Z506 74),Z1727,Z2636,Z3933⟩,⟨Z721,(R u37 Z1906 37),(R u58 (R u57 Z2949 57) 58),Z4039⟩,⟨(R u85 Z1068 85),Z2117,Z3496,Z4151⟩⟩,⟨⟨Z284,(R u32 Z1503 32),Z2409,Z3829⟩,⟨Z532,Z1782,(R u20 Z2667 20),Z3954⟩,⟨Z812,Z1957,Z3158,Z4060⟩,⟨(R u85 Z1112 85),(R (R Z2217 u108 108) u123 123),Z3570,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),Z2276,Z3579⟩,⟨Z331,(R u32 Z1514 32),Z2421,Z3858⟩,⟨Z544,Z1797,(R (R Z2698 u84 84) u120 120),Z3961⟩,⟨(R Z824 u96 96),(R u37 Z1969 37),Z3187,Z4081⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u74 Z1320 74),Z2340,Z3649⟩,⟨Z404,(R u32 Z1558 32),Z2471,Z3886⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R Z1839 u44 44),Z2799,Z3984⟩,⟨(R u114 Z929 114),(R u56 Z2019 56),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4104⟩⟩,⟨⟨(R u65 Z118 65),Z1375,Z2365,Z3716⟩,⟨(R u74 Z495 74),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R (R u114 Z2593 114) u122 122),Z3919⟩,⟨(R Z669 u69 69),(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z4006⟩,⟨(R (R u20 Z1013 20) u28 28),(R Z2058 u120 120),Z3395,Z4127⟩⟩,⟨⟨Z159,(R u21 Z1449 21),(R u63 Z2385 63),Z3764⟩,⟨Z515,(R u114 Z1752 114),(R Z2646 u123 123),Z3940⟩,⟨Z771,(R u37 Z1913 37),Z3052,Z4045⟩,⟨(R u21 Z1081 21),(R u74 Z2161 74),Z3510,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1170 85),(R u101 Z2311 101),Z3614⟩,⟨Z344,Z1519,(R Z2432 u127 127),Z3863⟩,⟨Z548,Z1801,(R u101 (R u85 Z2736 85) 101),Z3967⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R Z3207 u122 122),Z4085⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R Z1336 u122 122),Z2344,Z3658⟩,⟨(R u74 (R u65 Z437 65) 74),(R u63 (R u32 Z1563 32) 63),(R Z2483 u108 108),Z3902⟩,⟨Z597,(R Z1843 u44 44),(R u56 Z2812 56),Z3991⟩,⟨(R u20 Z943 20),(R u56 Z2028 56),Z3321,Z4109⟩⟩,⟨⟨(R u65 Z128 65),(R Z1390 u123 123),Z2369,Z3724⟩,⟨(R u74 Z499 74),(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u49 49) u59 59),Z3924⟩,⟨(R (R Z697 u10 10) u16 16),(R u101 Z1894 101),(R u121 Z2940 121),Z4012⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),Z3434,Z4134⟩⟩,⟨⟨Z174,(R u85 Z1487 85),(R u63 Z2390 63),Z3791⟩,⟨Z520,(R u114 Z1757 114),(R u56 (R u20 Z2654 20) 56),Z3945⟩,⟨Z775,(R u101 Z1934 101),(R (R Z3100 u122 122) u123 123),Z4052⟩,⟨(R u85 Z1103 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3521,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),(R u101 Z2320 101),Z3618⟩,⟨(R (R Z378 u16 16) u24 24),Z1536,(R (R Z2456 u44 44) u64 64),Z3874⟩,⟨Z555,Z1811,Z2753,Z3971⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1996 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4092⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2352,Z3665⟩,⟨(R u65 Z447 65),Z1591,(R Z2487 u108 108),Z3908⟩,⟨Z621,Z1850,(R u63 Z2823 63),Z3995⟩,⟨Z979,Z2033,Z3328,Z4115⟩⟩,⟨⟨Z141,Z1423,Z2373,Z3752⟩,⟨(R u74 Z503 74),(R u101 (R u65 Z1704 65) 101),(R Z2619 u59 59),Z3929⟩,⟨(R u74 Z708 74),(R u101 Z1901 101),(R u121 Z2944 121),Z4036⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),Z3458,Z4139⟩⟩,⟨⟨Z185,Z1496,(R u63 Z2399 63),Z3823⟩,⟨Z528,Z1770,(R u56 Z2664 56),Z3950⟩,⟨Z807,(R u101 Z1939 101),(R u121 Z3137 121),Z4056⟩,⟨(R u85 Z1108 85),(R (R Z2196 u41 41) u59 59),Z3564,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1288,Z2330,Z3635⟩,⟨Z400,Z1546,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3882⟩,⟨Z559,Z1818,(R Z2778 u50 50),Z3976⟩,⟨(R u20 Z897 20),Z2009,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4098⟩⟩,⟨⟨(R u1 Z104 1),Z1368,Z2358,Z3680⟩,⟨(R u74 Z488 74),(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),(R (R u114 Z2588 114) u122 122),Z3913⟩,⟨Z651,(R Z1868 u108 108),(R (R Z2856 u120 120) u127 127),Z3999⟩,⟨(R Z983 u84 84),Z2048,Z3337,Z4121⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1441 u84 84) u96 96),Z2377,Z3760⟩,⟨(R u74 Z507 74),(R Z1735 u50 50),(R Z2641 u123 123),Z3934⟩,⟨Z724,(R u37 Z1907 37),(R u58 (R u57 Z2950 57) 58),Z4040⟩,⟨(R u85 Z1069 85),(R (R (R Z2139 u10 10) u41 41) u44 44),Z3500,Z4152⟩⟩,⟨⟨Z288,(R u32 Z1504 32),Z2412,Z3830⟩,⟨Z539,Z1785,(R u114 Z2675 114),Z3955⟩,⟨Z814,Z1958,(R u58 Z3176 58),Z4062⟩,⟨Z1129,(R (R Z2219 u108 108) u123 123),Z3572,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
