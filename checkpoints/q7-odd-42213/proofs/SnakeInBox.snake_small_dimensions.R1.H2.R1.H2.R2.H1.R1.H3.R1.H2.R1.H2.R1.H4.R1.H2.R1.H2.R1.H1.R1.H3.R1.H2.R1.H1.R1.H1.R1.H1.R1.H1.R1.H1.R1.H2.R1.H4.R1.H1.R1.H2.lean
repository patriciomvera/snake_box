import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 62125695639569) (lf 2056427) (lf 16107044899)) (node (lf 96217938927759) (lf 12416524441) (lf 140754468831452) (lf 2064619)) (node (lf 7969714099905612644488) (lf 12027736542807803314182) (lf 3350935) (lf 7969714099905612644488)) (node (lf 30239321546759) (lf 14564270233) (lf 3391859) (lf 30239321546759))) (node (node (lf 13221601413) (lf 12550840499) (lf 9298226494919463764140) (lf 13087703092)) (node (lf 29138736029715) (lf 1432179870104240174) (lf 17249050817) (lf 29138736029715)) (node (lf 105014032031887) (lf 936859236700815496) (lf 3490121) (lf 105014032031887)) (node (lf 57727112241161) (lf 106993846205060452603936802) (lf 85772107743256) (lf 57727112241161))) (node (node (lf 13356032135) (lf 99517749035156) (lf 13577312605488510992432) (lf 12885450816)) (node (lf 99516071190661) (lf 35738356260913) (lf 3326217) (lf 99516071190661)) (node (lf 88521357631633) (lf 14832771277) (lf 3539287) (lf 88521357631633)) (node (lf 1532079) (lf 57731273252903) (lf 10604478492) (lf 1532079))) (node (node (lf 110512261111943) (lf 855784546461073558) (lf 17248755897) (lf 2064451)) (node (lf 100615582834823) (lf 1613893) (lf 3506473) (lf 100615582834823)) (node (lf 55528894341157) (lf 7583965257) (lf 3457383) (lf 55528894341157)) (node (lf 7449600047) (lf 62129454243913) (lf 1294403) (lf 7449600047)))) (node (node (node (lf 1597575) (lf 97318390276241) (lf 13429734148749316948012) (lf 105564391079976)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 16846282943) (lf 6493974569610265067656)) (node (lf 87421711769747) (lf 1646665) (lf 3473729) (lf 87421711769747)) (node (lf 56628540137479) (lf 1810525) (lf 3219847) (lf 56628540137479))) (node (node (lf 1105927) (lf 837769598330101906) (lf 16175194343) (lf 12080472116)) (node (lf 1946361877) (lf 106115691307167) (lf 3195139) (lf 1946361877)) (node (lf 855771900802187406) (lf 181426532745282) (lf 3244363) (lf 855771900802187406)) (node (lf 10920940888539839889416) (lf 57731139018789) (lf 98966247473176) (lf 10920940888539839889416))) (node (node (lf 40134925950983) (lf 34638307581975) (lf 141303419347153) (lf 126456722931776)) (node (lf 1237015) (lf 1441187618913386528) (lf 3408153) (lf 1237015)) (node (lf 88521223381137) (lf 13758931085) (lf 3440993) (lf 88521223381137)) (node (lf 4094042157) (lf 13208364209916567371814) (lf 100066027552796) (lf 4094042157))) (node (node (lf 92919001325701) (lf 12416639157) (lf 1769656) (lf 131954818023496)) (node (lf 1253401) (lf 6778626117) (lf 3326251) (lf 1253401)) (node (lf 99517413531813) (lf 114912724066449) (lf 3228009) (lf 99517413531813)) (node (lf 12819226791) (lf 62129454227497) (lf 15436333158) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 106114751733905) (lf 132507057823917) (lf 125355600674856)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 17181819070) (lf 7674638256168252850312)) (node (lf 1286173) (lf 12101532530700077023240) (lf 3178821) (lf 1286173)) (node (lf 100616656707719) (lf 139103053766813) (lf 83572547584016) (lf 100616656707719))) (node (node (lf 2617434119) (lf 33538661720085) (lf 16040911023) (lf 12214362166)) (node (lf 3557007381) (lf 12819325111) (lf 3326211) (lf 3557007381)) (node (lf 2214830105) (lf 1794255) (lf 3391829) (lf 2214830105)) (node (lf 101716168319113) (lf 13134550210374361710628) (lf 13087473688) (lf 101716168319113))) (node (node (lf 40134926082057) (lf 1396149973036613654) (lf 1153054011597390000) (lf 16913006656)) (node (lf 1677910023) (lf 1153027619828400288) (lf 3522841) (lf 1677910023)) (node (lf 417827) (lf 14027448519) (lf 3309923) (lf 417827)) (node (lf 11879686285) (lf 131407143297191) (lf 10469859356) (lf 11879686285))) (node (node (lf 110511187435657) (lf 12416639129) (lf 2072827) (lf 15772450916)) (node (lf 1261025489527685128) (lf 112713432342661) (lf 3506485) (lf 1261025489527685128)) (node (lf 125905424130181) (lf 119860928987282) (lf 3342703) (lf 125905424130181)) (node (lf 16040452239) (lf 13282160193960348811304) (lf 11274616867) (lf 16040452239)))) (node (node (node (lf 4630814725) (lf 3557187603) (lf 139104127590573) (lf 16912810024)) (node (lf 14161191059) (lf 35738221912093) (lf 17249050817) (lf 14161191059)) (node (lf 990879889489084564) (lf 119310502125705) (lf 3375433) (lf 990879889489084564)) (node (lf 127005875298439) (lf 761889) (lf 105562780467216) (lf 127005875298439))) (node (node (lf 13355786375) (lf 1387141674136010772) (lf 1974385) (lf 126456051843126)) (node (lf 99516071190675) (lf 12819292319) (lf 3547567) (lf 99516071190675)) (node (lf 2214797329) (lf 6241755205) (lf 3359063) (lf 2214797329)) (node (lf 828759099802157192) (lf 129757741858980) (lf 10201423896) (lf 828759099802157192))) (node (node (lf 84122371432583) (lf 855785096552530086) (lf 2056403) (lf 15302418532)) (node (lf 10256632912558071889926) (lf 1614019) (lf 3375401) (lf 10256632912558071889926)) (node (lf 55528357437477) (lf 16040714383) (lf 3506533) (lf 55528357437477)) (node (lf 15906218125) (lf 130857387475110) (lf 11275583528) (lf 15906218125))) (node (node (lf 95118293082253) (lf 12416622745) (lf 2056379) (lf 16913317990)) (node (lf 119307280507017) (lf 1630279) (lf 3473719) (lf 119307280507017)) (node (lf 1026915284316102788) (lf 22817767444) (lf 3457393) (lf 1026915284316102788)) (node (lf 35737416605737) (lf 1007723) (lf 13422362659) (lf 35737416605737))))) (node (node (node (node (lf 1106053) (lf 62126769446929) (lf 1941613) (lf 2064419)) (node (lf 113810124972175) (lf 7084382990303170461848) (lf 17249034479) (lf 16913399920)) (node (lf 7969822190145161576596) (lf 127007486189767) (lf 3375425) (lf 7969822190145161576596)) (node (lf 56628540153895) (lf 14564262040) (lf 3252619) (lf 56628540153895))) (node (node (lf 11074183301) (lf 12148170899) (lf 1957999) (lf 109963242962996)) (node (lf 1677893651) (lf 106115691405471) (lf 17248952513) (lf 1677893651)) (node (lf 7010483411371519295630) (lf 972888033719779464) (lf 3539273) (lf 7010483411371519295630)) (node (lf 26940786647049) (lf 15504023779) (lf 10604445720) (lf 26940786647049))) (node (node (lf 7305658333200028598407) (lf 101167217803412) (lf 13577312605488510795824) (lf 13087801408)) (node (lf 99516339626117) (lf 1441187619047702576) (lf 3178773) (lf 99516339626117)) (node (lf 88521357598865) (lf 15906513101) (lf 3318163) (lf 88521357598865)) (node (lf 128655344124076) (lf 56631493189671) (lf 10469269532) (lf 128655344124076))) (node (node (lf 84122371432581) (lf 106115288719541) (lf 2097368) (lf 2064579)) (node (lf 100615985488019) (lf 5167980613) (lf 3522857) (lf 100615985488019)) (node (lf 55528894275589) (lf 7583965201) (lf 3506535) (lf 55528894275589)) (node (lf 11879702695) (lf 62129454243881) (lf 1597598) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 13429720636300764741676) (lf 11274838056)) (node (lf 7674566190327676371080) (lf 12819325107) (lf 17181917422) (lf 7674566190327676371080)) (node (lf 102815008792731) (lf 40136939708425) (lf 3506497) (lf 102815008792731)) (node (lf 100617059377319) (lf 761933) (lf 3309947) (lf 100617059377319))) (node (node (lf 1543577607) (lf 1482805) (lf 16175194319) (lf 131953475846196)) (node (lf 1677893637) (lf 12953575599) (lf 3227907) (lf 1677893637)) (node (lf 855771900802154638) (lf 1695949) (lf 3293515) (lf 855771900802154638)) (node (lf 10920940892388331929608) (lf 59930162274341) (lf 100065759117336) (lf 10920940892388331929608))) (node (node (lf 22541666164741) (lf 1396149973036711974) (lf 141303419347121) (lf 12885778496)) (node (lf 30238247673875) (lf 869299194036617376) (lf 3424537) (lf 30238247673875)) (node (lf 106113677893785) (lf 15906611405) (lf 3473761) (lf 106113677893785)) (node (lf 7315267629) (lf 13208337187768711561254) (lf 105563585773596) (lf 7315267629))) (node (node (lf 110511187370117) (lf 12953526455) (lf 17181638840) (lf 16913072200)) (node (lf 18143619751945) (lf 6778560517) (lf 3375413) (lf 18143619751945)) (node (lf 125905692598437) (lf 132505178546321) (lf 3178861) (lf 125905692598437)) (node (lf 11745419407) (lf 57731139051561) (lf 1294443) (lf 11745419407)))) (node (node (node (lf 4630585349) (lf 1466419) (lf 139104396091597) (lf 126455112319016)) (node (lf 7674638256168252833928) (lf 35738222026781) (lf 16779165886) (lf 7674638256168252833928)) (node (lf 33537319477269) (lf 12101532530700077006856) (lf 3227973) (lf 33537319477269)) (node (lf 127005875314855) (lf 139103053652125) (lf 9663963152) (lf 127005875314855))) (node (node (lf 4764917767) (lf 1387141674136125476) (lf 131407143362735) (lf 13087719478)) (node (lf 3556941829) (lf 12819325087) (lf 3350935) (lf 3556941829)) (node (lf 2214830097) (lf 1925327) (lf 3473749) (lf 2214830097)) (node (lf 828759099802173604) (lf 13134568224772871192612) (lf 109961363914776) (lf 828759099802173604))) (node (node (lf 79790579942186610048679940) (lf 11437260579116744491030) (lf 811059) (lf 13422362691)) (node (lf 3691192343) (lf 565315) (lf 3227941) (lf 3691192343)) (node (lf 811043) (lf 16040730831) (lf 3375461) (lf 811043)) (node (lf 15906250925) (lf 130857387704518) (lf 131951865233436) (lf 15906250925))) (node (node (lf 110512261177481) (lf 12953526453) (lf 16980599003) (lf 131956697071716)) (node (lf 1261025489527668744) (lf 125907571875973) (lf 3522869) (lf 1261025489527668744)) (node (lf 125906229502117) (lf 6241689621) (lf 3375473) (lf 125906229502117)) (node (lf 1450033) (lf 893035) (lf 12080021539) (lf 1450033)))) (node (node (node (lf 11074084997) (lf 3959873587) (lf 130307497500845) (lf 100067638165556)) (node (lf 12013756563) (lf 1564735) (lf 2105585) (lf 12013756563)) (node (lf 990879889489084556) (lf 119311039013061) (lf 3408201) (lf 990879889489084556)) (node (lf 819750800968704134) (lf 193520221159456) (lf 125353990062096) (lf 819750800968704134))) (node (node (lf 11208351879) (lf 101167217918116) (lf 62129856946225) (lf 12214689846)) (node (lf 99516339626131) (lf 12819226783) (lf 3383707) (lf 99516339626131)) (node (lf 4362346521) (lf 7315497029) (lf 3408215) (lf 4362346521)) (node (lf 10994736881380318609442) (lf 125909249589412) (lf 15771828248) (lf 10994736881380318609442))) (node (node (lf 92918464454791) (lf 855785096552530070) (lf 2056371) (lf 15435874371)) (node (lf 87421443301523) (lf 1630403) (lf 3408169) (lf 87421443301523)) (node (lf 29139809902597) (lf 1071971074416623758) (lf 3539301) (lf 29139809902597)) (node (lf 1433647) (lf 62129454243941) (lf 12080889908) (lf 1433647))) (node (node (lf 112710479126669) (lf 106115288604825) (lf 1153060609606910172) (lf 16107044971)) (node (lf 119309428007063) (lf 6912811079) (lf 3506487) (lf 119309428007063)) (node (lf 1368103) (lf 22817570836) (lf 3482023) (lf 1368103)) (node (lf 62126769446957) (lf 1941739) (lf 15301640227) (lf 62126769446957))))) (node (node (node (node (lf 1204357) (lf 132503030849681) (lf 62129722662989) (lf 98967321215016)) (node (lf 96217938911367) (lf 4228358203) (lf 17249034431) (lf 96217938911367)) (node (lf 7969822190145161576584) (lf 127007083520135) (lf 3408193) (lf 7969822190145161576584)) (node (lf 56627600613383) (lf 14832853203) (lf 3449251) (lf 56627600613383))) (node (node (lf 13221666949) (lf 12550856883) (lf 62129856897071) (lf 125356405981236)) (node (lf 1946329107) (lf 12953575611) (lf 3162371) (lf 1946329107)) (node (lf 720663361889681550) (lf 972891882211819656) (lf 3162443) (lf 720663361889681550)) (node (lf 10920688686960707141640) (lf 1053968771944571074) (lf 10200834072) (lf 10920688686960707141640))) (node (node (lf 1122313) (lf 1499191) (lf 13577312605488242360368) (lf 109964048269376)) (node (lf 702645114753925252) (lf 1441187619047702560) (lf 3211543) (lf 702645114753925252)) (node (lf 106113677910169) (lf 14832738501) (lf 3375457) (lf 106113677910169)) (node (lf 1417261) (lf 61029808136231) (lf 92369446043676) (lf 1417261))) (node (node (lf 92918464454789) (lf 101717107974313) (lf 2097336) (lf 125357748158536)) (node (lf 100615985488007) (lf 6778593349) (lf 3244331) (lf 100615985488007)) (node (lf 88255274378863047984037892) (lf 114912858284177) (lf 3539303) (lf 88255274378863047984037892)) (node (lf 12819243183) (lf 57731273269289) (lf 13423067208) (lf 12819243183)))) (node (node (node (lf 106662426886276) (lf 132504104607917) (lf 139104396091621) (lf 13087604776)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 140754267521214) (lf 7674638247921714299016)) (node (lf 120407194837147) (lf 12101532530700077023300) (lf 3522881) (lf 120407194837147)) (node (lf 96218610196615) (lf 761885) (lf 3416479) (lf 96218610196615))) (node (node (lf 2617319431) (lf 33538661834789) (lf 16175194287) (lf 16912908340)) (node (lf 3556974613) (lf 12953575583) (lf 3252619) (lf 3556974613)) (node (lf 855771350710796430) (lf 1679555) (lf 3342667) (lf 855771350710796430)) (node (lf 10920940892388331913224) (lf 13134568226422340206660) (lf 105563317338136) (lf 10920940892388331913224))) (node (node (lf 22541666230281) (lf 1396149973036711958) (lf 1153054011731837136) (lf 15772155968)) (node (lf 1677910035) (lf 1153027620231119008) (lf 3473689) (lf 1677910035)) (node (lf 303139) (lf 15906480269) (lf 3514795) (lf 303139)) (node (lf 4094009381) (lf 13208364209916567142438) (lf 109961632350236) (lf 4094009381))) (node (node (lf 110512261111941) (lf 101717107875993) (lf 2056315) (lf 126459138850916)) (node (lf 1261025489527685140) (lf 97926681079912863791333380) (lf 3391797) (lf 1261025489527685140)) (node (lf 99517145063557) (lf 1080978823360118984) (lf 3309933) (lf 99517145063557)) (node (lf 16040452263) (lf 62129453998121) (lf 16107421808) (lf 16040452263)))) (node (node (node (lf 2483200005) (lf 3691421747) (lf 139104396091565) (lf 11275165736)) (node (lf 1543675923) (lf 35738221977645) (lf 2105597) (lf 1543675923)) (node (lf 86322065875085) (lf 114912455614661) (lf 3227975) (lf 86322065875085)) (node (lf 127004935774343) (lf 138553297944780) (lf 98965710602256) (lf 127004935774343))) (node (node (lf 4765048839) (lf 1387141674136125460) (lf 16040714415) (lf 109963377180726)) (node (lf 83417800140907063963435012) (lf 105015642808479) (lf 3416479) (lf 83417800140907063963435012)) (node (lf 4362346525) (lf 1053962173398220994) (lf 3490133) (lf 4362346525)) (node (lf 828755251310133384) (lf 13134568226422339960868) (lf 125354526933016) (lf 828755251310133384))) (node (node (lf 79791760533807327459983364) (lf 105015777091751) (lf 203417839222834) (lf 13423370312)) (node (lf 3691175955) (lf 581699) (lf 3309861) (lf 3691175955)) (node (lf 1351717) (lf 16040714439) (lf 3391845) (lf 1351717)) (node (lf 11611185293) (lf 130857387704486) (lf 16912711708) (lf 11611185293))) (node (node (lf 110512261243017) (lf 101716973658265) (lf 16980598971) (lf 16913301604)) (node (lf 101715094462613) (lf 918844288368394372) (lf 3359031) (lf 101715094462613)) (node (lf 125906229436549) (lf 22817767492) (lf 3408241) (lf 125906229436549)) (node (lf 35737416622121) (lf 909419) (lf 12214255651) (lf 35737416622121)))) (node (node (node (lf 13221568645) (lf 3691405331) (lf 8855504637150434525356) (lf 105565196386356)) (node (lf 14161240211) (lf 35738356244535) (lf 2105537) (lf 14161240211)) (node (lf 990879889489035404) (lf 119310502109321) (lf 3424585) (lf 990879889489035404)) (node (lf 1035923583082487942) (lf 1859683) (lf 126453501706256) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 101167217918100) (lf 62129454063665) (lf 131953610063926)) (node (lf 86321931657349) (lf 7084410014100092207262) (lf 3178761) (lf 86321931657349)) (node (lf 4362346513) (lf 7315628109) (lf 3473751) (lf 4362346513)) (node (lf 1433773) (lf 129757741613220) (lf 131951596797976) (lf 1433773))) (node (node (lf 92919001325703) (lf 828762948696850582) (lf 1859763) (lf 16107044931)) (node (lf 87421443301511) (lf 1728707) (lf 3424553) (lf 87421443301511)) (node (lf 55528894308389) (lf 1712209) (lf 3359079) (lf 55528894308389)) (node (lf 4228259887) (lf 57731273498697) (lf 12215107638) (lf 4228259887))) (node (node (lf 112711552966797) (lf 12953526441) (lf 140754468946156) (lf 16108052592)) (node (lf 119309428072601) (lf 4899528711) (lf 3522871) (lf 119309428072601)) (node (lf 30239724216359) (lf 581655) (lf 3539313) (lf 30239724216359)) (node (lf 35737416572945) (lf 1958123) (lf 15435874339) (lf 35737416572945))))) (node (node (node (node (lf 1597573) (lf 106114751766697) (lf 62129722662957) (lf 100066832859176)) (node (lf 927837190414786694) (lf 8254890043) (lf 17248936127) (lf 927837190414786694)) (node (lf 7969822190145161560200) (lf 927851487757353094) (lf 3440961) (lf 7969822190145161560200)) (node (lf 56628540203047) (lf 14698569883) (lf 3187075) (lf 56628540203047))) (node (node (lf 13221798021) (lf 12282388627) (lf 1648379043718709294) (lf 126455917625396)) (node (lf 3556941843) (lf 12953575607) (lf 3187075) (lf 3556941843)) (node (lf 855771900802187414) (lf 972891882211803272) (lf 3195211) (lf 855771900802187414)) (node (lf 10920940892388331929636) (lf 1876069) (lf 92369177608216) (lf 10920940892388331929636))) (node (node (lf 22541666164743) (lf 34638307680295) (lf 13577312604388730732592) (lf 125357211287616)) (node (lf 810733704834072708) (lf 1441187619047604256) (lf 3375385) (lf 810733704834072708)) (node (lf 106113677910161) (lf 15906480325) (lf 3408225) (lf 106113677910161)) (node (lf 3288703013) (lf 13208364209916567371846) (lf 98966515908636) (lf 3288703013))) (node (node (lf 110510650499205) (lf 101717107974297) (lf 17181638840) (lf 126457259802696)) (node (lf 711652314142883974) (lf 4899512325) (lf 3309867) (lf 711652314142883974)) (node (lf 88255274414894044026257412) (lf 132505178579145) (lf 3211625) (lf 88255274414894044026257412)) (node (lf 16040468655) (lf 62129454227529) (lf 15302115428) (lf 16040468655)))) (node (node (node (lf 1089541) (lf 132503030833297) (lf 132507057823949) (lf 109962437656616)) (node (lf 7674638256168252850316) (lf 1126004372998078618) (lf 17181917374) (lf 7674638256168252850316)) (node (lf 120407060603027) (lf 12101532526851584983048) (lf 3547567) (lf 120407060603027)) (node (lf 127005338443943) (lf 6241755165) (lf 3383707) (lf 127005338443943))) (node (node (lf 4764803079) (lf 29140480991253) (lf 16040911055) (lf 105565330604086)) (node (lf 1946329093) (lf 105015911309471) (lf 3293443) (lf 1946329093)) (node (lf 1318945) (lf 1794253) (lf 3375445) (lf 1318945)) (node (lf 101716705222823) (lf 13134568226422340206628) (lf 10201096216) (lf 101716705222823))) (node (node (lf 40134926016521) (lf 1396146124410372118) (lf 1153054011731607728) (lf 131954281152576)) (node (lf 30238247673863) (lf 9445602264933327044768) (lf 3490073) (lf 30238247673863)) (node (lf 319523) (lf 8707854109071898083468) (lf 3539297) (lf 319523)) (node (lf 11879686309) (lf 127008828350631) (lf 125354795368476) (lf 11879686309))) (node (node (lf 92919001391241) (lf 12416639145) (lf 207815952908346) (lf 15301697636)) (node (lf 1261021641035644936) (lf 125907840344261) (lf 3473717) (lf 1261021641035644936)) (node (lf 125906229469349) (lf 1080978823360118928) (lf 3244399) (lf 125906229469349)) (node (lf 16040583343) (lf 13282128667113555558440) (lf 2064542) (lf 16040583343)))) (node (node (node (lf 4630683653) (lf 3959857203) (lf 132507057627309) (lf 131952670539816)) (node (lf 10134659219) (lf 35738221977629) (lf 17249050865) (lf 10134659219)) (node (lf 720662262378037388) (lf 119310502125765) (lf 3342663) (lf 720662262378037388)) (node (lf 127005875364007) (lf 761937) (lf 100065222246416) (lf 127005875364007))) (node (node (lf 11208302727) (lf 1387137825643986964) (lf 8855513644349823500462) (lf 125356540198966)) (node (lf 86321931657363) (lf 12819292335) (lf 3514795) (lf 86321931657363)) (node (lf 35736342700049) (lf 1679437) (lf 3539285) (lf 35736342700049)) (node (lf 828759099802173576) (lf 129757741859012) (lf 126454038577176) (lf 828759099802173576))) (node (node (lf 79791760605864921497911300) (lf 101717107859607) (lf 2056419) (lf 15301640259)) (node (lf 3691175943) (lf 811075) (lf 3326245) (lf 3691175943)) (node (lf 29140078370853) (lf 13893165199) (lf 3457381) (lf 29140078370853)) (node (lf 15906218149) (lf 127008761233574) (lf 1294371) (lf 15906218149))) (node (node (lf 86321394720901) (lf 12416622761) (lf 2056411) (lf 131956831289446)) (node (lf 119307280507029) (lf 1026932878448541828) (lf 3408183) (lf 119307280507029)) (node (lf 810742502202318980) (lf 186923151294484) (lf 3441009) (lf 810742502202318980)) (node (lf 62126769446959) (lf 876643) (lf 12885426211) (lf 62126769446959)))) (node (node (node (lf 11074117765) (lf 12282405043) (lf 9298240007368015970476) (lf 12080144436)) (node (lf 1220629) (lf 35738356211759) (lf 17249050865) (lf 1220629)) (node (lf 87421577519247) (lf 972891882211819716) (lf 3457353) (lf 87421577519247)) (node (lf 1384489) (lf 6913040483) (lf 16912613392) (lf 1384489))) (node (node (lf 13355901063) (lf 828761849185206420) (lf 13577312605488510992464) (lf 16912924726)) (node (lf 99516339658901) (lf 1581121) (lf 3227913) (lf 99516339658901)) (node (lf 88521357631641) (lf 14027432133) (lf 3490135) (lf 88521357631641)) (node (lf 1532077) (lf 1892455) (lf 16912678936) (lf 1532077))) (node (node (lf 110511187370119) (lf 855785096552431766) (lf 137454121795762) (lf 16107724912)) (node (lf 100615985504407) (lf 1859779) (lf 3457321) (lf 100615985504407)) (node (lf 55528088969221) (lf 7583965261) (lf 3408231) (lf 55528088969221)) (node (lf 4228243495) (lf 57731273498665) (lf 12886196288) (lf 4228243495))) (node (node (lf 87420906365063) (lf 12953526425) (lf 140754468946140) (lf 2064491)) (node (lf 6789122479188201341064) (lf 6912794631) (lf 3211583) (lf 6789122479188201341064)) (node (lf 56628003282983) (lf 22951804950) (lf 3359091) (lf 56628003282983)) (node (lf 62126769446953) (lf 1925347) (lf 1925155) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1522237c3f908dd 0x1a1e26586858b0a 0x90a344c21f04b5 0x70a0b6c0c302da) (w 0x32152c2a50556 0x155202fc05f00d6 0x2b411a42ab8b1a 0x163c29c4555842a)) (q (w 0x13d2346c5190d17 0x1a46263868f8b1e 0x2b410a80ed049a 0x11c02580008d27) (w 0x21e0f880868d2b 0x3b234bc45d07a9 0x1a2c263469981a6 0x2e4060800c8d37))) (q (q (w 0x9040d8823c8d3b 0x1a7e14086088363 0xa8e15182a90385 0x11fa154c39f078d) (w 0x1412350c4710932 0x9fc34f46a38b1a 0x127424a86508d3f 0x1a9e238847e8d4b)) (q (w 0x1152354c58f0a89 0x11aa2bfc4bb0afe 0x15ec29e46ab84ee 0x1a3c27546ad8ac2) (w 0x1ac615c825e8d5f 0x14c2359c2b904b5 0x1ade2a386b58b1a 0x13b2354c6a90a71)))) (q (q (q (w 0x1acc31746b98d46 0x169c13e85ac8d77 0xa04302469f8d3e 0x11c423e46bd84f2) (w 0x10e0ca80428d7f 0x140a06cc4c501b1 0xe0431144c58d1e 0x49609f81248d83)) (q (w 0x1202361c215046d 0x150c29546c5881a 0x1b1e0dd832909ce 0xb3a364c2230479) (w 0x13a2167c145055a 0xc92274c1bb0966 0x70a365c323067e 0x163427646cd839e))) (q (q (w 0xe4c20984808d9f 0x14d42a684f08827 0xdec369c2370da3 0x14ca36bc2150dab) (w 0xec41bd85570af6 0x1b6e35b839a8db3 0x70a36ec19307b1 0x1ae416446df8562)) (q (w 0x1b862a685348d73 0x1192371c49508c9 0x163c2ae46e584ee 0x139e27381ba8dcf) (w 0x1ba625d855d078d 0x8f22f1c5e30019 0x52c16846eb843e 0x7fc35c82388ddb))))) (q (q (q (q (w 0x1c408046b982ba 0x1bc60a1812a8ddf 0x1bce2d482690b55 0x1bcc13882790c35) (w 0x7a40f182ca8de7 0x2f405b800c8597 0x13b42c684da8deb 0xfa411981a70def)) (q (w 0x41a37cc15d03fe 0xd1c20f46fb817a 0x15242c2851c8dfb 0x122a37fc3110a93) (w 0x160c255470188e2 0x107a381c00109ca 0x1c161db83bb03ae 0x107c0e981d70371))) (q (q (w 0x15dc2c284dc8e0f 0x1c2e22d84928e13 0x89c22f848504b5 0x1c3e10a82328e1b) (w 0x146a388c5830a51 0x16fa389c5310b1a 0x1adc1ba4715892a 0x1940dc46b78736)) (q (w 0x1c5e10a824a80cb 0x1bf2258c4b30961 0x6e41dd81d30896 0x112e13b816f0772) (w 0x12ce25a853106e9 0x14fa37ec22508bd 0x1c6e27d87198a9a 0x34364c0bb0d91)))) (q (q (q (w 0x5740d3471d82da 0x70a390c3e90e3f 0x2c41bc4723844a 0xfac1d84725871a) (w 0x1c042df472782ba 0x191238ac3d10e2a 0xe6a394c64705ca 0x74c226472b86c2)) (q (w 0x6bc0cd472d889e 0x11e40e141af83c6 0x1cc638d824e8e5f 0x1384399c54d0a41) (w 0xfb41b081ab0622 0x12e4268473583fe 0x1cde172837489a3 0x239cc0a90b8d))) (q (q (w 0x1cf6256873b8956 0xc3a39fc53106f1 0x42c093474187d6 0x1d1602680f08e87) (w 0x8ea3a0c0510e81 0x1a1426e4747843e 0x12e427144dd8736 0x13f625c84fc89c7)) (q (w 0xc461b083ed0621 0x1b0a08dc10b0235 0x12e42794685815a 0x1b0e38181ba89e7) (w 0xeec00e834705e9 0x1c0e0b7844b0772 0x6ea3a4c0ad0e7d 0x14a4194474b89ca)))))) (q (q (q (q (q (w 0x15e62bd85788e9b 0xe6c223854b8a96 0xe6c2a4830c8e9f 0x15261b082e507ce) (w 0x1d4617283e70619 0x1d4e24a849b0d05 0x13223aac0510e69 0x146a276c4ed0b1a)) (q (w 0x7fc39047578556 0x1d6e298837a8eb3 0x8da3aec0230479 0xe342a4475f815a) (w 0x147e2bd851e8a93 0x2b439c4761899a 0x26e04d82288e73 0x1d1a114c76101e5))) (q (q (w 0x8a4188476184d2 0x9a4344422980a2 0x1d8e20c83b88623 0xdea3a4c58d0e91) (w 0x13223b2c3bb05c2 0xe2c1ba47678d6a 0x129c25280008ed3 0x4b6086812c8ed7)) (q (w 0x1cfa3b6c2770e39 0x9cc328476f896a 0x4ec109823f0ee3 0x3bc078824f013e) (w 0x12ec25b84c709f6 0x34c1bf85390a7e 0x5ec17c87610c7e 0xb2432847738e2a)))) (q (q (q (w 0xdec23480eb04e6 0x19d41dd82e1062e 0x13940dd81cd02b2 0x87434a84ab095a) (w 0x14bc27d824f0436 0x14fc25d84b70a06 0x34c0ed837f0a72 0x5ec17c863f0336)) (q (w 0x1984301867f0082 0x14433581a302aa 0x5541e787610c32 0x17541c6837881d7) (w 0x8ea0edc09f039b 0x12dc27d824f0426 0x18fc069837f0a7e 0x1dcc075819304ee))) (q (q (w 0x1c540bd82f902aa 0x1c74165819a81d7 0x4ec09886510baa 0x27c11e42cb825e) (w 0x19d238ec2cb01da 0x69c341870507d2 0x7e41b5831506d2 0x13940a081bb0122)) (q (w 0x12ac05484ad0baa 0x3b42f7866b0b3e 0x13434a81eb03c6 0x66c09d829f00a2) (w 0x9cc13b86510c32 0x84c10d821d0e3a 0x136427d8251049e 0x14fc25d84b7098e))))) (q (q (q (q (w 0x18fc069837f0a72 0x1040bd82f905b6 0x180c340867f079e 0x1c320ddc0450cc2) (w 0x8c0068099012e 0x87c1e78761047a 0xb6c020826908ca 0x4ec3b882ca862b)) (q (w 0x14e425d84c701e2 0x18fc0dd80d306fe 0xbe416d80eb062a 0x13aa075c7150082) (w 0x34c342837f0d16 0xb2e2bd84de8377 0x3cc0d28315899a 0x14a425684ab0d2a))) (q (q (w 0xc0c19a83370652 0x1d4c3aa81ff0cd6 0x334249849108ee 0x5ec17c82db06fe) (w 0x180c340867f07a2 0x46a0d2c13b0cc2 0x11340e18421069a 0xdac19384610e5a)) (q (w 0xbb41d387590d06 0x50425284a70a22 0x4335859f0bde 0x11c02680cd0baa) (w 0xb84009804500a2 0x3b439283890716 0x14bc39f875b01e6 0x12ec25a84c709b2)))) (q (q (q (w 0x4ec0d285390a76 0x9ac12a86190ca2 0x6ec31f8193032e 0x1a041e8817b05f2) (w 0x46e05686610c06 0x34c34c869b06fd 0x43c0a081268377 0xa5c19a800d0baa)) (q (w 0x167c164830305e6 0x14402681a30cd6 0x132428280f30bde 0xd1c1bd8531096a) (w 0x19d41dd83b905c2 0x95c12a861902ba 0x4ec0dd863f0326 0xf3c02082f905b6))) (q (q (w 0x46c0aa80ad0d02 0x43e38a80eb0c5a 0xdfc1cc87490a75 0x9ac31f80d30376) (w 0x2b417c810f0ca2 0x43e38a80eb0c5a 0x1d3208dc6a508c9 0x33400084ab095a)) (q (w 0x3cc07680470096 0xe2c09d80ad098e 0x5741dd86748347 0xae40d2425582aa) (w 0x18fc0c986190bde 0xbe4056813b0376 0x12d40d1873e834b 0x69429c853b0976))))))) (q (q (q (q (q (q (w 0x18fc0c9861904aa 0xc5c08d813b0376 0x2b408784690706 0xf3c17c80eb0c5a) (w 0x1984301867f0e2a 0x43e398837e81d7 0x3b20d1c4010e5d 0x2a40d2c3790ece)) (q (w 0x5340a8875e84ab 0x33e06780f084af 0x141c18bc5850995 0xde425c85368803) (w 0x113624a80ea8843 0x1232210c4210a19 0xf4438044a588e2 0x14c2075c0eb089a))) (q (q (w 0xa5c39282c90d46 0x129e14d8250889b 0x124a255c70b0479 0x125431644ad8572) (w 0x12de0758279096b 0x1a740cd81e90955 0x19d409a85488957 0x12ac3b687030baa)) (q (w 0x10416d82f90d4a 0x19ac07583d1079e 0x1a7424a86eb0ea6 0xe041838333096a) (w 0x10416d84b708d2 0x1c0431644ab81d6 0xf44255846504f2 0x15641da44ab81d6)))) (q (q (q (w 0xd843a944b78a9a 0x12ee28d830d0973 0x138435287590ea5 0xfac18685210a9a) (w 0x12439d44cb85ca 0x1d4c29487350b06 0x29c05983290d4a 0x14c41ba837b0716)) (q (w 0x1d4a25dc4bb0b1a 0x198430184bb07da 0x11e422f44bb8cfe 0x5dc112800506e2) (w 0xedc1dd84110386 0x19d425d82e10e0a 0xb6c17c817b0996 0x65c255822b079e))) (q (q (w 0x19ac25c81930c32 0xb6c18383310656 0xdc422f432b8082 0x12e6027873488f3) (w 0x9c423284950655 0xe04234432b81d6 0x3ac265c2710977 0xcac199830689bf)) (q (w 0xcae02082db09be 0x13d4199c58f09b1 0x138624a870089bf 0x4fc2f744e587a2) (w 0x17c084812289eb 0x43c06481010bde 0x10437a82f902f6 0x2442cf405f85b6))))) (q (q (q (q (w 0x1cd425c8351008a 0x7a402f866b060e 0x6bc0cd861903d6 0xbe40bd84690502) (w 0x1d4c10a804105b6 0xcac31f80eb0d4a 0x11e202fc4e50956 0x42c04d8109090a)) (q (w 0x3242f781250256 0xc1c1988357021e 0xbe40bd805f0702 0x854115804105b6) (w 0xcac31f83cf01d6 0x139427a84e50956 0x1b6c392405f81d6 0x19ac1b08091871a))) (q (q (w 0x7fc22641238baa 0xe0423482810c32 0x175409a87530246 0x12ac27286a500be) (w 0x4ac2f7405f81d6 0x3ec0cd81eb03d2 0x1194231828101fa 0x3ac02084e500be)) (q (w 0x27c1bc405f8656 0xa0403a810681d7 0x7f416441238702 0x94c38d837e835f) (w 0x94e13c846883d3 0xcae16384c504a1 0x69a198c26908c9 0x4fc091435189c6)))) (q (q (q (w 0x8dc22983ae86af 0x6ac18a80f2879f 0xe0a226c05107da 0x2a42e444798606) (w 0x12ae3898312890b 0x12e610f875d0ec1 0xdea272c2e506f5 0x1aec2ef45218e52)) (q (w 0x1a3418745298192 0x14e61d183d48a63 0xf2a2a4c5850aed 0x14fc229854d0ac6) (w 0xa8a0f4c37f03d2 0x83616682d1041a 0x157229fc57b0ac1 0x1ac37d43338666))) (q (q (w 0x12de25b85348abb 0x90a29ac57b0aad 0x152428e4557817e 0xb4410582a28a3b) (w 0x42c147420b859a 0x1526206847c8547 0xf5a0f2c1e50d99 0x115c24640398072)) (q (w 0x15de22e823a8ac3 0x22bdc45d047d 0xadc36f44b18962 0x163e0ba823e8b0b) (w 0x12342e4c1ed04b1 0xf2215bc471056e 0x14742224695873e 0x1a6e21184928a3b)))))) (q (q (q (q (q (w 0x4aa286c50f0a19 0x7ae15a825f03d6 0xf2a287c5850d11 0x1a2234ec2fb073e) (w 0x20c1ad4689854e 0x167c100868286b7 0x1aee01e82588d47 0x68a25bc4b706e9)) (q (w 0x1b36248848f085a 0xbb419487110a25 0x87c06f86b28a27 0x70c159848e8dbf) (w 0xb9433a46f58346 0x7540bc46fb8cd6 0xd64043401f803e 0x7561fe8436810f))) (q (q (w 0xc1a1d2c2df0749 0xb741b8430785b6 0xbde16c82f686e3 0x107217ac2d905e9) (w 0xfec20f441d87f6 0x26e146809a883f 0x1b7a131c2630d11 0xfcc205426784ce)) (q (w 0x10261f98408851b 0xc02176c2d305d9 0xfd4213430185aa 0xe861fb83a08817) (w 0x59a0b2c14d02c9 0x9a425c4167829a 0x10de1ee869c884f 0x14a21fdc3fb0e0d)))) (q (q (q (w 0x51c10544b981a6 0x82e2578000828f 0xca2000c4a90001 0x149c19444a98a4a) (w 0x14962958328895f 0xe82194c52d0651 0x160422a43a18aa2 0x11be2c5846e88ab)) (q (w 0x133a22ac58d08a9 0x161c25444cf8a9a 0x62c480008953 0x12fa257c589095d) (w 0x160c26944bf8b06 0x14562c1851489a7 0x82a293c5830ad1 0x150c292420b8a86))) (q (q (w 0x135e28084d68a4b 0x32260c5010981 0xb6400642dd85ba 0xb6e16d800c85b3) (w 0x3216fc2df0019 0x1834006432d865a 0x14a632c800c8a03 0x32295c6550019)) (q (w 0x198c006452d8c86 0x153632f800c8a87 0x322a8c6330019 0x188400645698b62) (w 0x2e0058334801b 0xcd2003c0070669 0x54c1d040098012 0xe860ae83ce866b))))) (q (q (q (q (w 0x17521dac15d0769 0x161412d43cf852e 0x188c17d86268b03 0x161e09d872a8b07) (w 0x7e121801f0239 0xdda2c4c3610625 0x138c0d643778ece 0x16361af874e8b17)) (q (w 0x16c60bf81850d85 0xca2306c471091d 0x60c34a462186be 0xa8e11082a28c67) (w 0x1102321c1ff0591 0x69a32ac3f307ea 0xa3232cc14f029a 0xde2146c5250ada))) (q (q (w 0x874126456d8732 0x1112065c0cb0cbf 0x20c04746638846 0x23e0c183ca8107) (w 0x14b2344c34b08fd 0x14b600380090016 0x1a7602882e50625 0x183236fc181049d)) (q (w 0xd9404947038932 0x19e03b8067000e 0x24e03f80790111 0x3c2383c35f0735) (w 0xb4c1ba470b80a2 0x12a42b584088e1b 0x125c380440987e6 0xae430644a98852)))) (q (q (q (w 0xb5416987408ad7 0x1c4e22983ca8e23 0x3ca019c0330795 0xca38ac04b0156) (w 0x28c39e40338062 0xcf41d6471b8e9a 0x1c7615c85ee867b 0xb6223dc40308f5)) (q (w 0x11c067472b804e 0x2c0048528819f 0xc540d64529800e 0x1934296472d81e6) (w 0x1cbe20a86be8a5b 0x7d60fa81f909cd 0x124a0fcc4970e5d 0x1bfc1cd472f88ae))) (q (q (w 0x1cc626880f08dff 0xc4e266851f0625 0xf5c1e981ed0385 0x11fc20a845708ea) (w 0x109c0bc44758902 0xf520bcc2690e8e 0x10a4245873b88ae 0x115c1e9473f8936)) (q (w 0x1cfc214805f0916 0x1a44128473f8936 0x127c209469181e2 0x1d0624a86be8827) (w 0x6ac18ac31501e1 0x11fc1c484b28e8f 0x242a6474988e2 0xc8a2a6c67d0016)))))))) (q (q (q (q (q (q (q (w 0x66a17bc6cb05ee 0x1d561eb83d303da 0xdbe19286cb06dd 0x7521d2c3ff0749) (w 0x1a243a043ff83de 0x1d6e1c4847e8d13 0x68c0e182b30919 0x1232102c20f040a)) (q (w 0x1d823aec42d0576 0x11c40bc847d03ae 0x8142274179892a 0x113e24d8462840b) (w 0x92a3b6c4030e81 0x93a3b8c29f030e 0xc3432947738312 0xf523bac2d505a6))) (q (q (w 0x8f202fc3d300be 0xdc422f4777817e 0xe601b80388ef3 0x1040f683d10339) (w 0xf46031810683db 0x1dee10183630e9d 0x152e222854b0735 0xbb23bec57b0775)) (q (w 0xee2176c76b0a22 0xb32288c41102e6 0xb9425b477f855a 0x1e0609a8090896f) (w 0xeda3c1c49b08c9 0x78c04447858746 0x1722040c19b0102 0x1aec18841e383de)))) (q (q (q (w 0xa9c3064311843e 0x172601e819c854f 0xf2a35dc3a300bd 0x127424746ad8d5a) (w 0x1e26345837e8f0f 0x1e2e0a781510495 0x117a3c6c0d306fd 0xddc076478f8746)) (q (w 0x2a4098838d06ef 0x1e4626880ec8263 0xdea3c9c13b01d9 0x12543304795815a) (w 0x1e6616a878c8f2f 0x1e6e24881f10255 0xc0e217830307a5 0x1e7613a816f0485))) (q (q (w 0x23a3cfc0b10469 0x1afa047c2d705aa 0x10ac24847a1881a 0x1e9620c86be8f47) (w 0x156a3d3c28108d1 0x2b40dd435186a2 0x1eae238875c8f53 0x1bba3d6c27908c9)) (q (w 0x1bc07f46ef8286 0x125430647af8286 0x1ece26d81ac8f63 0x40a3dac3e5011d) (w 0x1e32081c27f0296 0xfb4028830f0d1a 0x9dc13c860b0b5e 0x1c320a5c2d305aa))))) (q (q (q (q (w 0xb4c3ca430f8712 0xc341cb83748d1b 0xfac2ac87330dc2 0xb5c16982d50e4e) (w 0x7fc28e830c8ab3 0x10a432e836107da 0x156432b86bb0846 0x9fc14086410c16)) (q (w 0xb541c0865308ca 0x127c330451d85a6 0x122c1ff848e8e1b 0xc3e18786c487ff) (w 0x1e9a362c28108c9 0x1a3430f47278702 0x1e9e0ec841e8f2b 0x1ea23dbc3a30775))) (q (q (w 0x187c2d786410276 0x1194372828104fa 0x118a3d4c63105aa 0xa6c3d847b98702) (w 0x7fc09d82c70f77 0x187c33082730c82 0x143435a84650d1a 0x16bc3cc85410a76)) (q (w 0x1ea430586310f72 0x52c28e861e8f7b 0x16bc32d846508c6 0x1a2c37387990f6a) (w 0xd841f687750a32 0x1ea430587bd0ca6 0x7fc222414b8c62 0x1ef613f846a8eeb)))) (q (q (q (w 0x118a0a5c7970295 0x52c32e8797893e 0xf7c3d086568f7f 0x195a047c631011e) (w 0x1d042a484030766 0x127c16b82d308e2 0x55422e82408767 0x196c21483b300be)) (q (w 0x187c3d4860b011e 0x27c05682ab0a7e 0x1e640dd853b0a7a 0x1efc1c085af0276) (w 0x18c416a8661093e 0x1e52047c14b0cba 0x1904251846504e6 0x1ad40a5865d011e))) (q (q (w 0xece31887990a76 0xecc2d783810f79 0x197404786410946 0x1c3432e408f8296) (w 0x196a1d9c4630296 0x194c37387b50a3a 0x52c32e870d011e 0xc3a1d9c6310766)) (q (w 0x195c33083b30a5e 0x119413c861f0ab2 0x1974386808f0ca6 0x1b14305430f8296) (w 0x52c32e870d061e 0xe0c355861e861f 0x197438685af0d1a 0x1e6429d86b50296)))))) (q (q (q (q (q (w 0x18c4047830f0b5e 0x147621486ba8767 0x1ed4388865b0cae 0x147c29f83b30c16) (w 0x197431887990a7a 0x194c18785af0296 0x9cc232408f811e 0xc3e24b87aa8297)) (q (w 0x6d20cac1950369 0xe2423d43b38326 0x64c12e43ad875a 0x11ee371866084bb) (w 0x2e60b780b9047d 0x11ea11fc0750209 0x1a7a23dc08f04e2 0x1a6229ec62f01a6))) (q (q (w 0xacc1514559815a 0x1fc02142a38346 0x5de01381768087 0x12c21adc36506b5) (w 0x15a230fc0a70166 0x16ec00380090016 0x19f4003854c8ad3 0x35c36f81648a9b)) (q (w 0x139c3a5820b09a6 0x7c41ac81d489a7 0x7c624a860283ab 0x118a2ddc0d3049d) (w 0x1d041ca41f183e2 0x22404581d306d2 0x45c08e810d0242 0x123c15d86f500f2)))) (q (q (q (w 0x170c2c985d70282 0x27c0548045009a 0x133c23680ed01e2 0x93c27b84fb08aa) (w 0x7c4230813b01a6 0x17dc2d285f50be2 0x9cc13c826904ee 0x54c2ff8151029e)) (q (w 0xe56292846e83e3 0xf2a2c9c4950661 0x170e0a9814f05f6 0xa9a2ebc5930c05) (w 0x99437542a78932 0x14e60cb85388bff 0x16ea318c1ff0cb1 0x1d8a2ddc151029e))) (q (q (w 0x7c42fc465382e6 0x13ec26780f100a2 0x17dc09d80d3049e 0x119413c82730b4a) (w 0x175c2fa8151029e 0x12920a7c6e50be2 0xdf41e541f18852 0x53e24a814e8baf)) (q (w 0xbd232bc7090889 0x12740a5465b868e 0xeec1a383fa8cbb 0x53c301467d8772) (w 0x1a361378468829f 0x53434286af0b75 0x10722ddc14f0be6 0x1c1a355c34d03b2))))) (q (q (q (q (w 0x1b8439246af8716 0x9ac232470789e2 0x1c3613f84648e13 0x1c242fa85bb0b4a) (w 0x196416082328e23 0x13f427184f30f16 0x5441f285c30aca 0x5360a785f3029a)) (q (w 0xfb41b086570c61 0x1234300842303fe 0xb063c5829b03e2 0x152430083ed0c61) (w 0x11fc1c487370bf6 0x13dc27c86b50596 0x11c40a685fd0582 0x53630187110bee))) (q (q (w 0x16940a687b90bf1 0x169414085f10b76 0x11920a6c4650b76 0x1d6c1bc42c184de) (w 0x13c42bf86e108da 0x1694056825709d6 0x54c0a8846504e2 0x17cc301814d0bea)) (q (w 0x5363018495029e 0xcd20a7c47b0b5d 0xd343d3415185ae 0x95e134831082a7) (w 0x1e9216bc799029d 0x125c0f843118932 0xcd624b87a083e3 0x1a2205cc2750171)))) (q (q (q (w 0xfac34e447b88e2 0xa361f9828c891b 0x2e21f9c4950e91 0xf7c31940b98446) (w 0x11ee24a847a8933 0xbde191802505ed 0x4722d2c38b0651 0x1b0a2d7c4810d56)) (q (w 0x77414280950066 0x93c0d382370466 0x13f427184f30e2e 0x7760a68183042a) (w 0x7740d381c90465 0x60c10a84e309e6 0x72400882368393 0x914047821509e6))) (q (q (w 0x72c19d84088393 0x156c1d883af0876 0xfd4122808f0392 0xf7c0d481a70932) (w 0x102a0e4c39f0306 0x15bc1fa874b080e 0x58c11b41dd829a 0x10ee25583748813)) (q (w 0x53417644ab85ca 0x15be107845085db 0x177c0fc830f0de9 0xe4423f430f8c9a) (w 0x127c187447388e6 0x10de0c18436861f 0xf1a240c3470901 0x3ba1e3c39f05f6))))))) (q (q (q (q (q (q (w 0x19c429445bb81a6 0x170e238845e8a53 0x99e31f82670bdd 0x6d213ac2750eed) (w 0xdfa2f8c05d0322 0x87412745f385f6 0x130c05a45f581aa 0x59a05ac14d0ed6)) (q (w 0x3041e84167838e 0x130e21883d887a3 0x2d22fbc4310925 0x2d606980d501ae) (w 0x10fc22281cb0519 0xcec20386c68397 0x10fe0a683b1075e 0x16c2222c5170601))) (q (q (w 0x5343b54517829a 0x60a680008b63 0x1cf2258c14d0961 0x53410545f9829a) (w 0x139e0a684e68417 0x1d2a274c14d09d1 0x53436345fb829a 0x7d60a681f48bfb)) (q (w 0x187a300c14d0e35 0x5342694603829a 0x1740c881b6829b 0x187e10584e689a7) (w 0x115225ec5b10979 0x12c41944395872a 0xe4c1c885688b63 0x18ce14e81f48c63)))) (q (q (q (w 0x1c0c326c2ad0b45 0xd161a284808caf 0x6ca240c15d046d 0x36200dc1b70036) (w 0x62c39140d98002 0x124a0d9c25f0b02 0xa5c3cf45818b0a 0x19c617185b08cb3)) (q (w 0x1a2610a80d30499 0x1a763a685150601 0x41e0828097020d 0x3ba355c1830e2d) (w 0x172412d46c3815a 0xd441d745c984b2 0x6b437b823286a3 0x1112363c15d042a))) (q (q (w 0x5dc1db44458962 0x2f407f41778772 0x1c0e14f85fc8def 0x145a388c21f04b1) (w 0x15238dc2170432 0x35c1bf44bd897a 0x4ec163472385fe 0x2dc06d87ae8e7b)) (q (w 0x3fc08a81248e93 0x1fe03f80dd0116 0x13f437387130495 0x49628b81a6822b) (w 0x16c228bc4250bf9 0xccc34a4713814e 0xff427043338e3e 0x10143a743fd8d02))))) (q (q (q (q (w 0x1a063ab830c880b 0x139238fc15d0465 0xbac1d8474b815a 0x344258475782be) (w 0xa6c248476b819a 0x12fe25f85fa8eef 0x1e323c5c38b0bf9 0x1a437b4795805e)) (q (w 0x1e6606b85f88def 0x77e0ef81e10791 0x3ba0f0c1810415 0x6aa3cfc04701a2) (w 0xc06180802f006a 0xdfa089c1130585 0x1e863b584b105fe 0xcf6174833d06e9))) (q (q (w 0x1c0202bc13700ad 0x1dac19447a78852 0xca417483748f53 0xd40d447ab8b4a) (w 0x1ef6237857e8f6b 0x59e0d481670355 0x3bc009830b0a25 0xde41bd833906fe)) (q (w 0xa540b082388617 0x15e01780568f7f 0x16fa3e0c45d04c1 0x12c42d247c38cae) (w 0x1f1e0cc83d68f8b 0x1f2600880150359 0xfde1fc83f70afd 0xfe60ab82950471)))) (q (q (q (w 0x54617d852502a1 0x5460a885250f79 0x4922c2c3fd0b09 0xbb2092c2950522) (w 0x1ef61bc837b0672 0xa2612582890afd 0x1ed2124c2490585 0x15ac2d147b5805e)) (q (w 0x1f362b585ec8f97 0xdfc018802b0351 0xcec223402b8f6a 0x177a018c6210652) (w 0xdfa3dac62f0ad6 0x60c22247cf81aa 0xf360c183cc8fa3 0x197a3e9c0e10a85))) (q (q (w 0xff4152465f81aa 0x70e1fe81c2854b 0x1c12225c3fd0895 0xff4106470587fa) (w 0x7961fe81e4841b 0x1bd20a3c3fd028d 0xff428746f587fa 0x1e1fe80068a1f)) (q (w 0x2a004c3fd0011 0xff423a400b87fa 0x19e1fe806688eb 0x1602102c3fd0409) (w 0xff40d9458187fa 0x86e10d82888367 0x3660a7809501b1 0x97a144c0db0a85)))))) (q (q (q (q (q (w 0x7fc22343fd81ca 0x1f5614f84e6888f 0x15423ebc1810355 0x150a2a8c0070016) (w 0x2b431647d98016 0x81c15282cc8fb7 0x5bc3be420785a2 0xb463ed85be859b)) (q (w 0xae4359845b091d 0x514103477d81be 0x1c0058500840f 0x1f6e3ae86f48a03) (w 0x16aa3eec39f075d 0x176a3efc61b015a 0x1f623f0c5a3015a 0x139a3ecc0070012))) (q (q (w 0xdfa3f1c291052a 0x54428947e585fa 0x1f9e1cf83b082a3 0x18aa3cdc2bb0f35) (w 0x16a23f4c5bd015a 0x1ce639c85a10162 0x1fae31280ad0b69 0x70a2fbc2bb0bed)) (q (w 0x1fbe15d87ed8566 0x15a23f2c0d70fc9 0x42c08681c300fa 0x10bc318811d0232) (w 0x17f203ec4710bee 0x7cc3314119852a 0xc8400d83d906ba 0x5bc3db401b8326)))) (q (q (q (w 0x8d414883948cc7 0xbac1cf85f90432 0x18221cac6b506f6 0xa9e30c8607054e) (w 0xabe15a82af0385 0x12e215ac7c30b59 0x2cc06c426384c6 0x6ce2c281b281b3)) (q (w 0x47225cc3910a59 0x12142d5407b80f6 0x32410f8262890b 0x1f0e1a1832084c7) (w 0x18fa3f8c2eb0bf1 0x58411947d38fa6 0x2428047f3852a 0x154600485508a03))) (q (q (w 0xff23fac19304b1 0xb9c33841918322 0x28c05584b087fb 0x1ad41cf833c8fef) (w 0x1bec1d847f98556 0x2a42d147fb8cea 0x87c13a45c18b82 0x117c0c581a28ffb)) (q (w 0xabc16f82dd04b2 0x161412b418b81ca 0x1d840b4818b01ce 0x39e06180bb043e) (w 0x62e3b081690a1d 0x39e3fe85ff01ce 0xb7c16e85c30a85 0x1bac04b821f084e))))) (q (q (q (q (w 0xc07080c484af 0x39c3758257012e 0x75409440c58316 0x39e25a82c081c3) (w 0x39a0c5c381047d 0x5ac3b140c5818a 0x31613780c481cf 0x1fdc10e87f106f5)) (q (w 0x1ad41cf82ff08aa 0x8fe15181c2843b 0x63c2fb84310e75 0xdec3b3869884af) (w 0xa8e356878c84b3 0xabe39b83610db5 0x1ad426787190615 0x24a16ec4f709f6))) (q (q (w 0x3541fe405b80b6 0xb7e062863e8127 0x12c225ac43100bd 0x150a287c3290e46) (w 0x2d202ec06900ba 0xdec1d885f3002a 0x146435a82ab0d16 0xe7c17d830d0a36)) (q (w 0x70c11082748b87 0x1fec17c868084eb 0x12d40c7839d0986 0x90c0aa816904ea) (w 0x1a0c1b085c30cf2 0x23c08880bf0f06 0x9d61d386fb0cd6 0x19442cf81470bdd)))) (q (q (q (w 0x51e09a81330d4a 0xe343c18683055e 0xb7c33582750baa 0x4f437f4275818a) (w 0x130e32d83b8896b 0x11941e5839d0895 0xe341bc852f0dce 0x150c0ca867905f6)) (q (w 0x17543ce809f0182 0x1740da817b0aae 0x19ac33a816f0172 0xaba05cc72704ea) (w 0x1382060c38d026a 0xc3213ac3c70846 0x1f9417d85f30126 0x11ec20e87408127))) (q (q (w 0x107615d87b0878f 0x6da05cc6e30171 0xe0c23441e783ce 0x1fdc19445c38172) (w 0x17fe01a84448bef 0x3b407780570f19 0x15e06984cf0e32 0xeec1dc80250cb5)) (q (w 0xbfc0c481e88cb7 0x65603081948d03 0x1b9236dc0b90b7d 0x1b6e36d86eb892a) (w 0x90c11081690385 0x13ec0654221847a 0x16a02bc4b100ae 0x624356405b8412))))))))) (q (q (q (q (q (q (q (q (w 0x124a065c7a105fe 0x116c030818d03ce 0x5b4364823d0a86 0x175411085ef0576) (w 0x1b6c2e1809f0152 0x30c05d854282db 0x1a7412b80290442 0x11ba0c6c3090cf2)) (q (w 0xbfc10e8057053a 0x1d3429284c1031a 0xe2c2d282eb0baa 0x17bc0d28259071a) (w 0x1e4c0dd84c90cea 0x23c0cf813b02da 0x34c06285c30612 0x194202bc6db05be))) (q (q (w 0x1bac02b816d8cba 0x63618e844a80af 0x11a40b782cd0af6 0x63433141e78dca) (w 0x1cbc225418d8746 0x150c12880610536 0x2ec0618423078a 0xe341cb85d50396)) (q (w 0x167a0e5c6e5074e 0xd741b1832100e6 0x72c1bb839b05c2 0x1a0c0c686af0cf2) (w 0x153c3c184690dca 0x134417c868f0af2 0x1e4c0dd84c7099a 0x16fc09d863f01a6)))) (q (q (q (w 0x5b40f3809f011e 0x15c2e180b9018a 0xe7c06540578dd6 0x32e15687868173) (w 0x15c316416d8bb6 0xeb41ba40578dc6 0x72e32d8240831b 0x15a0f3c1f7058d)) (q (w 0xbf4298420984ee 0xc4c078421d8fca 0x18b424a8462847b 0xab2166c209055b) (w 0x15c35e83090706 0x1a9a156c209033e 0xe24166862d08c2 0x45a166c20900ae))) (q (q (w 0x1cc0a080890242 0x764315877b0b2a 0x1d04201841503a6 0x16a409d809f0e72) (w 0x1ec415d86f5034a 0xb342ed862d092a 0x34c13e861d0276 0x67c02b86bd0b52)) (q (w 0xab431180c50c36 0xe0423540578412 0x4861c68254818b 0xec2104c7db0bb5) (w 0xaac22a837b045e 0x58c36b422f8d6a 0xa2606e828884ab 0xfc2a142ad8bde))))) (q (q (q (q (w 0xb7e14085be859b 0x1a2c26786e10615 0x1554185c4eb09e2 0x17fc127431381a6) (w 0x121c34b431d86fe 0x9760c9825d04be 0x3b212fc13d0ef5 0x1c9c335437789da)) (q (w 0xec606f85ee875b 0xdec1bf803301b1 0x146435a868b0dce 0xd8417d87510a36) (w 0x19e41d6839f05ca 0x9143a983b104ba 0xa04074867500ae 0x874016810e8067))) (q (q (w 0x180c2d2402d85fa 0x93414e870281b3 0x1b5c29b816109fa 0xb41c580d906f6) (w 0x14a1e2c21505ca 0x3c14e829f097e 0x13cc2a1824d0fe6 0x4f406e80db09fa)) (q (w 0xabc21d85ef0a6e 0xd8401683c50e6e 0x3a4330819f05ca 0xb60648057042a) (w 0xb32029c3570bdd 0x14c04b82f7017a 0x1962029c0750702 0xbde10a87250da2)))) (q (q (q (w 0x19d401680530cd5 0x15c31f82f70baa 0x15c05985b0805b 0x1f12029c38b0cc2) (w 0x35c02986d702c6 0x18fc33083c501aa 0x150a0b1c2e500ae 0x1d2417c86790086)) (q (w 0x1bdc2cf830d0126 0x17bc022868b0a3e 0x14bc299812f027a 0x58c39b82af0876) (w 0x175433082e506c2 0x10e02b863f05ee 0xe0403a84f50209 0x175401680430cd6))) (q (q (w 0xcc31f875305ee 0xb6140867500ae 0x6c33c82ff0729 0x1bec17c854300da) (w 0xdfc07180e505c2 0x15e42f7875306f6 0x1d3436786b50d16 0xe2c26484c7099a)) (q (w 0x198406481a501da 0x4ec02b80ad0cea 0x6e137802d0b7e 0x1a543b587910ac9) (w 0x124c2a18423001e 0x6440bd845b044e 0x169415c86b10d66 0x15c05686610bde)))))) (q (q (q (q (q (w 0x5ec2eb40338276 0x14bc2f786e70d62 0xe7c01981a506f2 0x9bc00d825d0cf2) (w 0x4ec02b80ad0cea 0x17f200dc02d0b7e 0xa7414f86cf0f7e 0x1a4c0d284c90672)) (q (w 0x18fc069855904b2 0x19d4330801b0067 0x16fc09d8057015a 0x1a41fd401b805a) (w 0xeec1dc82d9068e 0xb62f8845d044e 0x36c395832d0e09 0xdc43c7404381ba))) (q (q (w 0x49c04d810d0212 0x5ec1274069827e 0xb435985ee81b7 0x9bc24d81b302d6) (w 0x150a016c01b0762 0x3c071c0e301ca 0xdec33085130bde 0x3b41c584c90d6a)) (q (w 0x2b41d380c9034a 0xeec1798542801f 0x1acc0c8845d044e 0x17bc0d9816b0572) (w 0xe0c09d8309001e 0x9bc346802d0b7e 0xab2007c01b00ae 0x43c0bd81b502e2)))) (q (q (q (w 0x17ba016c0c905f6 0xe8c33e81710086 0x19ac07c802d0cf2 0x85424d872708d2) (w 0x11410e402d8502 0x29c1b980ff00a6 0xbdc2ea813f013e 0xa7408c404380ae)) (q (w 0x13f4279824d046a 0x17cc0878541030e 0x24a029c2fb042a 0x13bc072c68b0a3e) (w 0x13f43b840f989d6 0x24e04985fd0a46 0x1dc41bd82e70299 0x150429d84fd0d6a))) (q (q (w 0x35414a82910126 0x10c0298235046e 0x3e402b82150716 0x167a021c66106c2) (w 0x3fc3d78045096a 0x14bc072853280a7 0x10c07580528127 0x15c17b85d5027e)) (q (w 0x19841b0809305f6 0x120c24380688087 0xbdc2ea822b0d76 0x18fc2f7801b005a) (w 0x1d4a029c057001e 0x17bc02986790086 0x18fc0168281074e 0xeb402b801b001e))))) (q (q (q (q (w 0xe2c00c8150805b 0x6942638685053a 0x9640dd830b0d26 0x2b409d80d30ab2) (w 0x18fc10a802d0b7e 0x6c1d38661001e 0x1d0a007c6a500ae 0xd9c228401b8566)) (q (w 0x10e06981a4805b 0x792029c0ad0625 0xa0406240698562 0x3ae1c1846281cb) (w 0x16fa07cc00f0581 0x54600781198d8a 0x2b433080f90065 0x19440a8813b00ae))) (q (q (w 0xa4414f878a8067 0x14c34981a5052a 0xcc160863f01a6 0x19440a880ad0276) (w 0xce00780570cc2 0x3c019827d08c9 0x1ef400c837a801f 0x6636786b5046e)) (q (w 0x1b3c3fc83950e99 0xbac12a403380ae 0x3e635785b080a7 0x1ad427985470812) (w 0xbfc08741638a6e 0xe4c03d416b8312 0x61e14e87d480f7 0x79621882bb0949)))) (q (q (q (w 0x1e6c00d87a50385 0x13a414a85548037 0x169414e829f0d9e 0x1e4c34981a50992) (w 0x2b4069821d8276 0xac624a800e84ab 0x242185c76f09ed 0xb0431c431386c6)) (q (w 0x18d407285aa865b 0x16dc072866686af 0x1e2426380ec81cb 0x6321b9c0d105fe) (w 0x1ad4155822f08da 0xb043d3863c845f 0x1b142d5432d865a 0x3a407543958582))) (q (q (w 0xe561588309072a 0xe5415882c106ad 0x7dc116843e86af 0x1cf41628453042e) (w 0x344286853502c6 0x69429b8533019a 0xa6c23f838906f2 0xcb4238808f0c1a)) (q (w 0xd5c056813b0582 0x58e02b800f0562 0x10c407386f50bb9 0x58c31b86bb0746) (w 0x3c15882c10c72 0xdf42af82a882c7 0xe241b981a50066 0x4ec270847f0846))))))) (q (q (q (q (q (q (w 0x58c1608471011e 0x15c1588357015a 0xdf43744033801e 0xe741bc81a50a5e) (w 0x70c23f80e70712 0x138415982bb0846 0xcc31b84710c1a 0x4ec0b182c10bba)) (q (w 0x3c02b8357015a 0x157c13a40338562 0x39e1cf82e5045e 0x3ac0b1c2810dc5) (w 0x10bc270422d8612 0x9d623f8631045f 0x8b600782b10459 0xa0413ac2750b41))) (q (q (w 0x11c411680e508ca 0xcc00782b105ee 0x105437a42a980ae 0x11c4159c75d08fa) (w 0x1cc0a0808886af 0x97c270859103aa 0xe2420181d303b2 0x11c423f847d078e)) (q (w 0x1de21b9c3570b7a 0x1bd204dc09b0212 0x11c423e83958832 0x168c1b983ad883a) (w 0x8b436285b30b42 0x3c17b82a9077e 0x8b602b80330562 0x2b4122808f0439)))) (q (q (q (w 0xcc116821d81a6 0xe4c25c403380ae 0x67c34f86e2845b 0x1a241cc830a8553) (w 0x11c4247829b0d26 0x14f4317830b815a 0x67c160846504fa 0xaa602b82b10552)) (q (w 0x5aa1d8c6e70391 0xb9436a416b81ae 0x1b4c1bc43c582ba 0xed620183b48813) (w 0xbf60c082fd021d 0x156c2a984e30761 0xec61cf815d075e 0xc4618882a50c19))) (q (q (w 0xdd220ec64d0c19 0x854049816b0ce2 0x1076386841c8127 0x24a10dc68f0435) (w 0x10ac324864f06c2 0x9c43178701085e 0x2cc05387b90c8a 0x2c42e5822d0712)) (q (w 0x24e238847f0dc6 0x117a21dc4310e01 0x70c1c2848f0516 0x11ec23f84190a5a) (w 0x10bc145c4710d7e 0xf1432383a300be 0x9c431782150876 0x14d41da86be870b))))) (q (q (q (q (w 0x191c39485210a66 0xe161c286e2876b 0x108c2c283cd0c5d 0x14bc373848b091e) (w 0x11fc20c838906f2 0x192417d84710d7e 0x1ee432283b5070a 0x10742d686090126)) (q (w 0x1b8a049c14f0552 0xad615a838584fe 0xad42d687ad0c39 0x1d12049c6a50126) (w 0x114c36c42b58272 0xf16069830a876b 0x14cc27985350741 0xe2435043a18a6e))) (q (q (w 0x11f420183a106f2 0xf14384863708e2 0x107604980ad0942 0x1074188c4a10621) (w 0x10741e282a6883b 0xa9e25080930552 0x11c4250814b02d9 0x11c40b642a7854e)) (q (w 0x24c35283c482db 0x10bc218828a883b 0x1ed2145c3a30d76 0x1076153841d0d4a) (w 0x192438c87f90a1d 0x93421784f709f6 0x75c120821309c2 0x191c0bc83c70c5e)))) (q (q (q (w 0x187418786410552 0x10ee14d82a7083a 0x1142cc83650641 0xdd40b382b505c2) (w 0x1ad416584cf0c8a 0x13e427d82f905f6 0x9440f484d509ee 0x18bc34081830416)) (q (w 0xa2c20c86490b0a 0xaa4304843b074e 0x28c055809f0c82 0xa6c20e86bf0712) (w 0x2a42e5822d0c1a 0xa9c049847108fe 0x9443e8878c82cf 0x144025862f0cbe))) (q (q (w 0x177c3cf80ef0572 0xa6c27e84d10d16 0xde430685370a5e 0x11c4320847f0712) (w 0xaa4304809302ce 0x9a41314167854e 0x24c0b380d30c5e 0x1a94153841d0c3a)) (q (w 0x24c1c2864a8127 0xf14384863a82cf 0x192c25081670b72 0x52c31441678126) (w 0x24c32584a102ce 0x7c420a82a48127 0x11c41f4847d0c7a 0xf1418886390c6e)))))) (q (q (q (q (q (w 0x119413f865704d6 0x181a0b3c0930942 0xf7c31b41e9878a 0x7a41e2831102ce) (w 0x9f413f865704d6 0x5b404984a108ca 0x191a0b3c4a10296 0xfac32786490a3a)) (q (w 0xe0432283ed07ca 0x1a9423284630d3e 0x5b60b380930b5a 0x11f40f884150b09) (w 0xb0430483e90c9e 0x11c404983c50c5e 0x193c1f48608845b 0x8b430e830f0dca))) (q (q (w 0xa2c323422d8126 0xf14317422d845a 0x98e37282c10c3a 0xf7c32785490c8d) (w 0x1924131860907c6 0x5b43528471045a 0x183a049c09302ce 0xbd20b3c5a70702)) (q (w 0xedc1dc8027068a 0xbcc0ba83ba804f 0xf601e83d682db 0x13e4165853f0391) (w 0x10543f6422d82ba 0x7963a081f103ca 0x105424f85850c19 0xf7c1d841f18e82)))) (q (q (q (w 0xe0433286670c6a 0x113c3a082830806 0x24c15f81f10dc6 0x16143d841f18952) (w 0x1d0436084150506 0xafc0f886e3089e 0x15ac2f341f18126 0xa2e1ef87dc84c7)) (q (w 0x3a4152c2830dc5 0xaa61c0844e854f 0x114202ac13d00a9 0x5dc1dc831b039e) (w 0xcd40f84177876e 0x17d414e814c83e3 0x56c27e86ab0ee2 0xde4204853702ae))) (q (q (w 0x17620a6c183042a 0xc4624f830f8ad6 0x181c10e8167089d 0x185430280930622) (w 0x57425b41f183e2 0xe24353431187d6 0x179a1c2c311068b 0x10541c2860d0fde)) (q (w 0x127c35f849f0806 0x1d0420a8208870b 0x7c41c2849f08e2 0x100c1c483108413) (w 0xc46238874108fe 0x127c2a48457004d 0xc241048027881a 0x127c0f2420983e2))))) (q (q (q (q (w 0xf7407341e58bb2 0x39c0f2861281cf 0x18420f2c605093e 0xc2410481e5004e) (w 0xfa41d0402783e2 0x1384217854d0a52 0x14aa0f2c3790eda 0x2c00485690f72)) (q (w 0x1ee42de41f1800e 0x8bc0f842098cd2 0x7960f280ad070b 0xebc14583e90ced) (w 0x102422987410806 0xde4299853502ba 0xebc1318636875f 0x9c42334263878a))) (q (q (w 0x5341c08637078b 0x1994337866d0b6a 0x24c131814f075e 0x45c08f85e8829b) (w 0x1c40a480890202 0x764201825f0b3a 0xf1c3a0838103a6 0x19dc33385b707d2)) (q (w 0x9c431e40718126 0xe0420184670762 0xf7c33485bd0e82 0x61425e858a8113) (w 0xa2c1a8825f0ab6 0x2240ff87410806 0x24c03883df073e 0x53c05380b3013e)))) (q (q (q (w 0x45a038c15d015a 0xf1c3a0809b03b2 0xf142f3813f08e2 0x1c433287eb0702) (w 0x7940a6809f074a 0x9c1c483910726 0xe4c0f840718d4e 0x100c1d040898722)) (q (w 0xa5c2e983e90e82 0x14dc279815d0472 0xa5c09a82c88137 0x26c33985cf03fe) (w 0xde204dc5370a1a 0x9c049809b068a 0x1ee42e6409b80e2 0x1c404d80b10e72))) (q (q (w 0xe4c117850080e3 0x26e238847f0722 0x187a08fc30f03d1 0x1dc411a82870cbe) (w 0x13f4279857f0536 0x14dc29781610c1a 0x18541c483790812 0x5ac029839f0c16)) (q (w 0x181c23f8093042a 0x47c2d38167078a 0x184404d861308e2 0xbdc187860680a7) (w 0x14e04980530b8a 0x14c05687b90b4d 0x1cb2029c0710c1e 0x1c5a038c04d026e)))))))) (q (q (q (q (q (q (q (w 0xa7c0be875909be 0x136c29d802a8137 0x14e24a80528057 0x118c1c087cd0505) (w 0x24c15f86690dc6 0x151c38a80f8826f 0x1ad406880cd09a2 0x3e61bc81a50a6e)) (q (w 0x17842f5847f0712 0x1b8c3d882830572 0x4ec07482bf08e2 0x1f2c15241498126) (w 0xafc0a6c4630702 0x10643a041618126 0x5841d685e482fb 0x9c09b814902c3))) (q (q (w 0x58209bc49500a6 0x125409b8053015a 0x118c08f816680a7 0x3c2029c053092a) (w 0xa9c0a6411f808e 0x24c15f85db0ad6 0x14e24a80530c46 0xc443a084190ce5)) (q (w 0x17b43d882bb0dea 0x1ad42b682c6826f 0x1dd42be85750a1a 0x13843d884230536) (w 0x19bc1ca85ea8293 0x1d040d6804907fa 0xe64118873706ea 0x138c35a82c70586)))) (q (q (q (w 0x1dd42be85750a1a 0x53609d82288093 0x7fc1b083ed0291 0x7bc02441498126) (w 0x13843d884230536 0x52405680a7029e 0x4dc1f6836103fe 0x39c30940498126)) (q (w 0x10642808611085e 0x11fc23d87410722 0x1ec42ec81ef0dea 0x11c43c085c509c2) (w 0x24c024861706c2 0x1db42234049892a 0xb1a073c5330af2 0x6c14d85c7026a))) (q (q (w 0x15f428685db0f62 0x11943ba80fb01fa 0x118c35d83830846 0xf3200dc49503fe) (w 0x1dd430d85730dce 0x1ec42ed84230572 0xc24313858309c2 0x1cda07dc36107da)) (q (w 0x39c00d86250eb6 0x125423883ed0612 0x24c31580fb06c2 0x14c01380490c0a) (w 0x9e11881248037 0xa3c04e838706e1 0xbf2024c2250dfa 0x9b42f8405381ae))))) (q (q (q (q (w 0x39e13684d2813b 0xbb207dc2810315 0x53c25e40fd85a6 0x4de16a8444824b) (w 0x144a0a4c26f04b9 0xb5434e414f85a6 0x59e1fa851682c3 0xd5a0c2c3df0665)) (q (w 0x5740e4418b892e 0x1fe0a0807e8393 0x9a018c2d30061 0xb5c18e40278f92) (w 0x16e0a0805a83cb 0x1fa0f4c27b040d 0x12541d6405980b2 0xc632a803080ff))) (q (q (w 0x6920f8c5930035 0x9e425d42078712 0x34c09d81a48453 0xe24254863d0412) (w 0x1254238809308fe 0x23c31d80f88413 0x24c09d804301f3 0x11ec1c48495070a)) (q (w 0x1254238847308fe 0x3e420086988087 0x8be0ff813b0e7a 0x168409a8421058d) (w 0x183414d81ff045e 0x11c4049847f0712 0x119413c8043092a 0x1d52021c209092a)))) (q (q (q (w 0x81c23f420985b6 0x169c09d80d3040f 0x181c1148471092a 0x10e04980430c1e) (w 0xe0a117c0510b75 0x125423186e304f2 0x6c0f880430612 0x5e40be85848087)) (q (w 0x9a424a82b70b92 0x5f6021801b043e 0x62c31e875b01f1 0x11c4049813b0bba) (w 0x3e611586f3092a 0x11c4049813b040d 0x129a0f8c0d3092a 0x1e4c263860d0d1e))) (q (q (w 0x3e2103c0d30126 0x108c38041f183e2 0x125429786e70932 0x11c424a875b06f2) (w 0x98e1d685a284bb 0x16dc24a825d0b6a 0x3e637180f903e2 0xcf432f82eb0a1d)) (q (w 0x1a2c14d8611031a 0xeb435a82ab0d1e 0xf0426484c70c1a 0x1e4c0dd85d90786) (w 0x11c4049813b040e 0x181c2d380d30c2a 0x125404780f90c26 0x10e00d804302fa)))))) (q (q (q (q (q (w 0x6c02182790dc5 0x3e61d685d88087 0x151c39e843d0735 0xde429b86b50a1a) (w 0x183414d847f0712 0x1254019813b065a 0x9bc31d85ab08e2 0x1b8c1df80930502)) (q (w 0xf6c159863c82fb 0x18ec019849508e2 0x63613780930bba 0x17740c683ad0c6d) (w 0x5f41378639092a 0x12ba0bec0430dc6 0xea42b386850c52 0xba4122808f07e2))) (q (q (w 0xcc23a867a831b 0x9640d28389031a 0x6ec17c83bf033e 0x1e4c26486cf0276) (w 0x18920c6c0d30126 0x5820f8c0d30616 0x6ec3148207006a 0x87212cc0930276)) (q (w 0x96410ec21507ee 0x153c0f8818d0d5e 0x4ec3c984c709a2 0x34c1df80430126) (w 0x5ec103418d82fa 0x6ec1d182f907ae 0x5f4049813b031a 0x125413a418d892a)))) (q (q (q (w 0x6342d482f708e2 0x10c140817d0126 0x81c1e08056831b 0x131c10e86290c4e) (w 0x24c09d87930376 0x16d20f8c49501a6 0x62c03f85bd07b6 0x16e42db80330b46)) (q (w 0x24c140818d03e2 0x1bac371817d0086 0x1254075417d8086 0x10c0be81630612) (w 0x1b9c16581c88087 0x5f611b84eb09de 0x45629b81150a5d 0xc820c6c42f06b5))) (q (q (w 0x91c1634037806e 0xb2c28581e50356 0x1334267868f0d16 0x7c606980f1098e) (w 0x169431084050651 0x2e402381f0840f 0x2ac1f482070fee 0x2e60ff80a30276)) (q (w 0x34c1518453021d 0x1e3435486ae83e3 0x2ac3fb81370652 0x7843f1421d8146) (w 0xb1a0f0c09b0eb2 0x1bd42f141138226 0x10b4003800b0012 0x7e424a87010856))))) (q (q (q (q (w 0x2e209849508e6 0x7e6005818b0b81 0x165c15e81410105 0x1d3c12f860d06ba) (w 0x154409d81ff07d2 0x5e42d586370c7a 0x6f40df81d303b2 0x11ec1e383890806)) (q (w 0x11c4239847f0d7e 0x1212041c495057e 0x1eca041c08302f2 0x440ff83e907e6) (w 0x16d42de8017002a 0x23c04980d3016a 0x241044011848a 0x166a003c303000e))) (q (q (w 0x11409b808d0932 0x33c07882b50f1a 0x26055813b0146 0x242db84990b69) (w 0x1c6421181d506a6 0x1c041ff853f099e 0xa6c12684f909f6 0x11c418480070c1a)) (q (w 0x3ac0498245092a 0x84c22e82230022 0x75c0e981d90482 0x11cc35f847b078e) (w 0x1254115809f0222 0x2604981f90106 0x1afc20186210e9d 0x7fc1f484b1092a)))) (q (q (q (w 0x16842de80af026a 0x35c2dc875b0b6a 0x24c238809501a6 0x46122808f092a) (w 0x17442e780b90ba5 0x56122808f0152 0xa6c12884c50225 0x81c25887b10302)) (q (w 0x29409a81ff07d2 0x16d42d085bd015e 0x91404780930b72 0xb941b0823c802f) (w 0x173c2e9805107ce 0x5c09d80a9002a 0x7e404180090022 0xeb42ee40098126))) (q (q (w 0x4600d8593092a 0x5624a83ad0bd9 0x94407881a10881 0x142434783170af2) (w 0x108c16385030a0e 0x7fc3d887010536 0x54069813b092a 0x1afc2018093066a)) (q (w 0x4424a8263092a 0x1eb400d80430012 0x143a004c4950036 0x1c641cf83db067a) (w 0x13ec30986b50556 0x88c126800709ee 0x904307821308ba 0x185c1e381d7055e))))))) (q (q (q (q (q (q (w 0x185430586110016 0x11fc1c486bf0c0e 0x11cc306829b08e2 0x171407c849508f6) (w 0x4ec05480a301a6 0x164c2d386070156 0x6c0498043013e 0x12543d68009092a)) (q (w 0x10c42c040078036 0x16141d180490386 0xe8c217805e8013 0x60c17d81f08017) (w 0x18c423c818c8023 0x1e5407840158b5e 0x140c283868b062e 0x34c39e8629043a))) (q (q (w 0x138403e80ad0276 0x24c3f48739013e 0x94401a8136802f 0x197c05580d30f1a) (w 0x6c044847e8037 0x1a3c34584e1085e 0x5c09782c70a06 0x5e04984710e72)) (q (w 0x5c07280ad0c4d 0xb043ef818b011e 0x18a200bc0070086 0xf6c0198373015a) (w 0x24c39c8007077e 0x45a00dc0430fd6 0x76402d800d0212 0x1d041e3839100ce)))) (q (q (q (w 0x16540a085af00f6 0x16440a08014801b 0x80c00680ad01ca 0x1fa439c809f03e6) (w 0x343dd8016801b 0x62c23187e90036 0x125400380930086 0x16cc0568622801b)) (q (w 0x1fa2006c043001a 0x15c00ac3e70f2e 0x5e00380430c52 0x2b42dc80150065) (w 0x341848383002e 0x24c00380430fd6 0x58c02187e100fe 0x1e00386eb000e))) (q (q (w 0xe8c32984710011 0x3622e825a8013 0x8640668377046d 0x5e14881f4802b) (w 0x6e149829909cd 0xa5411c81c70591 0x10e11882c2806b 0x47a017c02f026d)) (q (w 0xbc1bf405b81a2 0x19e06b86de805f 0x4203dc0db07ad 0xe3c1cd401187ca) (w 0xb140fd818680fb 0xd7c03e407f8592 0x6c14f81e680fb 0x1e6200dc52500fe))))) (q (q (q (q (w 0xdf403d408381aa 0x1f8c03f407b85f2 0x1f400d407f8a4a 0xd0c19f83b68037) (w 0x20c3b9407d86da 0xa740c385fb0416 0x64c13287108113 0xc341d58446811b)) (q (w 0x138c3998573034e 0x10dc2b285630dce 0x23e0ff82fb0306 0x162422383ab0359) (w 0x147c165836103fe 0x52423240938af2 0x2b4076409584de 0xf4c020819a814b))) (q (q (w 0xb9c36a404187aa 0xbfc0f840a982b6 0x741fd40af8312 0x9fc25180c4803b) (w 0x4ec0ff872c816b 0x1d2c36886848173 0x14436140cf82ba 0x35e003854281a3)) (q (w 0x36e117876709c9 0x592072c3690641 0x85c11982350166 0x4f40d740eb8522) (w 0x2840ae801481db 0x28618a81ac802b 0x3e60c1839f06a1 0x4460c182fb021d)))) (q (q (q (w 0xf5a01ec03d0ea9 0x112423141138746 0x5260358326823f 0x1c2a016c4170059) (w 0x1c31641638d0e 0x107c0de804082cb 0x1cac18383b906aa 0xf401f870505e6)) (q (w 0x402002c0050746 0xd843ba4041817a 0x57c055872c8203 0x196108806482bf) (w 0xee41dd83470039 0x20c3a6401d82e2 0x17e2b0805e82e3 0x1da2070c0e10925))) (q (q (w 0xd2417a417985c6 0xb7c30c40218042 0xde419c80fc8303 0xc143e340fd86f6) (w 0x62e0b987608313 0x982024c5850091 0x6360cb853903de 0x11640df83a30091)) (q (w 0x1240d1845e8093 0x6fc0e083a3043e 0x65c0c581c28093 0x122422f418b8092) (w 0x87c04b809904c2 0x25e1d1818b07aa 0x78a04cc1730481 0x25c04c81c304d2)))))) (q (q (q (w 0xe8c024818b07aa 0x5b40e54049843e 0xf4c0cc82db02ea 0x12410f83a307aa) (w 0x1cac0c482f4812f 0x107c38283b902ea 0x68c22f8371065e 0x24024821f0746)) (q (w 0xb62004c0970852 0xeec012865b0312 0x87c1d181730132 0xc1a004c0090092) (w 0xf5c01f82db02da 0x240cb8433031a 0x25c024821f0746 0x2ec06180d68013))) (q (q (w 0x12609a854a807f 0x1a0c30c81010cd5 0xd341a48784812f 0xbbc3e187848133) (w 0x2ee1d18039060a 0x1c2061c10b0251 0xf7c07c407183fa 0x2a605980a881f3)) (w 0x80c04b02bd 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,5111761501162993539731643534860421),(3,253),(4,127008962437301),(5,15504023759),(6,1022421581367271574),(7,138549807366248),(8,463910897484898329),(10,3726481016211716120595),(11,122105418783588687511167017),(12,8458012414493703604840307800293382),(13,7140200496266596043735581728178205),(14,76171182104325590422462597),(15,564567155623429272985993978004),(16,13423386765),(19,3300654586388159899676609725969095097753706514),(21,1873554622342529031),(22,9445818445962918887597),(23,103366921037113100192522244),(24,15054200550939253317680),(25,92915846938689),(26,96725429056282854917668884),(27,7674750867053080797319),(28,127008760733831),(30,8523413684433464918167),(31,99516339626118),(32,65287897924442826694787205),(33,96716463925152233394839573),(36,279807698175872486911638896669),(41,328793012723589127),(42,653654103805659210036570800132),(43,92915846938676),(44,62870931737938504883249287),(45,1261030437799796743),(46,1135000025098764425),(47,140753462157502),(50,7121271967703062683781),(51,1396146124410396679),(52,105015642824869),(56,31434469571377318393446417),(61,11438021781463423705138),(62,8855468603954093998280),(63,53171412006148107909246466629109661728),(64,3691814546196360548097185681571974),(65,1787965339640979460),(67,131401304367238),(68,3456759802610970310562425395103963050370285572),(70,1040435979809628329),(71,2292169807874376574710915717849129),(72,43984022143005),(73,1052283189384355017968929021960),(74,127005875314838),(75,911200040096013571636180353089),(76,127008962617485),(77,34155880939180379420876841),(78,824251651548455047),(80,257506036793989633953746829320),(82,1261037034869563414),(84,328791913211961349),(87,468430989786554375),(90,132504641609881),(92,279805883348067319445595521032),(93,1040457421762928775),(96,508962288129548317),(97,7010605009111549714574),(98,140750978744473),(101,16778797215),(103,3726571095902254342169),(104,10330505473189956755478),(107,9798992004),(108,3911128614679211057158),(109,3726571095901448904724),(112,75566719199002082642485402),(113,1135007722082852996),(114,7564070402610823307400),(115,824255500174696583),(117,762659319474267698424453627944),(118,1441187618913329169),(124,32644797613767974040444964),(125,905316444572688534),(126,102762384340328391255310340),(128,31435797768478572121628677),(129,7969862720892540469396),(131,7969822190145161552008),(135,315282213841453078),(136,3800358072196891222038),(137,127008962560166),(138,103064763508823717417771046),(140,140754401173528),(141,1507392),(143,132507057717457),(144,17594132406294),(145,905316444572688532),(146,21761550277852453192908804),(150,8080529675635695730830),(152,37385341706262),(155,3763460089243790000132),(163,138550813401117),(164,7969930299079092543621),(165,17181450421),(166,34154847944035746575491092),(167,3911160145375436251140),(168,1135000021944303640),(169,138554573168781),(176,3911169152574691008518),(177,13023730101353877544982),(178,1474612),(179,34156250045210185196585004),(181,56628540227591),(184,3911052053485679992836),(187,5192893616968836165804704277102760),(188,22817644617),(190,255046175499114172394724687892),(192,138550880567320),(194,33249260523574189116170278),(195,14905446628856175190060),(200,7010591510957722427527),(202,8523301086745326813319),(209,16845750444),(210,414348759582031892),(216,815249400431542409),(217,828762948294221974),(221,315282212633387028),(225,12483674284),(228,108209781791927237838544937),(230,186933889433620),(237,186933889433749),(238,14610321265866765189166),(239,13208337187768711503919),(240,3300664114626700120080608365352217005864927236),(242,6937351638103493199805524299890692),(244,1153027618821628057),(245,6789226074074929946774),(246,131404995559591),(248,3837386676579804168217),(258,9445818464105330368657),(261,1823994134176776196),(262,9445818439364708139167),(269,1860040526133649446),(272,828761848916811924),(276,13490364569),(278,11474338740137988890665),(287,815247201609703581),(292,96716463916146133651742743),(297,14496997529),(298,3911007016939650719769),(299,127005338443935),(307,138550613057590),(324,1134994527540666500),(325,13134568225872583925796),(326,490947340065587244),(340,16174882969),(341,3416421),(342,138548733993092),(344,141298586435688),(357,3481897),(358,1135016517638963332),(359,9445602261634255151257),(360,138550545940501),(366,93997893635177293057015828),(378,112163609419908),(384,807226369962101595873919500329),(387,113263121064070),(393,508935897098723345),(404,224307486228546),(405,19647332212727234408218646),(408,17181368501),(414,13135613061535890161741),(429,8781582534722819711121),(439,72543519098169630454317192),(473,8523224525001905701000),(474,3837377668280769347604),(487,1134992872366907445),(488,65288783476248604302254213),(508,11363487112520941248532),(510,3911038544336803479558),(517,201218144985134),(531,12282404997),(549,77682782100701645718757512),(550,279796513545776008663348224020),(551,1974488),(576,11363649242107862130708),(582,12101519019901194674201),(597,3837377681476855341064),(598,137454926880927),(600,1842008532686258180),(601,27985150020),(605,13490389145),(608,3350793),(609,8449626709239144939652),(613,13490380953),(615,3514649),(616,3547417),(619,3350821),(622,163283651395616),(625,3547433),(626,186923755315220),(627,1819512527466643500),(634,138549270913177),(646,3547457),(648,1085493419445756077),(650,3252551),(655,3481929),(658,222658218786882),(659,3252585),(671,3481959),(673,138548264091780),(677,34156213156234434437316640),(683,828761848245624985),(686,65289410679057909577621637),(695,9445818463005818855569),(699,124806919266468),(700,3481969),(706,12819292332),(707,12987016785231851560985),(710,34156139369258139397783584),(711,8449437547608159715461),(722,224307486367810),(762,170427993604115),(763,3911052053483666710534),(764,1787965337157812228),(766,3911052053485881507884),(768,32039338422138197692694532),(769,1842008535035191302),(793,122105418783589787157012521),(801,11806425149670160670752),(812,1387144422915194909),(813,1031448572904898709),(814,1581237),(817,1040457421158785193),(834,1387138925356941337),(837,3383639),(838,14497013929),(839,3383607),(840,18740379517029239962648584),(841,2287643992258695602198),(844,1261038134381191188),(845,16778772591),(849,1135039057156775977),(850,2105408),(853,11437445230550093045801),(855,193521630421024),(856,828762947891486870),(857,828762948696793238),(858,3416405),(859,50582904143904),(860,279804976653788186213557207060),(861,15973802213),(867,257522055762161382530610438152),(868,101167217746067),(869,972890232944377992),(870,140753663148204),(871,3416373),(874,306273915075067924),(875,306275014788022292),(878,1071983718196240553),(880,3514709),(882,17181352105),(883,3383655),(886,9445602261634255134873),(887,65289410566464070132859025),(888,7010478904473088565390),(890,140749166706847),(892,279804976653788186214161260582),(893,138553767559237),(898,9298240002969432588484),(899,20737073181),(901,10330505466592283009046),(903,1387141674270367780),(905,32039338422153590855483396),(906,1261030437799796741),(909,2150190453584401461496005454520324),(910,16912998583),(911,11363649245956354228265),(912,89464680070535919931039782),(914,22817447965),(915,13490266265),(918,257506036793989633953746812936),(919,15973769406),(920,1950076232515371016),(922,34154847944035746575597576),(923,186923755470921),(926,1441187619047604249),(927,1974503),(931,257506036793998641153001570312),(932,55616823417928518548480145),(934,217710416461890),(936,12101573074642065236038),(937,2105456),(938,8523413684433464918150),(939,13134550210374361489413),(940,89464680070542517336350758),(943,1387137825643986969),(946,1531349782555295764),(949,1842008533156159492),(952,11437445232199360462895),(954,111225344864159681416273961),(955,17181818943),(958,1153022671958827161),(959,1153027619828269215),(961,1974456),(962,129757876101316),(966,188021186420761),(969,1261043631469543444),(977,140753663287486),(980,3911052053483666726916),(981,1837655572058251330),(982,17181352089),(987,127008962543780),(988,17181515929),(992,1022421581300023446),(999,188021186420755),(1001,9297848146915528572982),(1003,89464347821974261050966023),(1004,138553096519884),(1009,14905446628856040955950),(1011,13134550211474074664996),(1018,8523251547150365376681),(1019,1842008533156143110),(1020,1878058226131181645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6a049c3eb0125 0x54c08e401b826a 0x85416e824e8253 0x57e2c286cc82a7) (w 0xe8c331816f0985 0x5d61a0811c82db 0x3ba0c4c1610f19 0x161a055c04b0156)) (q (w 0x152077c13b02c6 0xf3c37c40558276 0x8c1dd86750d4a 0x1a0c07f80bd004a) (w 0x150c214808700c6 0x116c113819d095a 0x1df40bd803b0426 0x3435886b303d6))) (q (q (w 0x186406f82b90256 0x1754189859e80c7 0x18c097813f0286 0x1df2031c2710ea6) (w 0x3fa031c06304e2 0x49c084805d0502 0x6d40e781b6810f 0x1740cf80e90302)) (q (w 0x150c04281c30076 0x4ac0848087017a 0x194202ec1270216 0x119a042c27f0cb2) (w 0x1e32043c16504f2 0x68a05ec68b00f6 0x123c24881c50862 0x106035804081bf)))) (q (q (q (w 0xb7426383a30179 0x33c05680d10cea 0x34c330867f042a 0x55435a876480d7) (w 0x2f6079872d0992 0x150a067c3b50da9 0x4e42cf40d18212 0x1ce022807301e2)) (q (w 0x1e0a084c71d091d 0x73c0d9410b84de 0x150c3e9809d01ce 0x344093409d848a) (w 0x212020c13f0082 0x85402085d50e0e 0x94c23484870c5a 0x16fc06483810f72))) (q (q (w 0x102042c78d06fe 0x16fc1c087b9090e 0x5d2068c0c901a6 0x1417981490132) (w 0x11a402080f50512 0x17da002c381027e 0x4ec3c9805b0d5e 0x1ee424380048083)) (q (w 0x175406880410b7e 0x143426885450036 0xbe404285410d16 0xe8c330867f0eaa) (w 0x194435d84290d06 0x1bc2002c63f0c32 0xe043dc836f090e 0xa6c09640858852))))) (q (q (q (q (w 0x4ec098832b0baa 0xec04285bf01a6 0xf41eb82e102f6 0x2ec18287050fb2) (w 0x19440ff80050072 0x1a0c1d1800b0c32 0x1631f86bb0852 0x1abc14683970885)) (q (w 0x15e42a783f906f2 0x133426886cf0d6a 0x1aba01cc1ff0992 0x3f419486b50a8e) (w 0x16c38a80cd0ed6 0x16fc09d8039014a 0x24265862d05a2 0x19fc0658651000a))) (q (q (w 0x108c1d386190cc2 0x19ac35d84290d06 0x106c1778784800b 0x2c0d184770fb2) (w 0x1aec218866b000a 0xfb4004c5ef000b 0x186435d84290d06 0xfa439f86828073)) (q (w 0xe630c80390cea 0x167c1b582050bdd 0x194409d8691009a 0x18fc0c180d30cba) (w 0xe042df87770662 0x115c288403b889e 0x167a01ec6f5091e 0xef4026831b0ade)))) (q (q (q (w 0xa6c20881730d22 0x10b42f7803d0dea 0x4ec06981830076 0x197419886510c7e) (w 0xee22783810b7e 0xf6069818302a5 0x57c22b841102ed 0xb4401e863f0212)) (q (w 0xe042df803b0c5a 0x1d4c33a866b089e 0xf8c1ef83e50d06 0x198433f80390cf2) (w 0x9fc3bf40398c32 0x21632886a500b7 0x2ee330867f03c2 0x3fc0f980450d8d))) (q (q (w 0x32e24e827f0dda 0x19440ff82490eb1 0x1c3c36785050196 0x32e09f80c90176) (w 0x8cc042809b0fc5 0x4fc06584db0d9e 0x2c405985d50416 0x854330867f013e)) (q (w 0x4340108116810b 0xcdc09f87d90e0a 0x180c05883290baa 0x198433f8237013e) (w 0x5e40b8837e8137 0x1a3c34586e100f6 0x1d52065c4eb09e2 0xd1c17a8003060e)))))) (q (q (q (q (q (w 0x26c0aa87b70772 0x14c05485bf0196 0xe8c002830900d6 0x1864330867f0016) (w 0xe2f78215048a 0x2142d2873703c9 0x1a3c34580670c06 0x2ec26d84d90d6a)) (q (w 0x2cc05385d5027e 0x1c7c24085bf0162 0xe4330867f0d0a 0x19d40ae85ef042a) (w 0x186421c86790006 0x1cdc06c84e4800b 0x12c40b087ce80a7 0x180c36a82eb05d2))) (q (q (w 0xac02987ab042a 0x13c4367868b0dc2 0x19d40ae800509d6 0x198433f86790006) (w 0x10e431680390c32 0x8b4042824e8007 0x5f42df82150306 0x17d412780d30bde)) (q (w 0x18640c18039045a 0x3f2002c21502d6 0x1b842fa81a90026 0x13bc278868f0596) (w 0x60c36a823709d6 0x69a009c21502d6 0x194409e836309ba 0x1bbc081859f0d46)))) (q (q (q (w 0xe430c80c90bde 0x492029c3810872 0x19e0d481a70402 0x1a3c12785a500a5) (w 0x180c2ea806709b2 0x2b405880b3014e 0x14009809f05a2 0xe4330867f0cd6)) (q (w 0xc0b586190306 0x1d32002c62d042a 0x19e35a805382f2 0x9fc167406b89b6) (w 0x7cc0ff86510d4a 0x17e403581a7010b 0x2a42df80d50bde 0x19fc00280110222))) (q (q (w 0x18640c180390cc2 0x18b410a800302d6 0x50c24e805a800b 0x61c08a805280b7) (w 0x13c2cf805b0ca2 0x82c03580850356 0x16fc06a85ef0106 0x19fc008811105f6)) (q (w 0x18640c180390cc2 0x10a029c21502d6 0x13dc34780190a06 0x19440ff81870496) (w 0x55c0ae82150cfe 0x10e330815b0416 0xafc13f86a50189 0x5ac0c180d50086))))) (q (q (q (q (w 0x55c029866b042a 0xdea02dc61902b6 0xc8c02182e1014e 0x6ac2318045093a) (w 0x17bc04286b50596 0x93c17c84f709f2 0xe41c0805b021e 0x19ac10a816b0306)) (q (w 0x18640ad815700a6 0x16fc168803c8087 0xc002815d0086 0x18b430c86610cfe) (w 0x444154866a8007 0x1aac3b88088800b 0x6405a84f70ca2 0x55c0ad816b0cd6))) (q (q (w 0xf42df800501aa 0x8540ae867f0cc2 0x194413f87828033 0x55c33f86ab030e) (w 0x10e330815b0416 0x64021806709ed 0x16fc00280d50106 0x5ac330867f007a)) (q (w 0x660ae815b042a 0x19ac1c0811f063d 0xe741e582f905f6 0xdd417083bb077a) (w 0x13e435a853f0b4a 0x29c301804309ee 0x57433a801905a2 0xe4330867f02aa)))) (q (q (q (w 0x18640c180030d06 0x66316821502d6 0x3fc13f80170ca1 0x82c06485ef027e) (w 0x2cc2ea8045000a 0x6a40d385bf013e 0x1a1411982370e4a 0x13e436786b50596)) (q (w 0xe4330867f09ee 0x18640c180030d06 0x64316821502d6 0x128c13f820c800b) (w 0x194414a8186802f 0x194200bc67f002e 0x11407f827f0c66 0x13bc16581a9034e))) (q (q (w 0x82c09f80170e1e 0x27c05880b30baa 0x4a00bc6610cfe 0x1b9c16583fd0392) (w 0x1b5411b84eb09de 0x34c2f785bf002e 0x14355824f0192 0x1a0c01c86610cfe)) (q (w 0x5ac30c81830006 0x1600c862d042a 0x29c088822d0025 0x6400280d50bea) (w 0x85401c86190306 0x1cfc33c40058c5a 0xc34180050027 0x1621c87528007))))))) (q (q (q (q (q (q (w 0x1a2c26885450081 0xba00bc0d30a82 0x1e4c078870b0146 0x6609d80d30156) (w 0xa6c14f80df0bf9 0x190c39e86af050a 0x133c268850b0a9e 0x7fc09d80170032)) (q (w 0x12cc1c4801e807b 0x1bec21180970aea 0xf43d685be8083 0x19e400186610cfe) (w 0xf600986190d06 0xc01e814b0ca1 0x622021c6a5007b 0xa42df801701b6))) (q (q (w 0x19fc04f803f017e 0x282014c6830cc2 0x16fc2cf80d3009a 0x7c0aa813f0282) (w 0xc0200fc6190486 0x1334165851f091a 0x16fc00b878d0032 0x1454014801f04f2)) (q (w 0x17541cb83990e9a 0x19fc1c4838d0716 0x19d400180390cc2 0x4c34181ff0bde) (w 0x1f5a00fc0430c32 0x133409b802f0596 0x6943c680190146 0x4ec080801701de)))) (q (q (q (w 0x20200bc1ff01a6 0xa2406e83d900ee 0x1d4407f859f05f2 0x4fc0208045009e) (w 0x1754255851f017e 0xd8439b80c10a66 0x16fc13c84bb0cd6 0x10c2f7801f002e)) (q (w 0x1864330867f0cea 0x19e400182450072 0x155a00bc0130d06 0x12200cc23f02e6) (w 0x17bc00c85d5071a 0xe430c81ff0862 0xd8400b86bb0846 0x19e413c84bb0cd6))) (q (q (w 0x1a9400986830006 0xc240044019807a 0x15f2004c679002e 0x194404b813b0e62) (w 0xe0c028846904e6 0x16fc06980090cd6 0x5c35d84230032 0xe430c86790026)) (q (w 0x134434c40098006 0x152c2be838b0c02 0x19fc33080af0eea 0x7fc09d87470096) (w 0xe4004818301a6 0x11dc34d40138c32 0xd741b287d90026 0x13436583250b3e))))) (q (q (q (q (w 0xcac14d8747008a 0x34c32881ff0276 0x7c417c80110cd6 0x186401c80090306) (w 0x5e001865d0d06 0x38200cc2ef01c9 0x70a00fc477021a 0x10d404580c300f2)) (q (w 0x7c3ec835b06b2 0xb8409885d50282 0x108c397401f8642 0xd7418d80130e0a) (w 0x1342cf8019003e 0x1d1c2f7829b008a 0x19440ff813b0656 0xc34180170cba))) (q (q (w 0x7c417c80d3077e 0x4433580390306 0xea009c0090c32 0x19ac0018013000a) (w 0x1600486190022 0x1d5c19485f50961 0x131c15587f90d1e 0x461cf81830992)) (q (w 0xa840fd815901f1 0x13fc27381dd0816 0x82c2fc81df0ae2 0x9441e484b10002) (w 0x1a3c373821b0bea 0x1a62000c39f0306 0xca43fb83790732 0x42978553067a)))) (q (q (q (w 0x2bc06980110156 0x19fc0028675073e 0x186400480390cc2 0x27c05f81cc8003) (w 0x14342a3801a800b 0x142ea85370d6a 0x16330867f017e 0xc00082290b7d)) (q (w 0xf4414481048023 0x114027859f0286 0x8ac04387530e6a 0x84c2c7401384f2) (w 0x32407b82890222 0x5c00280fe802f 0x13c33a859f0286 0xd8439a808f008a))) (q (q (w 0xbec00982790072 0x16fc2f780110cd6 0xc00481830002 0x1e0c34140058c32) (w 0x42df8279000a 0x5143bf40058006 0x17bc00286510d4a 0xc00085bf04f2)) (q (w 0x18fc19881648003 0x9ac08d40038002 0x16000863f0ca2 0xe21c87530005) (w 0x2624d842900bd 0x123a008c2b90921 0xdc0ce401388ee 0x83c016401783da)))))) (q (q (q (q (q (w 0x5c13082250386 0x33c03882e10b3e 0x661b3861902ba 0xbbc1db80170f81) (w 0xd9c00c8675081e 0x4421680130fb2 0x126c15c87a30012 0xbc41c4834e8013)) (q (w 0x32407181d1034a 0x241b3802d082e 0xb443d187d90276 0xae40af80130b7e) (w 0xe42f7875300c6 0x8ac21c80010c7e 0x1192001c0050006 0x431f82710ea6))) (q (q (w 0xe0c22740098872 0x492001c0030012 0x6b4004c02701da 0xaac28684e30056) (w 0x2b405980a70ab6 0x460ae80cf0fce 0x2605680a70011 0x1ae2009c4b10061)) (q (w 0x149426087e300aa 0x13c437083790b4a 0x240098219046e 0x15d439081ad02fe) (w 0xba40ae850509b6 0x260ff801105d6 0x85c38d81670309 0xa2c20386cf0902)))) (q (q (q (w 0x24389815d0556 0x7fc00882eb05d2 0x18fc03185ee8013 0x109c07140118002) (w 0x87c13485ef0d66 0x19d2009c63f02ca 0x5ec04986790226 0x113426682f905f6)) (q (w 0x1a0c0ff80f3029a 0x144002813b0006 0x9a423440178c32 0x16fc1c1801705a2) (w 0x5e18480010c7e 0x18b200cc00104ce 0x4600b80190022 0x18fa009c0010025))) (q (q (w 0x4433580010996 0x24023872c802f 0x2609d81ff02ba 0x153c1bd86af029d) (w 0x56c26484d10d6a 0x6609d80b901e6 0x151c05286af0f51 0x6e29b86b509a2)) (q (w 0xdec1bc838b029d 0x2400c804b0036 0x5c2df82d10276 0xe4330867f0cf2) (w 0x8ac00880030d06 0x2630c80050026 0x53c19480150961 0xe2c19d858c802b))))) (q (q (q (q (w 0x6c1bd4015802a 0x19fc023804b002a 0x1a0c0ff80390cc2 0xc05686190022) (w 0x5600980050276 0x57433a83a30179 0x4ec05680150172 0xc34181ff0072)) (q (w 0x2430c80050026 0xc26585be8007 0x431f80110cd6 0x433f81508003) (w 0x1e14010811c8007 0x1b5c31f40058252 0x2dc32d809d02aa 0xe2435b4009813e))) (q (q (w 0x742df8009000a 0x161d1819f0302 0x47407b805d0bdd 0x1c143c280990696) (w 0x121c27a800505c2 0x19d435d83a308d2 0x19ac1f083e70cf2 0x2442ea819f0302)) (q (w 0xc00081190872 0x42df87270b7e 0x160a185ee8007 0x3ec08380250599) (w 0xc9419380050246 0x167c335806f0702 0xc1ae836306c2 0x40cf81810b7e)))) (q (q (q (w 0x67c0c087828007 0xc34180058002 0x4bc2ae82ac8007 0x1944032859e8013) (w 0x31c09a81330046 0x3ec08380090baa 0x4bc03a83810246 0x6040a380028013)) (q (w 0x7a2008c001033e 0x17bc15f80010d4a 0x150c03e80588027 0x1d2400583a3003a) (w 0x167c2f786790cea 0xcc09e83e107ce 0x19fc34180130ca2 0x67c0c080090cd6))) (q (q (w 0x175400280010b7e 0xe11580030022 0xcc235827d0ca1 0x16000867f0562) (w 0x4ec16e807b0375 0x18fc328821501a6 0x11a41d1868d04fa 0xf841f386790cea)) (q (w 0x19fc1848383000a 0x2b407480010cc2 0x142c03f40058006 0x694267829f0716) (w 0x4ec06986990d26 0x10942214009815a 0x17f414683ef03ee 0x135c01a852701d6)))))))) (q (q (q (q (q (w 0x1b3c2bc850b0e9a 0x133c1c583970b4a 0x2940d284c9099a 0x40cf86610cfe) (w 0xc056813b000a 0x89c00e8542800b 0x14064825b001a 0x9bc2f782b90322)) (q (w 0x1a0c32880090c7e 0x433a867f0cc2 0xafc08d40058006 0x4002800b84fa) (w 0x16000867f001e 0x1fd2005c00b0001 0xea43af82130e3a 0x132436786b506f6))) (q (q (w 0x9bc04a80c9014a 0x241ed863f0cf2 0x2c32880330276 0x198433f8683000a) (w 0x1600180ad0002 0x19fc12a810b0c7d 0x1400180010cc2 0x9f43c180048007)) (q (w 0xe00080030ca2 0x19d41d1801d02d9 0x19ac1f083e70cf2 0x8fc2ea40058d06) (w 0x5940d2838d0bde 0x2c328813b0006 0x2404f82208013 0x63c0b4863f01a6)))) (q (q (q (w 0x9dc0db81b90326 0x26000800302ca 0x3600082570bdd 0x8fc01f81690329) (w 0x4842ea400f8442 0x34c2f7800d001e 0x1425d85bf0276 0x59413b867f00ae)) (q (w 0x2c32880010006 0x23403483b28017 0x16fc004800b0c7e 0x19fc02b80050976) (w 0xc000816504ee 0x23424386dc8013 0x1b2435a81da8017 0x34c03984c90362))) (q (q (w 0x35c111800b0c7e 0x2403680610632 0x12ec2df846508d2 0x9dc33f8057000a) (w 0x26000800302ca 0x5bc13b85770895 0x2433c83db0cea 0xc02b81650d06)) (q (w 0x592005c67f0002 0x3600080030dca 0x18406b82230475 0x5bc006800b00da) (w 0x2433c83db0cea 0x19fc02b8683000a 0x4001816504ee 0xc0b282770f06))))) (w 0x70002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h42 h43 h47 h48 h58 h59 h62 h64 h81 h94 h112 h116 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1201,(R u101 (R u85 Z2746 85) 101),Z4009⟩,⟨Z334,(R u124 Z1440 124),(R (R Z3210 u94 94) u122 122),(R Z4159 u62 62)⟩,⟨Z613,(R Z1788 u39 39),Z3613,Z613⟩,⟨Z944,(R u124 Z2269 124),Z3835,Z944⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1268 121),Z2804,Z4037⟩,⟨Z462,(R (R Z1577 u15 15) u63 63),(R u124 Z3303 124),Z462⟩,⟨Z764,(R Z1867 u116 116),Z3658,Z764⟩,⟨Z999,Z2511,Z3918,Z999⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1339 u94 94) u122 122),(R Z2881 u64 64),Z4065⟩,⟨Z499,Z1608,Z3359,Z499⟩,⟨Z805,(R u101 Z1933 101),Z3724,Z805⟩,⟨(R u85 Z1066 85),Z2604,(R Z3940 u15 15),(R u85 Z1066 85)⟩⟩,⟨⟨Z177,(R Z1393 u123 123),(R u124 Z3097 124),(R Z4099 u62 62)⟩,⟨Z546,Z1712,Z3514,Z546⟩,⟨Z901,(R u48 Z2028 48),Z3789,Z901⟩,⟨(R u21 Z1144 21),Z2653,(R Z3967 u15 15),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1220,(R Z2777 u62 62),Z4019⟩,⟨Z400,(R u21 Z1462 21),(R u127 Z3252 127),Z400⟩,⟨Z645,Z1818,Z3617,Z645⟩,⟨Z956,Z2329,Z3868,Z956⟩⟩,⟨⟨Z88,(R Z1282 u81 81),(R u127 Z2837 127),Z4044⟩,⟨(R u42 Z472 42),Z1587,Z3319,(R u42 Z472 42)⟩,⟨(R Z774 u111 111),(R (R (R u37 (R Z1888 u5 5) 37) u39 39) u45 45),Z3665,(R Z774 u111 111)⟩,⟨(R Z1013 u28 28),Z2557,Z3923,(R Z1013 u28 28)⟩⟩,⟨⟨Z151,Z1358,Z2899,Z4072⟩,⟨Z512,(R (R Z1632 u28 28) u64 64),Z3433,Z512⟩,⟨Z814,(R u101 Z1938 101),Z3760,Z814⟩,⟨(R u21 Z1078 21),(R Z2616 u59 59),Z3945,(R u21 Z1078 21)⟩⟩,⟨⟨Z181,(R u124 Z1424 124),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4110⟩,⟨Z565,(R u42 Z1729 42),Z3525,Z565⟩,⟨Z920,Z2050,Z3795,Z920⟩,⟨(R u85 Z1166 85),Z2660,(R Z3974 u15 15),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1225,Z2792,Z4026⟩,⟨Z404,Z1501,(R u127 (R (R Z3262 u111 111) u123 123) 127),Z404⟩,⟨Z671,(R Z1843 u44 44),Z3632,Z671⟩,⟨Z970,Z2365,Z3895,Z970⟩⟩,⟨⟨(R u1 Z102 1),Z1305,(R u127 Z2850 127),Z4051⟩,⟨(R u42 Z478 42),(R u127 Z1592 127),Z3327,(R u42 Z478 42)⟩,⟨(R u48 Z790 48),(R u101 Z1895 101),Z3708,(R u48 Z790 48)⟩,⟨Z1029,(R Z2565 u58 58),Z3927,Z1029⟩⟩,⟨⟨Z161,(R (R Z1366 u28 28) u59 59),(R Z2911 u116 116),(R Z4077 u62 62)⟩,⟨(R u43 Z521 43),(R Z1658 u94 94),Z3439,(R u43 Z521 43)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),Z3773,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1105 85),Z2639,Z3955,(R u85 Z1105 85)⟩⟩,⟨⟨Z185,(R u124 Z1430 124),(R u127 (R u121 Z3132 121) 127),Z4143⟩,⟨(R (R Z590 u28 28) u44 44),Z1751,Z3569,(R (R Z590 u28 28) u44 44)⟩,⟨Z925,(R (R Z2112 u106 106) u107 107),Z3825,Z925⟩,⟨(R u85 Z1171 85),(R Z2672 u60 60),Z3981,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1245 57),Z2797,(R Z4032 u62 62)⟩,⟨(R u65 Z441 65),Z1514,(R u127 Z3294 127),(R u65 Z441 65)⟩,⟨(R Z720 u94 94),Z1853,Z3652,(R Z720 u94 94)⟩,⟨Z982,(R u48 (R u47 Z2439 47) 48),Z3903,Z982⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1314 u28 28) u58 58),Z2859,Z4058⟩,⟨Z488,(R u127 Z1598 127),Z3339,Z488⟩,⟨(R u48 Z795 48),(R u37 Z1910 37),Z3716,(R u48 Z795 48)⟩,⟨(R Z1041 u116 116),(R (R Z2589 u116 116) u122 122),Z3934,(R Z1041 u116 116)⟩⟩,⟨⟨Z172,(R Z1389 u123 123),(R u121 Z2940 121),Z4088⟩,⟨(R Z533 u15 15),(R u101 (R u65 Z1692 65) 101),Z3508,(R Z533 u15 15)⟩,⟨Z896,(R u101 Z2000 101),Z3782,Z896⟩,⟨(R u85 Z1112 85),(R (R Z2645 u116 116) u123 123),(R Z3963 u15 15),(R u85 Z1112 85)⟩⟩,⟨⟨Z287,(R u124 Z1436 124),(R u127 (R u121 Z3144 121) 127),(R Z4152 u62 62)⟩,⟨Z600,Z1765,Z3577,Z600⟩,⟨(R Z932 u81 81),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3829,(R Z932 u81 81)⟩,⟨Z1193,(R u37 (R u21 Z2720 21) 37),Z3993,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1202,Z2753,(R Z4013 u62 62)⟩,⟨Z335,Z1441,(R u127 Z3239 127),(R Z4163 u62 62)⟩,⟨Z614,Z1797,Z3614,Z614⟩,⟨Z945,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3854,Z945⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1271 121),Z2806,Z4038⟩,⟨(R u42 Z463 42),Z1582,(R u124 Z3308 124),(R u42 Z463 42)⟩,⟨Z771,(R Z1868 u116 116),Z3660,Z771⟩,⟨Z1001,(R u121 Z2516 121),(R Z3919 u15 15),Z1001⟩⟩,⟨⟨Z139,(R (R Z1340 u94 94) u122 122),(R Z2883 u64 64),Z4066⟩,⟨Z502,(R (R Z1628 u28 28) u64 64),Z3412,Z502⟩,⟨Z808,(R u101 Z1934 101),Z3756,Z808⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2610,Z3941,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z178,Z1421,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R Z4100 u62 62)⟩,⟨Z550,(R u42 Z1723 42),Z3515,Z550⟩,⟨Z903,(R u48 Z2031 48),Z3791,Z903⟩,⟨(R u85 Z1156 85),Z2654,(R Z3968 u15 15),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,(R Z2778 u62 62),Z4020⟩,⟨Z401,(R u85 Z1484 85),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z401⟩,⟨Z647,Z1822,Z3618,Z647⟩,⟨Z967,(R u48 (R u42 Z2340 42) 48),Z3871,Z967⟩⟩,⟨⟨(R u1 Z90 1),Z1288,(R u127 Z2840 127),Z4046⟩,⟨(R u42 Z474 42),(R u127 Z1588 127),Z3321,(R u42 Z474 42)⟩,⟨(R Z775 u111 111),(R u101 Z1889 101),Z3668,(R Z775 u111 111)⟩,⟨(R Z1014 u28 28),Z2560,Z3924,(R Z1014 u28 28)⟩⟩,⟨⟨Z155,(R (R Z1363 u28 28) u59 59),Z2900,Z4073⟩,⟨Z515,(R Z1653 u94 94),Z3434,Z515⟩,⟨Z815,(R u101 Z1939 101),Z3761,Z815⟩,⟨(R u21 Z1080 21),(R Z2618 u59 59),Z3946,(R u21 Z1080 21)⟩⟩,⟨⟨Z182,(R u124 Z1427 124),(R u124 (R (R Z3104 u116 116) u122 122) 124),(R Z4112 u62 62)⟩,⟨Z576,(R u42 Z1732 42),Z3563,Z576⟩,⟨Z922,Z2056,Z3810,Z922⟩,⟨(R u85 Z1167 85),Z2663,(R Z3975 u15 15),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1235,Z2793,Z4027⟩,⟨Z405,Z1503,(R u127 (R (R Z3263 u111 111) u123 123) 127),Z405⟩,⟨Z683,(R Z1844 u44 44),Z3635,Z683⟩,⟨Z971,Z2375,Z3898,Z971⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1310 u28 28) u58 58),Z2851,Z4052⟩,⟨(R u42 Z479 42),(R u127 Z1595 127),Z3328,(R u42 Z479 42)⟩,⟨(R u48 Z792 48),(R u101 Z1896 101),Z3712,(R u48 Z792 48)⟩,⟨(R Z1037 u116 116),(R Z2566 u58 58),Z3928,(R Z1037 u116 116)⟩⟩,⟨⟨Z162,(R Z1367 u59 59),(R u57 Z2927 57),Z4079⟩,⟨(R u43 Z522 43),(R u37 (R u1 Z1666 1) 37),Z3491,(R u43 Z522 43)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1987 101),Z3775,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1106 85),(R (R Z2641 u116 116) u123 123),Z3957,(R u85 Z1106 85)⟩⟩,⟨⟨Z186,(R u124 Z1433 124),(R u121 Z3137 121),Z4144⟩,⟨(R (R Z591 u28 28) u44 44),Z1754,Z3570,(R (R Z591 u28 28) u44 44)⟩,⟨Z927,(R u42 Z2135 42),Z3826,Z927⟩,⟨Z1182,(R u37 (R u21 Z2710 21) 37),Z3983,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1248 57),Z2798,Z4034⟩,⟨(R u65 Z449 65),Z1553,(R u127 (R u124 Z3295 124) 127),(R u65 Z449 65)⟩,⟨(R Z721 u94 94),Z1855,Z3653,(R Z721 u94 94)⟩,⟨(R Z983 u81 81),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3910,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1336 u94 94) u122 122),Z2863,Z4059⟩,⟨Z491,(R u127 Z1599 127),Z3341,Z491⟩,⟨(R u48 Z796 48),(R u37 Z1911 37),Z3718,(R u48 Z796 48)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2591 u116 116) u122 122),Z3935,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z173,(R Z1390 u123 123),(R u121 Z2941 121),Z4089⟩,⟨Z539,(R u101 (R u65 Z1698 65) 101),Z3509,Z539⟩,⟨Z897,(R Z2009 u111 111),Z3783,Z897⟩,⟨Z1129,Z2648,(R Z3964 u15 15),Z1129⟩⟩,⟨⟨Z288,Z1437,(R Z3205 u122 122),Z4154⟩,⟨Z601,(R u43 Z1773 43),Z3578,Z601⟩,⟨Z936,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3830,Z936⟩,⟨Z1197,(R u101 (R u85 Z2736 85) 101),Z4001,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1218,Z2765,Z4017⟩,⟨Z343,(R u21 Z1449 21),(R u127 Z3241 127),Z343⟩,⟨Z616,Z1801,Z3615,Z616⟩,⟨Z946,(R u101 Z2307 101),Z3861,Z946⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1274 121),Z2813,Z4042⟩,⟨(R u42 Z466 42),(R u127 Z1583 127),Z3317,(R u42 Z466 42)⟩,⟨(R Z772 u111 111),(R Z1869 u116 116),Z3661,(R Z772 u111 111)⟩,⟨(R Z1010 u28 28),(R Z2537 u81 81),Z3920,(R Z1010 u28 28)⟩⟩,⟨⟨Z141,Z1341,(R Z2884 u64 64),Z4067⟩,⟨(R Z507 u106 106),(R (R Z1629 u28 28) u64 64),Z3424,(R Z507 u106 106)⟩,⟨Z809,(R u101 Z1936 101),Z3758,Z809⟩,⟨Z1076,Z2613,Z3943,Z1076⟩⟩,⟨⟨Z179,Z1422,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4106⟩,⟨Z555,(R u42 Z1726 42),Z3521,Z555⟩,⟨Z906,Z2044,Z3792,Z906⟩,⟨(R u85 Z1157 85),Z2657,(R Z3969 u15 15),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1223,Z2790,Z4021⟩,⟨Z402,(R u85 Z1490 85),(R u127 (R Z3259 u123 123) 127),Z402⟩,⟨Z648,(R Z1839 u44 44),Z3619,Z648⟩,⟨Z968,(R u48 (R u42 Z2342 42) 48),Z3875,Z968⟩⟩,⟨⟨(R u1 Z91 1),Z1293,(R u127 Z2841 127),(R Z4048 u62 62)⟩,⟨(R u42 Z475 42),(R u127 Z1589 127),Z3322,(R u42 Z475 42)⟩,⟨(R Z776 u111 111),(R u101 Z1890 101),Z3670,(R Z776 u111 111)⟩,⟨(R Z1015 u28 28),(R Z2562 u58 58),Z3925,(R Z1015 u28 28)⟩⟩,⟨⟨Z158,(R (R Z1364 u28 28) u59 59),(R Z2906 u116 116),Z4074⟩,⟨(R u43 Z516 43),(R Z1655 u94 94),Z3436,(R u43 Z516 43)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),Z3763,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),(R Z2619 u59 59),Z3949,(R u21 Z1081 21)⟩⟩,⟨⟨Z183,Z1428,Z3105,Z4141⟩,⟨(R (R Z588 u28 28) u44 44),Z1735,Z3564,(R (R Z588 u28 28) u44 44)⟩,⟨Z923,(R Z2058 u112 112),Z3816,Z923⟩,⟨(R u85 Z1168 85),Z2666,(R Z3977 u15 15),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1239 57),Z2794,Z4028⟩,⟨(R u1 Z408 1),Z1511,(R u127 (R u124 Z3291 124) 127),(R u1 Z408 1)⟩,⟨Z702,Z1845,Z3645,Z702⟩,⟨Z972,(R (R Z2376 u106 106) u112 112),Z3901,Z972⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1311 u28 28) u58 58),(R u127 Z2852 127),Z4053⟩,⟨Z480,Z1596,Z3331,Z480⟩,⟨(R u48 Z793 48),(R u101 (R Z1904 u69 69) 101),Z3713,(R u48 Z793 48)⟩,⟨(R Z1039 u116 116),(R Z2567 u58 58),Z3932,(R Z1039 u116 116)⟩⟩,⟨⟨Z163,Z1372,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4080⟩,⟨(R u43 Z528 43),(R u37 (R u1 Z1672 1) 37),Z3495,(R u43 Z528 43)⟩,⟨Z883,(R u101 Z1996 101),Z3776,Z883⟩,⟨(R u85 Z1108 85),(R (R Z2642 u116 116) u123 123),(R Z3959 u62 62),(R u85 Z1108 85)⟩⟩,⟨⟨Z187,Z1434,(R u121 Z3138 121),(R Z4146 u62 62)⟩,⟨Z594,(R Z1760 u106 106),Z3572,Z594⟩,⟨Z929,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3827,Z929⟩,⟨Z1187,(R u37 (R u21 Z2716 21) 37),Z3985,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1251 57),Z2802,Z4035⟩,⟨(R u65 Z450 65),Z1554,(R u127 (R u124 Z3297 124) 127),(R u65 Z450 65)⟩,⟨(R Z723 u94 94),Z1859,Z3654,(R Z723 u94 94)⟩,⟨(R Z985 u81 81),Z2488,Z3911,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1337 u94 94) u122 122),Z2878,Z4061⟩,⟨Z496,Z1600,Z3351,Z496⟩,⟨(R u48 Z797 48),(R u37 Z1913 37),Z3721,(R u48 Z797 48)⟩,⟨(R u85 Z1060 85),(R (R Z2593 u116 116) u122 122),Z3936,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,(R Z1391 u123 123),(R u121 Z2943 121),Z4095⟩,⟨Z543,(R u101 (R u65 Z1703 65) 101),Z3510,Z543⟩,⟨Z898,Z2011,Z3784,Z898⟩,⟨(R u21 Z1131 21),Z2650,(R Z3965 u15 15),(R u21 Z1131 21)⟩⟩,⟨⟨Z293,(R u124 Z1438 124),(R (R Z3206 u94 94) u122 122),Z4155⟩,⟨Z610,(R u43 Z1774 43),Z3579,Z610⟩,⟨Z941,(R u47 (R u43 Z2188 43) 47),Z3832,Z941⟩,⟨Z1199,(R u101 (R u85 Z2742 85) 101),Z4003,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1219,Z2766,Z4018⟩,⟨(R Z349 u69 69),(R u21 Z1456 21),(R u127 Z3246 127),(R Z349 u69 69)⟩,⟨Z617,(R Z1813 u107 107),Z3616,Z617⟩,⟨Z954,(R u101 Z2320 101),Z3866,Z954⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1277 121),(R (R Z2830 u39 39) u63 63),Z4043⟩,⟨(R u42 Z469 42),(R u127 Z1586 127),Z3318,(R u42 Z469 42)⟩,⟨(R Z773 u111 111),(R Z1870 u116 116),Z3663,(R Z773 u111 111)⟩,⟨(R Z1011 u28 28),Z2541,Z3922,(R Z1011 u28 28)⟩⟩,⟨⟨Z149,Z1352,(R Z2885 u64 64),Z4071⟩,⟨(R Z510 u106 106),(R (R Z1631 u28 28) u64 64),Z3432,(R Z510 u106 106)⟩,⟨Z811,(R u101 Z1937 101),Z3759,Z811⟩,⟨(R u21 Z1077 21),(R Z2615 u59 59),Z3944,(R u21 Z1077 21)⟩⟩,⟨⟨Z180,Z1423,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4107⟩,⟨(R Z560 u107 107),(R u42 Z1727 42),Z3524,(R Z560 u107 107)⟩,⟨Z908,Z2049,Z3794,Z908⟩,⟨(R u85 Z1159 85),Z2659,(R Z3973 u15 15),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨Z35,Z1224,Z2791,Z4022⟩,⟨Z403,(R Z1496 u94 94),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z403⟩,⟨Z651,(R Z1842 u44 44),Z3620,Z651⟩,⟨Z969,(R u48 Z2344 48),Z3881,Z969⟩⟩,⟨⟨(R u1 Z92 1),Z1296,(R u127 Z2849 127),Z4050⟩,⟨(R u42 Z477 42),Z1591,Z3325,(R u42 Z477 42)⟩,⟨Z777,(R u101 Z1891 101),Z3707,Z777⟩,⟨Z1020,(R Z2563 u58 58),Z3926,Z1020⟩⟩,⟨⟨Z160,(R (R Z1365 u28 28) u59 59),(R Z2910 u116 116),Z4075⟩,⟨Z520,Z1657,Z3437,Z520⟩,⟨(R u21 (R u1 Z842 1) 21),Z1957,Z3764,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1103 85),Z2636,Z3953,(R u85 Z1103 85)⟩⟩,⟨⟨Z184,(R u124 Z1429 124),(R (R (R Z3129 u45 45) u62 62) u63 63),Z4142⟩,⟨(R (R Z589 u28 28) u44 44),Z1750,Z3568,(R (R Z589 u28 28) u44 44)⟩,⟨Z924,(R Z2061 u112 112),Z3821,Z924⟩,⟨(R u85 Z1170 85),(R Z2671 u60 60),(R (R Z3979 u15 15) u62 62),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1242 57),Z2795,Z4030⟩,⟨(R u65 Z434 65),Z1512,(R u127 Z3292 127),(R u65 Z434 65)⟩,⟨(R Z718 u94 94),Z1846,Z3651,(R Z718 u94 94)⟩,⟨Z980,(R u48 (R u47 Z2437 47) 48),Z3902,Z980⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1312 u28 28) u58 58),Z2855,Z4057⟩,⟨Z486,(R u127 Z1597 127),Z3337,Z486⟩,⟨Z794,Z1905,Z3715,Z794⟩,⟨(R Z1040 u116 116),(R (R Z2588 u116 116) u122 122),Z3933,(R Z1040 u116 116)⟩⟩,⟨⟨Z164,Z1375,(R u121 Z2939 121),Z4087⟩,⟨(R u43 Z532 43),(R u37 (R u1 Z1678 1) 37),Z3496,(R u43 Z532 43)⟩,⟨Z894,(R u101 Z1997 101),Z3780,Z894⟩,⟨(R u85 Z1109 85),(R (R Z2644 u116 116) u123 123),(R Z3961 u15 15),(R u85 Z1109 85)⟩⟩,⟨⟨Z284,(R u124 Z1435 124),(R u127 (R u121 Z3143 121) 127),Z4150⟩,⟨Z595,(R Z1763 u106 106),Z3574,Z595⟩,⟨(R Z930 u81 81),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3828,(R Z930 u81 81)⟩,⟨Z1191,(R u37 (R u21 Z2719 21) 37),Z3987,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1265 121),Z2803,Z4036⟩,⟨Z459,Z1558,(R u124 Z3301 124),Z459⟩,⟨Z761,(R Z1865 u116 116),Z3656,Z761⟩,⟨Z989,(R u57 Z2490 57),(R Z3916 u62 62),Z989⟩⟩,⟨⟨(R u65 Z129 65),(R Z1338 u122 122),(R Z2880 u64 64),(R Z4063 u62 62)⟩,⟨Z497,Z1606,Z3353,Z497⟩,⟨Z804,(R u101 Z1932 101),Z3722,Z804⟩,⟨(R u85 Z1062 85),Z2594,(R Z3938 u62 62),(R u85 Z1062 85)⟩⟩,⟨⟨Z176,(R Z1392 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4096⟩,⟨Z544,(R u101 (R u65 Z1704 65) 101),Z3512,Z544⟩,⟨Z899,(R u48 Z2025 48),Z3786,Z899⟩,⟨(R u21 Z1140 21),Z2651,(R Z3966 u15 15),(R u21 Z1140 21)⟩⟩,⟨⟨Z331,(R u124 Z1439 124),(R (R Z3207 u94 94) u122 122),(R Z4158 u62 62)⟩,⟨Z612,(R u43 Z1785 43),Z3608,Z612⟩,⟨Z943,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3833,Z943⟩,⟨Z1200,(R u101 (R u85 Z2745 85) 101),Z4006,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
