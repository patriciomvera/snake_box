import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2508842 : Store4 := (node (node (node (node (node (lf 57349) (lf 26940786663461) (lf 123709085573321) (lf 3326223)) (node (lf 92919001325703) (lf 62126769446929) (lf 1810525) (lf 3342675)) (node (lf 1237015) (lf 11732417495893935570990) (lf 59930162520101) (lf 12214255668)) (node (lf 999903581619568790) (lf 8560262138234951729288) (lf 140203907735759) (lf 999903581619568790))) (node (node (lf 4630683653) (lf 876603) (lf 8855446076609906966728) (lf 3277089)) (node (lf 112709673787525) (lf 3557072917) (lf 1826911) (lf 3342701)) (node (lf 100615582834823) (lf 1630403) (lf 60480052314150) (lf 123157516910646)) (node (lf 15100813469) (lf 5436448837) (lf 9445818464107209818288) (lf 15100813469))) (node (node (lf 4764917767) (lf 3288719399) (lf 51682885648406) (lf 3309867)) (node (lf 6493974569610265067656) (lf 12416516248) (lf 15101321431) (lf 15771762704)) (node (lf 13745371906056) (lf 56629748359175) (lf 909419) (lf 13422592072)) (node (lf 55528357437477) (lf 6375989319) (lf 893021) (lf 55528357437477))) (node (node (lf 22541666164743) (lf 8781505959783715618958) (lf 119311441666201) (lf 3211591)) (node (lf 15944596496403) (lf 4362444829) (lf 53332622934096) (lf 109961632350236)) (node (lf 1286173) (lf 8486466157489704943750) (lf 1080994218401956012) (lf 17046683748)) (node (lf 56628540153895) (lf 53331750412361) (lf 17248944352) (lf 56628540153895)))) (node (node (node (lf 1106053) (lf 22542538801160) (lf 123709085573265) (lf 3293461)) (node (lf 92918464454789) (lf 132503030849705) (lf 6510321741) (lf 3342685)) (node (lf 47830433718279) (lf 140200551866551) (lf 59380406698020) (lf 14362001460)) (node (lf 18143888220177) (lf 745549) (lf 9372026984762365821102) (lf 18143888220177))) (node (node (lf 13221568645) (lf 1417261) (lf 6107586579) (lf 3195173)) (node (lf 112710479093893) (lf 34088551858214) (lf 69825498701911) (lf 3309935)) (node (lf 14429642899) (lf 55530236715013) (lf 1071984270166769830) (lf 1597504)) (node (lf 88521223381137) (lf 7315497029) (lf 1007699) (lf 88521223381137))) (node (node (lf 11208302727) (lf 3154436111) (lf 122609976533143) (lf 3178813)) (node (lf 7674638256168252850312) (lf 1007675) (lf 140202699612375) (lf 10201071640)) (node (lf 7969714099905612644488) (lf 12027736546106405347334) (lf 1958123) (lf 123159664394326)) (node (lf 55528894341157) (lf 7449731087) (lf 69827176546398) (lf 55528894341157))) (node (node (lf 40133315338245) (lf 62125695688745) (lf 123709622395033) (lf 3162443)) (node (lf 29139004497941) (lf 434221) (lf 141302345474257) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 44535120437257) (lf 62129856897071) (lf 17046683755)) (node (lf 88858040197222780681601030) (lf 53331750395977) (lf 3227907) (lf 88858040197222780681601030)))) (node (node (node (lf 1597575) (lf 128105521160329) (lf 114912724066449) (lf 3277079)) (node (lf 92919001391241) (lf 132503030833297) (lf 12839366271999406604316) (lf 3318163)) (node (lf 10256632912558071889926) (lf 17114325175) (lf 1892455) (lf 876596)) (node (lf 35736342700049) (lf 1486246157188972620) (lf 62129789829168) (lf 35736342700049))) (node (node (lf 11074183301) (lf 7315234853) (lf 1777813) (lf 3211559)) (node (lf 11745239183) (lf 855785096552431766) (lf 12913153249393756520526) (lf 3219847)) (node (lf 14429905047) (lf 13490495621) (lf 132506789404873) (lf 819264)) (node (lf 319523) (lf 14027432077) (lf 679987) (lf 319523))) (node (node (lf 13355835527) (lf 4058562945784431820814) (lf 118761685827734) (lf 3244351)) (node (lf 3422724115) (lf 4362559517) (lf 14967038159) (lf 10201423896)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 62129722662957) (lf 131955757547606)) (node (lf 95119098552453) (lf 16040730831) (lf 140754603065566) (lf 95119098552453))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 6241869907) (lf 3293515)) (node (lf 10182836931262867980292) (lf 1564735) (lf 8302034753247350751392) (lf 1335348)) (node (lf 10805797015) (lf 43985364631560) (lf 69826438291503) (lf 10805797015)) (node (lf 127005338443943) (lf 53331750395921) (lf 3318163) (lf 127005338443943)))) (node (node (node (lf 1089541) (lf 8560118009301034123400) (lf 132506252353737) (lf 3293467)) (node (lf 7379454317793297612932) (lf 3557187603) (lf 15101305037) (lf 3309923)) (node (lf 118207768879251) (lf 35738356162593) (lf 61029808136231) (lf 12214337590)) (node (lf 10625612834976674545680) (lf 1794255) (lf 141303419363537) (lf 10625612834976674545680))) (node (node (lf 1543577607) (lf 11879686285) (lf 52232641470487) (lf 3162411)) (node (lf 1187857) (lf 104465886920854) (lf 140202833862875) (lf 9664200720)) (node (lf 13745439023113) (lf 47834058006599) (lf 131957033582760) (lf 16107044928)) (node (lf 1368227) (lf 1695823) (lf 1007675) (lf 1368227))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 14564384969) (lf 3178821)) (node (lf 10134659219) (lf 483357) (lf 53332690051153) (lf 10469408796)) (node (lf 12550643867) (lf 118211393151111) (lf 7315693613) (lf 131956428636256)) (node (lf 1368103) (lf 13893165199) (lf 140203706269886) (lf 1368103))) (node (node (lf 79790579942186610048679940) (lf 62126769446957) (lf 4501428942933745877018) (lf 3244369)) (node (lf 10537345173) (lf 69823350956087) (lf 9445746396616225063072) (lf 15436374118)) (node (lf 12819062935) (lf 114912455598217) (lf 110621361574202983892762670) (lf 12819062935)) (node (lf 100617059360903) (lf 62128917192721) (lf 3211529) (lf 100617059360903))))) (node (node (node (node (lf 155653) (lf 22542605918217) (lf 132505178595529) (lf 3178773)) (node (lf 110511187370119) (lf 91880723694654925561987088) (lf 6510321755) (lf 3178845)) (node (lf 30238247673875) (lf 11732696719620923932718) (lf 55531981545509) (lf 524340)) (node (lf 999903581619568782) (lf 8560262142083443769480) (lf 140203773452495) (lf 999903581619568782))) (node (node (lf 4630814725) (lf 10994736881380318609442) (lf 8855446076609906966672) (lf 3293473)) (node (lf 95118293082253) (lf 29140413874196) (lf 53332690034775) (lf 3211631)) (node (lf 118207768879239) (lf 1613893) (lf 128108608413863) (lf 12214632502)) (node (lf 10805780625) (lf 6241787981) (lf 9445818464106941382832) (lf 10805780625))) (node (node (lf 4765048839) (lf 4228259887) (lf 47834259308566) (lf 3326251)) (node (lf 7674566190327676371080) (lf 1531963) (lf 140202833862863) (lf 139647641436176)) (node (lf 17593863946248) (lf 56630687948871) (lf 876643) (lf 13422649416)) (node (lf 29139809902597) (lf 7449731143) (lf 8188166236) (lf 29139809902597))) (node (node (lf 40133852209159) (lf 1450033) (lf 15101272265) (lf 3227975)) (node (lf 29138736029715) (lf 532525) (lf 53332622934048) (lf 117658213859356)) (node (lf 2214830107) (lf 1646665) (lf 1957999) (lf 15435915366)) (node (lf 56627600613383) (lf 62127843434569) (lf 3162371) (lf 56627600613383)))) (node (node (node (lf 1335429) (lf 26391030841352) (lf 132505178595473) (lf 3326229)) (node (lf 92919001325701) (lf 132503030849681) (lf 53332555702301) (lf 3211615)) (node (lf 47832447000599) (lf 17114325179) (lf 55531914428452) (lf 15033172020)) (node (lf 35736342732825) (lf 876621) (lf 1974385) (lf 35736342732825))) (node (node (lf 10000375941) (lf 401453) (lf 1522266157846519826) (lf 3227941)) (node (lf 112711552966797) (lf 34088551858198) (lf 69825498701903) (lf 3342703)) (node (lf 118209782145171) (lf 1459208065542299652) (lf 127558852591782) (lf 13422362688)) (node (lf 123705863938201) (lf 7315628109) (lf 1007667) (lf 123705863938201))) (node (node (lf 13355786375) (lf 7449468967) (lf 122060287959238) (lf 3326269)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 14967070935) (lf 13087473688)) (node (lf 7969822190145161576596) (lf 12027736550504854511622) (lf 1941613) (lf 14362116182)) (node (lf 55528894275589) (lf 4058707078566841466894) (lf 69827176546366) (lf 55528894275589))) (node (node (lf 22541666164741) (lf 35737416622097) (lf 1008925627905540248) (lf 3195211)) (node (lf 29138736029701) (lf 434205) (lf 123709890896033) (lf 10469859356)) (node (lf 990879889489084564) (lf 43985364631620) (lf 69826572574799) (lf 139654083887216)) (node (lf 88859811084653856798556166) (lf 62127843418185) (lf 3252619) (lf 88859811084653856798556166)))) (node (node (node (lf 1335443) (lf 6789194545579406164104) (lf 132506252353741) (lf 3293463)) (node (lf 110511187435657) (lf 132503030800529) (lf 15101305051) (lf 3342687)) (node (lf 10256777044238822162438) (lf 17114325167) (lf 61029808365639) (lf 1925172)) (node (lf 53328528744465) (lf 1695949) (lf 508967238280806448) (lf 53328528744465))) (node (node (lf 13221798021) (lf 368653) (lf 120960776175764) (lf 3227943)) (node (lf 13892722831) (lf 104465954168998) (lf 12913288357932669026382) (lf 85771570872336)) (node (lf 118209782145159) (lf 13758931077) (lf 132506789404841) (lf 15435874368)) (node (lf 417827) (lf 13758931085) (lf 67076786634802) (lf 417827))) (node (node (lf 11208417415) (lf 11879702695) (lf 999917878962077846) (lf 3277119)) (node (lf 1812127763) (lf 532539) (lf 17114587351) (lf 131951596797976)) (node (lf 1270046982634954770) (lf 118210990497927) (lf 7584194637) (lf 139652339056726)) (node (lf 94569275629730) (lf 14027448463) (lf 140754603065534) (lf 94569275629730))) (node (node (lf 40133852274697) (lf 26941055115281) (lf 8255152219) (lf 3342667)) (node (lf 10268876947) (lf 35738356244535) (lf 9445746397716005191840) (lf 12215148598)) (node (lf 10805764239) (lf 43985364615176) (lf 61029808201775) (lf 10805764239)) (node (lf 100616656707719) (lf 62128917192777) (lf 3326211) (lf 100616656707719)))) (node (node (node (lf 1409359877) (lf 8560118009301034107016) (lf 123709085524113) (lf 3178785)) (node (lf 1155085) (lf 3959873587) (lf 15101304989) (lf 3342691)) (node (lf 10268893319) (lf 4362477601) (lf 60480052543558) (lf 13087719478)) (node (lf 10625756967207516209168) (lf 1794243) (lf 141303419347177) (lf 10625756967207516209168))) (node (node (lf 2617319431) (lf 15906250925) (lf 47834326425623) (lf 3195179)) (node (lf 2951695242168969052172) (lf 101717107875993) (lf 15101321435) (lf 13087408144)) (node (lf 18143619768329) (lf 56630151028807) (lf 128108541313192) (lf 17046683712)) (node (lf 1351717) (lf 5436465223) (lf 8523833435) (lf 1351717))) (node (node (lf 1122313) (lf 11745419407) (lf 14564384921) (lf 3227973)) (node (lf 10403111059) (lf 4362510381) (lf 53332690051105) (lf 100066027552796)) (node (lf 14698127515) (lf 127008023044231) (lf 110016382146554406048989228) (lf 139653010145376)) (node (lf 30239724216359) (lf 16040714383) (lf 141304358904033) (lf 30239724216359))) (node (node (lf 79791760605864921497911300) (lf 62125695672337) (lf 14967087323) (lf 3293521)) (node (lf 10268876933) (lf 69823350956079) (lf 6913040483) (lf 11274715176)) (node (lf 12819062927) (lf 8560262142083443769540) (lf 140203907735783) (lf 12819062927)) (node (lf 127005875298439) (lf 101553310987325458780586000) (lf 3227913) (lf 127005875298439))))) (node (node (node (node (lf 155655) (lf 26940786663433) (lf 114912858284177) (lf 3227925)) (node (lf 110512261111943) (lf 91882494649641645491191824) (lf 53332555816989) (lf 3244381)) (node (lf 47830433718291) (lf 11732696719070832541742) (lf 59930162274341) (lf 1597492)) (node (lf 999903581619536014) (lf 8560262142083443753096) (lf 140203773452463) (lf 999903581619536014))) (node (node (lf 9463472261) (lf 1433773) (lf 6107619411) (lf 3326241)) (node (lf 112710479126669) (lf 1499191) (lf 69825498701915) (lf 3244399)) (node (lf 118209782161559) (lf 55530505183301) (lf 130857454854342) (lf 126456051843126)) (node (lf 15100813465) (lf 7315529805) (lf 9445818463007429755056) (lf 15100813465))) (node (node (lf 2582715319200744800263) (lf 7449485359) (lf 51682885550102) (lf 3178801)) (node (lf 7674638247921714299016) (lf 516155) (lf 15101321423) (lf 10939990040)) (node (lf 17593863929864) (lf 56630687883271) (lf 1007723) (lf 131954818023496)) (node (lf 55528894308389) (lf 5302181903) (lf 2089087) (lf 55528894308389))) (node (node (lf 40134925950983) (lf 35737416622121) (lf 15101272217) (lf 3293511)) (node (lf 29139004465171) (lf 532509) (lf 53332622835744) (lf 123155772080156)) (node (lf 2214830101) (lf 44535120453701) (lf 69826572574823) (lf 139653412798566)) (node (lf 56628540203047) (lf 44535523123217) (lf 3187075) (lf 56628540203047)))) (node (node (node (lf 1597573) (lf 26391030824968) (lf 123709085556937) (lf 3162391)) (node (lf 110511187370117) (lf 97318390276241) (lf 6510321693) (lf 3277151)) (node (lf 47832446984211) (lf 12819292335) (lf 486444291670442020) (lf 819252)) (node (lf 53328528777241) (lf 745551) (lf 62129722499121) (lf 53328528777241))) (node (node (lf 11074117765) (lf 7315267629) (lf 14832836805) (lf 3309861)) (node (lf 1216014783430647814) (lf 30239925518358) (lf 69825364451415) (lf 3252619)) (node (lf 12282159239) (lf 1459221259950268420) (lf 1071984270166769830) (lf 14362001472)) (node (lf 123705863938193) (lf 14027432133) (lf 811091) (lf 123705863938193))) (node (node (lf 10134610055) (lf 4228243471) (lf 999917878962077846) (lf 3162431)) (node (lf 1204243) (lf 12819325083) (lf 17114587355) (lf 123155503644696)) (node (lf 7969822186296669536392) (lf 118211393167559) (lf 7584194661) (lf 126458199326806)) (node (lf 88253503491431971867082756) (lf 14027448519) (lf 69827176415294) (lf 88253503491431971867082756))) (node (node (lf 40133852209157) (lf 62126769446959) (lf 1794139) (lf 3244363)) (node (lf 29139004465157) (lf 368669) (lf 141302345441489) (lf 139648446742556)) (node (lf 990878240020267148) (lf 360328107062231048) (lf 69826572574767) (lf 990878240020267148)) (node (lf 88859811120685952352403462) (lf 44535388905489) (lf 3260675) (lf 88859811120685952352403462)))) (node (node (node (lf 1597587) (lf 8560081976655523119240) (lf 123709085556881) (lf 3195163)) (node (lf 110512261177481) (lf 3691421747) (lf 123709890977949) (lf 3162467)) (node (lf 10268893331) (lf 4362592305) (lf 61029808365607) (lf 16107044916)) (node (lf 53330676293657) (lf 1679555) (lf 62129789599792) (lf 53330676293657))) (node (node (lf 7231862348606289805445) (lf 892973) (lf 1761367) (lf 3309863)) (node (lf 11745222791) (lf 104465954168982) (lf 12913288357382577635406) (lf 10939924496)) (node (lf 1253401) (lf 918844288368394372) (lf 128108608430249) (lf 876608)) (node (lf 811043) (lf 15906480269) (lf 1040507) (lf 811043))) (node (node (lf 13355901063) (lf 12819243183) (lf 122060220711062) (lf 3309887)) (node (lf 5570224147) (lf 3959857181) (lf 17114587343) (lf 139648178307096)) (node (lf 1270064576834273307) (lf 127007083520135) (lf 7584194605) (lf 15033204832)) (node (lf 774711505958748292) (lf 14966972615) (lf 140754602934462) (lf 774711505958748292))) (node (node (lf 40134926016521) (lf 62125695672361) (lf 6376087635) (lf 3178833)) (node (lf 10537312403) (lf 69823350956091) (lf 9445746397716005126304) (lf 524323)) (node (lf 14966595727) (lf 119311039013063) (lf 110620845065368920025317422) (lf 14966595727)) (node (lf 127005875314855) (lf 53331750363153) (lf 3350935) (lf 127005875314855)))) (node (node (node (lf 2483101701) (lf 483373) (lf 132505178546321) (lf 3211553)) (node (lf 9887797121271134789636) (lf 3691405331) (lf 123709890863261) (lf 3178861)) (node (lf 12282175639) (lf 35738289045536) (lf 60480052543526) (lf 109963377180726)) (node (lf 10805813401) (lf 1053962173398220994) (lf 141303419314353) (lf 10805813401))) (node (node (lf 4764803079) (lf 11611185293) (lf 52232641372183) (lf 3244331)) (node (lf 2951695242168969035784) (lf 12416630952) (lf 123710025162959) (lf 9664495632)) (node (lf 18143619751945) (lf 56630687899719) (lf 131957033337000) (lf 117661166649416)) (node (lf 29140078370853) (lf 6376005711) (lf 8523833403) (lf 29140078370853))) (node (node (lf 13745036271623) (lf 16040583343) (lf 123709622509769) (lf 3293509)) (node (lf 84672462880915) (lf 4362510365) (lf 53332689952801) (lf 10469507100)) (node (lf 120407060603027) (lf 7896134315035445444742) (lf 132507057627309) (lf 876644)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 17249059056) (lf 56628003282983))) (node (node (lf 92918464454791) (lf 35737416572945) (lf 14967070875) (lf 3227987)) (node (lf 10537312389) (lf 69823216705591) (lf 13060772241828668530722) (lf 11274813480)) (node (lf 855771900466610318) (lf 7969930299079227113608) (lf 132507192058063) (lf 855771900466610318)) (node (lf 8486322024707295297670) (lf 101553901283135817486237712) (lf 3326217) (lf 8486322024707295297670))))) (node (node (node (node (lf 1161947396767268868) (lf 26391030841380) (lf 132506252353743) (lf 3277077)) (node (lf 84122371432581) (lf 97318524493969) (lf 6241869853) (lf 3293533)) (node (lf 30238247673863) (lf 12819325111) (lf 59380406698052) (lf 13422362676)) (node (lf 1318945) (lf 647245) (lf 8855513644349823500462) (lf 1318945))) (node (node (lf 10000343173) (lf 1053944579064430754) (lf 5839151123) (lf 3178789)) (node (lf 112711552868493) (lf 34638307581975) (lf 53332690001999) (lf 3285391)) (node (lf 12282159251) (lf 42336097181701) (lf 130857454854310) (lf 139650191573046)) (node (lf 15100813457) (lf 6241755205) (lf 1007715) (lf 15100813457))) (node (node (lf 10134560903) (lf 4228243495) (lf 119311441649815) (lf 3309875)) (node (lf 7674638256168252850316) (lf 483379) (lf 17114603743) (lf 10200973336)) (node (lf 6789122479188201341064) (lf 12027664488512367419398) (lf 1941739) (lf 139651399532616)) (node (lf 55528088969221) (lf 7449862223) (lf 69826438225983) (lf 55528088969221))) (node (node (lf 13745036271621) (lf 26941189333009) (lf 14564270233) (lf 3342663)) (node (lf 15944596496389) (lf 3557138461) (lf 53332488618016) (lf 10469802012)) (node (lf 3394345040695296950284) (lf 44535120453641) (lf 62129856897103) (lf 16107044971)) (node (lf 56628540137479) (lf 62128917192783) (lf 3195139) (lf 56628540137479)))) (node (node (node (lf 1335431) (lf 128105521225897) (lf 132505178579145) (lf 3211543)) (node (lf 110512261111941) (lf 132503030833321) (lf 6241755165) (lf 3293535)) (node (lf 47832446984199) (lf 140200551833775) (lf 59380406452260) (lf 15435874356)) (node (lf 53330676293661) (lf 876635) (lf 62129789829200) (lf 53330676293661))) (node (node (lf 13221601413) (lf 368677) (lf 1777861) (lf 3326245)) (node (lf 9731956871) (lf 34088551759894) (lf 69825364418639) (lf 3187075)) (node (lf 14429642887) (lf 13758963909) (lf 130857387475110) (lf 15033172032)) (node (lf 303139) (lf 14832771277) (lf 811059) (lf 303139))) (node (node (lf 11208351879) (lf 7449600047) (lf 122060287959190) (lf 3211583)) (node (lf 1543675923) (lf 4362559541) (lf 140202699579599) (lf 10201366552)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 62129722662989) (lf 14362173526)) (node (lf 88255274378863047984037892) (lf 14966989007) (lf 69826371108926) (lf 88255274378863047984037892))) (node (node (lf 40134925950981) (lf 62125695688721) (lf 6376104027) (lf 3260747)) (node (lf 10182728842672787832836) (lf 11658630516849915559964) (lf 9445746397716005191888) (lf 426019)) (node (lf 990879889489035404) (lf 40136872591368) (lf 69826438291535) (lf 990879889489035404)) (node (lf 96218610196615) (lf 62128917192781) (lf 3293443) (lf 96218610196615)))) (node (node (node (lf 873787397950718084) (lf 8560118005452542083208) (lf 132505178579089) (lf 3277083)) (node (lf 110512261243017) (lf 3959857203) (lf 14832853149) (lf 3228003)) (node (lf 100615582834835) (lf 4362592289) (lf 56631493189671) (lf 17046683700)) (node (lf 53330676293649) (lf 1794253) (lf 62129655382064) (lf 53330676293649))) (node (node (lf 1105927) (lf 11879686309) (lf 52232641470535) (lf 3326247)) (node (lf 927837190414786694) (lf 101167352037526) (lf 123710025195735) (lf 9664102416)) (node (lf 18143619768341) (lf 1630279) (lf 132506789159081) (lf 1925184)) (node (lf 1351843) (lf 8707854109071898083468) (lf 1007707) (lf 1351843))) (node (node (lf 13356032135) (lf 11879702671) (lf 15101272279) (lf 3350935)) (node (lf 3025491222364862709779) (lf 483381) (lf 1843297) (lf 10940022812)) (node (lf 10537361555) (lf 127008023109831) (lf 7315693645) (lf 15033262176)) (node (lf 94569074278532) (lf 16040714439) (lf 1153061708313116862) (lf 94569074278532))) (node (node (lf 40134926082057) (lf 35737416605713) (lf 8255168603) (lf 3211601)) (node (lf 86321931657349) (lf 35738356211759) (lf 9445746397715736690848) (lf 1335360)) (node (lf 14966841505) (lf 128107132035271) (lf 110621361578709332567638062) (lf 14966841505)) (node (lf 127004935774343) (lf 62127843385361) (lf 3178761) (lf 127004935774343)))) (node (node (node (lf 4630585349) (lf 876591) (lf 132506252353681) (lf 3244321)) (node (lf 86321394720901) (lf 92484965266054652776169490) (lf 14832738461) (lf 3309933)) (node (lf 14429659287) (lf 1614019) (lf 56631426072614) (lf 117659958689846)) (node (lf 10805813393) (lf 1679437) (lf 8892402629997261095088) (lf 10805813393))) (node (node (lf 2617434119) (lf 15906218125) (lf 51682885648454) (lf 3260715)) (node (lf 97316511015053) (lf 12416630936) (lf 140202833862871) (lf 9664552976)) (node (lf 17593863946260) (lf 47833655336967) (lf 893035) (lf 123158724870216)) (node (lf 24741763391493) (lf 7449747535) (lf 1007725) (lf 24741763391493))) (node (node (lf 40133315338247) (lf 16040452239) (lf 123709622509721) (lf 3342661)) (node (lf 1220629) (lf 532533) (lf 53332555735073) (lf 13087506460)) (node (lf 14698111123) (lf 8486430125394151096454) (lf 131957302050988) (lf 16107044964)) (node (lf 30239321546759) (lf 1712209) (lf 17249059040) (lf 30239321546759))) (node (node (lf 110510650499207) (lf 62126769446953) (lf 122060556427418) (lf 3277139)) (node (lf 702645114753925252) (lf 69823216672815) (lf 59930162520133) (lf 11275108392)) (node (lf 999887088542466190) (lf 8560226109437932765320) (lf 132507192058031) (lf 999887088542466190)) (node (lf 1384489) (lf 101553901350691461298487312) (lf 3326221) (lf 1384489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10fa3b6c33d087d 0x17323b7c343094e 0x16a42e647718b6a 0x1dd6267844a8ee7) (w 0xaa23bbc33d0889 0x73c11182ff03b6 0x17942f586270c7a 0x1de600385e30bd2)) (q (w 0xe723bdc5650b95 0x11023bec4c50976 0xa54155477f8b62 0x1e0e08f844e8f03) (w 0x1e1625e834d0899 0x1c1a3c3c4fb0a35 0x1ac4335478988ce 0x1e3618882b08f17))) (q (q (w 0x1caa3c7c3110569 0xaec38c479188ce 0x11423c9c6c90dfa 0x1304227479586a2) (w 0x1e662d485c88f2f 0xd4c229479b887e 0x1e7617c85cc88a7 0x1b7230ac6b10c29)) (q (w 0x183c088479f833a 0x93412482a88c1f 0x1e8619784328493 0x184a3d1c2950545) (w 0x1a4433845f18be2 0x184e11183910c82 0xf161e283c90f35 0x190a1e4c353002d)))) (q (q (q (w 0x142a321c2230bea 0x134c3c1479b8b5e 0x1e960ce81488f07 0x1c023d3c0f90db1) (w 0x89a3d4c6fb0576 0xd4c22847ab846e 0x127c07a84328f5b 0x7d429647af865e)) (q (w 0x1ece18482268f63 0x1cba1e4c3210791 0x6ac0a447b58356 0x1ee62dd85cc8f6f) (w 0x862320c6410445 0x11fa3ddc53503ee 0x127c3d0415d82ba 0x1efe07b81508f7b))) (q (q (w 0x15d41c8878b0d45 0x18f435685e88f83 0x12a421f47c3800e 0x1f1e14a82a88f8b) (w 0x17ca3e4c1c50a15 0x71410345f38bea 0x1f2e1f984e68beb 0x13923e6c10b0889)) (q (w 0x17a400347cf87f2 0x5640c045e98bd6 0x1f4603b836e8bd7 0x170a3e9c6430d55) (w 0xfcc1b847d58752 0x1f0c11147d780ee 0x18f631e82228f87 0x141a3ecc5af0551))))) (q (q (q (q (w 0x19b41c847db8b4e 0x1f760ad847e8cdb 0x67c06547df899a 0x6540c686dc8fc3) (w 0x1f962d585cc8fc7 0x178e2f285e3000d 0x11122f2c18d09c5 0x13342ec47e78202)) (q (w 0x1fae08381428fd3 0x93c2ba82f50fa5 0xab23e9c5c90b9a 0x67c0b747ed852a) (w 0x110c2d882ac8fdf 0x1fce2d884428fe3 0x17623fac0770285 0x3ac0a247f78622))) (q (q (w 0x1fee0e282088ff3 0x31a0b5c15702d5 0xa4406347fd8146 0x200603b87fa8fff) (w 0x3d4401c15701b9 0x201e18585d8900b 0x202638c81f50df9 0x52a405c0870185)) (q (w 0x16c1b8480d833a 0x20462a685c2901f 0x12d41c8878b0d15 0x1e2e04f880a896b) (w 0x110a05bc25b016d 0xbac36e425b8202 0x204e19184329017 0x142240ac3cd09e1)))) (q (q (q (w 0x82a40bc2a30b5e 0x16b428d481980ee 0xdc240ec4431037 0x15942e4481f87ee) (w 0x208e25e844a9043 0x1472412c4b70895 0x15c4309482789f6 0x16b428f48298ade)) (q (w 0x20b62d3851a9057 0x1722417c40d09f1 0x1c4c3be48318b6a 0x2343df477d8e0a) (w 0x20ce2b185d08f7f 0x10ca41ac3690a1d 0xa421948378902 0x20ee19b852a9073))) (q (q (w 0x20ac221483d83b2 0x210622b844e907f 0x14aa12ac2550f55 0xfdc1b947ab8096) (w 0x17ce2f980069087 0x612422c07506e5 0xc3c3d948478162 0xfdc2b28594861f)) (q (w 0x212625f844e8f67 0x147a425c3f70b2d 0x213e19e884d89f6 0x214620c85310705) (w 0x2142429c5b50b95 0xbc42ea485186aa 0x175242ac5ab0556 0x75242bc2270616)))))) (q (q (q (q (q (w 0x2da0eac02d047a 0x6dc0ea404f809e 0x7561908360816f 0xd7a11ec5490b0d) (w 0xc841ae435f8642 0xc7e18f833486bb 0x7f219ac45d0f09 0x15242c441fd8372)) (q (w 0x15262a3856086c3 0x75a2a3c5470abd 0x6dc0e941d7836e 0x6de0db825483a7) (w 0x7a212ac53f0ab5 0x6c40f641e98362 0x6c60d881ea83db 0x7320d9c1b3053d))) (q (q (w 0x15042bb41cd835e 0xa7e2a0857883d7 0x13f22adc5410ae9 0x6bc0e744fd8a86) (w 0x157e04287ba839f 0xf122b0c1a90f15 0x150441443c5895e 0x6be0d787788aeb)) (q (w 0x1a2bbc5ef000d 0x17b400345798bce 0x161e31c8222800f 0x88a2c4c63b0445) (w 0x191c0d942238c7e 0x179e33483908367 0xe422f6c66b0721 0x19c41c845ef8cde)))) (q (q (q (w 0xe4633983908c73 0x10aa31dc67d0855 0x1a04215463f8cfe 0x191e34b84fc8857) (w 0x13f2334c69b09f9 0x1a5427e466b8d32 0x1936357864c89fb 0x161a306c6af0c19)) (q (w 0x1abc2f345878d5e 0x13f635784fc8bcf 0x15e2314c6b10c51 0x1ac42c445798d62) (w 0x17b635885ec8b13 0x18122fdc6ad0bf5 0x1ab431546058d5a 0x18ce35686328c57))) (q (q (w 0x198a32dc6ad0cb5 0x1ab431d46638d5a 0x191e35686468c77 0x88a003c6a7000d) (w 0x1a9c2f742238d4e 0x182634886088bdf 0x188a30cc6910c31 0x1a4432e46238d22)) (q (w 0x199634886648cbb 0x1a1a337c6910cf5 0x1a4434746718d22 0x15de34885768ce7) (w 0x180231cc6910c71 0x195c31746018cae 0x18de32b86368c5f 0x182a2fec6570bf9))))) (q (q (q (q (w 0x195c325460b8cae 0x17fe32b85fe8c97 0x5a312c6570c49 0xe5400b43218642) (w 0xe6e1cd8016872b 0x5a32bc729002d 0x1b2c00b467b8e36 0x19fe38280168cfb)) (q (w 0x5a340c6bb002d 0x541ce40178dbe 0x36006839c802b 0x19a2008c0110739) (w 0x6d4335439d836a 0x13f60da84fc8cd3 0x195a0dac1b50c8d 0x1bcc33d46478dee))) (q (q (w 0x19ae362867c8caf 0x1a0233dc6f10cfd 0x1b5c00b467d8d6a 0x19fe0e28816802f) (w 0x48609081170c8d 0x2142340c1c50a1d 0x7d429546878106 0x12e426180108d1f)) (q (w 0x85c11b81d68d23 0x8de0fb85350abe 0xa042afc54d1095 0x1c1c19e870e8d2b) (w 0x109c19f85e88d2f 0x1c3a34cc441088a 0xc7234dc7150aca 0xb9436c46a78502)))) (q (q (q (w 0x6da357c2df0d5b 0x86410b82b30612 0x149a0dbc1f50a66 0x1f2a10cc57b03ea) (w 0x169c2e14309832a 0xfcc1b946b18a12 0x7740f187c28d6b 0x1b1608185e88d77)) (q (w 0xe42365c4a50f71 0x51236bc3e707de 0x4a406e46df81ce 0x44c00386108de7) (w 0x1c6e14e82aa8e0b 0x13fc2d947298206 0x1e1625284e28ef3 0x181a3c5c5b10555))) (q (q (w 0x12143c24007800e 0x1ae40cf86dc8c0f 0x1ee60f0851e8f0b 0x15da3bac34d0ee9) (w 0x159428d47bb81c2 0x5432347c389f6 0x32a40bc00d0022 0x16ac1544829813e)) (q (w 0x216e0ef82ac90b3 0x217605780a30181 0x217e29f85410b1d 0x1ba2362c1070d89) (w 0x114a430c6e106a2 0x15342834453825e 0x192632482ee90c7 0x88c32948658bce))))))) (q (q (q (q (q (q (w 0xc7a433c2c50606 0x170a434c3b3005e 0x9142e5486b8a8a 0x9142e7486d8486) (w 0x2164436486f8486 0x191242cc2430482 0x19d2142c2850b0e 0x21ce1fe88718bce)) (q (w 0x113a43ac3510895 0x21e6098887788b2 0x21ee1218241055d 0x21aa43ec2430551) (w 0x1f6c2e1486b8a7e 0x3c23edc5570742 0x134c39d4007800e 0x2206020851e90ff))) (q (q (w 0x220e1228241104d 0x146a442c4fb0a11 0xfc4404887878e 0x22261d0832a9103) (w 0x19b2445c4fb0a0d 0xeac287488d87c2 0x15042e443ab874e 0x16f42e6488f8a8a)) (q (w 0x13ec440489185ea 0x225603b83709127 0x12ac27283bf0b91 0x22661f08370912f) (w 0xdca44dc0cf000d 0x1843f5489d87ea 0x17642bd85e0913f 0x1ac10648a18baa)))) (q (q (q (w 0x11643ca48a3838e 0x21e62698878914b 0x1dc2296c57b0a59 0x1cdc40b48a78942) (w 0x22a6352855a902f 0x172a455c4ab0b99 0x76415c48ad8b7a 0x22c600a8320915f)) (q (w 0x149a459c6ab0ab5 0x190245ac5310af6 0xc1245bc26504e2 0x15ec29243058ca6) (w 0x4cc228465386a2 0x115245dc3531173 0x224430948bd866e 0x2306194836e917f))) (q (q (w 0x21d2329c5310ca5 0x5cc062487588b2 0xc4c2ea41738196 0x12ac25286389187) (w 0x12ac252866c918b 0x132c2688816918f 0x232e098878e9193 0x1762466c54d0b2d)) (q (w 0xf3421048cf87ae 0xfc61f884e691a3 0x1392469c48d09c5 0x40445e48d587ea) (w 0xd341a988b091af 0x23662db85c29163 0x236e1a684d10895 0xdf212ec25d0479))))) (q (q (q (q (w 0x2940b748dd808e 0xa2c05880c691bf 0x2276039889c8517 0x50a317c62f0399) (w 0x220c18e48e180c6 0x221e19d88869107 0x238e19285570a0d 0xaa2472c65d0d3d)) (q (w 0xab2473c2f703ca 0x15dc36288e983ce 0x146a475c6410c7a 0x191a476c3bf0776) (w 0x32406580af013e 0x23c60f5882691df 0x31a479c6a303d5 0x167a012c0c9004a))) (q (q (w 0x112a47ac5330af6 0x14c429248f78992 0x14cc10c48f98af6 0x44630881108433) (w 0x163a308c19311a9 0x12c1af48d58aca 0x117c08f879691f7 0x12602487aa88bf)) (q (w 0x13923d5c125089d 0x49422848fd87e6 0x113c1ea835e91ff 0xcec28d490188a2) (w 0x20ac3b649038ace 0x40415881d91057 0xcf43b8877705e2 0x241e0ec884e920b)))) (q (q (q (w 0x1a6408281090be5 0xf2a484c66d0722 0x15ac19c83c5878a 0x243627d88629217) (w 0x207a487c0731085 0x128c271481f80e6 0x42c22149118906 0x24560ca813e9227)) (q (w 0x245e2eb825f0309 0x246607e83310865 0x13d248dc1a709e1 0xd3c292491d883e) (w 0x15ec2e8491f8b06 0x1e0e22d87829243 0xdba40ac4bd1029 0x130c2eb492380b6))) (q (q (w 0x248c0a449258b02 0x249e1e981849247 0x1142494c4c70bad 0xc72495c44f07aa) (w 0x158c28d492d84fa 0x24c62da879c925f 0x24ce2258055089d 0x115249ac5bf0a0d)) (q (w 0x1cc0a14937825e 0x174412e85d49273 0x24ee14985a284bb 0x1f3a49ec4a91261) (w 0x16ac15547cf8326 0x25061ac8454927f 0x13c24a1c4c108a5 0x8fc2a44945881a)))))) (q (q (q (q (q (w 0x251e26284f08a93 0xaaa4a4c1a109e1 0x16524a5c29505f2 0x32a4a6c28107ee) (w 0x254620b894f814a 0xae24a9c35f0895 0x764105495585e2 0x256607d814c92af)) (q (w 0xae24adc4190709 0x92c0f5495d8622 0x258604b838492bf 0x52a4b1c1f5056d) (w 0x12842274965834a 0x25a625f85d092cf 0x25ae28f81d912b9 0x25b629a808f042d))) (q (q (w 0x5a24b7c77f0559 0x7524b8c49d014a 0xdec1c283d70096 0xbf417f861292e7) (w 0x147c12581e892eb 0xe9c1b549778a36 0x25e62a983eb0b86 0x25ee1b8813b09c9)) (q (w 0x42c4bec77f0555 0xc4013821292ff 0x260e08d87a49303 0x2240e8828d0429) (w 0x43c42d81ce930b 0x190431e85770c56 0x97c1ed823c930f 0x97e2a68508847b)))) (q (q (q (w 0x5123ccc7990881 0xea41b5498980e2 0x16d425485c89317 0x263e24684e6931b) (w 0x112a4c8c4d31081 0xfd4273499388b6 0x149c1eb835c932b 0x1bbc16f86f4932f)) (q (w 0x1bd62b1858e8ddf 0x1a3a4ccc1370889 0xed42a44997932e 0x266e04b81488a93) (w 0x1f124cec12d0309 0x267e44b83bb0b52 0x203a3cac1190f29 0x21a4219480f866e))) (q (q (w 0x11744a149a182de 0x1e5623087949287 0x25c2234c4690d0d 0x2411b4687835a) (w 0x8de0cf88ee8013 0x22477c4af1215 0xe8c3ed4009810a 0x23be1f188ee8fb7)) (q (w 0x1f22485c1c50f45 0x39c3dd47c989f6 0x4c438c47bb8dde 0x268e32d832a92e3) (w 0x72c15149a58cda 0x78c0308208934f 0x24762ed891c9353 0xdc2337c66f0d3d))))) (q (q (q (q (w 0x414221469f87be 0x26b619e89ab884e 0x91412187d90a39 0x26be19e851a8fb3) (w 0x42c0a049b189f6 0x106423184ee9367 0x26de01d81e8936b 0x12ca4dcc1050881)) (q (w 0x110a4ddc5ed0d16 0x153c28349bd867a 0xab2283c5ad064a 0xa7a2a7c10d053a) (w 0x42c4b749bf8496 0x3400a867c9383 0x115233ec6c10022 0x127427a46c1897e))) (q (q (w 0x92c2ca49c38826 0x11d431f49c58482 0x18fe1a8882488eb 0x271e2dd84ad0b91) (w 0x172a4e4c1a702fd 0x12bc30949cb927e 0x138a4e6c6ef095a 0x1f4a4e7c4e50746)) (q (w 0x1bbc2ba47d38dde 0x1aee37786ba8aeb 0x15e22f1c6ef0bc5 0x1bbc2f945798dde) (w 0x17a637785e88be7 0x19022bbc6ef0aed 0x1bbc32146418dde 0x18f6377863c8c87)))) (q (q (q (w 0x16222c3c6ef0b0d 0x1bbc11145898dde 0x1a6637786988447 0x22fa382c6ef0e09) (w 0x1bbc30948bf8dde 0x22de37788b68c27 0x1a142c6ef0509 0x1bbc44d40078dde)) (q (w 0x219e37788669137 0x23aa362c6ef0d89 0x1bbc48448eb8dde 0x25d637789749213) (w 0x184a377c6ef130d 0x18d40d8498787c2 0x15dc32049d18aee 0x21cc13b861293a7))) (q (q (w 0x27562f185f684ef 0x18cc0f449d780f6 0xfcc2ca41e98c7a 0x276e2f9839093b3) (w 0x14724eec18f11a5 0x1f1a4efc2ad0b5e 0xa8a4f0c1e505fe 0x8fc0b749e3838a)) (q (w 0x179c3418490847f 0x17241de858e93cb 0xce421f49e78ad6 0x15e430749e9895e) (w 0xc1611183048c1f 0x27ae25384a30cd9 0x10ca4f6c30f0bb1 0x27be19880fb08ce)))))))) (q (q (q (q (q (q (q (w 0xcc4219802706f9 0xa5408582aa93e3 0x27d60ec852e93e7 0x1dc24fbc2d70c25) (w 0x71410649f98952 0x27f609282b693f7 0x1dea4ffc1e10f8d 0x21c41fd4a018b6a)) (q (w 0x28162aa86129407 0x82a503c1e11381 0xcf41b54a0983c2 0x28360ec82b29417) (w 0x170a507c3370a51 0x154c4594a118b6a 0xcdc3f34a138c86 0x15342c847e78572))) (q (q (w 0xab42d88912942b 0x16ca50cc10b142f 0x4342204a1b884e 0x287e03a820a943b) (w 0x288608c80f30299 0x1c4e39b82df0e25 0x1cde085878b1225 0x288e11782350a11)) (q (w 0xa5e14b82990d75 0x184a512c93312a5 0xc72513c2d305c6 0x40415c4a2992aa) (w 0xcf44154a2b85e2 0xd14087883e9057 0x28b60ca831c907f 0x24a2517c62b0c79)))) (q (q (q (w 0x1dc106492985e2 0x114447d81489463 0x28ce04f80c291f7 0x7ac51ac6430d55) (w 0x15e02b835e946f 0x111251cc5690c25 0x28ee1f9833d12f6 0x18d251ec2f91401)) (q (w 0x15d251fc9770aee 0x12a42704a418906 0x20da522c3f31487 0x1441af4a478646) (w 0x13ec0e2825e9493 0x3ac07188ea84bf 0x2936362863c9497 0x13823e6c4a90f99))) (q (q (w 0x40c09f4a4f8906 0x2416254890494a3 0x1722529c0e313b5 0x176252ac4ab0ade) (w 0x8444d4a5785e2 0x130422b84f094b3 0x297611589d294b7 0x10fa52fc49b14b5)) (q (w 0x298619e8425095a 0x83234ec5870d39 0xffa531c1c104e2 0x49c40243ff90e2) (w 0x78c1a2884c90e3 0xdcc1d384e694cb 0xbd44564a6787d2 0x29ae23184f094d3))))) (q (q (q (q (w 0x2212536c6230335 0xdca100c8270402 0xb644f24a6f80ee 0x91c1054a718c26) (w 0x18f40ef85e894e7 0x29de4e282ae94eb 0x29e62db846f0b85 0x138c27284830dad)) (q (w 0x41408485f294f7 0x29fe260884094fb 0x8ac3094a818262 0x2a162da88209507) (w 0x2a1e2ca822d0b1d 0xdaa544c33f0bd1 0xec50b4a8b864a 0x18c2546c10b007a))) (q (q (w 0x6c414d8a8f8b12 0x170c1d1858e9523 0xf041b54a938aa6 0x2a3c0d84a95877a) (w 0x1b5c2a9858e951f 0xbec17a8640952f 0x2a6e416877a9533 0xaba54ec3f71389)) (q (w 0x169c28e4a9f83b2 0x2a8e0f0882a9543 0x16521f8c48907e1 0x128c1c84aa5849e) (w 0x2aa608785e8954f 0x3be2f1860301dd 0x147241fc1e7107d 0x52a555c247049e)))) (q (q (q (w 0x6ec1094aad88b6 0x8d42cb4aaf83b2 0x24b60cb892c9563 0x266a559c45b089d) (w 0x4240a0499b88c2 0x10c1054ab580c2 0x165255bc349007a 0x1a9a55cc3c7077a)) (q (w 0x43c2f94abb8322 0x17cc1a28442957b 0x11cc2d94abf94fa 0x2b061e1883088e7) (w 0x175a48ec4c71239 0x15ec26383110bb6 0x83412081ec9587 0x193c1814ac58412))) (q (q (w 0x2b262c78766958f 0x165a565c519055d 0x1e3c38b4acd8502 0x2b3e2bb81b28f1f) (w 0x16ca568c1fb0a55 0x14b2569c5450a86 0x18c4562452d8a62 0xeec1e1858e95ab)) (q (w 0x2b66133863c95af 0x6ba56dc5bb0721 0x6be0e28295037a 0x173256ec0af00b1) (w 0x164a56fc5bd058a 0x164e134820b0496 0x18f2334c6390cd1 0x2b62570c27504d2)))))) (q (q (q (q (q (w 0x18dc0f6427384e6 0x7b619c833d0722 0x170a056c24d0159 0xf6c2ec45ab8b56) (w 0xc442ea43db830a 0x2b8e08680d695b3 0x19619f806506dd 0x89a38dc10d0e35)) (q (w 0x1c4c18742278e26 0x215e3898856861f 0x320dbc713036d 0x1c4c008400d8e26) (w 0x5638980148023 0x22c2348c7130d21 0x1c4c4f648b18e26 0x27b614d85b28e27))) (q (q (w 0x27b2572c0cf0c1d 0x3433d49ed8b72 0x2ba613f859695cf 0x214a575c2f70c81) (w 0x1922576c24b048e 0x25d44dd46498b0e 0xbcc111868c95df 0x110a346c4b305ee)) (q (w 0x16e43244af1866e 0x2bd6137864095e7 0x2bde00a801115cd 0x66202fc05f06e1) (w 0x2be630f863d04de 0x2bee1c383890965 0x25da57ec313044d 0xb6c3204aff9102)))) (q (q (q (w 0xcfc2214b01859e 0x2c1627d850a9607 0x245a583c23d0309 0x158c2eb49178626) (w 0x245e48b88569613 0x1aca581c10f1605 0x1642359c19d0346 0x15342874b0b8b82)) (q (w 0x17602e8142961b 0x1b72587c159044d 0xc1c11341ab8356 0x13ec4bb4307861a) (w 0x2c460c986b8861b 0x1742589c6310619 0x2d402c4b1587ae 0x55c33d40b583de))) (q (q (w 0x106429b85a283df 0xbdc136831c8b47 0x2c6612381b0962f 0x172a58dc54f0e36) (w 0x101c27a4b1d8ada 0xc1c2f58226963f 0x2c862b685908bd7 0x2b4a591c3a306d5)) (q (w 0x4744b24b25852a 0x192611a864892cb 0x8f40c14b27849e 0x2cae2a6870c9653) (w 0x26522bfc57f0a4d 0x42c09f4995832e 0x2cbe1d2836a965b 0x195a42ec07d10b9))))) (q (q (q (q (w 0x17a44f54b31822a 0x26060fe89809667 0x217259ac86d1641 0xd0c222485d851a) (w 0x79428e4b37894e 0x28162a98a049673 0x274259dc1150cf5 0x230c42b4b3d938a)) (q (w 0x230e03986b690af 0x2cfe0c381ad0286 0x5025a0c26d1641 0x158c2944b4380c6) (w 0x1f0e19e87c2968b 0x276a55ccab91375 0x46c5984b47867e 0x2d2601d851e9663))) (q (q (w 0x85c0fec25303f9 0xf641be42538436 0xab412388669697 0x9525a7c9f3169b) (w 0xfe4273469d8d3a 0x104c27c4b518326 0x2d560ad816896a7 0x219a5abc63313d5)) (q (w 0xd0c4ed4b5985d2 0x79c4e949db868a 0x2d1619b8b4496b7 0x89a5aec0b30191) (w 0x73a5afc28d050e 0x18a42fc4a2f945e 0x2bae1798aea96c3 0xae25b1c06714f9)))) (q (q (q (w 0xfd41b84b65860e 0x45408d864696cf 0x2dae18d859696d3 0x21120d7c1c3035d) (w 0x714284484587ea 0x2dbe0c9898896db 0x14a25b8c57d0a51 0xd3c5b84b73869e)) (q (w 0x2d160ec8b4496e3 0x612185c30b15f9 0xc1c15a4afd860e 0x2dde08e814e96eb) (w 0x50a5bcc5771601 0x159c51c4b7b80c2 0x18fe22e863e9473 0x2cc23d5c45b0f55))) (q (q (w 0x14c45b84b31823a 0x288622d8a2096e3 0x297a48ec1a71239 0xa745714a5f8342) (w 0x281629f8a0495c7 0x1f6251cc5411471 0x1458d47d983ca 0x7b619f81ec9637)) (q (w 0x2b8a3e9c88f0fa5 0x67c42e4ae3884e 0x2df603b89b290bb 0x2cc60ce8b31029d) (w 0x2dfe0c880730289 0xe0c29483d306c1 0xd540fb8059016a 0x2d611a859080b3))))))) (q (q (q (q (q (q (w 0xd8618388470bd5 0xa7a2f5c18b027d 0x56c0c04847946a 0x2e0e0e182a29703) (w 0xdfe0a1805b06fd 0x2bda5c2c40909e9 0x545734b8789aa 0x130c25cc4b90d22)) (q (w 0x251e20089468d23 0xaca41dc83b0f89 0x2cea159c1f5061e 0x1dc0a24ae78236) (w 0x2e2614c82a29677 0x19ea5c5c1090881 0x1fc56e4b8d824e 0x2e3e0fd8355025a))) (q (q (w 0xada018c0310865 0x267c27241b98372 0x2e460e18ac4933f 0x5ba0dcc1b916e9) (w 0x6125bac09f01fa 0xf3c0644b938166 0x265a5cac0b3030a 0x1f9c294499783ea)) (q (w 0x1dcc2e482f10ac6 0x20ee254883b0b52 0xb4616882e10c81 0x12b421285bb08f1) (w 0xb541738640972f 0x269c194879a9733 0x141c336479b8396 0x141e2208699084a)))) (q (q (q (w 0x1625cdc61502a9 0x16629a812d010a 0x14ba5cec07d15b9 0x11143cc83370ac6) (w 0x158c5078736973f 0x42c54f810b1396 0x283e21389d09397 0x18c42138ad30b11)) (q (w 0x8bc16281b113a2 0x26cc123801d151a 0xa543d189f3055a 0x2d143cc4a9f8216) (w 0x2e8607a867a968b 0x283a0b5c0f502d5 0x25fc4b7844105fe 0x2c3c0c14a0f8216))) (q (q (w 0x2d7604a8b5c961f 0xab45d1c0430889 0x68436e4ba5821e 0x2bc6578868e974f) (w 0xf7c276881306e5 0xdc41928b4689db 0xf0c454481386e6 0xf0e22287990d32)) (q (w 0x50a34cc57915a9 0x4f41b948a9830e 0x2d1e32c832c95ab 0x2dea5d4c3a106dd) (w 0x4244704b7b8212 0x1104127877291c3 0x1bba1e1c3c30f32 0x283a377c1c5037a))))) (q (q (q (q (w 0x283e085896f1746 0x1bba5d1c1911271 0x57400a46ef852a 0x2eb62b187f69757) (w 0xc7c01780290185 0x17e1fb805e975f 0x12b45d8c4250881 0x28762138a1c9767)) (q (w 0x273c27286071119 0x2b942138440911b 0x76c3e34ae581de 0x2bc0614bb585fe) (w 0xeb41e88010976f 0x216e087885a9773 0x15da459c6431165 0x3965cc80e501da))) (q (q (w 0xab2076c11d0f19 0x10fa5ccc29503c2 0xfa45454bbb8b5a 0x2ef635481ea9517) (w 0x2d9a5dfc2410509 0xc8c3404bc180e6 0x2f0e0f0884e8d03 0x28625e2c1891271)) (q (w 0x2c2250cc1e1067a 0x1cdc584c81d05e2 0x36407f4bc78216 0x118c20684ee9793) (w 0x2f1c25084449797 0xbf43204bc78216 0x2f3e1258612979b 0xfa4245c48b09cd)))) (q (q (q (w 0x2f4e132831c97a3 0x2f4a5eac2d105ee 0x28740774bd385f6 0x122e1f7848a97af) (w 0x2af25ecc06b14f9 0x1ac36f4abd943a 0x2f6e03587f88dbf 0x2f762b383430f0d)) (q (w 0x156a4cec0af1339 0x1dcc5efc5c9049e 0x3e421947738b52 0x2f8e2f4861e97c3) (w 0xdfa5f2c5e30cb1 0x1b5a1bfc337087a 0x121627284e3090a 0x2f9e31c8b1705a1))) (q (q (w 0x2aa2283c3390a0d 0x26c43b14aa9821a 0x150456447638a82 0x92c4794ac98a7e) (w 0x1d8c4d8884f0bda 0xdac00f832c8ec7 0x196c4f548f386e2 0x122c5f34be991e6)) (q (w 0x3ac07185f28917 0x16b421b851a97cf 0x2fac4af851e97d7 0x7400f850e97db) (w 0x2fc619e87d097df 0x183a5f0c46717c1 0x29f432f460f884e 0x2fd609682b897e7)))))) (q (q (q (q (q (w 0x323c5c78b1379 0x2302201c403081e 0xd14222440f80da 0x109c4dc4bf78212) (w 0x17ac3dd82d09373 0xcf44d68a3e8bd7 0x4241a2881c947f 0x2074153852097f3)) (q (w 0x20742e3844497f7 0xdba5fec10b0e6e 0x1a2c2bc832700da 0x15041e384b31376) (w 0x244c40e8445084a 0x26b419e810b107e 0x141e28384448967 0x278a345c1fb17e9))) (q (q (w 0x14141064bf581ca 0x16f417e85cc97ff 0x1cd416f87108b7b 0x2db65b6875c9803) (w 0x1d9e3b383f31591 0x256202bc0570561 0x115c22542b1811a 0x150c2a0851c92b3)) (q (w 0x150c2a0851a9593 0x301607585e89807 0x13c253ac1db14e9 0x952493c4c5124e) (w 0xef45dd4c078752 0xa441134bbb91da 0x302e0cb84e49813 0x3ac53a86c50559)))) (q (q (q (w 0xdc2606c29501c6 0x303e0a188d791ae 0x832608c34d0895 0x71403b87fb0482) (w 0x12f422e8c109827 0x305624b87de9823 0x305e0a1801b027d 0x306617182d31399)) (q (w 0x306e17182d30c79 0xe42572cbd715c9 0xf428f4bd78906 0x307644981430076) (w 0x9ae135826d10e5 0x274a60fc87b0639 0x305c0a1829b0076 0x1ca460f82ab055e))) (q (q (w 0x3086190844a93a7 0x14cc47a85df0b49 0x177e57985c28b4b 0x23d62dc85b71409) (w 0x184a579ca390b1d 0x132457b4c2391c6 0x8b410344cf899e 0x1bc20e0c1c1110a)) (q (w 0xe9c591422d85be 0x15342c688f29647 0x4c11686468b1b 0xdaa116c00f0016) (w 0x2512612c8ed0676 0xf04309449d893a 0x52c4cd82bc928b 0x79c1a085209337))))) (q (q (q (q (w 0x5e1758016984f 0x2562614c05b16cd 0xf341af4c2b86be 0x20be24c882e985b) (w 0x22b2617c6f50a5d 0x120c46c4c3185fa 0x30ce16f867a91b3 0x13ca61ac49b0865)) (q (w 0x12dc6154c378926 0x4c44ae4c2b8732 0x26260c889889873 0x15dc21284ad1715) (w 0x3ac07480e30922 0xb7c32346718ce2 0xd8261dc67b1717 0x17842ea4c3d8262))) (q (q (w 0x20de06f8836987f 0x184a620c54d0cfd 0x121c16c82ed166a 0x7d429e4487891e) (w 0x10fa247c52f0a4a 0x30d2621c42514f2 0xc6c2ef4c3588ca 0x163c2cb822b048a)) (q (w 0x12f4499431b8b7e 0x311625b89328bbf 0x110a623c5db1241 0x29640a24c498b52) (w 0x279c2434a598286 0x121e2a685b51422 0x1a625c0e30af1 0x23c2626c71b13e6)))) (q (q (q (w 0x1f6c0e6820315d2 0x16fc2da86ab0c4e 0xc32185870c26 0x2aac44142c98592) (w 0x16fc284488389f6 0x11dc51188830592 0x38c06885b315a6 0xb2627d8143027e)) (q (w 0x11de0e68b6100f5 0x287203fc07f176d 0x28fa478cb1b16ae 0x139a51fc06d00c6) (w 0x2d861f48b578912 0xc2627c27f13b1 0xf4c06040318066 0x132c22740338196))) (q (q (w 0x314e253844498a3 0x3156031803f0285 0x303a602c0e31809 0x125c0064c5780ee) (w 0xfd46074c59893e 0x31761ab882298b7 0x113a62fc2df0e75 0x5d40654c61896e)) (q (w 0x92c51b4175818a 0x28de27d851f0f0e 0x1faa5a9c49916a5 0x2a9c27147eb80c6) (w 0x318e16b8a74954f 0x1e8c17480e301d6 0x3c2632c295055a 0x50c4d9818b1636))))))))) (q (q (q (q (q (q (q (q (w 0x18c458c8001151a 0xab457585890c12 0x42c15582f705e6 0x319e0ab81688c13) (w 0x5ba05bc0b702dd 0x2d341554c69830e 0x31b61d0832c98d7 0x30d249ac5a71269)) (q (w 0x126c5354c3581f2 0x2f4c462864094d7 0x31c6041867a98df 0x1ada639c11908a1) (w 0xd340064095812a 0x21d4383434d9162 0xf3c1d78af69163 0x20f422243cf88f6))) (q (q (w 0x2bda41ec10b1382 0x102457b4c758926 0x3dc0a44c77882a 0x31e624c8af681ef) (w 0x46433d4c7b897a 0x2d2c2b04c7d8246 0x1c022b0c08d080a 0xeb457b4b4b8622)) (q (w 0x4bc0948c2098ff 0x4c43804c21889e 0x1c5434d8c4e9903 0x313e38186fb0b16) (w 0x101e203841315ed 0x22e23d9c2810f65 0x56c57b48b986b6 0x321620b8af69907)))) (q (q (q (w 0x512643c2750b2d 0x27bc63e4c898326 0x322e172870298fb 0x19ea646c4cf089d) (w 0x4c422a4c8f8252 0x1b403185e89923 0xeb41bc831e9927 0x65c38143798866)) (q (w 0x100431f8af6992b 0x1adc64a84e68c7f 0x2bdc20084050e16 0x10161d7848107be) (w 0x139c64bc18f0e05 0x124c24b870b0db2 0x101624083df080a 0xab415586311631))) (q (q (w 0xbc455d87029933 0x1adc5e28101030a 0x1b6457b8c7707a6 0xf3c275849b0926) (w 0x1c1c3638715075e 0xc2438143d3880a 0x1c5424083d30e16 0xf4e20287070d8e)) (q (w 0x308a275c3af18e9 0x16dc2dc826f04f6 0x153440885970b4e 0xee41ef87110e1a) (w 0x120427584090d6e 0x9ee20287070e2a 0x291438b85e10ba1 0xf4438587070902))))) (q (q (q (q (w 0xebc202827b0842 0x1c22275c715079e 0x9ec46884eb1326 0xf4c20283af079e) (w 0x9ec249840684f7 0x1c0c0ca84e6879f 0x125c64b86d887a7 0x102c64a86b6880b)) (q (w 0xf7c273840515ee 0x1c2c13d83af0902 0x1a6c429427b879e 0x101659485d8879f) (w 0x2d2a275c49b0d5d 0xbe42e548d18216 0x29162a68ae89327 0x1c22594c65b11e5))) (q (q (w 0x2d2e19b869711ee 0x226c0f48b2d0d8d 0x7c136851f186a 0xc6c62483230072) (w 0x1abc17282e30b4e 0x282c1b88ae90b2e 0x2f1638882d30b86 0x23dc64680551859)) (q (w 0x14445a58bc50e12 0x2cac1ef88d50e2e 0x162c1cb84210e0e 0x1a5c5e24b4b8732) (w 0x10845a584570e12 0xe5c1cc83df0e0e 0x2d2e59585110b16 0x63c1918be10db1)))) (q (q (q (w 0x1b1c13d84e710c6 0x1c3427d83df07a6 0x106c56686b6978b 0xf7c5a58bc50e16) (w 0x15345664b4b9656 0xf7c20d870d0d6e 0xe4413c862e959b 0x240c52285970046)) (q (w 0x1534442888b11c6 0x1c44386862f89f6 0x2b34383846d07be 0x9e423b8a58978b) (w 0x29142cb8c1d0046 0x153427d88851116 0xf7c36381950e1a 0x108c05c842106c6))) (q (q (w 0x12342c58399072e 0x108e5a58bc50e16 0x2f84191890d0e19 0x108424686d90846) (w 0x9ec5a58bc50e16 0xe662c583970732 0x1aba211c5651535 0x275403c447796ea)) (q (w 0x1e61b58371003e 0x2582486cc150d5d 0x220447449618a6e 0x133e267892091d3) (w 0x275626584d115ed 0xeda522c0b315ed 0x14dc49d40a98152 0x2f7c2e6493b883a)))))) (q (q (q (q (q (w 0x101e20384ee9537 0xdac1b9803d0695 0x13be0cf8c3c8697 0xb142e18b271061) (w 0x20a2593c5b50ee2 0x9ec27948298112 0x296444e4b4b89ee 0x11525e2c073006e)) (q (w 0x24ca026c051009a 0xd6c22848a7914e 0x4ae09582b697bf 0x21dc06e847d0699) (w 0xcbc3788c7d18e6 0x1eb206ec4590866 0x11f6383812f08b2 0x113a3d6c0fb1071))) (q (q (w 0x1c0a41cc45b13aa 0x20e424f8be18d5e 0x3cc06e8839823e 0x1c1c23e808d0cf6) (w 0x114419b836e81bb 0x114260ec4330646 0x3cc33d8c3d8096 0x37441c87ad183a)) (q (w 0x37608f805b08b6 0x1e923d6c0f90f6d 0xb943d2c6d90f4e 0x47c38180dd0f6f) (w 0x3f45d040dd88b6 0x127c2f286d89073 0x1b1c4ea85e58902 0x1c2a5d0c4a101ba)))) (q (q (q (w 0x11ee23d8ba118f6 0x1c525d0c12f191d 0x5d437d83f30526 0xcdc02d807706d6) (w 0x1adc5d08451183a 0xccc1978707113a 0x10cc19183ad0766 0x275406e86c70e16)) (q (w 0x2f820bac47b0982 0x31bc27143b3833e 0x1c0c37d82c3032a 0x95c1488293044e) (w 0xbc1d98baf0196 0x227418f86b70052 0xc8c378871106c6 0x284438a82350aae))) (q (q (w 0x95e38685b51022 0x136406589310f09 0x95c38a8293091a 0x1adc1ef83f30df6) (w 0x1c1c44e836b0fa2 0x1c04014802f0662 0x113c19b81311742 0x1b1c38583230896)) (q (w 0x2c9a017c17501ba 0x138c4988257831a 0xabc14d8bce8587 0x12944ba88530556) (w 0xb0c25583b38586 0x8d42ab81310e02 0x113c3868a110202 0x1c2c01784330902))))) (q (q (q (q (w 0x5d406e86c70e22 0x11ee408870c805f 0x2f82498caab0b95 0x2f3e0178baf8936) (w 0xcc423f80db0735 0x246c35b439b869a 0xdbc1b5807307be 0x24cc19b839b0e0e)) (q (w 0x10cc2258323089e 0x1b1c378802f179e 0x2e82017c17501ba 0x5d422784330666) (w 0xecc640491b805e 0x179425582ed0767 0x126424f870b0db2 0x113c080891b0902))) (q (q (w 0x1c440ba802f073e 0xeca017c0dd0d8e 0x128422787110202 0x63417684e3112e) (w 0x127c38586d90b6a 0x37436384810932 0x259c1614175873e 0xb0e06e86c70e22)) (q (w 0x20e445382f90e05 0xb0c017848d0db2 0x138c0ca82568587 0x184c171830084af) (w 0x1734418824f15be 0xbb631c86550b6a 0x113c25082570906 0x1b1c1cf87110586)))) (q (q (q (w 0x20e2161c70b01ba 0x63438786d917be 0x16d4161889714aa 0x1c2c06e86c7005e) (w 0x4bc41c42c38f2e 0x1c542098a5a8767 0x1c340ba8711090e 0xbc16183b30db2)) (q (w 0x5d40c3813e82eb 0x40406f80dd0d8e 0x1b620bac02f0586 0x374363818d0766) (w 0x179624682568767 0x5d438583b3027d 0x37436382c30202 0x1f720bac02f01be))) (q (q (w 0xece57b82c3892e 0x2754097844d06b2 0x11360ba802f1072 0x4fc3cbc101089d) (w 0x37c36386d9031a 0x275406e802f089a 0x12f457b444d82ea 0x121c38a44bd896e)) (q (w 0x1b6449988388fbb 0x113438584bd1916 0x1c0a017c02f02ea 0x1b1c22a8101122a) (w 0xbc22b870b01ba 0x1b1c0c6898e82eb 0xbc22b870b01ba 0x12f60e88034889b))))))) (q (q (q (q (q (q (w 0x217405188390cf6 0x1bc42778131100a 0x246e24b8b54914f 0x2cc06183cd02e9) (w 0x67c02d891b15ee 0x116438380730d6e 0x1b6401780dd0d8e 0xd640ba43cd889a)) (q (w 0x2cc0bf81570cf6 0x1adc04f8ba1033e 0xbc22c870700e6 0xf341d980dd0d8e) (w 0x5fa1e6c44d0db2 0x4bc05783591906 0x67c1e6883902ea 0x116438380730d6e))) (q (q (w 0x1b6401780dd0d8e 0x235c0a04175889a 0x1b1c22c870702ea 0x30a0bac02f01ba) (w 0x2e840a0809f00b6 0x3022061c19f0202 0x19ec04f80250516 0x11540ab815906b2)) (q (w 0x1bc405980c302fe 0xecc0cf80dd0d8e 0x1adc1f9871507be 0x115c385817507ea) (w 0x30e01784590e0e 0x7d4299898516c9 0x2cc33d835f02af 0xc721d9c6f1015e)))) (q (q (q (w 0xb841688a9910de 0x31404d816709b2 0x1c0464887030766 0x17a436280cd01a6) (w 0xe402d806d0526 0x19b431c86fb0202 0x181c59d813f028a 0x1c4406186d9031a)) (q (w 0xfa41ef80dd0d8e 0x1adc1f9871507c2 0x115c385817507ea 0x26e01784590e0e) (w 0xbe44e9822b0639 0x64c49c40c3832a 0x1c04061870281a7 0x1c4408084471922))) (q (q (w 0x115c38580dd0d8e 0x2cc64140c3805e 0x1c0a0b3c1850302 0x28c0b74175832a) (w 0x1c0445384ef085a 0x1bc40b382f10e52 0x1b6402d87f50df6 0x305c0a18063000e)) (q (w 0x1c1c06986b702ea 0x1c2c06f80c308b2 0x374363802f08ae 0x1adc36c819f0136) (w 0x1c1c22b870b01a6 0x374363802f08b2 0xb46463888c8303 0x6040708bd10bd2))))) (q (q (q (q (w 0x5d460b814300c6 0x1c1c06e86c70e22 0x115c385809b08b2 0x57c3794181805e) (w 0x8242828a1082bf 0x57c33d81570df6 0x2134387835715ee 0xfcc26c8c6d0e2a)) (q (w 0x1c041b8836f1922 0x1b1401b8c550082 0x1c44463865b0bd2 0x33c06180df0de2) (w 0x60409b813914ce 0x1c2c04d80dd0d8e 0xbc22c870708ae 0x1b1c38885e482bf))) (q (q (w 0xbc22b870b01ba 0x1adc0208b6685c3 0xb84463815f0bd2 0x299c067871101ce) (w 0x1b1c0c081370272 0x115c385809b01ba 0x57e01784590e0e 0x22741b8804114b1)) (q (w 0x1b2c33643cd87ea 0x67c0b383e105e2 0x10407883710c0a 0x33c09c87110002) (w 0x22f41b741678db2 0x1adc0b3844d94b2 0x4dc533815f079a 0x26c06181810272)))) (q (q (q (w 0x116438380dd0d8e 0x26e01784570e16 0xbc22c844d0e0d 0x1b1c09b81390202) (w 0x8fc1db40c381ba 0x67c27783df0646 0x104380837106de 0x1bc409c80c3020e)) (q (w 0x116438380dd0d8e 0x29424f802f01be 0x50a061c09b0db2 0x1b1c031815f98d2) (w 0x37c22c870701ba 0x1b64052849f005e 0x57a0b3c0c30136 0x12f4113415f814a))) (q (q (w 0xeb405780b10cf6 0x5645af80cb0182 0x294378819f02d2 0x1c37d80cd0303) (w 0x57c02d801b00ee 0x1b6424f80c302ce 0x116438380dd0d8e 0x30e01780df0136)) (q (w 0xb6450881b30ef1 0xdbc26c832d0b6a 0x1b1402088c506e2 0x17a4031814305c2) (w 0x181c168865b0c76 0x30c0c680e101ce 0x37436384350e22 0x115c38584590e0e)))))) (q (q (q (q (q (w 0x30e04d839f005e 0x39e06e81450d8d 0x1b1c38888c71926 0x1c2c22c870701ba) (w 0x26c1cf802f08ae 0x57c649888c82bf 0x39c22c87070e22 0xbc22b870b031a)) (q (w 0x57e06180dd0d8e 0x1164383871105a1 0x1c2c0c6809b073e 0x374363802f08ae) (w 0x1c3c186870c82cf 0x55c3ee41b3866e 0x6cc1ad870d0cf6 0x40408187011922))) (q (q (w 0x3340b38633027e 0x1bec073806302be 0x1bc4388818d1676 0x116438380dd0d8e) (w 0x30c01784570e16 0x29424f87ee8187 0x1b641ad80e79072 0x313a0abc09b0186)) (q (w 0x105c0ac871516be 0x67c5db80c102fe 0x55c1af80510096 0x116438386f1088e) (w 0xe4c01784570e16 0x26c06186d9014a 0x115409780e682af 0x26c06186d902ae)))) (q (q (q (w 0x64c0398c5a8137 0x374363809b0d6e 0x115c38584590e0e 0x2bc063409b805e) (w 0xbec17188be8187 0x27541cf83e10ee2 0x26c25084590e0e 0x1c4401784570e16)) (q (w 0x115c38584830e06 0x1b1c3888257005e 0xbc22b870b01ba 0x1392073c09b0942) (w 0x26c25080e702ea 0x1b1c01784570e16 0xcbc1cd402f81ba 0x11f422588390866))) (q (q (w 0x1bc41b1845910ee 0x39e37a85d88137 0x55e0178c150e2d 0x116419788390865) (w 0x274a0afc70708fa 0x6543888a2d0456 0x184a0b3c0dd0d8e 0x5fe4458883046a)) (q (w 0x6ce01784d30e2d 0x1c5c22b85db080d 0x8fe0d98481005e 0x1f4406282930df5) (w 0x24dc19b804b00a2 0x374363889d0d6e 0x96429340518366 0x15742cd82cd044e))))) (q (q (q (q (w 0x1bea0b6c3b702da 0xed435b85a5125a 0xc74131816d014a 0x15ec49088a105e2) (w 0x113c22a842f06be 0x26c1c9802f0e2e 0x1bc424081b31072 0xe5c11f870b032a)) (q (w 0x5b638180dd0d8e 0x16c05282930fc1 0x1fd40a186b70df6 0x57c0b6810101a6) (w 0x8fc38581950902 0x1c0c06e86c7072e 0x105c4618c0e82db 0x1c2c0ca816d07be))) (q (q (w 0x1b1c0af8397047e 0x12040d9870301ba 0x163c2f0883282db 0x174212cc3df082a) (w 0x1c2c2f083f30dea 0x6b427842cd8e2a 0x1adc12c82cd08ae 0x5b438a854d0d2a)) (q (w 0x6cc017871702be 0x5b638687030902 0x96638a854d0599 0x1bec149804d0189) (w 0x14452c805b00ee 0x1adc0528259082e 0x115c3858195178a 0x57c0b680371266)))) (q (q (q (w 0x1c5c3868be102c2 0x12040d98703005e 0x2bda026c0dd0d8e 0xbc38b8359182a) (w 0x1460d98937009a 0x33433d809f0fdd 0x50c35b8063000e 0x40409f80d3182e)) (q (w 0x1c0c385819502c2 0x59a062c6c70e0e 0x1fdc17887010d8a 0xee41eb866d0bb2) (w 0xcdc2078c1515ee 0x1c4421880c508aa 0x1c0c026802f0e2e 0x374363809b0e0e))) (q (q (w 0x120c24484810366 0x20a2062c70b00a2 0x1bec1ef8293033e 0x1adc19b87d106d6) (w 0x112c191831f113a 0x14441c80c50866 0x26c383870b009a 0x12040d980dd0d8e)) (q (w 0x133c61540518e1a 0x115c11f85db1266 0x134017871700a2 0x14624081b30136) (w 0x1c32062c12f1281 0xbc38b805104b2 0x12040d9809b0e0e 0x20540808b3e80a3)))))))) (q (q (q (q (q (q (q (w 0x14422b884912b2 0xbc38b815715ee 0x1b1c04d8707009a 0x1abc24081b301ba) (w 0x324c336404d8e06 0x26e2498c7880a3 0x13ec4268aaf0a15 0x1bec299870d0e1e)) (q (w 0x1fd402d8369019b 0x1dc06640d38286 0x306a066c36f00b6 0x1c3c44988830bd2) (w 0x55e38885330e1a 0x404362878d0e01 0x29e41328bfe82bf 0x148c0af866d1836))) (q (q (w 0x1bec388870d0a76 0x514067802102ae 0xcdc06980cd06d2 0x138c27383e107d2) (w 0xc2438a81950b3a 0x1c1c06e86c7009a 0x34a066c02f0e2e 0x1154080814306ce)) (q (w 0x654273859d019a 0x1b1c02683090e2a 0x24b2066c70701ba 0x3ac62540d385f2) (w 0x57e1dd8bba82af 0x1e8a0b3c4a9133d 0x5b63fc80eb003a 0x28c203fc41100fd)))) (q (q (q (w 0x1a8c1388579037e 0x19419c8a9b0fa6 0x5f20d9c07706de 0x13e0ac82b9009e) (w 0x5f65088c4314e1 0x141460388e518d9 0x1d8a0dfc0230462 0x93c51a42318a22)) (q (w 0x271c3b88a9b15be 0xcaa11fc5b5095a 0x16b457f4259803e 0x233a166c445087e) (w 0xeda168c35d07aa 0x2b42050c3330142 0x109422142d986aa 0x196432f85e714fa))) (q (q (w 0x8c63683eb07c6 0x9fc3e88a31112a 0x56c25d89c885c3 0xcae53c8612861b) (w 0x1e92158c4670561 0x20c1acc2e505be 0x23433d435d88ce 0xb7c3578359100a)) (q (w 0x4741ae839388ce 0x170c162864886bb 0x270422082470b52 0x1fc21cbc10b12fe) (w 0x2b8a1cdc03d0076 0x4f432883030596 0x2c642738633032a 0x1c6c12389ad06ce))))) (q (q (q (q (w 0xb2e50e84a90a9e 0xed638688630e29 0x2a421ddcb7b0bd1 0xf415782ab040a) (w 0xe9c1b98b23087a 0x2fbc1b942058746 0x16c458143a38652 0xcdc1b28c2e879b)) (q (w 0x143c28485ad0886 0x101e2d68a2287ab 0x1046426895f0f0d 0xabc60b80431899) (w 0x10be0858737165a 0x138c2728483130d 0x2c641564431939e 0x24bc2ec44478556))) (q (q (w 0x8142cb444d8b4e 0x306450283eb1422 0xbe42b682e305a6 0x16d43ce83c7095a) (w 0x13c402d84ec840b 0x11943d680f91696 0xabc080810b0d8e 0x126c0d088b30496)) (q (w 0x81416982e30d5e 0xf1c25082f90e22 0x24f438585b50f3a 0x2cba102c7090e02) (w 0x2c8c2bb8a11064e 0x11f62b885750c82 0xa6c4f685150551 0x1e2c256847d0872)))) (q (q (q (w 0xcf42a087710e36 0x109423e44bd907e 0xbf42e38a1d0eda 0x150419e883f097a) (w 0x133e194836a897b 0x18e447783bf04aa 0xe1c50944ed8a82 0x190c350864109da)) (q (w 0xe8c47943878a82 0x28445918639077e 0x190432e8577070e 0x10e423e877105fe) (w 0xe1e2138541021e 0x2c8c50883a51315 0x1dc412788308747 0x5660ac81828873))) (q (q (w 0xf6a0c1c4991795 0x103431f43db89aa 0x13b62a088b288fb 0xd82282c22d122d) (w 0xce46294361833e 0x143e0718b888a17 0x9aa28ac2f7183d 0x24ac47d426b843e)) (q (w 0x14ee230899a8a47 0x9da2cec077147d 0x21ac60d426b84d6 0xbb644782ec84ef) (w 0xc6a245c18f0915 0x15240b7431b90be 0x16961498b5c8a93 0x29f45678ad30721)))))) (q (q (q (q (q (w 0x171e08481050216 0x30ea2f2c1910639 0x54c5cb463f801a 0x2b4c33485b28c93) (w 0xe442568a9a8cd3 0x195a379cadb0d56 0xeda190c32111fe 0x2042055c0ab0aba)) (q (w 0x21f410346578b6a 0xb1c16282aa840f 0x1fe052807e858f 0x29ac24e841b0cf9) (w 0x118c4a38c15098e 0x12fc499449d8936 0xa6c1718a748cfb 0xf04560429b853a))) (q (q (w 0x109419386388783 0x2a6c22083c30d52 0xefc1de8830864f 0x8d42a988648deb) (w 0x2c3a11ac5c3058e 0x31c14582910616 0x91c1278520818f 0xdc4636836e8517)) (q (w 0x13340ce8b80858f 0x1de625d8c368ec7 0x246207bc08d01ed 0x125423f47ad8936) (w 0x14643cc449582b6 0x56e0ad84048fbb 0x752202c4cd0ba9 0xe41cd41d58a62)))) (q (q (q (w 0x17cc4f584848737 0x2942242c0070bd2 0x1b7c5ea85770f76 0x29d440c45318316) (w 0xb4c19545d5916e 0x8241388265037e 0x1f4403b881914ce 0x21dc19b87070fae)) (q (w 0x138c25083bd08aa 0x1c440ec804d07a6 0x4d4160878d032a 0xbc38b810103fe) (w 0x41c2bb85d484e3 0x8406782710e02 0xcdc38387d11676 0x138c250845510ee))) (q (q (w 0x65438882e305a6 0x512067c04d0202 0x2d5a138c13f17b2 0x129c25183910dae) (w 0x220c51a432b94f6 0x1c3c19b870d0822 0x12841de88750896 0xf4c17182d309c6)) (q (w 0x1c44026802f08b2 0x5fa2eac707032a 0xdfc1f8870d0646 0x3c400289ab00f6) (w 0x1c4409f8143182e 0xb4c38386fb0a6e 0xef425182e507be 0x17f40ca84e709c6))))) (q (q (q (q (w 0x7cc4ae417f8c16 0x64438837f8cf6 0x4040858a7d0e02 0x5fe35786fb02fe) (w 0x2bdc35b819f0b49 0x22822d2c39f07e2 0x28b438786df85e2 0x16941c8826b02fe)) (q (w 0x128c1ef86af182a 0x138c27384a1077a 0x65426b871105a6 0x1c2438387150df6) (w 0x1f9c296417f8baa 0x209c38645a583ea 0x1c042d2870f0f77 0xbc4123824f05ee))) (q (q (w 0x1c441358613145a 0xb8c16987070e2a 0x122424186fb09b2 0x29f400c837e84d7) (w 0xac4598437f8202 0xaec3f3c789012e 0xe44080837f0d8e 0x12243888483094e)) (q (w 0x123436c870110e2 0xdfe02687090e0e 0x1c1c15d811d0fcd 0xc5405d47e78e02) (w 0x2b403d82e3013a 0x4fc60b80f1000a 0x17ec26d837f0286 0x17fc30089eb0c0a)))) (q (q (q (w 0x122424184a70722 0x1c0c3f386c70e22 0x1c2424686d90df6 0x9043dd4005809a) (w 0xb8c1698613048a 0x120c3888005063a 0x1c0c25384db0912 0xd62002c04d0e12)) (q (w 0x1e2404b89ef15ce 0x276383842f0d8e 0x274056c2e315d5 0x864387409d8e22) (w 0x1c0c04e8701000a 0x1c4426d84a70c72 0x122424184810df6 0x1c540268709091a))) (q (q (w 0x1341358708800b 0x1694272870f02be 0x1bec3f383110d8e 0x123436c858b0e02) (w 0x27602687090e0e 0x27bc05dcae70f49 0x1bec04b8481091a 0xcc4201896084d7)) (q (w 0x1b643d28c1515ce 0x1bec1728315812e 0x1c0408e835886ff 0x169404183928b4b) (w 0x1c1c380811d0f12 0x203435743938e06 0xac4041867b01e6 0x16963c487b70e0e))))))) (q (q (q (q (q (q (w 0x2340a8819d0d5d 0xaf42d28ae701f6 0x1c1c3c4837f03fe 0xdf21bfc393054a) (w 0x27bc13d838503aa 0x46c5738331011a 0xdfc38141d581ba 0x138c0b18b268727)) (q (w 0x58e2548483172e 0x1c222d2c4a90871 0x16b45f645fb81ba 0x158c4d8870c8bff) (w 0xcf448987010fee 0x12a438b84a10d8e 0x324c1f483708c03 0x17fc35186a50bda))) (q (q (w 0x12a425384a30c02 0x1b1c4d6833d0e22 0x2cec26f82568bff 0x1aa401082cd03d6) (w 0x18e4484836f0c66 0xfa42ce824b0cda 0x25ec085851b02be 0x111441585ad084a)) (q (w 0x1b1c38885ff0eda 0x15bc1764257867a 0x146c21283a317fa 0xdc22ffc5ad067a) (w 0x1a942f68c931752 0x26da2f6c1eb0d46 0x18c2bc8631178e 0x30941b88895003e)))) (q (q (q (w 0x1c5c2ed85ed077e 0x1c2c38a87110bfe 0x146c1258427084a 0x15e62d6833d0a3e) (w 0x15bc3ce85ef0221 0x10942d4833d0746 0x1a445a54111884e 0x1c2a2ffc5db16a6)) (q (w 0xd7c4124601834a 0x176c4da469195ee 0x1ede06e86c68f3b 0xcdc21983230fa1) (w 0x21d44ac88390e0e 0x115c25f849b0cfa 0x22c23ddc0dd0d8e 0x1eec385830909a6))) (q (q (w 0x13436382e50db2 0x137c40847bb81ba 0x93c12c831d126a 0x19644df829f0416) (w 0xfcc31c85e70d52 0x9fc2a6871111b2 0x24d212cc7db077e 0x20440e385b7134a)) (q (w 0x199a14fc54d0d62 0xd2422088a314fa 0x310c53c86c7006e 0x27943d3883908e2) (w 0x153438882e50d5e 0x61c353466784fe 0x19e4535824f07f6 0x198433184c30b12))))) (q (q (q (q (w 0x310c3de8ab715ee 0xb4c35783df0cce 0x1c2c383846305c6 0xa7c17289e508da) (w 0x28541df85c504b2 0x1c2457487db04fe 0x1c442a6870f0f76 0xd9c4ab8528853f)) (q (w 0xda410543fb866e 0x184c408824b126a 0x14f41fd8c4313ca 0xb4c171829f06c6) (w 0xefc3ed825905ca 0x1c2450a8ae90ac6 0x162c0ff87110f76 0x171413f870f0a9a))) (q (q (w 0x1c1c29e83fa84b3 0x68427c84631886 0x120c385802f0e12 0x158c1ef87db0c26) (w 0x28545748b210902 0x121c4f386d90cae 0x17742da82e305a6 0x7fc38882590e2e)) (q (w 0x9fc387854d0b16 0xa7e56b843e84b3 0x16dc2dc85c70881 0x96438143698b52) (w 0x15341008a1484b3 0x236461a870a8403 0x2ba410087db1472 0xc8c35782d305c6)))) (q (q (q (w 0x1c0c12c854d1116 0x190432e88888403 0x153446c86d687f7 0xb8c1fd8ae889f3) (w 0x15a42a6888b05a6 0x1b1c13f88a30e22 0x285438182590402 0x1dda1fdc70304fe)) (q (w 0x20440268709020a 0x1c4440c86bb14f2 0xfec4718a390b6e 0x1c0c13f84fb1146) (w 0x153412c82010d8e 0x1dc53182d3142a 0x1b1c381827f07f6 0xbc38442018402))) (q (q (w 0x17fc08088a887f7 0xbc22b87171092 0x15ec4d8870e8a7b 0x131c2e845c78ac6) (w 0x14f438485c70bb6 0x1c5c100871500ee 0x103c51186ba8ba3 0x1a5c27d89ad109e)) (q (w 0x19861b187110e1e 0x5040a1816501e1 0x26ac379860b14fa 0x204a0b2c7110746) (w 0x17cc37983890fb6 0xc943ed83728ccf 0x16cc27f8a108cf3 0x12b407080d113ca)))))) (q (q (q (q (q (w 0x29f44dc84270282 0x29bc19f83290cce 0x19e437985b5112a 0xca40b240d180ee) (w 0x1564177416586ca 0x27941ff8a110322 0x50c1e180e1095a 0x192c53e86670282)) (q (w 0x38638886790de6 0x228c436822b0c85 0x3440b2806501c2 0x16d433085110de6) (w 0x19e426b87110ba2 0x80438a853d0e12 0x247438b406580ee 0xdc41f286f50d6e))) (q (q (w 0x1941dc83390136 0x80438a853d0e12 0xce444c406580ee 0x5960ba87f481c3) (w 0x16cc46c85011589 0x2b3c48483690c6a 0x4d412b87110aee 0x1c2c07086790402)) (q (w 0x822177c07700ca 0xbba1b2c1c713ea 0x414085843d0876 0xcdc19f836502ca) (w 0x1c3c38a857b00ee 0x194385813504ae 0x26c48e40658402 0x1bd438586b70e2e)))) (q (q (q (w 0x19b41dc83e107ca 0x596388843f084a 0x19b438584ad0ba1 0x1c440b283bd13d6) (w 0x1dc1b882010e2a 0xffa0b2c7d1064a 0x6340c483bd084a 0x42407884450886)) (q (w 0x18142f48ab516f6 0x103c1b8832502ca 0x80438889ab0fa2 0x1fcc155416580ee) (w 0xbbe19984328313 0xae402781f9044d 0x1a42027c12d060e 0x31dc20a8409188a))) (q (q (w 0xcce24f86ae83f3 0x25b21b4c8e10be5 0x120c17643e583a2 0x65444b84e3139e) (w 0x1c0c280c4a90b6a 0xad22e8c717054a 0xad617881350582 0x40415a81f50571)) (q (w 0x1dc41e082f1088a 0xe9c28642b5895e 0x155c00c85c3039a 0x2734093867b0c56) (w 0xbec15c868b0c7a 0xb8c38882f105ea 0x16b412d41cd8b6a 0x172c17881cd0572))))) (q (q (q (q (w 0x1a3c29383370ac6 0x144438682e30fa6 0x14cc0ff82b50b6a 0x736381871503ea) (w 0x1c441ef80d10e19 0x6e2068c6fb0a22 0x6cc11483270202 0x6ce28889b90fa6)) (q (w 0x1f4212dc1a10d5d 0x50c21e889b0042 0xbd603b8b3b16f6 0x6e4193c0a30ffd) (w 0x19ea0dcc12d015e 0x64435b81b908ee 0x1abc0b0887105ea 0x1c4406881b304b6))) (q (q (w 0x4d416086fb0b6a 0x1c5415a81cd0e06 0xb8c3e940d18e16 0x16d40d084f10942) (w 0x1abc38a841908c6 0x144438180d10e0e 0x1c2c5d7870b056a 0xcdc1d1817c81a3)) (q (w 0x2dd433d812d173a 0x2d0435b81a110e2 0x153434a84810d5e 0x23bc38587110cae) (w 0x7d4381870d05c6 0x58638b85d101a2 0x5f637d82590e19 0x1744068851102c2)))) (q (q (q (w 0x14440be41618e2e 0x5f4231805882fb 0x162c38581610e0e 0x16638b85d101a2) (w 0x246402c88710cf5 0x1c3424386d90936 0x3440b0870708c6 0x1c5c38885d10e16)) (q (w 0x1aba02cc71707f6 0x52401480d1986a 0x12843e9416181f6 0x1264209833909e2) (w 0x344191831f06de 0x5f62da814900b6 0x5840be82e50f4d 0x1c0c171835d0e0e))) (q (q (w 0x374384811d034a 0x16436384650a22 0x1c2c38682010e2a 0xc5c21841618e2e) (w 0x1dc42d2871105c6 0xd7438384a91122 0x58406e87090e06 0x58602c86c70e2e)) (q (w 0x1b1c15287a912c5 0x4740b086fb00b2 0x1e3402cc0590d8e 0x2e8c381416183ea) (w 0x22c04486c70d6e 0x5f638381610202 0x98c146855f0d6d 0x7d40db82130e2a)))))))))) (q (q (q (q (w 0x2e320d9c0590e1a 0x1c1c0d9804702fa 0x11c5c6417d82c2 0x1c242a683d48367) (w 0x4ac0998c328373 0x1c5438181010372 0x6ec0e881b3036e 0x1c1c38681f502fa)) (q (w 0x1bc4159805902c2 0xf945c6412b80b2 0x58409580090566 0x260fa80590de2) (w 0x7d402c812712b9 0x4ce29a82d88257 0x4fc06f83310069 0x40451441618322))) (q (q (w 0x98c11c819102c2 0x23c4c282150d6e 0x4ac099867b03a2 0x1b1c381853503ea) (w 0x7fc15280090f52 0xcdc22287088257 0x1c4c3d884a10892 0x7d429a82b90202)) (q (w 0x164378812b061e 0x1adc01681728267 0x98c14083df042a 0x1c342a685910b1e) (w 0x4cc2b1857b0e2a 0x7d429a82b90e06 0x164378812b061e 0x15ec099402d811e)))) (q (q (q (w 0x25410a416180b2 0x16440eb82630502 0x158c386854d005a 0x1c0c29a81f50266) (w 0xb60b087150256 0xc1204ac3090e15 0xc7412782c50466 0xa040c8894d017a)) (q (w 0x25205ec3f700e6 0xb4383804d1322 0x7fc3d486c70e06 0x2438a82a500b2) (w 0x165c1178834812b 0x252095c2790aa2 0x25602c82190262 0x85446881bb0371))) (q (w 0x1a3c02a80490572 0x1adc1468709132e 0x1c3438885c5017a 0xa943d486c70e0e) (w 0x254004870303fe 0x126016805903ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,5172291776819932309195639426023464),(3,1918587496001439842308),(4,1040432681274646580),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294197),(18,7674638256168252850309),(22,1040442027123482676),(23,14429446196),(24,120960775921797),(25,7637744768020833730696),(36,70126220757664396852731956),(38,14429167668),(39,510086610888233675010369257607),(40,262470492037476336639267717129),(43,569514685130579030131716055190),(44,139653480374324),(46,144128933447737351),(47,508946894765039623),(50,5172264539115941725962487715930137),(60,198092471764593138466077933574),(63,7564070381717485133959),(74,1040449723704877108),(77,123709890871348),(78,347128059220356745715092939333067501535264),(80,8707854109071897665669),(84,71334740861516989099909253),(85,72845898136035275568423069),(86,1819512527936544823),(90,62129789337645),(91,8117324087890048950420),(93,7969682565361163468828),(94,311995045965358484685739728913),(97,7674638256168252833927),(98,122060220784775),(99,42374030976066921064175566249960521868),(102,5213156215300102275547247929729076),(103,64983341765399183626543127),(104,123708212715585),(105,4685909879623900274705),(110,14429659188),(112,436896997912944648),(114,3910948459697389346822),(115,9408839381170336399440),(118,1148519072331514009),(119,1033125766064871882756),(123,65289410570969868984828037),(136,1416248423091967731263631871384405386220199942),(144,824242854582845504),(149,4169419064357259943945),(171,1769943792292634630),(172,8191210155471317213326),(173,631421964071223011381980954781),(174,999920078253432979),(175,56630687965263),(177,38387305919407300194861108),(178,30528587007539471318327321),(179,572010484829118496),(181,120957017759891),(182,247727118711201797),(186,53329803878425),(191,5172291776819821534147357314449433),(192,4462637719302383322151350285959220),(193,1153045214564819145),(196,391851654649405462),(213,1013398437112578076),(215,2576128480483544409433133333757958),(216,10847144907794660253702),(218,218259904036963),(220,4685766506954940943760939009998870),(223,504463087085592613),(224,463926289976598566),(231,10773348923201055662084),(233,11544101029),(234,72845750553073284728152116),(244,262460819745340580137078677510),(245,13503584177088541343790),(246,2150158273491089243907087965470759),(247,707150362641989684),(252,569520428118590078019473383476),(254,1035927981732978822),(256,62129185390633),(258,529893347624908173645131030580),(259,2029367053930694230052),(268,1148550411634270377),(273,1806001728584532012),(275,102266259734690),(278,163),(280,2555860939762476901350322098241609),(282,166076572553021658264846071275690754539542),(283,62870636581020078424784960),(286,131957436235919),(287,314470623812604960263304233004),(292,30239925592079),(297,574473698252265855907775185030),(298,13429734148748914294828),(299,45943313679952513350574132),(302,9445881515601102094542),(303,508963389520125993),(309,65289410539411682217066536),(312,15089828488004130512916),(313,14610298719827592028177),(315,217709476847662),(317,14832771124),(322,277330607695589446404865884176),(325,56629546967087),(331,262474420123940274566078980100),(333,32038932544243275175092228),(335,4169450601101000327247),(344,905324690440110213),(353,14899962013),(355,11953940559863398596612),(356,17115859204334154003858513770737483795),(357,132044846252026046580221354033771591049222),(358,88859848194340626935234600),(360,9408803357876647608454),(364,1044962120633344135),(368,2292174758727322811160132906721305),(374,4685896382570457301046),(375,990910679035838597),(386,38085074311363111413989420),(387,105015642783906),(388,4169401060404647960601),(389,140200551743650),(390,8302021207809422663822),(391,1148522920622260386),(394,631422265786074477892957798428),(397,37178638331685655154008092),(400,534855082711522775972787028022),(403,72845455256526777952116878),(405,15053052129185513529376),(409,14832738369),(410,1013428127551529110),(421,98531217821736868141146180),(422,8043748802220925706402),(428,972861642218995777),(430,110513200767041),(431,1035941177416278150),(432,67102135271651103778979985),(434,71939609554600744015953925),(436,123615875117845025237647364),(444,8117540284860613075076),(447,9408924929219539509300),(451,172881887259910546130521132143565118734359),(456,1837526928123871308),(457,1148550406398869556),(458,923326993851793540),(459,2150168178522966589296002363260953),(460,8080615218736223756340),(461,47832446869511),(462,224307217989731),(465,69824156344390),(469,55531578957860),(473,40047050347696771232815812967811637300),(474,131947972558900),(477,119989097514885949637672964),(480,8523472967),(481,314470623664994976676645617668),(482,38387453479846891496267846),(484,7933005284632488460420),(486,391853303447052295),(487,1080990362929446964),(489,436899746758950937),(493,1148531717184946326),(504,53331481591825),(509,8523530292),(511,277330608876325199904686833680),(513,1085487370991116421),(514,140754602909886),(515,6778675245),(519,454903699236659205),(520,110621361578704934185582662),(529,572019281995808830),(533,1837518131762454546),(535,3210012722241076428825),(536,262472608247942953555219284000),(540,8523595823),(547,88859811125191751070040070),(550,9408839381171007447110),(553,999917878962102407),(559,15101255833),(564,8892371098750474723463),(569,441403896880578610),(570,1801492083522560018),(571,990879888683606081),(573,67077793349684),(574,8523409190181498593332),(578,153825244086817491713318163481778037243908),(581,279806488991789446951764156445),(583,8855509139098915356855),(586,123709958086813),(590,9408852898019686981648),(601,38084963779533401053650969),(602,38085074455495893823635532),(604,9408852910117402279988),(606,38387490413867435091746860),(615,454907547729051653),(629,15101304897),(630,33854018585804027250196524),(631,67103315912816914985099409),(636,15053052129185782046801),(638,213861857525859),(640,4685909891719199375385),(642,9445881505701604622486),(643,279806489139381418888288976900),(645,436896997912944662),(647,29139474259987),(650,292764215503224854),(657,569517707998534876020811677844),(662,9408924972109151125670),(664,32038932544237776811532294),(669,64987179215147052760744084),(670,8892344071645152092168),(675,16108069036),(676,8855504629449289343124),(679,47832447107091),(685,13503521126143398363182),(688,534852666298923245296348700805),(698,38387490413869084560539692),(699,222652312633348),(700,2271884920274767926314481165434905),(703,1085495069048692902),(707,1751958533056086060),(708,1769972931565568044),(710,97927160843879767234625585),(713,4169450593401734242312),(718,31133455808768451700531209),(721,77380144857960215047700649),(722,69825498636335),(725,7248511027),(734,69825297080375),(739,77077913407491980009218100),(746,64983895311847579716059161),(751,1013428677844263047),(753,213856219611140),(754,292768063860973585),(755,1751958535203831884),(756,218254266122244),(757,32038932503698782826971142),(758,171520924371703910905134335326792523653138),(759,1806001730732277836),(760,3318039),(761,224851335888900),(762,454892702644117542),(765,10268360756),(766,3350793),(767,9408924968811622563892),(768,88520954478644),(771,572010485097168925),(772,17614339965350921695959654504300085273),(773,3350805),(774,3186967),(775,26297198979341995896520708),(776,436900845800595473),(777,32039854985043497118449708),(778,3219739),(780,3318043),(785,3318049),(786,3350817),(788,3219749),(789,3252517),(791,2292174759634533761271860415701044),(793,3252519),(795,3350823),(796,1824016129241759820),(797,1787978535861379090),(798,1783483730447679532),(799,981897982155833478),(800,1819512527466643500),(801,1842030525603495980),(803,80273342496832),(804,698236568946338024480699547666),(806,3187007),(809,1148550411634532553),(811,69826572492892),(813,3252549),(814,3318085),(817,3252551),(818,3318087),(820,302088200883787143912926838834),(821,684627416702812184),(822,1783483732595425356),(823,2990417),(824,8214690355266556165292223898001429),(825,3318111),(828,55530505183240),(829,80273342496820),(830,1148541614534877319),(831,486444288650321940),(832,887268506998317097),(835,8301958157414907936913),(837,127006345191559),(838,20937491106743614927074009608593268780),(843,1035937871297044532),(844,252556090025577527100190015492),(845,1080990362929848372),(846,277331515939669825596911108140),(847,114903864623112),(854,10469515316),(855,1278017),(856,59380406648868),(857,88520953921552),(858,508960089106317320),(861,262474420308376188456381071364),(864,1148541614467629206),(866,1787959290313760772),(869,69825498669118),(875,15053052129185513554001),(879,1148544913606688831),(887,17614035657403322253988199937570127876),(890,8523489359),(898,3173083187703512612868),(909,47832917008403),(916,34088551653395),(923,391851654649405465),(945,9408825870374407446678),(947,131948576776265),(950,463922444504809545),(951,463924093772251215),(952,8523595838),(953,110621398472192531379150926),(954,1148536666665377993),(955,463922444504735766),(956,1153045214363582624),(957,572024230469492798),(958,123710025072692),(959,51682885394454),(960,34088551882774),(961,17114521753),(962,88514981232656),(963,60480052568134),(964,119307279859764),(965,3800421132488084480022),(967,828762946817474612),(968,119307279859776),(969,833201119059836952),(970,1040449724912705683),(971,122060287959063),(972,572017632124526614),(973,454903698095767557),(974,9408924968812025708745),(975,88520954216476),(976,990910679036272788),(977,30240126828564),(978,7969682573058013298716),(979,84122639171612),(980,833250047327371304),(981,122060220588185),(982,1013428676904329349),(983,972890232944042131),(985,4685981958109867286545),(986,725165861937872960),(987,14428831768),(988,463924642386993193),(990,972890232944042132),(991,65289410679057909577621637),(992,277332120402588647808677019694),(993,4685981958111746515017),(994,572010484829143110),(995,34088551882790),(996,463926291520200745),(997,508960090381426720),(998,4685909891719534927897),(999,508960090515251217),(1002,67076383940677),(1003,4169401049959085973529),(1004,56628540219439),(1005,6778658893),(1006,38387195225429858958237718),(1007,140202498285725),(1008,7674638254518985392264),(1009,85768416796697),(1010,69825297104947),(1012,140203706245310),(1013,328793011515498503),(1014,30240126844950),(1018,328785314934104086),(1020,238708374114467845),(1021,454892702174330888),(1022,62870636653085369849487502),(1024,3726571094801937383449),(1025,86321730322579),(1027,140203706269883),(1028,1040423327438913576),(1029,10469507125),(1031,109410601533513),(1032,67077793423452),(1035,119860593524800),(1036,328789163828887577),(1037,60480052420678),(1038,495452589698629654),(1039,508946894765105169),(1040,572024230469492830),(1041,1013428677844263110),(1042,1013430327178879174),(1043,60480052568102),(1045,463922444504735782),(1046,67627347927110),(1047,9445746394416463552672),(1048,8523726942),(1051,118760409899029),(1052,86321663098932),(1053,70126220757660545743331415),(1054,8560329633398039961625),(1055,56630687752199),(1056,123709958054038),(1057,508946894630821896),(1058,436889300593090577),(1059,311994441502579288907440308268),(1061,508966136420106257),(1062,56631627399206),(1064,72846304040972138493051015),(1065,8523726910),(1066,9445881505698315427862),(1067,1153061707238965410),(1068,69822679752751),(1069,391843407506776071),(1070,779215654804922503),(1071,7584178256),(1072,7932996253789706584092),(1073,62129185767492),(1075,4649056923323908603948),(1076,13423386765),(1077,876636),(1078,69827176046639),(1080,12282208403),(1081,277330608654923736974124187664),(1082,127008492937417),(1083,122060220735638),(1084,140202162593975),(1085,30239858483222),(1087,122609975935040),(1088,56631425687559),(1089,463926291318824992),(1090,59380540940324),(1091,463924644064911433),(1093,59380540940356),(1095,8523702366),(1097,56631627014151),(1098,360328107062009881),(1099,572024229395554336),(1103,247720521641435143),(1104,1148544913606688958),(1106,127008023060630),(1109,572024229395554366),(1110,69826370846779),(1111,104465886789671),(1114,1148550411634417830),(1115,14905446628855839596585),(1116,1040450275608289415),(1117,972895730502393991),(1120,454903699236519941),(1122,14942434715138039472204),(1123,14610393321811267543116),(1124,122609976574016),(1125,140202162454711),(1126,62129185620016),(1129,53332622442525),(1130,572019282331623504),(1133,118761685901513),(1134,65289669010057028514799751),(1135,8117490718327281189009),(1137,55531914502217),(1139,463906499438460975),(1140,463924641380319239),(1141,17614360175956980570034520299795529732),(1142,56631426162767),(1143,572019280922140745),(1144,262474119515960996574936760339),(1145,11953940563712092479558),(1146,554004883889045550),(1147,1148538315999994054),(1148,1148550411634417862),(1150,508960090515644448),(1152,8486475169636828758150),(1153,508963389319012425),(1154,55617339782617703767531593),(1155,752157769398411337),(1156,2150168177918503742550628840448004),(1157,454893802491289620),(1158,17114554433),(1159,508946894630887441),(1160,53332421566496),(1161,391858252256043033),(1162,436884899660742676),(1164,990910678767476869),(1166,1148550411231920273),(1167,1148545463832142025),(1168,1153061708514517214),(1169,534838459649448171791398256708),(1170,9445881516150522241214),(1171,68010194893606654997430422),(1172,1153061708313141311),(1173,118761685901462),(1176,4686022494356817854511),(1177,122060287959175),(1181,9445818464104860688529),(1182,572010484829003831),(1183,67624126308374),(1185,123709488177287),(1186,262472003637472711597468532780),(1187,8302025743848468717728),(1188,8302034753247350751389),(1189,571992890495377430),(1191,62871706577752443885592712),(1192,72845344589573134576918664),(1193,69521425955105635424600198),(1194,100616455241791),(1196,123709958054086),(1197,72846340934460285912645768),(1198,140200014823574),(1202,8302007711856162185364),(1204,1153061708313141463),(1205,9408663718793965224006),(1207,423386197419933718),(1208,118207633948726),(1209,591805464962424588981524570308),(1210,314468809833471633321831620652),(1211,88859848212345678522023942),(1212,549501282114150470),(1214,423386197889835030),(1215,423386197889835033),(1216,4665409825786960047547857780129925),(1217,7969700589106596216967),(1220,292756517445337105),(1222,69826371133527),(1224,140202833797270),(1225,572024230267854903),(1226,436899746289295377),(1228,3468379737510098706453),(1230,8191210153272293859463),(1232,8117540279913616220308),(1233,1787970838340345860),(1235,454892702778163205),(1236,463893304023654407),(1237,47833453633555),(1238,463918595274121235),(1239,495452590436966473),(1241,391843405828882440),(1242,9445818456959444811977),(1244,51682885181459),(1245,38085074460002242498510924),(1246,463918595878494230),(1248,423386197419933721),(1249,77380144799411770892746909),(1250,62127776063527),(1253,70126220505415531538866201),(1254,314468810017979606455237853228),(1255,53332622811168),(1256,30829305680793252013326340),(1259,21762140573662811898560516),(1260,508967237542551600),(1261,262474421489161483201370275844),(1262,53332622712861),(1263,495452587550883862),(1264,572013781216305199),(1265,454892702778335252),(1266,32040076413534073967443996),(1267,572024230469533775),(1268,572004986935435337),(1269,14610298741271156154444),(1271,120959769190533),(1272,8117540284314414530693),(1273,391847256133115929),(1275,32039854985043496782905388),(1276,69825498636350),(1277,454892702644117512),(1278,968375087236694169),(1279,463904850171043881),(1280,69826572509246),(1281,262472305868950137102397931536),(1282,4169455102501000265774),(1283,3800452665381587591193),(1284,463901001410486280),(1285,463918595744276548),(1286,104465954168871),(1287,314467601055266492132563820548),(1288,8523710556),(1290,62129789771824),(1291,3210048751038498021398),(1292,3800421132487614603289),(1293,549493036447842323),(1294,51682885427219),(1295,328789163828887569),(1296,968375085223272584),(1297,6778798125),(1298,8486502191785355886792),(1299,3911115110478942576686),(1301,100616454529047),(1303,262473513614020486333089488900),(1304,328789163828871193),(1305,62870046285209169761992837),(1307,2555860940669245102572236379209772),(1308,34156250045217882449068076),(1309,34155954870293305093595161),(1310,572019281995767863),(1312,314470321470447075264389660716),(1313,572010485164728400),(1314,981896878684758068),(1315,118757188673605),(1316,1035941177416278159),(1317,17614360175956980680733000241349074965),(1318,262460819782234068283491016708),(1319,53332622925904),(1321,2150158270771006059676888792612868),(1322,572024229798355023),(1323,140203706269759),(1326,32038674262801895154302980),(1327,123709488234653),(1328,572013783632502857),(1329,454899299512557576),(1330,463926292795170823),(1331,436891499951816712),(1332,69826370871355),(1333,8302034746649273958557),(1334,14942295080455551287312),(1335,360328106927792153),(1337,283753167957860360),(1338,262460819782225059435908317188),(1339,4169324482717100138518),(1340,7248535643),(1342,1842020078028251140),(1343,15101255830),(1344,15101255863),(1345,32039854985043497118474286),(1346,69826572509278),(1347,62129789599789),(1348,14647106647829904506884),(1349,454916893846347846),(1350,391843405828792327),(1351,262474118076930293647676858374),(1353,67077793497165),(1354,52232104517700),(1355,123314603060307073816019021),(1357,110621398517234025747955790),(1358,508946893221715985),(1359,30830818381368988665061396),(1360,67627347927078),(1361,3800452665382795665449),(1362,508950742586228783),(1363,1010191112170172821290177101856),(1364,1787976884513071108),(1365,56631426015279),(1366,7932928701997742473364),(1368,62127776071725),(1369,122060220342422),(1370,391835709247488007),(1372,311995045965462083972260003888),(1373,508942496181723153),(1374,15089860038491833032708),(1375,123616465476733266517180420),(1377,1148550411634614455),(1379,14462814842529937571886),(1380,7181492262),(1381,4095641094161963606038),(1382,8301976195999921086516),(1386,2951807851951936446485),(1387,62129655373895),(1388,140754602934455),(1390,7305658333200229924999),(1392,14610330271413866733609),(1394,28412966620526596182818820),(1397,14905446628856175190060),(1398,8523210791),(1399,2150173131189928839054456491794476),(1400,70126220757662192326295574),(1401,279807093676060184251115978796),(1402,122105677222651654631161873),(1403,119860593524788),(1404,65799077966101181629153820992201785368),(1405,1576329145255452749),(1406,67102135271651103980306574),(1408,1819512527936462894),(1410,56631627382820),(1411,72544367756494956485935254),(1412,633902377325933420680353144854),(1413,62129789706288),(1414,62129185521700),(1416,648571676950536217),(1417,118478530806414892184436742),(1418,1153061707239252167),(1419,508942495712141344),(1420,10847144917140509089798),(1421,10847144930335655264275),(1422,572024230469156911),(1423,77380144799411771899764896),(1425,51132458672198),(1426,58829375463477),(1428,14647165198473687015494),(1429,7584194612),(1430,391843406298685460),(1433,262472608284899501991146864644),(1434,572024230469533743),(1435,463924093772226582),(1436,495452590436704303),(1437,328785314934104084),(1438,279805279438555332391464910852),(1441,328776518169952263),(1442,574473998380395573308752715798),(1443,1747451636101980164),(1444,463924642386616327),(1445,9445746397715736297524),(1446,311992928795602615398981533718),(1447,20937491084451323753450467886339661846),(1448,508960090381033489),(1452,4649056923323908661294),(1453,2150190451166623586725043672072196),(1456,53331481927712),(1457,15089828479207433445385),(1458,824253300950188182),(1459,436889300727111688),(1460,84122774044736),(1461,508966136890007585),(1462,486447590205202473),(1463,436871705521192977),(1464,1085494517682479270),(1465,8781695141206782714022),(1466,990879889489010821),(1467,7969822202790015082632),(1468,32038932535233325597507588),(1469,391835709717291015),(1470,3210062261837581459476),(1471,328798508603834385),(1473,238718270792957957),(1474,77379554490089513927573649),(1475,1148540515157377076),(1477,80273342496821),(1479,1040442027123286151),(1480,727939572700690847966047551493),(1481,8191286718314249896081),(1482,62568921720526574835605640),(1484,463901001746030614),(1485,1769964135472398363),(1487,8523143429417253658646),(1489,328798508603850769),(1490,423386197420032007),(1491,123705863176220),(1493,8191345273908451582099),(1494,140202632208495),(1495,15101304884),(1496,51683154124822),(1497,69825095983126),(1498,571987392802971689),(1499,7674566190327542120583),(1500,1076480171736342663),(1502,14905536726690467266606),(1503,277330607695589446404731625488),(1504,436889300727177233),(1505,3800484190580187258921),(1508,702645114888167556),(1510,122106193731488467680346156),(1512,436891499951816733),(1513,571992889958408224),(1515,15053020599040051101772),(1517,238713322386694149),(1518,508963389520404559),(1519,1040450275608019079),(1520,1278004),(1521,158880638222340),(1522,178671847522308),(1523,1842001386330562566),(1524,2150183035314890539879303909810246),(1525,495452590235639891),(1528,3800421132488487018521),(1529,1463717709329129476),(1530,262473815661025964751375802374),(1531,463922444504342535),(1532,495452589698260999),(1533,4058747614811174461495),(1536,107),(1537,7181492294),(1538,1787958190802116614),(1539,13429734148748914237484),(1541,436900846270685201),(1542,8052379073469495423900540716916757),(1543,67103315448891718815129608),(1544,123709488226505),(1545,3726571094802340061209),(1546,17114554525),(1547,17593863946245),(1548,38387305910397901178675246),(1552,999917878961782916),(1553,2150185511497016057566527761006636),(1554,463924642991120452),(1555,495452588758982663),(1556,617046480163225617),(1558,1035942826683719814),(1560,69826370822199),(1562,123708212748441),(1564,140202162446502),(1565,9798992004),(1566,972895727079465095),(1567,1148549861409013950),(1568,508962286787174420),(1569,59379735519302),(1570,1013430327178879111),(1571,1148550411634614494),(1572,67625804152854),(1576,120411020517526),(1578,328784215422476295),(1579,67103315448891719419166745),(1580,121509860581509),(1582,1040455223477985487),(1583,17046683701),(1584,1013430327178879126),(1585,262459913014073372169189081092),(1586,32038563600349103835521046),(1587,8117288054694178087052),(1589,38085074315865061505466390),(1592,7416280248647771258932),(1595,1013429776952729652),(1599,981899631557910580),(1602,8892312543159561363508),(1603,508966136889843753),(1604,436862909092601864),(1605,426013),(1608,122060220711095),(1609,1787969185918369801),(1612,118478493705750165850341382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508842,get4 s2508842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c26b83e31375 0x141c2508a791142 0x1c4447183b50652 0x1c3438a854d0b8a) (w 0x1542d68af080ab 0x12418782b90202 0x7d404a87090de2 0x1c54016870700b2)) (q (w 0x2a4c26b89e48093 0xcdc24785631142 0x11bc17284a1152a 0x140c40884410886) (w 0x15418785a70b5a 0x1c2415c81010372 0x1c3438a81f5012a 0x1c44381802d0e0e))) (q (q (w 0x15602c86f1061e 0x2bdc5f080a70fc1 0xfac136861308da 0x163c2c883df07c6) (w 0x1c0c38885630b06 0x131c2f040958452 0x15404a85d90ba6 0xb4c024820f0422)) (q (w 0x171438180bd0d6e 0x1c54386854d0e22 0x1ea4363802d0e0e 0xa9402c800903fe) (w 0x16410c80590622 0x59416980648013 0x23e4383402d8e12 0x1c5402c86c7005a)))) (q (q (q (w 0x12600486fb0402 0x6542508c470e15 0x1560848b7b088a 0x2bdc04f849f02dd) (w 0x21c460a819f0cf6 0x1c41c89890d6e 0x16400486fb0db2 0x25616988b680cb)) (q (w 0x822032c2e500c9 0x19403581c7141a 0xd3c1aa89ab00aa 0xb43838049066e) (w 0x1c5402c86c70582 0x2438486fb0402 0x15603788c08093 0x17fa032c35d0091))) (q (q (w 0xcdc1b240a78c02 0xd202ac05500de 0x27c5ca80cb18fe 0x67460a867b010e) (w 0x47436c87a710e2 0x32c13d80b6817b 0x1e9c0048059017a 0x19ec04f8087033a)) (q (w 0xd205bc6d910e2 0xa440e9816f085a 0x21c04f87a5016e 0x6743d3811d0012) (w 0xd636c88710cf6 0xd435b827d143d 0x2437d81d903f6 0x1114307843e806b))))) (q (q (q (q (w 0xb4419b84a1006e 0xb9401a852f0bb2 0xa94032870700aa 0x15ec02481350e12) (w 0x2437d82010e2a 0xd6386870300b2 0x1c0c0ca80cf0fe9 0x1b1c03b853d0e16)) (q (w 0x194c383404981ba 0x1c3410087150092 0xd400480590df6 0x1392004c0590622) (w 0x2bc33d403587c2 0x31dc3d986b680b3 0x13d456683990e0e 0x196357849b0342))) (q (q (w 0x1c3c03284a11041 0x17142ee87150b6a 0x27e34d898c810f 0x1c2404f80870e15) (w 0x22bc4134087805e 0x1c3c2e582f10e1a 0x44204fc5b50012 0x1db42d685791102)) (q (w 0xe8c60c87110eee 0x162c38887070d2e 0x15c4017870909ae 0x1aba05bc0090e1e) (w 0x6845f040bd94d6 0x2f63b884a1017a 0xcbc03f80ab009d 0x29ac493867b0efa)))) (q (q (q (w 0x126c43881a11232 0x106405e82f10d5e 0x1bc404f80b708c6 0x31c2027c009010e) (w 0x67423387a501ee 0xfc08840878db2 0x1a5c3bb882b0f8a 0x1c3c43880870e0e)) (q (w 0xa9428086c70012 0x12a44ee86d90e22 0x12a4418802f0e12 0x1c2a04fc02f0e12) (w 0x1aba027c09f009e 0x2dc40e409f8f5a 0x1c24004870f0d2e 0x118c04f40ab805e))) (q (q (w 0x4b4093867b0156 0x1e6204fc04f0202 0x1c5438480650942 0x1962e2802f0bba) (w 0x192055c11d0d8d 0x24387809f0d36 0x2aa032c04f0202 0x13c032870b0a02)) (q (w 0x13e152802f0e12 0x19636c8871010d 0x1c3c4ae89070e19 0xb9403287070012) (w 0x374384804f0e2e 0x27e3638065823a 0x1adc2eb819f160d 0x1c2c2c583f90bc2)))))) (q (q (q (q (q (w 0x7fc160878e8157 0x1abc055817f016f 0xc44004813507a6 0x2da067c70b0e2e) (w 0x2de027809f026a 0x2dc002858b187d 0x27c18880cf09b2 0x33e385804f0e2e)) (q (w 0x272002c4d90009 0x1b640558715016e 0x33c4ee84e309ca 0x27c1888195054a) (w 0x13c38b80090e16 0x220c5de8826813b 0x57c0ec870d0c72 0x1c2418887110572))) (q (q (w 0x120c4e7871710f2 0x2438784e509c6 0x1fc33d40ab8e0e 0x17cc35b8019033e) (w 0x21c4055832b07f2 0x27742728af70db2 0x135426689b917ee 0x654388809d0942)) (q (w 0x27c43c87090e1e 0x1c5c38380090e16 0xb24386407f809e 0x3c421389b9013b) (w 0xb941958b370c16 0x65409f8c170e22 0x2ae38580090e1e 0x305c07884270139)))) (q (q (q (w 0x28ca04ec70f027e 0x2bdc35b80b3033e 0x100c2f3839f07e2 0x1b6404e8c150c06) (w 0x244438884a705ca 0x2760ca814300b6 0x26e45fb89dd000d 0x19ec0558715013a)) (q (w 0x4b40938c17027e 0x21e4384807f0202 0x1c5c004870f0e0e 0x1c2c04f8195009e) (w 0x13412b870880ff 0x61204ec4e311fa 0x1bec438819f0766 0x4c464880490d5e))) (q (q (w 0xd8c02787170622 0x1c5409a809d0942 0x1344ca86b70612 0x654004870f0e12) (w 0x2ae03f870b013e 0x12241b88c9313d5 0x95c4d6830907e6 0x1fc04e80ab067a)) (q (w 0x1c2c04f8135032a 0x1fe004870f0e22 0x1b40318be511e5 0x27638883710c5e) (w 0x1ada04fc46f1375 0x2740398715123a 0x26b404f815f06e2 0x135c02787170e22))))) (q (q (q (q (w 0x2c8c237848100fe 0x1c3c0268709067a 0x30d4356409d8012 0x2a5417289e4813f) (w 0x274363809f0646 0x11bc03f84d70e22 0x134384833d1646 0xd8204ec0090e1e)) (q (w 0x19ec37d812d10ba 0x1134408847705c2 0x21c438a8709067a 0x1b6448e8a810622) (w 0x1bc40c8818b0d6e 0x1fc02787170e22 0x27e0c380090e1e 0xf7c1b5832301a1))) (q (q (w 0x119438484f1067a 0x1fc04f86c701ba 0x274004870f0942 0x27e03f84eb030e) (w 0x184c321869315f5 0xfac51c40ab84da 0x240c05585970b22 0x2ae2d385b70b7e)) (q (w 0x1c2205bc7110609 0x2dc14586971502 0xb8c1698363054a 0x24387804f00fe) (w 0x1a5c4ac8708816f 0x196c13b40cf866e 0x2dc18e826d0b1a 0x1c4405585c30aa6)))) (q (q (q (w 0x27c17182d309ae 0xd8c067809d0e1e 0x24027807f0942 0x90412285208157) (w 0x13ec4438410816f 0x29e41de89ba81a3 0x344350825511e6 0xb4c17186430d56)) (q (w 0x1a4c57d82770cb6 0xb4c26b87110c86 0x2dc18e40d185c6 0x27c05580d10516) (w 0xd8c067809d0e1e 0x24027807f0942 0x1c345d68786813b 0x1c3c02787170942))) (q (q (w 0x4fc363409f8012 0xdf40c380df012e 0x1bec19184f10866 0x13ec1008863159a) (w 0x118c3ce870d0e2a 0x2564384843d09d6 0x274383809f066e 0x1fc25080090e1e)) (q (w 0x1fa04ec04f0e2e 0x2eb44d7409f9502 0x24387876d0b5a 0x4042d6896a8157) (w 0x243878445087e 0x64424e86d8816f 0x10ca067c1870316 0x33c0a280df175e))))))) (q (q (q (q (q (q (w 0xcdc231837d00b6 0x1c240558707016e 0x27c0278717013a 0x1e7205bc07f0d8e) (w 0x1c3427d83b509d6 0x10645668714819f 0x1c1c0678323016e 0x1fc02787170156)) (q (w 0x1c3c04f8709013a 0x13c38b84c70012 0x135c053400980fe 0x194004404f88ca) (w 0xcc413d837c8013 0xe942e1406593de 0x1c0a03fc48909c2 0x80438640098012))) (q (q (w 0x27e2aa8c86813b 0xe6c0378a1d17c9 0xce407084a711e6 0x11042038aea80df) (w 0xb4c53a40a792fa 0x4040a3805b14c6 0x77c50e8577014e 0x27ac02d8678814f)) (q (w 0x2ae0808aa9028e 0x128405586df0555 0x29e02a829b014e 0xbdc2d782e31845) (w 0x2ac15782ad05e6 0x82a055c4a70946 0x51c2bb805b012a 0x2ac4b78101021e)))) (q (q (q (w 0x6743d380a70a9e 0x1b6401680550d8e 0x2f0c2e382e50e1e 0x1c2415e87170e22) (w 0x1c2c38187070092 0x1c3400487010df6 0xb404e8714805b 0x14b4387402d8df6)) (q (w 0x26ac0ec81e1066e 0x4fc60b80070a9e 0x227c38485310216 0xe4c36381950baa) (w 0xd8c38682010e2a 0x1c4438b8703005a 0x2437d87010e16 0x281c1e087c0805b))) (q (q (w 0x26342d284a90f9a 0x1f040f081c08093 0x200c043405592ea 0x290c24686d90f4e) (w 0x1541dc83bf03aa 0x1c5402486c70f12 0x26342d287110402 0x1c24254807f0ee2)) (q (w 0x16d40048701005e 0x24f40b1870d06c6 0x1bec380802f0e12 0x25d2024c7110012) (w 0x1561f9856b013e 0x11141c38a2300dd 0x27a419c83e10b5a 0x1c1c02a8aa30f82))))) (q (q (q (q (w 0x1dc42de807f0092 0x12a42d2898d02c6 0xbc2da8709127a 0x1c2c3808711005a) (w 0x1c0a016c0090df6 0x1c2c0178709127a 0x3212024c0090e02 0x129c27040558816)) (q (w 0x1c2c38a83e700df 0x2946338180810f 0x305435b8af70122 0x120427287a7032e) (w 0xb438a808707ce 0x6741dc80490e2e 0x1c2c25389dd0db2 0x1544a740878e06))) (q (q (w 0x65c35b82930122 0x30541f08af709ca 0x1c5c016870b06fe 0x21c0ce83b90092) (w 0x129c38189dd0db2 0x14d441e40878e16 0xce41a187070e1e 0x21c363810b088a)) (q (w 0xb40048701094e 0xa0c2ca40878e16 0xc0c1cb821d09be 0x14640ca8193031a) (w 0x19542f98b19182e 0x18e41c886450c6a 0x16a4212807f0bce 0x111422082470086)))) (q (q (q (w 0x1c444b7897f143a 0x21c024802d03fe 0x1c0438586c70216 0x23d42d940958012) (w 0x146428b82470b1e 0x2c6c2a7829d1356 0x18d41cd8485084e 0x10bc0a1813f182e)) (q (w 0x123426d84d90c72 0xb40ff87110912 0x1c04363810b010e 0x1c2c04a84a30012) (w 0x63418d8234813b 0x21c38884e7032a 0x2438086c70216 0x27438580950946))) (q (q (w 0x17f41cd807a814f 0x137436b8143182e 0x2745a880a707e6 0x7fc38880950946) (w 0x1c2c363810b005a 0x26aa04ac0090e02 0x17f42f9807b0596 0x42c0a1839b182e)) (q (w 0x29e0bf8702813b 0x1c4404e839107d2 0x12438b802d03fe 0x1b1c4888095010e) (w 0x27600487010e16 0x7fc04e83f5014d 0x2540248717005a 0xe5a04ec70b0d8e)))))) (q (q (q (q (q (w 0x27426e8195031a 0x1c0438586c70e22 0x1c2c36383d30012 0x1b1c0ba870a813b) (w 0x26ac19e8004814f 0xe6c0038a1d11e2 0x29c0a1813f182e 0x25404e8489091a)) (q (w 0x1c0438886c70216 0x1c5c01681ff0012 0x23c204ac70b0092 0x2aa42f98427137a) (w 0xcf45fd878a813b 0xaba053c0090e02 0x7ac05381b1015a 0xb40ff87110a2a))) (q (q (w 0x1aa431a80870092 0x29e00487010b16 0x29c21e84cf11e5 0x19b41c88639013a) (w 0x1c4424485e70cb2 0x1426c80870906 0x12438b802d03fe 0x1c2c00487010b16)) (q (w 0xcfc1cd8370813b 0x13640028703013a 0xb40ff80090e02 0x162c38580490e2e) (w 0x3240528a44800b 0x67414980910196 0x1c1c3c48314813b 0x29e0248717005a)))) (q (q (q (w 0xf7c1fa809d0d6d 0x29c272802d0e16 0x12438b8c15000a 0x1c2c24686d9012a) (w 0x122458b8a26800b 0x1438a87030906 0x1c2c38880090e02 0x1dfc2234005810e)) (q (w 0x18e431a802d03fe 0x1426d80090e02 0x1c4438584830912 0x2945c340a7810e) (w 0x5a2055c16f0a0a 0x2ac051885d03de 0x1c0c0cb85e10d6e 0x1c5c0168101182a))) (q (q (w 0x1e9c36c84810092 0x61c04a870b091a 0x17cc00c80a7000a 0x12241c8833f067a) (w 0x287438880870906 0x1426d80090e02 0x7c55e40a78e16 0x29c222836b06e2)) (q (w 0x12241c880090e02 0x136c04387110906 0x29e385800509be 0x7fc383878904d5) (w 0x2ae04a870b005a 0x15660a80550139 0x29c38181970d6e 0x123436c80050156))))) (q (q (q (q (w 0x12438b802d0e16 0x1540164005812a 0x1adc35680490e2e 0x1404a870b132a) (w 0xdfc38b40558e06 0x1c0c02a80950092 0x170c17b8a0480ab 0x16c42d484250556)) (q (w 0x19405d409d85a6 0x110c25183370916 0x1c04388809d0882 0x1961b187890012) (w 0x1e24032810106b1 0x21c016809706c6 0x15438a8005012a 0x29dc50240658e16))) (q (q (w 0xb4c42a85c3062e 0x43421e8078813b 0x1284251809d021e 0xfcc4ca84e109ce) (w 0x1c042f080650e0e 0x1c5c01681ff0012 0x4d4043870b0092 0x15438a8005012a)) (q (w 0x1562fd80058e06 0x1c0c0ca804d09c5 0x1c2438580550d8e 0xccc57b4055800a) (w 0x5ac02c406588da 0x2bdc05280a1018e 0x12438b86f100ca 0x29e42a5846d0942)))) (q (q (q (w 0x16602a86af033e 0x16042d080cd0b3d 0x12d453c854b00b2 0xfd438a86b70526) (w 0x1c441b1830907d2 0x12840248717005a 0xf4c1de83df057e 0x1c2402686c700aa)) (q (w 0x243858703000a 0x1c3432184f880ab 0xb8c02a817f162e 0x1c4402683d305a6) (w 0x1c5c01681ff0e02 0x2400287090092 0x1b1c3858703032a 0x16002870901ba))) (q (q (w 0x106405e402d809e 0x2438082f9000a 0x1c1c25e82048093 0x16d417189930092) (w 0xb438b802f0e12 0xb600487030e02 0x1240f082050e0d 0x1c240858853055e)) (q (w 0xbe401686c7005e 0x1bec38180090e02 0x12fc4bf87088093 0x1400487010942) (w 0xb43638005188e 0x12026c0490e2e 0x15ec026804f9252 0x1402487170bb6)))))))) (q (q (q (q (q (q (q (w 0x1c2419b86c0809b 0x40408587b900ab 0x13c15482af0b5e 0x14004870103c2) (w 0x404085805480b3 0x1642b189df0a42 0x1c040f086c7000a 0x176c026870f0012)) (q (w 0x1437d80490e2e 0xcdc4ac4049805a 0x12fc2b1870d0f0e 0x1c1a026c70f000a) (w 0x1c3c00284d70966 0x15600487090e02 0x25cc4da832f0971 0x15420c853708c6))) (q (q (w 0x1b1c2c0804d0136 0x176c2e28049005a 0x179435b404d800a 0x1542d1893b04c6) (w 0x1714024802d0d8e 0x13400285db009e 0x176c02689690e06 0x2b2c39b404d800a)) (q (w 0x1c04384810b10a6 0x1c5c17c802f0012 0x1c0c380870f009a 0x13601686c70012) (w 0x1c0417c89cb07f5 0xb436380090e06 0xb6024804d0a66 0x1c5c024c4c7188d)))) (q (q (q (w 0xb6002804d005a 0x212a026c1071685 0x1adc38382811656 0x243457b8c770802) (w 0x1421983ad0e06 0x13e13d802d0e2a 0x1e9a02ac90d15ed 0x152027c04f1916)) (q (w 0x2e8c383840d0802 0x1b1c384810b000a 0x1c0c0048701009e 0x1adc4868c76809f) (w 0x14381804f00ab 0x131c0d08a6a809f 0x126c263894880b3 0x13c00282e50db2))) (q (q (w 0x4ac386404f8e06 0x17ac003829d0c12 0x305c3f5851500ee 0x1c54388813f0286) (w 0x24380810b005a 0x16dc346893e800f 0xfac2a98b6a80cb 0x26ec237847a80f3)) (q (w 0x1c19c806500f2 0x1b1c08582e30966 0x13c231870708ca 0xb438a87090e2e) (w 0x24380800509ae 0x109455c40658e22 0x1cdc221831900f2 0x1c388810b00ca))))) (q (q (q (q (w 0x2438084d70966 0x119436384630e0e 0x1c5438b804f000a 0x25fa032c709005a) (w 0x12cc0038065062e 0x1b1c231870709ae 0x13c384800508ca 0x1c0c00487010e2e)) (q (w 0x1c1c5d18054800f 0x1c5c381800708fa 0x13e00387b7000a 0x1c002841b03f1) (w 0x19606e800680ab 0x10040d0815b15ed 0x1c1c36c82f1081a 0x1c0c5d182e51576))) (q (q (w 0x1c5c0038005097e 0x194363802d0e2a 0x115c02780550d6e 0x1aba027c007000a) (w 0x13c003800514be 0x4044c8404f8e06 0x1438b8007009e 0xf3a017c02f000f)) (q (w 0x1c0438182f9005a 0x2d2a027c0070012 0x1c1c35784630342 0x1dc401784a1040a) (w 0x1774027851110a6 0x24380870305f2 0xb400385c5000a 0x1e1ec8a48800b)))) (q (q (q (w 0x2c7a004c1db040d 0xe9c3ea402d8986 0x13e08188ea805f 0x15662285df0021) (w 0xaf2032c3cd10b5 0x1e60a4814b0122 0xbba043c02f0c25 0x48c5ef40958932)) (q (w 0x1e8c09c82088137 0xbf40818107035e 0x2760f087c71732 0x21da050c4bb0929) (w 0x236c62c40a78252 0x29c055cc3b1232 0x942053c45908a6 0x9242b881e50fb2))) (q (q (w 0x5b436240ad85fe 0x2ee42c8250816f 0x2f6264815d0791 0x10ca063c1c518c9) (w 0x33624085c10d02 0x1e04156824716b5 0x12643d040cf852a 0x37614c8a1a81a3)) (q (w 0x9c1a885390709 0x103424c809513e2 0x34204ac33108ba 0x193c18040d188c6) (w 0xff4337825481cf 0x122452040f1874a 0x39e2c480e6820f 0x2c02088c0eb14a5)))))) (q (q (q (q (q (w 0xf44210412797a6 0x2dd40b58c3a8257 0x3ac07183688267 0x19fc06f80cc82b7) (w 0x4aa066c1c50d62 0xb7c36e412b8762 0xe440ad827082bb 0x13944e7848307c2)) (q (w 0xb7c396415b89c6 0x58e2518bb082c3 0x5960068c5905dd 0x11120b4c33f06e1) (w 0xe0a0b5c10f067e 0x5ce1c085291772 0x260a0bac2e913ed 0x216c5fa417d81f2))) (q (q (w 0x5fe0e282950012 0x184a0c0c2e918c5 0x14c0b9418b8d96 0x4431f4053808e) (w 0x15ac5024011802a 0x636206801082e7 0x60614a81810559 0x2df20cbc6c50f01)) (q (w 0xab40ed863d181a 0x2d1a0d7c2950216 0xba40d741b18bce 0x6ce606863c835f) (w 0x12fc2258b151449 0x4a40978646836f 0x7063c080048373 0x2ab20e3c87b1549)))) (q (q (q (w 0x13545c941cd81f2 0x1b4075814083a7 0x1dc44ba82ec83ab 0x76e4f2865683af) (w 0x1ff4060804b1859 0x120efc0070146 0x7be37e81eb85be 0x215a0fcc5b901b9)) (q (w 0x26b402841fb89a6 0x806253803480a3 0x1652102c2eb0335 0x17e2103c56d10da) (w 0xfac1b9420f9736 0x48c4524211805e 0x86620b80ca8247 0x4210ec6c50281))) (q (q (w 0x2932114c497093e 0x8ce14a82ad176a 0x8ca11ac0eb1705 0x70c0de87c705fa) (w 0xb144368a828467 0x214c4f3859114f2 0x8e62da8a931062 0x1dd20c6c4010319)) (q (w 0x3d41ca425588b2 0x20940c642579232 0x19aa12cc45d13e2 0x1cca12dc22d0642) (w 0x29c430426b85be 0x2094002836305d6 0x1cca053c4b708ba 0x40453f426d9296))))) (q (q (q (q (w 0x14540872504da 0x1ba4172873284db 0x9b43b2867d04ae 0x9b637c845d01a2) (w 0x29e60880a70021 0x11c61d426d84da 0xd4412c80d906fa 0xcbc068826d114a)) (q (w 0x29e22e80a7081a 0x9661a988dd08a1 0x89411d82bf1301 0xac04a83b70a8e) (w 0x2a0406c8c3b13de 0x96406880a70a22 0x29fc22e840d065e 0x3cc1168394812b))) (q (q (w 0x166c1db422593de 0x2f24013802b070a 0x25426081831082 0x10341978259044a) (w 0x103452f80d108ba 0x5c423f800c8057 0xac60888411792 0x1bfc0f08722812b)) (q (w 0x158c12987870a42 0x177428887e9057e 0x10641bb847f02f2 0x13cc018800d004e) (w 0x318400a400d89e2 0xac22e80d9066a 0x3fc04a800c8063 0x30444208959066e)))) (q (q (q (w 0x117401889430982 0x3601580a71502 0xac22e80551875 0x30ea018c0f313de) (w 0x3d422e89191286 0x52006c031001a 0xcc461d8bab096e 0x3402a8c110866)) (q (w 0x5a018c45d0056 0x15400284330662 0xc422e802b001a 0x113c06d847e801b) (w 0x30440068015096e 0x208a006c45d0056 0x11741168011069a 0x3600684990926))) (q (q (w 0x111200ac1a11385 0x214a00bc96f168a 0xa944b8402b92ea 0x3f43ef81648063) (w 0xbac36e849b1842 0x15622b8c5d0dee 0x2a3c52f80630d3d 0xbac17f82fd0dba)) (q (w 0x1c6417487810fda 0x4040ff85110e6a 0x1cac4ac83371082 0xc402a873b001a) (w 0x124c40b40319082 0xf7c44a40558932 0x1dc0a1818709e2 0x15400280310dfa))))))) (q (q (q (q (q (q (w 0x21044ac8101066e 0x3462e872b0982 0x93c3e3403188ae 0x9a42ca80958496) (w 0x36617586da814f 0x27043e687dd141d 0x36e07584a90216 0x3d61388b7b17cd)) (q (w 0x159c1a1881b087d 0x176c49240ff894e 0xc04326868282e3 0x60e1fa8c0a82f3) (w 0x172a112c49f11bd 0x1284607423b812a 0x10c0f4424f8c22 0x9661f1858e84a7))) (q (q (w 0x159410389c51541 0x21b41208aa084db 0x9de2b8885284e3 0x9e63e3803f0f01) (w 0x17a13dc4c51709 0xbfc11d42818086 0x2f6c2bb81268477 0xa7616f87388537)) (q (w 0xabe33683ff1651 0x1bd42b784af0789 0xbfc1748bcc8567 0xae616b8640856b) (w 0x7ba10dc21b03dd 0x85c0f740818102 0xb263ca8c3a842f 0x149c19b81d9142d)))) (q (q (q (w 0x22b2165c10b0a4a 0xf1c27642c5858a 0xb4e2a988d485a3 0x222a170c0a5176d) (w 0x7ba171c557005e 0x176c01642ed8a6e 0x3f607e8164805b 0x9ea0b2c463105d)) (q (w 0x150442341a7834e 0xbbe29f869c84f7 0x4ca179c5410f81 0x9141384133833e) (w 0x5ce2b68172848b 0x1bba138c3430565 0xe3411f42b38386 0xa3614681ee847f))) (q (q (w 0x7ba147c28f03dd 0x14cc0f741d183a2 0xbde29a81ee85eb 0x7ba149c29303dd) (w 0xa1c0f742898512 0x24604881ee850f 0x7ba04bc09703dd 0x2240f7408b8116)) (q (w 0x1f603e81ee8113 0x7ba042c08503dd 0x7c40f742bb8576 0x7de0fb81ee83e3) (w 0x7ba0fac1f503dd 0x7cc0f7408f811e 0x84e10981ee83e7 0x2620f7c21503dd))))) (q (q (q (q (w 0x7fc160409983fe 0x7fe0ff82bc842b 0x17b20ebc88f03ad 0x7d429542bd8a82) (w 0x118404b83808583 0xc262b88930860b 0x2972187c0951671 0x304c4fd82d7007e)) (q (w 0x142218ac0771002 0xc6615185af0b82 0xc6e4858137018d 0x834104822b177d) (w 0x342ed81b6841b 0xba42c441b788ae 0xa6a180c3010c9e 0x2afc355429b96f6))) (q (q (w 0xcf41188411084a 0x7544e8431d935a 0xa8a18fc043067a 0xc860758141003a) (w 0x7be0fa82f503dd 0x862194c2bb13f9 0x81c30942198526 0x16d424484ab09b2)) (q (w 0xa3c14482268667 0x5240ff80968513 0x159c12c43358296 0x197c1f188f284b3) (w 0x18c64985f30cda 0x145c3f6434f80da 0xd4e2d6810b1226 0xada013c0270131)))) (q (q (q (w 0x2660fa8b9f0202 0x3321aac2d70b11 0x24ac02b43598a9a 0xc4399405788a2) (w 0xd9617c89fe86bb 0xda622c83590eb1 0xa6414b803f0d31 0x7144f1879b0282)) (q (w 0x1cba14bc80100ee 0x7143ac8a3104fe 0xeac338864084ff 0x195c16b8c41166a) (w 0x1d242da854d05d2 0x1d5c13f873f06d2 0x50213fc759038a 0x246201ec03d0082))) (q (q (w 0x125c05e404198b2 0x2f612a804111ee 0x46e08d81151875 0x1b9202bc12500ad) (w 0x11c61e436985d6 0x86c0fe8216808f 0x85e16f872e83fb 0x17d210dc1eb0e5d)) (q (w 0xdde1348a150496 0x8601180210f45 0xb5c1bec589158d 0x1e8c16b82b286ff) (w 0x27c13d858e8567 0xe1e32d832c8707 0xe4e174897915dd 0x9da15bc1f5056d)))))) (q (q (q (q (q (w 0x26b4649427785f6 0x20c4555894485f7 0x13ec2ba85cb0f0e 0x72428443958b6a) (w 0xd7c22a41c98ab2 0xbd40f8857e86bf 0x9f613e8a08872f 0xe6625f867d12a5)) (q (w 0x103c1b8815f0639 0x13ec19e859d11c6 0xeae17586e8874b 0x4c005800f1715) (w 0x109411a89088017 0x42007c76d0b62 0x632009c779098a 0x118c27b84f30926))) (q (q (w 0x32409580c0875b 0x158c11e859504c6 0x2040458b8a8183 0x4ae3b387428103) (w 0x2ac21d8c4d315b1 0x2240dc43b38456 0xb6e16d804e876b 0x421dbc47108e5)) (q (w 0x5c62ed8171080a 0x7a21dec0b30021 0x1a442141e98496 0x7400d87a2877f) (w 0x2bca1e2c0210d6a 0xf3624184890b82 0x282c1b8802f00a1 0x14619e83f301fe)))) (q (q (q (w 0x1f1c14681d90425 0x2e00582f10616 0x4205bc0b7027d 0x68e0d1876303a6) (w 0x164200fc01f1609 0x17044758a390fb2 0x143c16b80eb05d2 0x5120e9c2950f46)) (q (w 0x28ba109c13f16c6 0xf3e3d182d705d2 0xf462ed84bf1241 0x2cf21e9c1f50a4d) (w 0x32a1eac3c507e6 0x32e0cf80a3051a 0x7dc03e812f15b9 0xcfc02f41f786b6))) (q (q (w 0x18cc58d85e886b7 0x2d844f588fc87b3 0x73c57c88cc87c3 0x1e8c16b862d045e) (w 0xbac50e8ae50aee 0x1e040e38b5887cb 0xa1c13043e79552 0x16140f883130162)) (q (w 0x7c63cb8b988163 0x219a130c2030f45 0x17841d842878766 0xec62518a4e8627) (w 0xfe61f989c503da 0x161c27e81f90bc5 0x9a40e1832d0cb2 0xfe440088190412))))) (q (q (q (q (w 0xcf41f9809f00ee 0x164c1c141c3867e 0xcf40e1855305ae 0x1dc3eb8a6f01c2) (w 0x3bc15941f987e6 0x170a077c29510b6 0x18f2159cad713ca 0x4740d1421d843a)) (q (w 0x239c16d89148347 0x22461d42db852a 0x2c2eb43f980fa 0x1e140e980c10376) (w 0x178415f82eb16c2 0x11bc38c87330e6a 0x1cc35c805b0f96 0xfcc47e84a1181e))) (q (q (w 0x1b24395872f0e72 0x2e00281eb0f06 0x8f406083b50309 0x1cac39c83f30bae) (w 0x4040e040c18e5e 0xc2c14681df08aa 0x21fc35c80c105e2 0x2c0c381930fc6)) (q (w 0x7ac39787190d92 0x1e0c11685c50bc2 0x1784269825c8017 0x15a005c00b04aa) (w 0x2a02bc45b0576 0x28841e4400b8626 0x49404b82b108a2 0x1b22060c4590576)))) (q (q (q (w 0xb6a0ddc1eb0f06 0x7060ca816d059e 0x1c620e9ca570f01 0x4040e9823d85be) (w 0xe644ac83d71322 0x2c540800b08ae 0x34005425d800a 0xb7c364400b84ba)) (q (w 0x1f1c13c83d484bb 0x144436f828d8e52 0xb6e005829d0563 0xb6c178c2df0e55) (w 0x2c43a825d047a 0x74a16dc2170f06 0x160c1ab84550202 0xd5e3c1825c83a7))) (q (q (w 0x2c1ab82df0061 0x2a04189800b85b6 0x862005c0050016 0x1b7435c8785014a) (w 0xcdc0258bc10063 0x314097801108aa 0x12e36e8c150016 0x12d401883b90021)) (q (w 0x1394241805b00e6 0x2d8421a84e7181e 0x6e40448030814b 0xc635c835f0022) (w 0x1ff40dc830b07b5 0xa4c01880b3004a 0xf7c1fa86b90f0a 0x9611686dd0e56))))))))) (q (q (q (q (q (q (q (q (w 0x2cc1ee880f0191 0xc4149840b0b02 0x2940c381930d72 0x1b7460a804b004a) (w 0x6ec0f5872b05d6 0x2c10d8c010b8a 0xf243d7834c804b 0x95422c8041017a)) (q (w 0x16642ec4031845a 0x7f40e881fb0616 0xf24198808f070a 0x112c3c18129057e) (w 0xbb422c88771266 0x12e116800b004a 0x105c16f8b110149 0x442ae859f07be))) (q (q (w 0x300440382890b8a 0x29611682eb0016 0xbc205ecc1502b9 0x97417580bd014a) (w 0x21d417a823d03a6 0x15ec40382270f06 0x8b4025800b072e 0x29636287ec8097)) (q (w 0x12e002804b042d 0x9602588790049 0x12c01281f51871 0xf440db4025800a) (w 0xeaa005c00b004a 0xc52012c0d903e2 0x1cc40e280c70a1e 0xb7c38c8295046a)))) (q (q (q (w 0xd5c178800b1802 0xc4012800a8097 0x12c22c88750896 0x2c10a88ca804b) (w 0x3242005c0250f56 0x2c002402583be 0xc60e3837c8017 0x2a025c0fb1875)) (q (w 0xb7c405400b89a6 0xde412b8bc8817b 0xdec029808f075e 0x11641a888a50702) (w 0xca2029c22d065e 0xef406440c583ea 0x42064c19f12a2 0xa4c4a880c90816))) (q (q (w 0xbf42b2828c81b3 0xc5c2e740fb9862 0x4be4aa87e48253 0x2cc19384d115f9) (w 0x8b40cf81310816 0x15bc19d882c8167 0x9a44ec41b794aa 0x220408941b98ada)) (q (w 0x3660cf80d88377 0x1f603e81f315b9 0x67c265802509dd 0x10540084025845a) (w 0x54008419f8812 0xb60d0802d0bb6 0x44619d83410221 0xa8a0e3c0230659))))) (q (q (q (q (w 0x71e19681c701d6 0x2ea0e9c33b0961 0x2ee17f8249138a 0x77e16b82e90c79) (w 0x22ec05541eb8d8a 0xdc2055c45910e2 0x1c64841f18086 0x7ce2748384800f)) (q (w 0xc1a0fdc22d044d 0x8b45b241fd845a 0x89e11683608433 0x30212ac22d09dd) (w 0x130412a40c1845a 0x2860508010845b 0x202003c0070309 0xaec15b418581e6))) (q (q (w 0x1e098800684ab 0x9160ee82450415 0x40e0818b4d0e51 0x89a12bc3a90c25) (w 0x9626580250522 0x3d2113c9a90aed 0x10e407340f5840a 0x1dea102c4ad0ee2)) (q (w 0x5a2144c5b501ce 0xe440718be71926 0x136c28589eb165a 0x2d3a0b4c10b07e6) (w 0x4ca15bc10b052a 0x63402c42bf971e 0x63606e88ea80b3 0xb202ec19300b9)))) (q (q (q (w 0x5c2016c49b182a 0x562ed8311002a 0x22d20b8c1f50431 0x2040a3421983ea) (w 0x12e079804a828f 0x4740ce8871028d 0x3620a3c0f90576 0xb6e60a80918122)) (q (w 0x2dca183caa90c79 0x6145bb430b8b06 0x119415d81a512ca 0x20608b80808627) (w 0x45e24d80f91341 0x131c00a432788ca 0x39607282a2802b 0x562194c4fb0e61))) (q (q (w 0x12ac0ba40bf817e 0x27841f982d3094a 0x58c4ed4159950a 0xa5408587cd0642) (w 0x5ba169c4a91372 0x30ea05fc1fb017e 0x1f2042c08f010a 0x276a03ecc3b025a)) (q (w 0x23e24484db1372 0x1ae20fdc2a10d61 0x36602d807301b2 0x622125c24b0a3d) (w 0xbfc51741899612 0x17a40f882ac865b 0xbfc31e86c51926 0xa5407d83f3051a)))))) (q (q (q (q (q (w 0xf1407d832c83e3 0xecc0f840fb851a 0x7c607180eb07e6 0x7c41d980fb0545) (w 0x36c54f40fb87e6 0xbfe02182c681b7 0x17a43628c93055a 0xd8c095863d0cb6)) (q (w 0x1d843ae80fa865b 0x3ee3aa82950ebe 0x2960ef8a8f0149 0x8bc2da82d70476) (w 0xa5402682a3134e 0xd340f88738869b 0x7c607d83630256 0xa1c04a824313b1))) (q (q (w 0x7c43b583f3051a 0x66a0f8c3630256 0x18843f582ad0502 0x77c11180a50d8a) (w 0xba42da82d70476 0x1d5c1a680eb01d2 0x3ec0f887590eb6 0x25405d40fb852a)) (q (w 0x279c31c40bb852a 0x153432084890906 0x7c62da82d70cae 0xfcc1d986cf0176) (w 0x1b4c36886cd0daa 0x1fac05240bb81f6 0x2ee16f80ba81f7 0x1ce2121c3a31189)))) (q (q (q (w 0xa061b1812b02b2 0xa1e3628a67118d 0xab604a87d913b1 0xab41d981eb18d5) (w 0xa043b583f3078a 0xa061b1812b052a 0x3ac07187eb16f1 0xa040e088e7032a)) (q (w 0x70614a83630256 0x2a4c2a681c7121d 0xbac2da82390336 0x188c31e865b016e) (w 0x2b42b28c310c82 0x2b431e8c05052a 0x15946188c27052a 0x2d611580b4838f))) (q (q (w 0x159405a8a3d038d 0x7043ac875b0eae 0x56436a40b58176 0x2d436986d10d9a) (w 0x12ac2e440b58176 0x21c1a540bb8ad6 0x39c33186cb13f2 0x15ac2da82d703be)) (q (w 0x21e1f983b30ada 0x16d4429820701cd 0xfcc1d98087058a 0xd8c09580b50e72) (w 0xdc2043cc5f05be 0xa220acc34100c6 0x15941368a87058a 0xd8c095873907e6))))) (q (q (q (q (w 0x2d40438c5f05be 0xa1c47e4087842e 0x77a05ac0770fea 0x16d4108831b070e) (w 0xd8c09583c5016a 0x2d60dc80770d6a 0x7063b882d701cd 0x6e61f9809f0372)) (q (w 0x70c2508c910e59 0x1c642da82110372 0x1ad41b1812b016a 0x21c3eb833700ee) (w 0x2d616f87390e76 0x50c07183150ea9 0x1d520dccbdb1676 0xbfc10441c384fe))) (q (q (w 0x1904150865d0aee 0x29cc58e420985ae 0x38c104427f84d2 0x1dc5ed8b3b0503) (w 0x2d40e1875a850f 0x1c7a043c25d010e 0x1284005874d0562 0x2d840b440b591fa)) (q (w 0x1c643e5848311fa 0xd8c09580b505be 0x2c39640b5810e 0xc2144c19502d3) (w 0xfcc146810b05d2 0x171438c82d7032a 0xa240ca83630256 0x1cca018c087016a)))) (q (q (q (w 0x21c18882df1142 0x2d647e84a10062 0x135407e868b1875 0x1b744388c151142) (w 0x2c23583110e66 0xc41758363010e 0xc614e80b5032a 0x2d659d88370f95)) (q (w 0xd8c09581030659 0x27c05383c5052a 0x7e438f410387e6 0x40e1b1812b0206) (w 0x40c15281f90e95 0xd6405a819505ae 0x11ac2e286b50646 0x4ac03b80870016))) (q (q (w 0x2cca05ac03106c6 0x2d845bd815b01c6 0x6ba081cbdb1676 0x65439c415b85ae) (w 0x2d43a88103035f 0x21c00580310256 0x170412c403186c6 0x23f43e58483096a)) (q (w 0x2d61b1812b16c2 0xba431e837d032d 0x654396419785ae 0x312205ac751016a) (w 0xbec02883e10276 0xfcc51d83710946 0x1fe41634051867a 0x19b4118865b05f6))))))) (q (q (q (q (q (q (w 0xcf45b082011222 0x2d402881af00a2 0x4ac043800b0b8a 0x752018c03106c6) (w 0x3262028c0030226 0x2a7c08587eb02ae 0x10944dd4087852a 0x244c22283e307d6)) (q (w 0x1fb4123831f06e2 0x42c4f980e3027a 0xc410b40b5953e 0x44e5f1819a8063) (w 0x4ae19c83e31129 0x312448184250725 0x27cc1a989130eee 0x165a0d7c33d0216))) (q (q (w 0xb5c174855315f2 0x6641ad83e513d6 0xf1417583e70c3e 0xc436441f987e6) (w 0x434635403185be 0xf1405382eb01de 0x27e1f9809f052a 0x29e0cf82e10021)) (q (w 0x188c01083bf0335 0xb5c0268641014a 0x16d411d82e905d6 0x10c02f8a6c8403) (w 0x1fb415589d1056a 0x80407580e3026e 0xbac14a85b50476 0x13417480a480bf)))) (q (q (q (w 0x58416f835c809b 0x17e16f805e8403 0x872118c2010061 0x4dc0c0421d85ae) (w 0xa5411a821d01c6 0x1dc17482088303 0xb7c0cd420981c6 0x96616b86410c46)) (q (w 0x264c21185bb03a5 0x14720e9c56505f2 0x1dea129c51b04a6 0x74c12985a7062e) (w 0x29a432086730252 0xd9c14541298aca 0xb7c0e380e704da 0xba450082d7028a))) (q (q (w 0xd9c382814283a7 0x39c136828b0682 0x38c16f81c705ae 0xba450081d301d6) (w 0x14602881ce83a7 0x187430d86290c1a 0x16bc1a0819b0546 0x9b4555828b07ee)) (q (w 0x28040e380e705d6 0x159411c854d05d2 0x4a211cc2d703a6 0x4a60e982e904ee) (w 0xa2c1fb83410225 0x38c16b80e704da 0x71c11c82eb01d6 0x280417481d30252))))) (q (q (q (q (w 0x8c401884d718be 0x9640c880e68227 0x3ac140412985ae 0x9fc09482868323) (w 0x2742da82eb05d2 0x317c12f80771402 0x8c401884d70226 0xf7c52f86ea8227)) (q (w 0x44c3a7885f05d6 0x2c0b041138062 0xc3405341138226 0x2e442f440a7815e) (w 0x281415940af8c66 0x1cc40f82070422 0x29a094c5b507ee 0xfe40d38133025a))) (q (q (w 0x1ae42ee849b10e2 0x4a438c87850dba 0x23bc174820505d6 0x2a7c39d82d709ae) (w 0x2062053c2df1802 0x18f4570819b153a 0x1242094c61f05d6 0xe2c1c7886b05d6)) (q (w 0x4b416f8128825b 0x50408280af0d0a 0x2cec1748b7d156a 0x135c05380770253) (w 0x300c0d740a785ae 0xa2c07341a7867a 0x6be16b8a0105d2 0x69c19e8c030e76)))) (q (q (q (w 0xc416f84d7014e 0x17c04340a78226 0x19b4544836e80bf 0xb5c10241b18362) (w 0x8440d841c785d2 0x18f42a98b348363 0xba464982d70cda 0x76c0d841d38b6a)) (q (w 0x17c0e381d30422 0x64202fc8ef0b6a 0x16d403b827f05d2 0x141c53c81748323) (w 0x8440c8854d062a 0x3ac02f807704fe 0x23bc2da80e301d2 0xdc2f1405f85be))) (q (q (w 0x120434186bf0266 0x21ac09686eb07ee 0x3a4075805f10be 0x2d4043403781c6) (w 0x184c237850680bf 0xc5433c82d70d62 0x135c01b8c5e810f 0xde08980a70062)) (q (w 0x29841d1834f0361 0x300c2da88ef0f86 0x279205ac761067a 0x2f7447181fb1886) (w 0xcf460184fb0a9a 0x6465f982c682eb 0x38c01b81750169 0x135c05380eb01d2)))))) (q (q (q (q (q (w 0x1af201bc1130062 0x9ea053c73116fe 0x212c2c7833904de 0xb7c35c83f7103e) (w 0xb5c053854d05d2 0xc444ce8132814f 0x2d60d6849b098e 0x2a7c05e80a7047a)) (q (w 0xdc2e281130062 0xb5c57a884a814f 0xd6c2a682e90aee 0xb7c60086b90e62) (w 0x300402f823c8267 0x8da02fc4d70b8a 0x67c1fc80cb017e 0x2c460a831110e2))) (q (q (w 0x37c0d6849b098e 0x17c0ae826b05be 0x3ac07480e30266 0x44c01b8031014e) (w 0x1dc16b812880bf 0x2c61508a30814f 0x2c413480eb0411 0x21a05fcc01014e)) (q (w 0x9a405f81c50a9a 0x38c60080b104ea 0x1dc09580a701d6 0x44c01884d700be) (w 0x207c16f86b880bf 0x4e40c84087867a 0x2d40d3823c814f 0xc404380bd09ae)))) (q (q (q (w 0xa7402f80370226 0xde5da81808063 0x39c3b882d110a5 0x66c1f6836c80bf) (w 0x2c63118087805e 0x12bc21e83a30cd9 0x2d631e82050872 0x214a05fc2d700bd)) (q (w 0xba42ba86130516 0xcf41388a610746 0x10ec1b740cb85ae 0x8400e85b3088e) (w 0xa541e781b50002 0x44e0ef86330f46 0x93a018c03104b9 0x1cbc396819307ea))) (q (q (w 0x1cc644412980e6 0x1c7c00587268257 0x15ec17a82ca8267 0x14fc2a18b6c8273) (w 0x6060ea83c282eb 0x2a6c2ad84a50055 0x6462da8b61112e 0x18ec23a838d0ee5)) (q (w 0xc071804c833f 0x88c0da85b3033e 0xd5435182d703be 0x16d411d82e9052a) (w 0x1a940ab80b68007 0xba40c887eb0d46 0xd320c8c5b50476 0x1bd454d41a7826e))))) (q (q (q (q (w 0x10c1d18371118a 0x13405286ab027a 0x1fb417e82b50c86 0x6440d381d50f02) (w 0xe3ae8002827b 0xba40018c010279 0x3ea001c5b50476 0x1e6c02640fb82da)) (q (w 0xe442378a9a809b 0xdbc27f86f51422 0x10c2d983a306e2 0x4dc052819f0fda) (w 0x1cc02680eb01c6 0x1aac30e80fb0336 0x190c2c482230c7a 0xba414a875505ae))) (q (q (w 0x1d5c2da823b05be 0xc42c5800305d6 0x1a944638a9a8007 0xe001823c8087) (w 0x30ec0e8808903dd 0x21c435c828f03ee 0x25c436e812902e2 0xb7c399872d054a)) (q (w 0xe018800305d6 0x1dc17480370321 0x136c26c8c56809b 0x1d3c435888f0942) (w 0x304c05f404d809a 0x300416f872305d2 0xc018858b009a 0x1c8401b81b8809b)))) (q (q (q (w 0x1dc174804d0eae 0x2bb410540378006 0x2fa026c5b510da 0x1dc02682e905be) (w 0xc415280898b16 0x80400180371802 0xde17480be8007 0x21a052c077009a)) (q (w 0x12bc577862300c6 0xad42bb8c55063e 0x38c5d987ed0302 0x27cc11d875701d6) (w 0xbac54f82e90216 0x162c38c85b501b6 0x2bba043c0030062 0xba42da82b50162))) (q (q (w 0x12bc0318c551802 0x1fb40c089d1063e 0x8ec07580e31766 0xbac54f810b13e6) (w 0x1c6426b858b0b6a 0x21e0018031010e 0x1cbc40482f51075 0x1d5a058c2a50e66)) (q (w 0xa05fc541131a 0x2c604380310162 0x1cc43cd85e90169 0x30041528109020a) (w 0x8da05ac2d705d2 0x1cc35c841f0526 0x21c405a814100b6 0x214a039c2eb0dba)))))))) (q (q (q (q (q (q (w 0xb5c17480e709da 0x28ac0c040b5895e 0x29f402240fb8ee2 0xe7c1c88be7067e) (w 0x214c0088247049a 0x149c07585630afa 0x12bc05a82c301b2 0x1b7407d84a1095a)) (q (w 0x202417a807301d2 0xa940588c010e66 0xc42c58003010e 0x2fc0ad8088808b) (w 0x2f9c344812c80e7 0x21e032815b16fa 0x5e44294089814a 0x2241108541025a))) (q (q (w 0x13403984d7010e 0x162c001804500ee 0xaa2001c2df0062 0x1cea022c867151e) (w 0xb7c001807382d2 0x4e41e98718810f 0xc439982f50af6 0xb7c001873b010e)) (q (w 0x2960e2820c8113 0x55c110821f158d 0x1940ad8b7d13e6 0xb5c052873080cb) (w 0x1cbc03b81030326 0xc4044858b010e 0x1c62052c08902ea 0x294399873b1586)))) (q (q (q (w 0x224001803100ca 0x292a001c2df010e 0x10a41ca4065852a 0xf3c27d88e30b66) (w 0x16d403281d5019e 0x21e14a80ad05d2 0xfa426f82ef1421 0x4ec01089a706e6)) (q (w 0x19405b80870d8a 0xba414a80ad0c7a 0x2f9c215408985ae 0x136c153813f01c6) (w 0x2c944298c270a3a 0x15042a1886b111e 0xeda044c089071e 0x29e450888310a26))) (q (q (w 0xcec1f6863905de 0x844d3836f06e6 0x2dc362813b0336 0x190431e80870c46) (w 0xba414a80ad05ae 0xb5c032408785d6 0x5640284087810e 0x231450883e90aae)) (q (w 0x18ac4298771020e 0x190431e80e70be2 0x14617482d71802 0x17c464981bb0281) (w 0x16bc18486410c7a 0x296600850f0546 0x15dc3b883410485 0x2b52058c64101ce))))) (q (q (q (q (w 0x2d61f48b61005e 0x20c414584a50221 0x16d405a857110a6 0xb5c17480b0816b) (w 0x38c0758c01016a 0xba404480868163 0xc22043c295015a 0x16d405280510652)) (q (w 0xb5c2c58735010e 0x2a04396405185d2 0x162c39a80870e32 0x1cba028c0510e5e) (w 0x1c6402880b11502 0x162c3968735010e 0x14603980030062 0x19742bb8341058d))) (q (q (w 0x14616f8050810f 0x13e14a88e7009d 0x2263a7800b0ed1 0x1d4c3a480150dc5) (w 0xcf460180ca802b 0x197403182c6814b 0x18e313862d0bc6 0x147c4de803f03d1)) (q (w 0xa8c2d785b1135e 0xfe19e8c03039e 0x1e8c0ea822f019d 0xcf460189ad0216) (w 0x7a428f40b185ae 0xa8c17485af135e 0x4036836f0046 0x616b833d1806)))) (q (q (q (w 0x403182e9007d 0xcf416b80b1074a 0x6052858b135a 0xa2c21288870579) (w 0xd4c4898777103a 0x26b419e810b13e6 0xf1c12582bc8047 0x26f440e85ad084a)) (q (w 0xfe4d6833d0eee 0x42405381571625 0x40758023007e 0x14419e858b014a) (w 0x272000c0030062 0x214a011c1e11592 0xa14073820b0a32 0x8c60082d705d2))) (q (q (w 0x6540958077048a 0x8ac51840519676 0x13740e04063837a 0x2cec0ca8051112a) (w 0x9140118c0100c6 0xbbc53c405180ee 0x19cc2b784b10712 0x190407385cd0b96)) (q (w 0x14416f82d70b6a 0x8c6008245052e 0x1cc011c06300ee 0x8d402740518b16) (w 0x9c343404f852a 0x4400380c302f6 0xa4405187fd0192 0x8b405980250982)))))) (q (q (q (q (w 0x1bb4361875b083e 0x13c09980150016 0xb745bf82cf032a 0x18c011808900a2) (w 0x2cec0a081870202 0xc28880310b16 0x1e000807706c6 0x1aec3208801010d)) (q (w 0x5607180eb00ee 0x300403b824505ae 0x96039802380c6 0x5435d82650415) (w 0xb3c07180eb00ee 0x18c0118089004a 0x1e0008003000e 0xbbc312826701e9))) (q (q (w 0x6fc3508a3105ae 0xe842c58c43180e 0xa5c4dd82df00c6 0x286459d806309ba) (w 0x57c5f883a1001e 0x29419e8c03112a 0x3ac18e80a6801f 0xe84052803f001e)) (q (w 0xcf45f8889502be 0x162c0018001000e 0xd431c40018062 0xe5e88607118a) (w 0x19e425784a915dd 0xf641cd816b04f2 0x44c0e5863d047e 0x16d411d87a305ae)))) (q (q (q (w 0x8400d836c800f 0x18f455483c10dea 0x8ec2de80171536 0x12f4015400f8b6a) (w 0x298419e83a304e2 0xb7c00086c8802b 0x21b457685f48003 0x1d40cc40178b6a)) (q (w 0x13b42c480e10c3a 0x12a44c682d70862 0xae2011c5a505d6 0x91430940258b4a) (w 0xe8c15782d700ea 0x9c16b8394804f 0x9c41d18639004a 0x96174833d14c2))) (q (w 0x512013c6d70b2d 0x1d2a015c13f0072 0x42018c7610016 0x21d426884cb00a6) (w 0xe660a8058806b 0x42c3f682611365 0x7f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10201145397),(1,122408425186410817879539741),(2,52),(3,172882053737965712313536285368735894929428),(4,247725470450524196),(5,2089175),(6,15101255881),(7,273894909172362810224363800164249227273629570282389525),(8,14631420108),(9,9445746398265492471968),(10,38387305946426697996230700),(11,572012681570410537),(15,463926289372356613),(16,37936842579973),(17,1416249784221415140035521939949272348871696408),(18,314470623812609461662968619049),(19,123314603051299874561278000),(21,17593863929863),(22,1148550411231936669),(23,8187912261),(24,8456536150),(25,7637744768020833730696),(26,8560329699926144647208),(27,314470623812604945417682460718),(28,140202833682589),(30,39034340671495),(31,3209981195944777162772),(32,972890782699856005),(33,8032148676692410020829278759403596),(34,171519927268061389149809440972470785212422),(35,118761685328007),(36,140203907670241),(37,10268876934),(38,69822142816264),(42,123709890871360),(43,69521167628617264013713448),(46,436862909226819591),(47,2576143350272859712863853808566316),(50,2150190451166623618251340910895125),(55,436899747228942415),(57,8456421440),(60,65288709594692868797268113),(62,7305734892194871935016),(63,67076719624269),(64,6752197464743005823016),(66,110510717607976),(68,8456593494),(69,84121834528808),(71,17614360272527789905504709044517150724),(72,8892312514568702271528),(74,61026586763311),(75,110511187370024),(76,69822255308792517060386856),(77,1040450275608043655),(79,171521090423769052173774086645639127834648),(80,123708884222109),(84,71334740861516989099909253),(85,118210990366877),(86,572013781216280623),(87,982955220793479184595938246662),(91,14646962521644095184916),(93,572024230469443663),(94,1278005),(95,123153826013271),(96,968384433085423656),(98,1040449723704746024),(99,32040260709817681774321686),(100,72845824349043035194138760),(102,972836899918356521),(104,123708817088660),(105,4685909879623900274705),(109,314467601165946956575693668377),(110,549493036447866899),(114,32038489799864758894305286),(115,32038895686787773938122796),(118,1148519072331514009),(119,17614035649975077297089168795819458564),(120,277331515718223329419927584784),(123,65289410570969868984828037),(126,981903479848280197),(127,508963389251969103),(131,38387490413872933992087596),(139,8302007720650711736473),(141,10268893316),(144,824242854582845504),(145,1040449724912705671),(147,122106193731489567057715232),(151,6752256010987735072819),(153,100064014549046),(163,824245053739671592),(174,10469416988),(175,56630687965263),(176,14362001461),(177,53332421566486),(178,1153045213423935648),(179,572010484829118496),(185,4685981962510329921594),(186,7181082665),(190,972863841443577991),(191,32040260853933970167242781),(193,436900845800923153),(194,689132665798303784),(196,633902377325933420680353079318),(197,2576128492271419804497496137646124),(198,11145132064356276853417863595821549059949853876228),(203,311992928795566585502182350852),(209,77076548127799228436258961),(213,1013398437112578076),(215,314470926044064355973809487925),(217,2150079035656319750813036165931029),(219,572013784035090505),(224,314468809980982523421425778732),(225,72543813890232705152786457),(228,55531914305581),(230,7932928701998010933398),(235,4685896382570457301036),(239,217710416273454),(245,32038563600351851876376580),(246,2150158273491089243907087965470759),(248,314470926044055363617223458860),(249,636371306192253357237976203400),(250,127005875298344),(252,1405100772751516075407557317801075735154401304),(253,486444291267665941),(254,12819292332),(255,12416630825),(258,314468809870405647268491739180),(259,572024230469304367),(262,277330607695589442006148055048),(263,1193503383168974875),(265,15089828483055858384913),(266,12416385065),(267,15033172021),(268,9408924972109151002664),(269,1835104),(270,2150071607411362865289394225479684),(274,923325895078477969),(275,122407539449927765715992580),(276,14832746653),(281,314468808542086938928347389977),(282,238718270792998917),(285,572024226576769071),(286,12214255669),(292,30239925592079),(297,2231327530823467925406092865404968),(298,1040432129505411112),(299,269902968419197939576836833324),(301,65289927016740892275294232),(302,10200981528),(303,508963389520125993),(309,15435874357),(313,14610298719827592028177),(318,3800322043399268081672),(319,4686022496002326732808),(325,56629546967087),(333,2576128489248625536520668705923090),(334,16107044917),(335,4169450601101000327247),(342,34155954870281758073856047),(346,14905541226988338339893),(347,311992929644157346389449605145),(349,101717107744808),(351,8523386664485035155601),(352,1044962120432017448),(356,8523364146484884848772),(358,88859848194340626935234600),(361,2576128494085509559741533143867417),(364,1044962120633344135),(365,9408924931423999238184),(369,67077122334797),(374,132506789158952),(376,13422362677),(377,33854018585810625662386222),(378,132506789404712),(379,128108608430120),(384,32038895686787773938180142),(386,70125630542932577147363368),(387,262469584605147272284697976836),(388,572024229798363183),(389,9408884439712907468966),(391,463924641380343855),(393,1013410531740393512),(396,454914693212176404),(400,238718269719232517),(403,1013419878059843737),(405,15053052129185513529376),(409,2576145826152753955814498829287468),(410,65289410670050710054420628),(425,3800475183379724541977),(428,972839648697425961),(434,4685936901221664596009),(436,123155772080181),(443,508962286787223593),(446,38085074315869460088864812),(447,38085074315869459753320492),(449,2555863417153749595076360365522985),(456,1837526928123871308),(458,314468810313190569727163318316),(461,47832446869511),(462,224307217989731),(465,69824156344390),(470,1153045214564786336),(472,53332421566544),(477,119989097514885949637672964),(480,8523472967),(482,4169401049958079438853),(486,34155954870292754867896364),(492,119989651124386389173518340),(496,119687825583443839308865568),(499,65965495154242998926134364504121057284),(504,53331481591825),(536,262472608247942953555219284000),(540,8523595823),(547,88859811125191751070040070),(559,15101255833),(564,8892371098750474723463),(606,38387490413867435091746860),(647,29139474259987),(657,569517707998534876020811677844),(669,64987179215147052760744084),(676,8855504629449289343124),(688,534852666298923245296348700805),(699,222652312633348),(707,1751958533056086060),(708,1769972931565568044),(722,69825498636335),(725,7248511027),(734,69825297080375),(755,1751958535203831884),(756,218254266122244),(759,1806001730732277836),(761,224851335888900),(762,454892702644117542),(777,32039854985043497118449708),(778,3219739),(780,3318043),(785,3318049),(795,3350823),(796,1824016129241759820),(798,1783483730447679532),(800,1819512527466643500),(801,1842030525603495980),(804,698236568946338024480699547666),(817,3252551),(818,3318087),(820,302088200883787143912926838834),(822,1783483732595425356),(828,55530505183240),(831,486444288650321940),(857,88520953921552),(869,69825498669118),(909,47832917008403),(950,463922444504809545),(951,463924093772251215),(952,8523595838),(960,34088551882774),(962,88514981232656),(968,119307279859776),(969,833201119059836952),(970,1040449724912705683),(975,88520954216476),(977,30240126828564),(981,122060220588185),(986,725165861937872960),(990,972890232944042132),(991,65289410679057909577621637),(996,463926291520200745),(999,508960090515251217),(1004,56628540219439),(1005,6778658893),(1014,30240126844950),(1020,238708374114467845),(1021,454892702174330888),(1028,1040423327438913576),(1029,10469507125),(1032,67077793423452),(1038,495452589698629654),(1045,463922444504735782),(1048,8523726942),(1055,56630687752199),(1058,436889300593090577),(1062,56631627399206),(1064,72846304040972138493051015),(1065,8523726910),(1076,13423386765),(1077,876636),(1080,12282208403),(1081,277330608654923736974124187664),(1083,122060220735638),(1090,59380540940324),(1095,8523702366),(1097,56631627014151),(1104,1148544913606688958),(1106,127008023060630),(1109,572024229395554366),(1116,1040450275608289415),(1123,14610393321811267543116),(1124,122609976574016),(1129,53332622442525),(1140,463924641380319239),(1142,56631426162767),(1152,8486475169636828758150),(1154,55617339782617703767531593),(1157,454893802491289620),(1167,1148545463832142025),(1169,534838459649448171791398256708),(1173,118761685901462),(1182,572010484829003831),(1187,8302025743848468717728),(1197,72846340934460285912645768),(1207,423386197419933718),(1211,88859848212345678522023942),(1222,69826371133527),(1228,3468379737510098706453),(1233,1787970838340345860),(1235,454892702778163205),(1244,51682885181459),(1250,62127776063527),(1254,314468810017979606455237853228),(1256,30829305680793252013326340),(1259,21762140573662811898560516),(1261,262474421489161483201370275844),(1264,572013781216305199),(1269,14610298741271156154444),(1271,120959769190533),(1273,391847256133115929),(1277,454892702644117512),(1280,69826572509246),(1281,262472305868950137102397931536),(1282,4169455102501000265774),(1286,104465954168871),(1288,8523710556),(1294,51682885427219),(1307,2555860940669245102572236379209772),(1313,572010485164728400),(1315,118757188673605),(1322,572024229798355023),(1330,463926292795170823),(1342,1842020078028251140),(1349,454916893846347846),(1350,391843405828792327),(1351,262474118076930293647676858374),(1353,67077793497165),(1355,123314603060307073816019021),(1359,30830818381368988665061396),(1360,67627347927078),(1363,1010191112170172821290177101856),(1364,1787976884513071108),(1369,122060220342422),(1370,391835709247488007),(1375,123616465476733266517180420),(1413,62129789706288),(1414,62129185521700),(1444,463924642386616327),(1459,436889300727111688),(1460,84122774044736),(1463,436871705521192977),(1464,1085494517682479270),(1467,7969822202790015082632),(1490,423386197420032007),(1491,123705863176220),(1497,69825095983126),(1498,571987392802971689),(1515,15053020599040051101772),(1523,1842001386330562566),(1524,2150183035314890539879303909810246),(1525,495452590235639891),(1531,463922444504342535),(1532,495452589698260999),(1536,107),(1546,17114554525),(1554,463924642991120452),(1556,617046480163225617),(1562,123708212748441),(1565,9798992004),(1568,508962286787174420),(1576,120411020517526),(1589,38085074315865061505466390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12a40ca89b90535 0x25dc2b78346809f 0x18c4320866504a6 0xec42640518b12) (w 0x144449803d0282 0x77455085c88077 0x594009403d8ae2 0x1cb2009c463075a)) (q (w 0x1cac39982f7006a 0xccc50840358002 0x214c3b886cb02e6 0x14e16b830080a3) (w 0x169402cc4a90ee2 0xf044cc816680c7 0x36c031406d8952 0xb7c26b8035017e))) (q (q (w 0x1cf40058746806b 0x1bb400586e280c7 0xb7c01a807280ef 0x136c4358196810f) (w 0x27445468ba50286 0x3ac07187ed048e 0xa5454f89f30216 0x64c109832a813b)) (q (w 0x1ce411482bf0d72 0x1c6439d8219123e 0x1e142a440a585ee 0x30ec1ba87cf0152) (w 0x228416c82c10942 0x8a4008832f0f7a 0x3054188830b0e72 0x7d4438873b0432)))) (q (q (q (w 0x135c05280df0e32 0x1b7460082f705d6 0x1ccc175809d0e56 0xb7c0008035010e) (w 0x23a403d821c8023 0xa5405684fb134e 0x2dc0c9873105d2 0x1942c3863d0bee)) (q (w 0xb5c1748295015a 0xea01ac0731802 0x300439184fb0612 0x196055872c8077) (w 0xba416b86dd0076 0x1cac2da803505d6 0x7ea01dc0010022 0x41c36583910aae))) (q (q (w 0xc2412980e70c86 0x16d452a872309f6 0x1b7403282e905ae 0xd460082eb0076) (w 0x1cc00080110e56 0xb4c029403585be 0x12a416f877100fe 0x135c2da80bf0b4a)) (q (w 0xc0c2f486508077 0x65c2a2822101ba 0xa54190835313e6 0x42c3f681e503ce) (w 0x90458540658076 0x15a421e851d09c6 0xba42d7864312ee 0x18dc53e801d0546))))) (q (q (q (q (w 0xcac09f81450056 0x12245eb402b85ae 0x11e44dc8152810f 0x27625184250b6e) (w 0x21c04e8a05004d 0x161c30c86450506 0xf32013c6430c82 0x275a052c2d709be)) (q (w 0x16bc190814101ae 0x2714290851d087a 0x2fe40c984dd17d6 0x21c403e40a78ad2) (w 0xcdc00c87190d72 0x29c4dc82cd0bd2 0x19b431a861702aa 0x64c07f86390bde))) (q (q (w 0x1cc203ec56917f2 0x29403e85b71022 0x3fc16b8193004e 0x1f6032802b05d6) (w 0x1f42a983ef0b1d 0xbac01385690dba 0xac0c982d701fe 0x4401a800100ca)) (q (w 0x16b45a4402b85d2 0x2f9c55f8143068a 0x38c075832b14fa 0x136c047844480fb) (w 0x2a5c4ed408f82c6 0x3ac5fc881d17ce 0x1f409b816301c6 0x15a41748026814b)))) (q (q (q (w 0x1f40c982d7014a 0xd407f82eb0056 0x57c27240278022 0x16bc4bb402b894e) (w 0x7427282a3087a 0x84c53e867507fa 0x120c04385e70c6e 0x4fc08481450912)) (q (w 0x16ac151407d8056 0x76033801d01e2 0x29f44eb83f10721 0x128c21e8a37003a) (w 0xac03e84e309ce 0x4240a282d70076 0x76032813f020a 0x17cc39881cb0631))) (q (q (w 0x15cc2c44067810e 0xb342d686310a36 0x26e403383430ede 0xb5c03284db17ee) (w 0x7a032c2e9003a 0x83c06b401f8396 0x7c4eb807b0532 0x128c21e84370282)) (q (w 0x185433b401f868a 0x1f6c43983fd013a 0xbac51b801f09c2 0x7e17482d70076) (w 0x7c033c8ed00dd 0x64c032873109f6 0x17200ec2e9003a 0x7e0758be714fa)))))) (q (q (q (q (q (w 0xfc400f8087154d 0x16b45a48142803f 0x276c5f38abf14fa 0x3ac2448483010e) (w 0x1cc202ec02b01c6 0x139c25188730fb6 0xac00f805d09c6 0x155c4ed401f803a)) (q (w 0x3ac3988a3703f6 0x13ec03382d701c6 0x58c04782e90e62 0x74075801f026e) (w 0xd400080270076 0x4616f8c010022 0x118c06889470141 0x7e0d0801d8936))) (q (q (w 0x1cb4397800d0e55 0x4a013c0010022 0x1cac1758ba70bba 0xae2c585c50e5e) (w 0x1cec01ac0390179 0x196397872b00bb 0xbac5d3402b8056 0x2dc4231805509e2)) (q (w 0x1cac20c87331012 0xdc21c84a10e5e 0x1560158739153e 0x1cbc39980490e75) (w 0xae015873900aa 0x1cac5d3801d0db9 0xac07480df0e5e 0x760008011004e)))) (q (q (q (w 0xba417e83210319 0x27cc085835313c2 0x1cc2015c5b5052a 0xb8c3984049872a) (w 0xba416b82050092 0x74032802b0b6a 0x1cd40088001004e 0x10fc08483488023)) (q (w 0xe3425684251766 0x1b84263802c803b 0x4616f8010804f 0x4178800d02c1) (w 0x8741018232801b 0x1c8405583688057 0x1ac03085e8805b 0x5c287820d03be))) (q (q (w 0xb45b78731038a 0xb5c60082df0e5a 0x3540d786688093 0x17a409f83470532) (w 0x129446384dd0cc6 0x1ac03088311526 0x39c026856d040e 0xb5c1748c0100a2)) (q (w 0xb42da80bb1882 0x12616f804902c2 0xb5c320822700bd 0x1d2c0e2801705d2) (w 0x5c0e0404d9802 0x2ac43b86e70942 0x22ac31c40518262 0x39c32085570d96))))) (q (q (q (q (w 0x1c8c00b80cd05ae 0x14622c85b500a2 0xb7c026802d05d2 0x38c07480eb1802) (w 0xddc0f8404d8092 0x1d243a5805585d2 0x14401640619802 0x3a402682e900c2)) (q (w 0xb616f8c010092 0xa5411a81eb018d 0x13616b81b28093 0x5d45da80490e61) (w 0x2ed401587a280a3 0x13414a823505d2 0x5d4015c2e9176a 0x1b2c12b402d805a))) (q (q (w 0x39c52a87c9110a 0x5c17482d700be 0xb2026c5b5038a 0xb600680110002) (w 0x1363a1804d0e81 0xb7c02680550e81 0x1d0c01587430e7e 0x44000800d005a)) (q (w 0x8142ab8394801b 0xba406682d700be 0x1cc2016c2df002e 0x118c016804d85be) (w 0x15dc03580ae805b 0x18f4500839d01ba 0xb5c02986410c86 0x16d41748ab505be)))) (q (q (q (w 0x1c45498a0280a7 0x9fc2b68207095e 0xb7c10280530872 0x14e2da82e905ae) (w 0x37c074801f0dcd 0x135c016835900a6 0xbf40d9402d88c6 0x27cc01f8bb505d2)) (q (w 0x341788175005a 0x17a016c0010022 0x5c33f8557072a 0xda029c2d705d2) (w 0x14c3aa85a50076 0xba416b82df040a 0x17a201bc0bf007e 0xb5c02f863d14ca))) (q (q (w 0xb7c3aa801705d2 0x5e07180eb017e 0x10c17986630039 0x12a401d806d00fe) (w 0x762da85a5131a 0x7416f8051002d 0x70a00bc0bf006e 0x16200bc0170b16)) (q (w 0x5c2d2804f0056 0x4006802d017e 0x24024400d8022 0x1cb40558133052a) (w 0x22401881c505be 0x5e03182eb00ee 0x7ec07583a71345 0x15346208b0d03be))))))) (q (q (q (q (q (q (w 0x5a00ec1c506ee 0x5e00680110002 0x9a015c2df00b9 0xac3a2874705d6) (w 0x1b9a013c001001a 0xd643b0803905d6 0x9c006801108c6 0x1d0c00e87408057)) (q (w 0x40158011004e 0x16c20e80c8804f 0xeea015c20d0d72 0x1c40c982730ff2) (w 0xb5c28782630056 0x28342fa402b838a 0x85460a83110056 0xadc38c86dd0e5e))) (q (q (w 0xbac006873b05d2 0x5c01382df0e72 0x300416f87310022 0x132006c00105e2) (w 0x440068001003a 0x612e801102ea 0x256c42883311875 0x3623182ed010a)) (q (w 0x584008c45f0001 0xc4c0004017842e 0x47c000401d8436 0x2ddc3da80bc804f) (w 0x1e4c12a81210116 0x410d8465026a 0xcd2015c2df0e32 0x694232800d022a)))) (q (q (q (w 0x4234804b0002 0xe6c21e8446801b 0x3c4e686790746 0xa542c486310d46) (w 0xba400385b50476 0x1cc439a872b05ae 0xb7c006802b002e 0xac152821b05ea)) (q (w 0x4c08b4007853a 0x162c2e285dd1016 0x86c00081a508ca 0x7ca003c00705be) (w 0x3623289ef0662 0x5ba007c0350435 0x6ac193401790d2 0x3c00082eb017a))) (q (q (w 0x86c00382df0e76 0x52c0c2814e800f 0x3e4405400f8002 0x1c135402b8002) (w 0xc1419882c8800f 0xb617b83510246 0xf82018c2df00e5 0x4d41f981f907ce)) (q (w 0x1c1e280070002 0x27ac21e8a8a806b 0x21c19c83ca806f 0x92404a803709c2) (w 0x1ae42f9804507ea 0x4340878aa90e62 0x46358c150122 0x1b7416b82e9052a))))) (q (q (q (q (w 0x1ce439d800705d6 0xc439a872b006a 0xdca01bc2df0a22 0x1ae401cc3f500d2) (w 0x1ce401b802105b6 0x1b7439d872b006a 0x1c17580010e6a 0xd628882df0062)) (q (w 0x31ac0ce81010669 0xa9439a86dd0056 0xbac0008467052a 0xd616f803505d2) (w 0x1cec40480ed0e31 0x4d416f80350f26 0xf0404340358002 0xfd40348a4306da))) (q (q (w 0x409a84310332 0x169432086230c86 0x12a42de82e9111e 0xcd439540378042) (w 0x40401b803b8f22 0x2a3c0ce83d912de 0x169417486dd03be 0xa94000802b05d6)) (q (w 0x16f44478295174a 0xd416f80070952 0x26438c403f8a22 0x144400380350952) (w 0x4d416f803f0f26 0x30a435c40358002 0x114403c8149066e 0xbac36e819d023e)))) (q (q (q (w 0xb404d872b0096 0x1c000872d08b6 0xa9401a82df0a22 0x1cb40628718805b) (w 0x416f8035005a 0x77a01ac26b005b 0x31ac2d38aa9061e 0x2fa41b58069005e)) (q (w 0x28dc35c83f516ce 0x1cec14a858b05b6 0xba416f82eb0dba 0x300401a833d0002) (w 0xc1c0c4402f894e 0x1ce42f083c5055a 0xb7c39d84d7005e 0x300401a833d05d2))) (q (q (w 0x3092017c2d70942 0x190430985770042 0x10940f282d700fe 0x20ac50e85a90b5a) (w 0x20fc174802f0eda 0x300401a82df0e56 0x2541458250805f 0xa540f282490fb2)) (q (w 0x4040108922807f 0x1904155871b0aee 0xb5c14a800106fa 0xba419e803f034a) (w 0x1194015872b107e 0x1c16f8c010002 0xbe0b0802f0436 0xcd4080837f0f01)))))) (q (q (q (q (q (w 0x423382a5033a 0x13ec18781c90056 0xb7c60087310dba 0xbe017803505d6) (w 0x1c6405e81470001 0x2ddc040800e807f 0xbc01f40438002 0xb940a386e8805f)) (q (w 0xfe01680010e4a 0xba022c1470dc1 0xba425e402f85be 0x263439987190e56) (w 0x126017802d05be 0x1c6439582e90029 0x12400382df0e6a 0x18643244007805e))) (q (q (w 0xad452a810703ae 0xd41748a1d0b7a 0x12a42da85cd131a 0xbac600807f047a) (w 0x3200ac5b50952 0x4c08d85dd05da 0xb7c0d2802b066a 0x404b84670b8a)) (q (w 0xbc00380150436 0xb401f8732800f 0x112006c007054a 0xaec482872b05ca) (w 0xbc006801d0002 0x234c3cf400d800e 0x10c0c382df0952 0x7400082bb08ce)))) (q (q (q (w 0x584003802f001a 0x47c29d8522800f 0xac17586dd033a 0x1c000845b005a) (w 0x14ec000400d85be 0x3406080008027 0x5dc3d54015800e 0xb422d800f00ae)) (q (w 0x400681250576 0x1ba2003c015000e 0x1c36d86dd06ca 0x53407c800d85d6) (w 0x3e000800703fe 0x1cc16e819d00ed 0x7fc0a78435001e 0x47c4528001000e))) (q (q (w 0x674009400f8002 0x34000811901e6 0x20c61d80010f2a 0x4e000800f011a) (w 0x4cc039827d0d85 0x30ec3ca80130eca 0x16c049808d0106 0x2c21a8001001e)) (q (w 0x6740e6400f800e 0x7fc0008027001a 0xb74359400d800e 0x4e003800101a6) (w 0x1c740c180030d65 0x12840c381270026 0x26c0258ab30296 0x47c0038c010002))))) (q (q (q (q (w 0x291c1b740038002 0xcdc02d818709c6 0x11440a6814b0942 0x404d804b1566) (w 0x4001872b023e 0x3c006800703fe 0x85c22d84350062 0x3f412d40038002)) (q (w 0x1b72006c2a510e2 0x78c055812f01ca 0x714426803d03b2 0x300445287310e66) (w 0xcdc3d584a1000e 0x4001812508a2 0xb54073818a801f 0x5f41cf86dd05ce))) (q (q (w 0x11c01e81b71192 0xa9460089010e66 0x1eac2508125000e 0x3c39580030002) (w 0x34405400f85be 0xb7c00788b918a2 0xc09281351256 0x24ac006400f8002)) (q (w 0x6740a48c51008e 0x85a006c125026a 0x3e4000400f801e 0xc00680008027) (w 0x1eac25088d2801b 0x3403b818f0002 0x10d4039800b0eb6 0x1da001c003001e)))) (q (q (q (w 0x1cc001801305ba 0x422d8435001e 0xea001c1610022 0x3bc00c803716d2) (w 0xac36e8a1d033a 0xbac001893d0952 0x30040008135176a 0x2da419a400b800e)) (q (w 0x7fc00084670f7e 0xe4106400d800e 0x31ac55480210036 0x242c00482d703be) (w 0xba414a8731038a 0xac0ce800d0e56 0x2c00182df0002 0x1cac04f80071802))) (q (q (w 0x409a819d001a 0x2c00182df0056 0x1cc2004c0071802 0xb7c00486dd02fe) (w 0x8f40038c010006 0xa461a80bc8013 0x6940a5815116d2 0xb7c015800108ca)) (q (w 0x2410d800703fe 0x9417480228013 0x2e0038001026a 0x3619885610081) (w 0x30ea005c00b0005 0x21c407b81490106 0x3e43958791023a 0x3e0048001033a)))))))) (q (q (q (w 0x1fec5b3826703d9 0x1d419283b113f6 0x1ae4398884507ea 0xc0ba8009054a) (w 0x4616f800f000e 0x24c0a4800d0241 0x6a407c872b0f22 0x8a2006c0010012)) (q (w 0x28c148816f0066 0x4c0fe81a28027 0xb5c106822500b6 0x1cc400581c50e76) (w 0x5d407c80090e72 0x340d480b9000e 0xb7c000821b0022 0x16b4253829e8013))) (q (q (w 0x97c16b85090706 0x71402a854d06ee 0x1cc41f98003000e 0x1c0ba8009001e) (w 0xb7c36e821b05be 0x3e400f872a8007 0x1e16f80030002 0x126c0038363002d)) (w 0xc0d580f9186a 0xbac0ae82df0002 0xa 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h33 h44 h52 h58 h59 h62 h64 h79 h96 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508842 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z990,Z2042,Z3390⟩,⟨Z175,Z1202,Z2329,Z3706⟩,⟨Z512,(R Z1574 u15 15),Z2548,(R Z4034 u90 90)⟩,⟨(R u79 Z773 79),Z1868,Z2840,(R u79 Z773 79)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1057 21),Z2058,Z3472⟩,⟨Z286,(R u30 Z1305 30),Z2382,Z3817⟩,⟨Z546,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4056⟩,⟨(R u79 Z807 79),(R u37 Z1906 37),Z2909,(R u79 Z807 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3524⟩,⟨Z400,(R (R (R Z1446 u90 90) u96 96) u124 124),(R u79 Z2415 79),Z3913⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1775,(R u37 (R u21 Z2716 21) 37),(R Z4106 u114 114)⟩,⟨Z896,(R u37 Z1969 37),(R u62 (R u30 Z3178 30) 62),Z896⟩⟩,⟨⟨Z149,Z1180,Z2258,Z3644⟩,⟨Z460,(R u30 Z1514 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3949⟩,⟨Z671,Z1817,(R Z2802 u114 114),(R Z4147 u114 114)⟩,⟨Z945,Z2016,(R (R (R Z3316 u96 96) u124 124) u126 126),Z945⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1013 u28 28) u52 52) u148 148),Z2046,Z3418⟩,⟨Z179,Z1215,(R u62 Z2343 62),Z3749⟩,⟨Z521,Z1592,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4040 u90 90)⟩,⟨Z788,(R u37 Z1875 37),Z2856,Z788⟩⟩,⟨⟨(R u65 Z65 65),Z1076,(R u57 Z2083 57),Z3489⟩,⟨Z291,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3824⟩,⟨(R u79 Z551 79),Z1728,(R Z2643 u113 113),(R Z4066 u96 96)⟩,⟨Z814,(R u37 Z1911 37),(R u57 Z2924 57),Z814⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1141 21),Z2214,Z3598⟩,⟨Z404,(R u30 (R u21 Z1456 21) 30),Z2420,(R Z3925 u96 96)⟩,⟨Z613,(R Z1788 u33 33),(R u101 (R u85 Z2742 85) 101),Z4124⟩,⟨Z901,(R u37 Z1974 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z901⟩⟩,⟨⟨Z154,Z1189,Z2267,Z3661⟩,⟨Z471,(R u62 (R u30 Z1518 30) 62),Z2475,Z3954⟩,⟨Z719,Z1831,Z2813,Z4160⟩,⟨Z957,Z2022,Z3321,Z957⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1035,Z2050,Z3427⟩,⟨Z184,Z1224,(R Z2351 u42 42),Z3756⟩,⟨(R Z533 u15 15),(R u79 Z1598 79),Z2594,(R Z4044 u90 90)⟩,⟨Z794,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z794⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1083 21),(R u122 (R u106 Z2159 106) 122),Z3500⟩,⟨(R u79 Z334 79),(R Z1388 u89 89),(R Z2404 u15 15),Z3868⟩,⟨(R u79 Z557 79),(R u106 Z1753 106),Z2679,(R (R Z4071 u96 96) u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1935 101),(R u57 Z2928 57),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1154 u151 151),(R (R Z2220 u105 105) u123 123),Z3609⟩,⟨(R u1 Z414 1),(R u30 Z1503 30),(R u79 Z2426 79),Z3934⟩,⟨Z617,Z1799,Z2766,Z4129⟩,⟨Z921,(R u101 Z1987 101),(R (R Z3258 u123 123) u125 125),Z921⟩⟩,⟨⟨Z158,Z1193,(R u37 Z2281 37),Z3668⟩,⟨(R Z484 u42 42),Z1553,Z2483,(R Z3984 u90 90)⟩,⟨(R u79 Z751 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2824,(R u79 Z751 79)⟩,⟨Z969,Z2026,Z3326,Z969⟩⟩⟩,⟨⟨⟨Z35,Z1040,Z2054,Z3447⟩,⟨Z191,(R u57 Z1245 57),(R u106 Z2366 106),Z3773⟩,⟨Z542,Z1614,Z2613,(R Z4050 u96 96)⟩,⟨(R Z798 u15 15),(R u101 Z1895 101),Z2893,(R Z798 u15 15)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1105 85),Z2183,Z3517⟩,⟨Z353,(R (R Z1393 u89 89) u123 123),Z2411,(R Z3903 u96 96)⟩,⟨Z567,Z1770,(R (R Z2695 u114 114) u124 124),(R Z4075 u96 96)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u62 (R u57 Z3112 57) 62),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z139,(R u85 Z1166 85),(R u106 Z2251 106),Z3632⟩,⟨(R u65 Z434 65),(R u62 (R u30 Z1510 30) 62),Z2437,(R Z3944 u90 90)⟩,⟨(R u79 Z647 79),Z1809,(R u62 Z2771 62),Z4137⟩,⟨Z936,(R u101 Z1997 101),(R (R Z3263 u123 123) u125 125),Z936⟩⟩,⟨⟨Z162,Z1197,(R Z2299 u173 173),Z3691⟩,⟨(R u106 Z498 106),Z1560,Z2487,Z4004⟩,⟨(R u79 Z762 79),Z1857,Z2832,(R u79 Z762 79)⟩,⟨Z979,Z2031,Z3352,Z979⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z992,Z2043,Z3412⟩,⟨Z176,Z1203,(R u62 Z2332 62),Z3742⟩,⟨Z515,(R Z1577 u15 15),Z2551,(R (R Z4035 u90 90) u96 96)⟩,⟨(R u79 Z774 79),Z1869,Z2849,(R u79 Z774 79)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 (R Z1059 u5 5) 21),Z2061,Z3473⟩,⟨Z287,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3820⟩,⟨Z547,Z1712,Z2630,(R Z4057 u114 114)⟩,⟨(R u79 Z808 79),(R u37 Z1907 37),Z2910,(R u79 Z808 79)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3525⟩,⟨Z401,Z1447,Z2416,Z3917⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1782,(R u37 (R u21 Z2719 21) 37),Z4108⟩,⟨Z897,(R u37 Z1970 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z897⟩⟩,⟨⟨Z150,Z1182,(R u106 Z2260 106),Z3645⟩,⟨Z462,(R u62 (R u30 Z1515 30) 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3951⟩,⟨(R u30 Z674 30),Z1818,Z2806,Z4148⟩,⟨Z946,Z2017,Z3317,Z946⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1014 u28 28) u52 52) u148 148),Z2047,Z3420⟩,⟨Z181,Z1218,Z2344,Z3752⟩,⟨Z522,(R u79 Z1595 79),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4041 u90 90)⟩,⟨Z789,(R u37 Z1876 37),Z2859,Z789⟩⟩,⟨⟨(R u65 Z66 65),(R u30 (R u21 Z1078 21) 30),(R (R Z2086 u33 33) u42 42),Z3491⟩,⟨Z293,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3825⟩,⟨Z554,(R (R Z1734 u33 33) u42 42),(R (R Z2644 u113 113) u123 123),(R Z4067 u96 96)⟩,⟨Z816,(R u37 Z1913 37),(R u57 Z2925 57),Z816⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),(R (R Z2217 u105 105) u123 123),Z3604⟩,⟨Z405,(R u21 Z1461 21),(R u79 Z2421 79),Z3927⟩,⟨Z614,(R Z1791 u33 33),Z2753,(R Z4125 u114 114)⟩,⟨Z903,(R Z1983 u167 167),(R (R (R Z3233 u59 59) u64 64) u191 191),Z903⟩⟩,⟨⟨Z155,Z1190,(R Z2274 u124 124),Z3663⟩,⟨Z473,(R u62 (R u30 Z1519 30) 62),Z2476,Z3955⟩,⟨(R Z720 u94 94),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2814,Z4164⟩,⟨Z959,Z2023,Z3322,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1036,Z2051,Z3428⟩,⟨Z185,Z1227,(R u106 Z2356 106),Z3757⟩,⟨(R Z538 u15 15),(R u79 Z1599 79),Z2606,(R Z4045 u90 90)⟩,⟨Z795,(R u101 Z1889 101),(R (R Z2882 u52 52) u184 184),Z795⟩⟩,⟨⟨(R u65 Z71 65),(R u30 (R u21 Z1084 21) 30),(R u106 (R Z2165 u105 105) 106),Z3501⟩,⟨(R u79 Z335 79),(R (R Z1389 u89 89) u123 123),(R Z2406 u15 15),Z3896⟩,⟨Z558,(R u106 Z1756 106),Z2680,(R Z4072 u96 96)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),(R Z2221 u123 123),Z3610⟩,⟨(R u1 Z417 1),(R u62 (R u30 Z1504 30) 62),(R u79 Z2427 79),Z3936⟩,⟨(R (R Z639 u5 5) u15 15),Z1800,(R u62 Z2767 62),Z4132⟩,⟨(R (R Z931 u90 90) u114 114),(R u101 Z1988 101),(R (R Z3259 u123 123) u125 125),(R (R Z931 u90 90) u114 114)⟩⟩,⟨⟨Z159,Z1194,(R u37 Z2284 37),Z3670⟩,⟨(R u106 Z489 106),Z1554,Z2484,Z3986⟩,⟨(R u79 Z755 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2825,(R u79 Z755 79)⟩,⟨Z970,Z2028,Z3327,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1041,Z2055,Z3469⟩,⟨Z247,(R u57 Z1248 57),(R u106 Z2368 106),Z3774⟩,⟨(R u79 Z543 79),(R u30 Z1620 30),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4052⟩,⟨(R Z801 u15 15),(R u101 Z1898 101),Z2896,(R Z801 u15 15)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1106 85),Z2185,Z3519⟩,⟨(R Z377 u136 136),Z1428,(R u79 Z2412 79),Z3905⟩,⟨Z570,Z1771,(R (R Z2697 u114 114) u124 124),(R Z4078 u96 96)⟩,⟨Z883,(R u37 Z1959 37),(R u57 Z3117 57),Z883⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R u106 Z2253 106),Z3635⟩,⟨(R u65 Z443 65),(R u30 Z1511 30),Z2439,Z3945⟩,⟨(R u79 Z648 79),Z1811,Z2776,Z4140⟩,⟨Z941,(R u101 Z2000 101),Z3298,Z941⟩⟩,⟨⟨Z164,Z1198,(R u101 Z2304 101),Z3694⟩,⟨(R u106 Z500 106),Z1562,(R u57 Z2490 57),(R Z4017 u90 90)⟩,⟨(R u79 Z764 79),Z1865,Z2837,(R u79 Z764 79)⟩,⟨Z982,Z2033,Z3353,Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z995,Z2044,Z3415⟩,⟨Z177,Z1206,Z2333,Z3745⟩,⟨Z516,(R Z1579 u15 15),Z2560,(R Z4037 u90 90)⟩,⟨(R u79 Z775 79),Z1870,Z2850,(R u79 Z775 79)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1060 85),(R u57 Z2076 57),Z3475⟩,⟨Z288,Z1341,Z2385,Z3821⟩,⟨Z548,Z1724,(R (R Z2641 u113 113) u123 123),Z4058⟩,⟨(R u79 Z810 79),(R u37 Z1908 37),Z2911,(R u79 Z810 79)⟩⟩,⟨⟨(R Z113 u131 131),(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3545⟩,⟨Z402,(R u30 (R u21 Z1449 21) 30),(R u79 Z2417 79),Z3921⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1785,(R u37 (R u21 Z2720 21) 37),Z4110⟩,⟨Z898,(R u37 Z1971 37),Z3211,Z898⟩⟩,⟨⟨Z151,Z1187,(R u106 Z2262 106),Z3649⟩,⟨Z465,(R u62 (R u30 Z1516 30) 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3952⟩,⟨(R u30 Z683 30),Z1819,Z2811,Z4153⟩,⟨Z954,Z2018,Z3318,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1015 u28 28) u52 52) u148 148),Z2048,Z3422⟩,⟨Z182,Z1220,(R u62 Z2345 62),Z3754⟩,⟨Z528,(R u79 Z1596 79),(R (R Z2566 u58 58) u178 178),(R (R Z4042 u90 90) u114 114)⟩,⟨Z790,(R u37 Z1879 37),Z2875,Z790⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1080 21),(R u106 Z2154 106),Z3495⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3854⟩,⟨(R u79 Z555 79),(R (R Z1737 u33 33) u42 42),(R Z2645 u123 123),(R Z4069 u96 96)⟩,⟨Z818,(R u101 Z1932 101),(R u57 Z2926 57),Z818⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1143 21),(R Z2218 u105 105),Z3606⟩,⟨Z406,(R u85 Z1487 85),(R u79 Z2424 79),Z3931⟩,⟨Z615,Z1796,(R u62 Z2764 62),Z4126⟩,⟨Z904,(R u101 Z1985 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z904⟩⟩,⟨⟨Z156,Z1191,Z2276,Z3665⟩,⟨Z476,(R u62 (R u30 Z1520 30) 62),Z2478,Z3960⟩,⟨(R Z722 u94 94),(R (R Z1840 u44 44) u164 164),Z2815,(R Z722 u94 94)⟩,⟨Z962,Z2024,Z3323,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1038,Z2052,Z3443⟩,⟨Z186,(R u57 Z1239 57),Z2359,Z3765⟩,⟨(R u79 Z539 79),(R u30 Z1608 30),Z2607,(R Z4046 u90 90)⟩,⟨Z796,(R u101 Z1890 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z796⟩⟩,⟨⟨Z87,(R u30 (R u21 Z1085 21) 30),Z2170,Z3505⟩,⟨(R u79 Z343 79),(R (R Z1390 u89 89) u123 123),(R Z2408 u15 15),Z3899⟩,⟨Z565,(R Z1761 u114 114),Z2683,(R Z4073 u96 96)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R u62 (R u57 Z3106 57) 62),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),(R (R Z2222 u105 105) u123 123),Z3611⟩,⟨(R u1 Z421 1),(R u30 Z1506 30),(R u79 Z2428 79),Z3939⟩,⟨(R (R Z642 u5 5) u15 15),Z1801,(R u62 Z2768 62),(R Z4133 u114 114)⟩,⟨(R Z932 u114 114),(R u101 Z1995 101),(R (R Z3260 u123 123) u125 125),(R Z932 u114 114)⟩⟩,⟨⟨Z160,Z1195,(R u37 Z2287 37),Z3689⟩,⟨(R u106 Z492 106),Z1557,Z2485,(R Z3987 u96 96)⟩,⟨(R u79 Z759 79),Z1849,Z2829,(R u79 Z759 79)⟩,⟨Z971,Z2029,Z3328,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1046 21),Z2056,Z3470⟩,⟨(R Z272 u5 5),(R u57 Z1251 57),Z2370,Z3810⟩,⟨(R u79 Z544 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4053⟩,⟨(R u79 Z804 79),(R u101 (R Z1904 u69 69) 101),Z2903,(R u79 Z804 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),Z2188,Z3521⟩,⟨(R Z379 u136 136),(R (R (R Z1442 u90 90) u96 96) u124 124),Z2413,(R Z3910 u114 114)⟩,⟨Z576,Z1773,(R (R Z2699 u114 114) u124 124),Z4104⟩,⟨Z894,(R u37 Z1960 37),(R u57 Z3118 57),Z894⟩⟩,⟨⟨Z146,(R u85 Z1170 85),Z2254,Z3639⟩,⟨(R (R Z455 u89 89) u105 105),(R u30 Z1512 30),Z2444,(R Z3946 u96 96)⟩,⟨Z651,Z1813,Z2795,(R Z4142 u114 114)⟩,⟨Z943,Z2009,(R (R (R Z3312 u96 96) u124 124) u126 126),Z943⟩⟩,⟨⟨Z173,Z1199,(R u101 Z2317 101),Z3701⟩,⟨(R u106 Z503 106),Z1566,(R Z2511 u33 33),(R Z4019 u96 96)⟩,⟨(R u79 Z771 79),Z1866,Z2838,(R u79 Z771 79)⟩,⟨Z988,Z2034,Z3359,Z988⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R Z1011 u28 28) u52 52) u148 148),Z2045,Z3417⟩,⟨Z178,Z1214,(R u62 Z2339 62),Z3747⟩,⟨Z520,(R u79 Z1591 79),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4038 u90 90)⟩,⟨Z777,(R u37 Z1873 37),Z2855,Z777⟩⟩,⟨⟨(R u65 Z63 65),(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z3488⟩,⟨Z289,Z1358,Z2387,Z3823⟩,⟨(R u79 Z550 79),Z1725,(R (R Z2642 u113 113) u123 123),Z4064⟩,⟨(R u79 Z812 79),(R u37 Z1910 37),(R u57 Z2923 57),(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),Z2205,Z3560⟩,⟨Z403,(R u30 (R u21 Z1452 21) 30),(R u79 Z2418 79),(R Z3923 u90 90)⟩,⟨Z612,(R Z1787 u33 33),(R u101 (R u85 Z2736 85) 101),Z4113⟩,⟨Z899,(R u37 Z1972 37),Z3231,Z899⟩⟩,⟨⟨Z152,Z1188,(R u106 Z2264 106),Z3651⟩,⟨Z470,(R u30 Z1517 30),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3953 u114 114)⟩,⟨(R Z693 u142 142),Z1825,Z2812,Z4154⟩,⟨Z956,Z2019,Z3319,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1033,Z2049,Z3424⟩,⟨Z183,Z1221,(R u62 Z2349 62),Z3755⟩,⟨Z532,Z1597,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4043 u90 90)⟩,⟨Z793,(R u37 Z1885 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z793⟩⟩,⟨⟨(R u65 Z68 65),(R u30 (R u21 Z1081 21) 30),(R u122 (R u106 Z2157 106) 122),Z3496⟩,⟨(R u79 Z331 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z3866⟩,⟨(R u79 Z556 79),(R u106 Z1749 106),(R (R Z2646 u113 113) u123 123),(R Z4070 u96 96)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1933 101),(R u57 Z2927 57),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),(R (R Z2219 u105 105) u123 123),Z3608⟩,⟨(R u1 Z408 1),(R u30 Z1501 30),Z2425,(R Z3932 u114 114)⟩,⟨Z616,Z1797,Z2765,Z4127⟩,⟨Z906,(R u101 Z1986 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z906⟩⟩,⟨⟨Z157,Z1192,(R u37 Z2278 37),Z3666⟩,⟨(R Z481 u42 42),(R u30 Z1521 30),Z2482,(R Z3983 u90 90)⟩,⟨(R Z723 u94 94),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2823,(R Z723 u94 94)⟩,⟨Z968,Z2025,Z3325,Z968⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1039,Z2053,Z3446⟩,⟨Z187,(R u57 Z1242 57),(R u106 Z2362 106),Z3769⟩,⟨Z541,(R u30 Z1609 30),Z2610,(R Z4049 u90 90)⟩,⟨Z797,(R u101 Z1891 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z797⟩⟩,⟨⟨Z88,(R u85 Z1103 85),Z2181,Z3506⟩,⟨(R Z349 u69 69),(R (R Z1391 u89 89) u123 123),Z2409,(R Z3901 u90 90)⟩,⟨Z566,Z1765,Z2692,(R Z4074 u96 96)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1957,(R u62 (R u57 Z3111 57) 62),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1158 85),(R u106 Z2250 106),Z3613⟩,⟨(R Z429 u137 137),(R u62 (R u30 Z1507 30) 62),Z2435,Z3942⟩,⟨(R u79 Z645 79),Z1808,(R u62 Z2770 62),Z4135⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1996 101),(R Z3261 u125 125),(R (R Z934 u90 90) u114 114)⟩⟩,⟨⟨Z161,Z1196,(R u37 Z2290 37),Z3690⟩,⟨Z496,Z1558,Z2486,(R Z3988 u96 96)⟩,⟨(R u79 Z760 79),Z1850,Z2830,(R u79 Z760 79)⟩,⟨Z972,Z2030,Z3351,Z972⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1052 21),Z2057,Z3471⟩,⟨Z284,Z1256,(R u106 Z2373 106),Z3816⟩,⟨(R u79 Z545 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4055⟩,⟨(R u79 Z805 79),Z1905,Z2908,(R u79 Z805 79)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3522⟩,⟨Z382,(R (R (R Z1443 u90 90) u96 96) u124 124),Z2414,Z3912⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1774,(R u37 (R u21 Z2710 21) 37),Z4105⟩,⟨Z895,(R u37 Z1961 37),(R u62 (R u30 Z3167 30) 62),Z895⟩⟩,⟨⟨Z148,(R u85 Z1171 85),Z2256,Z3641⟩,⟨Z459,(R u62 (R u30 Z1513 30) 62),Z2450,Z3948⟩,⟨(R u79 Z657 79),Z1814,(R (R Z2801 u114 114) u126 126),(R Z4144 u114 114)⟩,⟨Z944,Z2011,(R (R (R Z3313 u96 96) u124 124) u126 126),Z944⟩⟩,⟨⟨Z174,Z1200,(R (R Z2325 u105 105) u125 125),Z3703⟩,⟨(R Z506 u90 90),Z1571,Z2547,(R Z4026 u114 114)⟩,⟨(R u79 Z772 79),Z1867,Z2839,(R u79 Z772 79)⟩,⟨Z989,Z2035,Z3380,Z989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
