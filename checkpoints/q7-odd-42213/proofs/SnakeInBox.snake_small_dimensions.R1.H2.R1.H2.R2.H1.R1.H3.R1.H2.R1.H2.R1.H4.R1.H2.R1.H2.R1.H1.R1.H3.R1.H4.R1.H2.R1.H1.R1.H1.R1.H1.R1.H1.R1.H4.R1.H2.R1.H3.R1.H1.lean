import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2687402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1736788) (lf 57349) (lf 57349)) (lf 96218610196615) (lf 5839167571) (lf 16577781975)) (node (lf 9887797121270329483268) (lf 11216124826914795126824) (lf 53332555767837) (lf 3326217)) (node (lf 117110136283269) (lf 103915996946589) (lf 9445746397716005126304) (lf 3195211)) (node (lf 88521223397525) (lf 1794255) (lf 1957999) (lf 3391869))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 11342749833) (lf 1531270608053633044) (lf 68726792364093)) (node (lf 82209907429028706310520840) (lf 12148170899) (lf 123709890863261) (lf 3375389)) (node (lf 87421443301523) (lf 12819316894) (lf 1099008066820260004) (lf 3408215)) (node (lf 8191210140627843104918) (lf 15906611405) (lf 7584211053) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 122609976631495) (lf 9335178535360133824700)) (node (lf 10403111059) (lf 170428463464470) (lf 6376087583) (lf 3522857)) (node (lf 1261021641035644936) (lf 1026937276964839556) (lf 1108012517094375590) (lf 3195235)) (node (lf 88521357631641) (lf 14966989007) (lf 1007699) (lf 138548666662936))) (node (node (lf 22541666164743) (lf 3154436111) (lf 14967087323) (lf 3162371)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 53332690051105) (lf 3424567)) (node (lf 87421711769747) (lf 1035945575865442438) (lf 68727060930661) (lf 3342703)) (node (lf 125905692598437) (lf 12396716465226540220432) (lf 1859795) (lf 123155906297886)))) (node (node (node (node (lf 1204357) (lf 1884262) (lf 1204357) (lf 1204357)) (lf 95668787273862) (lf 5839151123) (lf 17249018101)) (node (lf 112710479093893) (lf 97318390276241) (lf 68725718556701) (lf 3293455)) (node (lf 7822230220957885309060) (lf 851282596235411612) (lf 6913040483) (lf 3342667)) (node (lf 121508719730829) (lf 6241787981) (lf 7449927759) (lf 3539325))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 121510330671253) (lf 14020088513050138345532)) (node (lf 7674638247921714299016) (lf 11363464594523139899412) (lf 139103053717661) (lf 3490079)) (node (lf 118207768879239) (lf 55531042021381) (lf 1892455) (lf 3539287)) (node (lf 1318945) (lf 1695823) (lf 13577312605488510795824) (lf 138548129792016))) (node (node (lf 10134560903) (lf 15906250925) (lf 999917328870719638) (lf 210014909087806)) (node (lf 7748434236364146507923) (lf 16711590057) (lf 123710025195735) (lf 3260715)) (node (lf 10805780631) (lf 56630687883271) (lf 8121016421) (lf 3359079)) (node (lf 123705863954585) (lf 16040714439) (lf 1666398938913718322) (lf 117658213859356))) (node (node (lf 9740061023700435124228) (lf 7449468943) (lf 16846151899) (lf 3252619)) (node (lf 86321931657363) (lf 1548349) (lf 1585320401457348640) (lf 3178813)) (node (lf 120407194820755) (lf 14027366537) (lf 68726792429613) (lf 3391859)) (node (lf 125906229436549) (lf 132506252353743) (lf 16980582645) (lf 138549069316126)))) (node (node (node (node (lf 872488965) (lf 117661971955796) (lf 872488965) (lf 872488965)) (lf 2751782949) (lf 14295916691) (lf 8389615707)) (node (lf 87420906365063) (lf 1080961229026328744) (lf 123709890977949) (lf 3408153)) (node (lf 2080579607) (lf 1135011022027194524) (lf 1876069) (lf 3227987)) (node (lf 8117414157133615939724) (lf 7315497029) (lf 132507192058063) (lf 3441023))) (node (node (node (lf 13221798021) (lf 136354475212896) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 1098995421161226388) (lf 141304224653533)) (node (lf 1543675923) (lf 1387141674136010772) (lf 53332690034775) (lf 3326241)) (node (lf 963857191877664914) (lf 13758931077) (lf 56631493189671) (lf 3211615)) (node (lf 53328528793625) (lf 5436465167) (lf 141303419347153) (lf 1245208))) (node (node (lf 11208351879) (lf 15906349229) (lf 9076798001593970114710) (lf 141304224751857)) (node (lf 46730922074131) (lf 16644473000) (lf 123710025097375) (lf 3178801)) (node (lf 720660063086346376) (lf 13893165191) (lf 8121016361) (lf 3342697)) (node (lf 725166411895472272) (lf 8781650092566125265038) (lf 2007251) (lf 131951865233436))) (node (node (lf 11342520455) (lf 16040468655) (lf 9224371956933029675162) (lf 3350935)) (node (lf 117110136283283) (lf 68723570810925) (lf 123710025212065) (lf 3178821)) (node (lf 1286173) (lf 13289160840) (lf 132507057823917) (lf 3424633)) (node (lf 1368103) (lf 14027432081) (lf 16980549861) (lf 123156577386536)))) (node (node (node (node (lf 2483134469) (lf 131955623329876) (lf 2483134469) (lf 2483134469)) (lf 11879653543) (lf 981902380739747986) (lf 16980598971)) (node (lf 96217938911367) (lf 3557187603) (lf 123709890928845) (lf 3244315)) (node (lf 5838675991) (lf 516143) (lf 59930162274341) (lf 3424597)) (node (lf 86441664369572614550765582) (lf 15906513101) (lf 131957436235982) (lf 85771570872336))) (node (node (node (lf 1543577607) (lf 136354743648356) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 1540282755446358086) (lf 9445872513900345131228)) (node (lf 10134659219) (lf 12148056213) (lf 53332690001951) (lf 3162407)) (node (lf 1253401) (lf 125908377247941) (lf 131407143297191) (lf 3440993)) (node (lf 53328528777233) (lf 6375989263) (lf 1153054011731837104) (lf 125354526933016))) (node (node (lf 13356032135) (lf 3288719399) (lf 6376087635) (lf 141304157634800)) (node (lf 46731190542357) (lf 4228358203) (lf 1008928926708908190) (lf 3506485)) (node (lf 10404224882845128286226) (lf 127008023109831) (lf 8121098281) (lf 3162479)) (node (lf 29139809902597) (lf 62128917192781) (lf 2023603) (lf 98966650126366))) (node (node (lf 11342585993) (lf 12819226767) (lf 53332555816989) (lf 3547567)) (node (lf 117110136316053) (lf 11658900734477227884572) (lf 141302345474209) (lf 3227975)) (node (lf 85835946946058649289785356) (lf 745551) (lf 139104127590573) (lf 3539321)) (node (lf 3154436103) (lf 15101206673) (lf 16443547829) (lf 138549740404776))))) (node (node (node (node (node (lf 155653) (lf 1753174) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 6107603027) (lf 2039929)) (node (lf 86321394720901) (lf 97318524493969) (lf 68725987057741) (lf 3178765)) (node (lf 6641530511650192507012) (lf 139100905971885) (lf 1153045214564843680) (lf 3244363)) (node (lf 103914654638235) (lf 14631420108) (lf 7584211047) (lf 3416479))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 11879653513) (lf 12544200348022960848916) (lf 1711436586065690716)) (node (lf 97317584773257) (lf 12550824083) (lf 139103322218653) (lf 3440925)) (node (lf 118207768879251) (lf 12819218590) (lf 1062975421309026468) (lf 3424599)) (node (lf 8191210140627843104910) (lf 14832738445) (lf 62129856946257) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 122609976533143) (lf 9445872510601273245884)) (node (lf 12013723795) (lf 170427658059798) (lf 6376054863) (lf 3162411)) (node (lf 1261025489527685128) (lf 1630279) (lf 1108016365720617126) (lf 3228003)) (node (lf 88521357631633) (lf 16040730831) (lf 1007667) (lf 86871887822876))) (node (node (lf 13745036271621) (lf 7449468967) (lf 16846135515) (lf 3187075)) (node (lf 46731190509573) (lf 12685107355) (lf 53332555735073) (lf 3506487)) (node (lf 102815008792731) (lf 14027382981) (lf 68727060930637) (lf 3457393)) (node (lf 125906229469349) (lf 15101206735) (lf 1859763) (lf 125354929586206)))) (node (node (node (node (lf 1204359) (lf 1966192) (lf 1204359) (lf 1204359)) (lf 126455515504774) (lf 12470404365078758055954) (lf 140754200477940)) (node (lf 918828892453707908) (lf 132503030833321) (lf 105181121517887267174711324) (lf 3522833)) (node (lf 1237015) (lf 1135011022429913260) (lf 194620404039779) (lf 3457359)) (node (lf 6936696433977169445004) (lf 7315529805) (lf 7449927727) (lf 3359103))) (node (node (node (lf 13221601413) (lf 125359358771296) (lf 13221601413) (lf 13221601413)) (lf 163831125229612) (lf 1098999269653364932) (lf 14020088513050138345532)) (node (lf 7674638256168252850316) (lf 1387141674136125476) (lf 139103053652125) (lf 3522847)) (node (lf 118208171532435) (lf 1459221259950268420) (lf 7449927751) (lf 3391835)) (node (lf 18144022470681) (lf 5436465223) (lf 141303419363565) (lf 85772107743256))) (node (node (lf 11208302727) (lf 12684992677) (lf 1108007568553951382) (lf 210014908956734)) (node (lf 1220629) (lf 16711590041) (lf 123710025195679) (lf 3309867)) (node (lf 10268893321) (lf 1468229558850871302) (lf 6913040425) (lf 3178857)) (node (lf 123705863954577) (lf 13893165199) (lf 2023669) (lf 123155772080156))) (node (node (lf 9740061028098481635332) (lf 91277957943850287122137102) (lf 14967070875) (lf 3260675)) (node (lf 117108257235091) (lf 33539064504349) (lf 12986944728738600452128) (lf 3277117)) (node (lf 120409073901723) (lf 13960265924) (lf 13429734148748914294828) (lf 3252619)) (node (lf 810742502202318980) (lf 132505178595473) (lf 16712114405) (lf 1376296)))) (node (node (node (node (lf 1409359877) (lf 123159530176596) (lf 1409359877) (lf 1409359877)) (lf 2751782921) (lf 14698602707) (lf 1007707)) (node (lf 113809185431687) (lf 1466419) (lf 139103053766869) (lf 3424537)) (node (lf 47830836387863) (lf 1564735) (lf 59930162520133) (lf 3277139)) (node (lf 8117414157133615890572) (lf 5167947789) (lf 132507192058031) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 138553498501216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12483674284) (lf 9003002017000365523092) (lf 141304224653501)) (node (lf 5570207763) (lf 12148170901) (lf 6510338139) (lf 3178789)) (node (lf 963853893275631750) (lf 15369674949) (lf 61029808136231) (lf 3318163)) (node (lf 53328528793617) (lf 6375989319) (lf 141303419347121) (lf 116558433779736))) (node (node (lf 13355835527) (lf 15906218125) (lf 1794139) (lf 141304224751841)) (node (lf 29139004465171) (lf 16644472984) (lf 122610245099679) (lf 3375413)) (node (lf 17044376608787) (lf 15503909063) (lf 8121098341) (lf 3244397)) (node (lf 1008894837687255184) (lf 1712209) (lf 2056439) (lf 136349911810076))) (node (node (lf 9731907717) (lf 12819226791) (lf 1810525) (lf 3416479)) (node (lf 86321931657349) (lf 68723570810909) (lf 141302345490641) (lf 3227973)) (node (lf 33537319477275) (lf 13960265864) (lf 139104396091597) (lf 3449251)) (node (lf 3154452519) (lf 132506252353741) (lf 16980549845) (lf 125355600674856)))) (node (node (node (node (lf 2483200005) (lf 136353669906516) (lf 2483200005) (lf 2483200005)) (lf 11342766217) (lf 1744981) (lf 16846119099)) (node (lf 927837190414786694) (lf 483379) (lf 139103322218709) (lf 3277083)) (node (lf 5838659603) (lf 516127) (lf 13134568224772871192612) (lf 3490133)) (node (lf 88521357615255) (lf 14832738501) (lf 131957436039342) (lf 86871082516496))) (node (node (node (lf 2617319431) (lf 138553766936676) (lf 2617319431) (lf 2617319431)) (lf 3020201997) (lf 1540282755446358038) (lf 9445872513900345131196)) (node (lf 10403094675) (lf 9002857884217955877012) (lf 6510338127) (lf 3211559)) (node (lf 18143619768341) (lf 117111747289221) (lf 1108016365720846534) (lf 3490145)) (node (lf 53328528744465) (lf 7449731087) (lf 1085498367919390896) (lf 126454038577176))) (node (node (lf 7305658333200028598407) (lf 4228259887) (lf 6376087579) (lf 141304157634784)) (node (lf 29138736029701) (lf 4094124083) (lf 1008928926440472734) (lf 3522869)) (node (lf 10404368998033204142098) (lf 118211393151111) (lf 1621357445350457384) (lf 3211631)) (node (lf 55528894308389) (lf 53331750395921) (lf 2056419) (lf 1294366))) (node (node (lf 11342651529) (lf 16040583343) (lf 68725718605909) (lf 3383707)) (node (lf 99516339626117) (lf 103916399665309) (lf 1153045214564942032) (lf 3293511)) (node (lf 85837127537679366701088780) (lf 181425459019852) (lf 1080994217999302828) (lf 3187075)) (node (lf 6912598055) (lf 16174948497) (lf 16443416757) (lf 1474612))))) (node (node (node (node (node (lf 141838207991812) (lf 1835104) (lf 141838207991812) (lf 141838207991812)) (lf 127004935774343) (lf 5704933395) (lf 3080313)) (node (lf 95118293082253) (lf 132503030849705) (lf 68725987057693) (lf 3244301)) (node (lf 7822230220957885309074) (lf 139100905971869) (lf 1153045214430625952) (lf 3260747)) (node (lf 103914654638229) (lf 1679437) (lf 7584211023) (lf 3441021))) (node (node (node (lf 13221568645) (lf 131955757547606) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 1531274456545656852) (lf 1711436586065690684)) (node (lf 6493974569610265067656) (lf 102266662445202) (lf 139103053717709) (lf 3490077)) (node (lf 87421443301511) (lf 1613893) (lf 1099004218327990436) (lf 3473751)) (node (lf 8191210140627843072142) (lf 15906480269) (lf 62129856946225) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 135804653068439) (lf 7449862207)) (node (lf 12013756563) (lf 170428463366166) (lf 6376054815) (lf 3195179)) (node (lf 1261025489527668744) (lf 56630687948871) (lf 9076870067985174806694) (lf 3342691)) (node (lf 123705863954589) (lf 14027448463) (lf 811091) (lf 98966515908636))) (node (node (lf 22541666164741) (lf 4228243471) (lf 14832853147) (lf 3195139)) (node (lf 46732801187861) (lf 12819325083) (lf 1585320401457348688) (lf 3522871)) (node (lf 120407194837147) (lf 13356277897) (lf 68727060930605) (lf 3482023)) (node (lf 125905424130181) (lf 16174948559) (lf 1728691) (lf 126454441230366)))) (node (node (node (node (lf 9798992004) (lf 2031736) (lf 9798992004) (lf 9798992004)) (lf 1384489) (lf 14430150867) (lf 2056315)) (node (lf 9961448981879765196806) (lf 132503030833297) (lf 123709890978005) (lf 3490067)) (node (lf 1677910035) (lf 1135011022429913244) (lf 15504023779) (lf 3211601)) (node (lf 8117288054694580748428) (lf 5436448781) (lf 7449731119) (lf 3383707))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 990909030104334484) (lf 1711436585126035516)) (node (lf 7674638256168252850312) (lf 1387141674136125460) (lf 9298167940976811278492) (lf 3244321)) (node (lf 118208171532423) (lf 14295867589) (lf 7449927719) (lf 3440987)) (node (lf 53328528793629) (lf 6376005711) (lf 141303419363537) (lf 92369177608216))) (node (node (lf 13355786375) (lf 11611185293) (lf 1108003719927611542) (lf 210014103650366)) (node (lf 15944596496403) (lf 16711491737) (lf 123710025162959) (lf 3326251)) (node (lf 10805780629) (lf 14430101703) (lf 8121098343) (lf 3211625)) (node (lf 123705863938201) (lf 16040845519) (lf 2056437) (lf 125354795368476))) (node (node (lf 9731907719) (lf 11879702695) (lf 14698569883) (lf 3293443)) (node (lf 99516339626131) (lf 68723570860085) (lf 1585320401457250336) (lf 3350935)) (node (lf 837756402579759250) (lf 114362498449544) (lf 139104396091621) (lf 3375481)) (node (lf 1026915284316102788) (lf 15101206733) (lf 16712114389) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 125358553464916) (lf 2483101701) (lf 2483101701)) (lf 10920688686960707141640) (lf 14430134419) (lf 1007675)) (node (lf 96217938927759) (lf 434227) (lf 121510733455517) (lf 3490073)) (node (lf 1677910023) (lf 516155) (lf 7315693637) (lf 3375445)) (node (lf 34636831121435) (lf 14027432133) (lf 132507191861423) (lf 3539327))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 1098999269653250196) (lf 141304224522429)) (node (lf 1812127763) (lf 12685058213) (lf 53332690001999) (lf 3227941)) (node (lf 963857191877664902) (lf 14295801989) (lf 13208364209366475784230) (lf 3375457)) (node (lf 18143888220177) (lf 7449731143) (lf 132507057660081) (lf 117657945423896))) (node (node (lf 11208417415) (lf 8707709976289488437388) (lf 6376104027) (lf 141304224686305)) (node (lf 46732801122323) (lf 16644374680) (lf 122609976598687) (lf 3391797)) (node (lf 32437673631771) (lf 14430036103) (lf 7584129065) (lf 3309933)) (node (lf 1351717) (lf 62128917192783) (lf 2023651) (lf 138548935098396))) (node (node (lf 10268778629) (lf 11745419407) (lf 53332555817045) (lf 3449251)) (node (lf 117108525703317) (lf 68723570745373) (lf 141302345490593) (lf 3293509)) (node (lf 51131384569883) (lf 13960249480) (lf 139104396091565) (lf 3473785)) (node (lf 2751782919) (lf 132505178579089) (lf 16980549813) (lf 126455112319016)))) (node (node (node (node (lf 4630683653) (lf 138552693194836) (lf 4630683653) (lf 4630683653)) (lf 11879653541) (lf 1531274456545771588) (lf 138555311210682)) (node (lf 1187857) (lf 417811) (lf 123709890928797) (lf 3293467)) (node (lf 5838725143) (lf 4228243487) (lf 130307497435301) (lf 3539285)) (node (lf 7010483411371519295630) (lf 15906480325) (lf 131407076245678) (lf 1179664))) (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 1540278906820018198) (lf 9445872513900345000124)) (node (lf 12013707411) (lf 4228276247) (lf 6510338079) (lf 3227943)) (node (lf 10330320810210796666888) (lf 125907840311429) (lf 1108016365720846502) (lf 3514795)) (node (lf 10625473221738958618640) (lf 100949364644900102929432590) (lf 1153054011731607728) (lf 131951596797976))) (node (node (lf 1122313) (lf 7449485359) (lf 8255135771) (lf 141304157569248)) (node (lf 46730922074117) (lf 4228341787) (lf 1004422578034032798) (lf 3359031)) (node (lf 10404369013426501156891) (lf 127007486173319) (lf 1621361843396968488) (lf 3285391)) (node (lf 55528894275589) (lf 62128917192721) (lf 2056403) (lf 116558836432926))) (node (node (lf 6198790635083801870468) (lf 16040452239) (lf 53332555767885) (lf 3178761)) (node (lf 117108525670533) (lf 139100906021045) (lf 1013431976714698912) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 1695949) (lf 1135039063399170220) (lf 3219847)) (node (lf 6912532487) (lf 8855446076609906966672) (lf 16712130791) (lf 123157382692916))))) (node (node (node (node (node (lf 1106053) (lf 1867876) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 6107619411) (lf 17249018103)) (node (lf 112710479126669) (lf 132503030849681) (lf 68725718556749) (lf 3211535)) (node (lf 7822230218758660702340) (lf 139100905906333) (lf 1859683) (lf 3293515)) (node (lf 121506572181645) (lf 5436448837) (lf 7584210991) (lf 3506557))) (node (node (node (lf 10000375941) (lf 136353804124246) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 121510330785989) (lf 1711436586065559612)) (node (lf 7674566190327676371080) (lf 1482805) (lf 121510330736797) (lf 3522845)) (node (lf 118208171548823) (lf 55531042086981) (lf 1099008066820014244) (lf 3490135)) (node (lf 8191210140077751713934) (lf 8707854109071898083468) (lf 7584211025) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 138555109113976) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 1108007568553951430) (lf 210014909087838)) (node (lf 14161240211) (lf 12148088985) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 10268893333) (lf 47834057990151) (lf 7584145509) (lf 3391845)) (node (lf 88521357598865) (lf 14966972615) (lf 679987) (lf 1277980))) (node (node (lf 22541666230281) (lf 7449600047) (lf 14967070931) (lf 3227907)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 12986944728738600452128) (lf 3522875)) (node (lf 120407060603027) (lf 14027382921) (lf 68726792429645) (lf 3359091)) (node (lf 125906229502117) (lf 14027448465) (lf 9224480056518695862450) (lf 136350046027806)))) (node (node (node (node (lf 1089541) (lf 2064508) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 14698586323) (lf 1024123)) (node (lf 9961593105864873598982) (lf 132503030800529) (lf 139103322218715) (lf 3375385)) (node (lf 47830433718291) (lf 1135011022429847708) (lf 15436906723) (lf 3293521)) (node (lf 8117414157133615939732) (lf 6241755205) (lf 13503521126143398363182) (lf 3408255))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 1098999269653364884) (lf 141304224768221)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 1826911) (lf 3293473)) (node (lf 711652314142883974) (lf 15369609413) (lf 6912794663) (lf 3277149)) (node (lf 18144022437905) (lf 7449747535) (lf 141303419363505) (lf 98966247473176))) (node (node (lf 10134610055) (lf 15906218149) (lf 1108007568553853078) (lf 1720442135247568958)) (node (lf 29138736029715) (lf 12080971928) (lf 123710025162911) (lf 3457327)) (node (lf 10268876937) (lf 15503843527) (lf 7584145449) (lf 3228009)) (node (lf 123705863938193) (lf 16040714383) (lf 2007267) (lf 126454307012636))) (node (node (lf 10268778631) (lf 11879702671) (lf 16846119067) (lf 3326211)) (node (lf 117108525670547) (lf 33538661785629) (lf 1585320401323032608) (lf 3547567)) (node (lf 981886983818403986) (lf 114362498449544) (lf 132507057823949) (lf 3408249)) (node (lf 1026919682631049348) (lf 16174948557) (lf 16712114357) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 11342766245) (lf 14698569875) (lf 16980599003)) (node (lf 113810124972175) (lf 3959857203) (lf 139103053766813) (lf 3522841)) (node (lf 47830433718279) (lf 4228341791) (lf 6778560549) (lf 3391829)) (node (lf 86441664369572614550798358) (lf 14832771277) (lf 131407143362735) (lf 83572547584016))) (node (node (node (lf 1006706695) (lf 131956697071716) (lf 1006706695) (lf 1006706695)) (lf 4094042157) (lf 1761367) (lf 139104127525053)) (node (lf 82814444134824463330082835) (lf 12685058197) (lf 6510338135) (lf 3309861)) (node (lf 963857191810515078) (lf 15369543813) (lf 127008828350631) (lf 3408225)) (node (lf 53328528777241) (lf 5302181903) (lf 1153054011731837136) (lf 123155503644696))) (node (node (lf 13355901063) (lf 1433647) (lf 6241869907) (lf 141303956250849)) (node (lf 29139004497941) (lf 1531963) (lf 1008928926708973774) (lf 3424565)) (node (lf 50029859676187) (lf 15503777927) (lf 8120999977) (lf 3342701)) (node (lf 29140078370853) (lf 53331750412305) (lf 2023635) (lf 92369580261406))) (node (node (lf 11342520453) (lf 16040452263) (lf 68725987057755) (lf 3514795)) (node (lf 117108257235077) (lf 11658617006051033448476) (lf 141302345474257) (lf 3162439)) (node (lf 51131384602653) (lf 745549) (lf 139104127590605) (lf 3506553)) (node (lf 6912548903) (lf 16175079633) (lf 16443547861) (lf 131952670539816)))) (node (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 1531274456545771540) (lf 2072701)) (node (lf 44531361882121) (lf 12550840499) (lf 139103322218701) (lf 3326235)) (node (lf 5838659591) (lf 12819316910) (lf 1099008066820260036) (lf 3359063)) (node (lf 8191075032088930599054) (lf 13758931085) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 4094009357) (lf 1540282755446259734) (lf 9445872513899808129212)) (node (lf 14161191059) (lf 170428463464486) (lf 6376087639) (lf 3309863)) (node (lf 1261025489527685140) (lf 125908377182341) (lf 1071983720075411622) (lf 3539297)) (node (lf 10625756950164884652048) (lf 14027448519) (lf 1153054011597390000) (lf 136349643374616))) (node (node (lf 13745036271623) (lf 4228243495) (lf 104576584825608357357961242) (lf 141303889133792)) (node (lf 46732801155093) (lf 8254873627) (lf 1843297) (lf 3408183)) (node (lf 10404369013426501148690) (lf 127008023044231) (lf 1941613) (lf 3309935)) (node (lf 10773348923201055662084) (lf 12396716473473078771788) (lf 2056371) (lf 117658348077086))) (node (node (lf 24740957921293) (lf 1450033) (lf 68725987057749) (lf 3211529)) (node (lf 117110136348821) (lf 139100906021021) (lf 1153045214564941984) (lf 3162443)) (node (lf 85837127663781805736230924) (lf 1794253) (lf 1135037413527748780) (lf 3375485)) (node (lf 10847144907794660253702) (lf 1728595) (lf 16712130775) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21261a284b50871 0x1a4e34987730e71 0x37c23f813f09d2 0x2136307864a9097) (w 0x100421d484f8636 0x188c2e0841c90a3 0x21562e0864a90a7 0x215e03780750019)) (q (w 0x10fa3a3c7830e8d 0x2166347867b0e3e 0x18fe32185cd0c7d 0x190e14a80df0559) (w 0x1b7242dc78d0e3d 0x217e347885d8f1a 0x218614a813f0582 0x12f4427486381be))) (q (q (w 0x219e3c1878090cb 0x21ae31188698e6e 0x159c241886d89d2 0x184032800490df) (w 0x148c2e7852680cb 0xc640f982be8a47 0x1acc36381df0456 0x198433386630cd2)) (q (w 0x9f404d4527800a 0x17642f1853c90e3 0x21d608c813e90e7 0x5b243bc5830c91) (w 0x1a3a0c0c1810176 0x170c160487990b6 0x1e44371887b8c96 0x1c8c39386750cee)))) (q (q (q (w 0x21fe2e3843a90fb 0xbc440c0ef0019 0x10b2441c42b085e 0x10ba216c4350ba2) (w 0xa5416044358bba 0x107a443c11d110b 0x1e343c548898802 0x131443e843a9117)) (q (w 0x113a446c401023a 0xd34224c4490bae 0xcd4218444f899a 0xab2448c101111f) (w 0xb343f5489381ae 0x201244bc80d112b 0x226e40788998ca6 0x1db244ec2c70fd5))) (q (q (w 0x227e302878b0f1a 0x228638f878d0e29 0x228e36b87730d45 0x1c02154c2a902fe) (w 0xfdc27d48a58efa 0x22a63c68734914f 0x22b627688ab8f16 0x1d9e33d87670b91)) (q (w 0x182a457c5e90c15 0x1e2c32548b18bda 0x1dcc36b478b8cf6 0x22d639b84ea9167) (w 0x1c5a45bc85d0da5 0x22ee39b88b98f06 0x22f633a87710c09 0x1cea454c8a90e3d))))) (q (q (q (q (w 0xb7c0af473b8e7a 0xd4c22642df88ba 0x22fe44b87b088bb 0xeec460c60f0c8d) (w 0x23163b987189187 0x231e0bf84230d46 0x1c6c33b86d9055d 0x232e267844a9193)) (q (w 0x10e4466c5c10c8d 0x23463bd86e8919f 0x1c5c339873709dd 0x1ce645e873891a7) (w 0x1ec245ec7830e6d 0xcb421548d5913a 0x23661aa844891af 0x236e339876f0c09))) (q (q (w 0x152441548dd8e2e 0x23861fb837291bf 0x1b52471c1c10339 0xa5415788db91b6) (w 0x99413082be91cb 0x239e196842c84c3 0xaba474c3f70a09 0x15b431f48eb852a)) (q (w 0x1a9633b86a491db 0x23be2f485f31035 0x1c1a44ec89d0ff5 0x8ac1bd86cb0e66) (w 0x23ce078800c91e3 0xede1db83bb119d 0x1b321ddc3550019 0x1dba366c22b0ce2)))) (q (q (q (w 0x10ba467c6d50f06 0x17d431e48f5881a 0x12dc27648f7860a 0x23ee0e0815091f3) (w 0x23f625485f3085d 0x23fe24a84a70705 0x24061b8839506e5 0x18f2481c7830da9)) (q (w 0x15cc31f49058ba2 0x1cf436c49078956 0x232421049098e36 0x242e1aa844c9193) (w 0xcb425380ef0859 0x243e39e871a921b 0x1f82488c1cd1009 0x1dc2489c1cd0382))) (q (q (w 0x22e43b749158ee6 0x100448bc6050842 0x246e26784489233 0x192a3a4c78d0e91) (w 0x185c238491d8b86 0x24862e38420923f 0x1672365c6cb0455 0xe742db49238792)) (q (w 0x11841cd8382924b 0x140c28283c7124f 0x105c0b384709253 0x24ae2c0864c82cf) (w 0x1e12496c8550875 0x189c156892f9166 0x24c606b848505e6 0x24c2441c8ff1105)))))) (q (q (q (q (q (w 0x24ce14a89318c1e 0x189a49ac7730f09 0x4044794937925e 0x24e6242862691e7) (w 0xaea49dc3a10705 0xe5c18783750046 0x34196842d094a 0x179420784110706)) (q (w 0x24f623185e6861f 0xcb400683830542 0xc3c218842f066a 0x129c473430f91e6) (w 0x103c4a0c383127f 0xdd41cb842c9287 0x10441c18857065a 0x16ec32e4945881e))) (q (q (w 0xd8c1c184930afe 0x10c4217832d0666 0x3ac0064945928a 0x25144a4c0f7128f) (w 0x252e3078626928b 0xdd24a6c1b909d5 0x18924a7c3d300ba 0x249c21749518c1e)) (q (w 0x1872493c9490862 0x112a4a9c23108d2 0x135a4aac40d124e 0x6940ce83c708d6) (w 0x179c317842e833b 0x1641a789448c5f 0xccc29249458a72 0x186e30d85e692af)))) (q (q (q (w 0xc3c44180ff1285 0xc3e104822d0462 0xbcc24289370555 0x12dc21c48838c1e) (w 0x256633d871f1287 0xc3e2f682c9061d 0x324adc5c70559 0x112c017895d8172)) (q (w 0x118c234842b085e 0x22943ad495f881a 0x1c8a452c58f06f6 0x10e44b0c7910ee6) (w 0x1e443b986e092c7 0x259632582bf0dc3 0x15f24b3c76b0ccd 0x25a628f8525049e))) (q (q (w 0x25ae17e83030465 0xdec00289670e05 0x21ae43584e492cf 0x25a2434c8690c4d) (w 0xa54155496d867e 0x25c63b5870292df 0x11c24acc9590e29 0x147a4b9c165092e)) (q (w 0x15dc29049758aee 0x25e614a82be92ef 0x25ee17f83070465 0x6940cf82e5063d) (w 0xc7e338866e85cb 0x147a337c2a10191 0x1c9a338c41d064a 0x25fe371897d8e7a))))) (q (q (q (q (w 0x179a4c0c0c10265 0x183c311446d88da 0x1204072841e9307 0x261e2fe860a930b) (w 0x183c25e831b12c9 0x22f645e86d49313 0x182a4c5c8bb09d1 0x100421c498d8bd6)) (q (w 0x21a643484e8931f 0x9262de82490b6d 0x15fa454c8a909d1 0x8224c8c5b70492) (w 0xb0a4c9c26d0432 0xa5421f899592fe 0x6743ed49978232 0x266626f81a90362))) (q (q (w 0x1a5a4cbc9970ff5 0x155440c46978cf2 0x266e1ee84ec9033 0x1fea4cec3531005) (w 0x23143c2499f8592 0xc9431184251343 0x268e29085250abe 0x1c6c31385c1083d)) (q (w 0x1b6433a86770f0a 0x1b1c11546d78dae 0x1433386690d8f 0x19a433380048e37) (w 0x269e1748642934b 0x171c33a8719083d 0x1b5c31382ad0f0a 0x26a62f5851e8e33)))) (q (q (q (w 0x25662008959083d 0x15fa4d5c3d30b6d 0x26b62dc85bd0732 0x1f7a4d7c0670285) (w 0x1d824d8c4b7097a 0xe4431149b38d9a 0x26de0658424936b 0x1b92360c6790d81)) (q (w 0x80c11946e58cf2 0x26ee06f88ea9373 0xab233cc6790db5 0x1b6e2e186d78dae) (w 0x26f631189a1083d 0x26fe20f85c10c45 0x8ca4e0c70306f5 0xc063e3830105f6))) (q (q (w 0x1d8a4e1c5c10c4d 0x1e0c34847638eca 0x37c15749c58daa 0x44418d8862938f) (w 0x31606282a49393 0x14824e5c1b11391 0x44416249cd8af2 0x27460db87c6939f)) (q (w 0x274e162885f0285 0x124eac8b90d21 0x1fa2330c6630cc2 0xc6c4e746639396) (w 0x19cc38b841e939f 0x275e24089588e2f 0x1b4a4ecc481083d 0xd0c4a149db90b6))))))) (q (q (q (q (q (q (w 0x277e200894293bb 0x13a24f0c48109d1 0x265421e49e3836e 0x279e2aa884493cb) (w 0x27a623f80df12b1 0x27ae20f89d5027d 0x163c17b88d10eb1 0xb6413383af0b46)) (q (w 0x188c42686470482 0x1dfc3c884e50c4e 0x1c8c33d86750e6a 0x25644a180d90e3e) (w 0x14a41a1860f096e 0xd0c4f4840108fe 0x1ec41a9880f1006 0x19cc3c0894a8eb3))) (q (q (w 0x252e192841c91a3 0x19ec39a85a709c9 0xb0c2e186470e3e 0x19dc37181f10232) (w 0x19d43c884b70e4e 0xd0c20089430e46 0x26644c0818e8b4f 0x5040a180cb0352)) (q (w 0x1fac333827500ca 0x1c0c16486690412 0x11d43e3837b060a 0x169c239848108fa) (w 0x170c14e86470b0a 0x46443e82c30626 0x1ec402c81f1132e 0x1a3c25b86511016)))) (q (q (q (w 0x19d43c8871f0cf6 0x1c9c33b86e30e46 0xd4c40184011286 0x201a032c3430eb2) (w 0x19430545a78aaa 0x1962fe87590bd2 0x261a333c2950585 0x19440046698bd2)) (q (w 0x19d602e814280cb 0x265a33bc4b71339 0x7c41a988030686 0xc3a33bc7b10cee) (w 0x14dc02c85fd069e 0x1492032c0650cee 0x12dc274430f867e 0x1c0e06d81448cef))) (q (q (w 0x19ee33d86dd0585 0x189a36ec161031d 0x1e043acc2ad0b86 0x10b2339c6730daa) (w 0x11a426b46d5867e 0x5840644781878e 0x19de39a867692b3 0x1d62314c60f0c51)) (q (w 0x1fea3c3c7870db2 0x265e03289818596 0x179a4ccc0e513ad 0x206440a44198832) (w 0x223618d888c9033 0x6724ebc165031d 0x42c08e87db0382 0x1b8c4c282c30f8e))))) (q (q (q (q (w 0x1c9c3c6873d0e2a 0xa5420089df0e3e 0x9cc4a288031002 0x264c104822d04ea) (w 0x7c41a9860b059a 0x137c02c83430bfa 0x2612393c99700ca 0x234e200848111a6)) (q (w 0x31e0b780c70bcd 0x1fe411689ad13cd 0x16416689930412 0x17ac41d80650a72) (w 0x1c9c30487270bd2 0xbcc07286d68e4f 0x279e14a89888daf 0x5ba4f4c5610c45))) (q (q (w 0x200c2258413082a 0x9cc0d281a70382 0xb34104823104ea 0x12dc3ed816f80b2) (w 0x27b603285fd095e 0x31436b88e30f8d 0x11044a985e70526 0x9d413987db02de)) (q (w 0x16416682090462 0x200c23f82a70c3e 0x99c4d9858e82df 0x9042d182ed075e) (w 0x189c2728647109a 0x1dfc39a87910c46 0x1c7c391878d0ee6 0x110623f860f13be)))) (q (q (q (w 0x17f429489ed02de 0x182403285370686 0x1874063416f8e4e 0x31c237846c818f) (w 0x69406281c1018f 0x8c413a8273034e 0x16416682090fb6 0x255440040c5854e)) (q (w 0x119c4938800834f 0x137c02c81a709ae 0xb3410441a7878e 0x17f40d380c488db) (w 0x182430f80650a6e 0x112a062c16f0e4e 0x8b44a2416f881a 0x16416689930412))) (q (q (w 0x69e304806509be 0x31c0b2861d0831 0x49c09081a3054a 0x8c413a82730fb6) (w 0x187c16681490412 0x12dc22040c7854e 0x17f40d380c684e7 0x1c9c032853700b2)) (q (w 0x822063c0c50c12 0x179c15282cd0462 0x135c26d84670242 0x16422183c70f02) (w 0x14dc2fe80c5018e 0x1824153806509be 0x1c9c0f889e6818b 0xbc431240c5818a)))))) (q (q (q (q (q (w 0xb8c18540c78aca 0x106613a809a834f 0x10e2220c2f30f8d 0x3144cb44438b82) (w 0xc341178310818b 0x19402c846c861b 0x17ac4d688188623 0x1fb4458861f0c16)) (q (w 0x9cc3fd446d9162 0xd0c29482cb133a 0x8b4136820308da 0x14e403280c50622) (w 0xab2032c7270bfa 0x217c09f40c5916e 0x11b626784fc8623 0x1c62237c9a10839))) (q (q (w 0x222226dc2f30912 0x14e606c85378912 0x191a304c0950159 0x122420f461d8b06) (w 0x5540ab88f08daf 0x17f4286854082ab 0x1c7e266844682af 0x1c8e20984c9088d)) (q (w 0x1c9e42888a1083d 0x23c23b9c3c90b35 0x213a3c0c5890b16 0x1584312478d898a) (w 0x20a426287e88f23 0x189c49a87709033 0x20a642d876c8ee3 0x14ea42fc96110a1)))) (q (q (q (w 0x15b431d48a18b02 0x131442f878c91c7 0x1342a0485f823a 0x24d607c8430924f) (w 0x16f24a2c5fb081a 0xe94045495387ee 0xc7e18f800492ab 0x15024b0c4c90891)) (q (w 0x267628689978c02 0x26862ac8557106d 0xf424f6c35706e5 0x2c09849ef812e) (w 0x126c2174131826a 0x15bc197851e826b 0x22861a188a093e3 0x39436b49f38c8e))) (q (q (w 0x27de286853a93eb 0x1aaa393c4010e4d 0xd5c47046ab8dde 0xdec4b886f293f3) (w 0x4743f446f38656 0xa412681ec92e3 0x21c61e7887093f7 0x22c220cc0510831)) (q (w 0x17c44bb49fd8bfe 0x255e2fb895692ef 0xc3a4e6c5f11399 0x17ec49a430f8bee) (w 0x136e07284da926b 0x25b21dbc4c3076d 0x17cc317496d8bee 0x19b633680048c5f))))) (q (q (q (q (w 0x12332c6650009 0x1a3405b40058cd6 0x19ae361822a816f 0x8aa346c6c50455) (w 0x1b3c135422b8d92 0xb8637382e084d7 0xdea361c6ff06f5 0x1c141bd46c58e02)) (q (w 0x1b3e383837a8d93 0xef21bdc70906f5 0x1c4420543bd8e16 0x102e389840a8dcf) (w 0x117a37fc72b08bd 0x1d0c285445f8e5a 0x1c163a2850a8e03 0x1722285c7410a15))) (q (q (w 0x1e0c37f45c98ed2 0x17263c185c88dff 0xef2135c76504d5 0x1cf434a43bd8eca) (w 0x1aa639e86a88d2b 0x1a9a05bc73d016d 0x1bbc34546a78dde 0xb8637782e08d17)) (q (w 0x1bda35cc77b0d71 0x1dec33546ef8ef6 0x1b0e3bd86c28cd7 0x1a32332c77d0cc9) (w 0x1df4362468d8efa 0x142e3be850a8d8b 0x1af235ac76b0d69 0x1dac37c46bd8ed6)))) (q (q (q (w 0x1be63b5874e8def 0x1c02373c76b0dcd 0x1d7400247018ed6 0x8ae3ae822a800b) (w 0x1a22364c75d0d91 0x1ccc34e46898e66 0x1abe39986ae8d3b 0x1bea37ac7330de9)) (q (w 0x1ccc38746fb8e66 0x19b6399866c8e0f 0x1a7a367c7330d9d 0x1bb4340469f8dda) (w 0x1ac637686b08d03 0x27e2376c5d312bd 0xcd4006470980de 0x10b4387c4110e17))) (q (q (w 0x1c462f9849b085e 0xfdc389c33306e9 0x1cb601181ec8e57 0x1cce1fb833706e9) (w 0x1e5439ec6e50581 0xa5418d878d0e83 0x94431e4743823a 0xc6c44347458af6)) (q (w 0x20ec2a988448e9f 0x15242a9883c8ebb 0x1d163a286388ecb 0x1da6202840312cd) (w 0x5143b5c9d50849 0x1b6e36d87188ef7 0xdea38cc10d1349 0x19023bec3d507b2)))))))) (q (q (q (q (q (q (q (w 0x21c15d857b0bbe 0x1e0e0c989fb010a 0x104c4b9478d8bea 0x322443c61709a6) (w 0xa844afc4150256 0x10924b9c0ed02c2 0xa7416043918722 0x10724ffc10d13ab)) (q (w 0x12cc2744a0188ea 0x15ea502c4751407 0x171c1604a078742 0x282e30c863c9413) (w 0x1f1a501c4791405 0x10ba506c79d0386 0x17d42548a0f81fe 0x12f43264a11881a))) (q (q (w 0xd441b64a138636 0x285e25288d6942b 0x135450cc4d30705 0x28762e182be9437) (w 0x287e0418073015d 0x192a1ecc3d909dd 0x45438c4317862e 0x28861a987ce8e33)) (q (w 0x2362511c1110581 0x222c43d48d9825a 0x289639f87350dca 0xbda513c60f0f21) (w 0x283c3e342f78dd2 0x242a507c40d0bf6 0x1354224490b825a 0x28ae43389829453)))) (q (q (q (w 0x260a448c5fb1121 0x9743244a2d8ac2 0x3643e3425d84b6 0x96450e825c945f) (w 0xd4c223425984b6 0x9dc4b5425b8c02 0x1094193876884bb 0x1a5c3bc4a1d883e)) (q (w 0x265e1a989969463 0x1cbc06880cd0915 0x3364e086c9134a 0x122e15d85df0c79) (w 0x2002397c6150c95 0x17d42454a0f941e 0x28ce1a9853a8917 0x12ec27683af0c8d))) (q (q (w 0x1cec25e84e8946b 0x103422e4a378eee 0x28ee10782c29473 0x192251ec695027d) (w 0x287c1a04a3f8c2a 0x1b3c3aa856a9483 0x83409c82d49487 0x16042af89aa948b)) (q (w 0x291e201841c9357 0x96a524c6190c81 0x16043234a4b881a 0x293e1a98372949b) (w 0xf94528c3ef0705 0x2196370886494a7 0x186431d4a55939e 0x29661d684e894af))))) (q (q (q (q (w 0x1b3a52dc60f10d1 0x270252ec4bb0966 0x280252fc4bb0966 0xc144834a018806) (w 0x1a5409e4a618ca2 0x13a2532c6e314c7 0xf6c2774a6788fe 0x1a4c2764a6988fa)) (q (w 0x29b6307886a94d7 0x62a537c34d0705 0x1b2a0c5c2bb13f6 0x15a41d883e10e0e) (w 0x188c275829b0ace 0x219c39d82c10332 0x1e3c3c986e50d56 0x295442781f30f2a))) (q (q (w 0xc6c08884bd0c1e 0x11cc23f8a0e8763 0x201c2cf880f0762 0xf8652287db0ca2) (w 0xcb4275c4950705 0x1f5407f843111ea 0x202a355c40d0bde 0xf861f087078b4e)) (q (w 0x201c40784850761 0x1f6c383859f0ca2 0x22421d8ca4507c2 0xcc41ba43e1881a) (w 0x111a507c3f113f7 0x29ba538c34d09aa 0x5bc226846b065a 0x3c409580c90862)))) (q (q (q (w 0xaea539c40d0542 0x1b41b94a75853e 0xd341f3837294ef 0x1e342558a798706) (w 0x1e36182807301f6 0x29ee480834106e1 0x1cfc2774a7d80da 0x2a06095800c94ff)) (q (w 0xf840064a83889a 0x29ce2f785ff14e6 0x29ca541c5ff1505 0x29ce2ff840d1216) (w 0x1e72542c9010705 0x111c2698a8500e6 0x1cc1b94a8594e2 0x9dc1044a8787f6))) (q (q (w 0x1e8a544c5410a76 0x2a1c3d08a890a96 0x8340068a850bc2 0xc0453a8232950b) (w 0xdd404a828d0062 0x3ec04180a7015e 0x1f1c50683fb00e6 0x2a2e0068a758f3a)) (q (w 0x11343e6854b1441 0x2a2c20a812b12e6 0x1e32510c4df0cba 0x15543d0478d910e) (w 0x28343c647a18f4a 0x283a3c6c79d0f8e 0x15543e847a580e6 0x8343c6800c941f)))))) (q (q (q (q (q (w 0x25cc50787cc9517 0x17bc51086511516 0xfec1b94a0f8bfe 0x2a2e3ce8a2180da) (w 0x2a2c53d806d0f41 0x2a0a3d0c00706aa 0x17fc5428009082a 0x29441ba4a838f42)) (q (w 0x514212805d064a 0x1cfc39b86971172 0x112c25784d309d2 0xe0a542c4150256) (w 0x12bc2258a8b8826 0x1cdc09f84e90216 0x109438e88b90d2e 0x1cc3d28375064a))) (q (q (w 0x2a14006879d07f6 0xd34400848101b2 0x2a0e3d085ff1506 0x202a542c8bb0849) (w 0x2a0c3834a8d8aaa 0xec453987a1141e 0x24041fe43b1948a 0xf9426c47a186e6)) (q (w 0x283e223837308c2 0x1f8a275c4eb0f9d 0x13ac0fb854b14aa 0x283c1a9834d0d56) (w 0x1f421888f5065a 0x83426f813911e6 0x103404e85ff0bde 0x3fc3e344eb87c2)))) (q (q (q (w 0x11340248a0f11ea 0x17bc26f84eb06aa 0x179a275c40d0bfe 0xd4c37686ab8a1e) (w 0x23d41968a0f095a 0x3415080f10862 0x17fc2f784df00fa 0x1bb60b883e1081a)) (q (w 0x150c15984690d55 0xf942d688f509b2 0x12402a8373141e 0x1bb41aa8447089a) (w 0x137c09c865109d6 0x2742ff85ef041a 0xf041b944eb881a 0x18ba355c4470f42))) (q (q (w 0x3415080f10a1e 0xf8403e86ab06a6 0x124355462f881a 0x19743178355089a) (w 0x137c09c840d09d6 0x13ae04e85ff041a 0xdaa317c07d14f5 0xf94355c373004a)) (q (w 0x1134224841309b2 0x1bb63178009025e 0x203c40481f714a9 0xdaa3d0c3530fb6) (w 0xdf41f28a0f8682 0x1134224841309b2 0x1bb40038a7b0092 0x137c09c86510f42))))) (q (q (q (q (w 0x1c1c04e85ff041a 0x13ae1d88a4509d6 0x286c1c18413088d 0x18bc35583e507de) (w 0x18be04e820d0272 0x201c376c54b1011 0x178402585410f43 0x18bc003890b14f6)) (q (w 0x18bc1a987a08c5f 0x13ac53987070bfe 0x10c21d8ca450762 0x22ec20f44eb81e2) (w 0xec4305462f89d2 0xec652285ff0bde 0x191a539c4150019 0x2a0e27488ab9156))) (q (q (w 0x2a1e5438a210019 0x28443c68a7d0019 0x25cc3ce8a870cba 0x29d43c6865c9423) (w 0x182c5088355001a 0x1f6c4b985ff0bde 0x6dc10684df13a2 0x29141d881bb0362)) (q (w 0xadc21743b19006 0x182c2e985d70c7a 0xf0c2cd478d8bde 0x1b5e06c86d69423) (w 0x15ac19586f50ea9 0x107c120801d0deb 0x159c19388528eab 0x13ba429c8671172)))) (q (q (q (w 0x7f41614a5994b2 0x1b2c363866d0e32 0x244041800c94eb 0x109253ec0ad015e) (w 0x1dda543c32901ba 0xccc0f64a8f8e76 0x2a4e1f185029523 0x9e404d4a9589a2)) (q (w 0xc8a13cc1a1033e 0x22a190c3210462 0x91c01383a3030e 0xd82013c0a7015a) (w 0x17b42184187878e 0xc8e32a8638848f 0x18e21d1c49b0859 0x243c2114a978ada))) (q (q (w 0x232e09388ca8847 0x148a493c04b124d 0x216c21d4a998ade 0x13b254dc4e90e6a) (w 0x154c3fb4a8f951e 0x1bc0064a9d8fe6 0x2a4619a8a90953f 0xcae33086f10655)) (q (w 0x1bc62b881e70a41 0x19629d80650a79 0x26a2550c50d0a41 0x10342264aa38a1a) (w 0x2a9e548842c954b 0x2aa62fe850d00c9 0xdaa555c5850c8d 0x10342154aad86a6))))))) (q (q (q (q (q (q (w 0x2ac6199842a955f 0x65a559c3f70b7d 0x101c54d4ab582ea 0x1922258c4770962) (w 0x140a55bc60f113e 0x116420f4ab987ee 0x46421e445588aa 0x20a641486049577)) (q (w 0x1db255ec8dd0839 0xb0455fc60510ba 0x17ac28685e69583 0x2b1614a82ac9587) (w 0x28f61568a3d0db1 0x10ba563c60f0b91 0x17b4564c42b005e 0x1dae3b5813e9597))) (q (q (w 0x2b3606c81b70902 0x4fa567c1b709dd 0x2b4e0db8ad181ae 0x2b5606c84810849) (w 0xab256bc5811551 0x2b1c3b74ad99212 0x1db43024ac78c0a 0x3f419a842c95b7)) (q (w 0x2b7e1fc84fc95bb 0x14ea563c295158d 0x18045194ae1869e 0xb42571c50d1467) (w 0x1dba572c15100f6 0xccc21848d191a2 0x2ba63bb860495cf 0x10f251bca370c09)))) (q (q (q (w 0x18042264aeb9052 0x2bbe12781ea95db 0x181222ec60108b9 0xd4c1b848d191a2) (w 0x283e3558a0e95e3 0x2bce55983f70ae6 0x1ca248bc0d9122d 0x14344ab473d8e7a)) (q (w 0x2bde199852295eb 0x54257cc5f30269 0x17fc3054afb8216 0x112c1e3844c95fb) (w 0x2c062ff844a95ff 0x1d9e3b386d30559 0x2c0e2f486530c15 0x4d2582c2951445))) (q (q (w 0xe6c2184b078bd2 0xd4c4804b09885e 0x2c3614a85c89617 0x2c12587c5fd1319) (w 0x15c2254b058636 0xe742bd4b11888e 0xd6e1ad84489627 0x2c562ff840d1621)) (q (w 0x2a2a58bc6a90dc5 0x240422684490782 0x12c02a85ff06e6 0x2c6609684509517) (w 0x2c6e2ff86570c15 0x113258ec56d0a41 0x28441b94b1f80aa 0x18f415b81349643))))) (q (q (q (q (w 0x17a430585d30bae 0x175c30541358936 0x17dc5734b07960e 0x285e2f98a1695cf) (w 0x6ec4cd4b23881a 0x2b062e18ac09337 0xdd2592c2f30559 0x1bc0a84b2787ca)) (q (w 0x24162ee89049653 0xdc2595c4d511b1 0x17c454b4b2d86ae 0x65c58b82c0952f) (w 0x2c5e26788d8832f 0x2cbe1af82051339 0x2132592c2951649 0xfb427e489f913e))) (q (q (w 0x2ba634a8ae89663 0xccc2164b338286 0x10442174b3581f2 0x295e2b68a56966f) (w 0x15f21adc12906b5 0x10445734b3984a6 0x2cf628685249677 0x247a59fc4d109f9)) (q (w 0x17c4471491f8992 0x646043819091c7 0x136a5a0c11114c9 0x105422e4b438c1e) (w 0x2a245458540968b 0x1932545c3530bfe 0x143454548ad915a 0x17b407a88f4968f)))) (q (q (q (w 0xfd404380ae9693 0x2d36286851e9697 0xccc1b54b4f8666 0x2d4e1a683e516a3) (w 0x16e25aac1d50a45 0xf041b64b578b2a 0x2d66094844900de 0x2aba07cc0f911e9)) (q (w 0x104c2254b5b8666 0x2d7e2f0851e96bb 0x17842928aef0a3d 0xfdc1ba4aef8ba2) (w 0x2d8e0758b3a96c3 0x2d9628681e50a49 0xfdc5b3c07b06e9 0x2dae1bf84d896d3))) (q (q (w 0x7aa5b6c4730c81 0x46445f4b6f849a 0x1aac1ce834096e3 0x21fc1614b7386d6) (w 0x112c1af8a7296eb 0x166a539c6010892 0xd144ef4b7784e2 0x2bae2008aea93bf)) (q (w 0xdd41e4804d06c1 0x180451c4b7986d6 0xc5418c88f09473 0x2df647b87fa96f7) (w 0x2dfe06c80df0f8e 0x21b623f860f10d9 0x92c018c03103d5 0x1f1a5c0c5211352)))))) (q (q (q (q (q (w 0xf9c4f74b83860a 0x2e163078a8293df 0x2926119897b1491 0x2e1e06a80e7063d) (w 0x2e2620880f10cdd 0x247e2478413123d 0xf8c5c5c3ed0705 0x46443f82c0971b)) (q (w 0xa925c7c85b10ba 0x1c72152c0bd0566 0x17dc5ad42b38dca 0x23ee09288fa96b7) (w 0x24e630782f31271 0x235a5c8c2f10c4d 0x8f43164b938932 0x219c48182f10556))) (q (q (w 0x8b4118830a8c5b 0xb0c022843c8617 0x1de43b686e510b6 0xeac1a54b95823e) (w 0x18145188144972f 0x2e66574813e9463 0x26725cdc4af0875 0x233421d499d86a6)) (q (w 0x26564ca843a919b 0x2b9a5cec1e71399 0x17844ab4b9f881a 0x1b26364840a9743) (w 0x191a5d1c6e10c91 0x22225d2c60f096e 0x6d40a2488988fe 0x8141ab8540974f)))) (q (q (q (w 0x2eae1cc851e9753 0xd042f8856d0c81 0x11cc0c9802b073e 0xae20d8325083a) (w 0x13921ecc47d07b1 0x12a431e4bad896e 0x2ec603d8150975f 0x250a5d9c3c10a09)) (q (w 0x2ed651a83ab0b82 0xdc25dbc3251545 0x11fc36d4bb98686 0x2d160918b448db7) (w 0x2eee2b983f30b7d 0x23d21d2c3a51671 0x10345804b398bda 0x3e62fd80f89603))) (q (q (w 0x2ac2032c5fd00c9 0x17c452b4ab18bee 0x2b0e2fe8ac294af 0x4d2429c48710a5) (w 0x70c53e41358ca6 0x2bce32a8af294fb 0x41608280090211 0x42629f85d50a85)) (q (w 0x14fe2a885571069 0x150e23a847d06f5 0x16fa0eec1dd055d 0x1c9a146c575051a) (w 0x1925dec7b10232 0x125c40483830b22 0x178c16188f703ee 0x298432882930bbe))))) (q (q (q (q (w 0xdbc124872c8bbf 0x9261f2834f0b22 0x1cb630b849711ed 0x174c5dfc651115d) (w 0x2ef25e0c65111ee 0x200423982cb096e 0x2f0425188050952 0x238c2ed8520977b)) (q (w 0xae45de83b10ada 0x1fac18285e90196 0x201416587b10592 0x2ef63288bc10946) (w 0x17a45e1cafd1005 0x174c3054bc58ca2 0xc1432885e911c6 0x194412486ec978f))) (q (q (w 0x107419288070fd6 0x22e42ef82bb178e 0x214439487210dca 0x2f1425b84010232) (w 0x1fac18285e9177a 0x11cc16587b10592 0x128c40284a91002 0x1cb453083831782)) (q (w 0xe7431f42498ca2 0x217442d8b748bbf 0x7b431b82ba94c3 0xf2414685b715ce) (w 0x19c06583730f3a 0x1a3c0a1813f00ba 0x20241f281f714c2 0x17642fe83831122)))) (q (q (q (w 0x182c25284930bae 0x27442f487eb0f1a 0x4d440284b70492 0x1ec44fe88030232) (w 0x1412033c2c90ca2 0x1e74402847307f2 0x6a40da89d1083e 0x1c8434b88b9027e)) (q (w 0x10043e380d90e52 0x6a43bd41358232 0x140c239805d064a 0xfdc27d837306d6) (w 0xd0c25784b7100a 0x36409a8abb10a2 0x46420082490f8e 0x1ec403388010ca2))) (q (q (w 0xb2c32885e91786 0x4fc43c885080cf 0xb6416d82be826b 0x92608c814083db) (w 0xa362ba83030c7d 0xcac1bd847b0839 0x26d420e4303863e 0x15d643388b9090e)) (q (w 0x474262831b1259 0x1e6c0dc87c28ef7 0x6b40d987988f1b 0x2ecc27f41b38f1a) (w 0x1e6e2e08aaa8f1b 0x1812205c4590815 0x13422447718ee2 0x4ac53948798092))))))))) (q (q (q (q (q (q (q (q (w 0x1c8a555c009099e 0xb125d9c60106a6 0x191a5dec31b023a 0x19225e0c613097e) (w 0x1bf41a54bc39582 0x2f2646e841e978f 0x2f2e25f84c311e1 0x2f363a285790c71)) (q (w 0xe26276838909d1 0xdc25dfc5ff177d 0x1afc0ff4bcf866a 0x2bd44114bd18cda) (w 0x90c2dd4bd39042 0x198433e4bd5849e 0x19b435b467d80d2 0x46409a46b783be))) (q (q (w 0x2f665d1897897af 0x2f6e0fd858b0632 0x2f761fb856d0b7d 0xaba2efc39b0bbd) (w 0x6d43e14bdf83b6 0x26e40844be1835e 0xab400d86b697c7 0x98c4bc46b78556)) (q (w 0x11ec5bd88f1156e 0x2f9617882ed090e 0x2f9e11682310611 0x240c24480e50eb1) (w 0x3dc216475990ce 0x841b64be9866a 0xb025f5c335085a 0x4225f6c2950232)))) (q (q (q (w 0x1bdc1a54bef8686 0x7dc4bc46f79382 0x21de307887697e3 0x192442684c10f01) (w 0x160c5d18bec97e7 0x37c0a04ba38c1e 0x2fde34b814097eb 0x29825fcc56511e1)) (q (w 0x46421f4bfb8232 0x2f1e18f8bc697fb 0x2ffe16185c71575 0xc629080310a3d) (w 0x10ea600c4090b91 0x1541044c038236 0xbc05d800c980b 0x259e1d68966805f))) (q (q (w 0x1b94445891d057d 0x2aea15fc7790eda 0x1de437281191412 0x2b2248ec76d10b6) (w 0x282624d85f3081a 0x288210ec21d0a41 0xc7c37e4c0786aa 0x184423d86229813)) (q (w 0x2c7e02c8b1e9817 0xac223bc4770f01 0x21fc3a04c0d83aa 0x187243fc87d0e83) (w 0x76c155496392c6 0x30463708876981f 0x304e06d80cf14e9 0x2ff260ac7190d8d))))) (q (q (q (q (w 0xa5c1554bfd896e 0x12ec2c48646982f 0x23d62f988f49833 0x306e36381f51349) (w 0x43e0878117063d 0x239260ec60f0c39 0x12144f14c1f81be 0xf401d8bfe93c7)) (q (w 0xb740ae4bff8232 0x7fc34686ba82bb 0x3086200857485bb 0xb1236ac0fd0da9) (w 0x47c4d24c2383e2 0x309e029819e984b 0x2692614c1ef0449 0x30245cb4c2b81ce))) (q (q (w 0x30b608f831e9813 0x130c21c83b51181 0xf2c0488360985f 0x10e2618c36f015a) (w 0x18443b84c33972e 0x12841c14c3588f6 0x57405b4c378922 0x27fc14e81b5035e)) (q (w 0x1a7c340831f00d2 0xe3c1948bff06f6 0x108443a824908aa 0x100455d83b3083e) (w 0x191a034c11910a2 0x1a06320815d8c1a 0x1bca34fc4c30d89 0x10f40a083b3002e)))) (q (q (q (w 0x10841c7885108aa 0x1baa61cc401083e 0xdaa375c2f90456 0x24ac0844c3b87ee) (w 0x30f61da86f69257 0xdea18bc615062d 0x193432583b50c26 0x1cbe18a872e987f)) (q (w 0x310630a82d90c95 0x2702621c1cd11d1 0x148a622c48708f6 0xbb460b4c478ada) (w 0x10841c7832a982f 0x9940474c49883e 0x9962e18622811f 0x1f0a625c4a31885))) (q (q (w 0x19544024c4d8392 0xa60148b6e989f 0x2ae205bc11b016d 0x1ec43e388051222) (w 0x31461e485b696df 0x2752629c5db0a3d 0x15e40f549d58236 0xbde33582f698ab)) (q (w 0xe0a5b7cb6f1015 0xa545ca4c57952a 0x148262dcb8718b3 0x316a62ec1e10ae2) (w 0x20c0194c5b8802 0x1edc06f87fc98bf 0x318603d88e08ffb 0x2ee60858bb90879)))))) (q (q (q (q (q (w 0x244e4898c4d0f95 0x17e4626c1e31679 0x319602f814298c7 0x319e142828b0465) (w 0x46461c4c69844a 0x7043ed406980d2 0x31b60e287da98d7 0x282637c1cd0f8d)) (q (w 0xdba11ac23b046a 0xf4c192834300f6 0x125e24b83828477 0x266100809900b5) (w 0x7fa100c6110dfd 0x216c03446ff84be 0x1ddc37286971172 0x31c63bc876f0eda))) (q (q (w 0xc7e06880dd063d 0xaaa639c5870c91 0x19544074c75847a 0x354073871a98ef) (w 0x15b42f88c5298f3 0x8e40ef4c53952e 0x8fc11b80a098f7 0x8fc11a82aa847f)) (q (w 0xc5427686c7037a 0x30fc1d583b70632 0x263c14a847d0a86 0x244c5d842358d5a) (w 0xede07280cb0f62 0xca4c7c7730a79 0x90417b4c3f874a 0x31fe0f089cc98fb)))) (q (q (q (w 0x320609081250019 0xe0a641c5930a79 0x25f461c4c8589a2 0x1b7c37188b90d2a) (w 0x322632a8a96990f 0x1ca2645c045178d 0x1740a04bf797ee 0x323e0d88a9a991b)) (q (w 0x323a5fcc56317f1 0x15c6134c8f8972 0x19261318648984f 0x148a4e9c05d13a5) (w 0x320a648c56f065e 0xe0a641c2331372 0xd82649c48f093e 0x32561b88375077e))) (q (q (w 0x2fb264bc5810211 0x148a64cc119190e 0xcdc61f81e5066e 0x243c61c4c3f83ca) (w 0x1b4c36c885b0d2a 0x326e08c86431873 0x32762e585d50a49 0x214416183b31915)) (q (w 0x41a64fc401087a 0x328605c8133000e 0x328e243847b11e1 0x32960dd83dd09dd) (w 0x261424081b71315 0x31844948b689317 0x30cc2724ca787ee 0x107c45d84e49867))))) (q (q (q (q (w 0x32a61f985049177 0x2aca655c3ef0b7d 0x27143214b7396e6 0x1c5e2398716995b) (w 0x1c9a64dc0df1935 0x32c608c8caf896e 0x325a659c2e90f21 0x7c2104cb58686)) (q (w 0x240c45c82af1892 0xc23e86f29893 0x22e46248421083e 0x32e604b80ac996f) (w 0x32ee14482830465 0x279239ec73d10a1 0x2c7265ec1fd0692 0x32262f88c890bb6))) (q (q (w 0x2ad265fc2e90325 0x319c5ab4ab582ee 0x1baa5abc2ff12f6 0x330e16c8cc18472) (w 0x331624081b713d5 0x30c2469c3dd11a5 0xc9459e4c3180f2 0x2eec1a04cc783aa)) (q (w 0xdac1108223163a 0x33261fb88e10d56 0x125a665c68f027d 0x1e040ae44978956) (w 0x26ec17482390c7a 0x25f433c87930c86 0x11cc23a847d0e52 0x1cf4393843b062a)))) (q (q (q (w 0xa5406f8401096e 0x18f433c89a68f03 0x1c9c21d84730e52 0x2a524d3c0df0802) (w 0x123c4f583830352 0x21d224fc473093e 0x18f40d482e9195a 0x13143ed849f09fe)) (q (w 0x182c2e989a7095e 0x127e06f85e90802 0x27924d3c11f1979 0x14f429d81f10686) (w 0xf341e782e4995b 0x6740ab4cbd8b2e 0x166c13b827b04fa 0x9ee08e87d8833b))) (q (q (w 0x32f41e186ab1901 0x25623ecc34f0212 0x14ec00685e30bc2 0x54465e806f00ea) (w 0x1f640f889950216 0x22400647d9869e 0x5840ab838306ae 0x63c0c9827702ca)) (q (w 0x1f663ec84970b36 0x1c9c544810b1651 0x3944cc84810686 0x12dc20087d90f8e) (w 0x1f66554850d052a 0x7043ce88d30f8d 0x6720e0c1a9038e 0x18cc551419d997a))))))) (q (q (q (q (q (q (w 0x51c64087d9066e 0x6ec4d741c7833a 0x44c0d881348fb3 0x1e4c0ae863c8227) (w 0x2144393897d08e6 0x5765fb8850826b 0x234e262831b0e79 0x192089c4b90225)) (q (w 0x5840c549598b02 0x1cc036800d0542 0xc941e9834f06de 0x107427287db0352) (w 0x11cc24b8c8f1536 0x1f1c06585e90802 0x1c8445c80d91706 0x12dc428885b0e6a))) (q (q (w 0x151c40449998a22 0xf242a049999332 0x26545bf81f1092e 0x160432385c30c1a) (w 0x1f1c200850d1552 0x20224d7c4b701b2 0x16042c185db00ca 0x2e0c239813511ee)) (q (w 0x12dc66287270f8e 0x19c40585e90802 0x191c56b8808826b 0x21444be87930c3a) (w 0xf54066461d896e 0x13b41ec8a0500c2 0x37420081431536 0x216c39a87290d2e)))) (q (q (q (w 0x1e0a030c4b710a2 0x202c2f488071332 0x2e0c3e380cb00ce 0x2edc20e43d581b2) (w 0xe0a1ecc4730c62 0x58c0b282330b2e 0x64c0c78087010a 0xf6644c8aa907b2)) (q (w 0x170c40481f71329 0x10041ea861d07b2 0x22343ed8b830f8e 0x214439088b90352) (w 0x1840dd879d096e 0x202c06580d90232 0x226430f87eb00ce 0xd3c2c8810880c3))) (q (q (w 0x1f6c0e081c687ab 0x15544038aa9111a 0x202c26f84370fd6 0x22520e0c2cd0ca2) (w 0x202c0e088090a9e 0x1fec3d888af0ca2 0x10820e0c7b10596 0x19e445c89bb0a2e)) (q (w 0x46442887290e42 0x71e25b80df0802 0x1e7445c8ca107b1 0x6ec1748721033a) (w 0x2f5c64d88510352 0x137c21b841b0232 0x44c3ed82a70272 0x71c4038aa901be))))) (q (q (q (q (w 0x100425b898b0f8e 0x70440488af0ca2 0x1a34343808c833b 0x26ec65b8239077a) (w 0x14bc390872508ea 0x6ec27182d903f6 0x1cf442887271872 0x2f5c64d89a7132a)) (q (w 0x12dc20082950232 0x160c0e080df0226 0x22bc328880b0a8e 0x26bc09a408d833a) (w 0x2144403897d0f26 0xb243f581190aaa 0x44e033880b096e 0x84c30e85c31329))) (q (q (w 0x1842aa815d100e 0x202c25b84010fd6 0x44c164811900ce 0x70404687fb1012) (w 0x153c16487ea80c3 0x1fec033880b00c2 0x22643054061811a 0x22fa030c5e900c2)) (q (w 0x238a046c6030a96 0x153c405856d1702 0x181c45f82cd0596 0x17542e985e90c06) (w 0x202404688070f62 0x2012046c0610bfa 0x44e3fd849f0f02 0x153c16780671015)))) (q (q (q (w 0xb240894067841a 0x17a430380670fd6 0x46409c85fd1012 0x16f2030c061011a) (w 0x47446940678b22 0x47c0fa8994811b 0x23614a808c8227 0x149209ac26d0211)) (q (w 0x5762f8851f18aa 0x67619b81e90a49 0x1bf20e0c0550a81 0x100420f8c33170e) (w 0xef646e898484db 0x2a721ecc5f11639 0x3034292449f9342 0x138e3bc83250cf2))) (q (q (w 0x181e41785531055 0x1ef230ec5570f71 0x1c963d686878ab2 0x2c407180431811) (w 0x107c4a1885109ca 0x1ddc45c885b0e76 0x12dc200876f0eda 0x20f2058c6050902)) (q (w 0x2d92071c7f50ab2 0x20a4428473d866e 0xab40ba80b68f03 0x1004072841f1892) (w 0x13920bac8b9052a 0x153c45f47838e6e 0x11cc2ed86709053 0x17c42b688ed11c6)))))) (q (q (q (q (q (w 0x22be2a388388ce3 0x190a3c0c1190f01 0x2462469c9bb18f6 0x234a476c8e50a2e) (w 0x31c430248f78d66 0x138e28684e29317 0xc943b7871718a5 0x1c5e20089190c0a)) (q (w 0x216c34a890f00d1 0x190c36986d910ba 0x1e0425b87fc80d3 0x20d23fec1391316) (w 0x1a241ac8370a9a 0x16441c1406981be 0x177c47185b90c2e 0xc428f824b0486))) (q (q (w 0x17c42b6850d0a42 0x1544403880b1012 0x177e10685570ab2 0x19fc035c06b0469) (w 0x1cec33289a504da 0x1a2c45c885b1116 0x1ddc62c8c5b0cf2 0x18143bc876f0eda)) (q (w 0x1f1c6258805096e 0x100407280e701aa 0x1fec04687b10bbe 0x329a11ac061101a) (w 0x23b2136c8050392 0x201c2a48999846a 0x18143b788b90ce2 0x18440687fb0802)))) (q (q (q (w 0x19fc0358c328ce3 0x19944d286fd096e 0x39c06a8c5b076e 0x19e42008c59011a) (w 0x222c42d87790d16 0x18143bb873b0eda 0x246466388e480d7 0x5d4640806b0cff)) (q (w 0x1ddc62c873d0cf2 0x20242f887790ede 0x154c2a688070c0a 0x2343ed86711016) (w 0x177c3f587fb0802 0x19c63d88061101a 0x1fec33880df1315 0x19c6030880d0bbe))) (q (q (w 0x202c2a489990ff5 0x1a4030880d0aa6 0x18440685df0ff6 0x314a034c67105d2) (w 0x216c4ef85431296 0x316c5ab84971172 0x1f1c3b7876d046a 0x9b41de86050e2e)) (q (w 0x1fec200808d0fb6 0x18440685df0fd6 0x201c2b687b10ce2 0x1ac156423580d2) (w 0x3164640867902ea 0x1f6c3bc876f0eee 0x100404682950c0a 0x1cf43d887eb101a))))) (q (q (q (q (w 0x8d4405854d1012 0x20342ef87eb0ff6 0x17c433882e900c2 0x20320bac069100e) (w 0x202211ac0610e2e 0x1534302891909c6 0x5d406f82351016 0x1fec03488070be2)) (q (w 0x19c41748061101a 0x5d6197897480d3 0x16441ea82190b79 0x1cb4483838307ca) (w 0x19a10cc0d90f8e 0x15cc2df406787ca 0x319c033838307de 0x2f22033c6170c32))) (q (q (w 0x86431e84730802 0x202403385f511aa 0x1a42ab87eb0a92 0x2012033c061101a) (w 0x164c14289530162 0x1a4033896b1706 0x152440485570fd6 0x16da033c061101a)) (q (w 0x8cc1c1859307ca 0x15b44718a570c2e 0x16e41b181348433 0x8644b585930b6e) (w 0x14345ce851f065e 0x15b42fa85511012 0x9741b48c68826b 0xbf414285b90b7e)))) (q (q (q (w 0x14842ed88e312d6 0x4d43f581e3188e 0x203403388070ada 0x19e03485f500c2) (w 0x8cc4dc85970a79 0x174c30b86190706 0x18f42398abc8433 0x8642fa8c4d064a)) (q (w 0x14340f18977139a 0x8d448b8b82846b 0x2024626832511aa 0x154c2a687eb100e) (w 0x17d4033880b0ab2 0x184406840100d2 0x1a60858c9e80cf 0x1db403586e510b6))) (q (q (w 0x2c407380d50ef2 0x155c14a88ed0c0a 0x155c3f587fb0a92 0x202c62781c7101a) (w 0x19c030880d0aa6 0x30f4340406b8ff6 0x2144239847d0086 0xc1c20e8a011286)) (q (w 0x22e442d888b064a 0x1db43e3851f0062 0x1814058850d0ede 0x100410685511012) (w 0x15b42f88061101a 0x313c25b806b100e 0x10c61941c780ce 0x216c39b894310a2)))))))) (q (q (q (q (q (q (q (w 0x100420e87151172 0xd8c5f14235896e 0xbfc2c982850b76 0x120432087c712f6) (w 0x1bbc10c823508e6 0x147c3a58325065e 0x14a4286855b18fe 0x201c2b68c4f0be2)) (q (w 0x8663f580670b3e 0x11cc20e823b09c9 0x1cec4a1852b0d02 0x1ddc45c885b1116) (w 0x12dc200876f0eda 0x20343028067189e 0x201c2b685f100c2 0x71c10c88090fd6))) (q (q (w 0x150c4a5423580d6 0x21240ea8c5b188e 0x22e442d82ab158a 0x1de43b7876d0cf2) (w 0x201c20082950c0a 0x8d417482191012 0x313c0e387fd0f62 0x19c3fd806b0caa)) (q (w 0xeda0e3c061101a 0x37c07380d500d2 0x1db4372885b0cfe 0x23414a86050ef2) (w 0x1534404865f09be 0x203440585590fd6 0x1ac40385f1038e 0x1a603380610ff6)))) (q (q (q (w 0x250c2e9860d13e5 0x216c4458c6b0056 0x1f1c5c180cb1172 0x24643d8876f0eda) (w 0x22343c086050162 0x19c62784b70802 0x202c2b6851f064a 0x1544404850d0ab2)) (q (w 0x1844068557100e 0x2352015c0690bea 0x1a4030880d0f02 0x19c62784b70056) (w 0x2c61498c9e80d7 0x374372885b0576 0x1de43b680cb01a2 0x18cc08c86051232))) (q (q (w 0x14346268521064a 0x201c40481e311aa 0x1ac40585530a9a 0x1a42fa802b0fd6) (w 0xae030880d00ce 0x2b82030c2870c11 0x152c3dc40678b22 0x152c41640698f76)) (q (w 0x16542db406b9056 0x86600381ea838f 0x42211ac1f11969 0x153c416423b83e2) (w 0x134427d425d905e 0xa1e1eb84ec84db 0xb3a149c54f0f75 0x25fc21d42fd8272))))) (q (q (q (q (w 0xede1cc874485ff 0x18e21dec1cd0a09 0x21c1d343b7876e 0x15dc19784ab07e2) (w 0xaae0eb82aa89c7 0x2ae22cac6551775 0x17e40ce45b98cae 0x182632a8bdc833b)) (q (w 0x30fa05bc29d016d 0x1824579429d80ee 0x4d609a85de8c13 0x33222efc14b1771) (w 0x1da4181460d8caa 0x2de20480b68607 0x261a319c2f30eb1 0x16e2338c5e90ca6))) (q (q (w 0x261a33fc1a9095e 0x1bbe2f486818ca2 0x1c5e265848f09f5 0x1092396c1c91529) (w 0x132c642475982ee 0x4241e2859a8ffb 0x81402d809906e6 0x1bc1b9405b86ae)) (q (w 0xf1633d868e8133 0x55a33dc1d9055d 0xdc2103c357040e 0x1741b74849866e) (w 0x47417f8bbc911b 0x71428042ff898a 0x2aec64582c48a03 0x275420080dd0232)))) (q (q (q (w 0x1f5c2ab87e291db 0x1fcc2a487f4920f 0x1544416453f8a7e 0x15443dd47f18fe2) (w 0x18743d647f38f5a 0x15342a887f68c3b 0xafc11a864c8f5b 0x222c42d84b71286)) (q (w 0xf8c59f42bf8eda 0x1fde1ab800c8feb 0x20b2476c4c311d9 0x14ac21c48df91be) (w 0x1ee42a487ba8a57 0x1b944768780922f 0x18143b6885b0ef2 0x25ac505823291db))) (q (q (w 0x1d9441a49438bea 0x176c2e7863c8ecb 0x252e03d87bc906b 0x10e242cc859027d) (w 0x1bec3678b9708ae 0x25d632988b08d9f 0x93c318802d154d 0x255c30589a902ba)) (q (w 0xcb41c149778666 0x3bc20888fc92f7 0x1a5c39f88f892ff 0x1a4c09f48f9828a) (w 0x262e2c985bc8d27 0xcfc187802d0859 0x26865da84ec9333 0x64a4d7c5591015)))))) (q (q (q (q (q (w 0x692041c08301fa 0x12941c149cd812e 0x8b461449d58926 0x17f44ba49df96ee) (w 0x14340f2830e93e7 0x295e2a987e29417 0x117a54dc553100d 0x117e25f84070c26)) (q (w 0x184e17582ef0d95 0x247254ec2970559 0x2f0c302858117de 0x217461181191116) (w 0x2f4248ecadb0232 0xb6416e4ab98812 0x2b1412f8bff0472 0x216c5f682c30492))) (q (q (w 0x1db437286970cf2 0xa5447286050ef2 0x8d44664ad78232 0x2b865fe8a61046b) (w 0xa544728a3b15ad 0x1a5c12487fb0232 0x181429487790dca 0x58c0c8857a9477)) (q (w 0xa2414182331492 0x64607786dc82c7 0x1b7640689f31001 0x14344c7c98f02ad) (w 0x17f4112828302c6 0x341028225051e 0xba40ea80830322 0x20e25482ad055e)))) (q (q (q (w 0x298421d83191571 0x58e08c885b171e 0x46442d888b15c1 0x20c3ed4191896e) (w 0x27440dd81b10f3a 0x50409f805d0352 0x20140c8868f0da6 0x46440688010dba)) (q (w 0xa540158a3b11de 0x1b760c8868e8107 0x20e16780830ff5 0x1db44458855057d) (w 0x11421f42bf896e 0x47e08f82c31477 0x1512041c0830f61 0x31b43e345458786))) (q (q (w 0x2ae62ee8ab09493 0x58a570c3390705 0x216c08c8a611476 0x18140c8876c82c7) (w 0x10bc1ab870e9477 0x32387c37306ea 0x942f08411124e 0x17f4387842f085a)) (q (w 0xe0c2cb8a108e1f 0x1784207832d0a76 0x1c3c47e842d06c6 0x17f42f487c70952) (w 0x20c06b82d30196 0x200416985e90d02 0x10ea041c7fb0056 0x300a169c4bf080e))))) (q (q (q (q (w 0x20c3d846818812 0xc640f9897895e7 0x2ca64d787ea963b 0x29a59fc4c50fb5) (w 0x16c3ed40918122 0x18143bc86e50e9e 0x3ac07b800d029e 0x16e40682d115e6)) (q (w 0xe8c0a880250019 0x1f6a012caf90822 0x222c42d81c90ef6 0x5444938024814f) (w 0x9657c85e10bae 0x940538adb1019 0x963fd8af300b6 0x16e1ca83c30705))) (q (q (w 0xb0c1c181f10a89 0xd0c27e8395052a 0x216c21d843d095e 0x42c3bc876d0dca) (w 0x1814406414f8392 0x126c21b8137029e 0x17841ff85d70746 0x4de57c840f0822)) (q (w 0x18143f3831b10f9 0x2cfc21d885b0eda 0x2be41ff8137024a 0x940858af3028e) (w 0x23a2012c8050ff6 0x1db2092c6550936 0x940928605014e 0x96402880d15e6)))) (q (q (q (w 0x200401289f31009 0xa5460740258056 0xccc5af8ae6814f 0x77209bc5f30ada) (w 0x103c215414781c2 0x2b120a7c5f30926 0x28f21cac13f138a 0xa5408c81b701ae)) (q (w 0x1d3e08c87d88a8b 0x332a3bdc5db11c5 0xf941b948e394c2 0x27ce06b8ac4938b) (w 0x1374207814d085d 0xf8c27d44dd8392 0x2cfe05c810295b7 0x2fb25abc3ed09f5))) (q (q (w 0xfa413640c5818a 0x25d62e9897484db 0x18f2583c5f3160d 0x25d624d85f312ea) (w 0x1b2a146c28d1285 0x104454f4943862a 0x32045f4842f02a2 0x155c3f54b5f97d2)) (q (w 0x21f43a0892c96cb 0x201a3a0c31b023a 0x12a45af487d96ca 0x4d43f5492d81ea) (w 0x6dc43a413590fa 0x1eac0dc879690eb 0x91612282908f2f 0x1d0209ac1351651))))))) (q (q (q (q (q (q (w 0x1a046164291898a 0x222c42d89a096bf 0x1ddc39d876d1343 0x2cd45f4815c96cb) (w 0x46421d415d8666 0x191c133858e966b 0x2dfe2e088550b1f 0x10e421d80430ded)) (q (w 0x147c318815c8087 0x17cc07183330a1a 0x15b45a7880882bb 0x28ec392443b8be6) (w 0x154421d80e302ba 0x4d643e81350fd6 0x13b427484790ef9 0x10ee2c18bc082bb))) (q (q (w 0x1f6c3e385f31259 0x18c61998b6688f3 0x1c9609c894b0e25 0x19b208dc11b1849) (w 0x2b140b98613016e 0x5ce2f08174816f 0x32e2309c11915a1 0x36c56b477d87ce)) (q (w 0x1141da8533178e 0x1a0409a820d119a 0x1afa43ec119087e 0xccc1b746bf8df6) (w 0x1c403b800c86df 0x18141e98a8e8df7 0x14a43de87650e4a 0x53c1c147258a9a)))) (q (q (q (w 0xccc1f283ef125b 0x1c943d888070c62 0x1c9625b8549026a 0xdc24a5caf30f75) (w 0x1ec5b183330fee 0x154c4038a8f9416 0xdcc5bf89dc95a3 0xf4c367807b0ebe)) (q (w 0x47c27684e90712 0x1cec56884b716ca 0x1ddc372885b1116 0xa5430287790eda) (w 0x1c944a587fb1012 0x21f45304389826a 0x18143b6885b1116 0xe243fd84b70232))) (q (q (w 0x78c1998c468713 0xe242a48135100e 0x1c9610688d48d9f 0x20221c4c389026a) (w 0xe2636783891476 0x202a367c54d1015 0x20243d8875f95a2 0x1b3c404487d8d9e)) (q (w 0x4d443e8a3b0d9f 0x201a1c4c38910fb 0x2776404894b8a92 0x285c0a783e50705) (w 0x17843d883330c62 0x15b42f983330a3e 0x30c2568c13513ba 0x1f6c3ce828f07f6))))) (q (q (q (q (w 0x2b440d881bb0666 0x6a409a843713ba 0x2bec5304ad18712 0x51c05b8bd10196) (w 0x47c340831908f2 0xa5425b82bf0e82 0x19e442d87fb100e 0x1de43b687770dca)) (q (w 0x834579807b0c0a 0x14a41c481a9026a 0x1c945798a8f15a2 0x2b4451d8ad1026a) (w 0xe0c0b98a16816f 0x18c40a78371077e 0x4d619985f300f6 0x5ce3e7854d0fa1))) (q (q (w 0x262a05bc0b710f9 0x10ba15fc28d050a 0x202a1c4c41101e2 0x78c57944799536) (w 0x1fc2392caf5151e 0x2ae41914741816e 0x14fc2b687410936 0x1341b5453f8be6)) (q (w 0x14fc3d6474186ea 0x10fa29fc53f01c6 0x2b7a3e8c1170692 0x2e84558487d839e) (w 0x28ee05b88049317 0xdd2547c22106e9 0x104437d8ab9971a 0x126c1998ab1029e)))) (q (q (q (w 0x14fe29f89dd1476 0x14fa37dc3e70155 0x1372012c0b7004a 0x4944538c61078e) (w 0x2de24d85f30caa 0x4962f085d71751 0xafa26ec78b0ed9 0x1c2a15fc65507ee)) (q (w 0x2be41d18411024a 0xe8e15c8224824b 0xdcc08483e316ee 0xafc1ab820500e2) (w 0x4940788101001a 0x251c38841258936 0x126c5f4849f0e12 0xafc21b80b6857f))) (q (q (w 0x1d7c29f8a3b15e6 0x28ec29f8af3057e 0x180c15f82d4816f 0x14fc51d80b7024a) (w 0x21cc1388224816f 0x344dc8233124e 0x4962ec82a1053e 0x345c6835706d5)) (q (w 0x126c553814f01e2 0x15e401281e91476 0x2bd4199851f0e4a 0x17cc29f80b70a1a) (w 0x2de2a58806804b 0x23f215fc40d088d 0x16444fb42d5881a 0x14fe2e88446893f)))))) (q (q (q (q (q (w 0x4fa388c95b083d 0xbcc434472581be 0x16745ea475f890a 0x1e2e116837d07de) (w 0x306a439c57103d5 0xccc55141f383e6 0x7cc38c82c2928f 0x26e614a80cf01b6)) (q (w 0x14f429d80590411 0xab4497862a9477 0x2a9e17980e50912 0x27d60728ad913e9) (w 0x304171818302d9 0x6040194ad18336 0x341178253049e 0x2c442bd836306ce))) (q (q (w 0x18fc2e585f1088e 0x3040cd8ad10c7a 0xedc0ce800c8067 0xeda0c0c3f7162e) (w 0x123c30b83f71562 0x2f340c083088af7 0x2d742e585d50c7a 0x247c019816902d6)) (q (w 0x71430b837f0826 0x123c27d83f709fe 0x2b46207857a8303 0x209a477c81b11de) (w 0x13ec477802b0302 0x17fc4014181891e 0x17a41fb83b7131a 0x2002477c617091e)))) (q (q (q (w 0xedc4c685d70af6 0x17a4477802b07ee 0x123c27d86170302 0x15ee01288008303) (w 0x17cc56848ef8056 0x2b660f4800c95a3 0x11241b18b5d193a 0xfdc1db8803162e)) (q (w 0x5a427d818111de 0x7140b583090336 0x18f431c825109fe 0x200a0b4c617091e) (w 0x6044778169123e 0x66c225880282d3 0x5a42e585d108e2 0x13fc30b818111de))) (q (q (w 0xad41844169891e 0xedc5e682e30a4a 0x172c2ea83630c7a 0x247c019844b0892) (w 0xfdc30b837f0826 0x123c27f81cd09f6 0xac401416b9006 0xfe40e884fe8303)) (q (w 0x172c22542b589f6 0xad40c1863d0066 0x5ac0c08413123e 0x5a427f861706fe) (w 0x123c27d83f70056 0x200401288028067 0x13ec568880082d3 0x2092019c033091e))))) (q (q (q (q (w 0x6bc3ce416b8ab2 0x132401941838fb6 0xc261a68446835f 0x1034504810315f1) (w 0x20fc2a38842876f 0xc22247c7651072 0x13345494309899a 0x14fe2e5853e91df)) (q (w 0x136248fc87906e5 0x119e224844d08ce 0x3740a280170849 0x1cdc45c873f0d2e) (w 0x27ce17989f29413 0x4e0a18013027d 0x4fc0a280391439 0x197c31f4a93950e))) (q (q (w 0x27de2fe89f695a3 0x2b7e300834f093d 0x1da2155c2f10555 0x109420f8039002e) (w 0x111a57cc13f028a 0x3122f2c5d90bca 0x10044f540c5852a 0x204a5a7c48915f7)) (q (w 0x261a5b2c02b004a 0x12845984b678cae 0x2cc606a8c2a8943 0x2e0606a8405083d) (w 0x2fc25c1c92f1271 0x2a142724b8f8636 0x2e7618a8a3e950b 0x26fa515ca2b0edd)))) (q (q (q (w 0x18143b788b910ce 0x2e8632e8986937f 0x263a4edc9db1575 0x123427f498f8bfa) (w 0x2ed632c84fe9753 0x18925dbc0df15ad 0xe962af83a5197e 0x111a5dcc3f908d9)) (q (w 0x49c48d4bbb8bfe 0x14ec13b859a9237 0x17ec2154bbd8a82 0x2f262fe8a889787) (w 0x2c425e6c5c30ee1 0x13245884bd1899a 0x2eae5d5896897bb 0x3dc2184be386d6))) (q (q (w 0x246036809081ef 0x276e20089db0c85 0x27d25f7c34f141d 0xccc57749f585e6) (w 0x134c5ae4bf195ce 0x11841e38ae097ef 0x18042068a73089a 0x14ec1e6844697ff)) (q (w 0xf342244c038c02 0x7045444c098792 0x18041ac871e8383 0x30362bf8ab28e3f) (w 0x32a2275c5fb09d5 0xbcc1584c1b8932 0x10442754c2381ae 0x36c17681f289d7)))))))))) (q (q (q (q (q (w 0x23ac4b782ab019e 0xa5437286790586 0x6340d3819283e7 0x30962648b5c834f) (w 0x30a61f4865709f5 0x30ea59ec5eb1679 0xcd407b4c2b86a6 0x30b62d8837481ef)) (q (w 0x13f2618c495085d 0x17ec1c44c33893a 0x30e603a83748713 0x15d261ec5511081) (w 0x1ce42774c3f8c1e 0xdf41c084ac8e73 0x296e25b8a5a988f 0x2ef41be83c317dd))) (q (q (w 0xefc2244bbd8a76 0x13343c684fb0292 0x1e362c28ca28293 0x29cc5f7c12d1501) (w 0x312e00381029893 0x6ec3ec83dd14d5 0xc5418c82f68fb3 0x21fe43f884c94d7)) (q (w 0x2302626c4b70232 0x1644c94c538b02 0x10e262ac53b0a7a 0x179a450c8c11142) (w 0x2e405e844b08d2 0x2ffc06185e6817b 0x2f4217843108c6 0x143430085f7081a)))) (q (q (q (w 0x11a62b78b4c8187 0x1a4c27745e795c2 0xda61b4842c8d27 0x2ffe2ff812716b9) (w 0x2d3262dc5ff057d 0x14544c145718ae2 0xf744a64c67883a 0x181456084dc929b)) (q (w 0x1bca26ec31b0222 0x9dc2a04ac1803a 0x166c30083530a1a 0x12f426e45998b32) (w 0x2dae1be8b6a89bb 0x2261988089074d 0x1b22198c58f0c95 0x2bb2059c4590166))) (q (q (w 0xd441b7445986be 0x3bc219436f80e2 0x10ce2fb83330822 0x163e58a895d1601) (w 0x11c2364c00b1895 0x11c2017c42b005e 0x17b4215495d8b9a 0x2b2c2c78b3895db)) (q (w 0x183c3af4b15881a 0x256e4ad89848ebf 0x22e439f867901ca 0x143463f4c4b8e6e) (w 0x15041b28b3c98f7 0x17f4286821b0442 0xae4016810686cb 0x12dc4d04107844a))))) (q (w 0x36c00a88e49343 0xfc404847038e06 0x1ed406b87c88123 0x310413389b298ff) (w 0x12fc5e0884d0662 0x3318c1e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(9,1261025489527685125),(18,139102516093015),(19,66800826099900788803485832),(20,98967322140813),(21,16979255381),(23,5071206582755589413970745469608070),(24,73753182891143742128226472),(25,1153060607929073883),(33,846781817947993538733074399308),(45,131406270963909),(48,72845455265533977341075592),(50,1121527164602957921),(51,1108018014988288207),(52,1035953268821663768),(53,1035953273653952553),(65,9335092931777203462169),(68,8707854109071897763973),(70,47834460495903),(71,9961593115210722435078),(72,7563885733582201782407),(76,114362498097287),(83,1387164214594281513),(88,6937351661376422176165988015423492),(89,28715161434176124608938005),(91,15301664809),(94,609140252142318315476731732115),(97,69823915677937124003438724),(98,3210012724991264759828),(99,14020088513050473570349),(102,2515249074903823188992562502352900),(113,1080990365681393766),(123,1098995421160874117),(124,990910129817165977),(130,954862087519273109),(131,524939775628811458265771819144),(132,130857387475110),(135,1842020078028251140),(137,3468379744108309454855),(141,218258896773124),(143,12618969113984703545351),(146,571996609137181507137266024580),(152,117658348617879),(154,1139536614101688473),(155,1139543212245557396),(163,11363649242107862032389),(164,9445746396616157946009),(167,139102919499972),(170,23576857594774246954082331),(171,1121523316177813670),(174,123323420617480157859676189),(177,124825354434387695450136580),(179,9224371956933029240979),(180,139102583201876),(181,1080981566433968169),(183,1108007568553975958),(185,1080990364876087324),(186,1139544861513105613),(192,16980295765),(193,86871082541081),(195,1035950524204638342),(197,40546078726349731936860903593536077972),(200,1860113646207295513),(203,28412044382406501225152534),(206,125909249466501),(211,623988277361513036796581281932),(215,1153060607929049303),(217,711654512695975969),(224,9076838540037124849815),(227,9445818463005819134127),(238,11363649242107861958661),(246,170428396429350),(249,130870831898015358204977174),(256,126035128804232467466305562),(259,1121523316177625223),(268,810742502202318983),(270,9003074083391570059433),(277,220455974060076),(282,945889561694426729069674815510),(285,130857387474983),(287,82209907487590894830469128),(290,1080967826297438376),(291,1121513419298078868),(292,1261055726097432584),(300,210027525054511),(301,127008492937426),(302,1080990369439285289),(304,170427658133519),(306,1711436585126035507),(309,128452426897000134244352014),(310,9445818456959310487711),(313,37782695435645196773670965),(316,549707643026093256057979797638),(317,810734800184180759),(323,12986944728737727643665),(326,9445872508950931742894),(328,712735),(329,1035911484762562584),(334,9298240002965606924421),(338,12483715221),(340,1866130252360779871084523250941964),(341,11363757328498919055401),(345,2793783),(346,77379554490089510639206552),(351,1108007568553976006),(361,188022595969046),(362,1139528917520195732),(366,30829748429675369062522886),(367,1270082716897075218),(368,130870721258093759498174490),(370,8191138083033805144206),(379,2250764014361342476316),(382,12080971801),(383,47834259046431),(384,103915996954652),(385,6896328780477671077391603794493444),(388,1108009217821393103),(389,138551150149807),(390,138551150149788),(391,1031448573777313925),(392,1400637077976170516),(395,210013029621791),(399,1842018978516606982),(400,1564830),(401,76473782561672966145056988),(405,3689691126247949647876),(408,7748189987458445941892628494131244),(429,999917328669024391),(434,1121523316177576073),(436,990909030036832393),(439,8449568166842706763911),(445,224306412503116),(452,120960574726291),(456,12544276913065118244884),(458,2213847997219260776468),(465,6678514081137148731528),(466,63143441561286480012960423494999318650),(472,8412530502476195242009),(475,626465669888815059372287918226),(477,118210855846020),(478,9445746396615687774361),(482,154484739457046),(490,132506654990502),(492,1139543212245663908),(496,118211795656837),(517,14757823148216879308818),(524,113260906021007),(529,15827720793143261036564),(534,120960574849172),(537,1031445275242373267),(538,1130537661654278292),(541,1720437186975457367),(544,85770296074293),(545,1540298698834763846),(548,122060220711062),(551,123709488226454),(554,1531276106215890964),(556,1040449725516660871),(558,127008023134358),(559,1891562427138105370),(563,74357203016031898994720918),(564,9003096602489420095684),(566,8302025743298779676831),(567,1715922041267961924),(571,309518561313305554164793163820),(572,16107995257),(581,77380587498732848476881044),(583,136355549855972),(587,139103053660317),(591,9076883578784258318534),(592,1013431975707672733),(600,4612122917624860639254),(621,563017029335293981),(622,66526963294233),(625,1139536613564719249),(629,117111143178387),(640,77379554490089513994674333),(645,216060880781411),(657,129757741613220),(659,6287794582671144164476847489335300),(661,12618072902607129206866),(667,12544348967910376710164),(668,12544348967910376710169),(671,134705074331846),(673,1837521980522930254),(674,3579060196456140087321),(696,9003096602489420021933),(698,15385147574503101579341),(701,139096341798996),(711,9187478466036428349572),(714,1139543211977056432),(716,1080995317578129614),(723,15301746729),(732,1121528813467713696),(740,1878068121400131634),(751,12618455736067071598674),(754,122060220711091),(755,604187585475324561788092661965),(771,1080989269927862368),(772,9335137992516516233392),(774,626471413245747492231690371241),(777,10330568523584135995417),(781,74357940935341590908985522),(782,1026913084218744856),(788,1711436585126035516),(790,15385147558008279416877),(791,29319919527918515347783700),(792,1031441426616230041),(793,1878069769794920477),(799,1153060608667254972),(801,1387155418501259289),(804,1720442132025958439),(816,213856219611140),(817,76168156365348616037376025),(818,216055242866692),(819,170427859386390),(820,140754468937959),(821,213858904293420),(822,222652312633348),(823,7748447747163028619411),(824,139104932913377),(825,15385147558008749203476),(826,1261083214357930006),(827,1855536378965319712),(828,3547445),(829,11363433067675876753413),(830,1475820599486753849348),(831,1121528813466673185),(832,188022797295635),(835,1080947481573138456),(836,3318031),(837,3547409),(838,216057927548972),(841,29319845686869884097708052),(842,3514649),(843,3547417),(846,3318043),(847,1769966886399434828),(850,3514653),(851,3547421),(852,3514655),(853,13960265861),(855,3318049),(856,3350817),(858,3252517),(859,6247229764068414440926157362839558),(860,3186983),(862,3252519),(863,2679079),(864,3547433),(865,213861052039244),(866,216060075294796),(867,217707194990636),(868,810733705035423879),(869,222105241501740),(870,224854020571180),(871,16108011641),(874,1031445275242373253),(875,12544348966810663755801),(877,4612122914324513988628),(878,1265638495394390041),(880,3137847),(882,3547447),(883,14647120165776485146642),(885,4575067281746162974748),(886,15435866153),(887,139104932995303),(888,9003096601389706944685),(889,3689754181594427990020),(890,33853944789819434383802372),(891,3763541157889266212870),(892,3252585),(893,7637744768020833747084),(895,10847144917140509089798),(896,218259904036963),(897,10330721645971466559493),(898,224307217989731),(899,16107995177),(900,1085494518890045575),(901,117111210000518),(903,75264635322571110884180116),(904,102770058275970783923052564),(905,125908377272456),(907,9445872500154771832991),(908,218254736023556),(909,2140029502323630850052),(911,1040455223410835663),(913,1108009218089869510),(914,10330559516384881221654),(915,3468402264857574031380),(917,1085493419378909320),(918,1153045213557809305),(919,25636356155),(921,1085493419378278533),(924,544988887400448032),(925,3514721),(926,1099005318040723589),(928,13960249479),(929,68725315641375),(930,633901773896676373164203933900),(931,3416421),(932,3383655),(935,10330613578272711319569),(938,56494461720635688689786308427396980797),(940,102761830920014322454470676),(942,1135039062794535033),(943,4612122919271846379549),(945,3481969),(946,131956832239737),(947,36875853429412795251048468),(948,3136320334185749331972),(949,27808430103891370167156756),(952,563017031751532604),(953,131957435981998),(957,9445872508951536099516),(958,7637744768021773295752),(960,544987237797503001),(961,1873550777609060432),(963,15790975927630359339028),(965,1085493967792218277),(966,309519166071345247860969291820),(968,14020088513050473963580),(971,5756068777312087449624),(973,1720437186371412047),(976,15436906537),(978,13758505093),(982,131952670613607),(1000,12618036868861837647879),(1004,34155733495824480477560849),(1016,1035951070872805472),(1017,1035920283473485848),(1018,1013430876330262687),(1019,127006948868228),(1022,123710025072799),(1036,1135024764445753439),(1044,65978281811992),(1050,1153060608063275196),(1060,125907370049669),(1061,309514329740841444447195701270),(1062,210015110283326),(1063,210015110283295),(1064,1540282755446382614),(1065,1878069770868924493),(1066,210013029818430),(1067,10268852361),(1068,28412966809682178847457300),(1069,3383639),(1070,3383607),(1071,68725315903519),(1072,2287634973514098982932),(1073,3136225744846726570006),(1074,170982447521823),(1075,3416445),(1076,37783433305411993916112928),(1077,37783433354953239219109968),(1078,4612172460519766794272),(1079,37783433323428041827393568),(1080,131401304367238),(1081,72846525419895628093497476),(1082,10330613578271906013204),(1083,1720443784716410942),(1084,122060220211335),(1085,1720545488266575894),(1086,1013431976714281105),(1087,563001636306796566),(1088,959353042293014660),(1089,4612122896731656716317),(1090,170428463489046),(1091,1139531116677685405),(1092,12544348973408069525524),(1093,3383679),(1094,114362498449417),(1095,1098995421160833157),(1096,117112082702469),(1097,11363464594523139842073),(1098,16711360552),(1099,10268639272),(1100,141304224751712),(1101,141303955292256),(1102,10268082216),(1103,68727597678654),(1104,7748727293939270621999870620917842),(1105,2531613),(1106,33854018585810625662386222),(1107,1153054010859307228),(1108,1544788004811014176),(1109,194071990485086),(1110,4058720597062372016160),(1111,1117018059967438951),(1112,140754200477909),(1113,3449141),(1114,15348127970173423058976),(1115,2548021),(1116,3416405),(1117,29319919527918515348176916),(1118,2892085),(1119,8053391384),(1120,210015110414430),(1121,1720443783441145871),(1122,3449173),(1123,1866192158128120523177374324523020),(1124,25692699239112873404039188),(1125,9076811512392851906713),(1126,14094852763866106617878),(1127,3088693),(1128,68727597662268),(1129,762659319474357767117593583620),(1130,12147032088),(1131,1098999269653364941),(1132,122060220391559),(1133,2531449),(1134,2793593),(1135,1035953273654157408),(1136,132506252263560),(1137,28412966665566990771601428),(1138,66524010545172),(1139,120960574922900),(1140,1153054010859290784),(1141,169328347742228),(1142,36573769570993470269759509),(1143,1153045214095073440),(1144,3320765255823988736044),(1145,117110136283270),(1146,1139531666433941652),(1147,960734561463297069618152284164),(1148,29319661219429147002175496),(1149,5866771764703707332743),(1150,1139527817807241364),(1151,121510330744989),(1152,13758939272),(1153,3416373),(1154,1153060607593439420),(1155,1026913084621398046),(1156,2793781),(1157,1108003719927292039),(1158,117111746961555),(1159,3514709),(1160,88521223381088),(1161,725163659088871452),(1162,3449209),(1163,1035953268822319128),(1164,544983389372448788),(1165,1013428126947205273),(1166,1040398040215044121),(1167,999917328736501895),(1168,1531270607113969684),(1169,131407076188334),(1170,9445818464105330745541),(1171,1108012517093875847),(1172,9445746390018014355616),(1173,14094352912690812010558),(1174,1139527817539190980),(1175,3121461),(1176,4612122896731656658969),(1177,563003283292266521),(1178,959382182505652377),(1179,1391681012522254396),(1180,1711436584387518493),(1181,130306960736462),(1182,74357940935342691024781490),(1183,117111746961556),(1184,981901830580838548),(1185,222105577046060),(1186,968391031027835033),(1187,1121526065091354837),(1188,117108257235078),(1189,15301812327),(1190,106389641527148872808505361),(1191,13154000905),(1192,208915598770236),(1193,1153054011731746992),(1194,1067447680156934276),(1195,125909249728676),(1196,1121523315975774305),(1197,841892317581220102634742194196),(1198,9039904516195934159002),(1199,7932901679850289528979),(1200,1013430327111630998),(1201,36876406926329292692013126),(1202,549490835746865190),(1203,28715308994614063085436932),(1204,76171329727819428086251716),(1205,139100905971886),(1206,76171182104325592368906373),(1207,169328817643556),(1208,1134993975838171159),(1209,968373436358566035),(1210,9445872513349314060476),(1211,5132066198221377685491792622289064),(1212,170428463489062),(1213,119861063303365),(1214,3514711),(1215,139102516387987),(1216,16711360564),(1217,208915598770268),(1218,12544222866021097578525),(1219,140754200461543),(1220,563003283091013663),(1221,125908847075492),(1222,140754200477925),(1223,75264487748623469882228902),(1224,77380550699847784177729740),(1225,11879637126),(1226,3468379744108309430294),(1227,127008761372838),(1228,1031448574247477381),(1229,12987016787982039588881),(1230,127008962699430),(1231,16711491636),(1232,15238595925285077114912),(1233,4949474988139360190908788021829652),(1234,218254266122244),(1235,463918595878305799),(1236,1121526064957112516),(1237,1153054003207970897),(1238,77380550699847784177467564),(1239,16107118633),(1240,117658348167263),(1242,14020088513049064480837),(1243,1531305793096949828),(1244,983018085083673099553510465557),(1245,1387155418031357977),(1246,37783433354950489835978772),(1247,4612231013362102345748),(1248,217709342736460),(1249,1711436584052219964),(1250,132505044304008),(1251,11363577184513824161817),(1252,382835107532365849),(1253,436895896656142361),(1254,67103020796430335752716433),(1255,170426852696089),(1256,85768416796697),(1257,5054687120266182729750),(1258,139103053717710),(1259,66499000599473590939918484),(1260,12544222866021097381908),(1261,3210116313280722411545),(1262,15436906617),(1263,39881687934005673171805183348067860612),(1264,12986944728738130296861),(1265,12987070831177568067609),(1266,3210102802481169088534),(1267,563003283292340255),(1268,14020088513050473963612),(1269,27808430166941764950343700),(1270,127007552766087),(1271,8781650092015765151889),(1272,1099010815599329485),(1273,1387177408263856153),(1274,4612068869479248314397),(1275,1121527164602982598),(1276,1085494518889906311),(1277,114362967720069),(1278,140754200223957),(1279,170428463259667),(1280,1531277205727518788),(1281,1585320401255530525),(1282,1585320401255964704),(1283,1080994217999442092),(1284,13023815693936053395461),(1285,1040457422299537541),(1286,88521356574736),(1287,1026937277233332422),(1288,131957436063918),(1289,210014103674911),(1290,936862535100989575),(1291,139102516822221),(1292,1004420928229703839),(1293,122609976574111),(1294,841829755485587614731245502468),(1295,7674638256169058181253),(1296,132504439890055),(1297,1396149972701011993),(1298,194070111043606),(1299,1711436585461653564),(1300,968387732626989206),(1301,207266331328604),(1302,1711436585461653596),(1303,85767611424789),(1304,544953148775759880),(1305,130857387704535),(1306,14094897806459651350560),(1307,544988887400054815),(1308,127008023158934),(1309,9076870067985174610088),(1310,18135842874288826065534996),(1311,210014103388219),(1312,4624914339080907636745215457599633),(1313,33853944789827131569438764),(1314,16643334169),(1315,1531274456948449348),(1316,123705862897692),(1317,127008492937429),(1318,210022760923230),(1319,127008023117960),(1320,132505782591694),(1321,16175022289),(1322,563003282285649945),(1323,1026907584580165662),(1324,1585320401323024416),(1325,4612122918174616682528),(1326,222657614962764),(1327,217709812637772),(1328,1860038328989302806),(1329,15827450544176243048456),(1330,11474018942780788867080),(1331,12987070831177568526368),(1332,12986944723789791100945),(1333,283760315119009820),(1334,4612172460519766851664),(1335,119861197504711),(1336,1108003719927685279),(1337,1040453574142902404),(1338,6287802010311379885769544899379204),(1339,114362498031751),(1340,981902929958150280),(1341,1026937276561686660),(1342,62870636590033325060661384),(1343,1945608371512672288),(1344,968361341193601156),(1345,4501501003276764282912),(1346,29319919527918515213860884),(1347,12544240884268098854917),(1348,9076838540037124849798),(1349,1121523315976626344),(1350,16106954793),(1351,114362364010661),(1352,959375034069352613),(1353,6896712542192339286123809593303060),(1354,1153045213557817503),(1355,9445872513900143747292),(1356,1085493418036592804),(1357,15301812337),(1358,1387141674538803220),(1359,84122438541444),(1360,1099008066954502308),(1361,1121526065091354820),(1362,1108003720128938134),(1363,37783433354946639397535773),(1364,1121527164602982497),(1365,1040455223410417811),(1366,127008023118020),(1367,1098999269787607236),(1368,125908847075538),(1369,1153054011597529264),(1370,708130115659372115451963482134),(1371,68727597809726),(1372,123709689462920),(1373,1540278906820018201),(1374,544986138151632964),(1375,2547833),(1376,3689754181594427990037),(1377,9224493560170953719986),(1378,169328817643540),(1379,563016480452132917),(1380,1098999269653364869),(1381,1121517267790217349),(1382,3579051193653321211926),(1383,12986944727638283100185),(1384,76473708756679523212951740),(1385,10330613559580208341014),(1386,12544222866020157857817),(1387,36573769570975876607320084),(1388,1031423831544316038),(1389,1153045214564942031),(1390,120960574529669),(1391,1085494519158989007),(1392,1031444175731146949),(1393,130857387729111),(1394,9150395796464063398036),(1395,125908377288852),(1396,2302073),(1397,544983389372465174),(1398,1121517267790217412),(1399,8449559153044570308740),(1400,127008023019656),(1401,1139537711398584407),(1402,127008962683044),(1403,129757741752484),(1404,6896712539471997906047565113270292),(1405,27808503967428858670661652),(1406,140754200461527),(1407,1108003719927685270),(1408,1121518367436087446),(1409,139104933036257),(1410,170427859329049),(1411,9445872513349314060436),(1412,1098995421161300116),(1413,127008023093384),(1414,1878068121400131637),(1415,140754200355045),(1416,1108007568553951367),(1417,1080994217999245484),(1418,1121518367771648213),(1419,123709487833223),(1420,74357129229057803179778183),(1421,1121530463808921815),(1422,170427859460137),(1423,1108003719927357575),(1424,1080995315497418888),(1425,139102651064525),(1426,1387177408263856148),(1427,132505044287624),(1428,16107503737),(1429,118211392823431),(1430,127006747459719),(1431,1040457422433755271),(1432,1787975784867209222),(1433,544953148775776264),(1434,1540282755446358041),(1435,1098999269652856979),(1436,1121517267924459668),(1437,125908376780947),(1438,1121523316177797284),(1439,6641530511650326749316),(1440,11474018946079525077000),(1441,68725181423645),(1442,127008022667411),(1443,1121523316177952936),(1444,9187469458837173674137),(1445,72845344589573134576918664),(1446,1099008066954502340),(1447,309511307094012310572627050516),(1448,125908377272518),(1449,1085493418707820751),(1450,129757741613093),(1451,1153045214564942029),(1452,7933032305682778628231),(1453,125908847091925),(1454,1108007568822427798),(1455,15090976935049859096580),(1456,132506252247176),(1457,125908376821907),(1458,1139533859148005463),(1459,1121530463808970977),(1460,1085491218409136281),(1461,123160269267102),(1462,9335178535360133562461),(1463,9445732826435660513304),(1464,65976536465431),(1465,633898146307475206246034358448),(1466,12618969113984703447062),(1467,131957436039345),(1468,1076486769141743812),(1469,405366852517617708),(1470,9445872513898733871156),(1471,115465919294318281243648078),(1472,1531274456545533971),(1473,1391681010844213277),(1474,4612181467719021592608),(1475,1842018980395655174),(1476,959366236768223379),(1477,123709689569486),(1478,15101280465),(1479,1396172512890789919),(1480,14020088513049064284205),(1481,1099002018432434381),(1482,1697904893777821703),(1483,1468229559052197894),(1484,544953148775776276),(1485,1540353673946349590),(1486,25636487227),(1487,125908511531156),(1488,9298280543613355876576),(1489,37783101291036414604386329),(1490,1720443784515035223),(1491,10330307299411780313096),(1492,9445746397715938058400),(1493,76171329727819428086292676),(1494,1585320401323090000),(1495,77380587633871625771253917),(1496,761196308224721044),(1497,127008694296791),(1498,76171477301769818471104672),(1499,36573769570993469665902617),(1500,8302025743295558443153),(1501,1121518367436062918),(1502,74357793383911948245696710),(1503,139104932995287),(1505,990909030104334517),(1506,139104932995158),(1507,3763487110841554223108),(1508,9187519004479382159494),(1509,3505273228957730586668),(1510,563016480049299507),(1511,117111277027461),(1512,9076811512392852299911),(1513,7896165820435117408342),(1514,1085498366040055973),(1515,3468379745756368805908),(1516,549499631839911974),(1517,67077121941551),(1518,9076811514592211124359),(1519,11363649242107862130708),(1520,711654505246302225),(1521,76171329727819428086202564),(1522,767560607753329674936702705717),(1523,103915929854108),(1524,120960574496901),(1525,990909029970133125),(1526,1396163717401845785),(1527,118208171532420),(1528,8449568151446926557316),(1529,7748189990480797316849609201778719),(1530,10330559516384411435016),(1531,1108005919286091926),(1532,37783101318059662709833774),(1533,1860038328989302809),(1534,1540284404713701401),(1535,9187478468235585904793),(1536,15385134050510213890067),(1537,8523413693781193121990),(1538,95668787273879),(1539,132505580740743),(1540,131406069620886),(1541,1711436585126027349),(1542,633901471333108010338152218796),(1543,11363649245956354228265),(1544,1400688211173105726),(1545,6287802010311490584249486452924437),(1546,2140029502324100751364),(1547,1387177408666705956),(1548,1720442134777831503),(1549,9445818456958840709280),(1550,1720443784716410974),(1551,544982287713075225),(1552,15385147574503235821645),(1553,11363757328497979400217),(1554,1108009218089869462),(1555,8191250673024489439367),(1556,9187564039927511089359),(1557,1085494518890553540),(1558,1157557611291771016),(1559,14094852772111974023247),(1560,9002997513400737833108),(1561,8302034749398522790045),(1562,563016479982395452),(1563,123709890871453),(1564,114362363879557),(1565,132506252263620),(1566,1135033558257049641),(1567,1878069769795158093),(1569,9445818456959310078105),(1570,1783494178157273166),(1571,1135030266232430748),(1572,1040453574142976132),(1573,13023838211936069525533),(1574,563003285574238233),(1575,141304224686176),(1576,9445818463005819134151),(1577,210022760947806),(1578,1108016365720846513),(1579,9445746395515907735711),(1580,1697904893777846279),(1581,1121518367436087494),(1582,9003096601389706879145),(1583,59243416400319521383055493),(1584,1085491218543354009),(1585,1040457421158785193),(1586,10330320810210796642311),(1587,114860497212365379025412178),(1588,8892168405978568753288),(1589,88521223381022),(1590,123705863938078),(1591,123705863905308),(1592,13909236891476511891476),(1593,1720442135448633391),(1594,11363685274753373192237),(1595,141303419248764),(1596,25691813727839492241530886),(1597,1139537714687090857),(1598,4021664959535279095836),(1599,7895909108658213396501),(1600,87421443301508),(1601,74357830277398993468489897),(1602,1013432526336262303),(1603,93997672215712058747043860),(1604,9335137994716412084388),(1606,1261083213888143380),(1608,132506520756388),(1609,139103322218702),(1610,1035945575193837702),(1611,127006881923183),(1612,30226355606674611573563412),(1614,135805055565988),(1617,37782363340203724858834988),(1618,12987016787981905371153),(1621,1153054011597365424),(1622,609138438938087789090121859094),(1623,3579082729299831341076),(1624,3579082729299831365652),(1625,14020376745076497195109),(1629,102266461036689),(1632,4575067281746162917404),(1633,4575076290594685100060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687402,get4 s2687402 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687402 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ce3fa84cb0705 0x186a49ec4171279 0x94415d461b882e 0x79e2fc81e70a42) (w 0x32128c5f90de1 0x1812378cad9061e 0x3ec0064a2b9456 0xac3f740ed81da)) (q (w 0x10044fa47ed8fda 0xe9e01483a695b3 0x10c421584950d91 0x11ec1004bc1881e) (w 0xccc2b84c418806 0x30e40f545718bee 0x2bd419985711873 0x322e1f783748ae3))) (q (q (w 0xb6463e4c8f865a 0xd2c35f86fe98fb 0x2e9e06b8ba68d7f 0xb0a64dc657161d) (w 0x230237fc2c10dfe 0xe0a133c84d04ce 0x82264fc48d0932 0x4241e8805104ea)) (q (w 0x38e3d680e280a3 0x5d21e8c4d317fd 0x12645ab41758be2 0x2c1e3298b068f5b) (w 0x14ea4bac65312e9 0x104c5ee453b8bfa 0x2ee60e58bb896af 0x300a387c5ed0e1d)))) (q (q (q (w 0x11435f4bdd86b2 0x1afe286898e808b 0x25da471c11911c5 0x3645a749778bd6) (w 0x2d3e2fe8bbc931f 0x2ef63f285490fc5 0x2ffe42085491075 0x112601c54d1081)) (q (w 0x37c3ff40458766 0x84c0224ca18f82 0x1c841248abb10a2 0x11608c84010d22) (w 0x240c475821115ad 0x321c16182c1008a 0x11608c80df052a 0xa40d3824b0325))) (q (q (w 0x10742398bb48053 0x177c4288325095e 0x22e42008bb10216 0x18143b6885b0ede) (w 0x64e59486030056 0x1b3a0d3cc031089 0x34192837106ae 0x32c07480f31232)) (q (w 0x3a6594807b0326 0x10745d883250bbd 0x100429b84890196 0x1db442d876f1172) (w 0x1f12079cb290c0a 0xb1c3ff4193858e 0x2ca4015819301e6 0x39456240f381d2))))) (q (q (q (q (w 0x203c31987c68327 0xac302876f01e6 0xb1c13d40e981d2 0xc941b88343087a) (w 0x10043198489083a 0x1db442d876f1172 0x724594807b0c0a 0x3a4637880f01d2)) (q (w 0x2c40f340e98056 0x144402287b08163 0x11e436780e90a52 0x344058857c808b) (w 0x148419780cb01ba 0x17e40f18c6318e2 0x1b94294850d0ff6 0x18143b6885b0ef2))) (q (q (w 0x11e40228b29041a 0x11608c86cf0056 0x11602280e90f61 0x22e420e8c45101d) (w 0x1814575876f068e 0xc7c08784010056 0x156c37c875101ba 0x14a4288859f041a)) (q (w 0x24646318325008a 0x2542058cc63064a 0x219c15d80dd85d2 0x181448c876f0196) (w 0x157c05882c70f82 0x6745508325024a 0x17e40f18c6304a2 0x2c628680450056)))) (q (q (q (w 0x7242618c4512e1 0x216c5d8841d0872 0x1db4065810b1172 0x181448c8aeb0ede) (w 0x31845b48343064a 0x3a602284010056 0x3a43e08ac70f5d 0x142c37c84010056)) (q (w 0x167c106855b0e9a 0x2c42948511008a 0x308425f869e81d3 0x181430787810ede) (w 0x1d345db802b0ffe 0x1142cf820d0ab6 0x3a405885290a22 0x15bc1d38c908163))) (q (q (w 0x1074560841e81d3 0x496453804481e7 0x12bc2628a4909f9 0x14a402283f70086) (w 0x1db442d860f1842 0x1074244847b08e6 0x1004302876f1172 0x84e2af8b4c83cf)) (q (w 0x228402185cb1816 0x1004617850d0a52 0x32744398b4c8497 0x8dc10a427b8b96) (w 0xb6c12b81f10d9a 0x16ac4a88a3b0a7a 0xaf455b42158abe 0x148c0f58bd50b02)))))) (q (q (q (q (q (w 0x1bdc575827b042a 0x5c092855b0b92 0x1c040078001003e 0x270437984730e96) (w 0x12fc07986c306f6 0x79c192824b095e 0x144402283f70b3e 0x3084058850d0a52)) (q (w 0x22e43bc86c10c1e 0x222c617876f10ce 0x1004302876d10b6 0x4964d984fc801f) (w 0x22e4489841d08e6 0x24643b78ca101ca 0xfdc20084df0c0a 0xac3f487ff008a))) (q (q (w 0x1ffc0468325065e 0x3a409241e78056 0x30ec3ea834f186e 0x137c65080e51226) (w 0x8563f487ff07ee 0x307c64382110585 0x492108c2950232 0x3a410887c10392)) (q (w 0x237410a841f08e6 0x1ffc04687e903ce 0x1004015800f0ff2 0x2c4288804507ee) (w 0x3a6015880e801f 0x11a2028c34f00a1 0x174c0b34125865e 0x1bdc01a800d1512)))) (q (q (q (w 0x2aec25787c70686 0x216c29484010f02 0x183c61087b108a6 0x216c4458c2f0ede) (w 0x11cc20086050eda 0x30bc22980f30912 0x22e43b6885b1116 0x18143b7860f1842)) (q (w 0x244c27e41678802 0x12bc262816703cf 0x3cc23984890086 0x1141fb84df08a6) (w 0x22e43078c210a52 0x216c4458c2f0ede 0x59e20086050eda 0x1420f3c4df03cd))) (q (q (w 0x10c25783830b22 0x3084294804507ee 0x222c617876f0c1e 0x1004302876d10b6) (w 0x302c120833080a3 0x30bc0b38051186a 0x1db4433885b1116 0x49407486050ede)) (q (w 0x100400785f9033a 0x14a428880450b3e 0x291a007c0b10a1a 0x11ec61a8c0b0eaa) (w 0x219c45c840106ee 0x1402028c6050ede 0x25c2058c4910996 0x107448981c90912))))) (q (q (q (q (w 0x1dbc06588b902a2 0xa4457580571232 0xd0c1b083250c0a 0x137c03d8c6116d2) (w 0x114200802b086e 0x222c61780f282cf 0x1db461088b910b6 0x181430784890ede)) (q (w 0x100401587c10f56 0x1f0c26581e68423 0x30bc07984730912 0x308445c885b1116) (w 0x183c42f876f0eda 0x1141fb84010c0a 0x30f43fc421588a6 0xac1088167042a))) (q (q (w 0x114c1c0800f0a22 0x1f5c2a887e48423 0x73427e84cb0522 0xe0402283f702ce) (w 0x3c10887b10922 0x31c41a4831e82cf 0x15440e6c80906f6 0x1dbc61084c31012)) (q (w 0x1814307878115d6 0x3c0b3811901d2 0x170c2ba416788a6 0x154429781cd0586) (w 0xecc3b784011012 0x1b943c0811915d6 0x79a0e6c6050ef2 0x131423981e78912)))) (q (q (q (w 0x85629588c08423 0x1444028800f0399 0x1ec407480450b3e 0x3a42008214839b) (w 0x18143b6888b10b6 0x1141fb8210842b 0x84625781cd01d2 0xd841d48c3f01e5)) (q (w 0xc9461d8b6100de 0x22e410a8211083a 0x10dc30280510ede 0x1444022859f0802) (w 0x3e0e680e9001e 0x183c6178c2101e5 0x144402884010422 0x1dbc45c80450b3e))) (q (q (w 0x18143b6888b10b6 0xea402141cd81d2 0xcbc20e8383090e 0x10e41a18c3b064a) (w 0x1db445c885b039a 0x100430280510ede 0x59c28880450b3e 0x1672007c00f01d2)) (q (w 0x22320b3c57f045a 0x1a5c48c8141064a 0x2bac1a186050ef2 0x84600789dc839b) (w 0x302c0288515148d 0x1dbc43388b908f6 0x4740f340518c0a 0x11cc0a881c91032))))))) (q (q (q (q (q (q (w 0x107408584af0196 0xc9457584391232 0x1ec6308b690686 0xfdc200802b086e) (w 0x216c3b788b9008a 0x5463d886050eda 0x3cc43388b918cd 0x241c0e484fd08e6)) (q (w 0x308402184af098a 0x1004028860f185e 0x3c02283f70b3e 0x1dbc45c82110a52) (w 0x18143b6888b10b6 0x20ec2ab87f881e7 0xac0a8861d01e6 0x24944c840f3801e))) (q (q (w 0xc7c194891882a3 0x2542087c117021e 0x23b45bd8569047e 0xf401f8b33037e) (w 0x43c57581cd0dee 0x1b14358870d07be 0x214c02184c506f6 0x137c0288539185e)) (q (w 0x1141fb859f0802 0x1a2c07982110a52 0x1dbc43388b90ef2 0x18143b6888b10b6) (w 0x3c403802b101e 0xf60b28382801f 0x25ba01fc15908bd 0x19e41788951047a)))) (q (q (q (w 0x1163b788670ef2 0xe0a079c47f0ee1 0x30ac56f8bb3065e 0x50c08a831e821f) (w 0x3c4014117828a 0x224a0acc80d1002 0xcdc29241cd85e6 0xb6c16c82c083cf)) (q (w 0x25a41ae849e8423 0xe84207800d0706 0x1434216843109d6 0x2460438090842b) (w 0x205a11bc0ef166d 0x230211fc02b004a 0x1812125c3af075a 0x132c5d44045808a))) (q (q (w 0xaf610d837284f7 0x264455983cd02cd 0x261c4708b510446 0x175c2f68b9307ee) (w 0x298c36c41679162 0xb6e1108956858f 0xc7e1b5839b141d 0x2b72198c92916c1)) (q (w 0x12845374347893a 0x59424884708693 0x103c2468ab086bb 0xe9e29988cc86f7) (w 0x1a3c34b873f1341 0x216c5af8850875b 0x2f7c46486d30652 0xa542008113170e))))) (q (q (q (q (w 0x1b743a743af83b6 0xf7e18d887a8767 0x99a20ec35106e5 0xd5c53b4267896e) (w 0xcee19d842c8873 0xe845b082231565 0x17ac58d44538736 0x11a603b89fa88bf)) (q (w 0x1784577802312ad 0x127e63e862688f7 0x235a280c485159d 0xcd464a45158b96) (w 0xe2c3114525800e 0x632295c48309ca 0x94c4aa452f82c2 0x14de2f6842e84a7))) (q (q (w 0xe0a1c7c38f1369 0x94229ccb5717a2 0x236c32142518a1a 0x15be24a89d68a7b) (w 0x16ae42a879b16f5 0x170e2fb85e70705 0x10a2efc12908b1 0xe0a021c4b7185e)) (q (w 0x3fc49f842f081e 0x103c4bd45e78bf6 0x2ff22fdc42f085a 0x11fc20f45338a66) (w 0x1a7e07e88808c3b 0x1b6a358c0fd111d 0x11fc65846c181be 0x24bc5c846c381be)))) (q (q (q (w 0x19e433d46c58556 0x2224393871d0236 0x1004089847f1662 0xe2c2b5411b852a) (w 0x11fc36dc8bb137a 0x30841c587828de7 0xc0a1c5c47f0ad6 0x1e141eb83db118a)) (q (w 0x21b4311886b037a 0x1bcc06a80e70716 0x44c08d86ad0ea6 0x183c25b808d0d8a) (w 0x11fc14a840113ea 0xed44558bac81ab 0x152c139834b172e 0xa541d781130dfa))) (q (q (w 0x12dc307847f0802 0x61c0268b608227 0x1c9a08dc3f71252 0x219458241bd81be) (w 0x73445b8b048697 0x171c4f5438b852a 0xf6e18d80c4875f 0x257a1aec4cb06b9)) (q (w 0x3bc0b0816f0bb2 0x29c447f456b8256 0x343588add0b96 0x15ae20688d90ad6) (w 0x162c0fd825904d5 0x7ca12cc31904c2 0x2afc58241f383b6 0x2c14370884e84c3)))))) (q (q (q (q (q (w 0x84412f8cc084d7 0x1bd22c5c2c30582 0x26fc212801f0a32 0x18143b788b911ca) (w 0x1ab624c88e68a33 0x259a358c35106d5 0x100c00b8387022a 0x4fc2778145080a)) (q (w 0x3644ec8ad513c2 0x1de434b81b70902 0x1ddc39d876f1172 0x296454946f38c0a) (w 0xbcc2428bcc8deb 0x2ba45d346f7839a 0x181446786f68dfb 0xa6614c8c008def))) (q (q (w 0x1c0628184610a09 0x15fa386c32516a9 0x1324453457f845a 0x254411e82b08e97) (w 0x1524410423d85e2 0x1d3e010800c8563 0x207a11fc23f1045 0x120c23b475196ca)) (q (w 0x120e4458ba488ef 0x2cf429083390af9 0xce60f5850d0bd6 0x1dcc50880990411) (w 0x14342fe8a3b0d7e 0x2a8a3a9cb0f0cae 0xccc0ce82b9042a 0x14342f585fd15ea)))) (q (q (q (w 0x22242418714842b 0x1d5625b8a828907 0x2a8a30dc61b0705 0x26644b6833f0742) (w 0x105c561433f8a1a 0x15f62be80308f03 0xe0a3c1c653035d 0x194c40f433d867a)) (q (w 0xac40f478595e6 0x1f16454843e8f5f 0x183c436813b1379 0x8dc006413b88fe) (w 0x17840e047d795ba 0xd64266871f0892 0x4b609684588383 0x2ce222cc5550fd5))) (q (q (w 0xd4c5a747f98952 0x20661d887fa8fff 0x2d3a0dcc1b90ebd 0x178422e475f8ee6) (w 0xcc61fb8330908b 0x8141b985ad0211 0x15fc2dd484f80e2 0x200a2bfc9930412)) (q (w 0x214623f80df195e 0x120e06f84831005 0x120c45d89ab0275 0x11fc06f840110a2) (w 0x42209dc4b7086e 0x2842428c59106b2 0x12c42ac3730b5a 0x14340ab8bc904ee))))) (q (q (q (q (w 0xac444880e8097 0xcb41cb836a90cb 0x1e1e34a878690d7 0x4242d782710489) (w 0x3c415d42459326 0x40416745af8542 0x2aba080cbe9085a 0x27444c7486d8bda)) (q (w 0x21ce015880f0f8e 0x35c17987870c25 0x1e1e3e389d1090a 0xcee1c188ff0675) (w 0x42402dc05b06e5 0x1c4102887b86e2 0x32444c7d706ae 0x3f63fc897f01fa))) (q (q (w 0x22fa3fcc65d13f9 0x204a446c603041a 0x1dcc02547af8f5e 0x2c3c28685fd1476) (w 0x2d9c2f782ce8ee7 0x228633888049127 0x1d9c36c85130845 0xbcc0728aa7181e)) (q (w 0x108e2398c370f8e 0x13fc28284cb1715 0x1cb44c082950846 0x201c30781c90802) (w 0x2d9c5464423961e 0x201c21188010bda 0x2cf2211c7eb161e 0x15f41f6832f1872)))) (q (q (q (w 0x17ac2868753045a 0x1fac1658555100e 0x200c21186571016 0x108c1a9891a8847) (w 0x20143ed88a1101e 0x108e3d8888d0636 0x11620fac1f518f1 0x8b44d64459911a)) (q (w 0x7d2289cc551476 0x25e45ef82ab182e 0xa543728679163a 0x30dc27f41f583b6) (w 0x200a155c7c718de 0xb04085844b15b2 0xbcc60786d310ba 0x1e5432784af0556))) (q (q (w 0x144c2c0859103ea 0x22c42e785d11002 0x1164405865716ce 0x187c21185fd0a22) (w 0x201444687eb052a 0xb401441f58f62 0x2cf43e38c6f03d6 0x157c1ce83a1154e)) (q (w 0x1d4c11680310afa 0x17ac14a82a70c3e 0x2f62014cc9b0a1a 0x1afc51d81f10b02) (w 0x200419f8339045a 0x201c2868c9b0052 0x187c21185fd03ea 0x1ec4402888d054e)))))))) (q (q (q (q (q (q (q (w 0xa63d889810c1e 0x20140148671101d 0x3ac2ef800c8053 0xc62068b391596) (w 0x22340fac7070fd5 0x23ec14887da8557 0x25dc4004339924e 0x22342fe88030056)) (q (w 0xaac1658b470a1a 0x169a155c88d101e 0x1fac26f865d161e 0x202c155861f111a) (w 0x17ac09242ab8052 0xac089880e867f 0x342f083388847 0x8dc217833b1006))) (q (q (w 0x1f1c25380f50062 0x203c14a81db1106 0x170c3778981100e 0xdfc1be85fd0bda) (w 0x1fac21180288063 0x52c2264339911a 0x2a2c1a98b0b0bc2 0x200419c88030bfa)) (q (w 0x1fac01482ab0062 0xcfc4034031911a 0xc64c082ab0062 0x32c3e384950e1d) (w 0x19e44338bdf1272 0x15c43ca878f100e 0x16042d68383174a 0x1fac014806500ce)))) (q (q (q (w 0x1bbc40788030062 0x223416587fb052a 0xce615585fd1162 0xd3c1ea80990afd) (w 0x12541c1859107ca 0x220c3e380f50a6e 0x1784286880703b6 0x203c01887eb0672)) (q (w 0x1fec14a80290dde 0x26644682ab0596 0x264400811301a9 0x1bbc165880f0ff6) (w 0x22343f580291006 0x8ea04cc2ab0b3e 0x1f6c52789890b5a 0x261c2268a1b0296))) (q (q (w 0xd4c2e785e1088e 0xc401485fd1516 0x1fec14a86ef101e 0x223415580990596) (w 0xc60938a288053 0x316a04cc4b714d9 0x1ec206ac35909aa 0xa9c16740298052)) (q (w 0x52e2078c308227 0x2a2a0edc92713d9 0xfc41ba423b908a 0xa41d888988557) (w 0x2d1c21b85ef130e 0xb2e16487eb0592 0x3430b82a10f01 0x5d410385970706))))) (q (q (q (q (w 0x1434554819d0ee6 0xb2c3d786ef0592 0x81e2f789870ca6 0x81c1d8802b1001) (w 0x194c16587ed0f5e 0x17bc4c382c90052 0x188c4f1849e840f 0x1dfc39a831908fe)) (q (w 0x12dc0c8887f1002 0x32165c1190c1e 0xa2048c7a50122 0x186c11942cb8596) (w 0x197412881250b26 0x345e482a10792 0x14340ce85ef0bfa 0x9441ab804a84a3))) (q (q (w 0xb2c3f783b11552 0x261c164802909be 0x1fec103880f0bde 0x12e02589f684a3) (w 0x107a165cb8d0d55 0xce62398c37145e 0x1e9400680870a5d 0xfe427e84cb0706)) (q (w 0xe7c0c6433b8396 0x3403e816106ea 0x13f426583830112 0x63c65988068113) (w 0xfb41b1803d1546 0xcec52483a50112 0xce436b87c701da 0x2aec39088b910ce)))) (q (q (q (w 0x4e41a1834f06ae 0x1004014880b0592 0x12c2d340898fb6 0x2004405885f0112) (w 0x203c30788030592 0x81c2f789870cba 0x1fec16487eb0ff6 0x3b60258a0e8113)) (q (w 0x261c04486571009 0x2263fd82510bde 0x63601483b10fd5 0x81e1648b47086e) (w 0x2ddc2cd827d0155 0x264c13a80aa84a3 0x1f41288109180a 0xdcc076839f0092))) (q (q (w 0x13cc27a82cb155a 0x20145b38bb30382 0x8ec2f08447040e 0x4e40448a8b06a6) (w 0x17bc4c382c90052 0x7d2044c7fb0bfa 0x2d9c33882c9042a 0x3b63fd85ef0112)) (q (w 0xd3c1c184a50cb9 0x17bc4c382c91792 0xdc20e0c40f0bc2 0x2e120fac357124e) (w 0x21c4172880f1362 0x160409c807303a6 0x164c006802913a2 0xa409c813300ca)))))) (q (q (q (q (q (w 0xdd41c184a7100a 0xd3c37784d714a2 0x109c0fa8bc90382 0x1784207840d0822) (w 0x70623985fd0592 0x1f120e9c4eb0019 0xa44e88803096e 0x11945c488050216)) (q (w 0xcb40068383092a 0xd3c1a9835703a6 0x70444884730686 0xccc164818c83a7) (w 0x1b74014418d89d6 0x6a40c589d0840f 0x50c02e8b208317 0x81e0148119040e))) (q (q (w 0x1bbc407860f0ea9 0x4242c0818b040e 0x16bc548822d180a 0xccc07882a10bde) (w 0x30401482c909d6 0x25437d83828317 0xc040a581890f3a 0x6a40db89d10376)) (q (w 0x18d4122880f14b6 0x4e4098818b05d2 0x11cc2f789870052 0x2c275832d01e2) (w 0x1f6a04ac4370592 0x6260d889d102c2 0x6240c5c1910ced 0x20140c680950cde)))) (q (q (q (w 0x704239802901e2 0x62c014409583a6 0x16c578418988e6 0x2c7c02484610212) (w 0x1fbc006823b1496 0xb24014804b0762 0x17f444885ef130e 0xe0c1f384388097)) (q (w 0x3fc0a584a70f3a 0x6244e881bb001a 0x22442f780290096 0x3b404a81d30382) (w 0x3b440287fb0112 0x12402a887a8097 0x16e19a810080ab 0xf0c4058aa90b4d))) (q (q (w 0x21d204ac7eb07ca 0xae457a83b10dba 0x179c2fd87c70196 0xb2401487eb012a) (w 0xecc40140958bde 0x12411d87eb0f3a 0xa404a843906e6 0xe2400688050592)) (q (w 0x16c3fb82c900b6 0x224076804b0712 0x63a025c7fb0592 0x16e0b88c371492) (w 0x27a2044c1811001 0x256243832708de 0x55c10b82190411 0x12c15383c90b2e))))) (q (q (q (q (w 0x1f6c4e5880081db 0x60615984208203 0x193458f835f192d 0x2c5456484af001a) (w 0x1e542f485fd081a 0x1f6c582831b0dca 0x200c20680fd025a 0x4e402582a70106)) (q (w 0x2004254897f0052 0x6264e8802881fb 0x2ad401b894d0cf9 0xab40a3813d0332) (w 0x240c34a86a902a6 0x1f6c36f86e3032e 0x286c1068885144a 0x292c167810b095e))) (q (q (w 0xa9c09c8b231472 0x35c377880b052a 0x286a01bc04b0052 0x3544ea8b15142e) (w 0x1f1c01b831b0fb6 0x20c0c48803081a 0x12c0148139054e 0x2c1201bc80101fa)) (q (w 0x19a206ac7950dca 0xde30f80371136 0x21b400680c315c1 0xb3c4ea8b2f1416) (w 0x20ac206850d17ba 0x4e433486530f0a 0x30e02582a70052 0xccc0ba80ed1259)))) (q (q (q (w 0xb3c63d850d15ea 0x4e406188071552 0x30e02582a70052 0x1bbc04185991021) (w 0xa409c804b054e 0x205433888131552 0x55a07ec0370186 0x3f41ac83c3057a)) (q (w 0x19c440982cf1552 0xdc0618811102a 0x4e402582a70106 0xc940c040378052) (w 0x42c59e81f10586 0x3024076815707fe 0x37c14a835917ba 0xb3c63d850d006e))) (q (q (w 0xa409c804b054e 0x200c3778aa90b32 0x12c09c82a70106 0x20c40140c38052) (w 0xa409c804b054e 0x286c03b89008107 0x4b4223812b001a 0x1784167844d0202)) (q (w 0x4e42fe87ff06a6 0x106c377804b054e 0x20c0618029006e 0x80c42a40379142) (w 0x2d1c571899d06ca 0x1972041cb0f06a6 0x3b658780c3806e 0xd945878c2d1545))))))) (q (q (q (q (q (q (w 0x4e402582a7059e 0x16b44fb40fd8052 0xa8c30d410186c6 0x76c0068c83025b) (w 0x1cf462e80fd0202 0x3b40928067059e 0x17f42f5850d161e 0xa402582a70272)) (q (w 0x200c4e8818a81db 0x10bc23980fd900a 0x2162080c0290296 0x200c4e88119096e) (w 0x32c077880502a7 0xa41a183530202 0x16b41b94101882e 0x40429d85410436))) (q (q (w 0xa9c0148139059e 0x4062fe89870096 0x30a0abc0ef0295 0x261c07683410202) (w 0x24f2061c3830012 0x17f45768431054a 0x120c4004101882e 0x12c01b880f0052)) (q (w 0x265c10d8af08303 0x20144ac81808313 0x4e416781890317 0x40402582a70052) (w 0x17f41c1812d0186 0x4060c088048187 0x4b629d85ad141d 0x197409683530315)))) (q (q (q (w 0x4b64c380ed006e 0x60601b85ad0cb9 0xdd40c080651009 0xd5c0068077066a) (w 0xa9c16780c3130e 0x4b401481390096 0x86c5e7800c80cb 0x4b40328541040a)) (q (w 0xa409c80c3059e 0x1962fe804b054e 0x261c03280670cb9 0x7d2032c0370bfa) (w 0x1502061c0070682 0x30c544812d8436 0x17f407680650bda 0x111c269812e8303))) (q (q (w 0x241c1810108ba 0x16041e1818114f6 0xa409c853b141e 0x1942f680c30ba2) (w 0xb72004c5fd01da 0x5045ef825f0076 0x1b9434b8679110a 0x279417882ed0e52)) (q (w 0x37c20089db087a 0x207c41588130232 0x1b0c40040c3852a 0xdc40780c30203) (w 0x12c076834306a6 0xd4c40185290052 0x2603285ed0012 0xa9c09c820d059d))))) (q (q (q (q (w 0x12c080880480cb 0x200c01b880f0052 0x134c13587e08187 0x12c014880f0706) (w 0x1f72080c4af006e 0x20741c184d304d6 0x12bc01b804b0052 0x1a5c64683708303)) (q (w 0x1394542873f064a 0xe0c26986628313 0x60406f818908fe 0x12bc1e983c10202) (w 0x11742238a0f0216 0x12c2fe80c306a6 0x178407680370052 0x1e5449540ed8012))) (q (q (w 0x2e400686e5163e 0x2ce45648b050636 0xa426984610fd2 0x111c25780370096) (w 0x86c16741018bfa 0xf341e0810906e6 0x4e408083830303 0x1174014804b054e)) (q (w 0x4062fe8353088e 0x12c15381390301 0x17f41a984470052 0x62613587da8303) (w 0x4040c0838309a6 0x17f41a98447095e 0x173c2f080290096 0xb3c427865c8203)))) (q (q (q (w 0x4e44c3803706ae 0x173c02582a70052 0x125407e418d8012 0x200a07ec02908e6) (w 0x12c01488050f0e 0x3f4564800d02ae 0x173c2f08383031a 0x3b600480ed0202)) (q (w 0xd3c1ea83e50579 0x4e4167880b01fb 0x3b402582a70052 0x3b42cf8ba081db) (w 0x203c00485cf006e 0xd4c0a94009806e 0x32c43584a70686 0x2ab2076cb0915da))) (q (q (w 0x406196886d072e 0x55e4cb821b1615 0x242e785ed0316 0x32c0778152831b) (w 0x341a184111612 0xa410d80770a82 0x62c19681f5031a 0x54e2fe800902ae)) (q (w 0x54c1ba83ef0cb9 0xdc0ab818b065a 0x54e0c689870012 0x24014832d01d9) (w 0x4ac26c40ed831a 0x111c03b8071001a 0x30c1a98b0b08ba 0xdf42fe85e101da)))))) (q (q (q (q (q (w 0x260a9800906fe 0x2012061c0790555 0xbf401440098012 0xb3a076c04b054e) (w 0x12c15381390012 0x1e4c46040098052 0xbc4176897d1796 0xd0c12b89db087a)) (q (w 0x32b45a7875f0b02 0x203c02582950bfa 0xa408c8401006e 0x1c845cd84a082a7) (w 0x141c1ae8b0d0706 0x1fd40a985db0bc2 0x158404a89bd08e6 0x1f1c08c80df100e))) (q (q (w 0x29243ed860f0b3e 0xa5420089f510be 0x200401b8009101e 0x1d9a04ac04b0052) (w 0x1d34285868d05e2 0x326418c83150aba 0x180c30780950a22 0xdc40782950a52)) (q (w 0x2004200804b01be 0x256076820d0052 0x30dc42f8a490a09 0x224c32b80fd07ee) (w 0x27d43e380951016 0x4e440088030802 0x203c014804b052a 0x166a04ac0370012)))) (q (q (q (w 0xe041bd810913be 0x22241ab820500e2 0x3b624e83470fae 0x1894403855f128d) (w 0xbcc33c87890f22 0x202c07687c7039a 0xa9c1678b67052a 0x183c01481390096)) (q (w 0xdc004880f0bda 0x6041c14095812a 0x245d98101081a 0x2aac257818881db) (w 0x1c42f0800d1776 0x4e45b382cf169e 0x203c02582a70052 0x20c0768a7b006e))) (q (q (w 0xd4c0048bb30596 0x4b45454029812a 0x3b453d80290b9e 0xd4c0418bb30596) (w 0x2600485fd012a 0xbcc312892f1589 0x31d4312402981ae 0x26e4363403785e2)) (q (w 0x262c5c68a8e8097 0x1224400837b0666 0x289c313880708e6 0x3074179878f10ce) (w 0x243fd88090f8e 0x201a041c80f0c1e 0x1c41b040958a8e 0xe0c197836b06ea))))) (q (q (q (q (w 0x133c26884cb171a 0x201c4468b050fb6 0x202460e87950dca 0x202c257880f0012) (w 0x24404880b0a8e 0x285c3a240ed933e 0x200424d80fd9562 0x175c2ff88030056)) (q (w 0x17a4329860b0ba6 0x13442ce40ed81da 0x1e411181d112a6 0x1b245f3818711c2) (w 0x10bc31e88e9030a 0x15cc1a041018936 0x1c41918a9716c2 0x46c1b084f1000e))) (q (q (w 0x175c080860d078e 0x2efc30585d30baa 0xb2416680090bd2 0x276c40141018cae) (w 0xb9c17488010f62 0x1fec166851d18d2 0x17642e98b1b0592 0x1641a18b610c16)) (q (w 0x195c190807111c2 0x8742df410981da 0xe0c265846b0212 0x182c2ea83f70682) (w 0x1c45b080070cae 0x9c4491410981da 0xcbc1ce81510b7e 0x1c45b088e10212)))) (q (q (q (w 0x4041fb86570012 0x2f5c400410981da 0x32406587b11006 0xe0c265846b0262) (w 0x88c559839d001a 0x61c470836b0d56 0xb3425780090212 0x17642eb8b1b07ee)) (q (w 0x32607686570c16 0xf34470822312a5 0x114c1c14109878e 0x3240d485050e02) (w 0x3b432b810907ee 0xc7c537811a8193 0xfdc282870108a6 0x9c41168c0c8237))) (q (q (w 0x283c4c88923025b 0x2d04582413187ee 0x1ec44008a4901be 0x17426781d102e2) (w 0xe746348b790186 0x8b41188ab303de 0xb34491827104ee 0x46c0d482c90ff6)) (q (w 0x3242f5813108d2 0xfdc00486570202 0x88c5b040c381da 0x46e1fb85bd02a2) (w 0x167413880c316e5 0x42406485eb0236 0x4041fb86570012 0x4b42ce40c381da))))))))) (q (q (q (q (q (q (q (q (w 0x2e4c038872b0236 0x59c2eb8187078e 0x30c2f688b113fa 0x3b432b80090202) (w 0xce32980328187 0x32658a848d14dd 0xfdc098845309f5 0x112a076c0090cae)) (q (w 0x222080c4150256 0x4262f4865315fa 0x12843fa803d04f1 0x29240858b171772) (w 0x2c1444287c70fb6 0x1e543c786e50c66 0x63a08dc80b10ee 0x1064185826f020e))) (q (q (w 0xf601e81a30136 0x41e0148561100d 0xf408287c7053a 0x30941b3812b001a) (w 0x1fd41f68b8d0e46 0x202c153813909fa 0x73201ecbb9162e 0x41624482f3126e)) (q (w 0x13e4524831b0235 0x4b63078295020a 0x54e582831b1821 0x1b94227810b1109) (w 0x21dc08d8795186e 0xa5408287c71016 0x1aac006411b8c1e 0xc241a6841502af)))) (q (q (q (w 0xc4c01e84f7186e 0x182c0968b170236 0xa5408287c70bfe 0x202c0a987db0c1e) (w 0x244048109101e 0xea425f8bf8807b 0x11cc61b81bd137a 0x46e200860f01be)) (q (w 0x2e404d830b00b5 0x68c0d0804f0266 0x1fd41fc8b8d02ca 0xc4c18a811b09fa) (w 0x1f6c40582a70272 0x200c5d188030232 0x1f1c0a9803d1492 0x202414a8bdb020a))) (q (q (w 0x203c405860f0012 0x17ac04a403d8212 0x24404880b007a 0x200c08c8afa807b) (w 0x6a427d845f08e6 0x195c2dc83f701da 0x30c06f8109007a 0x151c405403d911a)) (q (w 0x267a027c809100e 0x32201ec801007a 0x17b42068c5b1726 0x15942b18b7a80b7) (w 0x35c01484bf018a 0x202c3e3808305e6 0x16c44687fb1006 0x1274307861f0186))))) (q (q (q (q (w 0x126424683830752 0x1f1a041c2c9007a 0x1fec558880b020e 0x1c400683890822) (w 0x2ae204dc60f00ee 0x13c064c33306f6 0x13a04dc0090136 0x1c4064804f8012)) (q (w 0x26c1a38237001a 0xf42f6888d0106 0x157c62888e08107 0x1e2409e862b00ba) (w 0x73436c86790d2a 0xe0c14a82f301ae 0x1fec40187c716e2 0x6a4239849d091a))) (q (q (w 0xfdc45382c90f5a 0x183c04186570b72 0x16c446820d0c06 0xe0a02dc0c3007a) (w 0x126c01987ad15b6 0xf402d880f0ca6 0x2e3420e40338186 0x2a3c648403d8706)) (q (w 0x10aa02dc3ef065e 0x309c1b0408395c2 0x17fc20683088137 0x32606a8a128187) (w 0x270206ac5c11505 0x2e544d286b70ace 0x170430880d301c2 0x18b43b88ac50c52)))) (q (q (q (w 0x1de433c829505e6 0x110a069c76f10ce 0xbcc06987710756 0xc2070c76d10b6) (w 0x31044784031869a 0x90418e81950496 0x1dc427484e50a56 0x11fc3078983109a)) (q (w 0x1ddc39d876f10ce 0x18143b6888b062e 0x23543fd40ed897a 0x41e085845c820b) (w 0x13f2084cb7b1099 0x112208dc37b171a 0xd345ac412d8256 0x4e606f8af88267))) (q (q (w 0x30a207fc0ff0ff5 0x4a451c413d899a 0x60615d87fa82cf 0x1fea081c2a70205) (w 0x3c43fd40fb81f6 0x61615b87fa81e3 0x1fea0c4c2b90ff5 0x17d43fd418b8bde)) (q (w 0x63e2fc87fa831b 0x1fea0c8c29f0ff5 0x78c3fd419585f6 0x6c60f487fa8347) (w 0x7aa0dec2a705a1 0xa9c0f741c1854e 0x78e153830c83a7 0x1fea0f4c3050ff5)))))) (q (q (q (q (q (w 0x24d43fd41eb8602 0x80e4a287fa83df 0x1fea103c96b0ff5 0x22443fd420992e6) (w 0x85e24587fa842b 0x1fea10cc2a715dd 0x3e43fd421d87c2 0x88e47987fa81f3)) (q (w 0x1fea0cec19d0ff5 0xa9c579422d851a 0x8ee1538b3e8463 0x2b92122c2a7076d) (w 0xe243fd4251854e 0x9ae5e187fa84af 0x1fea137c4eb0ff5 0xa9c5e042758de2))) (q (q (w 0x9e615386c884ef 0x2fc213ec2a708f5 0xe8c3fd428d854e 0xca449081dc853b) (w 0x10842e389c6853f 0xa8e1fa80ae8543 0xa9640d8009102d 0x2392153c7190281)) (q (w 0x2e62155c0e703b2 0x3052159c0d90356 0xade14a82c3163a 0xada15cc0db0cf5) (w 0x7640eb8979062a 0x1214069860483af 0x12d407084e481a7 0x18143bb873b01a6)))) (q (q (q (w 0xac41140d3890a 0xba40c040e1854a 0x6020ecc62b03aa 0x20a0c8c191032a) (w 0x2b9a041c40d0bee 0x13411182750bc2 0x656137836b06ea 0x201a111cadd1101)) (q (w 0x1c8c5c6427596b6 0x2ecc40442a597d6 0x2e448f800c856f 0xd345f585cb085e) (w 0x113c1f184cd0612 0xadc1c142bb881a 0x12400642b78576 0xd4c15280b906da))) (q (q (w 0x2e4c2e588091472 0xadc1f6832d0d5a 0x1d9445742a5881a 0x152442142b78a52) (w 0x9d215bc2b7106e 0x2bb440682a50a92 0xe0a13ac32d081a 0x8ec0cd8ac912ba)) (q (w 0x9d4206830902de 0x113c01783828337 0x172c2e98ac90476 0x1132017c275081a) (w 0x14e40978c2514de 0x113c4b083828577 0x301c0e842bd86aa 0xad20e8c3f709fa))))) (q (q (q (q (w 0xb8c58986410cb2 0xf20b6c16d045e 0x1240e8816d08e2 0x10ac00682bd088a) (w 0x172c2e985ff1592 0x9d45ad840d0576 0x13240178b5c807b 0x95c05c844f0706)) (q (w 0x32005c2750016 0x2c5c20685cb1592 0x32017c00b007a 0x19620b6cb17043a) (w 0x2b2c27e84ff07ee 0x5b408182450336 0x2c01e84cf005e 0x14e4006400b881a))) (q (q (w 0x3409482bc805f 0xf613a8be901d6 0x2d6c15285ff056d 0xd5415e804911c2) (w 0x3bc56e800d04ea 0x3bc017803d0016 0x103401e800b15ba 0x1c2c216400b84ea)) (q (w 0x2c21785cb0a72 0x11c2017c275081a 0xe0c2648b5d0182 0x172c2e68309005e) (w 0x103413a800b085e 0x1ee41c5883a8017 0xbe2a487e30f9a 0x1f4c3f3838b108d)))) (q (q (q (w 0x552017c02f0f7e 0x65c0cc864f04d2 0x183c2b485670166 0x76428d403d8636) (w 0x1722059c8670e8e 0x2fca01ec60f007a 0xc4401e829b0c1e 0x1b8c37286a90f2a)) (q (w 0x113c08583a9086e 0x15a418d81ab0a12 0x1304100403d8ace 0xa6c0fd815511e2) (w 0xf416089cf0b8e 0x106c05985690ace 0xc9401785e50752 0x1034085853f0862))) (q (q (w 0x1efc2398a6f099a 0x142424e87d30246 0x183c05c8b9f1072 0x1f9c18d849b108e) (w 0xe0c061844f0256 0xbe0058499091a 0xbc348867511c1 0x1f4c0d5810b14de)) (q (w 0x1f9c09187bf093a 0xe0c061844f0256 0x252c0058499091a 0xe0c22780b9173e) (w 0x20240058499091a 0x126424683830e3e 0x20fa017c40d0016 0xbc247403d8eca))))))) (q (q (q (q (q (q (w 0x113c38f80b9173e 0x123420683830186 0x2f8a017c00b0932 0x210c2a388390666) (w 0x21e43a740b38a7e 0xccc57380c186da 0x10a40604123881a 0x48c3b280b28183)) (q (w 0xc242ea8123007a 0x29bc06184cd0e3e 0x126c2068383171a 0xbc0058499091a) (w 0x4bc0248372807b 0x113c01e83f7005e 0x223c00640b3869a 0xd3429f840d0182))) (q (q (w 0x2c0598b170183 0x133401e83f7005e 0x2cc1ad80c08167 0xfdc017800b099a) (w 0x123424c8383007a 0x8d421f400b8016 0xbe445885b14c2 0x2d2a01ec18b1635)) (q (w 0x6ac14787c700f2 0x2ce3ed81a90306 0x1a5c0a2805d149d 0x2440686050ef2) (w 0xfcc005880101be 0x133426483830166 0xe6c61540b3899e 0x30626684c90706)))) (q (q (q (w 0x2440684af113d 0x1654142822c8187 0xc6c061880f18ee 0x133c3ed80b30182) (w 0x2ce26684c90706 0x11e4060c59915c5 0x2cc061c009101a 0x43c40340b3899a)) (q (w 0x2440685570186 0x2ce26680b30fd6 0x11fc212838f0a31 0xe4428c40c38c1e) (w 0xe0a091c8b9137e 0x1c42097ca6f138a 0x7020aac9031172 0x26a4123802d049e))) (q (q (w 0x5b62ea85d7193a 0xdd20c5c1a30a45 0x12143b8419794a6 0x66e07a8ae68333) (w 0x6ae5b188570e25 0x19ca0e8c3970959 0xe0a0ecc2f3090a 0x147c1b88399077e)) (q (w 0x103c2f083330bee 0x6ae0d58b6310ae 0x12645c68a150705 0x1bc558833306f6) (w 0x6ac07b8b63001a 0xf9c50a42018bee 0x2940f0808a845b 0xc841738cbb044a))))) (q (q (q (q (w 0x178c0f1814d033e 0x25a4230846508c6 0x15c02c805307fa 0xdc4623839703a2) (w 0x7bc07181350c62 0x8040378b2d15ce 0x17dc07b8b63001a 0xccc0d5819b1562)) (q (w 0x15c166880c80af 0x6b425c88b480af 0x1f4c42387e703b2 0x153c404408b9062) (w 0x2cb440587eb014b 0x3dc5b1800d00de 0x6ac02b83330bee 0x38e54f837480af))) (q (q (w 0x6ac07b8b630019 0x7dc4f341358bee 0x1f6c4078809100a 0xb340a6809b0fd6) (w 0x2cb41fb8ae703de 0xe0c249846508c2 0x3dc07183e5072e 0x6ac5588b630bee)) (q (w 0x15c037837106aa 0x26c04541d98666 0x76440180cb029a 0x1184232849306aa) (w 0x1bc1c18b2d06e2 0x2b9c0cd81ef026a 0x2ac41cb83d308e6 0x3dc07183e507ee)))) (q (q (q (w 0xccc5b185f70356 0x53404d408b80ae 0x20140d98738826b 0x11cc573819b026a) (w 0x11841fd83f707a6 0xf941cb838308ca 0x2d8c2fb80f701c6 0xdc41aa81ab1562)) (q (w 0xccc0378b2d00ae 0x26c0d940578116 0x1be3f887390352 0x6ac07b80570019) (w 0x1ce202bc5f716c6 0x22e3d587990376 0x26e3d486fd0f81 0x1f4c3d384b70371))) (q (q (w 0xfec2d888b1108e 0x38c1108af681c7 0x38e1fb8803100a 0x1f2c3cf86fd0f6d) (w 0x1bdc3cb873881ef 0x17402b809b00ae 0x175407180f70116 0x1f411d844905b6)) (q (w 0x11842498ae70042 0xfec1f28383081e 0x1741e9839707ee 0x15c199837106d6) (w 0x32c472408b88e6 0x754256840f15ce 0x311c1b08af5024a 0x22c2fb8437004a)))))) (q (q (q (q (q (w 0x754472409b89be 0x11cc4c1855f0a46 0x32c302876f10ce 0x2d4c4ea87d5173e) (w 0x253c0a240e38666 0x18143bc86970e72 0x32c5c18ac481ef 0x2c8c496413585e6)) (q (w 0x3da0a6cb530666 0x5343e080f7836e 0x2e7c06580e3026a 0x38e23980570666) (w 0x31fc3e480f70f69 0x15c199809b01c6 0x126c3a8409b88e6 0x75446d8c2281c7))) (q (q (w 0x1edc623836115ea 0x22c02b88330f96 0x28c2071c09b01c6 0x3de27c819f0306) (w 0xf1c1e583c90b7a 0x2ec1c18079043e 0x32c081823b0382 0x147c5738023049e)) (q (w 0x17dc2ea85d7193a 0xdec1fb80570666 0x4d6395805d0932 0x19e28680670705) (w 0x66e5ea82210381 0x3dc28181a91461 0x3de02e83f700f2 0x28e28180a30b79)))) (q (q (q (w 0x28c2d984f90155 0x148c12980f700fa 0x2ec05c80cb0336 0x61c02b800d1676) (w 0xf2c19983f716f2 0x126409a806706c2 0x22c071872b06f6 0x8413e8ae680cf)) (q (w 0x1ec203ec33300ee 0x38c395807d00ce 0x157c014406780ae 0x175428f80a38c1e) (w 0x1edc19985f702de 0x16ea05dc0570016 0x702071c4af18a6 0x222c0718243043e))) (q (q (w 0xe840ea8c230da6 0x2ec23084ad1922 0x2e7c1b3807d0476 0x1edc3e5814d1066) (w 0x19c005808b00ae 0x2e405d40e38136 0x183c01440b9973e 0xb405185228053)) (q (w 0x74423080b9001a 0x1f2c3db80e306ea 0x2e7c005814d1066 0x15c199809b00ce) (w 0x211c01487d280cf 0x157c2d889fd0f7e 0x8401683750a46 0x865cf80570666))))) (q (q (q (q (w 0x211c41889330fa5 0x15c010858f0f7e 0x702010c00b173e 0x8c648878b00b6) (w 0x12b40e88c9106ea 0xd4c0a6802108c2 0x19c04583330016 0x8e033880c8043)) (q (w 0xcc32b816d1161 0x19442db40298666 0xf240148c470ada 0x2464a836106ce) (w 0xccc04580210046 0x27c439584ac8043 0x4dc14685e100e2 0x1c13c827715ce))) (q (q (w 0x15c19985f70042 0x10444cc81028043 0x84215842d0bc2 0x8602b83330bee) (w 0x27c40388b270705 0x17842078219001a 0x17dc21586d5046e 0xdba011c0210666)) (q (w 0xe0c10c800d07ca 0x1ac2014c3330822 0x2b9a016c38307ca 0x125401680291102) (w 0xccc0108023094e 0xa403e81968053 0xccc0108023092a 0xb40ce800c8043)))) (q (q (q (w 0x24fc573814b0bc2 0x8413785f701fe 0x9bc00640238666 0x1d02014c3330042) (w 0x852016c02d07de 0xa2019c19d0bc2 0x840198333005a 0xb63a485348053)) (q (w 0x2b9c02dc1890a45 0xa420783330042 0x1be1e9806e80cf 0x200c42380991061) (w 0x8c033855f00de 0x11cc0a7837b0702 0x1d041fd83d308ca 0x342ea8b110a1a))) (q (q (w 0x9ac230826f0066 0xa420783330042 0x182c2d8805a80cf 0x62c2da829c80b7) (w 0x16c026805900ce 0xcc00687410baa 0xa42078ae704de 0x1362fb83330042)) (q (w 0x1efc41881b711f1 0x19e02b88030fa6 0x67c5f081b30f3d 0x29fc3f8406f8352) (w 0x1fcc03781450d2e 0xdec011805700ce 0xf4c23284730196 0x1184588850d07f6)))))))) (q (q (q (q (q (q (w 0x1d042ea805b04d6 0x1742fb840f15ce 0xdc4023804900e2 0xcc014800d009a) (w 0x8e199802104de 0x2b9c011818912ad 0x860108029081e 0x58a011c1190729)) (q (w 0x4645fd8bfd074e 0xa6445885b096e 0x71c103403381b6 0x3bc59d404d8c6a) (w 0x19e036822c80b7 0x2e7c10e80f10019 0xdec5c6819480df 0x1b340ae407d8666))) (q (q (w 0x12dc2c188cc8117 0x233204cc85b1116 0x26e445885b096e 0x2dea051c3f71865) (w 0x101c59a40b98ace 0x75415040bb914a 0x37c28f8521064a 0xb140fc82f681c7)) (q (w 0x2212077c1150422 0x602020c9790082 0x39c14f40f7936e 0x18ec503863c81ff) (w 0x222c3248978826b 0x198209bc31910ba 0x1bfa0a5c10d022a 0x52c3338bf50076)))) (q (q (q (w 0x53646986b30d72 0x57618c80451285 0x5b61c1833d1531 0x1faa0a6c2950299) (w 0x354317416f933e 0x61e06f8a3c81ab 0xdb20c4c3551549 0x68c3f5418b94a6)) (q (w 0x66e257872e832f 0x320cfc0211025 0xb6451f41a3968a 0x6ce18c8c728357) (w 0x203a0dcc0091045 0x8fc07041c78bd2 0x74613980e881c3 0x18220eccc2101d1))) (q (q (w 0x2fc05e41e38016 0x14602880e8817b 0x242026c6370099 0xa243f540918386) (w 0x7be14587ea817f 0x1faa0fcc28f0fd5 0xa0c3f54201850a 0x1e603c87ea840f)) (q (w 0x1faa03dc07b0fd5 0x8143f5407180e2 0x7860f087ea840b 0x1faa0f2c1e50fd5) (w 0x86c3f5407780ee 0x85611287ea8423 0x44a0e0c20d0381 0x8340de4113841a))))) (q (q (q (q (w 0x8365c6836a837b 0xdc210cc7890c45 0x15c400421b80f6 0xed405d421f900e) (w 0x99c5d28bfd0a56 0xaba05dc60f096e 0x88606d8141002a 0xa8a112c3f7149d)) (q (w 0x2874195422d83f2 0x1434d815f06f2 0x202002c0b50072 0x297c11384e707ae) (w 0x26141c98769000a 0x1a0c36c890f15aa 0xe433089a50c86 0x312c0aa8691028a))) (q (q (w 0x190a002c0b501be 0x37c002817f1146 0xaa42e388c6800b 0x4600a80170022) (w 0x1a8c46288b312b5 0x514008800502fa 0x1606f81550d22 0x98c54984bb0c9d)) (q (w 0x22cc58e897911a6 0x1a8c42e888b118a 0x4618c80df0d42 0x4e452f858d0c9d) (w 0x22e43ca8ad50726 0x202200bc6df0dca 0x2d640680398012 0x1bcc00b897903f6)))) (q (q (q (w 0xbac17786c70632 0x25e4131864e802f 0x1c7438a86e51116 0xde41bb845b0272) (w 0x4400b817b02be 0x1b1c18c869901be 0x139a008c2eb05de 0x1a1452f8081013e)) (q (w 0x5c1c684ee802f 0x22e4353873702f6 0x170416f841f0e3a 0xbbc06f81450022) (w 0x297c32740118d32 0x149c19385c104c6 0xabc56a898512f2 0x240c45c885d1116))) (q (q (w 0xc6400886910d1e 0x1c640a586c70d66 0x37c0868115052a 0x203a008c2ef05d6) (w 0x2a1a00bc80b178a 0x20614a81471212 0x4440db80110009 0x222c39f8a34800b)) (q (w 0x1a5c1778b7b0b82 0x218c4f583270d1e 0x143b58725030e 0x6dc06c82950102) (w 0x7bc10082328023 0x4e603d8372813f 0x51e40884cf0fb9 0x11e05780470155)))))) (q (q (q (w 0x46455d85310ccd 0x9407040ab8b8a 0x55a057c4370462 0x14342cc83c303b6) (w 0x3861a9860115c6 0xc3a0aac8ff15b9 0x2a920abc50d03ca 0x702024c3550092)) (q (w 0xcbc645417b8f16 0x2a412681d282fb 0x7e40298059042a 0x14e00383fb1442) (w 0x7600f801d11d5 0x20ba02cc2ed1539 0x237c2a680a98042 0x845ff417f905a))) (q (q (w 0x16dc100859c830f 0x1dec1ec41c19956 0x76e13d8c8483a7 0x23bc380893b0a09) (w 0x21405f825483df 0x24c1c1408583c2 0x11e02380ad010e 0x48a049c0970705)) (w 0x18143b782950c5a 0x7865c6846c8247 0x42c5790109 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,240188176051400109056919265284),(4,2040039),(5,15101255893),(7,123703179010133),(8,250093207781378750548931747865),(9,1261025489527685125),(11,136897520074838),(14,169329421623301),(16,16175112405),(17,3210003713942310035476),(18,139102516093015),(19,66800826099900788803485832),(20,15237447501879384940548),(21,16979255381),(22,15237506057474526461990),(23,1860113646005968918),(24,118211392823449),(25,124825169935403069265354773),(27,114859316620756203868667949),(28,2039910),(30,1121528813467656244),(31,8519310259524510082935830234759186),(32,170428463489031),(33,7748727257364504737702727167656012),(34,68727597342765),(35,539804727765020336780639010951),(36,1108003720128438407),(37,767540355736882244148569251861),(38,76473450416678704055296052),(39,16712073444),(40,544997133670604885),(41,72846193000175741151125544),(42,1040451373978804359),(43,15369674905),(44,1387177408666705940),(45,125908376854675),(48,72845455265533977341075592),(50,3557105689),(51,113812608000135),(52,1035953268821663768),(53,1035953273653952553),(55,1031442526463115316),(56,9195020328),(59,9195003944),(60,9731907624),(61,10268778536),(62,125909182619700),(64,30528771529014056549818373),(65,8449599697538193727694),(66,76473007546182902513541160),(68,16980295892),(69,7139687984254185859946244645060637),(70,47834460495903),(71,9961593115210722435078),(72,923325345322647697),(73,981896879624298639),(74,15301746791),(76,15237519568273341603862),(77,1860047125753815062),(79,132503634845736),(81,8892344075504248422557),(82,15435964457),(83,1387164214594281513),(84,1031447474265260128),(85,103374595022301687643021337),(87,9334737114967692730421),(88,9445746396065931976861),(89,1040455223947747353),(90,983142),(91,15301664809),(92,37782953708078276014497836),(93,63478344985992275992593129074552659993),(94,74357940935341591244218515),(95,97318390079528),(96,1080990919531618510),(97,63145226128570329490770957093665341460),(98,3210012724991264759828),(99,14020088513050473570349),(100,495449288881725465),(102,2515249074903823188992562502352900),(105,37783396411919995588902941),(106,33249039131141550169653268),(110,208919893876844),(112,1080990919531618450),(113,6896781910058950629535139049676825),(116,8322211925),(118,563016480385048607),(119,767541564957876785553988591623),(120,117107988783156),(121,4612235524108890841148),(123,6896623436806820511134950149881908),(124,990910129816936500),(125,86321663090740),(126,633901773896676373163667005650),(127,12545173134338767101957),(128,1108007568553533587),(129,5756068780064155664437),(130,3489988632),(131,127008023134231),(132,115457027882603361803534380),(135,1085494519159070935),(137,10200981545),(139,15090697706921468829704),(141,8449622217735689380000),(143,12618969113984703545351),(145,37783396479476740926119956),(146,1099010815733571789),(150,999917328065093779),(151,1085487371393794184),(152,633901471333117019188083982540),(153,968387732492722311),(154,633901773896676373164203671724),(155,227057338851375),(156,114362498097192),(157,633898142506869397581830987801),(158,9187564039927376830671),(163,8302039252440206442526),(164,9445746396616157946009),(165,213856689512452),(166,51513832512100668087457876176703528964),(167,139102919499972),(168,77380550699847784177729733),(169,4612194981813686624281),(170,117111814070405),(171,1040457422299242536),(172,136354543091924),(174,1819522977055105077),(177,124825354434387695450136580),(179,1040449725718012039),(180,139102583201876),(181,1080981566433968169),(182,8892362087703264919685),(183,16710533160),(185,1080990364876087324),(186,139103590695117),(189,72846267057383956348837929),(190,132506520756360),(191,1035951073892704352),(192,9002857882567748780084),(193,86871082541081),(194,12684795956),(195,9298244507117942702201),(196,1108003720128544903),(197,1085487370252877960),(198,16980549684),(199,16443547700),(200,9002853371271070253108),(201,1387155418501259293),(202,1031441426616451124),(203,125905154768936),(204,4612235524108890636317),(205,25637412923),(206,125909249073204),(207,1085493419310841940),(209,1040449721691324548),(211,1135039062928752761),(213,210014103380027),(215,1153060607929049303),(216,125905155432500),(217,210014909112367),(220,136903559790678),(222,16643432489),(224,633898146602645627224366620712),(227,16712114300),(230,11363757328498918924313),(232,3763572688035064102965),(233,9445872508951535780004),(235,11437220039022711447577),(236,1878068120661958733),(237,77379554494589265062920351),(238,11363649242107861958661),(240,8302025744948516880543),(241,9335137992516717559984),(242,125905155432488),(243,1099004218327728261),(244,139100905775156),(245,103915526193180),(246,170428396429350),(247,9445800442560465469600),(249,130870832114194737724071958),(250,1108012517094359175),(252,132503030603816),(257,968391031027605556),(258,127004801294376),(259,97318524297256),(260,968361341596360756),(262,123709689479364),(264,11208302632),(265,1099005318040944749),(266,792724804889280552),(267,77380587498732847335899188),(268,1945623766688956508),(269,108864805740584),(270,118211795263540),(271,10268475476),(272,93097618525725993520513029),(273,990909026547179654),(274,1085494518890553480),(277,220455974060076),(278,72845344517507293060857896),(280,1139537709519003701),(283,1098999269652930707),(285,5756068781163868618805),(286,14020912673427523215380),(287,1139537163924217958),(292,1261055726097432584),(293,210015110176847),(296,9150305720623023947829),(299,120960574447668),(300,15681453008141989330991),(301,127008492937426),(302,1080990369439285289),(304,66524010504217),(306,1711436585126035507),(307,1720443783642538031),(310,9445818456959310487711),(323,12986944728737727643665),(328,712735),(329,1035911484762562584),(332,15385134050510213914643),(339,14647975816166285312004),(341,544982287713116165),(344,1026938370905661526),(345,4464494888850414575638),(348,11363433067675876794373),(351,1108007568553976006),(355,11400231966485950660616),(357,123709689479301),(361,188022595969046),(362,1139528917520195732),(366,30829748429675369062522886),(368,130870721258093759498174490),(383,47834259046431),(385,6896328780477671077391603794493444),(388,1108009217821393103),(408,9445818456957900816520),(420,68010268689594547740868765),(421,563003283292282905),(430,9224385467181551575197),(436,990909030036832393),(470,1265564827444174880),(471,27808430027330176501858324),(477,118210855846020),(478,9445746396615687774361),(482,154484739457046),(488,1121516718168203417),(490,132506654990502),(492,1139543212245663908),(493,3210003713942242926612),(495,1720545488266321942),(517,14757823148216879308818),(524,113260906021007),(537,1031445275242373267),(538,1130537661654278292),(541,1720437186975457367),(544,85770296074293),(554,1531276106215890964),(556,136896781787160),(558,127008023134358),(559,1121528813736173783),(563,74357203016031898994720918),(566,8302025743298779676831),(571,37783027504065619404734508),(572,16107995257),(587,139103053660317),(591,7707625171273715408988742604931100),(592,1013431975707672733),(600,4612122917624860639254),(621,563017029335293981),(622,66526963294233),(625,1139536613564719249),(640,12987070831176628543513),(650,1112510068535476429),(657,129757741613220),(658,1035945576334688389),(661,114860939934234693262360653),(665,103367253218159251729735705),(670,544982288182976537),(673,1837521980522930254),(674,3579060196456140087321),(693,999917329071726749),(695,66196547783641049131622548),(698,15385147574503101579341),(701,139096341798996),(709,93696326087411108552081430),(714,1139543211977056432),(716,1080995317578129614),(725,115456585160745593109839916),(740,1878068121400131634),(771,1080989269927862368),(777,10330568523584135995417),(782,12544348973407935283220),(799,1153060608667254972),(818,216055242866692),(819,170427859386390),(821,213858904293420),(822,222652312633348),(828,3547445),(831,1121528813466673185),(832,188022797295635),(835,1080947481573138456),(836,3318031),(837,3547409),(838,216057927548972),(841,29319845686869884097708052),(843,3547417),(846,3318043),(847,117108525670534),(850,3514653),(853,13960265861),(855,3318049),(858,3252517),(862,3252519),(864,4612122914324513988633),(865,4612122915425703338009),(866,37783433282871452972195881),(867,217707194990636),(869,222105241501740),(870,224854020571180),(871,16108011641),(877,4058905787589032694204136238400230934786179092),(880,3137847),(882,3547447),(883,14647120165776485146642),(885,4575067281746162974748),(886,15435866153),(889,544988886930268185),(890,58492928527078490931552604244706271252),(891,4612231007312170688537),(892,3252585),(897,10330721645971466559493),(898,224307217989731),(900,1085494518890045575),(901,117111210000518),(902,129757740572709),(907,9445872500154771832991),(908,218254736023556),(909,2140029502323630850052),(914,10330559516384881221654),(915,3468402264857574031380),(919,25636356155),(921,1085493419378278533),(925,3514721),(929,68725315641375),(933,9445818456959310586071),(936,1139533865389334624),(940,102761830920014322454470676),(942,1135039062794535033),(945,3481969),(946,131956832239737),(947,36875853429412795251048468),(952,563017031751532604),(958,7637744768021773295752),(961,1139547610023682263),(966,309519166071345247860969291820),(973,1720437186371412047),(976,15436906537),(1000,12618036868861837647879),(1003,1098999269652930694),(1004,34155733495824480477560849),(1020,9298280541413258748117),(1022,123710025072799),(1036,8412152194057900466201),(1044,65978281811992),(1050,1153060608063275196),(1060,125907370049669),(1061,309514329740841444447195701270),(1064,1085494518219399334),(1065,1878069770868924493),(1069,3383639),(1070,3383607),(1072,2287634973514098982932),(1074,1531277205459083284),(1075,3416445),(1076,37783433305411993916112928),(1078,1121517267924459716),(1079,37783433323428041827393568),(1081,5755821047995695308822),(1082,10330613578271906013204),(1086,1013431976714281105),(1090,170428463489046),(1091,1139531116677685405),(1093,3383679),(1098,16711360552),(1099,10268639272),(1101,141303955292256),(1102,10268082216),(1110,4058720597062372016160),(1112,140754200477909),(1116,3416405),(1118,2892085),(1119,8053391384),(1120,210015110414430),(1121,1720443783441145871),(1125,9076811512392851906713),(1127,3088693),(1128,68727597662268),(1132,122060220391559),(1136,132506252263560),(1137,3468379719917845553172),(1138,66524010545172),(1144,3320765255823988736044),(1146,1139531666433941652),(1147,960734561463297069618152284164),(1150,1139527817807241364),(1151,121510330744989),(1152,13758939272),(1153,3416373),(1154,1153060607593439420),(1157,1108003719927292039),(1158,117111746961555),(1160,88521223381088),(1162,3449209),(1163,1035953268822319128),(1166,1040398040215044121),(1176,4612122896731656658969),(1179,1391681012522254396),(1184,981901830580838548),(1188,117108257235078),(1201,36876406926329292692013126),(1202,549490835746865190),(1207,169328817643556),(1210,1139547610023633084),(1212,170428463489062),(1214,3514711),(1215,139102516387987),(1216,16711360564),(1217,208915598770268),(1220,563003283091013663),(1222,140754200477925),(1224,77380550699847784177729740),(1226,3468379744108309430294),(1227,127008761372838),(1229,12987016787982039588881),(1230,127008962699430),(1233,4949474988139360190908788021829652),(1234,218254266122244),(1235,463918595878305799),(1239,16107118633),(1244,983018085083673099553510465557),(1245,1387155418031357977),(1246,37783433354950489835978772),(1248,217709342736460),(1249,1711436584052219964),(1252,382835107532365849),(1253,436895896656142361),(1254,67103020796430335752716433),(1255,170426852696089),(1256,85768416796697),(1257,5054687120266182729750),(1258,139103053717710),(1262,15436906617),(1269,27808430166941764950343700),(1271,8781650092015765151889),(1272,1099010815599329485),(1273,1387177408263856153),(1276,1085494518889906311),(1278,140754200223957),(1279,170428463259667),(1280,1531277205727518788),(1281,1585320401255530525),(1282,1585320401255964704),(1284,13023815693936053395461),(1286,88521356574736),(1287,1026937277233332422),(1289,210014103674911),(1291,139102516822221),(1292,1004420928229703839),(1293,122609976574111),(1294,841829755485587614731245502468),(1295,7674638256169058181253),(1297,1396149972701011993),(1301,68727597793372),(1302,1711436585461653596),(1305,130857387704535),(1306,14094897806459651350560),(1307,544988887400054815),(1308,127008023158934),(1310,18135842874288826065534996),(1312,4624914339080907636745215457599633),(1313,33853944789827131569438764),(1314,16643334169),(1316,123705862897692),(1317,127008492937429),(1318,210022760923230),(1319,127008023117960),(1321,16175022289),(1322,563003282285649945),(1323,1026907584580165662),(1326,222657614962764),(1327,217709812637772),(1328,1860038328989302806),(1330,11474018942780788867080),(1331,12987070831177568526368),(1332,12986944723789791100945),(1333,283760315119009820),(1335,119861197504711),(1336,1108003719927685279),(1337,1040453574142902404),(1338,6287802010311379885769544899379204),(1340,981902929958150280),(1341,1026937276561686660),(1342,62870636590033325060661384),(1344,968361341193601156),(1347,12544240884268098854917),(1354,1153045213557817503),(1357,15301812337),(1363,37783433354946639397535773),(1371,68727597809726),(1374,544986138151632964),(1378,169328817643540),(1381,1121517267790217349),(1382,3579051193653321211926),(1384,76473708756679523212951740),(1385,10330613559580208341014),(1387,36573769570975876607320084),(1388,4612077878327770497053),(1393,130857387729111),(1398,1121517267790217412),(1402,127008962683044),(1407,1108003719927685270),(1408,1121518367436087446),(1409,139104933036257),(1410,170427859329049),(1411,1139547610023633044),(1418,1121518367771648213),(1419,123709487833223),(1420,74357129229057803179778183),(1421,1121530463808921815),(1422,170427859460137),(1425,139102651064525),(1426,1387177408263856148),(1429,118211392823431),(1432,1787975784867209222),(1436,1121517267924459668),(1441,68725181423645),(1442,127008022667411),(1444,9187469458837173674137),(1445,72845344589573134576918664),(1453,125908847091925),(1456,132506252247176),(1461,123160269267102),(1462,9335178535360133562461),(1463,9445732826435660513304),(1464,65976536465431),(1466,12618969113984703447062),(1469,405366852517617708),(1470,9445872513898733871156),(1471,115465919294318281243648078),(1472,1531274456545533971),(1478,15101280465),(1479,1396172512890789919),(1481,1099002018432434381),(1482,1697904893777821703),(1484,544953148775776276),(1486,25636487227),(1487,125908511531156),(1490,1720443784515035223),(1493,76171329727819428086292676),(1495,77380587633871625771253917),(1497,127008694296791),(1502,1035953269224972318),(1503,139104932995287),(1507,3763487110841554223108),(1509,3505273228957730586668),(1513,7896165820435117408342),(1517,67077121941551),(1522,767560607753329674936702705717),(1526,1396163717401845785),(1527,118208171532420),(1530,10330559516384411435016),(1531,1108005919286091926),(1532,37783101318059662709833774),(1545,6287802010311490584249486452924437),(1548,1720442134777831503),(1549,9445818456958840709280),(1550,1720443784716410974),(1563,123709890871453),(1569,9445818456959310078105),(1572,1040453574142976132),(1574,563003285574238233),(1575,141304224686176),(1579,9445746395515907735711),(1580,1697904893777846279),(1583,59243416400319521383055493),(1586,10330320810210796642311),(1589,88521223381022),(1590,123705863938078),(1591,123705863905308),(1600,87421443301508),(1604,9335137994716412084388),(1607,132505447014536),(1608,132506520756388),(1609,139103322218702),(1610,1035945575193837702),(1615,123709890928846),(1617,37782363340203724858834988),(1618,12987016787981905371153),(1632,4575067281746162917404),(1633,4575076290594685100060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687402 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd220fdc33718bd 0x21f40e783730922 0x3da0e7c3f900f2 0x148c29083250bc6) (w 0x8062af80f7831e 0x22e443389c30c39 0x1534412422788fe 0x8061748200845f)) (q (w 0xd4c10d83370345 0xe0a102c99d040a 0x1c34212423587e6 0x22e43bc8679055e) (w 0x83c47242438ede 0x341dd8b18848b 0x1ce03981fa848f 0x7ee3b882410c45))) (q (q (w 0x5ca120c2a70d8d 0x1d9437b8b5b11fe 0x21c1164173834e 0x21e3e3879d141a) (w 0x199a0ccc2f30331 0x1ec647422d8e32 0x1f1c0d687da849b 0xda4111823a835b)) (q (w 0xdac02a8077072e 0xcb41a98a3906e2 0x2d2c04980ac80ab 0xfac1c140938386) (w 0x24e0fc8b4b0126 0x17c42b6850d01c5 0x38e0d586ea815b 0x6ae1568cc3055d)))) (q (q (q (w 0x1c62049c1c30125 0x1a5c33c872503ba 0x112a111c0df052a 0x148c2f081e51502) (w 0x17fc197857702ea 0x1dc424417591b2 0xe0c28780bc849f 0x94e32b874a817b)) (q (w 0x4f432b83bd046a 0x34537824e846b 0x2120bac8d902ea 0x7940f34085860e) (w 0xcb405e41e58bd6 0x8ec0818aff16b6 0x21b459c8acb0bda 0x2f62ff8009081a))) (q (q (w 0x203a081c15f02f1 0xfdc236415f9606 0xd2c48587da82f3 0x1034402880f0f62) (w 0x2f411b800d0bfe 0x11cc2068acb0bda 0x203a0f3cbbf1002 0x79c11bc80508fe)) (q (w 0x8dc40041e7977e 0x2542398b5a8477 0x79c004880b1012 0x266c45e89ba849f) (w 0x138c291879d03aa 0x1f6c50d832f0aee 0x29212ac4af1396 0x9a640582638012))))) (q (q (q (q (w 0x1f6c080888702e9 0x17fc12a82691396 0x29e20bac80b0f62 0x5d404a42558122) (w 0x1f1c00488091016 0x93c40088050902 0x17fc4c6417583ce 0x9ae3fc823a849f)) (q (w 0x1cfc18c86790355 0x9be14a84ed115a 0x20340f3817504d5 0x1324266808282eb) (w 0x79e2c3878c8107 0x1f1c400848902bd 0x2f623985ff017a 0x5d440685ff02bd))) (q (q (w 0x11c42ed81e482bf 0x4040b2800d0826 0x31b43ed8b1703c2 0x2440485ff02a6) (w 0x24404809502cb 0x1f6a0f0c4731016 0x57c0f084cf02a6 0x1ec4404880b017a)) (q (w 0x2f60ba880d0012 0x202458a8083016d 0x153c40540838012 0x2405e880902bf) (w 0x272440040bd901a 0x6a43d887db13fa 0xfcc27d8505099e 0x4f432b82530706)))) (q (q (q (w 0x11cc0ba880d017a 0x62209ec897017b 0x2b2c075800d0252 0x1204400840d1672) (w 0x20142ff84730f8e 0x9a2075c0bd101a 0x3ac5a4823b177e 0x2f44068473027a)) (q (w 0x1224041880081d7 0x21745c7408388e6 0x64c46586d30fb6 0x18fc31c82e90bba) (w 0xe0c2a588070aee 0x1e0c00581491002 0x20c407889b0bd2 0x11cc26f80390bfe))) (q (q (w 0x57a041c7c7112a 0x3ac44a8083046a 0x11cc05e880d0072 0x1420189ea8107) (w 0x35c0db80810022 0x29d400f89ba800b 0x1014177890310ba 0x22e450e88f68023)) (q (w 0x12ec08a814b0cf2 0x1a4c39f87371412 0x7e06f84ef04de 0x1a3c18a83190021) (w 0x218451e89eb0d22 0x35c0db8acd027e 0x24dc5624011852a 0x13a450487188103)))))) (q (q (q (q (q (w 0x1b1c3658a5d1096 0xbb417886c6817b 0x62a09ec71901d7 0x1dc19a8381069a) (w 0x2fdc1c1414982aa 0xe1c25d8a4282eb 0x188c53384ef140a 0x22e4433873f084a)) (q (w 0x62630786910d2e 0xbcc06b82c71589 0x165453781e28317 0x5ea0c9c655035e) (w 0x1d60be8c9100ea 0x4e61f2834d0271 0x2f6c17682f10179 0x2c5205ec60f0102))) (q (q (w 0x285c5388a1b13aa 0x2520bdc5ff081a 0x17fc22585e103ca 0x7a0f0c0091012) (w 0x1e7200fc1bb07ba 0x1f1c443801f04aa 0x1dc0f0810b0022 0x187c46c8101001a)) (q (w 0x3243ed817b1002 0x17fc00488090b06 0x1e74271804e8023 0x286c06a81bb13a2) (w 0x200406f8011095e 0x160c06487db02f6 0x243d88809100a 0x151c4c688068023)))) (q (q (q (w 0x442ff80390cba 0x3453782ca8023 0x12840b281010922 0x201c3e384cf162e) (w 0x151c5a187db1492 0x2004004880902a6 0x17fc581880f0016 0x1f8a008c0110f62)) (q (w 0x20c008401f9436 0x46089880b101a 0x2252027c0090525 0x46406801104d2) (w 0x35645f834b0fb5 0x1740858bf7025d 0x2f40a28725070a 0xbc406f859f0312))) (q (q (w 0x2fbc5fb41538d82 0xfec0be812f143e 0x6ec3ce807903f2 0x110406a81530352) (w 0x144401088010d82 0x2440485ff0106 0x10dc008859f002e 0x243450d4153901a)) (q (w 0x5545f7800d1602 0x24c44858a710f8e 0x17fc206829501aa 0x442cf8437002e) (w 0x159c10c4155901a 0x20407580bd0446 0x2063078bdb01be 0xfec0438a4106e9))))) (q (q (q (q (w 0x6ec3ce807903f2 0x1f1c3ed80810352 0x200440380050696 0x2024041815302aa) (w 0x442cf80170012 0x16089880d086e 0x444582805d14c9 0x2a9c0d48a4916c2)) (q (w 0x157c0f7839d052a 0x10dc00b860f0382 0x2efc32b813107ee 0x200406f800908be) (w 0x1744184859f0016 0x201c2a585ff1636 0x2024002880508be 0x1ec440680110012))) (q (q (w 0x26245df880e800b 0x24404829503ee 0xe0c03a80b68103 0x2043ed803107a2) (w 0x1d60048809112a 0x201422f80b71129 0x1403a80091012 0x10d2002c80d0022)) (q (w 0xa6453a40118b9a 0xbc41d688f080eb 0x8c09f84b110de 0xc6425b860f0232) (w 0x1f42011cc4d062a 0x29d433686e312fa 0x1dfc36980370d96 0xa5406d80cf0052)))) (q (q (q (w 0xc5418c84b70c1e 0x1b0c0744029989a 0x2060dd8c64806f 0x22a041c0051005) (w 0x218434b825f0e7e 0x184c17582ef11c6 0x21e06b85450232 0x22c42e985d701f9)) (q (w 0x20a405a408b8bd2 0x202c04184b7010e 0xe4414880a810f 0x1f1c4068087036e) (w 0x130c5fc4087900a 0x307421d8b9d0c4a 0x1b4c33c888b0f12 0x160c14a8bdb055a))) (q (q (w 0x126c04540b78c1e 0x14401802b1002 0x21c406880f0ca6 0xbcc06b80b68057) (w 0x1ec422c821e810f 0x24404841b010e 0x21c56c8800810f 0x20340028803052a)) (q (w 0xae3e3802b1016 0x19e0a780670705 0x24403383330129 0x1f6c39a899b0f3a) (w 0x25fc08c80c90132 0x22fc25b8583101e 0x201440784a90fae 0x200c01585ed0072))))))) (q (q (q (q (q (q (w 0x3a44008005101a 0x2d2033c0051006 0x19e40580670a9e 0x2eaa043c3e70705) (w 0xccc1ba8aed0bc2 0x128c04540918bda 0x19c407802b0ca6 0x200c0748801101a)) (q (w 0x1c40064067800a 0xd4447f407780ee 0x1dc0488371192a 0x16e004833300b6) (w 0x187c02d80950071 0x14406802b00ce 0xae405880d04c6 0x328c5e5834512c5))) (q (q (w 0x16e3078401090e 0x1c9c4de85631795 0x2f6c17682f100b6 0x464200860f016e) (w 0xae015880080b7 0x24404805b00cd 0x14406880301be 0x2e32015c8bf0056)) (q (w 0x98c015405b86ba 0x76a015c80b101a 0x194440740679836 0x26c2998a608117) (w 0x2eba048c4b710b6 0x21d415687c705d2 0x23f43e34095852a 0x1b4c04a80cb01ae)))) (q (q (q (w 0x175c5b880910d1e 0x202445885e90ba6 0x24402880f1002 0x2034015808b0106) (w 0x9b438b8382812b 0xfdc06583db0fb6 0x18f42178a1705d2 0x22c424d85d30bae)) (q (w 0x25440781c71002 0x203401580830116 0x854030820a8117 0x7541fd81f900a6) (w 0x504157879d00ba 0x1a3c36981a90376 0xa5401480910046 0x844038b7101aa))) (q (q (w 0x2440288011012 0x22c406802b0106 0x127403384fe8047 0xa63ed87c71492) (w 0x29d434c807f0205 0x6d40c58063134a 0x1b4c42e82f301ae 0xa540e686d90d4a)) (q (w 0x72c198837280a7 0x7f4029879d00f2 0x101c204885d0586 0x1b4c3ed83150632) (w 0x7341ed80c50ece 0xa5430780d705e6 0x1b84327405387ee 0xa4262831b160a))))) (q (q (q (q (w 0x2644284858100a6 0xfdc0108b93100e 0x22c42eb8b710c1e 0x195c40088090bda) (w 0x24045861f0046 0x8e406802b0106 0x3a4015813b1009 0x1412014c0230106)) (q (w 0x29241fb8a95186e 0x2b643e3802b0fb6 0x23404180e9052a 0xa601480230106) (w 0xa432b80371009 0x20c015880d0046 0xa645f802380ca 0x87a01bc0210f71))) (q (q (w 0x44c40680390a96 0x8c3d840538052 0x2cc43ab86da80c3 0x259418a86c70d9a) (w 0x2f6c44a81f70d8a 0xa5430784b7134e 0x20342cf84010072 0x184015880508fe)) (q (w 0x14c002880301d2 0x203401480390a96 0x2a5408e87da8053 0x310c2578c37132a) (w 0x2b643e38b6f18de 0x3a401c829503ee 0x8c40180530802 0x195c26f859f000a)))) (q (q (q (w 0xac4068061112a 0xcc56b40058052 0x8e00286050eda 0x1aec11481ff03d9) (w 0x434374866505f2 0xa611c858b0296 0xae36382dd0459 0x22140ad87190d31)) (q (w 0x1cbc18a82e10966 0x6c26e86e50c2a 0xab406780d712de 0x6e00282950cf2) (w 0xce2c284bb0c8d 0x90201cc23f1081 0x14e33c869700b2 0x2dfa030c4c90705))) (q (q (w 0x196373840b06f2 0x304a00dc2ed0035 0x5a44074067852a 0xa5c17582ac80ff) (w 0x168c2d280a08107 0x2362c080e28117 0x111c1b9841500ed 0x18045d98b8d0166)) (q (w 0x2e34527409586a6 0x10cc00640999766 0x134c4a0409b82ae 0x1e404940b389aa) (w 0x292c5918a1a8127 0x16aa05ac00b0fc2 0x1084212847d09c2 0x53400e87031402)))))) (q (q (q (q (q (w 0x1de433c86970dca 0x1db4445876f1172 0x2de06f80050c0a 0x199c0f8899d003d) (w 0x292c591810b160a 0x18143bc86e51472 0x200200fc0050aa6 0x142a980bd816e)) (q (w 0x292c40e401f803e 0x2b8c2cc83cd016e 0x167c2a9801f0eba 0x275447a401f800a) (w 0x6ac0f880cb10a2 0xa5444286670632 0x1b9451c810b15a6 0x18143bc86790d2e))) (q (q (w 0x1bcc40040b7800a 0x2b440040c5800a 0xa407f8806815b 0x14f44dd858b022a) (w 0x1b9414a80c51002 0x19e43b788b9015a 0x2dc00286050ef2 0x1541c140b79016)) (q (w 0x15652584d509a6 0x2b8c2e084e11499 0x1c0c41d8421084a 0x45401480ff003a) (w 0x37c29e89bb0b16 0x1fa402a881d018a 0x7c05b8295160a 0x1de433c86970dca)))) (q (q (q (w 0x1db4445876f1172 0x7e40480050c0a 0x6cc228819b0dd5 0x42c2e083ff02ee) (w 0x1c0c1108421084a 0x37c29e814d003a 0xa5458280b51002 0x1de433c86970dca)) (q (w 0x1db4445876f1172 0xd4c30080050c0a 0xaa014c0050aa6 0x20c0bb813f022a) (w 0x4dc41a8a33011a 0x108421285c108e6 0xba440380ff0a2e 0x2b406f853d1376))) (q (q (w 0x1b9458280b51002 0x22e43bc86790d2e 0x18143b6888b0ede 0xa44058c4f000a) (w 0xffc0838bf48053 0xc94527842100ba 0x20041068b8d01be 0xa4419800b1766)) (q (w 0x1dbc45c87790d2e 0x7c1a980050c0a 0x203a00fc8031012 0x7e002801f015e) (w 0x1447282391589 0x205c16a87ce8053 0x23606580df01ae 0x1430288cf0051))))) (q (q (q (q (w 0x236420808d015b 0x103402a88fd0f85 0x37c06b8b051002 0x1b9433c80290196) (w 0x23400286050ef2 0x1543f44029803e 0x37c372881d160a 0x1430280ad0ef2)) (q (w 0x7e00f808d0052 0x7c01c82311005 0x273200fc80f000a 0xfc4043402989aa) (w 0xf3c26a81a48073 0x7a043cae30182 0x914124401f8226 0x1b9408c86670d2e))) (q (q (w 0x23600286050ef2 0x1c6a057c54d0009 0x2b408a810d0e06 0x35c56981b70106) (w 0x152400240b5800a 0x202c0108807016f 0x25e2062c01f015e 0x6ac07180c98a5a)) (q (w 0x200406f853d015a 0x96433c8697016a 0xa543ba876d1116 0x1430287790dca) (w 0x5fa05ac01f018a 0x31600285290016 0x77c00e87590e05 0x20c36386b50a92)))) (q (q (q (w 0x26ec002853d01be 0x199407f882a8107 0x313c0c9873103a6 0x202c04f8455098e) (w 0x160c2c482d70e5e 0x38c6608115021a 0xba40ea80830b16 0x14f44dd80ad04b2)) (q (w 0x37c21b8295160a 0x19e434b86e50eea 0x222c3b788b90ef2 0x31440086050eda) (w 0x3c2bd4083800a 0x1404187511006 0x204a041c0050aa2 0x2d4041409f82fe))) (q (q (w 0x61c0d3401f803e 0x7e00f880e8107 0x287c006806d008d 0x1f3c02a87c8808f) (w 0x1c6401d866680db 0x164372802b00a6 0x2b633c8ac501d6 0x1f940b980290f45)) (q (w 0x25e42cf8a390626 0x6ec085855b17a6 0x8840ee82dd0352 0x2b437c80010e06) (w 0x1a5c372861f01d6 0x1dbc433823d00b2 0x1de433c8ac5052a 0x18143b6860f026e)))))))) (q (q (q (q (q (q (q (w 0x1447281d5003e 0x77405e855a8053 0xa407580ad0df2 0x183c14a8ac5026e) (w 0x1dbc433823d0eda 0x7c30287790cf2 0x1b43e14029800a 0x2ce059856a80db)) (q (w 0x144018b9f14ae 0x4ac26981a0816b 0x1e8c006809302c2 0x2f640189970292) (w 0x2f43f289970fbd 0x202c03285c90a0e 0x50c0d4806d016a 0xc4c33381f10076))) (q (q (w 0x10408a80810eb6 0x1a3411586c7006a 0x1b943b786f70056 0x11414a80cf0d2e) (w 0x4dc3bc888b0036 0x14302876d0c1e 0xa406580df01b6 0xa406f8801003e)) (q (w 0x8e011801f0696 0x2e62014c0770429 0x1a5c38180418e32 0x1b600286050ef2) (w 0x2dc40380211001 0x19c057880b0186 0x9643b788671172 0x1143728775052a)))) (q (q (q (w 0x1de43b6888b0036 0x7c01180050c0a 0x1de433c823c8047 0x2b2033c76f10ce) (w 0x1de430780ad826e 0x1430280670eda 0x2de1658c48816b 0x1db430787030159)) (q (w 0x18143bc869700ce 0x27ca056c01f000a 0x1430287790cf2 0x23c0458982817b) (w 0x102c1bc84571182 0x17240df89790dce 0x1a2435786bd03fe 0x400a80190e0a))) (q (q (w 0x1b2c363822b0006 0x4dc05a81dd0d9a 0x19c307829511ca 0x1dbc433868b0dca) (w 0x19e402c876d1116 0x22e00286050ef2 0x1f243e180870f99 0x106401440878f9e)) (q (w 0xa60d081a502c2 0x1f943f180c10fbd 0xc4c13f80870052 0x25e42d484af013a) (w 0xea4125879b037e 0x7fc08581e70c42 0x10845f286af0d7a 0x1b1c0008221084a))))) (q (q (q (q (w 0x22c0ee81d50d96 0x239409b80b5003a 0x19c3078295158a 0x1dbc45c86970dca) (w 0x1dd43b1876d1116 0x18143bc867900b2 0x2f42cf81a9000a 0x60568023003e)) (q (w 0x92c05083b91185 0xa04032812317ca 0x1abc36885c9037e 0x5400c87610e0a) (w 0x1b1c335822b0006 0x2d40ee86cd0d96 0xa5456288e5026e 0x1b94033876f0c1e))) (q (q (w 0x1643b6888b0d16 0x1430287790cf2 0x7c0568001017a 0x15440940018046) (w 0xe41687e1103e 0xd4c0a380b70fb9 0x2024001800b1766 0x406f80231006)) (q (w 0xe00588008003 0x5e43ed4015900a 0x11cc03681a9100a 0xa5412c81230d8e) (w 0x222c37280670eea 0x1de433c80590eda 0x144018605002a 0x27a00ac0af1016)))) (q (q (q (w 0x5406f88030006 0x7c00280010a52 0x2b5c00240018046 0x28ac239809a8007) (w 0x130c01a8bf90c0e 0xc540b182d30056 0x1f2c5f68119026e 0x1de4372882d1026)) (q (w 0x36c06f876d10b6 0x31c2cf800301ae 0x18143b788670c1e 0x16c3f14015800a) (w 0x46c27e80110f9a 0xffc51581a908e6 0x2e545fc85530286 0xac25784c30076))) (q (q (w 0x20040b182d30cce 0x2fb408c8137062a 0x1de434b86e5052a 0x183c063876d10b6) (w 0x14302876f10ce 0x36c06f80cb002a 0x8c000800301ae 0x3742b74011803e)) (q (w 0xf5441583830ace 0x20b43f087cb033e 0x28c3e34015870a 0xec0a181a9002a) (w 0xb745e584af03e2 0xc6440081630cce 0x2fb408c8045062a 0x1de434b86e50eda)))))) (q (q (q (q (q (w 0x14302876f10ce 0x35c06d80df0196 0x7c008880b0006 0x1d2001c0010046) (w 0x2f6c02283150442 0xa545f681190156 0x19e434b86e50ede 0x18143b6885b0ef2)) (q (w 0x4001860f000a 0x9840024001803e 0x25440140018002 0x840b540039012) (w 0x142ab88210023 0x75a00ac0010016 0x663728053041e 0xaac09b801d9376))) (q (q (w 0x19c3bc876d0cf2 0x1440080df0c0a 0x7c00080150c1e 0xaac58e801c802b) (w 0x19e437280df00ce 0x7600286050ef2 0xae40f9813d014d 0x2c744038679052a)) (q (w 0x1430287790dca 0x6447240238042 0xae402286e5163a 0x18143bc8679052a) (w 0x8c4d74019800a 0x744094023800a 0x1b1c4dc8018803b 0x2c74022801d0036)))) (q (q (q (w 0x1db444587790dca 0x401180050c0a 0x12a00ac01f002a 0x23458e8045062a) (w 0x18143bc86e517da 0x54000801f000a 0x5601c80468003 0x73c0be84cd00c1)) (q (w 0x43d8401980f2 0x2cac096800c8003 0x275419a8a6f09aa 0x103447a84310926) (w 0x14541c1401b8be6 0x1354269890b11fe 0x1034059856b0d3e 0x2d844fc870a803b))) (q (q (w 0x1054184401f80ee 0x8e30080c101c2 0x1ec40182251009 0xb2c53d40298002) (w 0x20bc1a98bb30016 0x403d8029104a 0x814401400b9012 0x202400580010053)) (q (w 0x208403d80988017 0x154c2cf80010c0e 0x40058029000a 0x14005859f0d9e) (w 0x7c09082508017 0x40e480050c06 0x438489490fb6 0x94402880f0e86))))) (q (q (q (q (w 0x56440580050016 0x2c40284370c06 0x2a6c0024029800a 0xa600080570052) (w 0x32c07a8b250f8d 0x32c128402b8002 0x180c0148158806b 0x140058805086e)) (q (w 0xcd40d1400b9012 0xa61a981670436 0x31ac5ba810b04a1 0x99c02287c705ba) (w 0x180c407802b01a6 0x19e414880250002 0xa543bc86e5023e 0x1db4445872f10b6))) (q (q (w 0x1400584b70c0a 0xa4401402b8a52 0x10a014c02b0002 0x200c200805103b2) (w 0x222c42d860f1002 0x14302876f0eda 0x31640738bc68057 0x10040e888651702)) (q (w 0xcc400823b1006 0x22e430f802b0c1e 0x18143b6888b0ede 0x203a015c00509be) (w 0x2c01580338112 0x1f6a005c0290a52 0x1db4372888b07be 0x49c25786050ef2)))) (q (q (q (w 0x104c22e825b0216 0x1ec4808a0f14a6 0x2c0008353040a 0x12014c0050052) (w 0x2c102802908f2 0xc40ba400b8002 0x2c4044029824e 0x42434e803e8057)) (q (w 0x1cbc0ae8c1908ee 0xac3a180450d02 0x183c002864b174a 0x222c39d852b096e) (w 0x1ddc48a886710b6 0x664302876f0eda 0xae002860f096e 0x320427e842904a1))) (q (q (w 0x9341fb87fd0392 0x1d945de852516c2 0x201403d86030e86 0x1400580570056) (w 0x9400580830002 0x15c1584031800a 0xc441180050002 0x56440240318016)) (q (w 0x1401886030056 0xae40180310066 0xc618d80c91425 0x1f1c24080e50485) (w 0x222c01887db110e 0x18143bc876d0dca 0x152410f856d052a 0x1ec0be83831012))))))) (q (q (q (q (q (q (w 0x2c367813913ba 0xc6000802b000a 0xc44028c4f035d 0x1ec09c817d0706) (w 0x440789dd0d9e 0xc6002802b0016 0x31ac09181270069 0x180c076847f0fb6)) (q (w 0x1426d87c70002 0x30dc27e40338c1e 0x201448883f70992 0x136c09787c70066) (w 0x1ec09c821f02fa 0x277436785490a9a 0x4018860f1012 0x6015800b000a))) (q (q (w 0x400286030379 0x4cc57183408003 0x29cc2338b6b079a 0x1804003812902ce) (w 0x2c8c00d400586a6 0xd540388370800f 0x2e000833300de 0x845e98025045d)) (q (w 0x9400581970a22 0x7d200dc001101e 0xccc03786010a1a 0x42ac8551107a) (w 0x6a015c01b0042 0x203c012802b0022 0x6e000816e8023 0x1bc1aa804906e1)))) (q (q (q (w 0xae00085ff0666 0xac008c0111019 0x40cb8c888057 0x40b780108063) (w 0xd628880368067 0x4583818512e9 0xd402787bc806f 0xee00880570036)) (q (w 0xe408c87d90f45 0x20f41998195029e 0x400484b702be 0x8401b800904ba) (w 0xac401803b0066 0x2272008c80f0022 0x644119402b8002 0xde000807c8067))) (q (q (w 0x1a1a01dc0010209 0xec02b87bf006a 0x840058824806b 0x15340058bd2807f) (w 0x401f81970a22 0x219c04880ba8017 0x1db4445885b0ede 0x46430287770e76)) (q (w 0xd400880a9007f 0x2bd4367400b8016 0x2c000859f032e 0x202a005c80d006e) (w 0x203400585590042 0x46000816f0017 0x2024008802102bd 0x3da005c00b0012))))) (q (q (q (q (w 0x46000818f16da 0x67401480050019 0x14343008125168a 0x28aa002c001031e) (w 0x8ec010c0f30402 0x183c26f800b1002 0x4302876f1172 0x142a888088053)) (q (w 0x5f4097400589be 0xec00287b0806b 0x202c2ac803a800b 0x164068803000a) (w 0x10dc04481970051 0x4005880101d2 0x202419282128053 0xa42a88abd1456))) (q (q (w 0x8dc0748401031e 0x10dc04484df1002 0x203400280010016 0x7a42ed8010800b) (w 0x40cb856d07b2 0xe0c26a82468023 0x85c2e9857701f6 0x7a45be8ad1120a)) (q (w 0xa60008209110e 0x1df401382710065 0x29bc01c89ef012e 0x125c25580850386) (w 0x1e40cb818f110e 0x2c40040278002 0x203c00887c68067 0x1dbc45c847f0902)))) (q (q (q (w 0x8201bc0330c0a 0x18143b788b90c1e 0x1bcc3e340218002 0xdc010880f0022) (w 0x18143b788b9032e 0x4600080050066 0x460088a450009 0x159453585a1156d)) (q (w 0x202c37988d11456 0x426f8237101e 0x8600280110066 0x197c3ed80290f8d) (w 0x1204014c00b0112 0x40cb84df08e6 0x125c26a8026806f 0x329401487c70f3a))) (q (q (w 0x22440587db0de6 0x40cb800b09be 0x1ddc39d84dd006e 0xcc01089af0c0a) (w 0x1640680050022 0x1a440c482f5044d 0xf12008c1b70902 0x12010c13f075e)) (q (w 0x12013c00102de 0x2862014c0011302 0x67400688d91656 0xde000818f13e2) (w 0xdd2014c0290f61 0x2fdc2d8810b13a6 0x6c419b816d0a46 0x17844858a71001a)))))) (q (q (q (q (q (w 0x5a01cc001006e 0x5e002803301d2 0xd0c322802d0efd 0xba422388690c4e) (w 0x3ec0b6818109a6 0x242c538800d0362 0xe42f185e10a0e 0x183c0c78209006e)) (q (w 0x2fdc01a402d8002 0x840a2810b00ba 0xb43e380d90022 0x29543ed847f0a22) (w 0x6c407d80728023 0xdc2f0890b001a 0x6ec4e8879d0412 0x93c52a87db0022))) (q (q (w 0xcc00d81f70bfe 0x4600080091012 0xc643bf849f04c9 0x12dc6268091132a) (w 0x5c400081190c1e 0x200c08c840110e6 0x202400d81f70022 0xa4004803308fe)) (q (w 0x464058017000a 0x200a00bc0011301 0x98c013402981d2 0x3c2002c011000a) (w 0x40c640118002 0xb6000818e804f 0x7aa01ac00103d1 0x410140378002)))) (q (q (q (w 0x10e00082088073 0x872022c0011031 0x407c40478002 0x12e00082568093) (w 0xf2027c00114d5 0x4026403d8002 0x14600080ee809b 0x2032000c001032d)) (q (w 0x1ec401d80170aa2 0x16002880480a7 0x14029810f1011 0x180c005815880ab) (w 0x156002805500af 0x15402cc0171019 0x3c08787b480ab 0x1543dd80090f7e))) (q (q (w 0x15600280530066 0x210c00780231049 0x1402a883d0012 0x32019c03300a6) (w 0x14e58b80770e66 0x74c64983e90099 0xc600086550062 0x342488a6f0d55)) (q (w 0xfdc58b81790942 0x1360e28043099e 0x6418181830025 0xacc2e387c70aea) (w 0x14443ed81111446 0x1a5c018880f0c1e 0x1b944ff876f1172 0x2c40086050ef2))))) (q (q (q (q (w 0x12242ea89a28027 0x14c3e3810101b2 0x2004000802d009a 0x6018880f0016) (w 0x1f6c00981fd139d 0x2adc25785890002 0xc4407860f0c96 0x1db444587790dca)) (q (w 0x133c00040138c0a 0x1f6c18d80128003 0x203c30780011012 0xcc0028031021e) (w 0x6002845f101a 0x4002845f1489 0x2c462b40018066 0x4e3ed87c71492))) (q (q (w 0x1224010867f0e4d 0x17544f8801301b2 0x7dc17f83f7131a 0x195c01481190036) (w 0x20040ac88030802 0x14000800b005a 0x240ac40138066 0x4c00580199012)) (q (w 0x640580050002 0x6c40688090a9a 0x14000859f0046 0x2022009c0010a9e) (w 0x42cf80130046 0x15c0024013800a 0xac3df40218026 0x6c010880c8047)))) (q (q (q (w 0xa60dc88268043 0x14010854f0031 0x6000800b0026 0x1600089dd1019) (w 0xd6415f83c102a1 0x196c00286010b22 0x12401c84a911fe 0x28dc3ed40058002)) (q (w 0x6b40248473101a 0x200c40587b1000a 0x1f6a002c801100a 0x14005c80d09ba) (w 0x23640064005900a 0x155c015400d808e 0x201c40687b10027 0x286c00640198002))) (q (q (w 0x20040038b230022 0x200400e87c6800f 0x2adc2c085b6801b 0xf4c2af856716f6) (w 0x280c28081fb1456 0x183c51a800d090a 0x219c003865b101e 0x1cec3b6888b0ede)) (q (w 0x203440386050eee 0x744e840078002 0x2004401880b000e 0x1640280050032) (w 0x1e2cf84791019 0x8ca002c001000a 0x2fc10381350c32 0xa1a006c001004e))))))))) (q (q (q (q (q (w 0x197c00640118976 0x1e745068093002a 0x10200ac7c7006a 0x45c02f8063019a) (w 0x6ec00885431382 0x11f423a8887002a 0x10c20d847f0476 0x1a5c40286f30f8e)) (q (w 0x18143bb873b0ef2 0x344074011901a 0x202c32f8037145a 0x1e7453e81f9040e) (w 0x13a427281bb07a6 0x43e38805100e 0x297c02889a4801b 0x234442981fb009e))) (q (q (w 0x1de437286f30c1e 0x1dbc45c8a8710ce 0x2044d2401d8c0a 0x545348a5f0e32) (w 0x34400e880f110e 0x2a1c3bc86970dea 0x4400688b9100e 0x219c3bb873b00ee)) (q (w 0x1f1c02186050ede 0x440688050de6 0x7402789fe8043 0x1bcc30788d103f6) (w 0x1dbc43387790dca 0x221c00a401d8c0a 0x840dd801d101e 0x201c03b8011001a)))) (q (q (q (w 0x201437987c70086 0x1ddc39d876f10ce 0x114000880d0c0a 0x1440280190016) (w 0x6c002c8030002 0x11400480688017 0x12006c0050016 0x1ac000800d002e)) (q (w 0x400580050012 0x3a421b807e800b 0x1401d880d007e 0x9440740058036) (w 0x155c406400b901a 0x360008005100e 0x3400487a10009 0x400380058002))) (q (q (w 0x14052801b000f 0x6a002c0070012 0x1440240078a96 0x360008806800b) (w 0x1ec2008c7b10026 0xa008c01100b2 0x3400285490aae 0xf440680038022)) (q (w 0x1c0144011800a 0xc0068011104e 0x24003883c8023 0x3400180111086) (w 0xd3c10888e08007 0x7c0258c9f07aa 0x3c01587b3122e 0x8c0008003000a))))) (q (q (w 0x260c0fd80b8800f 0xbc02584c308e6 0x7c48e860f05a6 0x5644ee800b0232) (w 0x1dbc4338437000a 0xc302876d10b6 0x2034000800d000e 0xc2ab800c8007)) (q (w 0x1600d8003901a 0x1400486ed0019 0x2a6c001c80b0006 0x6c40640018002) (w 0xc00685550002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h92 h96 h100 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2687402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4068 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,Z968,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨(R Z270 u5 5),(R Z1204 u32 32),Z2342,Z3359⟩,⟨Z505,Z1543,Z2485,Z3663⟩,⟨Z698,(R u101 Z1895 101),Z2806,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1029 92),(R (R Z2141 u44 44) u58 58),Z3178⟩,⟨Z376,(R u121 Z1271 121),Z2370,Z3451⟩,⟨Z539,(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z2589 u116 116),Z3718⟩,⟨Z773,(R u101 Z1939 101),(R u52 Z2860 52),Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z2207,Z3209⟩,⟨(R u65 Z443 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u63 Z2398 63),Z3515⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1763 u97 97),(R Z2644 u116 116),Z3767⟩,⟨Z804,(R u101 Z1986 101),(R u57 Z2924 57),Z3938⟩⟩,⟨⟨Z149,(R u21 Z1141 21),(R u101 Z2304 101),Z3317⟩,⟨Z476,Z1470,Z2439,Z3575⟩,⟨Z645,(R Z1817 u97 97),Z2764,Z3825⟩,⟨Z922,(R Z2034 u36 36),(R u121 Z2942 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4072 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z983 u81 81) u91 91),(R u57 Z2080 57),(R u92 Z3091 92)⟩,⟨Z291,Z1220,Z2348,Z3388⟩,⟨Z511,(R Z1547 u96 96),(R u57 Z2490 57),Z3670⟩,⟨Z717,(R u37 Z1907 37),(R u63 Z2823 63),Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),Z2161,(R Z3182 u64 64)⟩,⟨Z402,(R Z1309 u28 28),Z2374,Z3465⟩,⟨Z547,Z1732,Z2594,Z3724⟩,⟨Z777,Z1958,(R Z2883 u64 64),Z3916⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1106 85),(R Z2218 u108 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z455,(R u92 Z1435 92),Z2409,Z3522⟩,⟨(R u92 Z597 92),Z1785,(R u52 Z2649 52),Z3784⟩,⟨Z810,(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3951⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1145 21),(R u101 Z2316 101),Z3322⟩,⟨Z486,Z1500,(R (R Z2458 u44 44) u64 64),Z3598⟩,⟨Z657,(R u100 Z1857 100),Z2771,Z3835⟩,⟨Z929,Z2045,(R u121 Z2973 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u52 Z993 52),(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨Z331,(R Z1230 u96 96),Z2359,Z3433⟩,⟨(R u27 Z518 27),(R Z1552 u96 96),Z2541,Z3701⟩,⟨Z721,(R u37 Z1911 37),Z2838,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R Z2167 u108 108),Z3198⟩,⟨(R u1 Z408 1),(R (R Z1314 u28 28) u58 58),Z2383,Z3475⟩,⟨(R Z561 u91 91),(R u100 Z1751 100),Z2610,Z3752⟩,⟨Z784,(R u37 Z1962 37),Z2899,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),Z2222,Z3301⟩,⟨Z463,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2417,Z3545⟩,⟨(R Z613 u108 108),(R u100 Z1798 100),(R u52 Z2656 52),Z3800⟩,⟨(R Z824 u96 96),Z2009,(R u121 Z2933 121),Z3957⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1159 85),Z2325,Z3328⟩,⟨Z495,Z1518,Z2465,Z3632⟩,⟨Z671,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2792,Z3860⟩,⟨Z936,(R u100 Z2050 100),(R u121 Z2977 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4120,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 Z1020 92),(R Z2112 u97 97),(R u121 Z3138 121)⟩,⟨Z343,(R u57 Z1245 57),Z2366,Z3445⟩,⟨(R u27 Z522 27),(R u63 (R u27 Z1571 27) 63),Z2560,Z3710⟩,⟨Z749,(R u101 Z1934 101),(R (R Z2853 u117 117) u127 127),Z3896⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4145,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R (R Z2191 u44 44) u59 59),Z3205⟩,⟨(R u65 Z434 65),(R u92 Z1328 92),Z2389,Z3498⟩,⟨Z565,Z1755,Z2639,Z3760⟩,⟨Z792,(R u37 Z1973 37),(R Z2907 u116 116),Z3932⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1130 21),(R u37 Z2287 37),(R (R Z3312 u96 96) u127 127)⟩,⟨Z472,(R u21 Z1449 21),(R Z2432 u127 127),Z3569⟩,⟨(R Z639 u5 5),Z1808,(R u52 Z2665 52),Z3818⟩,⟨Z897,Z2025,(R u121 Z2938 121),Z3964⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1169 85),Z2333,Z3339⟩,⟨Z501,(R Z1524 u32 32),Z2477,Z3645⟩,⟨Z692,(R u37 Z1879 37),Z2797,Z3864⟩,⟨(R u27 Z953 27),(R u100 Z2055 100),(R u121 Z2981 121),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4069 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u57 Z2070 57),Z3052⟩,⟨Z284,Z1214,Z2343,Z3372⟩,⟨Z506,Z1544,(R Z2486 u108 108),Z3665⟩,⟨Z700,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u63 Z2811 63),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1032 92),(R Z2142 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨Z396,(R u121 Z1280 121),Z2371,Z3454⟩,⟨Z542,(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z2590 u116 116),Z3719⟩,⟨Z774,(R u101 Z1940 101),Z2862,Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4162,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),Z2214,Z3210⟩,⟨(R u65 Z446 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u63 Z2399 63),Z3517⟩,⟨(R (R Z590 u28 28) u44 44),Z1765,(R Z2645 u116 116),Z3769⟩,⟨Z805,(R u101 Z1987 101),(R u57 Z2925 57),Z3940⟩⟩,⟨⟨Z152,(R u21 Z1142 21),(R u101 Z2310 101),Z3318⟩,⟨Z477,(R u85 Z1481 85),Z2450,Z3578⟩,⟨Z647,(R u100 Z1845 100),Z2767,Z3829⟩,⟨Z924,(R u100 Z2042 100),(R u121 Z2943 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4075 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z988 u81 81) u91 91),(R Z2086 u33 33),(R (R Z3099 u108 108) u116 116)⟩,⟨(R Z298 u69 69),Z1221,Z2354,Z3399⟩,⟨Z512,(R Z1548 u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3684⟩,⟨Z718,(R u37 Z1908 37),(R u63 Z2824 63),Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2164 u108 108),(R Z3183 u58 58)⟩,⟨Z403,(R (R Z1310 u28 28) u58 58),Z2375,Z3467⟩,⟨Z551,(R (R Z1735 u33 33) u36 36),(R u52 Z2600 52),Z3735⟩,⟨Z778,(R u37 Z1959 37),Z2887,Z3918⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1107 85),(R Z2219 u108 108),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z459,(R u92 Z1436 92),Z2412,Z3524⟩,⟨(R u92 Z599 92),(R (R Z1788 u33 33) u36 36),(R u52 Z2651 52),Z3793⟩,⟨Z812,(R u101 Z1997 101),(R u121 Z2930 121),Z3952⟩⟩,⟨⟨(R Z165 u36 36),Z1154,(R u101 Z2317 101),Z3323⟩,⟨Z489,Z1506,(R Z2459 u64 64),Z3602⟩,⟨Z660,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2776 u53 53),Z3854⟩,⟨(R Z930 u81 81),Z2047,(R u121 Z2974 121),(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u52 Z999 52),(R u121 Z2102 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z333,Z1235,Z2361,Z3434⟩,⟨Z519,Z1553,Z2547,Z3703⟩,⟨Z723,(R u37 Z1912 37),Z2839,Z3885⟩⟩,⟨⟨⟨Z87,Z4139,Z87,Z87⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2168,Z3199⟩,⟨(R u1 Z415 1),(R u92 Z1317 92),(R u63 Z2385 63),Z3488⟩,⟨(R Z562 u91 91),(R u100 Z1752 100),Z2613,Z3756⟩,⟨Z786,(R u37 Z1969 37),Z2900,Z3929⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),Z2276,Z3302⟩,⟨Z465,(R (R u92 (R Z1443 u91 91) 92) u96 96),Z2421,Z3563⟩,⟨Z619,(R u100 Z1799 100),(R u52 Z2658 52),Z3813⟩,⟨(R Z829 u96 96),Z2011,(R u121 Z2935 121),Z3958⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1166 85),Z2329,Z3331⟩,⟨Z496,Z1519,Z2469,Z3635⟩,⟨Z674,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2793,Z3861⟩,⟨(R u27 Z941 27),Z2051,(R u121 Z2978 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4121,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1023 92),Z2117,(R u121 Z3150 121)⟩,⟨(R Z349 u69 69),(R u57 (R u27 Z1248 27) 57),Z2367,Z3446⟩,⟨(R u27 Z528 27),(R u63 (R u27 Z1572 27) 63),(R Z2566 u58 58),Z3713⟩,⟨Z751,(R u101 Z1936 101),(R (R Z2856 u117 117) u127 127),Z3897⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1082 21),(R (R Z2193 u44 44) u59 59),Z3206⟩,⟨(R u65 Z437 65),Z1339,(R u63 Z2390 63),Z3500⟩,⟨Z566,Z1756,(R Z2641 u116 116),Z3762⟩,⟨Z795,(R u37 Z1974 37),(R Z2908 u116 116),Z3933⟩⟩,⟨⟨Z139,(R u21 Z1131 21),(R u37 Z2291 37),(R (R Z3313 u96 96) u127 127)⟩,⟨Z473,(R u21 Z1452 21),(R Z2433 u127 127),Z3570⟩,⟨(R Z640 u5 5),Z1809,(R u52 (R Z2670 u36 36) 52),Z3820⟩,⟨Z898,Z2026,(R u121 Z2939 121),(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1170 85),Z2335,Z3341⟩,⟨Z502,Z1532,(R Z2482 u108 108),Z3649⟩,⟨Z693,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2802 u117 117),Z3866⟩,⟨(R u27 Z954 27),(R u100 Z2056 100),(R u121 Z2982 121),(R (R Z4035 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4070 u32 32) u96 96),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z972,(R u57 Z2074 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z287,Z1215,Z2345,Z3375⟩,⟨Z508,Z1545,(R Z2487 u108 108),Z3666⟩,⟨Z709,Z1905,(R u63 Z2814 63),Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1038 u116 116),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨Z400,(R (R Z1282 u81 81) u91 91),Z2372,Z3456⟩,⟨Z543,Z1712,(R Z2591 u116 116),Z3721⟩,⟨Z775,(R u101 Z1941 101),Z2863,Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z2215,(R u63 Z3231 63)⟩,⟨(R u65 Z449 65),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u63 Z2401 63),Z3519⟩,⟨(R (R Z591 u28 28) u44 44),Z1782,Z2646,Z3774⟩,⟨Z807,(R u101 Z1988 101),(R u57 Z2926 57),Z3944⟩⟩,⟨⟨Z155,(R u21 Z1143 21),(R u101 Z2311 101),Z3319⟩,⟨Z478,(R u85 Z1487 85),(R (R Z2456 u44 44) u64 64),Z3579⟩,⟨Z648,(R u100 Z1848 100),Z2768,Z3830⟩,⟨Z925,(R u100 Z2043 100),(R u121 Z2944 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4076 u32 32) u96 96),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z989,(R u121 Z2093 121),Z3105⟩,⟨(R Z321 u5 5),Z1224,Z2356,Z3408⟩,⟨(R u27 Z515 27),(R Z1549 u96 96),(R u121 Z2516 121),Z3690⟩,⟨Z719,(R u37 Z1909 37),(R u63 Z2826 63),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R Z2165 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨Z404,(R (R Z1311 u28 28) u58 58),Z2379,Z3471⟩,⟨Z556,(R u100 Z1749 100),(R u52 Z2601 52),Z3737⟩,⟨Z781,(R u37 Z1960 37),Z2893,Z3922⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1108 85),(R Z2220 u108 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z460,(R u92 Z1440 92),Z2413,Z3525⟩,⟨(R u92 Z603 92),(R u100 Z1796 100),(R u52 Z2652 52),Z3794⟩,⟨Z816,(R u101 Z1998 101),(R u121 Z2931 121),Z3953⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1156 85),(R u101 Z2320 101),Z3325⟩,⟨Z491,Z1507,(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨(R Z665 u69 69),(R (R u100 Z1866 100) u108 108),Z2790,Z3858⟩,⟨(R Z932 u81 81),(R u100 Z2048 100),(R u121 Z2975 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1010 u28 28),(R u121 Z2106 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z334,(R u57 (R u27 Z1239 27) 57),Z2362,Z3437⟩,⟨(R u27 Z520 27),(R u63 (R u27 Z1566 27) 63),(R u52 Z2553 52),Z3707⟩,⟨Z727,(R u101 Z1932 101),Z2842,Z3886⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u21 Z1077 21),(R Z2169 u108 108),Z3200⟩,⟨(R u1 Z417 1),(R u92 Z1325 92),Z2387,Z3491⟩,⟨(R Z563 u91 91),(R u100 Z1753 100),(R Z2620 u59 59),Z3758⟩,⟨Z788,(R u37 Z1970 37),Z2901,Z3930⟩⟩,⟨⟨(R u65 Z128 65),Z1128,(R u37 Z2278 37),Z3304⟩,⟨Z469,(R (R u92 (R Z1445 u91 91) 92) u96 96),Z2426,Z3564⟩,⟨Z621,(R u100 Z1800 100),(R u52 Z2660 52),Z3816⟩,⟨Z883,Z2019,(R u121 Z2936 121),Z3959⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1167 85),Z2330,Z3333⟩,⟨Z498,Z1520,Z2471,Z3639⟩,⟨Z681,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2794,Z3862⟩,⟨(R u27 Z944 27),Z2053,(R u121 Z2979 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1026 92),(R (R Z2138 u44 44) u58 58),(R (R Z3155 u117 117) u127 127)⟩,⟨Z353,(R u57 (R u27 Z1251 27) 57),Z2368,Z3447⟩,⟨(R u27 Z531 27),(R u63 Z1573 63),Z2586,Z3715⟩,⟨Z771,(R u101 Z1937 101),(R (R Z2858 u117 117) u127 127),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4150,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R (R Z2194 u44 44) u59 59),Z3207⟩,⟨(R u65 Z440 65),(R u27 Z1353 27),(R u63 Z2392 63),Z3501⟩,⟨(R Z586 u28 28),Z1757,(R Z2642 u116 116),Z3763⟩,⟨(R Z798 u32 32),Z1983,(R Z2910 u116 116),Z3936⟩⟩,⟨⟨Z141,(R u21 Z1133 21),(R u37 Z2296 37),(R (R Z3314 u96 96) u127 127)⟩,⟨Z474,(R u21 Z1461 21),(R Z2434 u127 127),Z3572⟩,⟨(R Z642 u5 5),Z1810,(R u52 (R Z2671 u36 36) 52),Z3823⟩,⟨Z903,Z2031,(R u121 Z2940 121),Z3970⟩⟩,⟨⟨Z188,(R u85 Z1171 85),Z2340,Z3351⟩,⟨Z503,Z1533,(R Z2483 u108 108),Z3651⟩,⟨Z694,(R u101 Z1889 101),(R Z2803 u117 117),Z3868⟩,⟨(R u27 Z956 27),Z2061,(R u121 Z3027 121),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4071 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u57 Z2076 57),(R u92 Z3085 92)⟩,⟨Z288,Z1218,Z2346,Z3384⟩,⟨Z509,Z1546,Z2488,Z3668⟩,⟨Z715,(R u37 Z1906 37),(R u63 Z2815 63),Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),Z2148,(R (R Z3181 u58 58) u64 64)⟩,⟨Z401,Z1288,Z2373,Z3458⟩,⟨Z545,Z1729,(R Z2593 u116 116),Z3722⟩,⟨Z776,Z1957,(R u52 Z2865 52),Z3915⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4165,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),(R Z2217 u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u65 Z450 65),(R u92 Z1434 92),Z2404,Z3521⟩,⟨(R u92 Z594 92),Z1783,(R u52 Z2648 52),Z3776⟩,⟨Z808,(R u101 Z1995 101),(R u57 Z2928 57),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨Z158,(R u21 Z1144 21),(R u101 Z2313 101),Z3321⟩,⟨Z479,Z1496,(R Z2457 u44 44),Z3596⟩,⟨Z651,(R u100 Z1851 100),Z2770,Z3833⟩,⟨Z927,(R u100 Z2044 100),(R u121 Z2945 121),Z3978⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4077 u32 32) u96 96),Z35,Z35⟩,Z992,(R u121 Z2096 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z326 u5 5),Z1227,Z2358,Z3432⟩,⟨Z516,(R Z1550 u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3694⟩,⟨Z720,(R u37 Z1910 37),(R Z2829 u53 53),Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R Z2166 u108 108),Z3187⟩,⟨Z405,(R (R Z1312 u28 28) u58 58),Z2382,Z3473⟩,⟨(R Z559 u91 91),(R u100 Z1750 100),(R u52 Z2604 52),Z3746⟩,⟨Z782,(R u37 Z1961 37),Z2894,Z3923⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1109 85),(R Z2221 u108 108),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z462,(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2415,Z3540⟩,⟨(R u92 Z605 92),(R u100 Z1797 100),(R u52 Z2654 52),Z3795⟩,⟨Z818,(R u101 Z2000 101),(R u121 Z2932 121),Z3954⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1158 85),(R u101 Z2322 101),Z3327⟩,⟨Z492,Z1517,(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨(R Z669 u69 69),(R (R u100 Z1867 100) u116 116),Z2791,Z3859⟩,⟨(R Z934 u81 81),(R u100 Z2049 100),(R u121 Z2976 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1017 92),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨Z335,(R u57 Z1242 57),Z2365,Z3439⟩,⟨Z521,(R u63 Z1569 63),(R u52 Z2557 52),Z3708⟩,⟨Z747,(R u101 Z1933 101),Z2851,Z3895⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4144,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1078 21),Z2170,Z3204⟩,⟨Z429,(R u92 Z1326 92),(R u63 Z2388 63),Z3495⟩,⟨(R Z564 u91 91),(R u100 Z1754 100),Z2636,Z3759⟩,⟨Z790,(R u37 Z1971 37),(R Z2906 u116 116),Z3931⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R u37 Z2281 37),Z3307⟩,⟨Z471,Z1447,(R Z2429 u127 127),Z3566⟩,⟨Z622,(R u100 Z1801 100),(R u52 Z2662 52),Z3817⟩,⟨Z894,Z2020,(R u121 Z2937 121),Z3963⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1168 85),Z2332,Z3337⟩,⟨Z500,(R Z1521 u32 32),Z2475,Z3642⟩,⟨Z687,(R u37 Z1875 37),Z2796,Z3863⟩,⟨(R u27 Z945 27),(R u100 Z2054 100),(R u121 Z2980 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨Z366,(R u121 Z1268 121),Z2369,Z3449⟩,⟨(R u27 Z532 27),(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2588 u116 116),Z3716⟩,⟨Z772,(R u101 Z1938 101),Z2859,Z3909⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4151,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1084 21),(R (R Z2195 u44 44) u59 59),Z3208⟩,⟨(R u65 Z441 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u63 Z2394 63),Z3505⟩,⟨(R (R Z588 u28 28) u44 44),Z1758,(R Z2643 u116 116),Z3764⟩,⟨(R Z801 u32 32),(R u101 Z1985 101),(R Z2911 u116 116),Z3937⟩⟩,⟨⟨Z146,(R u21 Z1140 21),Z2299,(R (R Z3315 u96 96) u127 127)⟩,⟨Z475,(R u21 Z1467 21),Z2435,Z3574⟩,⟨(R Z644 u5 5),Z1811,Z2753,Z3824⟩,⟨(R Z906 u17 17),(R Z2032 u36 36),(R u121 Z2941 121),Z3971⟩⟩,⟨⟨Z261,Z1182,Z2341,Z3352⟩,⟨Z504,Z1536,(R Z2484 u108 108),Z3661⟩,⟨Z697,(R u101 Z1891 101),(R Z2804 u117 117),Z3873⟩,⟨(R Z959 u17 17),Z2064,(R u121 Z3028 121),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
