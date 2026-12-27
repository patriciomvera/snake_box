import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2603198 : Store4 := (node (node (node (node (node (lf 57349) (lf 11732696719620923932718) (lf 68727664771132) (lf 57349)) (node (lf 30238247673863) (lf 6241787981) (lf 3293511) (lf 30238247673863)) (node (lf 12282290311) (lf 14564384981) (lf 12282290311) (lf 12282290311)) (node (lf 103916265447589) (lf 2900067) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 1543577607) (lf 17114325167) (lf 9445881521099734106334) (lf 1543577607)) (node (lf 118209782145171) (lf 16040730831) (lf 3342715) (lf 118209782145171)) (node (lf 7315267629) (lf 53332555767885) (lf 7315267629) (lf 7315267629)) (node (lf 9076653869361651925158) (lf 138554371571884) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1122439) (lf 1613893) (lf 3260675) (lf 1122439)) (node (lf 10805797015) (lf 14430150867) (lf 1753174) (lf 10805797015)) (node (lf 7449468967) (lf 69825498701915) (lf 7449468967) (lf 7449468967)) (node (lf 16845873339) (lf 2007219) (lf 16845873339) (lf 16845873339))) (node (node (lf 29138736029715) (lf 1630343) (lf 3309863) (lf 29138736029715)) (node (lf 12148121765) (lf 9003002018649834406036) (lf 116561118134336) (lf 12148121765)) (node (lf 1466419) (lf 17114587355) (lf 1466419) (lf 1466419)) (node (lf 139101174472891) (lf 2023639) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1204359) (lf 106115691372719) (lf 9445872513900345131228) (lf 1204359)) (node (lf 47832446984199) (lf 14027432133) (lf 3293515) (lf 47832446984199)) (node (lf 96768164659336) (lf 14564368537) (lf 96768164659336) (lf 96768164659336)) (node (lf 9002857885867424759956) (lf 16376168612) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 4764917767) (lf 35738289143840) (lf 141304359002337) (lf 4764917767)) (node (lf 1253401) (lf 16040714383) (lf 1245208) (lf 1253401)) (node (lf 11879686309) (lf 12839366271999406669900) (lf 11879686309) (lf 11879686309)) (node (lf 9076653868811560468630) (lf 17114718415) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 11745222791) (lf 1679557) (lf 3178761) (lf 11745222791)) (node (lf 1318945) (lf 14430134419) (lf 100067638165556) (lf 1318945)) (node (lf 12819243183) (lf 69825364451415) (lf 12819243183) (lf 12819243183)) (node (lf 9224227824150620029082) (lf 2056403) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 46730922074117) (lf 14027366537) (lf 3260715) (lf 46730922074117)) (node (lf 1351813) (lf 1761367) (lf 139650862661696) (lf 1351813)) (node (lf 3691405331) (lf 1843297) (lf 3691405331) (lf 3691405331)) (node (lf 139101174472877) (lf 8523849851) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4630585349) (lf 140200686117039) (lf 9335178535360133824700) (lf 4630585349)) (node (lf 100615582834835) (lf 15906480269) (lf 3293533) (lf 100615582834835)) (node (lf 483373) (lf 6376087635) (lf 483373) (lf 483373)) (node (lf 1499191) (lf 15973531814) (lf 1499191) (lf 1499191))) (node (node (lf 13355786375) (lf 141300197744817) (lf 141304291885280) (lf 13355786375)) (node (lf 17593863946248) (lf 15101206733) (lf 116558433779736) (lf 17593863946248)) (node (lf 15906349229) (lf 139103053766869) (lf 15906349229) (lf 15906349229)) (node (lf 12416639129) (lf 7449976881) (lf 12416639129) (lf 12416639129))) (node (node (lf 10134659219) (lf 14295867589) (lf 3244321) (lf 10134659219)) (node (lf 12953329817) (lf 51132995510293) (lf 138550545711156) (lf 12953329817)) (node (lf 16040583343) (lf 15101321435) (lf 16040583343) (lf 16040583343)) (node (lf 68723570860085) (lf 2072821) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 99516071190675) (lf 118761216065672) (lf 3211583) (lf 99516071190675)) (node (lf 161631296610310) (lf 51682885550102) (lf 139652204838996) (lf 161631296610310)) (node (lf 12550856883) (lf 53332622835744) (lf 12550856883) (lf 12550856883)) (node (lf 35738356244535) (lf 13946306041455445753914) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 10000343173) (lf 17114325179) (lf 69827176546366) (lf 10000343173)) (node (lf 14429659287) (lf 6375989319) (lf 3285391) (lf 14429659287)) (node (lf 1532079) (lf 1810525) (lf 1532079) (lf 1532079)) (node (lf 34088551759894) (lf 8389501005) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 1122313) (lf 9445602264933595545760) (lf 3187075) (lf 1122313)) (node (lf 7969822190145161576584) (lf 6107603027) (lf 1474612) (lf 7969822190145161576584)) (node (lf 4228259887) (lf 139103053717709) (lf 4228259887) (lf 4228259887)) (node (lf 864792845495992472) (lf 67076786634802) (lf 864792845495992472) (lf 864792845495992472))) (node (node (lf 14161207443) (lf 14430101703) (lf 3326245) (lf 14161207443)) (node (lf 123708011454617) (lf 50583239688212) (lf 117659958689846) (lf 123708011454617)) (node (lf 4362477613) (lf 15101321423) (lf 4362477613) (lf 4362477613)) (node (lf 11658630518499585720364) (lf 2007221) (lf 11658630518499585720364) (lf 11658630518499585720364))) (node (node (lf 954862087250813060) (lf 181425459019852) (lf 3227973) (lf 954862087250813060)) (node (lf 12282290311) (lf 9076770979996205891734) (lf 138553498501216) (lf 12282290311)) (node (lf 32988906012708) (lf 9445746397716005191840) (lf 32988906012708) (lf 32988906012708)) (node (lf 69823350956079) (lf 17114816699) (lf 69823350956079) (lf 69823350956079))))) (node (node (node (node (lf 155653) (lf 106115691405495) (lf 68726725247036) (lf 155653)) (node (lf 47830433718279) (lf 7315529805) (lf 3342663) (lf 47830433718279)) (node (lf 12416589989) (lf 15101272279) (lf 12416589989) (lf 12416589989)) (node (lf 101716973625493) (lf 16376496324) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 2617319431) (lf 1581121) (lf 9445881521099734106302) (lf 2617319431)) (node (lf 12282159239) (lf 14027448463) (lf 1179664) (lf 12282159239)) (node (lf 4094009381) (lf 68725987057749) (lf 4094009381) (lf 4094009381)) (node (lf 9076653869361651925142) (lf 1957999) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 10268778629) (lf 46734412128261) (lf 3293443) (lf 10268778629)) (node (lf 999887088542466190) (lf 14698586323) (lf 1835104) (lf 999887088542466190)) (node (lf 4228243471) (lf 53332690001999) (lf 4228243471) (lf 4228243471)) (node (lf 16845889723) (lf 2056439) (lf 16845889723) (lf 16845889723))) (node (node (lf 46730922074131) (lf 14430036103) (lf 3162411) (lf 46730922074131)) (node (lf 11611185285) (lf 9002984002601856041108) (lf 117660629778496) (lf 11611185285)) (node (lf 3691421747) (lf 14967038159) (lf 3691421747) (lf 3691421747)) (node (lf 139100906021045) (lf 2023607) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 9798992004) (lf 12953575607) (lf 9445872513900345131196) (lf 9798992004)) (node (lf 10256632912558071889926) (lf 14832771277) (lf 3342667) (lf 10256632912558071889926)) (node (lf 101166211170440) (lf 15101272217) (lf 101166211170440) (lf 101166211170440)) (node (lf 9002839869819446395028) (lf 134156257886372) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 4765048839) (lf 35738289045536) (lf 141304359002305) (lf 4765048839)) (node (lf 18143619768341) (lf 6510223439) (lf 98966247473176) (lf 18143619768341)) (node (lf 15906250925) (lf 12839492374438441861196) (lf 15906250925) (lf 15906250925)) (node (lf 12416639157) (lf 17114718383) (lf 12416639157) (lf 12416639157))) (node (node (lf 927837190414786694) (lf 1745093) (lf 3178773) (lf 927837190414786694)) (node (lf 35736342700049) (lf 14698569875) (lf 105565196386356) (lf 35736342700049)) (node (lf 16040468655) (lf 69825364418639) (lf 16040468655) (lf 16040468655)) (node (lf 1548349) (lf 2056371) (lf 1548349) (lf 1548349))) (node (node (lf 46732801155093) (lf 118761216065732) (lf 3309867) (lf 46732801155093)) (node (lf 12148121765) (lf 51682885648454) (lf 117661971955796) (lf 12148121765)) (node (lf 12282405043) (lf 53332690051105) (lf 12282405043) (lf 12282405043)) (node (lf 139100905971885) (lf 8389615675) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 2483200005) (lf 17114341567) (lf 9445872510601273245884) (lf 2483200005)) (node (lf 118207768879251) (lf 1695823) (lf 3277151) (lf 118207768879251)) (node (lf 163831125229612) (lf 14967087323) (lf 163831125229612) (lf 163831125229612)) (node (lf 34088551858214) (lf 16510402726) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 11208417415) (lf 141300197695665) (lf 141304291885248) (lf 11208417415)) (node (lf 17593863929864) (lf 15101206673) (lf 117657945423896) (lf 17593863929864)) (node (lf 15906218125) (lf 123709890928845) (lf 15906218125) (lf 15906218125)) (node (lf 12953526453) (lf 1007699) (lf 12953526453) (lf 12953526453))) (node (node (lf 10403094675) (lf 14295801989) (lf 3178789) (lf 10403094675)) (node (lf 15100813465) (lf 50583239802948) (lf 139650057355316) (lf 15100813465)) (node (lf 1450033) (lf 123710025162959) (lf 1450033) (lf 1450033)) (node (lf 35738221977645) (lf 16980549845) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 117108257235091) (lf 118761216049288) (lf 3277119) (lf 117108257235091)) (node (lf 12282355879) (lf 9076798002144061571270) (lf 123159664394326) (lf 12282355879)) (node (lf 12282388627) (lf 53332488618016) (lf 12282388627) (lf 12282388627)) (node (lf 69823350956091) (lf 17114833147) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 13221568645) (lf 12819292335) (lf 69827176415294) (lf 13221568645)) (node (lf 100615582834823) (lf 7449731143) (lf 3252619) (lf 100615582834823)) (node (lf 12483674284) (lf 53332555817045) (lf 12483674284) (lf 12483674284)) (node (lf 105015777091751) (lf 8389500973) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 1188963496369373188) (lf 9445602264933595480224) (lf 3195139) (lf 1188963496369373188)) (node (lf 7969822190145161560200) (lf 5704933395) (lf 1490998) (lf 7969822190145161560200)) (node (lf 7449485359) (lf 1008927827197329612) (lf 7449485359) (lf 7449485359)) (node (lf 4228358203) (lf 2023669) (lf 4228358203) (lf 4228358203))) (node (node (lf 14161240211) (lf 1695943) (lf 3162407) (lf 14161240211)) (node (lf 1351717) (lf 121510330671253) (lf 123157516910646) (lf 1351717)) (node (lf 4362477585) (lf 17114603743) (lf 4362477585) (lf 4362477585)) (node (lf 11658900736126696767532) (lf 2089207) (lf 11658900736126696767532) (lf 11658900736126696767532))) (node (node (lf 1237015) (lf 1794255) (lf 3293509) (lf 1237015)) (node (lf 1499303) (lf 9076798002144061472918) (lf 139653010145376) (lf 1499303)) (node (lf 32988906012692) (lf 9445746397716005126304) (lf 32988906012692) (lf 32988906012692)) (node (lf 69823216705591) (lf 2072701) (lf 69823216705591) (lf 69823216705591))))) (node (node (node (node (lf 141838207991812) (lf 12953575611) (lf 139105067180221) (lf 141838207991812)) (node (lf 47832447000599) (lf 6241755205) (lf 3244363) (lf 47832447000599)) (node (lf 828759099600830600) (lf 14564384921) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6936804533563976614036) (lf 16376496292) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 4764803079) (lf 35738356260897) (lf 9445881521099733975230) (lf 4764803079)) (node (lf 14429642887) (lf 16040714439) (lf 100065222246416) (lf 14429642887)) (node (lf 7315234853) (lf 68725987057741) (lf 7315234853) (lf 7315234853)) (node (lf 9076626847213796245654) (lf 8523735119) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 1122437) (lf 178125984538628) (lf 3326211) (lf 1122437)) (node (lf 999903581619568790) (lf 14295916691) (lf 2064508) (lf 999903581619568790)) (node (lf 7449600047) (lf 69825498701911) (lf 7449600047) (lf 7449600047)) (node (lf 12550824091) (lf 2023635) (lf 12550824091) (lf 12550824091))) (node (node (lf 46732801122323) (lf 14027382981) (lf 3195179) (lf 46732801122323)) (node (lf 1417381) (lf 9003002017000365523092) (lf 123158187999296) (lf 1417381)) (node (lf 3959857203) (lf 17114587351) (lf 3959857203) (lf 3959857203)) (node (lf 106115557138605) (lf 16577650871) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 1409359877) (lf 140200686117047) (lf 9445872513900345000124) (lf 1409359877)) (node (lf 10256777027746147745798) (lf 15906480325) (lf 3244381) (lf 10256777027746147745798)) (node (lf 101166882275464) (lf 6376104027) (lf 101166882275464) (lf 101166882275464)) (node (lf 9002857884217955877012) (lf 16510730438) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 10134560903) (lf 35738154827808) (lf 141304358772929) (lf 10134560903)) (node (lf 17593863946260) (lf 6510223437) (lf 100065759117336) (lf 17593863946260)) (node (lf 12684992677) (lf 123709890978005) (lf 12684992677) (lf 12684992677)) (node (lf 12953526455) (lf 139654017433774) (lf 12953526455) (lf 12953526455))) (node (node (lf 2951695233922430500872) (lf 14295801989) (lf 3211543) (lf 2951695233922430500872)) (node (lf 53330676293657) (lf 981902380739747986) (lf 116560312827956) (lf 53330676293657)) (node (lf 16040452263) (lf 12913288357932669026382) (lf 16040452263) (lf 16040452263)) (node (lf 35738222026805) (lf 1728691) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 46732801122309) (lf 972891882010476680) (lf 3326251) (lf 46732801122309)) (node (lf 12148056197) (lf 51682885648406) (lf 123159530176596) (lf 12148056197)) (node (lf 12550840499) (lf 53332622934096) (lf 12550840499) (lf 12550840499)) (node (lf 864795044787683500) (lf 8523833435) (lf 864795044787683500) (lf 864795044787683500)))) (node (node (node (lf 4630683653) (lf 12819325111) (lf 2089087) (lf 4630683653)) (node (lf 10268893319) (lf 5436465223) (lf 3318163) (lf 10268893319)) (node (lf 1433773) (lf 14698569883) (lf 1433773) (lf 1433773)) (node (lf 34088551858198) (lf 135255903748262) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 13355901063) (lf 7121298999747529801888) (lf 141304291655872) (lf 13355901063)) (node (lf 6789122479188201341064) (lf 1728595) (lf 123155503644696) (lf 6789122479188201341064)) (node (lf 1433647) (lf 139103322218709) (lf 1433647) (lf 1433647)) (node (lf 12416622745) (lf 1007667) (lf 12416622745) (lf 12416622745))) (node (node (lf 14161191059) (lf 1630279) (lf 3227941) (lf 14161191059)) (node (lf 15100813457) (lf 50583239802900) (lf 105565330604086) (lf 15100813457)) (node (lf 4362477615) (lf 140202833862871) (lf 4362477615) (lf 4362477615)) (node (lf 68723839311925) (lf 16980549813) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 810731505810817156) (lf 745549) (lf 3350935) (lf 810731505810817156)) (node (lf 11745419399) (lf 8191327264458147414166) (lf 138552827412566) (lf 11745419399)) (node (lf 12550824083) (lf 9445746397716005191888) (lf 12550824083) (lf 12550824083)) (node (lf 35738356211759) (lf 16980599003) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 13221666949) (lf 140200551833775) (lf 69826371108926) (lf 13221666949)) (node (lf 12282159251) (lf 7449862223) (lf 3187075) (lf 12282159251)) (node (lf 3288703013) (lf 68725987057755) (lf 3288703013) (lf 3288703013)) (node (lf 101717107859607) (lf 16980484301) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 10268778631) (lf 9445602264933327044768) (lf 3227907) (lf 10268778631)) (node (lf 14698111123) (lf 6107619411) (lf 1572928) (lf 14698111123)) (node (lf 4228243495) (lf 1826911) (lf 4228243495) (lf 4228243495)) (node (lf 4094124083) (lf 2056437) (lf 4094124083) (lf 4094124083))) (node (node (lf 7748434236364146507923) (lf 1761479) (lf 3211559) (lf 7748434236364146507923)) (node (lf 29140078338053) (lf 9003002018649834406084) (lf 138550679928886) (lf 29140078338053)) (node (lf 12953460911) (lf 140202699612375) (lf 12953460911) (lf 12953460911)) (node (lf 11658900734477227950124) (lf 17114783959) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 30238247673875) (lf 14631420108) (lf 3342661) (lf 30238247673875)) (node (lf 1368199) (lf 9076798001593970114710) (lf 139654889193596) (lf 1368199)) (node (lf 29140413874196) (lf 9445746397715736690848) (lf 29140413874196) (lf 29140413874196)) (node (lf 69823216672815) (lf 68727664902236) (lf 69823216672815) (lf 69823216672815))))) (node (node (node (node (lf 1204357) (lf 140200686117051) (lf 141304224653501) (lf 1204357)) (node (lf 47832446984211) (lf 5167947789) (lf 3260747) (lf 47832446984211)) (node (lf 101166882275492) (lf 15101272277) (lf 101166882275492) (lf 101166882275492)) (node (lf 9002857885867424759972) (lf 15839297700) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 2617434119) (lf 35738289143856) (lf 9408965512754617893054) (lf 2617434119)) (node (lf 14429905047) (lf 16040845519) (lf 117657408552976) (lf 14429905047)) (node (lf 7315365933) (lf 68725718556749) (lf 7315365933) (lf 7315365933)) (node (lf 9076653869361651826838) (lf 8523735087) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 1253513) (lf 14295867589) (lf 3350935) (lf 1253513)) (node (lf 999903581619536014) (lf 14698602707) (lf 2080894) (lf 999903581619536014)) (node (lf 11879702695) (lf 69825498701903) (lf 11879702695) (lf 11879702695)) (node (lf 16845856923) (lf 2023603) (lf 16845856923) (lf 16845856923))) (node (node (lf 29138736029701) (lf 14564253893) (lf 3244331) (lf 29138736029701)) (node (lf 1482917) (lf 9003002018649834291348) (lf 138551351017536) (lf 1482917)) (node (lf 3959873587) (lf 17114587343) (lf 3959873587) (lf 3959873587)) (node (lf 139101174472885) (lf 2056315) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 2483101701) (lf 12953575599) (lf 9445872513899808129212) (lf 2483101701)) (node (lf 10268893331) (lf 15906611405) (lf 3277149) (lf 10268893331)) (node (lf 101166882259080) (lf 6241869907) (lf 101166882259080) (lf 101166882259080)) (node (lf 9002857885867424645268) (lf 16510730406) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 11208302727) (lf 106115691323553) (lf 141304224555201) (lf 11208302727)) (node (lf 13745371906056) (lf 15101206735) (lf 105563317338136) (lf 13745371906056)) (node (lf 15906218149) (lf 139103322218715) (lf 15906218149) (lf 15906218149)) (node (lf 106115288719513) (lf 909421) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1543675923) (lf 1613957) (lf 3277079) (lf 1543675923)) (node (lf 1297071879269580816) (lf 1744981) (lf 123157382692916) (lf 1297071879269580816)) (node (lf 12819226767) (lf 123710025195735) (lf 12819226767) (lf 12819226767)) (node (lf 68723839311931) (lf 1126035163149123762) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10182981044251920580612) (lf 118760544960648) (lf 3178813) (lf 10182981044251920580612)) (node (lf 1368103) (lf 47834259308566) (lf 138552693194836) (lf 1368103)) (node (lf 12148170899) (lf 53332622934048) (lf 12148170899) (lf 12148170899)) (node (lf 1564735) (lf 8523833403) (lf 1564735) (lf 1564735)))) (node (node (node (lf 4630814725) (lf 140200551866551) (lf 69827176546398) (lf 4630814725)) (node (lf 12282175639) (lf 7449747535) (lf 3342691) (lf 12282175639)) (node (lf 1532077) (lf 9224371956933029675162) (lf 1532077) (lf 1532077)) (node (lf 30239925518358) (lf 1941613) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 7305658333200028598407) (lf 9445602264933595545776) (lf 3162371) (lf 7305658333200028598407)) (node (lf 7969714099905612644488) (lf 5839167571) (lf 138548666662936) (lf 7969714099905612644488)) (node (lf 3288719399) (lf 139103322218701) (lf 3288719399) (lf 3288719399)) (node (lf 12953526425) (lf 679987) (lf 12953526425) (lf 12953526425))) (node (node (lf 12013723795) (lf 179225630400518) (lf 3309861) (lf 12013723795)) (node (lf 15101075617) (lf 46734747664404) (lf 116560447045686) (lf 15101075617)) (node (lf 3288719377) (lf 15101321431) (lf 3288719377) (lf 3288719377)) (node (lf 68723570810925) (lf 2007253) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 954862087250813074) (lf 745551) (lf 3178821) (lf 954862087250813074)) (node (lf 1433767) (lf 9076798002144061571222) (lf 139652339056726) (lf 1433767)) (node (lf 1482805) (lf 8302034753247350751392) (lf 1482805) (lf 1482805)) (node (lf 69823350956087) (lf 16980598971) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 7231862348606289805445) (lf 17114325175) (lf 140204578824383) (lf 7231862348606289805445)) (node (lf 14429642899) (lf 14027448519) (lf 3219847) (lf 14429642899)) (node (lf 4094042157) (lf 68725718605909) (lf 4094042157) (lf 4094042157)) (node (lf 7010591510958326464662) (lf 16980484269) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 10268778631) (lf 9445602263833815416992) (lf 3252619) (lf 10268778631)) (node (lf 14698373275) (lf 5839151123) (lf 1736788) (lf 14698373275)) (node (lf 3154436111) (lf 53332690034775) (lf 3154436111) (lf 3154436111)) (node (lf 12819341499) (lf 2007251) (lf 12819341499) (lf 12819341499))) (node (node (lf 1220629) (lf 14430036103) (lf 3227943) (lf 1220629)) (node (lf 160531650748420) (lf 8117540287063797563540) (lf 139650191573046) (lf 160531650748420)) (node (lf 12953460909) (lf 14967070935) (lf 12953460909) (lf 12953460909)) (node (lf 106115557187765) (lf 17114783927) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 47830433718291) (lf 5436448837) (lf 3227975) (lf 47830433718291)) (node (lf 12282355879) (lf 123709622509781) (lf 12282355879) (lf 12282355879)) (node (lf 32988905898004) (lf 9445746396616225063072) (lf 32988905898004) (lf 32988905898004)) (node (lf 11732417495893935570990) (lf 68727664902204) (lf 11732417495893935570990) (lf 11732417495893935570990))))))
set_option maxRecDepth 65536 in
private def p2603198 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67e0cf83c7034d 0x6160c283c1031d 0x106a0c7c16b0345 0xadc17641a787d2) (w 0xff41d982d289ff 0x81c108811a8a03 0x8461d9841a840f 0xef620983bd081d)) (q (w 0x58c207c06b02f5 0xf1e1e3838e8827 0x9f2281c3b50329 0xbb2282c35906a2) (w 0xefc16f4507876e 0x58c0ca42df85ce 0xf4c1f9840885cf 0x142e15b82d48a13))) (q (q (w 0x2a286c3e90801 0xbea047c08f012a 0x96404ac2f5078a 0x83c08d42f586a6) (w 0x34405c4205840a 0xfcc215840c841f 0x143e1f9840c85f7 0x14461f080fb0725)) (q (w 0x144e27184d504ba 0x105a28ac25d05f1 0x58c0be451787d2 0x146e1d984168a33) (w 0x106228ec24705b9 0xfcc205451f87d2 0x97e12f80948a43 0x143a291c1f70835)))) (q (q (q (w 0x57c08d450f8852 0x50c09f81928a4b 0x50e12382de827f 0xf561ea83d30999) (w 0x1222293c3e70835 0x44c13c846b092a 0xc640e5840c8a53 0x44c223846c8a57)) (q (w 0x14b61ef81a288db 0xb5a297c0f9033d 0xfdc08d4531856e 0x14d60d884ba8a67) (w 0x14de137828904e1 0x8aa29cc1290235 0x5cc005453b83ee 0x14fe079819e8a7b))) (q (q (w 0xc5a10bc2170235 0xedc16b454187ea 0x11ae23581128a87 0xf8c130853d0349) (w 0x7dc0c9454581f6 0x56e0ad822c8a8f 0x5ea2a4c24b0711 0xed4291454b876e)) (q (w 0x10861f984208a9b 0x119c2a7c49b0879 0x4bc0874551800a 0x46a2a9c3a10256) (w 0x12120f5c1e303d6 0x153e13c80050a9e 0x12122aac16302f1 0xd1417545578936))))) (q (q (q (q (w 0x156e1ce83828ab3 0x15760ba83f7079d 0x11122afc1630325 0x5bc02e4445888e) (w 0x111e0b883ce80bb 0x46a293c1ef0a4d 0xadc175456182e2 0x15961f483fc8ac7)) (q (w 0xf3a2b3c1f70abd 0xfe408d456987ea 0x15ae04282f087f3 0x10f621f843d0009) (w 0x10fe0be83b705a9 0x2b22b6c1d50801 0x15840d1456f80f6 0x5ac0c3457181fe))) (q (q (w 0x15d607b811a8ae7 0x44a2bbc06b0a31 0xed40bd45518aa2 0x15b62b681d50af3) (w 0x5d41e7457b80d6 0x119e233811282eb 0x15f616a83b307f9 0x1002242c48504f1)) (q (w 0x12e22bfc2d30766 0xe7c1c2458180d6 0x161606684bc8b07 0x122c3c3b50835) (w 0x158a21bc439086e 0x1ec1784439868a 0x162612082d28ac7 0x6622c5c3f30845)))) (q (q (q (w 0x58c0cb458d83de 0x94e12983888b1f 0x2ca2c8c21f084d 0x3ec26a459380ce) (w 0x165e16082f68b2b 0x7160e381c5079d 0x71e1cd81d707fd 0x46a2ccc0470175)) (q (w 0xd3c179459b8756 0xb2417c459d858e 0x1092050c3e50142 0x9041c542f986b6) (w 0x167e15283ac8717 0xcdc1bfc2b106fd 0x168e1ab837c8b43 0xe561d182550729))) (q (q (w 0x6822d2c07b0349 0x8340d045a781fe 0xbfc2cb45a987be 0x5260a4853885ff) (w 0xe4a29cc0310725 0x1114002459787b6 0x16ae1aa8094888b 0x169a10bc21d042d)) (q (w 0xf8c0c7421d87c6 0x169e1308270831f 0x16b60f481e10235 0x11e22d7c20b033d) (w 0x155e12282790aae 0xfe408d82190849 0xbd618182f48433 0x160a2a4c3d70a91)))))) (q (q (q (q (q (w 0xf5c129458387a2 0x15c61f1857084a7 0x12221c4430009 0x1104002443b8876) (w 0x11062318112800b 0x44a231c4650225 0x121c13c411388d2 0x11a6244827888cb)) (q (w 0xe0213cc48b04f1 0x12841f84381892e 0x116e24e845a87e3 0x10ea220c49d0881) (w 0x127c231443b893e 0x115624d845488c7 0x11e222fc49b08bd 0x126c23f44798936))) (q (q (w 0x1624c800488ff 0x1192089c4990225 0x125423d44658932 0x120624a848088f7) (w 0x110a243c4950921 0x12542344443892a 0x116623a845888d3 0x2a23ac571033d)) (q (w 0xb8416f82c5049a 0xe4a244c3d3066a 0x124607d848b87c6 0x5ea24ac1310819) (w 0x5bc0c5449782c6 0x85c296449981ce 0x127607d838e8937 0x153a24fc2090479)))) (q (q (q (w 0xdca250c2bb0572 0x150c0bd452d855a 0x103409585328a87 0xfcc212412b877a) (w 0x110423781dc8a67 0x153e03e843c83bb 0x15c615582ad04f1 0x6522d8c005089d)) (q (w 0x16ce03e816982d2 0xb4a2dac0c90add 0xd041b745b78636 0xedc0ca45b98636) (w 0x14b6190852c8b77 0x16f6052809f0015 0x14722dfc28f0819 0xed40c945c18672))) (q (q (w 0x17160f384bc8b87 0x97a2a7c0810a9d 0x11bc0ec40a5814a 0x44c23941d98882) (w 0x8060dd81138402 0x100212fc1670771 0x110c22b447387d6 0x4e409d84188b8f)) (q (w 0x4e409b85c30277 0xf8412e82f28b87 0x172e12c827c8b93 0x6622e6c21f0a65) (w 0x106a09bc139026e 0x173e0f9813987de 0x105a2e8c25d0719 0xa5e1a38371052e))))) (q (q (q (q (w 0x14522e9c1f30451 0x174a2eac2c10602 0xae416941cf839e 0x85610a811a8ba7) (w 0x17222a6c54d0329 0x9c22e4c3010582 0xd0424245d784ba 0xae42db4341868e)) (q (w 0xd7c1b1827c8573 0x176619184dc8b6f 0x9aa2a6c1f70a99 0x2a00dc2710036) (w 0x4dc11545db8592 0x177601c8108826f 0xffa2efc35d05e5 0x113c04545e183aa))) (q (q (w 0xabc1be4005800a 0x12a227c3590117 0xd4406280c3029e 0xfc005404b84f6) (w 0x30e0178538807f 0x912062c42b0b15 0x10420a7c43708ee 0xc8c286427b873e)) (q (w 0x11de1d284168823 0x14e603f80830889 0x178e183824b05b9 0xc36186831105a9) (w 0xb82188c08505dd 0x2b22f2c2dd003a 0x58c1dc45e7819a 0xea412d838c8773)))) (q (q (q (w 0xf6424c45e987b6 0x14561f085148933 0x102a2f5c24b05c5 0xe7c1e883f303d2) (w 0x17be22a80de8bdb 0xdba2f8c24b070d 0xfa429145f3819a 0xf5c2f54523868a)) (q (w 0xc041e985c08bd7 0x3bc0cc45c18582 0x98407e85968beb 0x2961ab80a48b2f) (w 0x17aa099c1330741 0xd3c2a045eb858a 0x17de0fb82268a83 0x17e60b181f70329))) (q (q (w 0x14522fdc1d502f1 0x36c1c345fd8592 0x180619182d28bff 0x17aa301c2c705ed) (w 0x87c0d4407380e6 0x16461ef85908bd7 0x692302c20d033d 0x5840bd460781f6)) (q (w 0x5ac1ec818a8c13 0x39c038818a8c17 0xf7c2f5407187b2 0x6ac073860a8317) (w 0x182e28381968bd7 0x25417b82630bb5 0x52c1d6426387c2 0x39c0b681868297))))))) (q (q (q (q (q (q (w 0x14960ae85248bb7 0xbba306c3e30341 0xf842ea460f856e 0x111e1f184468bab) (w 0x18460fd81fd0a51 0x184e032806d0889 0x15022bfc3230afd 0x9f22a0c32f058e)) (q (w 0x65230ac2af0562 0x46a283c0850a0e 0x10342048131037e 0x186604b819e8c2f) (w 0x177e1ee82c70bbd 0x147230dc25d0725 0x494201451d8666 0xbba30ec1d702f2))) (q (q (w 0x187e04481970056 0xe3a310c29504ad 0x146c176462381fe 0x189606882388a37) (w 0x1092285c3230a15 0x77c2ed462787b6 0x6820efc1b307b2 0xc642c4462982e2)) (q (w 0x166618585988b13 0x1892315c0470169 0x11c05b4625836e 0x17ce1a285f2816f) (w 0x146a311c3e30c45 0x1ec316c2f1072a 0x18be1a283e3033e 0x9ba318c0cd0459)))) (q (q (q (w 0x24c2fe463384aa 0x4ce14881328127 0x17b2052c3030149 0xc2403942918856) (w 0x24e182809280e7 0x176a1ebc3d70bc5 0x6d403845db87b2 0x1226183848880e3)) (q (w 0x1de03b800700f1 0x1082038c16f00e1 0xf7c2e640798852 0x6ec0de819287bf) (w 0x108604280ae837b 0x17361f9842b0c4d 0xcde197833704f9 0x178e1ee82c705f9))) (q (q (w 0x53c13c831f05a5 0x149411e45ed888a 0xd9c1b0827c847b 0x11de1d984768bfb) (w 0x6540c980270119 0xb40188094811b 0xd5c04f82628063 0x9742ce4007800e)) (q (w 0x106231ac3e10c4f 0x120c12b45038a06 0x103e0b2840e8c6f 0xdba31cc42907bd) (w 0x432140c3710502 0x3c201ec03d01f2 0x37a230c44308c2 0xd2c20e45c78b8e))))) (q (q (q (q (w 0xc4e189827c8c77 0x171a31ec06b097d 0x171e0bc817b0026 0x45608a811903d9) (w 0x15820d5c1ab0ae5 0x3ce0cf849b01e6 0x9b224dc3e30c0d 0x15ce12682df0032)) (q (w 0x181e0b180850329 0xb5231fc3e30939 0x11fc12b46418646 0x14405d447f890a) (w 0x1ac05746438172 0x191e1cd85288c8b 0x18da324c2550721 0x9542b14637888a))) (q (q (w 0xedc18845638352 0x21c176464b832e 0x3161ed80c48c9b 0x7600e80530015) (w 0x14e1a280850a99 0xc422a6c5870325 0x118a2ddc0850b76 0x682327c45d0246)) (q (w 0x115423346518782 0x195603280048ca7 0xffa32bc0db02f1 0x36c0bf465987d2) (w 0x19760f786068cb7 0x5e22b5c3450ad5 0x21427f465f82ca 0xdc418e85708cc3)))) (q (q (q (w 0x904298466386de 0x1194247832a8ccb 0x8c325448f850a 0xdea325c085004a) (w 0x118c22e437b8566 0xbfe05382fe88bb 0xbfa22ec45d01e1 0x7cc23542ff87ca)) (q (w 0x11bc0ed41f383f2 0x16c404641db8882 0x16c6036843c88df 0x18ea31cc35b0c71) (w 0x62c263466783e6 0xbac14d85168cd3 0x1884175466b8696 0x173610985cc8cdb))) (q (q (w 0x53a337c0ed0015 0x442ab46718022 0x19ce17780af0532 0x19ca33ac0110165) (w 0xb5c14284ff061a 0x134a33bc2b705aa 0x132426884cf0c72 0xeac110858a8cf3)) (q (w 0x6bc302422187b6 0x162e14d847e835f 0x8e2080c1010725 0x46a293c40d0a4e) (w 0x68c302c2030412 0x19ee16780768347 0x9e232ac06d0ca9 0x107420d829b07da)))))) (q (q (q (q (q (w 0x85610d821487db 0x4e233ec32f04f9 0x6ec20d413983f6 0x74432f43ef87de) (w 0x1602780048837 0xb5416b8285029d 0x11ee23d8456809f 0x1e61ed83ab00f1)) (q (w 0x134a0b4c08702d1 0x97a2e6c4cb0b9a 0xed41ff425f87d6 0x197e12a82ee87d7) (w 0x184c33fc1630c3d 0x1a0e1ec83888d03 0x12a2342c0d70985 0x55c06746878b02))) (q (q (w 0x12a20abc45108ce 0x80c292468980d6 0x127a101c23f0472 0x80c0f085ad0a4a) (w 0x127e03584ac8407 0x3040e4468b8992 0x3ce079811b02e2 0xe1a340c2b70d01)) (q (w 0x10041cb83b50cae 0x100e0ea84028caf 0x5e2341c0e70d05 0xc2c05b468d876a) (w 0x12d403584ce816f 0xac2c682f88d1f 0x19f217cc63707b6 0x130a2c6c3790b42)))) (q (q (q (w 0x74c294467d81a6 0x1a4e03d860e8d23 0x1a5604285810ced 0x19da297c09b0a5d) (w 0x114c06f4697810a 0xf6407381aa8d33 0x5740af80f28357 0xda079c20d046e)) (q (w 0xef2024c0f50092 0x17ac267412d825a 0x11c185826e877b 0x195603586548d37) (w 0x4f4078469d8052 0x14e414a82788d3f 0x1a41b885b90502 0x136a055c3450156))) (q (q (w 0x35c101453981ae 0x149408746a1885e 0x812351c0e703be 0x189411f86a582be) (w 0x18c03484448c4b 0x1aa608e822c8d4f 0x42a1d3c3a70831 0xef426d46ab81fa)) (q (w 0x12442cf849c877b 0xec4113449d87c6 0x71c0f983b18832 0x1ab61f481d507fe) (w 0x9f209dc13b044d 0x11c40ff422786b2 0x151424841ff88c6 0x118e09180de86b3))))) (q (q (q (q (w 0x10f423381fd07d9 0xfbc00b8123088a 0xb5c0be817b050a 0x1ec0c543ed82c6) (w 0xe3a222c0ad07df 0x4cc00f44718b3e 0x67c0a8859e803f 0x3ec248849b078e)) (q (w 0x13fc05582ea8267 0x3942c140ab856e 0x12e05e804a8a8b 0x46a357c34509fd) (w 0x51c0f585db0b06 0xfa0a3c10b021e 0x52c1c6403f8086 0x51e073814683d7))) (q (q (w 0x191a2edc02b0c6d 0xfc0a346478732 0x7e409d403f80e2 0x1ac61d183908277) (w 0x1ace074824f070d 0x7e074824f003e 0xe2235ac0170a85 0xa642ed46b78776)) (q (w 0xadc17784ff032e 0x65c09e82008d73 0x17c31542018c0e 0x149411886288c57) (w 0x19b6336836c8c53 0x6a235dc0cb02b5 0x1af624e821b8436 0x95435846bf81f6)))) (q (q (q (w 0x13c00b82d68d63 0x8c401e46c182fa 0x166c1e3403d8a5e 0x37a118c60d02e2) (w 0xf8c35f452f8ca6 0xe9424386668b37 0x8f2247c48f0656 0x18940f481e1040a)) (q (w 0xfcc07941e181a2 0xe22079c1ad0406 0x5ea11ec0db0482 0x1a9411c452b8a56) (w 0x3c211fc0d7047e 0xa4410346258c9e 0x14ca327c4250523 0x108e1f98423054e))) (q (q (w 0x3b612780ed0711 0x5741c485890255 0x40e1e8823b0206 0x120a095c15d046d) (w 0xadc16a866d0c26 0x8ec1dd81ea8907 0x7bc1f380c9081a 0xa5431d841706e2)) (q (w 0xc6c23f82930536 0xa424183190642 0xd142ac84ff04aa 0x7820f5c415056e) (w 0x3120f0c4a9036e 0xeac1c740c58756 0x14942ba81068477 0xa4e0ef80e70a8a)))))))) (q (q (q (q (q (q (q (w 0x246302809108e9 0x162612780e90711 0x1ec043862b07d9 0x187c2ac84ff0906) (w 0x3441a282b702c6 0x21e0db842f0986 0x12ec01e80910015 0xf440db8589010e)) (q (w 0x10ac26384b90a8a 0x78425481b70526 0x21e2388392807b 0x312048c25b0721) (w 0x3162d681e9040e 0x14fa0f0c1ad0d41 0x105a103c2030b6a 0x1564121831b0b16))) (q (q (w 0x1b0402782d5076a 0x14e2027c2b70a62 0x8240954243810a 0x2a434581ad093a) (w 0x7ae0f584c88257 0x53a1f6c0c90159 0x20c03f85310cea 0x3241b7832107da)) (q (w 0x4ac0f581ad0406 0x40a0f5c4150cc2 0x90c2938103840a 0x151416a84ff0632) (w 0x80a102c2b707a2 0x814121c1ad0d0a 0x198420a812b03d6 0x8160d9829283d7)))) (q (q (q (w 0x118c20941eb83d6 0xa3c18942938aee 0xbec29084250846 0xfcc1ed83d10522) (w 0x16d4099429189be 0x3cc0d682030256 0x7ac10286610522 0x8fc2a281028257)) (q (w 0x1a5c121853909b6 0x4ac1a282b70b02 0x1a5401e4103840a 0x8dc0ae849c8257) (w 0x7ae14880f3035a 0x7ac07982090939 0xf4081812b0522 0x196c1c44103840a))) (q (q (w 0x81a095c5310482 0x13220f5c1ad0c0a 0x19841e881eb0256 0x4ae1e8812a840f) (w 0x4ac1de81e10991 0x16b410383450d2e 0x2a403b81e90396 0x1de0f38581059e)) (q (w 0x72c0f384130971 0x7ac06284de8257 0x16040f485ad0256 0xf4081807703ce) (w 0x6b407d862e80ef 0xd1434741038416 0x4ae05486970cc2 0x98400581730341))))) (q (q (q (q (w 0x12441f180fb0412 0xf440d68589093a 0x81e054868b03d7 0x954027849109b5) (w 0x13fc175808300fe 0x1ec099404f856e 0xd2426d8673035a 0xb54142804f068a)) (q (w 0x1322027c2b70a62 0x4ac103804f03d6 0x1dc215842f007a 0x1ec33b404f840a) (w 0x1a5c26f81ad0266 0xf410284d300d6 0x12f402780770856 0x14c411e8518807b))) (q (q (w 0x46c2ba823a809f 0x9242ad407787b6 0x7ae07786b08257 0x8161bc85a10a09) (w 0x86a103c44f066e 0x4b42c1421b81fe 0xf8c10d412d873e 0x16c18a82cc8437)) (q (w 0x16e0b884470392 0x178a0e4c3030c69 0xf842e8423786ba 0x3b61ec80ec847b) (w 0x1a8a11fc3e10725 0x2402542918366 0x7e022801e8013 0xfa025c1ad0405)))) (q (q (q (w 0x8cc314403f836a 0x3ce21580f28407 0x19c2119c4a10bd9 0x1e430b42cd804a) (w 0xa7c1c640798a66 0xf0c1e581a8853f 0xe4415183ac8627 0x3f401b804904e2)) (q (w 0x9041c1403784c2 0xa8e2df85208093 0x66218ac0850d5d 0x1a404283110bb6) (w 0x2a0b4c169056e 0x12640a3824f0082 0x12429841478d06 0x2ae1a280aa8093))) (q (q (w 0x107432a82250af1 0xa5414d8371082e 0xd1417685590052 0xc6c23f4295856e) (w 0xbb401484830642 0xd142ac8295056e 0x7ac20e4295856e 0xa6e1a285590a9a)) (q (w 0xadc14a833783ee 0x9543498474852b 0x3fc311839302a2 0x98400543bd87c6) (w 0x10961a5816887db 0xe4a227c2550c1d 0x118e1f1855904aa 0x11c62648337099d)))))) (q (q (q (q (q (w 0x1261e8806b0091 0x2c41a1864b0c6d 0x33433080850622 0x11d615b806300d2) (w 0x198223fc2b705aa 0xb342ac4425884a 0xdbc03f83210166 0xadc0668531015a)) (q (w 0x9043194483868a 0x8c224cc5310c1e 0x141607d8231842e 0x1ae433e807b016d) (w 0x54424e452786d2 0x14fe07d86688a67 0x5c40be807709a5 0xe2406d853f02c2))) (q (q (w 0x183c120807b08c6 0x3ec1e882b70a62 0x14fe24882550a8a 0x3ec0b082150351) (w 0xe7c03d86c107c6 0x12433b808300fe 0xadc29f84cf096a 0x141424e40498d0e)) (q (w 0x8560d88545077a 0xb2c00540498092 0x17a42cb83cf04fa 0xa5426f83f307b6) (w 0xf428c817d02c2 0xe741c480e901b6 0xf4429882410706 0x5d21c1c0490972)))) (q (q (q (w 0x165c13e800b0596 0xf6c2f4807702eb 0x162409584df07e6 0x15141e8803d052a) (w 0x4440e685c6852b 0xc6c12285d28223 0xee408883f104ea 0x19fc340847d0702)) (q (w 0x1b414a833702c6 0x12415b83fb00ca 0x5d2088c383007a 0x1dc2c4812b0bd2) (w 0x11c426983f307b6 0xf402483d1056e 0x44426140498a8a 0x14cc0d440498092))) (q (q (w 0x5f40e581610a1e 0xc641c480db02fe 0xadc29882d50482 0x3ec1f1863f07a2) (w 0x124412a860f00f6 0x44610a80490d0e 0x98420a853d0b35 0x1ec08886790b12)) (q (w 0xfec24882550c1e 0x644024836907a2 0x7cc24082568223 0x13fc17585870052) (w 0x137c24782770692 0x5f40e581d30a1e 0xa141c480db02fe 0x13c16a82410632))))) (q (q (q (q (w 0xda415b83fb0a62 0xf41e881110092 0x149a027c6870053 0x12402784bb02c6) (w 0x1b4032805f0222 0x34c00440298052 0x1ec159800b04fa 0x1264139826104b6)) (q (w 0x12ac18580470d36 0x162429886970482 0x34c04780b68013 0x17c0fb84250956) (w 0x4641ad8218809f 0x134c21483db00ee 0x16240958009009e 0xf442a280290992))) (q (q (w 0x2601e81110092 0xa600486650d05 0x12602f85eb0975 0x11d4261404f8012) (w 0xf4014804f0952 0x13c0da8146809f 0x13e004802900be 0x101c20282f9098d)) (q (w 0x5840b4818d03ee 0x1a418886b90532 0xadc3308063010a 0x12407383d1070a) (w 0xa4004805f007a 0x2401f84a9009e 0x188418782ea8013 0xbb2014c48108d2)))) (q (q (q (w 0x11a4014830f0106 0xcf41a285cc8053 0xfe06282fa807b 0xf4c1f984950a11) (w 0x87c1d484268093 0x17cc1b784c7067a 0x13e1f184bd04fa 0x181407f81610351)) (q (w 0x72c0f485ad02f6 0x2425f408f87c6 0x51e18382068223 0x1af20a5c14b0211) (w 0x3ec1f1840d0796 0x12442f283ec82d3 0x41a0bac3cd02e6 0x8bc302840b025e))) (q (q (w 0x6b424d819f0796 0x1a42097c04b01f6 0x8440bd829703f2 0xa041db83b3057a) (w 0x7a61a284630b9e 0xcf40b0852b06dd 0x13c41f983df0316 0x334056807b03d2)) (q (w 0x2426684ed09c2 0x130c2f984c6840f 0x54c2ee42158632 0x130a10cc22d0166) (w 0x5fc06d8219019a 0x89420c84fa8433 0xc4c03d80ad019a 0x12441d1859f02a2))))))) (q (q (q (q (q (q (w 0x85420683e7071e 0x13a10ac0fb07c6 0xc6419884c30b0a 0xfcc290840d051e) (w 0x86407d8207042a 0x72c10c404f81f6 0x5a2027c0fb009e 0x134c2f983190ade)) (q (w 0xa3c2fe4169819a 0xfcc29083df081a 0x5640f9416982d2 0xaac11682290052) (w 0xd142f983710502 0x5c42224029819a 0x9f419c80490236 0xf7c110836706c2))) (q (q (w 0x5a40e5802909a6 0x81c02784cf019a 0x1da014c4bd01f6 0x1260c581710a8a) (w 0x334056807b01f6 0x3a4129404f8986 0x1262b7804880ef 0xa6014804f0869)) (q (w 0xe8c1c883c70ac5 0xecc108841703de 0x13e1f1834508c6 0x3ec027804909d1) (w 0xa601484e50b0a 0x7a405683ef09e1 0xf5427684e1019a 0x2401483c107a6)))) (q (q (q (w 0xcd425f402981f6 0x36c152814a8093 0x5841e3817d0922 0x167c248414b81f6) (w 0x1140054159871e 0xf8c0b9814b0186 0x2a0b4c59b0297 0x12fc04e80a300ee)) (q (w 0x18fa0b4c00902d2 0x18e40b441e98a66 0x4ba014c0290972 0x1ec24d808f0782) (w 0x12c06481ad015a 0x52c2d280ae8097 0x10ac101810d0072 0x6b407d83e30096))) (q (q (w 0x23e06280f28097 0x12c267804f09a5 0xa404781e101f6 0x10a41ad80788053) (w 0x12ea025c3f307b6 0x10401b40298052 0xa425440378146 0x1e60b2817a8053)) (q (w 0x1892047c3e30c59 0x125c0fe81fb0c96 0x14640ca81970842 0x16ea079c08502c6) (w 0x21428183a30c92 0x4be0fb80850bea 0x3ce079814b8996 0x179c26780490095))))) (q (q (q (q (w 0x134c00483d5010a 0xe408541698996 0x36c0cb842101de 0x5a404281630a32) (w 0xa40c881b901e6 0x5a615f846081e7 0x192c09181bb08b9 0x65c2108497027a)) (q (w 0x2140b185190c0e 0x51e21781468323 0x182c0dcc1eb0a35 0x51c267803d0ad6) (w 0x88c04280ad0192 0x6440798009099a 0x84c211403d8052 0xfc198833904fa))) (q (q (w 0xf4269842b07b6 0x3cc0c884cd07aa 0x5a2014c0290012 0x141c30582ed03fa) (w 0x1aa40bf403d810a 0xa425440f383a6 0xd14108829a8053 0x5a601582f0828f)) (q (w 0x12720ddc089032e 0x45620684bb022a 0xe4c1c782a504f9 0xfd4172857504a2) (w 0xf4c1e183c907ee 0xf4c20a812d022a 0x456014805f066a 0x4b6248826705c9)))) (q (q (q (w 0x2425f81150985 0x12ec07d804e822b 0xdc244404f822a 0x12ec20a805f060e) (w 0xa40278415086a 0x90c25d40378222 0x40c25d404f806e 0x13e01b804f0207)) (q (w 0xdc027842f0985 0x12f201bc0370206 0xdc0a580850bf2 0xde418384be809f) (w 0xcf4261842f0092 0x2c42b582f10192 0x2423080230056 0x7f40b18085032e))) (q (q (w 0x13c03080670c0e 0xf201bc029006e 0xf6042860b02d2 0x12a01bc0370971) (w 0xf4c26384c3066a 0x12600484bf006e 0x62c1e6812d02e9 0xdc263404b81f6)) (q (w 0xad432f8490806f 0x28c005824d05ca 0x12e025807b013a 0x65c0fa864b08c1) (w 0x2140b186070162 0x12f42c2804b0976 0x184033805f007e 0x197425d404b87a6)))))) (q (q (q (q (q (w 0xea41b38591084e 0x12c198833904fa 0xa402483db07e6 0x12e400484bf006e) (w 0xaf417640298952 0x112c03740378692 0xafc3264049886e 0x1415f82ec8097)) (q (w 0xe5417540058092 0x9f2027c211083a 0xe2a037c2890542 0xf340d040a3872e) (w 0x14403a4103878a 0x4462e284b880eb 0x16ba024c04b0091 0x124426a404b812e))) (q (q (w 0x92c1f6826e822b 0x1dc184804700e6 0x1cc073802880e7 0x35c10240778a92) (w 0x4b619a842f060e 0x52e1aa830305e5 0xbca0b4c3230801 0x6c0054175877e)) (q (w 0x7ce2a582d483d7 0xdda101c3970bc1 0x12fa102c351065a 0x1ada103c00900ee) (w 0x25413286030cde 0x56c2534213814a 0x324103821309c6 0x2f40e5837501aa)))) (q (q (q (w 0x35c05f81ed0182 0x1034204813106f2 0x130205ec3f5065e 0x2f610380bd0a82) (w 0xc5c06082f70981 0x81c05e83bb077e 0x2f6197837907ea 0x2fe270807709c5)) (q (w 0xdea060c0090981 0xeec328415b81aa 0xc0c12c82f283db 0xd4c045420786a6) (w 0xd3c05e408b8606 0x5d61dd8174817b 0xbd20a5c3dd0295 0x2b2109c08b0b6a))) (q (q (w 0x12006c0b1001a 0x4425040058092 0x2cc16c82d50042 0x8c2a84011815a) (w 0x66400680b102ce 0x362d98137032a 0x8626c800909ad 0x36c1da8203070d)) (q (w 0x1260ea817f02f6 0x2b6004807709d9 0x11ba09bc1d50821 0x59e0b1806500da) (w 0xb52101c0650b61 0xccc1bf42158576 0x87e191857c8433 0xde2110c0d70b45))))) (q (q (q (q (w 0x121c194422f865a 0xe340a683ac8487 0xc8c27e424b8726 0xdca129c00904a3) (w 0x15840d1425b864a 0x49c090822c8347 0x9cc1588552824f 0x98a132c24f0d66)) (q (w 0xdac11542638b7a 0x7f40ec4267883a 0x9a416f41d983f6 0x7660fb81d884d3) (w 0x9ce21583dd0c9d 0xe4a13ac5890015 0xeb41f0825d029a 0xb7400e8316829b))) (q (q (w 0x3608f800c803b 0x2a0a8c1510759 0x2641074281805a 0x19c00785188133) (w 0x984080420f8b26 0x4c40d5410187c6 0x6ae1ec80eb070a 0x66c10b8151071d)) (q (w 0x5ac1f1805b0312 0x6240ce805c842f 0x6fc10b405d82d6 0xf8c24581a9054a) (w 0xf2408b83d902d6 0x16402a82c9058a 0x6fc0cd8188833b 0xa341d0418982d6)))) (q (q (q (w 0x6040cdc389070a 0xf6402d818f03c6 0xb2416283c9022e 0x6741c7405980b2) (w 0xf8c02a80590312 0xfe40ac405987b2 0xf8c0b58059079e 0x16e08b811907b2)) (q (w 0x1440c781830335 0x7040e1805b00ba 0x1641e781c507ee 0xf640b583e3022e) (w 0x3fc0d5811a80b3 0x107c0a8405b80b2 0x14402a81a9079e 0x122c15283d902d6))) (q (q (w 0x1561f1805b071e 0x3ac1c281310319 0x27410d405b87b2 0x16402a805b0236) (w 0x404005405582d6 0x15a202ac0ed00aa 0x30425f4059858e 0xfa41d885e080bb)) (q (w 0x5c40a4409d83aa 0x65434f81968183 0x69c0a2851681d7 0x45e1ab82fe81ff) (w 0x147208cc3d10255 0x114132412b860e 0x77c0f285748263 0xd4332826e8293))))))))) (q (q (q (q (q (q (q (q (w 0x2ec098805f0016 0x11c0db80b90c86 0xd606c830b0012 0x10600580410521) (w 0x61c2928149020d 0x5bc1ec80e703be 0xa42020c1b30082 0x183a020c041008a)) (q (w 0xb5414280af059a 0x19ea05cc531056e 0x137205dc041006a 0x36600484b70d2e) (w 0x13fc00182990aad 0x12ea001c60f0172 0x2e601a84a90d2e 0x4c625b806b09a1))) (q (q (w 0x10401a86870171 0x2c02b860c806b 0x4cc07d81e90202 0x2c02b85a88083) (w 0xd6407d80410202 0x2400f8035035a 0x1ac0c8401f8176 0x1063328048806b)) (q (w 0x90416886570805 0x1aac005404983aa 0x6d4073807101da 0x1ae202bc0470972) (w 0x2dc29a807b02c6 0x17c032806d0b32 0x15c26284bd0082 0x15e0698009003e)))) (q (q (q (w 0x16e02d81610d71 0x21402f806900c6 0x92426e80d90742 0x39c3418055070a) (w 0x1c600484b707b2 0x58405bc18b0b35 0x20c03f80b98d82 0x3ec12a82ef00f6)) (q (w 0x134409880d90922 0x2415b84b700e2 0x165405c84d480e3 0xd403d808300fe) (w 0xa1418f84af0006 0xadc29882d50082 0x5dc02b80710d0e 0x56c2524003803e))) (q (q (w 0x32c20a812f0866 0x9424980b1069a 0xc9c18f823308ca 0xb4c03480630632) (w 0xcf415b83690a62 0x2430784ff0532 0x2c41128400806b 0xac01283b50332)) (q (w 0x18c16886370d72 0x1a0c264869700d2 0x13fc14c80350482 0x9630782550922) (w 0x1a4031805b0741 0x1a5c1c2824900be 0x4541ec80e70d06 0x15c03880250996))))) (q (q (q (q (w 0x7c30782550006 0x15425d401f8012 0x3ec05b4025810a 0xf040b982748057) (w 0x9426481010056 0xc00f807b010a 0xc02b84a88007 0x7e00484c48007)) (q (w 0x75c32c81250aa9 0xae30a8220804b 0x8ba01ac3e10c35 0xcb41eb404186a2) (w 0x185400d40578586 0x9e42b8825a80b7 0x18e3318343067e 0x9ea034c34501fd))) (q (q (w 0xfe4223407187a2 0xa0c1fe407f8236 0x110205bc32506da 0xd0c1b640b983ea) (w 0x79c25c40bb8556 0x160dd80048197 0x106414e83a70a51 0x11dc30840d3834e)) (q (w 0x1ac28540d98422 0x456052800a81db 0x50a097c1d108e5 0x27c17a41318666) (w 0x4ce0238290813f 0x50e2608003097d 0x13c20a4c06b087d 0x17fa0a8c4f70006)))) (q (q (q (w 0x4c20acc3970482 0x4940bf4131860e 0x5ae0eb865902b7 0x171a00cc0190015) (w 0x17820c0c17b00c2 0x13120c1c17b076a 0x9c20c4c0090a16 0x1be137839100de)) (q (w 0x5f40b3c02702cd 0x58c0fb85f90ace 0x6540b381928317 0x3bc11f416782c6) (w 0x30c2d3418d8ace 0xb4019806e8187 0x138400484e2805b 0x1be2a782e68067))) (q (q (w 0x18020c7c1d5092d 0x7c405c4193856e 0xc1c30a83768173 0x5bc25c405780ae) (w 0x7440b2818082df 0x2ca0b2c3e9038e 0x47434640b3801e 0x74c093822d0bc2)) (q (w 0x38607084b8824f 0x12e20c0c1870971 0xf6425c4185830a 0x6560d984b8830f) (w 0x12e20b6c16d0971 0x5dc34740e781ce 0xa60bb80288333 0x12e203ac17700e9)))))) (q (q (q (q (q (w 0x4cc25c405580aa 0x5de2a780ae8267 0x66e03686b502fd 0x18520cec3030bad) (w 0x6a618185730b3a 0x720d5c3030c4d 0xeec1e182e1014a 0xb04181834f0356)) (q (w 0xb840288114803b 0x81c12c85730776 0xb0418182f5055e 0x29400e827c814b) (w 0x144140826c803b 0xeec2ea825d0352 0xac412381310256 0x761608303003a))) (q (q (w 0xccc196809f04f9 0xc400c4051803a 0x45200cc2db04da 0x5d400c82e3049a) (w 0x9f430a85cb06a6 0xccc19682c10606 0xbc200cc051003a 0x2fa00ec60b0372)) (q (w 0x2b403b802103c2 0x45c26e403185d2 0x14627784f909ea 0x7842708117017d) (w 0x135c00c84d880ef 0x14602884c300ee 0xc602880310989 0x68c0af86850469)))) (q (q (q (w 0x16b41f280a7035a 0x1632028c4f309b6 0x14e41ab83030116 0x1440a181e1085e) (w 0xc4262801f059e 0xc0c12e809480a3 0xcc2728357014e 0xb3c262805109aa)) (q (w 0x4d40fc81fd0062 0x53411e403183de 0x1de14b852880a3 0x15fa045c0b90d31) (w 0xc8c2b681d50092 0x5040a2855e8093 0x27e28c84dc812b 0x29603383450079))) (q (q (w 0xc7409081cf00ed 0x33409d822d064a 0xfa40ea850d0bc2 0x25604a841880ef) (w 0xb62056c11d0aa9 0x1ac0b340a38146 0x157c01382e68173 0xb6413f8010804f)) (q (w 0xc0c05e802a8023 0xae0968143085e 0x2f631e86890961 0x25205fc2a1053d) (w 0x7dc04e409583fa 0x17602e84c4822b 0x1f603e8081086d 0x163c322802301d5))))) (q (q (q (q (w 0xa4c229845b00fa 0x3ae2ec84d680fb 0x45e278800909ed 0x136c26b800309b1) (w 0x48612e814a823b 0x2a095c16300f9 0xc1404c40938126 0x4b619e81388133)) (q (w 0xe9a09ac193003d 0xfcc15140318062 0x52e076801e828b 0x9ca0b3c3070431) (w 0x7540c1417587e6 0x4ee1f4813a8307 0x36115800d0451 0x64e181861504d5))) (q (q (w 0x68e0c380e70711 0x6a6182804704dd 0x6ae07d81ad033d 0x5ac0ff41b38416) (w 0x2bc007817c836b 0x11c085417d80ce 0x6b42d441b98362 0xd5c27541bf81f6)) (q (w 0x67c0f7804e8383 0xf8c07d808f00f6 0x23e00980de809f 0x7aa071c0e30209) (w 0x8f40a682a10186 0x6ba061c25d07c2 0x43204dc09b01f2 0x3060cf81a50182)))) (q (q (q (w 0x2c0af804301c5 0xf041e6817300fe 0x6dc0df809b01f6 0x5c00a85188087) (w 0x5e0e88078802b 0xf6c02180fb0475 0x26e060810a8087 0xbc08d80e1021d)) (q (w 0x11c04c402f81ea 0xae01584e08133 0x89a017c02f020d 0xcb430a40418082) (w 0x306183837d06f2 0x56416c40e186b6 0x1ac071c149043e 0x11ec06f40f58646))) (q (q (w 0x150c1938125048a 0x15ec0c1819b02fe 0xe1207cc06b03aa 0x38a082c397030e) (w 0x1822071c4dd01d6 0x7c26040eb8396 0x12b2085c049020f 0xc140b0807b032e)) (q (w 0x9f42ef8059046e 0x24a02cc11907a2 0x3f412e81a9049e 0x16425b4093806a) (w 0x9d202cc4b50092 0x9f408d82c70aba 0x3f408c83d10a8a 0x2ca07bc03501ee))))))) (q (q (q (q (q (q (w 0x13e404f812b019a 0x3dc07c806b09ba 0x17a4077809300b2 0x16612e83db006a) (w 0x177c2f4853704f9 0x27e12e8047060a 0x16612e849100b1 0x3d42f480f709cd)) (q (w 0x139404f84af07b6 0x42c261405980b2 0x4a411840b380b2 0x11c0d881b9021a) (w 0x55c02640f981f6 0xa1c01d813f019e 0xee235852d055a 0x53c228844903a2))) (q (q (w 0x80c21b85c70886 0x187400a818900ca 0x13540b1867f05a6 0xc8c15b84af01f2) (w 0xcc27184e701ea 0x13602c80b309ca 0x16c164802d0015 0x72412e81210b56)) (q (w 0x1660a1802d8606 0xd7419d404d809a 0xf440ba803f028a 0x134262842b018a) (w 0x97424884ba807f 0x1f600a807c8167 0xbf415a86890c81 0x3bc0cb807b06ca)))) (q (q (q (w 0x58c12e83db006a 0x1ac03e82d8806b 0x2ca03ec1630646 0x130c04f803f006a) (w 0x12ea01fc05d006b 0x12b2021c04d0086 0x43204fc49f01c6 0x2c03f804502be)) (q (w 0x5cc1e382610756 0x6fc24881ed0206 0x1fe10681ad01f6 0x27e1fd804d013e) (w 0x67c03d844f0921 0x13cc10681ad01f6 0x134021809f09b6 0x2d2021c03f006a))) (q (q (w 0x17c03286370d26 0x62405d801501a2 0xadc04fc61f026a 0x130c19180470982) (w 0x12ca05ac163036e 0x112401d407d80fa 0x10dc221814f04be 0x54032838108a2)) (q (w 0x4d40c486130406 0x1f415b80ed0c3e 0xee0b183230c3a 0x12d40cc819109e5) (w 0xfc02180b50076 0x1640268223006a 0xf6c2f480f6806b 0xe5c12085008077))))) (q (q (q (q (w 0x39c0c383850712 0xee01d84c4807f 0x10e1918035007d 0xea026c323007d) (w 0x13408384c30086 0xb401ac4c3006a 0xb625f80350286 0x11b420d808f002d)) (q (w 0x18c093815508b2 0xd60ea80cd0c62 0xee0b1808b0bf5 0x119a021c0650429) (w 0x136021843d025e 0x16619180a3043d 0x43a031c17708cd 0xb2032c04501d2))) (q (q (w 0x153c2c7407d8b92 0x1f61b2807c8117 0x9a2047c1d50979 0x9ac022828b00ea) (w 0xc0412e85d504de 0x1f42634045848e 0xb6400a843a80eb 0x9c04680b9089a)) (q (w 0x6d2046c04302c6 0xc8c27340a3802e 0x2ee27080b589ca 0x119a062c25109e1) (w 0x14f2067c1d103ae 0x8240ae821d00ca 0xf8c07d8101010e 0x69c07f81fe810f)))) (q (q (q (w 0x58c10040e38692 0x6c402740e9810a 0x38621680e0809f 0x9f2048c3a90121) (w 0x2940c840ed840a 0x119c22e808a814b 0x9e013845c8117 0x3d61d28347082d)) (q (w 0x1ba053c0a70365 0x4bc30e84670226 0x29c25d406f82c6 0x5c03140a7897a) (w 0xae01584ee80c7 0x3de207852f02fd 0x149207cc0290989 0x82c0d0823502e2))) (q (q (w 0x3ac0d040fd835a 0x35c0d6820b01fa 0x137c27483e301f6 0x38c041816481d7) (w 0x3fe1f481c7006e 0x36c1ff83970be1 0x23c0bd817f076a 0x40e1f5817a8203)) (q (w 0x23c25186bb0979 0x41e03a84c0811f 0x42e26c807d09bd 0x436274807d09c5) (w 0x40a03cc1cd00f1 0x1462081c1d702b6 0x17da087c4970246 0x1362056c1d3015a)))))) (q (q (q (q (q (w 0xf8c07e4113847a 0xac27640fd81f6 0x7dc01385668057 0x44e31f8112804f) (w 0x4662e485c10b6d 0xb64190836b01b1 0x5410782b905ae 0x135a06cc06b0256)) (q (w 0x36425f41218922 0x2ce05981190247 0xa9c06c85c909dd 0x8f4248814d09ba) (w 0x2ce03e80b304ba 0xd8c1af804504f9 0x4b40ed40458b92 0xecc15a803105fa))) (q (q (w 0x540be82d700f6 0xac03584130256 0x9741f081630232 0x136c05080c2802b) (w 0x97403e80190602 0x136c21782128063 0x8f40a684910a26 0x54018802b00d6)) (q (w 0x145200ac25d00fa 0xe415a864500f6 0x1ac120819d05ae 0x72401581930c2a) (w 0x5427c83030032 0x144425d401584ba 0x2cc00a825d031a 0x5607c84c100ea)))) (q (q (q (w 0x5408780450179 0xcac23c848c8057 0x105c1428245061a 0x3740f985430746) (w 0x3340908113076a 0xba4079817b02fe 0x1ac090403183a6 0x97402280a70062)) (q (w 0x42a00ac02b002a 0x97401580150922 0xa4260401585d2 0x6b41184015802a) (w 0x54262402981f6 0xaa41b180c6802b 0x45a015c23d00a2 0x642784031805a))) (q (q (w 0x10201cc07d09f6 0x10618380c102ce 0x163a028c0450981 0x22c031854f0046) (w 0x18e24b80cf002e 0x48c28c80db0a91 0x130203ac01502d6 0x1d603a807d814e)) (q (w 0x14603a80510179 0x7fc24285ef0835 0x2dc0e380f501fe 0x69c051806707d2) (w 0x1440528069068a 0x14600a8077002a 0xdac0374069820e 0x118432581bb0162))))) (q (q (q (q (w 0x19c030858f027a 0x58c0c88607010a 0xa4072854880eb 0x1d426384bb097a) (w 0xa600a805100d2 0xa403ac02d09e1 0xd402880690296 0x18a014c01500d2)) (q (w 0xd608183e9012a 0x1f2028c01500fa 0x102028c051041e 0x13cc27b842d01ae) (w 0x98a01cc03900ea 0x9741ab805b80b6 0x13ec27b81c90606 0x43401c82cf005a))) (q (q (w 0x14601480510073 0x157c0f7802b0981 0x5f422f80f100f6 0x25401a84670002) (w 0x40c1f4841502c6 0x1f40648039002e 0x60288029002a 0x13b2003c0070185)) (q (w 0x16a015c4f3008a 0x72412e83030382 0xac00cc4c10032 0x6000806b0052) (w 0x472015c1ad010d 0x2bc03d85f10356 0x7bc22a80df001e 0x36c1f480d3090a)))) (q (q (q (w 0xedc1cc866b072e 0xba40bd817f0cb2 0x3e00b81030322 0x3c0e580fd0975) (w 0x64407181910d0a 0x3e25e8103002e 0x139427d807f09b5 0x1a1407080ea802f)) (q (w 0x5c00180750202 0x15a007c191001e 0x2c42b280c90632 0xcf41a580230c8e) (w 0xf401b858f0116 0x21404a81fb097e 0x8e1f481c70c0e 0x1054015c02b0975))) (q (q (w 0x1ac2618023097a 0xa4000800f00ce 0x90c22b4023802a 0x15541ff80df0732) (w 0xc3c1d981c701d2 0x4f4230806f0c3e 0x58c30380850b1e 0x104216802a806b)) (q (w 0xd400b84bd0d0a 0x19c035802300ea 0xa4000800f00c2 0x20c12b4001802a) (w 0xd2415e803705d6 0x66c07b400f84ee 0x121c007832900d6 0x1ab40e383990902)))))))) (q (q (q (q (q (w 0xfa409d850d0cb2 0x354076400f83aa 0x23c07d80910566 0x88c0988307098e) (w 0x5c02f8100802f 0xc03a82230976 0x187a001c00f0986 0xec23081c70766)) (q (w 0x5f403081f502c6 0x181c042818f0b1e 0x4014800302c6 0x1ac00c4003802a) (w 0x3e01484c30006 0x66c081813b01ed 0x3c001801903aa 0xa426180150002))) (q (q (w 0x62548003020e 0x98c00d80bf0495 0x1a001c25d07c2 0x1cc0a140078606) (w 0x404980010986 0x6c407d8618801f 0x45404e84d903de 0x3ec02540158002)) (q (w 0x660398000802f 0xf8c07d80970135 0x2a4002401b8362 0x5ec0bc80130002) (w 0x10c411c400582c6 0x1406881ef0396 0xd1420a8369034e 0x1362002c001036e)))) (q (q (q (w 0x542714013802e 0x13c402484e8802b 0x1b431b4017805a 0x10e40c480430cfe) (w 0x138405d84e3056e 0x5c1f4811501ea 0x99a00bc36907f6 0x42401381530282)) (q (w 0x2e404680db00f2 0x51c07784eb0316 0x45c0fb80ad0a8e 0x11c00b84c50066) (w 0xb400780010152 0xa00bc1630032 0x4182802d0b6e 0xc14023825d0a6e))) (q (q (w 0xe00c8001002e 0x13dc15b8253013d 0x6dc0b1802d09e2 0x11c00c800f0006) (w 0x1b402640178002 0x7404481890646 0xfec0018345000a 0x3c1f48095004a)) (q (w 0x6402e84c1002e 0x400181b70132 0x135409b84d68007 0x640018001009e) (w 0x137a002c00f068a 0x64001802d0036 0x131200bc001008e 0x131400a8017000a))))) (q (q (q (q (w 0x6c0104005802e 0xc0008047000a 0x21c26f40058032 0x6dc0018019005a) (w 0x21a00ac001000a 0x40db8019005a 0x62434e84fe802f 0x5c26b8439068a)) (q (w 0x140018019001e 0x140db8013002a 0x404980030002 0xe00f84be8003) (w 0x1600080e70a91 0x1302007c1050ac9 0x12fa009c4a90126 0x2ec0074015800a))) (q (q (w 0x3e0008369000a 0xa00bc5230975 0x1312001c017000a 0xc42788253007e) (w 0x1401682e90006 0x3a001c0130002 0x13a4174803301ce 0x4cc270801f005a)) (q (w 0x4c2548001000a 0x14c27840038006 0xc54062400f805a 0xb4007800908fe) (w 0x137c05584828013 0x26016800909ae 0x6f41a0845f01e1 0xc8c19081dd0272)))) (q (q (q (w 0x15c2007c001023e 0xdcc1a380110d4e 0x170c040800f06de 0x14ec2dc800d0452) (w 0x5408380cd03ee 0xc00280090976 0x61402f80588007 0x40c380e7032a)) (q (w 0x7641d7851e8013 0x139c28685650736 0xb41b484e9016a 0x22006c001000a) (w 0x13141f481690396 0x131c0018015001a 0xba004c005005a 0x2a006c00101ce))) (q (q (w 0x46c0ae800d00ca 0xf2c0b7816d00e2 0x44425e81950302 0x407381870632) (w 0xb6412081a28017 0x32c0ca818500be 0x4073800b097a 0x12ec00180150012)) (q (w 0x600080548007 0x50a004c0030985 0x1a005c009000a 0x1e0058009082a) (w 0x13ea004c02d02a1 0x1c083400b805a 0x14005800905d2 0x80070006))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2603198 : (runProg 5 (evenMask 217) (s2603198,get4 s2603198 0) p2603198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h64 h78 h79 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u56 := (R (R (R Z3957 u14 14) u78 78) u120 120)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have u84 := (R (R (R Z3943 u14 14) u20 20) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u114 := (R (R (R Z3953 u14 14) u50 50) u78 78)
  have u115 := (R (R (R Z3954 u14 14) u51 51) u78 78)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2603198 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1577 u15 15),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z3 1)⟩,⟨Z520,(R u37 Z1907 37),Z3649,Z520⟩,⟨(R u115 Z982 115),(R u100 Z2251 100),(R u115 Z982 115),(R u115 Z982 115)⟩,⟨Z1325,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z1325,Z1325⟩⟩,⟨⟨(R u1 Z90 1),(R u79 Z1599 79),Z3258,(R u1 Z90 1)⟩,⟨Z554,(R u101 Z1987 101),Z3872,Z554⟩,⟨(R u21 Z1080 21),Z2340,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1389,(R (R Z2803 u117 117) u120 120),Z1389,Z1389⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1712,Z3323,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u79 Z751 79),(R u121 Z2093 121),(R (R Z3951 u14 14) u78 78),(R u79 Z751 79)⟩,⟨(R u21 Z1142 21),Z2385,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u85 Z1482 85),(R u121 Z2934 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z462,(R u115 (R u100 Z1801 100) 115),Z3505,Z462⟩,⟨(R u84 Z920 84),Z2166,Z4068,(R u84 Z920 84)⟩,⟨Z1235,(R u79 Z2424 79),Z1235,Z1235⟩,⟨Z1530,(R u121 (R u115 Z3039 115) 121),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1584,Z3205,(R u65 Z25 65)⟩,⟨Z532,(R u101 Z1932 101),Z3668,Z532⟩,⟨(R (R u84 Z1038 84) u116 116),(R u100 Z2264 100),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1337,(R (R u114 (R Z2591 u113 113) 114) u116 116),Z1337,Z1337⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3293,(R u1 Z103 1)⟩,⟨Z565,(R u101 Z2000 101),(R (R Z3918 u14 14) u78 78),Z565⟩,⟨(R u85 Z1103 85),(R Z2351 u14 14),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1393,(R u115 Z2849 115),Z1393,Z1393⟩⟩,⟨⟨(R u79 Z343 79),(R u114 (R u100 Z1750 100) 114),Z3351,(R u79 Z343 79)⟩,⟨Z777,(R u121 Z2106 121),Z4034,Z777⟩,⟨(R u85 Z1157 85),Z2394,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1496,(R u121 Z2940 121),Z1496,Z1496⟩⟩,⟨⟨Z474,(R u100 Z1857 100),Z3522,Z474⟩,⟨(R u114 (R u84 Z925 84) 114),Z2170,Z4078,(R u114 (R u84 Z925 84) 114)⟩,⟨(R u57 Z1251 57),Z2435,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1541,(R u57 Z3106 57),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1588,Z3209,(R u1 Z39 1)⟩,⟨Z541,(R u101 Z1941 101),Z3747,Z541⟩,⟨(R u21 Z1046 21),(R u37 Z2287 37),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1341,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z118 65),Z1641,(R (R Z3311 u120 120) u124 124),(R u65 Z118 65)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z2048 100),Z3929,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1111 85),Z2361,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u84 Z1428 84),(R u56 Z2863 56),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u65 Z434 65),(R u114 Z1755 114),Z3471,(R u65 Z434 65)⟩,⟨(R u79 Z809 79),Z2135,Z4048,(R u79 Z809 79)⟩,⟨(R u85 Z1170 85),(R u79 Z2412 79),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1507,(R u121 (R u114 Z2977 114) 121),Z1507,Z1507⟩⟩,⟨⟨Z488,(R (R u100 Z1869 100) u116 116),Z3608,Z488⟩,⟨(R (R (R Z959 u17 17) u20 20) u51 51),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4123,(R (R (R Z959 u17 17) u20 20) u51 51)⟩,⟨(R u121 Z1274 121),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1554,(R Z3129 u53 53),Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u79 Z1595 79),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z63 65)⟩,⟨(R u79 Z545 79),(R u37 Z1969 37),Z3823,(R u79 Z545 79)⟩,⟨(R u85 Z1066 85),Z2329,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u56 Z2767 56),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z141,Z1655,Z3318,Z141⟩,⟨Z616,(R u57 Z2070 57),(R (R Z3944 u14 14) u78 78),Z616⟩,⟨(R u21 Z1131 21),Z2372,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R Z1443 u124 124),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z1443 u124 124),(R Z1443 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R u100 Z1796 100),Z3496,(R u65 Z447 65)⟩,⟨Z822,(R (R (R Z2143 u44 44) u58 58) u170 170),Z4055,Z822⟩,⟨(R u56 Z1197 56),(R u79 Z2417 79),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z1521 u14 14),(R u121 (R u114 Z2981 114) 121),(R Z1521 u14 14),(R Z1521 u14 14)⟩⟩,⟨⟨(R Z511 u78 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3635,(R Z511 u78 78)⟩,⟨(R u84 Z970 84),Z2220,Z4139,(R u84 Z970 84)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2484,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1562,(R u121 Z3144 121),Z1562,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1580,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z5 1)⟩,⟨Z521,(R u37 Z1908 37),Z3651,Z521⟩,⟨(R u84 Z1026 84),(R u100 Z2254 100),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1328,(R (R u114 (R Z2588 u113 113) 114) u116 116),Z1328,Z1328⟩⟩,⟨⟨(R u1 Z91 1),Z1606,Z3259,(R u1 Z91 1)⟩,⟨(R u79 Z555 79),(R u101 Z1988 101),(R (R Z3896 u14 14) u78 78),(R u79 Z555 79)⟩,⟨(R u21 Z1081 21),Z2341,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1390,Z2806,Z1390,Z1390⟩⟩,⟨⟨(R u84 Z181 84),Z1730,Z3325,(R u84 Z181 84)⟩,⟨(R u79 Z772 79),(R u121 Z2096 121),(R (R Z3952 u14 14) u78 78),(R u79 Z772 79)⟩,⟨(R u21 Z1143 21),Z2387,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u85 Z1488 85),(R u121 Z2935 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z463,(R u115 Z1811 115),Z3517,Z463⟩,⟨(R u84 Z921 84),Z2167,Z4069,(R u84 Z921 84)⟩,⟨(R u57 Z1239 57),(R u79 Z2426 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1533,(R u121 (R u115 Z3040 115) 121),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z1585 79),Z3206,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z533 u15 15),(R u101 Z1933 101),Z3670,(R Z533 u15 15)⟩,⟨(R (R u84 Z1039 84) u116 116),(R u100 Z2267 100),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1338,(R u114 (R Z2592 u113 113) 114),Z1338,Z1338⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3294,(R u1 Z104 1)⟩,⟨Z566,(R u56 Z2019 56),Z3923,Z566⟩,⟨(R u85 Z1106 85),(R Z2353 u14 14),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u84 Z1422 84),(R u115 Z2850 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩⟩,⟨⟨(R Z349 u69 69),(R u114 (R u100 Z1752 100) 114),Z3412,(R Z349 u69 69)⟩,⟨Z794,(R u121 Z2109 121),Z4035,Z794⟩,⟨(R u85 Z1159 85),Z2399,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1500,(R u121 Z2941 121),Z1500,Z1500⟩⟩,⟨⟨Z475,(R (R u100 Z1865 100) u116 116),Z3524,Z475⟩,⟨(R u114 Z927 114),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4114,(R u114 Z927 114)⟩,⟨(R u121 Z1265 121),Z2439,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1544,(R u57 Z3112 57),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1589 79),Z3210,(R u1 Z43 1)⟩,⟨Z542,Z1958,Z3754,Z542⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2304 101),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R u115 (R Z2644 u113 113) 115) u116 116),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z128 65),Z1650,(R (R Z3312 u120 120) u124 124),(R u65 Z128 65)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z2055 100),Z3930,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1112 85),Z2366,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u84 Z1431 84),(R u57 Z2924 57),(R u84 Z1431 84),(R u84 Z1431 84)⟩⟩,⟨⟨(R u65 Z437 65),(R u114 Z1758 114),Z3488,(R u65 Z437 65)⟩,⟨(R u79 Z810 79),(R (R (R Z2138 u44 44) u58 58) u170 170),Z4049,(R u79 Z810 79)⟩,⟨Z1182,Z2413,Z1182,Z1182⟩,⟨Z1511,(R u121 Z2978 121),Z1511,Z1511⟩⟩,⟨⟨Z489,(R (R u100 Z1870 100) u116 116),Z3610,Z489⟩,⟨(R u84 Z967 84),Z2217,Z4124,(R u84 Z967 84)⟩,⟨(R u121 Z1277 121),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1557,(R u121 Z3132 121),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1596 79),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z65 65)⟩,⟨Z546,(R u37 Z1970 37),Z3854,Z546⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2330,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1372,(R u56 Z2768 56),Z1372,Z1372⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1656,Z3319,(R (R Z165 u20 20) u36 36)⟩,⟨Z617,(R u57 Z2074 57),(R (R Z3945 u14 14) u78 78),Z617⟩,⟨(R u21 Z1133 21),(R Z2377 u78 78),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),(R u121 Z2930 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z450 65),(R u115 (R u100 Z1797 100) 115),Z3498,(R u65 Z450 65)⟩,⟨Z883,Z2161,Z4056,Z883⟩,⟨(R u56 Z1202 56),(R u79 Z2418 79),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z1524 u14 14),(R u121 (R u115 Z3036 115) 121),(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩,⟨⟨Z512,(R u101 Z1895 101),Z3639,Z512⟩,⟨(R u115 (R u84 Z971 84) 115),Z2221,Z4140,(R u115 (R u84 Z971 84) 115)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2485,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1566,Z3158,Z1566,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u79 Z1582 79),Z3193,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z522,(R u37 Z1910 37),Z3665,Z522⟩,⟨(R u84 Z1036 84),(R u100 Z2258 100),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1335,(R (R u114 (R Z2589 u113 113) 114) u116 116),Z1335,Z1335⟩⟩,⟨⟨(R u1 Z92 1),Z1609,Z3260,(R u1 Z92 1)⟩,⟨(R u79 Z556 79),(R u101 Z1996 101),Z3902,(R u79 Z556 79)⟩,⟨(R u21 Z1083 21),Z2343,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1391,(R u56 Z2814 56),Z1391,Z1391⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z1735 u33 33) u36 36) u50 50),Z3327,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u79 Z773 79),(R u121 Z2100 121),(R (R Z3959 u14 14) u78 78),(R u79 Z773 79)⟩,⟨(R u21 Z1144 21),Z2388,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u85 Z1490 85),(R u121 Z2937 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z469,(R u100 Z1845 100),Z3519,Z469⟩,⟨(R u114 (R u84 Z922 84) 114),Z2168,Z4070,(R u114 (R u84 Z922 84) 114)⟩,⟨(R u57 Z1242 57),(R u79 Z2427 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1537,(R u121 Z3041 121),Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1586,Z3207,(R u1 Z37 1)⟩,⟨(R Z534 u15 15),(R u101 Z1937 101),Z3745,(R Z534 u15 15)⟩,⟨(R (R u84 Z1040 84) u116 116),(R u37 Z2278 37),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1339,(R (R u115 (R Z2641 u113 113) 115) u116 116),Z1339,Z1339⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3300,(R u65 Z116 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u56 Z2025 56),Z3924,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1107 85),Z2356,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u84 Z1425 84),(R (R Z2856 u117 117) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R Z376 u136 136),(R u100 Z1753 100),Z3424,(R Z376 u136 136)⟩,⟨Z796,(R Z2112 u97 97),Z4039,Z796⟩,⟨(R u85 Z1168 85),(R Z2406 u15 15),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1501,(R u121 Z2944 121),Z1501,Z1501⟩⟩,⟨⟨Z479,(R u100 Z1866 100),Z3525,Z479⟩,⟨(R u114 Z929 114),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4115,(R u114 Z929 114)⟩,⟨(R u121 Z1268 121),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1547 u78 78),(R u57 Z3117 57),(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u79 Z1591 79),Z3211,(R u1 Z44 1)⟩,⟨(R u79 Z543 79),(R u37 Z1959 37),Z3756,(R u79 Z543 79)⟩,⟨(R u85 Z1060 85),(R u101 Z2320 101),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u115 (R Z2646 u113 113) 115),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z129 65),Z1653,(R (R Z3315 u120 120) u124 124),(R u65 Z129 65)⟩,⟨Z612,Z2064,Z3931,Z612⟩,⟨Z1129,Z2367,Z1129,Z1129⟩,⟨(R u84 Z1434 84),(R u57 Z2925 57),(R u84 Z1434 84),(R u84 Z1434 84)⟩⟩,⟨⟨(R u65 Z441 65),Z1765,Z3491,(R u65 Z441 65)⟩,⟨(R u79 Z812 79),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4050,(R u79 Z812 79)⟩,⟨(R u56 Z1191 56),Z2414,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1513,(R u121 Z2979 121),Z1513,Z1513⟩⟩,⟨⟨(R Z506 u78 78),(R u37 Z1875 37),Z3613,(R Z506 u78 78)⟩,⟨(R u84 Z968 84),Z2218,Z4131,(R u84 Z968 84)⟩,⟨(R u121 Z1280 121),Z2482,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1558,(R u121 Z3137 121),Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1597,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z70 65)⟩,⟨(R u79 Z550 79),(R u37 Z1972 37),Z3866,(R u79 Z550 79)⟩,⟨(R u21 Z1077 21),Z2332,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1375,(R u114 Z2796 114),Z1375,Z1375⟩⟩,⟨⟨(R u84 Z175 84),Z1657,Z3321,(R u84 Z175 84)⟩,⟨(R u79 Z657 79),(R u57 Z2076 57),(R (R Z3946 u14 14) u78 78),(R u79 Z657 79)⟩,⟨(R u21 Z1140 21),Z2382,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u21 Z1452 21),(R u121 Z2931 121),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z455,(R u115 (R u100 Z1799 100) 115),Z3500,Z455⟩,⟨Z900,Z2164,Z4063,Z900⟩,⟨(R u84 Z1213 84),Z2420,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1525 u14 14),(R u121 Z3037 121),(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩,⟨⟨Z515,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3641,Z515⟩,⟨(R u115 (R u84 Z972 84) 115),Z2222,Z4167,(R u115 (R u84 Z972 84) 115)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2486,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1571,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1571,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1583,Z3199,(R u65 Z21 65)⟩,⟨Z528,(R u37 Z1912 37),Z3666,Z528⟩,⟨(R (R u84 Z1037 84) u116 116),(R u100 Z2260 100),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1336,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z1336,Z1336⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3263,(R u1 Z102 1)⟩,⟨(R u79 Z557 79),(R u101 Z1998 101),Z3908,(R u79 Z557 79)⟩,⟨(R u21 Z1085 21),Z2346,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1392,(R u56 Z2815 56),Z1392,Z1392⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u100 Z1749 100),Z3328,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u79 Z775 79),(R u121 Z2102 121),(R (R Z3960 u14 14) u78 78),(R u79 Z775 79)⟩,⟨(R u85 Z1156 85),Z2390,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u85 Z1493 85),(R u121 Z2938 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z473,(R u100 Z1846 100),Z3521,Z473⟩,⟨(R u114 (R u84 Z924 84) 114),Z2169,Z4077,(R u114 (R u84 Z924 84) 114)⟩,⟨(R u57 Z1248 57),(R u79 Z2428 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1539,Z3105,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u79 Z1587 79),Z3208,(R u1 Z38 1)⟩,⟨(R u79 Z539 79),(R u101 Z1939 101),Z3746,(R u79 Z539 79)⟩,⟨(R (R u84 Z1041 84) u116 116),(R u37 Z2281 37),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1340,(R (R u115 (R Z2642 u113 113) 115) u116 116),Z1340,Z1340⟩⟩,⟨⟨(R u65 Z117 65),Z1640,Z3306,(R u65 Z117 65)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z2042 100),Z3925,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1109 85),Z2358,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1426,(R u56 (R u52 Z2860 52) 56),Z1426,Z1426⟩⟩,⟨⟨(R u1 Z408 1),(R u114 (R u100 Z1754 100) 114),Z3427,(R u1 Z408 1)⟩,⟨(R (R Z798 u14 14) u15 15),Z2117,Z4041,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1169 85),Z2409,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1504,(R u121 (R Z2945 u113 113) 121),Z1504,Z1504⟩⟩,⟨⟨(R Z481 u14 14),(R (R u100 Z1868 100) u116 116),Z3598,(R Z481 u14 14)⟩,⟨Z936,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4122,Z936⟩,⟨(R u121 Z1271 121),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1553,(R u57 Z3118 57),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1592,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z45 1)⟩,⟨(R u79 Z544 79),(R u37 Z1961 37),Z3774,(R u79 Z544 79)⟩,⟨(R u85 Z1062 85),Z2325,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2753,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z139,Z1654,Z3317,Z139⟩,⟨Z613,(R u57 Z2067 57),Z3938,Z613⟩,⟨(R u21 Z1130 21),Z2369,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u84 Z1437 84),(R u57 Z2928 57),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z1788 u33 33) u36 36) u51 51),Z3495,(R u65 Z446 65)⟩,⟨(R u79 Z813 79),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4054,(R u79 Z813 79)⟩,⟨(R u56 Z1192 56),(R u79 Z2415 79),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z1518,(R u121 (R u114 Z2980 114) 121),Z1518,Z1518⟩⟩,⟨⟨(R Z508 u78 78),(R u37 Z1879 37),Z3632,(R Z508 u78 78)⟩,⟨(R u115 (R u84 Z969 84) 115),Z2219,Z4132,(R u115 (R u84 Z969 84) 115)⟩,⟨Z1288,Z2483,Z1288,Z1288⟩,⟨Z1560,(R u121 Z3138 121),Z1560,Z1560⟩⟩⟩,⟨⟨⟨Z87,(R u79 Z1598 79),Z3252,Z87⟩,⟨(R u79 Z551 79),(R u101 Z1985 101),Z3868,(R u79 Z551 79)⟩,⟨(R u21 Z1078 21),Z2335,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1388,(R u114 Z2797 114),Z1388,Z1388⟩⟩,⟨⟨(R u100 Z176 100),Z1658,Z3322,(R u100 Z176 100)⟩,⟨(R u79 Z660 79),(R u57 Z2080 57),(R (R Z3950 u14 14) u78 78),(R u79 Z660 79)⟩,⟨(R u21 Z1141 21),Z2383,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u85 Z1475 85),(R u121 Z2933 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z459,(R u100 Z1800 100),Z3501,Z459⟩,⟨(R (R (R Z906 u17 17) u20 20) u50 50),Z2165,Z4064,(R (R (R Z906 u17 17) u20 20) u50 50)⟩,⟨(R u84 Z1219 84),(R u79 Z2421 79),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1527,(R u121 Z3038 121),Z1527,Z1527⟩⟩,⟨⟨Z516,(R u37 Z1906 37),Z3645,Z516⟩,⟨(R u115 Z980 115),Z2250,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2487,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R Z1574 u15 15),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1574 u15 15),(R Z1574 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2603198 ok2603198)
