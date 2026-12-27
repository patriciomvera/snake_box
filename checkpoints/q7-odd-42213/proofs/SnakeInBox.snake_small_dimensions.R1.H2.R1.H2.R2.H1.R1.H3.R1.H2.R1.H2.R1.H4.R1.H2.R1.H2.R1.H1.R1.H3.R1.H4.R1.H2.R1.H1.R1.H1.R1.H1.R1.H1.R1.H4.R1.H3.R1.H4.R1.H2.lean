import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2690081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767331) (lf 57349) (lf 57349)) (lf 127005875364007) (lf 1614019) (lf 132507057823917)) (node (node (lf 918828891648401540) (lf 15772155968) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 15906480269) (lf 16980549813)) (node (lf 5838725143) (lf 101716973625493) (lf 5839142982) (lf 3178789)) (node (lf 4362330141) (lf 95507501207548606221221916) (lf 6510313552) (lf 3187075))) (node (node (node (lf 2483134469) (lf 16912769148) (lf 2483134469) (lf 2483134469)) (lf 101716168335497) (lf 125908377182341) (lf 7449731119)) (node (node (lf 114908697043081) (lf 16107724912) (lf 114908697043081) (lf 114908697043081)) (lf 16040583343) (lf 16040845519) (lf 16846119099)) (node (lf 188437) (lf 105015777091735) (lf 14967070875) (lf 3309875)) (node (lf 6510092305) (lf 139100905971869) (lf 486444291670442020) (lf 126453501706256))) (node (node (node (lf 2617319431) (lf 105565196386356) (lf 2617319431) (lf 2617319431)) (lf 876603) (lf 14027382981) (lf 141303419363505)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 123709085556881) (lf 9445872513900345000124)) (node (lf 1286173) (lf 106115288719529) (lf 123709890978005) (lf 3293511)) (node (lf 55528894275589) (lf 96111964126363120197550110) (lf 1108016365720846534) (lf 125354795368476))) (node (node (node (lf 1140924423) (lf 117659958689846) (lf 1140924423) (lf 1140924423)) (lf 4094009381) (lf 1695939) (lf 2007267)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 14698602707) (lf 141303352131776)) (node (lf 4228112411) (lf 16845889723) (lf 8265136760400524181660) (lf 3318163)) (node (lf 8412526040113556504708) (lf 141300197744825) (lf 909419) (lf 125354929586206)))) (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 1613893) (lf 139104127590605)) (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 7449747535) (lf 1135041811574325428)) (node (lf 47832446984211) (lf 9002857885867424759972) (lf 9076798001593970114710) (lf 3211559)) (node (lf 794655) (lf 139101174472891) (lf 17248821457) (lf 9663963152))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 6789194545579406164104) (lf 56630687883271) (lf 132507191861423)) (node (node (lf 936845489248256136) (lf 123159530176596) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737416622121) (lf 1712209) (lf 68726792364093)) (node (lf 10404224882845128286226) (lf 100617327796375) (lf 53332555817045) (lf 3162431)) (node (lf 319523) (lf 35738356244535) (lf 1099008066820260004) (lf 86871887822876))) (node (node (node (lf 4765048839) (lf 117659824472116) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 1712325) (lf 1153054011731837104)) (node (node (lf 7748434236364146507923) (lf 15033262176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 16174948497) (lf 8255299647)) (node (lf 86322065875085) (lf 105565532897448) (lf 121510733455517) (lf 3244363)) (node (lf 125905692598437) (lf 106115691372703) (lf 1108016365720617126) (lf 138548935098396))) (node (node (node (lf 92918464454791) (lf 12214689846) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 1679437) (lf 2023651)) (node (node (lf 99516339626117) (lf 16913358972) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 1744981) (lf 3227907)) (node (lf 105014032031887) (lf 1548349) (lf 123710025195679) (lf 3342691)) (node (lf 56628540153895) (lf 141300197695665) (lf 1958123) (lf 138549069316126)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 11953940561512599404548) (lf 9298240007368015970476)) (node (node (lf 113810124955783) (lf 15033983072) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 495439944778039310) (lf 2056315)) (node (lf 100615985488019) (lf 9002857885867424645268) (lf 1843413) (lf 3162411)) (node (lf 532509) (lf 106115557138605) (lf 15504023779) (lf 100065222246416))) (node (node (node (lf 10000375941) (lf 123156577386536) (lf 10000375941) (lf 10000375941)) (lf 828759099802173576) (lf 13893165191) (lf 1076488969238724782)) (node (node (lf 1812111379) (lf 15772319828) (lf 1812111379) (lf 1812111379)) (lf 97318524493969) (lf 14027448465) (lf 563017030879117372)) (node (lf 120407194837147) (lf 7010591510958326464662) (lf 68725987057749) (lf 3326271)) (node (lf 1368227) (lf 4362592311) (lf 1099008066820014244) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 12080472116) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 114362498449544) (lf 1153054011597390000)) (node (node (lf 46732801122323) (lf 126459138850916) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320616) (lf 6107603027) (lf 901182)) (node (lf 121506572181645) (lf 4094124083) (lf 139103322218701) (lf 3211601)) (node (lf 99517413499013) (lf 864796144299327662) (lf 925799) (lf 98966650126366))) (node (node (node (lf 11342520453) (lf 12885450816) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 7315497029) (lf 2056403)) (node (lf 954848892909928580) (lf 32988906012708) (lf 50583239688212) (lf 3326211)) (node (lf 122608365592727) (lf 68723570860085) (lf 122609976598687) (lf 3178861)) (node (lf 88859811120685952352403462) (lf 1153027620231151792) (lf 68727060930661) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 1925283) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 14295801989) (lf 7584211023)) (node (node (lf 2951695233922430500872) (lf 15436636262) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12819226791) (lf 14027448463) (lf 1007707)) (node (lf 118208171532423) (lf 30239925518358) (lf 549489738181656602) (lf 3309867)) (node (lf 6510092317) (lf 139101174472877) (lf 7315693637) (lf 116557896908816))) (node (node (node (lf 13221666949) (lf 15771959336) (lf 13221666949) (lf 13221666949)) (lf 876589) (lf 127008023109831) (lf 62129856946225)) (node (node (lf 10134659219) (lf 125358687682646) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 15101206733) (lf 141304224653501)) (node (lf 102815008776339) (lf 9076653869361651826838) (lf 68725718556749) (lf 3227973)) (node (lf 29140078370853) (lf 4228341791) (lf 6912794663) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 105565330604086) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 12175328519692063703106) (lf 679987)) (node (node (lf 5704425477) (lf 138553766936676) (lf 5704425477) (lf 5704425477)) (lf 3959857203) (lf 102157552558725185994768402) (lf 141303419248833)) (node (lf 990878240020267148) (lf 12685107355) (lf 121510330736797) (lf 3178845)) (node (lf 6641602578041397330052) (lf 4362592317) (lf 827433) (lf 13087522846))) (node (node (node (lf 112710479126669) (lf 123158187999296) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 14832738501) (lf 1728691)) (node (lf 1237015) (lf 99517816152213) (lf 14832803989) (lf 3162395)) (node (lf 999903581552459926) (lf 68723839311917) (lf 1008928926440472734) (lf 3244399)) (node (lf 100616656707719) (lf 565315) (lf 68726792429613) (lf 12886237248))))) (node (node (node (node (node (lf 155653) (lf 14228414548) (lf 155653) (lf 155653)) (lf 127005338427527) (lf 1630403) (lf 139104396091597)) (node (node (lf 918828892453707908) (lf 131954281152576) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 8707854109071898083468) (lf 16443547861)) (node (lf 3691175943) (lf 103915996881045) (lf 5839142934) (lf 3227941)) (node (lf 6509813789) (lf 95509714830349899919622172) (lf 15101321437) (lf 3219847))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 101716705222821) (lf 1630279) (lf 110620845065368920025317422)) (node (node (lf 792713258540826760) (lf 16912449603) (lf 792713258540826760) (lf 792713258540826760)) (lf 16040452239) (lf 14966972559) (lf 1135045110511911098)) (node (lf 188425) (lf 135802505339063) (lf 14698569883) (lf 3178813)) (node (lf 10625756967207314882576) (lf 139100905906333) (lf 130307497681061) (lf 15771762704))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 1630405) (lf 141303419347153)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 132505178579089) (lf 9445872513899808129212)) (node (lf 4093878299) (lf 106115288703145) (lf 139103322218715) (lf 3342663)) (node (lf 88255274378863047984037892) (lf 106115691405495) (lf 1108016365720846502) (lf 126454307012636))) (node (node (node (lf 2751537159) (lf 123157516910646) (lf 2751537159) (lf 2751537159)) (lf 7315234853) (lf 1794255) (lf 2007251)) (node (node (lf 99516339626131) (lf 16107044971) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 14430134419) (lf 3162371)) (node (lf 4228112407) (lf 12550824091) (lf 9298167940976811344028) (lf 3162467)) (node (lf 1368103) (lf 141300197744817) (lf 876643) (lf 126454441230366)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 55531042086981) (lf 139104127590573)) (node (node (lf 96217938927759) (lf 14362001475) (lf 96217938927759) (lf 96217938927759)) (lf 4228243471) (lf 7449731143) (lf 16577781975)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 15101255893) (lf 3227943)) (node (lf 6509813777) (lf 103916399665309) (lf 1153045214564942032) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 828759099802173604) (lf 12027736546106338197510) (lf 131407143362735)) (node (node (lf 936845489248239752) (lf 125358553464916) (lf 936845489248239752) (lf 936845489248239752)) (lf 91882494649641645491191848) (lf 12396716465226540220432) (lf 68727664902236)) (node (lf 10404369013426501156891) (lf 105015642742935) (lf 68725987057755) (lf 3211583)) (node (lf 417827) (lf 4362592315) (lf 1062975421309026468) (lf 10469269532))) (node (node (node (lf 9597689991) (lf 123157382692916) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 14027366537) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 15772418144) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 132506252353681) (lf 999534)) (node (lf 103914386186381) (lf 105565532881064) (lf 139103053766813) (lf 3260747)) (node (lf 99517145063557) (lf 106115691307167) (lf 9076870067985174806694) (lf 10603487262))) (node (node (node (lf 9731907719) (lf 15772074038) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 5436448837) (lf 2023635)) (node (node (lf 117108525670533) (lf 138554572243056) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 50583239802948) (lf 3252619)) (node (lf 122606218076303) (lf 35738222026805) (lf 123710025162911) (lf 3211625)) (node (lf 56628540203047) (lf 869299194305118384) (lf 1925347) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 2751782949) (lf 15369609413) (lf 9298226494919463764140)) (node (node (lf 113811198828687) (lf 15301640259) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 14027448519) (lf 1024123)) (node (lf 118208171532435) (lf 1499191) (lf 15034138836) (lf 3195179)) (node (lf 794653) (lf 106115557138589) (lf 8634112179769926238370) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 828759099802157192) (lf 15503909063) (lf 1974385)) (node (node (lf 3422724115) (lf 131955623329876) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 132506252353743) (lf 68726725247036)) (node (lf 102814874558611) (lf 9076653869361651925158) (lf 53332555767837) (lf 3350935)) (node (lf 1466531) (lf 4362592303) (lf 1892455) (lf 100066027552796))) (node (node (node (lf 10134610055) (lf 15772057652) (lf 10134610055) (lf 10134610055)) (lf 1532067) (lf 745549) (lf 1007699)) (node (node (lf 3557007381) (lf 15301697636) (lf 3557007381) (lf 3557007381)) (lf 8855234388183685070992) (lf 5704933395) (lf 141304224686305)) (node (lf 121508719730837) (lf 4228341811) (lf 123709890863261) (lf 3162451)) (node (lf 125906229502117) (lf 864796144299262110) (lf 7584145449) (lf 100066161770526))) (node (node (node (lf 11342585993) (lf 13087801408) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 7315628109) (lf 2056371)) (node (lf 954862087519248530) (lf 32988906012692) (lf 14832804051) (lf 3350935)) (node (lf 122608365592719) (lf 35738221977645) (lf 1008928926708973774) (lf 3195245)) (node (lf 100617059377319) (lf 1153027620231119024) (lf 68727060930637) (lf 12214255651)))) (node (node (node (node (lf 1089541) (lf 16107044899) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 15369543813) (lf 7584210991)) (node (node (lf 79724190736521) (lf 1925187) (lf 79724190736521) (lf 79724190736521)) (lf 11745419407) (lf 14966972615) (lf 1007675)) (node (lf 118209782210711) (lf 34088551759894) (lf 14967087323) (lf 3326251)) (node (lf 532497) (lf 139101174472861) (lf 7315693605) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 385059) (lf 127007486173319) (lf 141303419363565)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 16174948557) (lf 139104127525053)) (node (lf 120409073901723) (lf 9076653868811560468630) (lf 68725718556701) (lf 3293509)) (node (lf 29139809902597) (lf 4228309039) (lf 56631493189671) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 1695949) (lf 67076786634802)) (node (node (lf 5704687637) (lf 15435915366) (lf 5704687637) (lf 5704687637)) (lf 3557187603) (lf 14430150867) (lf 141304157569248)) (node (lf 990895282651873428) (lf 16845873339) (lf 139103053717661) (lf 3277149)) (node (lf 8412526040113757855906) (lf 35738289143856) (lf 925737) (lf 116558836432926))) (node (node (node (lf 112711552868493) (lf 125357211287616) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 15906480325) (lf 9224480056518695862450)) (node (lf 3691175955) (lf 103916265447589) (lf 14295802005) (lf 3293467)) (node (lf 999903581552459918) (lf 33538661785629) (lf 1004422578034032798) (lf 3285391)) (node (lf 127005875314855) (lf 581699) (lf 110016382146554406048989228) (lf 1597475))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 1728707) (lf 139104396091565)) (node (node (lf 9961593105864873598982) (lf 138551351017536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228243495) (lf 1695823) (lf 16443547829)) (node (lf 5838659591) (lf 134702322458773) (lf 47834259308566) (lf 3309861)) (node (lf 253969) (lf 106115557187765) (lf 17248821471) (lf 85771570872336))) (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (lf 97318121808009) (lf 56630687948871) (lf 132507192058063)) (node (node (lf 936828446616682632) (lf 16913031292) (lf 936828446616682632) (lf 936828446616682632)) (lf 8781505959783715618958) (lf 16040714383) (lf 2072701)) (node (lf 1476558856) (lf 101717107859607) (lf 9224371956933029675162) (lf 3244349)) (node (lf 1335331) (lf 9298023808194401632412) (lf 130307497435301) (lf 131951059927056))) (node (node (node (lf 2617434119) (lf 13087703092) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 1712327) (lf 132507057660081)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 16175079633) (lf 9335178535360133824700)) (node (lf 6241361941) (lf 105565532897460) (lf 123709890977949) (lf 3162443)) (node (lf 99517413531813) (lf 106115691405471) (lf 1071983720075411622) (lf 10469859356))) (node (node (node (lf 2751537157) (lf 125356540198966) (lf 2751537157) (lf 2751537157)) (lf 7315365933) (lf 1794243) (lf 2007219)) (node (node (lf 117108525670547) (lf 16108052592) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 14698569875) (lf 3187075)) (node (lf 87421577519247) (lf 16845856923) (lf 9298167940976811278492) (lf 3195235)) (node (lf 30239724216359) (lf 106115557171377) (lf 1007723) (lf 10604077086)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 46734412128261) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 14362894422) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 5302181903) (lf 16577781943)) (node (lf 47832446984199) (lf 9002839869819446395028) (lf 1761493) (lf 3260711)) (node (lf 6510092319) (lf 139100906021045) (lf 1859683) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 116559507521576) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 14430101703) (lf 1080995317913796814)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 91882494649641645491191824) (lf 15101206735) (lf 68727664902204)) (node (lf 87421711769747) (lf 135802505322663) (lf 68725718605909) (lf 3277119)) (node (lf 811043) (lf 35738356211759) (lf 1099004218327990436) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 125356405981236) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 1613961) (lf 9445818464107209818288)) (node (node (lf 3556941843) (lf 131956428636256) (lf 3556941843) (lf 3556941843)) (lf 132504104607889) (lf 1728595) (lf 8188182590)) (node (lf 121506572230797) (lf 1531963) (lf 139103322218709) (lf 3293515)) (node (lf 125906229469349) (lf 105015911309471) (lf 843877) (lf 10940039198))) (node (node (node (lf 11342520455) (lf 131953610063926) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 7315529805) (lf 2023603)) (node (lf 117110136348821) (lf 1482805) (lf 50583239802900) (lf 3293443)) (node (lf 105014031999119) (lf 68723839311931) (lf 123710025097375) (lf 3228009)) (node (lf 56628540137479) (lf 9445602264933595545776) (lf 2056427) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 1925155) (lf 1335443) (lf 1335443)) (lf 2751766537) (lf 13758931077) (lf 1957999)) (node (node (lf 927837190414786694) (lf 15302418532) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702671) (lf 14966989007) (lf 8389615707)) (node (lf 118209782145171) (lf 34088551858214) (lf 1794139) (lf 3244331)) (node (lf 4362313745) (lf 139101174472885) (lf 1876069) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 368675) (lf 14430036103) (lf 7584211053)) (node (node (lf 5570207763) (lf 138552693194836) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 123709085573265) (lf 141304224768237)) (node (lf 120407060603027) (lf 9076653869361651925142) (lf 68725987057741) (lf 3178821)) (node (lf 1859747) (lf 4362592287) (lf 7449927751) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 131953475846196) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 745551) (lf 1007667)) (node (node (lf 5704491029) (lf 15772450916) (lf 5704491029) (lf 5704491029)) (lf 1466419) (lf 6107619411) (lf 141304224686273)) (node (lf 121508719730829) (lf 12819341499) (lf 139103322218653) (lf 3227987)) (node (lf 125905692565637) (lf 860289795624386718) (lf 843817) (lf 105563719991326))) (node (node (node (lf 86321394720901) (lf 116561118134336) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 14832771277) (lf 1859795)) (node (lf 954862087049461892) (lf 29140413874196) (lf 14295916693) (lf 3293455)) (node (lf 855771350710796430) (lf 35738221977629) (lf 1008928926708973726) (lf 3309933)) (node (lf 96218610196615) (lf 1153027620096901296) (lf 68727060930605) (lf 12215148598)))) (node (node (node (node (lf 2483101701) (lf 16107462768) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 125908377247941) (lf 7449927759)) (node (node (lf 114908697059469) (lf 1597547) (lf 114908697059469) (lf 114908697059469)) (lf 16040452263) (lf 16040714439) (lf 16980599003)) (node (lf 118209782145159) (lf 101717107957927) (lf 16846135515) (lf 3178801)) (node (lf 794641) (lf 103915996946589) (lf 6778560549) (lf 123154966773776))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 127008023044231) (lf 132507192107217)) (node (node (lf 14161191059) (lf 14362173526) (lf 14161191059) (lf 14161191059)) (lf 97318390276241) (lf 14027432081) (lf 9445872513900345131228)) (node (lf 981886983818403986) (lf 106115288719541) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 55528894308389) (lf 4228309023) (lf 61029808136231) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 1679555) (lf 2023669)) (node (node (lf 46731190509573) (lf 15772467302) (lf 46731190509573) (lf 46731190509573)) (lf 3691405331) (lf 14698586323) (lf 141304157569216)) (node (lf 990895282651873420) (lf 12819325107) (lf 139103053652125) (lf 3293533)) (node (lf 8412490009117514285188) (lf 141300197744829) (lf 1621357445350457384) (lf 117658348077086))) (node (node (node (lf 112710479093893) (lf 126456722931776) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 15906611405) (lf 16980549861)) (node (lf 5838659603) (lf 103916265447573) (lf 9003002017000365523092) (lf 3178785)) (node (lf 999903581552427150) (lf 68723570810925) (lf 1843297) (lf 3342703)) (node (lf 127004935774343) (lf 680003) (lf 139104396091621) (lf 1335363))))) (node (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 1859779) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 14227767363) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 5436465223) (lf 16443416757)) (node (lf 5838921751) (lf 6936804533563976614036) (lf 5839044630) (lf 3162407)) (node (lf 532511) (lf 106115557187741) (lf 15101305041) (lf 86871082516496))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (lf 101716168319113) (lf 47834057990151) (lf 132507192058031)) (node (node (lf 936845489248256140) (lf 117661971955796) (lf 936845489248256140) (lf 936845489248256140)) (lf 1450033) (lf 8781650092566125265038) (lf 68727732019293)) (node (lf 1269787) (lf 135802102669463) (lf 1810525) (lf 3277117)) (node (lf 303139) (lf 1564735) (lf 1099008066820260036) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 116560312827956) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 1630345) (lf 1153054011731837136)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 15101206673) (lf 9445872510601273245884)) (node (lf 6241624093) (lf 101717040857256) (lf 139103053766869) (lf 3195211)) (node (lf 95119098552453) (lf 106115691372719) (lf 1108012517094375590) (lf 131951865233436))) (node (node (node (lf 2751602697) (lf 126456051843126) (lf 2751602697) (lf 2751602697)) (lf 11879686309) (lf 1053962173398220994) (lf 2056439)) (node (node (lf 117110136283283) (lf 16912449643) (lf 117110136283283) (lf 117110136283283)) (lf 12550856883) (lf 8043744303020015894674) (lf 3195139)) (node (lf 105014032031895) (lf 9224227824150620029082) (lf 9298167940976408625308) (lf 3228003)) (node (lf 30239321546759) (lf 141300197728433) (lf 1941739) (lf 131951999451166)))) (node (node (node (node (lf 1204359) (lf 15302156388) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 55531042021381) (lf 8855504637150434525356)) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (lf 4058562945784431820814) (lf 7449731087) (lf 16577650871)) (node (lf 84023517546408279781031942) (lf 9002857884217955877012) (lf 1843415) (lf 3309863)) (node (lf 237585) (lf 139100906021021) (lf 106993846205060452603936802) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 828755251310133384) (lf 15503843527) (lf 1080995317913600174)) (node (node (lf 1543675923) (lf 14227955796) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 16174948559) (lf 68727664771132)) (node (lf 102815008792731) (lf 135801968320663) (lf 53332555767885) (lf 3309887)) (node (lf 1351843) (lf 35738356211743) (lf 9003074083391570215076) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 126455917625396) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 1712265) (lf 1153054011731607728)) (node (node (lf 5704425491) (lf 138553498501216) (lf 5704425491) (lf 5704425491)) (lf 7084346957107568115856) (lf 5839167571) (lf 999486)) (node (lf 103914386137229) (lf 4228358203) (lf 123709890928797) (lf 3342667)) (node (lf 125905424130181) (lf 105015642808479) (lf 6913040425) (lf 92369580261406))) (node (node (node (lf 9731907717) (lf 138550679928886) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 6241755205) (lf 2056419)) (node (lf 117110136283269) (lf 33538661720085) (lf 46734747664404) (lf 3318163)) (node (lf 122606218043535) (lf 33539064504349) (lf 122610245099679) (lf 3342697)) (node (lf 88859811084653856798556166) (lf 1153027620231151800) (lf 1941613) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 1335403) (lf 1597587) (lf 1597587)) (lf 216195324652584968) (lf 15369674949) (lf 7584211047)) (node (node (lf 927837191354310790) (lf 15435874371) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 16040730831) (lf 8389615675)) (node (lf 100615985488007) (lf 34088551858198) (lf 6241869907) (lf 3260715)) (node (lf 6509797393) (lf 106115557073053) (lf 59930162520101) (lf 13087408144))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 15503777927) (lf 62129856946257)) (node (node (lf 3025491222364862709779) (lf 123159664394326) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607919) (lf 132505178595473) (lf 141304224653533)) (node (lf 120409073885339) (lf 9076626847213796245654) (lf 68725987057693) (lf 3195205)) (node (lf 1351717) (lf 4228341815) (lf 7449927719) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 876635) (lf 811091)) (node (node (lf 3556941829) (lf 131956697071716) (lf 3556941829) (lf 3556941829)) (lf 3691421747) (lf 5839151123) (lf 141304224555201)) (node (lf 846763051944411276) (lf 12685107379) (lf 139103053717709) (lf 3293523)) (node (lf 125906229436549) (lf 1581121) (lf 925797) (lf 10603749406))) (node (node (node (lf 95118293082253) (lf 117660629778496) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 15906513101) (lf 1859763)) (node (lf 954862087519248516) (lf 32988905898004) (lf 14832804037) (lf 3293463)) (node (lf 999886538786652302) (lf 68723839311925) (lf 1008928926708908190) (lf 3211631)) (node (lf 127005338443943) (lf 1597507) (lf 68726792429645) (lf 12885426211)))) (node (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 101716705222823) (lf 125907840311429) (lf 7449927727)) (node (node (lf 114908697059465) (lf 16107044931) (lf 114908697059465) (lf 114908697059465)) (lf 12819226767) (lf 13893165199) (lf 16980598971)) (node (lf 963857191810515078) (lf 105015777091751) (lf 14832853147) (lf 3211569)) (node (lf 794689) (lf 139100905971885) (lf 59930162274341) (lf 125353990062096))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 483363) (lf 8486466157489704943750) (lf 132507192107185)) (node (node (lf 10403111059) (lf 15772336214) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 132506252353741) (lf 9445872513900345131196)) (node (lf 981886983952621714) (lf 101717107974313) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 55528894341157) (lf 4228243487) (lf 131407143297191) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 1794253) (lf 2056437)) (node (node (lf 46732801187861) (lf 131956831289446) (lf 46732801187861) (lf 46732801187861)) (lf 92484965266054652776169490) (lf 14295916691) (lf 141304157438144)) (node (lf 990895282651824268) (lf 12819325083) (lf 9298167940976811344076) (lf 3342685)) (node (lf 8412526037914533249156) (lf 106115691389105) (lf 893035) (lf 123155906297886))) (node (node (node (lf 112711552966797) (lf 12885778496) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 14832738445) (lf 16980549845)) (node (lf 3691241495) (lf 134702859493557) (lf 1761367) (lf 3293473)) (node (lf 253981) (lf 68723570810909) (lf 6510321745) (lf 3252619)) (node (lf 100617059360903) (lf 811075) (lf 132507057823949) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21b2476c4250a01 0xce2477c8670ba2 0xc42198c3310cda 0xe74183c3070cca) (w 0xcd20e8c0e903a2 0x72c183433985c2 0x1a4c36748f181d2 0x140a47ac3bd11e7)) (q (w 0x194c27548f7899e 0x194c36748f98d56 0x5f402c84a691f7 0xa4c14b813f0ada) (w 0x197c36148fd849e 0x36c17946c38d8e 0x16c247fc2d70d8f 0x2522d5c5ab0cc2))) (q (q (w 0x19dc2e145b18546 0x185c36649018cda 0x57c1ac813e9207 0x195418b413f82b2) (w 0x241e32c8502920b 0x13b2484c2d7062d 0x1a4c357490b899e 0x4b40718156921b)) (q (w 0x244606982f2921f 0x1c32489c1010a0d 0xf2c12b470d8ef6 0x1e0c3a34915878a) (w 0x245e28888788e8f 0x17248cc4cf0a01 0x17f42d3491b886a 0x1a2c0fd85c6923b)))) (q (q (q (w 0x209c43e88590866 0x10cc2e3491f90ee 0x248e34783349243 0x123c492c6930d95) (w 0x24a632986ca924f 0x1a4c366492b8a02 0x73446a8256925b 0x1b3a497c1af038a)) (q (w 0x24ce34989318762 0xc2a49ac5cd1189 0xaec12b49378cda 0x24ee16b82f49273) (w 0xa1e14582870629 0x1b0a49ec2c907e9 0x1bbc37b493f8bfa 0x199433986be8ddf))) (q (q (w 0x25060f183148def 0x250e340867f108d 0x116438c87610e99 0x7e419b49458486) (w 0x2526172830a928f 0x123c495494b81ce 0xb241f6448d891a 0x253621a8018891f)) (q (w 0xcd24a7c1c5060d 0xe543604951874e 0x1bcc38d49538d02 0x7e4198471b8486) (w 0x1a0436049558792 0x1a7c12b49578742 0x256e133825692b3 0x1b0a4aec6630d81))))) (q (q (q (q (w 0x25862ae895f8c06 0x624b1c12d0031 0x1a342e4496585d2 0xe84185496783f6) (w 0x25ae0f9833092d3 0x25b615d81c50465 0x105c187867909f9 0x25324b7c687039a)) (q (w 0x6c4117494d8806 0x133c2774971835e 0xb2436a83f492e7 0x25de34c86ce92eb) (w 0x14924bcc6550d9d 0x17f4324497b8d3a 0x25fe32c84ee92fb 0x8c238cc7190485))) (q (q (w 0x15544ab498183fa 0x261624e86309307 0xcda4c3c6d90c9d 0x7ec346843712ca) (w 0x262633286bc92cb 0x4d627281350a49 0x19424c5c6150da1 0x140a4c6c605057e)) (q (w 0x1f6400c498f91f6 0x1a3c19b47d98f9a 0x6c40d987f51323 0xb8434089689327) (w 0x2656164823092d3 0x1ab24cbc5370d5d 0xec418a49998d26 0x267620b85ac9337)))) (q (q (q (w 0xbca4cfc6a10cf5 0x1d1c3bb49a18cb2 0x1ba23a3c62308b2 0x1438a89a38efe) (w 0x16b41398610934b 0x9cc11949a78b4e 0x95a4d4c61104da 0xc2c4d5c38d073e)) (q (w 0x144d18748935b 0xb5c17849a388b2 0x26c63bf8748935f 0x26ce098854b0a49) (w 0x16a24dac6090b4d 0x1a7c33d49b78c12 0xb5c18a49b985d6 0xe3c1d182569377))) (q (q (w 0x26f601c8482871f 0x5f40bb835f07a1 0x1bc637986f0937f 0x95a379c2e50191) (w 0xc3418583cd04de 0x19ea4e0c2e10672 0x10242d349c385ce 0x25224e3c4eb138b)) (q (w 0x1a44367494981c6 0xb9c12b49c9874e 0x273607489689397 0x1aaa058c0b10251) (w 0xec44dd41298d26 0x274634e867a939f 0x274e29980df09d9 0xfc24eac3c307dd)))))) (q (q (q (q (q (w 0x87c10349d786d2 0xe5c48a49d98522 0x21524edc3f507e6 0x3543d849dd8c92) (w 0x27862f786aa93bf 0x194c27649e38b52 0x1bac374800493cb 0xa6414883ec8dd3)) (q (w 0x279e32c84ec8dd7 0xa441f849e985ea 0x16ac46b49eb8532 0x193c23b861293db) (w 0x4bc0bc49ef8c92 0x27ce270899e93e3 0x1df24fac3770d5d 0x11c435549f78e36))) (q (q (w 0x8044e5833493f3 0x32c27849cb8362 0x27f6170830893f7 0xb9c4ffc3610cf5) (w 0x8040d882571396 0x280e0fb82569403 0x572502c3a70d99 0x36c49d4a07825e)) (q (w 0x26964d282429413 0xbca505c1d313f9 0xddc06d8a0d8caa 0x1c5412149f593ea) (w 0x13b432986aa8e2b 0x1d263a48458941f 0x95a508c38504ad 0x1ed4509c39d0716)))) (q (q (q (w 0x19cc1874a159102 0x28660988524942f 0xbd24dcc4e31371 0x3543e34a1b92fe) (w 0x287e137830a943b 0x277a510c0db05e9 0x182c2d449df81b6 0x28960c987b49447)) (q (w 0x1b8c0024a27833e 0xf241f546e38dca 0x28a60cf88848dcb 0x1b3a515c4230a01) (w 0x28be19a8a2d874e 0x2882518c0f90a0d 0x1ef2519c1a70356 0x6743cd4a358326))) (q (q (w 0x28e620484ea946f 0x276251dc2e706cd 0x4043e949d98362 0x188c1d589f6947b) (w 0x27de36586cf051a 0x21d251fc2d70631 0xb844d64a41833e 0xc624d6c1b1040e)) (q (w 0x16b2521c5050cb2 0x64c3dd4a458842 0x2926096815a948f 0x1be2525c077014d) (w 0x1d44b146f98f02 0x13ec27b815f02b6 0x137c174867a89ef 0x39409680c889f7))))) (q (q (q (q (w 0x293626f82e912c7 0x293e42c81fb104d 0x56a358c6930d61 0x2ec0bb4a518262) (w 0xd941b1867a94a7 0x17d41be86ac86c7 0x25614d809494ab 0x16a2508c3911421)) (q (w 0x1aba52bc5ad08f6 0x192252cc37f0a76 0x25a23bc64f08ee 0x4408f4a5b8536) (w 0xad4508411f802a 0x1eca52ec3f307de 0x14ec4854a5f81aa 0x3c2531c0d514c3))) (q (q (w 0x99c1844a658172 0x299e13686bf0ce6 0x1b2a534c08b0151 0x14ec2764a6b8c2e) (w 0x91412483d294db 0x29c62c885c694df 0x95a539c1010fb5 0x16ba53ac387072e)) (q (w 0x1e0c39b4a778812 0xb8c0ee83088e6f 0x16c19b4a798492 0x12743174a7b80b2) (w 0x187430f894494fb 0x2a062c885c294ff 0xfcc1fa83c714e9 0x95c53a89d49507)))) (q (q (q (w 0x275654182c3056e 0xfbc1fa82c31229 0x2a1e2f886ac950b 0x1854544c4230b95) (w 0x245414883f29517 0x2452546c3911422 0x2a3e1f783f50582 0xad4548c08b0549)) (q (w 0xe445088a8d122a 0x19cc1854a8d951e 0x13bc29380cb0d82 0xb0c12b4a9389d6) (w 0xfbc1fa83c3078e 0x2a5e21185c6952b 0x3c254cc2010665 0x1b5c360854d0aaa))) (q (q (w 0x95a54dc007001e 0x4bc1b34a9d8786 0xac0168306953f 0x2a8e30a85c09543) (w 0x1afa552c12f02b5 0xa4c4ad4aa78bfa 0x2aa602885c692b7 0xc2c18882e312b5)) (q (w 0xbc2d6431187ea 0x198433b8308805f 0xc32556c5a91557 0x193a557c6610cee) (w 0x1bc40024ab1898a 0x2ace34585c68de3 0xadc5084ab58b22 0x176c2ec88d6956f))))))) (q (q (q (q (q (q (w 0x2aee02783369573 0x284255ec205066d 0x2afe1fa83f3078e 0x2a2560c08b02f9) (w 0xd541e94ac3810e 0x1a140eb830c87a7 0xce414c8336958b 0x1a3454c4ac785c2)) (q (w 0x2b2e34683389593 0xf4e19c8ac707a5 0xcc250fca1f0619 0x132c0554acd8522) (w 0x2b46019815e959f 0xc2c56389c107a5 0x23425343d385c2 0x13c02a80a29383))) (q (q (w 0x2b5648a83f295a7 0x2b5e2ff84130b4d 0x2b661cc838904ad 0x29b2551c4231545) (w 0x16442e04adb81be 0xf1c56683f295bb 0x11644d88738959b 0x2adc54a47398822)) (q (w 0xb0c1fa49b1957e 0x19bc2d74ab78722 0x179c35f4abf8d7a 0xfbc18583110ce6) (w 0x29b44754311872a 0x9c40ee4a6d8f8e 0x12942d84adf8066 0x296e02a8a5a8b63)))) (q (q (q (w 0x2b7a04ac0550129 0x17b43514adf835e 0x18c62f486308d47 0x10fa316c5e90c59) (w 0x101c2c9443f8806 0x139e20284e68b27 0x82a103c1b1040d 0x6c4104420b8362)) (q (w 0x18be2f4862e8413 0x1842307c5e70c1d 0x179c30946118bce 0x7760d781dc8c27) (w 0x77a0ecc1af03b1 0x6bc0f041df835e 0x76e0d781da83c3 0x256a4c2c5e91309))) (q (q (w 0x17a453e495b835e 0x17ee2ef85fa94fb 0x7ba0f8c1a903e1 0x6ac16f41ef8352) (w 0x13661fe84d885bf 0x10aa208c3f90821 0x1784311442b87f6 0x163e2f1858e8c47)) (q (w 0x25520e1c1a70385 0x1b44c04955822e 0x25b61a1896c9303 0x28524dbc67d136d) (w 0x1a0c4ce4a158ff2 0x288e33e8a22933b 0x2afa522c6831489 0xe7c5334abf8cfa))))) (q (q (q (q (w 0x272e34689ca94cf 0x29e24d4c5e71351 0x100c4b24a7984a6 0x26b634089ac92cb) (w 0x23f253fc5e114fd 0x1a3450048fd852a 0x13de20084f69403 0x12549c6811525)) (q (w 0x1b9c00246ed8dda 0x1b9e3888242800b 0x90a388c7130485 0x1c8416f42438e2e) (w 0x1c4e3a2845885bf 0x116238bc74b08b1 0x1d3c22c47218e9a 0x1d163ab84d888b3))) (q (q (w 0x13623a5c75509b1 0x1d9c2c744d98ea6 0x1d3e3b4858e8e9b 0x163a3a9c7650b1d) (w 0x1e04394458f8ec6 0x1c1e3c087068e53 0x1c4a373c7810dcd 0x1e0426c47138f02)) (q (w 0x163e3c0858e89b3 0x123aac7830ee5 0x1e0c38840058f06 0x1d4e3c187528e23) (w 0x1c2a381c77f0e05 0x1dfc39f470b8efe 0x1d5e3bf876c8e7f 0x1d323a5c77f0e95)))) (q (q (q (w 0x1dec121474d8efe 0x1c5e3bd87168487 0x1bea37ac7610de9 0x1d8437f46fb8ec2) (w 0x1cee3b0873a8dff 0x1d723a0c7610e81 0x1d84376475d8ec2 0x1c863b087208ddb)) (q (w 0x1cc23a2c7610e89 0x118400c47318e66 0x1016202801888c3 0x62200c4010031) (w 0x227400c47338ff6 0xfde1fb80188ec3 0x62201c4030031 0x117400c4407880e))) (q (q (w 0x1196232801888bb 0x623b1c82b0031 0x222400c4765912a 0x1da643980188ecf) (w 0x623b6c8a50031 0x223400c47739142 0x1dfe42e80188ef7 0x623c0c8990031)) (q (w 0x211400c47839122 0x1e5e3cb80188ff7 0x119a00cc7b90031 0x1ffc2334017802e) (w 0x3600684668f73 0x1ee2009c01308cd 0x6d42c944679032 0x1cce0d287328b27)))))) (q (q (q (q (q (w 0xfda3b0c8170ec1 0x6d420343f78ffa 0x1ee61a08954880f 0x163a3a7c1ad0e9d) (w 0x6b43a9458f835a 0x1d360d6874c8ea7 0x1d923b1c7ed0ec5 0x200c3b34765901e)) (q (w 0x1da63fc87688ecf 0x1dca3b6c8210ed9 0x201c3bd4773903a 0x1dfe3fa877e8ef7) (w 0x1e0a3c0c8130f01 0x1fc43fd47839016 0x1e2e3c587968ff7 0x299a00cc7ad0031))) (q (q (w 0x272c19847978d02 0x206600788fc8fff 0x20ae1ba83770f91 0x211616d82d91349) (w 0x217617b82f30376 0xc3450f802d03b9 0xebc085831690e7 0x222634685c6875f)) (q (w 0x12fc323488d83f6 0x9dc36048918bfe 0x99c0f048958c1e 0x22660fe8981045e) (w 0x22760e682e50619 0xb84450c1cb0619 0x175c42648a58d02 0x175c43648fd90aa)))) (q (q (q (w 0x175c475495590ca 0x175c45949a591b2 0x175c46f49cb9156 0x225435e4a678b9a) (w 0x2b860fd85c2912b 0xfbc15a82c11539 0xf1c1f94a9d87ea 0x2a7456c82b515c7)) (q (w 0x172c30a86cc95cb 0xc22573c66f0d22 0x29e41718ae9806e 0x1e5c149825714f3) (w 0xc4618883f507de 0x268a575cadf02bd 0xbca4d1c4d309a2 0x9b44ac4aed92fe))) (q (q (w 0x1aba4acc6c30d82 0x1a041884aef941a 0x29e41854311872a 0xad412b4a7985c6) (w 0x3ec3744af18582 0x2bd61d383ea95e7 0x1d9a57bc55d02b9 0x13844d94af981c6)) (q (w 0x3224d9c69d0ade 0xb9457dc4e30226 0x2b4a57ec0e3025a 0x21c3bf4aff8292) (w 0x2c0e23884f09603 0xcd216ec2dd062d 0xb8419e811b0792 0x32c2774b058d1e))))) (q (q (q (q (w 0x2c2629484ea960f 0x183a585c33d13f9 0x2c3e35f8b0d88fa 0x1b02588c659062d) (w 0xef43684b138d3e 0x39c07783f6962b 0x4c00b8768962f 0x195418a4b19801a)) (q (w 0x2c760b580a69637 0x2c7e03a806f0155 0xfaa561c06b1585 0x12c40554b21867a) (w 0x2c8e03a806f001a 0x2c9604380770145 0x2c82593c33d0669 0xee43674b218792))) (q (q (w 0x2bce0818af29653 0x239a595c0ff062d 0x2cb62ef85e50d5a 0x22ac597c693150d) (w 0x1c8c1c04b31916a 0x2cce09084ec8703 0x1aba59ac5e50d55 0x17c40944b378d2e)) (q (w 0xa0414186cc9673 0xff41fc84ea8507 0xc3c17083489677 0x2c6c1414b3d860e) (w 0xc2a13fc28104fe 0x2a42140c2e1067a 0xa744d54a91879e 0x1db258dc1b10bd2)))) (q (q (q (w 0x2cd259fc11d022a 0x102c4d14b358bbe 0x268e59d84ed09e2 0x2d061ca83930f91) (w 0xa0634083950501 0x27f2559c4331565 0x2d0e19e8681072a 0x12ae22a84530955)) (q (w 0x21bc42c86d510d9 0x2d1e3028914968b 0xc3c5a4c6730d81 0x17942f086ca9697) (w 0x2d3e34d86ce969b 0x22d25a5c6811695 0x10cc2e04b518d0e 0x2d56264845096a7))) (q (q (w 0x165e35385970cb5 0x1002353c2e1164d 0x4c3b24b278076 0x2d425abc00d002e) (w 0x3bc3b64b518d02 0x136c07684fc96b3 0x2d6e065815a89b7 0xcea593c1af164d)) (q (w 0x220458c4b5d8236 0x2d7e34d86cc9633 0x2d863ed855b0f51 0x129a502c6151409) (w 0x23425b86250872 0x156c3d34b638ae2 0x5c2014b658f0a 0x11ac23688f896cf)))))))) (q (q (q (q (q (q (q (w 0x1c843ba85fa96d3 0x2db63be862296d7 0x132458f8ac30ec9 0xfc45a3865096df) (w 0x2bf41668b6e968f 0x1f0443d87e10f3e 0x64c0cf8189033a 0x170a5b7cab90bb2)) (q (w 0x1dea5b8c6270402 0x22fc00b800d0026 0x2dd62ec88b896e7 0x13442754b6f96de) (w 0x2de634f86c496ef 0x2d1a5bdc2cd07e1 0x2d1e36a82cd0992 0x95a5bec6150d95))) (q (q (w 0x1a7c2e385c1053a 0x1b0c36086050cde 0x2e0631f86be96ff 0x2925c1c35b14f1) (w 0x1afa5c2c08d096e 0x189c2e44b878d3e 0x2e2e0098b269713 0x2e36312842f0b91)) (q (w 0x2d2a584c4d11611 0x15c458c4b8f8742 0xa845084b918ade 0x29765478a8d14ba) (w 0x2a3616182b704ad 0x2e4e0d981af0611 0x171a5caca8d07d9 0x625cbc5090cea)))) (q (q (q (w 0x1e625ccc0ed01de 0x200c45887db14ba 0x1eb41c98b929737 0x239452e87a4973b) (w 0x10b421a8b6694bb 0xc3c56f815696cf 0x2e8615c80a6973f 0x239400b80130ee5)) (q (w 0x2e9607384029747 0x81a5ccc0e71731 0x2e9e2e385c1053a 0xc2a2c9c5eb0b25) (w 0x22c0534ae995d2 0xf3c54c4ba98572 0x3b4509830a9533 0x2e5653c8b949757))) (q (q (w 0x21925d6c4970c5d 0x221a5d7c833067e 0x1cec3ba4bb19676 0x945d9c5fb0822) (w 0x23e25dac4ed04ca 0xc622fbc5f70816 0x1c543768af303da 0x1d43b441ed8e32)) (q (w 0x2ede05480ab010e 0x2ee60548029014d 0x8ca5ddc1f30665 0x15f436f4bbd8396) (w 0x103c06c84f0977f 0x2f0e1bb86ac9783 0x158e2b3845f0ac5 0x20a2b3c7710bf5))))) (q (q (q (q (w 0xa605380a90052 0xc423f81510105 0xc605280a904d6 0x1af25e2c6d30d79) (w 0x2a345714bc78bfa 0x2a5654a838915b2 0x16aa55ec68d1579 0x13c5544bc98bde)) (q (w 0x2f2e2ff86509553 0x2f3641985d71075 0x8225e7c1ff0661 0x16fe02d829d0b7e) (w 0x16b254ac6d51529 0x1cd42084bd1955e 0xe6c3d74bd38dc6 0x2f5e30586c497ab))) (q (q (w 0x16a25ecc4dd09f9 0xc1a5edc60103a6 0x16442d44bdd83ba 0x44408b876297bf) (w 0x2f8e02b820897c3 0x2f961c38af113b5 0xccc05c80570ec5 0x18643654be7866a)) (q (w 0x1236246849097d3 0xfaa248cbe5151d 0xf0c4ad4be595e2 0x2fb6148820897d7) (w 0x1b0a5f5cbeb13f9 0x13143284bef8a9a 0x282e1ce8a0a97e3 0xc525f9c0e91589)))) (q (q (q (w 0x14125fac1a90356 0xff41fd8bf7820e 0x223c36c89b097f3 0xcf444d87fd0a62) (w 0x228c1fc83fd09d6 0xff406d84ee97f7 0x2fec4214bfd87f2 0xe545494bfb97fa)) (q (w 0xff419e8bfb0daa 0x2fee5fe884307f2 0x17bc2fe85a11125 0x1b545a586c3036e) (w 0x24f22d0c3ff07f2 0x143c447493d8686 0xe4c2d088a30a62 0x149c06580d50f6e))) (q (q (w 0x2fe44458bb109de 0x13a444f8bfb10b6 0x2ff442183f907fa 0x2fee2c8867a8b43) (w 0xc5a5ffc2d705e5 0x1a4c32d4c018762 0x2cee2988b3a9807 0xc1c18582e5164d)) (q (w 0x2cec4434c0589fa 0x30265fc888a980f 0x222a605c50f1115 0x2ff45fc88870a1a) (w 0x176c4144c0d90b6 0x2fdc4454c0f8686 0x30461fe83fb0a1a 0x162a609cbf91815)))))) (q (q (q (q (q (w 0x216a60ac6d30996 0x10bc2e04c139826 0x3066049817c982f 0x306e1fe83fb0a01) (w 0x16445a9c68b16a5 0x307e06f82f2983b 0x20a2610c6851139 0x16445d34c238bb2)) (q (w 0x225c449868b0866 0x309641485d50bb2 0x1b0a613c27303b1 0xe6c3604c298736) (w 0x3096612888a9857 0x30b60e68343060d 0x3092617c5a509f9 0xd0c42d8c2597f2))) (q (q (w 0x308a618c395060e 0x308a619c3f70396 0x30cc062830b0686 0x3161ca86811126) (w 0x309260cc56d1831 0xe5461880c5185a 0x173444940c590b6 0x1434603888e9847)) (q (w 0x31460488a30a1e 0x13bc44340c590b6 0xff406280cb162e 0x156c36240c587f2) (w 0x14344434b178cfe 0x3146068842980f 0x302638181c2818b 0x13ba606cb3b180d)))) (q (q (q (w 0x16444ce4c2581aa 0x30c620b85aa985b 0x223c619c19f10e1 0x2caa062c0c51826) (w 0xb5c32d4b2b85ae 0x2cae1de8b2a986b 0x80c61bc4a10c5d 0x142261cc5c70b82)) (q (w 0x17f42d44c3b8232 0x30fe20b85a6987b 0x1e52620c2cb0c9d 0xe6c0af8079033a) (w 0x64c29380cb0f6e 0x14344438bb109de 0x226c29085710026 0x4a3cac3f907fa))) (q (q (w 0x23c048825700fe 0x4bc098815f02fa 0x149c06587b70736 0x221c5d884ef0326) (w 0x1f5c08c87951822 0xff444d87fd077a 0x18cc36d83a707f2 0x168460340918afa)) (q (w 0x1b3a048c8710122 0x67c0488795920a 0x216c60d888b018a 0x221c09084ee8123) (w 0x2441fc83fd0a1a 0x30d2048cc1b1116 0x225a062c3ff07fa 0x19c44ae47d79846))))) (q (q (q (q (w 0x301e59d88a292bb 0x2a4a621cc1b1115 0x16845fe8843181e 0x228c1fc83fd0736) (w 0x64c3db4a939676 0x210a549c8871526 0x30445494c0f97fa 0x1a0460788869527)) (q (w 0x30344454c0f8cfe 0x2a4c6194c0d97f2 0x2f1a048c85b0122 0x306c6054a938cfa) (w 0x1942048c091111e 0xa5c3234bc78592 0x30ce34f8a8c9817 0x18425c3c5fd170d))) (q (q (w 0x16442d64c4584f2 0x2a9e33e8aa6988f 0x1722624c3b107b5 0x3002625c68b0866) (w 0x31360838c0185ae 0xbc252cc69314b1 0x1e40554c4f86ee 0x12bc3274c518986)) (q (w 0x125c3244c538c52 0x169a62bc65118ab 0x316e20b8c598b22 0x304c4478c0d10b5) (w 0x216e608885a981b 0x2ec4277852716b5 0x1edc1cd885b110e 0xff40cf819310e2)))) (q (q (q (w 0x3034451809107f2 0x16aa048cc13111e 0x18a4324485b836e 0x2ec62ea882896b7) (w 0x19d42d68c270b4d 0x7ec1174c0d8cc6 0x16440e785ac9823 0x309e33e891c9827)) (q (w 0xcea62ec6d3127d 0x7ec19b4c5f8d1e 0x318e29386c498c3 0x319617086850619) (w 0xd9a633c27103b1 0xcfc1854c698272 0x31b62868c4298d7 0x31be19f81cd18c9))) (q (q (w 0x2445fe88431762 0x221c1fc84ef0196 0xc3a5d8c3fd18da 0x2441708c0f0742) (w 0x2ec65d88c22981f 0xcfc4478969180d 0x2442ec88290a1e 0x32c5fe88431886)) (q (w 0xfe427780d50f6e 0x301e636888707fa 0xfdc34f813306cd 0xc7c0e981d704ae) (w 0x228c50989ad181e 0x171c59d8201040a 0x31bc2878433111e 0x225c60388930b22))))))) (q (q (q (q (q (q (w 0x32c06a87b71762 0x2ff442182e109de 0x310c3478c6d110e 0xfe41fe889b0ffa) (w 0x241c18c41338122 0x3400b87668ffb 0xcca44bc8b10026 0x28441d2865d06aa)) (q (w 0xc1c18682691426 0xa5c317489b85c2 0x7341718308935b 0x24e615789389677) (w 0x2ec60fb82b30461 0x1412603c68d0665 0x1a344e14c0f899e 0xedc1dd89449387))) (q (q (w 0x310e01d81d89847 0x2232636c3a10f69 0x12c44e04c718b22 0xe6c36a86c29383) (w 0x95c1c78b7898e7 0x34407086f096f3 0x294e05c8a5298eb 0xc5a09ec35f0279)) (q (w 0x95a1afc107120e 0x1b0435e827706aa 0x23940068ba298ef 0x31e62ac85491747) (w 0x265a422c84505e5 0x29c24cbc69306fe 0x2ae42ea88df0866 0xfc454f893894e3)))) (q (q (q (w 0x1aca63dc6770cde 0x1ace1be82f104c6 0x43418c80490a09 0x121e243842a98fb) (w 0x263a63fc2e50e65 0x6ac6274c818762 0xed44c74c4f834e 0x1fac637880c9907)) (q (w 0x2eea642c5d50b9a 0x3bc4504c87878e 0x4744a34c898d0e 0x322e0fc8732928f) (w 0x734646c5cd1019 0x322648c22f191f 0x164c4ff4c938cc6 0xc140e281cd04ae))) (q (q (w 0x1fda2c9c815034a 0xf341e187cb030e 0x32563428c8c93ff 0xc2450881910fed) (w 0x38c3d58593192a 0x2b1c40a81a5017a 0xcdc0fd88110672 0x2ba22c9c33f05c2)) (q (w 0x27fc12b8269192a 0x1ccc0e5802b0466 0x7e40fd88110b26 0x69419b8ac70672) (w 0x164e19f82e1102a 0x27fe0e5802b045d 0xc0c5f58c830fed 0x8bc11887cb060a))))) (q (q (q (q (w 0x4740268117100a 0x205419589ff0e66 0xc1605c80f9067e 0x1fdc16485d11035) (w 0xac3d582330322 0x1ccc40881cb01d2 0xc14199805703f6 0xcfc17085930172)) (q (w 0x1ccc0268c90860b 0xcfc05c832f13fe 0xcae182868d1022 0xc143468c8f1021) (w 0x28441e3896a865f 0x20540d2832f0612 0xc1432e833f05c2 0x6443d5432f8656))) (q (q (w 0x1fdc40a81a51426 0xc1432e8309065e 0x8aa197c33f05c2 0x7cc19885938526) (w 0xcae195833f065e 0xcaa197c1011905 0xc143468811191e 0x207c2678c02860b)) (q (w 0x6ac34386811002 0x1444400432b835a 0x14dc29d880913ff 0x284c40f87ab121a) (w 0xda440a81a51356 0x44408b873297d7 0x2fac0f983cf0662 0xcac185830d0396)))) (q (q (q (w 0xcae182833f05c2 0xcae195832f0f95 0xa4c39981cb0455 0x7cc5638333022a) (w 0xb84347833f128e 0x229444d822a8f97 0xcdc08a87330396 0x251c1828815034a)) (q (w 0x1f2c170868f067e 0x7ec64288108f97 0xc1419588050f96 0xccc05f8c8a8657) (w 0x95c1e183670672 0x197432f81cb038a 0x694508830b060e 0xc1419f82e1102a))) (q (q (w 0x20423e5c32b0fee 0xf1c0f98c07191a 0x31bc19587f70f96 0xc16170833f060a) (w 0x2a02195c4c50c95 0x176440647cb8402 0x2a062ea87ea9137 0x189c3e54beb860a)) (q (w 0x176c2ec881b101a 0x1fac5f588110d1a 0x10cc55a4beb860a 0x320e2ec880d156b) (w 0x104c27189d1002d 0x17f42d485a7164e 0x2744492881e93a3 0x8142e086150c4a)))))) (q (q (q (q (q (w 0x1a3440a8c830866 0x20442ec880d0b22 0x27462ed881b0baa 0x320e2d3852713c1) (w 0x5a642c6151249 0x17fc39982570d42 0x26742d381d703a6 0x196c2678801082e)) (q (w 0x20540d281ab0d22 0x206c3428beb035a 0x10bc2e182050bb6 0x176440685910b82) (w 0x1fac2ea88110d1a 0x13346014c8b860a 0x6ac6428c8b0cf6 0x20442c8868d035a))) (q (q (w 0x1a144e888050baa 0xc143f585d9101a 0x318c2754c8b85c2 0x200434f84cf191f) (w 0x74c204841704ae 0x26ac2fe85a90b4e 0x27444028c8b103e 0x2fac1708815034a)) (q (w 0x176440685910d0a 0x176c40d85d51022 0x140a182c3050fd6 0x6a44cd49d19252) (w 0xc143f98beb8356 0x154430786be9917 0x4c00b87329923 0x266c3fb4c95801a)))) (q (q (q (w 0x1fcc0d581a90dae 0x7dc1154c97860a 0x73459d82571272 0x17443f588110686) (w 0x17f4305881b0bb6 0xe543408815034a 0x206c15b8bf09933 0x73412b87eb0bb6)) (q (w 0x19bc34f85a903a6 0x20540d28c990d7e 0x1fdc1ca8c970d02 0x24f440d4c9b9916) (w 0x20342ec85d70fd6 0x322c3fb83951936 0x41c18c4c97992e 0x327608388f69937))) (q (q (w 0x169a64fc1d31445 0x164454686510892 0x326440d8811170e 0x1fac5b785db0baa) (w 0xec43fb83950686 0xc143f98815034a 0x2fd464b88090d02 0x6a464d83050fe6)) (q (w 0x325e18287f30356 0xfb455382c91729 0x1a0440a81a5072a 0x30cc1f64b95992e) (w 0x325c40a81a5172a 0xe9c5fa4b95872a 0x1fcc5f587f7172a 0x2fac3fb4b95860a))))) (q (q (q (q (w 0x19cc64c86be97d7 0x325c34081cd0612 0x175c4064c33872a 0x2e5440d8c33192f) (w 0x30cc2ed87ea9867 0x1fcc5f58b951036 0x7345564b95860a 0x2fae0e2822a955b)) (q (w 0x3202619c2971201 0x32645564c81820e 0x175c3f5880d0686 0xe5436a881b0bb6) (w 0x1fda556cb950d02 0x29aa556caad1916 0x6a464d4a6b8d26 0x14c44854b958356))) (q (q (w 0xc245508c7e9217 0x8cc0fe81f71422 0xd0c40a81a50456 0x2e2263fcc8b0fee) (w 0x2fd43f94b8983ee 0x322c3fb8af5060a 0x6941648b891422 0xd0c219868b102a)) (q (w 0x18425facc8b0fee 0x16b463f84130576 0x1a142c881cd0b52 0x2ab45fa881b192e) (w 0x17025facc8b0fee 0x2ab440f8c7f990a 0x226a40fc4330d16 0x2fd43f5881f0b22)))) (q (q (q (w 0xc145ca87f2903f 0x2cea182c81f100a 0x207e1a18685070a 0x2274557802f0e65) (w 0x8ac119804f0d0a 0x20540d2881f1272 0x73464587f70686 0x1cc0c78788805f)) (q (w 0xac39980e30f56 0x8cc115804f005e 0xd0c0e6881f1272 0x322c3fb8815034a) (w 0x323418288111502 0x1fba017c3051022 0x32520d2c02f189e 0xc1640a85590a92))) (q (q (w 0x2652399c1210a0d 0x1fac0fd888d088e 0x20342e685d91022 0x1e2627e86610d06) (w 0x1fac0fd844d1329 0x20342e685d91022 0x2e323c4c789082e 0x176440887eb03f6)) (q (w 0x321432548158b9a 0x17543f582c91137 0x105c2d385911022 0x17bc40a880d0d06) (w 0x149c18284af0d56 0x6b432d84cd0f12 0x1eac06581a50fee 0x69c0d582f501a6))))))))) (q (q (q (q (q (q (q (q (w 0xc16400802f0fde 0x169c2c885d11021 0x17c44068683082e 0x17c629386ab0bde) (w 0x1eae341841709f9 0xc1440d85f1192e 0x32c0d6865b099a 0x69c0d5880105ea)) (q (w 0x320a182c02f0fde 0x206c4068789082e 0x1a3440885d10b9a 0x32c182865d0cd2) (w 0x133440081a705ea 0x6b401787ef0cb6 0xc160d287f70356 0x105c3d585911905))) (q (q (w 0x1764408880d0d06 0xbd43f580cb0baa 0x20040d383050682 0xbc3f7865b099a) (w 0x6943fb81ab035a 0x69464d87f2834b 0x171a0d2c1ab0352 0xc160fe81a9886e)) (q (w 0x6922f8c1c70465 0xb9c19941a58d26 0x6b40d58c028f13 0x1fba0d2c1a5099e) (w 0x28e20d6c02f1466 0x9e430747eb8a4e 0x3e447b47f38902 0x69c0d582f48fef)))) (q (q (q (w 0x1b02406c02f0fde 0x19c427e48118aaa 0x206e09c80c8902b 0x27fa44ec2b114d1) (w 0x67c40481ad835a 0x1ca41e088fa93ff 0x62409087230a06 0x34c5ca82f10706)) (q (w 0x27fc0d68809101a 0x8ec11a81a70356 0xbc3f781a5047e 0x69e34687ca834b) (w 0x27420d5c2e7153d 0x3e433b85071516 0x6b634683310666 0x192432884970c61))) (q (q (w 0x180c25f8650846b 0x8fe1cd89608477 0x20142868a331001 0xbe01787ef034a) (w 0x1d3a0d2c3ff0e99 0xffc2c7474d87fe 0xffe1ff87528b1f 0x8fa3a7c4811889)) (q (w 0xcfc452423f8daa 0x136e34384da8ea7 0x282a3e5c68d1531 0x19f45c347ef8d0a) (w 0x201634789469003 0x29c22fbc5390bed 0x118c40c48098bb6 0x206619e89b0901b))))) (q (q (q (q (w 0x2eaa44cc0071131 0x207452e48a58d0e 0x26c63438c04928f 0x2b9a4ffc6d715c9) (w 0x6d463d4a0b8cce 0x3cc00480f69467 0x15d4231857881e7 0x171433485c881ef)) (q (w 0x15e603688988aeb 0x28ca2e2c53916d1 0x176446845c98bd6 0x17343d048998baa) (w 0x6f449d4a338f3e 0x29760e28b429473 0x29c6294852f08b1 0x1b0c5a58671185d))) (q (q (w 0x3b41d0855b0d82 0x2a2e00b8b8a9503 0x88c224864f0c52 0xec23d81dd0c1e) (w 0x9cc27e830b04ae 0x19cc34f869d035e 0x2d2c36185ed0ce2 0x156c07683a112ae)) (q (w 0x1fcc0af403b8cfe 0xbd23f9c6c30bdb 0xbc5e94a998382 0x18141628650955b) (w 0x1a742a5895695cb 0x2cee23d86c295cf 0xc525b4c4c50b15 0x4925c3c34f06a2)))) (q (q (q (w 0x23545ab4b8b820e 0x18141cf86c296af 0x2eae07e8502972b 0x13aa5d2c0ef1749) (w 0x263a5e9c53913f2 0x1ea2085c10b077a 0x1e124c7c787032e 0x62e4c781830316)) (q (w 0x4c00680170f15 0x1554362498f8f46 0x12fc2a9858a97eb 0xf241a083309807) (w 0x30be28b8580980b 0x31aa622c65317d1 0x1a643654c4f85c2 0x31ee08089d098d7))) (q (q (w 0x1b32641c1010a05 0x1d0c2154c8b920a 0x325616c86c6991b 0x325e26084b50019) (w 0x3266330867509f9 0x29fa4fbc02f13ed 0xbc42e4a7f805e 0x1b8e01786e290bb)) (q (w 0x1bc2002c02f0009 0xbc37446f1805e 0x1bb601786ec8dd3 0x1c6a38cc02f0e31) (w 0xbc38a471b805e 0x1b9e01786e68e2b 0x90a388c02f0e21 0xbc4d14243805e)))))) (q (q (q (q (q (w 0x251601789449347 0x7b2579c02f15e5 0xbc61141ed805e 0x211601788449847) (w 0x7ba017c02f18e9 0x219a63ac6ed0e1e 0x22ea650c8650b9a 0x2b82651c8b9185a)) (q (w 0x6f44174ca58b22 0x18c43254ca79172 0xcdc0f982569953 0x32ae33386730d3e) (w 0x32b613982670c95 0x1c160e186ed0e09 0x5c00680130f05 0x12ec3234caf9196))) (q (q (w 0x1bc422c4cb18c06 0x32d653a83f49967 0x32de0f583bb1375 0x32e626285fd0ca1) (w 0x158259dc4791675 0x32ee35f86c30d3a 0x8aa65ec1bd05e9 0x262265fc231005a)) (q (w 0x34c3dd49898ce6 0x57a661c0db1983 0x280a662c27904ee 0x331e2ba8a038362) (w 0x1d6638987590a79 0xbc417980230e09 0x9dc13683f09993 0x33360ea85aa9997)))) (q (q (q (w 0x251449682891375 0xdc429c852d1846 0xcfc4fe4ccf86fa 0x7f421e85c699a3) (w 0x1a346304cd38d16 0x335619f8c8898c3 0x335e34380ef09f9 0x3366337867706cd)) (q (w 0x336e16b8107062d 0x176447282c91071 0x1a346524cdd8bae 0x179c3418c3e99bf) (w 0xe9c4794c3f8bd6 0x337461f88d499c3 0x1a345704cdd9162 0x338e211857495c3))) (q (q (w 0x33963a4873f0855 0x20e416485d111c9 0x174446e4ce78baa 0x33ae349890299d3) (w 0xcd2676c0db0249 0xcca677c33317c6 0x2f8e17086a717c6 0x1704211891919b9)) (q (w 0x17ac5a988bf0d1a 0x337667388dd0bd2 0x1ff428381e319c5 0x22fc66e886b020e) (w 0x339c46e85eb16a6 0x41c3fe4cdd8bd2 0x33c6083850699cf 0x28c2646c6f11919))))) (q (q (q (q (w 0x172c518c33b0846 0x41c5214cf38d1a 0x78c0fd842310d6 0x2d4c45f85c30b82) (w 0x1ff267ac5e90bd6 0x169a67bc10703c6 0x196a621c5a91886 0x4242814cf989ae)) (q (w 0x33f648c88b099f7 0x21aa67fc433117d 0x17ac2e0868d1266 0x191c44086d311d2) (w 0xb442f485e70996 0x9441258cdd059e 0x108c2888cfc8497 0x232a125c24b19fe))) (q (q (w 0x3374440824b033e 0xb3e1538c488497 0x94446a892f0b51 0x9462f585e704aa) (w 0x9562f585e915c1 0xec418ac9790629 0x24be66e888103c6 0x2b860838b1117ed)) (q (w 0x1a2c21188bf0762 0x17a449785c30aea 0x24be66e88810bd6 0x92c497825510d5) (w 0x1e8a12acce90497 0x95447282cb0336 0xcca12accdd1102 0x1a14128486b85c2)))) (q (q (q (w 0x14c44fa425191aa 0x27d62648646925f 0x2372588c6f10e85 0x95441c824b0baa) (w 0x95607c833a8497 0x1c0c38a4cdd874e 0x1a5429686aa99d3 0x1974336830899fb)) (q (w 0x340638d877c99ff 0x29fa681c3b10da1 0x6dc17b4d058a56 0x34260de82f09a0f) (w 0x342e06b80cd03d9 0x762686caf30e29 0x17a43244d0f806e 0x3446472824b0bce))) (q (q (w 0x192c264819d0f45 0x1e8e2f385e90496 0x232a5f1c33d17c5 0x239444086d90f46) (w 0x220616c82f08f47 0x3442689c61d0d95 0xf5c5df47a38f46 0x1b9c3b84bbf8d4a)) (q (w 0x345606d82f69a23 0x137c174811112c5 0x2efc19588ca92c7 0x239412585e70bd2) (w 0x179c2f486490f46 0x1e8a195c8e50496 0x23a436988cb033e 0x17a432488e50656))))))) (q (q (q (q (q (q (w 0x92e472824b0bce 0xcae38a81e70dd1 0x1e8e41c85db0495 0x20e607e81050de1) (w 0x1a5e34b83710d59 0x17a42e88b5311b9 0x10244b945e98bd6 0x23961a083f29197)) (q (w 0x41c02180411485 0x290e263858a91d3 0x2efe0f787110e11 0xeae1d983ab0e31) (w 0x2712472c3c911c9 0x36c67a89730cba 0x17a461f88bf1162 0x237446a825110a6))) (q (q (w 0x17ac2f385d10bae 0x2f4a125c24b0f46 0x15546144251899e 0x78c18d45e78dae) (w 0x26ec10782f08bd3 0xeec373420f87b6 0x8b22f5c3830e46 0x6dc49d47a383c2)) (q (w 0x18c082812490a7 0x22fe58884869163 0x1b4246ac2610e31 0xd441ed48dd8756) (w 0x20421a9c2df06a6 0x2e3a408c6d30742 0x24924e2c6d30aaa 0x2e3e2808b118916)))) (q (q (q (w 0x1c5e38b875b0a7d 0x2a424f8087087d 0x1314289449f88a2 0x1154215475b88a2) (w 0x6443a1875f0a7e 0x17c09281051072 0x1d6e27f84230eb6 0x1aba243c4870a01)) (q (w 0x1ab261fc52d0d2a 0xe546364cf58bf2 0x345e34686a698db 0x1fca031c0630249) (w 0x1fce36b855516d2 0x34663b4806b176d 0x346e36286910d95 0x2ab268ec3b10d99))) (q (q (w 0x4bc0ba4d1f803e 0x348e35482f69a43 0x177c2f28bc310fd 0xe0c12187269a4b) (w 0x1c9e14683c08487 0x1fca693c6ed05bd 0x3404047f38736 0x182434e84ad098e)) (q (w 0x1b042c5815f04f2 0x15542f3839b0cfa 0xbda694c24b0dae 0x25e2695c373037e) (w 0x27ac19d4d2d87b2 0x1b041f8866712b2 0x34be125867d0dae 0x15d267ac37919e9))))) (q (q (q (q (w 0x1b5c1fa498b9316 0x122c6724d31872a 0x34d62458d1a9a67 0xfba69bc2050b8d) (w 0x28ba69cc6c11392 0x95a517c6670d22 0xcdc1e183c70362 0x196a69dc24b066a)) (q (w 0x239a69ec5e50bc6 0xbda69fc5df0252 0x2ca26a0c1b906e6 0x1a6422c4b298d36) (w 0x34bc33e8b489a87 0x2d3e1db8b4e9693 0x1b3a697c08700b9 0x216234dc69b069e))) (q (q (w 0x1d226a2c7b30736 0x1f026a3c5390a5a 0x16aa6a4c8c50aaa 0xdc44404d4b8bfa) (w 0x13bc2378aac9103 0xe6c1f84d4d89da 0x21614580849a9f 0x21e2145c0550411)) (q (w 0x319a6a8c6d30daa 0x6c41994c678066 0xdec17b4d538366 0x19bc2d34d558372) (w 0x218c369886c9aaf 0xb7608482dc9ab3 0x7626adc0251919 0x92c12b4d5d8c16)))) (q (q (q (w 0x2456125891484af 0x28023ffc24b0ffd 0x92c4ed4a018496 0x27be12589ee93b7) (w 0x284a1c7c24b071d 0x92c4d34a138496 0x28461258a10934f 0x2a0a53ac24b14e9)) (q (w 0x92c5424a838496 0x20661258818950b 0x2a3a4adc24b12b5 0x92c56a4a8f8496) (w 0x2b661258ad895ab 0xf4a4d5c24b1355 0x92c00643d38496 0xc461258310801b))) (q (q (w 0x256254ec24b1539 0x92c57849598496 0x4e125801295e3 0x2d1a00bc24b002d) (w 0x92c5bf4b478496 0x2c8e1258b2296ff 0x2a32452c24b1149 0x92c54a4a8d8496)) (q (w 0x275612589d4952b 0x2f925b3c24b16cd 0x92c2484be58496 0x27fe12589fe8923) (w 0x24e263bc24b18ed 0x92c5bc49398496 0x325e1258c9696f3 0x32d2545c24b1515)))))) (q (q (q (q (q (w 0x92c6634cb58496 0x280e1258a02998f 0x2062125c24b1955 0x343fd4cab8db2) (w 0x358608b83309abf 0xe021d6c3ad0e31 0x5c3bf43818dce 0x189c5484d63801a)) (q (w 0x359e10082b91acb 0x1db26b4c6050dc1 0x4c3c04d6b802e 0x23926b6c00d002e) (w 0x18543274d6f8592 0x35ce1c9893c9ae3 0x32c06a8a15060d 0x35de21185049aeb))) (q (q (w 0x2b5263ec2d718f9 0x35e636c82c9156e 0x35ee0e6868517a1 0x357a6bec1f31421) (w 0x16a26afc0170026 0x16aa6bfc1c90c02 0xfaa6c0c1c90c02 0x361648a8d839272)) (q (w 0x1d8a6c3c3891271 0x32426c4c00d002e 0x24e44ac881f0d3e 0x34c449e82af0f2e) (w 0x24e2648c681072a 0x362e1fa83ef0786 0xe2456c893915c5 0x197449b4ae39b16)))) (q (q (q (w 0x363606d883e926f 0xbc26c7c0750079 0x4c6b54d918caa 0xdcc38c4d6b801a) (w 0x36443574d9386d6 0x36560cd87849b23 0x365e0d981af0619 0x21526ccc1f5045d)) (q (w 0x36c4264d9b81b6 0x12c421784509b3b 0x368625880a89b3f 0x311a4a0c9410459) (w 0x36963428da3839a 0x47e0d8811f066d 0x95a6d3c08b0145 0x8b46d4c2b3057e))) (q (q (w 0x36b609782569b57 0xe3c0af815b00ee 0x1a140e68cd09b5f 0xf3c1e6825699a3) (w 0xd041cd8d8a9b63 0x361e6c388e49b67 0x2a7a6c1c12f1b05 0x152c58c4db58cca)) (q (w 0x5c00980189b6f 0xac41c74db9801a 0x12f403c80ab02be 0x36f613786c29b77) (w 0x1ea25e8c1cd17a1 0x1a5428c4dbf8202 0x37060138d4c8d2b 0x370e4638c711189))))) (q (q (q (q (w 0x37161b981bf05e1 0x358a6c4c0131b11 0xdcc3824d638026 0xf0c12b4705804e) (w 0x372604580a49b8f 0x95a6e5c2e118c1 0x2232552c38f154a 0x7ba6e6cc610cee)) (q (w 0x22343c04dcf850a 0x374e0fd8c069ba3 0x14e0bd805302f1 0x14a6c2c12f1b09) (w 0x56a029cd85122a 0xfac15d8dd59b0a 0x11fc16380809baf 0x24546ea815707d6))) (q (q (w 0x1b5c648447f9b0a 0x6bc5a188209923 0x35860fc8d609b0b 0x36ca6c3cd871b15) (w 0x1b5c6c34db38dae 0x35ce36c8d729b0f 0x73440f89390465 0x376615d89149bab)) (q (w 0x32426e3c3c71b8d 0x7ba648c6811726 0x19745dd4ddb8512 0x7441868a131b62) (w 0x2eee17081cb11e2 0x377608881170f05 0x33e06780d90de1 0x1f226e8c4071ba1)))) (q (q (q (w 0x1d4e00587531776 0x2eee47089690f85 0x377e46c89690f81 0x25aa6f0c61b0d99) (w 0xa4c1144de3879e 0x29f46524de59356 0x357a652c68d18e2 0xbc26f3c5690ada)) (q (w 0x18e41ed4de984c6 0x1ab452a83ab0d9a 0x162a6f5c69306ee 0x27526f6c6d30966) (w 0x27c412b49d58db2 0x29d46c149f19b62 0x1b6436988849b07 0xa0e14183da9bdf))) (q (q (w 0x2a4c2fe867d1aad 0x1fa46f78d6e9be3 0x7841154df391d6 0x25946e64df5997e) (w 0x37de13081c292cb 0x376e4dd8ddb0da1 0xfc23f9cd290fe5 0xabc53a4d29951a)) (q (w 0x170a541cd8b1506 0x10242284df994fa 0xf63a7803c9bf7 0x240419882a114f9) (w 0x31860fd8dcd18c2 0xf4a6e6c12111ed 0xf4e1708a1f1a76 0x28426fec2650701)))))))) (q (q (q (q (q (q (q (w 0x11bc38b4dff990e 0x37961818de48e2f 0x37fa700cb9d0ff1 0x10fc2284dff85c2) (w 0x38160e48a229c07 0xe4c478894f08fd 0x381e31385c2929f 0x38c0968c930615)) (q (w 0x7d41184c9385ca 0x15b46f64e098566 0x382e314864c9bdb 0x38364d586bb0566) (w 0x2a4a592c0691649 0x182c12b4e0f8da6 0x384e30a85c29c23 0x2e226ccc06d1b31))) (q (q (w 0x95a70acbb1088e 0xc2c18382e3038a 0x2c9270cca131c2f 0x108c5fb4b25857a) (w 0x3876096817a9c37 0x365c5e88c210801 0x15142a9801697a3 0x1ec41cd88409c3f)) (q (w 0x388e14486cc9c43 0x1fe2706c4b31c19 0x104c2d54e259b0a 0x14ec3df4e278bfe) (w 0x150c2a88d5e9c53 0xa0e1d982829c57 0x16aa716c6150ae9 0xf4717c1cf0836)))) (q (q (q (w 0x2bb201ec1cf0836 0x19a42d64e31804e 0x29ec2014e338cba 0x38d60f1831894f7) (w 0x59e6eb816702b5 0x375e29c852d1289 0x5d4163856d0129 0x29d46c183eb02f2)) (q (w 0xd041e48c0512d6 0x344668885fa9b07 0xf8e49c83e30f11 0xcea243c4870b01) (w 0x7ec6528789879e 0x38e625d86509c6f 0x13b2541c3411505 0x4c40ac4e3b8a4e))) (q (q (w 0x6bc0d8822a9c7b 0x10a42128cb29c7f 0x38b62118e2c9967 0x337c65282a10661) (w 0x9c2774e4183f6 0x1ce2721c2f51a9a 0x13b40018e458a5e 0x1c02723ce4309de)) (q (w 0x70c294812b0df2 0x42405b837306d6 0xbcc17a84ed0006 0x133c4e982d71c86) (w 0x4ae04680a8816f 0x376a37cc0011c89 0x273c48c86d10b7a 0x33a667481c29bb7))))) (q (q (q (q (w 0x3916277871709d9 0x36c17987051441 0x38de3468e368e0b 0x14fc30c875d11b9) (w 0xb1c372453f8e2e 0x17ae13085ea8dcb 0xeb238bc55d1b75 0x12940be43a98752)) (q (w 0x383c3378c3c875b 0xda40af48dd8cfa 0xb9c70382569b77 0x1a346d8833b0cee) (w 0x2bb46e082f69c93 0x275e1d389d69b83 0xd3c725c2610485 0x18146e383ec9c9b))) (q (q (w 0x127a727c3410592 0x1024623449f80e6 0xe3c5bf4e51836e 0x15746db4e539712) (w 0x6bc61e881c9b6f 0x395e48a83ee9cab 0x37664ed8dd907dd 0x245272cc29312b1)) (q (w 0x34c669883ef0f2e 0xb0434f8b0f12b1 0x2c3e1f88af1056a 0xbda538c0cf14e1) (w 0x355442e4e5b86d2 0x285e56f8a169cbb 0x397e21786250ae9 0x95a730c19d0f21)))) (q (q (q (w 0x9c40534e63953e 0x399e039889c9ccb 0xfb4734c6051229 0x18943274e6b8d7e) (w 0x39be31286469cdb 0x39c61f88a9f1519 0x16b2739c2910ae9 0x357633e85a71aba)) (q (w 0x39d620d81d70b59 0x256273bc0570b8d 0x88c1578c470fd6 0xfb2111c67d07e2) (w 0xbc3a147eb855e 0xbe26784ed090e 0x18fc32e86610b81 0xe9c34883f10d82))) (q (q (w 0x339424586d10d96 0x149c29785290d86 0x23dc2118047005e 0x20c2243c4cf0a02) (w 0x35242ec87af0aaa 0x104c62b8a8a9a93 0x16a42d3869d151a 0x1f04313897c9517)) (q (w 0x1ebc3d685d915b2 0x1764462497d8736 0x17f473cc83118af 0x39ee3278649098a) (w 0x203c73ec67d1879 0x6bc0da87ed0bb2 0x2ae655c8bcc9cff 0x2f363d785db0f8d)))))) (q (q (q (q (q (w 0x341e2048d070b59 0x8c2740c2e7180d 0x2a2a4b8c9711272 0x19f455388010cde) (w 0x274c4634a8b8bfa 0xe6c54687c317e2 0x237c2fe8a8b0712 0x204c41a88990bb6)) (q (w 0x23342eb88c49d07 0x21342ec88229d0b 0x356e2458d5a9d0f 0x3a2642a85db1045) (w 0x381449c8a030455 0x3a2e2c8881f039a 0x22642ed8a8b11bd 0x11c45f4e8d9026))) (q (q (w 0x23dc2c080af01ba 0x14cc26784ed0a02 0x20d42ed88de815f 0x22fe20d8c1281bb) (w 0x238a609c5d70ec9 0x17642ed88d31516 0x189c5584e8f902e 0x238c4648a8d1d23)) (q (w 0x205c41b85db13a6 0x20ec5458832902f 0x2a2c3f04e938fda 0x20cc65c88309d2b) (w 0x149c33789c69d2f 0x19f42fe893f154e 0x4bc34f8a3a938f 0x3a6e6fc85c69d33)))) (q (q (q (w 0x1ffa74ecaf10101 0x371c6034e9f8172 0xd0c17081fb14ba 0x2a5e54b85009d43) (w 0x1a3419d82011cc5 0x2b8e1a08ae29d47 0x371a6c3c3411b0d 0x2a2c4324a5d94ba)) (q (w 0x1b2a752c7f510da 0x140420685291a66 0x390c6a684ed0caa 0x10362678bfd12e6) (w 0x35364668a8b1189 0xb9c751818f0f81 0x1e7c54682c30d3e 0x3a541e48b4707e2))) (q (q (w 0xeb42e04b479516 0x150c5d1842f0ada 0x16441e48b490aa2 0x1a345a388d70fce) (w 0x17542ed85d91d1a 0x2d1e1fd8918875b 0x20721d6c3ad1a99 0x35362ed820d1cfe)) (q (w 0x3a94747840d0759 0x41c08280fd0202 0x176406d88f701f2 0xeb66a685d50bb6) (w 0x83442a8a8b1d0d 0x3a92746cd4d0bb6 0x17640658281193a 0x3a3e1d68e8d0bb6))))) (q (q (q (q (w 0x3a94339833d145d 0x149c07c810712a6 0x176426784ed11ee 0x3a3c1d68e8d0bb6) (w 0x3a3648a8d28875b 0x1f1c3e18a8d12f9 0x39ea4bec39b0712 0x311a73dca8d0c4e)) (q (w 0x41472e4e8f8cfa 0x133c47b8e83102e 0x17545a3827d041a 0x213c73d8854902f) (w 0x176c10680af102e 0x25f45a38d4d0baa 0xe6c1ca8ad913be 0x35341d683690712))) (q (q (w 0xeb610685db0baa 0x121c7418e4f10cd 0x393c7524487899e 0x168424385cd1d26) (w 0x21b41a08dd8890f 0x121c41d87c70fce 0x2d3429381070d86 0x274c0c484ed11ee)) (q (w 0x327441f4487899e 0x6243e888e50b43 0x215416488179046 0x121e6e684871046) (w 0x3622472c4cf1c75 0x23943618ded0c06 0x1a7c17383670276 0x1f3c1e483f1151a)))) (q (q (q (w 0x327441288f70202 0x25f606d83ad1062 0xfc4262898d1229 0x2d1e16488630fa6) (w 0xfb45f883c90fbd 0x4045a383411c9e 0x25f464e82c911ee 0x1f1c0bf87e692fb)) (q (w 0x21b25a3cdb31b0e 0x20ec4668b47193a 0x16824bec3ad12fa 0x212c1648bf11c9e) (w 0x121c4be882310aa 0x1a345bf4487875a 0x13b441284230a4e 0x20d46e68c9d0a02))) (q (q (w 0x24f42678e930b9a 0x299c46b497d8d02 0x32744368cd11d42 0xeb4243897d1076) (w 0x25f664e87f4890f 0x20741648e3f0682 0x121e1d684870fda 0x41407e801b1559)) (q (w 0x13b447b8d5d08de 0x36c2c889730812 0x20a4411883301ba 0xf1c3f54aad899e) (w 0x36344278341194a 0x88a3f5c0db1b3a 0x4043e98d39122a 0x381427688f70a4e))))))) (q (q (q (q (q (q (w 0x23bc4aa85910cfa 0x1fac5718c9d099e 0x175c2e88633155a 0x371c5f34223993a) (w 0xa041708e75193e 0x20942c8868d067a 0x1fae340883301ba 0xd0c4778e8b12a9)) (q (w 0x334475088d0968f 0x18cc11187eb168e 0x88e64e85d70ba2 0x204c4078ca50fe9) (w 0x3274111824d0fda 0x121c31985d10bae 0x37dc47f4223875a 0x16744b944879412))) (q (q (w 0x30d44284b7f9276 0x30d61e48d5297cf 0x204c3fa868d0682 0x20d44e98e7a9a73) (w 0x165441187af1572 0x167417b4d878b9a 0x219a40bc81712e6 0x37d26d9c8631d22)) (q (w 0x36ca6fac34103e6 0x37d42e68c9d102e 0x32744aa48178b2a 0x16546fa88171bef) (w 0x277c2678d871272 0x361e5468e96902f 0x39ee4b985911a0d 0x361c41d85d1106a)))) (q (q (q (w 0x20cc3d7867d13a6 0x21926c3c4cf1046 0x38ec6f84df59bea 0x38ee26789730812) (w 0x3a0e64e8df513be 0x2b8c41f8e7b11dd 0x3a0c64e8df50cfa 0x2b6440b8d871272)) (q (w 0x277c1c4839906d2 0x34e240bc3950736 0x204a69cc5cd193a 0x1fd461e85d1194a) (w 0x203c47f867d1caa 0x1eb40bf87cd1a72 0x6d412687ed0fe2 0xda41d68817035e))) (q (q (w 0x88e11183950736 0x23dc45880fd0819 0x3a2447188cd1b36 0x8342ec85db0baa) (w 0x16542e88aac875b 0xeb61d68ab91076 0xf241a081fb0359 0x62464e87e7168a)) (q (w 0x205e2eb8a67119a 0x10dc20182e90665 0x31c434681fb078e 0xd0442788bf194a) (w 0x3634556c5d10cfa 0x30f606d8d9b1b3a 0x16d42068dc310c5 0x108c72186550d96))))) (q (q (q (q (w 0x14045a6810501fa 0x10365fe84cf11ee 0x23f441f8aad10a9 0x32741d68c3d081a) (w 0x1fc406d840c955b 0xeb440b8c9d155a 0x88c36b86d50d4a 0xf2407c8d16875b)) (q (w 0x32743f388f7168a 0x175446688df0312 0x32745a248178bb6 0x299c55c881d1d42) (w 0x1b5435285950bae 0x1faa556c3ad0446 0x1fae3f6883b0ba2 0x30f646b85d111a1))) (q (q (w 0x2e4c5a38cd11d42 0x2ab464e87eb0686 0x1a941d68681102e 0xe5411186d70daa) (w 0x9f472e4223875a 0x19243138ad8875b 0x205e4008a8c8fd7 0x192434e86251631)) (q (w 0x9bc1338b3b154e 0x16442d48c430b4e 0x220c43e867d0bfa 0x17642ed85d510f6) (w 0x394449d4aad841a 0x36c5bf4b3b92e6 0xb5466e8978968f 0x167451088f719bb)))) (q (q (q (w 0x345e34680db12e6 0x2d1c42c85cd10fa 0x21f45a38a4f0446 0x88c55688410b9a) (w 0x2d1c71d887a968f 0x2d1e111884101b6 0xa8447b82e904a9 0x22fc34684370806)) (q (w 0x293c6388cdf194a 0x327443e867d10b2 0x220c2eb85d110f6 0x2ab441387f9168e) (w 0x293c68b42558446 0x7cc1184b4790b2 0x26d620989b49a2f 0x87c0fb82191ae9))) (q (q (w 0x12bc3128e5f0c9e 0x1ed457389611632 0x12bc736421f81aa 0x12ec30186509a73) (w 0x1a7c6d48d391632 0x1b026bac7f90d3a 0x35d4340821f11ca 0x176441385cd10fa)) (q (w 0x21e210fc22304aa 0x189c1598ab1015e 0x21c410f89ab18da 0x176441382550ff2) (w 0x87e11185cd10fa 0x189c472c4af0c8d 0x200434e82571632 0x35d62fe87f9154e)))))) (q (q (q (q (q (w 0x191c32484411ce5 0x104c6ba89ab0c4e 0x21f42c88c9f0b4e 0x17f434087f90baa) (w 0x2c6c2258daa8883 0xe3415986490ca2 0x16a43378aa71356 0x110441381cd1a96)) (q (w 0x1fe410f887b0bfa 0x87e12a86810446 0x95c501862b0b85 0x199c34e869f1632) (w 0x149c275444b8ff2 0x1a046d184090d82 0x7344db8a230896 0x3094636444b8b22))) (q (q (w 0x21f46d184090896 0x175c2e8882710f6 0x1a0410f88830bb6 0x87e11184cf04aa) (w 0x21f42ec8c9d168d 0x95611188410b9a 0x14bc0238d331a35 0x2c2428088f70a4e)) (q (w 0x310c20483a309d6 0x2bc2c887b50b4e 0x133c10685d510fa 0x17f433e887f10e2) (w 0x3544111825510f6 0x3274206444b843e 0x954369884101b6 0x88c2258827043e)))) (q (q (q (w 0x112e06d8b3a881b 0xcec438c0f9181d 0xa843b482e9136f 0x32943468423086e) (w 0x21645278c7119be 0x174443e88bf0896 0x103444185db104e 0x210412a887b0cfa)) (q (w 0x37344b942558446 0x17f42c885a70812 0x175443d888310fa 0x1a0411185d90bb6) (w 0x13a4289440d84aa 0x87c369844b89fe 0x334464e88589633 0x7342c885a90d72))) (q (q (w 0x175c2e8887b10fa 0x10344138b191106 0x88c10f82550d02 0x39ba111c19f043f) (w 0x36c47514255895e 0x2c663028256881b 0x19bc34f8b710d86 0x6443df4b1b8d82)) (q (w 0x1d6e3ad8500968f 0x2312534c2b914d1 0x189460b4c25833e 0x19261488648982f) (w 0x19220d5c1ab04ad 0x67c4254649853a 0x310c13385a89a67 0x1a742a586c49aeb))))) (q (q (q (q (w 0x368e0f18e2c9b0f 0x95a6d5c1e30ae9 0x370e337869f16e2 0x2926e6c66f1885) (w 0xa541684df58962 0x36c43ff4295814a 0x4c459180f485a3 0x9b413c815d0176)) (q (w 0x1bb46c940bb8c1a 0x364e34f8e1084f3 0x1b143058db10355 0x13b437c84ee8357) (w 0x373435e46f99c8e 0x3846111884a9b9b 0xe3c3608d930d85 0x31de2938c769b27))) (q (q (w 0x288a3c4c2010f11 0x16ba6dec60b1b7a 0x15546c94e3b84de 0x12f403c84829c8f) (w 0x394630484130aba 0x3d272ec1b905e1 0x9c40af815d025a 0x7561d18a2303aa)) (q (w 0x139a3c4c68d0f11 0x270c1b380c70a46 0xb8466a40c785ce 0x148e19f8dca89cf) (w 0x8ea540c6851501 0x1a04408423b8da6 0x33560398d9e9023 0x39d26cfc1b51ca9)))) (q (q (q (w 0x1b4c65c4dcb8d0a 0x2dc63468b709973 0x2e5a72ac4d51905 0xfec6464b978d16) (w 0x347e1fd8d1e991b 0x37fa08fc1b3023d 0xd0c6ea4dff8686 0x362e1a08d8a9bab)) (q (w 0x3862648c3431921 0x1c401e4e199b2e 0x385e5c98e16807b 0x391a6c9c67d1b25) (w 0xfe439c4e478cfa 0x33961fd8ce48e73 0x35e26f9c3d71be5 0xcfc3a94d798686))) (q (q (w 0x253e1a1894e8ea7 0x2f421f1c3e907c5 0xfec6594bd18d0a 0x393e36a8e4e9967) (w 0x3792517c673145d 0x1b5c18842fd85fa 0x1c5e03987168623 0x2ab26f2c6d31c19)) (q (w 0x4402944418882 0x6ae33e81aa80a7 0x25224fbcb4d13ed 0x183a706c6810742) (w 0x95c23d844d1c12 0x9cc0ee8b9305c6 0x13f42d289b1000e 0xc2c33986c50cf2)))))))))) (q (q (q (q (q (q (w 0x3b418386810ab6 0x2a0401d49b18742 0x2a0633e8d9e8077 0x324268fc0431a3d) (w 0xe3c0d54c91872a 0x367e0cf88628357 0x13c22e7c5cf1189 0x1a7c58c4e09828e)) (q (w 0xe3c58cc6c10d86 0x39be21884509cdb 0x39ce33386730675 0x149c2048d570d89) (w 0x95c3378c9e9aaf 0xa5c4d58801154e 0x185c6464e758c8e 0x1a7c0634e7b8c32))) (q (q (w 0x327c4d58db104ae 0xb8434085910f12 0x36c456089f09d07 0x235637688d49583) (w 0x32e2745c1bb05e9 0x2a8c3684e759cea 0x3a5e02784509d27 0x1eb2750c05f08a1)) (q (w 0xe3453c4ea381aa 0x2346fa4ea58d02 0x2bae5758b4a9beb 0x2baa753c4b50b15) (w 0x2fd2575c3a10aaa 0x1a042f6815f142e 0x2bac36983a10aaa 0x2bae2648e66942f)))) (q (q (q (w 0x32c43689691439 0x2fd606a87c2943b 0xe344d58da91a2d 0x385a627c681189e) (w 0x31d44e74d179356 0x3aa610d85c69ccf 0x3aae3b185d90ec9 0x3ab63e785d90fc1)) (q (w 0x226441985cd1069 0x25cc6ab84ec9133 0x17544634d57899e 0x1f02758c8311d5f) (w 0x3ad63d78eb38bb2 0x1ebc75bc5d50f85 0x17442ea883a9d73 0x20c42ed88cc9d77))) (q (q (w 0x108c14989b69d7b 0x80431385750c9e 0x35427649b78d1a 0x35262be85271a92) (w 0x2c6c4d584c5136d 0x133c44c868d1a92 0x1b4c73f82e10d02 0x17f42628e749d7f)) (q (w 0xd2c73f86d31d7e 0x112c10f83d70692 0x45c20185c69ceb 0x1a3474183250222) (w 0x1f3a73fc5911b96 0x1fb275fc7e70bb6 0x39fc75f4d4d9a9a 0x2ae475d832f01ba))))) (q (q (q (q (w 0x13fc1a583491cea 0x353410f83d709d2 0x28361ec8a0c9ceb 0x122c36586d101b6) (w 0x339273fc4cf0a02 0x11c017852f0a52 0x39fc017c4cf0a06 0x1b42760c4cf0a02)) (q (w 0xec428083151b46 0x27da761c865062b 0x133c2808d1b0916 0x3b163628691043e) (w 0x19f460b89b5195d 0x19f46474ec78b22 0x36c37c4c8f8bfa 0x16d463586cb0caa))) (q (q (w 0x1be626785011cfe 0x1a446478d5b1aad 0x24c408483a10da2 0x19f443387c30762) (w 0x140402381990bfa 0x426267821f0a06 0x25ca498cb4d1d81 0x341e06f83751a0e)) (q (w 0x20946adc5db10d9 0x3b262ec88649cff 0x2b943cf4ecb904a 0x3e43f082d10336) (w 0x35342ec88f7065e 0x131436988991cea 0x1d6a572c21f0896 0x13b4204840f0816)))) (q (q (q (w 0x20cc3adc0db12e6 0x133c27486a515ca 0x112c2be88990b66 0x2b9610f8e8717fa) (w 0x95c30287970ca1 0x2b9475282e1136e 0x1b4c44c8e751a9a 0x3b2a3cbc44b098a)) (q (w 0x2b9610f8797189a 0xc6c21186271b55 0x2e540838ae104ae 0x22646a684cf1a92) (w 0x3b2c1d8844b0da6 0x3a1c752821f0f2e 0x323a3cbce7515ca 0x102464f89ab1b86))) (q (q (w 0x1a342fe867d0b4e 0x3b12572c59116e2 0x16cc319825904de 0x1024275852717be) (w 0x17f433e85910b4e 0x34d26a4c4cf0f2e 0x11c3d98ce50742 0x2c242978b4d0a06)) (q (w 0x16cc2808315015e 0x87c26784eb0a4e 0x24dc76340af8122 0x5143df83a11b0e) (w 0x32c2758e75015e 0x2b942d3840912e6 0x19f42c88d491886 0x133c6a687970bfa)))))) (q (q (q (q (w 0x16d4017884e815f 0xcd2017c3fb0916 0x323a0a2c6690cee 0x16a4621840904de) (w 0x19f451781450b4e 0x17544124ae58bfa 0x2b941d88d3590ce 0x39d401786d1074e)) (q (w 0x3e45a685010f2e 0x87c0578eb10a06 0xc0c6ab402f899e 0x169c33483d30196) (w 0x19f473a8d4d1a96 0x140c07c87970bfa 0x1eba1e9c02f099e 0x32c1d08bbb0baa))) (q (q (w 0xf4c2048973191e 0x1e5c73a86a5145e 0x3ac428180f90332 0xbc267821f015e) (w 0x16d4681882487a7 0xbc1e981090baa 0x2bc758850107f6 0xbe3cb821f099e)) (q (w 0x16445ef826f1885 0x33bc0bd87d2815f 0x12841d383b506b2 0x3124334867704ae) (w 0xa5c31884a507b6 0x191c1538d7504d2 0x353405784c51972 0xda436985fd0cfa)))) (w 0x213 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,62871669684270893469147278),(23,9335137991963806720085),(24,8154397711225463095432),(29,1153060607123431581),(30,9298240002965606924421),(41,4503172833692137689321152485499015),(49,22541464928263),(66,9961593115210722435078),(72,1491011),(74,113260906021007),(87,73753182900152591254454440),(88,10404224882845128286229),(91,1115169303941975103605612472414533789593796614),(93,344405138166019909363849501474326643384465),(98,67074706038837),(99,41543324348218522390642658449754120375),(103,1842018981268070406),(110,131956831748198),(121,116560313417877),(123,123160269340830),(132,5132046386042113229603342227144769),(133,5838921759),(143,9076761955752708694174),(148,8389492828),(149,7674777876553733906568),(153,67),(154,9224371956933029240979),(158,981889732597473426),(159,66498963570875804693971084),(162,1022421581367271574),(179,36557684854659762871980939756489072788),(197,86871888756833),(210,218259904036963),(211,1071983720276615343),(212,1108012517094113415),(213,5132068668962635871980456785469597),(214,8523251547150365278295),(225,10773348923201055662084),(232,828761848849604741),(234,5132016674574291651905627608047773),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(246,17614360195764928077450771906454241284),(247,10847144907794660253702),(248,10847144912193109417990),(259,819750800968704134),(260,1035923583082487942),(261,1035927981531652230),(263,19647332235249081842548777),(271,139094060081216),(273,139094731186261),(282,9445818463007295275182),(285,1139543211977056432),(287,1139543210634780829),(289,307041168638452088749129302044),(293,626473526762809309505936179350),(296,563017029469773901),(298,1153054011597578447),(299,102266259734690),(316,2150098845719558045365482201071620),(319,3691388975),(320,1139516820879220884),(321,67074571862063),(323,30239925592079),(325,1035923583082487951),(330,4868293345967713883557496527880328),(359,97311141625911),(360,69822255308817260636004502),(366,47832917008403),(367,14905230450026009223186),(382,5131922579947303091869184766943368),(386,1108012517094137991),(387,846777897163456660),(392,626466576952024582026513678498),(394,1040379348181852215),(405,17613609726801645310645872814238875652),(407,5839003679),(408,855785096552431766),(412,9076653869361651949718),(425,122103906101030099490308114),(431,5838979127),(433,9076897086833086128283),(448,262462633392378466706752110620),(455,1139514621251829917),(468,14905446628856175190060),(469,1819512527936544812),(470,3549684143876860696452596303560710),(471,391848905400533023),(497,636375536251859229494211821730),(507,80273342496835),(511,216060880781411),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(518,41543060570417834259477853543242899606),(520,1459221259950268420),(533,1468229558850871302),(543,1035945575865442438),(544,77380587593330981377409065),(549,15033098325),(556,15053020595190753755202),(558,923326993851793540),(560,932334193106534532),(562,986377388634980484),(563,119860593524899),(571,1153054011731583152),(575,32071438946930506450836585105069342852),(579,88255274563518880117227524),(582,495443793135919174),(583,77380144655278989490192553),(584,77378373727300121617735825),(591,569517103277352646072947957905),(597,1513271053555212304),(620,14351972260597132320786),(621,8117535783463230546077),(627,959367338091946117),(635,527422003268893459870018314374),(637,75566940623001156706558099),(657,1040432131384615062),(671,1382800027552965184716836796800844211494944796),(689,1135030266232471708),(691,14315177864286972772396),(698,130857387475110),(700,8523422683936004055175),(711,213861857525859),(713,7047484994707095077028),(715,37782953708079925550268453),(720,819754094067097652),(725,129757741613220),(728,131401304367238),(735,131404995559591),(738,68725181653069),(740,633893913775676830700539207837),(743,1026943867255783465),(755,1139540463197888669),(756,91813382119446),(757,2515281253486273311526558770700316),(758,72544293960510362747117716),(760,6789194547778630516869),(763,68726255427661),(765,13429734148748914294828),(775,1080994217999302828),(776,1135039063399170220),(777,1135037413527748780),(785,13503521126143398363182),(790,131957436235982),(791,131957436039342),(792,131407076245678),(804,1153054011597119655),(842,563000537063768090),(843,68726724976693),(845,499771),(849,138555311210682),(851,9076667383459068944534),(856,68726725247036),(857,563000534513369133),(865,1153060608667254972),(867,46733271146546),(881,1751936540138848260),(882,58337607600940520563794065),(883,1751958533056086060),(884,1787965337157812228),(885,9445602263833815408807),(886,1823994134176776196),(887,3318039),(888,1842008532686258180),(889,7748447747163028619411),(890,3318031),(891,1153060608666992819),(892,2150190463861894403850968131706933),(893,3318043),(895,3318049),(897,3252517),(898,16617074122983433899005190940292956166),(899,3186983),(901,3252519),(902,3285287),(904,1769972931565568044),(905,14352044320389790793794),(906,1783483730447679532),(907,76472122016892924221096081),(908,1819512527466643500),(909,1842030525603495980),(912,14942340130748496445506),(915,96113698124812397570342942),(916,3187007),(920,3350847),(921,5839044629),(923,3219781),(924,32040223973969267557703684),(925,3318085),(927,3252551),(928,3318087),(930,14942268070955837972498),(931,2271904730338006202848682145497134),(932,14610298737421724516418),(933,14647120165776485146642),(934,224307217989731),(935,138554573168781),(937,453140764507502393210602225692),(938,3219821),(939,3252585),(940,2150173130585465956269840052797468),(941,2687528376475192034910744859347368262901440565),(942,3318109),(944,80273342496875),(945,756685010740740136),(946,1026900988382969956),(947,954843394345042004),(948,864771401797632064),(950,1134987379439861884),(953,1080944183911415920),(957,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(961,1008886589873487968),(964,8523220018653901873302),(965,657604719426961424),(970,4161200150),(971,9335137994162829975637),(977,564555066070044689668406050948),(981,1031445275242807444),(988,869295344739147911),(997,8523224525002509770911),(1003,15436906563),(1004,711649014467035166),(1013,5192923329041194566371423450169506),(1015,8449437548707872874653),(1017,9335065933271935459476),(1019,10134151253),(1021,810728206269186100),(1022,47832447107094),(1023,8523251547150365327510),(1024,9445872508951535780027),(1026,7932928714643804070023),(1028,1108017464158240809),(1030,68009752131199995640766599),(1032,9335178533710127866013),(1034,9261364524271848161428),(1035,633901773564567400001813487778),(1036,9445818439364641202338),(1037,63475505413779753958277267),(1039,1031430430090764457),(1045,1134992872366907445),(1052,1842020080779714564),(1058,2150098844208105591415719610859524),(1065,90713400713236),(1069,129757741613093),(1070,2150098844208105591415721020260358),(1077,9076653869361651949734),(1080,83018967064646),(1081,604183654732200676539210301577),(1088,68723436593188),(1092,1040455772025577638),(1094,1040455772025577641),(1096,9445818464106740195533),(1098,633901773896676373164203933900),(1099,981901280825409620),(1100,15436906664),(1101,1085497266528452733),(1102,7674633757517367353480),(1104,73751264213560905203613829),(1106,64382089111547529435299997),(1112,47831507435527),(1119,1099005318040723589),(1125,108307734503444),(1130,2150098844510521513756265575137284),(1134,9335137994716412084388),(1138,1153054011731837135),(1140,47832446869511),(1142,56630687973455),(1143,131956831862838),(1144,6936804533563372576901),(1145,1024062),(1146,8389058591),(1147,5839167510),(1148,563009333223923780),(1149,679998),(1150,131956697628724),(1151,46733271162933),(1152,130857387319462),(1153,67077793439806),(1154,67624126308374),(1155,5838888982),(1156,34088551882774),(1157,563003285574426644),(1158,8389361724),(1159,6936791010669057171596),(1160,32988906012701),(1161,5839044639),(1162,869299742987010207),(1163,117110874046528),(1164,5839167558),(1165,7932847631706153353351),(1166,9335151512112632447172),(1167,68311392817365298125914152),(1168,1108012517094514854),(1169,7932955736791659724950),(1170,1024110),(1171,8389255183),(1172,901203),(1173,7382687814),(1174,8389509182),(1175,563003285440045109),(1176,30831187460383244863152181),(1177,8389140535),(1178,125359358795872),(1179,1112492474403037332),(1180,869296994543542434),(1181,30240126828564),(1182,9445818439364976746665),(1183,9445872508951536042172),(1184,53198971801205707356168242),(1185,139104663273524),(1186,262470492037476332793191841836),(1187,633897842784563552798630608912),(1188,9002857885867424587923),(1189,9002970478057333629075),(1190,968383332164452484),(1191,58337349278957948676317332),(1192,9076626847213796114495),(1193,9445872513898734166197),(1194,131956697645110),(1195,9445872513898734067869),(1196,633901773675207329297907171490),(1197,105015844151461),(1198,1153060607593439420),(1199,9445872508950931939516),(1200,9445872508949925167261),(1201,959367336615452819),(1202,69822255308815611368489092),(1203,1071983718196240553),(1204,9334881264245931221140),(1205,7010591510958125162646),(1206,869294245496037512),(1207,69219120699700039325655188),(1208,7121280983148990349448),(1209,47834460618772),(1210,9335137974922719461545),(1211,745534),(1212,507955),(1213,9335052421375286984858),(1214,100066497585237),(1215,46733808001044),(1216,1040432680804884615),(1217,9445872513899069612189),(1218,131407076188334),(1219,8892402623948336406704),(1220,1153060608667254963),(1221,127006881923134),(1222,9445872508950126370985),(1223,981897982155816976),(1224,7932928714643804045462),(1225,968375085894385718),(1226,8892199939422498898056),(1227,68725986730013),(1228,8389492796),(1229,35737819299878),(1230,125909249728676),(1231,74357940935341590908985522),(1232,45633759518740),(1233,262473817100029646078455365636),(1234,138554573095036),(1235,76171329727819428086251716),(1236,76171182140342292813521032),(1237,1139514621721690274),(1238,131957436039345),(1239,32989040255012),(1240,1139527816062607517),(1241,1139531116677685405),(1242,1139544861513105613),(1243,5192893615456903934359095808286805),(1244,76473634987712128721838227),(1245,34088551882790),(1246,71334740861516985945653381),(1247,67102467358087024028598414),(1248,8781650092015765151889),(1249,75566866777478066511241399),(1250,76473450434678256271859860),(1251,77380587593330981109145682),(1252,2056383),(1253,131956697890900),(1254,9334881264245931221125),(1255,35737819324454),(1256,7382687766),(1257,436895898602479645),(1258,72846082535910472508784797),(1259,1153027619290603581),(1260,833265998501306502),(1261,77378373727307818400473245),(1262,77380034168463832845778996),(1263,98966516178965),(1264,130300517498972),(1265,73752924623181822760534108),(1266,67626139820052),(1267,50583239548948),(1268,414377898519330836),(1269,1153027620096827559),(1270,8855500112655790506084),(1271,77380550699847784177467564),(1272,549700692219197857197899096214),(1273,74357940935341591244529842),(1274,1153054011731837073),(1275,4501510013223724130348),(1276,563017029805252677),(1277,81919790981188),(1278,9002857885867559002276),(1279,76472859994754360032903313),(1280,4949479939901214698630587385962646),(1281,1040433780048076967),(1282,16040583290),(1283,8117414171977157157004),(1284,46732935602212),(1285,1130530513351917630),(1286,553978492522766356),(1287,563009333223923732),(1288,869298644079460514),(1289,851279847053607069),(1290,7084401004151520624668),(1291,76472970819332340091953300),(1292,75566055071195379098968221),(1293,382843355278901268),(1294,626470202216796329085464133653),(1295,9002839869819446468756),(1296,46732801359908),(1297,1139536614974136484),(1298,105563586043968),(1299,12886179937),(1300,138551351017569),(1301,13355376722),(1302,1564794),(1303,138001058816150),(1304,74356280566225577107046487),(1305,126459139194896),(1306,117658213949526),(1307,117657408643158),(1308,454893802491289620),(1309,9224227824150620070042),(1310,819741999438938135),(1311,30240126844950),(1312,116561118240852),(1313,1153045214564941969),(1314,1031448573777313925),(1315,116558702321748),(1316,8117414156583860076691),(1317,7674638263315883761806),(1318,7859137221553789517971),(1319,8523260544995784310824),(1320,8117553784115361456276),(1321,999886538451083406),(1322,563017031214342189),(1323,1099004218328064164),(1324,68725181423645),(1325,113260906135695),(1326,76471679394125893476884642),(1327,819740899793092629),(1328,562997787881611284),(1329,68725315903517),(1330,954848893044170884),(1331,16108011621),(1332,8892267488468435869832),(1333,8389533799),(1334,76171181775500138817142804),(1335,105565935476894),(1336,262472608211103519599786893318),(1337,954849988260298775),(1338,869298643609600157),(1339,9003074083391569952837),(1340,73752887558569537844977832),(1341,609126650177158998776142250116),(1342,131957435981998),(1343,33551491928950896100589612),(1344,139103590178928),(1345,9445602261084029599901),(1346,77380144655277889709949087),(1347,563017031214735420),(1348,9076870067985174544455),(1349,77380587593330981445533858),(1350,1085473625552068770),(1351,77378373745326614956466321),(1352,71937838568131166416920721),(1353,9445872513900143747292),(1354,9335137974922451017890),(1355,9076838540034976702546),(1356,454892702778163205),(1357,626473226745152857424285311111),(1358,77378373745326616365777041),(1359,75564874335441879278280861),(1360,846777897163235461),(1361,1108012517093662791),(1362,626464157218722869561510830228),(1363,9445872513900143747260),(1364,1108012517093875847),(1365,1022420481855627428),(1366,9445872482010211549225),(1367,1022418282630906004),(1368,1153054011731746992),(1369,127008761372838),(1370,127008962699430),(1371,9445818439364708311213),(1372,16107995304),(1373,74355727132375417770549383),(1374,8523224525002509566087),(1375,77380587570812985120686244),(1376,549700692145365843257385468049),(1377,936845490187804807),(1378,8449437547608159715461),(1379,9076626847213997645974),(1380,8523251547150365376687),(1381,8523251547150365401238),(1382,9445602261634725044374),(1383,8892344050210917417096),(1384,8117414159882394960005),(1385,792725353370058887),(1386,77378373727307819071586463),(1387,1099010815599329485),(1388,1139516821281816738),(1389,562996688168853533),(1390,1108016365720871110),(1391,125355601207437),(1392,47833453936695),(1393,9445872482560169549986),(1395,1153060607526084765),(1396,9002857885867424759941),(1397,1085463728806420625),(1398,382843355748802580),(1399,563000534983155732),(1400,869296994543485073),(1401,1787965339640979460),(1402,869298094524989503),(1403,9334975842585274433676),(1404,64079746868077093224218708),(1405,7932901679850289528979),(1406,968373436358566035),(1407,53198897982714666326040711),(1408,55011991514686336873300022),(1409,490942942623146004),(1410,968380035039142047),(1411,81919321194564),(1412,53332421550148),(1413,9002880406064719110308),(1414,1080994217999442092),(1415,42540427918934314938566133290661855377),(1416,8389255239),(1417,9445872510600199241915),(1418,7382425631),(1419,9335178530960543547549),(1420,633901773675301922483006193826),(1421,42540427923887284501313768214396068002),(1422,67405289081771195658018956),(1423,936845490053587077),(1424,7121289989799294664863),(1425,8043699247228908609669),(1426,6383334645262242160775),(1427,108312969494662),(1428,483359),(1429,3691421727),(1430,16912310332),(1431,68727060865084),(1432,9298185950420471021628),(1433,50583239802903),(1434,8389484636),(1435,68725651243067),(1436,68727060865116),(1437,604184563086348964645103378452),(1438,73751559392992931148497044),(1439,9298127387684947132540),(1440,869298644079050780),(1441,1139516820879220900),(1442,9482446177196128600118),(1443,123155772080193),(1444,348491185207636623302928506920389236244630),(1445,77380587498732848476881044),(1446,107),(1447,483383),(1448,134702322122836),(1449,130857387704535),(1450,1085476375001964680),(1451,1026940575633997924),(1452,76170185763930494244798588),(1453,9445818463005751771311),(1454,74356870862035935812698271),(1455,7382483003),(1456,9335047883681737981980),(1457,8892371093253319286929),(1458,8154420226473410658320),(1459,8043748802220791185540),(1460,1153054010859307228),(1461,2271899778577775274351287710793772),(1462,15053047628335000698926),(1463,1026920227353051177),(1464,1085494518957400239),(1465,981902380337037398),(1466,125358687567913),(1467,50583642480708),(1468,626471413061253001856599474333),(1469,9445818439365111021713),(1470,1958010),(1471,3726634162789846261780),(1472,633901773896676373714697683121),(1473,75869098218849482701185192),(1474,8892262976071775912072),(1475,33539064520742),(1476,9076883578782177681577),(1477,47832446959624),(1478,1108018014988132518),(1479,68725315878991),(1480,8228216242957416915008),(1481,1098981675520925859),(1482,9445872508950931742893),(1483,8523395679381877997718),(1484,959366236432547868),(1485,633889380303826250389373829136),(1486,9002880403865561489436),(1487,4949472500775113761823840569344148),(1488,8892267488467496321164),(1489,1080983771162443888),(1490,7859209291242790887558),(1491,74357461319984127709347974),(1492,8892267488468435869836),(1493,5839142931),(1494,131957436063918),(1495,8412548563055132721192),(1496,8892371076208741654664),(1497,33853944789819434383802372),(1498,2271899776764091374508365482336317),(1499,4219216619733235869011128433573952),(1500,936845489248256133),(1502,6789217067426034811013),(1503,262474118076930293647676858374),(1504,55531511914501),(1505,563017030878896181),(1506,76473782561672966145056988),(1507,9445818463005819019433),(1508,125907236061293),(1509,9445818459157528420528),(1510,131952670900252),(1511,7010591510958125006983),(1512,69217792390001096586739844),(1513,563017029335531597),(1514,9334921799940239065116),(1515,76473782561666368001245357),(1516,9003002020299101733012),(1517,9003096601389706944685),(1518,564557484216872358152156381316),(1519,1099008066954502308),(1520,6752265023136403062824),(1521,609136019684333933426464112808),(1522,58337681405932864185581713),(1523,6641377364520427208759),(1524,8188207183),(1525,6789217067426303516838),(1526,1035925232349929606),(1527,9445872506202488479932),(1528,1153054011597529264),(1529,8449437547608159789189),(1530,1035913683047981077),(1531,47834259308599),(1532,5839020087),(1533,75566940623003906559590578),(1534,5704802357),(1535,32989040254996),(1536,35737819324438),(1537,9445818456959444689053),(1538,7121267464103569645718),(1539,8523251547150365376678),(1540,14647165178680061501444),(1541,9445818463005818888367),(1542,8449559153044570308740),(1543,47834460635158),(1544,8523224525001905701000),(1545,1026900988382969969),(1546,9335137992517187502225),(1547,1108018014988288207),(1548,8301967182757513912470),(1549,712771),(1550,130857387729111),(1551,382838957232504861),(1552,8449437547607555735699),(1553,262470492037476332793527459884),(1554,125359358771265),(1555,1139543212245663940),(1556,9445872506202152771741),(1557,77380587633871626241056925),(1558,127008962683044),(1559,53332421533776),(1560,129757741752484),(1561,1040429932092973222),(1562,9076667380160533913759),(1563,131957436178606),(1564,74357793383910848532627591),(1565,74357129229057803179778183),(1566,131956832239716),(1567,68725584339004),(1568,9445818464105330450577),(1569,73753182891143742128226472),(1570,7583981647),(1571,1099005318040944804),(1572,35738154885168),(1573,130857387614374),(1574,47833118335029),(1575,5132046372440148196399527845068936),(1576,8892253978219175354504),(1577,1153054009650970799),(1578,9445818463005886242992),(1579,125359358738473),(1580,1099008066954502340),(1581,1099008066954502357),(1582,9335137994716412084412),(1583,7932955736241568268438),(1584,8855477588061859422358),(1585,9335178535360133562461),(1586,8449437548707872800916),(1587,98967322140813),(1588,75564874335441879278280851),(1589,901211),(1590,1139514621720789020),(1591,1031424932129874068),(1592,1040457421293019305),(1593,9335137998564367016093),(1594,252559716987521837668862312452),(1595,633901773896676346222544699485),(1596,8855432568010047725680),(1597,7382687775),(1598,391858251249393671),(1599,1108012517094375549),(1600,5839003703),(1601,5839142943),(1602,1958013),(1603,74356059178275094828277929),(1604,7859141737249454235781),(1605,60477300727830),(1606,3763487110841554223108),(1608,1139534413736353961),(1609,56826302738945650591973523),(1610,46733271195701),(1611,1013429776952729733),(1612,1022438075987951764),(1613,47832447205414),(1614,5839167543),(1615,1139536614974202029),(1616,126459139506230),(1617,7896165820435117408342),(1618,8855477612800871088297),(1619,8412679160296561352741),(1620,72846488530926476014780590),(1621,8892344059559316725922),(1622,1085498366040055973),(1623,1008926177124515936),(1624,1153060609002946765),(1625,262474421489161483201370275844),(1626,77378373727307819205804189),(1627,56628540252207),(1628,1139543212245655728),(1629,5192923329947888899567644306800796),(1630,454892702778335252),(1631,828759099802173573),(1632,954848888547090453),(1633,116558701961237),(1634,1067474069576982676),(1635,8781690619463803961513),(1636,2028404386586195586886435954900998),(1637,1153051809688305837),(1638,1062975419295572101),(1639,2535563671855448907461402873487413),(1640,1031427681043259561),(1641,1040455773166313607),(1642,1040445326530781329),(1643,8117526774614708363397),(1644,1022421581635739802),(1645,47832917008437),(1646,1107986124787572759),(1647,1071983720276615337),(1648,1564797),(1649,130857387212871),(1650,32040297760945562395926534),(1651,5838921766),(1652,262473513614020486333089488900),(1653,68727060881470),(1654,46732801130504),(1656,5839044663),(1657,589329282504707861550000816215),(1658,563017030409134125),(1659,11207893047),(1660,549493036447842323),(1661,47834259185683),(1662,68726725238869),(1663,1112492474403037348),(1664,1652879341253935148),(1666,2535576054278599099717986134999084),(1667,604183958512758692888929804317),(1668,454896551270432809),(1669,17614360195764928077464284904494039061),(1670,262463237744594295481530769412),(1671,810742502202318997),(1672,277331515939669825596911108140),(1673,8188125263),(1674,46733271146532),(1675,626471411142615977805137330324),(1676,4219216619733235869011128433541184),(1677,9335151509363249086574),(1678,67077591801911),(1679,3689691127350883926025),(1680,7010605008561659625614),(1681,4612176961917619044372),(1682,105561505751093),(1683,163425616602537183589726994436),(1684,77380144655278989490208930),(1685,454899300049461268),(1686,4362575923),(1687,59847953106111429574983815),(1688,5192923324203904674262835413663903),(1689,123157382438964),(1690,126456052383798),(1691,9076838540037124972679),(1692,1153054011261837488),(1693,74356059178275094828253334),(1694,7181320242),(1695,16912310364),(1696,292763115857453076),(1697,15053097165180512075842),(1698,9334903781686459678748),(1699,119688268305299409180672066),(1701,1139543212245418148),(1702,16979919011),(1703,9445872482560639369373),(1704,1157564208629153856),(1705,1107989974287311011),(1706,238715522013962260),(1707,626471413061293541944122318868),(1708,9482765964655509372982),(1709,131953609588777),(1710,76473007717332334281031812),(1711,981897982156111924),(1712,7010591510957722427527),(1713,981897982156128310),(1714,596756921153937098066739060881),(1715,8892371075658985758865),(1716,9482765994899596116141),(1717,1135026966690889852),(1718,1035947774888738918),(1719,9445818439364641104031),(1720,1153054009718079599),(1721,8892344059559182409885),(1722,73753182891143742128267432),(1723,109407246106646),(1724,72846082535908822301819039),(1725,8449491592453157101716),(1726,58337644489923968843964578),(1727,9003096601389706879145),(1728,1085493417432424617),(1729,557131355101487057948120424598),(1730,869295345544487036),(1731,9335151509363181977757),(1732,981897982156013608),(1733,9445602263833748250786),(1734,819754093932625941),(1735,59243416400319521383055493),(1736,563000534983155748),(1737,77380587539282836839481501),(1738,85771571175452),(1739,1098979476296196244),(1740,828758550046343303),(1741,1080962874132307989),(1742,1026919677798555669),(1743,123157516656694),(1744,932341889620885640),(1745,127001042673703),(1746,1040457421158785193),(1747,6494042131301458346120),(1748,1085469776657326242),(1750,6420241645857945133211),(1751,626464157218677831915835392145),(1752,860288145685758111),(1753,633898144610154054734934966326),(1754,75566903486297736943493277),(1755,9335047910077265846336),(1756,981897982155915292),(1757,990878239617548349),(1758,9445872502354264948909),(1759,711654508870205463),(1760,2028451434957260099604201764700166),(1761,626473529050466815860840693922),(1762,454899300049502253),(1763,869299743725289634),(1764,7674633752018869649544),(1765,125909249466501),(1766,5192923329947888922090038879420584),(1767,10847144917140509089798),(1768,59848580340443732211957862),(1769,8523251547150365376681),(1770,8449478080004202184840),(1771,2535563671855448907461402672087084),(1772,633883637721715633571864240285),(1773,5963243850732498783602193553752070),(1774,8264965591174996852832),(1775,564556275254159242178469855260),(1776,67077793103919),(1777,6789226074075533926550),(1778,5132046384833039917103665514881186),(1779,8302039248048468779060),(1780,490925348289396781),(1781,14905532223640260059189),(1782,9335137992517053178015),(1783,1157557610485874752),(1784,9445872508951536042180),(1785,623989788998452445540986519582),(1786,932332543772033160),(1787,1080989267109011541),(1788,74357793383910846921818278),(1789,114362497957957),(1790,269902967459890680502558244892),(1791,74356059200793093166407842),(1792,9002839869818438942748),(1793,69521130771166710578872454),(1794,1139536614974136489),(1795,9076883578784056729766),(1796,382843355815714836),(1797,77380144848943670346776751),(1798,1139511872942481555),(1799,9335178533710396661980),(1800,9335061406575449776180),(1801,1108012517094113391),(1802,9076883578781238157481),(1803,73751411801025943365296276),(1804,73751264213558706180432020),(1805,109407246106679),(1806,8191210140077953015950),(1807,1013431426018943123),(1808,9334903780586948034588),(1809,67074370428967),(1810,824258248550875200),(1811,132506520756388),(1812,8264843975289668870229),(1813,9335065932723052249140),(1814,127004733988935),(1815,129757741392005),(1816,3136216737647807332357),(1817,135805055565988),(1818,91812912316438),(1819,594281042772498319145079922838),(1820,1153054011597365424),(1821,73753182891143743202107565),(1822,8117553768172308562060),(1823,101166882300067),(1824,72544072604065286315122838),(1825,2028451434957260068077355105665030),(1826,20605184107795874617124120365495451668),(1827,77380587539285585618550941),(1828,596756921153919078720158818454),(1829,307041168638452088749129244700),(1830,307041168638461097597651427356),(1831,626470506403660189539518193826),(1832,1139536613564719249),(1833,348491185552484634634762389217829207687325),(1834,6107619359),(1835,77378373745326615627579551),(1836,633901773675207330947912835234),(1837,103907405889556),(1838,270245118056177705),(1839,132506654990502),(1840,100065222598710),(1841,5071072874953927396989990335668381),(1842,7674638263316420632718),(1843,16948995746240348182452716812709707780),(1844,76473450488728050682052767),(1845,348491185633614273047966974241132099420319),(1846,633901773675301922482066571421),(1847,936862535100989575),(1848,42540367064263657467487033707833057437),(1849,1130507972356915350),(1850,1139512421825306709),(1851,9076838540037124710535),(1852,125359359328352),(1853,4169464099250867585028),(1854,1139543212245663908),(1855,131953610522678),(1856,8523251548799699968166),(1857,42041521170357631362748124162392580246),(1858,131956697989216),(1859,125356406538292),(1860,131953476304948),(1861,238718270792957957),(1862,633898145016036473604085661855),(1863,1139537714687279268),(1864,9445818460258180661423),(1865,1108012517093335102),(1866,5192923329039607952709255940571166),(1867,936857587298918535),(1868,76471568700152851494854813),(1869,9076879075184429351078),(1870,505137873562217585139392815236),(1871,69822476674255792762953875),(1872,114362498449417),(1873,89620667342869),(1875,9445746397716005118097),(1876,74357461319984127910682789),(1877,1026913083816198276),(1878,125355601149982),(1879,126458870366249),(1880,126458870956128),(1881,125354794885148),(1882,125355601133596),(1883,126454306512924),(1884,126455112761372),(1885,16107503719),(1886,131956429095008),(1887,131952670916638),(1888,262474119515961001523477487669),(1889,69823878617752559996780609),(1892,125356539822121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690081,get4 s2690081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ac2628c0b1971 0xbc36989c70212 0x87c26787970bfa 0x24c2017ce751a9a) (w 0x21c43ff410997fa 0x69c2e382a10846 0xa9e2c8868d0402 0xa9c1e9cc4d1cfd)) (q (w 0x39d46a68e471b7a 0x2f340848ebd0aaa 0x3aec06e85911a0e 0x87c55c867d1d12) (w 0x3a4c28043fb805e 0xa9c0d54797876a 0x39d46a6860b0d6a 0x2f340848ebd0aaa))) (q (q (w 0xfec33e8e891a0e 0x164434687971d7e 0x87c75d80dd1572 0x310a153c02f099e) (w 0x1e5c75f82a703aa 0x155426784e90d1a 0x341c5e681091d7a 0x3a2475d80dd0b22)) (q (w 0xbc10f8ab90cfa 0xbc10f8e8907a6 0x3a0c3cb8ebe83ab 0x140c73f80f90d1a) (w 0x133c27484ff062a 0x3aec06e85911a9a 0x87c0ea802f1572 0x75664e8e7e805f)))) (q (q (q (w 0x3e4153c423181d 0xf4e0fd8e49111a 0xfee42685cd109d 0x1d6a35ac935118d) (w 0x1d6e5fe84cf09d2 0xcec438c3a70da1 0x171c2ba86770c2a 0x1404281842301f2)) (q (w 0x7ec26789318d1a 0x31d414486d0938f 0x2dfc63e82dd01c2 0x42443183b1139e) (w 0xa2604885b3099e 0x3b0a18ac315107d 0x271c26783150512 0xa2610f802f041a))) (q (q (w 0x15f435285b30eb5 0xd642924ae5843e 0x180c12b8de7001a 0x1fec58d8bc5136e) (w 0x45c33086770cea 0x39241e98dc30222 0x131472f898d1c56 0x1a340fd8ae50fe2)) (q (w 0xd6614486d3005e 0x20fa1e9cae50511 0x87c1ac83d31902 0x26343fb8e4886b3) (w 0x203c14486d3098a 0xf4e01781fb06b2 0x21341e98c4d10c9 0x1f421acc21f06b2))))) (q (q (q (q (w 0xa2410f8ae5065e 0xcbc3f0428986b2 0xa2610f83590512 0x173446d8ec1118d) (w 0x87c14483fb17fa 0x234c37c88c486b3 0xfec1ac8bfd11a2 0x1d6a1acc21f0512)) (q (w 0xfec10f86a50b9a 0xd661ac857d0512 0x3f43828d2d1b81 0x36744b988f7020a) (w 0xbc10684cf06b2 0x87c14483fb17fa 0x3f41b48dc08513 0x36c47b8d57020a))) (q (q (w 0x2ff433e8595099e 0xf4e2da850086b3 0x1be614485fd06b1 0x6543d847059c22) (w 0xb2c159878f1c8e 0x1c1436986f91972 0xbc10f82891502 0x1a0468b42898c66)) (q (w 0x1c164e3802e8df3 0x377a3adc5cd0f81 0x32c5fa80d50b9a 0x31da4dbc0cb12d2) (w 0x223450584ed036a 0x133c60784231712 0x1a3422586d30d02 0x301c1d3852301f2)))) (q (q (q (w 0xa2419f81fb05c2 0x365c37c49c7805e 0x271c21180cb1712 0x148c34680f9181e) (w 0xbc144833f0d02 0x26ac5898256938f 0x260c0144a0b8d02 0xcc412584cb053e)) (q (w 0x4940cd80f91466 0xacc11d823100be 0x2e5419f8a0b03e6 0x1734409424b8da6) (w 0x149c125429f901e 0x271c4db829f09da 0xcfc22584cf0d4a 0x92e10f802f0512))) (q (q (w 0x189c6638e1b1b65 0x260e2d9824f0566 0xbc4c1897d1415 0x149c5ca824b0afa) (w 0x1b4c14484cf09da 0x327452f497d8896 0x271475149b78aaa 0x282a4e2c0cb035e)) (q (w 0x133c4db8b951306 0x92c01786d30afa 0xa24225897d138a 0x260e64e8ca092fb) (w 0x101a125c97d0496 0x25f60098017001a 0x15443378aa71bca 0x2a0446e8e7d0a86)))))) (q (q (q (q (q (w 0x112c369824b039a 0x92e01786330512 0xcfc50e85d71bbd 0x23765338c3c8513) (w 0x26de33786610d81 0x3f46e08d2d1c85 0xfe44e2c8f7020a 0x140a4e3c4cf09de)) (q (w 0x271c2ce8a2119ba 0xbc46e81fb0d1a 0x133c10f824b09de 0xa845d68ea0938f) (w 0x303c2118575024a 0xb842918c0701f2 0x10244e388fd067e 0xbc26781fb09de))) (q (q (w 0x92c6fb824b11ba 0x1a941898288938f 0x36c47e80d50196 0x92c01789c71bee) (w 0x2dfc63e80b68513 0x2de16b84cf075e 0xebe3e085d70f8d 0x271e3f085d70fcd)) (q (w 0x287640e85d7101d 0xcea572c2a11949 0x1a340fd82d51b62 0x182c07c8e430fbe) (w 0x41408080fd118e 0x202c2e8835911ee 0xfe4111884b119a 0x92c01784cf12e6)))) (q (q (q (w 0x213a111c2890b2a 0x366c2e8870501b6 0x213a111c24b0446 0x23321acc8550ba2) (w 0x2c4e46388558ba2 0x4262d98109043d 0x87c11184cf0629 0x399c30d86d0862b)) (q (w 0x2334017820d0762 0x133c10f824b18fa 0x218c59d80d101c2 0x19f42d983150212) (w 0x42611180910512 0x1438483b11bb5 0x31f405b80d101c2 0xd644778b13099e))) (q (q (w 0x87c11180910212 0x2de125802f041a 0x2ff414485951389 0x1c141ac821f099e) (w 0x1c141ac80db0496 0x1d0421540d18496 0x14044bc80470756 0xdcc29f845511ee)) (q (w 0x311c0db82f705ea 0x1024436886908de 0x1a944b98b3b09da 0x2dc2be824b099e) (w 0x34468385b30122 0x87c14485910cfa 0x2de06885a101b6 0xb74208873b0751))))) (q (q (q (q (w 0x390c013837308de 0x25cc49d8bff09da 0x133c16b8d3d18fa 0x2dc1ac88ef01b6) (w 0x24414485950496 0x369205bc21f01a2 0xbc14480b71196 0x7cc2c9833281a3)) (q (w 0x6d435c86bb1416 0x19f42d685ab1c66 0xe7c19f82e1039a 0x1024277410999a2) (w 0xa2401784cf0212 0x280c0d4421f816e 0x19b417182e50802 0x297c1d0830f117e))) (q (q (w 0x36940e6867d0fea 0x32c63785911c0a 0xbc14480b7193a 0x327447740d181a2) (w 0x92c068821f0353 0x32c63781a8843f 0xbc14480b7043e 0x3392017c24b01a2)) (q (w 0x359c73640b78916 0x1f7c3ce87bf0ab6 0x6a6082850281a3 0x87e2fe80af18b9) (w 0x3622111c6790f95 0x34ba125c5470aae 0x10dc08b828980d6 0x156c61442dd840a)))) (q (q (q (w 0xea61668d4e862b 0x26746ae803715a1 0x14fe2c8855b082e 0x164e1f882b512b1) (w 0x2c6c60b860308cd 0x1a7436189b70d1a 0x19545be461b8d82 0x35141d68ad88d73)) (q (w 0x67c55643ad86d2 0x1eb42ad87668d77 0x1c1600a800b0022 0x22cc3cc83a90f75) (w 0x2b641008d648e77 0x1f1c16683f1138b 0x1a9439d855b16ca 0x2bc2382c3c90e0a))) (q (q (w 0x1eec1cd83f11d32 0x270a39dc3c90f32 0x2bc42c8869f09e6 0x270e33f83f1161e) (w 0x270c1cc83e50051 0x270e2ad85570962 0x2d8401785db0e09 0x200c39d4a5f805e)) (q (w 0x2b461cd85928e77 0xfc2587c7a50f8e 0x2c4e1cd8e6d056e 0x1e142c982cd1389) (w 0x27161e48b0f1626 0x20743d683a90f15 0x271400a800b0022 0x1cec33f85db0792))))))) (q (q (q (q (q (q (w 0x272436043a9805e 0x1ea433f839b0b26 0xea43e687db0f0e 0x62401786bb14be) (w 0x2b421d4c193033a 0x1ebc33f83c90ab6 0x20b441387cf0f1a 0x67c01783a90fda)) (q (w 0xea60c9819d0312 0x1f4c3c88d45151d 0xea442c87f5068e 0x67c0c4819d0326) (w 0x19cc6b48b168753 0x1a343ff83350746 0x181436246bb8696 0xcda4e2c2d1071e))) (q (q (w 0x1b824e4c1b30362 0x209a52fca2f138a 0x14fc55c4a8f833e 0xb441228a5e8a7f) (w 0x156c3fc834b0afa 0x297e01788750cfe 0x10641c7822309f9 0x88e03a80eb02be)) (q (w 0x297c08b81110ed2 0x1fe43ea855b0cfe 0xd2c513879310ea 0x6740c4819f005e) (w 0x297e2ed88b28ff3 0xea43fc802f0daa 0x81421b828895a3 0x2c3e16a833a8513)))) (q (q (q (w 0xe6c36a853f15a1 0x3232568c3a90ff2 0x39ec4e84b1b8916 0x64c5e64b3b8a0e) (w 0xea43fc86d515a2 0xbc29f882c8ff3 0x64c3d7839b0f5e 0x235229fc19f104e)) (q (w 0x14fa46ac34f003a 0xea43fc88270daa 0x176c5a2453f833e 0xea40cf853f104a) (w 0x80458743a98d4a 0xe6456c82f31b8e 0x2ae229fc68d06d2 0x220a3fcc6050c16))) (q (q (w 0x14444184ad18bb6 0x211c288884a96c3 0x2dfe2ec88aa96cb 0x1eec12285551b26) (w 0x21d43ed819105a2 0x2e5634689c91152 0x1a344e480d11d79 0x1fe45004bbb8cfe)) (q (w 0x1b043388673066e 0x19fc3468bef136e 0x1edc42247f98a9a 0xf6c1c785e10552) (w 0xcdc1d382010d9a 0xb5432a81bb066a 0x1fe41b482f305ee 0x35040cd81911776))))) (q (q (q (q (w 0x2e54556868d1392 0x1b4c52f42a98696 0x19bc55443db9152 0x271416287830146) (w 0x57437080eb02d2 0x1dc1d1824502be 0xb442ad86bb149a 0x27243ef879d0f7e)) (q (w 0x1aee33f868d0696 0xbd40d581bd11ad 0x81419b82d50ce6 0x1dc0af80eb0ee6) (w 0x272416882450f4a 0x2f342ed8a4d0d1a 0x21141d98de08d9b 0x1edc3e386550376))) (q (q (w 0xe8c17982f70f8a 0x3afc16886cd06d2 0x64435d854d0da6 0xd2c4e48d410336) (w 0x354456846cd8d1a 0xea415483db0d9a 0x3e4080802f1162 0x9b455480a287b7)) (q (w 0xcdc33986770d8a 0x1fec366c205010e 0xe8c03b815f01d6 0xb443c787b1149a) (w 0x1f440cd81910a9a 0x211c4a188411096 0x3e408089c907b6 0x1a341a5802f0752)))) (q (q (q (w 0x1d40b780a487b7 0x4442aa87671486 0xaa43ed87bb022e 0x1e640c38191098e) (w 0x22c41d488a910ea 0xf6c092806700be 0x61c48b47b7805e 0x1fe63e5838e8f8b)) (q (w 0x1efc6ee855b0445 0x19fc40587df0f3a 0x2ab2422c5110447 0x1f1415488450322) (w 0x22c41a583a90f6e 0xbc1ed812500ce 0x3d44de88968553 0x4c409680bb011a))) (q (q (w 0x1dc0ae815f014a 0x272416840bb8746 0xa5458f47b78d1a 0x45c088876700ea) (w 0x1eec2aa80bb0f6e 0x61c0c884c70fb6 0x22a443a87990da6 0x144435d4295805e)) (q (w 0x57a35dc0670322 0x1aea3e2c07501d6 0x245c0c38191108a 0xd2c1d482a9052a) (w 0xf6c092806700be 0xa5601783a916ca 0x57c07586cd0ec5 0xb4452683a300ee)))))) (q (q (q (q (q (w 0x153433f87ed0d1a 0x59464b80a48553 0xb460ac81658262 0x49403a80eb00be) (w 0x1ebc15480f917c2 0x6442a687cf0f1a 0x209c41881870336 0xbc1d48295105a)) (q (w 0x144443142958696 0xea414a885f0553 0x2340be4295805e 0x225a35dc56d07b7) (w 0x2ae2366c5430aa2 0x211636186090c06 0x14fc00a800b0ecd 0x15a444b8289108a))) (q (q (w 0x1b5c35d86cd1486 0x93416946cd8792 0x22ac33e821f1692 0x179c1f88ccb0bb2) (w 0x63c3dd85550736 0x1f6c1e486cd0f32 0x20b442380f90202 0xbd2366c6d7005e)) (q (w 0x1b340928907042a 0xbc423882d1152 0x32bc04689c2842b 0x164c16685470aae) (w 0x202c33f8a9d07e2 0x1f143c146cd8792 0x1b5475e4845949a 0x14fc3ce86cd122f)))) (q (q (q (w 0x1b363ef884b1016 0x1b044ac82011ce5 0x1efc2ad891707e2 0x1f7c1e486cd031e) (w 0x19fc07c81010a7e 0x212c4058295042a 0x30b4462453f8752 0x241c17a81b7037a)) (q (w 0x854418884b0a7e 0x85428883a9052a 0xeb210ac2950752 0x21a43fa809107ae) (w 0xfbc72c83f4875b 0x153436b83ad0a7f 0xd1c43188b10cfe 0x209441f87f510be))) (q (q (w 0xea40178295042a 0xa561498256842b 0xea61648e4f0ca1 0xeb62a385571b71) (w 0x170a068c80b01a1 0x19bc3488e73140a 0x1a3472486050d8a 0x245e0e78a448d9b)) (q (w 0x240451849bd8b22 0x1b2c1d386150aea 0x1a34498865311f6 0x8544e1c1fb1263) (w 0x15342aa87ba938b 0x225c2b48b68940b 0x101c201888c9463 0x297e5728cde949b))))) (q (q (q (q (w 0x211a54ec5110fb5 0x175c43d4aad8a22 0x59603a816495cb 0x146626a86990a31) (w 0x217a08fcc35023d 0x367c34cc02f0a22 0x23525a4c9c510b2 0x10c17982f5051a)) (q (w 0x241c4e884d711f6 0x24409285030a0e 0x394580404390d2 0x137409887ab02ea) (w 0x26d448a8cd51ac6 0x25542c88e05082e 0x1ecc6a2855b0f8a 0x1fd40ce81930f22))) (q (q (w 0xf5c017885f0cfe 0x10c08087d301f2 0x2c4a46ac69910c6 0x1b542ad83151cd2) (w 0x1fd40c988d50f66 0x1f4c017885f0cfe 0x1a6443180430202 0x8544e2883f1692)) (q (w 0x85616c82f28087 0xe9c2e58677180d 0x274447d84230c2a 0x1a6634685030a0e) (w 0x23ec30a8a890a01 0x338c57048d58da2 0x17a40838c8b0c2a 0x27161d885e9820e)))) (q (q (q (w 0x1c42544c4d718e9 0x31d438484d71a7a 0x23a4130834f03de 0x2e2c5ff8285003a) (w 0xb5c49d8cdb0632 0x23a608383130122 0x33c43fe8da313a1 0x10c580c10715c3)) (q (w 0x29260728a488087 0x2a225a4c4b5112d 0xd7c3fe85030776 0x2a2608383130122) (w 0x12541528dad02f5 0x1242834b65892e 0x2232086c10d0632 0x32625b4c4cd1aee))) (q (q (w 0x394c7368b710886 0x2e562ad868d0cfe 0x19cc3488b7d19e5 0x28b63488a2d0cde) (w 0x337c21186151255 0x133454b492b98e2 0x225423d84fd1932 0x24ac33f855b0d7a)) (q (w 0x1a340fd8a2d172a 0x1444431880b0f7e 0x225602180d30196 0x119c00980170801) (w 0x39b220ec421083a 0x66c06844218402 0x218c43c832f1d7a 0x10c06988950a22)))))))) (q (q (q (q (q (q (q (w 0x66c3cc40d18cfe 0x2252495ca43112b 0x15b42b488970e2e 0xcbc3ed88031256) (w 0x26243fc4717805e 0x37b4518860312c2 0xd2c41685db1166 0x281419787db0e2e)) (q (w 0x22a443a88030f76 0x32c01780d110be 0x2162068c04301a6 0x3444e18717833e) (w 0x6bc1008d928ff3 0x156c55c8c2d1262 0x108244ac717144e 0x1c5c49884218362))) (q (q (w 0x225433f8a270ab6 0x34452080d10ff2 0x44452640d1805e 0x225628886e08ff3) (w 0x2274552492b81a2 0x1e6403984c70176 0x200c50280cb0336 0x34c3dd832f0fb6)) (q (w 0x20b205dc043005e 0x22cc05d889d8bb6 0xbc370892b10ea 0xe8c72440bb81a2) (w 0x2da2366c1fb0d9a 0x377420c84fd1932 0x19fc40586cd01f2 0x1b3601788a90ab6)))) (q (q (q (w 0x1edc14483a31089 0x1efc2ad879d0446 0x1b341a5819b0fbe 0x22a43df832f0fbe) (w 0x18cc6a886d31ab2 0x34c065802f0176 0x346205dc0d10086 0x29243e28aa504d6)) (q (w 0x156c3c984c902be 0x1f52111c19d071e 0x67c11182898312 0x24c40d88201144e) (w 0x1c5c2be86e10196 0xbc06880bb1482 0x40434c40bb8086 0xd0408f8ae281a3))) (q (q (w 0x88e15484ff0d1a 0x14fa154c5111d79 0x1ecc6a283470ab6 0x88c154453f8fea) (w 0x14443df42a98176 0xe6c2ad861a8d9b 0x2ec154867f0d9a 0x88c29f804301a6)) (q (w 0x2ec1eb804301a6 0xf246df42238cfe 0x1702154c1ad0d32 0x13f436586150886) (w 0x199c29fc6710d22 0x1b362ad89b70d82 0x270c33f87b31a8a 0x34c5e6484587ae))))) (q (q (q (q (w 0x26dc29f86c09257 0x1a34495839b0ab6 0x211473f867f0196 0x10c06580d30176) (w 0x24c41008ad88a7f 0x186e3d6867f0c36 0x6243d4819d0e09 0x18cc01787b30c36)) (q (w 0x186c1cd86cc8c37 0x32c33f82230a7e 0x88e05d804301a6 0x225c24d84a10b81) (w 0x56c0af85210902 0x28142f387f3136e 0x1f6a240c7bb0736 0x22a40ce81890e76))) (q (q (w 0x88c42f868d0902 0x10c06980cb005e 0x59c60242238176 0x3443ef41678682) (w 0x202c0fd834102ce 0x1efc1cd855b1d7a 0x32c01788a910c6 0x1b5436b804301a6)) (q (w 0xaa2068c0bb0446 0x1ecc5e681fb0682 0x33146e3416781a6 0x28b408f81ad162e) (w 0xe6c27f81fb0682 0x1f3a08fc68d0ab6 0x62427e878d09ee 0x140c01f84cd033a)))) (q (q (q (w 0x1fb441d81211676 0x19fc06680d70196 0x13dc3f342a98ab6 0x32340c484fd007e) (w 0x27443d284cd0916 0x19fc0ce85030a0e 0x176c090881d0ab6 0x32c2d9811f0552)) (q (w 0xe6c36a80cd01ae 0x1e4427b87d2823f 0x13340ce818909fa 0x48459d8503007e) (w 0x156c08f87f510da 0x32c33f81670736 0x47e36a80cd01ae 0x6b434c83c914e5))) (q (q (w 0x1d9a0b3c1fb0682 0x56c0af8075025a 0x22cc0b3889c835b 0xbc068811f10be) (w 0x2ec11186d50086 0x10c0178aac8087 0x34610f8e868177 0x10c42080bb1a65)) (q (w 0x20fc4e18e888177 0x1fc4571411f8086 0x153406841678daa 0xbc0b38943108e) (w 0x1b042108a2c81a3 0x64c3d8839b0ab6 0x47c36a80d11096 0x211c4a1883f0176)))))) (q (q (q (q (q (w 0x33c2021c02f0086 0x2c0402140bb8092 0x27440868b1a8087 0x35c16b810719e2) (w 0x2ec54440d1819a 0x164a05dc1070ffa 0x41c51e411f8796 0x87e26a850282cf)) (q (w 0x26ea111c4d719f5 0x21ea154c3bb03ca 0x2b4441344218bb2 0x13de04380a48903) (w 0x3a32290c71b16d9 0x1b04361869f0c0a 0x164e2f78a768a7f 0x234a2f3c67d17bd))) (q (q (w 0x17f4057461b8b9a 0x19fc2ad853e815f 0x1126224864e8a7f 0x1b36164834307d9) (w 0x1c161a181c50611 0x1b3473589150ce6 0x1cee1ca82c90686 0x1402224c44909f9)) (q (w 0x156c61547f38cb2 0x1a7420e48458cfe 0x2a4a44eca931be2 0x2bc758492b8d3a) (w 0x2626250864c9287 0x28b62d78d0f09f9 0xe2456c8a8d1c15 0x28f656c8b189463)))) (q (q (q (w 0x113414e84190f45 0x106612284fd0892 0x24c15281f70d69 0x18a40bf87df122a) (w 0x1af43df8603195e 0x106433884dd108a 0x202c51e82450592 0x2bac3ce44198cfe)) (q (w 0x28f40bf87df031e 0x381c35a44499016 0x26dc333878303ea 0xe6c42280eb01ca) (w 0x28f420c84490f7e 0x24f220cc67f1016 0x1ad220cc419072a 0x155c65744499a72))) (q (q (w 0x1e8e44e86bd8a8e 0x38146d48b5b04ad 0x21162fe866f0d3e 0x24f61648b5b15b1) (w 0x2272520c0d317fd 0x10ec2e5489d908a 0x2b6221dc62b0406 0x119c2024a4383e6)) (q (w 0x29de15b8ad894e7 0xa229fc39b0a7d 0x1f0a544c2450572 0x6243e74a978326) (w 0x2c6e0c987b29633 0x1eba59dc0431131 0x2cec01d8b5b8326 0xb3404680289677))))) (q (q (q (q (w 0x2da604680308053 0x2cea5b6c1930f59 0x64c3e04b3b8bb2 0x6243f0853f172b) (w 0x39e459d887b101e 0x373259dce79033e 0x2eee49f8399072a 0x19425e2c5fd0cfe)) (q (w 0x65c3c682cd096e 0xc543d78bc50496 0x92e59d85fd104e 0x156c51881930759) (w 0x1e2c01487cc875b 0x1eb423381970306 0xeb400a800b0022 0x155c2a3855b0732))) (q (q (w 0x1eb40cb878a8053 0x205c00a800b0022 0x1b2c30a864d059a 0x17f40148aa70d22) (w 0xa62ad8a270ab6 0xa20c1c5fd1775 0x60c29385810952 0x2cec33f824b0882)) (q (w 0x2afc18184fc8053 0xa20c1c4170cfe 0xae412b4029833e 0x19fc17689428497) (w 0x212a181cb3b0052 0x2a4c33883030306 0x60e0148b3b0bfa 0x250c4d5862911c9)))) (q (q (q (w 0x17f433f81830d7a 0x60e014880b1676 0x24fc35e82551d61 0x2cec2fe80290306) (w 0x38820c1cab90053 0xe6c5ad425598da 0x64c3e34303904e 0xc0c2ed839b075b)) (q (w 0xa41818ad10052 0x156c08f8d928607 0x1f9c3e387a5023f 0x20740c48193033a) (w 0x47c3c644418cfe 0x64c0ce87cf0f5e 0x47e33f87ed0312 0x47a233c43b0025))) (q (q (w 0x60c01484410bb6 0x2e4c3f8411f8606 0xa408f84808307 0xa60148ebd033e) (w 0xa441386d51571 0x1d8a08fc19f0afa 0x1082181cb1f1586 0x47c2be80290daa)) (q (w 0x17b458b411f9572 0x22c54444418ab6 0x47e0cf811e8a8f 0x17b6365828d0c45) (w 0x3392311c65311f6 0x11e2808503008e 0x1b542fe8c5b10f9 0x1b5441d464d8cfe))))))) (q (q (q (q (q (q (w 0x12c46c448e5904e 0x119c2024943897a 0x13f4552866b09ba 0x3afc35b8a4901da) (w 0xe5464f8dcb179a 0x64c0c485a7136a 0x37420b85910086 0xa433f86d51d76)) (q (w 0x220a233cd4d0afa 0x209c2ed85d50c9a 0x47c2be802908ce 0xbe43d54029833e) (w 0xefc368411f8cf6 0x119e36a8bc685f3 0x193606b80cd0de1 0x1cea095c4b10255))) (q (q (w 0x35c47446b78daa 0x12424585bd191a 0x88c014820d13a2 0x1c3a111c1070a0e) (w 0x105c228470f8e82 0x28c619f89b08e77 0x2a2603680710ee5 0xe5452e86d50d99)) (q (w 0x2db454a87c68d9b 0x1f9c37287a494bb 0x29741cd89750682 0x42c3f146e58682) (w 0x41c11187fc92eb 0x13541e98c6a8447 0x73420b8d4a94bb 0x1b540858e94957f)))) (q (q (q (w 0x21ec40783950d6e 0x2afe014867f157e 0x32845a283951515 0x1a9455f87f510b2) (w 0x2afe2e685b30c66 0x21f440986b712e9 0xd0c555899c92eb 0x220c568c1cd072a)) (q (w 0x2c5e2d985d111ba 0x2c5c43e8ad111b9 0x2b440e68c2c95a3 0x1ff42dc8506962f) (w 0x21f42e6887a8b73 0x88e11183fa9677 0x119c18a84c90f09 0x132424f4b6d8daa))) (q (q (w 0x2db43ea87930596 0x64c0c4819d082e 0xa427f82230bfa 0x88c55f89748447) (w 0x2c6a111c0290cfe 0x2d1465085fd062a 0x18cc352822310b2 0x216435b87d28447)) (q (w 0x10c0c48b010fea 0x67c014867f0446 0x1f0c2e887c68447 0x34606888e8862b) (w 0x2b441ac81070b72 0x88c014820d11de 0x88c580895492eb 0x2c5c0214abf92ea))))) (q (q (q (q (w 0x88c0148975157e 0xd0454a4223833e 0x88c014829f1676 0xccc5218a8a92eb) (w 0x2a041a086d51b8e 0x2bac0d54a438c66 0x289c3ea87930ab6 0x19dc5218189033a)) (q (w 0x36042d386690cde 0x25d42fe8a81082e 0x18cc11180290cfe 0x38943668a2492eb) (w 0x25d435280431462 0x1b360cf80290446 0x19a40a2821b0675 0x32c72d41458cee))) (q (q (w 0x19bc33f8c990d8a 0x370c3208b8092eb 0x15d41188c4f05fa 0x45c02c804d14de) (w 0x301c291868d149a 0xbf60fd833f05c2 0xbf40738e150df1 0x139c19f868d0cfe)) (q (w 0x220c2e8887c85fb 0x1be60c983148c83 0x1b9416385d10f41 0xe6c0c4819d07d6) (w 0x182c6e38193062a 0x88c36688dd0682 0x156c37c46e58052 0x169c2d581b712ea)))) (q (q (q (w 0x105c08483590cfe 0x6d44ce410991ba 0x1b9408446f9835e 0x1b3446e86f90446) (w 0x67c32041098052 0x3a02084c6cd0212 0x220a366c9710786 0x270c01446e595ca)) (q (w 0x10a014c1090446 0x3ac2084cc2d039a 0x28b2111c5110052 0x45c19d4a2d9c76) (w 0x144401486b49463 0x41421485069487 0x29be26b8baa949b 0x2a042a6889d1c1d))) (q (q (w 0x1e8a44ec6d30c66 0x3544164846718aa 0x25d23d1c8790bfa 0x212c0c887bf0ab6) (w 0x169c6a581b7039a 0x23342fe87a3082e 0x1444014867f0ba2 0x231a111c2231486)) (q (w 0x88e01482230a22 0xfaa3d1c3c31475 0x112435e4a3b858e 0x21e46a882c90832) (w 0x10660148e851cf2 0xf5c17e89c510c5 0x39e474280430832 0xbf611180291016)))))) (q (q (q (q (q (w 0xc1633a866b0609 0x21aa20cc2051461 0x11260fd833f0d1a 0x8b217ec51105f9) (w 0x95c5548901052e 0xb9417184011406 0xa475e46bd8cda 0x105c2d385fd0212)) (q (w 0xbf411185910cfe 0x199c6e140298a22 0x88e1b48b2c8213 0x22f217ec0ef1589) (w 0x189456e486b8a1e 0x28c636c858a9203 0xda44d0c9a109d9 0x7941954a438a4e))) (q (q (w 0xcae2f78bc283cb 0x2afe46785111169 0xc62568c6d91add 0x33406b81e515e6) (w 0x197c6da41e585ae 0x199c3368a9e95bb 0x2b541c28a8c962f 0x269a55bcab7150a)) (q (w 0x22b256ac65d0cd2 0x175c4604b2d8ba2 0x2db62ed882e968b 0x21da307c67d0c1d) (w 0x229a5c0c8750052 0xd044b54b938a1e 0x196416d8dc09757 0x2f162ed88c09777)))) (q (q (q (w 0x1e1a1e8c2a107a1 0x1e4a3c3c19b030e 0x1e1e3c387d5030a 0x1b0a5e3c05b0675) (w 0x2f863028bcd8732 0x2fbe423802f1091 0x20b25fac5d51175 0x30a64568c0b8baa)) (q (w 0x1d9a5facbf5105d 0x201c615c029005e 0x30d600a800b0022 0x20b261ecb75105d) (w 0x2b8c2888c4f96fe 0x2b8c6054c558dae 0x302e02188ad0dae 0xe540e98dc707dd))) (q (q (w 0x302a62dcb43067a 0x1b5c62a8c5b0a22 0x302c01488029817 0x2e454d877a9817) (w 0xccc19886670d1e 0xfb440b82d30dd6 0xe5436b81d31b8e 0xa045a1803705c2)) (q (w 0x1a946c2833d13fe 0x2e4a169c33d0622 0x1bae60583118a22 0x2b8a4ffc5d11175) (w 0xbc36b850f100e 0x1a041694a9b8dd6 0x1bac0178a9b100e 0x19f40578a8a85a7))))) (q (q (q (q (w 0x176446088bb1172 0x20bc40385db0baa 0xb4c54d86d7005e 0x225a169c50f0dd6) (w 0x225a375cb73005e 0x1e0254dc4c10a16 0xdfc5204c0b8ba2 0x249471685009483)) (q (w 0x316e37086c298ab 0x248a636c3991229 0xe2463449238792 0x10bc4804c698d3e) (w 0xdf472e49018d16 0x75c5578a4498eb 0x1d9c26d8018955f 0x136e29385310a6e))) (q (q (w 0x217a63bc6df0ca1 0x1d9a63ec861005e 0x16aa645c1170222 0xbcc0db86550656) (w 0x22a2195c37705ee 0x385a646c02f0052 0x171a647c3431422 0x10cc64bc1b1036a)) (q (w 0x2fba663c8070d16 0x38fa5f7c8490052 0x17f42f34cd58592 0x1d6623987588bcf) (w 0x6bc33e85fd0b5d 0x1a040c14cdd836a 0x295a671c7f1072a 0x16a430881b5035e)))) (q (q (q (w 0x6cc5cc830c94af 0x295a672c1af0022 0x295e0da81af048e 0x2d7a677c4630d45) (w 0x14c45074cf3876e 0xc3407683a499f7 0x6bc0d982470306 0x28720c1c7f104a6)) (q (w 0x17bc094424794ae 0x1744559881284a7 0x6a250ec1b50362 0x33429e86ed09aa) (w 0x1d7406b80db01a6 0x19746fc8c968353 0x18cc2e882471026 0x30ac12681b50362))) (q (q (w 0x6d600880150016 0x1ab2123c0db11d1 0x9362f7874f1b76 0x440da8a1d0ef5) (w 0x302a0dac0150016 0x269c5ab474f8d16 0x287629386ae9027 0x101c2e885c70f01)) (q (w 0x18ba52bc1b50806 0x340e2e385c1053a 0x118420184070c66 0x1d3e605874f036a) (w 0x204a605c08b14e9 0x2d5a409c6330bae 0x341e2eb88130d0a 0x269a609c6831825))))))))) (q (q (q (q (q (q (q (q (w 0x304c2eb8b571856 0x2dcc20084070c66 0x117423084650e9e 0xb5c64d4c13836a) (w 0x295c6e881e30efe 0x18cc5ab8ad50ba2 0x176c3b184030802 0x1d3c60986eb16e6)) (q (w 0x6d4230845d08ca 0x101c344881294af 0x11943a786eb0802 0x16540da846108ba) (w 0x1a2660982ed14ae 0x10042038c2b1a0d 0x1184232874f16e6 0x1a243fd81b508ba))) (q (q (w 0x204e3438bd88d13 0x114252bc4bd08a1 0x18644924ad5805a 0x304e066800497b3) (w 0x385a64dc06b09ed 0x95a619c30b1866 0x2e9a683cd3b05ce 0x15240064d0f9cee)) (q (w 0x16444444d178ab2 0x25c41738dd29a33 0x55a696c34103f6 0xbda6a0c0b9017e) (w 0x11426a4c0d306fe 0x353e264843700d6 0x23626abc5d511c1 0x1a4c5e94d598bb2)))) (q (q (q (w 0x35763038e3897a7 0x159622d84630ac9 0x2d9e5b3842d0019 0x24843fd89b91405) (w 0x22fc669868b1c0a 0x3a241ac867d0b22 0x11d46af492191fa 0x25a4dcc51b092a)) (q (w 0x12dc6af40978546 0x2ea2151c64f08ee 0x18a46af80790986 0x4543fd42a38546) (w 0x17544114477823a 0x2ac2501c84f0987 0xd641648cd3990a 0x13fc5f788571406))) (q (q (w 0x280c36c83589407 0x29d41008a909407 0xedc1dd83809523 0xe5c31389ee9acb) (w 0x4c40bd439794ea 0x2dec53a82a30116 0x1e3a151c7f1059a 0x1ec415189ef833a)) (q (w 0xadc53a42a38326 0x27626b3c9db150a 0x27662e085c300b6 0x2a8e4928aa30a01) (w 0x205a6b4c4bb1795 0x55a40bc2b715b2 0x17fc62c4d6f825e 0x46c34785089aef))))) (q (q (q (q (w 0x25e25280969b0b 0x364e5f784af1241 0x248426481970f1d 0x357c2a587b117de) (w 0x364c715884b08ea 0xfac605817a9b27 0x302e16383c90682 0x1fc424884c90db5)) (q (w 0x185431a89dc9b47 0xf84094892d0bde 0x196471a43e1874e 0x32c01b84ed045a) (w 0x29d46a0815701ea 0x27404f808b01f2 0x368c1f0817b02f2 0x1fc41638c0b107e))) (q (q (w 0x67c42081890fa2 0x157c28f819d0f1e 0x211c4dc856308ea 0x212c6c988570a4e) (w 0x2742648e88813b 0x161c425819d0f1e 0x15042568d5e813b 0x160204ec09d08ea)) (q (w 0x27442585270952 0x27e1d88d64813b 0x4a21f0c60118b1 0x5f22a0c4eb0b32) (w 0x3fc3ca45638932 0x2b6454540ff877a 0x18ec36047958daa 0x143c425463b8d8a)))) (q (q (q (w 0x2fbc4eec19f1373 0x15bc48a82a29817 0x18546af8b150fa2 0x26343278603107e) (w 0x1fc456c84670752 0x1b5469c868b1712 0x2104164850f1096 0x10cc4908e871816)) (q (w 0x27ba151c3fb17de 0x143c42582a30992 0x357a151cbef1242 0x1944629809d1256) (w 0x1b5440b87951ad2 0x248415185fd0fe2 0xed4368409d97de 0x248465c8d328753))) (q (q (w 0x27442082a317de 0x17542c8884e9257 0x2fba4c6c8231aea 0xb2c3c781a11372) (w 0x274420892b131a 0x2484151867d0bfa 0x1b5440b409d97de 0xa8e01287388343)) (q (w 0x10cc2c8829d0b8d 0xa76316862f0d16 0x2c7a316c9051a39 0x1d46fa481795e2) (w 0x1324620492180de 0x199448a8e629257 0x31cc51e86050cbe 0x1b3a4c6c38f0daa)))))) (q (q (q (q (q (w 0x45419b45ed8bda 0x1cea4dcc68f05d2 0x13f258ac06d0862 0x1a0c20b84df01ca) (w 0x2bee09c8afa97df 0x1a6c4a283790781 0x1a4c3678925051a 0x28621bcc7210e5e)) (q (w 0x152471e4c0b8a92 0x31ce04380a69883 0xad45788a75140d 0x3476150862e940f) (w 0x1d9a609c0d71825 0xae05c802b009a 0xa561aa82690529 0x34826afc4bd1935))) (q (q (w 0x5d2690caf1078a 0xb9c097833b012a 0x35a606987bc9acb 0xa346804d759092) (w 0x31ac47985ed0d36 0x10dc69b4c6b8d26 0x305c6b54d018d1a 0x13f423e86110a3a)) (q (w 0x39c27d85a703a6 0x1a3420b8c2d09be 0x34046e5876d0d0a 0x176c41e4d938b22) (w 0x18046688da391d6 0x16440e985a904ee 0x13944cf4dab8d0a 0x305c5b88d6b04ae)))) (q (q (q (w 0x267e34688210c22 0xc2c18f8d1d0b85 0x36b6170868d018e 0x36b417d83550ffd) (w 0x19ec27180bd0186 0x1bca3ffc2e10d1a 0x1bce170830b064a 0x170c37983011d3d)) (q (w 0xd6c1b083650c5e 0x1a3412b87ff0ce2 0x19ec061833a86cb 0x8040d386a30542) (w 0x17fc2d68365049e 0x267c22d845f0826 0x1a14170868d1042 0x34046e5876d1b26))) (q (q (w 0xcea1b2cdab0b22 0x1a3410081a70542 0x5c56b8dac834f 0x222419d849d06aa) (w 0x1a1417085910d1a 0x2f427184df0ce2 0xc2a317c4e50186 0x1ffe1708355063e)) (q (w 0x11ec3088c17002d 0xbec23dc5ad0b52 0x1a340638acb071a 0x19c412486850b22) (w 0x139406184e309be 0x1ffc31785c2818f 0x164434680bd018e 0x2b5c00b40c78d0a))))) (q (q (q (q (w 0x22242e1849d14fa 0xb84063867b0d42 0x93c342868d0b22 0x2b2c180847a85f7) (w 0xd8417d86f30172 0xd8c34f835b0d42 0x1a3412480c70cf6 0x31e34282e10b22)) (q (w 0x19ec67784431a05 0x9dc300830f017a 0x74c64f85ad0b52 0x1644346820104ae) (w 0x31c00a868505c2 0x16a43008d1c85f7 0xcec19b82570602 0x1a1417080b9034e))) (q (q (w 0x222424e80c7002a 0x1a342c882fb0b86 0x16a413b830e8603 0x5a1b1c68503a6) (w 0x269a23dc9b50d3a 0x11ec351845f0886 0x381c0d380c30cf6 0x1274180836304ae)) (q (w 0x31c17d88890b86 0xb842c8868d002a 0x81423040c78d0a 0x372c53d85c71a06) (w 0x31c17085910d1a 0xc062c88d0085f7 0xc043b38e750ef5 0x16446e5833f018e)))) (q (q (q (w 0x6d42f3881c8887 0x10042d3447b835e 0x372c17d83010bfa 0x1a142c8847b0886) (w 0x372c20142fb818e 0x170c2e081b1040a 0x110e06385910d1a 0x16b401c8d010801)) (q (w 0xb842c881d306c6 0x1db21b1c0c70d0a 0x18540638301124a 0x16446e582fb0886) (w 0xc063428bda85f7 0x110e2d68a450801 0x1704102840303ae 0x31c34285910b86))) (q (q (w 0x11ee34682fb0df2 0x75c317c6890ee5 0x29f2221c6850886 0x8144448059034e) (w 0x31c17085910886 0x69e23d82fb0df2 0x169c2fe892506c9 0x11ec30a81a7082e)) (q (w 0x69e342859105f6 0xbee346843d1a6d 0x341c686250c21 0x2c9c20f830f0b52) (w 0x1a142c884010072 0x1e0c26d81288073 0x1dcc2fe876d0a1e 0x169c0eb85ef0e9e))))))) (q (q (q (q (q (q (w 0x95c4f980390b5a 0x170464b820106c6 0x1a14170868d0b8e 0x16440d382fb018e) (w 0x207201cc1a70866 0x15a40bb41a7836a 0x155c36243638262 0xe36346841886cb)) (q (w 0x371c50881d31615 0x61c3d444198d0a 0x110e08e8abc883f 0x11ee07180e90c5d) (w 0x136e416802f105d 0x29b22abcc670905 0x1a8a379c8b313be 0x1a523a7ca7d049e))) (q (q (w 0xf823b9c4d10a5a 0x37f21f0c683082e 0x1aac35787ff869e 0x339c28182850ca6) (w 0x373a1afc10706be 0x34c2387c42b0e1e 0x2f3240ec3950dae 0x117c2b9460d8c1a)) (q (w 0xb94344457388b6 0xc1c34281d70616 0x6d60da8a80933f 0xc62536c68317f5) (w 0x321a53dc3171b9e 0xa344924a7d8682 0x4bc0bd4a8191e6 0x2c2e50380aa9597)))) (q (q (q (w 0x3725e6ccdd034d 0x33540d340dd9d76 0x2fee3438ce497b7 0x2bea4a5c6871295) (w 0xf1c5d54afb85d6 0x26d633e89b49757 0x3052382c3910e09 0x3bc5574c158aaa)) (q (w 0x248e08d8922955f 0x2e0a634c3c518d1 0x1a3c5ae4b838cbe 0x302e26e8c0a96bb) (w 0x10621b2c67f06c9 0xb4c6f94419878e 0x2a2e36a8a8a990f 0x2ba422c1b51089))) (q (q (w 0x1b5451e40af8cfa 0x14fe36a853e947b 0x1ffa54dc4b51535 0x12438747ff8bbe) (w 0x14862f085208e1f 0x158a55bc6d9156d 0x1b5449e4563892a 0x2c4e36a8b12927b)) (q (w 0x47a24cc49916c9 0x1a0c516411f8d0a 0x1af60d986bc945b 0x1f821bccb4d06f1) (w 0x325e3f18b658b9a 0x327e47085cd11b1 0xf0c6e3893917d5 0x11265ed81fb0892))))) (q (q (q (q (w 0x25ca5f5c5db11d5 0x1b40658bad1bf6 0x19842e34bad8c5e 0xe145d68c33126e) (w 0x26044b88575055e 0x375446e843703fa 0xd0c0d3862f00da 0x41c57a831a870b)) (q (w 0x7dc50883070432 0x11244aa81a703c6 0x271a10cc34311ba 0x23d453183af129e) (w 0x269446e844912aa 0xd0c0d3802f17a2 0xeba18dc385001e 0x25c601789a514c6))) (q (q (w 0x23ba4e3c5d111c1 0x8ac5d581f71716 0x1c1449c825700be 0x1a140e6881f1baa) (w 0x32c05c80e312e2 0x69c1c282e50636 0x11ec10c431b8686 0x1c41178dd512e2)) (q (w 0xd0c18d80070396 0x32fc3174219834e 0x318454180b907c6 0x23a44aa81fb0d1a) (w 0x237447e85b30af2 0xc6e0d380cb041a 0x12e441c82a708a1 0x38bc20889a90e7a)))) (q (q (q (w 0x1024017801b00e2 0x303a153c59507f2 0x13b423781251a3e 0x1f9a1c2c973099e) (w 0x39046c187e30ba2 0x122c1bc43e3834e 0x14b434986cb0a02 0xf8c41f886f1b82)) (q (w 0xe1408381050202 0xa9c07a80ad0172 0x133c276846f07f2 0xc6c2ca80cb12e6) (w 0x86427480f3005e 0x178c5f38868815b 0x11bc02340f38bca 0x3cc065897309da))) (q (q (w 0x2f6443640f3899e 0xbc437852d01e6 0x16cc26780cb09da 0x2b41a08c9d11de) (w 0x327443740ad8432 0x3aa423f40f3805e 0x72432e8689086e 0x56c2d585a7025a)) (q (w 0x370432a8369049a 0x41407e81671c86 0x165401e859111ee 0x1ecc41f88ef10da) (w 0x69c0178c9d12aa 0x149c2048091015a 0x8640798a6109de 0x215a0b3c4cf09da)))))) (q (q (q (q (q (w 0x32746c6424d81b6 0x301a0b3c21902ce 0x297c68084030182 0x16446388e4103f6) (w 0x36c1ac42a7834e 0x175c6ce803d054e 0xf8a18dc3411b36 0x23dc1a080f90202)) (q (w 0x174456d88e0870b 0xd641c286f3062a 0xe16267802f09d2 0x59c1c28341054d) (w 0xf740ad42a78432 0x2fc0608c071506 0x25940fd83af0c5e 0x269446e8a610af2))) (q (q (w 0x149c1a081a7054e 0x2b40b3831b09da 0x2fe267802f0432 0x304469681c71b8d) (w 0x2fc038803d11ba 0x69c01781670682 0x84c474403d815a 0x36c16b83191276)) (q (w 0xf40ea40ad820e 0x2fc3468aa2817f 0x2ae406e8da30b22 0xf6267802f007a) (w 0x36c05fc8cb0655 0xe44e28e7e8183 0xbc6d180c11d12 0xf42408ab901ba)))) (q (q (q (w 0x7564e388ea82cf 0x26940ea803901e5 0xb5471b4219805e 0x41407e8e43054f) (w 0x31c4211850501f2 0x9340c380f30fd2 0x7542ca821910ae 0x133c44288a3134a)) (q (w 0xa9c3ea4219805e 0x3f408088591c86 0x23dc05680f9020a 0x16545fe84cf017e) (w 0x59c10c80db0b66 0x30432040ad807a 0xf40b38219015a 0x2eec08288f6815b))) (q (q (w 0xbdc17989730b3a 0x2b4372837701b6 0xf40b3821917fa 0x41c2918954815b) (w 0x23f447b88dd01f2 0x11ea05fc0ad02ce 0xcfc6378a131b32 0xd6447781cd19a2)) (q (w 0x3312153c1a7062a 0x13ac30880cb0a4e 0x102420987b312e6 0x7346d280390b52) (w 0xa9c2c884cf0d0a 0xf410c8a63020e 0x2fc0b380ad005e 0xba445f862e862b))))) (q (q (q (q (w 0x1f446808e370cca 0xa9c2c88315107e 0x23dc07c81070202 0xf40b3821914c6) (w 0xc3a01ec0bf015a 0xbc4b980cb0446 0x22144e2886e815b 0x303c21384eb1a8e)) (q (w 0xd0c04884cf005e 0x364067830d1072 0x17743ab876f0196 0x16cc2ca8633041a) (w 0x1af405680390122 0x16446e5803d0602 0x1a140e68da50812 0x2b66d2840912e6))) (q (q (w 0x16845048c5510dd 0x28aa05fc4cf005e 0x88422840cf899e 0x102436c82c9196a) (w 0x29644b988590f66 0x1314017886f0182 0x33c0fb81b101b6 0x23a401e80ad0b42)) (q (w 0x83405685a101b6 0x9c20840c18b66 0x21bc349897304a2 0x36c06080bf048e) (w 0x1dac39b802f0b42 0xf4319820d0bba 0x2fe05685b30b2a 0xe9c07c8b0f0cb5)))) (q (q (q (w 0x133c349892d181e 0x360472487e88183 0x303c20480f90202 0x31c421181fb12e6) (w 0x304126802f1042 0x1a3466f84230c2a 0x2b405f8c7103f6 0x8342ee876b07fe)) (q (w 0x165401e8633005e 0x33c68c40ad8b66 0x17fc2ab8e26817f 0x4046b287e88183) (w 0x19c0c78ced0f92 0x371c01787a70d1a 0xb0c1668a8d01f2 0x131436c865111ee))) (q (q (w 0xbc42b81b1007a 0x15a450c882a819f 0x197c3318d6b05ee 0x16ac2d380c1036e) (w 0x25cc27684090a4e 0x22143cb824d0fd2 0x305c26284cf019e 0x2fc01e85910d1a)) (q (w 0xe442b80ad107a 0x1fdc3db40cf805e 0x22141a5832f0fd2 0x4dc3d14167805e) (w 0x140209bc6a114ea 0x6ec5dd8739084e 0xd9c1b482f705e6 0xbc45188e70b2a)))))))) (q (q (q (q (q (q (w 0x13b423786a10a2a 0x1fa210cc4cf09de 0x1f2410c813b02fe 0x59c1268dc7026e) (w 0xe442b80ad107a 0x305c01785ff1ad6 0x180412b82e70d1a 0x164401e8b71019e)) (q (w 0xa8a056c0bf0362 0x2fe27584ed166a 0x133c3468aa30159 0x17bc62c40ad8b22) (w 0x4de2098d76819f 0x25ca056c0ad01e5 0x2ce00180b30e72 0x16cc023cb4d008d))) (q (q (w 0x133c5c7869304a2 0x33f41328c6a8277 0x2e3c09d8457187e 0xf431984cf015a) (w 0x2ed45bb40ad8b66 0x114c2968c3f19fa 0x15a42c5413b899e 0x17543f141678a8a)) (q (w 0xf4c49242198f9e 0x321c0bf87c88443 0x18cc4428def1506 0x932111c02f1042) (w 0x3912123c0cb18de 0x64452e824711da 0xf4267857d0446 0x175441e88a311ce)))) (q (q (q (w 0x3cc01780ad11c2 0x180415f8bf0815b 0x2e3c1108046848f 0x133c349813b04a2) (w 0x2b42ca803d0c66 0x1f0c5418982815b 0xbc64f829f14c6 0x2b444c803d0db2)) (q (w 0x35e40bf87e08547 0x327c14f8a5907f6 0xf40568899005e 0xc5a153c2a30b9a) (w 0x41c16b88ff13ae 0x2a0c6b98ca1109a 0xa8c2e682a70f82 0xa7c01e86d90592))) (q (q (w 0x3a82151c0ad1132 0x108c4b981250812 0x34f422c42a7981e 0x3f408388391a4e) (w 0x17941208bc3020a 0x90641c84590bbe 0x66c51982cb093d 0x13fc06c89730812)) (q (w 0x2cec44c803d098a 0x23dc0808c970546 0x16645bb4315815a 0x4ee2968cfd0276) (w 0xc545e98b8f0481 0x4ec3eb84cf11ee 0x2b464f82a31676 0x90601e8633005e))))) (q (q (q (q (w 0x20f205fc541017d 0x15ea151c8d90bb2 0xe5c51883f1122a 0x194423e860708be) (w 0x298c11180f2862b 0x24b443740f3807a 0x362c66583a70bd2 0x24943e4422384ee)) (q (w 0x13fc1118613062a 0x131432880ad005e 0xf5c07982411a72 0x1b641648ab10c2a) (w 0x315441040f3807a 0x133c01780f30362 0x94402340f38482 0xa8c09d8693171e))) (q (q (w 0x133c01780f30363 0x16cc056803d0c66 0xdb416f40f38482 0x88e34989991786) (w 0x97c1318d1506a5 0x2cc11186a90bf6 0x1c840d287710cb6 0x234c64e8d470e26)) (q (w 0x1a4c12880bf10f6 0x2ce267813b171e 0x18cc267802f0361 0x9042d980ad007a) (w 0x198419f8e18834b 0x6c6346888d1712 0x4ec5c785f7008d 0x16cc01e8633099e)))) (q (q (q (w 0x6c412640478482 0xeac4bc42238196 0x1bb442b82591442 0x3f408285231c92) (w 0xa9c207859d01f2 0x228c473882112e6 0x21bc0fd832f0fd2 0x1fe207ec02f138a)) (q (w 0x88c3a98523086e 0x1f2407e80cb049a 0xcbc43787e90322 0x11c4108885138a) (w 0x90401e84c5005e 0x2ca023c1a501e6 0x3cc02388d91126 0x2b401e8633005e))) (q (q (w 0x18ba01ec2410b66 0x1df42f64047801a 0x98c4d740ad9a86 0x1aba059c37d1332) (w 0xbc45540fd8a62 0x15541d0815e834b 0xcf46e383328447 0x21d401e88768483)) (q (w 0xa9e1bf8910849b 0xc5a16fc41b0b59 0x357a18dc351069e 0x1dc0ae435180f2) (w 0xd4e1e5891514ea 0x19603280d90249 0x22b21b3c4cb1741 0x219a1b6c02f0052)))))) (q (q (q (q (q (w 0x1d411143858d1e 0xebe57e862f08f6 0x143c1b6c36d1175 0xf76244892487a7) (w 0x317a1f1cd7f04ad 0xb9c1f143f9823a 0xd0c51d43e38cee 0x55c14a817a87ff)) (q (w 0x20b2213ca53025a 0x2282229c83d0052 0x149222bc2e1067e 0x8aa23fc1310a8a) (w 0xd0c0e6881f1272 0x12e60ce87a68903 0x157a282c5bd13a1 0x148e0ae81770a36))) (q (q (w 0x112a2a0c0710be1 0x73c119444b807a 0x104e2098a568aaf 0x8222afc36917c9) (w 0x5f2104c5bf1d2e 0x2c0446145738ae6 0xe4286857990de 0xf84616806f03b2)) (q (w 0x17544708da30546 0x64c3e44599907a 0x204c2dfc5490b43 0x178e20b8821174a) (w 0x76401b85bf0f55 0x10bc6b584dd0bc6 0x353c2cc8abf08a2 0x30b420b83e1026e)))) (q (q (q (w 0x238415184e90d06 0x20f46d184c90baa 0x14246c28d0e8b33 0x1386270868b0ade) (w 0xea444282cd0151 0x35ac27087e914b6 0x2ad421984c90826 0x307430a85911202)) (q (w 0x2884300885a8753 0x19543488a75081a 0x1b2c44287c90fd2 0x11340cf81930312) (w 0x31c59f82e910ae 0x1ac0378ba70eda 0x185431388cf0752 0x10cc60e868b0a1e))) (q (q (w 0x166445a844b1186 0x23842c88da31042 0x31e151883d0baa 0x144446742a38972) (w 0xa8e22588b50546 0x230c287819d119d 0x31e06387a70546 0x2642151c5490f55)) (q (w 0x225401d43a985c2 0x104e0fd86cc881b 0x18cc4f782c71d11 0x1666293812889c3) (w 0x92a2dfc1ff04ad 0x1ffc357424b858a 0x208a2f1c6930252 0x1c3409181f1042e))))) (q (q (q (w 0x1cb4283803f0f72 0x2c443fd825d04c2 0xde43e283810782 0x210c4288369069e) (w 0x258c47988410626 0x85a12ec7b10fa2 0x1c34131825f03e2 0xf04395872d0e22)) (q (w 0x97e3418bde83e3 0x208c10b81b71d0e 0x1d542ec85fa842f 0x78c49843818e3e) (w 0x8dc1c082ad042e 0x141c082812303e2 0x17bc4928b110c32 0x14c4423825d1332))) (q (w 0x178c293852b0a6a 0x6743c78a8111e6 0x67c0c485b30326 0x10c42b88510626) (w 0x1239046 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,16980287575),(21,954846144130785364),(23,16979255381),(24,8154397711225463095432),(28,127008962437301),(29,1153060607123431581),(30,15100207189),(33,139103724535895),(35,8855419053362740609158),(41,4503172833692137689321152485499015),(49,22541464928263),(50,46731995824133),(66,9961593115210722435078),(72,1491011),(74,113260906021007),(75,131402243891334),(78,16980017204),(79,32038858784290777862602780),(86,123314566148802327588995138),(87,76473450461726243993059496),(88,10404224882845128286229),(89,68723168157741),(91,33551602663466231138934790),(93,459414994438914052),(95,37782326469237425478156364),(96,596756318056230483889422237864),(98,67074706038837),(99,16912810108),(103,1099005318040944749),(104,459414994439020584),(110,16108011688),(121,123708010848341),(123,123160269340830),(126,563017030140862524),(127,450591),(132,76473819441644813566705826),(133,5838921759),(134,47832447205383),(143,5071211536631588105249930264092837),(145,571983613147677580893128089652),(148,8389492828),(149,932341890560434312),(153,67),(154,9224371956933029240979),(155,1099010815733571789),(157,563011532180086869),(158,981889732597473426),(159,66498963570875804693971084),(162,8375677594009993519254),(178,557121078272726585324201902213),(179,9445746396065931976861),(193,76171329606201894363226164),(197,86871888756833),(208,9335137994714264248482),(210,1139536064278200407),(211,1966243),(212,1002760449472315026431912878101),(213,5132068668962635871980456785469597),(214,4462655056205404788154478449705044),(216,596756921707370948774153396372),(218,16980418723),(225,10773348923201055662084),(232,828761848849604741),(234,138554573111420),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(242,8052379075887457752606388582162453),(246,17614360195764928077450771906454241284),(247,10847144907794660253702),(259,819750800968704134),(260,72241804161104485893341351),(261,1035927981531652230),(263,19647332235249081842548777),(266,32989308690452),(268,126455112777758),(271,6107619350),(272,68726389661778),(273,9335065910729531097228),(282,9445818463007295275182),(285,1139543211977056432),(287,1139543210634780829),(288,609124836751527081486377599138),(289,307041168638452088749129302044),(291,9445818459158669009065),(293,1085469776657268881),(294,1013427578131185728),(296,563017029469773901),(297,15905824860),(298,1139514613868953628),(299,102266259734690),(303,1062976521022120100),(316,2150098845719558045365482201071620),(319,3691388975),(320,1139516820879220884),(321,67074571862063),(323,30239925592079),(324,105563720261696),(325,1035923583082487951),(330,105016045478050),(334,1080995317578129614),(335,15436906659),(337,8449595191189451284628),(339,68723033915421),(340,30240126918697),(359,97311141625911),(360,37388999905275950695666966307821125765),(361,139103321989303),(366,1040432129908023431),(367,1099004218327728261),(380,7382360095),(381,1040455773166428295),(382,8449568153646822473861),(384,1085493419445756077),(385,515036255277603405470345863208),(386,127007754363015),(387,846777897163456660),(392,15100198996),(394,191584963946578324233292074057330700749806616578375837),(397,33539064520726),(405,8449491560009778503700),(407,5839003679),(408,855785096552431766),(412,9076653869361651949718),(424,923325345322639495),(425,544751955003749633531688730769),(428,131956831846452),(431,309517049750157614316113002524),(433,8302021208909404094606),(434,9335178530960543686844),(435,8892344049661161619596),(438,139103657705574),(444,309512213530320783239559954462),(450,1112515566226948150),(454,8523251546600273862791),(455,1139514621251829917),(459,42540407629094350968089294227811614877),(468,7932928714644005372054),(469,1819512527936544812),(470,131951865233505),(471,5132043908952739868304146605154438),(488,1076465876877131958),(489,139103657795686),(493,8191286718314182787217),(494,8389271631),(496,1085494519158972589),(497,604187585401330398467301122210),(507,80273342496835),(508,7932955736241568268423),(509,126459139489844),(511,7121298999747328417937),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(518,9335133482318476779677),(520,1459221259950268420),(521,8523265057949247414408),(524,8449478085502700003490),(526,1031444175731146949),(527,86871888109596),(528,125357210992681),(531,549698878387688027940367483020),(533,1468229558850871302),(541,9076838540037728886919),(543,1035945575865442438),(544,626473226597592426628607352980),(545,8523364137141049639047),(548,8523265057949247512745),(549,712789),(553,756672912958324776),(555,9002835366219214913669),(556,15053020595190753755202),(558,923326993851793540),(560,932334193106534532),(562,986377388634980484),(563,9335137998563561709737),(571,7932924209393097015348),(573,1080963426908545158),(575,75566165760667020611018909),(576,8449478080004202217634),(579,88255274563518880117227524),(582,495443793135919174),(583,77380144655278989490192553),(584,77378373727300121617735825),(588,4239536171769933726358021562687645),(591,569517103277352646072947957905),(597,1513271053555212304),(604,138548129792097),(609,98967321632820),(620,14351972260597132320786),(621,1139528367697362984),(624,7121253957699176767540),(627,959367338091946117),(635,7674561686727914750087),(637,75566940623001156706558099),(642,463918595140018198),(652,50583642497050),(656,33854018585804027250196524),(657,343041848540563921151085769570711130718348),(671,76473450380641657678979229),(672,828759100070633605),(675,72845455396146612872118417),(683,8449437544858776567941),(687,58337681396924563942678589),(689,941366134325895318),(690,1135030266232430748),(691,14315177864286972772396),(697,67707742028225169358766222),(698,130857387475110),(700,1135034114053161084),(711,213861857525859),(713,9003042556540749717573),(715,37782953708079925550268453),(716,14832083052),(720,138548935098465),(725,129757741613220),(728,131401304367238),(732,56630687752214),(735,6863013048720970498183),(738,68725181653069),(740,633893913775676830700539207837),(743,1026943867255783465),(753,37782326352131738525089820),(755,1139543212379906212),(757,2515281253486273311526558770700316),(758,1648384541343924302),(763,68726255427661),(765,13429734148748914294828),(774,9445872497405053116589),(775,9335156015163040694444),(776,1135039063399170220),(777,1135037413527748780),(781,15301697639),(785,1648379043114541134),(790,495431697299857430),(791,131951194325124),(792,131407076245678),(797,76473782561672966346342588),(800,131956831944768),(804,1153054011597119655),(806,1842008535035191302),(836,80273342496881),(842,563000537063768090),(843,68726724976693),(844,8523224525001703743510),(845,499771),(849,138555311210682),(851,9076667383459068944534),(856,68726725247036),(857,563000534513369133),(858,126459139850336),(859,626471413245598849251845357727),(860,1957939),(861,8301967182756440096913),(865,1153060608667254972),(867,46733271146546),(881,1751936540138848260),(882,131956697727040),(883,1751958533056086060),(884,1787965337157812228),(885,9335034403677772824780),(886,1823994134176776196),(887,3318039),(888,1842008532686258180),(890,3318031),(891,1153060608666992819),(892,15369674915),(893,3318043),(895,3318049),(897,3252517),(899,3186983),(901,3252519),(903,3763487110844574400551),(904,1769972931565568044),(906,1783483730447679532),(907,105565330874422),(908,1819512527466643500),(909,1842030525603495980),(915,96113698124812397570342942),(916,3187007),(920,3350847),(921,5839044629),(924,32040223973969267557703684),(925,1031441426616467592),(927,3252551),(928,3318087),(930,14942268070955837972498),(931,2271904730338006202848682145497134),(932,14610298737421724516418),(933,14647120165776485146642),(934,224307217989731),(935,9298289548613520146631),(939,3252585),(940,2211045119104011747347490360803356),(941,125354795393052),(942,3318109),(944,80273342496875),(945,756685010740740136),(946,1026900988382969956),(947,954843394345042004),(948,864771401797632064),(950,1134987379439861884),(953,68725584338970),(957,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(961,1008886589873487968),(963,12886196368),(964,8523220018653901873302),(965,657604719426961424),(970,9335137994714264223906),(977,9224241334949502181530),(981,1031445275242807444),(987,8523224525002106986646),(988,869295344739147911),(994,8117526762517462917253),(997,8523224525002509770911),(1004,711649014467035166),(1013,5192923329041194566371423450169506),(1015,8449437548707872874653),(1017,5839044659),(1021,810728206269186100),(1022,47832447107094),(1023,32945590051500394952376348),(1024,9445872508951535780027),(1026,7932928714643804070023),(1028,1108017464158240809),(1030,68009752131199995640766599),(1032,9335178533710127866013),(1033,8117553797861740028052),(1034,9261364524271848161428),(1035,62871263900931770641686661),(1036,9445818439364641202338),(1037,63475505413779753958277267),(1038,76472859994754359898685599),(1039,1031430430090764457),(1058,77380587638373577205080233),(1065,90713400713236),(1066,131956428562528),(1069,129757741613093),(1070,2150098844208105591415721020260358),(1077,15100371030),(1080,1564782),(1081,604183654732200676539210301577),(1088,68723436593188),(1092,1040455772025577638),(1096,9445818464106740195533),(1099,981901280825409620),(1100,15436906664),(1101,1085497266528452733),(1102,9335137994716412027049),(1106,64382089111547529435299997),(1112,47831507435527),(1130,9076838540034976702526),(1134,16108011748),(1138,9482765956958927716392),(1140,3763527634444456624148),(1144,6936804533563372576901),(1145,1024062),(1146,8389058591),(1147,5839167510),(1148,563009333223923780),(1149,679998),(1151,46733271162933),(1152,1085494519158989007),(1153,67077793439806),(1154,67624126308374),(1155,5838888982),(1156,34088551882774),(1157,563003285574426644),(1158,8389361724),(1159,6936791010669057171596),(1161,5839044639),(1162,869299742987010207),(1163,1031448573777354885),(1164,5839167558),(1165,7932847631706153353351),(1166,9335151512112632447172),(1167,68311392817365298125914152),(1168,932332544577380485),(1169,7932969247590541836447),(1170,1024110),(1171,8389255183),(1172,901203),(1173,1153054011731288209),(1174,8389509182),(1175,563003285440045109),(1176,127005875290199),(1177,8389140535),(1178,125359358795872),(1179,1112492474403037332),(1180,869296994543542434),(1181,30240126828564),(1182,626470506366829754536064000162),(1183,9445872508951536042172),(1184,53198971801205707356168242),(1185,981899629007347752),(1186,262470492037476332793191841836),(1187,633897842784563552798630608912),(1188,9002857885867424587923),(1189,959370087072440467),(1190,968383332164452484),(1191,58337349278957948676317332),(1192,9076626847213796114495),(1193,9445872513898734166197),(1194,131956697645110),(1195,9445872513898734067869),(1196,633901773675207329297907171490),(1197,105015844151461),(1198,1153060607593439420),(1199,9445872508950931939516),(1200,9445872508949925167261),(1201,959367336615452819),(1202,69822255308815611368489092),(1203,1071983718196240553),(1204,9334881264245931221140),(1205,7010591510958125162646),(1206,869294245496037512),(1207,69219120699700039325655188),(1210,626468994877572400713564594212),(1211,745534),(1212,507955),(1213,9335052421375286984858),(1214,124809201172684),(1215,46733808001044),(1216,1040432680804884615),(1218,131407076188334),(1219,8892402623948336406704),(1220,77380144848951916751347888),(1221,127006881923134),(1222,626470505776470883335402676381),(1223,981897982155816976),(1225,968375085894385718),(1226,8892199939422498898056),(1227,68725986730013),(1228,8389492796),(1229,35737819299878),(1230,125909249728676),(1231,69217939977471082215030897),(1232,414377898989232148),(1233,262473817100029646078455365636),(1234,138554573095036),(1235,76171329727819428086251716),(1237,1139514621721690274),(1238,131957436039345),(1239,32989040255012),(1240,1139527816062607517),(1241,1139531116677685405),(1242,139103590695117),(1243,1153060608063275196),(1244,968375087236694163),(1245,34088551882790),(1246,1040457422299537541),(1247,67102467358087024028598414),(1248,8781650092015765151889),(1249,127005875314775),(1250,126999432011831),(1252,1107986675685154966),(1253,131956697890900),(1254,9334881264245931221125),(1255,35737819324454),(1256,7382687766),(1257,436895898602479645),(1258,72846082535910472508784797),(1260,74357719596934551144153265),(1261,77378373727307818400473245),(1262,118209580113972),(1263,98966516178965),(1264,130300517498972),(1265,73752924623181822760534108),(1266,67626139820052),(1267,50583239548948),(1268,414377898519330836),(1269,1153027620096827559),(1270,8855500112655790506084),(1272,549700692219197857197899096214),(1273,74357940935341591244529842),(1274,1153054011731837073),(1275,4501510013223724130348),(1276,563017029805252677),(1277,81919790981188),(1278,9002857885867559002276),(1279,126458199416918),(1280,4949479939901214698630587385962646),(1281,8486515689937504493620),(1282,1139534415614607388),(1283,544751954487240799467821211788),(1284,46732935602212),(1285,77380587498728999716487330),(1286,553978492522766356),(1287,563009333223923732),(1288,869298644079460514),(1289,851279847053607069),(1290,7084401004151520624668),(1291,76472970819332340091953300),(1293,382843355278901268),(1294,121504424476732),(1295,9002839869819446468756),(1296,46732801359908),(1297,1139536614974136484),(1298,105563586043968),(1299,12886179937),(1300,138551351017569),(1301,13355376722),(1302,39216871107069651019518920144669016232),(1303,138001058816150),(1304,8892344075504718577857),(1306,117658213949526),(1307,117657408643158),(1308,454893802491289620),(1309,7121298999747529744529),(1310,76473561187221734990135458),(1311,30240126844950),(1312,68723168157725),(1313,995399427202392084),(1314,1031448573777313925),(1315,116558702321748),(1316,8117526762517597233299),(1317,7674638263315883761806),(1318,6912925703),(1319,8523260544995784310824),(1320,8117553784115361456276),(1321,999886538451083406),(1322,563017031214342189),(1324,68725181423645),(1326,6912958551),(1330,954848893044170884),(1331,16108011621),(1332,8892267488468435869832),(1333,8389533799),(1334,75566940564456010818404530),(1335,712723),(1336,262472608211103519599786893318),(1337,65894242622850078675615876),(1338,869298643609600157),(1339,9335137974922786513058),(1340,73752887558569537844977832),(1341,88859811125191751070040070),(1342,9076667379610442653865),(1343,33551491928950896100589612),(1344,1024047),(1346,77380144655277889709949087),(1347,563017031214735420),(1348,1080956829100482672),(1349,9335137994714264338594),(1350,1085473625552068770),(1351,105564391350312),(1352,39549218589121674416190822781180682385),(1353,9445872513900143747292),(1354,9335137974922451017890),(1355,126454307012705),(1356,454892702778163205),(1357,8302016736099591921748),(1358,123705662013470),(1359,75564874335441879278280861),(1360,846777897163235461),(1362,626464157218722869561510830228),(1363,9445872513900143747260),(1364,1108012517093875847),(1365,1022420481855627428),(1366,123707138408500),(1367,1031441425005715589),(1368,1153054011731746992),(1369,127008761372838),(1370,127008962699430),(1371,72846082535910472374567071),(1372,16107995304),(1373,74355727132375417770549383),(1374,8523224525002509566087),(1376,549700692145365843257385468049),(1377,936845490187804807),(1378,8449437547608159715461),(1379,9076626847213997645974),(1380,8523251547150365376687),(1381,8191210155471250104462),(1382,9445602261634725044374),(1383,8892344050210917417096),(1384,8892344059559316627615),(1385,792725353370058887),(1386,936857587298902149),(1387,1099010815599329485),(1388,1139516821281816738),(1390,9039760383413524357277),(1391,125355601207437),(1392,126999431929878),(1393,9445872482560169549986),(1394,125357211394112),(1395,1153060607526084765),(1396,9002857885867424759941),(1397,1085463728806420625),(1398,382843355748802580),(1399,563000534983155732),(1400,869296994543485073),(1401,1787965339640979460),(1402,869298094524989503),(1403,9334975842585274433676),(1404,64079746868077093224218708),(1405,968376734893375635),(1406,968373436358566035),(1407,53198897982714666326040711),(1408,15502860343),(1409,490942942623146004),(1410,968380035039142047),(1411,81919321194564),(1412,53332421550148),(1413,4462645154196358469107155039518856),(1414,1080994217999442092),(1416,8389255239),(1417,626471413245720453040263413917),(1418,8449568166842706763911),(1419,9113547359708362563741),(1420,92369580728360),(1421,100066027905078),(1422,67405289081771195658018956),(1423,936845490053587077),(1424,7121289989799294664863),(1425,8043699247228908609669),(1426,6383334645262242160775),(1427,108312969494662),(1428,483359),(1429,3691421727),(1430,126458065199188),(1431,68727060865084),(1432,9298185950420471021628),(1433,50583239802903),(1434,8389484636),(1435,68725651243067),(1436,68727060865116),(1437,126459139588160),(1438,73751559392992931148497044),(1439,9298127387684947132540),(1440,869298644079050780),(1441,1139516820879220900),(1442,131955757457494),(1443,123155772080193),(1444,68010121088617062100770900),(1445,77380587498732848476881044),(1446,107),(1447,483383),(1448,134702322122836),(1449,130857387704535),(1450,1085476375001964680),(1451,1026940575633997924),(1452,76170185763930494244798588),(1453,92369446510632),(1454,7932955736241568268447),(1455,7382483003),(1456,117109263433768),(1457,8892371093253319286929),(1458,125354929610782),(1459,981902929958592674),(1460,66800826311575469116498056),(1461,2271899778577775274351287710793772),(1462,117659019386966),(1463,1026920227353051177),(1465,981902380337037398),(1466,125358687567913),(1468,626471413061253001856599474333),(1469,9445818439365111021713),(1470,1958010),(1471,125358553333801),(1472,1139528366354497600),(1473,9261292448533922095272),(1474,8892262976071775912072),(1475,33539064520742),(1476,9076883578782177681577),(1477,47832446959624),(1478,1108018014988132518),(1479,68725315878991),(1480,8228216242957416915008),(1481,123709285908564),(1482,125354795368545),(1483,8523395679381877997718),(1484,959366236432547868),(1485,633889380303826250389373829136),(1486,9002880403865561489436),(1487,4949472500775113761823840569344148),(1489,1080983771162443888),(1491,74357461319984127709347974),(1492,8892267488468435869836),(1493,869295345141883030),(1495,8412548563055132721192),(1496,8892371076208741654664),(1497,33853944789819434383802372),(1499,4219216619733235869011128433573952),(1500,936845489248256133),(1502,6789217067426034811013),(1503,262474118076930293647676858374),(1504,55531511914501),(1505,563017030878896181),(1506,131955757334569),(1507,74356280566225577106915463),(1508,125907236061293),(1509,9445818459157528420528),(1510,139103590449315),(1511,7010591510958125006983),(1514,9334921799940239065116),(1515,76473782561666368001245357),(1517,106115221495971),(1518,564557484216872358152156381316),(1520,9445872508950931841197),(1521,609136019684333933426464112808),(1522,58337681405932864185581713),(1524,8188207183),(1525,138554572242985),(1526,1035925232349929606),(1527,1031445275242373267),(1528,1153054011597529264),(1529,8449437547608159789189),(1530,126458199867478),(1531,47834259308599),(1532,5839020087),(1533,959367887847710748),(1534,5704802357),(1535,32989040254996),(1536,35737819324438),(1537,9445818456959444689053),(1538,7121267464103569645718),(1539,8523251547150365376678),(1540,14647165178680061501444),(1541,9224371956382870790301),(1542,8449559153044570308740),(1543,47834460635158),(1545,1769950940997263366),(1546,9335137992517186986129),(1547,1108018014988288207),(1548,8301967182757513912470),(1549,712771),(1550,130857387729111),(1551,382838957232504861),(1552,8449437547607555735699),(1553,262470492037476332793527459884),(1554,125359358771265),(1555,1139543212245663940),(1556,126458065649748),(1557,1139490979067232343),(1558,127008962683044),(1559,53332421533776),(1560,129757741752484),(1562,16980295843),(1563,131957436178606),(1564,74357793383910848532627591),(1565,74357129229057803179778183),(1566,125358688239702),(1568,8080633258427125235852),(1569,73753182891143742128226472),(1570,7583981647),(1571,1099005318040944804),(1572,35738154885168),(1573,130857387614374),(1574,47833118335029),(1575,125358554021972),(1576,8892253978219175354504),(1577,1153054009650970799),(1579,125359358738473),(1580,1099008066954502340),(1581,76473413590753348012212412),(1582,9335137994716412084412),(1583,7932955736241568268438),(1584,8855477588061859422358),(1585,9335178535360133562461),(1586,8449437548707872800916),(1587,98967322140813),(1588,9334921798841399500947),(1590,9334921801041160978591),(1591,1031424932129874068),(1592,1040457421293019305),(1593,7674638255618497020039),(1594,562979093835259945),(1595,76171219029337837332332720),(1596,8855432568010047725680),(1597,7382687775),(1598,1139528367697477686),(1599,1108012517094375549),(1600,5839003703),(1601,5839142943),(1602,1958013),(1604,7859141737249454235781),(1605,7822243733405967614036),(1606,139103254085719),(1607,73751596254952032952402068),(1608,1139534413736353961),(1609,56826302738945650591973523),(1610,46733271195701),(1611,126459139309598),(1612,1022438075987951764),(1613,936836143399403655),(1614,5839167543),(1615,138553902006396),(1616,126459139506230),(1617,7896165820435117408342),(1618,8855477612800871088297),(1619,8412679160296561352741),(1620,72846488530926476014780590),(1621,8892344059559316725922),(1622,1085498366040055973),(1623,1008926177124515936),(1624,1153060609002946765),(1625,262474421489161483201370275844),(1627,56628540252207),(1628,1139543212245655728),(1629,5192923329947888899567644306800796),(1630,454892702778335252),(1632,954848888547090453),(1633,116558701961237),(1635,15503482966),(1636,2028404386586195586886435954900998),(1637,1153051809688305837),(1638,1062975419295572101),(1639,2535563671855448907461402873487413),(1640,1031427681043259561),(1641,1153054010858930301),(1643,8117526774614708363397),(1644,1022421581635739802),(1645,47832917008437),(1648,1564797),(1649,1139516820946182196),(1651,5838921766),(1652,262473513614020486333089488900),(1653,68727060881470),(1654,46732801130504),(1656,5839044663),(1657,7382458423),(1658,563017030409134125),(1659,11207893047),(1660,549493036447842323),(1661,563009333559468052),(1663,1112492474403037348),(1664,127008761110663),(1665,9076879075184429613254),(1666,2535576054278599099717986134999084),(1667,609124836788429574634028155030),(1668,454896551270432809),(1669,17614360195764928077464284904494039061),(1670,262463237744594295481530769412),(1671,74357461319984127709347991),(1672,277331515939669825596911108140),(1673,8188125263),(1675,995412629462950021),(1676,1040457421293019302),(1677,9335151509363249086574),(1680,477898356109135971996419629198),(1681,4612176961917619044372),(1682,105561505751093),(1684,77380144655278989490208930),(1685,454899300049461268),(1687,59847953106111429574983815),(1689,123157382438964),(1690,126456052383798),(1692,1153054011261837488),(1693,74356059178275094828253334),(1695,16912310364),(1696,846763051743076492),(1698,9334903781686459678748),(1700,68723033800733),(1701,1139543212245418148),(1702,16979919011),(1704,1157564208629153856),(1705,1107989974287311011),(1706,238715522013962260),(1707,138553901154345),(1708,138553766936617),(1709,131953609588777),(1710,1153054009516753069),(1712,7010591510957722427527),(1713,981897982156128310),(1715,77380144655275689210273949),(1716,963856087936049173),(1718,1035947774888738918),(1719,6936818032266821402764),(1720,1153054009718079599),(1722,963869286773473301),(1725,8449491592453157101716),(1726,58337644489923968843964578),(1728,1085493417432424617),(1730,8191322758108935544991),(1731,9335151509363181977757),(1732,981897982156013608),(1735,59243416400319521383055493),(1736,563000534983155748),(1738,85771571175452),(1739,1098979476296196244),(1741,1080962874132307989),(1742,1026919677798555669),(1743,123157516656694),(1744,932341889620885640),(1746,1040457421158785193),(1747,6494042131301458346120),(1748,1085469776657326242),(1751,626464157218677831915835392145),(1752,860288145685758111),(1755,9335047910077265846336),(1756,981897982155915292),(1762,454899300049502253),(1763,869299743725289634),(1764,7674633752018869649544),(1765,125909249466501),(1768,59848580340443732211957862),(1770,8449478080004202184840),(1771,2535563671855448907461402672087084),(1772,633883637721715633571864240285),(1774,8264965591174996852832),(1776,67077793103919),(1777,6789226074075533926550),(1780,490925348289396781),(1781,14905532223640260059189),(1782,9335137992517053178015),(1786,932332543772033160),(1791,74356059200793093166407842),(1792,9002839869818438942748),(1793,69521130771166710578872454),(1795,9076883578784056729766),(1796,382843355815714836),(1798,1139511872942481555),(1799,9335178533710396661980),(1801,1108012517094113391),(1806,8191210140077953015950),(1807,1013431426018943123),(1809,67074370428967),(1811,132506520756388),(1812,8264843975289668870229),(1816,3136216737647807332357),(1825,2028451434957260068077355105665030),(1827,77380587539285585618550941),(1828,596756921153919078720158818454),(1829,307041168638452088749129244700),(1830,307041168638461097597651427356),(1832,1139536613564719249),(1834,6107619359),(1835,77378373745326615627579551),(1840,100065222598710),(1842,7674638263316420632718),(1847,936862535100989575),(1848,42540367064263657467487033707833057437),(1849,1130507972356915350),(1852,125359359328352),(1854,1139543212245663908),(1858,131956697989216),(1861,238718270792957957),(1863,1139537714687279268),(1864,9445818460258180661423),(1868,76471568700152851494854813),(1869,9076879075184429351078),(1870,505137873562217585139392815236),(1875,9445746397716005118097),(1877,1026913083816198276),(1878,125355601149982),(1879,126458870366249),(1880,126458870956128),(1881,125354794885148),(1882,125355601133596),(1883,126454306512924),(1884,126455112761372),(1892,125356539822121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138436d8a9107e1 0xf242be87f10c66 0x10c42b89250c2a 0x1d1c4e1812283e3) (w 0x178c295853503e2 0x1f444928a8111e6 0x64c0c4878f0f62 0x21440cf8841033a)) (q (w 0x10c42b85b31086 0x7c601e8aac8247 0x259a091c1231096 0x249442b42178866) (w 0x85c12ec615013a 0xab633283e2842f 0x85e09182171091 0x2124426825d1839))) (q (q (w 0x85c41185d90246 0x85e33e8bd68247 0x212212ec03d1a65 0x1b1212ec25d13ba) (w 0x97455643818cca 0x1aaa12ec19f1096 0xf8e29a858108da 0x11b626480730e75)) (q (w 0x2b0a270c6d51a51 0x130a2f2c2cd0992 0x213c00d87fb0f72 0x258c12e88410246) (w 0x14dc29888470f62 0x344a261c09d10ae 0x32cc22c85010ca6 0x293453784c30de2)))) (q (q (q (w 0x48c427884310a2 0x6243e8852b0a6a 0xde2261c09d10ae 0x1a4c1f186af14ba) (w 0x213c189884307ba 0x27442b81890246 0x1a52261c4c30b02 0xde43ff814309a2)) (q (w 0x23cc09486af0c3e 0x17141ee8693124a 0x213c18988430b02 0x211c29881890246) (w 0x97426188490a1a 0xcd2261c09d10ae 0x155a156cbab055a 0x7c4424455780e2))) (q (q (w 0x371c2ab82ad08ee 0x1b641648341048e 0x208c1fd825d1082 0x1fc4091884f0baa) (w 0x1a3c501884883e3 0x974420812303e2 0x48c1ac84c31096 0x7c66428c1c8247)) (q (w 0x21240918b01107d 0x41c2dc42478a1a 0x2124123884f04bb 0x91e091883f0a1a) (w 0x178c4a281430ee5 0x23cc2c084890776 0xf8c4998b4f124a 0x4a4132884310a2))))) (q (q (q (q (w 0x20fc34980fd0a62 0x215c12388470246 0x2ad204ec84b013a 0x143c424412383c6) (w 0x2741238847007a 0x91e027820a813b 0x308a156c4bf1795 0x23ec365837b0912)) (q (w 0x194c268846b17fe 0x160406f89d309e2 0x4bc5f243598a66 0x29e454643fb82ae) (w 0xb241ca86810342 0x12260d08cb888ef 0x383a25fca110139 0x24f45b985430d3a))) (q (q (w 0xe2454685fd055a 0x3a4445d42ad900e 0x2b6415688b90b9a 0xab64038389151a) (w 0x201c15684891879 0x30f44038488855b 0x122659587dc8713 0x201c3618605122a)) (q (w 0xb241f882d310c2 0x22ea261c389055a 0x17162e6864f0c4a 0x171445c8845154d) (w 0x150c2a886eb0966 0xe2415682c90986 0x324461e43898a22 0x150c2a88b728987)))) (q (q (q (w 0x178e1ca809c8b8b 0x2ffa237c46f13f1 0x284453a809d1aea 0x1aba2f4c369100e) (w 0x17c629d80d513ca 0x13c3b680e71841 0x24e455784810466 0xa441081cd103e)) (q (w 0x252c5ac46078686 0x20843438a11191e 0x111c2ba46198686 0x18645d881f70c4e) (w 0x327c4d282c91302 0x181e01486070686 0x22d230cc5910601 0x52c5d4464f8a66))) (q (q (w 0x69234ac08b02f6 0x281c6d341a58052 0xd5c06446a994ea 0x2d5c12b876509ba) (w 0x5d4046808b010e 0xd6c12b4357901e 0x5bc0458b571816 0x1e403b880f011a)) (q (w 0x258c08b876482df 0x2bc467b82a48d7b 0x320443d8a75070e 0x69446c8c85101e) (w 0xd5c0b786bd10ca 0x52c03b8075029e 0x15b45ab416f80f2 0x44c3b243878ad2)))))) (q (q (q (q (q (w 0xd5c0b788b90232 0x53c03a807900ee 0x15bc5ab414f8296 0x1444462416f8ae2) (w 0x53c48a887b033e 0x129a0a7c077101e 0x24cc43240a18142 0x5dc253c6bd06af)) (q (w 0x1b362ad814d11b2 0x309425a880d0151 0x29243b28013009a 0x1d40a7808b0d9a) (w 0x282378c13100f2 0x124c054405180a2 0xa84149805100ba 0x4c378817d0532))) (q (q (w 0x29240ad87650262 0x53c03a80790d9a 0x152452840a18116 0x1e41c38c248543) (w 0x36c41ab40a18142 0x129c0ba4357901e 0x56c2ad88d906ae 0x203c0508257025e)) (q (w 0x2d5c046807500ee 0x28603c814f0542 0x81c2e985cb11a1 0xb3416388d71066) (w 0x1cc5cf8346840f 0xbac10380a907d6 0x81e66c824f0eca 0x234446b85d31065)))) (q (q (q (w 0x2a42e582cd058e 0x1af4103804d00ae 0x2b7458b8cd902ea 0x339c4324207825e) (w 0x78c027876512c6 0x95c57880a9054a 0x125424d88b9040e 0x23403a816f0942)) (q (w 0x1e40a782a116ae 0x1dc050887b122a 0x12640544207901e 0xd5e3b2804d00ae) (w 0x5ec0be8af1025a 0x21ec48a82071596 0xa845ab808d0142 0x1d403c8077101e))) (q (q (w 0x8b41a340a1829e 0x1dc0f0814f07d6 0x300443d8057009a 0x3b404e86bd10ca) (w 0x1d94043817501f2 0x2840a4807501ca 0x174c61c88d0840f 0x2c5c66c88d71066)) (q (w 0x81c57882cd058e 0x1644328c0110f6 0x5ec0ba80f90d7a 0x2740a4814f101e) (w 0x3943b2808701da 0x24220a7c0750142 0x2740a4817701f2 0x3943b2808701da))))) (q (q (q (q (w 0x21941d380750142 0x1dc407814f1b62 0x5bc62688b8840f 0x36c443d8865040e) (w 0x3b404e814f122a 0x1e403b880f0142 0xe4c4a78bdc8143 0x203c0658d9d067a)) (q (w 0x81e29884ec829f 0x2314267802f11b2 0x22e405088ab070e 0x21940a7807902de) (w 0x1e40b788b9193a 0x1dc03a80a11156 0x12660cf887a829f 0x1e41c388c5029e))) (q (q (w 0x2bc41ab8b56829f 0x2b2c0be8131025a 0x53c03a807902f6 0xd5e4078077122a) (w 0x1d9435082eb153d 0x21c5ab825714ea 0x24541ab808d0116 0x1d403c8077101e)) (q (w 0xbac0aa8a9e86af 0x95c3b286a1026a 0x234045808716ae 0x1d403c8077101e) (w 0x23dc45c4135829e 0x4b407c87650232 0x1d409a817b02fa 0x4d60a780a11156)))) (q (q (q (w 0x4640aacc9d1171 0x2a4249805d0937 0xf4414c829300a2 0x203c6d8886504ae) (w 0x93c24d89be80a3 0x203c6d8886500a2 0x28464e88aa80a3 0x1dc09a8db110ca)) (q (w 0x5dc08c88b9101e 0x1e40288b570262 0xd5c0a780a11156 0x552028c077026a) (w 0x1d9409681770226 0x1d405088ab00a2 0x4d46d88865029e 0x1492028c80f00ee))) (q (q (w 0xd841ae80c902a2 0x2d5c12b876509ca 0x234045808702d2 0x53c09a805102da) (w 0x203c03b807900ea 0x231449788d880a3 0xd840ae847f0a96 0x245412b887b06aa)) (q (w 0x5cc0458051101e 0x6dc4f0827a80bb 0xf2443286931412 0x2314497887b0582) (w 0x152c70f815311b2 0x38c04e80510a4e 0x2362050c0e51156 0x174050897b11e6))))))) (q (q (q (q (q (q (w 0x2341d3812d16ae 0x39445580bd02e6 0x120a02ec0e3013a 0x2ac12b8277089a) (w 0x13040ae829506aa 0x1cc0ef40a19c3e 0x11d423e80ab04f6 0xf141a98a7515e2)) (q (w 0x203c497887b122a 0x2bda05ec09d00a2 0x231405e88d9071e 0x38c455805d0142) (w 0x4b4028880f01ca 0x236202ec08b011a 0xda41c78527121a 0x22c02e815702b2))) (q (q (w 0x1760968051101e 0x29c23a849516ad 0x55c0ac82950a36 0xbc45c40a1901e) (w 0x1441c3816f0a46 0x2f2064c8ab02ee 0x231405388d90526 0x3242a984750aba)) (q (w 0x1440bb80a102a6 0x13041c340bd9156 0x21ec053819f118a 0x2f40ae8353052a) (w 0x5dc05080e501c6 0x4b4028880f00ba 0x28625a8e1e80bb 0x231424c83cb14e9)))) (q (q (q (w 0x109c0ac80a70142 0x5b40b880b91a82 0x4b4028880f00ba 0x2342b6817a80bb) (w 0x5640cf88c51c3e 0x17409680510172 0x156449788aa8143 0x146c70f8b57118a)) (q (w 0x284c04e808d02f2 0x5d4045838f11b2 0x22e205ec80f025a 0x24bc462856b007a) (w 0x2f40ac80e51156 0x284c1c7809d11b2 0x2840bc81750116 0x1740968051101e))) (q (q (w 0x146c23a8b568143 0x29c05c849502b2 0x22c15a817b02ea 0x203c050887b14ea) (w 0x28602e812d00a2 0x2dac05ec3dd0b01 0x134436d8a0f0c66 0xfc4577837d09da)) (q (w 0x2d5c234889311a6 0x2364462892f10f6 0x23ec6228c228193 0x235c2ed8832826b) (w 0x21ec06482cd058e 0x157446288d9125e 0x2345ab88ab1c3e 0x146c04e80cb01ca))))) (q (q (q (q (w 0x55c0bc81750a4e 0x2846a0815d121e 0x146028812d00ba 0x176461844b1169) (w 0x2861ca847707e9 0x39c2064c1890fa5 0xe5a0a7c6650cbe 0x29fc492415387ca)) (q (w 0x390c27884d10a72 0x121c0018001004e 0x23fc1b887150e06 0x32dc05980db1412) (w 0x1444466415585ae 0x143412e88c082db 0x238c53381551166 0x55647588df113e))) (q (q (w 0x5520b7c56908fd 0xa44604155841a 0x28240b8c8b30a1a 0x5c647f817083bf) (w 0x187c0f5827f051d 0x33ca12ec3bb050e 0x9747258b870b6e 0x238c0ef81710326)) (q (w 0x22ca13bc6a505ae 0x230213fc029005e 0x9dc466827f0a1e 0x37446f83d702aa) (w 0x9de28688b282ab 0x13c4204859f13d9 0x24ec50781b70bde 0x22ca143c8eb0a62)))) (q (q (q (w 0x143c28888c101e6 0xc6c1428e4a851f 0xe0a149c319062e 0xa4c5798725169e) (w 0xb5c4e984ef004e 0x23ea14cc26105de 0xa645a783590bd6 0x5c4460850d1166)) (q (w 0x238c352804303be 0xa1a0b8c2ed113e 0x230428688b301b6 0x2acc46041df820e) (w 0xfbc1a385c91602 0x265c3e382ed0626 0x78c07f87e711d6 0x77c18b83a70632))) (q (q (w 0xa1e16b83d702e2 0x1bb42cb810d0e89 0x35c0f281c30a56 0x26bc3578999019a) (w 0xa1c1b488ff17fe 0xedc38c87150e06 0x77c18c8317050a 0x23ac36d86930166)) (q (w 0x55414788cd02e2 0xb5c44f88e307ae 0x5562388bb2821b 0x2eca0b8c4851745) (w 0x283c27880270b3e 0x344c4a241df9276 0xf4459428584ba 0x143c28888c1050f)))))) (q (q (q (q (q (w 0xa6664e88c0851f 0x2e8c043806b1b41 0x4bc03c862f15e2 0x56c0af87c51492) (w 0x14dc3e383930542 0xd7a15ac1a70a4e 0xad446088e307ae 0x4343d28193013a)) (q (w 0x9fc47582991166 0x67414788cd1182 0xeb215ac28f119a 0x6243f342ef81da) (w 0x43404e82ef056a 0xa64459828f119a 0x23ac2f887c68533 0xad61b483950726))) (q (q (w 0x1e941ff8b251229 0x69c4a7847b033a 0x22cc0c987c7056a 0x27414788cd0a1a) (w 0x5d215ac299021a 0x28c0a8814906a6 0x1e9403580871a42 0x69c23d819d0232)) (q (w 0x4c2b7817c82a3 0x2a403b84b1122a 0x21c1a88d210146 0x363a177c11900d6) (w 0x18bc20d81d700de 0xbbe57e81a705de 0xbbc18dc19d0f49 0xad441d8b6f02a2)))) (q (q (q (w 0x43404e81930f8e 0xa6427f828f119a 0x43407f87e6821b 0x33446be8480821b) (w 0xa6622488dc82a3 0x230215ac2e90c5d 0x62446642ef8a1a 0xcf414c8ab886ab)) (q (w 0xcd434680dc8533 0x157c3d243578792 0x69c06d819d05e6 0xb9c16a88cd0792) (w 0xd5c170809d06ae 0x64c53a87c686af 0x69c36d8acd07de 0x23041acc8cd04fe))) (q (q (w 0xf241ab88b30a1a 0xfcc1cc86da86af 0x1a3c68382bb07d6 0x2eac0d383591182) (w 0x21b43f383c906ae 0x2a246ea829886af 0x2b7c6d34359834e 0x2ba41868a1107ce)) (q (w 0xd7634380ef05fa 0x1bc1ae88f71165 0xd640ce87a5128e 0x369a1acc1a705c2) (w 0x1d41fd8a7507ce 0x3ac18d849100de 0x265c3e3844b1166 0xf240d38359013a))))) (q (q (q (q (w 0x2304317827f11d6 0x3e408d81170222 0x1f9c466886d06ae 0x6ec2378bb286af) (w 0x1aac4f484f1197a 0x14c432c86530d66 0x1ca41e04359840e 0x1cd4365869b051a)) (q (w 0x16021aec4110d9e 0xd76278835d08d6 0x2e8c5b385711b09 0x14cc3e389b31ca2) (w 0xbcc0dd88d706ba 0x194c2668a21197a 0x1f9c43681a70cb2 0x1ce4728817086bb))) (q (q (w 0x17640b8c8e311ae 0xd7e3f389b30f4a 0x1b2c34d872f0e4d 0x43c17b86ef0d9e) (w 0xc00080650376 0x14bc0ce88c106be 0x6ec0b8410f8a52 0x43c32a8a21197a)) (q (w 0x1f1c29785291366 0xd744e984ed09de 0x6743d2835911d6 0x27441d83d71b36) (w 0xd5c19e88c10682 0x21b446683550fce 0x43e4608277021a 0x5c607587ab1571)))) (q (q (q (w 0xd440ba81311745 0x1f1c18d8277810e 0xd6613f88eb132e 0xf241ac81710c5d) (w 0x31e43f389630682 0x27447589970f8e 0x43c22588b304fe 0x21b41aa8357067a)) (q (w 0x1aa20b8c8cd021a 0x1e943e2806f00ea 0x69c08b819d0c5e 0xa6c2b9435992c6) (w 0x9dc3d2429b94ea 0x9de075819d0c5e 0x1f403f85bf0c5d 0xa6c54f827702be))) (q (q (w 0x19e426e833b1746 0xd640b8866b0ce2 0x13fc1e481a718f2 0x23ac4cb87c712c6) (w 0x112c459827f013a 0x21b41ab833d021e 0xd543f388cd021a 0xfc41358e9c80ff)) (q (w 0x5c622d81a70db6 0x4bc0b887c50635 0x5d20b8c8cd04fe 0x2b4a0bcc1790946) (w 0x10c40358d2f140e 0x3ac0ce862f0f4a 0x23340d3817102be 0x29c18d417182f2)))))))) (q (q (q (q (q (q (q (w 0xf94049817d092a 0x1f1c0d3814b14ea 0xcf404e88eb132e 0x24e1e4817904fe) (w 0x69c0ce88170f49 0x18bc64d831a84ef 0x5c40a6856304ee 0xf240bc812f0126)) (q (w 0x23ac4cb87c712c6 0x112c459827f013a 0x1e92049c8cd067a 0x45c0ce862f1242) (w 0x1f1c4b1807f0126 0x112c47588b3132e 0xcf404e810f04fe 0x23341aa87e706ae))) (q (q (w 0x159a03fc10d10da 0x26640de86e308e6 0x3524458890d1aaa 0x24e04e80d306fe) (w 0x24a086c33d0139 0xa9c6a482db0376 0x5c616d8cf8821f 0x9de08e81150c5d)) (q (w 0x1fa14dc3410825 0x277c660407f851e 0x35243dd428f813a 0xa3e176828f13d2) (w 0xa3a18dc2c31ab9 0xc6c0ed80c10a4e 0x6dc17684c50db2 0xf462741db882a)))) (q (q (q (w 0x76e0ed8e27187a 0xa3e4538a590f79 0x5742bd812f1519 0x30444c8153062a) (w 0x76c2a9807d1806 0x2c26286d90682 0x17420a845f08b6 0x1f617682d30a1e)) (q (w 0x1c038829b1c05 0x76a060c41508b6 0x304005807d13aa 0xb4c287805d098a) (w 0x1f6c0c2879880fb 0x32ac04e40c1807a 0x1f6288800b00fa 0x329c0edc0db13d1))) (q (q (w 0x25c558429b914e 0x1b64166806f0152 0x31ea04bc007098a 0x1f7218acab10c2a) (w 0x155c3094355830a 0xd041648bf10a82 0x1e6a1abc6d905a6 0x25e04b80c106aa)) (q (w 0x1654268846f0e71 0x149c14d84ed09e2 0x34242856d1462 0x229c14780db02ce) (w 0xd6600d86d9169a 0x2dec54685b11595 0x17bc1b48bf10c8e 0x28c429381290d5e))))) (q (q (q (q (w 0x1b640b3800d0ada 0x1a4c003800b098a 0xa9c16d809286bb 0xd743dd4093813a) (w 0xd6401e882d0126 0x25c1e48819013a 0x174349813306ae 0x6c287807d0a22)) (q (w 0x131436c82d30016 0x322c4f8401b80fe 0xda41f882b70586 0x15b451885270d5e) (w 0x1b640b383c9112e 0x17bc204885a80fb 0xa6c09484f113d2 0x2dcc2b68a310a4e))) (q (q (w 0x27403e803d01b6 0x17456886931032 0x131436c816705a6 0x200c01e880680fb) (w 0x20b408787ba8127 0x1f4147803d110e 0x27456882d300ba 0x1f604986d91032)) (q (w 0x25e3de803d0f75 0x27452c817f0fb5 0x17404980971956 0xb34669410f85a6) (w 0xb4c02e83550f36 0xb3418a428f8db2 0xa3c01e80c10fb6 0x27203ec6d900fa)))) (q (q (q (w 0x13419840c19032 0x144403e428f809e 0x1f6287801b00fe 0x226214dc34117b5) (w 0x1b6418d81d91c4e 0x22ec01e88ac85b7 0x15ec601810e862b 0x1b640888511021f)) (q (w 0x162a1aac45f08b6 0x1b64228857b08f2 0x13422f845b098a 0xd5422e811700b2) (w 0xd5e1a0899486ab 0xd56288809306a9 0x25945d586311561 0x116c36c83410592))) (q (q (w 0x116c36c810e86b3 0xb346b8410f88be 0x4e40ba8095124a 0x804102825708ba) (w 0x131436c831b1c92 0xf24169805d08b6 0xb6c1aa8093021e 0x1b6404983591032)) (q (w 0x1f4287851106aa 0x123a00dc07f0036 0x1884492407d8682 0x266413182f68127) (w 0xe4c590409586fa 0x4e63ad87c2821f 0x54409c810f192d 0xcf4164829b0892)))))) (q (q (q (q (q (w 0x1f8a09cc189013a 0x1f3c75685d50072 0x2c5c5f14263813a 0xe4c08782b7151a) (w 0x1a145ce8eb90792 0xb6e04e833d0072 0xd560c482631132 0x43c5468b83153d)) (q (w 0x3ad41e482e1067a 0x1a343e58d531422 0x98c1e482db06aa 0x1fc0c981890272) (w 0x43e04e82e1067a 0x230c02e8607018d 0xb6e2ea87a08273 0xd5629885370f75))) (q (q (w 0x39e41acc4490d69 0x1eaa1aec33d0d0a 0xda46ff81dd143a 0x30c05c894b061a) (w 0x90402b833d0f06 0x39e2061c2e11016 0x144c0618c8905fa 0x1a4c19e84ff06ba)) (q (w 0x2b2475840c385c2 0xb8419e8dff1422 0xb245de41dd9016 0x2ba455086851cf2) (w 0x22dc08a878303ba 0x371c12080570186 0x30e40582e1067a 0x1b418380b90f05)))) (q (q (q (w 0xb0c4b681c50a82 0xd7418541dd8722 0xb0e170833d0172 0x15c19984191cf1) (w 0x202c170833d0f06 0x2ba43428e7880af 0xe440ee82c300ae 0x15e170833d0186)) (q (w 0x1ad2061c5270f55 0x202c0eeceb102a2 0x27402b868d013a 0x202c34681dc80af) (w 0x106419e835883bb 0x106473c880b0d4e 0x15c40581dd0d4e 0x6c03f810f119e))) (q (q (w 0x1b540504057813a 0x27419e805719c6 0x6243ee405780fe 0xa4286810f916e) (w 0x12bc4c441dd8792 0x2d9c28442c38aee 0xd660c487da867b 0xcf4087802f191a)) (q (w 0xb0c54a83c90642 0x199c338869d03ba 0x2a346ae83c90d7e 0x1b546e386050786) (w 0x1f3c0de87e0821f 0xd6406d89e90312 0xf2400d81dd9cf2 0x149c03f83c70f2a))))) (q (q (q (q (w 0x6c087867f00ae 0x1b546e386050d86 0x1fc36a8ae300fe 0xa6e14d8d4c821f) (w 0xf1c14d8ad9021d 0xb0e64688b6821f 0x22621acce9909c1 0x2a2c36a810f00fa)) (q (w 0x2d4c61e435d80fe 0xfc417680430c7e 0x1b5403e86c3136e 0xd640ee435f9516) (w 0x1b5403e8a8b0ac2 0x776301851f0a4e 0xd863cc818f0f75 0xd844ef892909d9))) (q (q (w 0x14242bb8b7b06b2 0x2d4c2e38615064a 0x1afc3308663182e 0xbb4219850d03ba) (w 0x149c54a868d0daa 0x1e8c1af8c3d0a3e 0x10c36a807d1516 0x2d5a0eec4e105da)) (q (w 0x305c18d8d890bb2 0x774337869d0212 0x15c00d835d0d1a 0x2a2c36a810f00fa) (w 0x10c61e407d80fe 0x189c10085750866 0x69445c410985da 0x2b640848898834b)))) (q (q (q (w 0x42602b807f00fa 0x776014802f06c1 0x8063cd818f0f79 0x62c75841dd83ba) (w 0x19dc26481dd16ba 0x2bc62186490ca2 0x6c084867d0bfa 0x43c36a805705da)) (q (w 0x2b6415b839b0732 0x1b54571807f00fa 0x341203ec29b00fe 0x1cac1e040af8a6a) (w 0x33466441098e22 0x19545e1410f85e6 0xa6e01788b683bb 0x220a0eec1dd05e5))) (q (q (w 0x2dbc04e431b80fe 0x189421c8574864b 0x1eec0748af886b3 0xa6e14d88a886bb) (w 0x26d2107c2d7041d 0x156c3de435f8b22 0xe1e0068a7286c3 0x2a4052826b0105)) (q (w 0x11e00980468107 0x9ae2a98e1f0a8a 0x21da023c017008d 0xe1a1cac875005e) (w 0x157402343878026 0x37a435643978a96 0x6446ca439986fa 0x44c08c8768875b))))))) (q (q (q (q (q (q (w 0x24ac57586308227 0x1b021e1c19d0f26 0x2721e8c6c30c1e 0xd6c35143e58726) (w 0x14cc5ea86c286b7 0xf1454f43e78a4e 0x2721e2c39305c6 0xe4e1b4839311fe)) (q (w 0x20521fdcae90139 0xf441643ff8cbe 0x3cc288882c8827 0x95a079c50f105e) (w 0x292c3148a5315f6 0xb3404689c10606 0x64c0ce87af0f1a 0x12bc07988310fda))) (q (q (w 0x20c40c487cf085a 0x3874181441581e6 0x6743c682cd011a 0x6240c987cf0f5e) (w 0x112c22988f3074e 0x3cc4188415105e 0x16d43a34415895e 0x2fa213c507043e)) (q (w 0x14c434982510276 0x20c42b88b18817f 0xc0a09dc41501e6 0x1e340bc82cd025a) (w 0xe9c3d7819d01f2 0xf8c4798193084e 0x114c34989251502 0x18cc41b88290896)))) (q (q (q (w 0x105407b84af090a 0x3cc418813b105e 0x114c286882e81ef 0x3cc0c488308277) (w 0xf743b9894482f3 0xf8c13283bf02c2 0x4a447986af0b02 0x58659485310d26)) (q (w 0x180c128c9b31b11 0x239429983e70f5e 0x2414599863307ae 0x23ec41e807d104a) (w 0x3dc31988f30d9e 0x3cc41881790f9e 0xfcc53b83ee87cf 0x94611f8250882b))) (q (q (w 0x50c058442796b6 0x1bec2688773040e 0x1a6c1328719128a 0x14c409480fd07c6) (w 0xf9c3648427107a 0x1f3c07b88371052 0x1874079883102f2 0x64c41840b18c3e)) (q (w 0x27c479414381e6 0xf9c06d81de87cf 0x3f40a08633106e 0x4a42fc85f70d26) (w 0x20f407988310a62 0x3dc0bc87cf04a2 0x2c441a8c1d1066 0x167c27843e78c2a))))) (q (q (q (q (w 0x15c06d81db084f 0x14c409483e7104a 0x3dc3198251107a 0x3cc41881790f9e) (w 0x20d430a8c1d1066 0x50c3d740b18162 0x20f2058c0b10287 0x2c40a18251124a)) (q (w 0x2c60bc87cf01ee 0x133c41e8b11017d 0x2c441784db1232 0x3cc418863309d2) (w 0xf8c34d89448163 0x99441b88291502 0x2fe34986ab0d5e 0x50e4798c2306f1))) (q (q (w 0x2fe07980bf1061 0x1c443a8819d0955 0x24942c0869b051a 0x994319883712ee) (w 0x3cc41886ab0d5e 0x2f405f42518d26 0x2f6079883104a2 0x6743c682cd0605)) (q (w 0x1f3c07988310976 0x17943c640bf82f2 0xa840758763033a 0x20c452480bf1b12) (w 0x2c441680f701e6 0x1e3205fc1790f9e 0x192c26480f7833a 0x29d435682b70bde)))) (q (q (q (w 0x249430a80bf06d2 0x1ebc29386930fda 0x3cc41880bd0a6e 0x2f409d882c817b) (w 0x12405b40bd8162 0x249453583e3043e 0x20bc0838ce719e2 0x1a4c05e883b106e)) (q (w 0x345a024c8250a1a 0x250c58580a5011a 0x1bc07580751882 0x20d44b182dd0ec6) (w 0x29ac3e7878d0f5e 0x1240c4819d0326 0x2d8405e883b0fda 0x13ba024c4e90276))) (q (q (w 0x114420484eb14e2 0xfc5548831099a 0x343c5d3850f067a 0x20b43f688371052) (w 0x164434584330092 0x118c22d84970942 0x37460e829d090a 0x1d8a01fc0bd1572)) (q (w 0x1fb413b833d09c6 0x114403780f6817f 0x2fc287841b1062 0x116c231803f05f6) (w 0x164414e84a1092e 0x374219868b183a 0x104a01fc0bd1572 0x12454740bd8a22)))))) (q (q (q (q (q (w 0x3ce1d8862c817f 0x2bba076c0ed0139 0xb9404e40f786ee 0x5e664088268277) (w 0xdc416c8b2f021d 0x2f82087c69314aa 0x16e445642518daa 0x9de5808107005e)) (q (w 0x258403c8ba9071d 0x1b4c6f68167112e 0x50450288030996 0xbb40218b2c851b) (w 0xd4a15bc8a71166 0x24541608a4b02d2 0xb0664d847a82d3 0xb0215bc50f056d))) (q (q (w 0xf3c6d88daf00ee 0x143c453827710be 0xb060a08a051006 0x5f42c482b7013a) (w 0xebc2c580870232 0x28142b589b31536 0x2d22172c28d0282 0x11ec0d643038982)) (q (w 0x1aec1b18046835b 0xb0413b885f022e 0x6b404384c706a2 0x2741d082e5114e) (w 0x6b61468141140a 0x6b60d6828d056d 0x272146c39d0139 0xc2404e41c5838a)))) (q (q (q (w 0xb06186809c856f 0x2720e8c1d10139 0xc2c04e42e58672 0xc2e1c8809c8613) (w 0x272186c30f0139 0x243c04e4307860e 0xce6478809c861f 0x27207ac2ed01e9)) (q (w 0x38c04e40e981d2 0x39e073809c81c7 0x272077c0ef0139 0x1a1c04e433d8d02) (w 0xd8e342809c86a7 0x27217fc2ff0139 0x72c04e43438686 0xcfe19f809c8397))) (q (q (w 0x272170c2e10139 0xe2c04e42e385c6 0x7360e6809c8717 0x2720e9c1d30139) (w 0xbb41a541d783ae 0xd1e17683468697 0x7621a2c2ed0689 0xbb40f041d985da)) (q (w 0xe461d0809c83c3 0x2721cec39f0139 0x25bc04e439f92d2 0xebe4ab809c8743) (w 0x2721f3c9fd0139 0x273404e4413942a 0x10e6509809c885b 0x272224caa10139))))) (q (q (q (q (w 0x26ac04e444d943e 0x118e563809c88a7 0x272234cac50139 0x2bf404e446b9556) (w 0x11d6439809c88e3 0x27223bcb510139 0x2d0c04e42818502 0x11f659e809c88f3)) (q (w 0x27223fcb050139 0x2d2c04e44819682 0x123e452809c8907 0x272248cb990139) (w 0x2ebc04e44939736 0x12663f7809c892b 0x27224dc9530139 0xbb460644a397e6))) (q (q (w 0x12ae637809c894f 0x27225acc650139 0xec04e44e195ce 0x1396273809c8077) (w 0x272273ccd70139 0x204404e44eb99fe 0x147e6ea809c8a37 0x272291cda50139)) (q (w 0x324c04e45259af6 0x1506668809c8a53 0x2722a2cc910139 0x24dc04e45539c02) (w 0x15864a7809c8abf 0x2722b1cd970139 0x26c404e45679292 0x15de50b809c8ae7)))) (q (q (q (w 0x2722bdce0d0139 0xbb402145899b96 0x165e505809c8087 0x27208fc11f0139) (w 0xbb451645b18d6e 0x16fe55b809c8b6b 0x2722e4cbfb0139 0xbb463345cb9296)) (q (w 0x17ae409809c85db 0x27220cc4190139 0x6c404e45f7903a 0xc06180809c8363) (w 0x27223dc47b0139 0xbf404e45f9933e 0xe601c809c85fb 0x272120c2410139))) (q (q (w 0xea404e42238446 0x115e22b809c8753 0x272206c40d0139 0x28404e415182a2) (w 0x4e609c809c8143 0x27214cc2990139 0x130c04e435d86ba 0x181e30c809c8987)) (q (w 0x2a6204ec3c50139 0x286a1e2c40f12fe 0x101200fc01f003a 0x307a182c4df060a) (w 0x5fc3ee440f85ae 0x18e08180628c1f 0x63c02f8b690f35 0x294c09e4613824a))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c35d808d02ee 0x35430980f9031e 0xc32309c8a7012e 0x4f405382710276) (w 0x2340bb83df122a 0x63c3cd42718d76 0xb7e2c882de87bf 0x20c45d88b903ae)) (q (w 0x19402f81e91346 0x9c407c81250632 0x18c30983df011a 0x183c27685f70cb2) (w 0xcf42f1882f01aa 0x31f440388bd0a8a 0x150c29382d3114e 0x12142aa80970aa2))) (q (q (w 0x18e2c385830b8a 0x311c0d2840b0269 0x222c45e83891182 0x27a413081b70dae) (w 0x13442788409081e 0x149c03180df09da 0x31f42aa8097114e 0x32dc0f6406585a6)) (q (w 0x22f403280d59176 0x9c13082d71116 0x103c1b784f113d2 0x18c06f84ed09a6) (w 0x31f42938555012e 0xc5a032c8a705a6 0x102c4d18c230206 0x1344032867d034a)))) (q (q (q (w 0x13c42768261004e 0xb5c06f89e9081e 0x171404b848500c6 0x222c45e85270aaa) (w 0x18e16988a718fa 0x12b42c5856d0911 0x22ec32e89d880cb 0xabc4d685d112b2)) (q (w 0x245472b8ca707e2 0xb4c403860d0c12 0x1b5c36189b71182 0x329c1d3894083af) (w 0x19f4665826d089e 0x15a436083d10b16 0x1b0c0eb86eb0d3a 0x2cac1b481b70fba))) (q (q (w 0x19416b88ff1412 0xe2463e88a700c6 0x130a032c6d705a6 0x1b2a0ebc5e318ba) (w 0x26dc2cb89eb1c26 0x126c34886670bc6 0x12b42c541e98dae 0x332c1ea86eb0ada)) (q (w 0x22ec0f482450c1a 0x1a7c0eb88c10ba6 0x126c41786c30d3a 0x201c03285450bc6) (w 0x18e03182d30dae 0x19640381510531 0xfc20a8c5d70035 0x75e36c82c919c2))))) (q (q (q (q (w 0x37846758103177d 0x7a634989091376 0x68c03085d114f5 0x14e409a4061824a) (w 0x9c27784f109a2 0x1bf4385806115e6 0x7a41dd86e70e2a 0x15f459581d71182)) (q (w 0x83444588bd07ae 0xda416b80db14b2 0x17447f837d06e2 0x229c4308a0900c6) (w 0x18c479805c80c3 0xaec2c2805283af 0x15846ec83eb08f6 0x16fc1d380970726))) (q (q (w 0x75c1de87dd0686 0x229c403806110c2 0xda451d879a80a7 0xe9c02985f1031e) (w 0x18c02e88a703ae 0x2f12029c0610686 0x14c41788070b7e 0x18643083bd0fba)) (q (w 0x2c5c30a866f13b1 0x2a3449288bb013a 0x230436c83f10baa 0x201c1f280610bb6) (w 0x14ec04b8053105e 0xe9c453806300ba 0x18643083bd0fba 0x201c36c83471acd)))) (q (q (q (w 0x17429d809700a6 0x1845e288a700c6 0x20bc43083bd0fba 0x18c02e88f300a6) (w 0x1b641a383ee80c3 0x7a41ef809e83d3 0x75c1d383f1059a 0x218445e88c10db2)) (q (w 0x4a4132836900a6 0x17434980610d5e 0x2bcc092406180c6 0x20bc2ed806083af) (w 0x6ec49d405380a6 0x38c417b406181c2 0x6c02941e981c2 0x8c402f8cec84e3))) (q (q (w 0xabc5d581f301f2 0x27fa18bc8a700a6 0xc5c0a888b9194a 0x14c2ed882f0682) (w 0x4443bd41518c66 0x1945b64317822e 0x9c402981510c66 0xf2c47a87dc80a7)) (q (w 0xfd415688c30bd2 0x6c43086d907e6 0x230a032c8c10592 0xe9c1c4815191e6) (w 0x1941a188c10db2 0xfc4156815084e3 0x20bc16486d904e2 0x97c0a941519182)))))) (q (q (q (q (q (w 0xedc2f781ed1176 0x9f40a880b31332 0x8c6b480cd0bd2 0x26bc5ff88c3036e) (w 0x9c41f88369055a 0x14c4458807117a 0xb5c46082c90db2 0x218441780650686)) (q (w 0xaa468640658036 0x3a2a0a8c2d70632 0xedc0a8415381ae 0x5460dd81b91376) (w 0x6e63ed802f0fb9 0x29212fc3690619 0xe2c186427180de 0x7467442ad85c6))) (q (q (w 0xb5c18c82f503d6 0xc662e6876483d7 0x141c4e885bd1159 0x229c08387fd1602) (w 0xe2e1068c288713 0x22aa1c9c12d0c5d 0x3fc3ed43bd8bae 0xf4619e88030b62)) (q (w 0x178c4018a8b16fd 0x2a2a1e8c3d1105a 0xb4c5c043d58bc6 0x13fc646802918fa) (w 0x233c28588c287bf 0x142c5c043f3916a 0x2182205c2d310ea 0x102e205840f8a1e)))) (q (q (q (w 0x22dc244c50d1151 0xfce1f9840b0937 0x2b440ea8ca51349 0x22143f4886f018e) (w 0xf7e1f983df119e 0xd045688c6103a9 0x21bc08d87e9018e 0x17446788850fd2)) (q (w 0x143c03143f389d2 0x1f2205c4e900c7 0x218c41884ad8bb6 0x2152205c44b0816) (w 0xaec46383ed1aa2 0xd046028d0703f6 0x218c56c868f0236 0x18c40588b70fbe))) (q (q (w 0xfcc22584e90816 0x143c43c406387be 0xfcc03183950817 0xefc1dd83df09d2) (w 0x18e1d3827d0766 0x307213ec0390649 0x19b416043df853a 0x11bc0ef43f38cba)) (q (w 0x130e349853109e2 0x77e5078b0303bd 0xddc1ba83611185 0xdd623985fa86c3) (w 0x2a12269c1cd0b55 0x105636a841518da 0x220434b81bd06e9 0x24ac51b4237846e))))) (q (q (q (q (w 0xd861b0887686eb 0x150e3de89971185 0x10fa2a2c19d0f09 0x2c5222dc45b026e) (w 0xe1c2538405095e 0x129e20b86f909be 0xb6a2b0c5d5105d 0x3b415142db833a)) (q (w 0x263c07685ea8547 0x105c0c9819d0f0a 0x132416d80be8b07 0xa42b0836c85b7) (w 0x160c01b81d88ac3 0x19ac09485270f56 0x17f431e80c70b82 0x30b462c83e10bde))) (q (q (w 0x105c34182db0b22 0x111425784bb0992 0x32c49d8a4e85b7 0x149c1b487ab07ea) (w 0x1a4c09489991786 0x86c2bc8c2d036e 0x18f432183050aea 0x26f42f785fd0c8a)) (q (w 0x148c6168c5918e2 0x143420b86830df2 0x86e16d820d088a 0x50a182c3c30f0d) (w 0x19641ba8b4d171e 0x1eac06582f50312 0x149c29a852b06fa 0x4cc28681291332)))) (q (q (q (w 0x17bc16d81cd036e 0x2ba1e1c6430c7a 0x67406587a1012a 0x160449285271932) (w 0x1a0c1e185a71102 0x86c20b84c90952 0xb6c0e681b70266 0x364406580c28787)) (q (w 0x105c1bb832b0187 0x30e06182f687eb 0x1512222c5990b05 0x3982291c549132e) (w 0xc121bac37519ce 0x32c19583750682 0x78c22285230f56 0x18f4321822d0466))) (q (q (w 0x16ac4be85ef0c8a 0x12ec26483c3133a 0x105c16d844f095e 0x28da10dc50d0436) (w 0x86c16dc4b90052 0xe1a10dc50d0992 0x218a182c4df09ba 0x6dc3c1893b03f2)) (q (w 0xb244ca82330aae 0x1efa1bac32b10f2 0x32c06987ab0a92 0x9841b881ea8787) (w 0x23a45ff893b1716 0x21e41a08863020e 0x16541e1832b06ea 0x32bc464844f082e))))))) (q (q (q (q (q (q (w 0x22dc16188cf041a 0x12ec25783050436 0x218a0f5c5110a1a 0x8b419f81e319ce) (w 0x73426986450466 0x22dc227841703d6 0x12bc182821b0a1a 0x1efa0f5c5110976)) (q (w 0x32bc0c782a38546 0xc1410d84c90f3a 0x111628884bb095e 0x2a0442e83710211) (w 0x2e2c0c288f3012a 0x11141e188b10656 0x223c20b883100ce 0x13243ce8caf1192))) (q (q (w 0x143416188cf116e 0x12ec25783050436 0x3943d540678a22 0x63c3df44458a92) (w 0x32bc03381eb088a 0x12bc182821b0f3a 0x19e28884c90976 0xd04116885310c5)) (q (w 0x1b4228837500b6 0x11143d580eb0f06 0x21e416480670a92 0xb0c46783c30656) (w 0x16e28884170a1a 0x19540db8bc90d59 0x1efc1bf82a71a92 0xb0c467841700b6)))) (q (q (q (w 0x21e202dc5110a1a 0x1e0c036851f0322 0x1be43d584e701ce 0x1ac20c7c511082e) (w 0x63c29384f904be 0x143416188cf0d06 0x105c26985ef0a22 0x16c0e6899d0cee)) (q (w 0x16e288805b0546 0x36a412b86df18a5 0x3b429282ad0686 0x143416186830df2) (w 0x73420b8d810a22 0x7ae0368e6e831f 0x1eac27380e708c2 0x389c657818f0aca))) (q (q (w 0x19c20b86f9039a 0x16c288850d0586 0xdfc4cc88ce831f 0x143416188cf0f7e) (w 0x394230421b8a22 0x7ac37c821b01d6 0x1eaa10dc41700ce 0x17bc10d825f8b32)) (q (w 0x105c71385ab195e 0x16c28682c3119e 0x1f7a10dc511031e 0x31ec12b83a7153e) (w 0x19dc30a8629125a 0x17bc2d3864b0cde 0x3943d585270252 0xda443c87bf0592))))) (q (q (q (q (w 0x1a0c06183f51a92 0x143416188cf116e 0x6dc288818f1b02 0x105c03381eb08c2) (w 0x30e10d81cf0df2 0x29f4431810713a1 0xb243258ca90c2a 0x19a433b83f510f2)) (q (w 0x32bc56b81370bfe 0x63c10d81b70186 0x22dc033868300b6 0x144428682c3119e) (w 0x245c25381cc80b7 0x19d426e899d15ae 0x3ac202dc68300b6 0x137456b8387182e))) (q (q (w 0x1a0c335867509be 0x97a061c51100b6 0x17bc30081d9006e 0xb0c46780c300b6) (w 0xcca061c5110a1a 0x3164758418f87d2 0x16c20b86830186 0x30b475740c38a22)) (q (w 0x144402d88310186 0x13c026833a8187 0x1645e341eb88a2 0x18040e985aa80b3) (w 0x3b40a387be8437 0x4a435685270f56 0x19a433585a70bde 0x1a4c06184170d06)))) (q (q (q (w 0x144428682c3119e 0x1e0c1018e0684bf 0x1eac35080e704ae 0xc140948527023e) (w 0x305c2c485ef195e 0x1644616813718b2 0x30c10d825f1d62 0x1be416188cf00b6)) (q (w 0x144428684170d06 0x2c442de874680b7 0x339c6788b4d13a2 0x4a41dd85350a56) (w 0x41c189809111e6 0x17bc31980c70187 0x3b208fc05b0bfa 0xc143d580cb1276))) (q (q (w 0x328c3a381b7090a 0xc4c04886330b2a 0x1754101c50d117a 0x1ef449288f30776) (w 0x149c29b85350a56 0x47c461882f0252 0x17fc2f7805b0a1a 0x1a5c142411f8bfa)) (q (w 0xc4c04882d70166 0x4a429585350d26 0xa1607683a084bf 0x50c49280930405) (w 0xda414280b304be 0x14d429587bd1332 0x3fc09485270a6e 0x24428688bd1186)))))) (q (q (q (q (q (w 0x17fc2f7805b0626 0x30a049c11f0bfa 0x16c04985ef0c66 0x27442de88e08187) (w 0x41c5808ce719e2 0x24e2fe80930186 0x339c67885050175 0x119c1b040c3820e)) (q (w 0x35c061411f9186 0x352101c20d023e 0xc4c04880d70186 0x2cd432d80b505ae) (w 0x80c34980b31102 0x32c3d582f10a4e 0x83426982d71276 0x19d462c80670a1a))) (q (q (w 0x6dc34185a70b1a 0x2d620b80930b56 0x87c4e881e7016d 0x1a4c3fe83e319e2) (w 0x41c2ea88db11c2 0x2dc0248178816f 0x316405a8bf50052 0x143420b86830126)) (q (w 0x1374253404980b6 0x4a42f7889a8127 0x127c25c40b58592 0x230c43787e91386) (w 0x14341648189016a 0x105c024805b00ce 0x17f423340b58a4e 0xbda05ac067016a)))) (q (q (q (w 0x156c0db811f1ad2 0x1a942fe8d4b0052 0x2de033850d082e 0x894159898508a1) (w 0x16ac36f86510c8e 0x19c288868318b2 0x35605a80b7082e 0x2dc29381291451)) (q (w 0x3542f780b500b6 0x149c094886e816b 0x258c5918406816f 0x1f2416685e50a92) (w 0x67c44281930972 0x2dc2cc81890fd2 0x352c4ce85ab0bde 0x12402d84171c4e))) (q (q (w 0x1b7c6e3818e816f 0x191c334867717da 0xb6a06ac5a70c96 0x17bc09487e9170a) (w 0x1be4217849d01aa 0x114400382ed0d06 0x19c20b81d9005a 0x149c05a850d0312)) (q (w 0x356288805b016e 0x29b418e83291401 0x150c2c889310d1a 0x3468b843f0a3a) (w 0x116c279805b01aa 0x19c20b802d08a2 0x2dc0ec80070a1a 0x101a06ac683016a))))) (q (q (q (q (w 0x21c419d804d1a82 0x261431884510aca 0x169c30a86690cee 0x3334656826f0412) (w 0x35412283e10c02 0x19c28884170d06 0x13605a80b705da 0x17f40148c5917e9)) (q (w 0x143420b8683009a 0xf8c1bc404d816a 0x121409385190d26 0x36446b1836902ae) (w 0x6243d985590a92 0x2184014886f132e 0x6dc176804d0122 0x16c28680b5016e))) (q (q (w 0x13627c85270092 0x175409480cf10cd 0x94c26940b5904a 0x2184014886f016a) (w 0x12428684170d06 0x191a05ac04d0a4e 0x149c09485ef190a 0x12ac2b086df018e)) (q (w 0x18cc05a803900ae 0x13e403385110a1a 0x3b458d404d809a 0x73460b8d34816b) (w 0x267456b866b060a 0x1a0c05a8c990f56 0x16c024804d082e 0xb45158450816b)))) (q (q (q (w 0x267456b84cd0126 0x105c3418c990f56 0x1434430804d00ce 0x398205bc0b50092) (w 0xcac3bf88590bca 0x2dc06580eb01ca 0x265c0c487b30fa6 0x2184014886f016a)) (q (w 0x12402d850d082e 0x16602c81ea816b 0xbd205bc19d0f15 0x150c21180c78fe6) (w 0xcc46d8818a819f 0x11442368227043a 0x19c05c80e5019e 0x17f40db850d0196))) (q (q (w 0x169c30081d900b6 0x2d44ce8037082e 0x2da05cc6f90d06 0x1be405c840308da) (w 0x169c30081d900b6 0x267401b8683082e 0xfd41ab88768173 0x114421180c71186)) (q (w 0x76405c81f900da 0x6dc01b85fd0c02 0x105c341899d0b4e 0x13d406580b500ce) (w 0x338402c40b98a1a 0x150c46180e50ef6 0x19dc33480b500ce 0x143402d8975006e)))))))) (q (q (q (q (q (q (w 0x168c0268417036e 0x5140ec40c78172 0x18541d380f9195a 0x31c36586cf120e) (w 0x2d403382f50caa 0xdc0db80b90196 0x2540578924806f 0x265c34b87c30252)) (q (w 0x32c07585a1015f 0x23ec64187e8818f 0x101c02c83a71b62 0x230c0c987c901ca) (w 0x2ba067c6770cd2 0x338402c840701ca 0x180409980c7019e 0xdc6a585ab0bde))) (q (q (w 0x2e433486770b22 0x143420b86f90196 0xde05a805b00ce 0x1144211850117e9) (w 0x24c0e78c17005a 0x2b5c33584cd060a 0xdc64c87ab133a 0x19c28684170d06)) (q (w 0x4fc0c54037809a 0x36c4228806b0102 0xc1420280590862 0x2b5c2c4866b09be) (w 0x1be464c87ab0bd6 0x13402d80670d06 0xdc17084170436 0x289c02d404d816a)))) (q (q (q (w 0x3b405a863300ae 0xcc201bc037009a 0x2742026c419021a 0xdc44c40598c2e) (w 0x140c08383c080b7 0x1d1c05684d50e62 0x144405f883080cf 0x24e0e9830c8103)) (q (w 0xe42056c36b0429 0x346c32a83690d8e 0x3a40af40af8d96 0x1b4c2c540b580ea) (w 0x2fe12d89ae8173 0x31e040803f09b5 0x14c409486350d95 0xfc417803d1062))) (q (q (w 0x20ec063883d0d26 0x348c0ed403f8162 0x6dc50d40b181b6 0x36c2d385a90812) (w 0x33e2c984f0818f 0x142206acb270b51 0x39634784e3022a 0x1164dd80451211)) (q (w 0x209a086c9fb0619 0x204416819f007e 0xfc05e8830807f 0x204287882e8103) (w 0x27201fc03f1062 0x3841e240818d3e 0x1b4c1c886c2813b 0x3862ed831a817b))))) (q (q (q (q (w 0x14a08fc55112bd 0x49e288850f04ee 0x16d209fc56d1d4d 0x6bc1864145883a) (w 0x2c3436041798366 0x388c4dd418b8d7e 0x1874246418f8776 0xf3c62f41b387ba)) (q (w 0xfa0ecc11d03fe 0x40c37141e78a82 0x10453d41eb81f6 0x1c1c0f58a3f19da) (w 0x1f22101c4870e02 0x2182104c3550c9e 0x86e431885f007a 0x1e6a101c2d70405))) (q (q (w 0x22da10ec799005e 0xb4c4304225833e 0x1540be425b824e 0xec09f814480ab) (w 0x61c3de879b0fba 0x19c434e81910336 0x153444e8a930cde 0x17f412d88770da6)) (q (w 0x37b44488b72828b 0x1b2c1da86150fba 0x2a4c348869d0d9e 0x97e12d88770da6) (w 0x151c22980df1341 0x6040ca87dd0f36 0x15442e287bd0966 0x229c12f85270aaa)))) (q (q (q (w 0x96c43b8807028a 0x92c65c40df86d2 0x155440088070402 0x37e06f86d318ba) (w 0xc1a0a2c233007d 0x73401f418187ca 0x28636a80a0832b 0x12643180491151)) (q (w 0xfa02dc05b01b9 0x265401f40dd845e 0x8061a78b5e839b 0xfa117c6271895) (w 0x15bc65742338bb2 0x18c6f0425f8ae2 0xccc0f9843880c7 0x9be19f82e11aa6))) (q (q (w 0xa2a142c8f30fd1 0x64420f428b8116 0xb6e0c387de8547 0x67c5a342ed833e) (w 0x1e6c01e879885e3 0xc762ea803e860b 0x86622188050431 0x10b42b987d90372)) (q (w 0xca617087e90af6 0xa1210cc2e10431 0x61c19483a70d4a 0xcae5648c96850b) (w 0xcac21c83391d59 0x4543ec80e908d2 0x1f7410c828505ca 0x61c3e682e1007a)))))) (q (q (w 0x16e137805a822b 0xc243e6848f1592 0x1f6c1a980ed05c2 0xca46708187022a) (w 0xf454e4115830e 0x61c08a868f0fba 0x2c9c08b8bce822b 0x258c27e83f3079e)) (w 0x153c07685c9091e 0x19ac32e814105c2 0x433 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,123708011634800),(15,382835106726879237),(20,16980287575),(21,954846144130785364),(23,16979255381),(24,8154397711225463095432),(27,16175112405),(28,127008962437172),(29,1153060607123234868),(30,15100207189),(31,1376296),(33,139103723774005),(34,34088551882759),(35,131956026753228),(36,8892362091000188633172),(38,69218124440399974285623348),(40,68914638489795267929342052),(41,1013427578131193942),(42,8191210144476133769351),(43,106115153920052),(44,62129319895062),(45,609136020422203699673515139124),(46,138552828133500),(48,382836208453361669),(49,558513431587323951),(50,8301998709599944491048),(51,10231749296971511873197092383078147579737171935262),(62,139101174423664),(63,16107708528),(64,9334921798840124416052),(65,62871669594184056575164548),(66,9961593115210722435078),(72,1491011),(73,73752924452052736723288116),(74,68723033874452),(75,1013427578130890780),(78,55531041890309),(79,32038858784290777862602780),(80,9335137974922450845748),(86,35738087759892),(87,76473561164703734436839509),(88,563009882509713444),(89,68723168157741),(90,8117414155483543019572),(91,657604719426961505),(92,9335137992517187502288),(93,459414994438914052),(94,76473450484242045186842676),(95,270246217769164845),(96,9445818439364641046580),(97,47832447123460),(98,67074706038837),(99,9003074083391569305653),(100,100066162122806),(103,604183958513105483256189067284),(104,459414994439020584),(106,73753182891143743268864134),(110,828753601908244520),(111,9335137994716412035158),(112,16106651689),(113,86321663205428),(114,999917328065290387),(115,117107988783156),(116,86321663090740),(118,117108525670452),(119,117107988668468),(121,60477502054422),(122,954845044417790005),(123,563000535318700052),(126,563017030140862524),(127,450591),(132,262462633466165444101101944862),(133,5838921759),(134,604171565252566992884712636468),(135,37783101124387834624802822),(137,7932964730244871258176),(138,68008866579387619956236340),(143,9445872508951267483836),(145,127008962699303),(147,139103321989175),(148,8389492828),(149,932341890560434312),(153,67),(154,279806488733503503622994321452),(155,1099010815733571789),(156,1135024766794563636),(157,12013690932),(158,981889732597473426),(159,9445746396615620681873),(161,2535563670948496279326199803904030),(162,828759099466383400),(167,5192903521998979395646350729404573),(168,32038969437732522105815077),(169,29140413915141),(170,4132561619850535206916),(176,4612163453319907917855),(178,557121078272726585324201902213),(179,9445746396065931976861),(180,544756488549490770724527513745),(182,131955690438752),(183,9224385467181551575197),(184,549493036447866899),(188,1098981674111369268),(192,7121271964953813876788),(193,76171329606201894363226164),(197,633901773896676373164203671724),(199,67073900716079),(202,125905154768936),(208,9335137994714264248482),(210,139103523487844),(211,1966243),(212,1002760449472315026431912878101),(213,5132068668962635871980456785469597),(214,76472860080309007312625748),(216,596756921707370942176278249524),(217,563006584109260870),(218,16980418723),(220,1139528367697281054),(225,10773348923201055662084),(226,95119098552372),(229,92919806599220),(230,8892199939422297325608),(232,828757449729155124),(233,125905692565556),(234,138554573111420),(235,14647012062338702442500),(236,7932924208295196221575),(237,50583239565348),(238,4612172442925298786324),(239,309518863138878024112683712532),(240,1026915284114505781),(242,8052379075887457752606388582162453),(243,1031427681042202664),(244,46733271146501),(245,1751936542622015492),(246,17614360195764928077450771906454241284),(247,10847144907794660253702),(248,127008962699389),(256,7382474811),(257,252569994295951702154946084868),(259,563003285440184340),(260,1135023664799686749),(261,1035927981531652230),(263,2398355985748178935849),(266,32989308690452),(267,9335178527112722612397),(268,611610389343472917038935285812),(269,963886880704430134),(270,1139528367697166352),(271,6107619350),(272,68726389661778),(273,9335065897534787518516),(274,123159664312385),(279,1085494518219137190),(281,1376357),(282,9445818463007295275182),(283,110016861775403971802210345),(285,1139543211977056432),(287,1139543210634780829),(288,609124836751513567388557918260),(289,307041168638452088749129302044),(291,1035927981531652233),(293,1085469776657268881),(294,1013427578131185728),(296,1139543211641413805),(297,15905824860),(298,1139514613868953628),(299,102266259734690),(301,1139534415145738326),(302,56628540227631),(303,8265145765949974241376),(305,824251101389160478),(309,1080987620459790493),(312,936828446616682629),(315,139102448705591),(316,2150098845719558045365482201071620),(318,8523219974117707382825),(319,139104327958615),(320,1139516820878950452),(321,67074571862063),(323,1080987619855040599),(324,105563720261696),(325,8486258970463684403343),(326,103915459944500),(327,855785096552194183),(329,2515281253486199497524266913726486),(330,105016045478050),(332,1080989267847995444),(333,1139533865390080096),(334,1080995317578129614),(335,15436906659),(336,8080633274370178130068),(337,10604478529),(339,68723033915421),(340,30240126918697),(342,9002853371271070253108),(346,1080964527896445060),(347,9002857885867223318580),(352,9002839868169239298100),(353,139103255052384),(359,97311141625911),(360,37388999905275950695666966307821125765),(361,139103321989303),(365,123155906297921),(366,1040432129908023431),(367,1099005318040682629),(368,12282388532),(369,12550823988),(370,9076653869361651695668),(374,15033679937),(375,131955690438742),(376,15033663553),(380,7382360095),(381,1040455773166428295),(382,8449568153646620778548),(383,134702859493428),(384,1085493419445690420),(385,8302016734450324480084),(386,1013427578130792464),(387,846777896022474804),(388,9002857885867223187508),(389,106115557072948),(390,9002857882567748780084),(391,6936691930377072246836),(392,15100198996),(394,1035951623716372582),(395,7896030709700805820502),(396,1026900988382969959),(397,16107044928),(398,1376359),(402,1026874047126208553),(407,5839003679),(408,855785096552431766),(414,16980549684),(415,101717107875892),(417,106115288604724),(418,105565532897333),(419,101717040758837),(421,105565532782645),(424,923325345322639495),(425,16443416628),(426,954848891298914397),(428,1085494518219399334),(429,138555311210685),(430,7822090597270244720668),(431,139103724937421),(433,16443547700),(434,9335178530960543686844),(435,8892344049661161619596),(438,139103657705574),(448,9335178530961013309619),(450,1112515566226948150),(452,117661971939383),(453,126458064961577),(454,8523251546600273862791),(455,1139514621251829917),(456,139100905775156),(457,8855153314043402436740),(458,1139528367697559616),(459,1139542661952815261),(460,563017027187785773),(462,139100905906228),(463,9334881264244320534580),(468,7932928714642998607924),(469,1819512527936544812),(470,10470162497),(471,9445872513898733871156),(478,125358553571412),(488,76473450376138052816265268),(489,139103657795686),(490,9335137994714264125492),(493,8191286718314182787217),(494,8389271631),(495,1080990919531618510),(497,68727664812109),(498,106115556941876),(499,9002857885867558862900),(505,1112490274037334068),(507,80273342496835),(508,7932955736241568268423),(509,9002857885867223064628),(511,1130524467044843668),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(517,118210385674304),(518,9335133482318476582964),(519,123707272642614),(520,1459221259950268420),(521,7084401000295847854108),(522,9335137974922450845855),(528,125357210992681),(531,4021845122214286106644),(533,1468229558850871302),(534,9334881264244320411700),(540,851275997957562420),(541,9076838540037728886919),(544,626473226597592426628607352980),(545,8523364137141049639047),(548,846777894210412596),(549,712789),(550,9002839868169843277876),(553,1139514621251829812),(555,9002835359620735737908),(556,15053020595190753755202),(558,923326993851793540),(560,932334193106534532),(561,9076626847213594787892),(562,986377388634980484),(564,8449437545956878884916),(565,1022420481855488052),(567,68727664648261),(568,968361341596360756),(570,604183654732187160241427783732),(571,134698496589876),(572,1139516820879081524),(573,1080950232232017972),(574,73751559392985784054349876),(575,968380035038961716),(576,869298640253255708),(577,77380587498732847335899188),(580,123159731503188),(583,64382089098034530724585524),(584,959348643239198748),(585,633889380303826197060912398352),(586,8412548518521824772136),(588,8449437548707335872564),(589,123151745466452),(593,8449437545957482864692),(598,139101174423593),(602,8449437548706731819060),(604,138548129792097),(607,869298643609600052),(609,309518863323345464849779228692),(620,14351972260597132320786),(624,1153060607525888052),(626,959367337286344756),(629,1112492474402897972),(635,7674561686727914750087),(637,75566940623001156706558099),(653,9335178533710127669300),(656,33854018585804027250196524),(660,56826302639865358808408116),(671,76473450380641657678979229),(672,1031427681043161140),(674,85771571437596),(681,9002839859916190416924),(687,1112492474402766900),(689,1098979475088113716),(691,9002857885865813893172),(698,130857387475110),(699,76472970819325192528101428),(701,1139511871331786804),(708,125909249073204),(711,213861857525859),(720,138548935098465),(725,129757741613220),(732,56630687752214),(740,959367886638841884),(741,959370087072161844),(743,1026943867255783465),(753,139101174472756),(754,1085473623739867271),(755,1139543212379906212),(758,1648384541343924302),(764,69217939977452939333476404),(771,1085494519158644788),(776,1135039063399170220),(781,15301697639),(785,1648379043114541134),(791,131951194325124),(797,76473782561672966346342588),(800,131956831944768),(806,1842008535035191302),(836,80273342496881),(842,4888610422728648514998616997470353),(843,68726724976693),(844,8523224525001703743510),(857,563000534513369133),(858,126459139850336),(860,1957939),(861,8301967182756440096913),(882,131956697727040),(883,1751958533056086060),(884,1787965337157812228),(885,9335034403677772824780),(886,1823994134176776196),(890,3318031),(891,1153060608666992819),(892,15369674915),(895,3318049),(897,3252517),(901,3252519),(903,3763487110844574400551),(904,1769972931565568044),(906,1783483730447679532),(907,105565330874422),(908,1819512527466643500),(909,1842030525603495980),(921,5839044629),(924,32040223973969267557703684),(927,3252551),(928,3318087),(931,2271904730338006202848682145497134),(932,14610298737421724516418),(933,14647120165776485146642),(934,224307217989731),(935,9298289548613520146631),(939,3252585),(940,2211045119104011747347490360803356),(941,125354795393052),(942,3318109),(944,80273342496875),(946,1026900988382969956),(947,954843394345042004),(948,864771401797632064),(950,1134987379439861884),(957,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(961,1008886589873487968),(964,8523220018653901873302),(965,657604719426961424),(987,8523224525002106986646),(997,8523224525002509770911),(1004,711649014467035166),(1013,5192923329041194566371423450169506),(1026,7932928714643804070023),(1028,1108017464158240809),(1037,63475505413779753958277267),(1070,2150098844208105591415721020260358),(1077,15100371030),(1080,1564782),(1088,68723436593188),(1092,1040455772025577638),(1100,15436906664),(1112,47831507435527),(1130,9076838540034976702526),(1134,16108011748),(1140,3763527634444456624148),(1145,1024062),(1146,8389058591),(1148,563009333223923780),(1151,46733271162933),(1152,1085494519158989007),(1153,67077793439806),(1155,5838888982),(1157,563003285574426644),(1158,8389361724),(1161,5839044639),(1162,869299742987010207),(1165,7932847631706153353351),(1166,9335151512112632447172),(1167,68311392817365298125914152),(1169,7932969247590541836447),(1170,1024110),(1171,8389255183),(1174,8389509182),(1176,127005875290199),(1177,8389140535),(1178,125359358795872),(1181,30240126828564),(1183,9445872508951536042172),(1190,968383332164452484),(1192,9076626847213796114495),(1194,131956697645110),(1197,105015844151461),(1198,1153060607593439420),(1201,959367336615452819),(1205,7010591510958125162646),(1212,507955),(1214,124809201172684),(1219,8892402623948336406704),(1221,127006881923134),(1222,626470505776470883335402676381),(1225,968375085894385718),(1227,68725986730013),(1228,8389492796),(1229,35737819299878),(1230,125909249728676),(1233,262473817100029646078455365636),(1234,138554573095036),(1235,76171329727819428086251716),(1239,32989040255012),(1241,1139531116677685405),(1243,1153060608063275196),(1244,968375087236694163),(1245,34088551882790),(1248,8781650092015765151889),(1249,127005875314775),(1250,126999432011831),(1252,1107986675685154966),(1253,131956697890900),(1255,35737819324454),(1258,72846082535910472508784797),(1261,77378373727307818400473245),(1264,130300517498972),(1265,73752924623181822760534108),(1266,67626139820052),(1267,50583239548948),(1272,549700692219197857197899096214),(1273,74357940935341591244529842),(1274,1153054011731837073),(1275,4501510013223724130348),(1279,126458199416918),(1283,544751954487240799467821211788),(1284,46732935602212),(1286,553978492522766356),(1287,563009333223923732),(1293,382843355278901268),(1297,1139536614974136484),(1298,105563586043968),(1299,12886179937),(1303,138001058816150),(1306,117658213949526),(1308,454893802491289620),(1310,76473561187221734990135458),(1311,30240126844950),(1312,68723168157725),(1313,995399427202392084),(1314,1031448573777313925),(1315,116558702321748),(1316,8117526762517597233299),(1318,6912925703),(1319,8523260544995784310824),(1322,563017031214342189),(1330,954848893044170884),(1332,8892267488468435869832),(1335,712723),(1338,869298643609600157),(1343,33551491928950896100589612),(1344,1024047),(1347,563017031214735420),(1349,9335137994714264338594),(1353,9445872513900143747292),(1355,126454307012705),(1356,454892702778163205),(1362,626464157218722869561510830228),(1363,9445872513900143747260),(1369,127008761372838),(1370,127008962699430),(1373,74355727132375417770549383),(1374,8523224525002509566087),(1376,549700692145365843257385468049),(1380,8523251547150365376687),(1381,8191210155471250104462),(1383,8892344050210917417096),(1386,936857587298902149),(1392,126999431929878),(1394,125357211394112),(1398,382843355748802580),(1401,1787965339640979460),(1402,869298094524989503),(1407,53198897982714666326040711),(1408,15502860343),(1411,81919321194564),(1412,53332421550148),(1413,4462645154196358469107155039518856),(1416,8389255239),(1417,626471413245720453040263413917),(1421,100066027905078),(1422,67405289081771195658018956),(1423,936845490053587077),(1426,6383334645262242160775),(1427,108312969494662),(1429,3691421727),(1431,68727060865084),(1432,9298185950420471021628),(1435,68725651243067),(1436,68727060865116),(1437,126459139588160),(1439,9298127387684947132540),(1442,131955757457494),(1443,123155772080193),(1446,107),(1447,483383),(1449,130857387704535),(1450,1085476375001964680),(1454,7932955736241568268447),(1457,8892371093253319286929),(1458,125354929610782),(1459,981902929958592674),(1461,2271899778577775274351287710793772),(1465,981902380337037398),(1466,125358687567913),(1468,626471413061253001856599474333),(1470,1958010),(1472,1139528366354497600),(1475,33539064520742),(1476,9076883578782177681577),(1477,47832446959624),(1478,1108018014988132518),(1479,68725315878991),(1480,8228216242957416915008),(1481,123709285908564),(1482,125354795368545),(1483,8523395679381877997718),(1492,8892267488468435869836),(1499,4219216619733235869011128433573952),(1500,936845489248256133),(1503,262474118076930293647676858374),(1504,55531511914501),(1505,563017030878896181),(1506,131955757334569),(1510,139103590449315),(1522,58337681405932864185581713),(1524,8188207183),(1525,138554572242985),(1527,1031445275242373267),(1531,47834259308599),(1532,5839020087),(1534,5704802357),(1535,32989040254996),(1536,35737819324438),(1539,8523251547150365376678),(1540,14647165178680061501444),(1543,47834460635158),(1545,1769950940997263366),(1546,9335137992517186986129),(1548,8301967182757513912470),(1549,712771),(1550,130857387729111),(1555,1139543212245663940),(1557,1139490979067232343),(1558,127008962683044),(1559,53332421533776),(1560,129757741752484),(1562,16980295843),(1563,131957436178606),(1565,74357129229057803179778183),(1570,7583981647),(1572,35738154885168),(1573,130857387614374),(1574,47833118335029),(1576,8892253978219175354504),(1579,125359358738473),(1581,76473413590753348012212412),(1583,7932955736241568268438),(1585,9335178535360133562461),(1588,9334921798841399500947),(1593,7674638255618497020039),(1594,562979093835259945),(1595,76171219029337837332332720),(1597,7382687775),(1598,1139528367697477686),(1599,1108012517094375549),(1600,5839003703),(1601,5839142943),(1602,1958013),(1610,46733271195701),(1611,126459139309598),(1612,1022438075987951764),(1613,936836143399403655),(1615,138553902006396),(1616,126459139506230),(1617,7896165820435117408342),(1623,1008926177124515936),(1624,1153060609002946765),(1625,262474421489161483201370275844),(1627,56628540252207),(1628,1139543212245655728),(1629,5192923329947888899567644306800796),(1630,454892702778335252),(1633,116558701961237),(1635,15503482966),(1639,2535563671855448907461402873487413),(1645,47832917008437),(1651,5838921766),(1652,262473513614020486333089488900),(1656,5839044663),(1658,563017030409134125),(1661,563009333559468052),(1664,127008761110663),(1665,9076879075184429613254),(1668,454896551270432809),(1669,17614360195764928077464284904494039061),(1672,277331515939669825596911108140),(1673,8188125263),(1676,1040457421293019302),(1677,9335151509363249086574),(1682,105561505751093),(1685,454899300049461268),(1687,59847953106111429574983815),(1692,1153054011261837488),(1693,74356059178275094828253334),(1695,16912310364),(1698,9334903781686459678748),(1704,1157564208629153856),(1707,138553901154345),(1708,138553766936617),(1709,131953609588777),(1710,1153054009516753069),(1712,7010591510957722427527),(1713,981897982156128310),(1716,963856087936049173),(1718,1035947774888738918),(1719,6936818032266821402764),(1730,8191322758108935544991),(1731,9335151509363181977757),(1743,123157516656694),(1747,6494042131301458346120),(1751,626464157218677831915835392145),(1752,860288145685758111),(1755,9335047910077265846336),(1756,981897982155915292),(1762,454899300049502253),(1763,869299743725289634),(1764,7674633752018869649544),(1768,59848580340443732211957862),(1771,2535563671855448907461402672087084),(1774,8264965591174996852832),(1777,6789226074075533926550),(1781,14905532223640260059189),(1782,9335137992517053178015),(1786,932332543772033160),(1796,382843355815714836),(1811,132506520756388),(1812,8264843975289668870229),(1827,77380587539285585618550941),(1828,596756921153919078720158818454),(1829,307041168638452088749129244700),(1830,307041168638461097597651427356),(1832,1139536613564719249),(1834,6107619359),(1842,7674638263316420632718),(1849,1130507972356915350),(1852,125359359328352),(1854,1139543212245663908),(1858,131956697989216),(1863,1139537714687279268),(1869,9076879075184429351078),(1877,1026913083816198276),(1880,126458870956128),(1881,125354794885148),(1882,125355601133596),(1883,126454306512924),(1884,126455112761372),(1892,125356539822121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0c03a802d1b91 0xf40cd87670f32 0xc12137c111022e 0x66c016803305a2) (w 0x45c088826f0ef6 0xa164b5831c84df 0xa1413785271219 0x1741b484391b62)) (q (w 0x157c1f9844d0ac6 0x5bc32e82e1073e 0x1a3418a866b0cce 0x9be34781150432) (w 0x45c18b803d06b9 0xd7401e877a850b 0x52426084f685a3 0x13c35d81750026))) (q (q (w 0x19ac333816f065a 0x131c64d416f810e 0x36c418ac0770607 0x66c182816f0662) (w 0x38c14282d10022 0x1a3c10c826f01d2 0x13da0b7c1150282 0xc3c3b381171576)) (q (w 0xb840e8828d00ee 0x11240b281568433 0x2ea4459415780ea 0x55c1b48439150e) (w 0x1d9c23480751156 0xb9408b811106ba 0x17434982191b62 0x5041708803035a)))) (q (q (q (w 0x2a1c5d488c082cb 0xb940ab83690872 0x22e402e8db10d26 0x11a421681d100ea) (w 0x55e40382e101d2 0x14a43bd804f09ed 0x118c6d8843900ee 0x55c18b82e5066e)) (q (w 0xb840b2803d100e 0x5bc08a8305098e 0xf3c02d41578336 0x172424783090f96) (w 0xb840ab835301da 0x143c0b781150282 0x4560cf879c80b7 0x1e0c22188051131))) (q (q (w 0x36c40e88499033e 0x46c23889c905ca 0x16c17682e10d1e 0x2c9455e8eb082af) (w 0x10e40e885290f06 0xb8417284631b62 0x108c0d841659016 0x303c74286b51cf2)) (q (w 0xa4423a80a282df 0xd4c24784e50116 0x36c4199816f1152 0x3a423481d100ea) (w 0xb840b280f91bba 0x115c44c40a39016 0xb846ee80e908d2 0x15020b2c68d0cba))))) (q (q (q (q (w 0x1ad47588de30872 0x22dc051868d02ca 0x4540ab819f1016 0x16e02d82ed0336) (w 0x28e04584c71771 0xd4c053895b07cd 0x15ac6dc809700f6 0x3c09e81770ada)) (q (w 0xf340088db1022e 0x99c732400f810e 0x20c027833709d6 0x1c170800f08be) (w 0x21c0088db1022e 0x9a413a80a6800f 0xeb404384c7000e 0x446d882f10322))) (q (q (w 0x3ada003c05b0546 0x1c6b0803f0322 0xa8c1708117157a 0x139400c400780b6) (w 0x3e08d8111012e 0x157c00c881b0749 0x25c24884e5089a 0xb9432e866b0d1e)) (q (w 0x3ae4007c2e1001e 0x3aca03dc3d70d4a 0xfc03d80838072 0xa8c1eb86a5001e) (w 0x16c0c8800705e2 0x1ef40148096800f 0x1a3c08d82e4801f 0xa8c00387c9001e)))) (q (q (q (w 0x1e0c8805b05e2 0xf9c0e281d31d69 0x3e3d6833d08a6 0xe9c00788f30f91) (w 0x1c3d68db1079e 0x1e02d82a30322 0xfc2ea80830f85 0x3e0038191067e)) (q (w 0x46c62f828b02f9 0x1ee1ec88f280b7 0x20e2aa86050179 0x1c19f85db007d) (w 0x9fc40488c0827b 0xfc191831f027a 0x3c0418007067e 0x1e942b5805a827b))) (q (q (w 0x317a02dc27f1182 0x15608b856b00aa 0x11ec02a83150609 0x15604182e10aee) (w 0x6ac0e9866f1445 0x20c206813d00aa 0x1c19f83d7048a 0x15600785550336)) (q (w 0xf45b986091a35 0x2b040d686170ad2 0x36c42aa83050d76 0x39cc30483648107) (w 0x2a9460c81ff008e 0xcf404180ed0542 0xf4c08b85550722 0x20e1708db1071a)))))) (q (q (q (q (q (w 0x21c0ba81490605 0x20c2bb840d060a 0xb8408b838d00b6 0xcc1c9405b9b62) (w 0x11ec111847d02b6 0xce2aa8391067a 0x16c2b581d913e1 0xce1708033022e)) (q (w 0x4c201856b1b09 0xec00686eb002e 0x37b4338869d0c06 0xcc28d80bd0da6) (w 0x1c19f83d700aa 0xce00785550336 0x1e2c403856b1829 0x2c00881a71856))) (q (q (w 0x66c0078033002a 0x4b4071815a8067 0xa1404381748077 0x5040ad80ed05a2) (w 0x31ca02ac03b016a 0x50407682d10292 0x45c35d801280b7 0x1d9c1a984fc8107)) (q (w 0x1dec2008405007a 0x16c0af80790106 0x154098812f0496 0x15601d80b50996) (w 0xb140af805b02b9 0xec02a8db100ee 0x19ea01dc4cb016a 0x5d400b8405064e)))) (q (q (q (w 0x1e4009897d06b6 0x28c2b685690296 0xae434a808b06ce 0xbfc14684391b62) (w 0x5da02ac4cb05c2 0x1aba02dc17b0642 0x153c02e869300f6 0xcc02a803b0a4e)) (q (w 0xee2878007001e 0x66c01d85110609 0x1444401403b8a1e 0x143c01d8807007a) (w 0x326c03784608077 0x16c096814d014a 0x131c2b6808d027e 0x5ac138845c80ab))) (q (q (w 0xd4423d8159025a 0x9ac023858b00f2 0x3c263816700aa 0x1c01d86dd034e) (w 0x1e92007c3d70066 0xfc01d800f0bb6 0x3e0cd8007067e 0x3c73c80391d61)) (q (w 0x3e003833f033e 0x3c19f818704c5 0x1b4c08f4007800e 0x21840148c7c801f) (w 0x15742a58d628067 0x17f406a8c268077 0x101c3178eab0cfa 0x16e663829e80ab))))) (q (q (q (q (w 0x1ee16981270efd 0x1d9a041c6f90801 0x143c3bd8511007a 0x22e02d8400810f) (w 0xfc58089c30fe9 0x1d94045829f0bb2 0x20e041808b8802 0x16a427880db06c5)) (q (w 0x1d9c29881290bde 0x21c3c184090106 0x2c9c0458e7d0eda 0x16a041c62f080e) (w 0x20c5e68c3509fe 0x14343bd40878eda 0x22c014876c8117 0x28e2ce84f08117))) (q (q (w 0xfc6e8877f1276 0x100c06d85d90b9a 0x20c61387650ece 0x21c045862f080e) (w 0x1da2052c5270eda 0x171c51e81e3139e 0x100c203868b1712 0x22c375862f00aa)) (q (w 0x118422e876d08ca 0x17343c040b5810e 0x20c6138765016a 0x2d63b6862f080e) (w 0x1a2403e819f0ed1 0x1db405280b50efe 0x2d62878782814b 0x1db404586eb014a)))) (q (q (q (w 0x21c232845d08c2 0x20c6138318814b 0x2f63b6862f080e 0x100c05e8dd10465) (w 0x101c0418c270eca 0x2f63b680870c5e 0x644c6899b0ed1 0x78c0c481930fb2)) (q (w 0x143c5c48ab30f06 0x18bc20184071ada 0x15416b80a50cba 0x22c37580bd0efe) (w 0x119422e84610eda 0x309c3b285cd010e 0x1db431784070106 0x149c05181da80ab))) (q (q (w 0x20c613876500aa 0x18bc3b380db080e 0x1c02ac76d0116 0x1ee3b6807b0ed2) (w 0x31a2043c015010d 0x46c18b40a385d6 0x2f62b5825e814b 0x2a2a06ac19b0229)) (q (w 0xd4c0c14115836a 0x260048050822f 0x9da028c2e10481 0x177c688411f8052) (w 0x4f62f087468263 0x77209fc5df16d5 0x1a4c141414986ee 0x53621281b28297))))))) (q (q (q (q (q (q (w 0x4d200fc0d9003d 0xaec01f40d987fa 0x55e15e803e826b 0xfa0acc2bf007d) (w 0x71401f4165838e 0x5be157803e82d7 0xfa0bbc2c7007d 0xd0401f417b8592)) (q (w 0x69e1a1803e8307 0xfa0d5c2cb007d 0xac401f41ad8566 0x1ce039803e8363) (w 0xfa034c069007d 0x72c01f406d80da 0x6d619f803e8367 0xfa0e2c1f3007d))) (q (q (w 0x7dc01f41c783ea 0x7660fe803e8397 0xfa0eec1fb007d 0x73c01f41c98392) (w 0x1c6038803e839f 0xfa0f9c227007d 0x8ac01f41f583f2 0x7e6114803e83ef)) (q (w 0xfa0fdc231007d 0x8341a4403f845a 0x7fe106834a83fb 0x50a106c20d068d) (w 0x5ec4ed4143969a 0x67c3b486d5034e 0x3fc0c987d90032 0xbc19280870c5e)))) (q (q (q (w 0x1543b6808b0ece 0x118423286eb016a 0x1db4043845d0116 0x63403d87828433) (w 0x1bac2018d850fb2 0x1174045846108ca 0x1dfc3b68087080a 0x6d4517407b8432)) (q (w 0x1f6405e80a5064a 0xbc03d86cf076a 0x1a3c33d86910ece 0x22c23084650dd6) (w 0x1dfc19e82e108ba 0x21c20284070432 0x302017c76d00aa 0x1dfc01787690daa))) (q (q (w 0x1543b6862f0432 0x20c203891d010e 0x1db402a833d0c5e 0xd8c0ca85ac805f) (w 0x1ee0db81da80ab 0x1ee03d82530b55 0x152043c915029d 0x14c4203808300f6)) (q (w 0xdc3b3407b805e 0x1ee05a862f00f6 0x17543c0868b18fd 0x100c017840700f6) (w 0x22e0ee85c680f7 0x1d9a052c07316a9 0x29405b40c18a1a 0x18bc041850f195e))))) (q (q (q (q (w 0x1184232845d0806 0x2de34185ac814b 0x18bc2ec80370ec9 0x22e346808a829f) (w 0x1e0427f8cc700f5 0x8662ea85d90eca 0x17bc50785310169 0x6bc2d5802f01b6)) (q (w 0x29205ac08300f6 0x864111c4ff00b6 0x1d9a05ac0b5044f 0xdc02d4229829e) (w 0x2d43b384ff014a 0xcc202dc62f0432 0xf24052c1dd0306 0x8ae0e28a748433))) (q (q (w 0xf244c9833107d6 0x8b618981830236 0x1c4408289070731 0x30c1e0872b1826) (w 0x23cc540869301ae 0x8ce04a81088463 0x22040a782311276 0x1e0c0c488f31502)) (q (w 0xbc02d877b0a22 0x2662118c3f70ec2 0x60c1f583690b36 0x1d940e080c30efe) (w 0x20c317817b016e 0x1dec47983a7080e 0x53c0db802f00b6 0x1e0c0cf87690462)))) (q (q (q (w 0x112c3bd40b78a22 0x2dc3b3805b0383 0x2de02a822280b7 0x88e02d84070106) (w 0x88c13e85d50f01 0x143c3c1805b09fe 0x32c2f78cfa8447 0xf940d781790b5e)) (q (w 0xc940fe836300f6 0x13fc02d84070106 0x1e0c11181930032 0x2dc060802f0a1e) (w 0x6602d84070106 0xd8c03d819f0aa5 0x1e0c0c98019044e 0x70400cc05b0a1e))) (q (q (w 0x64580877a80f7 0x22c08b8402816f 0x2dc3bf8057036a 0x1a240a785cd0f02) (w 0x16c01786a5080e 0x19a017c07b0ece 0x33c41f18b4f0916 0x24cc4798a81124a)) (q (w 0x1d9205bc10b0d26 0x1ec114402f805e 0x101c02d802f00aa 0x243cf402f8106) (w 0x2b3a004c7c10fc2 0xbd202dc0750356 0x20e06b8125003a 0x176c0ee84371a31)))))) (q (q (q (q (q (w 0x30647581d5134a 0x114428785a518ed 0x132426280d4822f 0x7ec0c18885022e) (w 0x45e01b805d007e 0xfe46d881870fd1 0x564442825705ce 0x1b408b817b035a)) (q (w 0xdc470805d0baa 0x45e06088211a32 0x5cc442818d0fd1 0x143c5cb8183119e) (w 0x47448d83f90886 0x171c33b806d00ba 0x53e21b81dd0d1a 0x77428689311185))) (q (q (w 0x236464f85d9029e 0x7d41028d56829f 0x45c21a805c82e7 0x5cc060814f006e) (w 0x7cc4dc80188183 0x12e44674019805a 0x174016c0730a1e 0x143c4674117806e)) (q (w 0x7320b9c19f029f 0x5cc44241798306 0x23842ea811702f2 0x45e01b805d156a) (w 0xbc22f874f09f5 0x30b420b81cf134e 0x2ad42e1805d0d06 0x176c3468d190b22)))) (q (q (q (w 0x45e08b88eb03aa 0x230c08b8931193d 0x21c45ae41af8a1a 0x143c467818d0fd2) (w 0x19dc30a8179110a 0x1a3421985c71896 0x6bc02e802d00ba 0x23644d28c9f0bb2)) (q (w 0x5946e3402d822e 0x45e0c180dd180e 0xb60ee80c10059 0xcca060c1a707d9) (w 0x12c05341658306 0x3b40c0404b8156 0x2fdc2dd8a3e814f 0xe22055c657020e))) (q (q (w 0x10c1b64181807a 0x19dc46a418d89fe 0x3e41988337074e 0x6be34681dd0d32) (w 0x70621b81d90ae9 0x7ce2c881cf1489 0x78412b82e7022d 0x7ec06e813502de)) (q (w 0x5640a2411783ba 0x5660ac81f6840b 0x7ea111c1950969 0x9449d4227826a) (w 0xdc410a4025804e 0x8a60ee8d18842b 0x8c61d9861f1259 0x1744120c0371199))))) (q (q (q (q (w 0x142122c8c70d6a 0x14618584bf038a 0x13c12b816b0289 0x1fac08a404f838e) (w 0x219a0d0c1a10bfa 0xb4c42f425385a6 0x7da12fc875024e 0x34017404f809e)) (q (w 0x28fa006c0170026 0x9ea009c03f03c6 0x5e0e4807702ae 0x19f430581c90b51) (w 0x9b4139814484c7 0x9ae0b583e684cf 0x6d40fa811d0751 0x6d41ce826a823b))) (q (q (w 0x224023426b867a 0x11e02580a900f2 0x77a025c08d0019 0x522044c2d70d66) (w 0x5a0efc2150262 0x5ac10240178c16 0x9b60c987a8840b 0x16a420486770219)) (q (w 0x17bc086c3630b56 0x2c008807a84df 0x1684467407b802a 0x9ce2e888c084e3) (w 0x231a13ac1890fd1 0x5dc1f5427b8ba2 0x9f411581fa84fb 0x8ae0c1817700e6)))) (q (q (q (w 0x51213ec03d00a5 0x9ba141c17700e6 0x1ec401426f86d2 0xa16141879080f7) (w 0x23e2145c0db19f5 0x16a42d685ef0812 0xa462c8819506c6 0x76403481191a5d)) (q (w 0x111c0724069887a 0x1be037806b016a 0x30ea05ac2111275 0x33ea08cc62f129a) (w 0x462067c531019e 0xa34049407b80f6 0x11ec2fc409386c6 0xa3617189f28233))) (q (q (w 0x33ea08cc3e50231 0x1aaa14fc531084e 0x2cda132c6af04ca 0x75c38a42a386e2) (w 0x2c008802e83af 0x73c0a2400b802a 0x2bcc51f401180e2 0x314402580a8802b)) (q (w 0x12c25b800c8097 0x8b2054c1ab18a2 0x7240a241cf82ee 0x1b2c50686d08393) (w 0x17f42c880c6855f 0x80412142b18cfa 0x83c02282788403 0x4c2107c2a90762)))))))) (q (q (q (q (q (q (q (w 0xbd213ccc751a12 0xe02159c2f31c9a 0xb9c19a42b98ce6 0xaee0058db104ae) (w 0x17f409b8d870019 0xafe1e988c6857b 0x5a162c50f1189 0x143c45440178746)) (q (w 0x21e42988884858f 0x2c4a165c8750593 0xb460058251122a 0x9d2172c1b11b4d) (w 0xfc20e7c4b9039e 0x1d407a42eb8796 0x93c0518a071b5e 0x2c1cd8be507d6))) (q (q (w 0xe6c04382d08147 0x2752043c00b04a2 0xaea07ac00b0306 0x8b408d813502de) (w 0x1c52116c1830d1e 0x32f2127c37106fa 0x54c0aa425193ce 0x13b427886ab0cb2)) (q (w 0xaee06d89e501b6 0x245212bc00b04ad 0x2c4ed42d18016 0xbfe005838e85db) (w 0x29d2181c00b097d 0x2c22943058016 0xc3e005848e8617 0x2f9218ac00b16cd)))) (q (q (q (w 0x2c5bc43178016 0xc760058dc68633 0x392218fc00b1b61 0x2c72343218016) (w 0xc9e0058aa48647 0x14fa194c00b1b5d 0x2c503432b8016 0xcc60058b0a865b)) (q (w 0x92a14ac00b0529 0x2c050424b8016 0x5a600581688143 0xf5219bc00b0829) (w 0x2c02643398016 0x8ae005822a809b 0x13a08bc00b022d 0x2c0d0404f8016))) (q (q (w 0x2e00580508343 0x14616a895112f1 0x95a19dc2d107dd 0xb9617282ff1ade) (w 0xcee17681350675 0x51219fc50f1199 0xad2123c1f7048e 0xf1c0b78ac90022)) (q (w 0x7742c88d011d36 0x77449842b58d1a 0x23cc54081088683 0x170a1a3ce550687) (w 0x7b21a4c59103ba 0xc141f5417182e2 0xa84534830483db 0x1d64356434b8992))))) (q (q (q (q (w 0xc821a7c693121a 0x5bc182435183ba 0x95a176c2ed0676 0xffc2204135826a) (w 0xd60af81f3006a 0xa9a0afc55b0651 0x12c400642a785aa 0xa8e29582a28653)) (q (w 0x33c4041821f1965 0xd5e53782d7020e 0xd6e038806d005d 0xba1aecacb04ad) (w 0x29a410541118222 0x52c42e420b807e 0x59e0b3800c86c3 0x1c2411e81ef170d))) (q (q (w 0x3ec39180050706 0xc4c048829303d6 0x2efc00a400584c2 0x5618980910e2a) (w 0xbcc45380230185 0x8e16b88ff135e 0x163c32d8c2f09b1 0xd22061c1c30e02)) (q (w 0x46c10c41eb8d1a 0x8f61b688e08433 0x21da1b2c68b0709 0x3ec107425b84b6) (w 0x8643d440fb9802 0x1f8a107c7c30f66 0x221a10cc867045a 0x8540eb436797fa)))) (q (q (q (w 0x97e12f88b483af 0xdae64a8ce905ed 0x4d212dc25b1185 0xccc1f582e702de) (w 0x2cc209ac1830792 0x41408742e786d2 0x1a4c52a821f068e 0x11cc0d48774821f)) (q (w 0x110a11bc697046e 0x7dc00c82fb0cee 0x7740bd818302f2 0x233c15888c48033) (w 0xb6016886e82f3 0x8f4068834110dd 0x15fc06142fb89fe 0x26bc48680d7019a))) (q (q (w 0x2cc16b869317fe 0x1d2c22a86228187 0xd063bc85ec8667 0x22ec3e1821910f9) (w 0x58e0b188f28433 0x25410a810911e5 0xdb62f08924868f 0xc8446281f31bb9)) (q (w 0xeac0ee825919ea 0x6a446387df1152 0xf5c69288f3033e 0x2f0c1bb890d08e6) (w 0xc866268d9f0d26 0x1efa1b8c2d71a15 0x60c1168923054e 0x187c1df892c854f)))))) (q (q (q (q (q (w 0x217c07a87ba86eb 0xde66f6800c81eb 0x2212019c03310dd 0x1b540d0437d9702) (w 0xdcc05f8c488343 0x218460e8864817f 0xb4c46c438190ce 0xafc4704383918a)) (q (w 0xe16168835c857f 0x1f4c432859104c6 0xbca1c3c86f0f66 0x26216cc2d906de) (w 0x22da1b7c6370c72 0x97c454425b84b6 0xe3e30a8200871b 0x1f4c3c8815f10bd))) (q (q (w 0x7740e5886f0f66 0x7ac16288b88727 0x2fbc01743818702 0x2f0400241f383e6) (w 0x454081852711a2 0x1f0c1b48293010e 0x22b40c988ff1412 0x21dc03e8860873b)) (q (w 0x2a603980a8873f 0x219a1d0c50f118d 0xe8e470887d00fa 0xe9643c801910c5) (w 0x2e5c33b8789186d 0x774444811b0aea 0x230443687e70866 0x189c17f43a991be)))) (q (q (q (w 0xeb6369800f1962 0x13bc278852f01b1 0x36c10180251612 0x64c0c4821881b3) (w 0x143445680d90767 0x49c12943b58266 0x231c2eb83b484a7 0x2a5a1dac87d04a6)) (q (w 0x1f8c12988c70656 0x2cac3f1839d1656 0xc6c1d186d505ae 0x21f412988c7076a) (w 0x67c15f439d91c2 0x217a1cec39d057f 0x15c41c243b58452 0xa7413181cb094a))) (q (q (w 0x1eec2c88ab5183a 0x3643ed89cb10ea 0x64c2eb86331656 0x6241c343858a1a) (w 0x247c0e584a50942 0x2ad460e8229053a 0xd6a14ec4330b22 0x60c1c3c1171372)) (q (w 0xa74372895503ba 0x18cc0998193070a 0x143445a429d8bae 0x8a443780d9070b) (w 0x175c14e89a50866 0x21d214ec1330c66 0x320d0c1a10562 0x8fc4d983bb9a72))))) (q (q (q (q (w 0x1f6c3dd817b0daa 0x149c04343c190ea 0x1f043f084f10daa 0x1404e802510f6) (w 0x23fc50482930206 0x2cac0c983c101b6 0x217a1e1c1a105ae 0xaca1e2c87500fa)) (q (w 0x1b2c36882f90caa 0x26dc3e98b530c2a 0x351469c803b010e 0x1f40bd86d50f66) (w 0xbfc31d403b8636 0x8bc33786611b6e 0x293c48f857506b2 0x64c06d803b0f6a))) (q (q (w 0xc6c28683c3078a 0x194c5be422f8866 0x9446c84ef183a 0xa4c0818005013a) (w 0x64c06d88ff1412 0x21bc16b850d116a 0xc6c11788850032 0x22aa117c39d053a)) (q (w 0x67c117429d876a 0x90e5a78242845f 0x13c4329814700c6 0x23fc101802509de) (w 0x18e286838d01b6 0x80e372838312a9 0x8a417cc50f10c5 0x18cc2eb80630406)))) (q (q (q (w 0x21ea031c4330266 0xe3a0bcc179024e 0x63c4db8b53028e 0x13bc27886530a4e) (w 0x28241b481790b3a 0xe340d080db11fe 0xe920a3cd510a1a 0xc6c0a381798a1e)) (q (w 0x262a031c14f00c6 0x51e1d889cf03c6 0xe040a7c615055d 0x175c286829d01b6) (w 0xea20d0c433028e 0x26cc0544203830e 0x8a63ef87bf01aa 0xb410181870a1e))) (q (q (w 0x18c0c881470342 0x2d341ce822f0866 0x34335843a80c7 0xa8427e81f3064e) (w 0x1ef41b480cb0ab6 0x6dc0c989af05ea 0xd7c616841704c6 0xb5c33f88bb0b22)) (q (w 0x28d20d0c0ff0fba 0x22e42eb831b0656 0x21dc07f87dd0342 0x175c15a88b88343) (w 0x21841cf81830c66 0xac418d41f390ee 0x1404e88b901b2 0x64c50482930206))))))) (q (q (q (q (q (q (w 0xb5c0d088a70046 0x22ec45e813303e6 0x160cf80631186 0x374039819b0f35) (w 0x28241a281e3036e 0x6861eb8313139e 0x1a3406d814f0691 0xeb40b387dc829f)) (q (w 0x61c36984c5171a 0x53c45c85d71182 0x68443081dd0d1a 0x6443de8511114e) (w 0x1412d88b71176 0xbea002c0631186 0x2ffa002c005031a 0x22b2031c93b04c2))) (q (q (w 0x231a0a7c0db0a1a 0x238443e82530766 0x53c03182bf09fe 0x1294250835c82cf) (w 0x2ad460e8d030396 0x636219868b0b22 0xf043ed82d11396 0x2cac28688751986)) (q (w 0x18c06d80d3028e 0x140b3843304b2 0x21941c1887a8343 0x64c57684091d1e) (w 0xbdc0db81bf053a 0x83c3da41bf86f6 0x18cc0c6895483e7 0x21643e9803b05a2)))) (q (q (q (w 0x2d7201dc23904b2 0xc740b2418d863e 0x19dc0c687d502cb 0x7cc01d81dd0116) (w 0x624219868b04b2 0xee0b38433037e 0x22c33b81650815 0x96401d82f903ba)) (q (w 0xee0b384330d16 0x36c1e285d70539 0xee0b384330076 0xbcc0cf86b90701) (w 0xdcc27f81671a56 0x371416a818c8117 0xa7442f83930fb6 0x61c04580cb01b6))) (q (q (w 0x143401d81910336 0x140b3843304b2 0x36c1c2403b8342 0x59c01d802d00c6) (w 0xd7c006402d800a 0xfc0e081e10c56 0x5bc0e5835b005e 0xc9c15080351492)) (q (w 0x1f7443b832b0736 0x156c12c8b2b017e 0x32c06d8d69114e 0x8f4021800500c6) (w 0xd6c08b4035805a 0x59431982b505d2 0x77443b839f0306 0xb9201dc8610d1a))))) (q (q (q (q (w 0x258c017807501d6 0x22e40db8e8e80eb 0x2bb469582f70812 0xb7403a88a701b6) (w 0x1ef43cd87dd00e6 0x9640c8819b030e 0x218412c803b06e6 0x8f400280350086)) (q (w 0xbec4614005805a 0x542002c02d000a 0x236c0a7893b0426 0x3ea016c3130122) (w 0xc4c04882d702a6 0x6dc2f380e0806b 0xec46982428077 0x28e449d82f30326))) (q (q (w 0x38203ac2d70552 0x22e43a87db066e 0xc4c106807501b6 0x231203ac50d1656) (w 0x28e401d887b024e 0x1d41c680db1412 0xee002802d0a1a 0xb401d8433028d)) (q (w 0x1434045402d800a 0x18c06d80351656 0x1411c8313041a 0x15c41ed402d805a) (w 0xcb458e806e8077 0x12f403c833102ba 0x26cc01d8397001a 0x1f8c1cd811b0792)))) (q (q (q (w 0x22b40c981890f86 0x231c0ce87a10a1a 0x21f41d182530c66 0xee15f802d10ce) (w 0x28a03ac4bd0651 0x1024747407982d2 0x76c2788865036e 0x1e2045c0db04a2)) (q (w 0x149c06489b300ea 0x217c0ce87910116 0x1e610688590f66 0xf7c252857102f9) (w 0x1bc6fa408b983a 0x1082037c00d1722 0x1edc03b806f06be 0x1e4c3da811b1366))) (q (q (w 0x7fc43a819d0512 0x1be0c98079095a 0xbc20d8ad505bd 0x340424b84a101ca) (w 0x164433e8c1d07be 0x1f431985d9118a 0xbe4205843305a6 0xaf2037c50d00de)) (q (w 0x1ba03bc67d1202 0xb401d8005033e 0xb140288cbc80f3 0x14608d833f0562) (w 0x1440c3850f0fbd 0xbe41b282c70bb6 0x36c16340518a1a 0x7fc286807900a2)))))) (q (q (q (q (q (w 0x1401d806f07ae 0x1f443d402d805a 0x48c46c403b90ca 0x36c5048a3902a2) (w 0x239c451850d116a 0x23640db8e2680a3 0x574293825103b6 0x34025809b060a)) (q (w 0xba42b781750f12 0x2d8c01780e5025a 0x36c21983c905ba 0x2c7c59f850d116a) (w 0x14443782cd0992 0x1e9c2ed88eb04ea 0x22140c9819d0f92 0x233c2ed801a80df))) (q (q (w 0x2384028886f00de 0x5cc0168885000a 0x6dc616402d805a 0x14651c893b1172) (w 0x1e6c0af83cb062d 0x156c0ad812f033a 0x1440658d690736 0x10c43b8313041a)) (q (w 0xc5c51182d080a3 0x22e43cd834d0b22 0x6741b48e4b036e 0x23fc50481931472) (w 0x1f7402888a701b6 0x2cac106887704b6 0x1418980350552 0xb411e8043117a)))) (q (q (q (w 0x10c2ed839e806b 0x1401a802d047a 0xeb42b4800c806b 0x23043ee80b91bda) (w 0x1e6c2ed8187098e 0x67c45b85550336 0x1401a81910f7a 0xd6016823d0086)) (q (w 0x176c47580371ab1 0xd4016800500ba 0x28fc05a8b8a800b 0xcac3f0402d820e) (w 0x64c2e6887b0f82 0x174418d80371656 0x10e2e88004806b 0x1463e9807d0fa9))) (q (q (w 0xc6c01b85cd0075 0xd600280350086 0xfc411a860505a1 0xe6c08a87e105d6) (w 0x452037c6d502f6 0x1ed43e088ff06d2 0x16dc4dd40798f76 0x18c04dc2b30402)) (q (w 0x1bc43a80db11fe 0x16cc0c985cd00f2 0xc6c16b825d1656 0x1e600280350ba2) (w 0x23fc1b481150c35 0xc6c03c88af10fe 0x1e601a80050ba2 0x28e42f822d0fb5))))) (q (q (q (q (w 0x1f46a281151941 0x12a03ec31b0b66 0x624028404b9366 0x1cc26481ab0096) (w 0x1ed418d819d0f26 0x14021819300fa 0x149c4d1404380f2 0x1bc30e8087013a)) (q (w 0x230410081030daa 0x97414987dd0f7a 0x28240c985d100c6 0x16cc16b80230312) (w 0x229c06d8877117a 0x8c2e8839e8047 0x8e0028043006a 0xa408f85d10789))) (q (q (w 0x175400280230896 0x912011c19f000a 0x382201ac5b30a1e 0x1c0c2e681c3004a) (w 0x23fc06d82d90e2a 0x2d3c72540439412 0x2824031825d0086 0xe3406d82d711fe)) (q (w 0x290c5494043806a 0x17f4063866f154e 0xc6c01d8d510cfa 0x10c06d85cd0ba2) (w 0xd65a68035071a 0x96c01e802904bd 0xd62ea80350586 0xc8a01dc2451151)))) (q (q (q (w 0x143c01d4043835a 0x143c11488cc8097 0x8c01a8191030e 0x2302028c0050ba2) (w 0x10c65c406f81be 0x64413f80970da6 0xb0c0d2806f0052 0xd42e685d100a2)) (q (w 0x142ea80050046 0x16cc01b81d48047 0x22d400285b3193e 0x7140fd40358046) (w 0xf244b181ed06b6 0x2c7c01740438306 0x18c12e809a80a3 0x64c06d82d711fe))) (q (q (w 0x8c4738035000a 0x18c0e7886e80c7 0x1f24274805d110a 0x67c01180350326) (w 0x172002c0050baa 0xd446784e90a1e 0x142002c023000a 0x11a011c2cd0bca)) (q (w 0xd658f802f00d6 0x22f2023c50d0f79 0x10451f40638a1a 0x85400a81d715e6) (w 0x328a020cbff049e 0x10454c806b8a1a 0xb5c04a813300c6 0x6dc0028693031e))))))))) (q (q (q (q (q (q (q (q (w 0xa2c457406f9276 0x22c3ed40798bbe 0xe9c4e588ad0712 0x17744dd863301b2) (w 0x20c54c8bbf01f2 0x93c02087570002 0x2ffc0c7806f00f2 0x854099869305ae)) (q (w 0xbb2037c005012a 0x143443b88610306 0x14343ee407d808e 0x10e0bd8042810f) (w 0x1f443b88610db6 0x1a9404380470a1a 0x144cb806f0afa 0x26e0f987bc8117))) (q (q (w 0x27643a80a3114d 0x9c39c8c4502a9 0x1344278829f08de 0x81c298828b0162) (w 0x2d34045809b013a 0x1a4c4cb809500de 0x2cbc0614027800a 0x18cc36d83f106d2)) (q (w 0x5dc037c57d0d4a 0xe9c0ce88770f36 0x2a2045c50d008a 0x21dc3cd80730696) (w 0x2acc3ee40a38a1a 0x196c2c680a30fc6 0x11c045831b0666 0x6743bb8a3f03c6)))) (q (q (q (w 0x5438887150206 0xb5c066899700c6 0x1a4c0c78b4f0166 0x9c06580db01ae) (w 0xccc32d4047800a 0x5dc2e3806f0b1a 0xe9c51f879903c6 0x114081819d0eee)) (q (w 0x1c4438a868b0866 0x22b443a88a7002a 0x2d3c0c7804700f2 0x1434982d70166) (w 0x9c06680d701b6 0x1b6c03e8086802b 0x1b7c0218860808b 0x1f4a023c07d0a1a))) (q (q (w 0x11c3ee87d50032 0x86404d809d008a 0x1a9401380db002a 0x62400289970afa) (w 0x6610a8232802b 0x1d245978c091101 0x2fa408781430212 0x1a4c1f18c1b14aa)) (q (w 0x2a04479801901ae 0x2c44399402786da 0x4f41518066808b 0xf8c00c8027008a) (w 0x344540892511e6 0x5460d836d0312 0x560cf80050d26 0x1f04011c4c90045))))) (q (q (q (q (w 0x21ec004879f0fc2 0x1794264820a8013 0x1f6c3cc817b00e6 0x1734004803710ea) (w 0x6dc0ce831b0986 0x265c1b8893b0ba2 0x23d418980910b66 0x2d3c05982d704ba)) (q (w 0x22f428680788013 0x16cc65040098012 0x14340218876804f 0xdc3ad802716ca) (w 0x244cb85d10636 0x9e0c48005002a 0x11e06d809d1985 0x13c4268846f027d))) (q (q (w 0x18e14580b1053e 0x265c3dd8355040e 0x14c4031406786ce 0x1744033809d040e) (w 0x344c0048047012a 0x9c1b380050d26 0x260cf8189002a 0x1164127852b1219)) (q (w 0x6406b864d0dd2 0x29bc47983e306ae 0xdb4540819f0312 0x1a4c5268c1b1a26) (w 0x9e48380828033 0x1400a80190011 0x1a4c0c780408013 0x18d44924015812a)))) (q (q (q (w 0x4a2020c37f1332 0x145c492808506de 0x68c4dd874b08aa 0x1bfc38581ef0cb6) (w 0x74010874d0dea 0x1c6438a80030002 0x63c00a8a990e36 0x25434982d71276)) (q (w 0x31146674001842a 0x9400084f109de 0x1040998bff002a 0x175c64283808003) (w 0x1402080010432 0xe8445d40018012 0x22dc0328876804b 0x9452081788083))) (q (q (w 0x262023c0410636 0x22466783dd124e 0x196c0d182ab0666 0x1df43a686ff0e3a) (w 0x1b9c001801d0042 0x2a6438d87190e2a 0x2ffc49d818f002a 0x254349813305ae)) (q (w 0x1040bc8047042a 0x14000831b004a 0x60c15a40018012 0x126a001c8611172) (w 0x5606d80090622 0x142c1b340018002 0x17c009401d911e 0x231454c81d715e6)))))) (q (q (q (q (q (w 0xc4c43c804902f6 0x6dc10a871505ae 0x218c16b825d1276 0x143c43c87df054e) (w 0x2492009c01d012a 0x9740448dd70c3a 0x4c10a809505ae 0x174418d8041003a)) (q (w 0x1f7c15388628027 0x104009850f10f2 0x174400040138ba2 0x740258040803b) (w 0x42d9801301b6 0x3772000c009000a 0x29415a811700e2 0x1f7c43183c90306))) (q (q (w 0x4d2009c8c710f2 0xd1a00ec1dd0d1a 0x9647480219502 0x9406b80bb0025) (w 0x14441c440138c66 0xad4173404189fe 0x1f6c10d8183003a 0x10428888ad10ea)) (q (w 0x36c27f86a50026 0x140048001004a 0x35c05d40138c66 0x10c431401d804a) (w 0x21e43ef88a90f7e 0x144407a88748083 0x4c00e831b0082 0x1401280db01a6)))) (q (q (q (w 0x5c2009c0010012 0x32dc05983b70106 0x2fe466d81070156 0xea00ec69305ae) (w 0x133c11040258b66 0x6c10d403b804a 0xf4288804190ea 0x174400e84ff0076)) (q (w 0x2400280010026 0xf428888ae8003 0x2400088c910d6 0x60c68c83868003) (w 0x22dc431843303ba 0x22ea009c8c710f2 0x175c28788770006 0x72418e40038c66))) (q (q (w 0x1e840bb80730456 0x760c187c311a2 0x4a01dc50f10ed 0x40048b2b0006) (w 0x10e0bd89868007 0xee01d801b081d 0x240018b2b0026 0x14e420840038002)) (q (w 0x6dc0ed8a1b0b9a 0x36c02f801f028a 0x4c0b181248027 0x25410a871b0e7a) (w 0x218c0c1802501b6 0x21e41ba817b1656 0xea009c5d10636 0xc2e880131656))))) (q (q (q (q (w 0x2d340008009000a 0x218c0f588c48007 0x144410d4013918e 0x60c0d7801c803f) (w 0x21f40f5887a803b 0x614009801f003a 0x1bb421485ed0bae 0x1c6c38c8b110efa)) (q (w 0x244c01386150732 0x135c1dc83bf169a 0x42c63d865907fa 0x13fc3498c8311e6) (w 0x4001817f0202 0x10aa000c009000a 0x135410f8501020a 0x7a41b5400388aa))) (q (q (w 0x1d74001853d01b6 0x29540c885f30e82 0x243459789991bd6 0x34941bb86930296) (w 0xd42009c5d107ae 0x1cc16e805b0222 0x66c1d5879904b2 0x217c45988f30352)) (q (w 0xd9c3dd88ad0fb6 0x61c1eb8d250a22 0x24344cc8473189a 0x76009803d06ee) (w 0x1d0c3af80030a79 0x7405680950e36 0x52c1eb8d25007a 0xddc486899908e6)))) (q (q (q (w 0x61c06d8320803b 0x19645c789f6803f 0x233400f809505e6 0x7e1bb8693111e) (w 0x4c00f81910039 0x7600280090002 0x14540cd80a90f31 0x1eec3ed88b3069e)) (q (w 0xf5c692851106ce 0xf41bb814d030e 0x4c200fc01301a6 0x8c405680950b9a) (w 0xddc486899908e6 0x66c054879c804b 0x23343ef834f0a2a 0x34c00f87bf111e))) (q (q (w 0x61c0a6802501b6 0x4c1eb8d2506ee 0x140008009003a 0xdaa00ac0150027) (w 0x2bb417b859f0296 0x7a404a8b4d0292 0x4c188801d86ee 0x126c0028001002a)) (q (w 0x140008009003a 0x2f12000c0150026 0x176445c8009806e 0x77a009c0010a1e) (w 0xbdc0a581bd0bb6 0x36c07b8539012a 0x765c9801586ee 0x143c00fc05310ed))))))) (q (q (q (q (q (q (w 0x140008013003a 0x75c10881508027 0x1841548a09003b 0x22da012c0db012a) (w 0x2dd2013c19f0a1a 0x9c18d80370a1a 0x7449d40278bb6 0x2cc1548693018a)) (q (w 0x315a00ec2d702a6 0x2d341a1403b806e 0x36c10a8095002a 0xaea00ac0271152) (w 0x11e06d8531012a 0x229c45581f10715 0x542ed85d9008e 0x4c0028001004e))) (q (q (w 0x232401288a8802b 0x79400e402586ce 0x945a780790e2a 0x761b382a90166) (w 0x185453f8c1d118d 0x962968539124a 0x6ec2688c450e71 0x13b427882bb0be6)) (q (w 0x2314012812903b6 0x36c2ec8095042a 0x2d341b388b71152 0x7400a8189004e) (w 0x140098001004e 0x2541bb83608027 0x2e3c1a740159162 0x9e40908659043e)))) (q (q (q (w 0x6442398015046e 0xddc4868bc30296 0xd9c2be86930082 0x13fc01e8389115e) (w 0x966228b8e803b 0x1428885db0039 0x8200ec0130002 0x561b6802d002a)) (q (w 0x36c466803b1151 0x4f439f80028043 0x6402283e30682 0x843498a81124a) (w 0x173c2904003802a 0x22a463a8b11006e 0x141c26783b9077e 0x62463d831b120e))) (q (q (w 0xcbc0808c8311e6 0x7460d85db0006 0x600080050026 0xb3a001c0750069) (w 0x16007823b06d2 0x230a007c5d700fd 0x414640138a1a 0x143c461401584ae)) (q (w 0x8f200cc19f119e 0xdc47585d1185a 0x40ca801909fe 0x6401b8bea8033) (w 0x221427f81388033 0x4e00080130032 0x9ca00cc16f04ad 0x165401b8ca30052))))) (q (q (q (q (w 0x4c014850d032a 0xa428680090002 0xab412b40098026 0x7623585a88027) (w 0x1aa010c03705dd 0x840ca85950ba2 0x39c16040218002 0x69c05340278276)) (q (w 0x16e405b402d8002 0xd608383130122 0x84004836d0482 0x33c43878ce68043) (w 0x41c012805911e6 0x32642ac8610804b 0x2435280ed0126 0x1902004c0010cee))) (q (q (w 0x67c3198195185a 0xa0c2a2403b8002 0x40ca802d034e 0x8601081930076) (w 0x40ca8c2d0489 0x9a010c5110042 0x176c0b640278002 0xee010819f006e)) (q (w 0xec2ed80370635 0xdb401a40218042 0x65c0d38284806b 0x243d9819910b2) (w 0xdc20b8c31133a 0x844318001032a 0x2401b8d5a8013 0xa3a004c5110042)))) (q (q (q (w 0x6d40fb80dd052a 0xbc010c00103ea 0x6d40f3802705fa 0x41708363032a) (w 0x175401b88de804f 0x2401c80270bb6 0x318c08640098002 0x4a2013c00106c6)) (q (w 0x21f201bc0fd04de 0x99c00e403b8baa 0x6540a2836304d2 0x19bc013401d8002) (w 0x6542fe8e7d0722 0x5400640278002 0x5660e81370c4e 0x3a4006857100f5))) (q (q (w 0x257424186670c12 0x26cc1c883af18b6 0x36000800908e2 0x4ac01882970025) (w 0xc5403a89c1011a 0x26cc1cb855d002e 0x4039819506c6 0x5e23880228027)) (q (w 0x6740c987990f76 0x400480ff0fb6 0xc600488750712 0xfac235830105a1) (w 0x1fa40d3817b0902 0x1160008195110a 0x11419c80270f69 0x67c01885310a66)))))) (q (q (q (q (q (w 0x1a4c01b40478002 0x64c02240378002 0xce40138a24808b 0x6540238037008a) (w 0x407f819f0062 0x11c401184b8806f 0x824011c05d0fd2 0x3fc004857d0596)) (q (w 0x5d2022c0010a62 0x18541d382a515fe 0x1e4c12580af0d9e 0xbc18c819d011e) (w 0xfec23881d30226 0x7f43da82b70612 0x1a7c36a88770faa 0x1b1415c893f0d22))) (q (q (w 0x14cc02285fd04aa 0x112c07f83630a4e 0x401b819f0062 0x18544fa8792808b) (w 0x27c2f7892d033a 0x1a4c07e82650252 0x64c2be88850dbe 0x11e00080311a7e)) (q (w 0x3fc2be802304e1 0x240cf8045008e 0x27c36740238002 0x8c34980fd04ca) (w 0x67c0188d3f0326 0xea011c001008a 0x64c12a87b500ee 0x67c018844b10ee)))) (q (q (q (w 0xce40008023006e 0x33a011c0010046 0x69c183846b0196 0xc60008363032a) (w 0xf942b38449005d 0x5c3d940378002 0x6740c988610f22 0x21bc0b087d30896)) (q (w 0x67c42c88690122 0x4004802310be 0x67c01188590672 0x65c3dd40178002) (w 0x15f436d82ed0926 0x8e00081a70fb6 0xb4412b816f07d5 0xd8c0ca82b705c6))) (q (q (w 0x11ac1318001034e 0x6540d380230bc6 0x400480ff0fb6 0x11e0008080808b) (w 0x22cc43a85db0089 0x11600b819f0012 0x17d404f86351259 0x220c0c9890d0252)) (q (w 0x15f443f82c9110a 0xc43f440498002 0x40d383e505da 0x3f41b480308097) (w 0x3fc02582710d26 0x114024857d0db6 0x382018c19f002e 0xc6018819f002e))))) (q (q (q (q (w 0x1b843ea800d0f69 0x13a024c009072a 0xba025c001032a 0x95c0b7804b0022) (w 0x19cc09d82e3042e 0x95402481a7056e 0x15f41b185270a66 0x4a008c001032a)) (q (w 0x1ed43c98db70ae2 0x1f540c9819d0092 0x654004857d072a 0x102402a40498002) (w 0xc1c23580cb09e2 0x4402485e3034e 0x384000819501fe 0x67c00b80450062))) (q (q (w 0x51400e80188023 0x46415b806d05c6 0x69c0ca836307ca 0x21b458d801d8002) (w 0x440cf8859002e 0x5c008886d0bb6 0x44f0810c8023 0xc623589e2802f)) (q (w 0x69c0a2806d006d 0x40ca836302f6 0x41b18030806f 0x11600083388063) (w 0xada018c3690061 0x40e840498002 0x16600083088097 0xc1a02dc0010619)))) (q (q (q (w 0x4076405f8002 0x18e00080ee80c3 0xcf2032c0010275 0x41a940678002) (w 0x1be000836280d7 0xb8a038c00105c1 0x42f140758002 0x1e6000839080ef)) (q (w 0x10b203dc0010825 0x4181407d8002 0x20e000830a8103 0x11c2042c00108d5) (w 0x423b40878002 0x22e00082808113 0xc92046c00108f1 0x4187408f8002))) (q (q (w 0x24e00084948123 0x128a04ac00107f5 0x427040998002 0x276000857a8137) (w 0x27a051c0010b11 0x42e5409f8002 0xe60008038814b 0x4e2050c0010141)) (q (w 0x414c40a78002 0x15e00080568157 0x38a056c0010c0d 0x423f40af8002) (w 0x2ce00083e48163 0xf4205ac00108f5 0x402640b78002 0x1560008054809b)))))))) (q (q (q (q (q (q (w 0x69a05cc0010329 0x40d940bb8002 0x1e0008006817f 0x5aa061c0010369) (w 0x40f340c58002 0x3360008222818f 0x9aa060c0010181 0x410240cf8002)) (q (w 0x13e000804e81a3 0x2a069c0010239 0x4148400b8002 0x22a40138b468003) (w 0x9e00885d50012 0x44013804510f1 0x9c49988ce804f 0x1aba022c011119a))) (q (q (w 0xdc3df853b0062 0x2445480b90176 0x1a4c02288790baa 0x444668027119e) (w 0x16440378014804f 0x231c3458901015a 0x5600888cd004e 0x22a400a844b116d)) (q (w 0x143c00ac0110012 0x2413b80de804f 0xc4499805c8063 0xc601380150012) (w 0x1a4c4868369002d 0x240c0801e802f 0xc600a8031004e 0x9c4608009050d)))) (q (q (q (w 0xbe200ac0150062 0xc600a80278022 0x86a01bc0b300b1 0x4400a80090062) (w 0x394405e8012802b 0x543198011001a 0x66c3ce82f10172 0xf5c31986e105b6)) (q (w 0x3c2006c011002a 0x18cc004801d0146 0x21402f804900ca 0x3443c80770176) (w 0x4400a806f0172 0x4e2ed8014801b 0x3600888cf001a 0x21e400e8e29002d))) (q (q (w 0x2445486331266 0x2e400a800d0022 0x7443c400d8026 0x429d89c50f7e) (w 0x17445b88a904f6 0x18cc004800d0536 0x542ed8011002a 0xe22006c50f0003)) (q (w 0x3e407940178012 0x10dc0e08d2f0c2a 0x25c05a85d11176 0x20c0c8807500b6) (w 0xfc0d8815704ae 0x1cc05c863300de 0xf400f819b043a 0x2c1c02d401d8012))))) (q (q (q (q (w 0x72c02a80830812 0x196448188bb0b22 0x78c4cd82d50caa 0x1740c387dd003a) (w 0xf400f83b11266 0x54004806f002e 0x4c05c800d0002 0x2410d80270003)) (q (w 0x1c000c0010022 0x243407e8e28801b 0x2bc01740118d26 0x30c06680710132) (w 0x7140fb40138002 0x21d400ac17b0102 0x30c05c80091166 0x5e0068001018e))) (q (q (w 0x4c00eca2710f1 0x34c063868f0016 0x2e287800d0002 0x7400ac0c30029) (w 0x31c05c80210026 0x3418d800d0002 0x2400a824c8027 0x3400080c70172)) (q (w 0x230200ac0130016 0x2c0098015007a 0x2341ca4013802e 0x3405c80010012) (w 0xac02640158016 0x2040b781c503f2 0x31c05c800910ea 0x3400080c3019a)))) (q (q (q (w 0x174448588c6802f 0x334065803913fe 0x17400980010186 0x5c004800b002a) (w 0x4c13e824c8027 0x5c005800d0012 0x401c803a8013 0x15a005c00d0012)) (q (w 0x2c00480010bb6 0x1fa407f886e8003 0x216407f87d48013 0x218407f87dc8017) (w 0x21dc2868874801b 0x95a009c49b033e 0x55c0d8818b0d3e 0x14200ac00100ce))) (q (q (w 0x21c0d584c900d2 0x1ad42ec82f101aa 0x67c16d88cd118a 0x67c74240178002) (w 0x5e00080170c66 0x2a400186e10029 0x6743da80790f26 0x21c27482cb1366)) (q (w 0xe43c81930f6a 0x1ec59c80151109 0x6ac0d888830dc2 0x6742548793176e) (w 0x1ed443c887b0b02 0x21c1ad80030002 0x23c43c81930f6a 0x4c00b88790016)))))) (q (q (q (q (q (w 0x12c18f40038002 0x46c0438335005e 0x34c061868f00e2 0x4e00380028017) (w 0x5604e807d005d 0x289443c800b0511 0xc0098879011e 0x89443b40038002)) (q (w 0x1c43040038006 0x2cc16883ea8017 0x5e05d81cc8027 0x30200ec0bb044d) (w 0x7e03b817b0daa 0xbc010c0bf00bd 0x1b40e38016804f 0x1b6c0bd80128057))) (q (q (w 0x91a018c33b018a 0xe61e582d1018a 0x8601780630041 0x25469d801514c9) (w 0x1a3c069808b019e 0x5603b80bb00e2 0x272a01dc0b5004d 0x22d400a885f016e)) (q (w 0x400180890a1a 0xb40598030802b 0x29401340318176 0xfe2eb8056804f) (w 0x445580ff10be 0x12c027802e808b 0x21c0098249018a 0x8c523817b0176)))) (q (q (q (w 0x1a9428680450fb6 0xda00ac003002a 0x82011c06b00c2 0x542444021814a) (w 0xbe000808e802b 0x400a8c57002a 0x5ec0688012802b 0x21c176835b0db6)) (q (w 0x76400b40138176 0xe400f401780da 0x23ca01bc0bb02f6 0x14c407e8265013e) (w 0x26c1dd40398d26 0x1160bd86d5047e 0x242eb8c970fce 0x1f843f281410072))) (q (q (w 0x407f831304da 0x34fc0c980388013 0x13a4009820904e2 0x1360008b948097) (w 0x4189803711b9 0x7400c81fa806f 0x1141ad803b03b2 0x1dc05d8087008e)) (q (w 0x18146ae8cba8033 0x5ec36a801f05a2 0x134007807700ce 0x2402580370032) (w 0x2600a84e90006 0x31430286f70091 0x2ec36a801f05a2 0x322007c07700ce))))) (q (q (w 0x2ac432401980ae 0x6431985d7003b 0x4c58d40198002 0x3c4aa401f8162) (w 0x2400c80b1003e 0x1f7a004c0010006 0x2400180ff0026 0x5ec57a88f28027)) (w 0x442eb8369119a 0x2446288cf0026 0x400180150176 0x23))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,15033958486),(2,9335137992516045381687),(3,1499201),(4,1008924520541241384),(5,117653516066870),(6,117659959279702),(7,1139543209829195816),(8,9298167937669416804392),(11,1085494516742414376),(13,123708011634800),(14,1080989267847315510),(16,959370087072055336),(17,959372835851485341),(18,563012081667203112),(19,7859159753295217606696),(20,16980287575),(21,1085473624813527080),(22,959372834509135912),(23,6510264361),(24,76170591736439494059204648),(25,117659959001142),(26,563011532582740023),(28,4612163453319907827740),(30,15100207189),(31,12953509989),(32,557137703031694449558763864118),(33,8892402623948336406568),(41,1013427578131193942),(43,12953510000),(46,138552828133500),(48,14295474325),(56,1499315),(58,1532083),(63,16107708528),(64,12953559214),(71,125350835830825),(72,959367887646474397),(73,1026922426577371176),(75,1013427578130890780),(77,140754468692125),(80,139104395731128),(83,138552827977852),(89,12953559197),(93,12953526312),(97,12416639016),(98,11611185192),(127,450591),(172,8892159400978337267752),(220,1139528367697281054),(238,127005875298344),(269,963886880704430134),(299,12483674284),(374,9445602261633114284072),(399,105015642783903),(407,5839003679),(444,76473450434699700372865183),(446,963875881695739968),(452,117661971939383),(478,125358553571412),(528,125357210992681),(549,712789),(907,105565330874422),(997,8523224525002509770911),(1177,8389140535),(1178,125359358795872),(1306,117658213949526),(1392,126999431929878),(1394,125357211394112),(1421,100066027905078),(1437,126459139588160),(1442,131955757457494),(1539,8523251547150365376678),(1579,125359358738473),(1600,5839003703),(1707,138553901154345),(1858,131956697989216),(1892,125356539822121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690081 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1f7c008800f1d09 0x4001800901fe 0x4401f88628023 0x40018009118a) (w 0x240178c568013 0xc451a40098002 0x22dc189800d011e 0x4600080030012)) (q (w 0x23c008800f1689 0x22e445b8313001a 0x3e00080030012 0xbb402e86d51689) (w 0x229c0c987bd0072 0x22e4189800d001e 0x22dc04780bb117a 0x3600080030012))) (q (q (w 0x34430803f1171 0xe00080090006 0x31403a802b04ad 0xb40598023004e) (w 0xdf2004c0bb00c2 0xd422584ff033e 0x3140ac400d8006 0x1f540ee8c07063e)) (q (w 0x67c44181891676 0x3438b80710186 0xa4442400d8002 0x1082007c003033e) (w 0x36000800d033e 0x13fc05d80a1014d 0xa46ab40118006 0xca009c10715c2)))) (q (q (q (w 0x1fc008801300ae 0x46001800d09fe 0x4600880350005 0x1fc00480571635) (w 0x3b22004c00d0022 0x44004800100ae 0xc27f8513001a 0x2400783bc8013)) (q (w 0x3600080030896 0x34004893315c9 0x1f2c468400f8002 0x17443f087c10122) (w 0x24c197819900e2 0x175c000887b10ca 0x176c0048003001e 0x24cc43a400f8012))) (q (q (w 0x1c43240118896 0x175c000801110f6 0x24001800d001e 0x13fc01480a6801b) (w 0x24012800d0006 0x3e00485db0006 0x3c2eb80010039 0x3600680090c66)) (q (w 0xc000844b0779 0x21e2004c00d0012 0x3600180091902 0x218c004800710f1) (w 0x24d2006c009001a 0x231a007c0010012 0xc083800f15c2 0x15c43140038012))))) (q (q (q (w 0x175c00680090006 0xe0008009118a 0x445c80098a1e 0xf428888aa801b) (w 0x6000800d0006 0x25c2aa809b06f1 0x6e43698191000a 0x230c0018511030e)) (q (w 0x2443b89330012 0x5c0408020800b 0x10c45d80bb0c4e 0x426285cd0bb2) (w 0x24001800500a6 0x2443b800b000b 0x2400288610036 0x2446040058006))) (q (q (w 0x266408005800a 0x86a005c5110005 0x15f4004800b000e 0x1e002800309fe) (w 0x1c00583890081 0x13fc001857d007a 0x175c0004003800a 0x6)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h16 h28 h44 h47 h52 h58 h59 h60 h63 h64 h100 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3995,(R u1 Z3 1),(R u1 Z3 1)⟩,Z980,(R u101 (R u65 Z1692 65) 101),Z2792⟩,⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u121 Z2979 121)⟩,⟨(R u12 Z519 12),Z1328,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3488⟩,⟨(R u16 Z780 16),Z1521,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4014,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,Z1758,(R u63 Z2826 63)⟩,⟨⟨Z392,Z4096,Z392,Z392⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨(R u16 (R u12 Z566 12) 16),Z1373,(R u101 Z2317 101),Z3560⟩,⟨(R u16 Z797 16),Z1545,(R (R Z2566 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4035,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1057 21),(R u100 Z1845 100),Z2894⟩,⟨⟨(R u65 Z446 65),Z4129,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1222,Z2052,Z3207⟩,⟨Z671,Z1425,Z2356,Z3649⟩,⟨Z903,Z1574,(R Z2641 u116 116),Z3953⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4055,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1081 21),(R u101 Z1894 101),(R u121 Z2932 121)⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u16 Z727 16),(R u85 Z1488 85),Z2377,Z3756⟩,⟨Z934,Z1639,(R u37 (R u21 Z2716 21) 37),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,Z1712,Z2796⟩,⟨⟨Z333,Z4082,Z333,Z333⟩,(R u21 Z1142 21),(R u37 Z1961 37),(R Z2998 u124 124)⟩,⟨Z528,Z1336,Z2222,Z3500⟩,⟨(R u16 (R u12 Z784 12) 16),Z1530,(R u108 Z2478 108),Z3898⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1036,Z1785,Z2842⟩,⟨⟨(R Z404 u80 80),Z4115,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1187,Z2011,Z3178⟩,⟨(R Z639 u5 5),Z1381,Z2330,Z3606⟩,⟨(R u21 (R u1 Z842 1) 21),Z1554,(R Z2589 u116 116),Z3940⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u108 (R u100 Z1855 100) 108),(R Z2907 u116 116)⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,Z1226,(R u100 Z2056 100),(R u63 Z3226 63)⟩,⟨Z702,(R (R Z1445 u76 76) u124 124),Z2362,Z3665⟩,⟨Z922,Z1585,(R Z2645 u116 116),Z3959⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,(R u85 Z1104 85),Z1905,(R u121 Z2936 121)⟩,⟨⟨Z502,Z4159,Z502,Z502⟩,(R u121 Z1277 121),Z2117,Z3321⟩,⟨Z764,Z1500,Z2412,Z3774⟩,⟨Z945,Z1650,(R u101 (R u85 Z2742 85) 101),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R Z1735 u36 36),Z2803⟩,⟨⟨Z344,Z4086,Z344,Z344⟩,(R u85 Z1156 85),(R (R Z1983 u47 47) u167 167),Z3105⟩,⟨Z550,Z1340,(R u108 (R u100 Z2260 100) 108),Z3517⟩,⟨(R u16 (R u12 Z789 12) 16),Z1537,(R u121 Z2516 121),Z3902⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4025,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1040 u116 116),(R u100 Z1798 100),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1214,(R u100 Z2044 100),(R (R Z3182 u64 64) u190 190)⟩,⟨Z648,Z1388,Z2341,Z3612⟩,⟨(R u85 (R u65 Z868 65) 85),(R u63 Z1560 63),(R Z2593 u116 116),Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),(R (R u100 Z1867 100) u116 116),(R Z2911 u116 116)⟩,⟨⟨Z469,Z4141,Z469,Z469⟩,Z1230,(R u57 Z2070 57),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z715,(R u21 Z1452 21),Z2369,Z3690⟩,⟨Z926,(R Z1601 u127 127),(R u60 (R u52 Z2652 52) 60),Z3964⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4065,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨(R Z507 u76 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3327⟩,⟨Z769,Z1507,Z2426,Z3810⟩,⟨Z962,(R Z1656 u80 80),Z2764,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1016,(R u100 Z1753 100),(R u63 Z2814 63)⟩,⟨⟨(R Z376 u136 136),Z4090,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1166 85),(R u101 Z1988 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z556,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2299 u47 47) u173 173),Z3524⟩,⟨(R u16 Z793 16),Z1541,(R u52 Z2553 52),Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1048 21),Z1808,Z2863⟩,⟨⟨(R u65 Z434 65),Z4125,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R u100 Z2048 100),Z3199⟩,⟨Z656,Z1392,Z2346,Z3635⟩,⟨Z894,(R u63 Z1569 63),(R u52 Z2604 52),Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z474 12),Z4146,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u57 Z1242 57),Z2086,Z3310⟩,⟨(R Z719 u80 80),(R u85 Z1481 85),Z2373,Z3742⟩,⟨Z930,(R u16 Z1609 16),(R u60 (R u52 Z2662 52) 60),Z3968⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨Z512,Z1322,(R u108 Z2156 108),Z3441⟩,⟨(R Z773 u80 80),Z1515,(R Z2433 u127 127),Z3821⟩,⟨Z970,(R u37 (R u1 Z1666 1) 37),Z2771,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3996,(R u1 Z5 1),(R u1 Z5 1)⟩,Z981,(R u101 (R u65 Z1698 65) 101),Z2793⟩,⟨⟨(R Z298 u69 69),Z4075,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),Z1957,(R u121 Z2980 121)⟩,⟨(R u12 Z520 12),Z1331,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3491⟩,⟨(R u16 Z781 16),Z1524,(R u108 Z2462 108),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1026,Z1765,Z2829⟩,⟨⟨(R Z400 u80 80),Z4099,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1171 85),(R u101 Z1999 101),(R Z3155 u127 127)⟩,⟨(R u16 (R u12 Z570 12) 16),Z1374,(R u101 Z2320 101),Z3598⟩,⟨(R u16 Z801 16),Z1546,Z2574,Z3913⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 (R u100 Z1846 100) 108),Z2899⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1223,Z2053,Z3208⟩,⟨(R u16 Z674 16),Z1431,Z2358,Z3651⟩,⟨Z906,Z1580,(R Z2642 u116 116),Z3954⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4056,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u121 Z2933 121)⟩,⟨⟨Z491,Z4154,Z491,Z491⟩,(R u121 Z1268 121),(R u121 Z2106 121),Z3317⟩,⟨(R u16 Z730 16),(R u85 Z1490 85),Z2378,Z3765⟩,⟨Z936,Z1641,(R u37 (R u21 Z2719 21) 37),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,Z988,Z1729,Z2797⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨Z531,Z1337,(R u108 Z2250 108),Z3501⟩,⟨(R u16 Z786 16),Z1532,(R Z2485 u80 80),Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4021,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1037 u116 116),(R Z1788 u36 36),Z2851⟩,⟨⟨(R Z405 u80 80),Z4116,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1204,(R Z2034 u36 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z642 u5 5),Z1384,Z2332,Z3608⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 Z1557 63),(R Z2590 u116 116),Z3941⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4041,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),(R u100 Z1857 100),(R Z2908 u116 116)⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,Z1227,Z2057,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z705,(R (R Z1446 u76 76) u124 124),Z2365,Z3666⟩,⟨Z923,Z1587,Z2646,Z3961⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4060,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1105 85),(R u37 Z1906 37),(R u121 Z2937 121)⟩,⟨⟨Z503,Z4163,Z503,Z503⟩,(R u121 Z1280 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322⟩,⟨Z765,Z1501,Z2415,Z3794⟩,⟨Z954,(R Z1653 u80 80),(R u101 (R u85 Z2745 85) 101),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u52 Z993 52),(R u100 Z1750 100),Z2804⟩,⟨⟨Z346,Z4087,Z346,Z346⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z551,Z1341,(R (R u108 (R Z2272 u76 76) 108) u124 124),Z3519⟩,⟨(R u16 (R u12 Z790 12) 16),Z1538,Z2537,Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u116 116),(R u100 Z1799 100),Z2859⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1215,Z2045,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z650,Z1389,Z2342,Z3613⟩,⟨(R u85 (R u65 Z873 65) 85),(R u63 Z1562 63),Z2594,Z3945⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4045,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1069 85),(R u37 Z1875 37),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z471 12),Z4142,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1231,(R u57 Z2074 57),Z3304⟩,⟨Z716,(R u21 Z1458 21),Z2370,Z3697⟩,⟨Z927,(R Z1603 u127 127),(R u52 Z2654 52),Z3965⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4066,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨(R Z508 u76 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 Z2144 108),Z3328⟩,⟨Z770,Z1511,(R Z2429 u127 127),Z3811⟩,⟨Z967,(R Z1657 u80 80),Z2767,Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,Z1017,(R u100 Z1754 100),(R u63 Z2815 63)⟩,⟨⟨Z380,Z4092,Z380,Z380⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z557,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3525⟩,⟨(R u16 (R u12 Z794 12) 16),Z1542,(R u52 Z2554 52),Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1049 21),Z1810,Z2887⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1219,(R u100 Z2049 100),Z3204⟩,⟨Z660,Z1393,Z2348,Z3639⟩,⟨Z897,(R u63 Z1571 63),Z2610,Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z475 12),Z4148,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u57 Z1245 57),(R u121 Z2093 121),(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z720 u80 80),(R u85 Z1482 85),Z2374,Z3746⟩,⟨Z931,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u52 Z2665 52) 60),Z3970⟩⟩,⟨⟨⟨Z289,Z4071,Z289,Z289⟩,Z1128,(R u101 Z1937 101),(R u121 Z2945 121)⟩,⟨(R u12 Z515 12),Z1325,(R u108 Z2158 108),Z3447⟩,⟨(R Z774 u80 80),Z1517,(R Z2434 u127 127),Z3823⟩,⟨Z971,(R u37 (R u1 Z1672 1) 37),Z2776,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R u101 (R u65 Z1703 65) 101),Z2794⟩,⟨⟨(R Z326 u5 5),Z4077,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1140 21),Z1958,(R u121 Z2981 121)⟩,⟨(R u12 Z521 12),Z1334,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u16 (R u12 Z782 12) 16),Z1527,(R u108 Z2467 108),Z3896⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4018,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1027,Z1782,Z2838⟩,⟨⟨(R Z401 u80 80),Z4100,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1180,(R u101 Z2000 101),Z3158⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1375,Z2325,Z3601⟩,⟨Z830,Z1550,Z2586,Z3914⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u108 (R u100 Z1849 100) 108),Z2901⟩,⟨⟨(R u65 Z449 65),Z4133,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1224,(R u100 Z2054 100),Z3209⟩,⟨(R u16 Z684 16),(R (R Z1443 u76 76) u124 124),Z2359,Z3661⟩,⟨Z920,Z1582,(R Z2643 u116 116),Z3955⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4057,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1085 21),(R u101 Z1898 101),(R u121 Z2934 121)⟩,⟨⟨Z492,Z4155,Z492,Z492⟩,(R u121 Z1271 121),(R u121 Z2109 121),Z3318⟩,⟨Z761,(R u85 Z1493 85),Z2379,Z3767⟩,⟨Z941,Z1643,(R u37 (R u21 Z2720 21) 37),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,Z1730,Z2799⟩,⟨⟨Z335,Z4084,Z335,Z335⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u121 Z3040 121)⟩,⟨Z532,Z1338,(R u108 (R u100 Z2251 100) 108),Z3503⟩,⟨(R u16 Z787 16),Z1533,Z2488,Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1038 u116 116),(R u100 Z1796 100),(R Z2853 u127 127)⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,Z1206,(R u100 Z2042 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z645,Z1385,Z2335,Z3610⟩,⟨(R u21 (R u1 Z849 1) 21),Z1558,(R Z2591 u116 116),Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4042,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),(R u108 (R u100 Z1859 100) 108),Z2909⟩,⟨⟨(R u12 Z462 12),Z4137,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1228,Z2064,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z706,Z1447,Z2367,Z3668⟩,⟨Z924,Z1591,(R u60 (R u52 Z2649 52) 60),Z3962⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4061,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨Z504,Z1288,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3325⟩,⟨Z767,Z1504,Z2417,Z3795⟩,⟨Z956,Z1654,(R u101 (R u85 Z2746 85) 101),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u52 Z1005 52),(R u100 Z1751 100),Z2806⟩,⟨⟨(R Z349 u69 69),Z4088,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1158 85),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨Z554,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,Z3521⟩,⟨(R u16 Z791 16),Z1539,Z2541,Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1045 21),(R u100 Z1800 100),(R u52 Z2860 52)⟩,⟨⟨(R u1 Z415 1),Z4122,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,Z2046,Z3186⟩,⟨Z651,Z1390,Z2343,Z3632⟩,⟨(R u85 (R u65 Z875 65) 85),(R u63 Z1563 63),(R u52 Z2600 52),Z3946⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z472 12),Z4143,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1235,(R u57 Z2076 57),Z3305⟩,⟨Z717,(R u85 Z1475 85),Z2371,Z3701⟩,⟨Z928,(R Z1605 u127 127),(R u60 (R u52 Z2656 52) 60),Z3966⟩⟩,⟨⟨⟨Z284,Z4068,Z284,Z284⟩,(R u85 Z1110 85),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨(R Z509 u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2147 108),Z3388⟩,⟨(R Z771 u80 80),Z1512,(R Z2431 u127 127),Z3816⟩,⟨Z968,(R Z1658 u80 80),Z2768,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,Z1755,(R u63 Z2823 63)⟩,⟨⟨Z383,Z4093,Z383,Z383⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨Z558,Z1369,(R u101 Z2310 101),Z3545⟩,⟨(R u16 (R u12 Z795 12) 16),Z1543,(R u52 Z2557 52),Z3909⟩⟩,⟨⟨⟨Z87,Z4032,Z87,Z87⟩,(R u21 Z1050 21),Z1811,Z2888⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1220,(R u100 Z2050 100),Z3205⟩,⟨(R Z669 u69 69),Z1421,Z2351,Z3641⟩,⟨Z898,(R u63 Z1572 63),Z2613,Z3951⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u121 Z2930 121)⟩,⟨⟨Z477,Z4149,Z477,Z477⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z721 u80 80),(R u85 Z1484 85),Z2375,Z3747⟩,⟨Z932,Z1636,(R u52 (R Z2670 u36 36) 52),Z3971⟩⟩,⟨⟨⟨Z291,Z4072,Z291,Z291⟩,Z1129,(R u101 Z1939 101),(R u121 Z2977 121)⟩,⟨(R u12 Z516 12),Z1326,Z2168,Z3469⟩,⟨(R Z775 u80 80),Z1518,Z2435,Z3825⟩,⟨Z972,(R u37 (R u1 Z1677 1) 37),Z2790,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,(R u101 (R u65 Z1704 65) 101),Z2795⟩,⟨⟨Z331,Z4081,Z331,Z331⟩,(R u21 Z1141 21),(R u37 Z1959 37),(R u121 Z2982 121)⟩,⟨(R u12 Z522 12),Z1335,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3498⟩,⟨(R u16 (R u12 Z783 12) 16),Z1529,(R u108 Z2472 108),Z3897⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4019,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1029,Z1783,Z2839⟩,⟨⟨(R Z403 u80 80),Z4114,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1182,Z2009,Z3166⟩,⟨Z618,Z1377,Z2329,Z3602⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,(R Z2588 u116 116),Z3916⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4039,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),(R u108 (R u100 Z1853 100) 108),(R Z2906 u116 116)⟩,⟨⟨(R u65 Z450 65),Z4134,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R u100 Z2055 100),Z3210⟩,⟨(R u16 Z687 16),(R (R Z1444 u76 76) u124 124),Z2361,Z3663⟩,⟨Z921,Z1584,(R Z2644 u116 116),Z3957⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4058,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121)⟩,⟨⟨Z495,Z4158,Z495,Z495⟩,(R u121 Z1274 121),Z2112,Z3319⟩,⟨Z762,Z1496,Z2381,Z3769⟩,⟨Z944,Z1647,(R u101 (R u85 Z2736 85) 101),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,Z1732,Z2802⟩,⟨⟨Z343,Z4085,Z343,Z343⟩,(R Z1154 u151 151),(R u37 Z1974 37),(R u121 Z3041 121)⟩,⟨Z538,Z1339,(R u108 (R u100 Z2254 100) 108),Z3505⟩,⟨(R u16 (R u12 Z788 12) 16),Z1536,Z2511,Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1039 u116 116),(R u100 Z1797 100),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,(R u100 Z2043 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z647,Z1387,Z2340,Z3611⟩,⟨(R u85 (R u65 Z862 65) 85),Z1559,Z2592,Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4043,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u108 (R u100 Z1862 100) 108),(R Z2910 u116 116)⟩,⟨⟨(R u12 Z463 12),Z4139,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1229,(R u57 Z2067 57),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z714,(R u21 Z1449 21),Z2368,Z3670⟩,⟨Z925,Z1596,(R u52 Z2651 52),Z3963⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4063,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨Z505,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3326⟩,⟨Z768,Z1506,Z2421,Z3800⟩,⟨Z959,(R Z1655 u80 80),Z2753,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1752 100),(R u63 Z2811 63)⟩,⟨⟨(R Z352 u69 69),Z4089,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨Z555,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3522⟩,⟨(R u16 Z792 16),Z1540,Z2548,Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u100 Z1801 100),Z2862⟩,⟨⟨(R Z429 u137 137),Z4124,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1217,Z2047,Z3198⟩,⟨Z654,Z1391,Z2345,Z3633⟩,⟨Z883,(R u63 Z1566 63),(R u52 Z2601 52),Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1885 37),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z473 12),Z4144,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3306⟩,⟨(R Z718 u80 80),(R u85 Z1478 85),Z2372,Z3704⟩,⟨Z929,Z1606,(R u60 (R u52 Z2658 52) 60),Z3967⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,(R u85 Z1111 85),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨(R Z511 u76 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2154 108),Z3428⟩,⟨(R Z772 u80 80),Z1513,(R Z2432 u127 127),Z3820⟩,⟨Z969,Z1659,Z2770,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,Z1757,(R u63 Z2824 63)⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,(R u85 Z1169 85),(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨(R Z560 u76 76),Z1372,(R u101 Z2311 101),Z3546⟩,⟨(R u16 (R u12 Z796 12) 16),Z1544,Z2560,Z3910⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R u21 Z1053 21),Z1817,Z2889⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1221,Z2051,Z3206⟩,⟨(R Z670 u69 69),Z1422,Z2353,Z3645⟩,⟨Z901,(R u63 Z1573 63),Z2639,Z3952⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u121 Z2931 121)⟩,⟨⟨Z478,Z4150,Z478,Z478⟩,Z1256,(R u121 Z2100 121),(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z723 u80 80),(R u85 Z1487 85),Z2376,Z3749⟩,⟨Z933,Z1637,(R u37 (R u21 Z2710 21) 37),Z3972⟩⟩,⟨⟨⟨Z293,Z4073,Z293,Z293⟩,(R u21 Z1130 21),(R u101 Z1940 101),(R u121 Z2978 121)⟩,⟨(R u12 Z518 12),Z1327,Z2170,Z3473⟩,⟨(R u16 (R u12 Z778 12) 16),Z1519,(R u16 Z2450 16),Z3854⟩,⟨Z979,(R u37 (R u1 Z1678 1) 37),Z2791,Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
