import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2755311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 15906250925) (lf 6107603027) (lf 8855513644349823500462)) (node (node (lf 112161729937549) (lf 15772418144) (lf 112161729937549) (lf 112161729937549)) (lf 103916265447573) (lf 16846135515) (lf 7852564533)) (node (lf 2214780937) (lf 1153024871049330848) (lf 1843297) (lf 1153061709118619886)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 9076870067985174806694) (lf 3260747))) (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 522464291522641940) (lf 132507057856689)) (node (node (lf 1204243) (lf 16108052592) (lf 1204243) (lf 1204243)) (lf 135252279705750) (lf 68725987057749) (lf 2089207)) (node (lf 6241624097) (lf 55531042086981) (lf 141302345474257) (lf 3162371)) (node (lf 11745419399) (lf 15906480269) (lf 1958123) (lf 3342701))) (node (node (node (lf 1543577607) (lf 15302418532) (lf 1543577607) (lf 1543577607)) (lf 16174686383) (lf 1761367) (lf 1007715)) (node (lf 3556941843) (lf 12550824091) (lf 1008927827197329612) (lf 9372081034554964132026)) (node (lf 1319057) (lf 56630687883271) (lf 59930162520101) (lf 3227943)) (node (lf 128104984289447) (lf 14966972615) (lf 132507057823949) (lf 125353990062096))) (node (node (node (lf 2751537159) (lf 14227955796) (lf 2751537159) (lf 2751537159)) (lf 1482931) (lf 9076770979996205891734) (lf 2056419)) (node (lf 98966046916740) (lf 16980091053) (lf 140202833862875) (lf 9445872513900345000124)) (node (lf 29139809902597) (lf 5369266184) (lf 1892455) (lf 3309875)) (node (lf 1925293) (lf 6510223377) (lf 69826572574767) (lf 14362632278)))) (node (node (node (node (lf 1204357) (lf 117659019165736) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 102157552558725185994768402) (lf 62129856946257)) (node (node (lf 13892722831) (lf 126459138850916) (lf 13892722831) (lf 13892722831)) (lf 9002857885867424759972) (lf 14967070875) (lf 16980549813)) (node (lf 1476558856) (lf 680003) (lf 53332555735073) (lf 1148555360443678942)) (node (lf 8412526037914533249156) (lf 7315529805) (lf 132506789388457) (lf 3162451))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 1071953480082833550) (lf 121510330785941) (lf 9445818464107210014896)) (node (node (lf 3422740499) (lf 17047576702) (lf 3422740499) (lf 3422740499)) (lf 1515701) (lf 8389402717) (lf 2056315)) (node (lf 14966595735) (lf 125907840311429) (lf 8302034753247350751392) (lf 3252619)) (node (lf 8486285992611741450374) (lf 6376005711) (lf 68727060930661) (lf 3309935))) (node (node (node (lf 4764917767) (lf 1597547) (lf 4764917767) (lf 4764917767)) (lf 132503030833321) (lf 423386199232135190) (lf 811059)) (node (lf 46732801122323) (lf 4094124085) (lf 53332690034775) (lf 563017031416119356)) (node (lf 1335331) (lf 127007486173319) (lf 522476937181675556) (lf 3162411)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 132507057627309) (lf 138548129792016))) (node (node (node (lf 73733) (lf 139652204838996) (lf 73733) (lf 73733)) (lf 1466515) (lf 14564376788) (lf 1859763)) (node (lf 1237015) (lf 12685090993) (lf 15101321431) (lf 2089087)) (node (lf 55528894275589) (lf 876623) (lf 531485236082262054) (lf 3326271)) (node (lf 1532067) (lf 132506252353743) (lf 110621361578709332567638062) (lf 15302156388)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 14698602707) (lf 62129789829200)) (node (node (lf 13892968591) (lf 138553766936676) (lf 13892968591) (lf 13892968591)) (lf 9002857885867424645268) (lf 1810525) (lf 1040503)) (node (lf 12550627475) (lf 1728707) (lf 53332488618016) (lf 141304358904033)) (node (lf 56627600613383) (lf 14027432133) (lf 131957033582760) (lf 3293535))) (node (node (node (lf 10000375941) (lf 139650057355316) (lf 10000375941) (lf 10000375941)) (lf 26941055115281) (lf 119311307415701) (lf 9445818463007429755056)) (node (lf 12013707411) (lf 1531963) (lf 8389369933) (lf 8523833435)) (node (lf 122056529363086) (lf 1026937276495052932) (lf 9445746396616225063072) (lf 3350935)) (node (lf 26940786663433) (lf 5302181903) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 16174686377) (lf 122610110881991) (lf 2056437)) (node (lf 3556941829) (lf 68723570810925) (lf 69825498701903) (lf 563013732344234044)) (node (lf 811043) (lf 1035945575395639430) (lf 128108474179749) (lf 3309867)) (node (lf 385069) (lf 5436465169) (lf 8855504637150434525356) (lf 12080021539))) (node (node (node (lf 335881) (lf 14362173526) (lf 335881) (lf 335881)) (lf 33538661720085) (lf 6376104027) (lf 1024117)) (node (lf 1237139) (lf 12416589985) (lf 140202699612375) (lf 572024230804963390)) (node (lf 99517413531813) (lf 1679555) (lf 131407277777063) (lf 3293509)) (node (lf 3288703013) (lf 123709085556881) (lf 132507192058031) (lf 1335403)))) (node (node (node (node (lf 873787397950718084) (lf 139649252048936) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 51132995624981) (lf 141303419363565)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16577405079) (lf 68725718605909) (lf 8523800663)) (node (lf 4093911067) (lf 6778626117) (lf 123710025179345) (lf 17249050865)) (node (lf 127005338443943) (lf 15906480325) (lf 909419) (lf 3309923))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 11216124826914795126800) (lf 9003002018649834406036) (lf 958515)) (node (lf 14161240211) (lf 4228341811) (lf 123709890928845) (lf 16980598971)) (node (lf 270353) (lf 6912925767) (lf 15504023779) (lf 3227941)) (node (lf 26391030841352) (lf 14027448519) (lf 110016382146554406048989228) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 117661971955796) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 122609976533143) (lf 2056439)) (node (lf 5704425477) (lf 16980091067) (lf 12913153249393756520526) (lf 139105067049149)) (node (lf 1859747) (lf 5436383241) (lf 8707908163813707907236) (lf 3244337)) (node (lf 10994736881380318609442) (lf 5436448785) (lf 69826572574823) (lf 1597603))) (node (node (node (lf 92368641532038) (lf 139652339056726) (lf 92368641532038) (lf 92368641532038)) (lf 522446697188851732) (lf 8255168603) (lf 8389566565)) (node (lf 1761431) (lf 140750106329264) (lf 14967038159) (lf 141304358985967)) (node (lf 125906229469349) (lf 1794255) (lf 9076870068535266394278) (lf 3227975)) (node (lf 7315234853) (lf 1008921229322190992) (lf 140203773452495) (lf 16912449571))))) (node (node (node (node (node (lf 548871) (lf 11274838056) (lf 548871) (lf 548871)) (lf 12684992677) (lf 5704933395) (lf 9372026984762365821102)) (node (node (lf 112161729912964) (lf 131956428636256) (lf 112161729912964) (lf 112161729912964)) (lf 101716973625493) (lf 14832853147) (lf 7852433461)) (node (lf 2214764553) (lf 1597507) (lf 53332690051153) (lf 1153061709118619870)) (node (lf 6641602578041397330052) (lf 1679437) (lf 132506789404901) (lf 3293515))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 522468140014665748) (lf 132507057660081)) (node (node (lf 1543675923) (lf 16912449643) (lf 1543675923) (lf 1543675923)) (lf 1107986675349635222) (lf 6510321749) (lf 16577781975)) (node (lf 6241624085) (lf 97926681115943859833552900) (lf 123709890896033) (lf 3187075)) (node (lf 15503581351) (lf 8707854109071898083468) (lf 1925347) (lf 3211631))) (node (node (node (lf 2617319431) (lf 15435874371) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 52232641470535) (lf 1007699)) (node (lf 5704425491) (lf 16845856923) (lf 1135030266232520908) (lf 2072701)) (node (lf 15100813457) (lf 98531217821735768159698950) (lf 55531981545509) (lf 3260711)) (node (lf 101716168319113) (lf 16040714439) (lf 132507057823917) (lf 126453501706256))) (node (node (node (lf 73735) (lf 15772319828) (lf 73735) (lf 73735)) (lf 12550840499) (lf 9076798002144061472918) (lf 2056403)) (node (lf 116558232961156) (lf 139100905971885) (lf 15101321435) (lf 9445872513899808129212)) (node (lf 55528894308389) (lf 647245) (lf 61029808365639) (lf 3211583)) (node (lf 1433763) (lf 7583965201) (lf 69826438291535) (lf 15033172003)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 14430150867) (lf 62129856946225)) (node (node (lf 113811198713999) (lf 15301697636) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424759956) (lf 14698569883) (lf 16443547861)) (node (lf 2147663880) (lf 811075) (lf 53332622934096) (lf 141304359002353)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 131957033582820) (lf 3227987))) (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 117112149942421) (lf 8892402629997261095088)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 12416622761) (lf 68725718556749) (lf 8523849851)) (node (lf 14966595727) (lf 125908377182341) (lf 9445746397716005191840) (lf 3260675)) (node (lf 1384489) (lf 7449747535) (lf 62129722662989) (lf 3342703))) (node (node (node (lf 4765048839) (lf 1925315) (lf 4765048839) (lf 4765048839)) (lf 11879686289) (lf 531476438915366934) (lf 679987)) (node (lf 172037) (lf 68723570860085) (lf 69825498701915) (lf 563017031415988284)) (node (lf 303139) (lf 127008023044231) (lf 522473088689405988) (lf 3195179)) (node (lf 8560118005452542083208) (lf 1712209) (lf 139104127590605) (lf 139647641436176))) (node (node (node (lf 2751602697) (lf 123159664394326) (lf 2751602697) (lf 2751602697)) (lf 12550824083) (lf 15034163414) (lf 1728691)) (node (lf 5838659603) (lf 12685090977) (lf 140202833862863) (lf 69826438225983)) (node (lf 88253503491431971867082756) (lf 876635) (lf 531481387455791142) (lf 3350935)) (node (lf 1925307) (lf 123709085573265) (lf 110621361574202983892762670) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 14430134419) (lf 62129789829168)) (node (node (lf 927837190414786694) (lf 139653278580836) (lf 927837190414786694) (lf 927837190414786694)) (lf 12416606375) (lf 53332555817045) (lf 974951)) (node (lf 14698111123) (lf 1859779) (lf 123710025212121) (lf 17249067249)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 131957033566376) (lf 3318163))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 62125695672361) (lf 121510330671253) (lf 1007733)) (node (lf 10403111059) (lf 4228358203) (lf 123709890978005) (lf 8523833403)) (node (lf 122056529330318) (lf 1630279) (lf 1859683) (lf 3227927)) (node (lf 26940786647049) (lf 7449862223) (lf 62129722466349) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 132503030800529) (lf 122610110881943) (lf 2007267)) (node (lf 5704425477) (lf 8389107765) (lf 69825364451415) (lf 141304224768221)) (node (lf 1351843) (lf 5436399685) (lf 130307497435301) (lf 3326251)) (node (lf 483373) (lf 62128917192783) (lf 9298240007368015970476) (lf 12080930868))) (node (node (node (lf 92918464454789) (lf 15772336214) (lf 92918464454789) (lf 92918464454789)) (lf 270245118056103956) (lf 6241869907) (lf 958565)) (node (lf 14429642899) (lf 17248493745) (lf 14967070935) (lf 572024230268092478)) (node (lf 95119098552453) (lf 1794253) (lf 128108608413863) (lf 3342661)) (node (lf 4094042157) (lf 132505178579089) (lf 140203907735759) (lf 1925283)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12013854871) (lf 6241869909) (lf 7986798679)) (node (lf 4093861909) (lf 6778691653) (lf 123709890961617) (lf 17249050849)) (node (lf 11342766215) (lf 13758931085) (lf 876643) (lf 3342691))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 11879702697) (lf 9002984002601856041108) (lf 1007735)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 139103322218709) (lf 17114816731)) (node (lf 794657) (lf 5839052807) (lf 8634112179769926238370) (lf 3309861)) (node (lf 26391030824968) (lf 14966989007) (lf 110016824881924623630434348) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 123159530176596) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 9076798002144061571270) (lf 2023651)) (node (lf 5704687637) (lf 139100906021045) (lf 12913288357932669026382) (lf 141304224653533)) (node (lf 1351717) (lf 5369282628) (lf 9003056068993060733092) (lf 3326257)) (node (lf 1433773) (lf 62128917192781) (lf 62129856897103) (lf 14227767331))) (node (node (node (lf 92368641532036) (lf 125359358771296) (lf 92368641532036) (lf 92368641532036)) (lf 522450545680875540) (lf 4501428942933745877018) (lf 8389566549)) (node (lf 14429642887) (lf 140750106329248) (lf 17114587351) (lf 141304358953199)) (node (lf 125905424130181) (lf 1925327) (lf 8781695141208057757862) (lf 3162443)) (node (lf 7315365933) (lf 1080978823360118928) (lf 140203773452463) (lf 16912769148))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 6107619411) (lf 9372022478413690945710)) (node (node (lf 9731956871) (lf 138553498501216) (lf 9731956871) (lf 9731956871)) (lf 103915996881045) (lf 14967070931) (lf 16980549861)) (node (lf 17593662603272) (lf 565315) (lf 53332690051105) (lf 1153061709118554334)) (node (lf 8412526040113757855906) (lf 5436448837) (lf 128108608659625) (lf 3342667))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 121510599237843) (lf 141303419314353)) (node (node (lf 3422724115) (lf 16913358972) (lf 3422724115) (lf 3422724115)) (lf 135252279607446) (lf 68725987057741) (lf 2023655)) (node (lf 10805797015) (lf 125908377247941) (lf 141302345441489) (lf 3195139)) (node (lf 127005338427527) (lf 1695823) (lf 2056427) (lf 3244399))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 11879686313) (lf 52232641372183) (lf 1007667)) (node (lf 3556941843) (lf 1126003273486450842) (lf 1135028616763703500) (lf 68726792364093)) (node (lf 1843361) (lf 127008023109831) (lf 59930162274341) (lf 3309863)) (node (lf 6789194545579406164104) (lf 13893165199) (lf 139104396091597) (lf 9664552976))) (node (node (node (lf 2751537159) (lf 131955623329876) (lf 2751537159) (lf 2751537159)) (lf 12148170899) (lf 9076798001593970114710) (lf 2056371)) (node (lf 116560313360530) (lf 1135011022429913260) (lf 123710025162959) (lf 9335178535360133824700)) (node (lf 55528088969221) (lf 745549) (lf 61029808136231) (lf 3277119)) (node (lf 1532079) (lf 62128917192721) (lf 69826438291503) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 14698586323) (lf 62129856716849)) (node (node (lf 11745222791) (lf 15772450916) (lf 11745222791) (lf 11745222791)) (lf 9002839869819446395028) (lf 16846119067) (lf 16443547829)) (node (lf 2147647496) (lf 1614019) (lf 53332622934048) (lf 141304359002337)) (node (lf 1368103) (lf 7315497029) (lf 1080992019110461608) (lf 3211615))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 62125695688745) (lf 121510599237829) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (lf 1515689) (lf 6241820749) (lf 8389615707)) (node (lf 87971266216078) (lf 954875284410613892) (lf 9445746397716005126304) (lf 3293443)) (node (lf 26940786663461) (lf 6375989319) (lf 62129722662957) (lf 3252619))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 16174686381) (lf 531472590289027094) (lf 4501537042519412064306)) (node (lf 434197) (lf 8389107771) (lf 53332690001999) (lf 563017030879117372)) (node (lf 319523) (lf 963883583311200390) (lf 522476937181429796) (lf 3244331)) (node (lf 8560118009301034123400) (lf 6510223439) (lf 139104127590573) (lf 11274616867))) (node (node (node (lf 139273) (lf 125358687682646) (lf 139273) (lf 139273)) (lf 1482805) (lf 15034163412) (lf 9224480056518695862450)) (node (lf 5838659591) (lf 12685025441) (lf 15101321423) (lf 572024230805094494)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 531485236082032678) (lf 3178821)) (node (lf 1053944579064430754) (lf 132505178595473) (lf 140203907735783) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 8043744303020015894674) (lf 62129789599792)) (node (node (lf 44533509529617) (lf 15435915366) (lf 44533509529617) (lf 44533509529617)) (lf 12416606359) (lf 68725987057755) (lf 974935)) (node (lf 14698373275) (lf 1613893) (lf 141302345490653) (lf 17249067233)) (node (lf 10847144907794593103878) (lf 15906513101) (lf 1925227) (lf 3342687))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 62125695639569) (lf 9003002018649834406084) (lf 958563)) (node (lf 12013723795) (lf 4094124083) (lf 139103322218715) (lf 17114833147)) (node (lf 122056126677134) (lf 5839118407) (lf 6913040483) (lf 3277079)) (node (lf 26391030841380) (lf 7449731087) (lf 68726792429645) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (lf 16174686353) (lf 119311441649815) (lf 2007251)) (node (lf 5704687637) (lf 8389107757) (lf 69825364418639) (lf 139105067180253)) (node (lf 1368227) (lf 4765294601) (lf 9003074085041039229124) (lf 3178801)) (node (lf 876591) (lf 6510223437) (lf 9298226494919463764140) (lf 1597475))) (node (node (node (lf 79174032212100) (lf 131955757547606) (lf 79174032212100) (lf 79174032212100)) (lf 522450545680990244) (lf 8255152219) (lf 958549)) (node (lf 14429642899) (lf 17248493729) (lf 17114587355) (lf 572022031244836926)) (node (lf 125905692598437) (lf 1925325) (lf 131407143297191) (lf 3162439)) (node (lf 7315267629) (lf 132506252353681) (lf 140203907735727) (lf 16107044899)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 522468140014780484) (lf 132507192107185)) (node (node (lf 7674638256168252850312) (lf 139653412798566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167016493206) (lf 8389369947) (lf 17114783975)) (node (lf 4093911061) (lf 5704818693) (lf 141302345474265) (lf 17248952545)) (node (lf 15503532199) (lf 15906611405) (lf 1007723) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849705) (lf 9003002017000365523092) (lf 974931)) (node (lf 1220629) (lf 12685107355) (lf 139103322218701) (lf 17114816699)) (node (lf 6509830161) (lf 6912794631) (lf 1876069) (lf 3326245)) (node (lf 97318121824421) (lf 16040730831) (lf 110016824868412175078228012) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 125358553464916) (lf 13356032135) (lf 13356032135)) (lf 3557187603) (lf 8191327264458147414166) (lf 2023635)) (node (lf 117110136283283) (lf 12685058221) (lf 12913288357382577635406) (lf 9445872513900345131228)) (node (lf 29140078370853) (lf 4698177544) (lf 9003074083391570215076) (lf 3227955)) (node (lf 1417379) (lf 53331750395921) (lf 62129856897071) (lf 14228414548))) (node (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 99517816152213) (lf 14967087323) (lf 8389566517)) (node (lf 2214780949) (lf 140750106263712) (lf 17114587343) (lf 140204578824415)) (node (lf 125906229502117) (lf 1794243) (lf 9076843046387410583718) (lf 3195211)) (node (lf 11879686309) (lf 1728595) (lf 131407143362735) (lf 17046683683))))) (node (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 5839151123) (lf 1974385)) (node (node (lf 11745239183) (lf 139653010145376) (lf 11745239183) (lf 11745239183)) (lf 6936804533563976614036) (lf 16846151899) (lf 16980549845)) (node (lf 2147663892) (lf 581699) (lf 53332689952801) (lf 1153061708850118878)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 132506789404841) (lf 3178833))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 121510330785989) (lf 9445818464107210014928)) (node (node (lf 5570207763) (lf 17046683755) (lf 5570207763) (lf 5570207763)) (lf 135251876954262) (lf 6510321741) (lf 2023639)) (node (lf 10805797007) (lf 117111747289221) (lf 9445746397716005191888) (lf 3227907)) (node (lf 15503515783) (lf 5436465223) (lf 1941613) (lf 3285391))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 97318390276241) (lf 531476438915366982) (lf 811091)) (node (lf 5704425491) (lf 1548349) (lf 1826911) (lf 563017031416119388)) (node (lf 15100813457) (lf 118211393151111) (lf 522476937181675588) (lf 3326247)) (node (lf 8560118009301034123428) (lf 16040845519) (lf 139104396091565) (lf 15771762704))) (node (node (node (lf 2751537157) (lf 138552693194836) (lf 2751537157) (lf 2751537157)) (lf 1532083) (lf 123709622509781) (lf 1859795)) (node (lf 116560313360516) (lf 174826577149998) (lf 140202833862871) (lf 9445872510601273245884)) (node (lf 55528894341157) (lf 647235) (lf 531485236082262086) (lf 3309887)) (node (lf 1925295) (lf 101553901350691461298487312) (lf 110620845065368920025317422) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 14295916691) (lf 62129722499121)) (node (node (lf 113811198697607) (lf 131956697071716) (lf 113811198697607) (lf 113811198697607)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 16443416757)) (node (lf 1269787) (lf 1630403) (lf 53332622835744) (lf 17249067261)) (node (lf 56628003282983) (lf 7315628109) (lf 128108541542568) (lf 3277151))) (node (node (node (lf 13221568645) (lf 138550545711156) (lf 13221568645) (lf 13221568645)) (lf 62125695688721) (lf 134705007239381) (lf 9445818464106941382832)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 12416622761) (lf 8389369941) (lf 8389615675)) (node (lf 122056529363094) (lf 1026932878448541828) (lf 9445746397715736690848) (lf 3326211)) (node (lf 22542605918217) (lf 7449731143) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 11879653521) (lf 531476438915268630) (lf 2023669)) (node (lf 696341) (lf 4094074925) (lf 69825498701911) (lf 4612235521360850026556)) (node (lf 417827) (lf 1035941177349128326) (lf 130307497681093) (lf 3260715)) (node (lf 8560118009301034107016) (lf 7583965263) (lf 130307497500845) (lf 11275624488))) (node (node (node (lf 2751602697) (lf 126458199326806) (lf 2751602697) (lf 2751602697)) (lf 33538661834789) (lf 1794139) (lf 2007157)) (node (lf 1252047976952643590) (lf 17248526513) (lf 17114603743) (lf 572024230805094462)) (node (lf 88255274414894044026257412) (lf 1695949) (lf 131407277777095) (lf 3227973)) (node (lf 1417261) (lf 132506252353741) (lf 132507192058063) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 1744981) (lf 62129655382064)) (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416508055) (lf 6510321755) (lf 8523800679)) (node (lf 119859250946194) (lf 5704884293) (lf 123710025212065) (lf 141304224686305)) (node (lf 11745435815) (lf 14832738501) (lf 893035) (lf 3162467))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 11215841098488869093392) (lf 8117540287063797563540) (lf 958547)) (node (lf 14161207443) (lf 8254890043) (lf 139103053766869) (lf 16980599003)) (node (lf 1318945) (lf 6912860231) (lf 106993846205060452603936802) (lf 3178789)) (node (lf 22542538801160) (lf 4058707078566841466894) (lf 68726792429613) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (lf 8855234388183685070992) (lf 135804250415255) (lf 2007219)) (node (lf 3556941829) (lf 12685107381) (lf 105785658228184424664186958) (lf 139105067180221)) (node (lf 1466531) (lf 5436399625) (lf 9003074085041039229092) (lf 3211569)) (node (lf 876603) (lf 7583965261) (lf 1957999) (lf 1335363))) (node (node (node (lf 92368171745412) (lf 138552827412566) (lf 92368171745412) (lf 92368171745412)) (lf 522450545680990228) (lf 6376087635) (lf 958517)) (node (lf 1237127) (lf 103366442483872) (lf 140202699579599) (lf 4686022498755334094910)) (node (lf 99517145063557) (lf 1695939) (lf 9076870068535266394310) (lf 3211591)) (node (lf 4094009381) (lf 1080987069898670284) (lf 132507191861423) (lf 16107462768)))) (node (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 522468140014780436) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 16107044971) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 135252279705766) (lf 53332555767885) (lf 17114783959)) (node (lf 6241394709) (lf 6778560517) (lf 123709890961569) (lf 1157564759124345056)) (node (lf 127004935774343) (lf 14832738445) (lf 1941739) (lf 3309933))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 11879702673) (lf 9003002018649834291348) (lf 974899)) (node (lf 172051) (lf 16845873339) (lf 139103053717709) (lf 16846119099)) (node (lf 6509830161) (lf 56630687948871) (lf 59930162520133) (lf 3211559)) (node (lf 128104447402149) (lf 14027448463) (lf 139104396091621) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 11289668610479358230546) (lf 9076798002144061571222) (lf 2023603)) (node (lf 117110136283269) (lf 16980091061) (lf 123710025195735) (lf 9445872513900345131196)) (node (lf 55528357437477) (lf 5369282568) (lf 9003074085041038983332) (lf 3277107)) (node (lf 1532077) (lf 7584096337) (lf 69826572574799) (lf 14362001443))) (node (node (node (lf 112709673787525) (lf 15033262176) (lf 112709673787525) (lf 112709673787525)) (lf 103916265447589) (lf 14832853203) (lf 7852564565)) (node (lf 1543675913) (lf 140749837828256) (lf 9371954918371161194702) (lf 9445881521099734106334)) (node (lf 125905692565637) (lf 1925339) (lf 9076870068535266164902) (lf 3244363)) (node (lf 11879686285) (lf 5839167571) (lf 140203773255855) (lf 17046986878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa92458c339088d 0xa4214ec29d0cbe 0xa82143c2870cae 0x1aac378429184c2) (w 0x22ce1ff844a854b 0x22d636386430839 0x22de31e86430de1 0x1126227863d0891)) (q (w 0x113e37386510dc5 0x116a371c0d504ed 0x112227bc69f09ee 0x194c2af46e78672) (w 0x19a42bc45598ab2 0x1764377455f8cbe 0x197433186fe9173 0x16fc01c832e9177))) (q (q (w 0x1adc36e84350872 0xe0245ec40d0d0e 0x112a45fc4ed09c6 0x10da460c63f0c96) (w 0x1b7221bc43f0caa 0x107a21fc6870d6a 0x1a7c22f48c387fe 0x231e35586ca918b)) (q (w 0x117622e865d08c5 0x118e32782990515 0x45a464c0cd04ed 0x1d0a465c26904ce) (w 0x16fc41247438f4e 0x2212466c82d105e 0x14d42b348cf828a 0x1ad438786e091a3)))) (q (q (q (w 0x23563d8877c91a7 0x234a46bc6b50dc1 0x14aa46cc2df0d12 0x236e0a284ef0e2a) (w 0xa8246ec6470a95 0x1a9c15048df8d42 0x238e35586ec91c3 0x1bb2472c4e908bd)) (q (w 0x23a622388e78c86 0x128c211c6750845 0x23b635586ee91d7 0x7b2477c6b50dbd) (w 0x54c0b88179111a 0x235e38688d691e3 0x1bba479c6b90589 0x197c14548f58d22))) (q (q (w 0x23e612281ec91ef 0x9ca47dc2510601 0x113a139c27b0c72 0x1a1c40f427b8b7e) (w 0x1e4c3c146398d12 0x23f60ec836d0ea2 0x23fe2d085f503d9 0xa8a480c2d905c2)) (q (w 0x99414549038336 0xed4474490581ba 0x94417c43b18762 0x23a616f86e0876b) (w 0x1cc43a949078d12 0x66c14e475383b2 0x242e1ff84209213 0x152a486c2690541))))) (q (q (q (q (w 0x1ae40f6490f8c92 0x1cce3d687329223 0x15fa489c4c70a1d 0x65c14e49158d4a) (w 0x246629a854a922f 0x246e0a981550395 0x242a48ec5a7089d 0x1ac4378490b8cea)) (q (w 0x248635b848e923f 0x762491c64b0841 0x176437a47518ea2 0x249e1e18604924b) (w 0x159a494c6570db9 0x24b629a892b8bb2 0x24be0a284ef0265 0x55c498c6a70545))) (q (q (w 0xb4c365493382aa 0x16a436849358952 0x24e610f82f6926f 0x4b41e0848909fd) (w 0x1afc33644898266 0x24ee169827489ff 0x1e8a49ec64b04ed 0x24fe2f3836d11aa)) (q (w 0x1d344a0c7ad0e4d 0x81c2e94943800a 0x7b24a2c5550ab6 0x124421e494785c6) (w 0x251e16d89469293 0xdb400289410efd 0x252e33287089283 0x1b224a6c6410a91)))) (q (q (q (w 0x133c223494f858e 0x1cc0e749518d32 0x1cbe398872e92a7 0x151a398c2650175) (w 0x255e20e89558c8e 0x1afc4acc2670cd9 0x58c0da495b8822 0x257e13381ec92bb)) (q (w 0x107a4b0c6ab0d8d 0x1a0c251896381b6 0x259e0b1854a92cb 0x14424b4c2c705f9) (w 0x17241c0496b87be 0xc3c31786290772 0x18bc100862692db 0x175631385d512df))) (q (q (w 0x42a4b8c6bd03d9 0xf94287497381d2 0x25de18d841c92eb 0x124bcc3cb0a21) (w 0x1b2a393c7290e4e 0x87c17c47298cf6 0xfe61fc862692f7 0x25f613c864b083d)) (q (w 0x18ba4bfc21f05f9 0x1ac08549818796 0x13fe20884fe9307 0x20924c2c07106b9) (w 0x169c31549878636 0x262e07481069313 0xa824c6c38d0d8d 0x263e0aa81a312be)))))) (q (q (q (q (q (w 0x20aa4c8c2610511 0x6640f6499384c2 0x1c41ef835e932b 0x250e4a181d8932f) (w 0x26660ad83150ab5 0x266e35e826b0cd9 0x7624cec3df06b5 0x190c363474d8e9a)) (q (w 0x19042a3499f883e 0x268e09b810c9343 0x7b23bfc77f06d9 0x190c36549a585ae) (w 0xd6a4d4c41d134f 0x4324d5c3df0636 0x248c13c49ad80be 0x26c6101828a935f))) (q (q (w 0x26ce34180d504f1 0x1c44dac06d0f69 0x26e62e68556936f 0x10724ddc6450de1) (w 0x1c8400249bd893e 0x128c20f47218e46 0x26fe16382f68e47 0x14324e0c4a30a19)) (q (w 0x3a422449c38276 0x25c62d28970938b 0xbda4e3c4c70a19 0x1ad438049c98282) (w 0x2736034810c9397 0x1b1a4e7c32b0ab5 0x4324e8c6790b52 0x58c0db49d381a2)))) (q (q (q (w 0x275e32286ca93ab 0x96415049d984ee 0x9dc05e843c93b7 0x277e03889d493bb) (w 0x278640484cf1031 0x278e20782690cd9 0x1a0c4f2c4a31185 0xb4c37149e781b6)) (q (w 0x102c22f49e98cfa 0xb0c160866c93d7 0x16c416886c88583 0xdb446a878c8587) (w 0x24a26ec4dd11ab 0xb744d249ed8446 0x24de33c8936934b 0x1efa4f7c5e10dd9))) (q (q (w 0xe642ab49f180d6 0xc5421b49f38ab6 0x27de1dc852893eb 0x1ca24fcc40b0875) (w 0x1522394c2d3095e 0x27f613c89fb8c92 0x19f406d84af1185 0x18bc1ca862893ff)) (q (w 0x280e03881b89403 0x159a502c137013d 0x28262268a078c8e 0xbfc17d823f1349) (w 0x19940fe82889417 0xd7a506c2010dbe 0xdc2314a0f87c6 0x118e32782611322))))) (q (q (q (q (w 0x107a508c5d90dd9 0x17ec0f64a13895e 0x285e272845a942b 0x27e250cc5d90c29) (w 0x104c2304a1b88ce 0x1c0a50ec6a701ea 0x269250fc6a709ce 0x1c0a510c2df114a)) (q (w 0xc542ae4a2389de 0x289e29a8568944b 0x19ec35584af0d95 0x98c0c382889453) (w 0x56c1434a2b83be 0x28be1e18602945b 0x28c62f185e511f9 0x15e2519c6470ad5))) (q (q (w 0x17642b44a358a72 0x28e63208566946f 0x22fe40e882b117d 0x14ba51dc4e90a5d) (w 0x1b2251ec3e909ca 0xccc2c04a3f8b52 0xa7a521c5d71483 0x1532522c7010ae2)) (q (w 0x3a41514a478b52 0x292e1f183609493 0x87c17f4a4d80de 0x294607482a0949f) (w 0x15aa529c1a3053d 0x295e29a8a558672 0x1244463c671118d 0x1b8425d80e294b3)))) (q (q (q (w 0x296e003800f0e36 0xa7a52ec6910549 0x119c4f54a5f8d42 0x298618a854a93d7) (w 0x287a531c0bd1459 0x28cc2234a1f8e2a 0xffc338841e9467 0x19d44334a65895e)) (q (w 0x16fc36f4a678ce2 0x21942ec885e94d3 0x2496348892494d7 0x15f2536c3390899) (w 0xccc1af4a6f80a2 0x284e33a8a1294e3 0x238a539c6951165 0x16042c84a758bb2))) (q (q (w 0x1604330870094ef 0xc541b04a798d3a 0x1cbe397800494f7 0x15f253ec69d0af1) (w 0x29fe29c85830d46 0x2692540c06f06c1 0xf8c30b4a838482 0x293e527829e950b)) (q (w 0x2a1e328864f0e01 0x1f2a544c1a70545 0x15b2545c8ad046a 0x6041464a8d8672) (w 0x89414f4a8f8d1a 0x1a8435a87011523 0x2a5632c82909527 0x294a50cc3e31431))))))) (q (q (q (q (q (q (w 0x1a941484a538d4a 0x2a661638a28952f 0x23124d8c9b10519 0x63414e4a9b89ce) (w 0x2a7e2ec8612953b 0x19b2516c2c71459 0x88c0994aa1857e 0x87c14e4aa3853a)) (q (w 0x2a9e29a856a954b 0x295a554c6a10521 0x25c43804a578d36 0x1eec11a88649557) (w 0x2abe0a282fe955b 0x15b2558c059053d 0x10e2559c3390bb2 0x8844b84ab58976))) (q (q (w 0xb8416c81ec956f 0x2aee33287009573 0xbfa55ec5390aed 0x17d44b84aa5954a) (w 0xbea55fc7070e06 0x1572541c2ff1506 0x2b0e36e8ac18cc2 0x1c1a562c2df05f5)) (q (w 0x27b2382c7050cb2 0x1694360470780aa 0x18162d086048d83 0xd3a300c5a10c01) (w 0xc4c29d434f861e 0xd36187834c8a77 0xcb220ac3110829 0xc34197432d861a)))) (q (q (q (w 0xcc61868330865f 0xd420d4c1550351 0x16843014351861e 0x17462cf85d08c07) (w 0x61a2e9c59f0ba5 0x54c0c1418782a6 0x6260a981888307 0x6120c5c1530315)) (q (w 0x1684493418582a6 0x27b61548aa8924f 0x16f2517c5a1145d 0x165c2dd45bd8b2e) (w 0x16e62cb85b88b77 0x6520c9c14d0325 0x53c12f4195829a 0x1026184840884bf))) (q (q (w 0xd0a191c3050645 0x52c0b54343860e 0x17a62cc85e882d7 0x179a2f5c5990bd5) (w 0x166c29b45e78b32 0x5b60a5816c8a6f 0x24220b7c14b02dd 0x1a144dc490981ee)) (q (w 0x118e14c84629373 0x22c24e7c68b139d 0x1a044b34ac78d36 0x2b0e3428ac29593) (w 0x263a506c2e31419 0x7844b6498f8d4a 0x28ae0f48a2a92db 0x22f2565c14105f5))))) (q (q (q (q (w 0x13541d848bd86fa 0x2b3634d856c8763 0x28c2522c6a11489 0x1a6c5364a318b32) (w 0x1cb6396800494db 0x12392c7250009 0x1d240ec40058e56 0x1d263a581d88e57)) (q (w 0x97a0ecc74f03b1 0x1d7c12f474b8eba 0x97e3b0825e8e9f 0xdb23aec77b06d9) (w 0x1e041b6475f8efa 0x1dee3c1836c8ec3 0x10221b6c78506d9 0x1e24204477d8f16))) (q (q (w 0x1e063cd85368813 0x14da3c1c7990a6d 0x1ebc3ba45378f2e 0x1cae3d7872a8eeb) (w 0x10223aec7af0eb9 0x1ebc29b44098f5e 0x1c963d887248a6f 0x1d7a3a4c7b10e91)) (q (w 0x1eb439c475f8f62 0x1d063d687408e73 0x1de23b7c7ad0edd 0x1eb43a547798f5a) (w 0x1df63d6877c8e97 0x762002c7a70009 0x1e9c3b041d98f4e 0x1dc63c987708ec3)))) (q (q (q (w 0x1cb23c2c7930f21 0x1e4c3bd472d8f26 0x1da63b587688ef7 0x1d1a39ec76b0e79) (w 0x1dac3ad47478ed6 0x1dae42580188eb7 0x621bbc3770031 0xc3400c43118622)) (q (w 0x1e263ea8018861b 0x623c5c8490031 0xc3c00c43038606 0xc4e1898018861f) (w 0x621b8c3710031 0x201400c437d86fa 0x1e4e42080188f23 0x623cbc8350031))) (q (q (w 0x215c00c479990a6 0x1e9e42780188f37 0x623d6c8390031 0x20f400c47af908a) (w 0x1f5640e80188f63 0xe0200cc7b90031 0x1f641c04017802e 0x3600683808f73)) (q (w 0x1ee2009c0130701 0x1fcc3b543818fe6 0x14ee0ac853a8ed7 0x1e2a3c4c1490f11) (w 0x1f5c181478b8fe2 0xc4e0ac83128607 0x1e023dcc2ad1211 0x5443c1478182a2)))))) (q (q (q (q (q (w 0x14de0a885368f07 0x1e4a3c8c7cf0f21 0x1f743cb47938fd2 0x1e663fd87988f2f) (w 0x1e9a3cdc7ff0f35 0x1f843d647a78fee 0x1ebe3f687ae8f5b 0x1f523d8c7e50f61)) (q (w 0x1ecc00c47d58fa6 0x1ece3448a0c8033 0x22f23ecc98f0539 0x1a641d847f386e6) (w 0x201632482788763 0x153240ec16313f9 0x243c13a483582c6 0x96c4a1483982c6))) (q (q (w 0x9dc0b0883d84ba 0x1a0441c484184e6 0x211633e8a3e9073 0x15f2424c679147d) (w 0x213e0ce884b8d4a 0x214e2e083ef0c4d 0x215e27084eb0025 0x22f62e8820b0dc1)) (q (w 0x1c9a484c339104d 0x112c22484070676 0x20b42ec8826931f 0x28fe0bb828c941b) (w 0x224245ec8bd0db9 0x2092567c6710ce6 0xa7a568c6730cee 0x1a842f685870abe)))) (q (q (q (w 0x6742bc4ad3833a 0x6ea56bc5ed15ab 0x2b6e11a8ad980d6 0x2b760b1868104e9) (w 0xbec55c823f05fd 0x2b8618a843c95bf 0x2116422864515b9 0x98c571c0370511)) (q (w 0x19043634a2b9456 0x2502572c6790a92 0x108a4a0c4030802 0xf7c1b04ae7819e) (w 0x2bae067810c95d3 0x191c143815b0a95 0x19fc211841d017a 0x248e491827695db))) (q (q (w 0x113c37082011221 0x63c0c889429223 0x2bbe35a87029287 0xa2c01b8207030d) (w 0x113c37086650512 0x56c0c681b495e3 0x98c515828a95e7 0x92c11f81ec9457)) (q (w 0x2f4130828a95eb 0x2be6038810c95ef 0x4ec34482df15ee 0x247e265891e95ef) (w 0x2bee1e983db06d9 0x184257ec6b108f5 0x32c0864aff8b56 0x2bde1548af69603))))) (q (q (q (q (w 0x1cd6002873501dd 0x2c0e2eb84c70dfd 0x2c162cb85990c25 0x2c1e0a6814b0369) (w 0x2c2620980f30175 0x1f02585c0cf083d 0x11c39a4b0d8282 0x2c462518510961f)) (q (w 0x16f2589c0cf020d 0x107a58ac77b0f3e 0x3e41504b178802 0x1a9c13082a91633) (w 0x14fe29f864c9637 0x143258ec4930839 0x2c862498b1f8996 0x2c8e34f84fb15dd))) (q (q (w 0x2642592c69f15dd 0xe742e84b278552 0x124c2864b298dbe 0x2cb635c86e09657) (w 0x2c8a597c0890135 0x125c58f4b238e1e 0x2cc61cd8082963f 0x6e405f80cb161d)) (q (w 0x6ea587c10d0216 0x2cd60ad8b3380e2 0x185a59bc0bf0e59 0xd840dd8b398a8a) (w 0xd8259dc07107be 0x1e6a59ec0710636 0x2cfe454800d0026 0x107a5a0c70f15dd)))) (q (q (q (w 0x169c3084b438922 0x2d1e15482f6968b 0x1f9a5a4c2a90541 0x2d2e0a581510a92) (w 0x25225a6c0710215 0x3ec3cd4949817a 0x2d462d48546969f 0xc14185883f10a2)) (q (w 0x2d56250851096a7 0x165c2ce86c91145 0x2d66355884896af 0x1ab415b875315f5) (w 0xade36886c70a22 0x1fe42d484a115c9 0x1b1a5adc14b0fce 0x2f421c4b5d8952))) (q (q (w 0x2d862ce86c696bf 0x183c28842b7856e 0xade09d84a9056e 0xb345b1c6af0d95) (w 0x2d9e34f870896cb 0x1f7c1168233056d 0x2c6c43688771676 0xade57b8acf16a6)) (q (w 0x2bde2ee818f0ad1 0x2cee10a82170ddd 0x2da610a82170de9 0x18b25b5c70f11dd) (w 0x4325b6c6ef0bae 0x1ac5754b6f817a 0x1d743ce85ba96e3 0x1c4c17e4b738b2e)))))))) (q (q (q (q (q (q (q (w 0x8e4395875496eb 0x2dde012854c8473 0xa2a5bcc75d0f0d 0x26125bdc2610552) (w 0x15225bec307060a 0x1c2c5924b7f8b36 0xbe416e8abe9703 0x1e625c1c7130552)) (q (w 0xdb25c2c0fb01ea 0x165c5b0475b8eb6 0x5340a581b696c3 0x16d41908956970f) (w 0x2e1e0388b869713 0x1b1a5bac14116e9 0x2e2e2da83851342 0x4325c6c0490ad5))) (q (q (w 0x15225c7c06701a6 0x2e4e3398b918a6a 0x2e561d683b30acd 0x2e5e34482df16f5) (w 0x22ba5c6c0471719 0x17b43174b9989f6 0x2e7629a85469737 0x2dda5cfc071036d)) (q (w 0xf343bf4b7782ca 0x1a2416f89909743 0x2fc3934ba38552 0x29c2044ba58efe) (w 0xa9a053c41908e6 0x1b8220cc6a701f2 0x2ea61478ba78cca 0x1bb25d5c68905be)))) (q (q (q (w 0x22b25d6c59d0b32 0x22ba5d7c70f0e32 0x2ebe5d788ab0e26 0x1c125d4c6891751) (w 0x1a3c4334bb18bda 0x1a4c29a8b8c9767 0x2ede205843c976b 0x2c02553c693154d)) (q (w 0x1c41af4bb980ce 0x143c1d586ec9777 0x165c5bf4bbd89a2 0x16dc0f986c896ff) (w 0x26864d086c8977f 0xc325a4c2611691 0xf841b04bc18076 0x2f160d182a69787))) (q (q (w 0x2ae06180ab083d 0x3400b80130f25 0x59403381ba978f 0x2f2e05e8af89793) (w 0x280a5e6c693144d 0x1a245d94bcf8432 0x2f463538b489767 0x6e25e9c0df0f31)) (q (w 0x1fec5104bd5831a 0x54c5e04a2185be 0x2f5e263845c9783 0x1c45838b7d161d) (w 0xe141c48956960f 0x2f5e1998bd6961f 0x22b25ecc7a50bcd 0x1bba5edc7cb04aa))))) (q (q (q (q (w 0xe5c2614bdd8d66 0x171c4774bdf8876 0x2f8e0c682a697c3 0x2f961c283891169) (w 0x2d345f3c0e913d9 0x1dec3cf85b897d3 0x179a5f6c1fb17d7 0x12842864bef8f56)) (q (w 0x2fce35686ca97e3 0xc6c1ae80490e69 0x42c08680a3171e 0x68c2bc4b8f80e2) (w 0x2e3c42c4bf58be2 0x2e0c1268abe971f 0x1eb25c1c7130d42 0x21cc00b800d0026))) (q (q (w 0xb1c5e58b7a97ef 0x12a44638b8f0d1e 0x2fa443c88370fbe 0xbe25c7cb1b10da) (w 0x2fa61158bcb8552 0x21d443b871905be 0x2c6c15b8b8f160e 0x198438442b78276)) (q (w 0x2e3e2058464960f 0x10725fcc18d036d 0x18ec3794bfb8802 0x1c4c55f46f38dea) (w 0x9341208aaa8deb 0xc7c1ae4aab8e26 0x2ffe0ad8bf897fb 0x954600c14105f9)))) (q (q (q (w 0x3a4199845c9807 0x10ec1cb832e980b 0x301e00480dd0872 0x1b7a604c3790985) (w 0xea42864c0b8d72 0x303e18a835c981b 0x1432608c0131781 0x341974c138952)) (q (w 0x1344265877a982b 0x1344265877e982f 0x2c762008b1c9833 0x2cfe4548017167d) (w 0x237a60dc4fb10d1 0xf0c3844c1d81f2 0x30860a08a0a983f 0x7b21eec3dd0a21))) (q (q (w 0x143a611c24d0482 0x54c1444c2587c2 0x19941464c2782ae 0x30ae19984649853) (w 0x30643764c2d81d2 0x2bb416389a8985f 0x5c00987a69353 0x3741874aed9142)) (q (w 0x30ce35686c69863 0x14ea61ac4f908b5 0x2b8c145453b8b46 0x30de209831095c7) (w 0x10fa61cc2611839 0x26a61dc5c5097e 0x10cc1474c3d810e 0x2f0e0368bc28867)))))) (q (q (q (q (q (w 0x151a61fc73d02d5 0x310633c83190b6a 0x1e7a621c399065d 0x19e45c44c458ee2) (w 0x303660685109713 0x311e1d583a70acd 0x3126182830b0a8d 0x64a625c7a30bd1)) (q (w 0x19e44d44c4d867a 0x274014809a9353 0x31460cb829e989f 0x5aa278c4f108b5) (w 0x161c56b4c5383f2 0x31561e1834e95af 0x11641a64c578ade 0x105222cc05b0782))) (q (q (w 0x4fc6124c59816e 0x2740148082984b 0x3a414e40298136 0x29d262ec18d18b7) (w 0xe7c0414a758d2e 0x25c04e81ff0062 0x7fe38d8ac48063 0x1b721cfc7170db9)) (q (w 0x308c17f4c5f8b7e 0x26a2630c2fb05b2 0x1a9454449a98636 0x268633c89a09513) (w 0x2aaa631c31b0b52 0xd72555c69d0bda 0x13c5374c658636 0x29be2d38546809f)))) (q (q (q (w 0x272a633c0e90895 0x1c646304c698e1e 0x31ae1ef850e98c3 0x142a636c3e50c2d) (w 0xf942884c6f898e 0x117c1e0834e98e3 0x176c19b856698e7 0x31de09b89c698eb)) (q (w 0x143263cc33906b5 0x17343724c7b826e 0x31fe559880e98fb 0x28ca640c13d18d5) (w 0x1b9c074829d031a 0x142a519c3390d2a 0x19fc4bb4c8387be 0x321629c855692ef))) (q (q (w 0x1e42643c6990549 0x1182644c0f101ee 0x3743c84c8b8816 0xf1c3004c8d81be) (w 0x32461e5862c991f 0x297a649c31b15cd 0x32560d185fb1576 0x185a64bc0590351)) (q (w 0x4ec4e04c9987be 0x326e11586129383 0xa7c05680590f21 0x177c3764c9d8542) (w 0x3ac076872e993f 0x32863bf836d131e 0xeda651c20105f1 0x177c19a83b18762))))) (q (q (q (q (w 0x284634b8a10876f 0x1dfa5a8c67916a1 0xce41af4ca58e72 0x32a618d854a994f) (w 0x32ae0a08af505ed 0x2782656c1170269 0x1b45254caf9636 0x32ce10f81a89963)) (q (w 0x4ca65ac4bb089d 0x283a65bc29d00aa 0x51c56f4a0f80da 0x32e62578c9295bf) (w 0x108265dc0fb1915 0xc6c2114cbd92aa 0x330635588f4997f 0x330e2388477083d))) (q (q (w 0xc2433a80d50841 0xabc47d4cc5860a 0x10d401c843891f7 0x2bae09d8aea998f) (w 0x33c664c13b020d 0x333609d85109997 0x4ec667c0cd020d 0x23ae06788ea99a3)) (q (w 0x242a669c5f50e09 0x193c21c4cd581b6 0xc1c4ce4cd788be 0x19cc624499d860a) (w 0x33660a185289893 0x1c5c66dc3f50a59 0x1a742f686fe99bb 0xc2418389508dff)))) (q (q (q (w 0x27de27289f699bf 0x338618483070899 0x17cc671c4eb0e09 0xc14183835c99cb) (w 0xc2c182896699cf 0x81c0c149678cee 0x33ae38e852c99d3 0x32d4676c5530879)) (q (w 0x13bc3824cef8976 0x33ce27e870499e3 0xb4c13b4cf58be6 0x1a1c55a4cf7819a) (w 0x10e41cb843a99f3 0x2f7e5ef843899f7 0x2d4e41f867916a5 0x33f622d805b08bd))) (q (q (w 0x72267fc34708b9 0x156a680c05f04a6 0x1b40854d03865a 0x1ae424681169a0b) (w 0x31ee2488c7a891b 0x19b2683c4911385 0x1a1462f4d0984b2 0x342e662883298bf)) (q (w 0x343632c866319f9 0x14b2687c5d91981 0x9443184d1189de 0x3456035810c9a27) (w 0x174a68bc5bf1815 0x14e42ad4d19841a 0x248626f89209a37 0x29a2474c71b11d1))))))) (q (q (q (q (q (q (w 0xef43824a698d0a 0x33f41874d1d8776 0x348633186dc9a3f 0x1a1c1c88395086a) (w 0x34960b781ba9a47 0x2142693c3e30c29 0xef43144b5396a6 0x34ae33b88c89a53)) (q (w 0x163a696c5f70c51 0xd3c22d4d2f8356 0x34ce208845e9a63 0x34d620884f308bd) (w 0x155269bc6b5143d 0x1954333855b19d2 0x72e0ce81ca99d3 0x34e6350866b054d))) (q (q (w 0x14b2670c69519c1 0x34f62638d3b8796 0x24ae18583071255 0xa9a69fc71704f5) (w 0x1c2c36e4d418d4e 0x350e34286b50b7e 0x1c226a2c21b0bd1 0x1a1c21a4d478d42)) (q (w 0x1c3421f4d498976 0x6741514d4b8976 0x353e12c82769a9b 0x23ba6a8c695088d) (w 0x1a341464ca39946 0x1d040ca4d5384c2 0x355e10281829aab 0xb126acc6a1054d)))) (q (q (q (w 0xaac1454d5b8222 0xaac0bc8d529abb 0x175c4a58d589abf 0x252e2b58567031a) (w 0x4c00680170f2d 0xd2c61b4d6190c6 0x30de351845d08be 0xa226b1c2210c05)) (q (w 0x23e26b2c17904c6 0x1a9414f48f98476 0x35a61ff844c9acf 0xd326b5c69d0aed) (w 0x15ee2bc857b0d46 0x295c19c81af06b9 0xe3c238836c835f 0x256635289589adb))) (q (q (w 0x15fe2f6869d0afd 0x64a6b7c03b0305 0x35c62b3856b0436 0x143a6b9c539109d) (w 0x24826bac35f0202 0x2bb2490c4b50822 0x712576c8a1001a 0x9da6bbc0370056)) (q (w 0x1044278483d907a 0x1aac49a44f18d3e 0x5cc12381c8926b 0x173c2ae4d7980e6) (w 0x35ce2c28d729af7 0x35f611383c90c01 0x35fe14580ad0f11 0x5440a6869b14a9))))) (q (q (q (q (w 0x28ce2678a3294ab 0x16243fa8a370fd5 0x5345c387cd0b0a 0x1f9a0a6c69102a2) (w 0x5440a5814d1952 0x37c51f4a378ce2 0x3d41484d818d1e 0x240a6c1c6a70556)) (q (w 0x360c3c4890381f6 0x29543ef86a71b02 0x1fd415585870fd6 0x2e1c5a585a90f9a) (w 0x28dc3ed814d0fce 0xa7a0a6c67104c2 0x1a84130828d037e 0x3dc1514a378556))) (q (q (w 0x28dc06e87890336 0x1ff435082610556 0x1f325a5c68f029a 0x1f6c5a587cd970e) (w 0x37c51b87cc9697 0x1ff43ed868f1696 0x110415b4a37829a 0x2e1e15587cc9697)) (q (w 0x32a26c1c19b0f11 0xa220a8c1510296 0x5240cb81bf134a 0x1ff45c38a5f0fde) (w 0x1a343e68261029a 0x32a65718d7e837f 0x1c4c54181371625 0x5244d281a30b1a)))) (q (q (q (w 0x2e1c52f8a370fde 0x1ff44f680e904c2 0x6a22c6c1bf029a 0x291652f897b148a) (w 0x1c4c3f18b5b0fe9 0x194452287e38e2a 0x28dc361858d1952 0x9845c38a5f00b2)) (q (w 0x6fc0a687fd13da 0x26943f182f88b1b 0x6fc2c681970382 0x1ff451b8b8714be) (w 0x1fbc0a486c3029a 0x19cc0a8414d84c2 0x3743dc878882a3 0x2b8c5cb81510fb6))) (q (q (w 0x5e43f3868905be 0xaac0a687f91746 0xa420a6c7cd04c2 0x16a457241518556) (w 0x12bc34687e7037f 0x9443fc8ae30fea 0x1f6c0e78ba3134a 0x1e246c081770056)) (q (w 0x2b414f8059032e 0x52c3f7814902a2 0x536155814d04c2 0x1fac3538a550fbd) (w 0x10f20a6c14d0d4a 0x33c532458d94c2 0x1a9c1558c508f13 0x2cc6c147db84c2)))))) (q (q (q (q (q (w 0x7b41628291053e 0x193c328817702e2 0x5244d2828b050e 0x53415582610fde) (w 0x1f7c52a87ea8293 0x5240cb87db1ace 0x28d20a4c2610556 0x3e4232414d8346)) (q (w 0x1f7e33a88c28fb7 0x1f323f1c8e70895 0x174436f41498292 0x5f44dc47cd897a) (w 0x17b434e89ca8fcf 0x89c1e486028fd7 0xe341ad43c98266 0x1fd61cc832c8fdf))) (q (q (w 0x1fe635584cf0dd9 0x1c0a3fec4a90a21 0xb5c6b248c38d3a 0x432473c2af0d1a) (w 0xd4c2854a358272 0x15e41e1834c946f 0x29562eb8610948b 0xa7a530ca45109d)) (q (w 0xb1c48e4b1384ce 0x52c0a78278923b 0x10f20a5c1490fa2 0x2f44fa414f8cc6) (w 0x2d6e2fa8ab893eb 0x52a5c3c3bb0a61 0x5243e88677019a 0x52e07b81328293)))) (q (q (q (w 0x2ef41d3864312a1 0x536352814c8fa3 0x1f8a654c6a118d1 0x3a433484491486) (w 0x133c352829d053e 0x359601d832c9487 0x102c34384671569 0x35fe1ce85d2956b)) (q (w 0x9e26c1c4c718d5 0xc2c3c14d85819a 0x1e0618587808f07 0x346229bc30b0a6d) (w 0x1c2c3f54d198742 0x2dd612a8b748fd7 0x348a56bc69d15ad 0x1a1468b4d238726))) (q (q (w 0x32ee3538cba9a2f 0x240a474c68911d1 0x1a5c49549038d4e 0x35b62cb8d6c9257) (w 0x20d23f9c4b70fe5 0x1a3c60348358d02 0x2efe33c8bbe980f 0x24d25c4c4ab1711)) (q (w 0xaa454149358cfa 0x248e34189229507 0x255a58ac5971629 0x19fc58749578cfe) (w 0x269e31b89a6961f 0x3252578c68915e1 0x1c6c56f4c958d4a 0x282634d8a0895bf))))) (q (q (q (q (w 0x20726b4c6951ad1 0x19e45c5481d8d02 0x2f9633d8be49717 0xeda604c36f1811) (w 0x1a1c67743b789aa 0x1f8e34c87e299df 0x1ea521c6951485 0x39a03cc079000e)) (q (w 0x24b203dc0e50012 0x103c60340e58d2e 0x1fe634c87f881cf 0x2e2a496c387161d) (w 0x12ac5f24b0f870e 0xede1e783b69717 0xdb25f2c1711745 0x2b22249c493093e))) (q (q (w 0x32c59b4c078a6a 0x198c6764b378292 0x2ea6370844f1752 0x9da608c0171821) (w 0x16b42f44ced8cee 0x5243d285990e9a 0x36260b482789b0f 0x362e0c88061036d)) (q (w 0x113a66dc71119b5 0xf2c1af43998732 0x26062eb89809b1b 0x11326c7c3971ac9) (w 0xce46c8c40701d6 0x11a42954d938d36 0x365e3508aee9b2b 0x33ec01d8551065d)))) (q (q (q (w 0x366e19c85669b33 0x1c3c4614d9d8a6a 0x22345e348c38d6a 0x1ad4350866c978f) (w 0x171c171844e9b3f 0x191c31a841e85c7 0x368e02181929b43 0x112a6d2c6351009)) (q (w 0x1e3426d4da781d6 0x37c6184da98ebe 0x12ac4c6841c9863 0x17ae10d85ea9b57) (w 0x14426d6c1f102dd 0x36be25483e1027a 0x1be637d86f90cd9 0x212237dc5a91721))) (q (q (w 0x36c62d4894d929a 0x1a742c085a11429 0x10b46bf8554942b 0x151c0fc85ba9aff) (w 0x36ce32386370a96 0x4c00680170031 0x2e1c2954db58f8e 0x36de250850a970f)) (q (w 0x107c211831d1281 0x36e60a486c50b5e 0x36ee34f84e708c9 0x142a6dec2ad0539) (w 0x185223bc47308ee 0x327a6dfc2130436 0x352231ec6430c7a 0x67452f4c9f88ce))))))))) (q (q (q (q (q (q (q (q (w 0x35440e4dc1855a 0x18540fa8b149b87 0x9846ae4dc58c22 0x134028845c9abb) (w 0xe342d688fc9b8f 0x37260a4854b0a92 0x372e35884d30dd9 0x52426984d511f9)) (q (w 0x373e12d86e29b9b 0x1b726e8c70d1b2d 0x10f26e9c8bd0b9a 0x14326eac6530cce) (w 0x28c26ebc50f070e 0x5244204a318292 0x250e0a489429083 0x12390c1490e41))) (q (q (w 0x52439240058292 0x25060a489408e4b 0x1c9a397c1490e5d 0x52439647278292) (w 0x1d460a487508e5b 0x1d323a9c1490ea5 0x524395474d8292 0x1d260a487488e57)) (q (w 0x263a0ecc14903b1 0x52439a498f8292 0x23f60a488fc8e6b 0x2e9211cc1490471) (w 0x5246504ba58292 0x5260a4883c9943 0x151a41ec63f1375 0x15aa4ddc8fd0632)))) (q (q (q (w 0x16142bc4dd9867a 0x20226edc539033a 0x7b26eec86d02c6 0x199435c82a3032e) (w 0x1cb439d4ddf8cb2 0x64a6f1c16d1bc3 0x18526f2c74d0e82 0x4c3d84de787be)) (q (w 0x37a64408017001a 0x117a6f5c72f06d9 0x37b620986a701ea 0x9e21ccc3970731) (w 0x2d6c6344def82c6 0x73401681c696b7 0x24a633289289be3 0x37ce34886931139))) (q (q (w 0x11724cac1551329 0x378a6facc37069e 0x378e13a82770046 0x37de105820105f9) (w 0x18426fcc17f0ab1 0x37ee2ef86ed0752 0x15f24c8c2ab1321 0x67e351819f0696)) (q (w 0x37f626684c90efd 0xa7446f819712bd 0x12bc06d89d892bf 0x37fe18b8dea93b3) (w 0x36026a6c6a51a99 0x37c21e4d818556 0x6345204e018d1e 0x380e0ce85809483))))) (q (q (q (q (w 0x1b7a702c16312f9 0x381e2cf85a50d0a 0x155a704c0d50fbd 0xdd46b2c5551aca) (w 0x280a705c5a30b3e 0x168c2d08bbb1482 0x38363528dda9483 0x383e3e382551141)) (q (w 0x167c2d286870dbd 0x384e028834c9c23 0x168c2d086a515a9 0x38562c1857895ab) (w 0x2b8a70bc34d0b01 0x1b7a70cc64f0cbe 0x386e2cf85a50d12 0xfe270ec163178d))) (q (q (w 0xdec1ba85a104aa 0x4fc63843f98b3e 0x12447028bc698e3 0xdec1ba844f1c0e) (w 0x383a702c59f06fe 0x1aac45c4e0f80d6 0x387e0ad8a249173 0x168c2cf81bb06c2)) (q (w 0x388e03783e11c43 0x229441582df0dbd 0x167c2d286710cee 0xce407c8bf68dbf) (w 0x157418a829d06ba 0x6ec0dc815b031a 0x167c1bf837b06ea 0x204c115806f0b46)))) (q (q (q (w 0xdfc1bd82551b6a 0x3544154e2586ea 0x6444a08b7b0842 0x38841e883d90372) (w 0xcb4037801b0072 0x204c4238595062a 0xdd41bf837b1b6a 0x2b621ecc8630dbe)) (q (w 0xf6456cc55d02b6 0x36d440985a30b3e 0xf661ba837f06f6 0x168c2cf822b15b1) (w 0xdfc1bd82551b6a 0x28743b54ad986ea 0xce45fb84671976 0xdec1ba835d0666))) (q (q (w 0xcac440806f06fe 0xf6456c83151c46 0x8ac71282f305d2 0xdec12a8db51026) (w 0x4221ecc37506fe 0x388e0748ad981aa 0x1bc0dc818d054e 0x389e0c6829e9c4b)) (q (w 0x1a2c4158e2510c5 0xf6432786570d1a 0xdd411582551b6a 0xf66409837f06f6) (w 0x1c24712c4c71905 0x38a66f4871f0942 0x1854715c3570ad9 0x38a438a88a90bb2)))))) (q (q (q (q (q (w 0xdec1ba85a10b4a 0x1a4c45288a106fe 0x1a1471388630372 0x8ac32786570d16) (w 0xbcc44683d91026 0x155c2b085909c53 0x1c44094e2d82b6 0x38bc71681ba9c5f)) (q (w 0x168c2cf822b1c52 0x38a6409888d07b2 0x2b2e46382c71595 0x22a4716c6a10e01) (w 0x16842d284a11596 0x130436e4acb90c6 0x140456588a50d0a 0x167c1bf83750b4a))) (q (q (w 0x38c62d08cf09597 0x9643248e270ad1 0x1f7c5fb86a704ee 0x36c71888a90bb2) (w 0xb7c36e882b0922 0xdec1ba85a50d0a 0x19d4349859f06fe 0xdd42624e33858e)) (q (w 0x34f43764e3586fe 0x22a42ec86ab0c2a 0x38cc4528e351c62 0x2b2c440814705f6) (w 0x36e2565c8630d26 0x6ec0c8882b04e2 0x382c0388a030d1a 0x14b424886cb0b22)))) (q (q (q (w 0x1bb41e584c70752 0x17643558a9f0c2a 0x211c2ca8e311152 0x2284349888d0ac2) (w 0x34f643186751026 0x2b1a6dcc5d91bcd 0x131c4398e0b87fe 0x22a438087050d3e)) (q (w 0x229469e8de91b72 0x2b2c17882e91c0e 0x16842d2822b10c6 0x95c1bf837b06ea) (w 0xf6445081e703c2 0x155a565ce29111a 0x1a2c2d1859f0b22 0x16842d28e2c9a7b))) (q (q (w 0xf6c3938c2e9c5b 0x18540c880c50c8a 0x37a40da827304ea 0x20ac0c184bb0036) (w 0x381c16f86dd058e 0xdec1ba85a503c2 0x211c2cf859506fe 0x1a2c36f86931026)) (q (w 0x35fa617c5d902b6 0xf2c297852d0b22 0x51c3768615098e 0x228434585a303c2) (w 0x37a26bfc8a50d56 0x17646178d7f1b72 0x2b2c69e8e2d1152 0xdec1ba822b0d26))))) (q (q (q (q (w 0x78412b856106fe 0x22341ec88a103ce 0x16c447e43d99c52 0x3dc0d4829e9597) (w 0x22942d48c98985f 0x37a438988a10e1e 0xdfc1ba837b0e2a 0x35fe11583d91c5a)) (q (w 0x389a6dcc1631665 0x58c41586a704c2 0x8ac71781bb0372 0xdec1bf8bf71026) (w 0x3812713c3d906ea 0x386c431882b01aa 0x20aa702c59f196a 0x6ec714c1630552))) (q (q (w 0xf64409822b1c5e 0xa82713ce271c67 0x383a64bc29f192e 0x8ac5c981bb0b52) (w 0x6ba707c81307b2 0xa2416386c90a8a 0x6be0ad86ab0ce6 0x30be1308c2f1691)) (q (w 0x56c0d78ba31149 0x38640c341af84c2 0x383c4528a211746 0x784617864f035e) (w 0x389c29e856103ce 0x204c1ec8d7f1152 0x8ac71781ba835f 0x20ac40983d902c6)))) (q (q (q (w 0x33c20d7ce33035e 0x3c08b43d98e2a 0x143c2638d469aff 0x1c546f483e5027e) (w 0xdec1278db51c5a 0x944450837506fe 0x383e2d285a1035e 0x349a337c66f0dbd)) (q (w 0xdec1278db50456 0x22842ec837506fe 0x383c45481af04a2 0x102c353866c835f) (w 0x98436fc5a30b4a 0x264c6b34d278d1e 0x6e40dd818d02c6 0x383e06682729327))) (q (q (w 0x1f1a70cc69d0e01 0xd7c409806d049e 0x1a942bb4e279776 0xf7c71383331c5f) (w 0xdd46f483f91142 0x225c2d1837f06f6 0x204a1fcc5a1035e 0x20c04b4e339406)) (q (w 0x15ec003805100ae 0x51c4098a03031a 0x22841f187c7049e 0xfe471383cb0c4e) (w 0xdec1ba81e10456 0x6bc44b85a30b3e 0x168c71783330b42 0xfe62d081af112e))))))) (q (q (q (q (q (q (w 0x29ea2bdc1450265 0x4e40854e2f80e2 0x2cc08b4e3580da 0x70471940b38262) (w 0x38ce11581c1831a 0x51c085806d1b69 0xdfc1bd8375026e 0x38860388e209c6f)) (q (w 0x271615383331389 0xa9c4158e2310c5 0x157432b868d0d16 0x6ec1ae815b062a) (w 0x167c115859300e2 0x168c71985810666 0x16840d788970d4a 0x38a44c94e239026))) (q (q (w 0x160c5e380710376 0x225c11588131c46 0xdd41bd837f035e 0xf8c713499387f2) (w 0x9446da88a11c47 0x16041998993049e 0xdec1bf83f91c66 0x1a942d185a106ea)) (q (w 0x36d21fcc1af112e 0xdec1ba824f1c46 0x387c1ae499386fe 0x167c2c980710376) (w 0x264c70fc8130b46 0x16046b383330cae 0xbcc2d185a10456 0x1a941fc86251142)))) (q (q (q (w 0x8ac0e081af112e 0x389c199884e8383 0x9446da88a107c6 0x225c0e085a3049e) (w 0xdd41bd837f035e 0x155c70e882a8c4b 0x15e42af864f0512 0x6e40dd818d02b6)) (q (w 0x8ac312881300e2 0xbbc2d1859f0b42 0xdec1bf83f905e6 0x7040d7889706ea) (w 0x79c5108e1a835f 0x35bc2aa41c1914a 0x1a7463442ef8aae 0x19b4347886287f3))) (q (q (w 0x168c2d283fd07fe 0x264e20f88628c4b 0x16842d284c70e11 0x126c256877e9adf) (w 0x1a1c36e4e1b8e4e 0x155a70ec59f0b4a 0x7ac0f3888d11e2 0x327a478c5a30b3e)) (q (w 0x102c6634c9f8816 0x380a711c4bb0d0e 0x380e2d185a10d4a 0x108a713c15b0b19) (w 0x139c3844e2984e2 0x38e62d085a51c67 0x23c271dc4ef0e11 0x5aa478c88d0d1a))))) (q (q (q (q (w 0x7ec2a44e3d8046 0x3e414e4e3f83ee 0x390e32b829e9c83 0x391612d825d1285) (w 0x155a723c0f908b9 0x3a41534e498d16 0x393639c874c9c97 0x393e35684990d8d)) (q (w 0x35ba728c6a11445 0x1741a74d6f8d42 0x395606a89229ca7 0x2e4272bc5dd11f9) (w 0x19f42d48e5982c6 0x397635586c89cb7 0xf7c19c8d750891 0x39862678c6a9cbf))) (q (q (w 0x398e6b8872d0e89 0x15a2732c15b04e5 0xb9417c4e67835a 0x39a60d781eb03c2) (w 0x142a735c2b311f9 0x39be1ef8e6d899e 0x39c62d685ab11f9 0x34aa739c057069d)) (q (w 0x38442604e75858e 0x167c1bf8375089e 0x220409d87fc9c23 0x1b41af47fd8796) (w 0x39e63898e2c9cef 0x2c9a3fec7fd0381 0x70434786ab129e 0x27540ad85451056)))) (q (q (q (w 0x1a942c0818d036e 0x2eec1b088630666 0x22344098071167a 0x22a42d185830b0e) (w 0xf2c314866f1cf2 0x167c45085a10c5a 0x39d47084e7b835e 0x2ed40b487349cfb)) (q (w 0x143c0838273099e 0xb1c12e813b019a 0x22044238e111cfa 0x39f649a88a49c23) (w 0x1ff4446882b1c22 0x220431483cb0b12 0x16843168e791152 0x1b7a708c1af0b3e))) (q (q (w 0x317c73a84c104b2 0xdd42d286851c0e 0x18b43fe882b06fe 0x39f40d7859f0b42) (w 0xce443987fd1056 0x3844409858f1776 0x18a473c88a91102 0x22842d0862d0796)) (q (w 0xdd644b81af0b3e 0xd7c19c8b1b10e5 0xfd43e3806d0796 0x6bc2cf85a10c5a) (w 0x327c734437f9142 0xab4446831b10c6 0x167c2d086290b12 0x60a3fec315035e)))))) (q (q (q (q (q (w 0x157421d8e07806e 0x78434584670816 0x9da708c5a30b3e 0x1cd412e82fd058e) (w 0xc74084810d026e 0x163c708886301aa 0xce418a88730ffa 0x20ac1af8361067a)) (q (w 0xfd43e3806d06fe 0xf2c73d889706ea 0x1684314862d0cde 0x22840d788470b3e) (w 0xdfe24a850a86eb 0x15dc3fec07114e1 0x168456a86a51026 0x12844d44ad58b46))) (q (q (w 0x23c469388631353 0x384649a882a91e3 0xab4519887311e2 0x22a2478cad5112e) (w 0x1c644528e791c22 0x3846450871d1102 0x3844734c2a9185d 0x2eec19c88730d4e)) (q (w 0x2b5444b88f11026 0x79c2d0862b0796 0x39e445481af0b3e 0x1c64452871d1102) (w 0x24d445448f19142 0x349e693887295ab 0x314c2a34e7b9466 0x39ec4314c538a96)))) (q (q (q (w 0x2b5441582af1352 0x161c2c48897111a 0x39e44548719114a 0x107a56ac71d1102) (w 0x96c13a4e7b9282 0x28cc35388729cfb 0x15840f382a9185e 0x39fe4508e791152)) (q (w 0x1a94150862518cd 0xadc26782a904c2 0x384473f88970b06 0x1a444788ad51026) (w 0x1c744408e791152 0x178c37646259142 0x18941ba48a189a2 0x1cbc3b9832286eb))) (q (q (w 0x35418d89228c4b 0x13a4233852891e3 0xc6c24c8bfa95ab 0x1014269844698cf) (w 0x39e6395879c9c23 0xf9a73fc25d0e69 0xd045534b7996f2 0xe2c2884e818322)) (q (w 0x30aa741c3d506c2 0x2ac39a4e858d4e 0x124425d89928157 0x58c44686850dba) (w 0x39d432580cd04e6 0x19bc4158e05058e 0x1694361871b0382 0x48442449938b3e))))) (q (q (q (q (w 0x1aac2d486c71c0b 0x22044c988a50ce2 0x3302743c81306ea 0x3882744c8fd0566) (w 0x10045854e8b8d16 0x28a415986c511fa 0x16c42d78e8b10c6 0x19c442385950c2e)) (q (w 0x1bb42ef85e114ba 0x2c2e1ba86910d56 0x126447e81f71665 0x3a361c388470b2a) (w 0x3a3e36381210d91 0x19c43768b0b0c12 0x22044c988a50d56 0x223440983750d22))) (q (q (w 0xb2c6e74b0b9d0e 0x20ac06a8cc311fa 0x177c4318e210d1a 0x3a2c2d885af0bc2) (w 0x211c2ca86170c2a 0x2292710c67106ea 0x2204748c9931452 0x40c06a8d249d27)) (q (w 0x2fec6618737004a 0x211c2ca88fd0e56 0x1840818e7a97f7 0x2fec10c81b900ce) (w 0xacc30985b10d8a 0xdd442385950dd6 0x1c40844bfb8ce2 0x19341ff84d89a4b)))) (q (q (q (w 0x1d7c15a87830f1a 0x1b1c2388e8d0ef6 0x2fec66085e10c12 0x211c2ca8b8b1d26) (w 0x38841d486ab0ce2 0x22044c988a5111a 0x160215ac3750d22 0x387c1998b8b8d4a)) (q (w 0x6340dd815b0aae 0x218c3458a0300e2 0x168444b8b0b056a 0xdd430385a30b3e) (w 0xad6743888d1026 0x264c4528bfb1d25 0x34f2585c3a91102 0x16bc5858863166a))) (q (q (w 0x2a7c50886151172 0x181c15a85610bb2 0x22044c988a50d56 0x223440983750d22) (w 0x12ac73542b59d0e 0x182c36386c90932 0x165452e86ed0bbe 0x1aac3388691108e)) (q (w 0x2cd60678cc29617 0x16541598bfb91fa 0x4843634d3d908e 0x28a469e8cc10c16) (w 0x8cc58586ab0ce2 0x22044c988a5045a 0xeb45dd4d3d86ea 0x16bc25586c69c3f)))))))) (q (q (q (q (q (q (q (w 0x2c2c70f8d3d1cf7 0x264c45286ab0ce2 0xdd4119822d1102 0x6dc0c68b8a9617) (w 0xccc18a855d02b6 0x1a2c0388bbb06c2 0x168444b8b0b10c6 0x2c2e44685a30b3e)) (q (w 0x2eea5c5cb1b1055 0x1e3426c8d3d8672 0x165446384710ebe 0xb9a74ac813108e) (w 0xacc74bc7490ec6 0x387c2ca8e951d33 0x284445c86110b5e 0x22943558b0b0bb2))) (q (q (w 0x3a1c34888811326 0x204c15a8233045a 0x183c74748b986ea 0x1aac33882b51172) (w 0xdd44408993114a 0x46c20f42b59026 0xacc47e840108f6 0x16542d88e910d8a)) (q (w 0x178452e8671108e 0x229435586ed0bbe 0x46e1ba86911326 0x1b2430b82b31d19) (w 0x22e633883750d8e 0x177c45c85af0235 0x1aac52e86ed0bc2 0xdd43488993114a)))) (q (q (q (w 0x1b145b28bfa8237 0x18542d885e11d26 0x19c442385950c2e 0x46c1ba8993114a) (w 0x16545fd48b99102 0x3a4c1598bcf108e 0x19c42d886091982 0xdd44408993114a)) (q (w 0x2c2c25786c69617 0x229435586711172 0x22e6440811b1326 0x2c2e1d485df0c29) (w 0x46c5858e7b1171 0x264c45286ab0ce2 0x223208dc3751102 0xdd42d486091d16))) (q (q (w 0x165424e88fc9173 0x4325fdc2d5108e 0x3a1e0388e7b8246 0x185c159838717f5) (w 0x177c45c86c70d92 0x19c452e86ed0bc2 0x1a444c988a50d56 0x2fee431881306ea)) (q (w 0x6ec01180cd02dd 0x35b439e8071021a 0x165474b4e8b908e 0x3a2c46382b3179e) (w 0x16a42d888b91982 0x2c2c4318993114a 0x220415a811b17f6 0x23f215ac3751026))))) (q (q (q (q (w 0x17841c382cd05aa 0x1b24309861708e2 0x2fec58582b50d8e 0x19c442385950236) (w 0x22044c988a50d56 0x2eea08dc81306ea 0x34f43c1864d0886 0x23f43c682b909b2)) (q (w 0x231c238877b0ebe 0x8b433888470b2a 0x16a42d7860f0466 0x46c30586ed1982) (w 0x22044c988a50d56 0x3a641ba88130d22 0x3304119822d0b2a 0x264c452811b0c16))) (q (q (w 0x387c40983751102 0x1aac305860f0dda 0x1a444408993114a 0xad6409811b06ea) (w 0x1aac338849d0d8d 0x2c2e4098993114a 0x1dea5e7c07106c1 0xacc3a88b0b0962)) (q (w 0x8b4423859514ba 0x1b243638dfb0466 0x264c45286ab0ce2 0x2c2e40983750d22) (w 0x16545fdc2cd11f9 0xe1c5e74d3d908e 0x2c2c2388d3d0716 0xad46fd86c70d92)))) (q (q (q (w 0x1aac08d822d0466 0x204c4c988a50ce2 0x46e44083750d22 0x6e215acc8306e9) (w 0xf7c58849938432 0x2c2e08d83750276 0x28843228e751055 0x124430486e50dda)) (q (w 0x79c2d2850d0a1e 0x1a1c1ba86910b3e 0x2902588c8a50276 0x18542ec88970d46) (w 0x133c43983df06ea 0x290643183751622 0x2f7441582b91ce9 0xe3c37288fd1442))) (q (q (w 0x182c30785110922 0x1344520822d0466 0x1a1c09d8b110996 0x79c2d28b0b10c6) (w 0x1a44423859f0b2a 0x22941ba88130236 0xadc6e1882a9483 0x2c4664c83749617)) (q (w 0x1bb435886b311f9 0x16541ed83d30c1a 0x143a641c691108e 0x8b46418c998276) (w 0x320e1ba8b110466 0x1572585c53d1615 0xccc18a858117fe 0x1a8c0388bbb179e)))))) (q (q (q (q (q (w 0x168430885d9112e 0x2ffe1ba85a30b3e 0x2f741598dcf1715 0x2ffc1ed860d11fa) (w 0x21cc585888d0d0a 0x320c26584d1099e 0x19d4588822d0466 0xdd434888470b2a)) (q (w 0x5743a94b0b914a 0x96c57d827313de 0x39d458f80cd0c8a 0x1b941638a211056) (w 0x1694286850f0922 0x211c2cf859503ce 0x4ec34383750d22 0x79e4528b0b10c6))) (q (q (w 0x20ac3518d091ce9 0x124415b88970dca 0x18442888bff0bb2 0xdd42d1859f0b4a) (w 0x21cc20583df10e6 0x1a1c09d81e7099e 0x22945208b0b10c6 0x79e1ba88130236)) (q (w 0x38841f28c010f8d 0x1ba4361871f035e 0xb1c44686070a02 0x16a425082b5118e) (w 0x182c74445a386ea 0x132c26885a3045a 0x165425088c7056a 0xdd42d785b1108e)))) (q (q (q (w 0x1bb430588b8856b 0x168e35583750d22 0x218c1ba88b91bcd 0x1ff4232471f856a) (w 0x1c7c30786a701f2 0x131c26788730816 0xdd415a88630b46 0x79c33886ab16ba)) (q (w 0x38ea08dc8130236 0x22a435085a10b4a 0xad634f8e3883cf 0x168e440811b03cd) (w 0x22a42d085a51a8d 0x1b1a38fc4c70236 0x38b23e3c6ad08e2 0x4ec2d148138e1e))) (q (q (w 0x143c24a8afa9173 0x204c45249ef8a1a 0x1cba08dc11b1152 0x304a520c0eb01da) (w 0x1c7c2d1811b1172 0x168e15986c88237 0x1c7e35782cb0d91 0x387245ccd6f1151)) (q (w 0x193c1504b0b8976 0x124436e8929055a 0x354459841f01d2 0x20ac585886307fe) (w 0x1a5438d81c10cde 0x220408d859f0b4a 0x2944083466f914a 0xbfc73a813704b2))))) (q (q (q (q (w 0x6bc15686a705f2 0x218c06a8a518236 0x1c6c0e08b0b1056 0x17843a64b11914a) (w 0x19bc588887296bb 0x7cc47e466f9102 0x2e2e02d834c9623 0xdec0ce8e03053a)) (q (w 0x225c53a81e686f7 0x220408d82ad06f6 0x79e22083750cde 0xa7417b80e91c6d) (w 0x223442482c7055a 0x284444b819d1bb6 0xdd408d81af0b42 0x1a9c71c88a90d56))) (q (q (w 0x19bc0f388731102 0x14d418d8b5083cf 0x19be09d8c6a86f7 0x18420f3c37503ce) (w 0x23f25a8c61503ea 0x26ac4464bff893e 0x16847018ddb0666 0x270a2d0c3750236)) (q (w 0xab417f49ab8952 0x6bc09b871b1827 0x843974c838236 0x41c08680eb01da) (w 0x1354269836d1906 0x22940f388470b2a 0x38c22cac38b1102 0x33c2ca88a90e1a)))) (q (q (q (w 0x242c3ef88a51102 0x1c6c5854595819e 0x2204452859510c6 0x704528882a8b2b) (w 0x165443980cf0e36 0x1daa0e0c881114a 0x388c3538ded19fa 0x70443184670816)) (q (w 0x79c263859510e6 0x22e20e0c881114a 0x127c2884595899e 0x19ac615856c908f) (w 0x36f42ec82a1031a 0x1a442d0889701f2 0x204c43988a90d4e 0x131c08d8595055a))) (q (q (w 0x704452837503ce 0x204e25385108b43 0x16540f3489787b6 0x12444b548b98382) (w 0x349a528c6e51217 0x22e62d088631172 0x16560f3859510e5 0x1b7c12c8e7514a1)) (q (w 0x1a1c1ba859f0b4a 0x22e441585950276 0x22940e085a110c6 0x165643987890383) (w 0xb1c446815b1b61 0x9846ae8d5f051a 0x704338811b0556 0x1ee43b5459f86ea))))))) (q (q (q (q (q (q (w 0x9842cf8d8101ba 0x1654431868f0236 0xb9417b45959056 0x1b1c1c3861085cb) (w 0x1c54382459f8b5e 0xab40a282e48b43 0x46c0d781eb03c2 0x9b40e088810d86)) (q (w 0x3e40a841af8b2a 0x46e0d7811b0d4e 0x7861d483ad06b5 0x20aa0f5c0f913d5) (w 0x704355811b0e52 0x7ae35381ea8237 0x218c44081e7098e 0x22a208dc1af0236))) (q (q (w 0x22040d7811b056a 0x4ec254896a8237 0xdd40e0811b035f 0x70638381328237) (w 0x21020f3c1170259 0x15b215ac27302ba 0xfd431642e5831a 0x165633b89d886eb)) (q (w 0x15a22d2c4911cdd 0x176450886df8c82 0x20ae037835e8ed7 0x15a21eec4a507b9) (w 0x2b22431c219043a 0x21ce0b1831b1b4a 0x2372440c1fb0c2d 0x3b4084488d8636)))) (q (q (q (w 0xea430a48a580c2 0x13bc6e848a98766 0x237601381ba9173 0x290439783410899) (w 0x75c3a7864c93b3 0xc6c210474f8b3a 0x2b2633a83ff14a3 0x336a4f2c67513c9)) (q (w 0x1c443824b0b89de 0x320e2f68c2b89de 0x2e923a7c59b0e9d 0x33c5644cdb88e2) (w 0x34f633a8a509a4f 0x6526aec6a51691 0x357e0db81bb0426 0x2e5c5d1803701c5))) (q (q (w 0x41c52084929adf 0x19d420f8505099a 0x12c0db4da587fe 0x202c47488169b63) (w 0xb7c38d8af09b87 0x372e34a8dca9ba3 0x19340b781d304bd 0x1cfc39d84751abe)) (q (w 0x1e0403883351942 0x3ac52087250e5a 0xe2c223830701da 0x3b407580050e9e) (w 0x1b2223ac447060e 0x7440ca47818d5e 0x357c6d6816f0372 0x387616f8b469c07))))) (q (q (q (q (w 0x9b4705831d08e9 0x107c210869514e6 0x11d2705c3ff0cea 0xa7223ac4470672) (w 0x33c7054e1f8552 0xea41b64d279a4e 0x2904002874f1776 0xc7422280eb060a)) (q (w 0x349c661826d0d2a 0x107c210838b114a 0x227a002c3ff0cea 0x14692474f8c22) (w 0x349e11582fc800b 0x21fa705c3850a21 0x36b40dc4e218a52 0x33c0024dad836e))) (q (q (w 0x11341aa8108800b 0x1414010810c9c5b 0xffc210841f1b4a 0x38b421045058cea) (w 0x19646e14da587fe 0xaa414884a31426 0x107c2488da501d2 0x141ff86950cea)) (q (w 0x22e44184005819e 0x9ca6e1c82f1046 0x1bdc4534e2d8242 0x21fc45182e71172) (w 0x373c2ce81d50b32 0xcd424d81211942 0x2b2423a8355021a 0xc1c07587250ec6)))) (q (q (q (w 0x29cc0768695088e 0x19d420f84210716 0x11d60678a6507fe 0x1bde069831d0841) (w 0x11d61ff867508ea 0xea409b8e2106d9 0x2eec234810d0796 0x11042228a4100e2)) (q (w 0x105c6d28305098e 0x10841c584911986 0x19d434a83ff083e 0x1cb412f447588ea) (w 0x11d6067847494cb 0x11d433a83ff0ded 0x1bde33a872288eb 0x29041b683a70a1d))) (q (q (w 0x2794069882901fa 0xffc34a8447060e 0xc844de4ac994e6 0x3f433a8b2b1592) (w 0xc861ff8a7313ca 0x1cec19083391c05 0x3fc392872d0e7e 0x3b407589e501a6)) (q (w 0x1a54223830714e6 0xcd41b6432187fe 0xc824dec3071482 0x1412190c3ff12ca) (w 0xc8440d8829019e 0x11d44b28475000a 0x126c4de432187fe 0x26f61c5881108eb)))))) (q (q (q (q (q (w 0x1964488897f054d 0x1a1438d86e105fa 0x9c716497f8236 0x111c1aa810d137a) (w 0x107c210869514e6 0xffc33a880101aa 0x274a4dec321000a 0x290401080271c5a)) (q (w 0x36524e9c0d51006 0xdb426a88190e2a 0x330c6d2814513a6 0x105c40589bd098e) (w 0x204440186950882 0x107c210838b0922 0x19d4190880101aa 0x20044f3800507fe))) (q (q (w 0xb9a002c321000a 0x1c446ca49bd8ed2 0xc7419a8dea93a7 0xb7c38d830093cb) (w 0x2b266aa874c8603 0x1daa46ec02111b9 0x69c2be4b2b953a 0x36606c8e1a9aab)) (q (w 0x7600e80230375 0x380e2ce859b0c99 0x184270dc73f1abd 0xdb2710c3a7075e) (w 0x7d40dd4e2d8d62 0x9cc0fd85ba9c63 0x2e9a71bc163103a 0x1bc25d3c97f0d0a)))) (q (q (q (w 0x35aa71cc6b30566 0x38ee2c185ed0a72 0x3a2643d88b91125 0x272a3c1c77b0f05) (w 0x8b43a64e8b8d42 0x12643bf4e8d8466 0xb2c73e4e8f8956 0xdb43a381949cfb)) (q (w 0x3442748c3350672 0x28dc2234e938e2a 0xffc34a8675083a 0x22bc5cb8830946f) (w 0x3a6602a81a89d2b 0xb1c732ce651585 0x279274dc5bf04f6 0x36c24f2c3170676))) (q (q (w 0x1040db4db1808a 0x36c66d8844d008e 0x221a74ec38d0c2d 0xcc6ab4e9f9b2e) (w 0x2bec74e836c9aaf 0x3a861c68b149d3b 0x221a5a0c6a11681 0x55414f4ea38e36)) (q (w 0x1c3c7514ea582ae 0x3a9e0a28d949d47 0x3aa60ae82cf04e5 0x3852755c25d0e5d) (w 0x385634e85390bda 0xd72756c6a10e05 0x208a757c33b00ca 0x3a7a758c8851746))))) (q (q (q (q (w 0x133426a88851d46 0x7e40dd4e9f898e 0x3ad66cb88309d67 0x36275bc6610aa9) (w 0x1c3c75a40d9818e 0x160c2aa4eb59062 0x209c70a882c9d73 0x60a75dc8251062)) (q (w 0x14e475c4ebd8b9a 0x233441686851d73 0x7b275fc825104e 0x46c3ec41ed8236) (w 0x251608d89448fb3 0x17524d2c11b1349 0x46c54145d58236 0x2ae608d8ab89507))) (q (q (w 0x282a4a3c11b128d 0x46c0064a0b8236 0x244608d8910801b 0x4a57ac11b15e9) (w 0x46c00b40138236 0x215e08d8856802f 0x308260ac11b1829 0x46c6114c218236)) (q (w 0x318608d8c609847 0x2b7a655c11b1955 0x46c47c4adf8236 0x304608d8c1091f3) (w 0x2d6a4cac11b1329 0x46c4af4b5b8236 0x46e08d8dde92bf 0x230e41888c3104d)))) (q (q (q (w 0x228a190c1ab0641 0x293c64b4ddf96c2 0x2a0a527c2610d42 0x2a740db4ec18e3a) (w 0x3b1611582f69d87 0xa72763c00d0fa9 0x28b43684ec981ee 0x3302516c5a915ca)) (q (w 0x1b22765c21b0432 0x12bc3684ecd8c8a 0x31c20f4ecf8cea 0x3ad675a882e818f) (w 0x1e6206cc0d90841 0x4c3d74ed1802e 0x3702769c00d002e 0x9446094ed584c2))) (q (q (w 0xbec16b88f89daf 0x3b6e38a8ed985fe 0x3b7638a87131105 0x258e33a89631061) (w 0x3b7e00b80131d8d 0x3b860ba85c30aad 0x33c3ef4ee38b12 0x3b963508abe8fbf)) (q (w 0x23e2773c14505f5 0x5c3c84ee985b2 0x23e417f4eeb801a 0x1c3c776c2fb05b2) (w 0xb7c38783b49ddf 0x239c35c87cc876b 0x8ec3d988f91222 0x1a2416f830111f6)))))))))) (q (q (q (q (q (w 0x1f3632788f68603 0x7b413381250589 0x2e346b848f792be 0x257e322827491f7) (w 0x346a778c2ab0009 0x4c7684d1b8b0a 0x3544114ed1801a 0x3bd64af86ca9de7)) (q (w 0x346a77bc4a30fbd 0x3b6a77cc68d02f2 0x21f276dc8d90ff6 0xa7c0c6819d159a) (w 0x1a846d483ad0766 0x1f7c23884ad1076 0xc844058ef104c2 0x3a446f4acd9dee))) (q (q (w 0x98409b81071df7 0x1477880cf1db6 0x1f7c2488acd0f12 0x36960678da4959b) (w 0x370a76dc19d1af9 0x2b3477b8efd8f12 0x8f412481ec959b 0x20ec74f8da8847b)) (q (w 0x3bdc77984210716 0x1f7c238867507fe 0x9263c48acd04da 0x3a7e40b87b90f31) (w 0x36f44978edb0e09 0x3a40a289d30e2a 0x33146d483ad089a 0x1a541ff8441082e)))) (q (q (q (w 0x14042388491098e 0x12b456680050492 0x22e440b42498fbe 0x2b365a0881693a7) (w 0x3b6e34681791321 0x35ba779c5351ae1 0x221c474811b015a 0x20c474a8be50946)) (q (w 0x22bc3ff8491082e 0x3ba46094e95855a 0x3a8c774cee7028a 0x3a5406a8505110e) (w 0xc8440c87df055a 0x1e2445787ff10aa 0x128c51b42498492 0x91447b45058492))) (q (q (w 0x3bca3efc2f90476 0x80c22748f78e7e 0x3a563328a22946f 0x92453980e91551) (w 0xa740ce89089553 0x2aa453980e9088e 0x14124869507fe 0x11ee356847a9553)) (q (w 0x14145548ef11df9 0xcd44f280d88a0b 0x36624d867507fe 0x3624f2c0d50a09) (w 0x19d44f2841f01d6 0x1a542238049198a 0x9242828a7307fe 0x14160098eea81b3))))) (q (q (q (q (w 0x353422383391139 0xffc1308a7301d2 0xc8440c82ad0d2a 0x2794251896293cb) (w 0x36412483ff110e 0xa240de8b4692c7 0x5440cb864f134a 0x29cc0748dbd028a)) (q (w 0xab43ff883104c2 0x258c4ff83211032 0x3b9a4f2c0d90492 0x27944578ea31572) (w 0x29cc0748dbd032e 0x92415689630a02 0x3643ff83211032 0x3534334884e81b3))) (q (q (w 0x29041d3836c8493 0x34c2878b211bae 0x29cc18384cf01fa 0xffc06c8951099e) (w 0x27962d3854892c7 0x19d41ff89630e45 0x258e0ce8d668e47 0x233a554c0ad0fa9)) (q (w 0x1c6c1804b21972e 0x3b9e5cb88848603 0x98415080f11d3d 0xa1c3e6817703fe) (w 0x193c51f8e9e83ff 0x98470f829f01e2 0x7fc16f8a21032e 0x7fe1908b211dce)))) (q (q (q (w 0x36f4162819703d9 0x35bc05680af0236 0x309c20b826117ca 0x46e46782df0d12) (w 0x1ec447c80af11e5 0x98470e82df02ee 0x1f944428eb10f72 0xc0452888908f9b)) (q (w 0x23ce76d867507fe 0x28fe0a98ba30ff5 0x387c6bb80ad1d3d 0xb5c51088f9032e) (w 0x1f3451f830111e6 0x33c0ff811b0642 0x46e00287230f12 0x20bc0ffc71b1dd1))) (q (q (w 0x1408d87d31046 0x1415687890e46 0x46e16281ec800b 0x37fa180c01b0e5d) (w 0x3dc3d84723863a 0x34c39747cd81e2 0x19d46d248f38186 0xc143914a518d2a)) (q (w 0x3b406784210e47 0x19d41ff8a5101d6 0x36606c84d509a6 0x376a528c5e10ddd) (w 0x2c863528d73145e 0x14b25f2ccd50009 0x66ac71707d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,58279955439668),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,26391030702085),(20,62871669684270893737582734),(24,66800826099900788803485832),(39,9076843046387410083975),(60,11275468937),(61,14228553877),(83,1751951388109856789),(85,287229897581282183179411701764),(89,8191336255711127724174),(99,522468140014780435),(108,58280492326997),(114,572019281996062790),(115,1026939476591943827),(141,75564800503422440938160282),(164,19275956037725488262696618093675855876),(165,122056529264775),(166,1071984270167023791),(167,9261364524271848161428),(168,135252078305430),(181,10773132750418941878276),(182,10773348923201055662084),(183,10773348927599370608644),(193,810742502202318980),(194,1026919682631073957),(195,1026915284316102788),(196,1026919682362613892),(197,1026919682631049348),(201,1324083581899038726),(202,1324114368627269638),(207,8560329705974398263431),(212,1035923583082487942),(215,8389533793),(223,563012082607030308),(224,8191282202070238806160),(229,8560329682881567031432),(236,1806001728584532012),(240,6375989316),(243,8043618173639053164686),(245,123709958054101),(246,102266259734690),(255,1139534413132275874),(284,33853833920188962826453008),(286,1085469776657326242),(292,8560329690579155099798),(303,1819486138784964626),(313,32988905898004),(317,9445872508951536042172),(323,846777897163456660),(328,135252279730326),(334,12349390998),(338,572025880072405054),(346,2353021977261412141442458062061574),(347,1026920227353051177),(352,9076897086833086128283),(353,4612235521361185251373),(369,9445872508950931742893),(370,752166016339730502),(375,604186074354943536044875022504),(384,1842045369547112454),(385,80273342496835),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(400,5839167529),(401,11953940565911115702276),(406,116561924366468),(407,125358017388676),(408,125358554259588),(417,12027736550504854511622),(422,117661570228358),(423,126457663250566),(424,126458200121478),(438,15053020595190753755202),(440,923326993851793540),(442,77380144857966263972266129),(443,932334193106534532),(445,563012082741321813),(446,986377388634980484),(447,563003286044237904),(448,119860593524899),(460,1153060606586691772),(463,76473782561672966145056988),(472,38387453479846891496267846),(474,9408979020801096720553),(475,69826572378191),(484,9372026984761560137878),(492,17114710241),(494,563003284902903825),(508,140204713033959),(516,14351972260597132320786),(522,981902380739747986),(524,14429864102),(529,50583239688212),(537,604181540181999570305777287332),(539,990910679573102740),(543,9445881522748330311893),(548,51682885550102),(551,1153060608667254972),(556,14966907031),(558,999917878962077846),(561,1112492474201464965),(570,262471399063922974986921500676),(571,53332421533776),(573,4612109407376003186714),(580,76775054650753706875863182),(582,139105066508434),(585,123314344747336099095494722),(622,311992929939422362203222278210),(632,1148538315999994054),(635,9408812373322977894598),(639,74357940935341591244529842),(642,981897982156013608),(667,213861857525859),(669,15436906723),(671,302093037177446991626880196658),(684,1062977070777794724),(687,1071984270166614182),(701,123709957521550),(703,9408924972660920205478),(710,4949452701291341344350569797271588),(714,68725181481013),(719,4612235521361185718349),(720,140203706294494),(721,4612235521360849788987),(722,995365344221339735),(732,13429734148748914294828),(733,13429788193594314162220),(734,13429788191944442740780),(744,1080994217999302828),(745,1135039063399170220),(746,633901471333153050184327495884),(755,13503521126143398363182),(756,13503584177088541343790),(757,13503584176538181550119),(768,1080995317645164718),(769,1144046262788145326),(770,1144045712428351662),(786,247613398103503846055725809668),(796,139104663273524),(798,572019281391935567),(823,7584096350),(864,1144052860663316666),(879,554007632735428646),(881,522464290046124082),(883,56631157776406),(889,69826371108926),(890,9408947495606255190178),(891,53332018872340),(892,77682892848727232232439986),(893,4612208498113482891300),(895,9445881521099398504670),(898,140754603065566),(899,113260906021007),(911,563013732343963701),(912,1751936540138848260),(913,32039855016569794759639046),(914,1769950938648330244),(915,1787965337157812228),(916,68727664713781),(917,1751958533056086060),(918,1823994134176776196),(919,1842008532686258180),(920,7748447747163028619411),(921,3252503),(922,3173137230899041058820),(924,3252517),(926,3350821),(928,3252519),(929,3285287),(931,3350823),(932,1769972931565568044),(933,1787960941393371154),(934,1783483730447679532),(935,1080924390957080656),(936,1819512527466643500),(937,1842030525603495980),(941,11252991316006586122306),(942,14352044320389790793794),(943,14499618272979467206722),(944,14794766178158820032578),(948,3350847),(949,4686004481607575781414),(951,3252549),(952,3318085),(954,3187015),(956,3252551),(957,14942340130748496445506),(958,14647120165776485146642),(959,14610298737421724516418),(960,563013732343971899),(961,262474119626695511910847709250),(962,3318111),(964,8389320789),(965,80273342496875),(968,756685010740740136),(969,1026900988382969956),(971,954843394345042004),(972,1134987379439861884),(973,1143994578694602878),(979,1080944183911415920),(982,963850593599782998),(983,1035908187637710950),(984,1008886589873487968),(985,9445872477612233072813),(988,1384583),(995,563013732344258651),(998,123155436830816),(1000,38387748641262869798314016),(1002,810728206269186100),(1004,127005942448278),(1005,1108007568553951430),(1007,633902378359333948109373063329),(1009,572017632124526614),(1011,9335097462319832539309),(1013,140204713058535),(1015,59928753053766),(1017,9445872508950864920789),(1018,130306356584580),(1020,572025879535558743),(1022,13355319337),(1026,522471986157617172),(1033,53331683287072),(1038,486444288650321940),(1045,43985163067409),(1050,486444289657053225),(1052,454900949786730537),(1054,69825297104947),(1056,19275956037725488262696618095085256710),(1058,4612194980714644938793),(1059,436895898468458528),(1060,563017031214735420),(1061,1044962122311188646),(1063,1044962122311188649),(1065,77380144857964065217847501),(1067,1148541615004549255),(1073,531481387455733807),(1081,454910295165706260),(1088,508950742452011053),(1094,522473087817113636),(1099,62128917159968),(1104,4686022498754864357455),(1106,47831507435527),(1108,62128782958640),(1112,531481387187494994),(1113,531476438915391510),(1114,4612208495363965493316),(1115,69825297276990),(1116,17114833121),(1117,1153061708313116883),(1118,633901773896676373164203933900),(1119,1013432525396541492),(1120,51682885394454),(1121,9335052399378812420148),(1122,9408839395470833500310),(1123,69827377725500),(1124,63775701377074),(1125,14631198875),(1126,8744567407048492089396),(1127,138549270642784),(1128,531485236082286662),(1129,1148557009576755388),(1130,12950091770787864870978),(1131,9408979022453115945148),(1132,140204712886453),(1133,140202833838296),(1134,37936372719621),(1135,140200082030742),(1136,118209849475222),(1137,572025880072536158),(1138,9076811512942943682710),(1139,125906632220841),(1140,1139548159779504309),(1141,6510256196),(1142,572025880072536126),(1143,9445881522748867313852),(1144,55531041947701),(1145,1842018981268070406),(1146,69827176546366),(1147,118479084217761346229698566),(1148,102266461036706),(1149,88860401637201282181955607),(1150,262470492037476332793191841836),(1151,9408924976506190790818),(1152,9408979020804787773602),(1153,968375086901174407),(1154,9002970478057333629075),(1155,1153060609606779061),(1156,1035926876180766772),(1157,121503618965536),(1158,135252279476371),(1159,522473086676000804),(1160,633901773675207329297907171490),(1161,122602056712224),(1162,1071984270166769830),(1163,101166815191190),(1164,522474188402360356),(1165,1044936279962443912),(1166,1153060607592603709),(1167,572022030372397118),(1168,1139534415481462938),(1169,382843355748802580),(1170,572019281996005438),(1171,1144045712428294318),(1172,1153060608667254963),(1173,69826572509251),(1174,55531042119757),(1175,140202833264782),(1176,968375086901149846),(1177,118209849352342),(1178,69827377766453),(1179,563012082607030332),(1180,846777896760828064),(1181,563013728652902436),(1182,522463190534496276),(1183,2271904730338006202848682145497134),(1184,262468981064678267941168398340),(1185,2150190453584585897409895756611588),(1186,623995533130310267332200071364),(1187,1139514621721690274),(1188,9002970490152766119957),(1189,631423777164480213442043330630),(1190,37783212016548400624795684),(1191,851249057237991532),(1192,572010484829143110),(1193,70124486732194071404748933),(1194,522476937181552708),(1195,486444291267928132),(1196,9224471042172615540923),(1197,9076897086833690337467),(1198,454892702644117542),(1199,554006529867948068),(1200,572025879938302044),(1201,127005942497449),(1202,53332018872373),(1203,55529833930793),(1204,140749300826173),(1205,62128917282848),(1206,633898146676441616215547707565),(1207,9445818464106941382829),(1208,1148555905367113890),(1209,10133700616),(1210,508960090515308561),(1211,55531511914578),(1212,114905475416096),(1213,1153024871049322663),(1214,4280059002999135305748),(1215,5132016674272060088914479007662230),(1216,9445818460804647608401),(1217,22542136033297),(1218,4698177577),(1219,1026919676791791668),(1220,8892402627796626964589),(1221,10133700628),(1222,4612235521359776161861),(1223,119990241451739539201769476),(1224,1098981675319500964),(1225,283753167957860360),(1226,1040433780048076967),(1227,62128917102633),(1228,9003056068993059692581),(1229,77078097897519442973646995),(1230,7584096323),(1231,4612208495363965493268),(1232,563009333827764284),(1233,10804690952),(1234,103915996954786),(1235,68725651431484),(1236,6789217039383924580437),(1237,8389402718),(1238,9194176532),(1239,4280027468455894876180),(1240,9002839869819446468756),(1241,46732801359908),(1242,92368640737289),(1243,11275468809),(1244,9335097462319832473764),(1245,157908964979444054908306076806333705076780),(1246,224854356213806),(1247,101166882226237),(1248,6510329941),(1249,6510329948),(1250,9076694398458621837399),(1251,122602056810528),(1252,103366442483857),(1253,1153061709319946478),(1254,2147647493),(1255,8560320698775009263749),(1256,563017031214735452),(1257,1148541611312906280),(1258,454892702174330888),(1259,563013731270230067),(1260,1012670619247540833864292384772),(1261,135252279476275),(1262,4949452701291341560523349159223346),(1263,55528894308390),(1264,9371909852130196578344),(1265,9224480056518695886995),(1266,1067416890140016676),(1267,53332153114677),(1268,68725181423666),(1269,9076811516241478590614),(1270,17114243222),(1271,1010196855158174857030877593632),(1272,1008885487810977801),(1273,9003056068993060806820),(1274,990910679572062229),(1275,68010194893611054185111712),(1276,9002984003701568995476),(1277,522476937181290532),(1278,4280131069389266255892),(1279,68725315903541),(1280,9445818464106941358256),(1281,3221561382),(1282,7674638247921580048417),(1283,531485236082139206),(1284,495452589698629654),(1285,9445561727587401859217),(1286,8855473082259450224692),(1287,7583875089),(1288,572024230469492830),(1289,68725181661204),(1290,631419243840446821342454792354),(1291,74357239914028594649227462),(1292,572019281995628561),(1293,9003024536098215329940),(1294,118761685827731),(1295,140204511600855),(1296,103915996954748),(1297,1153061709118619873),(1298,9003074083391569952837),(1299,531485236082286630),(1300,69827377668156),(1301,73752887558569537844977832),(1302,455616643811156762683740299356),(1303,1144046262788087982),(1304,314470321470415540720478142508),(1305,828732157337542743),(1306,1342316552),(1307,9445872506202152607909),(1308,554007632735428678),(1309,9445746394417134698656),(1310,77380144799408473029337248),(1311,12148039804),(1312,1842020080779714564),(1313,8523224515653237743703),(1314,609136625549358436973200851078),(1315,4612208498113348403236),(1316,1107986675349635095),(1317,62126970511368),(1318,62126970707985),(1319,77380661330742940565569696),(1320,4686022498755535159343),(1321,127005942497455),(1322,131399223705680),(1323,56631627538470),(1324,121504558719036),(1325,76473782561664166830186631),(1326,69827377741886),(1327,140200082030758),(1328,609136625549358436971187585158),(1329,846777897162416149),(1330,19949416080169151068422148),(1331,16913170549),(1332,9445872513900143747260),(1333,8855473099851636269140),(1334,56630687973398),(1335,1067416890140016708),(1336,13355319304),(1337,51682885672982),(1338,572025879736934494),(1339,609139043659283615057878253734),(1340,9445881514501657378982),(1341,13221101576),(1342,9408911461862038323366),(1343,8892371100950437871782),(1344,43985028849681),(1345,1153054007906025632),(1346,62129655119889),(1347,140754603122926),(1348,1040432680938946695),(1349,9372026932528314458153),(1350,531485236082171942),(1351,8449437547608159715461),(1352,1108016912322150575),(1353,9445881522744840306863),(1354,138001058799766),(1355,127005942522006),(1356,103912372674645),(1357,9408852906269715611798),(1358,12349259815),(1359,572019282331623472),(1360,74357940935336641697374386),(1361,999900284091367574),(1362,1153022671421964438),(1363,56631627399206),(1364,6641507992001781465140),(1365,1148550411634221218),(1366,8855391997672062066729),(1367,140752589357232),(1368,1107986675349512327),(1369,4686004481607575724070),(1370,1139534415213011092),(1371,9408970012501860516002),(1372,139100905914530),(1373,1153061708850118835),(1374,9076870068535266418886),(1375,77380661402831873436385442),(1376,9261364533069014925476),(1377,77380587570812985120686244),(1378,1153060605177274528),(1379,56631157776466),(1380,32040297616812779986280454),(1381,20771479616327491572077834781940203566),(1382,1148539962045464616),(1383,16913301621),(1384,15302295669),(1385,1148550411634278569),(1386,8302025743299115614368),(1387,1148550411634622633),(1388,46732801130504),(1389,62125158727697),(1390,454896551270432809),(1391,1139534413132218513),(1392,9003002017000365129797),(1393,9002857885867424759941),(1394,563009333827960868),(1395,6174711876),(1396,62128917086216),(1397,6510256136),(1398,1080983771162443888),(1399,1153061709319946462),(1400,633901773084911518939671339176),(1401,91820294275113),(1402,102266460979345),(1403,4353940564784772931625),(1404,2751725588),(1405,123314603042287727034376258),(1406,4685896383670841393178),(1407,508967237811044429),(1408,2147549189),(1409,9445881521099733065823),(1410,7584178224),(1411,1148553160883462366),(1412,968371786755506323),(1413,9408924968811890999441),(1414,125355130912784),(1415,68726255394893),(1416,2150158270771006118243477641109550),(1417,135252481081510),(1418,307042076661112988414421516332),(1419,522468140417458196),(1420,135254360129714),(1421,1761461),(1422,522470889196527684),(1423,69825498669088),(1424,9372026980363983503529),(1425,17114833111),(1426,1153061709319749847),(1427,134153036538020),(1428,5192923331761572848961158693486764),(1429,55616122297517086348206174),(1430,9445872510600199241915),(1431,7674777876553801015436),(1432,108313439215748),(1433,3221561380),(1434,63778050498645),(1435,222655533981702),(1436,4169419068205819101221),(1437,572024230804594735),(1438,55531042111529),(1439,1144034165945630846),(1440,17114833118),(1441,995359295028215828),(1442,130299712094288),(1443,103366241157280),(1444,16510263446),(1445,1026938924687958057),(1446,2751725590),(1447,9371914346387263750270),(1448,62129789599789),(1449,138553766846531),(1450,563003285440167968),(1451,138546250604604),(1452,572025879736918076),(1453,9408979023553701060770),(1454,119688342123810798424244268),(1455,9003002018649834405909),(1456,68727262240860),(1457,563013731270230075),(1458,68727262117947),(1459,1148555359906676951),(1460,572022030170726447),(1461,1148557009576886460),(1462,5192893616968061177324143782051902),(1463,9999482888),(1464,46731995906065),(1465,307042983687519092713074475052),(1466,140203907317905),(1467,4280131069388460826629),(1468,2271892347914856037619194541916176),(1469,134153036538004),(1470,548905),(1471,63778855886884),(1472,1148557009375445207),(1473,1148550411030274210),(1474,1135025313731870844),(1475,9445746396616225054880),(1476,68726255427661),(1477,117661570228375),(1478,531481387455406087),(1479,9076798001594171441302),(1480,522476937315917860),(1481,59380540940324),(1482,531481387455995983),(1483,16980025492),(1484,1135029716073300092),(1485,77380661380308928101482672),(1486,522476937315917892),(1487,2751774756),(1488,119687567288490562035482690),(1489,16980025508),(1490,262470492037476332790708486148),(1491,5192923325414011229615567823700118),(1492,5192923329947630627136762545610900),(1493,9445872497403442266260),(1494,69826908086366),(1495,141295700902000),(1496,1153061708514517214),(1497,134702322122836),(1498,56631627014151),(1499,9003002018100078477460),(1500,2751725573),(1501,5369282601),(1502,4686022498754461556768),(1503,563017030409003053),(1504,108312969494662),(1505,6510116881),(1506,1108012513872961686),(1507,1026940575633997924),(1508,55528558764037),(1509,140750106304688),(1510,60480052568102),(1511,5369266217),(1512,14429888662),(1513,76170185763930494244798588),(1514,91812442480648),(1515,972895727079120967),(1516,14610325770565971460142),(1517,1144011620587798544),(1518,572022031244574779),(1519,623995532539951399431013286036),(1520,77380661434358721370620077),(1521,135251876823079),(1522,58279955439684),(1523,17114243095),(1524,140750106304561),(1525,2271899778577775274351287710793772),(1526,2271899778577775274351287710793789),(1527,15053047628335000698926),(1528,563003286044188704),(1529,563013731270484028),(1530,9076883579334148505775),(1531,981902380337037398),(1532,91811972677640),(1533,2535563670948496279326199803920428),(1534,55530034888709),(1535,17614238568165740802326436309092384812),(1536,140750106263697),(1537,140753663131793),(1538,999917878961037335),(1539,463926291520200745),(1540,138553499295951),(1541,9445872510601272983739),(1542,53332488609824),(1543,13221019656),(1544,981897982156251301),(1545,140749300900000),(1546,1026940575633998021),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1549,1004420928631717972),(1550,140202162454706),(1551,9408965512753544028359),(1552,1153022671824634001),(1553,132503634845858),(1554,6510329873),(1555,1098981675520925859),(1556,9261364504478491115668),(1557,140203907727585),(1558,9076798001593969074199),(1559,9076834013346612494504),(1560,7859209291242790887558),(1561,563013732344234075),(1562,9076770979996205965510),(1563,69823657410009289765077124),(1564,140202162454709),(1565,9445881522748665798861),(1566,7674638264415596716172),(1567,15089670863666976956420),(1568,68726255534157),(1569,130307430326404),(1570,2990405),(1571,531481387455881295),(1572,7248584771),(1573,14462814868921438027822),(1574,10847149425138585632807),(1575,7674638256168252850309),(1576,1107986675349708969),(1577,722992045518114597826852093956),(1578,131407076188294),(1579,131407277514886),(1580,981902380739747991),(1581,12349390871),(1582,12348350487),(1583,9445872513900143747292),(1584,1139543209225240736),(1585,563012082606972988),(1586,55531042029576),(1587,563013731874463829),(1588,140204713099502),(1589,62128917299232),(1590,508966138030718993),(1591,122602056810576),(1592,62128917282833),(1593,609136020532996765652402487430),(1594,531486885349703759),(1595,122606351818844),(1596,56630687957060),(1597,121506840191070),(1598,76473782561666368001245357),(1599,569503197641703222485436399654),(1600,62128917299217),(1601,140203907670241),(1602,9003074085041173471396),(1603,572025878461734974),(1604,92369111253032),(1605,9076770979996407218326),(1606,7859128219301800099880),(1607,1080995317645303982),(1608,9445818464107209556049),(1609,6778749013),(1610,1153061707843043503),(1611,9076834013346411167912),(1612,6510329936),(1613,97314363261036),(1614,74355727109851922008408104),(1615,1139534415213011140),(1616,2393586804932303177377161226502148),(1617,77380661434358717813817517),(1618,10810269458237556883522),(1619,56630687957000),(1620,17114833134),(1621,846778996876394641),(1622,8191336255710456594574),(1623,9371761233342493351976),(1624,7583858705),(1625,1035925232349929606),(1626,9445872506202488479932),(1627,999900283084652679),(1628,8389435477),(1629,972895731307823239),(1630,4280131069391414001684),(1631,55531511914516),(1632,69827377872958),(1633,522469789684899860),(1634,5704802357),(1635,9003002018649834406021),(1636,6509740052),(1637,6510256150),(1638,6510313552),(1639,3557031958),(1640,6509994006),(1641,1153061708514443439),(1642,76473450434700800018735264),(1643,549711876332749477534313398420),(1644,8302034753247350751377),(1645,2150170654704944627616123445100548),(1646,76473450434700800018350225),(1647,69825498636355),(1648,5839020054),(1649,1153061708313141455),(1650,1153061708514468047),(1651,548872),(1652,70126147096801536703266948),(1653,8892344075504718577824),(1654,32988906012692),(1655,5192923325414011198102466804883604),(1656,140754603065569),(1657,140754603065551),(1658,140754603090127),(1659,68727261798450),(1660,9335065929974743187604),(1661,9002984002601856114836),(1662,9076798002144061571207),(1663,8191327264457945694343),(1664,72846340682231216505757705),(1665,604184865318429938479590047876),(1666,2147663889),(1667,14831853662),(1668,9224480056518695862323),(1669,14227628085),(1670,1130525566757953671),(1671,572025879736934462),(1672,9445881507354093682848),(1673,9445818463007429755049),(1674,22542136016913),(1675,9445872508951535780027),(1676,138554573168781),(1677,9003051565391419875492),(1678,140754602827983),(1679,4990022473165680938140083596443780),(1680,9445872510601273245907),(1681,9445872495206566863053),(1682,2751643668),(1683,140750106132529),(1684,77380144848956864620781744),(1685,4026966066),(1686,77380144848956864486310063),(1687,128108541542441),(1688,609136020754362200886062203014),(1689,9076798003793396162710),(1690,1108005919353659542),(1691,140204712927447),(1692,140201893871766),(1693,9445746397716004733009),(1694,55531042127892),(1695,9335137994716412084412),(1696,118209446723734),(1697,1148557009375502556),(1698,13503584177088541343783),(1699,140204511707358),(1700,9335065929974743187652),(1701,1148557009039925461),(1702,1040432680939102358),(1703,806208109000695828),(1704,51682885648454),(1705,1031425481885646996),(1706,9076843046387410583687),(1707,98967322140813),(1708,140199679279254),(1709,1126003273486450835),(1710,15503630486),(1711,10847144905045612494854),(1712,981901280825409620),(1713,1144046262788145329),(1714,73753182904656193365115084),(1715,127005942497446),(1716,47834460635158),(1717,9408911461862038323398),(1718,15053034108739421585474),(1719,139102449475730),(1720,88860401637201282181955590),(1721,127008962560169),(1722,436900846270726167),(1724,8560068465856640852101),(1725,73752924623204367514050724),(1726,131957436235919),(1727,119859250946183),(1728,959366238378991749),(1729,122603130593312),(1730,63775231590436),(1731,980486596373007170792585642030),(1732,4280099517803394138117),(1733,56627600588807),(1734,14026326024),(1735,121510263562405),(1736,64877025083411),(1737,6912925715),(1738,77379554490089514397761696),(1739,140754603188446),(1740,604185167070210948325298184340),(1741,531485236082262103),(1742,531485236082286679),(1743,9408979022453182972082),(1744,54432000286740),(1745,1324083581899038729),(1747,531476438915366931),(1748,311992929976338370547801489474),(1749,4612235521359306440781),(1750,88255274414892394825711620),(1751,8389402641),(1752,4353823459645763911687),(1753,110016824881920224040419396),(1754,981897982155816976),(1755,563003286044188752),(1756,55528894365737),(1757,9408852905719624155286),(1758,11342758038),(1759,62127776063527),(1760,140203236147369),(1761,810717210481524788),(1762,2515298598550835422096582739853378),(1763,999917878961578119),(1764,157909795746941420480726641685746380292132),(1765,69826371084375),(1766,2576128491667288936085707345477676),(1767,522464290046173237),(1768,76472970819353781642633384),(1769,633901773896676373163666931885),(1770,1022438075987951764),(1771,53332622811168),(1772,531481387455528967),(1774,8412679160296561352741),(1775,138546250604636),(1776,1319590975911280644),(1777,19275834343267866352692088810019897350),(1778,32038674249289998237229062),(1779,62129789739056),(1780,1008926177124515936),(1781,262470492037476332790507159556),(1782,122060287959187),(1783,4280099517803394310164),(1784,8560118009301034123397),(1785,17047535735),(1786,549710667369995814319500083332),(1787,140753394573472),(1788,8707908163811694452869),(1789,4686022498755535536207),(1790,119687567288493311217205314),(1792,8117526774614708363397),(1793,531488534885449778),(1794,4612235519711112831009),(1795,810742502202318997),(1796,50583374045237),(1797,436899746557763616),(1798,130857387729065),(1799,4026966052),(1800,572022029969711174),(1801,117661570228361),(1802,1148550411634647206),(1803,609138438938087858917432672390),(1804,1153061709118554343),(1805,14462706743492684611590),(1807,12148064406),(1808,62129655373895),(1809,9335065929974877429893),(1810,122603130593372),(1811,4949452701291341420929356655272034),(1812,3394583752918373408805),(1813,4353927053984749895689),(1814,123315119627687931564097602),(1815,13221101609),(1816,490917101146767368),(1817,9408965512754617917655),(1818,180241),(1819,901257829432690471489281269780),(1820,572022030170824763),(1821,1148550411634647238),(1822,10773132750418941878293),(1823,522473088689348653),(1824,14429913254),(1825,135256373395622),(1826,2150190453584401461496005454520324),(1827,122060287959238),(1828,8707908163813708046500),(1829,135251876954135),(1830,1319612968828518444),(1831,563013732344225877),(1832,140754603163873),(1833,126457663250599),(1834,46733808074805),(1835,18777597050402363529304283675741339692),(1836,4280131070491999248425),(1837,4612194981816908029993),(1838,572025879938302012),(1839,508963389252026455),(1840,572019281593294880),(1841,2393579378500255320350705835884548),(1842,5192923327529778987898149756379156),(1843,35667370426252417732780069),(1844,1108011964318466216),(1845,2150158270771006118244577354039340),(1846,572010485164728400),(1847,572019281593335895),(1848,2292182188181463838263381710028846),(1849,126457663250575),(1850,12684009522),(1851,5369282577),(1852,1643872141999194156),(1853,51131384594440),(1854,563013729055580196),(1855,25994340330651076257693700),(1856,463926292795170823),(1857,53331481591816),(1858,999917328870326343),(1859,51131384668192),(1860,1139536058506838112),(1861,140754603188462),(1862,14610330271413866733609),(1863,119688268305299409180672066),(1864,2150158273491089234897139394732038),(1865,1148541614803255456),(1866,1153061708850012339),(1867,477416199010238508),(1868,1035923583082487951),(1869,633901773564567414845756317716),(1870,8275502924778873322417430557376560),(1872,307042076661112988413951754284),(1873,141304223744096),(1874,16510288035),(1875,9445746397716005175508),(1876,29140078370836),(1877,15089733919010300411908),(1878,140754603163870),(1879,47833319546887),(1880,1008896484806754356),(1881,490918750682685448),(1882,999898081779482676),(1883,9261364533069216522436),(1884,9003096605238333579460),(1885,54407786769205916978675764),(1886,76473302878739515617616004),(1887,626456903884949910397247062068),(1888,1085491217402445984),(1889,828744797560012808),(1890,103366442352689),(1891,65894058146388948185825332),(1892,12349390983),(1893,69827377356839),(1894,563013732343971891),(1895,68726725189692),(1896,1135026966690889852),(1897,1035947774888738918),(1898,140203236171945),(1899,140753662976160),(1900,9445561727587871637664),(1901,125906699329705),(1902,141304357847136),(1903,981897982156111924),(1904,73753367372096930460311721),(1905,9003096601389706879145),(1906,9445881516150320627874),(1907,1008905832266432608),(1910,9445872477611427643552),(1911,9408978989464008540320),(1914,4612208486565724725284),(1916,1040457421158785193),(1917,140200082030615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755311,get4 s2755311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9226bbc5e10c25 0x1a1475b42498b0e 0x369662f85890b7e 0x111c18e838b08e9) (w 0x36453983ff0d2a 0x11d638e8ed681b3 0x29ce28088ab119e 0x71a06cc0d917c9)) (q (w 0x1dfa0c5cdf10316 0x3647044be58e82 0x7dc0b64005800a 0x376e13c827701b3) (w 0xbf21c3c38706b5 0x258c44a4df19846 0x166c2cc86951b36 0x6742b488949bff))) (q (q (w 0x38262cd8599031a 0x167432682591bfd 0x204433a859b07fe 0xab434a80050642) (w 0x1600283211022 0x15e2190ca450af9 0x31444d243ff945e 0x384c0e64a2f84c2)) (q (w 0x37fe0ba89b8948b 0x33522f8c5f10af1 0x17dc3164e1389da 0x22ce26788b29c3b) (w 0x28e274fc71718bd 0x16242ab4a398bb2 0xe5c1964eb78b7e 0x156c3fa85569daf)))) (q (q (q (w 0x3bae2eb85789dd3 0x1fd2778cb3b1aed 0x1fd62ad85570072 0xa1c131817103d9) (w 0xcfc2244ef38516 0x2b2e2d78aca9def 0x3b7a260c47d0981 0x291277ec4b5097a)) (q (w 0x99c2af83c3047a 0x9260ce8d4d0492 0x291607680630211 0x3926a6c5d71229) (w 0x135477b4eff8672 0x4cc6be87089def 0x3c0e19d8dea9e03 0x3c16327865b0ab5))) (q (q (w 0x3c1e07880f70f31 0x23f20e5c5850395 0x16e2784c4ab0932 0x1acc73c4f0b9cf2) (w 0x2c4c47c4e798b7a 0x3c3e1f785309e1b 0x3ab45438197191d 0x323e32b865114be)) (q (w 0x162a6a6c3331a99 0x39340b64f11833a 0x3c4e1e5835a9c9b 0x19a413385f103d9) (w 0x1f7a78ac6a5054e 0x3c5e1568eed0d6a 0x22c278cc3e106bd 0xd0450448b18d32))))) (q (q (q (q (w 0x3adc3fb4f1b81da 0x3a45954eb782a6 0x2bba595c6990896 0x3c7635a8701078e) (w 0xb7c562851f15e1 0x260e09f89829e3f 0x92c35c8b291221 0x92e17e8af5047e)) (q (w 0x3452594caf505f9 0x1d047464f21827e 0x2bd2791cd5f0376 0x50417d82ff05b2) (w 0xa7c4bd8c969e4b 0x3c9e112829c992f 0x2476139891d1039 0x156a6cdc69b1b35))) (q (q (w 0x3af634285551d7a 0x246e48d88f90399 0x15e21fcc5fb07f1 0xffc2be4f298bf6) (w 0xabc130896287ff 0x4b427188ca9e57 0xfe455c4f2d8266 0x1a845498c2e87f3)) (q (w 0x7fa549c2a904c2 0x3b415a41ff855a 0x3cbe09b82fc985f 0xbe2798c137020d) (w 0x7fc43d4f33855a 0xab40cb818a9e6b 0x3cde1568a5e8317 0x3ca279ccd171845)))) (q (q (q (w 0x3ca634e81ed132a 0x7b279dc5c50c61 0x2fd42278f3d8b8e 0x3cfe37086610d72) (w 0xbbc2ab81fd0c61 0xbbc0fe85569e83 0x35360c68d4c9e87 0x198435c8bf503d9)) (q (w 0x32162c18c849e8b 0x365a4e5c6011395 0x13f45764f47898e 0xbba6cbcd9709ea) (w 0x42a7a4c6dd0cc2 0xe5445e406180c2 0x272e78e89ca9e97 0x26e27a5cf4b0db9))) (q (q (w 0x15724dcc5cd146e 0x176c72b4a378406 0x3d363528bc49caf 0x2e605c848b0829) (w 0x3d3e1338959058a 0x385a032c0650371 0x385e048808d044e 0x3602598c0351661)) (q (w 0x119c7114d8184c2 0x288e38a8a229c47 0x25827a8c69111c5 0x50c58549618ce2) (w 0xed615783b49617 0x2fd275bc1591d6d 0xc244a04bf58d4a 0x36263408d889283)))))) (q (q (q (q (q (w 0x373a6cec69b1b39 0x1b0c75f4dcf8d06 0xb0e33e82c29d7f 0x319a450c6971141) (w 0xabc5174c678cfe 0x291e33c8a46945f 0x3b627a9c2ad05f5 0xab47764ed9855e)) (q (w 0x3bce6138ef29ddb 0x25f26d5c67b1b55 0xaa4527497d8d06 0x323e1568c8e949f) (w 0x2b2a786c2f31e19 0x165c7384acb8b2e 0x1dae34b876a9ce3 0x395a79ac7e91e69))) (q (q (w 0x88c70b4e578b32 0x3d5633886ca9c2f 0x3c5a78fc71b1e3d 0x161c1244f178e1e) (w 0x3a4619d8e908493 0x3a724ecc69b13b1 0x19cc5164305860a 0x1f7e3ef8f52945b)) (q (w 0x3ada6e4cb7f1b91 0xb4c2ca4e9d8d0a 0x22ce34c88b28b2b 0x3a4272cc6811cb1) (w 0x2c141824e91860e 0x1f7e15687de860b 0x3cf275bc1210845 0x3cf6370844f0d72)))) (q (q (q (w 0xa9a7a9c06d0219 0x2e2a7abc6590cca 0x38346b982490786 0x3d660fd86128493) (w 0x3b1a7adc16104f1 0x13ac2708857002e 0x321410182ee90af 0x45424742038a72)) (q (w 0x15f433482a69d8f 0x2544225833301d2 0x1e6a7aec4cf0d4a 0x2cb40f64f5f81ee) (w 0x29f2596c689128e 0x5540ac87ff0bda 0x198432986e094fb 0x19a41338f289ec3))) (q (q (w 0x24727b1c19d1ace 0x97413c491d82c6 0x3d9e6e588fc9ecb 0x14127b4c0f10fa9) (w 0x230a7b5c4b7097e 0x3c8a7b6c4c7099e 0x3c943df4f6f9b62 0x27827b8c7e50272)) (q (w 0x234a7b9c4c71682 0xdc21b4f7587f2 0x3de619589cf1eef 0x8fe17e823f1221) (w 0xd5c650840512a1 0x3dee34a8069079a 0x143c2488f751032 0x3dcc086850d1bae))))) (q (q (q (q (w 0x20443e788070d0e 0x142208af91006 0x5541514f738276 0x20744474f7d82ae) (w 0x31ac40a4f7f905a 0x3c8c12d82789f03 0x3e0e12c82a69e47 0xb1c55c82770346)) (q (w 0x68c0f64f858d4a 0x3e2657c88009f0f 0x4ca7c5c1611abd 0x35827c6c4ed0112) (w 0x201a7c7c4b5097a 0x14c27c8c00515f2 0x138c6b083f108d2 0x1c6c7c68f8f1b2a))) (q (q (w 0x3e4c09c87ba9f27 0x4dc002844101d2 0x201c42d8f911a4a 0x2be44054f91800a) (w 0x99c5f18a029f27 0x1a9417e822b15ea 0x232c0964be38fca 0x37a421380890cda)) (q (w 0x1b6c25b84bf0aba 0x272213c6870da6 0x1b4e04481330776 0x1a1c2e583250ab9) (w 0x10d41068b309f2b 0x1adc206809f0dca 0x1a1c3698de907ee 0x313c0d380768da7)))) (q (q (q (w 0x4cc1e383bb0b02 0x122635280890912 0x278c66380e10871 0x2cc634386b7081a) (w 0xa8417984890da5 0x37a4044812d1196 0x11ac2138f951662 0x56c0b1887b0a72)) (q (w 0x1c6438788831e46 0x1a942b087bf17c6 0x19dc7c2887f1016 0x3d5a096c8230fca) (w 0xbf437089110346 0x40409c812c884f 0x3e4422080e91f26 0x4067b9880b114a))) (q (q (w 0x4dc0a089f10219 0x3dcc4058d250202 0x109c0aa8f568203 0x554153412d8dc2) (w 0x1a940968f8502ae 0x1a1c244c0e9084f 0x349433b871b0976 0x19a470b8f2c8da7)) (q (w 0x3a40968ab91e9a 0x12ec34386a50882 0x3494096c7d30e36 0x8fc4da46d38da6) (w 0x1f3c38d84bb0d0e 0x7e40f886169223 0x52440a83cb136b 0x1ed40228cdd0a5a))))))) (q (q (q (q (q (q (w 0x230409c844d098e 0x9dc13982110c96 0x6c48882c71572 0x204440184271912) (w 0x12ec38d84890f9e 0x122408381090d0e 0x1a5436988010cee 0x51438d84bb0d0e)) (q (w 0x4067b98f910202 0x2982213cd630391 0x1842244c19d0d4a 0x6746de46d387ae) (w 0xb840c58ab89223 0xab479f82510492 0x62e38d84bb0d4a 0x273a124c4cf1a0d))) (q (q (w 0x27124f8c53902f6 0x1bb42eb89150abe 0x1a942678f5d0c86 0x56c1e18426938b) (w 0x19a42af8279109e 0x3732213c19d04b2 0x29442a58549071a 0x1914324826f107a)) (q (w 0x213e027848884df 0x109e3528669084e 0x9cc13c825b04dd 0x298612e827684df) (w 0x2bf6269840515f9 0x372c1b685ab0da5 0xb2416787508da7 0x362418f890e9663)))) (q (q (q (w 0xe44197416982d2 0x13242538dea921f 0x25ac07580ed099a 0x26fc1394be398d6) (w 0x3bb478681c502b6 0x41c084813700be 0x3a46de4cdd855a 0x33760ce86a519ba)) (q (w 0x4dc7778a431061 0x208c7b6882d18d6 0x6742b081ff19ba 0x2442521c587055a) (w 0x3bb409b810701d2 0x109c524810899bb 0x1c3c78681cd00be 0x1a9433b8cdd0e32))) (q (q (w 0x3c5a213c2ad033a 0x1a941568ea507f2 0x208c4e288309493 0x67434a8441084e) (w 0x3a945218a4903fe 0x40608086a5055a 0x1a7438684ef15dd 0x1c3613382a6884f)) (q (w 0x359a521c25b04ed 0xccc2eb85810cd2 0x292635284490fc6 0x37ba577c13b1045) (w 0x26e47a44cdd8d02 0x3496199835c9373 0xc326c4c3bd0b01 0xc941c08013002e))))) (q (q (q (q (w 0xc4421e4def8656 0x4c0068c15002e 0x6744e24c158702 0x40270bc5870d32) (w 0xc647814eef819a 0x3382781c36106be 0x2f62673cce701fe 0x11243f1898f075e)) (q (w 0x58c6af4bd98d32 0x10f41eb8e2e9e1b 0x263c1fe84050efe 0x1c9470d498f8896) (w 0x38be09b810a9c37 0x18278bc38506b9 0x7fc411406181da 0x7fa796c7d31eda))) (q (q (w 0x31ac4114f3f8fa6 0x3cb62b08f2d1e7e 0x3cb409d8f3f1045 0x10f42068ede9e5b) (w 0x1edc18a83eb07e2 0x42c1e58139179e 0x131c0a2812d0a5a 0x207c25d871b0c72)) (q (w 0x4b279fc071000a 0x3cfc4c7812d828a 0x207c34c84bb076e 0x1431c881b1052) (w 0x19ba4c7c801105a 0x3cb44c788231eda 0x40405e85610196 0x208a4c7ceef105a)))) (q (q (q (w 0x11042c3818b1c2e 0x1431c87d3103e 0x112c10e88b68317 0x4b434c8bd90fc6) (w 0x207c05e80cb1e7e 0x62c40086071036 0x2e92096c0050ac2 0x2d343f1c0ed079a)) (q (w 0x4ec6eb850f163e 0x200440d88290196 0x208c2b08f6d0316 0x404777898f025a) (w 0x4b609d8b4c8203 0x18e40808f751061 0x62e77780050fa6 0x12fc76f84fd1185))) (q (q (w 0x20c42b0818b096e 0x3bbc002881f0202 0x12dc25f8ede8203 0xd401780968317) (w 0x13f6202844a812f 0x185c30a85b316b9 0x16ce3bf8e8d07ae 0x375c2878b1f1741)) (q (w 0x263e7a681ec9187 0x27ee0b189fb15b9 0x317c36e887b0b4e 0x2b8605e8ae096bb) (w 0x2e86343891d1072 0x58c41c89f504e5 0x2f663a98bee93eb 0x2fbe37086b91be1)))))) (q (q (q (q (q (w 0x28926f8c32f1a91 0x1a146424a258b4e 0x199435c898e9c2f 0x263e22786e10b9a) (w 0x3c72746c40d1b3d 0x4a448b4f1d8d42 0x3bb45a082ad1396 0x172c7bf49cb8d42)) (q (w 0x205425f843f0b4e 0x1fdc13689cb1b2e 0x24043824f2d819a 0x14147b584f511a6) (w 0x240667a8c3b0d0e 0x234c53484b7178d 0x3cfe61d86b50d0e 0x2d6a7aec3cb18f1))) (q (q (w 0x3a341c04f6d8d42 0xd32746c15702b2 0x5540ac85810782 0x160c1014f738022) (w 0x19ac14f42038b7e 0x262c48b4f7f8cba 0x2ae4066813b055a 0x944799898b8ffe)) (q (w 0x30be0668c2e9f0b 0x3e4633b80cd020e 0x3347908c030f95 0x58c5c88ed29f27) (w 0x2dac79f84b70b4e 0x19dc3438f6d11a6 0x3cfe4808cf51876 0x234c3f482c71741)))) (q (q (q (w 0xe0425b840d1a86 0x30ec3438f3f0f9e 0x3db43ef4d4399ea 0x350c74687df8d6a) (w 0x350e3438c3b19ea 0x2ae4108813b1f21 0x215445387ff058e 0x2b8657088349d1b)) (q (w 0x16361fe86470b19 0x3db612882af05f1 0x3b7c0f684f519a5 0xb7c17082d90fa6) (w 0xed45494f9799ea 0x3e5c46984b71dbe 0x1a1c61d87eb19ea 0x236425f8d96876b))) (q (q (w 0xa22549c3b5105a 0x15720b8c2af02e2 0xb7c7b644338866 0x1ecc79c81869877) (w 0x2e8c1308bcb15c6 0x365e16f8c3b0552 0x5641c0840d0cd9 0x310c21e4f9782ae)) (q (w 0x3e66070843c9887 0x5c00680130622 0x1a1c2e58def0702 0x3e76066810c9f37) (w 0x1adc6f74f9f80e2 0x3e7a6d2cc5f1b4a 0x396443e4fa18276 0x3966411880b10f6))))) (q (q (q (q (w 0xad27d1c01701c1 0x8440668fa5914a 0x2d727d3c2c71572 0x2d763438ba10cc6) (w 0x10f441ac3151069 0x113c7d4c6630b4e 0x2f45ae82c70dc2 0x5225aec687123a)) (q (w 0x8440b38a45948a 0x2fbc1638ab904e6 0x200c0668169028a 0xe7a5f7c8110f9e) (w 0x2b74331864913ca 0x58c25d86871742 0x32d47d486e09f57 0x247405e8fab058e))) (q (q (w 0x3e9a7d4c4bb0d0e 0x20fe41f87e91116 0xbf47cec1371f39 0x20fc37086b91846) (w 0x2b447d487e900e2 0x3e8a7d3c4bb0d0e 0x1fcc1f78c15001a 0x1a1c1758531170e)) (q (w 0x26045dd4c158976 0x163c41389091b3a 0x10d24c0c8251002 0x32441ad4fa38cc6) (w 0x15746f483150bee 0xce4707815b1f2a 0x16fc62f86610d6e 0x2ae417482c71046)))) (q (q (q (w 0x1a1c101887d0fca 0x1efc19c882a9923 0x17dc31683cb07da 0x324425b84bf1bd2) (w 0x80c1748ab910fa 0x202c3f285bf0d0e 0x1c4797810c9923 0x1f946488f39019a)) (q (w 0x3e42648c8231016 0x21fc41d82ff026e 0x308c16388231016 0x1f9455c821105b2) (w 0x329e653887c9f57 0x32447d58f3905f1 0x2f474d4c918fca 0x18b27d5c687087a))) (q (q (w 0x3eb61f48cd5078e 0x381e2ae8e070879 0x384a7d6c1451f59 0x3872709cfad05da) (w 0x387616c8ab91846 0x384e7038e131bdd 0x3ea27d6c4e10dfd 0xc544c24fa98d02)) (q (w 0xaa457181869f5f 0x3ec616f82611746 0x18b42c183cb194d 0x1f940f685f70c52) (w 0x37a4038843302fa 0x198433286b7097e 0x29a479c8d1704f6 0x16fc3f2868705be)))))))) (q (q (q (q (q (q (q (w 0x163631b858c8bef 0x18de0b2831f0a95 0x37a2653cab91e79 0x369468bc4b7097e) (w 0x8f469681ec9e7b 0x16fc33086b91bfe 0x5a4522423d8b12 0x310a522c27302ce)) (q (w 0x196432e839f01c2 0x12ec34382ad1d4a 0xa221cfc00b002a 0x54c0ab82df055e) (w 0x1a1c6638df09887 0x8f46d24d2d8976 0x23642d38e58847b 0x1f943438f75087e))) (q (q (w 0x1f944e54da5910e 0x1f943438f751b4a 0x191c6cd4da5910e 0x131c2eb8df1958e) (w 0x3dd443e8b411d16 0x221c68b86870fca 0x3ed62eb8cf29f67 0x3ece4438f1d1f65)) (q (w 0x9cc4e981631d11 0xb1c37486c3019a 0x370c25d868711ae 0x12ec46c86e90d86) (w 0x20544fd888e91af 0x3e6c2708b409b87 0x352e6a584bb11b2 0x223c744c0cd1239)))) (q (q (q (w 0x3ee625d8e889f6f 0x84406686771f49 0xb1c55c882d1f4b 0x1a1c35b86e111d2) (w 0x227c42688150976 0x198c7034fbb8fee 0x1b7417082df0cc2 0x2bb46f785cb196a)) (q (w 0x3eee25d86871f76 0xb1c55c8fa51061 0x12ec34386e111d2 0x3e963ff8855114e) (w 0x244059c0b30265 0xb6455c814509da 0x25fa048c7f706f2 0x434084813701d2))) (q (q (w 0x1fdc416897f819a 0x1a1c37080710cca 0x2eaa7dec8150976 0x12ec370866319de) (w 0xd242c04bab8d0e 0x325a677c5fd034a 0x3741bb8cef0552 0x7b47de8bab01be)) (q (w 0x173432c86650d72 0x24465a86e11ec2 0x24625d86870fee 0x33433b8c2f0211) (w 0xb7c55c88310422 0x1ffc42a88a7058e 0x1ffc4bf88309757 0x3e940388bab0cca))))) (q (q (q (q (w 0x3cda4bfc8190976 0x7fc5d5c15702aa 0x33be05680e0985f 0xb7c0b885d11969) (w 0x1a1c25d88bd0cca 0x3cde1548dd082e3 0x3e960668f710219 0x1b842e286631a59)) (q (w 0x12ec3438c15196a 0xbae1758530982b 0xe627a5c6e11e96 0x34b421a8d2305d6) (w 0x1a1c60a8f4b0cc6 0x181431642eb8976 0x3e6c6908d48982b 0x348625d86871bde))) (q (q (w 0x2dca691c3810621 0x2b745c983191c7e 0x352629a8163180e 0x3d2e1f484ed0a5d) (w 0x24027cdc3e91c39 0x1fb479f4fbd8f9e 0x2e546c34fbf8fd6 0x367452b8ac70436)) (q (w 0x29412d80250e4e 0xb1c56e82730c96 0x301c2a485a716d6 0x259c29a81631d02) (w 0x361e33b86950dd2 0x3efc6c387e91e7d 0x2a4c34387eb1f7a 0x40443e47eb8c0e)))) (q (q (q (w 0x10142f18d489527 0x19dc5638d9d0c96 0x35d41ea875e9e7f 0x23ec20285e30e7e) (w 0xce43738ac71b3a 0x200c408881913c2 0x3ef629a86950882 0x3cfa7c9ce8d1f25)) (q (w 0x181c3618f93099e 0x203a4b3cfbd12ce 0x9b47d08fbd8202 0x3aac6a4496792ce) (w 0xe3418f84d306da 0x39646038e811e7e 0x221c08083a510fa 0x21fc4058b5d1a2e))) (q (q (w 0x181c36189671076 0x259e33b826d0fd6 0x20fc6128c030f81 0x22225aec4cf0cee) (w 0x2d744494d498202 0x1fac4b3887b101a 0x1ffc6cb883092cf 0x32c0834b5d8d0e)) (q (w 0x3aae09d810a9cb3 0x1a1c3e78d971001 0x2c7c06587e29b2f 0x434085850f1bae) (w 0x2eb466f80710276 0x259c5ae84cf1b2e 0x2be23f1c6950fd6 0x2a0c05e87eb826e)))))) (q (q (q (q (q (w 0x1f9440588231dce 0x1f8e4b386c30fc6 0x2902409c3d51025 0x1c457c810b0196) (w 0x240440c496786da 0x9b41da49018f9e 0x2e440d68bcc96bb 0x1a543e84bcd8ce6)) (q (w 0x37bc7ae8e1c8fa3 0x80c703880f062a 0x198c35b82e105be 0x1a1c62f827b0cc2) (w 0x341c6cbc7cf0b7e 0x24063f18901099e 0x1a1c47782031a85 0x20c279fcf930b7e))) (q (q (w 0x2f2a1dacf3f076a 0x2d743ff82df1e72 0xba475243b5876a 0x2ca5aece1d0c5a) (w 0xefc1dd850f026e 0x3eac6f78b5d0796 0x1ae433186590b7e 0x1bb42eb827b0d6e)) (q (w 0x133c34a8c5f0d52 0x242478940b3876a 0x381c61183150c5a 0xb7c17082030fa6) (w 0x198413d85bf0d0e 0x2cc62f86b90cc6 0x317c35486ed0bae 0x341c1da84cf0d2a)))) (q (q (q (w 0xbba059c3b5099e 0x9ec33082e105be 0x24021dac5bf18be 0x2612059c7e30166) (w 0xa1421e49018672 0x32425aec6871586 0x2cc40587e30bee 0x17de18a89008167)) (q (w 0x205440c8d831599 0xf7c30847e38d86 0x224c74585d7159b 0x169c1638dc313f6) (w 0x3c4e74588309923 0x3c4c2eb8bcd0c25 0x1f4c4188f75104e 0x1f8c648882d104a))) (q (q (w 0x3c4e2d38ad10d0e 0x1ed461ecaf51879 0x1f3c16c8ab9027a 0x30f43db4f3f826e) (w 0x1f4c16c8ab9027a 0x4dc79f8c91187b 0xe841ca8ad11e26 0x26a648c20b0ba2)) (q (w 0x3c4e57a80870282 0x133c1638c6b1b85 0x2ae478987b69b87 0x20b43e9897505b2) (w 0xe542d38ad11b86 0x133c10585d10742 0x27ec41f49759922 0x4dc79f8c3d058e))))) (q (q (q (q (w 0x17441ca83a112ea 0xe8656885a70416 0x224c40c8ba11061 0x15dc0d2834c92eb) (w 0x203c0d2c5930af2 0x1f3c40a8a111572 0x18244474c3d8882 0x143c1638dc31742)) (q (w 0x31ac4164c91899e 0xb1c5d0883e9b87 0x28340d28ab89743 0x175c61e8ba10fa6) (w 0x1aa44ba84cf0dda 0x1b7432c86610cc6 0x110456883a1087e 0x69616386950d0e))) (q (q (w 0xe8654f85d91799 0x69261ec13b1cc1 0x15da0d2c0b305be 0x22c01483b90b26) (w 0x28447de4e6195ea 0x2832789c4cf102a 0x2b446488f3f8202 0x133c34a86ed1e26)) (q (w 0x1ad4163866312ea 0x1a1c1b788bd0d52 0x4f473087b69923 0x1f4c50682e11572) (w 0x3c4c64881371742 0x25d426786ed0bae 0x1964163869515a2 0x1ae435486630cc2)))) (q (q (q (w 0x1a1c1b788bd0d6a 0x69605981a505be 0xa22ffc5ff19e5 0xf2c3da8af50116) (w 0x14342858137027a 0xb8455c85ff13c2 0x11043e78f6b05b2 0x3b4a045c4bf0922)) (q (w 0x3b7c59f8d8707f2 0x37222ffcbc70702 0x2ae4324825b0422 0x20c4456816315ba) (w 0x3c7444987ff10aa 0x132456882c70bfe 0x20c22ffc4cf099a 0x17fc4e148bd9d1a))) (q (q (w 0x12dc25f808b05be 0x2cc34381a50922 0x1ed40a08b2e8117 0x3cbc28883cb07ca) (w 0x3dac2e88201041a 0x23bc469839d0922 0x2bc20d2c8150d0e 0x203c080820d8552)) (q (w 0x1a1c37086a91422 0x6944f08819102a 0x69440c85a50882 0x2b8448e41a5902a) (w 0x83441845a58d0e 0x224c2d386630b4a 0x1a1c469844f0dc2 0x24766fb85d08bff))))))) (q (q (q (q (q (q (w 0x25d609b868711de 0x142c4ba83df1159 0x131c5a049758a1a 0x1f2c0a0824a95c3) (w 0x2b843ff88ad07ca 0x4f412587ca965f 0x144409b8b410ffe 0x1a1c4ba84c7165e)) (q (w 0x6942ff84bf0922 0x223c5088d48827b 0x92e37086a9099e 0x169c12585a51e7d) (w 0x1a543768663089e 0x1a1c37086a9099e 0x22c09e81a5041a 0x133c4e141a58166))) (q (q (w 0x4f412481a48497 0x20b2045c0b30116 0x22b416f83f91e5a 0x111a09ec0b30fee) (w 0x22f20d2c3070612 0x4f46358f4705be 0x4f609d80b30fc6 0x5042eb8c9b05f9)) (q (w 0xf9426387b50e0a 0x184a124c5110a1a 0x924797822b1f6a 0x234c2d384911ed6) (w 0x1a1c40a881911de 0xc1e78e8aec8493 0x1b8475684911c49 0x2cc18386870d6a)))) (q (q (q (w 0x12dc04588ef0b96 0x4f434386b50dc2 0x2a2c63687ca8117 0x50411f4307915a) (w 0x1ffc22785a7060e 0x92445686871216 0x2cc09e808b0276 0x4f661e88148117)) (q (w 0x1fdc55c82111f21 0x133c66f82c7175a 0xaec17342498d2a 0x922183c9251422) (w 0x133c6e184cf18d6 0x22c09d82df027a 0x190c595413d8166 0x190c45842499422))) (q (q (w 0x133c7c045ff9422 0x11ac5af8af88fc7 0x143424886e10cc6 0x1f8c26786870882) (w 0x22e059808b027a 0x359a09ec5a70aa9 0x3e8c37047e3834e 0x4ec04548b18d0e)) (q (w 0x22f661387d28117 0x3eca477c6871751 0x58c707490b8116 0x169c2c88f4892eb) (w 0x2a2e3438561153e 0x6b670781ad1519 0x40443e85d91516 0x208c34a897510f6))))) (q (q (q (q (w 0xb1c48582e105be 0x22c40580b31106 0x35c0c8872e95db 0x57475481b5018a) (w 0x18541c4836d162a 0x3162ec8a9f1b96 0x40443e85d9035a 0x25d45768d17074a)) (q (w 0x1a5436182df1046 0x220c405887f1076 0x242c16380b30116 0x6b6066881c81af) (w 0x198c2d2820d1045 0x1a1c22786e10b4e 0x22c43d80d71016 0x944a18a928b4b))) (q (q (w 0x9cc2d6825b04ba 0x20ec4fd8add1072 0x19cc4ae826d10fe 0x372c6e445ad82c6) (w 0x2a4c2ec8535031e 0x20ec4ae85ad0592 0x58c13683a50ce6 0x182c12d8f668b5b)) (q (w 0x8b44fd8add0b56 0xb9c13745ab8466 0xb243a48763019a 0x16b411682330b56) (w 0x19cc43f883b02c6 0x2f2a137c3a50d2a 0x208c7d882a90f66 0x21ec2d28d1704de)))) (q (q (q (w 0x2cc441880b0d0e 0x9be045890b01ae 0x8ac11a8c010f7d 0x40443e8a8b0b4b) (w 0x220c405844f0b9a 0x242c06b80b30116 0x21f42d280c48b57 0x16ac68b83a50202)) (q (w 0x21fc41d86c304da 0x2cc04588831016 0x2ce29e890b01ae 0x3dc40da8c5d020d) (w 0x3b9c154815b017a 0x2fa441186c31d62 0x202c13780b31046 0x3282045c08b01ae))) (q (q (w 0x1f4434a8f7b1602 0x2ce58f8dd70a1e 0x2ca06bc2591df5 0x22a059c4cf0276) (w 0x1696280826f8e32 0x16ae090811f04e5 0x2902059c0b3175d 0x227c059406780ce)) (q (w 0x4ec44b89668167 0x2ebc3878855114e 0x133c26684c90d86 0x52e042814a8b5b) (w 0xc1a3d9cbad114d 0x1f463b589250432 0x110438789e118d5 0x14040458719102a)))))) (q (q (q (q (q (w 0x1bb410e85e69217 0x143c1ef80b292cf 0x16b434a86c3034a 0x242c280808b0b4a) (w 0x156429c85908167 0xc542d3815b0aba 0x1bc54086170376 0x4ec05945a5846a)) (q (w 0x16b638c88148167 0xce432388fb0891 0x2ac454a490b958e 0x350a4bac2610cb2) (w 0x93c0e249fb8e32 0x143424b8afa9503 0x22843bf44978a1e 0x242c32184050e82))) (q (q (w 0x344a485cbad158e 0x367444a4a8b8e32 0x16643a74a938b32 0x86c625474f8b2e) (w 0x2a4c6ce8a570ebe 0xd6c01083229527 0x1c6461d4a9586be 0x2bb65d78f849563)) (q (w 0x272a580c0b30d86 0x375c4854b2b93f6 0xaac6288946965f 0x2cba5afc6a104c2) (w 0x159a597c1ab0d2a 0x3cb25d0c6470886 0x31ac080870f13f6 0x1c3c3ef89ca93f7)))) (q (q (q (w 0x40405989fb0fa6 0x1b0c4858aec8fbf 0x1a540d280b30356 0x22b24e5c7df1bae) (w 0x2cc0d589cb1216 0x1a540d287df1bae 0x1d8c6e5875e9217 0xbda3e8c7d10bb2)) (q (w 0xab412781411316 0xf4c1f287d10f96 0x1ecc2878dd71216 0x1f7c0598695034a) (w 0x206c59780b2834b 0x6963ef81a51062 0x1fb4059870f1655 0x245c7bd897287cb))) (q (q (w 0x22543438719194e 0x2cc15687ed1086 0x1434248850f1bae 0x40441383e5113a) (w 0x31ac44c47d1834a 0x69608081a50fa2 0x290400f880511f5 0x334083810d088a)) (q (w 0x13346fe836d0e82 0x225c34a86770992 0x1f7e58088ac8fa3 0x133c42a88a70fa1) (w 0x1b0c75a8ae10fbe 0x133c26380b30356 0x35142b547d1834a 0xf9444e47df9742))))) (q (q (q (q (w 0x69426787d1104e 0x14ec6cf41a58202 0xa2c76d86e10852 0xaac1308a3f16be) (w 0x1ad434386c30e1e 0x10a6199856c87cb 0x1f460598ab10349 0x14d44ba89e50dc9)) (q (w 0x56c44787a70ce6 0x2e5c5d18edb01ba 0x143424887d105be 0x2cc6c082ab0d0e) (w 0x1e6a3e8cc6b034a 0x36045cb87b901ba 0x3c47af43e587ca 0x1f4426783e4900b))) (q (q (w 0xf962b081a50166 0x1eba3e8c1791745 0x36045cb80dd0f72 0x3cac05981a507ca) (w 0x2ce09d81a50166 0x384a0d2c0e9199d 0x2fbc40643e585c2 0x1a1c4008d970cee)) (q (w 0x2602485c7170976 0x20fa4b9c7d31846 0x1c5c16c89731f52 0x1ae47d38972907f) (w 0x1a1c568883f0dc2 0x9bc48587170976 0x1c5c34383e4907f 0x198c3308d3f0b7e)))) (q (q (q (w 0x20fc25d8e9f0d6e 0x1a1c7d843e584de 0xf9425d871705c6 0x17dc5ae42e384de) (w 0x34fc74f8d970cc6 0x12ec1f282e30b7e 0x2f2a171c26f0e2e 0x329c12083e505be)) (q (w 0x12ec34382e30fda 0x381a137c26f0e2e 0x1b6c7bc42e3946e 0x240418a85551d7a) (w 0x366c43d853308d6 0x202c34384411dfe 0x2cc0458ea30bb2 0x1ec409b8cb687cb))) (q (q (w 0x37c06e8af90f9a 0xf9477382a9017a 0x1b0c75185ff098e 0x220c059880b0116) (w 0x9bc2c880b310fa 0x235c77f88188117 0xf9640a80b3101a 0x26e22fbc6c313a5)) (q (w 0x14b429983cb168a 0x17642638d9b028a 0xf942fb88190bfe 0x1a1c40788150e36) (w 0x22c25d826f0b22 0x17de7db882c87cb 0x1b6e4188fb91125 0x3bfc2638b0d0a59))))))))) (q (q (q (q (q (q (q (q (w 0x17dc1f186db0bfe 0xce446b8bbb0796 0x22222fbc4bb0166 0x9bc2fb88271d12) (w 0x17de1f2808b0976 0x3eea36dcf1d1a95 0xc0475e40918122 0x166c299819106da)) (q (w 0xe141db8d9b0ada 0x24046c98bbb062a 0x372c34a8b7d0672 0x1b6c4bf80910bb2) (w 0x32d41048f488603 0x3b4c28c85cb0746 0x13b42718d211bde 0xad236dc4bb0d0e))) (q (q (w 0xb1c55c8211019a 0x169419d87c3047e 0x210c29683cb1776 0x51444c87ed112a) (w 0x209c25d86870db6 0x17dc18088270cee 0xf94045826f0b22 0x832180c08b0e36)) (q (w 0x83604584bb05be 0x23c26381450261 0x14146468b2d0bfe 0x23e25d87cf1032) (w 0x4dc2ad828305f5 0x3d844808af9062a 0x45c04780bd05be 0x172c2e6809101ba)))) (q (q (q (w 0x1644343820d11de 0x32d435b86b911b2 0xc0425d88e905be 0x2d22047c26f0116) (w 0x23bc05e810901d2 0x23c4078071041a 0x12ec16f88e90cb2 0x22c38d83010116)) (q (w 0x23e52087728117 0xf5c0c880270c49 0x24045dd8a030376 0x24619c8d9300e2) (w 0x19143208e6704f1 0x1d243b182e70dde 0x33445282b50592 0x9be09b8d14841b))) (q (q (w 0x3e92180c0f7054d 0xb3c6f28063055a 0x6ac0668a450592 0x86c339887f1076) (w 0x208c29a8d9b14ae 0x1c64045887b1562 0x1ffc0ff43e58166 0x9b41cf81fe8bef)) (q (w 0x7fc62187d2873f 0xf94343808b073e 0x369478e8d16873f 0xce40728ea3110e) (w 0xf96059887b1106 0x7fc3fb8eff0ffd 0x2cc79a83e5185e 0x2ff21cfc39f0116))))) (q (q (q (q (w 0xd0422443e580d2 0x101c6d3434181da 0xce46c98e628db7 0x20fe495884c8ee7) (w 0x3a7425d823d1d3d 0x6346de423d8c0e 0x23be2b680e911af 0x3cf211ec7170479)) (q (w 0x1c641288a8b1a52 0x3eca38bc5890b7e 0x29b2485c0b31d46 0x9245d0833911de) (w 0x1a54156890b0bb2 0x1c5e05987171106 0x17de38b8c2f0bed 0xd7a477c7f703fd))) (q (q (w 0x1d7c39283d700d2 0x1bbc10c81930e7e 0x366c2b686410b36 0x17641db8f1b1b96) (w 0x364c2fb883f11de 0x1c5c11e81ab0672 0xe7e045839f0d2a 0x1e3c1af87431b45)) (q (w 0x15ac6d484db07ae 0x1b9c5368647080a 0x17742ed83390d2a 0x29b450483090b32) (w 0x2cdc4e643098672 0x136e39f87450e4a 0x21f404587ed03fd 0x1ec2045c39f0166)))) (q (q (q (w 0x98415480370fc6 0xe7e1368eb11dce 0x1104361846b01ce 0x1776059808b0202) (w 0xe7e77380dd073d 0x22a2fbc24f1391 0x12ec79b47178202 0xc022eec5dd0e2e)) (q (w 0x2e5c38b4301834e 0x1c5c795808a8e87 0x56424445dd8bba 0x1b0c1cf48ef8022) (w 0x2ce05987170116 0x1a9413082a91939 0x3d344a3898e873f 0x1c4130810901d2))) (q (q (w 0x37c38d80bd073e 0x1c5c25d86870e86 0x28fc04585dd0166 0x722059c7170d86) (w 0x7b4027855f0442 0x1a94336404f932a 0x98c027830c873f 0xe7a027c65f04ca)) (q (w 0x3be402785570dae 0x14e42c28dff02f2 0x27c43a1842b1db6 0x1c5c2c286871df2) (w 0x23bc04585dd0166 0x177405985850882 0x1cac3aa404f8116 0x2ce1cc85d08117)))))) (q (q (q (q (q (w 0x15d4131c3c30c01 0x198c7ab8465044a 0xe7e35087030e0a 0x2fd42bb896d03d9) (w 0x386433086bb0d7a 0x10ae38985ed1556 0x2d0417e82c716ad 0x1f142738715028e)) (q (w 0x8ac1ef83e310fe 0x229c44f8b050e9e 0xaac0e345d190e2 0x1c5e4f688a68bbb) (w 0x1d0e445816316fd 0x1fc42e8842b0b06 0x21c445388950d4e 0x227c1ef874e8f8b))) (q (q (w 0x21c461c88a68e9f 0x3e438b48ef8552 0x204456b85d08e2f 0x23bc41486770f8a) (w 0x229c44a888b0a72 0x17442c3842a9117 0x21c445386a70fe2 0x204444a888b0ce6)) (q (w 0x174644586730f8a 0x21c42e887171051 0x1c5e06f8a8e8ba3 0x377a3e2c4a11ea9) (w 0x2c8c45186710952 0x36ea445c871114e 0x15a4199818d1a72 0x166c2cc86930ace)))) (q (q (q (w 0x119c22d48ef90fe 0x3e4477490b8816 0x174445388711116 0xde41e28cac8ba3) (w 0x23be07481089117 0x2af2495c0f91f19 0x195422d496d8bde 0xb9c3b4879492e7)) (q (w 0x7540eb836909b2 0x6f417c41d586d6 0x75e1a78464837b 0x1eca1b4c18d1a81) (w 0x167434886ef03aa 0x174428086e90b32 0xdae3538b1883ab 0x159a2cecb1b10e1))) (q (q (w 0x36f22cdc59b0b32 0x1e5634880f91c12 0x1ecc5dd85071f3d 0x11b24bac6910dd2) (w 0x1174232897f8816 0x1e5440889750666 0x1a443d984c701f2 0x20a443f86e90d4e)) (q (w 0x174443881d50b3a 0x174649e841e8b3b 0x111a3cac38d0b71 0x24f662383a90c8e) (w 0x308a4bac5a90c25 0x260617d8aaf05ae 0xdcc1bc87f307f5 0xd7c19a8f028fe7))))) (q (q (q (q (w 0x217408680bf0196 0x20cc1fd8e9f00da 0x1402788610f76 0x1adc1b9846f06f2) (w 0x11724c5c3cb096a 0x1b4490812514e2 0xf2c3f987bb10b2 0x14ac09b81431316)) (q (w 0x3d4a3f9c4b50a4e 0x440f6498f819e 0x1a8c729834f0452 0x26e61bc8d3308ba) (w 0x26e44e4c98f0f79 0x49c1fd86230c36 0xdcc1bc8115024a 0x50c3f981371316))) (q (q (w 0x1b8410585270a56 0x49e35b84b50dba 0x262c09389211391 0x14ac0a187f3026e) (w 0x2722093c4b50a4e 0x1954247812508be 0x262c3f981270c9e 0x4dc29386b70286)) (q (w 0x117a093c4b50a56 0x30b41af46238c9e 0xab448b47f38216 0x1040348e7e9317) (w 0x26e6083810d19da 0x2024099807111dd 0x4e43de81ff010e 0x82c0f681451372)))) (q (q (q (w 0x1b7424782c7057a 0x1a1c20680cd0dc2 0x1f8442c88371042 0x36524e4c4b50d6e) (w 0x5144e4804f096a 0x23a625a86b711d2 0x3bb24e4cf4d1ca5 0x1b440387bb028e)) (q (w 0x3343ee810d00e2 0x201a483c907103e 0x3e460984650ffa 0xf2c08a8af50d4e) (w 0x4dc09c852d0f76 0x248423387dd120e 0x12d435b88e90822 0x11a409347fd824e))) (q (q (w 0x2472474c7fd082e 0x113a2e3c5c7028a 0x12d41b985c705c2 0x317c3428dd28b8f) (w 0x1adc1b981ed0b8e 0x23a44908115096a 0x55c0aa8d408b8f 0x171e47480f90b8e)) (q (w 0x3e423289c9054d 0x23a632b86550c9e 0x15ee15382230af5 0x23a42bd81251b29) (w 0x193c32a8657091e 0x105c25a86b706f2 0x11a2092c5c70ffa 0xf2474c41701f2))))))) (q (q (q (q (q (q (w 0x20429d854f00f2 0x44c0a1866d06fa 0x88c09a81330916 0x3d34140827f0342) (w 0x9841488151054e 0x1b8436e81e303b6 0x1ff42e3812511d2 0xdcc35b84b5024e)) (q (w 0xa06676882082a3 0xfec1a7861f0be1 0x21c046828108ca 0x2a9429681330526) (w 0x19a433580cf028a 0xde40a8857b04b2 0x1b8416386dd000a 0x1ff42e3812511d2))) (q (q (w 0xdcc35b84b5024e 0x2343538ea6811b 0x2363fe8417096a 0x19b2092c1431b29) (w 0xa9a0a8c15702b2 0x2f140f6428180ba 0xfee4db810c8527 0x23638d84df0119)) (q (w 0x122e40f80051041 0x3ab229dc64f1c85 0x1b43dd454f89c2 0x23a600287968b8f) (w 0x443f08907809e 0x365248ec0150016 0x12d438d841709c6 0x12d427187fc896b)))) (q (q (q (w 0x2360a2808d0e36 0x8ac5e48e4512b9 0x3aa442f82c705fa 0x334080827304f2) (w 0x2184419826d02c6 0x2b1225ac04f100e 0x13c40f47fd8552 0x217434084b49243)) (q (w 0x1ff4490804f096b 0x3e6a4e4c71b1dda 0x272e38d8a690b7e 0x3aa4062822d0419) (w 0x316066869b0cee 0x272c432820d94d6 0x3e3c1d28f1d10d2 0x20cc4e4853d0d86))) (q (q (w 0x1c6c776880710c2 0x272e080885f1242 0xe9478e820d10d1 0x1b7443285cb1ac2) (w 0x248442f89cb18be 0x14f404686c30202 0x218441989c90d0a 0x13c38d8eed100e)) (q (w 0x1eea106c71b0ffa 0x3ce457a88651432 0x3124e4c2fd0456 0x21945358a1109aa) (w 0x2184419853d0d86 0x2484776880710be 0x1b6474d40c58ffa 0x33448089c9062a))))) (q (q (q (q (w 0x201c434885f018a 0x1ff40808921009e 0x1ad4354871b1dda 0x12d2062c20d0d72) (w 0x3143fe89211dda 0x1f72062c04f0e36 0x23e417c420d809e 0x8340a280c4896b)) (q (w 0x2b452d87ac818b 0xa7c14e86590d4e 0xbe479c825712f6 0x98416f871b02fa) (w 0x2b7c5cb8ba3006e 0x8363618a3f0552 0x216412bcded1add 0x374478f84bb0a2e))) (q (q (w 0x2ecc154820d0ffa 0x145e062871b0d86 0x1a9c36cc0f50541 0x3ee443647fd84d2) (w 0x1ff441088591012 0x248628b80c50e36 0x1ac0b180f91d85 0x1eec403885d103e)) (q (w 0x2b7c28b80c510b2 0x388c0708cf892f7 0x21b24e4c40b08ce 0x272e41088091d12) (w 0x24844bd84bb1392 0x248628b80c50e36 0x543f089c90fb9 0x1c6c23382ea92f7)))) (q (q (q (w 0xbae38d84bb1396 0x6ea4e5c4e519a9 0x58c03889d50426 0x38dc3ce872b139b) (w 0x3c8a4e9c0cd0c0e 0xc7c0848e45008e 0x274c432807113aa 0x192412d854b071a)) (q (w 0x20cc40e8cdd1d52 0x207c066868102c6 0x2484175880710ba 0x145c4bd81d50d86) (w 0x3e343dd42eb818a 0x42409b813901d2 0x24867c780cd021a 0xf2c1f585a50f75))) (q (q (w 0x1a1466a852d10ca 0x217a4e9c4e5100e 0xad40748b8d0526 0x33410886490212) (w 0xb1c1708ab91cea 0x1b74494844f0d72 0x3e744e98d610b96 0x19dc34880711242)) (q (w 0x20cc342808d0e36 0x21a4353881f100e 0x25ec0ea88591a6e 0xa4e17580c50a2e) (w 0x13944858ded1a3d 0x102c2338e231a42 0x16943de49218d4e 0x14b443a83cb07d6)))))) (q (q (q (q (q (w 0x1c4086813719aa 0x13b440484bb0d0a 0x2344908821019a 0x198c17149298e36) (w 0x172c36e8cb50cc2 0x24844948def17ee 0xbac34282930976 0x23438d851712f6)) (q (w 0x69448b4293818a 0x3bb409b82ad1572 0x6963e888210e36 0x69437086b90969) (w 0x1c6c3e8897b1242 0xa4c15680c5011a 0x7fa0d2c6870976 0x31414982e38fc2))) (q (q (w 0x2ac41cc817085d7 0x1b620b8c71b05be 0x327c0b889c904d2 0xab40d282eb0d4e) (w 0x171c7ce41718526 0x1f7456f871b1dda 0x35ba0d2c2ad103e 0x1a9c0d282610db2)) (q (w 0xa4c156817110b2 0xc6c5ce40c5818a 0x7fc07c893282e3 0x1417141a5855a) (w 0x20820d2c1a5018a 0x1405e80d5172e 0x2b1413787bc83ff 0x1f8438d82a915be)))) (q (q (q (w 0x140ff81a51012 0x302c57a426f818a 0x1a4443c429385d2 0xba6248897c85c7) (w 0x7fc0d28af91011 0x25f2175c0c5000a 0x2d0c56144b58b56 0x248c67683150c96)) (q (w 0x1a1414982fd058e 0x1f8425a815b1bba 0x4e43de81370d06 0x4e43de8adf000a) (w 0x7fc0d287e10e36 0x314002826f1042 0x14e4437429385d6 0x1b54115866d153e))) (q (q (w 0x316414c82950052 0x13b47c68089024a 0x4e43de8adf07d6 0x1a141758137082e) (w 0x16fc43a87e10b9a 0x172c5fb8f1d10f2 0x694404881d10da 0x7fc2d3826f1042)) (q (w 0x1438d808d0526 0x175c53b4029818a 0x1c1c7ab41258666 0x4e449587c083ff) (w 0x9be067810d026e 0x105c1548f1f04ad 0x95e01481a5018a 0x2b9c4c3816312f9))))) (q (q (q (q (w 0x1c41374293819e 0x203214ac29304df 0x139412b82951926 0x124401481a5018a) (w 0x5c6b7829284af 0x12f412b8505178e 0x31420b808d0922 0x51469d4257834a)) (q (w 0x31412b8b3d09d2 0x14b2149c71b0052 0x1f041f8829589d2 0x1c408681370272) (w 0x33c0468293178e 0x1c6c01480c504ae 0x10842d389548533 0xc6c72a82c7089e))) (q (q (w 0xbae33a8801101a 0xbac149826f0531 0x314014871b019e 0x95e0d282571e6e) (w 0x1a9c37086630fb5 0x16040aa8f8684df 0x33a43ed42938a72 0x9cc18a815b007a)) (q (w 0x20414985911246 0x9bc16382d905c2 0xfac1de83b900f2 0x1a9c38d89cb0a5a) (w 0x834067841700f6 0x140d282570d0a 0xa4272836f018a 0xc54732403d828a)))) (q (q (q (w 0x1e622782c71caa 0x172c6da813907f5 0x33b203dc0cf00f2 0x8fc16386d71a12) (w 0x5c00683110626 0x1e42e583810026 0x1c6c01e807b028e 0x33c01486a7011a)) (q (w 0x3140d282570d0a 0x232c2bd8ab8807b 0x51407c812f174e 0x1c6c01e87d309d2) (w 0x83401486a7011a 0x140d282570d0a 0x3e343db403d818a 0x51407c813900f3))) (q (q (w 0x200477e8071021a 0x83401e80cf0052 0x140d282570d0a 0x11c39a4029818a) (w 0x1c411581090372 0x100c67682c705fa 0x584662841f0c96 0x5b203dc67512fa)) (q (w 0x1dfc6768739059e 0xc7418b864b0802 0xe944be8423083e 0x1ec33a85051006) (w 0x14f40ea808d0e36 0xf406784bd0922 0x31400281a504ae 0x51c1fd40298052)))))))) (q (q (q (q (q (q (w 0x33c014803d826e 0x3582014c0c5034a 0xd3a03dcbf7000a 0x49a040c3b90026) (w 0x193c4b9408d89be 0x19d433b881e818b 0x1b3431986d0824f 0x13442ef86f2834b)) (q (w 0x83622a835083ab 0x8fe2fc83451ad5 0x95e2d885a91bc5 0x9be12a871905fd) (w 0xa6635c82d91ab5 0x17671d805d1c29 0x37bc16cc4b90869 0x195c3358cfa85d7))) (q (q (w 0x104010894086a3 0x41c0868423083e 0x10c022856a87f7 0x1692227cbb50216) (w 0x1e842de44b587c6 0xf6c57f44bd8ea6 0x13b626785fe87b7 0x2d9436586ad1595)) (q (w 0x2c0c22445178952 0x134c56345a59412 0x3a414845ab880a 0x51423a45bd8216) (w 0x14027885a88eb 0xabc4d28ef28b8f 0x261c5e788008bff 0x5642be4633903e)))) (q (q (q (w 0x13c24546b982aa 0x7d40da46cd9042 0x385a368c15f1722 0x1a1c0a846d58b7e) (w 0x4419046d98816 0x3542190c15902aa 0xe1a383c40508e2 0x183c54a43878716)) (q (w 0x1ad436c47d18b52 0x235646a84d88db3 0x692490c6bb1f2d 0x3922491c4370922) (w 0x248a494c15902a6 0xd6a491c3150a8a 0x1b62495cc47066e 0x1c2c53446d98d3e))) (q (q (w 0x16fc2ae470b8d6a 0x25560ac81530d0a 0x107a4b9c3ad11f9 0x131c22d497b8806) (w 0xd3c48549cb8a16 0x198c2f981d693a7 0x275634f87030e0a 0x28224f2c3b9069d)) (q (w 0x107a4fdc5d918b6 0x54c4f94a19934e 0x155c2e989f382b2 0x5540ab8418947f) (w 0x1a2c5a2855c948b 0xc842c085930bae 0xce418a87ed0d4a 0x1e444cb8bcf0666))))) (q (q (q (q (w 0x5540a98607055a 0x143cb83df02b2 0x4400a800b0fc2 0x1ebc27687fe94b7) (w 0x55c00a8d6714be 0x1f840aa80110016 0x13b65228a5b148a 0x5640a981dd147d)) (q (w 0x296e1698844947f 0x2f40818a7b176d 0x22e045823694d3 0x1572538c4a912c1) (w 0x18442fc85a71bde 0xde41b9892094ef 0x54c2eb8a769243 0x1f8253bc68b02b2))) (q (q (w 0x21ca53dc6d9009e 0x16bc45a4a8b81aa 0x1c43c848b5862e 0x2af600287dc954b) (w 0x267a561c4951865 0xaa4752499f8ce2 0x139c4f54ac58d4a 0x27940a28a3a95af)) (q (w 0xe4c29549e588b6 0x32d405988b095bf 0x1fac5c340b38976 0x327c059808d1bde) (w 0x2f407184670976 0x310c5108791051e 0x54c0ab81dd0c0e 0x1b0c27687e503c6)))) (q (q (q (w 0x2c48387ad0d12 0x1f9438d8011002a 0x33c50c408d89da 0x2ce25782c70ce2) (w 0x77604687fb0fba 0x2f3c09b83cb15a9 0x28fc2c2879115f2 0x2f418a88490fd2)) (q (w 0x3d542488439086a 0x1f9423382c70ff6 0x54005808d09da 0x54435486070022) (w 0x774205868f0d46 0x1fae259852a8e37 0x22c61bc84df13a5 0x1b0438a84e713c9))) (q (q (w 0x119c0f486591162 0x4420584ed0fca 0x102c38d86a702a2 0x77604681dd0d1e) (w 0x2b143d7833913f5 0x12440aa88db0ffe 0x10c427687e51eaa 0x15740ab82a9051a)) (q (w 0x5640a988490fd2 0x1f8416386c90b4e 0x1a3c3fd867103ba 0x54008800b011a) (w 0x1aac52f87fe83d3 0x5540ab82a903d2 0x1a3c593808d0ff6 0x2c0a980050f2e)))))) (q (q (q (q (q (w 0x1ffa0f4c011002a 0x27444b086a9143e 0x1b0627687e50b52 0x1c5422d8c570e09) (w 0x119c27480110d3e 0xf2c5e7471b8816 0x157429488b1862a 0x1ffc4b085a70866)) (q (w 0x38c2338a3f0e36 0x5640a98157051e 0x5427481370ff6 0x1b043f4868d0016) (w 0x1eb40ee84ed0fca 0x181c04687fb03d2 0x10ce00580150022 0x102c56a88b10869))) (q (q (w 0x12bc3cb84670d1e 0x1f9409b84330922 0x1fec0f487ad09da 0x4400a800b011a) (w 0xa3c3478796811b 0x55c00a80bd019e 0x10ce0a980110016 0x22f4143868f01c5)) (q (w 0x9b40a9800b002a 0x1e440468af88a53 0x7742198529055e 0x5400581e90f5a) (w 0x269c509408d8022 0x35620f4c4af03bb 0x54c540443381f2 0x864748452982aa)))) (q (q (q (w 0x6e41ae8cc11b96 0x2f3c038860f0c12 0x78c3038b210f22 0x157418a85af0fe2) (w 0x169c0ac81530d16 0x1fec3ff80050f2e 0x4400a800b120e 0xce415689fa8d83)) (q (w 0x24a436087af0b22 0x212436487e90b4e 0x1f5433b81550c0e 0x1fec3ff86ab011a) (w 0x2c48380050f2e 0x1f541698011002a 0x2c48387fb011a 0x2822360c011002a))) (q (q (w 0x396c0488bbb0c1a 0x2eac6ac879101d2 0x1f5c0aa81570672 0x241c3fd808d0faa) (w 0x1b0400580150022 0x1a2c4908a768e37 0x1f5e30885a90fd2 0xe0625c84b30701)) (q (w 0x1fa638a81451a21 0x10bc21286a902a1 0xe04275852f1eaa 0xb4c38a87e90922) (w 0x2c0a289070ff6 0x36221c0c0150022 0x10960ac81550772 0xd342c085d70fad))))) (q (q (q (q (w 0x1a741c083cb084a 0x55420b871b0fda 0x1f5427687e502b2 0x241c3fd8441011a) (w 0x1b0400880150016 0xab4499408d957a 0x41c57c80e90f9e 0x23452287ac82b3)) (q (w 0x23600880150016 0xe06188830f0fb5 0x360c2324425811a 0x13b60468311061e) (w 0x22d2360c4911ea9 0x31d447e44ab8956 0x1f5e06783fa8e37 0x1fc61eb83cf11a9))) (q (q (w 0x22c606180d30e59 0x272a45ec0cf0211 0x140420b841b08da 0x38843ba83428837) (w 0x157419185a70eda 0xe2c791815b004e 0x1a2c285867701fa 0x131c3ea841709da)) (q (w 0x11842328b4908da 0x1e2c18980e90092 0x1104188830f061a 0x1404038853d011a) (w 0x31bc232492187be 0x1a2c53480f90922 0x424085841b0f2e 0xf7c4cb8ae91242)))) (q (q (w 0x1a9c0468311061e 0x1a2c21d441b80e2 0x33c3cb492188ce 0x1192499c0bd1242) (w 0x24cc08480e909d2 0x1e44038841b1bd2 0xc44187830d0b0a 0x2341b8837d06ee)) (w 0x20dc5610d4e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,26391030702085),(20,2072801),(24,66800826099900788803485832),(30,123706333732884),(39,16980287575),(46,1148550411634647175),(48,47831507533831),(50,26391030841351),(51,15089828501748629823497),(60,68009715116105310755258384),(61,981902380739707084),(64,1035947775090065607),(69,32038674262801896899411984),(70,1335409),(71,1463717712080592900),(72,279805582408091692921860259881),(75,7674732831760427630725),(83,1751951388109856789),(85,287229897581282183179411701764),(89,12684599381),(92,117661972979867),(98,1103503968993730758),(99,522468140014780435),(107,140200080990231),(108,10773348932546904498180),(114,572019281996062790),(115,1026939476591943827),(128,139103724535895),(141,75564800503422440938160282),(146,609139043474784617235405987911),(147,14228553845),(150,6509895702),(158,9003056068993060733037),(164,19275956037725488262696618093675855876),(165,122056529289351),(166,1071984270167023791),(167,9261364524271848161428),(168,1126035163149123747),(172,118208438992916),(180,522473085669113861),(181,10773132750418941878276),(182,10773348923201055662084),(183,10773348927599370608644),(184,522476937315917909),(193,810742502202318980),(194,1026919682631073957),(195,1026915284316102788),(196,1026919682362613892),(197,9335047913926496256052),(201,1324083581899038726),(202,1324114368627269638),(207,8560329705974398263431),(210,68726725247036),(212,1035923583082487942),(214,59380406329385),(215,8389533793),(222,9445579743635648602277),(223,563012082607030308),(224,8191282202070238806160),(229,8523427187534893187208),(234,572019281593229374),(235,609136020754357694537386868870),(236,1806001728584532012),(238,563000536660934676),(240,6375989316),(243,8043618173639053164686),(244,68725181480980),(245,123709958054101),(246,102266259734690),(255,1130516766235164815),(257,626471413245770012427306827944),(262,1035947224662728838),(284,33853833920188962826453008),(286,9335137994716412027049),(287,9408884439714182652111),(292,6788973838407111000151),(293,69825498677335),(299,170160459558590289102537251372722829803526),(303,1819486138784964626),(305,1080995317645107374),(311,1139543209225224337),(313,32988905898004),(317,9445872508951536042172),(320,1107994921686712455),(323,846777897163456660),(328,135252279730326),(329,74357719596936201284042924),(330,9445746396616157954208),(332,139100771729555),(334,12349390998),(338,572025880072405054),(346,2353021977261412141442458062061574),(347,1026920227353051177),(352,9076897086833086128283),(353,563017031214342189),(364,73752777004220180550230212),(369,139652338999382),(370,752166016339730502),(372,995342250450124820),(373,4949474987839121394242693149343949),(375,604186074354943536044875022504),(384,135255433822343),(385,80273342496835),(386,123314603001751481291939888),(387,11732701250161270833198),(388,38085332745945021378002966),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(400,1108013067185864867),(401,11953940565911115702276),(406,116561924366468),(407,125358017388676),(408,125358554259588),(416,56631157776391),(417,12027736550504854511622),(422,117661570228358),(423,126457663250566),(424,972894631259168916),(436,118209446592551),(437,14429913266),(438,15053020595190753755202),(440,923326993851793540),(442,77380144857966263972266129),(443,932334193106534532),(445,563012082741321813),(446,986377388634980484),(447,563003286044237904),(448,74357129229031411410845828),(451,6241755206),(460,1153060606586691772),(463,9445881515600565166230),(464,4685981960860659916841),(472,38387453479846891496267846),(474,633901773675301929082827800744),(475,69826572378191),(484,9372026984761560137878),(492,17114710241),(493,508967237811183693),(494,563003284902903825),(498,6778568709),(508,1148557008704086178),(509,287234129043011769866664542228),(511,628947897750361596845895303334),(516,14351972260597132320786),(522,981902380739747986),(524,14429864102),(525,576949882222647092890032963697),(529,50583239688212),(530,74357129229022614512500849),(531,140204712976609),(532,896281204415586342),(533,9408947495606926762146),(537,140202162405542),(539,990910679573102740),(543,9445881522748330311893),(548,51682885550102),(551,4353895527688987475975),(556,14966907031),(558,999917878962077846),(561,1112492474201464965),(570,16175079593),(571,53332421533776),(573,4612109407376003186714),(580,8560329705974331154566),(581,117661972725812),(582,139105066508434),(585,123314344747336099095494722),(587,123314603042287727302688800),(597,563013732679721037),(602,73753330465064441470066705),(606,307042076882518952194490089516),(608,1008928926910283980),(621,1328598176105644038),(622,311992929939422362203222278210),(630,4990005122055308926182273099505696),(632,1148538315999994054),(635,9408812373322977894598),(638,531476439183843350),(639,74357940935341591244529842),(642,981897982156013608),(651,2535588436701749242430575113371694),(660,828755251108651144),(667,213861857525859),(669,16443179174),(671,302093037177446991626880196658),(679,1153061709118447835),(684,1062977070777794724),(687,1071984270166614182),(701,9076811516238995251350),(703,9408924972660920205478),(710,73752592523232903128834084),(714,8389304373),(717,64878367531078),(718,876630),(719,4612235521361185718349),(720,140203706294494),(721,4612235521360849788987),(722,633902378359595112352035946518),(725,69825901322327),(726,1157564203730337832),(729,8032148673972105493696688343695401),(732,13429734148748914294828),(733,13429788193594314162220),(734,1107986675549863944),(739,139103254085719),(744,4280059002999605207060),(745,1135039063399170220),(746,633901471333153050184327495884),(750,8560104498502152011940),(755,13503521126143398363182),(756,13503584177088541343790),(757,13503584176538181550119),(760,74357830281905344559308966),(763,103366442426513),(767,9002826355171669590164),(768,1080995317645164718),(769,1144046262788145326),(770,1144045712428351662),(785,9039904513996642467990),(786,247613398103503846055725809668),(793,8412670159699879526452),(795,522473088689184773),(796,139104663273524),(798,572019281391935567),(823,7584096350),(860,1108013067185733795),(864,121504424476732),(870,139102583685172),(872,4280108551390592573478),(873,8275537589216073184806884866637890),(874,1139543212379906212),(876,1148557007630540963),(877,64877494984723),(879,554007632735428646),(881,522464290046124082),(883,56631157776406),(889,69826371108926),(890,9408947495606255190178),(891,53332018872340),(892,77682892848727232232439986),(893,4612208498113482891300),(895,9445881521099398504670),(898,140754603065566),(899,51133398310982),(901,1148557009375502524),(902,135252480934038),(907,8449568153646822473861),(909,160632054682313879948590771059100867739692),(911,563013732343963701),(912,1751936540138848260),(913,32039855016569794759639046),(914,1769950938648330244),(915,1787965337157812228),(916,68727664713781),(917,1751958533056086060),(918,1823994134176776196),(919,1842008532686258180),(920,7748447747163028619411),(921,3252503),(922,3173137230899041058820),(924,3252517),(926,3350821),(928,3252519),(929,1026884493895966761),(931,3350823),(932,1769972931565568044),(933,1787960941393371154),(934,1783483730447679532),(935,16107004001),(936,1819512527466643500),(937,1842030525603495980),(941,11252991316006586122306),(942,14352044320389790793794),(943,14499618272979467206722),(944,14794766178158820032578),(948,3350847),(949,572019281996005414),(951,3252549),(952,3318085),(953,292184982727158509478663471108),(954,3187015),(956,3252551),(957,14942340130748496445506),(958,14647120165776485146642),(959,14610298737421724516418),(960,563013732343971899),(961,262474119626695511910847709250),(962,3318111),(964,8389320789),(965,80273342496875),(968,756685010740740136),(969,1026900988382969956),(970,13429734148748914237484),(971,954843394345042004),(972,1134987379439861884),(973,1143994578694602878),(979,1080944183911415920),(982,963850593599782998),(983,1035908187637710950),(984,1008886589873487968),(985,139645896450142),(988,1384583),(994,563017030140862524),(995,563013732344258651),(998,123155436830816),(1000,802222928558244474498673328177),(1002,810728206269186100),(1003,35062759892945772688801824),(1004,127005942448278),(1005,1108007568553951430),(1007,498194322906789185868531540253608380055622),(1009,127005942497415),(1011,9335097462319832539309),(1012,140202833838288),(1013,77379554490088964776173728),(1015,59928753053766),(1016,279806488954918483400961171522),(1017,74357129229057795259891720),(1018,73753035317191154599231637),(1020,572025879535558743),(1022,14429913235),(1026,139648111247486),(1033,6510190624),(1038,486444288650321940),(1045,43985163067409),(1050,887268506998317097),(1052,454900949786730537),(1054,69825297104947),(1055,131949919002691),(1056,19275956037725488262696618095085256710),(1058,4612194980714644938793),(1059,436895898468458528),(1060,563017031214735420),(1061,1044962122311188646),(1063,74357498236005668575584393),(1065,77380144857964065217847501),(1067,9408852910117267865652),(1073,531481387455733807),(1081,454910295165706260),(1088,508950742452011053),(1093,8191286723263797051538),(1094,522473087817113636),(1099,62128917159968),(1104,572024229798355023),(1106,47831507435527),(1108,62128782958640),(1112,1824004582758588422),(1113,572010484829167638),(1114,4612208498112744562765),(1115,69825297276990),(1116,17114833121),(1117,1153061708313116883),(1118,5704433672),(1119,1013432525396541492),(1120,51682885394454),(1121,119688342092277903646015520),(1122,9408839395470833500310),(1123,69827377725500),(1124,63775701377074),(1125,14631198875),(1126,8744567407048492089396),(1127,138549270642784),(1128,531485236082286662),(1129,1148557009576755388),(1130,262472306053458114634320543810),(1131,11342626855),(1132,140204712886453),(1133,140202833838296),(1134,37936372719621),(1135,140200082030742),(1136,118209849475222),(1137,572025880072536158),(1138,9076811512942943682710),(1139,125906632220841),(1140,954843394345042007),(1141,6510256196),(1142,572025880072536126),(1143,10133602312),(1144,55531041947701),(1145,1842018981268070406),(1146,69827176546366),(1147,118479084217761346229698566),(1148,102266461036706),(1149,88860401637201282181955607),(1150,262470492037476332793191841836),(1151,9408924976506190790818),(1152,56630687858729),(1153,968375086901174407),(1154,9002970478057333629075),(1155,1139490979067232343),(1156,1035926876180766772),(1157,9076811516241478590662),(1158,135252279476371),(1159,125358352932996),(1160,15503532182),(1161,122602056712224),(1162,1071984270166769830),(1163,101166815191190),(1164,522474188402360356),(1165,8560127020898335375496),(1166,16980295843),(1167,572022030372397118),(1168,69219305176161721517637780),(1169,534854477731978009061391564837),(1170,572019281996005438),(1171,1144045712428294318),(1172,1062977070777933987),(1173,531481387455864900),(1174,55531042119757),(1175,140202833264782),(1176,968375086901149846),(1178,69827377766453),(1179,563012082607030332),(1180,846777896760828064),(1181,563013728652902436),(1182,4353895519991265615942),(1183,2271904730338006202848682145497134),(1184,32039670540121858879045636),(1185,2150190453584585897409895756611588),(1186,623995533130310267332200071364),(1187,1139514621721690274),(1188,9002970490152766119957),(1189,631423777164480213442043330630),(1190,37783212016548400624795684),(1191,851249057237991532),(1192,572010484829143110),(1193,70124486732194071404748933),(1194,1139543212245418147),(1195,486444291267928132),(1196,9224471042172615540923),(1197,9076897086833690337467),(1198,454892702644117542),(1199,554006529867948068),(1200,69827377856604),(1201,127005942497449),(1202,53332018872373),(1203,7423676388583081296061343298338879),(1204,140749300826173),(1205,62128917282848),(1206,74357830281905344760897734),(1207,9445818464106941382829),(1208,1148555905367113890),(1209,2150170653798176453410861072367660),(1210,563012083211083824),(1211,55531511914578),(1212,114905475416096),(1213,522468140014272531),(1214,414377898519330836),(1215,123159866695891),(1216,77380144799390878561222816),(1217,53329065590801),(1218,4698177577),(1219,1026919676791791668),(1220,8892402627796626964589),(1221,11745435798),(1222,4612235521359776161861),(1223,5704515601),(1224,1098981675319500964),(1225,283753167957860360),(1226,1040433780048076967),(1227,62128917102633),(1228,9003056068993059692581),(1229,77078097897519442973646995),(1230,7584096323),(1231,563009333223923732),(1232,563009333827764284),(1233,10804690952),(1234,103915996954786),(1236,6789217039383924580437),(1237,8389402718),(1238,9194176532),(1239,4280027468455894876180),(1240,9002839869819446468756),(1241,46732801359908),(1242,62127776047141),(1243,11275468809),(1244,3173137251242355195924),(1245,157908964979444054908306076806333705076780),(1246,224854356213806),(1247,101166882226237),(1248,6510329941),(1249,6510329948),(1250,70126220681077910997311575),(1251,122602056810528),(1252,9335065929424987127954),(1254,55528894357545),(1255,8560320698775009263749),(1256,563017031214735452),(1258,633902378027481726860758532230),(1259,563013731270230067),(1260,123616465476733269268643844),(1261,135252279476275),(1262,4949452701291341560523349159223346),(1263,55528894308390),(1264,9371909852130196578344),(1265,9224480056518695886995),(1267,53332153114677),(1268,68725181423666),(1269,9076811516241478590614),(1270,17114243222),(1271,1010196855158174857030877593632),(1272,8560329707623531487365),(1273,1099005867796832419),(1274,66498890031566697129222185),(1275,68010194893611054185111712),(1276,9002984003701568995476),(1277,55616712593324695603568710),(1278,4280131069389266255892),(1279,68725315903541),(1280,9445818464106941358256),(1281,3221561382),(1282,7674638247921580048417),(1283,531485236082139206),(1284,495452589698629654),(1285,9445561727587401859217),(1286,8855473082259450224692),(1287,7583875089),(1288,572024230469492830),(1289,68725181661204),(1290,631419243840446821342454792354),(1291,74357239914028594649227462),(1293,9003024536098215329940),(1294,118761685827731),(1295,140204511600855),(1296,103915996954748),(1297,140204511772897),(1298,9003042556540749717573),(1299,531485236082286630),(1300,69827377668156),(1301,73752887558569537844977832),(1302,55617266090229096805867612),(1303,1107989424330055842),(1304,314470321470415540720478142508),(1305,828732157337542743),(1306,1342316552),(1307,73753182891143743202107565),(1308,4686027002355162865734),(1309,9445746394417134698656),(1310,77380144799408473029337248),(1312,1842020080779714564),(1313,522450546083667988),(1314,1761443),(1315,563012082606833700),(1316,69822255232231323395088406),(1317,62126970511368),(1318,62126970707985),(1319,9445881510100255178912),(1320,4686022498755535159343),(1321,127005942497455),(1322,131399223705680),(1323,56631627538470),(1324,121504558719036),(1325,563012082606710825),(1326,69827377741886),(1327,140200082030758),(1328,522450545680744467),(1329,846777897162416149),(1330,19949416080169151068422148),(1331,16913170549),(1333,8855473099851636269140),(1334,56630687973398),(1335,1067416890140016708),(1336,69827377856609),(1337,1135030812497903728),(1338,572025879736934494),(1340,9445881514501657378982),(1341,140204712829091),(1342,1085495069048594558),(1343,8892371100950437871782),(1345,1153054007906025632),(1346,62129655119889),(1347,140754603122926),(1348,1040432680938946695),(1349,55531041890345),(1350,531485236082171942),(1351,8449437547608159715461),(1352,1108016912322150575),(1353,38217860739756093822885803305158148162),(1354,11953940565911384195142),(1355,127005942522006),(1356,103912372674645),(1357,9408852906269715611798),(1358,12349259815),(1359,572019282331623472),(1360,74357940935336641697374386),(1361,999900284091367574),(1362,756685010740740105),(1363,56631627399206),(1364,6641507992001781465140),(1365,1148550411634221218),(1366,8855391997672062066729),(1367,140752589357232),(1368,139104395632809),(1369,4686004481607575724070),(1370,1139534415213011092),(1371,9408970012501860516002),(1372,139100905914530),(1373,1153061708850118835),(1375,77380661402831873436385442),(1376,9261364533069014925476),(1377,563013732344275035),(1379,56631157776466),(1380,32040297616812779986280454),(1381,309519165997544756919495245870),(1382,62129789829217),(1383,16913301621),(1384,15302295669),(1385,1148550411634278569),(1386,8302025743299115614368),(1387,9408947486809692741782),(1388,46732801130504),(1389,62125158727697),(1390,454896551270432809),(1391,77379554490087315038904480),(1393,9002857885867424759941),(1394,563009333827960868),(1396,62128917086216),(1397,6510256136),(1399,123157382332449),(1400,633901773084911518939671339176),(1401,91820294275113),(1402,102266460979345),(1403,4353940564784772931625),(1404,2751725588),(1405,123314603042287727034376258),(1406,572007736318550042),(1410,7584178224),(1411,1148553160883462366),(1412,968371786755506323),(1413,1148550411231920273),(1415,68726255394893),(1416,2150158270771006118243477641109550),(1417,135252481081510),(1418,307042076661112988414421516332),(1419,522468140417458196),(1421,1761461),(1422,522470889196527684),(1423,69825498669088),(1424,9372026980363983503529),(1425,17114833111),(1426,1153061709319749847),(1427,134153036538020),(1428,9445579744734690410641),(1432,1819512527668027438),(1433,3221561380),(1434,63778050498645),(1436,4169419068205819101221),(1437,572024230804594735),(1438,55531042111529),(1439,1144034165945630846),(1440,17114833118),(1443,103366241157280),(1444,16510263446),(1445,1026938924687958057),(1446,2751725590),(1447,9371914346387263750270),(1448,62129789599789),(1449,138553766846531),(1450,563003285440167968),(1451,138546250604604),(1452,572025879736918076),(1453,9408979023553701060770),(1456,68727262240860),(1457,563013731270230075),(1458,68727262117947),(1459,1148555359906676951),(1460,572022030170726447),(1461,1148557009576886460),(1462,5192893616968061177324143782051902),(1463,9999482888),(1464,46731995906065),(1465,307042983687519092713074475052),(1466,140203907317905),(1467,4280131069388460826629),(1468,2271892347914856037619194541916176),(1469,134153036538004),(1470,548905),(1471,63778855886884),(1472,1148557009375445207),(1473,1148550411030274210),(1474,1135025313731870844),(1476,68726255427661),(1477,117661570228375),(1478,531481387455406087),(1479,9076798001594171441302),(1480,522476937315917860),(1481,59380540940324),(1482,531481387455995983),(1483,16980025492),(1484,1135029716073300092),(1485,77380661380308928101482672),(1486,522476937315917892),(1487,2751774756),(1488,4353927053985689821267),(1489,16980025508),(1490,262470492037476332790708486148),(1494,69826908086366),(1495,141295700902000),(1496,1153061708514517214),(1499,9003002018100078477460),(1500,2751725573),(1501,5369282601),(1502,4686022498754461556768),(1503,563017030409003053),(1504,108312969494662),(1505,6510116881),(1508,55528558764037),(1509,140750106304688),(1510,4058770141607484596265),(1511,5369266217),(1512,14429888662),(1513,76170185763930494244798588),(1514,91812442480648),(1515,972895727079120967),(1516,277332120402588641210264829996),(1517,1144011620587798544),(1518,572022031244574779),(1519,623995532539951399431013286036),(1520,77380661434358721370620077),(1521,279806488991775929553597423620),(1522,10884056434532395089986),(1523,17114243095),(1525,2271899778577775274351287710793772),(1526,2271899778577775274351287710793789),(1528,563003286044188704),(1529,563013731270484028),(1531,981902380337037398),(1532,91811972677640),(1533,2535563670948496279326199803920428),(1535,17614238568165740802326436309092384812),(1537,140753663131793),(1538,999917878961037335),(1539,463926291520200745),(1540,138553499295951),(1542,53332488609824),(1543,13221019656),(1544,981897982156251301),(1546,5192925804921273132636621099106478),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1549,1004420928631717972),(1550,140202162454706),(1551,9408965512753544028359),(1552,1153022671824634001),(1553,132503634845858),(1554,6510329873),(1556,9261364504478491115668),(1557,140203907727585),(1560,7859209291242790887558),(1562,9076770979996205965510),(1563,69823657410009289765077124),(1567,15089670863666976956420),(1568,68726255534157),(1569,1139544858291413155),(1570,2990405),(1571,531481387455881295),(1572,7248584771),(1574,10847149425138585632807),(1575,7674638256168252850309),(1576,1107986675349708969),(1577,722992045518114597826852093956),(1578,131407076188294),(1581,12349390871),(1584,1139543209225240736),(1585,563012082606972988),(1586,55531042029576),(1587,68726255476821),(1588,140204713099502),(1589,62128917299232),(1592,62128917282833),(1593,609136020532996765652402487430),(1594,531486885349703759),(1595,122606351818844),(1596,56630687957060),(1597,121506840191070),(1598,76473782561666368001245357),(1599,569503197641703222485436399654),(1600,62128917299217),(1601,140203907670241),(1602,9003096605238333579428),(1603,572025878461734974),(1604,92369111253032),(1605,9076770979996407218326),(1606,7859128219301800099880),(1607,9445881518350552318121),(1609,6778749013),(1610,1153061707843043503),(1611,77380329289351813018304680),(1612,6510329936),(1615,1139534415213011140),(1616,2393586804932303177377161226502148),(1617,77380661434358717813817517),(1618,10810269458237556883522),(1619,77380587606848379209236642),(1620,17114833134),(1621,846778996876394641),(1623,9371761233342493351976),(1624,7583858705),(1625,1035925232349929606),(1628,8389435477),(1629,972895731307823239),(1630,4280131069391414001684),(1631,55531511914516),(1632,69827377872958),(1633,522469789684899860),(1634,5704802357),(1635,9003002018649834406021),(1636,6509740052),(1637,6510256150),(1638,6510313552),(1639,3557031958),(1640,6509994006),(1641,1153061708514443439),(1643,549711876332749477534313398420),(1644,8302034753247350751377),(1645,2150170654704944627616123445100548),(1646,454892702778335252),(1648,5839020054),(1649,1153061708313141455),(1650,1153061708514468047),(1651,5839020053),(1653,8892344075504718577824),(1654,32988906012692),(1655,98966181159044),(1656,140754603065569),(1658,140754603090127),(1659,68727261798450),(1660,9335065929974743187604),(1661,9002984002601856114836),(1662,9076798002144061571207),(1663,8191327264457945694343),(1664,72846340682231216505757705),(1665,604184865318429938479590047876),(1666,2147663889),(1667,14831853662),(1669,14227628085),(1670,1130525566757953671),(1671,572025879736934462),(1675,9335061429123894853728),(1676,138554573168781),(1677,9003051565391419875492),(1678,140754602827983),(1681,65894242622850078675615876),(1682,13355221000),(1683,140750106132529),(1685,4026966066),(1686,76472970819351584565772492),(1687,128108541542441),(1688,609136020754362200886062203014),(1689,9076798003793396162710),(1690,1108005919353659542),(1691,140204712927447),(1693,9445746397716004733009),(1694,55531042127892),(1695,9335137994716412084412),(1696,118209446723734),(1698,13503584177088541343783),(1699,140204511707358),(1702,1044962114592628775),(1703,806208109000695828),(1705,1031425481885646996),(1706,9076843046387410583687),(1707,98967322140813),(1708,140199679279254),(1710,15503630486),(1711,10847144905045612494854),(1713,1144046262788145329),(1714,73753182904656193365115084),(1715,127005942497446),(1716,47834460635158),(1717,9408911461862038323398),(1718,15053034108739421585474),(1720,88860401637201282181955590),(1721,127008962560169),(1722,436900846270726167),(1723,572019282331172911),(1724,8560068465856640852101),(1725,73752924623204367514050724),(1726,131957436235919),(1727,119859250946183),(1728,117110136447109),(1729,122603130593312),(1730,63775231590436),(1733,56627600588807),(1734,14026326024),(1735,121510263562405),(1736,64877025083411),(1737,6912925715),(1738,77379554490089514397761696),(1740,604185167070210948325298184340),(1741,60480052543575),(1742,60480052568151),(1743,9408979022453182972082),(1744,54432000286740),(1745,1324083581899038729),(1748,311992929976338370547801489474),(1749,563017029335531597),(1750,88255274414892394825711620),(1751,8389402641),(1752,4353823459645763911687),(1753,110016824881920224040419396),(1755,563003286044188752),(1756,55528894365737),(1757,9408852905719624155286),(1758,11342758038),(1759,62127776063527),(1760,140203236147369),(1762,2515298598550835422096582739853378),(1763,999917878961578119),(1765,69826371084375),(1766,2576128491667288936085707345477676),(1767,46733271195701),(1770,1022438075987951764),(1771,53332622811168),(1772,531481387455528967),(1773,722992045481018437799791198212),(1774,8412679160296561352741),(1775,138546250604636),(1776,1319590975911280644),(1777,19275834343267866352692088810019897350),(1778,32038674249289998237229062),(1779,62129789739056),(1780,1008926177124515936),(1781,262470492037476332790507159556),(1783,1031444175731146949),(1784,60480052510807),(1785,17047535735),(1786,549710667369995814319500083332),(1787,140753394573472),(1788,8707908163811694452869),(1789,4686022498755535536207),(1790,119687567288493311217205314),(1792,8117526774614708363397),(1793,531488534885449778),(1794,4612235519711112831009),(1797,436899746557763616),(1798,130857387729065),(1799,4026966052),(1800,572022029969711174),(1804,1153061709118554343),(1805,252559716803036370987714134020),(1806,633901773564598933446817456290),(1807,12148064406),(1809,1139534415213011077),(1811,4949452701291341420929356655272034),(1812,3394583752918373408805),(1813,4353927053984749895689),(1814,123315119627687931564097602),(1815,10804707336),(1816,490917101146767368),(1817,9408965512754617917655),(1818,180241),(1820,572022030170824763),(1821,1148550411634647238),(1822,10773132750418941878293),(1823,522473088689348653),(1824,14429913254),(1826,2150190453584401461496005454520324),(1827,122060287959238),(1829,135251876954135),(1830,262473513614020486333089488900),(1831,563013732344225877),(1832,140754603163873),(1834,46733808074805),(1835,279808000370424893023302664236),(1836,2147663877),(1837,4612194981816908029993),(1838,572025879938302012),(1839,508963389252026455),(1844,1108011964318466216),(1845,2150158270771006118244577354039340),(1846,572010485164728400),(1847,572019281593335895),(1848,279807395833728110513388732462),(1849,126457663250575),(1851,5369282577),(1852,2576173065971995738943932883910700),(1853,51131384594440),(1854,563013729055580196),(1856,463926292795170823),(1857,53331481591816),(1858,999917328870326343),(1859,51131384668192),(1861,140754603188462),(1863,119688268305299409180672066),(1865,1148541614803255456),(1866,1153061708850012339),(1867,477416199010238508),(1868,1035923583082487951),(1872,307042076661112988413951754284),(1874,16510288035),(1876,29140078370836),(1877,6509740040),(1878,140754603163870),(1879,47833319546887),(1881,490918750682685448),(1882,999898081779482676),(1883,382843355815747604),(1884,9003096605238333579460),(1885,54407786769205916978675764),(1887,76471790025011701868167220),(1888,1085491217402445984),(1889,828744797560012808),(1890,103366442352689),(1891,9224371956933029675195),(1892,12349390983),(1893,69827377356839),(1894,563013732343971891),(1895,68726725189692),(1896,1135026966690889852),(1898,140203236171945),(1899,121510263562372),(1900,1153021021751885984),(1901,125906699329705),(1902,141304357847136),(1903,981897982156111924),(1904,73753367372096930460311721),(1905,9003096601389706879145),(1906,9445881516150320627874),(1907,1008905832266432608),(1908,73753035317191154599231620),(1909,9076843046387410321519),(1911,1139537711398051893),(1912,4686022498755535536175),(1914,4612208486565724725284),(1915,572013783364001814),(1916,1040457421158785193),(1917,140200082030615),(1918,9335065932723052249140),(1919,572019281996062807),(1920,631424986976148929156377477270),(1921,17614319690375608294463698737041571844),(1922,1112516666678870180),(1923,138548599619708),(1924,2535563671855448907461402672087084),(1925,277331515939669825596911108140),(1926,88859811332358983263518726),(1927,77380144799410672119685280),(1928,1080992018975760551),(1930,72846340961457692071968918),(1931,44535388880904),(1932,53331011706888),(1934,140754603188431),(1936,53329065574417),(1938,1153060605177118865),(1939,131403988983958),(1940,631419546256495266526410383522),(1941,15503630505),(1944,10804707348),(1945,140750106263721),(1948,77380587593330981109899426),(1949,77380587593332631719747760),(1952,42540245369819033059736523455644205224),(1953,604186074354943536044875063464),(1954,626473529050466816413817733282),(1957,9445818456959042052256),(1958,127005539819670),(1959,619043772641100323060790558907),(1960,69827377872990),(1961,2147647505),(1962,68727664771132),(1963,16845684886),(1964,508967235126427693),(1965,4279883343371408932869),(1969,77077581330115491655917730),(1970,522446696249196563),(1972,810730955048255540),(1974,1153054008375943337),(1975,19608405112586840911092647384595070984),(1977,9076870067984973611171),(1978,9408979022453518598306),(1979,8117540287062857785477),(1982,135252279582870),(1983,14161477798),(1985,135251071516723),(1988,810740295393345556),(1989,88859811116179601865359365),(1990,1013423726350483601),(1994,9335083949870810767524),(1996,604181237950603217841618567300),(1998,10804961288),(1999,3557105696),(2000,6509994025),(2006,77380661420846272550281435),(2007,13221019689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755311 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f42bb82250c05 0x24cc20d85929267 0xc3c1bb86e90d4e 0x106e3038313011a) (w 0x3e448b4933833a 0x1604301841b055a 0xc4c353830f1266 0x181c04683770dd2)) (q (w 0x24ce2638f508837 0x28bc14f81bd1321 0x27420dec2af04c2 0x131c3ed49918d56) (w 0x234188830f1ea2 0x106c3d785d90d4e 0x269c0148798934f 0x2343538380934f))) (q (q (w 0x2bec11986148703 0x1d8c3b487910e92 0x1e2c07c83071b7a 0x284435885d90606) (w 0x28440c682190576 0x37a41c084c70ed6 0xdc41bb837d134e 0xaee20d87af011a)) (q (w 0x10d2183c07115b1 0x11b422e441b8d1e 0x269e0fb8bfe8ec7 0x67406a8aa50211) (w 0x1ebc232858101d2 0x330468784c70bae 0xc4c014879914ba 0xaec0468311061e)))) (q (q (q (w 0x272e58d87d50d4e 0x17844d989a704ed 0x1bcc41e86b3083e 0xe0426386f1116e) (w 0x1f54181878b01aa 0x37a448f81d51636 0xdf41b883771396 0x1a4433a82bb011a)) (q (w 0x3e409d84ec8703 0x29743cc8c9f1bd2 0xdf41bb830d098e 0x1a9c1c0879706e2) (w 0x1a9c212808d0576 0xaec27d879a8577 0x234188830f0fb6 0xaee15d879b0d3e))) (q (q (w 0x257a1c0c5a91039 0x1a0416182d102ce 0x13b638a8c8e884b 0xc3423584c30869) (w 0x241c00287970622 0xdc41bb82bb17ee 0x3d52261c08d06fa 0x22de67687db8c8a)) (q (w 0x12444afc2d3019a 0x26ce2ec8d9a934f 0x9b44e5c9a71f31 0x143cb8311061a) (w 0xaec5fb89070f32 0x2341be837106ee 0x634155829c93a7 0x2e84536856d01d2))))) (q (q (q (q (w 0x1a5419c85d91422 0x2fdc48387990d56 0xdf41b883770576 0x3bc447e49e5811a) (w 0x12c424e82cd05aa 0x27442d48a199092 0x27943d78ef90f26 0xc0c3c586ab076e)) (q (w 0x1a544838799061a 0xdc41bb82bb17ee 0x1e6a4f2c08d06fa 0x1e443d789e51daa) (w 0x2fdc77d8308947f 0xdf41b883770576 0x984155879b011a 0x274c3ea89e5147e))) (q (q (w 0xaae26185010f22 0x3a46108e350031 0x2344f687150552 0x272c3ea43098986) (w 0x1e5c188830d0612 0x2fdc4838799000a 0xdf41b883770576 0x6345594309811a)) (q (w 0x3a454b829d0f5e 0x2f407081090552 0xaac03883090f36 0xddc15d8bf70d2a) (w 0xaae046837d06e2 0x231c3ea82c716f5 0xaac21e8491134e 0x143cb8311061a)))) (q (q (q (w 0x241c3cc83090f36 0xdc41bb82bb17ee 0xd02155c08d06fa 0xc643b98e570f8e) (w 0x2e746ce853507ca 0x16a438f83391cb6 0x15dc0ce85928613 0x277c3c844c38b02)) (q (w 0x111a4d3c18d033a 0x180a4e5c4050f8e 0x22c30382111b82 0x269c2be85930356) (w 0x175c308861307c6 0x1c7c18487af0986 0x1f543c985a9084a 0x193c32b868f0d16))) (q (q (w 0x1e2c18986070556 0x1e5c338830f0606 0x1a544838799000a 0xdc41bb82bb17ee) (w 0x33f2155c08d06fa 0x190c22642bb89be 0xb5436443098c76 0x1b22212c7531596)) (q (w 0x8c616a82311d66 0xaa44f6805914bd 0x37ec50c490784c2 0x269e2d486ab12c2) (w 0x113c4e9c0c10e49 0x275c56e49e58a6a 0x19fc446841c93af 0x18c34d8772911b)))))) (q (q (q (q (q (w 0x1294288477380d2 0x25b61a2896c9433 0x3dda51fcd990875 0x3cc5a74a698076) (w 0xa8413381ec94ef 0x94416382f89503 0xb6459f4aa5855a 0x102c27284df1bde)) (q (w 0x3b140dd42d98d16 0x1c40ad8af9026e 0x5e414182851032 0xb4c4184285817a) (w 0x2b1601b80e0957b 0x2be440c82ad0541 0x2b401488870276 0x96455e88af158a))) (q (q (w 0x19dc353827904e6 0x2f40ad82851062 0x11f41e08dee850b 0x1a8c2058c3708c2) (w 0x2b1663588ac957b 0x102c21d803b14ed 0x2b66434868b050a 0x2b863038bdb0c55)) (q (w 0x2b9e1e183c708b9 0x2bb63e583ed15c1 0x2bfe1ad8bd70a15 0x37d40418dc70131) (w 0x11f40ed8243044e 0x2b845738c110c0a 0x2bfc1e583df115a 0xc5467d8bc30f96)))) (q (q (q (w 0x2af451f84910aa6 0x10ec21c803b15b2 0x21a434582850816 0x1a9c4f542278ffe) (w 0x2b64113888705b2 0x1a9c232422790d2 0x11bc0508dea8487 0x18c03483cd07aa)) (q (w 0xd741ad8c110f36 0x119419983450696 0xc5442a88a70d46 0x3a141ae42d98076) (w 0x27ae434840b062a 0x8440c9846f17c9 0xf0c493856d1822 0x22b4129862b0bae))) (q (q (w 0xf2c1e683df07aa 0x1a9c232833306b6 0x227418a8855114e 0x27ac03880631032) (w 0xc545e187cb0aa6 0x221c19282d91be6 0x21a4205822708ce 0xb661e38aec8327)) (q (w 0xb6616c84f31821 0x154c16c813b1589 0x221c26383151786 0x21a419284670326) (w 0x199405d4193844e 0xb4c5bd88308177 0x16fc45781a5058e 0x1a2c5db84910b4e))))) (q (q (q (q (w 0xb664348193050a 0x154e03180470215 0x17a43d587471ae2 0xccc2b585670436) (w 0x14342638b9508ca 0x124420581ab0276 0xda40db49278c0e 0x37cc493881900e2)) (q (w 0x196c3348533113a 0x56c16c85551d72 0x64c142868b176e 0x21a41138467110e) (w 0xda61ef8ccc85b3 0x2edc24882d9115a 0x221c142868b0326 0x64e434822708ce))) (q (q (w 0x89c233813b110d 0x28c31242d990d2 0x362c1ae810b004a 0x2064199807115f2) (w 0x22b4263858908ca 0x14444b5850d07aa 0x14f4205815b10aa 0x12441138467110e)) (q (w 0x1a2c0c98551176e 0x1a9c16c828510d2 0x131c03887f2850b 0x22b4562881907be) (w 0x22722a8c5830b0a 0xb643538551050a 0x119c443840b0326 0x64e07c8869044e)))) (q (q (q (w 0x4b6074812d1031 0x89e3518345142d 0x29a425c84b30019 0x119c1138a77050b) (w 0xb66205812d110e 0x81c31588451159 0xee41e1858f03fa 0x314418818505a6)) (q (w 0x10ec45784e50d1e 0xec01b8e23050a 0x224c205846714ee 0x3bd20c2c2d91032) (w 0x4b444342d985a6 0x246444e412d830a 0x154609d810c830b 0x20645a58fa11061))) (q (q (w 0x139431146258326 0x102c01b82850876 0x139467f428588ce 0x12cc06e8b3f0f36) (w 0x1a3c20d843b0972 0x119c20582850312 0x1ffc61b81848313 0x224c339815b09d2)) (q (w 0x62401d831508ce 0x64c0968625110e 0x12cc66b412d90d2 0x23920c4c40b09be) (w 0x131c4d542858c9e 0x264095809e8837 0x4ae33981848133 0xc54449815b1222))))))) (q (q (q (q (q (q (w 0x224a0c2c03b14ee 0x614096412b8256 0x6fc45741858326 0x10ec2488687037f) (w 0x22ba311c8ad086e 0x189645686730df6 0x22b464f8369110d 0x124445681bf0922)) (q (w 0x6fe205815b086a 0x16a431180bd13f9 0x1a3c3438831115e 0x102c0ad88ad037e) (w 0xb4c13941bf8ce6 0x1e6a311c0bd06d3 0x374141827d1206 0x56c01b86231062))) (q (q (w 0x20c213ec869025a 0x10ec248868f05b2 0x102c0ad827d086e 0x64c44981850ce6) (w 0x12e4787427d90d2 0x188e558883085b3 0x1c643118aa504e5 0x10ec09680bd02b6)) (q (w 0x102c13e88af0d0e 0x64c4498185037e 0x24446f941bf90d2 0x3e46de427d81f2) (w 0x144237dc19d0c47 0x1cfc2488d7106a6 0x9e405e89e5176e 0x96432b82611062)))) (q (q (q (w 0x19cc227831f10aa 0x1a9c0d582a10a6a 0x224c0ad813b055a 0x1bec44e812b01f2) (w 0x9f4233888702b6 0xd4c48987f28257 0x4ac0df427d86aa 0x21a40c9812d030a)) (q (w 0x24140cd879a8257 0x6160bb8804825b 0x4dc09d8ec1110d 0x1ffc44e8625169a) (w 0x61440c80e902b6 0x4ac43c8869009e 0x269457141859126 0x9843ff8a53100a))) (q (q (w 0x21a434781850552 0x6140c08804830b 0x64e29c884a830b 0x67448d826712c5) (w 0x3341b441bf855a 0x13c457815b06ab 0x6141b4c83110f2 0x2e7a0c2c12b10d2)) (q (w 0x56c14e844f831a 0x189640c83690552 0x245c14e89a50259 0x1a3c154862502ee) (w 0x21a43ff818506d2 0x16c40d2412b8256 0xe14191412d85aa 0xda626f8d32830b))))) (q (q (q (q (w 0x137c0578659091d 0x626205818906d2 0x18960f981f104e5 0x2e6a32cc4e91be9) (w 0x62407046fb8e22 0x119c21c8cc719de 0x626208868b0966 0x3b7a472c2c716e9)) (q (w 0xeee23e83bb0726 0x3b7a481c4b31dbd 0x1602488c3f107d6 0x1c4575491394aa) (w 0x246e1f98f3a922f 0x3b7a493c00701c1 0x1f524f2c3e907de 0x27924f5c0fb01ea))) (q (q (w 0x14c6295853109be 0xf8c29781470f6d 0x20ac3db49fd8796 0x1dfc2d389ca9057) (w 0x178c1e587270c4e 0x36745dd86370bae 0x206c4848d931882 0x209c29a86971052)) (q (w 0x209c40088251d02 0x1104366882f0ce2 0xe862d483a0942f 0x20044128a17105a) (w 0x1104366882f104e 0x18442488d3a942f 0x1f440484a3f92c2 0x28fc413881b1212)))) (q (q (q (w 0x131c26a877f0ede 0x28342cf8a751b96 0x1aac414881b105a 0x20bc3388827000a) (w 0x20aa51fc4410d9a 0x20ae1e583f51212 0x3d0c29985d71b35 0x207c34586310c4e)) (q (w 0x22fc2964627800a 0x169c2e089610922 0x14f451f882b0c4e 0x209c4008145142e) (w 0x189e22086cd105e 0x19c4355894f05f9 0x1b3441786310b4e 0x22fe31382510882))) (q (q (w 0xfd44848e770f6d 0x24a45fc8bf0796 0x4c40978053077e 0x23e415e88e3098e) (w 0xbfc17d823b049e 0x296429640538fa6 0x14c16389330127 0x22fc50682ad05f6)) (q (w 0x1b3441788270d2e 0x14e0a286270882 0x4c62b6818d13f5 0x20b441386971212) (w 0x14c38e82ad141a 0x1f442d182e68c4f 0x14f44848091045a 0x1dfc3b78cc1000a)))))) (q (q (q (q (q (w 0x29d426a836d0ed2 0x209c2cf88291b96 0x1b3441786ab0ce2 0xe84412881b0882) (w 0x20b450686271002 0x1b3441780530e3a 0x39ca029c8270882 0x15ec74c4091878a)) (q (w 0x244232866b054e 0x51435380f90266 0x209c53a84c71042 0x20ba2bdc053105a) (w 0x15ee2bd85a38052 0x14c451e82d91205 0x189e0a2853188ce 0x218c66047d18e3a))) (q (q (w 0xe343ce8a310e56 0xb5432384010f2a 0x284c363842316ca 0x206c06784af03ba) (w 0x22fe34b86ab1052 0x22fa481c3ad11a9 0x49c40f853d0c0e 0x14c410857b0fa2)) (q (w 0x3ce431847d1904e 0xed477e83e91c3a 0x1f4441788cd0d0a 0x14f42bd86070e3a) (w 0x240c468457b8fa6 0x27942eb846f1ea2 0x169c2da86310c52 0x20a440d82c70d92)))) (q (q (q (w 0x1a5c41786ab0a02 0x2dc43db4629904e 0xbf43e8c137028e 0x189c40f48bf8e3a) (w 0x1c744128629117e 0x2b4402988210052 0x325a313c8010af6 0xbb417886a704ce)) (q (w 0x1d4445888ee85db 0x63c0c8815f054e 0x1ac0dc81bb031a 0x20a440d86a704ce) (w 0x207c15888271002 0x308c3db82ed0a62 0x1c74313822b04aa 0x209402988210fa6))) (q (q (w 0xe842d142ed8af6 0x15ec41282ed105a 0x254a176c8271002 0x1ab465042f1849e) (w 0x168e2eb88e28af7 0x20c400284fb1041 0x2d541d487d68c4f 0xb1c17e813717e2)) (q (w 0x19d441484a10d96 0xe5c51b858e8c53 0xfbc29682fd0c62 0x172431488230fa2) (w 0x1aec2f98edf0706 0x1c1432886610d52 0x189c7728ead1d6a 0x163e0d588310fa6))))) (q (q (q (q (w 0x163c12686270de9 0x2084418869f0fa6 0x189c382458f800a 0x163e418858f0bda) (w 0x3ce2313c6a70e19 0x3b7a314c2411572 0x19b2175c68b05d6 0x2b4058845f090e)) (q (w 0x2af405a866c8163 0x2c421c843b0902 0x14e4351868b0816 0x2d6351896c8163) (w 0x13cc08980bb091d 0x102c218842d1bde 0x20bc2d38a708177 0x10c63458ebf0aaa))) (q (q (w 0x2aa2240c99b1e51 0xda415d8439198e 0x102c11382eb0966 0x2c2113c6a30d16) (w 0xd2c65d42bb8012 0x121e09d8f8886d3 0x10ec05e80371a36 0xaec1b487d50656)) (q (w 0x208c345840b0fa6 0x4ec57c4369844e 0x15542c284868e1b 0x33ec21a80bd073a) (w 0x102c1b48edf1bde 0x89c41185390d16 0xda41a28c3486d3 0x9f21b4c6a30816)))) (q (q (q (w 0x1c44cb8ae90276 0x208c351840b1002 0x9f6416836908ce 0x6641e384fb0c05) (w 0x1a8c228857d0aee 0x3b7a0ccc5850a72 0x2a54135838309fe 0x1c842bc876d132a)) (q (w 0x184403480630bae 0x14f420b881b06be 0xccc050882d07be 0x15542d38d1b02ea) (w 0x1a8c23283450176 0x208c0cc80f30816 0x67c4f887d508ce 0x1614345853906d2))) (q (q (w 0x3cc05d419984fa 0x119c41184310177 0x2d430385610a7a 0x102c35184811062) (w 0x3b840cf89f10faa 0x14e40cc868b0b06 0x37bc21840f38fa6 0x3cc11380b11046)) (q (w 0x2d430385610a7a 0x102c35184811062 0x3b840cf89f10faa 0x14e40cc868b0b06) (w 0x2ec15d40b18fa6 0x17042ad8edf0177 0x1a2c3e982ef0306 0x6642c180b50a72)))))))) (q (q (q (q (q (q (q (w 0x37ba079c0090162 0x3cc2e185550176 0x2d429c868b0fa6 0xd7205dc1990b06) (w 0xccc03881b71332 0x20c475d8e3b031a 0x181c29c85610a7a 0xdc21e40f38b06)) (q (w 0x25840c18491033f 0x156c41785a70b86 0x1a2c29e8ebf1d72 0x160c30385390ac2) (w 0xd2c0d38a7e844f 0x102c113832b0faa 0x2c440080f30176 0x3aaa058c68b0332))) (q (q (w 0xccc22e80bb81d2 0x3ce038831506ba 0xf0c0ccc0f90485 0x1edc12983ed0c56) (w 0x102c11e88231786 0x8f62c484f9062a 0x1a4121c0630e4d 0x2bba15dc7f304fb)) (q (w 0x12441e585110a02 0x3a409c810686d3 0x117440f80cf0f6e 0x208c28d84bb07d6) (w 0x1b341dc83bb06d2 0x4ec248897886d3 0x3bf41f6c823078f 0x1741a6436986d2)))) (q (q (q (w 0x30241fb405d9c76 0x10c61b4839307ef 0x1a8c228c0f908bd 0x3b7c1dc8e468903) (w 0x10c428d84810822 0x4ca218c3930776 0xefc3db8e3501d2 0x148c2598edf1222)) (q (w 0x1440f83930776 0xe4c1fb84311042 0xccc73b43bf86d2 0x2084351845b0863) (w 0x12cc23f881f000a 0x146c1fa89e50f6e 0xfb41df83bb0796 0xcf419b8722877f))) (q (q (w 0x107c211835f0806 0x11bc40f80cf00da 0xfd44f285310f6e 0xf1c41185210a46) (w 0x19c424883cb1052 0xefc4138369105e 0x159c0678da0878f 0x231a1f6c6930666)) (q (w 0xfb4278883112d2 0x4b472b86150456 0x12cc40f88b516ca 0x12441e5881b08de) (w 0x209c1e3882d0ce2 0x14841b4882f077e 0x22ec27b43ed8a46 0xb1c69386148903))))) (q (q (q (q (w 0x120441888c7141a 0xfb476f8081077a 0x12441e585210a46 0xf1c41683930776) (w 0xfdc1b4882f077e 0xeee1b483c70726 0xf1c1dd851b07ed 0x3b7a1ddc3690726)) (q (w 0xe4c29084b31a3a 0xeec4108005103e 0xda4303839307ee 0xf1e25989e4877b) (w 0x20b41e38ccd1045 0x207c24883cb077a 0xef61dd8821000a 0x16bc30a822f1b99))) (q (q (w 0x28345b287b71422 0x12cc1e38911105a 0x25840fd8e6d1046 0xef441886ab118e) (w 0xeec4108005103e 0x20bc33883bf104e 0xf2c414881b06d2 0x170c75c422f8922)) (q (w 0xeee3b78a9486d3 0x1b821dece570acd 0x3b7a1dfc6e50c32 0x18a21e3c4f309f2) (w 0x131c72343ed8e32 0x19ac14d846487ef 0x12062f087508537 0x2d2243cdb30841)))) (q (q (q (w 0x259c37840b58b06 0x1bb41d7835a89e3 0x42a27bc4d1079a 0xd0a28dc0490a12) (w 0x14861ad8361008a 0x148e26883cd0a15 0x20ba041c2090105 0x14aa104c6cd1b5e)) (q (w 0x1072298c52f045e 0x181220ec0d31282 0x181631586310e26 0x1bd2314c1410139) (w 0x2d6c5f046e18d3e 0x1f5e38c869f0dc2 0x8f641688cd0479 0x20b43db82550c51))) (q (q (w 0xd7c4cb83cb07c2 0xccc3dc880100e2 0xa8a314c05100ae 0xa8e353826901ea) (w 0xdd612a871d06e9 0x193c18a8d2508c1 0x22c62058439086e 0x22d627387150a61)) (q (w 0x3b7a45dc4c71a0d 0x208c27288bf8972 0x20b245dc47d1176 0x26440083df04a6) (w 0xccc02f807106b6 0x1edc4f584611162 0xe441cd83271786 0x208c21b83150c9e)))))) (q (q (q (q (q (w 0x1532458c40b0872 0x22c41e348cd83ee 0x8f2458c8bb09d2 0x20bc0c58ccd07be) (w 0xd3a11ec53d0922 0x27ac573845d0c52 0x208c12985890c56 0x132c10a8e6a8c53)) (q (w 0x29d46f38d0f0b5e 0x7ec314882d141a 0x8f446389610b4e 0x2f0c29188010f6e) (w 0x2c4195882701e6 0x124418a88291036 0x27a079c823045e 0xd411ec14104aa))) (q (q (w 0x2f0c19787b7005e 0x1aac4e8882d062a 0x50404b4035904a 0xd4417818b0112) (w 0x3cc5e1832f0f6e 0x22c44118491045e 0x12a401a4097862a 0x20bc199835b0796)) (q (w 0x10e4343868b018a 0x208c2058315012e 0x193c22840359162 0x102c01a843b012f) (w 0x27ac03c40359162 0x248418a832b1962 0x1c7441689d1104a 0x20bc35581451476)))) (q (q (q (w 0x12cc76f840b19f2 0x1e601a8491045e 0x1b41e58cd90f6d 0xc54199835d06b6) (w 0x1e421c8437018a 0xd6458840b006a 0x22c401a809719f5 0x1a9c22f40358816)) (q (w 0x143426380f900f3 0x124425c88230276 0x38e417340978816 0x1aac37888e3043a) (w 0x117a062c77b0ece 0x208c20586a70836 0x94c4d6809881e7 0x20042638c6b105a))) (q (q (w 0x4ec0078af91bea 0xe6c5e187b701c2 0x10d466383150722 0x208c079882f0d0e) (w 0xd405e840b0fa6 0x196204cc09706de 0x1f4c01c80e1001e 0xa1421a40f386de)) (q (w 0x26404b803501e6 0x1c7416c40998816 0x20b41f78ad481e7 0x25c414881b134e) (w 0xbac4e4882f104a 0x1a441b9840b06de 0x3cc401a8099015a 0xd404c80e9017a))))) (q (q (q (q (w 0x25c6648822812f 0xd405e809901d2 0x2660078926812f 0x41c074840b00f1) (w 0xf1c01a80bd0276 0x139476f4079812e 0xc456a428589be 0x17c3db89110112)) (q (w 0x41c08481370272 0xc44fb42eb817a 0x17c03687b70286 0x4ca018c3c50772) (w 0xf14018810d026e 0x2f417580e908ba 0x208c14280351dbe 0xd7a018c09700f2))) (q (q (w 0x4e40368105180a 0xbae1e583f50f6e 0x20b4175871d0a4d 0x2094696882f134e) (w 0x206c01884b30312 0x2f4348840b1052 0x1e44118285006a 0xccc0cc4031812e)) (q (w 0x1e6205835b006b 0x36f4178826f1e21 0x72204bc2ad0282 0x25a0c4c587033a) (w 0x14f45db80e1006e 0x20bc19180a10d0e 0x12a43b787270f6e 0x306403680690922)))) (q (q (q (w 0x143c40080e90082 0x41c409810d0a22 0x20a440d813b15f2 0xc42338823082e) (w 0x62201bc079062a 0x2243ea834f0066 0x94c04f809d010a 0x161c6bc8f1480f3)) (q (w 0x50403c4097833a 0x1a439380a10332 0x1dfc400804100be 0x2c7c57c8107021a) (w 0x102c414881b0276 0x20b41e683d50796 0xdc1f087b707be 0xde01884671046))) (q (q (w 0x99c134888b069d 0x36f43dc88e1033a 0x42c121877e8083 0xf3409d80bf163e) (w 0x6c414881b07aa 0x143c15d8c1880f3 0x1e409d80bf1026 0x3a420588291036)) (q (w 0x208c01b89eb08ae 0x341203cc03108ce 0x30644614189827e 0x2fc40987270393) (w 0x4ec72c810b00c6 0x208c01b88291036 0x2c22121c03108ce 0x2eda129c2690226))))))) (q (q (q (q (q (q (w 0x258441786870316 0x25c40081b70a8a 0xd1476f82530faa 0x6144168aa7104e) (w 0x6641ef8503062a 0x154c024835f06ba 0x30643b78727007e 0x105c3e988291036)) (q (w 0x28c03c80bd0816 0x90c07e80ff1d06 0xc42338823006e 0x1246078bb680f3) (w 0x124441787270d0e 0x206c28689ab1186 0xc423388231052 0x1edc0248f18812f))) (q (q (w 0x25c60c80790e4e 0x2f4414881b0196 0x3f407f8e830146 0x119c41180370486) (w 0x97c29f40798062 0x1a443558b6512c2 0x12fc5db418b8ce6 0xc8c0c5882f0d0e)) (q (w 0xd7c1ae8503062a 0x42c04b8049182e 0x1dbc3be872700c6 0x2fc0658b1f0392) (w 0x20a440d80bd0276 0x119c41184170882 0x1e603c83830062 0xda020c2ad0081)))) (q (q (q (w 0x2a743b5403780f2 0x25e3388e5c80f3 0x18b436e82251ead 0x1a1c38c85c5194e) (w 0x62c4d5882e8317 0x1edc3e9849104aa 0xf1c2638453184a 0xf7c41683cb006e)) (q (w 0x270c01884671046 0x131c01884671046 0xdc2638c99006e 0xc601884671046) (w 0xc441884671169 0x62e09b8aef006f 0x2d6c4168d831649 0x20bc34388d30e1e))) (q (q (w 0x20c434f87d30952 0x62e248818b0062 0x7263db83cb0861 0x722112c6bb0e05) (w 0x242c2988527028e 0x1a7c23384e70e2a 0x2ec20e4c0311062 0x62c41142438e26)) (q (w 0x351a0c5c4910392 0x12cc45f425391fe 0x32f20e4c1c904bf 0x274a137c31b0b52) (w 0x1343cb428581a2 0x24f215dc0ad0056 0x14e42c942eb874e 0x6e40c689150b02))))) (q (q (q (q (w 0x2f3c1ae860d0666 0x216a178c0710356 0x131c37e866f1446 0x216c263866e878b) (w 0x63477543c790ca 0x1bb2218c1b90c26 0x10d63488f511cf2 0xb8a21cc9b70211)) (q (w 0x272c3ae42e38d2a 0x15640c285a70eda 0x114618a815b004e 0x1a5404b89cb17f5) (w 0x31140c244538ce2 0x9c0fc85450f2a 0x137e2b08a9288af 0x23ea29fc6791585))) (q (q (w 0x171622484470c8e 0x18361a683c1183d 0x1fe193807f0745 0xc9e428804f1065) (w 0x98414582970e61 0x14e40be8ee88517 0x9fc77442978d1a 0x1a3429c8f4f152e)) (q (w 0x104c20786630012 0x3d41a640b7816e 0x212c2bc82a70786 0x1a9429c8261001e) (w 0x2a5c14187f484ff 0x9fc14580dd015a 0x2dc33682c1057e 0x1a3413085390d4a)))) (q (q (q (w 0xa3c06e8296816f 0x7b40be85570416 0x1a3413085390346 0x9fe05b80150012) (w 0x9fc13080ad054d 0x82c147427f8d4a 0xa0e346817d0aae 0xa0c0f680f11e99)) (q (w 0x14e400a80b704fe 0x1fd454740b784c2 0x2a8213fc68d0302 0xde414781ed082a) (w 0x155c1a687f50b86 0xa2e34680070302 0x3d141df8ed70aa9 0x3d3430189470b7e))) (q (q (w 0x212c2bc805b0692 0x1a3413086a5034e 0x1eb214bc5390fce 0xde63cb8349800a) (w 0x22ca14bc0b7052e 0x1eb43cd87b101d2 0x1f8c54b827f0f2e 0x2dc13085390552)) (q (w 0xefe002885a84ff 0x180e43c800510d1 0x5342fe834d1095 0x1fd414789470346) (w 0x14e414b80070302 0x7b214bc68d04c2 0xa0c14785d305b6 0x156c2ab87f50652)))))) (q (q (q (q (q (w 0x69c18781810516 0x15e42bb814d02aa 0x1a3413085390d4a 0x251c08d428b816e) (w 0x367c35a85fb0172 0x98429c87e7052e 0xcb205cc28b0d1a 0x174c4a285570302)) (q (w 0x25c4336841506e6 0x1a3413085390d4a 0xa2c2f680b9016e 0x5f43fa82828237) (w 0xa0e34682610a72 0x212c14bc05b054d 0x14e4352832d834e 0xdce05b837904c2))) (q (q (w 0x34242847f0a4d 0x17bc30c861b0cda 0x9fc23485d3057e 0x155c3fa8329051e) (w 0x46c1b981810ab6 0x98429c86a503da 0xa0c05c828b0d1a 0x3d345c5884a8173)) (q (w 0x14e405c81a30bfa 0x35a205cc28b04c2 0x1f7435c83331c96 0x1a9405c81550fc2) (w 0xa5c1a640b984c2 0x17bc35282610aea 0x6045cf87908237 0x69c0c6827f82b6)))) (q (q (q (w 0x156c4e7830c8517 0xa5c6b9828a852f 0x2dc08d857d034e 0x2e419085390d1a) (w 0x60414b411b8d4a 0x15e42bb81a7061e 0xc8405b868d0a72 0x1e9a145c6a50172)) (q (w 0xa5c0c082bf8556 0x14e419683738d1a 0x2e419080b704c2 0x2e6145811b0d4a) (w 0x1e44187844f14fd 0xdcc0ad81790302 0x14e405c80b7052e 0x17743c8411b8d1a))) (q (q (w 0x18741998315130a 0x24a435c855b0af2 0x54c0aa808d0fee 0x14e405b811b0016) (w 0x355208dc68d0d4a 0x174a145c6a50696 0x155c00682db0bde 0xe45e08329051e)) (q (w 0xe63468539061a 0x13fc01c827f0ab5 0x6340d1828303da 0x15f46b985770d72) (w 0x2dc34682610d4a 0x14e405c828b0236 0x17c436b85d28073 0x10440f6866d0346))))) (q (q (q (q (w 0xca4147800d09fe 0x6042ad85570fea 0x9843528283061e 0xa2c08d80b70d1a) (w 0x2e401c83450a72 0x54c4f98d028073 0xa2c08d80390016 0xe634685390172)) (q (w 0x2582046c08d0fed 0xaa414f40b7895e 0x15cc13086a50173 0x268c296411b8072) (w 0x357a0c0c3cb06b2 0x1db41918001004e 0x9fe3af875d0e7e 0x2694141ca910525))) (q (q (w 0xaa45bd89b105ae 0x23434682610d4a 0xa4e08d80390b06 0xc0214bc6bd1429) (w 0x5f46bd42db8d4a 0x98416d417d8d1a 0x269416e82828603 0x2b415f8ae305ae)) (q (w 0xaa414983011aba 0x23434682610d4a 0xe608d80390b06 0x2022056c0fb1511) (w 0xa0e403811b800a 0xe8c2928e951ab1 0x19dc6c242938972 0x1bf433682590162)))) (q (q (q (w 0xa4c235840b08ca 0x56c0d386a50b02 0x1a2c29c855d1aae 0x4c6f78d730072) (w 0x11b2149c2bf01ee 0xa9c33584691b76 0x69c35280f70526 0x99c16d4293857e)) (q (w 0x17ec14985cf03da 0x69c29c86a50b02 0xa4e04682bf0026 0x11a42e78def0aa9) (w 0x99c2b785fb03da 0x3d5c15387010cae 0x16c29c86a50e2a 0xc060d380130696))) (q (q (w 0x216441089e910ed 0x22ac4ff8874865b 0x234180437390ca 0xd2c23582bf0526) (w 0x8a2149c2bf0526 0x8a62fd870105e6 0xdcc19680050789 0x122c12c8ead1c32)) (q (w 0x3dd401c8f570696 0x69c1538657011a 0xc0615f805b0d4a 0xa7418082f503cd) (w 0x69c153826700ae 0x79e15f805b0d4a 0x49c13c80d5078d 0x1c2438085150916))))))))) (q (q (q (q (q (q (q (q (w 0x15542ae856f02b6 0x173c0f38539072e 0x195c133822903da 0x3d5c153829d04b2) (w 0x69c04680390d4a 0x15c02d834b0026 0x2641a84057857e 0x1a9402b82a703cf)) (q (w 0xa4c00981a70072 0x255a02bc2bf00b6 0x126423d42298636 0x12e428243018802) (w 0x33451a432d8966 0x2ee403087268697 0x3ae46c786d486a3 0xd4c48943738b7e))) (q (q (w 0x191c299844d0666 0x23421bcc54d0a92 0xf163498aa71a8a 0x31421e3c69f15ad) (w 0x182c5014415855a 0x23540c688011c9e 0x36ac26185811642 0x19ac1fe86671e9a)) (q (w 0x206c41480f90332 0x175c35385010c0e 0x1074211444f898e 0x20c446a8a10883b) (w 0x20a408480e91b76 0xff423988231036 0x1433a84210c86 0xcdc19984170916)))) (q (q (q (w 0xf7c1a9835707ae 0x30c069872688e7 0xd4c20e84731d1e 0x19d440d882907ae) (w 0x1fba061c337067a 0xe1e1c389610712 0x11ce643821d11c5 0x23223dca7d0119)) (q (w 0x1a24621447f92aa 0x13fe3878f1c890b 0x345a28ac71319e9 0x16c10644bb8976) (w 0x14963478904841b 0x3e320f5c4e903d5 0x1aec2a745278286 0x153e33e871e8a93))) (q (q (w 0x393a2cdc6930b35 0xa453945d38cf6 0x80e34282028bbb 0x10aa0b8c67f02e1) (w 0x165c25e442b8d42 0xa5e3308296897b 0xed22f8c59917b1 0x1c744c043b58e32)) (q (w 0xbae34d82ea8c17 0x223230cc67d1de9 0x3047b2461b8636 0x5a634081688c3b) (w 0x275a261c6a50985 0x1a644e246298cf2 0x193e03887728c57 0x31212bc67d04ad))))) (q (q (q (q (w 0x6ac25a40c5975a 0x94415681c6896b 0x1ae035834a8cb3 0x199e38886bb1f59) (w 0x19b616385a7012d 0x29045328e0306d9 0x15e233dc0ed01d6 0x1a743308971043e)) (q (w 0x1a0600682be843f 0x1ad670187830c99 0x1eac1b684d309e1 0x19c421246b99c5a) (w 0x1b2a212c36d0d56 0x217236bc6ad08e2 0xf5442346dd800a 0x3c07a81d68de3))) (q (q (w 0x19f467b41d78d4e 0x1a7c2738cfc8dfb 0x13a456f8a3a8e3f 0x14027885e8e63) (w 0x1dce66188d48ecf 0x3d423b3c76710dd 0x231a1d7c3ad075e 0x3d423bec11d023e)) (q (w 0x7b23c1c3ab0752 0x1e9e33482671dc6 0x1ee640b804f100d 0x1f9e10c821d0ad9) (w 0x6161af818506b9 0x14ba3f5c4e30fd5 0x34f21c9c52b0726 0x17ec4b847ef81aa)))) (q (q (q (w 0x12cc25c8ed08feb 0x239c47c81c68fef 0x211e2c482af02f2 0x1c0a425cf070539) (w 0x2e6a445c6bb09ea 0x13cc0cc488d8e26 0x288459348b18822 0x1cbc6fe84969167)) (q (w 0x194461448b58e4e 0x100420187229177 0x24c245fc423083e 0x128c43348c384c2) (w 0x239e3398b9c91c3 0x432170c2e11945 0x2862033c10700ce 0x1334264836d15f6))) (q (q (w 0x38fc04b48ef93de 0x46446348ff8b6e 0x133c24a8afd0a1a 0x241626784729207) (w 0x1edc26e88e517e5 0x25ac1ea83e1105a 0x19c4220881b1052 0x14341d480311062)) (q (w 0x13760c5813b0a22 0xf7c41684fb0fad 0x20c40c587d30a22 0x105c31c813b0062) (w 0x31c226ec4dd105e 0x1b3441787b70952 0x1f5e1158de68c73 0x2bec397813b00c1)))))) (q (q (q (q (q (w 0x16a429f8bc90c2e 0x2892472c81b1052 0x2ccc5e7861702b6 0x209429c868b07be) (w 0x1c2426386db11ca 0x20bc34a86bd0d3a 0x2396410848b0d9a 0x184033801d0e5d)) (q (w 0x1b6c30b850915f6 0x240c2678acb1386 0x239441885e10bbe 0x93c40087d70bae) (w 0x206c41482b10c72 0x1b3441788210d2a 0x7445a46398456 0x4fc1ee80ed01d6))) (q (q (w 0x20043db89831e42 0x1f4c31c88f915ea 0x20bc410881b1052 0x1f7a00ec22b0d9a) (w 0x351a1eec69b0c8e 0xd6c1c686c70d52 0x1e8c3af84a507aa 0x1334263881b1052)) (q (w 0x18e626788310992 0x20c426387130e09 0x1e9a3ebc82d099e 0x209415388010d16) (w 0x15b46ce818d031e 0x1f4c10887d70bae 0x122c19c8693105a 0x133c41886a10882)))) (q (q (q (w 0x3d5c38987028f4f 0x131c2eb856d031a 0xce43508a6d01d2 0x1f5e26788310d26) (w 0x351c2f482e51ead 0x3a43d387d70c72 0x19c4349882d14da 0xce422086cd105e)) (q (w 0x133c41884cd098e 0x9f41ea835e85cb 0xf743d187a50ebe 0x133c26684c905ca) (w 0x364c19c881b1052 0x2be428489c285cb 0xd743a080250b8a 0xf54327877f1942))) (q (q (w 0x191c2028d7505d6 0x20a41728ac70892 0xb9619c86931036 0x25c5bc823117d5) (w 0x3142e2835f07ca 0x3b43a0827d0e4e 0xe1c2f186e70efe 0x20bc338881b1052)) (q (w 0x101432184410d9a 0x1a4c19c8567080e 0x3c5c1af42318c8e 0x1e8c3d2875f04fa) (w 0x1cfc6d143dd8bd2 0x2eec01080630e4a 0xf741d5892b06be 0x101440d88290462))))) (q (q (q (q (w 0x15ac2b3821b080e 0x8c632386930672 0x1c4416c88570a61 0x16bc72b8d9a85b3) (w 0x1b2c0d286410d5a 0x137459e881e880f 0x1b34014882307be 0x2f5448a4509905e)) (q (w 0x269a298c33306ae 0x33c4cf45c58d22 0x18e628485a9095e 0x21244e881b31cf5) (w 0x288c33086a90862 0x1a9441188311abe 0x290447789a709b6 0x206c414869500c2))) (q (q (w 0x181c29e8593104e 0x16a433c8b770356 0x2be4038810b0146 0xf1c41140618a12) (w 0x208401884dd1062 0x1c408580e900c2 0x208a030c639103e 0x18201bc4dd006e)) (q (w 0x15ec4e841b38276 0x19ec22544318d2a 0x381432186ad0d5e 0x185c58783ab0862) (w 0x206c4148bc912ea 0x1a5428485a90cf2 0x18409b80371042 0x288a1d5c639103e)))) (q (q (q (w 0xbf416388490d52 0x20c2218c69d0e2a 0xeac1158431134e 0x1a54413881b1052) (w 0x18409b80371042 0x208c2848639103e 0x20a44d343ab8366 0x112e28486951036)) (q (w 0x8ac22584311061 0x4dc01b8821104e 0x142431c881f00c2 0x114a0d9c1b31046) (w 0x57c10d85eb0a62 0x14f45998a030b26 0x25d42eb86070356 0x1ea42d48617161e))) (q (q (w 0x185c4548b0f0ef6 0x20841d587c70366 0x207c0308137006e 0x19e440d88290c72) (w 0xde28488270b52 0x1862d48bcd12e9 0xce46c989cb1bd5 0x57e34986791d02)) (q (w 0x274441186a91c65 0x208434f818b09ba 0xdec18c881f02be 0x20c4473881b1052) (w 0x16a45c881650742 0x1842ed85d70cf2 0x1b42030c0370a12 0x3d442788a310aca))))))) (q (q (q (q (q (q (w 0x1a443d4878f09b2 0x163c3bd87610d56 0x319c59e83a70e3a 0x20a40028c651712) (w 0x19e4030882d1036 0x38ba0afc50100e2 0x20c454d82d901d2 0x596018840b08ce)) (q (w 0x175c2f68d9d104d 0x1c40b288211856 0x62e4188061105a 0x295c1f288ff1285) (w 0x209c48485351b26 0x6ce33c881b1052 0xb66084877d0215 0x20a41c386b91482))) (q (q (w 0x3c0a1bdc6951036 0x1cbc35c8365161e 0xc64587836086cb 0x290405f81088743) (w 0xcec18f836586ca 0xe8435c8bbb179e 0xdea1d5c69500e2 0x1ae218fc353063e)) (q (w 0x20a434a83a106ca 0x2efc3a943539036 0x3abc1a98bc91676 0x158435c83ab063e) (w 0x20a40c586ab0366 0x20841d086951036 0x20b40af881f02ca 0x20c20c5c07100c2)))) (q (q (q (w 0xf443c187b71616 0xe9419a825f06be 0x207c0b288210316 0x1c4030882d02be) (w 0x62e1e6850e82bf 0x1e841b685b90ba5 0x13c430480968367 0x1aac34887f9018a)) (q (w 0x1ea42528495099e 0x20a42878bbd0ef6 0x1aac34885611036 0x20bc2528495099e) (w 0xc7e26789c30202 0xc7a1a9c68b1909 0x200218fc8310276 0x157c15343659776))) (q (q (w 0x3a41b28587033a 0xebc3c185d70892 0x20bc34886a511c6 0x20b21b2c4d50202) (w 0x11bc4f2437b88ea 0x169c1c7862d127e 0xacc3c08c23118e 0x175c3b482e70562)) (q (w 0x13c423988e30f56 0x1a4440d88290fa6 0x20b438e86ab0ce2 0x209418a8226874b) (w 0x27941d58bcf081a 0x158440d88290796 0x208c4168005103e 0x89e4008101105e))))) (q (q (q (q (w 0x14b426383a5190d 0x158438e8145044e 0x4044178823105a 0x208c416836506f6) (w 0x14e42c18f40844f 0x258441285a70d16 0x3d54166815f0e3a 0x40441786ab1002)) (q (w 0x17520afc005103e 0x57c2c38e0d0e3a 0x8bc25c825f0bde 0x40441682270922) (w 0x57e4118005103e 0x14e42c2884f037d 0x269c41241bf8d4a 0x1a4440d8829037e))) (q (q (w 0x40441788310882 0x6fe418831f02be 0x42415c80a50e95 0x110c222877f0d6a) (w 0x3d446e586ef0b3e 0x20a419985810bae 0x19c434885611036 0x14e4080882f0d56)) (q (w 0x384413f40a5904a 0x1c43488985070e 0x9c6f08dac844f 0x1b6c47185d705e2) (w 0x158401b86071036 0x4044178071036e 0x111416c422f8d22 0xcec052818d045e)))) (q (q (q (w 0x20040388037044e 0x206c41483b7037e 0x40441786a50ac2 0x20c418f815f000a) (w 0xdc3118820806f 0x11b423040a5833a 0x195c1b4410189d2 0xc5407c84191e2a)) (q (w 0x64c199807106ba 0x20942c188010fa6 0xbbc0bf8c8482bf 0x195420985c10faa) (w 0x2d445881991dbe 0x131c29c85830516 0x11b450e41bf9ea2 0x80c1b98bc11a7e))) (q (q (w 0x15843428ebf0daa 0x14e42c1828b0c0e 0x6fc4174227904a 0xc40af8575044e) (w 0x10d20afc5d7104a 0xc5c116823307ee 0x2ba46f386110666 0x208c23683df132e)) (q (w 0x1c4018881f1052 0x131c07c83c8837f 0xa43e8882f1ea2 0x175c0af882d037e) (w 0xdc4108031103e 0x57e05288011062 0xf3c46a846f1195 0x160420c83331776)))))) (q (q (q (q (q (w 0x14e4352881b1052 0x89e28088211002 0xf3c30785d311a9 0x66432a855c845f) (w 0x184419983150b4e 0x56c117835f179e 0x89c0c68a03036e 0x1f4426380f9025e)) (q (w 0x20a40df8f510a02 0x200403885391036 0x207c41281270956 0x2eea113c8210062) (w 0x113c2e983330c12 0x200440d882911aa 0x207c09384ab0d56 0x89c2ef88210062))) (q (q (w 0x20c401b80a502be 0x314514422f8a02 0x13a4097810f0602 0x206c3e8822f01f2) (w 0x89c2ef81270956 0x57c348882d1002 0xdc4108031103e 0xfda087c0a51062)) (q (w 0x12844cb89c30666 0x2004087882308da 0xdc4108031103e 0x43e41680a51062) (w 0x142c6d6873d0925 0xc742c083f7031a 0x265c57485df0666 0x208c23681bf07be)))) (q (q (q (w 0x20b4087882f0052 0x14e4352881b1052 0x20940af880100e2 0xdc4108031103e) (w 0x6ca087c0a51062 0x5bc417873d0f06 0x7c418b831d0daa 0x6e45dd835d02b6)) (q (w 0x15dc0c68333036e 0x43c30385830af2 0x209429c815f00e2 0x207c352881b1052) (w 0x20c401b88210062 0xf9a087c0a51002 0x42c0dc8507012a 0x13c41a180490096))) (q (q (w 0x1d743d487790f0e 0x26141d3877b0efe 0xc6c0388b3d18ce 0x20a43488b890d56) (w 0x207c03085611036 0x25da025c8210062 0x1de46d983430a36 0x2c743bd877f0f3e)) (q (w 0x208a04ac92d074e 0x1c44c280950052 0x12c41789870c66 0x2004087853d00c2) (w 0xc440f8127014a 0x206c41480371042 0x31f201bc8310ac2 0x67414e404b8d0a))))) (q (q (q (q (w 0x1d40178df8812b 0x71c0e582470402 0x161402d8f6302ea 0x208a03ac19d1ae6) (w 0x17e4248825f18e2 0xccc40f84c3087a 0xdc1b0835f130e 0x25403a882d07c6)) (q (w 0x19a40ce853b0fa6 0x161c01b8dc10cd6 0xac3db8245038e 0x67402f8073005e) (w 0x67412281c4814b 0x1340528f68821f 0x20ba026c095021e 0x1b3434a83790b52))) (q (q (w 0x9a43ea80fb1042 0x5cc569882d1b82 0x674352804d02b6 0x1d4568882501d2) (w 0x1363e98037012a 0x28542fd84590e11 0x1994334826703da 0x1a943e9804d12c6)) (q (w 0xab404a819d006e 0x2f7c05e8550809b 0x1c4277882308d6 0x2a1c38086630d76) (w 0x20b42f687130486 0xdc35280610916 0x1d6366804d1002 0x114204ac5830855)))) (q (q (q (w 0x26140db83cf07ae 0x19c434a80711776 0x15e4199818d000a 0x1a9440d88291ad6) (w 0x20b429c8801006e 0x1d441286cd105e 0x1522052c04d1042 0x208c02b810f8e2a)) (q (w 0xd344cb800f000e 0x20b402688010666 0x1e3e98037012a 0x37bc3ea86bb13c5) (w 0x6dc0ad855b139e 0x1c0c9818d034e 0x1a9405285f900e2 0xdc04a85391002))) (q (q (w 0x2094245868b0fa6 0xa9a02bc04d00ea 0x1a943ea826901e2 0x3b7c0f382da814b) (w 0x3e00780370526 0x3c27a81410295 0x1edc2b885f9014a 0x2544168057096a)) (q (w 0x122c34587d3006e 0x1344008075104a 0x37bc6bd8ede801f 0x48474340a58d16) (w 0x19c42d386c70d92 0x1c546714127905e 0x157418a8ae91046 0x1aec4b880a5024e)))))))) (q (q (q (q (q (w 0x1f540ad89e30d52 0x6340d181a7036e 0x14e4352800f0b02 0x254366882d00e2) (w 0x122c34587d3006e 0x1344008075104a 0x1cac3578126801f 0x8b411987370aba)) (q (w 0x6dc5018dad02b6 0x20a42fc8581031a 0x1a2c417882d0a72 0x2094195801b00e2) (w 0x11ac3318a22814b 0x432093c437087a 0x49c05e802b140a 0x175c38a8a78824f))) (q (q (w 0x280c3098823031a 0xe54093822b003a 0x1c424585a7073a 0xac41fe8f6e803b) (w 0x63414b8a1512b2 0x15840ad817f036e 0x6bc41141278a72 0x7476f86bb1446)) (q (w 0x294093855d1a32 0x1a94414800f0656 0x1edc03885390d2a 0x1b34417882d096a) (w 0x1f4c01b80951042 0x1d4412848b0d16 0x208a007c04d1002 0x1c4cb83c10b42)))) (q (q (q (w 0x15c00783330ade 0x254416804d1002 0x1f4c01b8075104a 0x7b44b88958800f) (w 0x59426e8822801f 0x2094030882d00e2 0x27f200ec8010162 0x139c38a839f08aa)) (q (w 0xccc4cb8bbb1046 0x200401b8007105a 0x3e41cf4057809a 0x1c030c4e70e2a) (w 0x13ec7234075806e 0x7402b807508da 0x760268037000e 0x13623285750e11))) (q (q (w 0x13ec01b82430039 0x1b92003c007006e 0x8c4563401d8cae 0x24244858820806f) (w 0x85c2b640578666 0x1a844a540758426 0x142c1c486c6812b 0x128c40f40a5894a)) (q (w 0xf84104851109ba 0x2c609b81410f6e 0x207c41784dd0d99 0x209a093c4a30952) (w 0x1d8a0a5c00705ca 0x4cc0448085069e 0x52c41084dd01f2 0x131c1f083df0f6e))))) (q (q (w 0x1c093850d0a22 0x2c609d80b10a02 0x49e05884751045 0x13bc28a825f0a59) (w 0x20ac220848b0e3a 0x2c44118007028a 0x2cca0a5c1271002 0x1b1c17e84570456)) (q (w 0x14b40498491058e 0xda0afc6ab0ce2 0x24045dd815f098e 0x20ac00286070672) (w 0x209c0a2814b1062 0x49c4008029105e 0x1c05888230e3a 0x6f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(3,15503622196),(6,119860593524869),(7,631423173033954123608208277666),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,9335178530961013309619),(20,2072801),(24,968391029953650740),(26,122060220809287),(27,132503231455284),(28,15504023733),(30,123706333732884),(32,999917328132284566),(37,9335178527112722612397),(38,5172633493308279950223075567788182),(39,16980287575),(41,70126184053331279255101492),(43,609136020865069685824557735988),(46,9408924972111030304974),(48,140203840512215),(50,26391030841351),(51,15089828501748629897236),(53,3557105681),(58,531481385576570927),(60,6789077428895793078366),(61,981902380739707084),(63,71334740884036637108084869),(64,1035947775090065607),(65,112162870763652),(69,32038674262801896899411984),(70,1966243),(71,1463717712080592900),(72,15436669071),(73,633893310382759229058416877628),(74,77077212030406159133065286),(75,69827377856572),(76,12080816263),(82,4612235521360111845453),(83,1751951388109856789),(85,287229897581282183179411701764),(86,1040449723772059783),(88,12080390196),(89,12684599381),(90,1085494519158989007),(91,69827377856597),(92,135252078379174),(93,10134233096),(97,445696197244027934280052695092),(98,2576175540340363560794296261558333),(99,522468140014780435),(107,140200080990231),(108,10773348932546904498180),(114,572019281996062790),(115,1026939476591943827),(121,8892344072205713907872),(128,74357166122547050916135062),(135,17114603739),(141,117659019157544),(146,609139043474784617235405987911),(149,139649050722388),(150,68727060791341),(152,455600322205733274272574136390),(158,9003056068993060733037),(164,19275956037725488262696618093675855876),(166,1071984270167023791),(167,9261364524271848161428),(168,1126035163149123747),(172,118208438992916),(180,55528894136325),(181,10773132750418941878276),(182,10773348923201055662084),(184,59380540940373),(190,8449626711987857039533),(192,77379554490089505471111188),(193,810742502202318980),(194,11953940565910712549380),(195,1026915284316102788),(196,6509740049),(197,53332622827552),(201,1044962122512515238),(202,1324114368627269638),(204,122060220809414),(207,73752592523266994365309061),(210,68726725247036),(212,1035923583082487942),(214,59380406329385),(215,8389533793),(222,9445840985400190247074),(224,8191282202070238806160),(228,8302003224200997142580),(234,572019281593229374),(235,8486502191235264528531),(236,1806001728584532012),(238,563000536660934676),(240,6375989316),(244,68725181480980),(245,15101255893),(246,102266259734690),(255,1130516766235164815),(257,76473450461726243993059496),(262,126458401448087),(271,631425288912419899384035377314),(274,1153061708849987803),(276,59380406648917),(284,33853833920188962826453008),(286,1085481869137510536),(287,9408884439714182652111),(289,140203907670238),(292,6788973838407111000151),(293,69825498677335),(297,77078245457959033133957282),(299,20771479616315401206964439781539463174),(305,1080995317645107374),(311,4612208498113348542484),(313,32988905898004),(317,9445872508951536042172),(318,218257487446025),(320,1107994921686712455),(321,117661972627496),(322,1769950940997263366),(323,846777897163456660),(325,1044962122311327879),(328,135252279730326),(330,9445746396616157954208),(332,139100771729555),(333,9076798001593164652711),(334,12349390998),(337,118209849376915),(338,572025880072405054),(341,80273342496881),(346,2353021977261412141442458062061574),(347,1026920227353051177),(349,954846144130785364),(351,131951194325124),(352,9076897086833086128283),(353,563017031214342189),(365,15503605895),(368,9445881522748866887853),(369,17047404663),(372,995342250450124820),(373,56630687965263),(374,70126184053331282006892596),(385,80273342496835),(386,123314603001751481291939888),(387,46732801286166),(388,67625804152854),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(400,1108013067185864867),(401,11953940565911115702276),(403,68175560081475),(406,8302030245798761267240),(407,125358017388676),(408,125358554259588),(416,56631157776391),(420,963850593599782997),(421,3556909064),(422,117661570228358),(423,126457663250566),(424,14647106643979600658450),(425,8892393620049025999012),(426,8389042212),(437,14429913266),(438,15053020595190753755202),(440,923326993851793540),(441,76473561187227784720392404),(442,1085498367919530129),(443,932334193106534532),(446,986377388634980484),(447,563003286044237904),(448,4612194980714175078420),(451,69827377602630),(457,9445746397715736666272),(460,1153060606586691772),(463,9445881515600565166230),(464,68726255362056),(471,69827377619015),(472,38387453479846891496267846),(474,76473561187228334476198056),(475,69826572378191),(477,14647165200672978731078),(478,19608405105157991860214200549266374700),(479,123159530176599),(482,110621361578704934185582662),(483,1148541614467752086),(492,17114710241),(493,508967237811183693),(494,20937612838342762561661904518285475858),(498,6778568709),(502,1139543212245262498),(508,1148557008704086178),(509,287234129043011769866664542228),(511,628947897750361596845895303334),(515,20771540473458916220834941044529774636),(516,14351972260597132320786),(522,135251877028009),(524,14429864102),(525,14966300769),(526,287234129043011769866664837126),(529,50583239688212),(530,21104030014092484674631916113218715694),(531,140204712976609),(532,896281204415586342),(533,1148550411701772450),(537,140202162405542),(539,990910679573102740),(540,92368640589844),(543,9445881522748330311893),(555,4132561611055247695909),(558,999917878962077846),(561,1112492474201464965),(569,4686036009553142407215),(570,16175079593),(571,53332421533776),(573,127558852305022),(575,139103590449315),(576,122106193763040056773656620),(578,139100369002659),(579,7383104139921932103032028166389780),(580,8560329705974331154566),(581,117661972725812),(582,139105066508434),(585,123314344747336099095494722),(587,123314603042287727302688800),(597,563013732679721037),(602,9003092097782495125521),(605,1139532216055480416),(606,37480722248663321169739820),(608,1008928926910283980),(623,2555860939762476901350322098241602),(630,9408942991457409310889),(632,906210496653208166023113195598),(635,4686022498754461556804),(638,531476439183843350),(639,17114833103),(642,981897982156013608),(650,17114734799),(651,2535588436701749242430575113371694),(656,12027736550504988786756),(657,69825498677327),(658,959370087072440467),(659,123708950888593),(660,828755251108651144),(667,213861857525859),(669,16443179174),(671,563009333828001883),(676,140754602959067),(679,68726724976693),(680,6509723656),(681,2617507847),(684,1062977070777794724),(687,1071984270166614182),(703,9408924972660920205478),(710,73752592523232903128834084),(711,77380144596697003048992809),(714,8389304373),(717,7181492294),(718,876630),(719,4612235521361185718349),(721,1076430138319487070),(722,633902378359595112352035946518),(725,69825901322327),(726,1157564203730337832),(729,8032148673972105493696688343695401),(732,13429734148748914294828),(733,13429788193594314162220),(734,1107986675549863944),(738,4686036006805168758850),(739,139103254085719),(744,4280059002999605207060),(745,68726725238869),(750,123706400538736),(755,13503521126143398363182),(756,13503584177088541343790),(760,33854018585804027250196524),(763,103366442426513),(767,9002826355171669590164),(768,1080995317645164718),(769,139652339761278),(770,596758434119235748101247860910),(773,8892344054611380027552),(774,9408965512753007091846),(780,563000534983155748),(781,55531511914532),(782,63775231475731),(786,29140346839060),(787,118210050703510),(788,4612140932571314167849),(789,8560329672983143260247),(795,522473088689184773),(798,572019281391935567),(807,463924643527933961),(812,1085495064887869604),(819,1148550411634614491),(822,130304812507261),(823,7584096350),(832,8855419053362740609158),(860,67793203943238076385706114490703642690),(864,121504424476732),(873,8275537589216073184806884866637890),(874,1139543212379906212),(875,563013731471810620),(876,1148557007630540963),(878,125358553464919),(879,554007632735428646),(880,9408924967162288111778),(881,522464290046124082),(883,56631157776406),(888,53332018831392),(889,69826371108926),(890,9408947495606255190178),(891,53332018872340),(892,77682892848727232232439986),(893,77077913376038260135559344),(894,8389042226),(895,9445881521099398504670),(898,140754603065566),(899,51133398310982),(901,1148557009375502524),(902,6509895700),(907,8449568153646822473861),(909,160632054682313879948590771059100867739692),(911,9408852906269715611783),(912,1751936540138848260),(913,32039855016569794759639046),(914,1769950938648330244),(915,1787965337157812228),(916,68727664713781),(917,1751958533056086060),(918,1823994134176776196),(919,1842008532686258180),(920,9445746394417134674080),(921,3252503),(922,3173137230899041058820),(924,3252517),(926,3350821),(928,3252519),(929,1026884493895966761),(931,3350823),(932,1769972931565568044),(934,1783483730447679532),(935,16107004001),(936,1819512527466643500),(937,1842030525603495980),(941,11252991316006586122306),(942,14352044320389790793794),(943,14499618272979467206722),(944,14794766178158820032578),(945,8265141262350884061334),(947,139103657705574),(949,572019281996005414),(951,3252549),(952,3318085),(953,19275956112012469938401830538656104468),(954,3187015),(957,14942340130748496445506),(958,69827377242133),(959,14610298737421724516418),(960,563013732343971899),(961,69827377635407),(962,3318111),(964,8389320789),(965,80273342496875),(968,756685010740740136),(969,1026900988382969956),(970,13429734148748914237484),(971,954843394345042004),(972,1134987379439861884),(973,1143994578694602878),(982,963850593599782998),(983,1035908187637710950),(984,1008886589873487968),(985,139645896450142),(988,756672912958324776),(994,563017030140862524),(995,563013732344258651),(998,123155436830816),(1004,127005942448278),(1005,68725651243059),(1009,127005942497415),(1011,531481385576685615),(1012,140202833838288),(1013,9445746396066469290144),(1015,55531042127925),(1016,279806488954918483400961171522),(1017,74357129229057795259891720),(1018,9408970012505484394658),(1019,9298172444576103121020),(1020,572025879535558743),(1022,14429913235),(1026,139648111247486),(1033,6510190624),(1038,486444288650321940),(1050,887268506998317097),(1052,454900949786730537),(1054,69825297104947),(1055,131949919002691),(1056,19275956037725488262696618095085256710),(1058,4612194980714644938793),(1059,8892362067359816794274),(1060,563017031214735420),(1061,1135008272308273276),(1065,77380144857964065217847501),(1073,531481387455733807),(1081,454910295165706260),(1088,508950742452011053),(1093,140754603131099),(1094,9408924972660920287408),(1099,62128917159968),(1104,572024229798355023),(1106,47831507435527),(1108,62128782958640),(1113,1098977826559000700),(1115,563000534983155732),(1116,17114833121),(1117,1130504673687797908),(1118,5704433672),(1119,35062759892945772688343046),(1120,51682885394454),(1121,968375087102476438),(1122,9408839395470833500310),(1123,69827377725500),(1124,63775701377074),(1126,4280131069390273093677),(1127,138549270642784),(1128,531485236082286662),(1129,1148557009576755388),(1130,262472306053458114634320543810),(1131,11342626855),(1132,140204712886453),(1133,140202833838296),(1134,37936372719621),(1135,140200082030742),(1136,1135023662652203101),(1137,572025880072536158),(1139,59380540940356),(1140,954843394345042007),(1141,6510256196),(1142,572025880072536126),(1143,1010196855158174857030407831584),(1144,55531041947701),(1145,1842018981268070406),(1146,69827176546366),(1147,118479084217761346229698566),(1149,88860401637201282181955607),(1150,262470492037476332793191841836),(1151,4686036008454100631597),(1152,56630687858729),(1154,4686036009553343733807),(1155,17114243207),(1156,1035926876180766772),(1157,9076811516241478590662),(1158,135252279476371),(1159,125358352932996),(1163,6510256169),(1164,522474188402360356),(1165,77380587593332631518183569),(1166,16980295843),(1167,572022030372397118),(1169,534854477731978009061391564837),(1170,572019281996005438),(1174,55531042119757),(1175,140202833264782),(1178,69827377766453),(1179,563012082607030332),(1180,846777896760828064),(1181,563013728652902436),(1184,32039670540121858879045636),(1185,2150190453584585897409895756611588),(1186,623995533130310267332200071364),(1188,9002970490152766119957),(1190,37783212016548400624795684),(1192,572010484829143110),(1195,486444291267928132),(1197,9076897086833690337467),(1198,454892702644117542),(1199,8389361717),(1200,69827377856604),(1201,127005942497449),(1202,53332018872373),(1204,140749300826173),(1205,62128917282848),(1207,9445818464106941382829),(1208,1148555905367113890),(1209,2150170653798176453410861072367660),(1211,55531511914578),(1213,522468140014272531),(1214,414377898519330836),(1215,123159866695891),(1217,53329065590801),(1218,4698177577),(1220,8892402627796626964589),(1221,11745435798),(1222,4612235521359776161861),(1223,5704515601),(1224,572025879736918108),(1225,283753167957860360),(1227,62128917102633),(1230,7584096323),(1231,563009333223923732),(1232,563009333827764284),(1233,10804690952),(1234,103915996954786),(1235,38388006990269789235880002),(1236,6789217039383924580437),(1237,8389402718),(1239,4280027468455894876180),(1241,572019281996038231),(1242,62127776047141),(1243,11275468809),(1244,3173137251242355195924),(1245,157908964979444054908306076806333705076780),(1246,224854356213806),(1247,101166882226237),(1248,6510329941),(1249,6510329948),(1251,122602056810528),(1252,9335065929424987127954),(1253,37783285817035493674246214),(1254,55528894357545),(1255,8560320698775009263749),(1258,633902378027481726860758532230),(1260,123616465476733269268643844),(1261,135252279476275),(1262,4949452701291341560523349159223346),(1263,55528894308390),(1264,9371909852130196578344),(1267,53332153114677),(1270,17114243222),(1274,66498890031566697129222185),(1276,9002984003701568995476),(1278,633893310382795268849612234804),(1280,9445818464106941358256),(1281,3221561382),(1283,531485236082139206),(1284,495452589698629654),(1285,9445561727587401859217),(1286,8855473082259450224692),(1287,7583875089),(1288,572024230469492830),(1289,68725181661204),(1293,9003024536098215329940),(1295,140204511600855),(1297,140204511772897),(1299,531485236082286630),(1301,73752887558569537844977832),(1302,55617266090229096805867612),(1303,1107989424330055842),(1304,314470321470415540720478142508),(1305,828732157337542743),(1308,4686027002355162865734),(1310,77380144799408473029337248),(1312,1842020080779714564),(1313,522450546083667988),(1314,1761443),(1315,563012082606833700),(1316,69822255232231323395088406),(1317,62126970511368),(1318,62126970707985),(1319,9445881510100255178912),(1320,4686022498755535159343),(1321,127005942497455),(1323,56631627538470),(1325,563012082606710825),(1326,69827377741886),(1327,140200082030758),(1328,522450545680744467),(1329,846777897162416149),(1331,16913170549),(1333,8855473099851636269140),(1334,56630687973398),(1335,1067416890140016708),(1338,572025879736934494),(1340,9445881514501657378982),(1341,140204712829091),(1343,8892371100950437871782),(1344,9076626842265591234710),(1345,1153054007906025632),(1346,62129655119889),(1349,55531041890345),(1350,531485236082171942),(1351,8449437547608159715461),(1354,11953940565911384195142),(1355,127005942522006),(1356,103912372674645),(1359,572019282331623472),(1361,999900284091367574),(1365,1148550411634221218),(1366,8855391997672062066729),(1367,140752589357232),(1368,139104395632809),(1369,4686004481607575724070),(1370,1139534415213011092),(1371,9408970012501860516002),(1372,139100905914530),(1373,1153061708850118835),(1375,77380661402831873436385442),(1376,9261364533069014925476),(1379,56631157776466),(1380,32040297616812779986280454),(1381,309519165997544756919495245870),(1382,62129789829217),(1383,16913301621),(1389,62125158727697),(1390,454896551270432809),(1393,9002857885867424759941),(1394,563009333827960868),(1396,62128917086216),(1400,633901773084911518939671339176),(1401,91820294275113),(1402,102266460979345),(1403,4353940564784772931625),(1404,2751725588),(1406,572007736318550042),(1410,7584178224),(1411,1148553160883462366),(1413,1148550411231920273),(1416,2150158270771006118243477641109550),(1417,135252481081510),(1418,307042076661112988414421516332),(1419,522468140417458196),(1421,1761461),(1422,522470889196527684),(1423,69825498669088),(1425,17114833111),(1427,134153036538020),(1428,9445579744734690410641),(1432,1819512527668027438),(1433,3221561380),(1434,63778050498645),(1436,4169419068205819101221),(1437,572024230804594735),(1440,17114833118),(1443,103366241157280),(1444,16510263446),(1446,2751725590),(1448,62129789599789),(1449,138553766846531),(1451,138546250604604),(1452,572025879736918076),(1453,9408979023553701060770),(1456,68727262240860),(1457,563013731270230075),(1458,68727262117947),(1459,1148555359906676951),(1460,572022030170726447),(1461,1148557009576886460),(1462,5192893616968061177324143782051902),(1463,9999482888),(1465,307042983687519092713074475052),(1466,140203907317905),(1468,2271892347914856037619194541916176),(1470,548905),(1471,63778855886884),(1472,1148557009375445207),(1473,1148550411030274210),(1474,1135025313731870844),(1476,68726255427661),(1478,531481387455406087),(1479,9076798001594171441302),(1481,59380540940324),(1482,531481387455995983),(1483,16980025492),(1484,1135029716073300092),(1487,2751774756),(1489,16980025508),(1490,262470492037476332790708486148),(1495,141295700902000),(1499,9003002018100078477460),(1500,2751725573),(1501,5369282601),(1504,108312969494662),(1505,6510116881),(1509,140750106304688),(1511,5369266217),(1512,14429888662),(1513,76170185763930494244798588),(1518,572022031244574779),(1521,279806488991775929553597423620),(1523,17114243095),(1525,2271899778577775274351287710793772),(1526,2271899778577775274351287710793789),(1531,981902380337037398),(1532,91811972677640),(1537,140753663131793),(1539,463926291520200745),(1542,53332488609824),(1546,5192925804921273132636621099106478),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1549,1004420928631717972),(1550,140202162454706),(1552,1153022671824634001),(1553,132503634845858),(1560,7859209291242790887558),(1563,69823657410009289765077124),(1567,15089670863666976956420),(1568,68726255534157),(1571,531481387455881295),(1572,7248584771),(1574,10847149425138585632807),(1575,7674638256168252850309),(1577,722992045518114597826852093956),(1578,131407076188294),(1581,12349390871),(1584,1139543209225240736),(1585,563012082606972988),(1586,55531042029576),(1588,140204713099502),(1589,62128917299232),(1592,62128917282833),(1593,609136020532996765652402487430),(1594,531486885349703759),(1595,122606351818844),(1596,56630687957060),(1597,121506840191070),(1599,569503197641703222485436399654),(1600,62128917299217),(1601,140203907670241),(1603,572025878461734974),(1604,92369111253032),(1605,9076770979996407218326),(1606,7859128219301800099880),(1609,6778749013),(1610,1153061707843043503),(1616,2393586804932303177377161226502148),(1618,10810269458237556883522),(1620,17114833134),(1621,846778996876394641),(1623,9371761233342493351976),(1625,1035925232349929606),(1628,8389435477),(1631,55531511914516),(1632,69827377872958),(1633,522469789684899860),(1634,5704802357),(1637,6510256150),(1638,6510313552),(1639,3557031958),(1640,6509994006),(1641,1153061708514443439),(1645,2150170654704944627616123445100548),(1646,454892702778335252),(1648,5839020054),(1649,1153061708313141455),(1650,1153061708514468047),(1651,5839020053),(1653,8892344075504718577824),(1654,32988906012692),(1655,98966181159044),(1656,140754603065569),(1660,9335065929974743187604),(1664,72846340682231216505757705),(1669,14227628085),(1670,1130525566757953671),(1671,572025879736934462),(1678,140754602827983),(1681,65894242622850078675615876),(1685,4026966066),(1687,128108541542441),(1688,609136020754362200886062203014),(1690,1108005919353659542),(1691,140204712927447),(1694,55531042127892),(1695,9335137994716412084412),(1696,118209446723734),(1699,140204511707358),(1702,1044962114592628775),(1703,806208109000695828),(1705,1031425481885646996),(1711,10847144905045612494854),(1713,1144046262788145329),(1714,73753182904656193365115084),(1715,127005942497446),(1718,15053034108739421585474),(1723,572019282331172911),(1726,131957436235919),(1727,119859250946183),(1728,117110136447109),(1733,56627600588807),(1734,14026326024),(1736,64877025083411),(1737,6912925715),(1738,77379554490089514397761696),(1741,60480052543575),(1742,60480052568151),(1744,54432000286740),(1748,311992929976338370547801489474),(1750,88255274414892394825711620),(1751,8389402641),(1752,4353823459645763911687),(1755,563003286044188752),(1756,55528894365737),(1757,9408852905719624155286),(1758,11342758038),(1759,62127776063527),(1760,140203236147369),(1762,2515298598550835422096582739853378),(1765,69826371084375),(1766,2576128491667288936085707345477676),(1767,46733271195701),(1770,1022438075987951764),(1771,53332622811168),(1772,531481387455528967),(1773,722992045481018437799791198212),(1774,8412679160296561352741),(1775,138546250604636),(1777,19275834343267866352692088810019897350),(1778,32038674249289998237229062),(1779,62129789739056),(1780,1008926177124515936),(1781,262470492037476332790507159556),(1783,1031444175731146949),(1784,60480052510807),(1785,17047535735),(1787,140753394573472),(1789,4686022498755535536207),(1790,119687567288493311217205314),(1792,8117526774614708363397),(1797,436899746557763616),(1799,4026966052),(1805,252559716803036370987714134020),(1807,12148064406),(1809,1139534415213011077),(1811,4949452701291341420929356655272034),(1812,3394583752918373408805),(1813,4353927053984749895689),(1815,10804707336),(1816,490917101146767368),(1818,180241),(1820,572022030170824763),(1821,1148550411634647238),(1822,10773132750418941878293),(1823,522473088689348653),(1824,14429913254),(1826,2150190453584401461496005454520324),(1830,262473513614020486333089488900),(1832,140754603163873),(1834,46733808074805),(1835,279808000370424893023302664236),(1837,4612194981816908029993),(1839,508963389252026455),(1844,1108011964318466216),(1847,572019281593335895),(1848,279807395833728110513388732462),(1854,563013729055580196),(1856,463926292795170823),(1857,53331481591816),(1861,140754603188462),(1865,1148541614803255456),(1867,477416199010238508),(1872,307042076661112988413951754284),(1874,16510288035),(1876,29140078370836),(1878,140754603163870),(1879,47833319546887),(1883,382843355815747604),(1884,9003096605238333579460),(1888,1085491217402445984),(1889,828744797560012808),(1890,103366442352689),(1891,9224371956933029675195),(1892,12349390983),(1893,69827377356839),(1894,563013732343971891),(1895,68726725189692),(1896,1135026966690889852),(1900,1153021021751885984),(1901,125906699329705),(1902,141304357847136),(1905,9003096601389706879145),(1906,9445881516150320627874),(1907,1008905832266432608),(1911,1139537711398051893),(1915,572013783364001814),(1917,140200082030615),(1919,572019281996062807),(1920,631424986976148929156377477270),(1922,1112516666678870180),(1923,138548599619708),(1924,2535563671855448907461402672087084),(1925,277331515939669825596911108140),(1926,88859811332358983263518726),(1932,53331011706888),(1936,53329065574417),(1938,1153060605177118865),(1939,131403988983958),(1941,15503630505),(1945,140750106263721),(1957,9445818456959042052256),(1960,69827377872990),(1961,2147647505),(1962,68727664771132),(1963,16845684886),(1964,508967235126427693),(1965,4279883343371408932869),(1974,1153054008375943337),(1977,9076870067984973611171),(1982,135252279582870),(1983,14161477798),(1985,135251071516723),(1989,88859811116179601865359365),(1994,9335083949870810767524),(1998,10804961288),(1999,3557105696),(2000,6509994025),(2007,13221019689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755311 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x308c0dc818d0c4d 0x2a6417e41278456 0x3e44008071024e 0x20bc38e87d308ea) (w 0xc440f88230052 0x49e05880371042 0x51c0678f530f6d 0x208c093814b826e)) (q (w 0x2084018881f0162 0x32e44124127806e 0x20bc2c788011dc6 0x207a0afc71d0052) (w 0x3b942f9815f0392 0x139c32886610e0a 0x20840938831143e 0x208c3e9871d006e))) (q (q (w 0x119c4fe40378162 0x20045368bbb1042 0x297c15382ad01d2 0x159c2b68647031a) (w 0x3ab402b85d70cca 0xdc41686a10e0a 0x208c00388270d26 0x235c2c840578162)) (q (w 0x2824029856d01d2 0xc450688211212 0x1c4138693006e 0x15a018c0b11046) (w 0xc441884ef0e2a 0x208a018c0b11046 0xc440f80b10296 0x2d9420083bc80a7)))) (q (q (q (w 0x12bc5098da1025a 0x12ac349881b019e 0xf6441840578ce2 0x2c441185d7141a) (w 0x20ba093c007006e 0x2c4411802900ae 0xc440f8037105a 0x235202bc007104e)) (q (w 0x20c44638a750932 0xbfc17b8715058e 0x12ac002881b1052 0x8ac19b80530ce2) (w 0x20bc02b80c30c2a 0x207c05888230052 0x20b409388270062 0x22f2029c007006e))) (q (q (w 0x1c54277839f01d2 0x164403882ed1062 0x122c02982ad1002 0x2c44118031103e) (w 0x31a003c007006e 0x2ba2018c72d0806 0x133428540378206 0x1a41b0405387a6)) (q (w 0x18540fa808a80af 0x2504210408b8c22 0x30e13d8af08163 0x1a063c9a5000d) (w 0xe2c4c6412785be 0x13842758bf68297 0x17fc2928bd282bf 0xabc3fd868f134a))))) (q (q (q (q (w 0xabc6c0884a82cb 0x66c0b2416f809e 0x596027816f032e 0x22cc0ad8b9f102d) (w 0x387a0b7c68f031a 0x2b8c0b781739e0e 0xaa43fd868f134a 0x1474610416f84c2)) (q (w 0x10ec21e88850f92 0x41c01d813b0272 0x1a3c0b980df051a 0x68e13082a90ff6) (w 0xe341b6840514d9 0x3bdc6c589190e5e 0x228c4488acf1726 0x1c5c0b941a790a2))) (q (q (w 0x32c146815b034e 0x3a40d180bd017e 0x2e414e88af0cba 0x984154868f14be) (w 0x2fe403888168197 0x2f4a0b9c81702b6 0x5cc14641a381ba 0x1a3c13081a10346)) (q (w 0x294c44d80cb0552 0x984154881702de 0xec50d88848197 0x68c38b828d056e) (w 0x98434780fb170a 0x32c43b8bd110ee 0x89201dc8170552 0x29445f540cb8d3a)))) (q (q (q (w 0xa9437783b311fa 0x5ce1ef8db682df 0x13bc097851f1189 0x69e51c8a108347) (w 0x6ce43b800510cd 0x6fe027800510c9 0x10da0e4c4910c51 0x72e24886c5106a)) (q (w 0x1bf416984a90fb5 0x7c626789aa83cf 0x1a104c1bf1155 0x192c37e42258552) (w 0x3ec07a82be844f 0x8c62738ee4845f 0x21ba12fc2d3012d 0x216213fc6950d26))) (q (q (w 0x3544be42938b2a 0xb665418006852f 0xb96437800510bd 0x180a176cb83000d) (w 0x19b41ba42ef812e 0x2c6c00342f19806 0xc7e46e89428603 0x18c2195c54f11f9)) (q (w 0x1c642c185bf07da 0x10607c80408687 0xaa455882df0185 0x7e413940c38e32) (w 0xd96168809705bf 0xea1b4c9c71705 0xee43b81b302ca 0xbe47b68aab1965)))))) (q (q (q (q (q (w 0xde62e3886a82cb 0x378a035c06b0f79 0x321bdc2770182 0x138406543958652) (w 0x207405e81ca8197 0x27d20e5c16315ca 0x19c47741c98392 0xe9e5458890874b)) (q (w 0x253215bc2b7000d 0xcaa1d5c5a90cf2 0x17e4671432b8586 0x268449183aa877b) (w 0xc6c40343ab8b52 0xf260068d228783 0xf4600b80130d01 0x298a1e9c6b111a9))) (q (q (w 0x318c1378a47058e 0xf22137c31b0cfe 0x177c56543e18026 0xfde23e83d087cf) (w 0x10c625b84bf07a1 0x10d63da89b71e31 0x104620884f31d8d 0x1fac0798f4b0a09)) (q (w 0x24dc40a40f3828a 0x25fc22e4443901a 0x202402782828893 0x12a440b444b9646) (w 0xda4221444f8896 0x1a3c5718717058e 0x984154813b0f9e 0x2f4407a89070f22)))) (q (q (q (w 0x201a1b4c1e7000e 0x2f4407483691996 0x112c40b81e7000e 0x16544034369889e) (w 0x114657180068887 0x20545478a2d1019 0x27b45c18c8d1912 0x1c154890704c2)) (q (w 0x205c3c481e7100e 0x4ec286844b098e 0xda4404844f0f9e 0x1944331843a86d3) (w 0xda61b488188897 0xb1c0be8ab705f9 0x32e400381dd101a 0x131439480cf072e))) (q (q (w 0x198435486bb100e 0x1c0c40b84670922 0x34dc297852d0e0a 0x1c543e784e70d3e) (w 0x5f640c83691016 0x366c40685331289 0x184c40785910b52 0xcb4216842f077a)) (q (w 0x181c297852d0972 0x143dc86c3100e 0x202c277881883bb 0x25a4203442d86d2) (w 0xef40ee880f0456 0xcb42eb812d16ca 0x10b429687050922 0x201c40c87151006))))) (q (q (q (q (w 0x202400287b90ce2 0x5f61b4880b02fa 0x1ed44db81390fe5 0x222c331850507e2) (w 0x139c34f8a1f1a3a 0x202c38a80051012 0x5f41e5881906d2 0x56c6f78ac083bb)) (q (w 0x1c1aa85491d5a 0xbfc406868b0552 0x184411585a70b52 0x347438285d70c2a) (w 0x14641e588190e2a 0x119c40487b902fa 0x77440383691016 0x347419688da880f))) (q (q (w 0x5f41b4880b0e2a 0x20640ee8807080e 0x5f61b4880b028a 0x203c29683391b19) (w 0x13bc28a8243065a 0x205440c8715028a 0x202c233880902fa 0x53a0eec369136e)) (q (w 0xcb4585414f8ca2 0x202c38a81dd19ca 0x5f440a881906d2 0xda4405871501e6) (w 0x3ce0be88151032 0x75c29681170345 0x198c28283ef01f2 0x287c28a82431116)))) (q (q (q (w 0x77c34f8715028a 0x202427387cf0dc2 0x202c0798807000a 0x5f440a881906d2) (w 0x128c70583fa81e7 0x45e40880cf11d6 0x1bf20bec9ab0f71 0x39c44dd41a384b2)) (q (w 0x202c003891f02ce 0x204440180291746 0x177c2f086910ce6 0x23f20b3c15b01e6) (w 0x23fc23885470716 0x59c40b89910b52 0x178433988111006 0x59e07986eb0bbe))) (q (q (w 0x7762f08b690c29 0x150c2a281670c21 0x9744dc82790592 0x19dc066835b152a) (w 0x1fcc003833304fa 0x1dbc3538b1b0332 0x200c09d88971832 0x131c1ef84171022)) (q (w 0x1ba44f0840b099e 0x313c03b416781e6 0xd1c1dc8141013a 0x202196c2550122) (w 0x4cc04e84f307e6 0xd3c028805b0282 0x24421a8255065a 0x45c40340518666))))))) (q (q (q (q (q (q (w 0x159c0b384d10c6a 0x20609d85d9034e 0x278404ec00502f9 0x3cc02886e91012) (w 0x144040881480a3 0x3cc3488333101e 0x250447986f680a3 0x19bc26584d106da)) (q (w 0xd7c18b831d00c6 0x200c40883df06b6 0x2fb44b0408181e6 0x1aac25083870f8a) (w 0xed208bc4d10996 0x45c40b868506e6 0x2044401880d0b06 0x5f640a841701e6))) (q (q (w 0x18c1ea85030839 0x5f418d8c6506b6 0x19d4079881109a2 0x25045d28d3c82fb) (w 0xd6c03183cd07aa 0xc6c1f28c65163a 0x175c4c441a78cea 0xd0c40b8f5112c2)) (q (w 0x160c251850b0796 0x9540be81a7101a 0x20444018081102a 0x3cc02884350f9e) (w 0x32bc00340518666 0x4ec0b3850e8103 0x1e8c278416787be 0x5f61e685030ebe)))) (q (q (q (w 0x2afa0d3c0050f71 0x994003432d89f6 0xd0e3288ac084cb 0x212436982cb0901) (w 0xdb21a3c6ab0586 0x11cc2f084d30b3e 0xd1c0b68e7d0ea2 0x3ac520872d0e76)) (q (w 0xd1e35582c301da 0x11141ae802706a9 0x37321b4c06908e6 0xb9c52e8445070e) (w 0x95a0ecc1d90eca 0x764165878104b6 0x1a44161834706d2 0x3ac3558671076e))) (q (q (w 0x63463f41d981da 0x1a44154829d152e 0x764003425781e6 0x204440180e904ae) (w 0x2cec30a41d981e6 0x2d641bd42a98bc2 0xb0c33b82cb04b6 0x13c43043478d56)) (q (w 0x7e454f43699146 0x52c1eb836086e7 0xa26144800687e7 0x1a146c28d000d) (w 0xb7400342d785ae 0xa3e147800685bb 0x382143c287000d 0x37400340e184da))))) (q (q (q (q (w 0x37e06f800681bb 0x1a1fdc689000d 0x1a3400344078d1e 0xabe1578006883b) (w 0x1a0bbc177000d 0x5e4003426184c2 0x60e136818282f3 0x1a148c291000d)) (q (w 0x27b4003442d88c6 0x10d65478006885f 0x1a227ca2b000d 0x2f4400344539692) (w 0x11865cb800688b3 0x1a231cba3000d 0x2c9c00344719796 0x39e073800688fb))) (q (q (w 0x1a240cb47000d 0x354c003448b91b2 0x12be61880068933 0x1a25bce69000d) (w 0x26a400344bf9c02 0x136e51680068987 0x1a26ecee7000d 0x293c00344e1952e)) (q (w 0x13c6517800689d7 0x1a27acbe7000d 0x3b6400345039db6 0x146676080068a13) (w 0x80a28dc26d1ddd 0x3db4003420384da 0x121624280068a5f 0x1a298c5bd000d)))) (q (q (q (w 0x9b467745498c16 0x15be13689c88adb 0x1a0dec1bd000d 0x241c00345258a4a) (w 0x26613680988ae3 0x1a136c717000d 0x2e400340398072 0x15ee46180068173)) (q (w 0x1a2c0c8bb000d 0xec003458f9e56 0x5960b280068077 0x1a061c0c3000d) (w 0x282c00345a1908e 0x9be13780068b7b 0x26ba003c257000d 0x24ea00fc021003e))) (q (q (w 0x15542ac841d02b6 0x175611a81ba84af 0x6f4278816509d9 0x3704350857114be) (w 0x2352276c2610e2a 0x1aac37782a50766 0xa4e14981b28bd7 0xebe3c183af06bd)) (q (w 0x15620f4c0bd03d1 0xd7c329818d024a 0xc540ad85a70c2a 0x2a141f184b50372) (w 0x8d40378a4b0baa 0xcaa037c1ab0c0e 0x49635585d31bf6 0x9ca149c0290525)))))) (q (q (q (q (q (w 0x3c43d6432b82ba 0x8ac57940f781ee 0xbdc14e82891012 0x894130841d0a06) (w 0x131c4368aa3018e 0x21bc2ec8a75144e 0x180c14e84e1031a 0x6cc3f0842f05c6)) (q (w 0xa4c11281450052 0x17561638ece89c3 0x180c2ef88d50189 0x8ac511861305c6) (w 0x114421684810ca2 0x894130883710e2 0x2e242708501028a 0xa4c2d485d50ba6))) (q (q (w 0xb8e42c80290366 0xbec171871505dd 0x21642d485d501ee 0x138411280290366) (w 0x7a2171c1450526 0x10742288435058e 0x1384171886d01ee 0x21641498261044a)) (q (w 0x14620f4c0290366 0x5140f488750b2a 0x1f8442c80290366 0xa4e036834a83d3) (w 0x21e2171c3f50f7a 0x131c0af83750b46 0x1b240a3852d0b4e 0x18fc32287bd0922)))) (q (q (q (w 0x33437e8293116e 0xb4c338871d05c6 0x21e20afc02910ee 0x131c2eb8f511d26) (w 0x51c2d3852d06ea 0xa4c32287bd0d92 0xb4c338871d0dfa 0x12e41f7802910ee)) (q (w 0x57e0f4887502be 0x38d40ad80e91d85 0x98457c80bd051a 0xa32171c06d044a) (w 0x21b405e85351c4e 0x124407485a1020a 0x1974463898b032e 0x14bc0de82c7018e))) (q (q (w 0x13b42c7887910de 0x1ef403682e31012 0x14641128137028e 0x19c40af840704c2) (w 0x7a43f0802910ee 0x3d6a082c8750e3a 0x2cec588415f81a2 0x37ec30987c70566)) (q (w 0x167c4718cc1012e 0x6f635586710d22 0x2e3a171c63b0dbd 0x12c44b042ef8d3e) (w 0x1c9c6eb877e85f7 0x171a1bac0d101fa 0x7ac43b442d8052 0x219c270c885086b))))) (q (q (q (q (w 0xab42fb87be89db 0x280c30a880b07c6 0x300c14987be8b1f 0x11642c788830e32) (w 0x1f944358ab901f2 0x1ee22c7c4ed0052 0x964695459f9406 0x17dc44d82c712c6)) (q (w 0xf8c58a87c91dfe 0x372c30986150712 0xedc22082ad0076 0x163c21683270b3e) (w 0x16842ee859e8b43 0x10b62c7842d110a 0x36f41b580410535 0x13a407c86a7055a))) (q (q (w 0x10450188168083 0x10620b81b3110a 0x163e0148a031015 0x91417b8137131d) (w 0xab42fb8a810f7e 0x21ac55c86a701f2 0x142c780290fca 0x86410e842d0082)) (q (w 0x10610881d1042a 0xe20e8c039056d 0x1e3426b42158b2a 0x1c3c17042198ebe) (w 0x10b634185d085c3 0x36fa26bc15d1c61 0x3914564854b06b2 0x21c4021825b106e)))) (q (q (q (w 0x192433b82731c7e 0x20244ae816319ba 0x163c16985ba8b1f 0x2374021872f0f42) (w 0x97441b81bb12ba 0x152c1c682731c7e 0x19dc0b18cdd0c92 0x3cca021c809103a)) (q (w 0x21d20ddc2510e26 0x169c1a9458f896a 0x16861c785b88b3f 0x105c25081e910d5) (w 0x1c4c12082f88b47 0x153c0b185a08483 0x1fba2d0c1d31cfa 0x79c43b45bb9282))) (q (q (w 0x17422eac70b0ba3 0x17542e8c7e11572 0x4340d880428bab 0x17544368a27019a) (w 0x12dc2e882fd026e 0x175c2f6886f04fe 0x10e40486a10e26 0x6c635081e7096d)) (q (w 0x21dc0d881e703a1 0x2024350804318d2 0x95403584b68087 0x1a843f080431556) (w 0x21aa021c80910d6 0x4140218cd30836 0x3a2c43b88750e26 0x21d438980430bea)))))))) (q (q (q (q (q (q (q (w 0x2aec20a4043820a 0x6ec27885d10bea 0x414350886b0086 0x10e43a87130fc2) (w 0x1f84035c1450a91 0x21043248af68363 0xf820ddcea904ee 0xa020e8c40f081a)) (q (w 0x196c583428180b6 0x31605280c487c3 0x1162206c2250539 0x281c223440f845e) (w 0x105626685db067e 0x1d7a20dc039101d 0x1c40a4447892a 0x894136806b1912))) (q (q (w 0x2034003c7cf04c2 0x51416c44b79016 0x1c743e787b50526 0x238c2eb82f1099b) (w 0x26ac40580f30e3a 0x2052178c695034e 0x1ed42668e3503b2 0x13c63888ce4899b)) (q (w 0x894003844f1955 0x1f3c26682d3080e 0xb1c0f58809034e 0x113e4de86b8800f) (w 0x113c0ec84fd0849 0x200c0d3869501e6 0x113e19c83351022 0x133440a83f519d5)))) (q (q (q (w 0x113c26386d7084a 0x1b2c1c781450922 0x3cc00380970d56 0x204440181a70ce2) (w 0x113e0f58809066a 0x205438e88c905b1 0x2d6425b44fd8f9e 0x51415c84fd068e)) (q (w 0x69c33880f3000e 0x202419d88030a02 0x33408444fd83d6 0xaa425b83570a93) (w 0x1404239844516b2 0x1a5407980070d56 0x17460f58809034e 0x205438e83f50125))) (q (q (w 0x11cc26384cd0ba2 0x1c0a284fd089e 0x20240d3869501e6 0xfd4266409383d6) (w 0x1c7424884c70a5a 0x1b2c0a282f1089f 0x19c407986ab000e 0xbc60f58809034e)) (q (w 0x2d642268227096d 0x3cc003850103b2 0x7ac40481a70d2a 0x764178881483b3) (w 0xcec1a340938126 0x17840ec84b70ea2 0x1dec40a8b590b62 0x1bbc36b84d5089e))))) (q (q (q (q (w 0xe3c0a28093190e 0x1aac00380970d96 0x1a540d3867101e6 0x204428081eb1012) (w 0x133c04e40079006 0x24e003880b01e6 0x27600381e71015 0x305c48f821d1ea1)) (q (w 0x1e743cf8beb0e56 0x1a4436285b90a46 0x1ba404089aa834f 0x274003880b01e6) (w 0x20542d68c028103 0x3343da89b9058e 0x59c18088030526 0x20440b80931012))) (q (q (w 0x1e003880b0276 0x1a40318a610e69 0x19dc09d810d020e 0x17645664081819a) (w 0x1b944b281268127 0xa440580930b4e 0x201c50886a90c86 0x29d440b8685000e)) (q (w 0xf6067803c8127 0x201c27283e90a5a 0x27638e80070506 0x201c29680cf1345) (w 0x10e20b3c71d000e 0x1c8c32688f30152 0xcf42b1894106da 0xd841af831d062e)))) (q (q (q (w 0xfd428289b708de 0x200c40883cb07de 0x26da054c007100e 0x1c742968167028e) (w 0x27405484e902cf 0x205c35588e30bc6 0xa0c33a86970052 0x1c4038093102a)) (q (w 0xacc0fd81a68127 0x1f142508961014a 0x29633a86ab054a 0x201c04989c11015) (w 0x3d52049c0f3000e 0x2a647e8f090d5a 0x3ca0d3c0070885 0x373c05441d98dd2))) (q (q (w 0x1b1458b83e68153 0x177c09280a91c72 0x238c25583650bc2 0x2a606a86910cea) (w 0x2a4113c029102d 0x201c40188110072 0x76440c880f000e 0x202a054c093102a)) (q (w 0x2a640a80a90cde 0x2a42c186850769 0x292178c093101e 0x200c40880f30d22) (w 0x29600388070a7a 0x201c00284e91011 0x11540e0433b800e 0x238c2eb85770af2)))))) (q (q (q (q (q (w 0x1a44295852d07ea 0x1a8c29c80f30e3a 0x1440480b50676 0x205c30380a51016) (w 0x201c054858305e2 0x24e049880f000e 0x199c38888530a09 0x202405a85830bda)) (q (w 0x2d60038807000a 0x294405803d0125 0x2a430382f1102e 0x201a01ec007100e) (w 0x24e40b8007042a 0x37142d383831ac9 0x134440a83df0c22 0x200c07983b50996))) (q (q (w 0x1b0c003803d0a7a 0x24c29c85d70d0a 0x108c06d8038814b 0x1a142aa83150946) (w 0x1c40380930a72 0x10440a681ec8153 0x17342e585050d6e 0x2942bb83450152)) (q (w 0x1a8c29c87cf0126 0x6f42f081248127 0x1412052c691070e 0x17342e581ed12b6) (w 0x2a635185390f9e 0x8641d983cf0c21 0x205c2e984ab014a 0x205401c814d0152)))) (q (q (q (w 0x110401e88031022 0x24c00388070cea 0x14e42bb83450666 0x2062052c5a70d46) (w 0x16fc05a8817016e 0x1c40385a7014a 0x26ba052c0931016 0xc540ad803901aa)) (q (w 0x19d405285550aae 0x29629c8007100e 0x1a14054c595102d 0x201c05280b5883a) (w 0x2d440340a5800e 0x80c69f40b5800e 0xc540ad89ae816f 0x49606a85550aae))) (q (q (w 0x4942d387f10c21 0x200c40880d51986 0x205400388070cea 0xf40d38817016e) (w 0x24c40585390882 0xe405a80a50bae 0x19ac02881988127 0x14600388070832)) (q (w 0x202c02885730ec5 0x2a2028c4c7000e 0x1c40380390052 0x24c01e80f900a2) (w 0x24e3bb852080a3 0xc5c37880370845 0x2b345658dc5093e 0x200c1ef84cb09a2))))) (q (q (q (q (w 0x203c2ec8007100e 0x18440fa8748806f 0x13641eb878d0c2a 0x1104401881111aa) (w 0x19d459a40a58bb2 0x2a60038807007a 0x14f401e8037014a 0x12f201bc051101e)) (q (w 0x18440fa85a704ae 0x22a418a86490a66 0xd8c0f08b95079e 0x201c2c88675006e) (w 0x1a5c01e853d000e 0x14440785d90c0e 0xae43718300806f 0x201c33a8bdd0566))) (q (q (w 0x17644078697000e 0x36fc17140a5901e 0x1a5c1ef80b58552 0x2d205bc80f0bb2) (w 0x235205ac5d90d2e 0x2d41d483d70152 0x203c22088031022 0x1440528037016e)) (q (w 0xf541ad4037807a 0x36c21640a5862e 0x128c16381270153 0x1c40385ad04f6) (w 0x202a05bc037102a 0x2de05b81258052 0xd841d6831711a9 0x14144db846f06be)))) (q (q (q (w 0x59c1e583ef07ea 0x131c4018811013a 0xdc40a8441007a 0x2762808007100e) (w 0x22fc5f5811d0de1 0x45c4b0833d03f6 0x132c26884a10f8a 0x202a08bc6ab0cea)) (q (w 0x2dc40b8117013a 0x201c4018811006e 0x203c01e853d000e 0x84c171403780a2) (w 0x3ca01ec6971676 0x1c403811b006e 0x3c2c431880e806f 0x14f440886071d72))) (q (q (w 0x218c38d40518b4e 0x5bc02888150836 0x191c2008315062e 0xb541668a130846) (w 0x3cc34886ab1eaa 0x14f44018811133e 0x165420e80370922 0x201c0678007100e)) (q (w 0x3292028c227000e 0x9c0b68401062e 0xa5c20f8423013b 0x148c04e40b781aa) (w 0x10b40fb89650846 0x200c40880db12fa 0x202c01b84910a7a 0x2064003880700a2))))))) (q (q (q (q (q (q (w 0xc04404403783b2 0xdc0038807000a 0x1463af8092806f 0xdb40118271187d) (w 0x16dc30d8b1d0846 0x258446385230b6a 0x200c40888170942 0xdc40683c10cfe)) (q (w 0x1c82049c007100e 0x29439b8361008a 0x2dcc0b5809d925a 0x25dc0fd80230806) (w 0x2c744ab85230c36 0x38f42a640a58cfe 0x19fc2498b730e7a 0x29bc3724117893e))) (q (q (w 0x233208dc6a90c82 0x1e74243411d83f6 0x46c27b875d022e 0x2c743618491093e) (w 0xfec33f811d058e 0x45c0528422822f 0x38a430d40a58d86 0x2dcc32084f6822f)) (q (w 0x151a08dc54d0a96 0x190c32384f716e6 0x127c08d82710842 0x1b0c08e80a5022e) (w 0x314a052c67f163a 0x2dcc0118403013a 0x148c21189770a82 0x27633f8b1d12ae)))) (q (q (q (w 0x127c27b817d00a1 0x5c42a382290c82 0x45e33f8b1d0d22 0x46e22080070505) (w 0xdc4068cb9044d 0x27208ec007100e 0x186c65f81f901b6 0xf0404981170d86)) (q (w 0x47440584a301e6 0x1c40388031022 0x181c08d8037101a 0x205c1ef81248127) (w 0x200c01b880d134e 0x205407986911022 0x78431e409d8126 0x1a469e84ad1282))) (q (q (w 0x201c40880cf1926 0xd840228815000e 0x2034079809d06b6 0x20341e08093006e) (w 0x21a2003c007006e 0xde43c8005009e 0x1362049c00503d1 0x27637786f308f2)) (q (w 0xf8c56d8b3910b9 0x1eec55684b5149a 0x74421e40f390ca 0x1dfc5bc83ba822f) (w 0x178c26a83b08237 0x140c003411d8f06 0x6ec4a18dd8824b 0x192412d825d02c2))))) (q (q (q (q (w 0x53613b82730c7e 0x219a0b3c4a911c1 0x143de416b83ce 0x50417f41718f76) (w 0x2a442c417d95ea 0x10c30384ff0862 0x142a054c2c70922 0x1c14263850f023e)) (q (w 0x69e1ef86110bae 0x6442b485d71951 0x21c413b82b50c92 0x2ae410882c7106e) (w 0x1f841fc827f0ece 0x169c0d341bb8cee 0x6ec06d8859087e 0xa4435870f0152))) (q (q (w 0x13fc21840a98086 0x10c303868711a6 0x13045a041a78152 0x1a145b588d3073a) (w 0x6ac251897d1bba 0x69c42c80a910d6 0x69c42c80db0052 0x36e0e780068153)) (q (w 0x49c245839d16d5 0x5e400341a787f6 0x21945358de682f3 0x59c26d41bb90d2) (w 0x59e42d885d10ca 0x12a40d280530a2d 0x2a142d4887a80a7 0x13aa0e0c23500de)))) (q (q (q (w 0x4c20e7c7150a12 0x18ba098c5d90672 0x17b402e8aab0772 0x1762c187131c76) (w 0x89417c8a53018d 0x78627d824283b3 0x1760f087e500b9 0x28044468d1d1bd1)) (q (w 0x1c0435d87e51556 0x7d638985ed0d3a 0xd3453c818d13bd 0x19943f282db03b2) (w 0x1454003869d0e02 0x1c4c2f687e51556 0x161c0f0805d10f6 0xacc5ee405d83ea))) (q (q (w 0x13e42798de883b3 0x7d61d985f083c3 0x6620fbc04114a1 0x7e61e4800d061e) (w 0x22fc13e8b8d0211 0x31d420183170efe 0x368420f84231986 0xc32101c6930cea)) (q (w 0x3c341124213948a 0x1fb435c8d670e8e 0x1c44c28901066a 0x3abc34c815502ae) (w 0x1e2c1558475000e 0x1e4c1c183150606 0xc3410987ad064a 0x1fa43ff4157857e)))))) (q (q (q (q (q (w 0xc341cb839102ae 0x1c48087ae82af 0xc5415f85890b06 0xce40c987ec842b) (w 0xc5400389850666 0x1eb410a830d02aa 0x5545e086590426 0x1eb410a82bf061a)) (q (w 0x55c19781938426 0x55e10987ad11d2 0xafa109cc07056d 0xdbc60a421584a2) (w 0xafc10a832f121e 0x1ebc47385a703c6 0x1c643c98315061a 0x1c18687fb057e))) (q (q (w 0x1e4c18a87af0426 0x1ec43d683310db2 0x78e18687fb02ae 0x49c2c38839000d) (w 0x9541cc891b058e 0x2f0c00c83150e32 0xc5415f81e3065e 0x1fec0ab87b10f26)) (q (w 0x34041ae41e3861a 0xccc00c8985000e 0xc4c15f857d1786 0xc340aa8bc1062a) (w 0x8e210ac1570f62 0x153473e89cd03f6 0x2f0c0b188391666 0x8542c38007056e)))) (q (q (q (w 0x1e2c15582bf0d46 0x1e4c33987ad062a 0x8560ab87b103c6 0x160409d805f16dd) (w 0x101c15781510a52 0x102c1868bc103ce 0xcc435381570f62 0x1ec418a8bc30032)) (q (w 0x1ebc109800702ae 0x1ec418a81e3042a 0x5463d6879302ae 0xe6c5e1823d0031) (w 0x6ac197890f00ee 0x55c3d88315057e 0x1fb42c3848883c7 0x27c02f835d0672))) (q (q (w 0x94418683130282 0x243c15f81e3000e 0xc545e180190736 0x110419781570f62) (w 0x56200cc19302a2 0x121448e80cd0276 0x5463cc80290f62 0x13c15b8f9f000d)) (q (w 0x4ec003801908fe 0x5443ee80290f62 0x21cc15b41518f32 0x29447840cf819e) (w 0x1c24286910636 0xaac0a88005019e 0x11fc3c983030f16 0x1e6401487b10032))))) (q (q (q (q (w 0x1459187ac814b 0x33e3cc80a50ffe 0x1ffc0678a7b0fb9 0x7e2052c799014a) (w 0x10f4248850d098e 0xddc188801901c2 0x33e09d837106fa 0x1c15b83ed08e1)) (q (w 0xafc38c80a50a5e 0x1e6409380290f62 0x1ec434380a5019e 0x1e6402787ad0052) (w 0x5460028326819f 0x2920abc00506d1 0x9ac14c40a5802a 0x3de07c80f682b3))) (q (q (w 0xa6a0c9c4e903c1 0x19f473e41e18cbe 0x7e634c847283c7 0x75a05cc2610171) (w 0x1a6448241d78826 0x8567be8a808427 0xcb210cc7110461 0x19cc47f42278d3e)) (q (w 0x8c62cb8bea8453 0xf211ec69b0829 0x17841f3403d842e 0x13634e804c84af) (w 0x59208ec33f0239 0x34c00f415582aa 0x34e0e581c8803f 0x1a0b2c245000d)))) (q (q (q (w 0x8ec00341c9848e 0x8ee12780068397 0x1a122c251000d 0x161400342478b12) (w 0x9462c38006849f 0x1a135c2ad000d 0x1cc0034271855e 0x5de0bb800680e7)) (q (w 0x1a0cbc197000d 0x5d4003419d833a 0x5ee0bd800682eb 0x1a0e1c1c3000d) (w 0x71c003419b8336 0x7160e28006838f 0x6a2003c1cd000d 0x6ac0c341a98356))) (q (q (w 0x60e0d58182830f 0x16420e6c1ab0b25 0x6ac03b427b8356 0x6ae3488b6c80ef) (w 0xf72141c6070969 0x165c0b742978b32 0x3dc080819882df 0x14188830f0d4e)) (q (w 0xddc1be807b0f2e 0x1ee0528371019e 0x29616884d7012d 0x66426389ab0325) (w 0x1ec1b88311061e 0x10740bc855a81ef 0xa662ca807a8203 0x156c2aa82070305))))))))) (q (q (q (q (q (q (q (q (w 0x1e12280068537 0x1e6a156c19d0af9 0x1c4c15f424b8496 0x1ec3d884a90496) (w 0x92c07b87ac8497 0x252413940f782a6 0x19144ee41538c32 0x169c0d286c90922)) (q (w 0x1a2c0a9815b0aba 0x406123810082a7 0x15da0d2c6a50559 0xafc2f6847b061e) (w 0xa72125c79b0626 0x1ea156c19d04d6 0x13bc3cd42af83ce 0x124403d82d3118e))) (q (q (w 0xace00c80e1086e 0x12444638ead0f35 0x38421b844b05a6 0xafc03d871d0566) (w 0x9ac17f40e18032 0x9cc0b182450567 0x36e412242b9857e 0xae416382fd0456)) (q (w 0x18842ae42b9857e 0x914126829b0306 0x25c3f4879a85ab 0x156c2ae85a70c3e) (w 0xbf4163827302b6 0xae43c9868b05aa 0x1c7403d83130032 0xb560668145057e)))) (q (q (q (w 0x1b3c3c985a70685 0x19140ad82b91d5a 0x231c3cd86fd06aa 0x147428980cd05a6) (w 0x38416a84910a3e 0x38603d867d0032 0x1ec215cc68b0ab9 0x2302070c0e1055e)) (q (w 0x526676814901da 0x38607082990f2d 0xabe1a482998602 0x1a940d28321061d) (w 0xafc12882990626 0x10144ec87aa85ab 0x364c19c84df078a 0xdb45208e3485b7))) (q (q (w 0xb6c51985ab16f2 0x193c138835f188e 0xc0c19c8c4107ca 0x14d407082ab0f16) (w 0x1a5403d82d50f5e 0xb6a16ac2990f5a 0x310431b8bbb188e 0x92c3d785350672)) (q (w 0x1ec33882ab0606 0xb5414c87ad0d2a 0x92e3cd86a10f26 0x351a171c0bd0e19) (w 0x10ec22583111ee6 0x320c3d8846b05c6 0x6415f8d2f0bda 0x3841578797080e))))) (q (q (q (q (w 0x1a843c982d50532 0x114a125c24b0f36 0x1c4070810b01d2 0xa22171c6a505aa) (w 0x31c16c851901ee 0x4dc1128a531d4a 0x101c15f86a505c6 0x38413082af0f2e)) (q (w 0x16ac31b8dea81ef 0x3a046c9811d05c7 0xe8407b87af0a6a 0x1e2c181824b00e2) (w 0xa643d6807b0ce2 0xbea03dc79305aa 0x4dc16c40f78b6a 0x8943898ea50a62))) (q (q (w 0x4e41a8424b8d42 0x28cc2d5877f0236 0xbac112824b0f36 0x24046c9835f070a) (w 0xc0c01c87af0672 0x1c429e82ab0f16 0x38403d8101055e 0x1eb415f80190626)) (q (w 0x2bf42d940198532 0x40633a897a80f7 0xb40e182a30531 0x1e13580068387) (w 0x1f40e48073013d 0x226c55988aa80fb 0x22bc352818d0e3a 0x1fa4150829d02fa)))) (q (q (q (w 0x21dc34a87fb04d6 0x33c76882690972 0x1f404280891e0e 0x6cc0a181df0136) (w 0x44c271812e80fb 0x1c7403c88aa8227 0x9ac3ec82ff1136 0x4bc26384ef115e)) (q (w 0x44c03e81ed0222 0x1fec0398f070f32 0x27c04d8085010e 0x2403b40738286) (w 0x17040fb88aa8013 0x207475488910292 0x19dc0668ced0c8a 0x169c34a88511146))) (q (q (w 0x13bc16388af018e 0x1fec09782c5098e 0x101c147407d8a02 0x8b46bb88ae8223) (w 0x17043a688ab0fd2 0x229444880eb0e4e 0x33440e8ea90212 0x214445182bd0222)) (q (w 0x6cc25c82b110ee 0x33406341138b4e 0xb1403e80e90212 0xac03f814f0226) (w 0x33c00d802d005e 0x50c0d984b90012 0x99c02f808510ee 0x263fd808703da)))))) (q (q (q (q (q (w 0x138c08a86bf091d 0x240e88ed10966 0x21c0d987fb03da 0x82c03f40098112) (w 0x98425f811103a2 0x250c6d88e1a80fb 0x58c325825d04b6 0xb1c4488add13be)) (q (w 0x2144451820f0572 0x1fe0f781b310ee 0x224434585cf022d 0x1f403f85a7035a) (w 0xb4017802b1baa 0x21dc34a81b30036 0x2403b809f00be 0x224042809f00e6))) (q (q (w 0x2243fb81430136 0x260d981430136 0xbe200dcfa11109 0x9ac52f402d84e2) (w 0xc942ac4073833a 0x16c3ec40778b82 0x16e0d2826b069a 0x1f638287f50e05)) (q (w 0xe8c10280330305 0x233c14a40338aba 0x146c3b3407f8a02 0x316c52440898882) (w 0x5ec0e3409b833a 0x33e2d480d2813f 0x34e0cd80fb0539 0x97472280471c35)))) (q (q (q (w 0x58c66e81690212 0x334088c9df00e2 0x21fc41d8b330466 0x422089c1631106) (w 0x322a022c0450092 0x5ec4e7411598e6 0x4562058114822f 0x12620a1c5c71109)) (q (w 0xb2c521414982f2 0x5ee3508b12829f 0x25ca0becd9304f9 0x1bbc46888e310c6) (w 0x1aac34b85351462 0x6b626783408307 0x3e0a0e4cb2306f1 0x85c50141d181d2))) (q (q (w 0x15ac2b480451082 0xa9c135818d02ba 0x9cc12c864911be 0x21f443f883b04ee) (w 0x1a7c0aec0cd00ba 0x1a4c33880f9058e 0x65a0f7c05d10fa 0x2e409b80e9169a)) (q (w 0x7bc16c842f018e 0x7be442869f0fca 0x9842b88155053d 0x1640d44155844a) (w 0x308c126817b042a 0x16617c8241048a 0x1f940d481db044d 0x74437e417b80ba))))) (q (q (q (q (w 0x164135817b199e 0x1f9402e869f02aa 0xbf4126822682f7 0x5720e8c7e5026e) (w 0x21f4349867105a6 0x7440bd80fb00ba 0x221434f81ef02aa 0x31c0cb80b882bb)) (q (w 0x16613580588173 0x5ee1a782ef0ec5 0x33407489db19d9 0xa4c3e541d199a2) (w 0x139c38f8d3083df 0xbac16d42058d3e 0x193c62083e506be 0x87a105c5350672))) (q (q (w 0x83e2f686fb12de 0x16f210bc3a710cd 0xca41a1421f828e 0x8120bfc5cf02fe) (w 0x119c48587050786 0x67a102c4e70816 0x25142ad829b0972 0x67e34586610cc6)) (q (w 0x32e1de80cb07a1 0x1a7403986651445 0x4c0068018844f 0x4e1f4800d802e) (w 0x38200bc0e90b49 0x36ea119c00b0022 0x5fc07080fb0502 0x8642e486051a5e)))) (q (q (q (w 0x75c33186650466 0x1a842738a1f19a6 0x43c278800d07de 0x18b42e08d2e82ff) (w 0x31c61185f51402 0x55475282d70172 0x8ca0aac6a1044a 0x28f400641d7802a)) (q (w 0x514119c7310fd6 0x51c17f424188ce 0x8ce233823284d3 0x192c202815f1941) (w 0x273c041415f958e 0x242c1853900ee 0x1f24448815b07ea 0xa4c754811104e6))) (q (q (w 0x214417e82c7019a 0x1312004c2331146 0x5d42ab40778906 0x80410380da8107) (w 0x5d60bb828c81b7 0x19ac1e1828102f5 0x13ec22f8d4708ba 0x3ec2bd417b8d42)) (q (w 0x2202100c2710336 0x315422d420783e6 0x1c0c38286631a1a 0x222c00642338d3e) (w 0x3d5a147c71109e2 0x3e472889d50336 0x379214ac4e70e22 0x19940bd42998436))))))) (q (q (q (q (q (q (w 0x11b4135836b01f2 0xaae5918884854f 0x182101c20302e5 0x80a14ac2a7052a) (w 0x5c2101c8710b46 0x6cc3878f250526 0x75c13580d50406 0x1443a886f198a)) (q (w 0xa54002886b052a 0x181c002804282e3 0x5c614a81710407 0x25ac11b81030c49) (w 0x37f4182838b00ea 0x18c264872f0eb2 0x397c6c8806d02fa 0x8f463c835f0042))) (q (q (w 0x216c419886107be 0xb1c0e840218672 0x1c4c350826b00b2 0x216442d802110ca) (w 0xa5413f817110be 0x25c400b402183ae 0xbfc0b281cb042a 0x75c13581450d42)) (q (w 0xb940f483390e2a 0xea00bc2950042 0x289c13785d71952 0x297c092818d10da) (w 0x9c435082610172 0x1443a886f000a 0x5c14a827f011a 0x2172010c2950406)))) (q (q (q (w 0x297c092818d14ae 0x9c435082610172 0x8442f88590fba 0x6ca00bc017052a) (w 0x4415740218b2a 0x221202cc0150016 0xb1c6a740758b2a 0x9dc06b8106811b)) (q (w 0x1643ee40d78cee 0x6742af843280b3 0x320b8c2510bda 0x1984107823f07de) (w 0x199c38884e70dfe 0x9ac0ce8e4082fb 0x3a0ebc01703a3 0x14ec7bf866905c2))) (q (q (w 0x9ac0ce8073192a 0x1640d9800f8e1e 0x75e2ca81d7002e 0x9c4101c19d1acd) (w 0x5c0eb820f84c2 0x83e107801683af 0x5c02c800f02d5 0x22e40eb885b03ae)) (q (w 0x9ac0d18a5e801f 0x5c0ce800f10ce 0x351a007c20f03ae 0x98c0f040179e4e) (w 0x75e14e88df16ce 0x75a032c19100c9 0x2c8c0544017802e 0x2e620c8c00f000a))))) (q (q (q (q (w 0x5a0b9c4c702e6 0x198c46240178cca 0x5cc23680f902f6 0x64401081910dd2) (w 0x326064810082e7 0x6440b985951155 0x4040e480748203 0xe7c074830680eb)) (q (w 0x3c03a871509ce 0x5ce11181a88203 0x40403a88b90041 0xb2c35787c480eb) (w 0xa74335804c8203 0x1c242ba8418809b 0x117422f86630cd6 0x13ec34e846d01f2))) (q (q (w 0x13203ac06100ea 0x13660e80f90cca 0x3c00280750151 0xc04010c0750042) (w 0x18540e68d4c80eb 0xf8c0378a031776 0x3a4665406f846a 0x84002886b085e)) (q (w 0x8603a809300ea 0x843748c1b1681 0xc04010885b02d6 0xb1c15a406180c2) (w 0x1eec0a080cd05fa 0x32041a082110442 0x13fc38784c70c02 0x146c0448b411952)))) (q (q (q (w 0x216c33b883310c2 0x3c432806110b2 0x8442d816b0042 0x69c1fb848a80eb) (w 0x219c03a8b4109fe 0xb1c02940938042 0x14e41982111272 0x2a605e813b0749)) (q (w 0x894361849902cd 0x14c06382f682cf 0x56c0da822b0282 0x260c3dd80a902ce) (w 0x89414f80e9031a 0x1643508261085e 0x216c03a80930ce2 0x20cc432806110b2))) (q (q (w 0x14e010800f10c2 0x1d601088671172 0x1b0202ac05502e5 0x1847568d950d52) (w 0x186029871500ea 0x18435e82c71651 0x14c38a80591d5a 0x288c0a2865101e6)) (q (w 0x8402986a109de 0x2fc1a84021801e 0x10c48b82aa80a7 0x84303800f000a) (w 0xb6203ac59500c3 0x16438982ed18ee 0x18425080750042 0x140ae886a80eb)))))) (q (q (q (q (q (w 0x18436180750e26 0x1c4c0ae40618042 0x24e126817e80eb 0x1c44007805905da) (w 0x1c142f684e70042 0x1a7c02c84e7157e 0x8430380430e22 0x1b1a030c061000a)) (q (w 0x2d8a054cf5503f6 0x3c843dd40bf8596 0x1645ad8b75019a 0x184007802102d6) (w 0xb64094842e81e7 0x16435080f305da 0x18442d80210e26 0x554049821881e7))) (q (q (w 0x13c4006871307de 0x4dc7cf4093821e 0xbac0af84c70726 0x216423483391776) (w 0xe0c1f781550126 0x1a4c08784f1001a 0x20cc430805910be 0x299c00780210e26)) (q (w 0x320c03080f30052 0x62007c0f30042 0x2e00a800b0022 0x4634f80170541) (w 0x3d4a00ac26b01f2 0x9f41ae4017827e 0x54135804c80b3 0xd3c6bf8134802b)))) (q (q (q (w 0x2e12026c091041a 0x94c1f08f57022e 0x2e040f285f5032e 0x159a030c00b048e) (w 0x99c2eb86f90a66 0x1844b881ed0e12 0x54205869f1dca 0x2c007868b0d26)) (q (w 0x1842e1808280c3 0x14d4448868b048e 0x226c34980950a66 0x66419980151702) (w 0x186007840b01f2 0x182041c6930129 0x545c0807503ce 0x5d2030c01502e2))) (q (q (w 0xa4407a801901be 0x101c13082710402 0x18634f800f00c2 0x814005825102f9) (w 0x1a7c00a80610e22 0xd44cb4015801e 0xd600a800f0816 0xd601a8b411155)) (q (w 0xd601a8b411109 0xd2030c53902a5 0x313c14d407583ce 0x20c1e583150a66) (w 0xbcc17a8bbb130a 0xe7c00883330122 0x9ec205869f08ca 0x3e4007868b002a))))) (q (q (q (q (w 0x396c0e0887b0f7e 0x220c01a869f10fa 0x21ea008c075002a 0xc54169884500c2) (w 0x1a7c2328333130a 0x3c01a86770816 0x4403a80151106 0x2f44d1401181f2)) (q (w 0x77c0268198806b 0x3ab435d869f0dea 0x1c142f982430466 0x44205800b0e26) (w 0x154c39a4011801e 0x460088300809b 0x54030c0710a91 0x3c00883c701d2))) (q (q (w 0xccc7d789f880eb 0x1c7c03a84af080e 0x102c233869f1216 0x2c00a8011001e) (w 0x2434070401189f6 0x305c6354015845e 0x20e251886880eb 0x1d1c0728c4d144d)) (q (w 0x2d442538d6d162a 0x217c535803d159a 0x20c26884a30376 0x37cc1ef8c6b0a22) (w 0x22b4041896a8127 0x9f406c861c812b 0x134460c85bb0e72 0x2c200fc063003e)))) (q (q (q (w 0x2c628783cd06b2 0x132c25482ad0125 0x3a44ce8c6b12d6 0x4404a80cd020e) (w 0x213425180aa8127 0x1a4031809310ca 0x11040668107021a 0x167400f40938cee)) (q (w 0x331433b84411372 0x7e06a810d0de2 0x1a4400f87b30161 0x20c60688be803f) (w 0x18c378801f114e 0x44066810d00d2 0x9ac792401f8cee 0x219c14987bb0e32))) (q (q (w 0x4400f8869126a 0x373a00fc00b0126 0x65c55c40839c72 0x7e09d801e8127) (w 0x13da04ac2591a81 0x58411887710646 0x16840f18add0f3e 0x74c12d854f0596)) (q (w 0x2ae24a84a50d56 0x45200ec6650039 0x3204cc56d0132 0xcaa058c3eb07e2) (w 0x9ac06940d985a2 0x386013832281a7 0x65c0f68ab90095 0xdac14e866504ce)))))))) (q (q (q (q (q (q (w 0x396005826b01f2 0x36c015802f176d 0x162c55c8215003a 0xa7400a819d032e) (w 0x1a1c07c836b01a6 0x27a00ac00b0d4e 0x15e41a280191ac6 0x6740d2828b0546)) (q (w 0x15a00ec6a70a72 0x93c00e402b863a 0x9ac0728014803b 0xa7404982f8802b) (w 0xbe005826b01f2 0x66433580551a81 0x2c0f640558122 0x24e00580c680af))) (q (q (w 0x318204fc00b1571 0x2c65540c78016 0x36e0058c3681a7 0x3c92072c00b0a31) (w 0x2c21540f38016 0x45600583ec81eb 0x73a035c00b00d5 0x2c10f41178016)) (q (w 0x2e600580b88253 0x9a2005c00b00f9 0x154099407d8e3a 0x6e209ac0f900ab) (w 0x3a5a01ec18f007a 0x21f20a9c925031e 0x38402c415583d6 0x1dbc37e835504ba)))) (q (q (q (w 0x16a02cc4b10efe 0xffc2bc81db0bfa 0x14e412786a5033a 0x29040b0835480b7) (w 0x12c41b6806180c2 0x53c173415d893a 0x7e46438ca101a2 0x5863b087650cfa)) (q (w 0x3a5a0b3c4450211 0x5ae2698c8703f2 0x5c6135819d038d 0x157c14086610c19) (w 0x5ce0ce857f0af2 0x7fa0b2c16500ad 0x3d5a0bace51077a 0x8b46bb417b8352))) (q (q (w 0x19c24b417d962a 0x5fe0cd8ec880cf 0x86c2b5418f8032 0x1d640980748323) (w 0x3ba0cdc1f31eb1 0x133c084835f008a 0x9dc12e883d04fa 0x1ccc1ef899d0cee)) (q (w 0x4fc11b830481df 0x30413e8e8315d2 0x247c0ea877b01de 0x1d4c3958e970eaa) (w 0x2674348874d0ea2 0x62411b861681df 0xf7c29087350a8a 0x4fe39287770eae))))) (q (q (q (q (w 0x133c44d826b0135 0x4fc1bd41a58112 0x30413a8023133a 0x102209fc67704ee) (w 0x1cdc29b864d08ee 0x1d6a0d3c67702da 0x185c326823708ee 0x62418c85450a86)) (q (w 0x18c574835f0092 0x3040d3899d027e 0x373c13a82770046 0xf7c07786b304b6) (w 0x1bb209fc6910cee 0x5820c4c5df09a2 0x39bc0d2837f094a 0x1acc0c4813f099e))) (q (q (w 0xf7c4ce869101de 0xdec1ed836c827f 0x30413a80230e5e 0x3a82011c67704ee) (w 0x8c0318ae90a8a 0x134432286ab04ea 0x7741548acd0996 0x19dc348813f0bc2)) (q (w 0x21b2060c3df133a 0x383a09fc86f00b6 0x3061ef80c1136a 0x26743a8813b00e9) (w 0x1a40138ae880eb 0x18c022835e8313 0x81c1648074808b 0x69e2f083df0182)))) (q (q (q (w 0xe3439b87750a41 0x1420d4cb1502da 0x6240d483db0a8a 0x132c268864504f2) (w 0x69403a81dd0552 0x2b341ef8207133a 0x14633b869103b2 0x1aac47682a91d2d)) (q (w 0x1a440d381d900a2 0x3341ef80c1040e 0x6940e8887480a3 0x1460288899126a) (w 0x7602d826b0039 0x21e2028c74f00a1 0x79c457851b03a2 0xd7a028c051113a))) (q (q (w 0x8a02dc33d00c6 0x96c50888a10996 0x2d4405a80ef0d66 0x8e1ef805b0bb2) (w 0x2d4401181d900e9 0x1a4c1ef85d9016a 0x542488ccc8047 0x190447a405b803e)) (q (w 0x2cc451885670fce 0x1dec16482cf06ae 0x4ec58f8081021a 0x16c1ea83cd019a) (w 0x24d451988ab10ea 0x1d3c349802304d6 0x124400a4023907e 0x7c456813b12d6)))))) (q (q (q (q (w 0x79c4578037115e 0xde200ac0510046 0x1714442401f83a2 0x21fc00e887b003e) (w 0x5444188871076 0x78200ec01510fa 0xa74263818d0852 0x17641b580f900f2)) (q (w 0x9ac348813110d6 0x54443801d1106 0x3e42248198802b 0x7e7d08014803b) (w 0x12c5db80af0919 0x12ec04f8057062a 0xd141608087130a 0x7409781330666))) (q (q (w 0x102c34385390d46 0x63404a402386f2 0x3e540ad8279036e 0xde433b80230326) (w 0x1c4066810901d2 0xf3c3b940238a72 0xccc4c28bbb062e 0x2df433b84c7003a)) (q (w 0xde1bc85c710fe 0xf2c2e584910065 0xff45dd800d083e 0x117c1998345072a) (w 0x14e433b801d01b6 0x3a43518d350d0a 0x32200ec0710212 0xac42087350242)))) (q (q (q (w 0x1a4433b804503ba 0x1c406681091d52 0x3adc72a402b96fa 0x56c1744045819a) (w 0x11418a855d0066 0x64c2e5802b0796 0x11b442d8037003a 0x21ec29c80230d0a)) (q (w 0x171c43f80cd0226 0xde4351806f0f7e 0x3e7c09b888310fa 0x7c4438015110a) (w 0x131c0a9876a803b 0x4dc07482c900aa 0x2be47548109029a 0x15840388677019a))) (q (w 0xde400e8b7d10fe 0x221c4418015110a 0x8b44c9401d803e 0x53c24e816f1d2e) (w 0x33452d895f04be 0xfcc161869116fa 0x8e33b80710d56 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,712789),(3,1085495064686297128),(4,348491019297540922224630944810615450279977),(5,9445881518899704086700),(6,14631420108),(7,2089172),(8,2089175),(9,1085491219885859020),(10,1144046261780258856),(11,6509723665),(12,9798992004),(13,1135030259721609257),(14,1144046261780840501),(15,1144046261780619317),(16,17114726612),(17,4686036006805168365609),(20,2072801),(21,21103786607842453379590235815957307425),(22,1153024870511444008),(23,1153060607257608232),(24,122408019294984203946475524),(25,40546241087151246336802813209815195689),(26,10805747720),(28,15504023604),(29,138552827412532),(30,572013780679335944),(32,572025328839942191),(33,140202094755926),(34,46733808017441),(38,25994340267590236114141188),(39,16980287575),(41,14647106643979600658453),(44,20771337617173416294361297355723522101),(46,1148550411634606176),(48,15089999650081019961385),(50,56628070391815),(51,2292174757820886763914387108659220),(53,132506252148788),(55,9076879075176844959761),(57,140203236147240),(59,1135028616360984731),(61,539028372989374367974938920555675998560282),(62,1085491217603887249),(63,77380550627780293662736508),(65,4686004471161007071285),(68,139095066730549),(69,279807698249605407915045617680),(70,851278743648772116),(71,1463717712080592900),(72,15436669071),(73,12685000756),(75,69827377856572),(76,609136020532996767298314338357),(77,8523224494210546327592),(78,866596415248466007042478948414),(82,4686035973815725793288),(83,1751951388109856789),(84,563017031415988269),(85,1416267480898621013388671199240791561429491753),(86,1040449723772059783),(88,123709689569425),(89,12684599381),(90,572019281995890735),(91,19275956121915083521395141822543921192),(92,135252614217768),(93,10134233096),(95,563013731270221877),(97,139104395952180),(98,172884214058017039307111424589489932615741),(99,139104395657376),(101,9445881515601169227980),(103,65289853135177458309832745),(105,103366576767121),(107,9408668172912213360660),(108,562979093499682836),(110,117107988783156),(111,117107988668468),(112,11953940565911115702309),(114,132506251952180),(115,1026939476591665204),(121,140754468405393),(122,140203907678439),(123,69827377799245),(128,563003285439995957),(130,123709420339286),(135,17114603739),(136,32040260759357277876854804),(138,139104396026033),(139,1148544363917475892),(141,152464114680003253823547980636583344226320),(142,572025879065714767),(146,125906698272808),(147,16980090932),(148,1153045212014190644),(149,139649050722388),(150,68727060791341),(152,6788973841156561231959),(154,1035949974515613737),(158,9003056068993060733037),(159,76775644946510735240511528),(161,123153624596567),(164,1031425479670136872),(165,563017031415865413),(166,19276098113640913399459266240637640724),(167,563013729055580180),(168,8322211907),(170,1035946126090223712),(171,8322375767),(172,16980074643),(174,309517049787051110160851705897),(175,160632553142812298083006618920374390661161),(176,172884213976857683682211599937816358305845),(178,102266461077544),(179,427889798120898568),(180,55528894136325),(181,38388006936214497804107820),(182,10773348923201055662084),(184,1044962118955466792),(185,631423777865852867690968563752),(186,77380661335269078100738191),(187,90718635196456),(188,125905154768936),(189,9261301448584069169193),(190,172884047721931306059629119260305656217641),(191,12349136936),(192,77379554490089505471111188),(193,21104029996760417836154294109888528428),(194,11953940565910712549380),(195,1026915284114505769),(197,53332622827552),(199,101164868730920),(200,4353931557585518379055),(202,1324114368627269638),(203,11745419304),(205,62129789444141),(206,15503515688),(207,41875773346316711569888726388891361321),(209,12013510709),(213,633898146602546530435076145214),(214,572013784035155975),(215,8389533793),(216,8892344071104255148084),(217,138552828133500),(222,38388006967750141965844546),(223,139104327958615),(225,7932847639952155000872),(226,6789194543930004275240),(227,8560118009300832780328),(229,11879702568),(232,15503908904),(236,572022031244566587),(240,999917328065257639),(241,68723436593188),(243,8389402677),(244,123709421158486),(245,15101255893),(247,139647641436213),(248,69827377766487),(250,33854018585813373099032620),(251,38387970114798789575049263),(252,572025878461734959),(257,127005942497320),(260,131949717749847),(261,38085775508339036284182594),(265,572025878663061551),(267,9298185950421208965161),(274,1515572),(275,140203236532264),(276,572025878931587117),(280,277331515718263861816842534956),(284,33853833920188962826453008),(285,11879456808),(288,1153054010859249877),(290,16174686248),(291,132506789388328),(292,6788973838407111000151),(293,140203906203656),(296,132506789404712),(299,314474553079813667132507963450),(303,69827377856565),(304,1466420),(306,12013690932),(309,1515560),(310,8449568153646620778548),(312,12415565864),(313,32988905898004),(317,131957033582633),(318,218257487446025),(321,1099004210743418897),(322,1769950940997263366),(323,846777896022474804),(324,9002857885867223318580),(325,1044962122311327879),(326,9002839868169239298100),(327,1148553161084772556),(329,434193),(331,2555860942179922658157416654684178),(332,33551602465282556351012870),(334,12349390998),(338,572025880072405054),(342,15503376424),(345,140749300826152),(346,2353021977261412141442458062061574),(347,1026874047126208553),(349,954846144130785364),(353,563017031214342189),(365,2555860939762476887834575279505412),(366,12684992564),(367,490925348289355796),(369,11601962833832396123073629245213038496551306149894),(370,126458200227942),(373,56630687965263),(381,69827377856589),(384,1761332),(387,46732801286166),(388,67625804152854),(399,17614360203194986275473738957488185362),(421,3556909064),(425,8892393620049025999012),(434,572025875709927444),(437,14429913266),(438,15053020595190753755202),(441,4685981958108189401125),(442,144295842370696156140246871918623695454214),(444,139103255052384),(448,4612194980714175078420),(451,69827377602630),(464,68726255362056),(469,65289853238766847614820412),(471,69827377618952),(475,69826572378191),(478,1153061707843379407),(479,123159530176599),(489,2576170584953502769928000296812610),(492,17114710241),(498,6778568709),(509,16980549684),(515,16443416628),(518,11141300276),(519,131955824820276),(526,16443547700),(530,21104030014092484674631916113218715694),(531,140204712976609),(535,17113989172),(538,1135030815450693718),(547,973058653721318497155226894402),(552,9002857885867223064628),(553,16510009396),(555,4132561611055247695909),(556,14429634612),(560,16979755060),(561,16979886132),(568,140750106263604),(574,134153036398644),(576,103365905481780),(609,6788964824610383765556),(621,55616048501530842670792756),(622,1008887688713732148),(624,1135024212408008790),(630,1134975282261442644),(634,17113186327),(650,17114734799),(658,959370087072161844),(659,123708950888593),(667,213861857525859),(671,563009333828001883),(679,68726724976693),(680,6509723656),(695,9335065929424986849333),(696,17113866292),(710,73752592523232903128834084),(711,73753330465089728425566225),(714,8389304373),(717,7181492294),(718,876630),(719,8892371100950303375469),(720,901258131811768876678404022313),(721,963839045975851093),(725,69825901322327),(738,4686036006805168758850),(755,13503521126143398363182),(756,13503584177088541343790),(757,21104030026471885288900696440482316350),(769,139652339761278),(786,29140346839060),(789,8560329672983143260247),(807,463924643527933961),(874,1139543212379906212),(878,125358553464919),(883,56631157776406),(894,8389042226),(899,51133398310982),(912,1751936540138848260),(915,1787965337157812228),(918,1823994134176776196),(919,1842008532686258180),(922,3173137230899041058820),(928,3252519),(929,1026884493895966761),(931,3350823),(934,1783483730447679532),(935,16107004001),(936,1819512527466643500),(942,14352044320389790793794),(947,139103657705574),(952,3318085),(953,19275956112012469938401830538656104468),(957,14942340130748496445506),(958,69827377242133),(959,14610298737421724516418),(960,563013732343971899),(962,3318111),(970,13429734148748914237484),(995,563013732344258651),(998,123155436830816),(1009,127005942497415),(1011,531481385576685615),(1020,572025879535558743),(1022,14429913235),(1026,139648111247486),(1033,6510190624),(1055,131949919002691),(1056,19275956037725488262696618095085256710),(1073,531481387455733807),(1106,47831507435527),(1108,62128782958640),(1116,17114833121),(1123,69827377725500),(1127,138549270642784),(1130,262472306053458114634320543810),(1134,37936372719621),(1147,118479084217761346229698566),(1149,88860401637201282181955607),(1150,262470492037476332793191841836),(1152,56630687858729),(1163,6510256169),(1170,572019281996005438),(1175,140202833264782),(1178,69827377766453),(1192,572010484829143110),(1199,8389361717),(1200,69827377856604),(1205,62128917282848),(1218,4698177577),(1225,283753167957860360),(1227,62128917102633),(1230,7584096323),(1237,8389402718),(1241,572019281996038231),(1244,3173137251242355195924),(1247,101166882226237),(1249,6510329948),(1253,37783285817035493674246214),(1254,55528894357545),(1260,123616465476733269268643844),(1267,53332153114677),(1281,3221561382),(1284,495452589698629654),(1287,7583875089),(1288,572024230469492830),(1297,140204511772897),(1304,314470321470415540720478142508),(1305,828732157337542743),(1320,4686022498755535159343),(1321,127005942497455),(1326,69827377741886),(1334,56630687973398),(1343,8892371100950437871782),(1350,531485236082171942),(1367,140752589357232),(1370,1139534415213011092),(1404,2751725588),(1410,7584178224),(1413,1148550411231920273),(1419,522468140417458196),(1423,69825498669088),(1432,1819512527668027438),(1433,3221561380),(1437,572024230804594735),(1440,17114833118),(1446,2751725590),(1449,138553766846531),(1451,138546250604604),(1452,572025879736918076),(1456,68727262240860),(1458,68727262117947),(1468,2271892347914856037619194541916176),(1470,548905),(1471,63778855886884),(1474,1135025313731870844),(1478,531481387455406087),(1495,141295700902000),(1500,2751725573),(1501,5369282601),(1511,5369266217),(1521,279806488991775929553597423620),(1547,122408425186410819356295234),(1572,7248584771),(1589,62128917299232),(1592,62128917282833),(1597,121506840191070),(1601,140203907670241),(1632,69827377872958),(1639,3557031958),(1640,6509994006),(1645,2150170654704944627616123445100548),(1648,5839020054),(1651,5839020053),(1654,32988906012692),(1656,140754603065569),(1660,9335065929974743187604),(1669,14227628085),(1671,572025879736934462),(1711,10847144905045612494854),(1715,127005942497446),(1726,131957436235919),(1737,6912925715),(1741,60480052543575),(1742,60480052568151),(1748,311992929976338370547801489474),(1750,88255274414892394825711620),(1751,8389402641),(1767,46733271195701),(1773,722992045481018437799791198212),(1775,138546250604636),(1778,32038674249289998237229062),(1783,1031444175731146949),(1784,60480052510807),(1787,140753394573472),(1789,4686022498755535536207),(1790,119687567288493311217205314),(1805,252559716803036370987714134020),(1809,1139534415213011077),(1813,4353927053984749895689),(1815,10804707336),(1818,180241),(1830,262473513614020486333089488900),(1835,279808000370424893023302664236),(1856,463926292795170823),(1867,477416199010238508),(1876,29140078370836),(1884,9003096605238333579460),(1890,103366442352689),(1892,12349390983),(1893,69827377356839),(1894,563013732343971891),(1902,141304357847136),(1917,140200082030615),(1920,631424986976148929156377477270),(1922,1112516666678870180),(1960,69827377872990),(1961,2147647505),(1989,88859811116179601865359365),(1998,10804961288),(2000,6509994025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755311 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xde116899314a1 0x221c43f80230039 0x5600a801f1106 0x3344086806917c5) (w 0x226a00ec99d019a 0x2d0443b401f8ece 0x4463584c7003a 0x7609d874f002a)) (q (w 0x7443a804f1155 0x79c00a80110042 0x22140d18072803b 0x21f400a801106f2) (w 0xf3c5dd404b803a 0x5744af4051866a 0x221441d887f00ab 0x21ac025805106f2))) (q (q (w 0x7444180150022 0x33416980d68097 0x441bc888504d6 0x192c77d8a6c80af) (w 0x1824364405b84b2 0x40c504830906be 0xb1c02d827701fa 0x19dc11d826b05ee)) (q (w 0x221419c8a0f0f7e 0x220c008886b06f2 0x540258057026e 0x127402c4057803a) (w 0x15c067805112be 0xde4442804b0672 0x220c43f883b10d6 0x11ac0108417003a)))) (q (q (q (w 0xa400ac0150022 0xa40e8889a803b 0xa443b404b802a 0x12e00a804b00af) (w 0x2eec01583ad0ee5 0x11418b8b7d0cee 0x23f2015c0d515f2 0x126c58b407382fa)) (q (w 0xf3c3b9808300e6 0x3aa402283170056 0x35457c86910cee 0x219c29e802b96fa) (w 0x22bc2808435042e 0x7400a859d0096 0x33416989b88097 0x2cec45488d480e7))) (q (q (w 0x17ac12b8e971ea2 0x257c0a785af093a 0x1a4433b80cd04be 0x1aac16180758d56) (w 0x14040e8815480f3 0x20dc2e2813e8103 0x1d2040c08110f2 0x20435582c31a16)) (q (w 0x1d602580150a02 0x1d4041c59510d1 0x1d600a804b0102 0x20a040c1eb0029) (w 0x1d402580810046 0x20401188788103 0x229a03ac04b00ea 0x1d4040c59704be))))) (q (q (q (q (w 0x2842b7404b8096 0x18c03484ed0e6a 0x14040668ccf021a 0xf4c4924075882e) (w 0x1040fb83cf07ae 0x219a020c693016a 0x379471540958052 0x3d4c2ec82c90116)) (q (w 0x43403186931372 0x25406a89b90336 0x1764280804100ea 0x18941b9827280eb) (w 0x2860cd80cd013f 0x20fc00a807500ad 0x1a9c04c40758096 0x102c2768cf91c46))) (q (q (w 0x266280841708ce 0x2be6e78e4d04e5 0x76405b83cf0115 0xc7418d80af0242) (w 0xa4c04c8095008a 0x176434985610cee 0x28406685010082 0x20fc00a80570bb2)) (q (w 0x27a020c0750096 0xa445740458336 0x10600a804100eb 0x1ca03cc83f00f1) (w 0x1ce280807910aa 0xa74150809103c1 0x1a9c13580f90266 0x1cc27481370ac2)))) (q (q (q (w 0x1404020807910f2 0x252020c04b002a 0x3aa404c81110056 0xae02b8b7d0a02) (w 0xaa022c5d90089 0x2ad404a402b8ac2 0x2f406a84ed00ae 0x5403a85010056)) (q (w 0x4d2015c0410096 0x4dc2b0807389d2 0x21e4066807595f2 0x54020802b0046) (w 0x21da011c59d0096 0xca015c011084e 0x37bc0588df70972 0x1c54087800b0196))) (q (q (w 0xce34585390d3a 0x1a2c2c787bd0a4e 0x42409b886d01d2 0x89c0388af90702) (w 0x13bc010802b0022 0x21bc0668023002a 0x21da015c0230022 0xaca020c0111172)) (q (w 0x1b43de804b8476 0x35f449780e90212 0x4438a814519e2 0xb4c0a640798ac2) (w 0x19dc020807901b2 0x4441b8871002a 0x8e066802b0046 0x1b416380d30f91)))))) (q (q (q (q (q (w 0x964133810919da 0x9ac1568d6701d2 0x224220801f033a 0x19140fb402b8046) (w 0x10633b8277056a 0x1b63a08f8b0e4d 0x48408c82c900f5 0x5440ab86950082)) (q (w 0x229408480eb00da 0xedc015807115f2 0x542808089115e 0x22ba020c02302a2) (w 0x1e62208603009e 0x7dc37781d91d2d 0x114324864119da 0x10403c85d91366))) (q (q (w 0x1a5400a850102ae 0x9f40b340418046 0x9743bf816100b2 0x25c5ac82770b5e) (w 0x1434a8677118e 0xd940b582d3076e 0x19dc0a7889d1086 0x99c0e58164808b)) (q (w 0x166135829f05ee 0x9ac02c808d053d 0x19dc352819d028a 0x162022c04500f7) (w 0x1a940ce8145058e 0x19dc022889516ae 0x2df402a40458d86 0x114040805580a2)))) (q (q (q (w 0xd943f38e96808b 0x16633b814f1a1e 0xb0c6cd88551cad 0x12c424e86450c92) (w 0x1a5402c86fd12be 0xce42cd8677029e 0x8c00a8041008a 0x11604781848083)) (q (w 0x82020c0cd0081 0x386a02cc4ef0066 0x164448816302d2 0x1f2407480eb0a4e) (w 0x22940378109026e 0x1a74015807115f2 0x13c2208015003e 0x8c0a880410042))) (q (q (w 0x233c38a804a8057 0x1f24010804f0a02 0x840278339141e 0x21c042817a80b3) (w 0x57c26381331e02 0x4dc35083d701d2 0x14457c8bbb0212 0x283c3e4805900e2)) (q (w 0x19dc01585610672 0x840278695002a 0x8c0a881570082 0xa4c3e1402b819a) (w 0x12a037c22700b3 0x10438a806f028e 0x3b3413b404b802a 0x4845ab406f8cee))))) (q (q (q (q (w 0x2be402a867716c2 0x84027804b019a 0x12e01580230082 0x156135805b0df9) (w 0x8c025802b0082 0x11607f804480b7 0x183c05f831f1519 0x272c38382c30c12)) (q (w 0xf5c0af8da90d5a 0x2df448080511776 0xce46c9859b00b6 0x104374802b0096) (w 0x140433b80230d2a 0x7ac4324023802a 0x7d4660402b8b2a 0x22aa020ce9714ba))) (q (q (w 0x54015c0290056 0x1ec44c404b8046 0x16e0118015019a 0x135422283870efd) (w 0x1ee3a6816b03f2 0x13bc1de803302e9 0x1ec4568715125e 0x3a4075888f00da)) (q (w 0x36408481370222 0x226457c88a5029e 0x1c433b800510ca 0x213444f81bf1156) (w 0x12c43a805b019a 0x21d2019c023002a 0xae01180150056 0x28c447e87e71981)))) (q (q (q (w 0x4742d5838706ca 0x19dc0a783390d26 0x6fc02a88aa8097 0x16e066804a80ab) (w 0x22ac02d80551159 0x227c426802b037e 0x288a015c0330046 0x22b4350888f033e)) (q (w 0x12c4328111062a 0x1d443a80051202 0x9ec44f884d01b2 0x7406688ab0ac2) (w 0x5401180330056 0x2274008886e802b 0x8e0218878803b 0xae1228719005d))) (q (q (w 0x19a4056402f9136 0x1c0e381c30516 0x674128824504d6 0xbe00a802f0067) (w 0x1c063805f1f39 0x54128887704d6 0x1e017801f033a 0x18aa017c0291135)) (q (w 0x10e220801f033a 0x9ac03e82930f91 0x10c4428055848a 0x110400f82510112) (w 0x5ca021c007002a 0x22bc02fc69d0bda 0x10c220801f04a2 0x1e00a80070112))))))) (q (q (q (q (q (q (w 0xbc43e40439f42 0xccc53f402f8086 0xc540db8985031a 0x16fc36a8eb902b6) (w 0x1d0a021c0710d0a 0x3aa4088406d8cee 0x21ec03acb7d019a 0x54021806d1f42)) (q (w 0xde2017c02f000e 0xa4003802f1f42 0xbc00d8006805f 0x4bc1ce80768037) (w 0x954274807f0c62 0x4dc14987c907ea 0x1c406a810d0e3a 0x10d4433830701d2))) (q (q (w 0x10e00a88770b06 0x140402184e1042d 0x1c017889b0036 0xbe7d088868037) (w 0x1f2446782550011 0x1c7422081b30526 0x110400f8fa1110a 0x6c0038089002a)) (q (w 0x21f4019886a800f 0x260038015126a 0x58c4e681e30081 0x6e200dc071014a) (w 0x1aac3488b3b1d96 0x2fc08080aa8087 0x2945be86910082 0x1b603880430cee)))) (q (q (q (w 0x56c2d3835310b5 0xb2c0f1854f1b9e 0x29400d804110f6 0x1b443e80710086) (w 0x167400a80070c0e 0x181c08240098012 0x1f402c406d802a 0x1b4122826b0066)) (q (w 0x1932004c009002a 0x16843ce8537014e 0x10412d814f017e 0x29435586910036) (w 0x167403880430cee 0x2400380150c0e 0x33040fa82a48013 0x1a441b2814f1d2e))) (q (q (w 0x68c6b3401b8cee 0x9ac109887d033a 0x16643fc887e8083 0x6e066801a80db) (w 0x1c03686070082 0x2aba004c0150012 0x10638e824504d6 0x6a004c0150012)) (q (w 0x2404080710086 0x5430386e9000e 0x3d401988788013 0x20a00dcfa104a2) (w 0x4400480070482 0x6c44380150e3a 0x5430380230022 0x221a00dc009003a))))) (q (q (q (q (w 0x5c200ec86b0022 0xce44e89e70256 0x9140198041110d 0x21f2019c89d04a2) (w 0x94402f404383ce 0x110400380150086 0x5401980410036 0x21f2019c01b0012)) (q (w 0x3e8402e40419f42 0xcc0048041005e 0x12e4585402f802a 0x1454087800d00b2) (w 0x224a006c89d05ca 0xb4c03a806f0b3e 0x180c09588a7019a 0x54017800d1906))) (q (q (w 0x142208009000e 0x26e2003c01b0066 0x4ec1358141137e 0x5c01588510f92) (w 0x1ef2004c0cd048a 0x1c64149826b01e6 0x2600a800910ee 0x24442802b10d5)) (q (w 0xa402a4009802a 0x79c004c009002a 0x9ac0d1836a801b 0x36004800d10d6) (w 0x169c0d583ef0025 0x178c26c846f0f8e 0x1d4466082a50f0a 0x1aac34986771d2e)))) (q (q (q (w 0x1bf2009c59d0a02 0x179466088630c92 0x53c38e86930026 0x33412283650cee) (w 0x240038015001a 0x221c03e81ee801b 0x44122826b03ce 0x2400686070046)) (q (w 0x193c2a84009802a 0x3619c89510c8e 0x50c04a804f00a9 0x14025800d0027) (w 0xdd2006c3390b36 0x6b46f886e70bc6 0xce42cd8d93099e 0x16c00940178b56))) (q (q (w 0x166c002800d002e 0x1cec6ed400d8672 0x193c39686490a6a 0x41c08680ed00d2) (w 0x61200bcd930cee 0x1cec390877100c6 0x11c14c401b8e6e 0x192c6cd856b14da)) (q (w 0x19dc0b682790c92 0xae19c859b0d26 0x4a00bc13b002d 0xa642b54013800a) (w 0x9e416886491b36 0x1a41ae802704e6 0xce42cd86930002 0x1ba000c677029e)))))) (q (q (q (q (q (w 0x6c01582d105be 0x19dc0a7820b0002 0x66c980050672 0x181c00080170025) (w 0x64414b4001801a 0x282432384050766 0xce434986e714da 0xa1447b40139b26)) (q (w 0x34400980ed008a 0x1a4c303800d0002 0x17a2000c0050672 0x1d1c6f287ab06ca) (w 0x15ac47d814f0436 0x5446708ce71b36 0x41b380030616 0x19dc00483390b36))) (q (q (w 0x1c34980150c0e 0x6e42b2809c8003 0x2cc411c8e970f0a 0x3e8434982930592) (w 0x19dc19e8841066e 0x1674038803d1d52 0x19245c6400396fa 0x1a4c33b884119da)) (q (w 0x237401880e08013 0x8e43b88b3300ca 0xa4c1648b310242 0x3aa40048af90cee) (w 0xe145be80710212 0xf408889851776 0x2df40388ea90b3a 0x1cc44340038006)))) (q (q (q (w 0x158401180111f42 0x181c0018af9026e 0x3340008007002a 0x133c1a58b788007) (w 0x57c03886070b56 0xbac5be8901070a 0xce42cd86931776 0x12e414740098cee)) (q (w 0x1e404a81810d42 0x363038143175e 0x272c3ca80610f41 0x2df43038677001a) (w 0x4446d48ea9000a 0x131c57c8ea90a0e 0xbac480838502be 0xce42cd86931776))) (q (q (w 0x365be80090cee 0x3406882db0089 0xbac1c280090026 0xce448080051776) (w 0x1c0008b7d0006 0x1dea000c0150c0e 0x204c58f8c170316 0x1e02b886a8007)) (q (w 0x22b2004c09510b5 0x252006c8750022 0xde40038005009e 0x5600788688027) (w 0xce408580250089 0x5e038890115f2 0x114c112826d1709 0x443b86a704c2))))) (q (q (q (q (w 0x6c220803a8037 0x5e4231401b8002 0x103a012c0010036 0x49c238402781be) (w 0x6c0008719022a 0x28c0268dac8057 0xc57c8b4d0e76 0x13c29e813b1772)) (q (w 0x43a78b7d00e2 0x1241d68cda8007 0x2be45a68c6b12d6 0x265c09d8bb91026) (w 0xac3a78003001a 0x945be801b009e 0x401384dc8007 0xac00d80030052))) (q (q (w 0x940018006804b 0x1aa001c01b009e 0x37414640078002 0xe1c08d401b84ca) (w 0x6e000801a804b 0x8c41c4814b179d 0x1aac33889610152 0xa62d782fa804f)) (q (w 0x4a2015c60f179d 0x9a017c0010e2a 0x1c41d789c30996 0x12745b28e96804f) (w 0x28440de88d50b62 0x1aac3388d0f0bb2 0x4e401240318052 0xebc00b83390b56)))) (q (q (q (w 0x14cc09e402580e2 0x26cc13d8315037a 0x10742b089010bb2 0x14c57c40338002) (w 0x280c070802a8083 0x1df445281951abe 0x1db416687810082 0x1d743bf84250e8a)) (q (w 0xdc01480510ef6 0x1c433886950d56 0x6e00d818e8053 0x984136841d02f2) (w 0x62015c00104e2 0x8a01bc26d01f6 0x2d3401380e908b2 0x2df429e84a90276))) (q (q (w 0xdc15040238002 0x98435382250ffa 0x8940d840278002 0x181c011802710d6) (w 0x8a01bc0010006 0xf40184023835e 0x8940178879075e 0x21d42c7886b0f7a)) (q (w 0xdc011802710de 0x10742ce807116fa 0x401580390006 0x204c6ef8dfc8047) (w 0x12a44d5813b0082 0x9e5be86710d86 0xc6001802b0046 0x220c012824b110d)))))))) (q (q (q (q (q (q (w 0xe45be887d10fe 0xc038853d082e 0x89403540378002 0x10601b803d8002) (w 0x940a281171159 0xdc0208899113e 0xc01c84170a7a 0x10ba012c00116fa)) (q (w 0xcc13688870f9a 0x98443e887f044a 0xc4012860716fa 0xc011802b0072) (w 0x4b40b540378002 0x2254014849d16ca 0x19c434a82250262 0xe4018802516fa))) (q (q (w 0xac011853d082e 0x114a001c0010006 0x45c09588051e0a 0x5c4808137062a) (w 0x45be80390a7a 0x1f0c017889c802f 0xc112826d002e 0x181c141827b006e)) (q (w 0x10740118031004a 0xac1308039082e 0x414440038002 0x8e000828c802f) (w 0xb72012c0010449 0x414340298002 0xc600080dc8057 0xfea01bc00101bd)))) (q (q (q (w 0x420340418002 0x11600082608087 0x24a023c001024d 0x421740498002) (w 0x13600084608097 0x11f2028c00108c5 0x407340538002 0x166000848080ab)) (q (w 0x114202dc001056d 0x4261405d8002 0x18600084da80bf 0x392031c00109e9) (w 0x429240658002 0x1ae000857080d3 0xea01cc0010071 0x4061403b8002))) (q (q (w 0x1be000830080db 0x5e2039c0010819 0x40bb40758002 0x1e6000812480ef) (w 0xb203dc0010291 0x4125402d8002 0x600080b880fb 0x71a03fc00f10f1)) (q (w 0x91c1228049032e 0x9ac03a800310ca 0x403c408180f2 0x1a9c02881b28107) (w 0x20e03a80030106 0x20c04080b300f1 0x1e435380008103 0x21603a80508107))))) (q (q (q (q (w 0x65c0e282bb00e5 0x1d400180490396 0x1ce135807b00f2 0x1443c85a3118d) (w 0x181c001802080eb 0xb1c03a40218102 0x20c04281b300f2 0x8601080730006)) (q (w 0x1ce00180050029 0x245c001806f10b1 0xc0f4886b0042 0x28cc42d407580de) (w 0x1cc0128865000e 0x1d401c800310be 0x133c0198008800f 0x217c00386070492))) (q (q (w 0x9401c88611066 0x1d400180730042 0x62001c075000a 0x1e021806900ba) (w 0x2601880370031 0x10c01b80770045 0x91438c802c8043 0x1dc015402d808e)) (q (w 0xae0348019006e 0x1ef4163814100b1 0x21d41228daf118e 0x171400184a900b6) (w 0xc438886d106e 0x11c0bf802a8063 0x16c135803110ee 0xc40d940338006)))) (q (q (q (w 0xc6037886b0066 0x56463880d30f79 0xb443a80e30946 0x104023804d00ba) (w 0x11401988590062 0x1bc435805b04d6 0x7f40c3402d8006 0x9ac0cb829c8063)) (q (w 0xde135817e8067 0xea00fc09b003d 0xe60168441009e 0x1060228021031d) (w 0xe601681f10071 0x940638c7b00d9 0x133c22081b30412 0x2222034c039005a))) (q (q (w 0xc01280450406 0x17c04d885e80db 0x9451984cf00da 0x1e8c1d0844680bf) (w 0x218410e85e71386 0x147a883af10ba 0x17c0388b7d14ba 0xc26780251466)) (q (w 0x17e016803900d2 0x9ac2208249003d 0x2d6429f80c4803f 0x133c34c8b531bf6) (w 0x16a433c86ab0d86 0x4ec03340698006 0x133c02680bd003e 0x20cc43084410366)))))) (q (q (q (q (q (w 0xe402f802d000a 0x1a400186dc803f 0xb402f8039003e 0x7c0a1802c803f) (w 0x10601280408073 0x3a0429a8d9305c5 0x21ec016887f1076 0x1a026c003003e)) (q (w 0x17e52987e30092 0xebc1d0804d10fa 0x11ac02a804100e2 0xb42208045004a) (w 0x7c43d80390cf2 0x7c01683bf0006 0x7c01e888e803f 0xf400f402d8006))) (q (q (w 0xe403788748073 0x1404009803a807b 0x10600f84410027 0x13629a82290305) (w 0x124401f80090b19 0x2d944ec872f08ae 0x1341b682cd0f02 0x364c1f2835d06be)) (q (w 0xce4327811d0b56 0x19e402184170a6a 0xb6016803d01ee 0x94016805f1131) (w 0x8240028865008a 0xe444f884d007a 0x7c0378056805b 0x21c441b85c48073)))) (q (q (q (w 0xe4016806f10da 0xf602080398006 0x2c1413581451d89 0xb1c2e2802d003e) (w 0x3c4019403f812e 0xdc01580190092 0xe4002885d0042 0x66001826b008a)) (q (w 0x642d48c49007d 0x16200cc03d005a 0x11402e80170062 0x222200bc003004a) (w 0x5c0248a530262 0x21740128043028a 0x1a64022801f000a 0xc01680190072))) (q (q (w 0x1b0c5a985c48033 0xc016803d0032 0x56c0218052803f 0xb1c00f8b7f10c2) (w 0x14016801916b2 0x6601e86710072 0x6a000c0010055 0x5409580430042)) (q (w 0x6e00c804504d6 0x16002806f00fd 0x6e00c801b082e 0x2f403081230755) (w 0x8671a87c0803f 0x9ac350806b0001 0x600c801b002a 0x6c0008417001d))))) (q (q (q (q (w 0x13c01388ae8003 0xc000801900b6 0x240d08ec8801f 0x6e02980230092) (w 0x3e00c800f110d 0x3c000807100f9 0x12a007c019002a 0x22b444180710176)) (q (w 0x3e0008019001e 0x9403280350045 0x3c434812b0086 0x400c804500e2) (w 0x1940318e2e8047 0x3c011800100e2 0x2c01480168047 0x175c6ce88990d3a))) (q (q (w 0x3b7427783d9028a 0x21944478043001a 0x3c2808023115a 0x2e00080190006) (w 0x4001805b0039 0x1ac003400d8032 0xec02880470256 0x1140068441004a)) (q (w 0x6bc003c019002a 0x7c084400f8016 0x21ec025802501d2 0x1104235800f110e) (w 0x540058007001a 0x400c800300e2 0xbc77d8020800f 0xc01280451126)))) (q (q (w 0x4ac00d40038032 0x3601280450086 0x5400381eb10f1 0x38d43de400f8032) (w 0x12c008802f01d2 0x3e0038025001e 0x182006c0190019 0x240858109023e)) (q (w 0xc006806b1df6 0x3c2208013004a 0x54005804500e2 0x600c8001000e) (w 0x140004003882e 0x30032 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h52 h60 h64 h79 h91 h96 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R u57 Z2070 57),Z2855⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4136,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1326,(R u101 Z2310 101),(R u57 Z2955 57)⟩,⟨(R u12 Z570 12),(R u96 Z1658 96),Z2435,(R Z3259 u95 95)⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z2646,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u170 170),Z2898⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,(R (R u91 Z1390 91) u95 95),Z2341,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u14 Z687 14),Z1729,Z2475,Z3317⟩,⟨(R u91 Z979 91),(R u101 Z1941 101),(R u101 (R u85 Z2742 85) 101),Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4088,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1217 96),Z2170,(R u57 Z2923 57)⟩,⟨(R u12 Z462 12),(R u85 Z1490 85),(R Z2377 u78 78),Z3155⟩,⟨(R u96 (R u79 Z811 79) 96),Z1785,Z2548,Z3501⟩,⟨Z1022,(R u101 Z1995 101),Z2791,Z3910⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4118,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u121 (R u91 Z1265 91) 121),Z2220,(R u121 Z2939 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 Z1541 96),Z2411,Z3207⟩,⟨Z897,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2594,Z3560⟩,⟨(R u85 Z1064 85),(R u36 Z2029 36),Z2815,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),Z2086,Z2862⟩,⟨⟨(R u79 Z335 79),Z4141,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1336,(R u101 Z2317 101),(R u121 Z2979 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2450,(R Z3263 u95 95)⟩,⟨Z933,(R u37 Z1908 37),Z2686,Z3697⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1180 u95 95),Z2150,Z2907⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 (R u91 Z1421 91) 96),(R u14 Z2345 14),Z3105⟩,⟨(R u79 Z757 79),Z1757,Z2483,Z3322⟩,⟨Z985,(R u37 Z1960 37),Z2764,Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1221,(R (R Z2192 u44 44) u171 171),(R u57 Z2927 57)⟩,⟨Z469,(R u14 Z1506 14),Z2383,(R (R Z3180 u64 64) u190 190)⟩,⟨Z830,Z1810,(R (R Z2563 u52 52) u178 178),Z3517⟩,⟨Z1038,(R u101 Z2000 101),Z2795,Z3916⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4123,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2273 u76 76) u100 100) u124 124),(R u121 Z2943 121)⟩,⟨Z512,(R u96 Z1643 96),(R u79 Z2415 79),Z3211⟩,⟨Z903,(R u37 Z1880 37),(R (R Z2616 u52 52) u179 179),Z3612⟩,⟨(R u85 Z1069 85),Z2045,Z2830,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u121 Z2102 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z346 79),Z4146,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1340,Z2329,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3298⟩,⟨Z946,(R u101 Z1932 101),(R (R Z2698 u100 100) u124 124),Z3755⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1194,Z2158,Z2911⟩,⟨(R u65 Z440 65),Z1447,(R u14 Z2349 14),(R u57 Z3117 57)⟩,⟨(R (R u79 Z774 79) u95 95),(R Z1762 u100 100),Z2487,Z3328⟩,⟨Z995,(R u37 Z1971 37),Z2768,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1226 96),Z2201,(R u121 Z2931 121)⟩,⟨(R u12 Z473 12),Z1518,Z2390,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1815 u100 100),Z2583,Z3524⟩,⟨(R u21 Z1044 21),(R u36 Z2018 36),Z2802,Z3983⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4127,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1305,(R u37 Z2278 37),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u96 Z1649 96),Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨Z920,(R u101 Z1890 101),Z2627,Z3639⟩,⟨(R u21 Z1077 21),Z2052,Z2839,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4033,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),Z2124,Z2887⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,(R u91 Z1377 91),Z2335,(R u57 Z3011 57)⟩,⟨(R u14 Z674 14),(R u36 Z1724 36),Z2466,(R u96 Z3305 96)⟩,⟨Z969,(R u101 Z1937 101),(R u37 (R u21 Z2716 21) 37),Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1206 u32 32),Z2166,(R u57 Z2918 57)⟩,⟨(R u65 Z450 65),(R u21 Z1458 21),Z2366,(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u36 Z1773 36),(R u121 Z2516 121),Z3491⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z2776,Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,Z2214,(R u121 Z2935 121)⟩,⟨(R u14 Z477 14),(R u96 Z1530 96),(R Z2404 u15 15),Z3194⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1831 36),Z2590,Z3547⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2024 36),Z2811,Z3992⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4132,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R (R Z1312 u28 28) u154 154),(R u37 Z2290 37),(R u57 Z2951 57)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u96 (R Z1654 u95 95) 96),(R u79 Z2426 79),Z3239⟩,⟨Z924,(R u101 Z1895 101),Z2642,Z3645⟩,⟨(R u21 Z1083 21),(R Z2059 u100 100),Z2849,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4020,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1107 85),(R u57 Z2074 57),Z2856⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4137,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1328,(R u101 Z2311 101),(R u57 Z2956 57)⟩,⟨(R u12 Z576 12),Z1659,Z2437,(R Z3260 u95 95)⟩,⟨Z930,Z1905,Z2674,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u170 170),Z2901⟩,⟨⟨(R u1 Z408 1),Z4158,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1391 91),(R u14 Z2342 14),(R u121 Z3039 121)⟩,⟨(R u14 Z690 14),Z1737,Z2476,Z3318⟩,⟨(R u91 Z980 91),Z1957,(R u101 (R u85 Z2745 85) 101),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4089,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,Z2181,(R u57 Z2924 57)⟩,⟨(R u12 Z463 12),(R u85 Z1493 85),(R Z2379 u78 78),Z3158⟩,⟨(R u79 Z812 79),Z1791,Z2551,Z3503⟩,⟨Z1029,(R u101 Z1996 101),Z2792,Z3911⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4119,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u121 Z1268 121),Z2221,(R u121 Z2940 121)⟩,⟨(R (R Z507 u76 76) u78 78),Z1544,(R u79 Z2412 79),Z3208⟩,⟨Z898,(R u37 Z1873 37),Z2606,Z3608⟩,⟨(R u85 Z1065 85),(R u36 Z2030 36),Z2823,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),(R u121 Z2093 121),Z2863⟩,⟨⟨Z336,Z4142,Z336,Z336⟩,Z1337,(R u101 Z2320 101),(R u121 Z2980 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3292⟩,⟨Z934,(R u37 Z1910 37),(R (R Z2694 u100 100) u124 124),Z3701⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,Z2152,Z2908⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1422 91),Z2346,(R u57 Z3106 57)⟩,⟨(R u79 Z759 79),Z1758,Z2484,Z3323⟩,⟨Z989,(R u37 Z1961 37),Z2765,Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1222 96),(R (R Z2193 u44 44) u171 171),(R u57 Z2928 57)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1507,Z2385,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R (R Z2565 u52 52) u178 178),Z3519⟩,⟨Z1039,Z2011,Z2796,Z3917⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4124,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 Z1280 121),(R (R (R Z2274 u76 76) u100 100) u124 124),(R u121 Z2944 121)⟩,⟨(R u12 Z516 12),(R u96 Z1644 96),Z2416,Z3231⟩,⟨Z904,(R u37 Z1885 37),(R (R Z2618 u52 52) u179 179),Z3613⟩,⟨(R u85 Z1073 85),Z2046,Z2832,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R u121 Z2106 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z349 u69 69),Z4147,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1369 91),Z2330,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1704 65) 101),Z2462,(R u96 Z3299 96)⟩,⟨(R Z957 u27 27),(R u101 Z1933 101),(R (R Z2699 u100 100) u124 124),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1195,Z2161,(R u57 Z2915 57)⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),Z2356,(R u57 Z3118 57)⟩,⟨(R (R u79 Z775 79) u95 95),Z1765,Z2488,Z3425⟩,⟨Z1001,(R u37 Z1972 37),Z2769,Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1227,Z2203,(R u121 Z2932 121)⟩,⟨(R u12 Z474 12),(R u14 Z1519 14),Z2394,Z3187⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1819 36),Z2586,Z3525⟩,⟨(R u21 Z1046 21),Z2019,Z2803,Z3984⟩⟩,⟨⟨⟨Z179,Z4128,Z179,Z179⟩,(R (R Z1309 u28 28) u154 154),(R u37 Z2281 37),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u79 Z551 79),(R u96 Z1650 96),(R u79 Z2421 79),(R (R Z3235 u64 64) u191 191)⟩,⟨Z921,(R u101 Z1891 101),Z2630,Z3641⟩,⟨(R u21 Z1078 21),Z2053,Z2840,Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u21 Z1142 21),Z2135,Z2888⟩,⟨⟨Z403,Z4152,Z403,Z403⟩,(R u91 Z1381 91),(R u14 Z2336 14),(R u57 Z3013 57)⟩,⟨(R u14 Z677 14),(R u36 Z1726 36),Z2472,(R u96 Z3306 96)⟩,⟨(R u91 Z970 91),(R u101 Z1938 101),(R u37 (R u21 Z2719 21) 37),Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1213 96),Z2167,(R u57 Z2919 57)⟩,⟨Z455,(R u21 Z1462 21),Z2367,(R u121 Z3143 121)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u36 Z1774 36),Z2537,Z3495⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1986 101),Z2777,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1242 57),Z2217,(R u121 Z2936 121)⟩,⟨(R u14 Z478 14),Z1533,(R Z2406 u15 15),Z3198⟩,⟨Z883,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2591,Z3551⟩,⟨(R u85 Z1060 85),Z2025,Z2812,Z3995⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4133,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R (R Z1314 u28 28) u154 154),(R Z2299 u173 173),(R u57 Z2952 57)⟩,⟨(R u91 Z558 91),(R u96 (R Z1655 u95 95) 96),(R u79 Z2427 79),Z3242⟩,⟨Z925,(R u101 Z1896 101),Z2643,Z3661⟩,⟨(R u21 Z1085 21),(R Z2060 u100 100),Z2850,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u57 Z2076 57),Z2858⟩,⟨⟨(R u79 Z331 79),Z4139,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1331,(R u101 Z2313 101),(R u121 Z2977 121)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2439,(R Z3261 u95 95)⟩,⟨Z931,(R u37 Z1906 37),Z2677,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),Z2144,Z2903⟩,⟨⟨(R u1 Z414 1),Z4159,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R u91 Z1392 91) u95 95),Z2343,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u79 Z751 79),Z1755,Z2478,Z3319⟩,⟨Z981,Z1958,(R u101 (R u85 Z2746 85) 101),Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1219 96),Z2188,(R u57 Z2925 57)⟩,⟨(R u14 Z465 14),(R Z1496 u95 95),(R Z2380 u78 78),Z3178⟩,⟨(R u96 (R u79 Z813 79) 96),Z1808,Z2560,Z3505⟩,⟨Z1036,(R u101 Z1997 101),Z2793,Z3912⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4120,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u121 Z1271 121),Z2222,(R u121 Z2941 121)⟩,⟨(R (R Z508 u76 76) u78 78),(R Z1551 u78 78),Z2413,Z3209⟩,⟨Z899,(R u37 Z1875 37),Z2613,Z3610⟩,⟨(R u85 Z1066 85),Z2031,Z2824,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R u121 Z2096 121),Z2869⟩,⟨⟨(R u79 Z343 79),Z4143,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1338,(R u101 Z2322 101),(R u121 Z2981 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3293⟩,⟨Z936,(R u37 Z1911 37),(R Z2695 u124 124),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1189,Z2154,Z2909⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 (R u91 Z1425 91) 96),(R u14 Z2347 14),(R u57 Z3111 57)⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1760 u100 100),Z2485,Z3325⟩,⟨Z990,(R u37 Z1969 37),Z2766,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1223 96),(R (R Z2194 u44 44) u171 171),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1510 14),Z2387,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u100 100),(R (R Z2567 u52 52) u178 178),Z3521⟩,⟨Z1040,(R u36 Z2016 36),Z2797,Z3981⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4125,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1288,(R (R (R Z2275 u76 76) u100 100) u124 124),(R u121 Z2945 121)⟩,⟨(R u12 Z521 12),(R u96 Z1646 96),(R u79 Z2417 79),(R (R Z3232 u64 64) u191 191)⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),(R (R Z2619 u52 52) u179 179),Z3632⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2047,Z2837,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),Z2112,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z373,Z4148,Z373,Z373⟩,(R u91 Z1370 91),Z2332,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u79 Z660 79),Z1712,Z2464,(R u96 Z3300 96)⟩,⟨(R Z962 u27 27),(R u101 Z1934 101),Z2700,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1201,Z2164,(R u57 Z2916 57)⟩,⟨(R u65 Z446 65),(R u21 Z1452 21),Z2358,(R u121 Z3132 121)⟩,⟨(R (R u79 Z776 79) u95 95),(R u36 Z1770 36),(R u57 Z2490 57),Z3427⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1974 37),Z2770,Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1228 96),Z2205,(R u121 Z2933 121)⟩,⟨(R u12 Z475 12),(R u14 Z1520 14),Z2399,Z3192⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1822 36),Z2588,Z3545⟩,⟨(R u21 Z1052 21),(R u36 Z2022 36),Z2804,Z3990⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4129,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R (R Z1310 u28 28) u154 154),(R u37 Z2284 37),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u91 Z554 91),(R u96 Z1651 96),(R u79 Z2424 79),(R (R Z3236 u64 64) u191 191)⟩,⟨Z922,(R u101 Z1892 101),Z2639,Z3642⟩,⟨(R u21 Z1080 21),Z2057,Z2841,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),(R (R Z2138 u44 44) u170 170),Z2889⟩,⟨⟨Z404,Z4153,Z404,Z404⟩,(R (R u91 Z1388 91) u95 95),(R u14 Z2339 14),(R u121 Z3036 121)⟩,⟨(R u14 Z683 14),(R u36 Z1727 36),Z2473,(R u96 Z3310 96)⟩,⟨(R u91 Z971 91),(R u101 Z1939 101),(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,Z1215,Z2168,(R u57 Z2921 57)⟩,⟨Z459,(R u85 Z1481 85),Z2369,(R u121 Z3144 121)⟩,⟨(R u14 Z792 14),(R u36 Z1775 36),Z2541,Z3496⟩,⟨Z1016,(R u101 Z1987 101),Z2778,Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1245 57),Z2218,(R u121 Z2937 121)⟩,⟨Z495,(R u96 Z1537 96),(R Z2408 u15 15),Z3205⟩,⟨Z894,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2592,Z3557⟩,⟨(R u85 Z1061 85),Z2026,Z2813,Z3996⟩⟩,⟨⟨⟨Z285,Z4134,Z285,Z285⟩,Z1322,(R u101 Z2304 101),(R u57 Z2953 57)⟩,⟨(R u12 Z566 12),(R u96 (R Z1656 u95 95) 96),(R u79 Z2428 79),Z3251⟩,⟨Z927,(R u101 Z1898 101),Z2644,Z3663⟩,⟨(R u85 Z1103 85),Z2064,Z2851,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u57 Z2080 57),Z2859⟩,⟨⟨(R u79 Z334 79),Z4140,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1335,(R u101 Z2316 101),(R u121 Z2978 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2444,(R Z3262 u95 95)⟩,⟨Z932,(R u37 Z1907 37),Z2680,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2148,Z2906⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R u91 Z1393 91) u95 95),(R u14 Z2344 14),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u79 Z752 79),Z1756,Z2482,Z3321⟩,⟨(R u91 Z982 91),(R u37 Z1959 37),Z2753,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1220,(R (R Z2191 u44 44) u171 171),(R u57 Z2926 57)⟩,⟨(R u14 Z466 14),Z1500,Z2382,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u96 Z823 96),Z1809,(R (R Z2562 u52 52) u178 178),Z3506⟩,⟨Z1037,(R u101 Z1998 101),Z2794,Z3913⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4122,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 (R u91 Z1274 91) 121),Z2250,(R u121 Z2942 121)⟩,⟨(R (R Z511 u76 76) u78 78),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2414,Z3210⟩,⟨Z901,(R u37 Z1878 37),(R (R Z2615 u52 52) u179 179),Z3611⟩,⟨(R u85 Z1068 85),Z2035,Z2829,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R u121 Z2100 121),Z2875⟩,⟨⟨Z345,Z4144,Z345,Z345⟩,Z1339,Z2325,(R u121 Z2982 121)⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u96 Z3294 96)⟩,⟨Z943,(R u37 Z1913 37),(R (R Z2697 u100 100) u124 124),Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1192,Z2155,Z2910⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1431 96),(R u14 Z2348 14),(R u57 Z3112 57)⟩,⟨(R (R u79 Z773 79) u95 95),(R Z1761 u100 100),Z2486,Z3327⟩,⟨Z992,(R u37 Z1970 37),Z2767,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1225 96),(R (R Z2195 u44 44) u171 171),(R u121 Z2930 121)⟩,⟨(R u14 (R u12 Z472 12) 14),(R u14 Z1517 14),Z2388,(R Z3183 u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1814 u100 100),Z2573,Z3522⟩,⟨Z1041,(R u36 Z2017 36),Z2798,Z3982⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4126,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1293,Z2276,Z2946⟩,⟨(R (R Z538 u15 15) u27 27),(R u96 Z1647 96),(R u79 Z2418 79),(R (R Z3233 u64 64) u191 191)⟩,⟨Z908,(R u101 Z1889 101),Z2626,Z3635⟩,⟨Z1076,Z2051,Z2838,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),Z2117,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,(R u91 Z1375 91),(R u14 Z2333 14),(R u57 Z3010 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1723 36),Z2465,Z3304⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),(R u37 (R u21 Z2710 21) 37),Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1203 u32 32),Z2165,(R u57 Z2917 57)⟩,⟨(R u65 Z447 65),(R u21 Z1456 21),Z2361,(R u121 Z3137 121)⟩,⟨Z777,(R u36 Z1771 36),Z2511,Z3488⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1983 u167 167),Z2771,Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1231,Z2206,(R u121 Z2934 121)⟩,⟨(R u14 Z476 14),(R u96 Z1527 96),Z2403,Z3193⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1825 36),Z2589,Z3546⟩,⟨(R u21 Z1057 21),(R u36 Z2023 36),Z2806,Z3991⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4131,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R Z1311 u28 28) u154 154),(R u37 Z2287 37),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u96 (R Z1653 u95 95) 96),Z2425,(R Z3237 u191 191)⟩,⟨Z923,(R u101 Z1894 101),Z2641,Z3644⟩,⟨(R u21 Z1081 21),(R Z2058 u100 100),Z2842,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),(R (R Z2140 u44 44) u170 170),Z2897⟩,⟨⟨Z405,Z4154,Z405,Z405⟩,(R (R u91 Z1389 91) u95 95),Z2340,(R u121 Z3037 121)⟩,⟨(R u14 Z684 14),(R u36 Z1728 36),Z2474,(R Z3311 u124 124)⟩,⟨Z972,(R u101 Z1940 101),(R u101 (R u85 Z2736 85) 101),Z3816⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R u96 Z1216 96),Z2169,(R u57 Z2922 57)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u85 Z1482 85),Z2372,(R u121 Z3150 121)⟩,⟨(R u12 Z795 12),Z1782,Z2547,Z3500⟩,⟨Z1019,(R u101 Z1988 101),Z2790,Z3909⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,(R Z1256 u27 27),Z2219,(R u121 Z2938 121)⟩,⟨Z505,(R u96 Z1539 96),Z2409,Z3206⟩,⟨Z896,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2593,Z3559⟩,⟨(R u85 Z1062 85),(R u36 Z2028 36),Z2814,Z3997⟩⟩,⟨⟨⟨Z286,Z4135,Z286,Z286⟩,Z1325,(R u101 Z2307 101),(R u57 Z2954 57)⟩,⟨(R u12 Z567 12),(R u96 (R Z1657 u95 95) 96),Z2429,Z3258⟩,⟨Z928,(R u101 Z1901 101),Z2645,Z3665⟩,⟨(R u85 Z1105 85),(R u57 Z2067 57),Z2852,Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
