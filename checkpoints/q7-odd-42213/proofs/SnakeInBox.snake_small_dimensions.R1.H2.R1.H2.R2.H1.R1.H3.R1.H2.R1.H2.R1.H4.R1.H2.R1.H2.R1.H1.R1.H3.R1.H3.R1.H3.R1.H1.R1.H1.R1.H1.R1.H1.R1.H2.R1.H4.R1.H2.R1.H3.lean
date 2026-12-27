import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2719862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (lf 3288702989) (lf 745551) (lf 893035)) (node (node (lf 900812293645844612) (lf 1376291) (lf 900812293645844612) (lf 900812293645844612)) (lf 1482805) (lf 114912858284177) (lf 9445818464107209818288)) (node (node (lf 117110136283269) (lf 15302312036) (lf 117110136283269) (lf 117110136283269)) (lf 95509714830349899919622172) (lf 1117015867454570696) (lf 69826438225983)) (node (node (lf 6509830173) (lf 138552693194836) (lf 6509830173) (lf 6509830173)) (lf 46734412161093) (lf 6510215200) (lf 3244321))) (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 7315497029) (lf 110016382146554406048989228)) (node (node (lf 95667176464518) (lf 15302156388) (lf 95667176464518) (lf 95667176464518)) (lf 12282290327) (lf 5839167571) (lf 2056403)) (node (node (lf 117659959222418) (lf 12885778496) (lf 117659959222418) (lf 117659959222418)) (lf 7084401006900703232156) (lf 15101239501) (lf 141304359002337)) (node (node (lf 417827) (lf 136354475212896) (lf 417827) (lf 417827)) (lf 125908377247941) (lf 59930162520133) (lf 3309867))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 7449731143) (lf 62129856897071)) (node (node (lf 7674638256168252833928) (lf 14362673238) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228358203) (lf 5704810516) (lf 16712130775)) (node (node (lf 102814874558611) (lf 15435874371) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117051) (lf 69825498701915) (lf 3195139)) (node (node (lf 8412526040113757855906) (lf 16107044971) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 98531217821735768226848834) (lf 60480052314150) (lf 3277119))) (node (node (node (lf 11208417415) (lf 1490974) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 62127843434569) (lf 8855513644349823500462)) (node (node (lf 1946329093) (lf 117659824472116) (lf 1946329093) (lf 1946329093)) (lf 35738222026781) (lf 122609976533143) (lf 16980598971)) (node (node (lf 3468132018089646800910) (lf 125357748158536) (lf 3468132018089646800910) (lf 3468132018089646800910)) (lf 35738154827808) (lf 105785658228184424664121374) (lf 3162383)) (node (lf 385069) (lf 40136939708425) (lf 16712081637) (lf 3260747)))) (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (lf 4094009357) (lf 1695949) (lf 1941739)) (node (node (lf 86321394720901) (lf 1490979) (lf 86321394720901) (lf 86321394720901)) (lf 33538661720085) (lf 123709085556937) (lf 811091)) (node (node (lf 954862087519248516) (lf 16107618416) (lf 954862087519248516) (lf 954862087519248516)) (lf 139101174472891) (lf 6376087579) (lf 69826371108926)) (node (node (lf 6509830161) (lf 126458199326806) (lf 6509830161) (lf 6509830161)) (lf 55530236715013) (lf 15101272273) (lf 3227941))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 1712333) (lf 139104396091597)) (node (node (lf 26940249612297) (lf 16107462768) (lf 26940249612297) (lf 26940249612297)) (lf 12282405033) (lf 5839151123) (lf 1728691)) (node (node (lf 2214780937) (lf 138551351017536) (lf 2214780937) (lf 2214780937)) (lf 9298023808193998979228) (lf 15101173917) (lf 141304358969537)) (node (node (lf 1466531) (lf 15301697636) (lf 1466531) (lf 1466531)) (lf 7822338331541218279556) (lf 59380406698052) (lf 3244337))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 62126769446959) (lf 4058707078566841466894) (lf 69826438291503)) (node (node (lf 5570207763) (lf 1376363) (lf 5570207763) (lf 5570207763)) (lf 4228341811) (lf 1761367) (lf 16577781975)) (node (node (lf 144131132739452940) (lf 1597547) (lf 144131132739452940) (lf 144131132739452940)) (lf 140200551866551) (lf 53332690001951) (lf 3293443)) (node (node (lf 1324083581831888902) (lf 16912449643) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 118211393167559) (lf 131407143297191) (lf 3195205))) (node (node (node (lf 1122313) (lf 13422362654) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 5704425477) (lf 12080472116) (lf 5704425477) (lf 5704425477)) (lf 68723570860061) (lf 9076770979996205891734) (lf 2072701)) (node (node (lf 2214846493) (lf 131954818023496) (lf 2214846493) (lf 2214846493)) (lf 12953460897) (lf 140202833862875) (lf 3326229)) (node (lf 876603) (lf 40136872591368) (lf 16711983273) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 1695939) (lf 1941613)) (node (node (lf 918828892453707908) (lf 548899) (lf 918828892453707908) (lf 918828892453707908)) (lf 32988905898004) (lf 132505178579089) (lf 2023669)) (node (node (lf 2080563207) (lf 12885450816) (lf 2080563207) (lf 2080563207)) (lf 106115557138605) (lf 14967070931) (lf 9445881521099734106334)) (node (node (lf 106113677893777) (lf 136353804124246) (lf 106113677893777) (lf 106113677893777)) (lf 97926681079912863791333380) (lf 15101206689) (lf 3211559))) (node (node (node (lf 11074084997) (lf 10469228572) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 1941709) (lf 139104127590573)) (node (node (lf 2951695233922430500872) (lf 17046986878) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16711606441) (lf 14295916691) (lf 16980549861)) (node (node (lf 2147663892) (lf 14227767363) (lf 2147663892) (lf 2147663892)) (lf 35738356146207) (lf 16980287645) (lf 141304224686305)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 15906676933) (lf 3162419))) (node (node (node (lf 4765048839) (lf 15771861020) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 14966972615) (lf 140203907735783)) (node (node (lf 10134659219) (lf 16912810108) (lf 10134659219) (lf 10134659219)) (lf 12819341499) (lf 51682885648406) (lf 2056315)) (node (node (lf 10805813397) (lf 16644595832) (lf 10805813397) (lf 10805813397)) (lf 35738356260913) (lf 69825364451415) (lf 3178761)) (node (node (lf 127005875298439) (lf 136355548954736) (lf 127005875298439) (lf 127005875298439)) (lf 118211393151111) (lf 15504023753) (lf 3162439))) (node (node (node (lf 4899020805) (lf 15301640222) (lf 4899020805) (lf 4899020805)) (lf 3959857203) (lf 62128917192777) (lf 62129789829200)) (node (node (lf 46732801122309) (lf 139650057355316) (lf 46732801122309) (lf 46732801122309)) (lf 35738221912093) (lf 119311441764553) (lf 8389607484)) (node (node (lf 2214846481) (lf 117661971955796) (lf 2214846481) (lf 2214846481)) (lf 581699) (lf 140202699612375) (lf 3293463)) (node (lf 1532077) (lf 14564270279) (lf 16174882985) (lf 3227987)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 1053962173398220994) (lf 68727060930637)) (node (node (lf 9961593105864873607183) (lf 14227767331) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 9002857884217955877012) (lf 132506252353681) (lf 2056439)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (lf 103915996946589) (lf 15101288605) (lf 9445881518900173848766)) (node (node (lf 105563922071696) (lf 126458870415456) (lf 105563922071696) (lf 105563922071696)) (lf 112713432342661) (lf 106993846205060452603936802) (lf 3162411))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 1376323) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105565331554472) (lf 1744981) (lf 16443547829)) (node (node (lf 10404224882845128286226) (lf 15033172035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216607263) (lf 1135030266031079580) (lf 9482770506747171569856)) (node (node (lf 125906229469349) (lf 131956831289446) (lf 125906229469349) (lf 125906229469349)) (lf 47833655336967) (lf 1892455) (lf 3277117))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 16040714383) (lf 140203773452495)) (node (node (lf 1946329107) (lf 12080144436) (lf 1946329107) (lf 1946329107)) (lf 16845856923) (lf 135804250415303) (lf 8523833435)) (node (node (lf 52231030448159) (lf 17047249022) (lf 52231030448159) (lf 52231030448159)) (lf 35738289143856) (lf 52232641437727) (lf 3326217)) (node (node (lf 1384615) (lf 139654620758136) (lf 1384615) (lf 1384615)) (lf 8486466154191170060422) (lf 16175128745) (lf 3342663))) (node (node (node (lf 110512261111943) (lf 16107044894) (lf 110512261111943) (lf 110512261111943)) (lf 12550840499) (lf 101553310987325458780586000) (lf 16175194349)) (node (node (lf 117110136283283) (lf 13423263816) (lf 117110136283283) (lf 117110136283283)) (lf 68723570810925) (lf 136903762043081) (lf 9445872513900345131196)) (node (node (lf 53328528793617) (lf 14227955796) (lf 53328528793617) (lf 53328528793617)) (lf 1630403) (lf 53332689952801) (lf 3277083)) (node (lf 1053944579064430754) (lf 647245) (lf 1117019166727536808) (lf 3293535))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (lf 7315267629) (lf 876623) (lf 909419)) (node (node (lf 9887652997286160605188) (lf 1376419) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 33538661834789) (lf 132506252353743) (lf 1007715)) (node (node (lf 810733704834072708) (lf 15436529766) (lf 810733704834072708) (lf 810733704834072708)) (lf 95509714816837451367415836) (lf 1117015867454554312) (lf 69827176546398)) (node (node (lf 53328528777233) (lf 139652204838996) (lf 53328528777233) (lf 53328528777233)) (lf 55530505183301) (lf 15101321377) (lf 3293473))) (node (node (node (lf 1409359877) (lf 12214992912) (lf 1409359877) (lf 1409359877)) (lf 3288719375) (lf 5167947789) (lf 110016824881924623630434348)) (node (node (lf 113261375774854) (lf 15436374118) (lf 113261375774854) (lf 113261375774854)) (lf 105015642742935) (lf 6107603027) (lf 2056371)) (node (node (lf 117659959222406) (lf 15772155968) (lf 117659959222406) (lf 117659959222406)) (lf 9298023808194401697948) (lf 16980386005) (lf 141304359002305)) (node (node (lf 811043) (lf 138553498501216) (lf 811043) (lf 811043)) (lf 125907840311429) (lf 59930162520101) (lf 3326251))) (node (node (node (lf 1006706695) (lf 109961632350236) (lf 1006706695) (lf 1006706695)) (lf 8781505959783715618958) (lf 5302181903) (lf 69826572574799)) (node (node (lf 1204243) (lf 15033761888) (lf 1204243) (lf 1204243)) (lf 4094124083) (lf 14295916741) (lf 17114783975)) (node (node (lf 119857237680274) (lf 15436636262) (lf 119857237680274) (lf 119857237680274)) (lf 106115691372719) (lf 53332690034719) (lf 3227907)) (node (node (lf 8412490009117514285188) (lf 16108052592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 98530627489893313900199942) (lf 16040911047) (lf 3326271))) (node (node (node (lf 13355901063) (lf 12885426206) (lf 13355901063) (lf 13355901063)) (lf 132504104607917) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 3557007381) (lf 123157382692916) (lf 3557007381) (lf 3557007381)) (lf 68723839311931) (lf 9076798002144061571270) (lf 17114816731)) (node (node (lf 3468267126628559306774) (lf 126457259802696) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12953575601) (lf 105785658228184424395685918) (lf 3211535)) (node (lf 483373) (lf 44535120453641) (lf 16175112393) (lf 3293515)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 1679555) (lf 1958123)) (node (node (lf 95117487743109) (lf 1491107) (lf 95117487743109) (lf 95117487743109)) (lf 32988906012708) (lf 114912724066449) (lf 811059)) (node (node (lf 1237015) (lf 16644489336) (lf 1237015) (lf 1237015)) (lf 103916399665309) (lf 549490837693284378) (lf 140204578824415)) (node (node (lf 6510092321) (lf 14362173526) (lf 6510092321) (lf 6510092321)) (lf 55531042086981) (lf 17248821465) (lf 3309861))) (node (node (node (lf 4630683653) (lf 116557896908816) (lf 4630683653) (lf 4630683653)) (lf 4228243471) (lf 15906513101) (lf 139104396091565)) (node (node (lf 44533509398537) (lf 16644333688) (lf 44533509398537) (lf 44533509398537)) (lf 16711606453) (lf 102157552558725185994768402) (lf 9224480056518695862450)) (node (node (lf 2214764553) (lf 139650862661696) (lf 2214764553) (lf 2214764553)) (lf 1564735) (lf 16980385949) (lf 141304358904033)) (node (node (lf 1859747) (lf 15772450916) (lf 1859747) (lf 1859747)) (lf 8412634141899923931268) (lf 59380406698020) (lf 3260721))) (node (node (node (lf 1543626759) (lf 125354795368476) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 14027448519) (lf 110620845065368920025317422)) (node (node (lf 1812127763) (lf 1925288) (lf 1812127763) (lf 1812127763)) (lf 4228341787) (lf 52232641470535) (lf 16577781943)) (node (node (lf 270231922305826828) (lf 16107044931) (lf 270231922305826828) (lf 270231922305826828)) (lf 140200551833775) (lf 69825498701903) (lf 3318163)) (node (node (lf 1324114368627269666) (lf 16913358972) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 127008023060679) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 1140924423) (lf 14227767326) (lf 1140924423) (lf 1140924423)) (lf 132504104607889) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 5704687637) (lf 15772057652) (lf 5704687637) (lf 5704687637)) (lf 35738221977645) (lf 9076798002144061472918) (lf 68727732019261)) (node (node (lf 18144022470673) (lf 136352864600136) (lf 18144022470673) (lf 18144022470673)) (lf 9445602264933595480224) (lf 123710025162959) (lf 3162391)) (node (lf 10994736881380318609442) (lf 43985364631560) (lf 15369576617) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 1794255) (lf 68727060930661)) (node (node (lf 17043571204103) (lf 1335363) (lf 17043571204103) (lf 17043571204103)) (lf 12685058213) (lf 132506252353737) (lf 2056437)) (node (node (lf 5838725143) (lf 13087801408) (lf 5838725143) (lf 5838725143)) (lf 139101174472885) (lf 16846119067) (lf 9445881521099734106302)) (node (node (lf 123705863938193) (lf 138552827412566) (lf 123705863938193) (lf 123705863938193)) (lf 97926681115943859833552900) (lf 9445746397715736690848) (lf 3227943))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 1679501) (lf 130307497500845)) (node (node (lf 2951695242168969052168) (lf 12080971828) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12953493673) (lf 14698602707) (lf 16980549845)) (node (node (lf 1476558856) (lf 14228676692) (lf 1476558856) (lf 1476558856)) (lf 69823350956079) (lf 16980222109) (lf 141304224686273)) (node (node (lf 55528894275589) (lf 139653278580836) (lf 55528894275589) (lf 55528894275589)) (lf 47834058006599) (lf 15906676901) (lf 3227955))) (node (node (node (lf 2582715319200744800263) (lf 131951865233436) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11215908654132681342992) (lf 16040714439) (lf 140203907735759)) (node (node (lf 12013723795) (lf 17047027838) (lf 12013723795) (lf 12013723795)) (lf 16845873339) (lf 47834259308566) (lf 8523849851)) (node (node (lf 34636831121435) (lf 16912449603) (lf 34636831121435) (lf 34636831121435)) (lf 35738356260897) (lf 52232909938719) (lf 3211529)) (node (node (lf 6715398561535624495238) (lf 138554572243056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023044231) (lf 15504023721) (lf 3211591))) (node (node (node (lf 4899086345) (lf 15435874334) (lf 4899086345) (lf 4899086345)) (lf 3557187603) (lf 53331750363153) (lf 62129789829168)) (node (node (lf 83418980840616371454885892) (lf 12886392896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723839311917) (lf 136903762043093) (lf 8389492796)) (node (node (lf 4362346527) (lf 123159530176596) (lf 4362346527) (lf 4362346527)) (lf 680003) (lf 140202699579599) (lf 3326231)) (node (lf 1433763) (lf 13490512009) (lf 16711753897) (lf 3277139)))) (node (node (node (node (lf 1335443) (lf 9663922192) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 1679437) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 14228414548) (lf 96216999387271) (lf 96216999387271)) (lf 12282388631) (lf 8855446076609906966728) (lf 2023635)) (node (node (lf 118209782145159) (lf 123158187999296) (lf 118209782145159) (lf 118209782145159)) (lf 139100905971885) (lf 16980336853) (lf 9408965512754617893054)) (node (node (lf 123158188531868) (lf 15033262176) (lf 123158188531868) (lf 123158188531868)) (lf 125908377215173) (lf 15504023779) (lf 3195179))) (node (node (node (lf 13221666949) (lf 12215091228) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 6376005711) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 1597608) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136352328237224) (lf 5704925252) (lf 16443416757)) (node (node (lf 10404368998033204142098) (lf 15033983072) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11732417495893935505438) (lf 1135026967093543068) (lf 9482761497348356702400)) (node (node (lf 99517413499013) (lf 136354877866086) (lf 99517413499013) (lf 99517413499013)) (lf 56629748359175) (lf 60480052543558) (lf 3309885))) (node (node (node (lf 10134610055) (lf 1335326) (lf 10134610055) (lf 10134610055)) (lf 132504104607919) (lf 8781650092566125265038) (lf 140203773452463)) (node (node (lf 3556941843) (lf 13087703092) (lf 3556941843) (lf 3556941843)) (lf 9224227824150620029082) (lf 119311441649815) (lf 8523833403)) (node (node (lf 34636696838159) (lf 116561655005256) (lf 34636696838159) (lf 34636696838159)) (lf 35738289143840) (lf 69825364418591) (lf 3178765)) (node (node (lf 1384613) (lf 139654889193596) (lf 1384613) (lf 1384613)) (lf 8486466157489704943750) (lf 16711999689) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 16643981342) (lf 92918464454789) (lf 92918464454789)) (lf 12148170899) (lf 101553901283135817486237712) (lf 17248952559)) (node (node (lf 99516339626117) (lf 14228570196) (lf 99516339626117) (lf 99516339626117)) (lf 68723570810909) (lf 123709622493385) (lf 2089087)) (node (node (lf 53330676293663) (lf 15772319828) (lf 53330676293663) (lf 53330676293663)) (lf 1728707) (lf 6510329936) (lf 3293467)) (node (lf 1417261) (lf 630851) (lf 1117024664419893416) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (lf 4094009381) (lf 876635) (lf 876643)) (node (node (lf 9887797121270329483268) (lf 12080021539) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834773) (lf 123709085573265) (lf 1007699)) (node (node (lf 954848892909928580) (lf 1491051) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115557187765) (lf 1794139) (lf 69827176546366)) (node (node (lf 53330676293661) (lf 123159664394326) (lf 53330676293661) (lf 53330676293661)) (lf 55531042054213) (lf 141302345490649) (lf 3178789))) (node (node (node (lf 2483101701) (lf 105562780467216) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 486432745389064204) (lf 110016824868412175078228012)) (node (node (lf 26939175837705) (lf 1335403) (lf 26939175837705) (lf 26939175837705)) (lf 9076653868811560468630) (lf 5704933395) (lf 1859795)) (node (node (lf 2214780949) (lf 131954281152576) (lf 2214780949) (lf 2214780949)) (lf 9298023808194401632412) (lf 15101239453) (lf 141304358969585)) (node (node (lf 1351843) (lf 139653010145376) (lf 1351843) (lf 1351843)) (lf 125908377182341) (lf 55531981545509) (lf 3178801))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 7449862223) (lf 69826572574767)) (node (node (lf 1543675923) (lf 15302197348) (lf 1543675923) (lf 1543675923)) (lf 4094124059) (lf 14295802005) (lf 17114783959)) (node (node (lf 119859250954395) (lf 876611) (lf 119859250954395) (lf 119859250954395)) (lf 140200686117047) (lf 53332690001999) (lf 3252619)) (node (node (lf 1368103) (lf 16643981419) (lf 1368103) (lf 1368103)) (lf 98531217785703672605851654) (lf 16040911015) (lf 3350935))) (node (node (node (lf 13356032135) (lf 548894) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 62127843434513) (lf 9372022478413690945710)) (node (node (lf 5704491029) (lf 125356405981236) (lf 5704491029) (lf 5704491029)) (lf 33539064504349) (lf 8191327264458147414166) (lf 17114816699)) (node (node (lf 3468267126628559273998) (lf 13422649416) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 12953575585) (lf 105785658223678075989245982) (lf 3293455)) (node (lf 483375) (lf 44535120437257) (lf 16175112361) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 1794253) (lf 1925347)) (node (node (lf 95118293082253) (lf 12885426211) (lf 95118293082253) (lf 95118293082253)) (lf 32988906012692) (lf 132506252353741) (lf 679987)) (node (node (lf 2080563219) (lf 16912924796) (lf 2080563219) (lf 2080563219)) (lf 139100906021045) (lf 1827035) (lf 140204578824383)) (node (node (lf 53330676293649) (lf 15772336214) (lf 53330676293649) (lf 53330676293649)) (lf 55531042021381) (lf 15101272225) (lf 3326245))) (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 1679557) (lf 132507057627309)) (node (node (lf 44533509529617) (lf 16912449571) (lf 44533509529617) (lf 44533509529617)) (lf 12953510057) (lf 14430150867) (lf 16980582645)) (node (node (lf 17593662603272) (lf 13422362691) (lf 17593662603272) (lf 17593662603272)) (lf 35738356244511) (lf 16980287693) (lf 141304358904001)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 8412670170696942895236) (lf 55531914428452) (lf 3309873))) (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 14966989007) (lf 110621361578709332567638062)) (node (node (lf 5570224147) (lf 16107503728) (lf 5570224147) (lf 5570224147)) (lf 8254906427) (lf 52232641372183) (lf 16577650871)) (node (node (lf 88521223397517) (lf 16107724912) (lf 88521223397517) (lf 88521223397517)) (lf 864796144299327662) (lf 53332689936415) (lf 3326211)) (node (node (lf 127005875314855) (lf 17046683755) (lf 127005875314855) (lf 127005875314855)) (lf 118210990497927) (lf 16175128805) (lf 3293509))) (node (node (node (lf 4899020807) (lf 14362001438) (lf 4899020807) (lf 4899020807)) (lf 8855301943827497320616) (lf 53331750395921) (lf 62129856716849)) (node (node (lf 29139004465157) (lf 131953475846196) (lf 29139004465157) (lf 29139004465157)) (lf 35738221977629) (lf 9076798001593970114710) (lf 8389607532)) (node (node (lf 35736342749213) (lf 138551887888456) (lf 35736342749213) (lf 35736342749213)) (lf 1597507) (lf 140202833862871) (lf 3227927)) (node (lf 1433773) (lf 43985364615176) (lf 16712081609) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 1925327) (lf 62129722662989)) (node (node (lf 25839664226311) (lf 1597603) (lf 25839664226311) (lf 25839664226311)) (lf 12685058197) (lf 123709085524113) (lf 2007267)) (node (node (lf 5838659591) (lf 109964048269376) (lf 5838659591) (lf 5838659591)) (lf 106115557073053) (lf 15101288661) (lf 9445881521099733975230)) (node (node (lf 123708011454621) (lf 139652339056726) (lf 123708011454621) (lf 123708011454621)) (lf 117111747322053) (lf 1859683) (lf 3309863))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 15906480269) (lf 8855504637150434525356)) (node (node (lf 2951695242168969035784) (lf 1491112) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16711590057) (lf 14430134419) (lf 16980549813)) (node (node (lf 2147663880) (lf 14362001475) (lf 2147663880) (lf 2147663880)) (lf 69823350956063) (lf 1135030266031145164) (lf 141304224555201)) (node (node (lf 10773132750418740527108) (lf 15435915366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56630151028807) (lf 15369543845) (lf 3277107))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 11216124826914795126800) (lf 13893165199) (lf 140203907735727)) (node (node (lf 7748434236364146507923) (lf 12215287860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845889723) (lf 51682885550102) (lf 8389615707)) (node (node (lf 34636831121431) (lf 16913031292) (lf 34636831121431) (lf 34636831121431)) (lf 35738356162593) (lf 69825364451359) (lf 3227913)) (node (node (lf 8486322024707362447522) (lf 139654083887216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 7896134315035445444742) (lf 16712081639) (lf 3227975))) (node (node (node (lf 9740205138888510980100) (lf 876574) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11289668610479358230546) (lf 62127843385361) (lf 62129789599792)) (node (node (lf 99516339626131) (lf 1491011) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311901) (lf 123709622509769) (lf 16980599021)) (node (node (lf 6509830175) (lf 125358553464916) (lf 6509830175) (lf 6509830175)) (lf 811075) (lf 1008928926708973774) (lf 3195163)) (node (lf 1532079) (lf 13490495625) (lf 1117024664420122792) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 5436448837) (lf 68726792429645)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 12819292327) (lf 8265082710607389065360) (lf 2023603)) (node (node (lf 100065692762246) (lf 125357211287616) (lf 100065692762246) (lf 100065692762246)) (lf 139100905971869) (lf 14698586269) (lf 141304359002361)) (node (node (lf 303139) (lf 15772418144) (lf 303139) (lf 303139)) (lf 117111478853765) (lf 8634112179769926238370) (lf 3244331))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 7449747535) (lf 69826572574823)) (node (node (lf 7674638256168252850316) (lf 13423149128) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 136352328220840) (lf 5704925204) (lf 9298276040562678857908)) (node (node (lf 10404369013426501156891) (lf 15301640259) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11732696719070832476190) (lf 1826911) (lf 3162371)) (node (node (lf 125906229502117) (lf 138553901154406) (lf 125906229502117) (lf 125906229502117)) (lf 56630687948871) (lf 60480052543526) (lf 3326269))) (node (node (node (lf 11208351879) (lf 1376286) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 1712209) (lf 131407143362735)) (node (node (lf 5704425491) (lf 109963242962996) (lf 5704425491) (lf 5704425491)) (lf 1548349) (lf 122609976631447) (lf 17114833147)) (node (node (lf 52231030431767) (lf 117661166649416) (lf 52231030431767) (lf 52231030431767)) (lf 292768064666468384) (lf 69825364353055) (lf 3195149)) (node (lf 1450153) (lf 1646665) (lf 16711999657) (lf 3195211))) (node (node (node (lf 110510650499205) (lf 16912449566) (lf 110510650499205) (lf 110510650499205)) (lf 12550856883) (lf 101553901350691461298487312) (lf 17248952529)) (node (node (lf 117108525670533) (lf 14362787926) (lf 117108525670533) (lf 117108525670533)) (lf 68723570745373) (lf 136904298930389) (lf 69827243663423)) (node (node (lf 2214830097) (lf 131955623329876) (lf 2214830097) (lf 2214830097)) (lf 1859779) (lf 6510329888) (lf 3178785)) (node (lf 3288703013) (lf 745549) (lf 1117024664285675688) (lf 3342687))))) (node (node (node (node (node (lf 548871) (lf 3309933) (lf 548871) (lf 548871)) (lf 7315234853) (lf 12175328519692063703106) (lf 1007723)) (node (node (lf 9887797121271134789636) (lf 12080930868) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 29140480991253) (lf 132505178595473) (lf 1007667)) (node (node (lf 954862087519248530) (lf 1925302) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115557187741) (lf 6376087635) (lf 69827176415294)) (node (node (lf 4362346513) (lf 125358687682646) (lf 4362346513) (lf 4362346513)) (lf 46734143692805) (lf 141302345490593) (lf 3195173))) (node (node (node (lf 4630585349) (lf 9664225296) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 14027432133) (lf 139104396091621)) (node (node (lf 44531361882121) (lf 1925283) (lf 44531361882121) (lf 44531361882121)) (lf 12953510069) (lf 6107619411) (lf 1859763)) (node (node (lf 1543675913) (lf 136352327729216) (lf 1543675913) (lf 1543675913)) (lf 9298010295745849426076) (lf 16980385997) (lf 141304358969569)) (node (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (lf 8412670172896167502018) (lf 59930162274341) (lf 3211569))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 7449731087) (lf 69826438291535)) (node (node (lf 1812111379) (lf 15436415078) (lf 1812111379) (lf 1812111379)) (lf 8254890043) (lf 9002984002601856041108) (lf 17114783927)) (node (node (lf 1286173) (lf 1925187) (lf 1286173) (lf 1286173)) (lf 140200686117039) (lf 69825498701911) (lf 3260675)) (node (node (lf 56628003266567) (lf 16644923512) (lf 56628003266567) (lf 56628003266567)) (lf 98531217821735768159698950) (lf 15503777959) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 1597470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607913) (lf 53331750395977) (lf 1974385)) (node (node (lf 3556941829) (lf 126455917625396) (lf 3556941829) (lf 3556941829)) (lf 68723570860085) (lf 9076798002144061571222) (lf 9372081034554964132026)) (node (node (lf 1318945) (lf 15772221512) (lf 1318945) (lf 1318945)) (lf 17248559295) (lf 123710025195735) (lf 3277077)) (node (lf 876591) (lf 43985364631620) (lf 16711983305) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 1925325) (lf 2056427)) (node (node (lf 112710479126669) (lf 12886237248) (lf 112710479126669) (lf 112710479126669)) (lf 29140413874196) (lf 123709085556881) (lf 67076786634802)) (node (node (lf 5838659603) (lf 17047142526) (lf 5838659603) (lf 5838659603)) (lf 139100906021021) (lf 2056411) (lf 140203773386943)) (node (node (lf 87046201075363972919820304) (lf 131955757547606) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 97926090784102505085681668) (lf 17248821457) (lf 3162407))) (node (node (node (lf 10000343173) (lf 15771762704) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 13758931085) (lf 139104127590605)) (node (node (lf 1771031555610981269512) (lf 16912769148) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16711688375) (lf 14698586323) (lf 16712114389)) (node (node (lf 17593662603272) (lf 13423370312) (lf 17593662603272) (lf 17593662603272)) (lf 69823350956091) (lf 14295867549) (lf 141304358772929)) (node (node (lf 29140078338053) (lf 136354743648356) (lf 29140078338053) (lf 29140078338053)) (lf 8412670172895966150788) (lf 59380406452260) (lf 3326257))) (node (node (node (lf 4764917767) (lf 10469859356) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 16040730831) (lf 110621361574202983892762670)) (node (node (lf 3025491222364862709779) (lf 16644374648) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4501284810151336230938) (lf 51682885648454) (lf 2039929)) (node (node (lf 10537361549) (lf 16643981379) (lf 10537361549) (lf 10537361549)) (lf 1581121) (lf 69825498701855) (lf 3350935)) (node (node (lf 127005875364007) (lf 17047576702) (lf 127005875364007) (lf 127005875364007)) (lf 127008023109831) (lf 16711999717) (lf 3342661))) (node (node (node (lf 1140924421) (lf 15033171998) (lf 1140924421) (lf 1140924421)) (lf 1466419) (lf 62127843418129) (lf 62129722499121)) (node (node (lf 46732801187861) (lf 138550545711156) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311925) (lf 123709622509781) (lf 68727664902204)) (node (node (lf 53328528793629) (lf 139651399532616) (lf 53328528793629) (lf 53328528793629)) (lf 565315) (lf 140202833862863) (lf 3277079)) (node (lf 1417379) (lf 13490512069) (lf 16712081577) (lf 3162451)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 1794243) (lf 62129722662957)) (node (node (lf 9961593105863934074886) (lf 13423108168) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12148056213) (lf 132505178546321) (lf 2007251)) (node (node (lf 10256777031044682629126) (lf 116561118134336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 139101174472877) (lf 16980386011) (lf 9445881521099197104318)) (node (node (lf 123708011454609) (lf 125359358771296) (lf 123708011454609) (lf 123708011454609)) (lf 125907840344261) (lf 6913040483) (lf 3326247))) (node (node (node (lf 11074117765) (lf 11275567132) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 6493974569610265067656) (lf 12886278208) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711688361) (lf 14698569875) (lf 16443547861)) (node (node (lf 2147647496) (lf 14362894422) (lf 2147647496) (lf 2147647496)) (lf 69823216705567) (lf 1008926177527169180) (lf 141303419248833)) (node (node (lf 10773348923200854310916) (lf 15772467302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 56630687899719) (lf 9003074083391570215076) (lf 3178813))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 16040845519) (lf 132507191861423)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 12550824091) (lf 119311441748167) (lf 8389615675)) (node (node (lf 52229017165847) (lf 17046683715) (lf 52229017165847) (lf 52229017165847)) (lf 35738221944865) (lf 69825364418639) (lf 3293449)) (node (node (lf 8486285992611741450374) (lf 138555109113976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486430125394151096454) (lf 16175128777) (lf 3293511))) (node (node (node (lf 110510650499207) (lf 1925150) (lf 110510650499207) (lf 110510650499207)) (lf 12282405043) (lf 62128917192721) (lf 62129655382064)) (node (node (lf 117108525670547) (lf 1597622) (lf 117108525670547) (lf 117108525670547)) (lf 33538661785629) (lf 136904298930391) (lf 139105067180221)) (node (node (lf 35736342749201) (lf 126458065109076) (lf 35736342749201) (lf 35736342749201)) (lf 1614019) (lf 1843297) (lf 3244315)) (node (lf 1925295) (lf 7969930299079227113608) (lf 1080990369708572840) (lf 3244383)))) (node (node (node (node (lf 873787397950718084) (lf 11275468816) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 7315529805) (lf 68726792429613)) (node (node (lf 113811198713999) (lf 15033720928) (lf 113811198713999) (lf 113811198713999)) (lf 12819292311) (lf 1728595) (lf 2056419)) (node (node (lf 117657878806662) (lf 126456722931776) (lf 117657878806662) (lf 117657878806662)) (lf 139100905906333) (lf 16980336797) (lf 141304359002353)) (node (node (lf 319523) (lf 131956428636256) (lf 319523) (lf 319523)) (lf 125907571875973) (lf 1876069) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 6375989319) (lf 62129856897103)) (node (node (lf 7674638256168252850312) (lf 14228455508) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1531963) (lf 46734747664404) (lf 17114800375)) (node (node (lf 10404369013426366930962) (lf 15302418532) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115691405495) (lf 53332690034775) (lf 3187075)) (node (node (lf 125906229436549) (lf 139653412798566) (lf 125906229436549) (lf 125906229436549)) (lf 56630687883271) (lf 56631426072614) (lf 3211583))) (node (node (node (lf 13355835527) (lf 12080021534) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 53331750412361) (lf 140203773255855)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 35738222026805) (lf 118211661586583) (lf 16980599003)) (node (node (lf 2287540397372235497486) (lf 123158724870216) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 35738289045536) (lf 105784551419033653416149022) (lf 3293453)) (node (lf 1384585) (lf 44535120453701) (lf 15503794345) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 17046683678) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 123709085573321) (lf 17248952497)) (node (node (lf 117110136348821) (lf 15033876576) (lf 117110136348821) (lf 117110136348821)) (lf 95507501207548606221221916) (lf 136904298930377) (lf 69827243532351)) (node (node (lf 4362346525) (lf 136353669906516) (lf 4362346525) (lf 4362346525)) (lf 1613893) (lf 53332622835744) (lf 3211553)) (node (lf 4094042157) (lf 647235) (lf 1925227) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15d24eec3b7099d 0x1aa428882a509ba 0x1446075813089bb 0x13424efc6d30e0d) (w 0x1a1425d49e18942 0xd1c0fc49e38dda 0x1a1438343418682 0x279e2a484d493cb)) (q (w 0x138a4f4c0eb0519 0x6da4f5c6c50ae6 0x2c39e873f0f0a 0x27be31e870493db) (w 0x27c634d86a10e21 0x13424f9c0730269 0x128425e49f58d1a 0x27e636284e693ef))) (q (q (w 0x13aa4fdc6d30de1 0xf24272c4e50d36 0xe7426344eb8ad6 0x44c4f349fd8202) (w 0x27fe2cb85ba93cf 0x133a500c8170fb9 0x1a242d64a038d12 0x24542ef891e940b)) (q (w 0xf2c2744a07916e 0x282e36987029413 0x133c506c6850e05 0x28463698704941f) (w 0x1392509c6dd0df1 0xb6a50ac56d079a 0x205c3ba4a178dc2 0x2866195835e8eeb)))) (q (q (q (w 0x1f8a3a5c74b0ee1 0x7ac20387a10ff6 0x110c2238a0e8ee3 0x111e1e6801e8887) (w 0x1e8e0f5874f0f45 0x1db2507c68b0b59 0x18f4384476d9026 0x1dce3a787729437)) (q (w 0x22ae4558951003d 0x111a4a8c34903f1 0x1b64383444786f2 0x287e34684be943b) (w 0x19923d0c7a103d5 0x1a1c1474a2188a6 0x28964f284d09447 0x219e42d8867003d))) (q (q (w 0x1bc2513c2ed0519 0x184c3794a2985f6 0x28b628786aa9457 0xd82517c2ef13f5) (w 0x1a341464a3184a2 0x28d6238857e9467 0xd7a51bc2ef0de1 0x1b743884a39866a)) (q (w 0x28f640987429477 0x7e251fc00b0f3a 0x1f7a520c30d0636 0x28f6203800b147a) (w 0x16aa521c8130fbd 0x151c2674a458d06 0x29261c284ba948f 0xc3e187831f03f1))))) (q (q (q (q (w 0x1d3211dc23b0145 0x9ec06a431f8e9e 0x1d3e34485a88e9b 0x1b4c3764a4b8976) (w 0x293e36f86aa949b 0x15f2528c0ef0979 0x5d42be4a538316 0x245252bc85f14ab)) (q (w 0x130252cc91d070a 0x240447c8a5b870a 0x23cc15b88b494bb 0x298616e836a94bf) (w 0x298e48086131211 0xd6a532c4710b01 0x1b940fc4a6785de 0x29ae177836094d3))) (q (q (w 0x1bba536c2af1169 0x44c09a4a6f8c36 0x29ce0c58a6a94e3 0x15fa53ac10b0269) (w 0x39441c4a7788ee 0x29ee22e858094f3 0x1d0e3a287430015 0xa3c3a2c68d0979)) (q (w 0x29fe30986ec94fb 0x217a540c2dd0de1 0x184c4b44a8393ce 0xe144724a8592c2) (w 0x42c0984a8791ba 0x24041c288f89513 0x2a3615588b49517 0x2182547c4210dd9)))) (q (q (q (w 0x28fc0f54a9182ea 0x2a4e07584c0947f 0x233254ac2af116d 0x62c45e8a9794ca) (w 0x2a663948725116e 0x3ac54dc6870519 0x22cc54eca3705de 0x11c41f34a9f916e)) (q (w 0x1e763ce81ea9543 0x1bb2551c32b0e35 0x16a2552c4bd0d0a 0x1f7c2034aa78d06) (w 0xc1618281f88fbf 0x2aa618c830b03f1 0x12ec555c6850de1 0x2abe0ba8862955b))) (q (q (w 0x2a5e54b8ab18316 0x2a4a559c18b14c9 0xe141f34ab5870a 0x2ae650f828e956f) (w 0x20255dc54f10b9 0x3ac14740318062 0x2afe0c58580957b 0x207a53cc0eb14f1)) (q (w 0xdfc25f4ac180e6 0x2b1634387069587 0x1cf639f873d0015 0x15f239fc17510f9) (w 0xd143894ac78302 0x2b2e07589f69593 0x15f2566c6d314fd 0x183c5344acf8a7a)))))) (q (q (q (q (q (w 0x6740d08abc94d3 0x2b4e06b813095a3 0x218256ac6dd0e25 0x1c409b4ad78226) (w 0x2b6e15b8a6c95b3 0x2a3256eca351211 0xb4c1924adf856a 0x39c09b4ae18432)) (q (w 0x2b962a4886095c7 0x2b9e14686870de1 0xa32574c26f0519 0x2172575c0e305f6) (w 0x36c0984aed82ea 0x2bc6089885c95df 0x1aaa579c32b06b5 0x217a57ac4b104fe))) (q (q (w 0xac44684af782ea 0xac44594af9921a 0x2b7e56f88b295f7 0x5ec42e4afd8562) (w 0x2c0625684e695ff 0xb5e16c82d70d55 0xb6630d82f90ddd 0x28062038a010fe9)) (q (w 0xd2438d45658aca 0x69c0fa86e503a6 0x2c1617d883c9607 0xca2182c3110609) (w 0x1bba188c32303e2 0x12b4263432385de 0xbd40bf83608653 0x156c19a8706960f)))) (q (q (q (w 0x2c2e34585aa9613 0x2c361db855b09a9 0x2c3e26986890b75 0xfaa588c0e51075) (w 0x18f43814b1388ea 0x3c006811e962b 0x2c6632d81f8962f 0x138a58dc56b09c5)) (q (w 0x13a258ec4b30ace 0x1b3408c8b1f896a 0xd142b687149643 0x272c1824b238d9a) (w 0x44c43543058626 0xc1c18a81f8964b 0x2c9e2cb85bc860f 0x1dc23e4c8170f91))) (q (q (w 0x16fa594c6470c92 0x1a0c2dd4b2b8d12 0x120c2b58592965b 0x2cc630986ee965f) (w 0x16ba599c3b10b95 0xf942d74b358c26 0x2ce61db84d4966f 0x2c8a580c4ef1601)) (q (w 0x1840e94b238e5e 0x1be2030c2390546 0x156c4ef41d38c4e 0xa8e18f800a8473) (w 0x170218fc56d09c9 0xd2c4a84b3b876e 0x25462b689f88697 0x30259ec63d0ce5))))) (q (q (q (q (w 0x165c2df4b3f8932 0x2c225a1c3b71683 0x540904b098da6 0x8dc53441218246) (w 0xc5c18481f88247 0x7b40fa83268613 0x243417a883a864f 0x1c5432a8a68968b)) (q (w 0x290c3e54b478e32 0x1c623e5c391080e 0x70a38bc7170d32 0x8ea01bc0370426) (w 0x69c030405d80ba 0xde0d2803680c3 0x1b9a0e1c1a703a9 0x182c33241d58c1e))) (q (q (w 0x8ee1bc83da8427 0xf5a1edc60b0cc1 0xdf42ce43d786f2 0xf561bc83d48b3b) (w 0xeba1d3c377074d 0xddc1d443af86ee 0xeae1bb83aa8753 0x13aa1d6c3770759)) (q (w 0x69c0eb44eb89ea 0xf661bc83d883af 0x18d2330c60b0cc5 0x182431b46358c12) (w 0x18e630486388c6f 0x28820e0c1a50381 0x1bdc57046638c16 0x189630086248ccb)))) (q (q (q (w 0x1882311c6010c45 0x67c0e446218c02 0x67e0cf81ca8393 0x12aa0e5c1a104e9) (w 0xdbc1c9427586e6 0xe461b783908727 0xf1a1e1c3710785 0xdc41e043c786e2)) (q (w 0xf161b883c48783 0x19320dac19d0369 0xdbc1c744ab8c06 0x1936301864e871f) (w 0x1662325c6030c95 0x6740db45998c0a 0x193e27a8a14836f 0x1372373c1131619))) (q (q (w 0x155c22144dd8d36 0x1bde3018b288887 0x2a38cc19d13d9 0x1d0400547498e92) (w 0x2e3a3800a8e83 0x7aa3a3c79903d5 0x1e7c0f547998f36 0x1e6e3d981ca83d7)) (q (w 0x72a3cfc7b50395 0x1f6c20341cb8f62 0x1ece3ee84068f63 0x101a3dac7e1080d) (w 0x1f9420347db8fc6 0x1f763f88274880f 0x9d23f0c7f304e9 0x20042cc42758fde))))))) (q (q (q (q (q (q (w 0x16663ff85988fc7 0x1daa3b0c8150ec1 0x20543c7476b902a 0x1f4640a87d08f1f) (w 0x72a3a3c8150e8d 0x20543d841cb902a 0x9d640a82748f63 0x1d722ccc8150b31)) (q (w 0x205c3c3475d902e 0x1f9640b88048f0f 0x1e623a0c8170e81 0x205c3d94799902e) (w 0x1d5640987548f67 0x1e4a3c4c8130f11 0x204c3ea47939026 0x1e6e409879a8fab))) (q (q (w 0x1eaa3eec8130fb9 0x203c00547ab901e 0x7ae40781ea8017 0x1d5a3dac80f0f69) (w 0x1fec3af47578ff6 0x1d963fd87648ebf 0x1e0a3bdc7fb0ef5 0x1fec3e647838ff6)) (q (w 0x1f5e3fd87d68f9b 0x1fe23f5c7fb0fd5 0x1fec3a447ef8ff6 0x1f6e3fd87da8e93) (w 0x1e323e1c7c50f85 0x1f143cb478d8f8a 0x1d663e287588f2f 0x1ef23b4c7c50ed1)))) (q (q (q (w 0x1f143d747bd8f8a 0x1046208801e8f5f 0x7a1bdc37b003d 0x252400f437786ee) (w 0xdb61b6801e8f8b 0x7a1bcc379003d 0x102c00f437d86fa 0x105e20b801e8817)) (q (w 0x7a3f8c8bb003d 0x24bc00f47f3927e 0x1fee499801e8ff3 0x7a3ffc913003d) (w 0x256400f480192aa 0x203e4a6801e900b 0x7a409c937003d 0x250c00f481591ee))) (q (q (w 0x22ee49d801e902f 0x7a46dc8db003d 0x210400f48299052 0x7600e8418803f) (w 0x1062420c8950831 0x6420c40138026 0x106645388408033 0x1f122cec1ab0b39)) (q (w 0x224c1b647c5914a 0xdf60d5837c86db 0x16623f1c1a30fc5 0x220c3f841a38346) (w 0x1fc645087f28b33 0x1fea3f9c8970ff1 0x223c3ff47f99136 0x1ffe45788008ff7))))) (q (q (q (q (w 0x203a400c8b11009 0x227440948059152 0x204e4458814901f 0x22ea40ac8a3102d) (w 0x221c46d4817913e 0x207640e88289083 0xa3a00fc835003d 0x18442db48298d16)) (q (w 0x283c14548958de6 0xbb41778856914f 0x9cc1388a3e9177 0x6400e88aa91b7) (w 0xd82455c9c70026 0xcd41ad48f785da 0x239a497c2ed1227 0xd32499c8dd076e))) (q (q (w 0x1b7451d8715047e 0x12a41dc8742926f 0x239a49dc4d109aa 0xd7a49fc8ed0c7a) (w 0xbd441c494384a2 0x18ec382494985de 0x25563e3838e929b 0x25662d586830dd9)) (q (w 0x271e25284a31479 0xfb24f6c0e50981 0x287c1464a1588e2 0x28fe36e87149443) (w 0x101a521c5411439 0x1a3a570c46308d6 0x1b643814b0d8dfa 0x2d2630a86709653)))) (q (q (q (w 0x15f2594c5411651 0x14f43884b4b8a86 0x1c042bf4b4d8c76 0x18043018672969f) (w 0x45c005876e96a3 0x2d4e04e80188edf 0x2d563ed88070c49 0x28fa5abc5410af9)) (q (w 0x16943474b598d8a 0x21841a2887e96b7 0x374086813096bb 0xc0c0f587b896bf) (w 0x1d9e00587668607 0x1d225b0c3c913d5 0x18f42dd4b6381b2 0x1fea5b3c59716cb))) (q (q (w 0x2da60098019003a 0x3025b5c5a70ced 0x1f40604b6d8112 0x1c8c51f4b6f8112) (w 0x2dce235858096e3 0x4d25bac3370e0d 0x184c2d44b778222 0xdd449e895316f3)) (q (w 0x1bbc4e44b7b86de 0x2cc25bec6010c0e 0x184c4ac4b7f8da6 0x2e0e30386ec9703) (w 0x27ec37886d50ac9 0x2e1e36b86f0970b 0x1aec4fe4b8985d2 0x884112870493fb)))))) (q (q (q (q (q (w 0xdcc1b784ba9717 0x8841128708971b 0x28f60888a3c971f 0x2e4614c82770575) (w 0x18043d888030c45 0x2e563a387a49727 0x11ec5cbc7b10fcd 0x1b241e584e29733)) (q (w 0x2e7610186229737 0xac1c782a30f9d 0x13c42734b9f86de 0x1c7c51d4ba1895a) (w 0x2e9630285aa9747 0x16fa5d3c71f16b1 0x28f42b24ba98d16 0x1ebe3d78406947b))) (q (q (w 0x1bca5c1c6011705 0xe2c5254bab83fe 0xb8c5c34bad8c3a 0x107455386ec975f) (w 0x1d9c0794bb18c3a 0x2ece02785be8ecf 0x2ed6112821f164d 0x271a5dbc5970b55)) (q (w 0x2e3425e84c10716 0x2eee22285ba9773 0x1345d94bbd887e 0x2efe3a187a89767) (w 0x16a25cec41f1739 0xcec3824bc18b2e 0x181c30187029787 0xcbc36d8706978b)))) (q (q (q (w 0x2f263288716978f 0xd6a5e5c5971765 0x10f43814bcd85ba 0x2e925e7c54b0afe) (w 0x7fc3774ba58c02 0xcbc1ad4bd18c3e 0x2f562d1868e97a7 0xd6a5ebcaa70ddd)) (q (w 0xfb25ecc2e3065a 0x29145e84bdb88e6 0x2eae1018baa97a3 0x1c5438d86510e75) (w 0x12b42788a0897bb 0xc4c457830497bf 0x2da64918b68860b 0x2f8620e841f1495))) (q (q (w 0xd825f1c6d10e35 0xcc41af4be585ea 0x180430285a897cf 0x2fae36d870497d3) (w 0x2fb6263842d0a71 0x284a5f7c6531475 0x741bc4bf18c56 0x107420f89e297e7)) (q (w 0x1f6c403862097eb 0x2fe6408864a97ef 0xd7a5e9c2e317a5 0x644074bfb8666) (w 0x2ff64c6801d0026 0x1dc2079c0c501e5 0x1f0419e4bff975e 0xf3408d84e8867b))))) (q (q (q (q (w 0x12b427647c18d9a 0x300e5e387709803 0x2d1a602c4a30975 0x2f42603c72d0682) (w 0xfa25e8c20303fa 0x12b45cd4c098712 0xec42724b9b89e2 0x131c21683aa9817)) (q (w 0x303e37086f8981b 0x15f2608c43b0af9 0x4c1d54c138a9e 0x1f6a60ac4c7085a) (w 0x1f7a60bc54b0a82 0x284a60cc54b0a82 0x114c38d4c1b8e3a 0x307e225849a983b))) (q (q (w 0x7e2236c46d0b01 0x13b2610c26304b6 0x30960858c238762 0x7a613c6131495) (w 0x2fca614c0ff0202 0x16025f9c3c9079a 0x10742d44c2b95c2 0x30be07c8378985b)) (q (w 0x1bb24fec4ad13f9 0xbcc1b04c318daa 0x30a607c8c289867 0x131a2cec60d0b39) (w 0xfbc1bc8c3581f2 0x30de4fe84ad079a 0x28ec61cc23f07b5 0x10c460d4b5996b2)))) (q (q (q (w 0x30f636989ee9877 0x152c60c87d50785 0x310628781d4987f 0x310e1e6811b09c9) (w 0xa62622c3af07ed 0x1cc5ed4c47898a 0xf9c21f857e97b7 0x231415489009893)) (q (w 0xd2c32a8be29897 0xb7418c8aa90de2 0x31363c681b497c7 0x8142d484070712) (w 0x256437986830daa 0x150c3b84c4f8dda 0x2d145f28b85176a 0x222448288f51076))) (q (q (w 0x3122628c57d175e 0x3cc09a4c4988be 0x3ce1c483e5026e 0xa8c0618b530b31) (w 0x1a4038806d0176 0x2d4e45c88811196 0x4d41f48111078d 0x1aac53481bb16a6)) (q (w 0x87407985ad0b2a 0x1ecc3b887690fa6 0x147442e8543080e 0x2e440d680370a5e) (w 0xa0425c84ad01fe 0x220446488830d8a 0x207c233845f1172 0x3ce0a388bd08e6)))))))) (q (q (q (q (q (q (q (w 0x271c51e806d0269 0x12ec06e80e90946 0x3ca3b4c3850982 0x220c13b86c517c6) (w 0x14f445b8baf1196 0x22fc1408c4f0c3e 0x160422f84670ed2 0x220445c88bd0afa)) (q (w 0x1dc2079c6fb1192 0x2e141ad85430442 0x3cc41b8be505ea 0x117c2338c4f0c3e) (w 0x16e45d785810afa 0x22e445b88bd0bf2 0xa0415488c91102 0x1a3c2838bfe81e7))) (q (q (w 0xd6c1af86eb176a 0x9bc351871b0656 0x1bae30f853d0b2e 0x1aac14c86d11501) (w 0x314425680ff0dd6 0x313c3b4861f11f6 0x16042be845f08ce 0x23d436286fb0502)) (q (w 0x16744818889120a 0x23e447985d903b6 0x19fc33d80f3116a 0x15dc39d87390cfa) (w 0x30dc27140f39896 0x2f9a33dc4ad09e2 0x15945ff867d848e 0x2ba33fc43b1732)))) (q (q (q (w 0x11ec123806b012a 0x1f9c0f5800b010e 0x3740e5879f0eb6 0x12ec25e868f071a) (w 0x2ebc33f84a30daa 0x2f4461940958876 0x91e07284bc8397 0x72c33f80950946)) (q (w 0x2ec429e867b117e 0x231c2cb85810afa 0x232444088b9116e 0xa042f885d71106) (w 0x1bec39d83dd0cce 0x312c2bb87390d8a 0x2ed41af409581e6 0x72e1da8bba81e7))) (q (q (w 0x11ee1c1861d0b51 0xf1a33dcb8d1261 0xf9a33fc3e700da 0x19fc1f646eb876a) (w 0x1d6e5de857e8cff 0x201a3b4c0510785 0x28f631083910f9a 0x16025a9c6d50de1)) (q (w 0x2e5412a4b859822 0x10f421c85ba972b 0x2523adc75b1763 0x202c25540959562) (w 0xdbc1f3892c9563 0x9341b04bbb86e2 0x2ef62a6857e849b 0x6d25f1c57109c5))))) (q (q (q (q (w 0x3a42604be5840e 0x114c1eb4bff871a 0x217261bc5c31823 0x11cc2bf4c4f8a92) (w 0x6142be4c518312 0x315623f859298a7 0x8ea62bc63d1415 0x1abc263423b88a2)) (q (w 0x316e3638ad498b3 0x28aa62ec38507d1 0x1c8c56a4c5f85de 0x318e23b867698c3) (w 0x1602632c5490af9 0xed42dd4c6788ee 0x153c50d4c698c7e 0x1e345704c6b866a))) (q (q (w 0xe340da85811696 0x1cf43e3839098db 0x31be2a4857a8723 0x13a2595cb2b13b9) (w 0x3d42cc4c71895a 0x13e627c88bc98e7 0x31d608080f90b31 0x2e4a63bc38513d9)) (q (w 0x4541514c79840e 0x1f7c203893b021e 0x110e221844898f7 0x1f7a224c6430766) (w 0x31fe0da8c7d8f12 0x28fa640c4090a6d 0xe142d64c838d7e 0x1ca63948714990b)))) (q (q (q (w 0x75a643cabb11a5 0x1cc58942318462 0x31ce07d8c729627 0xd82644c53f0af9) (w 0x164a645c2f31756 0x12f2646c4f50926 0xcac5084c8f8a0e 0x3ac25f4c918c76)) (q (w 0x139a649c36f06e6 0x1b4c3474c95823a 0x32660718130992f 0x62c0984c9b8302) (w 0xdbc1b88aa0993b 0x327e64989309543 0x32861b98371148d 0x328e1b9837109a5))) (q (q (w 0x194c652c56f0e2d 0x32a60778a26994f 0x131a504c6c91411 0xc5c37c4cab8736) (w 0x18c435886dd195b 0x32c63c481b6995f 0x13a2659c4850b25 0x139a65ac4e708a2)) (q (w 0x320a65bc6c109e6 0x10b42634c838e3a 0x32ee177828a9973 0x15f265ec573196d) (w 0x18ec2dd4cbf82f6 0x138c03184e69983 0x1b0425684f31987 0x1c4461c8714998b)))))) (q (q (q (q (q (w 0x33260e18066998f 0x29da655c6b71955 0x1a846614a778312 0x5fc1ad4ccb8d32) (w 0x333e0b9835a999b 0x303a668c5e51171 0x8cc3404c0f8c4e 0x334e10d86368467)) (q (w 0x33561b7837107d1 0x1c5a0e9c6b103a5 0x325a66bc44d089e 0x29ba64bc37506e6) (w 0x11d433a4a6f85e6 0x86431b4cd984a2 0x33762598cc299b7 0x124466fc08f0181))) (q (q (w 0x25144488b9499c3 0x2e560c2835a9123 0x16a2671c3d709c5 0xd6a672c37506de) (w 0x12cc2734ce782f6 0x33ae36682a499d3 0x24ba676c2290955 0x15b4388492f82da)) (q (w 0x2fbe2b78bee99df 0x2d961ba837116c9 0xdcc269811310c9 0x22e2678c93506e2) (w 0x1ba439c4cf38bb2 0x184410386810c46 0xdd41b78ce50b5a 0xfee4a586cf07f6)))) (q (q (q (w 0x1bec1fd8cd11279 0x1e5c3f288110956 0x8a422e81c90f22 0x16fc5dd82690c76) (w 0x335403988270b76 0x252c45c8cf31282 0x13c449c892d1542 0x1c1ff837109de)) (q (w 0x19ec678834f06ea 0x19ee18e829887f7 0x1f9647a82ad1171 0xfda1fdc3fb1222) (w 0x743fc482780fa 0x33464bd80190026 0x2f7a672c2370cc1 0x8a40e44bdf8d92))) (q (q (w 0x1bb2678c5bb0b7e 0x3e43a64cf38c32 0x122400c4cf58962 0xd2c62d4cf788fe) (w 0x33e60b48c9898b7 0x2f8a46dc8db0519 0x1bc25f1c6c50966 0x5e42bf4cfb85f2)) (q (w 0x44c2684cfd88e6 0x340631985b699ff 0x1bca658ccb10f39 0x11641ed4d03840e) (w 0x340c1454d058482 0x68465d4d0385f2 0x2892683c885033a 0x2202512c55b066a))))) (q (q (q (q (w 0x5b41ad4d098552 0x27f627889fc9a17 0x2892686c2f506b5 0x14f42684a258226) (w 0x28342684d0f8e36 0x12b42788caa9a23 0x342668488889a27 0x345632886c315a9)) (q (w 0x345e23b818d0b01 0x1f8268cc42107cd 0xec418f4d1b8f6a 0x1c6c35084ec9a3b) (w 0x348629e8b149a3f 0x348e36985470e05 0x19c2692c17d026d 0x34246834d278c76))) (q (q (w 0x223415688809a0f 0x3192440c8891a0e 0x2b44442488982ea 0x1954184488d9a12) (w 0x14f422e857e95a3 0x38c29888329a0f 0x22640ce81a1051e 0x221444088ad111a)) (q (w 0x12545b7419d9a12 0xdd43f141a18326 0x68e1ba81a28fc7 0x306a419c43519a5) (w 0x19bc5ce48818d5a 0x22362568cb6910b 0x345244cc723195d 0x12b465e48ad8e3e)))) (q (q (q (w 0x1ca635f8728973b 0x19f2607c6b1181d 0x18045aa467d82ee 0x2d663628b5896ab) (w 0x112260dc24f1865 0x1b0c5ee44498aae 0x41c007810897bb 0x4262308448820f)) (q (w 0x2d8a224c0d1163d 0xa3a58fc19d01c2 0x6741c84b638366 0x30ce3908a3a8723) (w 0x134a657c52b1079 0xedc65bc4a9021e 0x9544488bbe997b 0x16d41d54bbf833a))) (q (q (w 0x16ea01eccb9007a 0x334e2cb85b5876e 0x342636e86c70d55 0x72268ac6890979) (w 0x43c2684d29808e 0x1ecc3fa85609a57 0x34b61db84d28feb 0xe0c697c6150b51)) (q (w 0x4046174d318d12 0x1b1425984ec985f 0x153c2a489949a67 0x21b42a3887e9a6b) (w 0x152451a4d359a6a 0x34e64fd887e9a6f 0x2cc269dc54910ed 0x60c4184a45948a))))))) (q (q (q (q (q (q (w 0x5e440c41839036 0x2c620c1c18302de 0x2c6636185cb0c16 0x13b269ec71d1475) (w 0x15ea69fc6c50ada 0x8a433a4d418a0e 0xbcc3784d43843e 0x9360c3824c9a8b)) (q (w 0x16602a805909c9 0x16ac21086170ee1 0x2c726a3c19d0b5a 0x209a58ec6c90796) (w 0x1dc6224827873a 0x15443814c45801a 0x156c6884d498db2 0x154c2684d118226))) (q (q (w 0x155c3b84d4b8226 0x27a26a6c19d0aa2 0x5cc09a49e984e2 0x67437b4d4f8226) (w 0x1cf60ce873c8def 0x1d02005c19d0015 0x6744e34741833a 0xa8e0ce82a2938f)) (q (w 0x1d223a1c19d0e85 0x6743d04749833a 0x1e8e0ce87a28f43 0x1d1a3cec19d0f39) (w 0x6743cc4747833a 0x7ae0ce81ea8f33 0x2ee249dc19d1275 0x6743b74bb9833a)))) (q (q (q (w 0x300e0ce8c028edf 0xc0a3b8c19d0ee1 0x6743b34303833a 0x2e7e0ce8b9e8ecf) (w 0x236a63dc19d18f5 0x67465848db833a 0x32c619a8cce833b 0x16a26a8c0f70b31)) (q (w 0xcd46734d538706 0x355e3a487a09aab 0x35663a487950391 0x58e06280c702c5) (w 0x356e03a873d0ea1 0x35763ce87930391 0x19d269ec6bf1a79 0x6440b4d5f88e2))) (q (q (w 0x35864ce801d0026 0xdaa6b1c2a3080d 0x4642734d658322 0x31826b3c4b50d9a) (w 0x10a41fb4ad195a2 0xe5465c802f18c3 0x1b5430e87709ad3 0x35ae37886f30dae)) (q (w 0x35b60b8817d1061 0x35be07580e31089 0xa2c14680290e31 0x864107836a8e33) (w 0x1b4c14688f0841f 0x19c26b8c6f10d0e 0x35ce32187030876 0x5cc6bac1130261))))) (q (q (q (q (w 0x7b40fa83209aef 0x151429f87de8643 0x35ee0778ae69af3 0x358a6bec34b0e35) (w 0x156c67f4d7f8702 0x360e0e685ca9b03 0x182430786b50df1 0x361e2ad88769b0b)) (q (w 0x4ca6c4c1710269 0x186c3b84d8b81d6 0x232c15689069b1b 0x12b436686aa9b1f) (w 0x9dc306c60d0c1e 0x5740984d918d76 0x365636187129b27 0x272c6cbc53110a1))) (q (q (w 0x7dc1828d849b33 0x77446541f79396 0x36160b98a38860b 0x21da6cdc52312f5) (w 0x1b1c4834d9d866a 0xbb41778d989b3f 0x36860758a209b33 0x1c6a6d1c2890981)) (q (w 0x3696305860f0ada 0x36946d3cd9d139d 0x23ac15489069b53 0x81410585aa9b57) (w 0x183c3628cee9b5b 0xbbc1ac4cef8c16 0x36c60c5835e9b5f 0x36ce16f82eb0f45)))) (q (q (q (w 0x1dc26dac9e513b9 0x42c1524db785e6 0xedc5954db98656 0x6d43c4879c9657) (w 0x36f60b988769b77 0x183c1958d9f0e25 0x1b1c3884d9f8c16 0x37063d188109b7f)) (q (w 0x232a6e1c6410ee1 0x1bba6e2c9070562 0x127c25e4dc78da6 0x33c43a487949b93) (w 0x11c42a3857a9b97 0x373e2a788769b9b 0x374630b86150ee1 0x12fa6e9c05f07ad))) (q (q (w 0x375e0758dd5870a 0x182c30786c71591 0xfac1db898c9593 0x20bc24e807319de) (w 0x259c22e8415081e 0x10566c78922881f 0x1a3a24ec2ad1195 0x36c1398133019a)) (q (w 0x363e1f683890e86 0x2f962d68be50b51 0xa2a6ecc0db1ac5 0x191c3814ddb84e2) (w 0x2544c64ddd8a96 0x2563748dc5069e 0x165c5e8875b1ad5 0x251c2ff85e51356)))))) (q (q (q (q (q (w 0xd841ad82211386 0x232c20a818b05de 0x322c63f85ac9ad7 0x17fc1c28c0517fe) (w 0x31fe23d818b128e 0x12ac4058c890f65 0x2545a18cd30452 0x1d6c63f897b0d76)) (q (w 0x17944d5859708f6 0x62c4e189470bfe 0x1ba42bb87390df6 0x232c4758dc5069e) (w 0x232a04ac4151ad6 0x270c04a89b70bb2 0x4d45e58d8e812b 0x1e643d3825500e6))) (q (q (w 0x2f4c1b08b8b0f3a 0x187c2cb89470bfe 0x1ce636982ef0dde 0x31fe07583851441) (w 0x35ae1778cb110ed 0x358a6c7cd91120d 0x1e2c0da4d918aa2 0x37861c28c049bbf)) (q (w 0xedc2538551099d 0x273c6b58daa9bc7 0x35ae4e1899d0e56 0x1dba6f2c7471005) (w 0x2e5c23e4de784e6 0x2546b588ca972f 0x17c44b34095882a 0x270c04a88cb1ad7)))) (q (q (q (w 0x267424c882e812b 0x36aa6f4c18b030e 0x126420789cf0e72 0x17c44b38de908ba) (w 0x17944d585d9136e 0x182c18286811196 0x2632207c9c30c12 0x16044ce47399b1e)) (q (w 0x11746f4840f1b1f 0x182430580950d02 0x25620a89c3060a 0x16b2207c4670b01) (w 0x3143a183890052 0x251c09a81371796 0x37425f4dab8b2e 0x251c2ff89c7070a))) (q (q (w 0x33c43668c229bd7 0x308e3c9810b120e 0x308c09880d91b2d 0x1d0c6f5897b095a) (w 0x30646d5807100da 0x14f42cb89470bfe 0x103c2be8547131a 0x62c4e585970eb6)) (q (w 0x36ae2f289aa9847 0x1c403687410f4d 0x17644db4deb84aa 0x273c6b58dab1846) (w 0x272c398899d0e3e 0xe146cd4c239386 0x1264417807307da 0x259c4d58d8f08ba))))) (q (q (q (q (w 0x17c42f2845d1bd2 0x272c4658c230d02 0x182c4e18415012a 0x2faa04ac3050c12) (w 0x3ac17f4305865e 0x1dc43a38c8f0f6e 0x323a304c9470bfe 0x17fc3b8860901ca)) (q (w 0x14ac4284609928e 0x270e3d18ae0905f 0x308e4f0811310ed 0x21da6b5c6c51b49) (w 0xa8a6c7c57d02ea 0x20ba6cdc10f022a 0x1c846cf4dab82fe 0x148c611897a9b3f))) (q (q (w 0x37b64e5899d1bd3 0xcac48386cd1b51 0x36f41af4da9882a 0x3ac4f284bc9bdf) (w 0x148c4e788eb12f6 0x248c39a8cef03ee 0x37b44c68da91bde 0x272a0fbc9cb133a)) (q (w 0x367c6d349e59bd2 0x26ac6a989669b3f 0x26dc3b885d30bbe 0x1b6431e86430cd6) (w 0x1c1c3848bc70d06 0x93c46589470bfe 0x33ba4b3c0950492 0x367c4b34d538e42)))) (q (q (q (w 0x1dc24b3cd53139e 0x259c20a4d5383fe 0x26740fb89e5131a 0x8c3b341f79396) (w 0xbd402484a9082b 0x1354268813105de 0x353c089836112cf 0x308c4a3887702e6)) (q (w 0x8c3a149e583ee 0x134409880490952 0x2f64089879d09aa 0x251c2ff88771a9e) (w 0x254124824f03ee 0xd6a4f2c9e506aa 0x5cc6a7811312ce 0x251c4f28c2310ee))) (q (q (w 0x1cbc564496783ee 0x127624e892293cb 0x248a4b3c90712ce 0x232c6ce8c23855a) (w 0x1b341958da5139e 0x36764b3898d133a 0xd6c17782a911d5 0x2c8c491887702e6)) (q (w 0x232c30789df139e 0x259c4c681f7133a 0x2de20fbc9071b3a 0x16da4b3c597070a) (w 0x93c1ac4d9d8d72 0x19d410186709b3f 0x2b263918ac89b4b 0x299a0fbcd8f03ed))))))))) (q (q (q (q (q (q (q (q (w 0x361c0fb4d8f8316 0x183c3908dbe9b4f 0x369c4e74dbf8c16 0x14f44e5899d1b7e) (w 0xee43a14da783ee 0x361e6c389ce8773 0x21da6d3cda7120d 0x36ac4e54dbf82b2)) (q (w 0x308e4658c23133a 0xaa447582ed105d 0x272c4658da906b6 0x369c4c68c23093a) (w 0x232a417c907133a 0xb44e34c238552 0x12f42608a7d08d6 0x251c2ff854b0b02))) (q (q (w 0x4c409b804503ee 0x62c61188eb01d6 0x9243b84da7812a 0x153417582df1b53) (w 0xcac43b835b06be 0x1b34075871b191e 0x369c4c688eb139e 0x182c3078d3b1846)) (q (w 0x7dc29e89470bfe 0x241c04a818b16e6 0x2b246e789ce8bff 0x17fc49181f7128f) (w 0x17fe41789cb120e 0x20bc564cd3b03ed 0x1ce62ff897b0e72 0x34ee0fb8d3b1319)))) (q (q (q (w 0x366414680e31b2d 0x365c4a389229b2f 0x1acc0fb860d04de 0x1ce44758d3b120e) (w 0x272c41785ff12f6 0x183661189068bff 0x1ce64838c2311d5 0x7dc417c9e51b0d)) (q (w 0x36f4491898d133a 0x27ec2ff4947920e 0x273c363871a9397 0xbbc1ad832b1396) (w 0x7dc29e860b0c1e 0x1ce64a387390bfe 0x7dc39c882f1245 0x1ce6483898d133a))) (q (q (w 0x7da417c43f07cd 0x10ec41749479b7e 0x183451788ea905f 0xb9c30449cb8bfe) (w 0x26ac5d68b3105f2 0x191432189b70ba6 0x232c4a38705187a 0x1b4c30688eb03ee)) (q (w 0x18264e580950bfe 0x21dc0b4852510a1 0x18264ce860912f6 0x17fc177891310ed) (w 0x1274304860d11d6 0x36f41ad449d920e 0x1cbc195892305de 0x12744e78cef1ad6))))) (q (q (q (q (w 0x267439c860d11d6 0x373c0fb449d8bfe 0x2b2424e4609893a 0x1c6c1b3873a8c1b) (w 0x18344c686c50e22 0x182c3078609139e 0x1ba40fb853d0cce 0x2542ff849d0aee)) (q (w 0xcbc3d040959b8a 0x2cb44f741f78666 0x12763cb81c886cf 0x2c542ffc6830b79) (w 0x8b42de46098c7a 0x82c33b460b844e 0x183e1c28a048c1b 0x1ce6654868d14a1))) (q (q (w 0x2146222843b0ce9 0x28fa43bc1871285 0xefc26948cb8e42 0x12ea475cd9b0546) (w 0x1e7c34749078716 0x282a3cfc60703d2 0x35dc42e49238882 0x1e7e302879e928f)) (q (w 0x15f46bc8be10b01 0x4543a1800b0f3e 0x2172005c18b0942 0x134c1de84071a96) (w 0x1284475890715e2 0xf123cfc8c91172 0xa8c3ec84071bc2 0x25ee30f86ee878b)))) (q (q (q (w 0xf140248d4f10b9 0x10fc29588d1175a 0x1e7c57889e109a6 0x37407484a11186) (w 0x39441b88c91172 0x241c20343c5928e 0x1242a2853f0546 0x2c09a89e109a6)) (q (w 0x22e446483c50316 0x12844a380e901ba 0x14a45b4400b8502 0xa9c45a43c58a32) (w 0x2e00588b70f3f 0x2702483c6d70ddd 0x65443749478ce2 0x2676122836a931b))) (q (q (w 0x26ae01383e10721 0x1d446682510ced 0x1d4c20e84210bc6 0xf843a089ab117a) (w 0x22e442e8d4f0092 0x374074800b118a 0x128457884d313ee 0x2e25084bb116e)) (q (w 0x2a4dbc41d0b01 0x7ac3dc400b8f3e 0x44c42f47b98602 0xbac0d882909397) (w 0x279607584bc939f 0x2e00584a11166 0x1f8a4bdc2f312f5 0xb8c48347e38f1a)))))) (q (q (q (q (q (w 0x2816295883a920f 0x2e5c1f64a5191fe 0x181c302868e9593 0x10e4220867095e3) (w 0x2cb636d8b748883 0x1c1a5bac6450e11 0xa92611c6db0582 0x14ac4214ca98d8e)) (q (w 0x32be657891a99df 0x1e7269dc2e71bb5 0x213a6b5c32d0662 0x19da6c3c99b0a56) (w 0x365e57084070842 0x2dc26ccc42116a9 0x24745b8c6c7068a 0x1cd44d24da79202))) (q (q (w 0x1c8c390891a9b57 0x36f46d5892a9b7b 0x1b1c1a287149b57 0xd0604a83409b7b) (w 0xc3a0fcc09503f1 0x254554430f812a 0xc1e04a83069553 0xc221a5c0950695)) (q (w 0x2545204309812a 0x4e04a80129483 0x7200cc0950031 0x25460a401d812a) (w 0x301e04a8c06982b 0x2fca610c0951841 0x25462d4bf3812a 0x33de04a8cf698b7)))) (q (q (q (w 0x2b426bec0951af9 0x2e0c4e44095812a 0x36fe009884095a3 0x3716009801d1025) (w 0xfda6e7c01d0ffd 0xab44304ddb80fe 0x37b6159800a9bd3 0x37b66f682a911e5)) (q (w 0xa243794def8016 0x37ce075885e9be3 0x23526fac9e511ad 0x27dc0758df7855a) (w 0x12840058def1bea 0x37c66f889589bdf 0x37ca4c6c98d1061 0x646df4df58a92))) (q (q (w 0x22526fcc01d1b7f 0xb7444a4dfb86fe 0xfe41fe85609bfb 0x4c00e85988ac3) (w 0x1a7413c89369bff 0x380607588d4926f 0x128447380dd11d5 0x37d66fa89f69c07)) (q (w 0x1bca702cbb319e1 0x1242694e0785de 0x366c09a8e098546 0x101c250818b01ba) (w 0xac5c6853f0a8a 0xa2a705c4a10976 0x107455f4e0d8d0e 0x27dc25084bb1c16))))) (q (q (q (q (w 0xaa40054e0b9bde 0x44c7048d4e9c1f 0x1fd420384a101ba 0x2182708c8f51c13) (w 0xac6f78e110ab2 0x27dc70584a10976 0x38442a988609c23 0x23e42f588b49c23)) (q (w 0x38441c583811202 0x373a708c4a10976 0x1e826e7c0130032 0x23ba709c2df05d6) (w 0xbd441b4e1581d6 0x38467078e109c2f 0x37ca70cc0eb11c5 0x382c1c58e090ab2))) (q (q (w 0x27dc25d802b171a 0x386e2508e111bde 0x49c08a83eb0721 0x382421f843b09a6) (w 0xac5c68e0b01ba 0x37bc4fb84a10976 0x19f403a43919c36 0x1cf46a7879d0ea2)) (q (w 0x1ff41df85610e86 0x3742e98e0311ce 0x366c3fe85609c07 0xbcc70184d30226) (w 0x108470386f311ca 0x382c70d83910702 0x12ec0158baf171a 0x38446f789f70942)))) (q (q (q (w 0x154c6f943918016 0xe4670889f70722 0x169c2a9ce0d0de1 0x38444f288ee8ac3) (w 0x16b21c8c4a10722 0x3ac47649f78b2e 0x4c42958a789c07 0x238c42f811302e6)) (q (w 0x3582704c4a113ca 0x212432985330a3e 0x37d47044e0b933e 0xe4670883911bde) (w 0x4d26f7c2e306b5 0xa046f94df580d6 0x38260898cf89be7 0x218a708c2ad10c5))) (q (q (w 0x5a40984e1b96e2 0x33c270fc1131c3b 0xab44694e218b2e 0xab44954e23921e) (w 0x235a712c8d3121e 0x2c6f688d5055a 0x37b63c88e208017 0x15d2710c4530e21)) (q (w 0x15d651f8ad508ae 0x4c00e8019003d 0x38a615488e29c4f 0x142a1aecbb506b9) (w 0x383c56b4e2b8daa 0xe444f089cb13c2 0xe4625084bd01d6 0x37124f0c0191bfd))))))) (q (q (q (q (q (q (w 0xcfc0fc4dc58032 0x38b632086749bff 0x7e2717c1250af9 0xd0c6ff4e3185b6) (w 0x35fe1c38d7e9bff 0x38ce06e80e90545 0xd8271ace0f10c1 0x38e61028e3783fa)) (q (w 0x23fa71dc6450e09 0x289471a4e3d9c52 0x24fa71ac00b0722 0x289442f4e3f8ba6) (w 0x2e1c8800b1c6a 0xd621c8c2070515 0xb640fb87050cd6 0x38d636982ef0dde))) (q (q (w 0x1f7a720c6450ce5 0x27940054e438f26 0x8140db400b8942 0xa3c4f2c28d0943) (w 0x7342de89b49c8b 0x391e3028603038a 0x2c4748e0f1209 0x152443d400b9596)) (q (w 0x383e08a87489597 0xfda724cb0910bd 0x217a725c4890732 0x152465f4e4d82de) (w 0x195e32b86809c9f 0x2202728caa714fd 0x363231acc3b0c6a 0x14a400e4c3b8c32)))) (q (q (q (w 0x1a0c6a34d8d8a32 0x77c0ee80be9a8f 0x395618c82989ca7 0x4d272bc17310bd) (w 0x30ca72cc073030e 0x22aa72dc6590d86 0x36fa72ec5690ade 0xfaa6dfc5191b1a)) (q (w 0x1cc4104e5f80e6 0x39860b38193026a 0x398e28b85271bf1 0xc8a143c2870b59) (w 0x399e1778e659536 0x4ca734c2491c81 0x2d9a735c11500da 0x1d0c3fb4e6d876e))) (q (q (w 0x39c63c581b69cdf 0x21f2739c02d1441 0x169425f4e759aee 0x37966f286209cef) (w 0x35aa73cc18918cd 0x61c5184e7b8e86 0x4be039812e9463 0x39f60758d7710c1)) (q (w 0x358a73fc1130a21 0x2c526b1c3bf077a 0x6344a14e818db2 0xa3c17581b69d07) (w 0x95c0fc4e85851a 0x1e1c3a9425784be 0x3a1e0bf813684bf 0x22aa64ec0eb1939))))) (q (q (q (q (w 0x318a744c5170a4e 0xcd450d4c6384a2 0x3a3601282909d17 0x3a3e16082050f71) (w 0xfaa748c2ad1215 0xefc5874e9388e6 0x93c6ae4e95822a 0x145c2938dc49d2f)) (q (w 0x226644c83409b8b 0x1b743898457147d 0x44c0ba8130947f 0x35fa74dc85d1d33) (w 0x39470e4d7f86de 0x3a6674c88629c3b 0x351a74eca790979 0x1c2438386450c86))) (q (q (w 0x3a444674d47965a 0x231c15689029d23 0x4c00c87f29d3f 0x37a442e4ea1803a) (w 0x220c156888a9bd3 0x3a9615688fe9d47 0x2bca753cc0f1841 0xf6c56a4af382ce)) (q (w 0x2e411a826c9d53 0x118c5aa426d8182 0x3aa651f8ea89d57 0x384a108c2110b6d) (w 0x18fc6e14ead8492 0x2c7627a8b1c9b87 0x2fba699c5711a65 0xdcc4e34bef8e42)))) (q (q (q (w 0x352e2538d4a938f 0x26aa6bec6c71af9 0x1ab431a49ab86e2 0x1f2e1b787ca8c6b) (w 0x30ea49bc277126d 0x18046e84c3b8c02 0x358e1b88d629ba3 0x365a6e1c6031b85)) (q (w 0x1244d54d9786de 0x35ee17d8d7a9357 0x21725a8cb511b2d 0x2fbc6e24d979c9e) (w 0x3abe03981369b8b 0x1a8c1524eb1830e 0x82c3394eb38d32 0x3ade2188a129d6b))) (q (q (w 0x315275cc17f0261 0x39441b4ebb8ade 0x3afe07288349d7b 0xc8475482d10699) (w 0x93c12487a285a3 0x2a6e1a98a9a8643 0x1c24760c33510bd 0x3b161f1857e9d87)) (q (w 0xa3a763c00b117d 0xcd442e4ec984e6 0xa440d988da9d97 0x5cc42e4ecd939e) (w 0x146c29689e09d9f 0x3b4e1a28a3e9da3 0x1fe276acd7510b9 0x4400b88350a62)))))) (q (q (q (q (q (w 0x73c0fc4ed78036 0x1cc438f89a49db3 0xd6c756835e9db7 0x16da76ec1f71d5b) (w 0x3b7e359862f0742 0x19da74dce9b1185 0x3a6a770c20703fa 0xcf274dcec70a46)) (q (w 0x14b471341eb83d6 0xd6a19ec5310a36 0x36e60bf8eb91b72 0x20c26bac18b1ae9) (w 0x93c0fb4e278a62 0xbb45748db89dc7 0x36e674c891a95d3 0x148c74cc52b1089))) (q (q (w 0x1b2c0058ae91dcb 0x148c48b4ee7839a 0x3bae53288689dd3 0x35dc437818b10f2) (w 0x3bbe1a98ecc9ddb 0xd4c098810f1c1d 0x3a6a707c28d16c6 0xbc43d04ee79dce)) (q (w 0x3b8c1b042e185c2 0x3b9c42f42f186b6 0x177c2ec8eed1aee 0x2c7744ee39d36) (w 0xb9417b87a09dcf 0x2d8c1c48a0e9dd3 0x34c43ef4a0f8366 0x3bb6268893b094e)))) (q (q (q (w 0x36e2778c4270755 0x3a6c1568ee31dce 0x3a6e01385ac9b73 0x3b7417881e11c25) (w 0x2c29188fa85e3 0x604298883a9dbb 0x2b5c00588fb0262 0x36e66dc8edd11fe)) (q (w 0xa3276ec27d0549 0x3dc4204ee384e2 0x3b9e6bb886e81ef 0x38de1758e370521) (w 0xdda779ca2510dd 0xe8420c8019003a 0x28944354ef5874a 0x3be60c5835a9def))) (q (q (w 0x335666a81271945 0x133e1b88373099d 0x22fa77dc5231185 0x230a77ec8fb055a) (w 0x20da77fc8ff055a 0xfb2780c83b055a 0x1f1c1c94f038256 0x3c1e20e83e89e0b)) (q (w 0x2354784c2ad1165 0x2bee57d88d49e17 0x35aa786c5231091 0x3c3e1b0835b049e) (w 0x36e407185311e19 0x3c3477289729e1b 0x3c366dc80e30016 0xd82788c17310dd))))) (q (q (q (q (w 0x94433e8f139c26 0x3c5602487491ab6 0x21fa78bc53110b1 0x22244184f1982ea) (w 0x36e4786853101c6 0x3c6e32c8ef49b73 0x2c6dc888910d5 0x14b46fc4db99e1a)) (q (w 0x2c29188de9e1b 0x47c1524f1d9b72 0x3c7444488e2823f 0x3c3278ecdb910be) (w 0x7642e54f0d8a36 0x134234cc6990d3e 0x3c862a88f1f894e 0xd6a791c92f10b9))) (q (q (w 0x1e8c5fc4f2585da 0x3b4e3638ed297f3 0x20ea793c0ed16c5 0x146c2ba4f299c12) (w 0x3cae0898c988aeb 0xd0216dc14305b5 0x16da796c3451116 0xd0404a4c47988e)) (q (w 0x12bc3554095862e 0x3cbe34689dc862f 0x1a02798c27d1a11 0x3cce226862b041a) (w 0x227c363834b0ae9 0x316c7998a3a8aeb 0x2b4a799c6530d8e 0x3ccc5f84ad382ce)))) (q (q (q (w 0x23fc44f86b30aea 0x14b46b045758992 0xd1c6524bf18a36 0x3cce0be89f2868f) (w 0x40a1a3c65f068d 0x5fc64c410381a2 0x3cde10986809e6b 0x396a79cc41906f5)) (q (w 0x10841c74e5b8ade 0x3cf62cb875a9e77 0x15f40b7c16f10b9 0x5ec0c288309e7f) (w 0x97612e81f89e83 0x20dc0b78c4f0af9 0x1e7c459416f8a62 0x313e444885c8f3f))) (q (q (w 0x3d0e31f83bd13fd 0x192a7a2cbc51399 0x1e02325c703045a 0x1ccc46647818e86) (w 0x381426a4f47916e 0x3d264ee83b70d12 0x283a7a5c01906f5 0xce438440ed81da)) (q (w 0xece1d98eec941f 0x3bb63018cd31369 0x251e3008603128d 0x2d0c3d982291561) (w 0xe4a558ceed19a6 0x2d0e1f583e7004e 0xa8a669ce1b10c1 0x135270dc0e701b6)))))))) (q (q (q (q (q (q (q (w 0x103c6bc857f07c6 0x15f42368d789ddb 0x1d043a98eed00ea 0x35e601180d90e86) (w 0x3bb634484cb0b75 0x1d9a7a6c0e71ab5 0x1246bc87678952 0x4c426884d50046)) (q (w 0x3a6a6bcc4cf026a 0x381274dcae30366 0x13346cd80251052 0x3d3e3cb8131026e) (w 0x3d3c07380db11d5 0x3d4629f8c2a9e9f 0x334a7a7ceed1e9e 0x132469a85490a7a))) (q (q (w 0x945df4cd38afa 0xb2413981150156 0x4c409b8e370442 0x38c77c8291051a) (w 0x160471388f705da 0xb26669857d0a92 0x11ac33687db1e25 0x15147a786410b02)) (q (w 0xb24669857d0a7e 0x4d47a681308c83 0x2bc426683bf04e6 0x181477685bb0b6a) (w 0x15f468b86410c06 0x219442f82c919a6 0x1524439857d0a92 0x35e2164cf1d0afa)))) (q (q (q (w 0x2c164828115ae 0x19060b782c90552 0x5bc32082a91209 0xb241548ae50592) (w 0x9c2d742c982de 0x2a441644641804a 0x62c708816e9523 0x5be54882c902ea)) (q (w 0x1d1a164c0e315d1 0x6dc3c2873d128a 0x8841388273022a 0xa340988e370522) (w 0xbb4071836106b6 0x2b9674681369523 0x2a4617680e31522 0x148c574c16f1185))) (q (q (w 0x334e6cd87ce95e3 0x7dc3f4887708f1 0x185c30a87db0f66 0x182a3f4c6730cea) (w 0x3a9448d4d358d16 0x366e0b78af11af3 0x366a6fbc2b31bed 0x34444374d9b8a46)) (q (w 0xbb46854e118c7a 0x37441278b3c9a17 0x2c9c6a483bf1aba 0xcbc31e8b671e86) (w 0x15d45f84e278666 0x15d60b78edb134a 0x15d2746c17f1e49 0x366c291816f1de6))))) (q (q (q (q (w 0x30260388c088aeb 0x3a6c26a80db1e29 0x5cc0898d771a9e 0x27fc1df8d589d4b) (w 0xefc26a4d59964e 0x12a46954edb822a 0x3a6c0738eee9a57 0x165c752886e9ddb)) (q (w 0x383a752c9391336 0x3562707c27301b6 0x7243ca8e0f1dda 0x182c59389ff077e) (w 0x34c47214d598b2e 0x3a944ee8f49094e 0x356431d871b0a7a 0x266c49c88ff0d8e))) (q (q (w 0xcac4d286dd1e86 0x383e15488fe9ab3 0x35660b78d591c79 0x372e1db8cbd1b95) (w 0x3a34721c5311091 0x356447f8e2902de 0x15d4291816f133e 0x20c26accaf11b36)) (q (w 0x265a714c17302fe 0x35660b78d590a46 0x389a752cb651295 0x3a94512887910ea) (w 0x1fa45da8e969c4f 0x2c9c5f583bf0c0e 0x2d9c73689ef1a92 0x389c43c863d1e86)))) (q (q (q (w 0x1fa67528a2502de 0x21c2548c17f1521 0x15d46ac8a250fd2 0x3b4c5f845759b36) (w 0x5bc48d89a51b56 0x17944cf88ff1c22 0x2a4472147e982de 0x38f40b787e90b3e)) (q (w 0x2bc42ba852302de 0x15d429189988aeb 0x5a409a47e982de 0xecc26a4af18226) (w 0x1fa678e87e88767 0x1fa4574816f1c1d 0x1fa66bc88c282df 0x1d220b7c52302dd))) (q (q (w 0x223a56ccb1f15b2 0xe942db42b38566 0x1d1c3d24ae9837e 0x28746a34d4984aa) (w 0x172422983da943b 0x1a8475984ed047a 0x172636387150e2e 0x138a6a3c385184d)) (q (w 0x1a846acc56d09ea 0x23226bcc6cd1646 0x36ae4828d9b855a 0x251a707c2a91191) (w 0x2322708c9c108e2 0x389e4da89a90ba6 0xe1471ec5df12c9 0xc8c4e4852312f2)))))) (q (q (q (q (q (w 0x2fa44da86070c02 0x251c2388e3c97d3 0x2fa44cd85d91382 0x389c4648dab1242) (w 0x383c4744947936a 0x251e4828947136b 0x24825f4c56d1735 0x74c4d44dab9b36)) (q (w 0x27041ef871f1782 0x1b743008ab30b02 0xb7430286030b76 0x24144e68ad11b56) (w 0x36ac48249a9928e 0x38445678ba69c4f 0x26a4713835b0656 0x26a64c589cd15a2))) (q (q (w 0x1441e1849d0fb1 0x79c20185bb0b7a 0x26a44a386050c06 0x12740ba8874893b) (w 0x26a64da8904893b 0xc8c1648d871391 0x18042de81c51352 0x248430286030c0e)) (q (w 0x71648286cd1b36 0x26a625684ef09c5 0x251c4c5849d0389 0x23a41918920838b) (w 0x251e2a78874893b 0x38c4bc8531109d 0x1a5c271484f81d6 0x2b4619a8daa936b)))) (q (q (q (w 0x21d456886031421 0x1f0c3fe4ad19392 0x7a4201855f0676 0x364a0f3c40503ce) (w 0x2b440e241e982b2 0x5647a24403920a 0x42c43a81310e0a 0x101637d86030c0e)) (q (w 0x25941c380450edd 0x13d42608131026e 0xa3427384a506a6 0x181413786a90d1e) (w 0x1c140f481e7128a 0x25e47a286030c0e 0x1b3442784051602 0x1bec2018e0f11d2))) (q (q (w 0x15dc482898b038a 0x79c72382a483cf 0x1014382832b1192 0x181c70788e9109e) (w 0x262c0e286cd0c06 0x299a0f3c403120a 0x2f12137c173066a 0x79e0e281e70a7a)) (q (w 0x71437d89471e89 0x16ea0e2c1e71336 0x12f2201c6050c06 0x10ec50144059466) (w 0x6342bf46059762 0x213e3908b588f87 0x236a4a2c3851781 0x330c1eb49479dd2))))) (q (q (q (q (w 0x3bc1768a209407 0x299e07581369443 0x2b4648b816f1231 0x21ac4b88f2b1089) (w 0x4d461283ea9b0f 0x43408882a2984b 0x4d45718d93880e 0x23f415688c09b37)) (q (w 0x1140388de69b57 0x379e0988137051a 0x1aaa707cefd122d 0x206a713c1a90356) (w 0x209271ec18702e6 0x209671e886302e2 0x237c71ec00b11c1 0x39b60b788be9c8f))) (q (q (w 0x1fe274bc5691b79 0x3ba60b78ed38016 0x22fa776c3c909c5 0x2302777c2ad0a46) (w 0xab47778ef38016 0x15ac27a8eec9e27 0x22f463b88c49ddb 0x14ac1568eef106e)) (q (w 0x206467c881a9e2b 0x3b6240dc1311ada 0x3b662cd85cb034e 0x22ca792cac11179) (w 0x38ea795c2ad054e 0xbdc0db4f438672 0x128c3ef828d0f12 0x12f41c383810d1a)))) (q (q (q (w 0x22e421b8a7d0982 0x145c4f08837117a 0x29e4293859f03ce 0xab478a82a70a56) (w 0x79e7958eef0016 0x278478acdc91dd9 0x145c1538a790a4e 0x79c78986cd055a)) (q (w 0x3152777c1951dde 0x278462ac4f50ad6 0x145c39a8eef0a4e 0x79e78981e7055a) (w 0x22fa777c52713c1 0x2c6684f139de6 0x1a942e54cd197fa 0x30ca7a4c6c909c6))) (q (q (w 0x641eb4f4d8d8a 0x15ac6594f4f8896 0x26d634889b49967 0x204a6acc6c51ab1) (w 0x29e40984f5383ce 0x23ec6d088d49eab 0xc4c16e852303ce 0xdfc1d785b10df2)) (q (w 0x26d4665805907ee 0x33dc00c856b0a46 0x13d428b8bf31ea6 0x4742754da18e6a) (w 0x79c6d080170832 0x7400985270a2e 0x3408e4da18a2e 0x152c32187089eaf))))))) (q (q (q (q (q (q (w 0xf6626d83d89eb3 0x136e08d811906ed 0x3d6e09a80230261 0x3d766458baf0f39) (w 0x232e362856d1195 0x4c409b80451771 0x9c4e34bb997fe 0x4dc26084bd008a)) (q (w 0x1242df4f5f8262 0x2f2c09a8f61808e 0x9fc08c80d49ec7 0x1aa42714f65896a) (w 0xdec271469d8d3a 0x2c47d4f6786f2 0x2c48c4f6991fa 0x1e8c40486249ed7))) (q (q (w 0x2d262358b488c4b 0x30ea6aac2ed1aa9 0x13527b6c6d70daa 0x25ca5a6cb0f169a) (w 0x37e27b7c00b02de 0x391a7b8c5730ae2 0x10627b9c8e102de 0x14a45978f758a32)) (q (w 0xf0c3ea879c9eef 0x2edc59e844103fa 0x15b44f88d588883 0x4400d85989ab3) (w 0x1acc7134f79802e 0x14a47ba4f7b895a 0x3df636e8f7a9eeb 0x3d32500ca010abd)))) (q (q (q (w 0xcd44334f4d8ada 0x3e062a7885a9eff 0x216a7c1c5df0b31 0x17c42cc4f85866a) (w 0x1bae5d886ea9f0f 0x1b147be4f898ee2 0x3e2e2f585989efb 0xe5c7c6c62f0b6d)) (q (w 0xe5e35881ab034a 0x3e3e2b885730831 0x3e4636e871f03a5 0x69435886270b6d) (w 0x10fc3b84f938356 0x115422c8d1e9f2b 0x129425e4d1f8d8a 0xc0206fc0df1f2f))) (q (q (w 0x112c1eb47bd8f7a 0x3e6e55584bc9f33 0x223c7cec2ad0b31 0x5c00d80111566) (w 0x5c008801b1026 0x1e643d382529f3f 0x221c61482989f43 0xe0430c89e29853)) (q (w 0x14f452a886693c7 0x3e8e00b80110036 0x138c27286cd0239 0x225c27883c91f46) (w 0x3ba440784ad1f3e 0x3e8e00b801b0022 0x1b7c7bd86cd1025 0x203c2968fa30832))))) (q (q (q (q (w 0x5c00d80111dd2 0x22944498c3e9ef7 0x35741038440987f 0x1a1c36d860b051e) (w 0x14461f87031436 0x2d9c5a48b2701d6 0x1ad43f888410b2e 0x204c3668e270d62)) (q (w 0x3e7c45284b30dbe 0x6c0088ee9101e 0x94a61fc63d002e 0x1e9c33a818b0312) (w 0x37443cc84630eb6 0x229444984410c2e 0x182c36d86d91f3e 0x1a0c2dd80511436))) (q (q (w 0x1106304863d0e06 0xf0c3ec8e330979 0x22841cb8419086e 0x1a142dd80510882) (w 0x224c38186090d06 0x5c7748f9f112e 0x30fc31e80110036 0x323a1cbc8b11f02)) (q (w 0x1f4c3ec87b31c66 0x2c9c028843f0786 0x229444989ff1692 0x19ec44344419f3e) (w 0x6a406b80eb1d7e 0x127c25e8609834a 0x110445086b11c4e 0x19ee0ba885a8883)))) (q (q (q (w 0x1da62de87690b75 0x1b7436284410af9 0x3ba440783970cf6 0xe5e00b801b0022) (w 0x3ac30486b5110d 0xe5c31f8f5f0883 0xe5e452867b16e6 0x226c1cb8f831145)) (q (w 0x447cf88971ef6 0xe3a1cbc0170036 0xaa440946098f9e 0x221c61fc8830cf7) (w 0x37c400b801b0022 0x3afe1cb88af0c26 0xe6c2db84310c6d 0x7bc07587f90d6e))) (q (q (w 0x69400b80110036 0xe6c44a41ef8356 0xa6416e88af0356 0x18de0d281a90d72) (w 0x18dc44d8dfb1559 0x221c35c829905ba 0x35c75f88a103de 0x6ac0d281a90cce)) (q (w 0xe5c4578f9f112e 0x3e7c7c5889683df 0x5c00d80111142 0x4400d867a8c6f) (w 0xcac6c74895802e 0x204c44a8ceb1082 0x318c6ad810f101e 0x4dc08580450c82)))))) (q (q (q (q (q (w 0x69c0d4818b0262 0x7bc31b86131126 0x6c0088397115e 0x43e7bc8f9f002e) (w 0x223a0f7c2ad1025 0x2d8a087c10f1d46 0x2c021cbc1b31616 0xbd461446378ada)) (q (w 0x5c0d482dd05de 0x5c61f4641834a 0x32a244ac0110036 0xd6c409810b0656) (w 0x2c2e42d81730262 0x1662614ccb110b5 0x6c4094c3f8552 0x219a631c0170022))) (q (q (w 0xcac1ad8dfb82e6 0x3afe00b80110036 0x318c36381a9023e 0x3ba445787fb05de) (w 0x69c00888951082 0x47e00b84c90036 0x22c4631ca2510b5 0x6c00887fb023e)) (q (w 0x6c0088f9d002e 0x6c00b8813002e 0x145420c411f8022 0x6c58544198a42) (w 0x69c00b80110352 0x3de629588349617 0x2c2c17782ed115e 0x226c75187fb01d6)))) (q (q (q (w 0x6c00888951082 0x3dee087889f002e 0x2c2c07185251069 0x1fec177810f113e) (w 0x203c7bd8f7d115e 0x5c44a8841023e 0x1c5a41ac01b0022 0xf6c08e8f81868a)) (q (w 0x5c00d8b9b1dda 0x15b458084ad03e6 0x3e027c1c72f0d8a 0x1b141eb8c9508a6) (w 0x106264ac72f0ada 0x199c7c18c95079e 0x15b44d484ad09de 0x47c4078f7b0d8a))) (q (q (w 0x20d400b801b0022 0x4ca08fc10f113e 0xab44414835808e 0x1fec1778c28992b) (w 0x2254420811f1162 0x5c00d80111d46 0xcd46858f789853 0x22c43fd810f113e)) (q (w 0x3a8c44a8841023e 0x22bc00b801b0022 0x138a087c85b1852 0x210208fc6c109ee) (w 0x166407588958cf6 0xdec69f810b0262 0x15b44d487f91bf6 0x30a6362810f06f2))))) (q (q (q (q (w 0x341e2718d0707ed 0x13b244ac5111129 0xde444a810b159e 0x37ec2cc86c506f6) (w 0x102c2088c291ac2 0x376a44ac10f082e 0x1604750845d09e2 0x37ec1bc83771566)) (q (w 0x102c2088c291ac2 0x22543fc810f082e 0x35842cc8e83103a 0x105c20584111852) (w 0x28d43f94895821e 0x13b4274853d09e2 0x376e087837b06f2 0x30aa61fcc3f1081))) (q (q (w 0xcb419887a31696 0xdb43e28c1b10ce 0x102c2088d61112a 0x43c6fd8c29082e) (w 0x9dc35a8d089857 0x342461587fe9a13 0x43c1be837b1026 0x1acc28887f89a13)) (q (w 0x3a8c14d86aa9d47 0xdec1be810b023a 0x1b7408786c51bf6 0x34244208c2b0ffe) (w 0x15fc5a589c29857 0x376c3fc80eb1c6e 0x35846fd836d0f8a 0x105c20584111852)))) (q (q (q (w 0xcb429e8d091082 0x30ac27688670662 0x1b14087837b06f2 0x18ec6c14895912a) (w 0xdf450d8709102a 0xdf62cc810f06f2 0x1fe409880eb187d 0x219c2a78d6109de)) (q (w 0x14f42768f670216 0x102c2088379082e 0x20046fd810f06f6 0x270e40986cd112a) (w 0x20044e18f7f06f9 0xdf640986cd112a 0x1d2244acc690ee1 0x131a4e1c0dd01d2))) (q (q (w 0x316235bc4ef0d6e 0x3e745b44c2989e6 0x1044205841706fa 0x1da2615c813021e) (w 0x34263ef8c3f8faa 0x28d26c1c1750a21 0x47a6edc54f02ea 0x1a4683411f8ada)) (q (w 0x13a6274810b026a 0x219a683c17510cd 0x30ac5fe8d611112 0x43c20b840b0822) (w 0x3a8e0718ae69bf7 0x3de600f8f6785f6 0x7bc2cc4f7b8a4a 0x3e0631e85b49eff)))))))))) (q (q (q (q (q (q (w 0x1ffc0058f7b0ff1 0x10446158bfd1dd2 0x37ec08784170816 0x210433d85989bf7) (w 0x330a6fdcdfb0cf7 0x1a142694f7b8ace 0x1aac289801c9f07 0x336a7c5c59b079e)) (q (w 0x2ba41538b910b9a 0x3e762cd82a9037e 0x199614986650b6d 0x3e7e67a84b105ad) (w 0x282a18bc6e3062d 0x29227d1c8510c86 0x1d027d2c6ed0d0a 0x182c1ae4fa781b6))) (q (q (w 0x182c079435d8b2e 0x97c03a40f38b2e 0x97e0028003036a 0x372a307c60f0975) (w 0x131a6e5c07100da 0x12b4614403d807a 0x114c22b84e49853 0x1d0c0368b769f53)) (q (w 0x1b4026813496ef 0x11c478c85809f57 0x14740094f1993aa 0xf3c58d4fad8a5e) (w 0x1aec61a4b1b8d92 0x3ebe0ed88d2986b 0xd827d8c3e50b01 0x30d27d9c20b0406)))) (q (q (q (w 0x186c3794c358962 0x37d412a4fb585fa 0x1e643a487a7022a 0xd841ad82210f42) (w 0x3ee60b9887e9f6f 0x33a27ddc41d0725 0x7f41484fbd8ace 0x2fd42c04fbf83fe)) (q (w 0x3f0e0c081369f83 0x4a7e2c54f10bd 0x37e25f9cbf30792 0x3f1e286844d0852) (w 0x37e27e4c5151bf1 0x28a247c48f090a 0x2d9c47342418482 0x1ecc60c8e809f97))) (q (q (w 0x3422740c7d30faa 0x1e72684cb730eb6 0x40c6064c3f987e 0x2f365e686f88207) (w 0x3f36241848d1bf1 0x3f3e08d81191081 0x36fe59785291b7d 0x1a846658c37023d)) (q (w 0x30de61d86ec823f 0x1b4c5008339066e 0x3f262908fc89fa3 0xfa27e9c4ef165e) (w 0x7f45db4fd58776 0x217a7ebc617167a 0x184c5e0417982f2 0xec41e58fca9fb3))))) (q (q (q (q (w 0xc1e183836a9f97 0x277a7edc4630ac9 0x99c4594fdd8a8e 0x1aac28981d49fbf) (w 0x8442fc4fe185ae 0xcfc76e4211885a 0xc2475345f98d9a 0x14846fc425b84b6)) (q (w 0x34e06986aa8613 0xf5a753cf7113f1 0x256266ecbe319ba 0x11641204959836a) (w 0x1c403687428483 0x20840bc85809dbb 0x11fc240817991c6 0x5ac0974fe388ba))) (q (q (w 0x20e453c88210216 0x14ac24284e511be 0x3f1c46e85890a46 0x4be7b9844b1fc6) (w 0x11740b5c54f0af5 0x16027f1c12f11c6 0x28ec39188d702f6 0x11747f188f10d8a)) (q (w 0x3dcc227812f11c6 0x1602097c85f1f8e 0x147c41c845d1c9a 0x398c47184291bf2) (w 0x29ec471412f825e 0x37e253dc8e315ee 0x217a726c47f163a 0x11fc637c8e318de)))) (q (q (q (w 0x2384214845d1bf2 0x31ba7f1cfc71736 0x2e6c4708fe30a2a 0x16027f1cfc708ba) (w 0x3f964718af795ee 0x237c00588e11c9a 0x3936214845d1fc6 0x23827f1ca7509c9)) (q (w 0x1cc0b88fe314e2 0x3f1c22584851042 0x162442f8e4d11ba 0x2a24674448594f6) (w 0x2c0b488e10d92 0x146446f883914f2 0x16242428df90a2a 0x10a47e3885f14f6))) (q (q (w 0x29c655f88d6890b 0x4da53dc45d15ed 0x18646e185bb1356 0x1a2425286ed14fe) (w 0x5f425e84c10d0a 0x20e453c8b891f6a 0x141428a851911be 0x11fc24a8df91042)) (q (w 0x23644768a7b11c6 0x239c09788ef0852 0x124c0bc49ab890a 0x5e622e89ab092e) (w 0x35fa24bc3810981 0xfac25283bb076a 0x29e403984bd0982 0x36fc410850511be)))))) (q (q (q (q (q (w 0x164424c8fcd1fa6 0x29ec471858f0b12 0x1214473845d11d2 0x34524d5c17911ba) (w 0x29ee1d885bb14f2 0x2524195836b11ad 0x23c44fd8c3d05ba 0x19d41228a7b17c6)) (q (w 0x278c5c48fb51b86 0x145428c88df1072 0x23b422e88d90a0a 0x239c0bc88dd1356) (w 0x163c09788ef090a 0x27c44f54a7b8b22 0xcac4ce88d695ef 0x30f416e8cd90cea))) (q (q (w 0x2bdc47889fb127e 0x123c7a7844f1042 0x163c2c88a7b1bf2 0x23b42148fc708ba) (w 0x239c0bc88dd1356 0x163e09788ef090a 0x138c4cec6cd11a9 0x307c2098535095a)) (q (w 0x10a47e3858f0936 0x4be09781791356 0x117409785891fc9 0x23744998e5e825f) (w 0x37e4247847f1042 0x237c214845d0a2a 0x121409788e10016 0x4bc470845d18de)))) (q (q (q (w 0x113c2258af6825f 0x13cc25684e282f3 0x112c29a844f8d82 0xd9a242c4290826) (w 0x5b442f43678c7a 0xbd453c8f9a82db 0x5fc7af449b828e 0x14d641c88e914f2)) (q (w 0x238a12dc73304b5 0x226451f458f9f8a 0x153c52a49ab8d8a 0x22ca53dc85f147f) (w 0xec42dd4c1f8bd6 0x31be24f868909c6 0x93c12480e50605 0x244c46f813117d6))) (q (q (w 0x12b419a81731b0a 0x23a436684e310be 0x1ba47b984e50216 0x13d42c74dbf91aa) (w 0x3f2c29e8f731b7e 0x3b0c60f88e51ee6 0x7660ec82bc8b1f 0x22ca15ec0511ab9)) (q (w 0x294c4714dbf8bbe 0x163c6df893e9c9b 0x136c46a458f8cce 0x1f2430a838e9cbf) (w 0x2d7c3a98bb70b5a 0x3d8c6ad807504be 0x217c2cb81351eb6 0x239408583dd11b2))))) (q (w 0x93c60f8dbf11ce 0xc0a12fce5704a2 0xb046d687a1163e 0xd8407981311ec6) (w 0x165c12f8e5706be 0x23640858dbf11ce 0x1ba460f88e511d2 0x4bf)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,712789),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,900812295524917382),(27,125355601207437),(30,73752444949314404957331604),(44,999917878961578119),(46,13825794191),(48,105014636109975),(74,77078356160951919358484642),(105,75566940623001156504969363),(111,5704687635),(118,454903698095841285),(121,463926291318824992),(123,64381941429492603098791988),(129,40546078795684046724134862921820987524),(131,116560313417877),(132,572019280922140745),(135,1335409),(143,5172635970095348047114424175747272),(144,14362787991),(145,9408970012501860516002),(151,14027227188),(177,3468267126628559265811),(181,69825498578975),(182,810683670544523293),(183,16980287575),(188,77380661294731738014687439),(193,85771571437601),(206,32040223829836485148057604),(207,161635054764071),(208,8301940153461960220805),(209,213861857525859),(218,1315079681447600132),(219,1315106069726666756),(224,1026919682631073957),(225,1035927981531660455),(226,876630),(228,161631296610310),(229,463924644064911433),(233,9445872513900143747260),(234,1144052860663316666),(235,1035923583082487942),(236,136352328220839),(243,139103321989303),(244,52231030431764),(245,38085074311363110877102110),(247,869287646614044804),(251,14905541226988472623148),(252,102266259734690),(263,9445800424966601416864),(264,41211017361652903183780462132112761000),(265,1144045712428351662),(280,1035925232349929606),(281,77380144857966262831538351),(284,572025877991768095),(285,1035950524204638342),(288,16040190086),(291,5704925213),(294,35738154803217),(299,837766848812695697),(301,9335137994714264248482),(302,8892168410377017901201),(303,76471974492473880178335796),(310,4868293345967529398097962876371080),(311,572025876515299359),(314,14351972260597132320786),(323,3726683693039764267029),(337,1842008532686258180),(345,99517145047104),(350,3911029531088892821543),(356,9076622334260735811613),(360,348491518001465399547180975160783424356508),(363,9076897086833086128283),(364,563017031214342189),(365,619035913110468662295442718866),(368,14905446628856040898589),(376,122106193763037305243082784),(385,307041168527758110209454997532),(386,69826370871355),(387,633883637795466583818462560413),(388,8302016734999879254068),(391,1139514621251829917),(392,1135012671898681500),(395,77078097897519443577839794),(399,9408852906269715513494),(400,15089945617330784911409),(401,563017030878896181),(403,1135011022027219100),(404,9002984003701568995476),(414,139102516789276),(416,1148524020670759074),(419,9445881507353221144751),(421,1148522920622260386),(430,3800484178484686872608),(435,572019281995808830),(438,80273342496835),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,7932757550916841644097),(455,11953868503918762827780),(456,490925348289396781),(457,11953940565911115702276),(459,486444288650149893),(467,1026937276964864197),(468,954875284611965060),(469,1026932878649892996),(470,1026937276696404100),(471,1026937276964839556),(473,2292174759029812583532866251702276),(476,119989097659022580941733892),(480,12027736550504854519879),(481,12027664488512367419398),(482,1013423178742210624),(483,12027736550504854511622),(490,963883583378350214),(491,1035941177416278150),(492,8486479664990051819654),(493,1080995317645164718),(509,14563614787),(513,7181492294),(514,46733271146516),(515,15053020595190753755202),(517,923326993851793540),(519,53331481927712),(520,932334193106534532),(522,207993875794555023565875388422),(523,986377388634980484),(524,123709354000547),(544,139099160354837),(545,38387453479846891496267846),(547,7933005284632488460420),(548,9076770979995400183955),(551,1121518367436087494),(566,53331481591825),(573,563005485335814217),(578,76171514123198722114986191),(583,8302016732799110881332),(587,46734412161044),(589,810716658108211229),(590,7084360440965059412075),(592,1315106070867517444),(597,13503584177088541343790),(615,6308945987),(621,7932987261437885997188),(622,67708074096648892068585638),(626,999917878962077846),(628,4990007617582793550699446296911904),(629,1013428127551529110),(636,1121515618656649288),(648,46732801212438),(666,54407417649658164622663732),(681,68723503702052),(688,4612176966316739493941),(690,2555846082063747991168796903096350),(698,139102515945559),(711,76471974492460686038802484),(716,92368775725188),(718,15436906723),(730,495452590436966473),(740,633902377990552206066352316566),(764,7932969249239809179798),(767,67627347927078),(770,463918595811434566),(772,15052921508301967499268),(773,56631426015279),(774,508950742452011053),(775,454910296508104740),(784,13429734148748914294828),(785,13429788193594314162220),(786,307042076882518952194490089516),(794,77078356174462170833584300),(795,9408947486809692741782),(796,1135037413527748780),(800,9002970464309477908541),(805,906210496653181138927253831743),(806,13503584176538181550126),(807,9408852905719019782279),(811,77380144848943670346776751),(816,1144046262788145326),(817,1144045712428294318),(818,5091488994475082526054840580612252),(829,80273342496820),(830,35737282273297),(831,98531217821736868141146180),(844,1130534363857469609),(846,999917878962077875),(859,69219305176161721517637780),(883,572013783363952671),(885,463924642991120452),(891,314470321470415540720478142508),(907,1153061708313116862),(908,247607957346947703477347958790),(916,9408965514402811355326),(924,46733606690845),(926,1751936540138848260),(927,138546787393569),(928,1769950938648330244),(929,1787965337157812228),(930,5704671252),(931,1751958533056086060),(932,1823994134176776196),(933,3318039),(934,7748447747163028619411),(935,59380406575172),(938,3252489),(939,3318025),(940,3350793),(941,463924644199129120),(942,3219725),(943,3318029),(944,3186959),(946,3318031),(947,1764777634531941232193454146109444),(948,98531513046213137300832328),(949,3186967),(950,3252503),(951,25994340227052891329839108),(952,262470492037476332793191841836),(953,3350807),(954,3219739),(957,3318043),(960,1301576577401798660),(961,3318049),(963,3219749),(964,3252517),(966,3350821),(967,3186983),(969,3252519),(971,3350823),(972,1769972931565568044),(973,1787960941393371154),(974,1783483730447679532),(975,12953387060),(976,1819512527466643500),(977,1842030525603495980),(981,3285297),(983,11252991316006586122306),(984,14352044320389790793794),(985,14499618272979467206722),(986,14794766178158820032578),(988,307041168638452088749129302044),(990,123617240136390028231540764),(992,7969961829224622252167),(993,436900846270685201),(994,80273342496875),(997,262473514794756239832910438404),(998,3318085),(1000,3187015),(1002,3252551),(1003,3318087),(1005,14942340130748496445506),(1006,14647120165776485146642),(1007,14610298737421724516418),(1008,14757800630218742456338),(1009,161085299392611),(1010,1581123),(1012,15033172032),(1013,3318097),(1015,3318111),(1016,1026900988382969956),(1017,900800198816596040),(1018,2555846082366163931527589801771038),(1020,954843394345042004),(1021,864771401797632064),(1023,1134987379439861884),(1024,1143994578694602878),(1026,1080944183911415920),(1031,963850593599782998),(1033,100065357119620),(1034,1035908187637710950),(1035,1008886589873487968),(1037,702640710263947284),(1038,657604719426961424),(1042,12886081569),(1043,65289853509024612403519621),(1044,54429382639636),(1047,52232104517700),(1049,138554573168781),(1050,21441953300487),(1056,810728206269186100),(1063,631425893449107672498691563726),(1064,62128782958640),(1075,80273342496798),(1083,62126769553425),(1088,1148557009912430780),(1090,1639378441399312433),(1092,6510272543),(1094,1121518367436087446),(1096,33852395074151213481426960),(1098,153825244208539188248218461430575914139692),(1100,9408979014204631015586),(1107,454900949786730532),(1109,1117012568181407864),(1110,1148557009375518910),(1117,1134992872366907445),(1125,1148557008301646014),(1133,2150098844208105591415719610859524),(1141,123616465476733269268643844),(1147,292763116058705949),(1155,68726725025851),(1161,571992890830749727),(1169,572025878461669447),(1175,571992890360979485),(1177,8486403092793753395252),(1179,77380661434346623454322867),(1181,119989355976491107170304004),(1183,8855473082259450224692),(1185,508942496181780497),(1186,486445391383535689),(1187,67128163885980343808785914185186852868),(1188,810733703222796349),(1190,131400163344446),(1192,9408852906269715611798),(1194,14315051745353585434628),(1196,88256197004330645724692484),(1203,4612194981816908292169),(1213,563017030409134125),(1222,869283245211238428),(1230,135804115910708),(1236,9076811516241478590662),(1237,633902378470199077181333184674),(1242,1103503968993730758),(1243,53331481894944),(1249,1824004582758588422),(1251,32039670540121858879045636),(1253,98961885397015),(1255,454899300049461268),(1262,463922444504809545),(1263,69827377741886),(1264,119860593524904),(1265,563012081533165641),(1266,88255274419400942188396548),(1267,53332152991775),(1268,46733271195701),(1269,9408812373322977894598),(1270,5704810525),(1271,572024230469492798),(1272,1153061708313116883),(1273,40134322077713),(1274,51682885394454),(1275,56631627382820),(1276,9408839395470833500310),(1277,8523849788),(1278,968391031363379333),(1279,60480052568134),(1280,2150173131189928875084353894891550),(1281,4990042282019735149658621567631559),(1282,139103321899036),(1283,105559961960512),(1284,8523368657784919367830),(1285,69827377872990),(1286,69826371108947),(1287,572017632124198943),(1288,69827377872958),(1289,9445881522748867313852),(1290,508960089106317320),(1291,9334908288592877338778),(1292,105007722922016),(1293,572019281996005438),(1294,2576145826152901525248643592126495),(1295,46733808001044),(1296,382843356084346909),(1297,67623522172948),(1298,69824827367455),(1299,292763116192899092),(1300,68727664451613),(1301,68727060865084),(1302,9076897086833690296498),(1303,69827377504309),(1304,62126769537041),(1305,45633759518740),(1306,508960090515644448),(1307,68727664549941),(1308,571992890025443359),(1309,9445881522749001547998),(1310,277331515718200808123054522372),(1311,8523620383),(1312,1139514621721690274),(1313,69825498669118),(1314,4612194984565687156772),(1315,572010484829143110),(1316,55531042127945),(1317,59380406591556),(1318,8523849836),(1319,76473634987712128990462130),(1320,139100435513372),(1321,6510329921),(1322,6510329887),(1323,98962556829748),(1324,8412616123095850721344),(1325,55531042054164),(1326,1026930678417760276),(1327,16711598144),(1328,9445602264932790042685),(1329,1080989267109322861),(1330,62128917127200),(1331,46732801212424),(1332,1148555905367113890),(1333,562985691106377760),(1334,16711688360),(1335,563017031214440493),(1336,864790091011850292),(1337,563003284097769520),(1338,10133700616),(1339,62128917299217),(1340,98966516178965),(1341,98964570120244),(1342,46732801245204),(1343,68727664943205),(1344,12684599418),(1345,810701265079681076),(1346,8855464086055177527368),(1347,8412616116498780954676),(1348,10133700628),(1349,1026930678417760325),(1350,16711590056),(1351,68727664648261),(1352,450407795855368221),(1353,5704810549),(1354,136901479956544),(1355,1080969474960269385),(1356,9482775008694309814369),(1357,4538191810746502094868),(1358,68725181521973),(1359,864790095776948309),(1360,62128917127235),(1361,9408965512754617892927),(1362,68726725189652),(1363,67627213692996),(1364,851279847053607069),(1365,8389287996),(1366,68725181546556),(1367,105559626350625),(1368,313080715180081920597080500675855549800514),(1369,62128917127233),(1370,55531042054197),(1371,454910296977907782),(1372,382843355278901268),(1373,92367500353631),(1374,46732801359908),(1375,6510215233),(1376,92368641007625),(1377,108307600261140),(1378,69825297104947),(1379,6510329885),(1380,152464114598858756501397245106032220438536),(1381,1116958684795887703),(1382,69827377897573),(1383,14966071328),(1384,1139528366354497600),(1385,10805747734),(1386,9445881522749001547966),(1387,12214525975),(1388,122406432757871135072337926),(1389,2040001),(1390,8855256863845388984352),(1391,16711483444),(1392,123314603042287727034376258),(1393,29139205685253),(1394,270245116848013317),(1395,68723503702036),(1396,73753182891143744342892677),(1397,68723033915421),(1398,11275083809),(1399,29139205799955),(1400,47830836420616),(1401,105014165512252),(1402,75566940623001156706558099),(1403,633902377916765230322947842246),(1404,16913473660),(1405,16711581748),(1406,16711606324),(1407,92365486825505),(1408,9076811516241478590614),(1409,631423777755100320911433457798),(1410,7084252354570109820981),(1411,68723839205405),(1412,572025877991792671),(1413,1148507519539707924),(1414,4685972948162437439538),(1415,495452589698629654),(1416,100066027806741),(1417,62127306489873),(1418,572024230469492830),(1419,14362534021),(1420,631419243840446821342454792354),(1421,8523409190731657134287),(1422,1040455223679312073),(1423,1823994134915096582),(1424,972895730301067411),(1425,9408965501208202059959),(1426,116554071703575),(1427,60480052568102),(1428,69826371133531),(1429,463922444504735782),(1430,69825297080351),(1431,77380144799408473029337248),(1432,563017031214735420),(1433,9076870067985174544455),(1434,563012082606833700),(1435,3984951628018747736073),(1436,463922444504735766),(1437,495452589698654246),(1438,572019282331623472),(1439,72846082459336082153635976),(1440,56631627399206),(1441,97926681115946059326627910),(1442,1135007172125007933),(1443,633902378211998707192077582498),(1444,508967237811183693),(1445,53332421115935),(1446,633902378359595112352035946518),(1447,4685972947612547407904),(1448,123314603001751481291939888),(1449,8389353532),(1450,307042076661112988414421516332),(1451,69825498669088),(1452,633902378470248625024578281678),(1453,4501460462632102674469),(1454,106115690905630),(1455,46731391918099),(1456,9408812373322977894601),(1457,454892702778163205),(1458,69826572509251),(1459,572019281996062790),(1460,981897982156210240),(1461,4169419068205819101221),(1462,62870636594536924620849285),(1463,62871559003799854209179781),(1464,1148557008100139191),(1465,62128917159968),(1466,572019281391763503),(1467,119988581118641876857143300),(1468,563012082607079492),(1469,138553766846531),(1470,16912310332),(1471,572025879736918076),(1472,68727060865060),(1473,1024107),(1474,6510207008),(1475,8389099579),(1476,8389091357),(1477,69827176046639),(1478,696387),(1479,69825296998447),(1480,614092011044941609281114112148),(1481,307042983687519092713074475052),(1482,436884902144081949),(1483,2271892347914856037619194541916176),(1484,2271892346101135253292025345753104),(1485,1040453574143418569),(1486,9408960992110882447510),(1487,25390246441303524251942918),(1488,9076798001594171465878),(1489,9408979023553701462238),(1490,7181475876),(1491,9408979020803647135934),(1492,56629546868774),(1493,8389009453),(1494,68726255427661),(1495,8389140539),(1496,56631426162767),(1497,56631425687559),(1498,56631627227183),(1499,59380540940324),(1500,3911164653923268296724),(1501,13422428227),(1502,436893149621911583),(1503,2271773491464582780496249394085892),(1504,59380540940356),(1505,787368252881775604444546056222),(1506,8523702366),(1507,69825297129531),(1508,9445881516150925017278),(1509,56631627014151),(1510,633901773896676370954240639008),(1511,572024229395554336),(1512,68726255132717),(1513,572025876515348512),(1514,4501496501875354517541),(1515,563009333827764284),(1516,562985691508899871),(1517,53331213451281),(1518,5172638446277990141194655717916862),(1519,1040449725718405270),(1520,55531042119757),(1521,1148538315999994054),(1522,10773353456489376153604),(1523,292760367212527647),(1524,9408879932815282184393),(1525,69826370846779),(1526,5111771402567281864138860839272596),(1527,9408979023553701355727),(1528,1139533865322922080),(1529,8043748802220925706402),(1530,68725181653069),(1531,2271899778577775274351287710793772),(1532,277332120402588641210264829996),(1533,571992890025566240),(1534,981902380337037398),(1535,6778691589),(1536,9076798001594171441302),(1537,21103644601263457654040081686669410348),(1538,6107603012),(1539,77078097884006443927306402),(1540,55530236723205),(1541,999917878961684551),(1542,604183655912936430039030988932),(1543,9445872508951535780027),(1544,1076486768202145926),(1545,69825498185759),(1546,4949472509843348838667799039115412),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1549,563012080190726176),(1550,77078245480477032680317118),(1551,125907571736628),(1552,1085473625552068770),(1553,69825297096763),(1554,609133602644441458771784630280),(1555,563012082606972996),(1556,1121514519011033236),(1557,968354193227153521),(1558,486444291670548557),(1559,7859209291242790887558),(1560,8389492827),(1561,9408979023553500029150),(1562,972894630655205523),(1563,309521886228212842424814747694),(1564,1080995317645164735),(1565,309519165997544756919495245870),(1566,572025879736934462),(1567,18279035132505850278052481566780014636),(1568,139654890217658),(1569,8191327264457543311495),(1570,4624924243810295344893577338691719),(1571,4949492320208892343561805540769956),(1572,436892599463739424),(1573,15302303844),(1574,1842000837849948164),(1575,11275083863),(1576,53332622778385),(1577,53332622712861),(1578,9445746393866841956512),(1579,572025879736934494),(1580,9187451443338951557268),(1581,77380661434355418943291554),(1582,454910296508121096),(1583,563012082606809141),(1584,7969916788280345002120),(1585,89618721202241),(1586,53332152680479),(1587,62128916791313),(1588,508963389319012425),(1589,4685981958111477899295),(1590,1260136400224025736392056744787298702361624607),(1591,74357129233564145680179283),(1592,9076770979996407218326),(1593,815243902068105350),(1594,959366237707739270),(1595,55531042054173),(1596,307042983687519092713074475045),(1597,2150168177918503742550628840783876),(1598,10810269458237556883522),(1599,454910296508039221),(1600,1008926177527193756),(1601,1148557009912316094),(1602,454917444139032612),(1603,139649251811423),(1604,53332421566496),(1605,68723839180832),(1606,77380144799411771564171424),(1607,52232909922324),(1608,131404458352765),(1609,5704802357),(1610,12953510051),(1611,69827377520690),(1612,29139205857302),(1613,53329870954518),(1614,436895897461628950),(1615,14227628085),(1616,69825498636355),(1617,5839020054),(1618,9445881514501254799550),(1619,9445881516150522241214),(1620,9408695262138332397718),(1621,8449581680390569533588),(1622,77380587633871627314798765),(1623,1139516265283977244),(1624,69823350931487),(1625,77379554463065167384281233),(1626,9076770979996205965462),(1627,5839044627),(1628,9002984002601856114836),(1629,562985691106394148),(1630,56630687899667),(1631,53332622712863),(1632,131398552535110),(1633,9076798002144061571207),(1634,1121518367436087431),(1635,633902378359595187678180262094),(1636,4665444488107986224187216522969223),(1637,1130525566757953671),(1638,35738289143837),(1639,35738289143839),(1640,981902380739707084),(1641,1463717712080592900),(1642,47833655304213),(1643,1153061706366836926),(1644,508967235931873297),(1645,1135039063399170237),(1646,5172623584951930333818784113606856),(1647,62871706577752443885592712),(1648,72845344589573134576918664),(1649,4990042282019735149658621567631494),(1650,1144046262788145329),(1651,436884902144081951),(1652,9076798003793396162710),(1653,7932955736241568268438),(1654,13503584177088541343783),(1655,1139534414205222940),(1656,1324114921872998406),(1657,68727664943181),(1658,959366236768223379),(1659,1013429776953188487),(1660,29139138748438),(1661,68727664451629),(1662,436900845800644625),(1663,51682885648415),(1664,73752924623204367514050724),(1665,68723033915437),(1666,131957436235919),(1667,657599221734318113),(1668,153825908883396691336129257461240671256608),(1669,292768064196567069),(1670,562985691710226461),(1671,631424986976139899957829845014),(1672,69826371051551),(1673,1031442526463664276),(1674,6644473876),(1675,62128917061649),(1676,490936345016475718),(1677,2150158273189152981948456065581074),(1678,9408852906269715120199),(1679,77077212323189069018480783),(1680,1004372544080191591),(1681,572025879535558743),(1682,15944260919304),(1683,131399223705680),(1684,161631296610313),(1685,6308945939),(1686,463918595878494230),(1687,508962289807368260),(1688,508962288800735305),(1689,1148538315932745878),(1690,56629077106735),(1691,4169401057655868620831),(1692,139646365827102),(1693,68723436593188),(1694,1148557009912447198),(1695,9408852905719624155286),(1696,53332421533776),(1697,62127776063527),(1698,68727664549933),(1699,563012082606973001),(1700,33853833920188962826453008),(1701,6107619359),(1702,2576128491667288936085707345477676),(1703,47833118138376),(1704,7859069666459330330756),(1705,2150158270771006118243477641109550),(1706,4685909879623765975069),(1707,262463237744553761983627837444),(1708,77380661366794279854874822),(1709,21763099804354644795244548),(1710,3910970977696532979718),(1711,508967237542551600),(1712,1008926177124515936),(1713,262474421489161483201370275844),(1714,77378373754336014173970577),(1715,999917878961954963),(1716,604180029024783608161655898245),(1717,14610298723676822274079),(1718,10469253137),(1719,116558701961237),(1720,1144013269787705364),(1721,572024230469533775),(1722,436896996973076500),(1723,47833118138388),(1724,77077323003650213278130359),(1725,68725181423645),(1726,77078245444448234050519202),(1727,262470492295739760873408970758),(1728,69824827506719),(1729,436895896656142358),(1730,69823350833183),(1731,7896161312436235182112),(1732,17043906764808),(1733,46732801130504),(1734,123708883837075),(1735,563003284097843253),(1736,21103644603738431038246131261432184836),(1737,262470492037476332791379714052),(1738,9445881521099197178046),(1739,92365487005761),(1740,307042076661112988413951754284),(1741,2150158270771006118239077849620488),(1742,8707894651363544965284),(1743,508942496182009901),(1744,76472860093845647872565441),(1745,382843355815911461),(1746,62129789599789),(1747,9408979013656820613184),(1748,18777495598732707710884520403124232236),(1749,14362878038),(1750,55531914371117),(1751,562985691710398512),(1752,53330676531248),(1753,15089914069593136472110),(1754,4685936917166730846270),(1755,20771337592410081520240230993746149422),(1756,1139537711398051893),(1757,32038674276312695781498884),(1758,9445881521098123124919),(1759,127007083364404),(1760,1652879341253935148),(1761,279808000370424893023302664236),(1762,9408979023553701355702),(1763,69827377856572),(1764,14160666644),(1765,3800470679781305237513),(1766,572019281593294921),(1767,1135026966690889852),(1768,279807395833728110513388732462),(1769,1035941177416278159),(1770,454910297112125460),(1771,454910297112125493),(1772,2150158270771006118239077111218180),(1773,572019281593180191),(1774,572024229798355023),(1775,1819482839713095684),(1776,55531444805705),(1777,572013783632502857),(1778,277331515939669825596911108140),(1779,212947752088533837111596662804),(1780,1581086),(1781,2271810634803806764752605657825289),(1782,1765467685556633606),(1783,562985691710447648),(1784,563009333827641365),(1785,46732801196053),(1786,17593662578695),(1787,12953395252),(1788,981897982156111924),(1789,80273342496881),(1790,73752924623199419241889917),(1791,869299743725289634),(1792,100067638419477),(1793,1080962874132307989),(1794,1324114921872998423),(1795,68726725025845),(1796,47832312832029),(1797,77078356129417370681475100),(1798,67623992074276),(1799,14227767360),(1800,131948576776265),(1801,14905446628856040955950),(1802,1135006070466060309),(1803,756690507694350397),(1804,1008905279020638229),(1805,1842008535035191302),(1806,46731324792854),(1807,47830836420628),(1808,77380661420849020725223623),(1809,17047232638),(1810,17046683712),(1811,1126035163149123747),(1812,10469515297),(1813,563001636575395866),(1814,508963388110798895),(1815,53332622368789),(1816,619027450555899340452879679642),(1817,1842018981268070406),(1818,122106193817084351813787701),(1819,292763115857379348),(1820,35737148104736),(1821,572024230469156911),(1822,117659824463924),(1823,72543998596404359639982132),(1824,572019282331172911),(1825,1139533865322020892),(1826,10773348928149528936452),(1827,117661972725812),(1828,6641399892413430374452),(1829,68010047270111171421732997),(1830,1008905278886256692),(1831,53332152950815),(1832,563012083076866116),(1833,936841641964216462),(1834,73751153519582914949652628),(1835,98960409002017),(1836,40136536670225),(1837,1148557008704381135),(1838,9408956494009484279928),(1839,64987031632188363206852660),(1840,68008718906355283084607510),(1841,1139534414608760884),(1842,4612172442925298786324),(1843,563009331411722260),(1844,572019282331312175),(1845,47833654919175),(1846,139099495915604),(1847,1580799754298769412),(1848,1819509227992162308),(1849,3136216737647807332357),(1850,1134975281657290772),(1851,3726688205987186515988),(1852,7584096273),(1853,2150098845719631791801134055735300),(1854,819702966642024501),(1855,391859900382445599),(1856,6632662411320140293001569326694466),(1857,508960088569397265),(1858,88255274473445787856699396),(1859,35736074223624),(1860,1139547060267761784),(1861,4685981958111276572703),(1862,35738289086493),(1863,307041168638461097597651427356),(1864,16644579448),(1865,436889300727111688),(1866,60480052453383),(1867,77380661420837475651690679),(1868,1139534415010627612),(1869,454917441991213061),(1870,98966516179026),(1871,15436619878),(1872,981897982156275784),(1873,68723503702045),(1874,131949919002691),(1875,631414709962848949953109344308),(1876,633902378470275652120437309614),(1877,20605326116852563957543899932555493420),(1878,122105677222655503794348064),(1879,40134322061329),(1880,40136536653841),(1881,1130507972356915350),(1882,508967235126427693),(1883,9445881522748867059900),(1884,35736074240020),(1885,77380661308242536359862432),(1886,92369446412309),(1887,105014299729980),(1888,810717756277645364),(1890,3579091728801565245449),(1891,14228455511),(1892,29139474219027),(1893,92367500091455),(1894,2150185501824687082370019671310342),(1895,11274821665),(1896,139102516789416),(1897,954843394345042007),(1898,92364815466516),(1899,139099160346652),(1900,609138438938101360918879723692),(1901,56631157776391),(1902,1787969188669833225),(1903,9335083949870810767524),(1904,62127776047141),(1905,32989308690452),(1906,139103321096220),(1907,1008859098928128020),(1908,1139490979067232343),(1909,900782054390890526),(1910,9076811512392852299977),(1911,1139534415414280360),(1912,1026935627428962436),(1913,14362673237),(1914,1031444175731146949),(1915,954832945830068289),(1916,53330676531260),(1917,139102516478048),(1918,14228660308),(1919,15033966688),(1920,12953288732),(1921,360328106927726613),(1922,14315123807345938309124),(1923,364833905914200072),(1924,106115154477108),(1925,12953485364),(1926,1139527817538994228),(1927,119687825583426245310545951),(1928,123151745294369),(1929,14363033768),(1930,74357239909520596370366484),(1931,1144053407868239900),(1932,1144046255203950665),(1933,77077839584557265688633541),(1934,139103724535895),(1935,51683154124822),(1936,69825095983126),(1937,756674560749117469),(1938,109962438246409),(1939,454892702778236933),(1940,819740899927302175),(1941,12953509940),(1942,140200686117036),(1943,463922444504735795),(1944,77078356151936474907369655),(1945,40134120751121),(1946,35737684910102),(1947,5192925804921273132636621099106478),(1948,65894242622850078675615876),(1949,11953981098307493601284),(1950,463926293466570784),(1951,92365487063069),(1952,85768417058849),(1953,572024230469034015),(1954,17046528094),(1955,1157564203730337856),(1956,71939609662750368669941926),(1957,65894242622850079749456004),(1958,1148557009174143191),(1960,1010193228122421062614792028192),(1961,9335065917325862551684),(1962,810733700538171414),(1963,100065692762245),(1964,572019281593229374),(1965,2147663877),(1966,14610384314609864917024),(1967,3911092592480805453844),(1968,56631425572871),(1969,463926293533294599),(1970,968374535534575763),(1971,8389042205),(1972,14363033782),(1973,117660629770304),(1974,37783470270965980770877486),(1975,139103254085719),(1976,9408843898519966613556),(1977,139102583685172),(1978,123708883886237),(1979,633898146196754211053377945757),(1980,5756041750219114651701),(1981,74357239927539943622721671),(1982,1148557007630540963),(1983,106112671072388),(1984,4685981958111545188425),(1985,67625804152854),(1986,89618721022015),(1987,1085478020913873028),(1988,144296839372822632637553643657061651038252),(1989,334878395189878547951124107566930805874835),(1990,76473561133181838802059428),(1991,1148540514956050595),(1992,1148557009375502524),(1993,1139543212245418147),(1994,2150170653798176453410861072367660),(1995,5704417299),(1996,1035942826683719814),(1997,68725181480980),(1998,343045836873655244371161456188085723365509),(1999,609140252142291278483858571411),(2000,32038895664264827462058000),(2001,572025879736737840),(2002,563009333827903561),(2003,14499438108649581494276),(2004,1076479072627450006),(2005,40134791921671),(2006,117111814070405),(2007,17047003262),(2008,436889300660125705),(2009,59927746158624),(2011,152464114416257645017047235912217445679108),(2012,139646432976929),(2013,11953940565911451246596),(2014,9076811514592278274198),(2015,29140346839060),(2016,563003285440143392),(2017,53328260268040),(2018,810717758425391156),(2020,1013427027972620340),(2023,7932924209393097015348),(2024,1416267480067650652312376431258245920090243135),(2026,463910898357043207),(2027,572019281996062765),(2028,563012082741321796),(2029,171521090423769054592253014266890599022622),(2030,572025878663061566),(2031,1085473625149415476),(2032,628949711360505988119847649435),(2033,8191327264457340747784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719862,get4 s2719862 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719862 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36b42cb8dbf11cd 0x15f442885348f93 0x2dcc4748303028e 0x36b4198885e9b5b) (w 0x1f241608bdf11be 0xd7c19588cb11c6 0x163c478825f06c2 0x1ba47b98c1f11ca)) (q (w 0x237c29e8ba09b7f 0x239c0798dad0afa 0x232c47187c91b7e 0xd7c1b0832b0582) (w 0x97c7b986c511ca 0x1ba460f858f11e2 0x13c42968ea68f93 0x13b26d6cf73095a))) (q (q (w 0x1b147b88ea707e2 0x97c7b9858f11e2 0xe343358bc087e3 0x1a3c25189c71a12) (w 0x51c18182c70586 0x165c3ad8f630a6a 0x3dcc26488e911b2 0x36b446f88e507ba)) (q (w 0x307c2c788f104be 0x1f24124824f0dd2 0xc0e2b6884e858f 0x239c427c2c711c6) (w 0xfc4204841b0bbe 0x199c2c788f11ee6 0x16e44274d099166 0x163c47886671ee6)))) (q (q (q (w 0x239a427c41b0812 0x22cc4278dbf8bbe 0x2dcc1638dbe909f 0x213c6fc84eb11c6) (w 0x97c7b98d090966 0x53471842c79166 0x2ec05f830f011a 0x120468f865f0a6a)) (q (w 0x1aa42598df9086e 0x221c7b883f10e36 0x36b446f86dd0d8a 0x22cc03f824504be) (w 0x23c47b982511042 0x177c682414d8b1e 0x122c03f808f0176 0x17426e88d487e3))) (q (q (w 0x23c1f880bb0e36 0xcac03f849f1d3a 0x239a02ec48b0812 0xec41e5863b13fe) (w 0x17456784ed0e36 0x232c4718b73029a 0x22cc163835b0656 0x1f2412282511042)) (q (w 0x1b143338c1f11ca 0x36b446f86dd1ee6 0x395c2c788f104be 0x17478588d680bb) (w 0x1fe3628ba280bb 0x22cc02e85f111d9 0x23e553870680bb 0x295a0a6c26b1ac9))))) (q (q (q (q (w 0x15cc03f425f8a7a 0xe0425d42c78ca6 0x1206325870687e3 0x15ea245c18b06c1) (w 0x163e2a584dd88be 0x62c7d98e390b5d 0x1ec5b6464b91ae 0x3a44e384ba8f93)) (q (w 0x141c0648d1a909f 0x295e3628c068193 0x3da553c5430ee1 0x86c31c40f781fa) (w 0x2234068837896db 0x32fa227c44f198a 0x2b1c41c488d8a9e 0x15ac1844ac78a5e))) (q (q (w 0x97e286825f11c6 0x2c02184ca7b11c5 0xe9472f850d933a 0x12b412f88870d6e) (w 0xe96305870484bf 0x165c30e86f70ee2 0x23a446c825f11ca 0x97e29188ef0da6)) (q (w 0x24fc39b8fdf0d01 0x97c2aa8a0b0c76 0x235c526861110be 0x27ec4a482e905fa) (w 0x10dc41c852311de 0x37e42568b1b11ce 0xc2409785250a2a 0x238c7e28ac684bf)))) (q (q (q (w 0x97e12f86b78a42 0x2b1e2b3856b1bf1 0x5a4098810b0a19 0x2b1c12f885f01ae) (w 0x143635b8a7b11c6 0x20e407b899d1985 0x29ec4718ac70a1a 0x97e256825f0d6e)) (q (w 0x27ca286c1ff06bd 0x13bc18446b78312 0x3c2446b425f84be 0x26763718cc68613) (w 0x4d24f9cd270e35 0x3b7409a4415882a 0x2c063968bc894f7 0x36c41b083311b6d))) (q (q (w 0x2ef25d1c18b17b2 0x1d0c3ef8bc988be 0x2e8a603c10d0222 0x8fc3304c1f9b52) (w 0xe7426d8bde998b 0x2bc237808689b7 0x1d0c3af80930166 0xcc41968d6b0f42)) (q (w 0x355a049c17704a2 0x2be2cb8bb51ec6 0xe14309874f1ba9 0x1d3e0738fa682ef) (w 0x21aa302c4390c09 0x12d408e4bb582e6 0x1b142b684e3063e 0x2f7e7928132863f)))))) (q (q (q (q (q (w 0xe3a558c5b91561 0x114460e4d09804e 0x44473d445187aa 0x4443a14c1d821a) (w 0xcb43a34d1b821a 0x5bc4984d1f8662 0x12dc5164d2792a6 0x355e11f82a4896f)) (q (w 0x6fc6b2cdfb1009 0x36b608788a89b53 0x23326dbc2971ec9 0x293a6dfc5cd0ba6) (w 0xe8c7c64a4f8966 0x38c635c81bf0026 0x22e476e8c050fbd 0x22f41f483e708c2))) (q (q (w 0x51271cc0c306fe 0x16dc14b874d0a66 0x106c31782d51c72 0x12d400e8ceb0d56) (w 0x293c7188c2b0232 0x1ae413b859b0d96 0x171c1d885d30ba2 0x13240e283cf07a6)) (q (w 0x6f472a462f9b7e 0x1aac0a081d50696 0x12d407a874d19d6 0x9dc2cd86cb0232) (w 0x5062e68dad0d72 0x6fc1d184310b6d 0x1ae42cd814106f2 0xf4c2e385cd1b5a)))) (q (q (q (w 0x9b45ef4141881a 0xa6406b802f15a6 0x199441986330856 0x1aac0df83a30b6e) (w 0x42c08c84df06f2 0x166c36582a5054e 0x174c2e886b904ee 0xf4c2e385cd1b5a)) (q (w 0x16da0a0c62f0282 0xe8e35c81bf0746 0xd2c0de842d0b6d 0x12d435582d503aa) (w 0x1b2c21883a31856 0x36b435c82770b36 0x18bc20683d30b9a 0x4d20a0c1411b7e))) (q (q (w 0x28b216ac8251e4a 0x166c36580130966 0x5041e786b904ee 0x3e2c6db85b68747) (w 0xe8c61583a9096a 0x1ae413b859b0d96 0x5046df83d30ba2 0x1b4437688d08747)) (q (w 0x9dc25a83a98d56 0x4c25983a889bf 0xe8c30884df06f2 0x9dc2cd86cb0282) (w 0x17346d685d30d72 0x22fc31783cf07a6 0x174c45f41418ba6 0x5042e98ef28747))))) (q (q (q (q (w 0x12a476e41418746 0x21740898d4f09a6 0x22e41d88def0f3a 0x3b3c0b788d11192) (w 0x42c7c186f08747 0xe8c1958351054a 0x92445e816f11a2 0x174c2e88277049e)) (q (w 0x50436585c70762 0x1b43b343a39b7e 0x4d409884d31eb6 0x2c1c19582a50216) (w 0x22f476788d106be 0xec413b82811172 0x9b21d4c16f0972 0x17441d440918122))) (q (q (w 0x50436585c70ba6 0x22dc2e988c10746 0x4a136c5d3054e 0x1ae4574850f0862) (w 0x144c29781448747 0x33d47cf8f8b0753 0x1aac1d183790232 0x9b41e983cf095a)) (q (w 0x9dc2cd86cb0282 0x5062e68dad0d72 0x15cc0ea85310289 0x13b428983a9003a) (w 0x50408c8cf51f3e 0x166c13b84ad0d56 0x2012136c6b90d96 0x10c466d43a39856)))) (q (q (q (w 0x6fc57482990dea 0x1c2c66243a98d72 0x13b42e58ceb08ae 0x115e365811b03a2) (w 0xe8a1d4c1010751 0x1aac22b83a904da 0x9dc2cd86cb095a 0x9b60a085cd0d72)) (q (w 0x1ae40de831b0531 0x3b640e78d568637 0x36b413b86cb03f2 0x5121d1c1410b9a) (w 0xe8c0de82990632 0x9dc67a8f9f0a26 0x1b2c35c8af501f2 0x3b7c00e43a98b36))) (q (q (w 0x2c2446944578dbe 0x137e46088d110ba 0x24644318d111255 0x197422b84df0a1f) (w 0x18ec6d681f91632 0xa9c0a082a10b96 0x17342e9826d0752 0x1b2c35c8af505a6)) (q (w 0x66a22bc2930b36 0x85c05d80b70b22 0x20422b8319041a 0xa842e58241001e) (w 0x540a0859b0d96 0xea408582a705aa 0x24205bc5d10ba6 0x163429085250b12))))))) (q (q (q (q (q (q (w 0xa640de803d0a02 0x1ae413b82d5016e 0x12c413685cf0b9a 0x174c1d480810216) (w 0xa9c00785d1002a 0x1b9458c401581f2 0x2062e988b6807b 0x2460ea84130cc1)) (q (w 0x172c04886e31e35 0x1994574837703a2 0x6f414c83190432 0x166c36581ed03e2) (w 0x17346d686b904ee 0x137a048c0150282 0xf4040826d0ba6 0x1aac0a085cd1b5a))) (q (q (w 0x1ae4365859b04ee 0xb4c6d48298816f 0x2dc2e281d11db2 0x540a085cd0122) (w 0x1b2c2cd82770d56 0x14b45fe40918d72 0x5bc76c81f90cba 0x24436f86e10636)) (q (w 0x9b40a085cd1b5a 0x1b2c2cd82770d56 0x14bc66d40918d72 0x3b7c7a540b7864a) (w 0xa4c2db80b71c62 0x12bc77a8dad0d72 0x28445128992816f 0x344448c420d866a)))) (q (q (q (w 0x64296885d041a 0xa640df8faf06f6 0x18ec32d865d016e 0x166c3658ed903f2) (w 0x36b42e986b904ee 0x5413681410b9a 0x30ea05bc091095e 0x18ec33886750492)) (q (w 0xd2c2ac83e31a1e 0x234446984d109a6 0x28946a78d4b0226 0x22e445e88c102de) (w 0x174c2e886cb119a 0x1a8413685cd1b5a 0x2dc15f8091093e 0x2462e9885d116e))) (q (q (w 0x83635c81bd1a01 0xe8410682a70121 0xa5416d40918b36 0x7d433086e50696) (w 0x4c210bcdad04ee 0x10ac21a80bb104a 0x16c15382970b6e 0xe8c672810b00aa)) (q (w 0x7442e582171632 0x35c08080ff0816 0x36b435c86cb0122 0x102400a81410b9a) (w 0x166c1d0820d081a 0x234c50888d080b7 0x85e0b788c08123 0x18ec4698ecb0122))))) (q (q (q (q (w 0x5042cd85cb0ba6 0x143c36581d104da 0x5042cd85cb0c76 0x1b2c0e882a704da) (w 0x196418b80188123 0x5040e885cb0122 0x166c13b86b900b6 0xc3405b40918d96)) (q (w 0x3e7415382990c62 0x359408081bf15d2 0x9dc2cd805b0122 0x542e785cd0d72) (w 0x144c69f81d4802b 0x3d94355850305ae 0xe8a02dc4b51642 0x16a048c30b0632))) (q (q (w 0x9dc2cd86cb0232 0x5042e785d10d72 0x15b439d405b802a 0x17140e88b030e26) (w 0xe8c1a586e519d6 0x174c2e782770d96 0x2de15385cd1b5a 0x24410ccebd1f35)) (q (w 0xa92048c5d305ba 0x74446985cb1922 0x6fc0de8d65016e 0x166c36580910532) (w 0x5042e686b904ee 0x174c460805b11a2 0x3b7478740918016 0xa6409a8b5f05ba)))) (q (q (q (w 0x359442e81bf02e6 0x16c048810b0236 0x71445c88bd1182 0x174435c82770016) (w 0x22fc2e98dbf0b9a 0x3e6a02dc5d3002a 0x127c561409185ea 0x1c344f086ab041a)) (q (w 0x234c69980b70cb2 0xa9431d832b1422 0x20dc63981d10b96 0x234400588c10122) (w 0x9dc2cd86cb117e 0x174c00a81410d72 0x4c205bc05b01ae 0x35c05b810b1d9e))) (q (q (w 0x20202dc5d300b6 0x3ec6b24081854e 0x16c04040b781ea 0x18c450b81f880b7) (w 0xec14f81430b6e 0x19745208299016e 0x6fc71882a10b96 0x1b2c527811b1aca)) (q (w 0x36b435c82770b36 0x3c4c02d81410b9a 0x3c4a01dc0150ba6 0x542e9803b0232) (w 0x74216820c8077 0x140c370856b0746 0x12d459086ab09da 0x5401d8f13149e)))))) (q (q (q (q (q (w 0x17442e785d30282 0x166c13b86b900b6 0x331415240818d96 0x38c46b281d10b96) (w 0x5401d8f13149e 0x16c2e685d30282 0x1b2c2cd82770d72 0x162c37c40f58102)) (q (w 0x5cc1f2813681f7 0x22dc42e84bf0ce2 0x35c45f88cd117a 0x3ec30885b30532) (w 0x9dc31d865d1482 0x13b424f86a11b5a 0x3d42b584e50d96 0xa9c02d803b1e26))) (q (q (w 0x1ae42e885cd002a 0xb6a0a1c5d30282 0xa6414e83a3016e 0x359407d81bf0c62) (w 0x172c0e781d11482 0x13b427286a10286 0x3c4c5278dad0ad6 0x174c0a080150076)) (q (w 0x9dc35c805b0b9a 0x3d404086cb0b36 0x6fc05b829881f7 0x7445208d650a6e) (w 0x140c7d485cb039e 0x36b407a840901f6 0x5401d8f13149e 0x17342e785d30282)))) (q (q (q (w 0x9dc35c805b0ba2 0x3d604086cb0b36 0x7442e5870f0549 0x293c2b98e311aca) (w 0x50400a803b1e26 0x1ae402d85cd0ba6 0x204365859b04ee 0x41418d40fb81ea)) (q (w 0x396c295834b1c62 0x3ec27285031196 0x3c4c527808101ea 0x50400a805b0076) (w 0x17342e785d31b5a 0x1b2c13b86b90ba2 0x2c4c840158b36 0xe14525403b92fe))) (q (q (w 0x2062518e2a80b7 0x3d628a852113c1 0x1bcc110841f0ee1 0x322c5d7836106b6) (w 0x23b45bc88ee81f7 0x5bc77b410591ca 0x50e0cb8cb28283 0x220a0e7c0e31a49)) (q (w 0x22a20e8c8a30bb2 0x1062120c10f0bae 0x9b627884ad16c2 0x190413bc6bb110d) (w 0x227c149cef91b1e 0x9b67be88af04da 0x9da14acebf111d 0xa5413bc64105de))))) (q (q (q (q (w 0x9b444e8ee9115e 0x5c008801b0656 0xf2457b426d911e 0x15b427a8f750ca6) (w 0xa5608788a90e56 0xa6435c80af1141 0x3d7c06b80dd01d2 0x15f42c08fc10876)) (q (w 0xa5444f8db10316 0x221c00f800b101e 0xb8c17782f505e6 0x440d4801b05ba) (w 0x229444981a5002e 0xcac75f82411146 0xa5e136889b111e 0xa7608785e31151))) (q (q (w 0x2ba150cdc91c4d 0x62c42d8e9b16be 0x7c14a889f1b62 0x273c58582ed05be) (w 0x165c15086b5110e 0x203c362829d1142 0x22bc00586dd0882 0x228c136889b052e)) (q (w 0x4400d832b0482 0x223c4528893002e 0x1ac452d88a08483 0x226c22088970542) (w 0x3ba440786c51efa 0x5c008801b0dba 0x43c0e888a884db 0x2d0467689fe83a3)))) (q (q (q (w 0xeec71984c0852b 0x101c3d9880b052a 0x2eb46f085970dd6 0xb745564297870a) (w 0x3ac44386b90532 0x6940d484c101ae 0x43c0e882971142 0xa7637d8893114a)) (q (w 0x221c35c8dfd0531 0x6940d480d701d6 0x3672150c37f0356 0x2a7455288870c22) (w 0xdfc15081ab034a 0x43c0e882971142 0xa7437d8893114a 0x69644b826d115e))) (q (q (w 0x13bc3958f77003d 0xd6c44f816702fe 0x69444d82770526 0x5c008801b0656) (w 0x9b4457810f1152 0x226c13b8ebe821f 0x22bc087889d0016 0x43e447824104da)) (q (w 0x37520d2c6c50c6d 0x1e2c39e89c3094a 0x6ae03680710f0a 0x7220e8c84f0981) (w 0x395c1af424183ca 0x9043ce82ff044e 0x23a433786690b82 0x38b2120cc310c36)))))))) (q (q (q (q (q (q (q (w 0x158a14bcf5d0492 0x25c61e808102be 0xbfc0f282c1058a 0x4ac0938a65052e) (w 0x1bc412083eb00e6 0x100461886d50c36 0x1d0c072800b11d2 0x1eec3ca8e330ffa)) (q (w 0x23643a087631386 0x94a040c0e901ba 0x4ac5d58d43052e 0xfac33a85c100e6) (w 0x20420384610c7e 0x1d0c71989e311d2 0x270c3d680e901ba 0x330438d408191b2))) (q (q (w 0x36ea120c6d10d06 0x185c0148d850492 0x1b6c2d48c851baa 0xe1447486830d0a) (w 0x2cca14ec25f11be 0x16a455b81cd0b2a 0xe14335866d1166 0x1c1449f8d850c76)) (q (w 0x97c46f8667053a 0x3dcc366805d11ba 0x22ca14ec33511de 0x12ea150c8e50ba6) (w 0x24fc1b3867507be 0x1a1433382a111ce 0x17446e825f11be 0xa8676086d311de)))) (q (q (q (w 0xfe423086250ce1 0xb4c1f8877085a7 0x93c12488b31c7e 0x1b6c36986d90542) (w 0x199c46c88e90d0a 0xa86472825f11be 0xb4e526841f1a31 0xb564ef822d1415)) (q (w 0x2fc216bcf931b59 0x1cbc1a342db8a46 0xc2e03183d885ff 0x3a5a07bc0ff01ed) (w 0x12cc7bd430d8dc6 0x5e62b98178862f 0x2bda18dc6010c49 0x113424243258ae6))) (q (q (w 0xf634f803c868f 0x183a1d0c60317f1 0x133c49d43a3870a 0xf6635c8c468753) (w 0x3622200c0db1d91 0xb44188442b80e6 0xc465c18f5c85a3 0x28721d9c4cf0765)) (q (w 0x2e0c07d444d974a 0x2e411a80a281f7 0x3ac53e40c18182 0x115e300849c846b) (w 0x932242c34b168d 0x1b1c242449d85e6 0x3cb4087834a890b 0x1406218863889bf))))) (q (q (q (q (w 0x22ca287c0131ac9 0x2932289c8b5002a 0x2c4ba45379876 0x166e0fe85aa8ac7) (w 0x330a2d9cf6b122d 0x25da2dbc6c50ada 0x240a2e2c00b02de 0xc6c33845c78d9a)) (q (w 0x186e0f389028c1f 0x248a312cedd0f39 0x10ec505462f887e 0x15d442b443d887a) (w 0x39b44684575908a 0x89c11685c08c67 0xfac7dd83e88c6f 0x19760b9887c8c83))) (q (q (w 0x3f520bcc1790b25 0x1bac3ef89c71dba 0x26d2330c4a3094a 0x114458c46659406) (w 0x1b7e73a89288cdb 0x35fa15ac2b515f5 0x130425e84a3094a 0x1bd61828c3e8dc3)) (q (w 0x3702385cf510af9 0x344c472829501e6 0x42c1d8813101ae 0x2e6c4fc84e311ce) (w 0x2ebc2be853d0876 0x23c43628a711916 0x23a4256825f09e2 0x237446f818b069e)))) (q (q (q (w 0x86c21a86388e1b 0x10d62a382d48437 0xfaa387c3b71505 0x20343d98edd1e0e) (w 0x25523b3c4ab1016 0x99412e48058f62 0x99634b866484bb 0x3032332c54d0ee1)) (q (w 0x15fa227c4ad089e 0x1c6a2a2c54508be 0x3ecc6e3483394d2 0x20e44a48ccc909f) (w 0x2b34472485b91ae 0x23b402e85d311de 0x79c14e88d69127 0x376c4718acd11de))) (q (q (w 0xa742e988e4853b 0x23c444988dd11da 0xa7645985d910be 0x23bc47185251291) (w 0x23847b98e471a6e 0x1ac3a1489382e6 0x226e55988e2912f 0xb04104815b03d5)) (q (w 0x2d4059835f045a 0x9440c38cd91462 0x2ce23a8e5900e6 0x193430b84610ced) (w 0xd7c4068d6b0662 0x23a442f81731a36 0xa7437d85b911b2 0x177c46e82ad11ae)))))) (q (q (q (q (q (w 0x232c0b98a18816b 0x238c30988ef10be 0xa7405a8d5f0ce6 0x177c46e82ad11ae) (w 0x14c41d188de816b 0x20e40adc5df11ba 0xd6c0da88ef05c2 0x1e746b5878517b2)) (q (w 0x43468d873d0e92 0x23a446c81730222 0x8405a8249049e 0x23b415688d711ca) (w 0x69444d40b590be 0x2cd40ad88ee8413 0x2a1c01081b502b7 0x29e446c81350356))) (q (q (w 0x5cc098820911be 0x239447680b510be 0xab446b85df11ba 0x3984471422d853a) (w 0x109c116864b0f92 0x29e4044803f074e 0x35c10488df150e 0x208442f81730262)) (q (w 0x235c2ef88dd0166 0x23a414e86fb055a 0x23b40ef81db03ba 0x2cda116c0b511ca) (w 0x185c1b08677040a 0x20bc04b43a7849e 0x31c0b1824902be 0x1d8468f873d06be)))) (q (q (q (w 0x232c53288e282c7 0x1e140da8b3511de 0x4c446c88e902c6 0x5cc09a83a700da) (w 0x216c477416391ca 0x238c76e85231ad6 0x22441c8ab301b2 0xdfc543803f11be)) (q (w 0x4d406b83a702c6 0xa7c42f81730262 0x76c0ef80b5045a 0x2cc41088d90042) (w 0x177c46e88e511da 0xa7437d82ad11ae 0x10e41e340b591d2 0x38cc1f483ed0fb2))) (q (q (w 0x1a245f24163824e 0x4dc6ea80710356 0x58e088816283b7 0x2a1c0ed815b14f1) (w 0x3f3c10488df11b2 0x237414e88e5016a 0x235c0b988ed0bbe 0xe9c0da415b855a)) (q (w 0x58c09a81ab02b6 0x23640b981db01d2 0x2a1c47284c90b72 0x2d47e7820911be) (w 0xab446b88dd11da 0x176442f85df053a 0x353c42f40b58ba6 0x353c3fa415b80d2))))) (q (q (q (q (w 0x27cc2bb846107ca 0xecc29e8c3117ba 0x23a423d81050712 0x2bec46b86fb11b2) (w 0x23bc47288ed0c26 0x58e3418a7e820b 0x18c121809f07a9 0xf601e8a690b86)) (q (w 0x42c01e81630209 0x23bc47086cb054a 0x20840e680b51ee6 0x174c47288ed0166) (w 0xab446b85df11ba 0xd2c0ee88e90df6 0x90a01ec29d110e 0x19b40fc809b0cb6))) (q (q (w 0xf435186a704fa 0x2d436588870696 0x23b40598821039a 0xab446b85df11ba) (w 0x774474829d0df6 0x161c2478e52807b 0x114439d805f0ad2 0x3dcc2e5871b1b2a)) (q (w 0x352c42f405f95f6 0x118423482490ee2 0x23a431d86710ce6 0x26e0fd88d711b2) (w 0xa9458b85250205 0x1a5435386a50b0a 0x1c6c6ca805f0e76 0xf404d8e470d96)))) (q (q (q (w 0x235c0598821120e 0x239430988e90df6 0x3dcc47788ed0ba6 0x73405a88e115f6) (w 0xa7415685df11ba 0x112c22a80ba80bf 0x18c4a483d5011a 0x1b4475986991662)) (q (w 0x77c01e809b00be 0x2cc410890703ba 0x184c47486fb11ae 0x23bc47685d311ca) (w 0x73405a88e11ee6 0xa7415685df11ba 0x5cc449835a807b 0x23b401e832b10be))) (q (q (w 0x235c2ef80b511ba 0x1cea01ec5d9055a 0x15b4726405f8dba 0xf445940638a7a) (w 0x3f043328cbe807b 0x2360bd8b4b17b2 0x26e47782c71cc5 0x165c5938f631ab9)) (q (w 0x22cc31d85e511ca 0x23a419583310e2e 0x5cc443848503f6 0x2ba059c03d11ce) (w 0x179445940b597fe 0xd7c05ac0b511ca 0x5cc5ec8b5f0166 0xf447388d911d2))))))) (q (q (q (q (q (q (w 0x221c395848503f6 0x125c29a409b8136 0x398c295843714f2 0x2d2059c05d11ba) (w 0x7fc05988ef17b2 0x5cc51c8cb116be 0x2364474809b11e2 0x1bda04dc03d11ce)) (q (w 0x2cb438481ff0db2 0x5cc51c8cb10e0e 0x23c420d833511b2 0x26c29e856d158e) (w 0x2e6204dc03d11ce 0x23455f854d0cfa 0x322c7e08b4b197e 0x23a41ee805d11de))) (q (q (w 0x238c0bd866711b2 0x44471940b58136 0x1f7c76e8137026a 0x23a4082cb5f080e) (w 0x2f242078b4b11b2 0x238c05a88dd02f6 0x17fc376409b8136 0xd7c310821f044a)) (q (w 0x322c3b8833101e6 0x2d63ed880717b2 0x23204dc09b1c79 0x15345d18c8b0492) (w 0x5ec5a58cbf16e6 0x26c47688d911d2 0xd7c3508aa2811b 0x3041228d0516c2)))) (q (q (q (w 0x1f40448b6f0172 0x58e27a8193092a 0x250c6b588970125 0x2d7c0b18821093a) (w 0x20e446c88e902e6 0x391c03188ed0936 0x310c42080210972 0x238c36684f51ace)) (q (w 0x26c7238063011a 0xa5a010c4b9007a 0x23a40e8808107be 0xed41f5406393c6) (w 0x44468d806308c2 0x236409b813501d2 0x350c0e4408182e6 0x18fc23083b50b82))) (q (q (w 0x271c03184bc811b 0x3b743a48795011a 0x2d7c040807100da 0x8446e89e302e6) (w 0x23b447388d911d2 0x412010c03d0136 0x18e5a5840f1792 0x5cc03180b311c5)) (q (w 0x84477805d11ba 0xa82010c8d911d2 0x27bc46e86851492 0x239c50888ef00ba) (w 0xcd425c8e4711da 0x26c01088f1127e 0x23ba010c85f007a 0x97c4708f731c92))))) (q (q (q (q (w 0x1052040c02111be 0x35dc1df8d2b18a6 0x62c4f385490226 0x150c2358c1e811b) (w 0x32fc5388c8b08c6 0x2f6404688e10e1a 0x23bc0c588d911d2 0xd3c47388dd00ba)) (q (w 0x23607d858080bb 0x17442f409385ea 0x1764718021007a 0x2d447782c71e19) (w 0x119c22f885f0a86 0x2384559858111da 0x20447888d911d2 0x238c0c5805d0afa))) (q (q (w 0xf4473802111be 0x239c471805d0e1e 0x26a4470405d807a 0x170204dc3b11266) (w 0xd7c059c21f044a 0xcac12041058c6e 0x20e44a48d0d0de2 0xf7472b809b0a4a)) (q (w 0x148c477803d11ce 0x23c4363805d0a7a 0x26e01088df0102 0xd6c110815d03d5) (w 0x5b45d78c8b06c2 0x252447086f11f06 0x3f242928eed1072 0x23bc04d88dd11d2)))) (q (q (q (w 0x23c4363805d0a46 0x26e01088df0102 0x1c547b6872b11d9 0xd841ad832b0442) (w 0x5b40b1c6d111b2 0x20e44a486f10de6 0x23bc04d843f0a4a 0x1b1c02e853d0a46)) (q (w 0x8446f808111e2 0x5b67768fc88137 0x10dc04b80c702c1 0xf5c72c806d1dba) (w 0x1e843b2816d11ba 0x2f640828c8b0622 0x5cc4778131026a 0x42c42f85230762))) (q (q (w 0x13bc2b685b709c6 0x239c46c88e9034a 0x1b1c01088df007a 0x26c02e808111e2) (w 0x239c4e58b38812f 0x272c26a40c7807a 0x20e40348e8682c3 0x4bc29283f701ae)) (q (w 0x5b627d839b1956 0xec427d815b07ed 0x238406388dd02c2 0x237c02e80970136) (w 0x58c378415b8042 0x2f0472b85251292 0x56a0b1c8e511de 0x5b40b1837f025e)))))) (q (q (q (q (q (w 0x23740b083b1077a 0x1b1c01088df018e 0x26c02e808111e2 0x239c04b8f7311c2) (w 0x3d6c6b140c7807a 0x44c6a5841b09aa 0x15bc42f8df902e6 0x238469580c70ad2)) (q (w 0xf447388e9012e 0x26c02e808111e2 0xe6c0b188f080bb 0x217c1fb8a2506fe) (w 0xec4257869b19ee 0x134429e84d3077a 0x42c69688dd09f6 0x127c25688e11ee6))) (q (q (w 0x237c01e88e700ba 0x4bc1fb40818042 0x12c40408841073a 0x237426983b109f6) (w 0x12b4470810b1a5a 0x237c473805d093e 0x20e201ec03d0042 0x1a409a817f0a4a)) (q (w 0x8446f810b007a 0xcac0ec82a4807b 0x1a6c1a7852510b6 0x12b47b988ef0d52) (w 0x2bec01088df00ba 0x127c67f403d807a 0x17425688e10a92 0xf4471802111be)))) (q (q (q (w 0x18a010c30910be 0x13ec655403d82ea 0x18e08984d480bb 0x2352040c1050e8d) (w 0x61404940218042 0x25e0bf81da8127 0x6d204dc07107d9 0x104c4ce40c78356)) (q (w 0x19d41018fa0825f 0x271c25f415b8ce2 0x58e22a8dd282c3 0x20120b6c3130041) (w 0x5bc2b1402b8056 0x76654787708357 0x11143b88e3b17ed 0x2fda0eec9df0e0a))) (q (q (w 0x253a104c7710492 0x2c4c0422d87f6 0x15c409742439326 0x9f60ba887884bf) (w 0xa5e0b7800b12f9 0x28f214ec2e7170d 0x15c467442a18842 0x10ec2c043098d8a)) (q (w 0xe265c28bb88627 0xe9e48482ad1199 0x15f47e0854d1ebd 0xfda1d9c17501d6) (w 0x359202bc06500ae 0x1212032c11b0232 0x26a429d43d58ada 0x102420983d78ad6))))) (q (q (q (q (w 0x116a1efc2130cc6 0x1a0220ac3c90ad6 0x3ef410980130862 0xa7c1a1836309d6) (w 0x13d42eb86cd0e6e 0x1af435543638926 0x12cc7de85150536 0x65c05084150026)) (q (w 0x10c40f8820f1882 0x1b3400681e70a02 0x1cdc33c82a709ea 0x175c2f1859d06c6) (w 0x65459740a18926 0x28434083df0426 0x175c366873703ce 0x4a050c49309ea))) (q (q (w 0x65428c8b2f0a52 0xfcc7f141f18e6e 0x704083803f00d2 0x178c1cc85210866) (w 0x3d54422410789ea 0x70608580211932 0x41c0098fbd0a2a 0x7c415686cd0b06)) (q (w 0xdac0f6816709ea 0x28427a81f1064e 0xd8c39b82a703ce 0x104c1e483d68143) (w 0x362c4c041078812 0xa6e6c589828427 0xc9e4fd82fb106d 0x148403482130536)))) (q (q (q (w 0x42c27080131c96 0x8c42c985f90ace 0x4405083691842 0x842eb82ad001a) (w 0x13d40f88107054e 0x79c39b86cd0926 0x14840e089508143 0x323400986a102ce)) (q (w 0x2842b6830d1646 0x1b3415381f1020e 0x28639b81e709ea 0x2840e0c2ad1e25) (w 0x329c00941f18a42 0x84e39b8345061a 0x21f2118c5150025 0x206c08988d3149a))) (q (q (w 0x264c52689948537 0x35c08080210536 0x86c31c8215007e 0x1a042f183f30c22) (w 0x114c2c9819706d2 0x3424987370476 0xab40f385250426 0x13ec1ce82310bae)) (q (w 0x4d46b68818807f 0x3caa080c11315e2 0x21f410dc9fb05f6 0x1a4080883110fe) (w 0x211c10d89948203 0xfdc0f381011326 0x14941ce803f104e 0xfe109849309f6))))))))) (q (q (q (q (q (q (q (q (w 0x4064ca800b1305 0x2840f8803f0381 0x211201fc3a715b6 0x2782050c8470016) (w 0xd141868ca70be2 0xc9c46941f18e6e 0x79c2f888d11e56 0xe9c0e081f10a4a)) (q (w 0x2c847de8bf283e3 0x84e36684f50232 0x46c18b84eb0031 0x3e1a10dc6cd09ea) (w 0x220a10dc21b0426 0xe9c0f8821b0be2 0x10b402b41f1807e 0x1aa408d849319d6))) (q (q (w 0x3cda02bc4f50f82 0x37fc1a18c210c5a 0x193c02b8231867e 0x102424987370236) (w 0x8c6204823080af 0x167435585210d79 0x75c0fa85e303aa 0xa9c675840d03ce)) (q (w 0x12d427a89510462 0x9fc08c87370926 0x32542dc80570816 0x231a02bc2ad0d9a) (w 0x15e02b82ad0bae 0x7c402b85210381 0xfe1d38adb007e 0xfe01f82ad1179)))) (q (q (q (w 0x371c02bc2070521 0x150c20341c185f2 0x75e154802083ab 0x7c619b83390ee1) (w 0x7d64c2800b12e5 0x21aa118cbf309d9 0x28fc42e423b947e 0xa6e017841084ff)) (q (w 0xab446182ad04fd 0xaa615688d3007e 0x261218bc5c51311 0x45c09943279ede) (w 0xd0e50684bc867f 0x34221b1c1ab130d 0xda65db89f70842 0xe663cc87bf0675))) (q (q (w 0x21821ebca9d11e5 0xbbc57343df9962 0x10360738dd887e7 0x1c6220ac2df13d1) (w 0x25f2213c28d01b6 0xc8a218c9d3153a 0x112e177828b0d0e 0xbc2228cad711f9)) (q (w 0x2acc484448f982e 0x380454584be892b 0x126e7358ecc892f 0xaac24ec5dd1169) (w 0x134617987a28967 0x28ca269c5dd116d 0x184c73244e185de 0x22fa280c2ef01d6))))) (q (q (q (q (w 0x2a5446285010a4a 0x2bf42e785dd093a 0x2c6c07a4501893a 0x92424d88c1095a) (w 0x22e446484fd160e 0x22f224dc2fb01c6 0x22dc24d84fd8bb6 0x173c4628837055e)) (q (w 0x8428085dd093a 0x35ec45f449b8966 0x12cc010849b106e 0x20da24dc5dd0a02) (w 0x126c57c85dd0a56 0x22fc63f88bc8967 0x22da280c021118a 0xaac010850105da))) (q (q (w 0x79c2ee85cf0966 0x126c57c85db093a 0x233424d8af90a46 0x1774466449b8bba) (w 0xa3434386ee8967 0x127415784d28a03 0x177455984fc893b 0x291224ec49d0966)) (q (w 0x127446144b38c26 0x21ba24dc5dd0936 0xac4461449d9962 0x175424d44d391fe) (w 0x62c60988608937 0x14d6446885c89fb 0x3c744ae456391a6 0xaac54f456792da)))) (q (q (q (w 0x3ac2708dd48557 0x9ec07c829889c3 0x14fe29f8f1e8b0b 0x8222c3c6131ca1) (w 0x1bcc5d786130c32 0x2c4364209849e 0x17160078f568b87 0x33422e5c6591949)) (q (w 0x4c00c801d06fa 0x22fa1bec5270a46 0x211a2e7c8bd070a 0x4c79c45d58a62) (w 0x177670b88d08bb7 0x2740cc45f9916e 0x143a316c59308b6 0x363428c850f8032))) (q (q (w 0x7428746398a52 0x18fe36c8a008a1f 0x176a325c17510d5 0x13e446045db8032) (w 0x19360c0838889f3 0x193e28f85330a1d 0x196e28d852d0a1d 0x21720b5c16b10b9)) (q (w 0x143a15bc863056e 0x107433b46638912 0x19b601e88628ccb 0x1bba33cc7b11e09) (w 0x23e21c8c2f90722 0x3aec31c46958562 0x1a5234cc4ff0e4e 0x47c38b46958be6)))))) (q (q (q (q (q (w 0x13dc39386bf0e2a 0x3884132411f8ada 0x14ea132c693136a 0x1a6e0978cc70812) (w 0x19cc028821f1ab9 0x24045318bc08d4b 0x5cc45b46a79206 0x1b1409746a990ba)) (q (w 0x230c0f388b68d7b 0x2172376c17502e6 0x2b0474946ef98d6 0x2b0409a470d903e) (w 0x22e401e885c8e1f 0x12b477647199192 0x15a409747658d82 0x331a097c49b0d7e))) (q (q (w 0x1a5c3498b610ada 0x27ac2298a3a8d2f 0x3b443e4c6c50ae6 0x1c8c0b788c1095a) (w 0x6441358cde8e47 0x1fd668d8aee84d7 0xece79588c90765 0x14bc28e8b6113c1)) (q (w 0x22fc406c4ad09e2 0xece45a885d0766 0x121440f83150299 0x2334239853d0e5a) (w 0x5d453285810afa 0x22f445a83451106 0x15f20a6c85d0766 0x2dc429e885d0dda)))) (q (q (q (w 0x53645a814d11a2 0xc565b8853d1e7d 0xc544688f671e55 0x53645a814d106e) (w 0xc5634986a1098d 0x5341d9cc4f1181 0x39c099414d91a6 0x15bc31c448580e2)) (q (w 0x1bb60a688c311a6 0x114c4608d790bf5 0x22fc31c800b0b96 0xd1437687170a4a) (w 0x199c469872f14da 0x22f2376c14d1186 0x1bb445a48198856 0x834091836a8ddb))) (q (q (w 0x847cd88c505ba 0x28a475e842d18ee 0x1b8c45f853b117a 0x13bc27a869f0da2) (w 0x164c38b871511a2 0x220c2b686c51196 0x234c0a688c30e5e 0x17ea091c6ed106e)) (q (w 0x164c27d80f50b96 0x83600588bf0cce 0x22fc469856f01e9 0x8340a688c30016) (w 0x48c46088d30e5e 0x48e536814d1186 0x48c106c3451169 0x2a242e4412391a6))))) (q (q (q (q (w 0x1cbc0b488b5068a 0x15b437688370cce 0x2174469814d1186 0x1bb400588c11d7a) (w 0x206e58f87a08bf7 0x3d240cc1131031 0x230c397820d19ae 0x17ec45f8123029a)) (q (w 0x230c2c8812391a6 0x1e2c4ac420d829a 0x1ac515874905fa 0x3b5409a80d901c2) (w 0x2fa446081131c12 0x22e42e888c50c26 0x21740b386ed106e 0x22fc39188d1103e))) (q (q (w 0x230c09181970bf6 0x27c22c8c8d3029a 0x27841fb858308a6 0x148428a839b1956) (w 0xda417e81b48b07 0x1e2c2c188c51456 0x1ac15187490f9e 0x3d6c06b80d900d2)) (q (w 0x44c7048ed515e2 0x22fc40f81671172 0x41c07a436987ba 0x231c1b488c10d8a) (w 0x1bb441b872f0b22 0x230c091819710ba 0x1c8c468820d029a 0x41e46985fb117e)))) (q (q (q (w 0xfac0858d1d1181 0x2b0423a8f3315e2 0x20dc4698107117a 0x65c40f885d0dda) (w 0x41e0a688c30246 0x13bc27d88191181 0x207c2fd88bf020e 0x230c091885d032e)) (q (w 0x329c07a4107829a 0x230c39788b5068a 0x41c46688d3029a 0xa9c53380208247) (w 0x22f40398171116a 0x2782106c123117e 0x83c349869f0422 0x2c8c6538b0106d6))) (q (q (w 0x98c397830d068a 0x23042b6888314ae 0x29b409188bf0016 0x234c0a688c3032e) (w 0x207c45a8107119a 0x22d2091c85d041a 0x48c106c3dd007e 0x41e0a688c3020e)) (q (w 0x3d7a091c6670419 0x20dc75e89ed136e 0x28fc461414d9192 0x1302091c1070246) (w 0x48c42e420d8b4e 0x136c57684e88247 0x1b3425688830796 0x231c55d8b14841f))))))) (q (q (q (q (q (q (w 0x41c09188cd041e 0x22d408386d30766 0x83c27883b2841f 0x190c5968536841f) (w 0x34442ad8d4b0c8a 0x41c09188cd1172 0x3bb407a421190ba 0x84446084ad0d9a)) (q (w 0x83e45a820f1186 0x23340838c3d118d 0x83c29188d08423 0x98e13f8106841f) (w 0x1662107c20f1186 0x220c0328231096a 0x1a2473b8abc8463 0x19d2153c0eb0d16))) (q (q (w 0x21721b4c645171e 0x79c45a436b8672 0x41a274c8c309b7 0x83c45e847102d6) (w 0x2cc17045379186 0x33e2059cb9506be 0x213c0fb45839a36 0x17ee0758f5e8b23)) (q (w 0x3542376cb5301f5 0xdc05d40fd81fa 0x1aec5c880150062 0x8407b80a3116a) (w 0xb742ee82ef043a 0x2e8c07d8771048a 0x1fc4688baf1916 0x22fc1e783d30ca2)))) (q (q (q (w 0xf42a188c111a6 0x14f442e8889147e 0x233422e845f08ce 0x1c3455985810afa) (w 0xec446488b90936 0xf7413188b70316 0x160423380b4806f 0x2f2401b88c71566)) (q (w 0x22dc45c88c90316 0x14c445f407f84c6 0x3de45c88c9007a 0x2e9c3b8824f1199) (w 0xb84195832d06c2 0x20dc20787db0166 0x150c03f88d101ee 0xdc46381050a7a))) (q (q (w 0x279c460818b1792 0x22dc44688d30762 0xde45c88c904c6 0xdc1318a53116d) (w 0x17845b6403790ba 0x1fe12e86810176 0x1662059c18b116d 0x12b465c8d690892)) (q (w 0x3dc02a8c6081ef 0x1b144f08c71072a 0x2f8c25684f116c2 0x3fc010405589e2) (w 0x1ba42fc82ef01ef 0x311418f40fb916e 0x8cc38940ff8332 0x2aac123421d8caa))))) (q (q (q (q (w 0x23445468a9e8467 0x22da123c8bf14da 0x2b9a12eca6d0a6a 0x12b465c80fb01ae) (w 0x2b7c53684f30d5e 0x2d1a07dc8d1048e 0x365c45b42e183f6 0x29b405943d394da)) (q (w 0x3ec1e988c08167 0x27c45f98a9881f7 0x15cc7d48cb509ca 0x1b04441830913c2) (w 0x29b445b818b1512 0x22dc06b80fb0ac6 0x35d445b43d394da 0x217453680d71182))) (q (q (w 0x29b415588be8893 0x11241e984f3116a 0x34c2cc42ab91a2 0x27841e686e30612) (w 0x2d841ce80550b3a 0x3372069c4ad1a26 0x2a5a184c4130ae2 0x17841e6c8bd14da)) (q (w 0x13cc3578883089e 0x1fc372871087a7 0x220c1e6870f0e4a 0x42c2bb83470166) (w 0xf4c019845508a6 0x2e742b984ad13d6 0x34c45e830913c2 0x91c35784f31852)))) (q (q (q (w 0x126c07d82ab0d82 0x1fc12e88d280ff 0x2ce13d802080ff 0x3642069c07f0765) (w 0x3ee16984d5196e 0x91e3228b8b0ce9 0xb9c1388b7f084d 0x4f212ec6d305b2)) (q (w 0x9cc06d80cf15d6 0x1dec2ad85510996 0x1e743d083a90e86 0x3ec1f1824704ba) (w 0x328c03686d305b2 0x5bc4bc40fb8212 0x81c59e413d9392 0x5fc0718e3684f7))) (q (q (w 0xc8c0fe8e0c8557 0xd1e1758fb306c2 0xea6547846907d9 0x821d9c5eb119d) (w 0x6ec01043198632 0xa6614c80208377 0x8207cc0f90041 0x1aec01043cd8d6a)) (q (w 0x112635c802087a7 0x8213cc2790041 0x6f401041b98372 0x6fe0df8020837b) (w 0x8215cc2810571 0xa0454f431d863a 0x132e5548020889f 0x82328ca410041)))))) (q (q (q (q (q (w 0x31d401046b59722 0x1aee62580208d73 0x82386cc730041 0x33d4010470f8e9a) (w 0x1c8e4fe80208e27 0x35c2392cc2f0041 0xa0470c474d8502 0x208649b80209033)) (q (w 0x380a41cc28114f1 0xa0416848418502 0x213e1408db885a3 0x821ecc3d90041) (w 0x30d401042b38566 0x40e140810290b7 0x385222bc28108ad 0x2dc010485f8502))) (q (q (w 0x5600a8020816f 0x8224bc281092d 0xa042b340218b0a 0xe3450f8b628503) (w 0x9c0128ab8871b 0x16163ed8e708acf 0x7c62ae855503e1 0x221e0788e730521)) (q (w 0x73a449cc8f1401 0x14bc287489780e6 0x2e2c6a9489b8a3a 0x35cc3398c310582) (w 0x1b4c6798a111b8e 0x15542ae8fd0913b 0x1c6c02f8716913f 0x2c435405f8d86)))) (q (q (q (w 0xd9407f46c382de 0xc0c14f84ea81ff 0x126c78988a19196 0x21aa451c3dd0d2a) (w 0x1a5478945c38b86 0x3fa452caf90a46 0x11fc62a84530a56 0x232c1818f4d0812)) (q (w 0x2be429188a3114a 0x126c39384ff0bce 0x196474440ff87ba 0xb4432848a59e9a) (w 0xebc2d889ab1426 0xc7c006805907ee 0x114c23f84090ada 0x13d434b852b0606))) (q (q (w 0x8fc6d687210d8a 0x17d2006c8cb1e9a 0xfdc05d839f04ae 0xd2c0cc807d0116) (w 0x340328b710692 0x315422984eb0a56 0x22941818d0508fe 0x232c2b684f51e9a)) (q (w 0x148c3908dad0076 0xeca01dc0ff13ae 0x28ac4d7407d8bce 0x249c42a82f513a2) (w 0x3fe292803b00fa 0x1484455830d1215 0x2f044dd42578e5e 0xdfc48583450b96))))) (q (q (q (q (w 0x1cbc4d782570c26 0xc546de890a84af 0x13ec39789d104ae 0xec07f85211cba) (w 0x19c6b240ff80fa 0x5141ce83f501aa 0x1b9418a845308b2 0x1ca438b86a10d46)) (q (w 0x126c17f83650386 0x11fc2c983dd0d2a 0x143c2b7852509f6 0x19e3938521025e) (w 0x35637282790d55 0x18b404e865f1991 0x3540a287131aca 0xe7426183ef07ea))) (q (q (w 0x11fc2c985250332 0x359206ac56f09f6 0x114c41383f700ee 0x316442d807793e2) (w 0x19c15c819901aa 0xf7434a849b0242 0x164c3b286bf0d5e 0x15bc29284fb08fe)) (q (w 0x1c9c290812f0a1e 0x164a033c49b0b3a 0x15bc292847f0332 0xabc290812f0a1e) (w 0x231206ac72709f6 0xdfc46688c71fb2 0x316425880768243 0x11fc03380d50242)))) (q (q (q (w 0x1a54097850f0ade 0x1f407f849b0e4e 0xec1ee84fb0a42 0x1a4085812c80cf) (w 0x8dc11e80bb054a 0x35bc6828c3907b6 0x17e41ad88b680ef 0x1a5403b87170656)) (q (w 0x1a6c3518afd07ba 0x10cc20486bf0936 0x14ec244859302ce 0x13fc39386e9025e) (w 0x1f623f866280ef 0x1f42c980770331 0x1de39384ff025e 0x21744608e7f117d))) (q (q (w 0x2bf403b856d0d52 0x22d203bc3dd0d2a 0x1dc1ee80d58d2a 0x22da033c03b00ce) (w 0x207a07fc3dd0d2a 0x2b7c17788cd1462 0x19c34c819301fe 0x233c01d83dd0d2a)) (q (w 0x1f458e86bc8077 0x19e2b68593191a 0x300207fcd77124d 0xb8c26841218d8a) (w 0x3d24030871a825f 0x1a8427286590bbe 0x1861e586c909c6 0x2d820a1c7370285)))))))) (q (q (q (q (q (q (w 0x17a0a2c4ad09e2 0x1a9c48641c38cb2 0x3d9c48642378b72 0x6b44fb423d9076) (w 0x1b4c540837f0042 0x8f44878901121a 0x51410985250a46 0x15ac4da84c71a26)) (q (w 0x34427a801b17e6 0x148428a801d09d6 0x2c6c1098903095a 0x145400e84f50036) (w 0x26e2010c4ad0a42 0x26f44df89a7159a 0xfdc02c829a81a3 0x12b41cd8cab00b3))) (q (q (w 0x16626280588427 0x8da11ec3a71249 0x131c1bf8dad0426 0x16406884ad136a) (w 0x2c6c77686cd0426 0x1f45f981450ad6 0x12b427a8dad0a1e 0x8429085150a46)) (q (w 0x842f888b48043 0x1662568eed0d9a 0x8402c85f101e9 0x166101859a8043) (w 0x1b1437185710e21 0x21840f3886281a3 0xccc19c887d10de 0x148428a8b688427)))) (q (q (q (w 0x8de25684ef1636 0x75c1ee8a591525 0x8dc48b88b70ba6 0x5e212bc5b9140e) (w 0x17544c941798ada 0x264a13cc2ef05da 0xbb417788470a56 0xa964e38dd68537)) (q (w 0x2432157cdab1231 0x14e2168c83b05f6 0x28fc41842ff8852 0xc7e2918326861b) (w 0x60e6b681831059 0xd9625884af0bb5 0x21f21cdc0b30d55 0x75c467439d9112))) (q (q (w 0x2b2c4c8439f9216 0xf2e29289a08767 0x344c39180f91ac9 0x2c31940f98bc6) (w 0xfd62c8835a87b7 0x22da219cbd910b9 0x3d441b81431d72 0x13bc0108bdf0a4a)) (q (w 0x4d4110862488b3 0x2ebc6868b071916 0x207c0a188b702fe 0x22e44648f3301b2) (w 0x148c4688021117a 0x149441b414389de 0x3d408584590286 0x139c36688b48287))))) (q (q (q (q (w 0x50e0a184ef095a 0x50e0a1856b01e9 0x315c679889f10b9 0x232408382110da6) (w 0x233426485771172 0x1b541044459918e 0x22dc2fc8b070de2 0x20dc46888b91192)) (q (w 0x234429284590413 0x10dc0a188cd0a46 0x12b427780f51636 0x11660f4885c8287) (w 0x17e41048c8b1f6d 0x2e2445c88c9116e 0x22d421b8f2b106e 0x38240b480e101b2))) (q (q (w 0x149441b816f1c3e 0x21740a188c107b6 0x3863958ca681b3 0x230a06cc0d901e9) (w 0x1f0a07ac0d9189e 0x2bc0db414388e6 0x2f7407380db118e 0x1a1c3688cbb051a)) (q (w 0x1e7429e8789146e 0x1b3c45c88c90afa 0x88419588d30dd2 0xd1c6c782ef06c2) (w 0x41c45b88c30316 0x82421988b68413 0x230c08388b70316 0x2aec4ef420981b2)))) (q (q (q (w 0xdae20387a306d6 0xdaa1edc9fb0411 0x1b4c5e788b91192 0x103c17c80d91186) (w 0x83c45e83db16ae 0x230c1048a2f116e 0x3644618aed01b2 0xf6e2a78b2c86d7)) (q (w 0x364461820910ba 0xdae3cf820986d6 0x1ad414f81bb1065 0x46c04f85990996) (w 0xdc276845b0232 0x23342b984870ca6 0x14bc28e8ab313c2 0xf4c25686cf1106))) (q (q (w 0x3d446086cd01ee 0x22344698209116a 0x230c1b588b710ba 0x230a01bc8bd01b2) (w 0x207c23980d90b02 0x22dc0c588bd006e 0x203406c88c306d6 0x230442e888d11a6)) (q (w 0x22dc06c88c301ea 0x10ec629403786d6 0x1bc436a85810126 0x62c01b88370bf2) (w 0x230c45c836b116e 0x22da01bc6e901b2 0x14c446840939d96 0x3b468d40f7806e)))))) (q (q (q (w 0x22d43ef8f2b1936 0x103c45c88c91792 0x2174083818116ae 0x3dc41b88bd118a) (w 0x7e2076c0d91186 0x16040de845d0cae 0x1a7c35183d91da2 0x189c12d81d3181e)) (q (w 0x230c44188cd1e8e 0x23440b6834f01b2 0x36429b416d806e 0x2d5c603885c83a7) (w 0x4dc0988071081e 0x3b40e9816d01c6 0x22f445c88c9020e 0x230c07b88370302))) (q (w 0xb1c76840ed81b2 0x3dc55988cc81ef 0xdc46880f51182 0x22dc06c88c3117a) (w 0x3b445b856301da 0x76c0d91186 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,712789),(6,5172640919135090053105432797978806),(9,119860593524869),(10,127008962437172),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(16,123709488275657),(21,2150158272584468679683760567369749),(24,900812295524917382),(27,117109263671417),(29,631421963886660980207827189880),(30,3911146639524423548959),(31,1013416031312281672),(42,77078023979931611512225960),(43,490925348289355796),(44,55531914272813),(45,59380406591561),(46,8449622212787215868052),(47,5172628539734992374234409397125310),(48,77077544396112542662516937),(49,51682885550111),(50,1080982120351064196),(51,77380661308242536896733344),(59,42374193279914731471405084098012872829),(62,1080987620258488521),(63,1135044009724805217),(64,963149390898590208440752504864),(70,309514329593235973809168154656),(71,4685959439013628117054),(72,562996687027806228),(73,105564391596095),(74,77078356160951919358484642),(75,2048733841840902489899725192667156),(77,43985364615173),(80,117661972529180),(87,17614360282423148789742580150055354372),(89,12013690932),(90,170159794802600681392786786004280933613599),(91,1080950232232017972),(96,62871743399174749788635270),(99,2048733841840828639861489692385284),(100,2150170652589545835751205056823317),(104,1153061708313092311),(105,138555176583265),(106,16711598152),(108,15101239464),(111,5704687635),(112,1148550411231813822),(118,117111411507321),(121,463926291318824992),(122,14295564375),(123,9408979020803177357480),(124,8449577176790337634356),(125,21104030014092484563928921025487642628),(126,959359090143961222),(127,9150449817664929128468),(128,139652339761278),(129,40546078795684046724134849727345754165),(130,463909248888594464),(131,12953387134),(132,572019280922140745),(135,140200619008163),(143,9408960997608574746814),(144,9408839394920943370390),(145,132504641609896),(151,15089999660526313381934),(158,68176902283348),(160,1139480530552258625),(161,436900845800923153),(162,1148536116775346377),(166,6198808623640297979936),(173,279807698249605411214385856528),(176,262468980880201815603684622340),(177,126457260597391),(181,92367500353616),(183,16980287575),(187,4612194980716322824212),(188,77380661308242536896782496),(193,123155772473377),(206,32040223829836485148057604),(207,161635054764071),(208,8301940153461960220805),(209,213861857525859),(210,1148541614467752086),(213,139103522553943),(218,1315079681447600132),(219,1315106069726666756),(220,125905424130100),(221,95118829854772),(222,125905692565556),(223,125905155432500),(224,572025875709927444),(225,5172628539734734088291079553548478),(226,876630),(228,161631296610310),(229,463924644064911433),(231,29139004432392),(232,3911092592480805748742),(234,1010191112170186327141122588703),(235,12282306612),(236,20771662150581448055358514477337526316),(237,250089580302844542223214968852),(238,1416267481563093019559529686223381894827294764),(243,139103321989303),(244,52231030431764),(245,38085074311363110877102110),(247,869287646614044804),(248,314468810017930061362114166815),(250,123159665344608),(251,14905541226988472623148),(252,102266259734690),(262,490947890425143316),(263,117111478821032),(264,8855473089409027383358),(265,572025328839942191),(267,139102583955624),(268,756690507694514236),(269,596755108945925411924746715268),(270,633902378359595188228338614447),(278,16644776003),(280,334877730393311734379236969033347462381700),(281,68725181480989),(282,5704687652),(283,8523409190181766955072),(284,572025877991768095),(285,116556756164692),(286,16107044928),(288,77078097798420454123036742),(289,138552828133500),(291,572024230469304367),(294,35738154803217),(299,8523409190180357595200),(302,38388006967725949421264902),(303,77380661402831324217827543),(305,12953387105),(306,5192928282312841019316481390469320),(309,72845455400660107969831048),(310,140204712722595),(311,572025876515299359),(314,14351972260597132320786),(315,959356339216719933),(316,7896165777551680577589),(317,4685981958108189401125),(318,131948912320545),(319,11275329633),(320,8523359642333554999349),(323,3726683693039764267029),(329,7859047130865517207614),(330,110621361578704934185582662),(331,139104327958615),(332,9002857882567748780084),(333,8301998650772918083637),(334,8389091381),(336,33853944789817235360546820),(337,1842008532686258180),(338,2150185507567564412954014323359748),(339,55531981676597),(340,1144020420506026056),(341,35737685041181),(343,14362001472),(345,92919671816244),(346,16711491636),(347,16710631454),(348,105565331456053),(350,3911029531088892821543),(355,1148557009375387855),(356,9076622334260735811613),(360,1135007172124975157),(361,572025877320769606),(362,69827377741871),(363,139103590449315),(364,563017031214342189),(365,139102516789344),(368,633902378211998707192077500461),(376,122106193763037305243082784),(383,1135030266031120540),(385,77078356133924276428005582),(386,69826370871355),(387,633883637795466583818462560413),(388,77078097834465200302645448),(389,1035947224730230935),(390,85770430586908),(391,1139514621251829917),(392,1783494176277905440),(393,53332689936416),(394,1130522268021588116),(395,139103657705574),(396,103915459944500),(397,37480722248663321169739820),(398,139100905775156),(399,139102583955552),(400,15089945617330784911409),(401,563017030878896181),(402,77380661366789332052598982),(403,139103255052384),(404,9002984003701568995476),(414,139102516789276),(415,84023517438316390830374918),(416,1148524020670759074),(417,572017632124510228),(419,562985691106353184),(421,1148522920622260386),(430,3800484178484686872608),(433,139103523487844),(434,117112150016204),(435,572019281995808830),(436,572019281391910959),(438,80273342496835),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,9335065931073784258625),(452,3911164660520807825428),(454,454910295165534213),(455,11953868503918762827780),(456,563017027187785773),(457,11953940565911115702276),(459,486444288650149893),(460,32038895686787773401235486),(461,75566940623001156504936500),(462,138546787393623),(463,16643981364),(464,33854018585804027250196524),(465,55531042054180),(466,4686022494356817854511),(467,16107708528),(468,4612235519709502054408),(469,1026932878649892996),(470,1026937276696404100),(471,1026937276964839556),(473,1117010363385913439),(476,119989097659022580941733892),(480,12027736550504854519879),(481,12027664488512367419398),(482,1013423178742210624),(483,12027736550504854511622),(485,1117009816113315936),(486,16980549684),(489,16443416628),(490,633902378027459205012183679138),(491,864791192402567221),(493,69825498406943),(495,100064081485884),(504,46734747738185),(505,68723839246356),(506,122106193817080500771586080),(509,14563614787),(512,3557064723),(513,7181492294),(514,46733271146516),(515,15053020595190753755202),(517,923326993851793540),(518,262470492037476332792856092678),(519,53331481927712),(520,932334193106534532),(522,46733606740021),(523,986377388634980484),(524,123709354000547),(531,30225580730828577084637190),(533,40134254968849),(536,9298239993615932203061),(538,572025878663061551),(542,69827377635407),(544,139099160354837),(545,38387453479846891496267846),(547,7933005284632488460420),(548,16443547700),(549,563009331411722276),(550,314470925859556380640910016543),(551,864783495821172789),(552,14362787863),(555,864759856120029237),(556,92365352591380),(566,53331481591825),(573,563005485335814217),(576,110621398517234025747955790),(578,40135731363845),(581,53330676514864),(583,21103786607843360405955800022187941920),(586,1080963972637204545),(587,8412616117598292688949),(589,2040039),(590,1008876141962338364),(592,1315106070867517444),(597,13503584177088541343790),(601,563012082606768164),(603,9076897086833690034323),(613,851275997957562420),(615,6308945987),(617,16711942240),(621,139103321989288),(622,53332622827593),(623,140200551833772),(624,4612140928723895984181),(626,999917878962077846),(628,139101174300768),(629,1013428127551529110),(636,1121515615501860936),(638,100064081748033),(640,563009331076177940),(646,292768064733552672),(647,131956026753228),(648,46732801212438),(649,127008962314292),(666,92367500353601),(671,53332421566486),(674,436896997912944672),(681,68723503702052),(688,4612176966316739493941),(690,2555846082063747991168796903096350),(691,382835106726879237),(698,5755942653981862035484),(705,14647012061239929184260),(706,2150183033198643116707902099070980),(707,68727060865092),(711,69825498570825),(716,92368775725188),(718,15436906723),(729,117661972824128),(730,495452590436966473),(731,9408852906269715611783),(737,14363033630),(738,12215050373),(739,135805122830438),(740,633902377990552206066352316566),(743,954873083440439365),(746,1139528367763800092),(750,1134999475543613501),(764,1135012670489198653),(765,3911092592480805625888),(767,67627347927078),(770,56630687965263),(772,15052921508301967499268),(773,56631426015279),(774,508950742452011053),(775,2515298598550835377058386100469804),(781,1139537164663005286),(784,13429734148748914294828),(785,13429788193594314162220),(791,69827377619015),(794,77078356174462170833584300),(795,56629546967087),(796,131956496515229),(799,21103989431939094691250178431488901150),(800,97926681115942210632744964),(805,116554742792225),(806,3911164660520807800852),(807,139104328728733),(808,1139514621251829812),(813,139104328786126),(814,138546787131425),(816,17614360275001251874132284809991962628),(818,508966136688713776),(822,58032350488141724809445440),(828,2150183033198864486649485104529412),(829,80273342496820),(830,35737282273297),(831,98531217821736868141146180),(844,77078208559968936361459869),(845,42540468503563585849316579985032118428),(846,999917878962077875),(850,279807698323509484947826376743),(852,12886278177),(858,614092011044941602134019964980),(859,53331213074449),(860,959359089606967348),(861,15301640244),(865,16979255326),(879,1135012667535843348),(880,3911092592480604028934),(883,572013783363952671),(885,463924642991120452),(886,37781920586814161838112800),(887,6198678028048405372993),(890,172881721430969245289672353056905501196332),(891,314470321470415540720478142508),(901,123314603042287726832926752),(902,756691059061342260),(903,7748326147773932134452),(907,1153061708313116862),(908,92365486989385),(913,968391031362986036),(914,7859209280796557885492),(924,46733606690845),(926,1751936540138848260),(927,138546787393569),(928,1769950938648330244),(929,1787965337157812228),(930,5704671252),(931,1751958533056086060),(932,1823994134176776196),(933,3318039),(934,1143983028855808020),(935,1769950940997263366),(938,3252489),(939,3318025),(940,3350793),(941,463924644199129120),(942,3219725),(943,3318029),(944,3186959),(947,171520924371703910905134335326793866002450),(948,98531513046213137300832328),(949,3186967),(950,3252503),(951,25994340227052891329839108),(952,262470492037476332793191841836),(953,3350807),(954,3219739),(957,3318043),(960,1301576577401798660),(961,3318049),(963,3219749),(964,3252517),(966,3350821),(967,3186983),(969,3252519),(971,3350823),(972,1769972931565568044),(973,1787960941393371154),(974,1783483730447679532),(975,12953387060),(976,1819512527466643500),(977,1842030525603495980),(981,3285297),(983,11252991316006586122306),(984,14352044320389790793794),(985,14499618272979467206722),(986,14794766178158820032578),(988,307041168638452088749129302044),(990,123617240136390028231540764),(992,7969961829224622252167),(994,80273342496875),(996,77380661434343326463181007),(997,262473514794756239832910438404),(998,3318085),(1000,3187015),(1002,3252551),(1003,3318087),(1005,14942340130748496445506),(1006,14647120165776485146642),(1007,14610298737421724516418),(1008,14757800630218742456338),(1009,161085299392611),(1010,1581123),(1012,15033172032),(1013,3318097),(1015,3318111),(1016,1026900988382969956),(1017,900800198816596040),(1018,119988322805678049767612420),(1020,954843394345042004),(1021,864771401797632064),(1023,1134987379439861884),(1024,1143994578694602878),(1026,2150158272584468679683760567369732),(1031,963850593599782998),(1033,100065357119620),(1034,1035908187637710950),(1035,1008886589873487968),(1036,1008859098793811989),(1037,262463237744553761984366157830),(1038,657604719426961424),(1040,77380661434346623454306356),(1042,12886081569),(1044,54429382639636),(1047,52232104517700),(1050,21441953300487),(1052,85767611654165),(1056,1080925488924762133),(1063,139103723774005),(1064,62128782958640),(1069,972894630654926900),(1071,1134975281522974741),(1075,80273342496798),(1083,62126769553425),(1088,1148557009912430780),(1090,1639378441399312433),(1091,46733271146501),(1092,6510272543),(1094,69825498456095),(1096,33852395074151213481426960),(1097,17614218290706688381977924330357768212),(1098,153825244208539188248218461430575914139692),(1099,40135731421201),(1100,9408979014204631015586),(1101,131955691208861),(1102,38388006967750141965844546),(1103,172884213875445636268600620561431974633503),(1104,631425893449107672498221686967),(1105,631425893781194101821065994423),(1107,454900949786730532),(1110,1148557009375518910),(1117,1134992872366907445),(1125,1148557008301646014),(1133,2150098844208105591415719610859524),(1141,123616465476733269268643844),(1147,292763116058705949),(1155,68726725025851),(1161,571992890830749727),(1175,571992890360979485),(1185,508942496181780497),(1186,486445391383535689),(1187,67128163885980343808785914185186852868),(1190,131400163344446),(1192,9408852906269715611798),(1203,4612194981816908292169),(1213,563017030409134125),(1222,869283245211238428),(1236,9076811516241478590662),(1249,1824004582758588422),(1255,454899300049461268),(1262,463922444504809545),(1263,69827377741886),(1264,119860593524904),(1265,563012081533165641),(1266,88255274419400942188396548),(1267,53332152991775),(1268,46733271195701),(1269,9408812373322977894598),(1271,572024230469492798),(1274,51682885394454),(1275,56631627382820),(1277,8523849788),(1279,60480052568134),(1280,2150173131189928875084353894891550),(1282,139103321899036),(1283,105559961960512),(1284,8523368657784919367830),(1285,69827377872990),(1287,572017632124198943),(1288,69827377872958),(1289,9445881522748867313852),(1290,508960089106317320),(1293,572019281996005438),(1296,382843356084346909),(1297,67623522172948),(1298,69824827367455),(1299,292763116192899092),(1301,68727060865084),(1303,69827377504309),(1304,62126769537041),(1306,508960090515644448),(1307,68727664549941),(1308,571992890025443359),(1311,8523620383),(1313,69825498669118),(1315,572010484829143110),(1316,55531042127945),(1317,59380406591556),(1318,8523849836),(1319,76473634987712128990503090),(1320,139100435513372),(1321,6510329921),(1322,6510329887),(1323,77077913330993465621053602),(1324,8412616123095850721344),(1325,55531042054164),(1326,1026930678417760276),(1327,16711598144),(1328,9445602264932790042685),(1329,1080989267109322861),(1330,62128917127200),(1333,562985691106377760),(1334,16711688360),(1335,563017031214440493),(1337,563003284097769520),(1338,10133700616),(1339,62128917299217),(1341,14647043593584213409810),(1344,12684599418),(1346,8855464086055177527368),(1348,10133700628),(1349,1026930678417760325),(1351,68727664648261),(1352,450407795855368221),(1353,5704810549),(1357,4538191810746502094868),(1358,68725181521973),(1360,62128917127235),(1362,68726725189652),(1363,17614238573113873849913672600012554271),(1365,8389287996),(1366,68725181546556),(1367,105559626350625),(1368,20937612818534210775861838628795260994),(1369,62128917127233),(1370,55531042054197),(1374,46732801359908),(1375,6510215233),(1378,69825297104947),(1380,152464114598858756501397245106032220438536),(1382,69827377897573),(1383,14966071328),(1384,1139528366354497600),(1386,9445881522749001547966),(1388,122406432757871135072337926),(1389,2040001),(1390,8855256863845388984352),(1391,16711483444),(1392,123314603042287727034376258),(1393,29139205685253),(1394,270245116848013317),(1395,68723503702036),(1397,68723033915421),(1398,11275083809),(1399,29139205799955),(1401,105014165512252),(1404,16913473660),(1406,16711606324),(1407,92365486825505),(1410,7084252354570109820981),(1411,68723839205405),(1412,572025877991792671),(1414,4685972948162437439538),(1415,495452589698629654),(1416,100066027806741),(1417,62127306489873),(1418,572024230469492830),(1421,8523409190731657134287),(1426,116554071703575),(1427,60480052568102),(1428,69826371133531),(1429,463922444504735782),(1430,69825297080351),(1431,77380144799408473029337248),(1432,563017031214735420),(1436,463922444504735766),(1437,495452589698654246),(1439,72846082459336082153635976),(1440,56631627399206),(1441,97926681115946059326627910),(1442,1135007172125007933),(1444,508967237811183693),(1445,53332421115935),(1446,633902378359595112352035946518),(1447,4685972947612547407904),(1448,123314603001751481291939888),(1449,8389353532),(1450,307042076661112988414421516332),(1451,69825498669088),(1452,633902378470248625024578281678),(1453,4501460462632102674469),(1454,106115690905630),(1455,46731391918099),(1457,454892702778163205),(1458,69826572509251),(1459,572019281996062790),(1460,981897982156210240),(1461,4169419068205819101221),(1465,62128917159968),(1466,572019281391763503),(1467,119988581118641876857143300),(1468,563012082607079492),(1469,138553766846531),(1470,16912310332),(1472,68727060865060),(1473,1024107),(1477,69827176046639),(1478,696387),(1481,307042983687519092713074475052),(1483,2271892347914856037619194541916176),(1484,2271892346101135253292025345753104),(1485,1040453574143418569),(1487,25390246441303524251942918),(1488,9076798001594171465878),(1489,20771337609744868921526411570994085919),(1492,56629546868774),(1494,68726255427661),(1495,8389140539),(1496,56631426162767),(1497,56631425687559),(1498,116553870221345),(1499,59380540940324),(1501,13422428227),(1502,436893149621911583),(1503,2271773491464582780496249394085892),(1504,59380540940356),(1505,787368252881775604444546056222),(1506,8523702366),(1507,69825297129531),(1508,436892599463444511),(1509,56631627014151),(1510,633901773896676370954240639008),(1511,572024229395554336),(1512,68726255132717),(1513,572025876515348512),(1514,4501496501875354517541),(1515,563009333827764284),(1516,562985691508899871),(1517,53331213451281),(1518,5172638446277990141194655717916862),(1520,55531042119757),(1522,10773353456489376153604),(1523,292760367212527647),(1525,69826370846779),(1526,5111771402567281864138860839272596),(1527,9408979023553701355727),(1529,8043748802220925706402),(1530,68725181653069),(1533,571992890025566240),(1537,21103644601263457654040081686669410348),(1538,6107603012),(1540,55530236723205),(1541,999917878961684551),(1542,604183655912936430039030988932),(1544,1076486768202145926),(1546,4949472509843348838667799039115412),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1549,563012080190726176),(1550,262463238002884740210099412996),(1553,69825297096763),(1554,609133602644441458771784630280),(1555,563012082606972996),(1558,486444291670548557),(1560,8389492827),(1561,9408979023553500029150),(1563,309521886228212842424814747694),(1565,309519165997544756919495245870),(1566,572025879736934462),(1569,8191327264457543311495),(1572,436892599463739424),(1574,1842000837849948164),(1576,53332622778385),(1577,53332622712861),(1578,9445746393866841956512),(1579,572025879736934494),(1581,77380661434355418943291554),(1582,454910296508121096),(1583,563012082606809141),(1585,89618721202241),(1586,53332152680479),(1587,62128916791313),(1588,508963389319012425),(1589,4685981958111477899295),(1590,1260136400224025736392056744787298702361624607),(1591,74357129233564145680179283),(1595,55531042054173),(1596,307042983687519092713074475045),(1597,2150168177918503742550628840783876),(1598,10810269458237556883522),(1599,454910296508039221),(1600,1008926177527193756),(1601,1148557009912316094),(1602,454917444139032612),(1603,139649251811423),(1604,53332421566496),(1605,68723839180832),(1607,52232909922324),(1609,5704802357),(1611,69827377520690),(1612,29139205857302),(1613,53329870954518),(1614,436895897461628950),(1615,14227628085),(1616,69825498636355),(1617,5839020054),(1620,9408695262138332397718),(1622,77380587633871627314798765),(1623,1139516265283977244),(1624,69823350931487),(1626,9076770979996205965462),(1628,9002984002601856114836),(1630,56630687899667),(1633,9076798002144061571207),(1635,633902378359595187678180262094),(1637,1130525566757953671),(1638,35738289143837),(1639,35738289143839),(1640,981902380739707084),(1641,1463717712080592900),(1642,47833655304213),(1648,72845344589573134576918664),(1649,4990042282019735149658621567631494),(1651,436884902144081951),(1655,1139534414205222940),(1656,1324114921872998406),(1657,68727664943181),(1660,29139138748438),(1661,68727664451629),(1662,436900845800644625),(1665,68723033915437),(1667,657599221734318113),(1669,292768064196567069),(1670,562985691710226461),(1672,69826371051551),(1673,1031442526463664276),(1674,6644473876),(1675,62128917061649),(1677,1787965338030366724),(1679,14352044306644888551455),(1680,1004372544080191591),(1681,572025879535558743),(1683,68175560081475),(1684,161631296610313),(1685,6308945939),(1686,463918595878494230),(1687,508962289807368260),(1688,508962288800735305),(1690,56629077106735),(1692,139646365827102),(1693,68723436593188),(1694,1148557009912447198),(1695,9408852905719624155286),(1696,53332421533776),(1697,62127776063527),(1698,68727664549933),(1699,563012082606973001),(1700,33853833920188962826453008),(1701,6107619359),(1702,2576128491667288936085707345477676),(1703,47833118138376),(1706,4685909879623765975069),(1708,77380661366794279854874822),(1709,21763099804354644795244548),(1710,3910970977696532979718),(1712,1008926177124515936),(1714,131951194325124),(1715,999917878961954963),(1717,14610298723676822274079),(1723,47833118138388),(1725,68725181423645),(1726,77078245444448234050519202),(1727,262470492295739760873408970758),(1728,69824827506719),(1729,436895896656142358),(1730,69823350833183),(1731,7896161312436235182112),(1733,46732801130504),(1735,563003284097843253),(1737,262470492037476332791379714052),(1739,92365487005761),(1740,307042076661112988413951754284),(1741,2150158270771006118239077849620488),(1743,508942496182009901),(1744,76472860093845647872565441),(1745,382843355815911461),(1746,62129789599789),(1747,9408979013656820613184),(1749,14362878038),(1750,1966243),(1751,562985691710398512),(1752,53330676531248),(1753,15089914069593136472110),(1754,4685936917166730846270),(1761,279808000370424893023302664236),(1762,9408979023553701355702),(1763,69827377856572),(1764,14160666644),(1765,3800470679781305237513),(1766,572019281593294921),(1767,1135026966690889852),(1768,279807395833728110513388732462),(1770,454910297112125460),(1773,572019281593180191),(1774,572024229798355023),(1775,1819482839713095684),(1776,55531444805705),(1777,572013783632502857),(1778,277331515939669825596911108140),(1779,212947752088533837111596662804),(1780,1581086),(1781,2271810634803806764752605657825289),(1782,1765467685556633606),(1784,563009333827641365),(1785,46732801196053),(1786,17593662578695),(1787,12953395252),(1789,80273342496881),(1794,1324114921872998423),(1795,68726725025845),(1796,47832312832029),(1797,77078356129417370681475100),(1799,14227767360),(1800,131948576776265),(1801,14905446628856040955950),(1805,1842008535035191302),(1806,46731324792854),(1809,17047232638),(1810,17046683712),(1812,10469515297),(1815,53332622368789),(1817,1842018981268070406),(1818,122106193817084351813787701),(1819,292763115857379348),(1821,572024230469156911),(1824,572019282331172911),(1825,1139533865322020892),(1826,10773348928149528936452),(1831,53332152950815),(1836,40136536670225),(1837,1148557008704381135),(1843,563009331411722260),(1844,572019282331312175),(1847,1580799754298769412),(1852,7584096273),(1854,819702966642024501),(1856,6632662411320140293001569326694466),(1857,508960088569397265),(1858,88255274473445787856699396),(1861,4685981958111276572703),(1862,35738289086493),(1863,307041168638461097597651427356),(1864,16644579448),(1865,436889300727111688),(1866,60480052453383),(1868,1139534415010627612),(1869,454917441991213061),(1871,15436619878),(1872,981897982156275784),(1873,68723503702045),(1874,131949919002691),(1876,633902378470275652120437309614),(1877,20605326116852563957543899932555493420),(1878,122105677222655503794348064),(1879,40134322061329),(1880,40136536653841),(1882,508967235126427693),(1883,9445881522748867059900),(1884,35736074240020),(1886,92369446412309),(1890,3579091728801565245449),(1891,14228455511),(1894,2150185501824687082370019671310342),(1897,954843394345042007),(1899,139099160346652),(1901,56631157776391),(1902,1787969188669833225),(1904,62127776047141),(1905,32989308690452),(1906,139103321096220),(1907,1008859098928128020),(1909,900782054390890526),(1910,9076811512392852299977),(1911,1139534415414280360),(1912,1026935627428962436),(1916,53330676531260),(1917,139102516478048),(1918,14228660308),(1919,15033966688),(1920,12953288732),(1921,360328106927726613),(1928,123151745294369),(1930,74357239909520596370366484),(1931,1144053407868239900),(1932,1144046255203950665),(1936,69825095983126),(1937,756674560749117469),(1939,454892702778236933),(1940,819740899927302175),(1941,12953509940),(1943,463922444504735795),(1944,77078356151936474907369655),(1946,35737684910102),(1947,5192925804921273132636621099106478),(1949,11953981098307493601284),(1950,463926293466570784),(1952,85768417058849),(1953,572024230469034015),(1954,17046528094),(1958,1148557009174143191),(1961,9335065917325862551684),(1964,572019281593229374),(1965,2147663877),(1967,3911092592480805453844),(1968,56631425572871),(1969,463926293533294599),(1971,8389042205),(1972,14363033782),(1975,139103254085719),(1980,5756041750219114651701),(1982,1148557007630540963),(1983,106112671072388),(1984,4685981958111545188425),(1985,67625804152854),(1986,89618721022015),(1988,144296839372822632637553643657061651038252),(1991,1148540514956050595),(1992,1148557009375502524),(1994,2150170653798176453410861072367660),(1995,5704417299),(1996,1035942826683719814),(1997,68725181480980),(2000,32038895664264827462058000),(2001,572025879736737840),(2002,563009333827903561),(2004,1076479072627450006),(2005,40134791921671),(2006,117111814070405),(2008,436889300660125705),(2009,59927746158624),(2011,152464114416257645017047235912217445679108),(2012,139646432976929),(2015,29140346839060),(2016,563003285440143392),(2017,53328260268040),(2027,572019281996062765),(2029,171521090423769054592253014266890599022622),(2030,572025878663061566),(2032,628949711360505988119847649435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719862 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1540b6c51b17e5 0x15629686b31106 0x2304076803711a2 0x2234461403781ea) (w 0x3b410788b701b2 0xde42e803711a6 0x3c6aa8afd0239 0x30546068837196a)) (q (w 0x29b445b86af0a62 0x178442e86c1095a 0xdc46784f30a36 0x1ae46aa8836801f) (w 0x233c53688b701fa 0x3a2c46640ed806e 0x231c2a780ed001e 0x233c53688b70936))) (q (q (w 0x196a007c85d006e 0x234c07b871d0f92 0x12b429188c3001e 0x3e01b88cf09e6) (w 0x230c02a8c6b11a5 0x3c2f68021119a 0x29b445b849b118e 0x3e42e8037119e)) (q (w 0x196a02ac27f1df5 0x15446980f70ae6 0x13cc256800f1986 0x3e01b88cf0d82) (w 0x69408f829f1169 0x1fc461802111a6 0x15601b88cf001e 0x17e402a89fb11a1)))) (q (q (q (w 0x29b403f88c30a4a 0x85c0078037119e 0x233c06c88c301a6 0x3a2c42e400f806e) (w 0x15616f8ee2806f 0x86203fcd1b0f39 0x234400788bf0bf2 0x3b61998b7481b3)) (q (w 0x1f7a07ac4710ce1 0x17a07bca010b06 0x126c2bb8e830656 0x47e3e9867e81fb) (w 0x18f41238d430bfd 0xe0423383e683a7 0x83e286835a8413 0x85e2aa855d080d))) (q (q (w 0x1e6434187d30ed1 0x17fa10ccbeb0e0a 0x53212dcb8b043e 0x53600788bf0626) (w 0x12ec09a86891ec1 0x3a471987cb1a36 0x9fe20387df1ebe 0x1594189c17b0169)) (q (w 0x22fc048883686d7 0x182c4634091801e 0x232433385cd1bca 0x182c44a43d98b3e) (w 0x10cc28988c68867 0xe040ee83d9119a 0x12f426086890946 0x1b4c37882fd05d2))))) (q (q (q (q (w 0x2a9404888b7020e 0x35ec2cf88b91192 0x3c45f88bd106e 0x24600788bf1d7a) (w 0x4c409b80450dc1 0x22fc4648ebd02fe 0x10dc26d88b7001e 0x2344293851713c2)) (q (w 0x24641b88bd0122 0x14ac468844f0a25 0x77600788bf069e 0x234c368865f0e21) (w 0xb7426589fb0de2 0x1942e442e99106 0x6fc0de83d509be 0x1c3402086e0837b))) (q (q (w 0x3c45f88c901ae 0xf663248a1085fb 0x13b2219c1f70f42 0x46636684b50232) (w 0x166402089c30dc1 0x1b4c6a284330232 0x1ad40df81bd11a6 0x232445a86cd05d2)) (q (w 0x15ac22488b91106 0xbf45d7800b1182 0xd3c22781dd118e 0x14a428c89e1086e) (w 0x3c45f852b11a2 0x381421540418b16 0x3f8440f87910b2a 0x4140de80b90f32)))) (q (q (q (w 0x1aa415d814f1916 0x1664059870f10ba 0xba435a81bf0062 0xc2c26b83d108aa) (w 0x162402083b109b2 0x220c464858d0b16 0x2c460856b0892 0x77446382fd175e)) (q (w 0x278421b834f089e 0x14ac46885290a32 0x22f4048800f117e 0x1b4432f8d7c8063) (w 0xc644fd86f111a6 0x6fc35a82dd0996 0x11244418d670b32 0x10600788bf089e))) (q (q (w 0x22d205cc34f116a 0x2e41e884e50236 0x23042b582fd0062 0x14644f084370016) (w 0x14ac468844f0a52 0x22fc1a788bd0122 0xd3c2278adf001e 0x14ac468800f117e)) (q (w 0xe0463e40318122 0x130401681b70946 0x2e60758235097a 0x167c45c88c90f3e) (w 0x293436986f10416 0x22dc00788bf020e 0x23444f084370062 0x24429585290a32)))))) (q (q (q (q (q (w 0x9244284031917a 0x202422f86210af6 0x1e143c687470f62 0x154c1f88e07036e) (w 0x1bc434286d50dae 0xfcc07882ef0b3e 0x2443438d028123 0xc4a048c2ef0de2)) (q (w 0x230a08cc5430a9a 0x3c45f80310e32 0x10747af4031917a 0x2dcc7af411b8982) (w 0x10ec75e85e3119a 0x22fc01888c90afa 0x160441b8185001e 0x1bb20a7c837030a))) (q (q (w 0x17ea0dec43b05de 0x278416388cd16e6 0x6f4468851f0a66 0x15f421d88b91192) (w 0x234c0a78aff0b02 0x53e00788bf0a6a 0x2dcc42e854304fd 0x22e446485e3119a)) (q (w 0x10ec01883dd0b3e 0x3c45f857d0b02 0x2bfc0a78015118e 0x365c4604015916a) (w 0x98c45b4015802a 0x34846374015802a 0x3b1a0a7c63d0d0a 0x178c01841bd801e)))) (q (q (q (w 0x22d47958092837f 0x231c466863d1422 0x24e0df80310ba2 0x13ac0858e1d10b9) (w 0x149c28b883713c2 0x22fc04988d10a56 0x230c0de88c1001e 0x32049c031002a)) (q (w 0x1020dfc5e31142 0x178c06c86390e1a 0x15b408382bb1886 0x3c0df88d109ea) (w 0x174404988d30bce 0x5446181bd1182 0x177411940418062 0x1ba400788bf106e))) (q (q (w 0x14a428c89e08127 0x1c120dfc0151186 0x233431e8b1508b2 0x12f43428123020e) (w 0x22fc01885d1118e 0x13ac4f041dd801e 0x234408585270a2e 0x77445b80931d72)) (q (w 0x3c45f88371d7a 0x5446181bd1182 0x56450040938062 0x18f430c8343191e) (w 0x8444668a4d0262 0x22e44648123020e 0x10407585d1118e 0x14ac468800f117e))))) (q (q (q (q (w 0x6fc275810b086e 0x230400a88c30062 0x14ac468844f037a 0x54461800f117e) (w 0x31b200ac0930082 0x309c5c08c1b1c0e 0x2ab2018c17b0c26 0x1061778e070ac2)) (q (w 0x2e62049c53313c1 0x16045f08bb11696 0x3c45f88b91192 0x5446288c70b2e) (w 0x24e163809282b3 0x231c0ac846d0231 0x199c1ee857d0bae 0x22e409188b70316))) (q (q (w 0x147c04941599192 0x234c0ac88d10127 0x48c45b885d111a 0x56429588c282b3) (w 0x1c1c0978216837f 0x28441128bad06b6 0xcd40b986d31472 0x5446288b91192)) (q (w 0x48c45b800f117e 0x217446981bf11a2 0x2fcc3298324837f 0x14a428c89e103bb) (w 0x230c27a81bf0e56 0xea0acc88302b2 0x17d4367869902a2 0x56400a863900c2)))) (q (q (q (w 0x15b427a86fb020e 0x41c55f88b68077 0x117401d88c30df6 0x5642b9864e82a3) (w 0x6fe01d88c301a6 0x12f410a80d70531 0x127c44086350572 0x27ac187869d053e)) (q (w 0x2d6411f84531f52 0x1c740df8c831a7a 0x126c06984f90d5a 0xf7426480151106) (w 0x230c37d810702b2 0x6fe00788bf0076 0x18600a80610be9 0x6b43b48669176d))) (q (q (w 0x38cc1e686b50fb2 0x16047af85fb01ae 0x3d8c5b988b91192 0x231400788bf0b2e) (w 0x132445b818b002a 0x8c20d6c43707ba 0xd340fc86b50376 0x36cc15f83cd016e)) (q (w 0x21745a584070ee2 0x207c04f809d0492 0x116c107835b1b62 0x70c32c832b01fa) (w 0x220c46481ad118e 0x2dcc0a886c51172 0x62c0ac88cd037e 0x41c45b803b1186))))))) (q (q (q (q (q (q (w 0x10dc20984090df6 0x17ec18e409f8792 0x2dcc4648437013e 0x564466800f117e) (w 0x22dc01d88c30316 0x3b3204fc6fb020e 0x62c77c83610442 0x56404f864e816f)) (q (w 0xc46188fda813f 0x2dcc3098abf0afa 0x2b3c04f40318316 0x230c0c5803111a2) (w 0x1bec08388b70076 0x5446288b91192 0x2334264800f117e 0x15f4643803182b2))) (q (q (w 0x2b34468403b95da 0x233400a88c50a56 0x230c01888d302b2 0x1ecc08f40318076) (w 0x199c36785fc8077 0xe3204fc0150062 0x126c2fb40f181e2 0x233c01880150cce)) (q (w 0x24c466409f813e 0x20bc26e4093813e 0xa40da87850f62 0x2eb426083a305e6) (w 0x24c4688041155a 0x1bec08388b7180a 0x23142e788b91192 0x22fc01888bd002a)))) (q (q (q (w 0xa246264093801e 0x301426084070052 0x163c30e861f0746 0x23244688a4d13f6) (w 0x5446285cf1172 0x3f600788bf117a 0x1e141f680490e79 0x2e4c0da8be10412)) (q (w 0x82c08fc029094a 0x292c2c783a31492 0x54637484c1180a 0x5460a88da30745) (w 0x163c5c98be102d5 0x22e445381b11496 0x22fc00a88c5180a 0x47c5244159801e))) (q (q (w 0x3014525858f0982 0xe8c10386e9023f 0x22e40a8815900b6 0x27c00a88c50b9e) (w 0x1ba400788bf117a 0xc404988d301fa 0x54629588d08127 0x231400788bf175a)) (q (w 0x56604988c3002a 0x5ae07489c31bbd 0x6b672c8eb11796 0x12fc09484a31591) (w 0x27dc5e5816b03b6 0x19820b5c5970dd6 0x6ee25f8133004a 0x6ec07486610975))))) (q (q (q (q (w 0x22e446481ad02d6 0x165c0ac8093013e 0x22fc4fb8207117a 0x3c01885cf1782) (w 0x12fa04fc015118a 0x27c07580f10cc2 0x22f445f88b91192 0x165c0ac800f0b9e)) (q (w 0x27e0188015118a 0x401283c718b9 0x1ecc3c687d317ca 0x1a2464284a3080e) (w 0xfb421c8c5c82d7 0x6b401280c6835b 0x32142d4820702d6 0x22fc45c88c90d12))) (q (q (w 0x3c2e788bd0992 0x27c0ac8015118a 0x173c45f84bb0062 0xc400a88c5001e) (w 0x22fc1778aac813f 0x54462800f0b9e 0x230c0a8809f0062 0x2a4c79540938126)) (q (w 0x3c2e788bf116a 0x22dc0188015118a 0x6f446040318126 0x1dc46940318062) (w 0x3c00a88c5159a 0x1de4668a6d0062 0x228c4698f2315f9 0x20dc007807711a2)))) (q (q (q (w 0x22d453688b70062 0x97c6408b5880ef 0x2b3c360849b0e3a 0x3c06981bd1182) (w 0x29b445b88c3030a 0x234a049c031106e 0x126c46380930dde 0x230c53688b7119a)) (q (w 0x3af445f407780ee 0x1304049c031001e 0x5446280770b9e 0x296a03bc00f117e) (w 0x3c45f88bd0126 0x1dc2f68015118a 0x36428b8eee80ef 0x5fc098810b09d6))) (q (q (w 0x20dc00788bf1d7a 0x22dc0de88c10062 0x31dc45e40938246 0x231401888370126) (w 0x24e00788bf002a 0x25e51080e5012d 0x20dc0c2814d18a5 0x24c461809f8062)) (q (w 0x81c077811e818f 0x16c37483a314b6 0x41c45e85cf01fa 0x230c06388b70246) (w 0x3c45f88b90126 0xc441b8015118a 0x10fc37a405b8cce 0x3f5c0798b670c7a)))))) (q (q (q (q (q (w 0x23144648597006e 0x16c46681bd002a 0x127c50488c6806f 0x3ae425e80370216) (w 0x3c45f8ebd02fe 0x13d41ee8031106e 0x6f4460809f1186 0x23442ee8a2a806f)) (q (w 0x23340188015118a 0x184460409380b6 0xdf402d8077037a 0x234c2b680930a2e) (w 0x230c27a88cd006e 0x16c0de88c1013e 0x18628b837c806f 0xdc45e85cf012d))) (q (q (w 0x22fc00a88c51172 0xde0188837001e 0x234475e864d09d1 0xdc45b8107159a) (w 0xc441b805b119a 0x3c45f8015118a 0x566fb800f9192 0x3172018c5ef001d)) (q (w 0x182201bc04700a2 0x16ac01386150546 0x196475440518b5a 0x316c363834b0cbe) (w 0x267c53989d280b7 0xccc6a64077924a 0x30f462b8cf3060a 0x24e3698a6f0c7a)))) (q (q (q (w 0x110a04fc1d7001d 0x31e21e86470aae 0x34e31e85ff13dd 0x3a017c02f0651) (w 0x179400740d9855a 0x15f45e48aa681df 0x41e0e6800e81fb 0x21f208fc5d9001d)) (q (w 0x10c44924123807a 0x546158800e829b 0x13c3b7415991fa 0x61615a800e82d7) (w 0x1d20d6c1e711f9 0x21b20ddc1170006 0x174c00741bd82e6 0x70e4a68680837f))) (q (q (w 0x2fea0e6c5f1001d 0x101c1fa812f1716 0x6342368b570fb6 0x17a4007418d8da6) (w 0x6e60dc800e83b7 0x23e2104c5f3001d 0xb045f5420b99fa 0x5b6296816c8423)) (q (w 0xe8210ac62b1959 0x84c71d4217888a 0x8ce20f863e8463 0xd6c155822111b5) (w 0x4dc0988361008a 0x7e211fc0e305da 0x19542ce83651e62 0x98e35988ad0c52))))) (q (q (q (q (w 0x28213fc18b1e21 0x21aa050c84702de 0x18ec75a42ad8042 0x14f42a1871b0ee2) (w 0x1604231846b0afa 0x23f40b78f688563 0x15c42b9850e856b 0x1dc45708bbc8573)) (q (w 0xaee0bd82eb1b66 0x11ac1968b4b0ee1 0x5ec2c0835b08c6 0x3ea15fc24f0492) (w 0x183a07dc4cd00e2 0x31242228249070a 0x123c2b282df10a2 0x62c2bf8e371bce))) (q (q (w 0xf4075800b08e2 0x23d401e886085d3 0xeba17ec8fb120a 0x178c010830b885a) (w 0x3bc6b2430f9aca 0xeb429083aa8627 0x203a187c30f0626 0x3dfc447830f18c6)) (q (w 0x43c070431986ee 0x3dfc1bb8d650832 0x43c18c8800821f 0x43e187880f1da6) (w 0x62c11f8531003d 0x1f146b28267111e 0xddc087881706da 0x3bc42048f36861f)))) (q (q (q (w 0x359418785f10756 0x2f04308830b03e6 0xddc40a89f70366 0x1d1a187c7f106fe) (w 0x2e4c4018541178e 0x107c2c043198c46 0x62c079875b0632 0xc3c399888f063b)) (q (w 0xdb43e28dfb1aca 0x2f044fb82070b2e 0xddc457837f102a 0x43c40b88010fe2) (w 0xc3c18e82b2861f 0x2f044fb8207001e 0x1f146fd88150b2e 0x20043f8837f06da))) (q (q (w 0x205c407830b1efa 0x47c1bb88af021e 0x47c6b242b39aca 0x64405180bc861f) (w 0x7cc6fb8f67003e 0x9a4204842f06ee 0x2d4c3d940a39aca 0x9dc1b082550f4e)) (q (w 0x1fea05ec18b01e6 0x1f146fd80bd0146 0x81c185837706da 0x3bc45e0861d13ee) (w 0x20741d585970dd6 0x20541bf87f317b6 0x3c08788170fe2 0x1b147c784e28147)))))))) (q (q (q (q (q (q (q (w 0x2f40c683ef1162 0x7bc447818b0eb6 0x1874051839509e2 0x27dc5e08207001e) (w 0xacc18788150b2e 0xdfc1b687c51bf6 0x1fc4087881706ee 0x28e185880f095a)) (q (w 0x151c5e78b571805 0x3d6c63d40bd8da6 0x5d408985491a96 0x42c654888a831b) (w 0x2ac20c8c1a70352 0x20543f985970dd6 0x64429f85d90be2 0x88430e80bd1162))) (q (q (w 0x122c5eb832b0406 0x223c0c582770526 0x35940b787ff1efe 0xdfc1b687c51bf6) (w 0x205c18587f106ee 0xc4c00780a3021e 0x2f62f88d648147 0x126413486110385)) (q (w 0x1a14344881d0b52 0x11041c28dd51d62 0x148c3988f850ff2 0x9b440087f31aca) (w 0x28c16b87f1017a 0x6467d98318821f 0x103c0c88fb10b51 0x20542cb80f30eb6)))) (q (q (q (w 0x37ec6b281370bb2 0x1fcc08788170316 0x2f413688010f8a 0x1fc41b6888f001e) (w 0x28e3ff80a305ae 0x3b5c07181d71115 0x1ffc00780a30882 0x204a051c00f03de)) (q (w 0x2b547c88a1304c6 0x5bc40786c5012a 0x104436e82150682 0x359439986b30146) (w 0x28fc43340958ffe 0x2544008f53102e 0x38c19e40958ffe 0x2dc176833c817b))) (q (q (w 0x1fc409b8131008a 0x62c1b687c50626 0x2543fd8523102e 0x28c208867b017a) (w 0x341c1c440958ffe 0x3ac2f187f10f8a 0x205c04a8d650ff2 0x2546688d650436)) (q (w 0x28c208840b082e 0x104420584171d42 0x219a05bc8130146 0x1fe43e2836d007a) (w 0x7a05ec0b7012a 0x4c40bf801f8a56 0xde469f810b01d6 0x102c20b8cd106f6))))) (q (q (q (q (w 0x2543fc80a30822 0x2f440b8f530ff6 0x24bc6f3410f8ffe 0x7c0c8c2ed02fe) (w 0x2004005836d01d6 0x205c7a987fb021e 0x2dc04a87f9017a 0x349a00fc09f0ffe)) (q (w 0x2c09e40958016 0x1f6249807c816f 0x115a051c01b0145 0x2c2ba40bd8c0e) (w 0x4f6362825e821f 0x9aa0d3c6c50611 0x13d403341a98922 0x75e39583d480cf))) (q (q (w 0x2f720f7c6011bc9 0xdcc06441f38936 0x80e1b788048193 0x992015c36f0055) (w 0x89412d42078d22 0x17e24d805e842b 0x159a063c3bd018d 0x165c7b1421b81d2)) (q (w 0x97e130800e84b7 0x3a130c267001d 0x177c00742638bd6 0x99e134800e84cb) (w 0x3a12cc259001d 0x1e4007407b80f6 0x3e0ef800e80f3 0x204a0efc6030ecd)))) (q (q (q (w 0x3643fd401f803e 0x43476e42699026 0x9b632483a484d7 0x2a94075820d0469) (w 0xc4c3f880eb003e 0x165c3ad808c841b 0x1fc45a9830f102a 0x9a40c582ef01de)) (q (w 0x9a600f8d6506da 0x205c2928f79003d 0x7e10687f904d2 0xe62106c1751791) (w 0x1d0c18842698382 0xa4e5c58d4884ef 0xace409801f013d 0x160421d8b530119))) (q (q (w 0x96c079827685af 0xb5e16b857c84ef 0xa5425388eb1021 0xc2665e83b71562) (w 0xc2e264884f062d 0x2241338193167d 0x4cc012828e8113 0x223443e419381ce)) (q (w 0xc462928856861f 0xc4e5e580471b15 0xc4c6ae82df1d99 0x273c5a089ff0452) (w 0x81404087848633 0x1a2c414828d1d0a 0x1d041398e848103 0x204678431d8f0e)))))) (q (q (q (q (q (w 0x105418c831d0f22 0x1c403680d91252 0x217c4e48953026e 0x12f2040c90d0cba) (w 0x36449443198d0a 0xa661e98298864b 0x38c1768ae5047d 0x272419ec17f047f)) (q (w 0x3e5c3a4434192a6 0x191c4ff43439386 0x97c12c81f8869b 0x9663e7864083f3) (w 0x1f7c3e784611685 0x1c40368edd0546 0x976000825c84bf 0x277c1cc82e713f5))) (q (q (w 0xd9636982d905aa 0x1b4c16980fb0751 0xdb66f4886281f7 0x154407d87db1c6a) (w 0x1b0c43e886510ea 0x1dc207dc8690212 0x1b4c16c8c7b04ba 0xb54369810919e6)) (q (w 0x19a401683ec8213 0xbbc19180e70522 0x1e741cc8edd0e86 0x2f1c1b2425d85b2) (w 0x424790811504ba 0x282c16a89df1a56 0x219443486d301f6 0x3ee361887d10ea)))) (q (q (q (w 0x190c2678d4b186d 0x2cb436982d51416 0x2432084c0fb0ab6 0xb56494825d81b2) (w 0x289431e83658616 0x3ee07d81091a22 0xa34084c029036d 0x1e6417382711a76)) (q (w 0x1454287436f8f0e 0x33cc0e2889e86ef 0xde63698c3d18ae 0x247a1bdc2eb1b3d) (w 0x13c0994237846e 0x344c4b9437d8092 0x26821c0c0d701d6 0xcc017438989a6))) (q (q (w 0xce20e8b96805f 0xa2a1c6c2e71dc5 0x55c1ad43a19752 0xe8e69689dd02ba) (w 0x236a1d2c33307b1 0x3b721d6c00501b6 0x182c7ca43af997a 0x1bdc38289ff1416)) (q (w 0x3b6a1dec6d30b2e 0x10a410e43c98a8e 0x1b743148eb70ca2 0x382c068421d879a) (w 0xb1c33385331ac2 0x3464d183271092 0x257a16dc2c705b5 0x28841c283d1839a))))) (q (q (q (q (w 0xb6c4b9899701a2 0x3bc48d89a3064e 0x4400b80a281a3 0xb6e28181a68147) (w 0x25144fb86eb18f1 0x7415943d58b2e 0x145c1ecc0130032 0x79c47c43ed8a4e)) (q (w 0x245c0f388fa87df 0xfd612b88f287e3 0x101417b8c770171 0x338a072c0e505ef) (w 0x102e362856d0b6e 0x20f41e284370171 0x101417d82f9156a 0x1046490891101d6))) (q (q (w 0x74401b83bb1681 0x24742cb8bad0dd6 0xde48a892114b2 0x373c5f986531ab1) (w 0x74605185290a32 0x30241f586050611 0x165c1db8dcb08f6 0x1c5c229840a8613)) (q (w 0x15b425684ef1352 0x1c9465c83768827 0x7400c801e86ef 0x2ad448040138026) (w 0x2ad4425401991f6 0x3bc00c401d908a 0x1c5437180128033 0x4e362856d01c2)))) (q (q (q (w 0xf62070c195060d 0x5c00f43078906 0xf6220bc01b0022 0x13bc59785150a42) (w 0x164c28a807c8833 0x15a41ec407d89f6 0x1f6290807d0ade 0x23e220fcf2910c1)) (q (w 0x10a647f82fd85fa 0x3074215c7491d59 0x256c559897c885b 0x245c6c18862885f) (w 0xba664782e88863 0x103c01e8879146a 0x1d2219c0eb1926 0x1d4c21989691a2e))) (q (q (w 0x4dc10d8045063a 0x1ba46498c9d01d6 0x1fa18ec59f0316 0x21a44b0821b01e6) (w 0x10cc09b8e3712c6 0xc740758511082a 0x62c374842f1926 0x245c336891480ff)) (q (w 0x1fe03f831d9222 0x24d44ae803d12e1 0x2dcc07582e88867 0x24d44ae8971146a) (w 0x256a174c18b131e 0x2c14b84399566 0x2592174c6e905d2 0xba617484419c22))))))) (q (q (q (q (q (q (w 0x232221c7db1d59 0x21e41778b531792 0xd82224ca6513a6 0x25a443482ef057e) (w 0x3a1215fc44912da 0x2444c344498d16 0x106005804112ba 0x2460c58c93057d)) (q (w 0xd1c5ec833101f9 0x21ac20782bf9b1e 0x2444ad89811262 0x1fe03f831d0316) (w 0x44410d8d6b0855 0x4c409b8e371dba 0x267c40c817316be 0x24e44b9895f1236))) (q (q (w 0x13240e2807f10de 0x24d4020897080ff 0x10400584388083 0x1104174814d0486) (w 0x10603f81f50b66 0x1fe4a9812312d9 0x2e8c048c321080d 0x10a4020809e829b)) (q (w 0x7d60ff860c8083 0x138a174c75b0ee1 0x1c5c3508ccb1822 0xf5218ec6c50e2a) (w 0xbbc16b4321980a 0x258c08c886885af 0xc861c283208233 0x20c2215c0bd1391)))) (q (q (q (w 0x210a21cc533007a 0x69c1ec84390a66 0x2c0e28c93058e 0x10e4219886c8873) (w 0x10439c800b038a 0xf62219c6cf0a06 0x1b1416381a7043a 0x10e637480a30e3e)) (q (w 0x3bc207832106c5 0x26244ae89350316 0x199c37484330872 0x2c36785030082) (w 0x324c16b81228643 0x324c13f82d712da 0x2402091c3210856 0xdac6f082d781de))) (q (q (w 0x2c0e286671206 0x15f421d8fc1171a 0x46437d809f0b02 0x7143338fc10afa) (w 0x1fc0c58b8d0016 0xa8203fc00b038a 0x30c406e80e904ee 0x48c03f40dd980a)) (q (w 0x2ac203fc0410642 0x15140d5840f1912 0x46633386fb01de 0xf6411f85331089) (w 0x24c44bc82c70872 0x3a4a091c1a70316 0x1cc29e810b1816 0xdba0d3cc510d6e))))) (q (q (q (q (w 0x9543d387b31e7a 0x29ac1a38b530442 0x6ae0c582ef1b1e 0x6ac13bc09f11f5) (w 0x48c4c0840f034e 0x24c44bc80410cce 0x25dc0c586cf0a06 0x232091c07f12b6)) (q (w 0x103c6448407025e 0x4642a28981020a 0x62c0918971076e 0x256c4bc893112ee) (w 0x2da203fc04100fe 0x30141ea841b05b6 0xb1c0778a59123a 0x10433386cf0dd2))) (q (q (w 0x245c48f85b31222 0x23ca046c07f122a 0x3bc01b4119813e 0x245c48f808d1252) (w 0x34201bc04100fe 0x265a03fc9a30e3e 0x23fa046cab501de 0x257c04680d1813e)) (q (w 0xde020803712e6 0x232c1958e8d1409 0x127c69f4041921a 0x4c41f0810b097e) (w 0x1974046c3b1026e 0x206295808110be 0x18c45e64123806e 0x1ac402d832b1c52)))) (q (q (q (w 0x1c8436e83031196 0xd0442b405b9b5a 0x212c04689fe825f 0x18ec714835b05da) (w 0x232c7a6805b0656 0x1040918839025e 0x38a411f405b806e 0x16c4de852b109a)) (q (w 0x324c01b800b038a 0x236295884c80b7 0x90c295833d0141 0xdc005805b1316) (w 0x20f202dca9d1926 0xc0c21b852b01ca 0x1612050c9211926 0x1a1c34582d918d2))) (q (q (w 0x221c5a9828d0522 0x31a2091c9e31926 0x48c17c80b91a2a 0x28449489670247) (w 0x16cc48f892501d6 0xdc649805b1242 0x24547468cee80b7 0x25744b688cb0656)) (q (w 0x16c48a8a9d0016 0x3334528405b806e 0x15dc465809f0656 0x69e04f890c8143) (w 0x46c33840a18142 0x2944588861102fe 0x14ac21b863b0df2 0xc0c7a683cd013e)))))) (q (q (q (q (q (w 0x69c2bb87210dba 0x2422050c0a105ba 0x71405082a1813e 0x27c7b440a18016) (w 0x16c01b80a105b7 0x93c0388c1c8143 0xd6c1b081370262 0x29ec3ce42dd82e6)) (q (w 0xcc41278321983a 0xd6c1b08bd901d2 0x2df40b98b5f05ba 0x27c47a88610dd2) (w 0x4444e140e98542 0x2d7c76e8137026a 0x10ce1ba8cf087ab 0x1e4c1ea8371000e))) (q (q (w 0x10e604f890287ab 0xcc46b583d50f41 0xf543ce444f82e6 0x113c1af82490f42) (w 0x27c43043d582e6 0xb8c179843907aa 0x3a4150800b038a 0x16c08c80a100b6)) (q (w 0x3a604f88f88143 0x5e202dc05b0142 0x1c8418188cb15e6 0xf56667886a8143) (w 0xc8222ac8cb0656 0xcc41a380db01ce 0xb760b982dd065a 0x24c44bc895b10d6)))) (q (q (q (w 0xf5422a898112fa 0xbb474c89808643 0x9dc19083d585de 0xc8601b805b122e) (w 0x129c1918c691875 0xe8c19686850d12 0x16d222ac3b70c6e 0x1a246d783230cd6)) (q (w 0x21ac1d184550d0a 0x38a46c343a39302 0x25c449883a30a56 0xf544ad897d12ee) (w 0xc8401b891704ee 0x2ecc6c5405b80b6 0x6dc3c2873d00da 0xa34148868b04e6))) (q (q (w 0x324c44380eb18fe 0x75e20b81d703f6 0x21341958d0b10e5 0x75c4de852b1196) (w 0x7ee5f783ec83af 0xdc02d81d70081 0x75c0fd896c83af 0x75e01b805b0d8a)) (q (w 0x90c0778c7f06c5 0x2c02d81d712ba 0x7ee16383ec83af 0x7ec4de80811175) (w 0x25b40eb803700b6 0xa6c02d803703f6 0x2a7401b800b03ae 0x1b146e2890c8103))))) (q (q (q (q (w 0xa6e196844e83af 0x16c01b809f03ad 0x2d147cd43218102 0xcac170829a8747) (w 0x1cac430817306b6 0x2c0e286c50ada 0x3cc7c4429b9116 0x2a2c5d68de10b2e)) (q (w 0x21840b980ef1202 0xbcc47a800b038a 0x16c481829b05c6 0x20404f80370642) (w 0xaca074c08101d2 0x4600d8011002e 0x5e04080e905b5 0xcac38a86d1146d))) (q (q (w 0x27c177817306b6 0x7ec4c0886b0037 0x5c02d872b11f6 0x20636280370ada) (w 0x2d32074c2291ab9 0xa6e36386dd164a 0x2c3c082855903bd 0x44c0b980631a96)) (q (w 0x21ac082ccbd076e 0x24c44bb808112e2 0x199c37d801712b6 0x7ec2d9401780b6) (w 0x2454208809e8103 0x245c040892911e6 0x5e01b805b002e 0xde00b80d90851)))) (q (q (q (w 0x23e202dc4410079 0x34c4152408181b2 0x125c0b480f104b6 0x226421b883b1b4e) (w 0x243418188cb0a56 0x442b6834f1212 0xb8606c84c9038a 0x1bec5ae88cb10f9)) (q (w 0xb8430d89bc8643 0x48c48442e18642 0x3640758ab51926 0xb8474f84c9038a) (w 0x20400b8037002a 0x3bc00e4123802e 0x35ec00c834501c2 0x7b4130872f04ba))) (q (q (w 0x7ec008856d14ae 0x6600b80370246 0x23e200ec015002d 0x7400c80e1807e) (w 0x5c01b81230cce 0x23ec06c80168033 0x2c77e40198032 0x5e00c80171b56)) (q (w 0xb1c28f853307b1 0x762318bbc8033 0xcb415d809106c1 0x743ed8ead0662) (w 0xde5a58c9316e6 0x1d246ad867d0f41 0x4dc71b81110436 0x210420a851116be))))))))) (q (q (q (q (q (q (q (q (w 0x1dba091cc93006e 0x86c0f6c0451f2e 0xaee6f98511026e 0x324c0e2827f0246) (w 0x346a091c4c907ba 0x2dcc09b87df0436 0x218c0ba8b4b003a 0x24940758c930862)) (q (w 0x13240e280170246 0x307443b8d5a8247 0x38dc5af821b008a 0x9fc43781370262) (w 0x246c4cf88191926 0x71400b83dd0246 0x19f43ce41238992 0x2d7c0888d1b1ab6))) (q (q (w 0x38dc10d81ed05c3 0x3ac20a8511026e 0xc8610d82e083db 0x48e00b81cd0245) (w 0xc8201bc18b006d 0x3ac71b84151926 0x5cc07581370262 0x3bb441c8dc88643)) (q (w 0xc0e36283030a56 0x7141ee832110f9 0x10461818a9d0992 0x7ec54e81d1025d) (w 0x5c09184110e56 0x20f478a83c483a3 0xc0c1e2c9291af6 0xf12181c0eb0d8a)))) (q (q (q (w 0x744075830303f6 0x48e09186c5002e 0x4c4012811100e9 0xe820e8c1370522) (w 0x4d40db8d290092 0x39c3a48d1b015e 0x1e243c981d101b6 0xcb46b587a10eaa)) (q (w 0x93c43581d18442 0xf7477c848b1462 0x24c44bb897d002e 0x33c2181c9790316) (w 0x941e183a19052 0x35ac60e87930faa 0x1e4c1d043c58222 0x1f5c3ce80250786))) (q (q (w 0x3a0c75682491ab6 0x43408883c51b62 0xb7c17581370262 0x4fa1d0c18b003a) (w 0x10c0b2815f0a86 0x1dec3a48111026a 0xcc415841659d5a 0x5940c5832b06a2)) (q (w 0x21ac1d080db01ce 0xf7436e830305be 0x25f436284c9002e 0x62c4988977047e) (w 0x28c40e8416592f2 0x29ac1a3886b0563 0x5944c082ef1b1e 0x62c498897907ba))))) (q (q (q (q (w 0x25cc00b897712fa 0x346a0b2c123122e 0x4c43ce81eb004a 0xc0e09b838d0522) (w 0x74460e8df50e85 0x2ebc0f543519ad6 0xc0c06d80e706a2 0x363c53583470442)) (q (w 0x1bec00c898105de 0x62c498823f108a 0xc0e48b83dd12f2 0xe861c681ef1ccd) (w 0x7bc3c481b70895 0x7be1a38bd91ad6 0x7bc0f586d7146d 0x95423683a101ce))) (q (q (w 0xd6c110836f0f4e 0xbbc0c583470916 0x25cc181816483df 0x5960918977002e) (w 0x9140d08f671089 0x359c00f8bb506c2 0x28c441584f51886 0x15b4050898111f6)) (q (w 0x245c0b2897d09ea 0x245c1ea8123002e 0x4a00fc1650246 0xd6c422832b0a52) (w 0x2604177872b1ece 0x1cac033816703f6 0x48c48b8165003e 0xc844364013802e)))) (q (q (q (w 0x5c005898b07ba 0x7e00985b30026 0x25cc4b88e4f10d5 0x286009801f122e) (w 0x384c1ad824d1ad5 0x356c3a187490cfa 0x35dc6a78f5b01b6 0x21ac1df81730226)) (q (w 0x1c8449889790536 0xd42091c3dd11f6 0x29ac7ad835b01b6 0x5cc0898d77068e) (w 0x34d40f5416585de 0x21aa0d0c38d051a 0x24c44bc83dd02ca 0x25dc4b881231302))) (q (q (w 0x4c00f8917002e 0xf0c67840138142 0x240400fc59704b6 0x1f7c3ca87d504c6) (w 0x2dcc5a5801d0fb6 0x7141ee88f511fe 0x27c430827f0016 0x4c21c8013002e)) (q (w 0x15c44108a4e8143 0x178c10e859d07b2 0x1b141e682c70e3e 0x28c15081a70247) (w 0x28e0508013002e 0x322c08d80dd06d5 0x62c2be843b17ea 0xf7447a88ff157e)))))) (q (q (q (q (q (w 0x28c04f800b038a 0x28400980170df6 0x4c08c80130872 0x28e1c58d2e8143) (w 0x2847b48013013d 0x5c04f800c8143 0x46e58883a281bb 0x370c2dd86a50b79)) (q (w 0x30c448386f305e6 0x24045318bad0b2e 0x2c0e286671206 0x69c131809f16f6) (w 0x28433380dd002e 0x46600981190026 0x4c00b812301b9 0x7741ec40dd8022))) (q (q (w 0x13d400885290a32 0x46c0eb41238e56 0xa84091809f11e6 0x4c00b811901ba) (w 0x28600982db0142 0x4e050801304ed 0x364a050c263002d 0x5d4288801d1696)) (q (w 0x3c4051886101bb 0x241447f8901054e 0x4c1d380a111ea 0x1a8454489508143) (w 0x59c0ca88390d36 0x342b684f500ce 0x1cbc0058dab0d8a 0x3600980170142)))) (q (q (q (w 0x4a050c21b01b9 0x36aa006c00d01b2 0x3400a41198016 0x360098efd0026) (w 0x5a009c18116e5 0x6fc006c00d039a 0x3ac6ea8870802f 0xdc3b784a510d2)) (q (w 0x86c64984c9038a 0x62c09b8131008a 0xa9201bc01701d6 0x26b420783851892) (w 0x86c022803712d2 0x7140c581370262 0xde00b80eb0992 0xdc4af8a5b132d))) (q (q (w 0x246a01bc0eb002e 0xdc48889150cda 0x21b201bc4c9038a 0xa0449a898b007a) (w 0x261208dca9d0016 0xdc2d9811b0016 0x317c0204037801a 0x3448481bf1202)) (q (w 0xdc00683f5006e 0x1b421640419ed2 0x2d7c09b81311c6e 0x21f408dc0eb02e6) (w 0x18672d80608247 0x324c4d880f10245 0x221c08d88708247 0x18409184e105de))))) (q (q (q (q (w 0x5c649800b038a 0x26b208dc037001a 0x5c075811b14b6 0x4dc17081308237) (w 0x3c44e7886902e6 0x3ac20a811b12c2 0x2c0e280171926 0x34020803704ae)) (q (w 0x317c03082428083 0x16cc4c78017130e 0x3401b800b0082 0x3408f800d04ca) (w 0xdc06c82fc806f 0x3413280371dfe 0x46e72d83ec8083 0x5dc091c1bf1201))) (q (q (w 0x20ec0ca806711f2 0x3ac08d890d1af6 0x364397811f1212 0x3401b80410232) (w 0xdc04f8428806f 0x2182020c00d04ca 0x46c0d340679c9e 0x10600680370082)) (q (w 0x23e45318fa51201 0xdc00b8265013e 0x3408f8041001a 0x5c2178972802f) (w 0x341328017122e 0x1060bd8a64806f 0x34ec1c686130211 0x9243c687a3120e)))) (q (q (q (w 0x62c245870b068e 0x3bf401b410985de 0xde006811f002e 0xdc006806107e1) (w 0xd6a01bc01712fa 0x186177817305ba 0x25e4030826512b5 0x344be886b1262)) (q (w 0xde00b80371302 0x5c01b80d9122d 0x3408f801711f6 0x3600b88fb013e) (w 0x1e7200bcbb30edd 0x324c06f8743053a 0x46620780fc806f 0x46e4d880191095))) (q (q (w 0x48207ec32d01f9 0x4861d883e314ea 0x23e2039c0731bd5 0x59647988ff092a) (w 0x14b415c816d09c5 0x13c46d684ad0d8a 0x2f645a5814c82db 0x7144868861003a)) (q (w 0x5b447a84c91212 0x51409e850f0836 0x1e41fb414d801a 0x226c17f84471aca) (w 0x13c46d6872310b6 0x53203cc50f072a 0x5b439d88ff0316 0x594479800d0d9e))))))) (q (q (q (q (q (q (w 0x8fc2988842829b 0x13240e28ab3125a 0x596006809f0316 0x236a0bbc18b1dd5) (w 0x43403887491c26 0x38dc09881370222 0x8fc298885283af 0x3404f81651296)) (q (w 0x62c0a684c9038a 0xd1c1588ba282cb 0x2d2c1778b731b1e 0x24b4434896d003a) (w 0x13240e28ab312c6 0x21e200ec09f0316 0x1cec00e89d30036 0x53436286cf02ca))) (q (q (w 0x760c58ace8037 0x434216401b8036 0x390a0b2ce370262 0x71449c809f047e) (w 0x77613f800d0992 0x268c4378061013d 0x53426481c503ba 0x6c4af899f1272)) (q (w 0x44403881648037 0x320eec131026e 0x299448a41fb8a5a 0x246c557891b124a) (w 0x5d4532401b8036 0x91648a8863043b 0xbfc06081830261 0xbc01a80d70336)))) (q (q (q (w 0x19434983151f5a 0x1b145d08cc70216 0xe5425684f10f82 0x5b439d813d0a1e) (w 0xbe00681450d9e 0x15f201ac27f0af9 0xbc29e8035155e 0xac2017c14d0036)) (q (w 0xbbc535835b049e 0x246c4d1886f04fe 0xbc49c899f1332 0x5b439d813d00f2) (w 0x71400d83dd028a 0x6e264800d0d9e 0xb1c017c51b07b1 0xeb403940c18a5a))) (q (q (w 0x117c6248c25004e 0x2434060800c827b 0x2d2c05a414d8036 0x23e4430840f1792) (w 0x199c26481c51206 0x6c0a688f50316 0x149409740b591fe 0x20fc16e414d9252)) (q (w 0x38a41ad8c991062 0x20f20c1c52505de 0x218c67c819b8a4a 0x10ac085814d0306) (w 0x33e429288428307 0x60e085818310d2 0x21e467c852510a5 0x30cc0d2810b0306))))) (q (q (q (q (w 0x12b420589a908a6 0x1b1400d800d09de 0xa6436a8a808307 0x30c05981b904be) (w 0x161c2e2811d181a 0xfa4234890d1706 0xca41bf84b907ce 0x27c47a84ad09de)) (q (w 0x242404f88f907a6 0x30cc0c18725013e 0x16dc4d483b108a6 0x6c0d284ef0816) (w 0x4400684ad0d8a 0x60e10e8860823b 0x3d9c41d41b991fe 0x24240dc88f8843b))) (q (q (w 0x2d7467c883a8373 0x1cbc085831d0a4a 0x1bec0dc81a509de 0x47406c811d001a) (w 0x215a08ec11d002a 0x5140b68c9b1136 0x1b1408e8ba10216 0x51444d424d801a)) (q (w 0x8741264277801a 0x8447f811d04ee 0x6a126c11d001a 0x474126802101b2) (w 0x16741cd424d801a 0x1e407c84470dc6 0x138c12683d30e46 0x13c40a2816d1986)))) (q (q (q (w 0x12b4362811d0042 0x6e203cc011001a 0x3e600680791736 0x149441d82d11d45) (w 0x13bc58d83ed121a 0x3407c8079095a 0x17c14f84ec823b 0x3202fc659079e)) (q (w 0x2acc4b641458cb6 0x2e6c0a289a31252 0x274a0b6c00d00f2 0x21c20a2c16d028a) (w 0xc8c5988a850082 0xcac0f986d1037e 0x1e45cd8d8f05de 0x2e6c12286e9001a))) (q (q (w 0x462020c00d00f2 0x8845ec8119868e 0x1dc43c818b1b1e 0x1044a5892512d2) (w 0x13240e280791736 0x21ba020c6e9001a 0x24e403bc91b00c2 0x2e6c020899f12be)) (q (w 0x3426481c500f2 0x10402f81448083 0x3403c84ad0d8a 0x10608e80d9023a) (w 0x17e00683ed0299 0x25820a2ca2b10e1 0x2dec0a280611456 0x3eb4429414585de)))))) (q (q (q (q (q (w 0x2e6c164805f028a 0x6fc26481c5020e 0x19406c825707da 0x1042778b1b034a) (w 0x342568079023a 0x2c6c1bb40418d8a 0x1b1427785b71352 0x3e400883d3095a)) (q (w 0x3403c8041013e 0x17e05a88f28083 0x4428e852f17e5 0x1bc4120890280cb) (w 0xbec7a0835b0656 0x243447f883b11e6 0x13c427183b100ca 0x30425686c500be))) (q (q (w 0xb5a03cc00d0082 0x2d633386fb052a 0x30940858aef1db9 0x3e61d8812109da) (w 0x1f7c3d9880b016a 0x5d45e48b4b081e 0x71448188f910c2 0x3425686c50992)) (q (w 0x3bfc0e688f50082 0x46203cc04100f2 0x5ec673832d0662 0x23e4479886105de) (w 0x10205ac8f5038a 0x1e603c8119823e 0x19405984b717d9 0x138c2ce84470e4a)))) (q (q (q (w 0x13c42f187231986 0xf4c06084ad0d8a 0x10403c805f0022 0x46403c8015001a) (w 0x196077804080bf 0x1d3c090880b0529 0x96c07981d70b02 0x1bec1a080650236)) (q (w 0x254c26481c50cce 0x3402080c11792 0x21f44b6873f064a 0x3402080c1137a) (w 0x1bec2cf81ee80f3 0x6aa059c4c9038a 0x4f443985650286 0x1b1437d84c901fa))) (q (q (w 0x104333800d095a 0xd1c1b0835b0442 0x3f620782ef16a6 0x24f45a08bd91ab9) (w 0xdc400388651282 0x13240e280fc8233 0x165c23682e881fb 0x21a44b081d117b2)) (q (w 0x2cc08c80fd12c6 0xd6c110834716a6 0x199c13f82ef06c2 0x1e426481c50082) (w 0x1b1407c407980be 0x218a059c00d095a 0x36448e40f981b2 0x1bec03280b3052a))))) (q (q (q (q (w 0x202c3ef80410cce 0x13240e28bc90f66 0x1960ba8b4b081e 0xc72059c0d9123d) (w 0x24441fd872d068a 0x19406c891481fb 0x1e407c80b301fa 0x4d2032c05f0082)) (q (w 0x39c06d8c1d00e6 0xd6c11081d7068e 0x9fc03cc2ef14d6 0x268c059c91b10de) (w 0x1944af8eff1272 0x3402080c10cce 0x1040e684c9038a 0x17c04f8041023e))) (q (q (w 0x3bc2e2810280bf 0x8425682070a4a 0x19639584ef034a 0x40c045807b0175) (w 0xd140fc80ef0332 0x69403283490696 0x1cac20982070832 0x26a42db8f9902c6)) (q (w 0x12b408f85250d8a 0x19600884ef0042 0x3c1d580390175 0x7e4194819901de) (w 0x19400a86e50e4a 0x102432987110a4a 0x102c10381631f32 0x16dc4d48419023e)))) (q (q (q (w 0x17c395802109de 0x3425686c50082 0x5d456e400f8022 0x34296890c8023) (w 0x3c2b9857107b2 0x15c40fd83d88073 0x4ba020c00f0ae6 0x15c41ec800d0a5e)) (q (w 0xc9400780410ae6 0xe2020c0390082 0x23fa01cc041013e 0x3c2b684c9016a) (w 0x2182020c03907ba 0x15b429e88ff0022 0x1a46cd4011801e 0x5d40d48bc91696))) (q (q (w 0x21841058823043a 0x14f426481c511fe 0x15c41ec841b0ada 0xe41ee800f0ae6) (w 0x46020801111ea 0x28d44a582bf1249 0x74431404182ea 0xf6420d853d0082)) (q (w 0x71401c85730ae2 0x4406c800f0992 0x18406c891a803b 0x7449c886f133e) (w 0x71401c800f0ada 0x224200ec4c90022 0xd845ec83470662 0x10617782bf19ce)))))))) (q (q (q (q (q (w 0x14f42b6803510c5 0x38bc09a4035801e 0x3b7202fc175026e 0x1f7c02f80710fea) (w 0x2f245a580411222 0xf6420d817518a2 0x15c429e80350cce 0x71401c800f0ae6)) (q (w 0x1e201ac01d0992 0x24e4059404182e6 0xe4007856d006a 0x7433384c9038a) (w 0x2952008c01101b2 0x27c430800f0a7a 0x442b680d10022 0xbbc5824011801e))) (q (q (w 0xd6567800e803b 0x6040ba852f1061 0xd42b9857107b2 0x6a01ac00f001a) (w 0xd44af82651dfe 0x6e007856d0022 0x15b4008803507a1 0x28d2007c01b001e)) (q (w 0x223443c401b982e 0x260c02d887e806b 0x100201cc00f12ae 0xa943c48edd0942) (w 0x1b410d854b1832 0x1961f2816080bf 0x17c03cc57f08be 0x4dc6f3821b00da)))) (q (q (q (w 0x252c420805b081e 0x132401c8a6512fa 0x37443440398882 0x3ac5b981370436) (w 0x11044ad892d12d2 0xf443f40398072 0x1d0c0628e84807b 0x1ee446886a80b7)) (q (w 0x324c00789cd0079 0x379c0e2805e807b 0x103c64984c90a9e 0x1e202fc0eb026e) (w 0x1b401e805f1e8a 0x3ac207813700e2 0x1ec4c1403d801e 0xf601e8e0f001e))) (q (q (w 0x3c4b7888d10d1 0x245415488f880bf 0x199c007803d00be 0x308c4f440398072) (w 0x296c10280b8807b 0x21fc2c78235080a 0x5d400784c9038a 0x21a464980eb0072)) (q (w 0xe4325803902ea 0x1c0c54d87088073 0x1e610887b880bf 0x1ee37b8a0f0ee1) (w 0x22e1468e8f051d 0xd82059c18b0885 0x118c57080911b66 0x35448540918316))))) (q (q (q (q (w 0x2ee5d98116816b 0x2422060c15111f5 0x54441d40c582a2 0x3567d585be81a3) (w 0x2cc198832d0121 0x14ac4cc409188c6 0x376177849c8167 0xf7a07ec26f10f1)) (q (w 0x4c2081c2ef02a2 0x92c33a41198222 0xed41dd840c8237 0x4867488926823b) (w 0x1e7204dc3870135 0x25fa097c2e705f2 0x2d2c048413d880a 0x2460c58b730b02))) (q (q (w 0x253c4e289d110f6 0x50e4d08e91124e 0x15f4207820d03a9 0x1c443d810d0546) (w 0x271475c8137008a 0x249c071818b129e 0x25ac4d08e9110aa 0x268451f887a828b)) (q (w 0x1f7c0ae8a7a829b 0x103c1068b4b1b1e 0x36c43d818b0afa 0x276400c89d707e6) (w 0x249c4a789c5029a 0x50c0a2896b1342 0x660a181cd1d22 0x38c00c85230279)))) (q (q (q (w 0x4f6090885505da 0x38c09e8ae713ad 0x4f6090885505da 0x50e09e852b0031) (w 0x620a2ca9d12fd 0x50c4eb81450a4a 0xada00cc121027a 0x31209ec1750316)) (q (w 0x4f600c813d14ca 0x21a20a1cadb0031 0x24b40a189150122 0x24609e896912ca) (w 0x6404884f709a5 0x50e18282bc827b 0x2a4a0a2c52309a5 0x5140ed88fb1516))) (q (q (w 0x51600c809102a2 0x544487810311e5 0x23ca081caf915b6 0x5e418e801d15e6) (w 0x15b4393852502a2 0x2be424d83890816 0x5140818adb095a 0x24600c813d0122)) (w 0x2b6c0a883d711f5 0x24400c814515f2 0x123 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,712789),(6,17114497145),(7,17114521721),(8,140202161938505),(9,62128917159965),(10,1581108),(11,255045269948506129791667290116),(12,136353871233077),(13,8214690360404970559036311955062816),(14,864776898751209525),(15,807225765462293804509337026592),(16,123709488275657),(21,262470492258846274375459053589),(23,139102516789452),(24,2040049),(25,2271892347914856037619194072154128),(26,1080933737074270273),(27,309517049491750065000505458692),(28,7933054824775393484853),(29,17614339972784909714679224528248799298),(30,572008835427295285),(31,1013416031312281672),(32,309518863655332821029142044703),(40,18777394206493543322253938473736151046),(42,35738087759892),(43,490925348289355796),(44,55531914272813),(45,65968862002038674012030362176821706756),(46,8449622212787215868052),(47,38387453479834795056046100),(48,309519165886787724686435721247),(49,51682885550111),(50,17613995149536308929909441840008970244),(51,100062068400193),(57,277320634131324067962964557833),(59,4543735157976161065541907578896437),(60,2576173062042875955559318969221148),(61,172881056756101838681926956891649461288991),(62,9445881507353623863456),(63,77077913339988015860940853),(64,13423353928),(68,8892344039765556920453),(69,2515281253486273275493363101171732),(70,1139537164662259740),(71,4685959439013628117054),(72,1080982121491660853),(73,314474553079791145835634901057),(74,8322211907),(75,30528513220562077908213789),(77,46734613487621),(79,1499188),(80,2292174757820554672981465240952841),(81,508962289807433805),(87,17614360282423148789742580150055354372),(89,1139537160098857056),(90,12214796360),(91,8322375767),(92,262473514610288797446144696364),(93,84024144933895956305469458),(94,105561505751093),(96,16711843924),(98,16712073328),(99,572025879065714767),(100,262472003489934794403223273493),(104,16711385116),(105,572019281995743270),(106,3800470672084522237959),(108,1581239),(110,8264713370900474896437),(111,5704687635),(112,1013419880274067528),(114,32039670517601111292420125),(116,4095654597812812046342),(118,572019281391788079),(119,1974501),(120,55531041890309),(121,463926291318824992),(122,508967238280945737),(123,144295676237479095047708894060148867440644),(124,12281446430),(125,900789752046477365),(126,8855009181260254289973),(127,9150449817664929128468),(128,139652339761278),(130,311994743623286171379824074783),(131,15503646887),(132,309519165886895822622431911989),(135,702629718503645212),(140,17594266583047),(141,508967236401487889),(142,2150190460838805028505208029093909),(143,1974503),(144,16643981376),(145,15503638628),(151,14610384314609596538926),(160,1139480530552258625),(161,314470019349555527063865491495),(167,74356907868083283227893843),(168,2039991),(172,16711860310),(173,279807698249605411214385856528),(178,18777495539307655967569151190930341892),(181,25994524856627063637032964),(183,16980287575),(187,900782054391160862),(193,100063142223945),(194,2039860),(198,262472607989711064418839183391),(200,314462764577130212426319634452),(201,29140413759493),(205,1013427027032145948),(206,32040223829836485148057604),(207,161635054764071),(208,20937876497287301949953647990746103828),(209,213861857525859),(211,16912449588),(214,1139534415145738326),(218,1315079681447600132),(219,1315106069726666756),(221,5639163528150468646624258305368070),(222,117653516066849),(223,1892581),(224,572025875709927444),(225,633898146602546530435076145214),(226,876630),(228,161631296610310),(229,463924644064911433),(230,1974473),(231,29139004432392),(233,572019281995890735),(235,2150116177182487069545578698629140),(236,20771662150581448055358514477337526316),(238,2292174750566298729472145093812244),(239,20937612838337926415639070234420559890),(243,139103321989303),(244,52231030431764),(245,38085074311363110877102110),(246,262469283369893120797911195680),(247,311998672964326895489821188149),(248,314468810017930061362114166815),(250,62127776178221),(251,14905541226988472623148),(257,262470492258846274375459053572),(260,2040009),(263,35738289020960),(264,69826370838587),(265,572025328839942191),(266,69825900978223),(267,33854018585813373099032620),(268,21103725760616362507641567295012454444),(269,46732801024005),(278,16644776003),(280,4686031508153813434415),(281,172883881487317051625025712916627483803678),(283,8302003224200056979520),(284,572025877991768095),(285,116556756164692),(286,16107044928),(287,3911007016939516330013),(289,138552828133500),(291,572024230469304367),(300,123314123327849423301574660),(301,56631627087879),(302,16913014908),(303,153825244147672150583246154654591572131849),(304,16174817457),(305,1876169),(306,1892553),(307,16174686353),(308,21104029996748629407316374039707238420),(309,14647043593584146309129),(310,572024229798363183),(311,572025876515299359),(314,14351972260597132320786),(316,7896165777551680577589),(317,4685981958108189401125),(318,131948912320545),(319,15032918049),(320,8523359642333554999349),(323,3726683693039764267029),(329,314473646348532921974772826128),(331,139104327958615),(334,8389091381),(337,1842008532686258180),(339,55531981676597),(340,1144020420506026056),(341,35737685041181),(342,1013428127147917342),(343,14362001472),(344,10323037393353323545028721802806526068142224179231),(345,9798992004),(346,16980295862),(349,3173222822933810118686),(350,3911029531088892821543),(356,9076622334260735811613),(361,572025877320769606),(362,16912449600),(364,563017031214342189),(376,122106193763037305243082784),(379,262468980880188303707505664020),(386,69826370871355),(387,1085491219885859020),(388,311998672964313385240023867458),(389,139095066730549),(390,85770430586908),(391,1134976933408022593),(392,1135030815450693660),(393,3800484189479333322759),(395,139103657705574),(396,8255086612),(397,37480722248663321169739820),(399,139102583955552),(401,563017030878896181),(402,138550747037760),(403,139103255052384),(414,477417848747499549),(415,84023517438316390830374918),(417,1824004582758465540),(419,562985691106353184),(422,572013784303525958),(430,3800484178484686872608),(433,139103523487844),(434,558502434725953589),(435,572019281995808830),(436,572019281391910959),(438,524318),(439,118781573940592283442593836),(444,314474553079777631188394983455),(445,508942496181952557),(446,4764893191),(448,69219268282666969377185813),(454,68723436593172),(455,11953868503918762827780),(456,563017027187785773),(457,11953940565911115702276),(459,486444288650149893),(460,32038895686787773401235486),(462,138546787393623),(463,16643981364),(466,572025879065534511),(467,16107708528),(468,4612235519709502054408),(471,14647178713120658440201),(473,1117010363385913439),(476,119989097659022580941733892),(478,21104029996760417836154294109888528428),(480,12027736550504854519879),(481,12027664488512367419398),(483,12027736550504854511622),(484,572013784035155975),(485,1117009816113315936),(492,14631420108),(493,69825498406943),(495,100064081485884),(502,16980385998),(503,1139534414206214216),(504,1139534415010627648),(505,68723839246356),(506,1040455223410688064),(512,3557064723),(513,7181492294),(514,46733271146516),(515,15053020595190753755202),(519,53331481927712),(522,46733606740021),(524,9445818456958974992544),(527,100066027823157),(531,30225580730828577084637190),(537,1324114919993925638),(538,572025878663061551),(542,69827377635407),(544,131954817982561),(548,88255274626574772458389508),(550,314470925859556380640910016543),(552,14362787863),(573,563005485335814217),(576,110621398517234025747955790),(578,40135731363845),(581,53330676514864),(597,13503584177088541343790),(601,563012082606768164),(617,16711942240),(638,100064081748033),(640,563009331076177940),(674,436896997912944672),(705,14647012061239929184260),(730,495452590436966473),(737,14363033630),(739,135805122830438),(746,1139528367763800092),(767,67627347927078),(773,56631426015279),(775,2515298598550835377058386100469804),(791,69827377619015),(795,56629546967087),(799,21103989431939094691250178431488901150),(800,97926681115942210632744964),(818,508966136688713776),(828,2150183033198864486649485104529412),(831,98531217821736868141146180),(859,53331213074449),(861,15301640244),(879,1135012667535843348),(883,572013783363952671),(891,314470321470415540720478142508),(926,1751936540138848260),(927,138546787393569),(928,1769950938648330244),(929,1787965337157812228),(930,5704671252),(931,1751958533056086060),(932,1823994134176776196),(933,3318039),(934,1143983028855808020),(935,1769950940997263366),(938,3252489),(939,3318025),(940,3350793),(941,463924644199129120),(942,3219725),(943,3318029),(944,3186959),(948,98531513046213137300832328),(949,3186967),(950,3252503),(951,25994340227052891329839108),(952,262470492037476332793191841836),(953,3350807),(954,3219739),(957,3318043),(960,1301576577401798660),(961,3318049),(963,3219749),(964,3252517),(966,3350821),(967,3186983),(969,3252519),(971,3350823),(972,1769972931565568044),(973,1787960941393371154),(974,1783483730447679532),(976,1819512527466643500),(977,1842030525603495980),(981,3285297),(983,11252991316006586122306),(984,14352044320389790793794),(985,14499618272979467206722),(986,14794766178158820032578),(988,307041168638452088749129302044),(990,123617240136390028231540764),(998,3318085),(1000,3187015),(1002,3252551),(1003,3318087),(1005,14942340130748496445506),(1006,14647120165776485146642),(1007,14610298737421724516418),(1008,14757800630218742456338),(1009,161085299392611),(1010,1581123),(1012,15033172032),(1013,3318097),(1015,3318111),(1037,262463237744553761984366157830),(1042,12886081569),(1044,54429382639636),(1050,21441953300487),(1064,62128782958640),(1083,62126769553425),(1090,1639378441399312433),(1092,6510272543),(1094,69825498456095),(1097,17614218290706688381977924330357768212),(1099,40135731421201),(1102,38388006967750141965844546),(1133,2150098844208105591415719610859524),(1141,123616465476733269268643844),(1147,292763116058705949),(1155,68726725025851),(1161,571992890830749727),(1175,571992890360979485),(1185,508942496181780497),(1187,67128163885980343808785914185186852868),(1213,563017030409134125),(1222,869283245211238428),(1236,9076811516241478590662),(1255,454899300049461268),(1263,69827377741886),(1265,563012081533165641),(1266,88255274419400942188396548),(1267,53332152991775),(1268,46733271195701),(1271,572024230469492798),(1274,51682885394454),(1275,56631627382820),(1277,8523849788),(1280,2150173131189928875084353894891550),(1282,139103321899036),(1283,105559961960512),(1285,69827377872990),(1287,572017632124198943),(1288,69827377872958),(1290,508960089106317320),(1293,572019281996005438),(1297,67623522172948),(1299,292763116192899092),(1301,68727060865084),(1303,69827377504309),(1304,62126769537041),(1308,571992890025443359),(1311,8523620383),(1313,69825498669118),(1315,572010484829143110),(1321,6510329921),(1325,55531042054164),(1326,1026930678417760276),(1327,16711598144),(1328,9445602264932790042685),(1329,1080989267109322861),(1330,62128917127200),(1333,562985691106377760),(1339,62128917299217),(1349,1026930678417760325),(1351,68727664648261),(1352,450407795855368221),(1353,5704810549),(1360,62128917127235),(1365,8389287996),(1369,62128917127233),(1370,55531042054197),(1374,46732801359908),(1378,69825297104947),(1382,69827377897573),(1383,14966071328),(1384,1139528366354497600),(1388,122406432757871135072337926),(1392,123314603042287727034376258),(1393,29139205685253),(1395,68723503702036),(1397,68723033915421),(1411,68723839205405),(1412,572025877991792671),(1414,4685972948162437439538),(1415,495452589698629654),(1417,62127306489873),(1418,572024230469492830),(1427,60480052568102),(1428,69826371133531),(1429,463922444504735782),(1432,563017031214735420),(1436,463922444504735766),(1437,495452589698654246),(1440,56631627399206),(1442,1135007172125007933),(1444,508967237811183693),(1445,53332421115935),(1447,4685972947612547407904),(1448,123314603001751481291939888),(1449,8389353532),(1450,307042076661112988414421516332),(1451,69825498669088),(1453,4501460462632102674469),(1455,46731391918099),(1457,454892702778163205),(1458,69826572509251),(1459,572019281996062790),(1461,4169419068205819101221),(1465,62128917159968),(1467,119988581118641876857143300),(1468,563012082607079492),(1477,69827176046639),(1485,1040453574143418569),(1487,25390246441303524251942918),(1496,56631426162767),(1497,56631425687559),(1499,59380540940324),(1501,13422428227),(1503,2271773491464582780496249394085892),(1504,59380540940356),(1505,787368252881775604444546056222),(1506,8523702366),(1507,69825297129531),(1509,56631627014151),(1512,68726255132717),(1513,572025876515348512),(1514,4501496501875354517541),(1515,563009333827764284),(1516,562985691508899871),(1523,292760367212527647),(1547,122408425186410819356295234),(1548,119688342092277903713206338),(1550,262463238002884740210099412996),(1553,69825297096763),(1558,486444291670548557),(1560,8389492827),(1565,309519165997544756919495245870),(1566,572025879736934462),(1578,9445746393866841956512),(1579,572025879736934494),(1583,563012082606809141),(1586,53332152680479),(1587,62128916791313),(1607,52232909922324),(1609,5704802357),(1611,69827377520690),(1612,29139205857302),(1613,53329870954518),(1615,14227628085),(1616,69825498636355),(1617,5839020054),(1623,1139516265283977244),(1624,69823350931487),(1626,9076770979996205965462),(1630,56630687899667),(1641,1463717712080592900),(1642,47833655304213),(1648,72845344589573134576918664),(1656,1324114921872998406),(1657,68727664943181),(1660,29139138748438),(1661,68727664451629),(1665,68723033915437),(1670,562985691710226461),(1677,1787965338030366724),(1679,14352044306644888551455),(1681,572025879535558743),(1684,161631296610313),(1685,6308945939),(1686,463918595878494230),(1688,508962288800735305),(1692,139646365827102),(1696,53332421533776),(1697,62127776063527),(1699,563012082606973001),(1701,6107619359),(1703,47833118138376),(1709,21763099804354644795244548),(1710,3910970977696532979718),(1723,47833118138388),(1727,262470492295739760873408970758),(1728,69824827506719),(1730,69823350833183),(1735,563003284097843253),(1737,262470492037476332791379714052),(1740,307042076661112988413951754284),(1744,76472860093845647872565441),(1746,62129789599789),(1751,562985691710398512),(1752,53330676531248),(1754,4685936917166730846270),(1763,69827377856572),(1765,3800470679781305237513),(1766,572019281593294921),(1768,279807395833728110513388732462),(1773,572019281593180191),(1774,572024229798355023),(1777,572013783632502857),(1779,212947752088533837111596662804),(1780,1581086),(1782,1765467685556633606),(1784,563009333827641365),(1794,1324114921872998423),(1796,47832312832029),(1801,14905446628856040955950),(1805,1842008535035191302),(1809,17047232638),(1810,17046683712),(1815,53332622368789),(1819,292763115857379348),(1821,572024230469156911),(1824,572019282331172911),(1825,1139533865322020892),(1826,10773348928149528936452),(1836,40136536670225),(1843,563009331411722260),(1844,572019282331312175),(1847,1580799754298769412),(1852,7584096273),(1854,819702966642024501),(1856,6632662411320140293001569326694466),(1858,88255274473445787856699396),(1861,4685981958111276572703),(1866,60480052453383),(1869,454917441991213061),(1871,15436619878),(1874,131949919002691),(1877,20605326116852563957543899932555493420),(1879,40134322061329),(1880,40136536653841),(1882,508967235126427693),(1890,3579091728801565245449),(1902,1787969188669833225),(1904,62127776047141),(1906,139103321096220),(1907,1008859098928128020),(1916,53330676531260),(1918,14228660308),(1919,15033966688),(1920,12953288732),(1921,360328106927726613),(1931,1144053407868239900),(1932,1144046255203950665),(1939,454892702778236933),(1943,463922444504735795),(1946,35737684910102),(1949,11953981098307493601284),(1953,572024230469034015),(1964,572019281593229374),(1971,8389042205),(1972,14363033782),(1975,139103254085719),(1984,4685981958111545188425),(1985,67625804152854),(2000,32038895664264827462058000),(2001,572025879736737840),(2009,59927746158624),(2011,152464114416257645017047235912217445679108),(2012,139646432976929),(2015,29140346839060),(2017,53328260268040),(2030,572025878663061566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719862 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7400c81510169 0x2ad447d40918122 0x2440188018816b 0x48452983b30033) (w 0x26441a780fe8123 0x38c07fc87b0032 0x1c22081c12110aa 0x1d243ce81f70c92)) (q (w 0x48209ec06f0e86 0x1ac09e40ff81fe 0x25fc04883ca8243 0x24608180ff01d6) (w 0x19dc32280a91f41 0x2a60d885a70ce2 0x24207fc72f00f9 0x640ac410382a2))) (q (q (w 0x344048413d8122 0x54452f809081a3 0x114479a41458122 0x34408181450032) (w 0x40e36c87da81a3 0x62c00c8a6512b9 0x15240bb4019828a 0x62c2be81450032)) (q (w 0x134c0488209028a 0x149404880c50122 0x304048401981a2 0x54473e40198032) (w 0x4f40a280910032 0x16fa00cc0910062 0x103c00d40318452 0x2461698c168037)))) (q (q (q (w 0x45a060c1ff1d69 0x151c09983eb06fa 0xa341398ac51dba 0x1db46ed84711542) (w 0x3461298b50818b 0x3b742078a150312 0x3d643ed80c501b6 0x1d1c1cc87a51486)) (q (w 0x2a843ce87a10f46 0x94c33b40c59bb6 0x19fc3b785a70d6e 0x1d043e987a708e2) (w 0xa45508427027b 0x51614680db0516 0x68c3478d4104e9 0x1eba0a6c1b70f0a))) (q (q (w 0x19dc34782531a82 0x1adc1c185a70b4a 0x1b450a83eb009e 0x5346ed8aa1028a) (w 0xa2c146802901b6 0x31436d827113d2 0x152c381414588e2 0x37340a2414d8c86)) (q (w 0x51606286db029a 0xa8c2138b49080d 0xa3406d828b0052 0x28542d38d988053) (w 0x1b4c145802900da 0x3d42a0854b0d0e 0x5143228369048e 0x29920a2c4711542))))) (q (q (q (q (w 0x1f4c1e383eb0256 0x212a0a8c4710e82 0x1cfa0acc84d037e 0x56415780390a62) (w 0x57607183dd0032 0x4d40ae86170b55 0x54403683eb009e 0x1a2c07382d906ca)) (q (w 0x100414582910d0e 0x5146d286431dc2 0x6a027c4711542 0x2a843d087b90302) (w 0x1c40168a148037 0x624068867e828b 0x1e2453287d10f52 0x11c40db87850f1a))) (q (q (w 0xa3c0a286430c8a 0x28540668b5a81a3 0x2dac33f41518266 0x1f7c3d687d504a6) (w 0x4a40678d310fb6 0x4f4532818902a2 0x19146ed84711542 0x33e14781450c86)) (q (w 0x4a6036837d07d5 0xb1452180cf01a1 0x6c36d82c10586 0x4a402781f506ca) (w 0x19fa067c64508e2 0x1f545218fdd03b2 0x1b4c173812f0732 0x2a843228643019e)))) (q (q (q (w 0x11c402781f51bb6 0x1e143e8867e819f 0x3465aa81b70842 0x3445a485a70075) (w 0x152c343828f028a 0x6c1b482470a82 0x11c40fa8aa106ca 0xe6201dc21101ea)) (q (w 0x3463698a11048e 0x376c06782110076 0xee238804f03ea 0x1a3c12985a10ced) (w 0xe0c3ed80c90f5a 0x4ac0c4815d142a 0xb046118a4314ca 0x2a841b2801b0db6))) (q (q (w 0xa14075847103ea 0x190c322804f0076 0x290c1d48770819f 0xb9c09783991dba) (w 0x191432180cf0da6 0x13c0fa8ddb1542 0x33e01d80db08e2 0x305c3e884210cfd)) (q (w 0xda43db87bb0a96 0x2a841b2801b0602 0x844068847103ea 0xec07180cf01ea) (w 0x11c46ed804f03ea 0xee1ee8441047a 0xec01acab30069 0x24aa027ce230077)))))) (q (q (q (q (q (w 0xec4ea804f1566 0xeec03683ea8077 0x37742a08028809f 0x31436d8271162a) (w 0x13c31e8da503a6 0xe6461e402988e2 0x369401482110036 0x11c431e8ddb03a6)) (q (w 0x3a941ee8441047a 0x6e01d8f19006a 0x39c06d8b770f39 0x7741bd82df0492) (w 0xa619a89131472 0x269449c899b10de 0x23fc4cf80d91236 0x36448d827f0036))) (q (q (w 0x130200dc01b11fe 0x3c15a403581c6 0x246201dc90d0032 0x3c0b780d91566) (w 0xee00c800d0076 0x6c01d873f14c9 0x18406c89188077 0x1104550800f10da)) (q (w 0x3e2062c01907ba 0x6c06288890212 0xec1ee84411542 0x63443c403b8306) (w 0x27044a5840f0a8a 0x6400d800f131e 0x26f201dc03b04fa 0x5bc42340c5862e)))) (q (q (q (w 0x45c24240cf90ae 0x36403b40d18006 0x268c49c899b11fe 0x644cf800f064e) (w 0x63a00dc03b0036 0x1b242e3403b8f02 0x3d6291825c80ef 0x148c4ed802910f9)) (q (w 0x8da07cc0f5046e 0x148c43e40f581ea 0x6c07a81730213 0xa4207ac01b01f2) (w 0x1e7207cc1f51dc2 0x3ac07c803d06d2 0x15546bf867e807b 0xa8c3ec803d0aba))) (q (q (w 0x243c4308b5f1a36 0x1c4036813103ce 0x247a01ec0eb026e 0x11a403240f987ea) (w 0x1c401e806588c2 0xfc4075813700da 0x6c07c825d0036 0xa4435403d81ea)) (q (w 0x37c3b7413d9306 0x3ac04d812901bf 0x1b40388064828b 0x4c409b81dd028a) (w 0x3d401e813d01d6 0x2a2c01a8a04807b 0x79c48181bf03ce 0x3e416a83dd07e2))))) (q (q (q (q (w 0x79c49540658036 0x5cc0df8870828b 0x3ac52d817f011a 0x5cc43e817310d6) (w 0x6c07a803d00ca 0x254c2918930807b 0xf407acc9300cb 0xa4436403d8036)) (q (w 0x6f40d68919126a 0x26544c981ad1232 0x246201ec01b007a 0x71401e4151835a) (w 0x38c17d8de6807b 0x184c292815882bb 0x5663698b8b1c82 0x5740b0c5251061))) (q (q (w 0x38c17d874c82bb 0x4c4135879c82c7 0x3c020b6c38d026e 0x58e0b181778a4a) (w 0x371a0aec06102b9 0x5744ab8bbb0cde 0x58c11b82ef06c2 0xec44d4415d87ba)) (q (w 0x277c0c7853d1626 0x15dc3d083990f06 0xb647b38159053a 0x21fc0ae80770da6) (w 0x1dc0b4817680ef 0x34e203bc15d046e 0x57403b82ef02e6 0x265451782ae80ef)))) (q (q (q (w 0x1f8c347407780ee 0x9cc20084a5036e 0x4dc03680710ede 0xb640758d470262) (w 0x3bf20acc86b0da6 0x5647a1816d01d6 0xb6400d807701f2 0x327c517803d0da6)) (q (w 0x56600d803d00ee 0x260c6a381bf1365 0x1dc0ac815d937e 0xda0acc01b007a) (w 0x11d404d82470252 0xde07586d305b2 0x19147d188931415 0x63c3bf836f1716))) (q (q (w 0x3ac4f18d47006e 0x3d9c43586d305b2 0x3e8c05c4037993e 0x351c1b787a704a6) (w 0x3d0c77e86d305b2 0x327c07c803702e2 0x6c2bb815900ee 0xf4517803d0da6)) (q (w 0x6c01e807702ba 0x351c0df8986806f 0x1dc01b898912e2 0xde0e2803d0036) (w 0x7241398b2700b5 0x1ee43c487931dba 0x1b403882110f3a 0x18f409b81311bce))))))) (q (q (q (q (q (q (w 0x11a431f8a1a807b 0x74c109823108c2 0x260409e83f080b7 0x35741f185c080ef) (w 0xf4172823f02b6 0x1b46f38eaf0c7a 0x3ac6f380c1026e 0x15dc02d810900ee)) (q (w 0x2b644a3403d8c7a 0x4dc086811100e2 0x236a04dc0e319f2 0x44609b806d00e2) (w 0xa4094c52305a9 0x3efc13d8290827b 0x38c291831082b3 0x57631e80c102b2))) (q (q (w 0x16ec1f1811d026d 0x3d0c23486830db2 0x4420b1c63d03a6 0x26c03b807901d6) (w 0x58c014863d027a 0x56407580768053 0xf401480c102ba 0xdc752801b0c7a)) (q (w 0xf61f889808053 0x1de4f4819d0521 0x84405c846102b5 0xd41c3838500ee) (w 0x225c0bf8109007a 0x1de2bb805b0c7a 0x1a1c13883990e09 0x26e31e8079051a)))) (q (q (q (w 0x2e62dd82bd0b79 0x1a0c146835313dd 0x42618280b90d16 0x16c31e80770136) (w 0x148c435405b8aee 0x16c075887d00ef 0x564075886a80b7 0x18f402d80c102ba)) (q (w 0x26e31e810880b7 0x1d241dd8b670c81 0x3ac07380db0256 0xc143d087cd0136) (w 0x16c00d409b8c7a 0x16e01480371d4a 0xa3434582710171 0x1eec180410980f2))) (q (q (w 0x1b64146813d8fb6 0x3d0c23084690d0e 0x18f408481e503a6 0x5460a8899282bb) (w 0x574060c0c102b1 0x4a401e41598c7a 0x5cc0b4815901d6 0x6c752802900b6)) (q (w 0x148c4c14029806e 0x514487405b81d6 0x21fc036807102ca 0x4a602d8957026e) (w 0x24aa0a2c1e7121d 0x276c09481451f72 0x18da014c01b0052 0xbbc1cc81d307c6))))) (q (q (q (q (w 0x30f41c681371bce 0xfaa094c6d305b2 0x280408e843d04be 0x184c3698cf318ae) (w 0x36c075863d113a 0xf8c3b7813482b3 0xe640e986370776 0x28bc0ac8b5305ce)) (q (w 0x30f409480e701b6 0x6da094c6d305b2 0x1df43c3876b01a2 0xeec0c7828f0efe) (w 0x182c31b84750d16 0x30f41cc8f6703a6 0x227430986d305b2 0xe341bc81290c7a))) (q (q (w 0xb641d2809a81a3 0x26e1bc81290da6 0x18dc23a83bb0075 0x2d4c173839903a6) (w 0x3d9c07380db02b2 0xde4094809b01a2 0x3a9461e86d305b2 0x255c0308e248077)) (q (w 0xa42bb803b10fe 0x302014c0370036 0x148c01e40378c7a 0xa60e280288077) (w 0x6400785231325 0x262c03082ae8137 0x21b400c800f126a 0x6c04d8019001e)))) (q (q (q (w 0xa600c8029001a 0x36bc124866b0171 0x276a04dc68b0342 0xf74014830b01f6) (w 0x4040b789da8183 0x8446ae40d18992 0x1a2c341828d0462 0x3e0401b8b3b1d2a)) (q (w 0x2dc06080d10c7a 0x306014801b0aee 0xfcc1ee80fb1c49 0x4a63448dca81a3) (w 0x30601480d10181 0xfa2068c12704b1 0x56633c87df0772 0x21620aec3dd01f5))) (q (q (w 0x6c0ae81010a4a 0xa406080e30992 0x5763098df08183 0x1b7a0b1ccd30c81) (w 0x340b7890d01b2 0x5e600c80290182 0x33c00c85250019 0x64264800d01c6)) (q (w 0x30401481790036 0x353c0948d2c82f3 0x20ec44b88228253 0xa406c841e82f7) (w 0x304006801b0a4a 0x48c48141838032 0x2134548891e8247 0x212c548891c831b)))))) (q (q (q (q (q (w 0x1a1c598818d037e 0x24720c6c01d051a 0x14940c64199837e 0x34014801b0306) (w 0x6760bc80190182 0x5de00c81770019 0x2f448f806110e5 0x57448e41a182ee)) (q (w 0x317c438415d837e 0x6840df815d00c2 0x38c66a8177017a 0xa4060801b033a) (w 0x2aac696406182f2 0x49e093816282bb 0xfcc70d80e701a1 0x57441e811518be))) (q (q (w 0x2c00e8f67107e 0x6c0c18525076e 0x64060800d0052 0x242200ec06102f2) (w 0x296c4be402983ce 0x26e40df89ad0a62 0xa4492833d10a6 0x252c4e0801b13a6)) (q (w 0x148c4be4029803a 0x274c014806181d6 0x2492014c01d0036 0x275401483a701fa) (w 0xa600c801d001e 0x3060aa815713bd 0x2494068c04110f1 0x274c4e0894b074e)))) (q (q (q (w 0x74014898f052e 0x4dc06081328053 0x361410a81d68183 0x18443c80fd82e6) (w 0xe9c492800f13aa 0x2704014801b131e 0x6e00e80191296 0x249400d80d113a5)) (q (w 0x744e0894b074e 0x1dc431b8a108037 0x378c16981c10dee 0x1861c683b7018e) (w 0x1a3414e8d030779 0x39c1d788eb02b2 0xb4c03087df080e 0x32f41db80c71bc6))) (q (q (w 0x24940828878818f 0x2c4e980c7074e 0x27044a5801b052e 0x1c1200dc029003a) (w 0x8c405c401d8632 0xa631e86870d16 0x644b9803912e1 0x55651f886081a3)) (q (w 0x23fa0abc4fd11e5 0x173452e415582aa 0x240c29188fb01d6 0x6c1ee8155121a) (w 0x26fc008898882b3 0x269401c899482bb 0x243a01cc019001a 0x4600c88fd0022))))) (q (q (q (q (w 0x58e47e800f121d 0x21ca008c1590021 0x36448f8159911a 0x5ac1f441779332) (w 0x47c0bb416b826a 0x21b20bbc0110036 0x64448f4179911a 0x26f404681e701c6)) (q (w 0x47c00d408d9282 0x460088177011a 0x23600c811f02b9 0x5764df800f1311) (w 0x4600d80110119 0x2364ed800f1325 0x44264811f0189 0x65c0bd40118036))) (q (q (w 0x47c4814177832a 0x47c48f417b8036 0x5ee0bd801b01b2 0x266a0c1c011145e) (w 0x21fa0c8c6031a46 0x24620cbc86d001e 0x58a0cec92b001e 0x68e0ce81a181b2)) (q (w 0x26920d2c1830032 0x1020d4c985001e 0x6ae333898b126a 0x3c4ab89cd0081) (w 0x6433381970356 0x60c008801b034a 0x5d476281348307 0x69608989e70a92)))) (q (q (q (w 0x7aa0d5ce9f123d 0x47c43941ad853a 0xcc45df41b18036 0xd6c1b0834701b6) (w 0x121472c806d17b2 0x44c6a781731aee 0x199c0bd82ef0362 0x460c180110036)) (q (w 0x5ee1b68a3f0fd1 0xfb441d843705ed 0x148c01e80eb0a56 0x71412e81e711ea) (w 0x10dc072418382f6 0x24442bb83ed195e 0x7140c189290076 0x39600c81a302f6))) (q (q (w 0x153c5a5840f00f5 0x1ee3698ddd02ea 0x7041c681c51bd2 0x35720bdc0e50022) (w 0x1c1ba85bf04da 0xe340e0817b06e2 0x4407281c50da6 0x277c1dd809082f7)) (q (w 0x2463d083990e92 0x119c2078a8f1e05 0x18dc2a0811c8307 0x60c3248a111416) (w 0x1b4c67d41838da6 0x6c403d80908363 0x39c0e28183053a 0x5ec3f2809181b6)))))))) (q (q (q (q (q (q (q (w 0x28420bdc01101ca 0x3bfa0c1c6490672 0x1234183417b82f6 0x141461886110386) (w 0x277c3f786470abe 0x1b4c1cc87a11422 0x29820d8c1c50aee 0x1a2c575828d131a)) (q (w 0x1924508832b0c16 0xe3439b85770362 0x2d40db41b18382 0x3b740b384010832) (w 0x1c439b816d01b2 0x60c3ce87890182 0x10ca05ac1c1071a 0x1b43c980b506e2))) (q (q (w 0x6c40c180c10f3a 0x714130838d0382 0x106406c8176816b 0x1cdc05a80eb1dfa) (w 0x4400d817b055e 0x1ec43140b581ca 0x7041c689211222 0xf6428283bc80f7)) (q (w 0x6dc04e859708f6 0x100467080bf0566 0x99c24c80890186 0x20943c48edd107a) (w 0x1a4038816702d2 0x60c060816d0f3a 0x70403d891b10c6 0x1a64888921071a)))) (q (q (q (w 0x245c41e85251235 0x1a407580e30122 0x4400d80b51222 0x1a600c81a301ca) (w 0x165c5938b0d1b61 0x1e243d38e8504aa 0x1ee3ce87991aba 0x22610a83331b61)) (q (w 0xb7c13980cd00f5 0x71444681110ede 0x1b471b81311d62 0x2240c5813700e2) (w 0x357429e8bc680f7 0x1b342df84ad09ce 0x8b464989351262 0x1ec1b888f506ea))) (q (q (w 0x38dc085806d0112 0x1b3c0c58131026e 0x2eca03dc019038a 0x45c0008bcb0892) (w 0x2463c48edd0266 0x21f404ec07710dd 0x9cc7428a5b016b 0x1d2c3c480910006)) (q (w 0x1a400887a10f3a 0x2d625e80b48123 0x192410987050d0a 0x4400d866700f6) (w 0x1ec0e2809100d2 0x1a402a801b0cce 0x1a3405a40918022 0x3f404882eb051a))))) (q (q (q (q (w 0x44034807b038a 0x24e2048c01b0cce 0x199c03d809101ea 0x1ee03480110036) (w 0x5ac05787cd0725 0x1cc19781f7081e 0x39c075848b1df2 0x2234044818b01b6)) (q (w 0x96c3204091838a 0x1f343a48edd0776 0xb7c70980b58f3a 0x39c07581c50122) (w 0x246044818b01b6 0x33c42de83e3169d 0x1b43a787910392 0x2fc00b8134817f))) (q (q (w 0x122c0fe828b0d16 0x223404882eb041e 0x2240c580db01ce 0x254c298883e802f) (w 0xf742bb80d1002e 0x190200bc0e301d6 0x2bc3e687490776 0x84c19781f700e6)) (q (w 0x4ea039c35b06c2 0x2f1c36d82cf0a12 0x1e9c3ba879904e2 0x11f2044c35904aa) (w 0xfa43208383069a 0x1fac3a483bb009e 0x854044404f8f9a 0x4ac02781f706b2)))) (q (q (q (w 0x39c0758073030e 0x1e82044c0db01c6 0x84c1af4091816a 0x157a057c091042a) (w 0x17fc0e581c71cde 0x1c2438286830db2 0xd4c0278e130c92 0xb7c05781870256)) (q (w 0x39c07581c50112 0x2ba027c01701b6 0x5cc658808985be 0x39c07581c5009e) (w 0x472027c01701b6 0xf8c38084250a16 0x33c409c85bd07c2 0x1e443bb81351a52))) (q (q (w 0x39c3a787430ede 0x352057c0db01c6 0x1a2c34680af0776 0x7f4100828b0d0e) (w 0x71410783611f66 0xbac65881e103c6 0x21f403b827e815f 0x13c1758cb1015e)) (q (w 0x44034807b01d6 0x24e2027c01b0cce 0x3ac00b804f00ca 0x4400d866700f6) (w 0x5e0348a2f00d2 0x16f2027c1970031 0x87c112878b0892 0x434079835f0e92)))))) (q (q (q (q (q (w 0x1c402781d7183a 0x13e098813700da 0x65a032c07f1349 0x64027807782e6) (w 0x13c03b8e36809f 0x6400b80690022 0x262c00789cc809f 0x106020819680f7)) (q (w 0x6400b807b009d 0x24d40078956809f 0x884196809080ff 0x2460c5848b1df2) (w 0x2be00c800f1e2d 0x65c075809104f2 0x36c1ee85770072 0x1fc19e808d01ce))) (q (q (w 0xd8a048c01900f6 0x7f45db80af01de 0x2441758fb30916 0xf742bb818b0072) (w 0x23403d807f067a 0x3c02d40398032 0x148c4b8405b8032 0x23401c806500b6)) (q (w 0x1040758019069e 0x5c03d807f009e 0x4400d866700d2 0x3f0c04540178032) (w 0x1a3434482271b96 0x151c5238b2b1b6a 0xe61db840300c2 0xb52020cf6f1345)))) (q (q (q (w 0x13e020803d02de 0x100c00580610072 0x38bc59c4039876e 0x31c027405b8a8e) (w 0x100c005803900b6 0xad44864039876e 0x21f40b7886a80cb 0x1b9c005806100d3)) (q (w 0x1ca030c3b70806 0x49c69640738112 0x7f41458bb70d1a 0x1cc1758fb306c2) (w 0x16c06380e7197a 0x1ce1db84030016 0xfa41f585570065 0x61c092812b1672))) (q (q (w 0xe4030805b00e6 0xedc20186671bc6 0x165c3c58e448067 0x1c46e587490d16) (w 0x32f40988137022a 0x36456889288073 0xa3a02dc4c900ca 0xfac01685791e5e)) (q (w 0x1861db807107d2 0x1cf43e6806d0c81 0x3a2036c7850f16 0x16d42df8d2d009a) (w 0x6dc147868b0d1a 0xbe4039c3b70806 0xc24573806100da 0x2c333805b071a))))) (q (q (q (q (w 0xe401983b7197a 0x13e005804e80b7 0x1a2c2da80e90b7d 0xb4148828f05f2) (w 0x100c000807107d2 0x1402030c38d076e 0x1cc02bc2f900ae 0xe34184806100da)) (q (w 0x18665e800b076e 0xe601c818b00b5 0xe4027810500d1 0xcc005866700c2) (w 0x111401881de8073 0x34b45878689094e 0xc665e83b71672 0x454093874f1bd9))) (q (q (w 0xcc01c80e70062 0xc600583b70cce 0x357440881c10955 0x38141c682290f2e) (w 0x328c66a85b50b7e 0xffc0038375012a 0x5c1db84030062 0x46008801b0cce)) (q (w 0x240200bc52d005d 0x36447c89030ba2 0x4ac09280528037 0x1b645e1402f8afa) (w 0x2b8c09a87711a36 0x94c05680ab08ca 0x1e7418d86710ce6 0xc63cc87bf0f4e)))) (q (q (q (w 0x368439a819518a9 0x243447f88fd1076 0x2cc426403391f2 0x3640194039937a) (w 0x6fc4cb404f8836 0x1862a78a0e80b7 0x1a66e88ae10ced 0x1b613882e50519)) (q (w 0x1b43d08c170af9 0x4e07181810026 0x1e8c0348e7904a5 0x462034c7990f4e) (w 0x1a4521833b02ea 0x1efc14881b311b6 0x1c600987990f72 0x4dc0228c6700e9))) (q (q (w 0x4ca039cb630262 0x1f8400280cd00ea 0x168c26080898d1e 0x15e412986770b4e) (w 0x1d543d280730312 0x2d8c3ef87b10f6a 0x99447c4073851e 0xe2c2d280888123)) (q (w 0x1d743ab8083084a 0x94c3d387ad0f56 0x185433b85810312 0x308c521807308d6) (w 0x2d8c146828f0116 0x6c03882710db6 0xcea039c6430026 0x1efc0348a43147e))))))) (q (q (q (q (q (q (w 0xa2416740698f32 0x1de4334813b0b5e 0x9c43da82030b02 0x14a041c01116e6) (w 0x2260cf83c10132 0x1e4c3ea87430ec6 0x22204cc7df0f66 0x2263b0878f0fa2)) (q (w 0x94c3d387a50e9e 0x264055c6150cee 0x4ac09281890af2 0x1b6c07587070106) (w 0x39c06d806907b6 0x4400d864300e6 0x11ac05540838026 0x15f409581250132))) (q (q (w 0xf6c041870114ee 0x1cc07380db00d2 0x20e008801b0c86 0xe3c5cf80890f8d) (w 0x49433486890b52 0x15f42bd850b0256 0x15045218a770596 0x1b6c1ed808307fa)) (q (w 0x3ac07380db00d2 0x4400d864300e6 0x9c40a6807080e7 0x19ca038c28d0d0e) (w 0x1a3c73c82530b46 0x1c0c60b80c90f5a 0x1a413886db0516 0x1e403880eb1692)))) (q (q (q (w 0xb340ad40698026 0x118c7ac814d14ee 0x6c03980690a96 0x155419f40698022) (w 0x1a2c5628dd100a2 0x2d8c1cb81b301e2 0x1d0a028c0030002 0x1c664c81490196)) (q (w 0x94c0e7817d00d6 0x38c211841d0cee 0x1dc46e8855f011e 0x1e643d387a30ffa) (w 0x38c036879d0b06 0x20e022813680e7 0xa3a044c0e31932 0xa0c2d6408f97aa))) (q (q (w 0x19dc0a5808f0d16 0x21623c8253010a 0x29c139808f0ced 0x1ac0a48743014a) (w 0xe3c04281cf02fa 0x1c1c64785070a12 0x14403983fd0db2 0x1e8c3f687cf0f3a)) (q (w 0x1e9c3d0874b0ebe 0x1ce071806d0f32 0x160c74d868b16c5 0x1e74039839902d2) (w 0xa42039c0e300da 0x2d8c0d982710f72 0x4c40548132810b 0x157c2d48d1b083a))))) (q (q (q (q (w 0x1ff43ce87711ba2 0x20c09840998f46 0x4cc02580b08107 0x19ac041818f00d6) (w 0x21c1c785a90cd2 0x2641fe8555191e 0x236c148868b158a 0x1f3c3af8783051a)) (q (w 0x190c3d187a10f72 0x364c5004087810a 0x13e098804f0133 0x169c04784c10fc1) (w 0x94c03a8677000a 0x1d643f3813308f2 0x1ed404c81710f5a 0x28043ed84070f62))) (q (q (w 0x257a002c28f010a 0xcc19281e704ca 0x21402780050836 0x2440f3886e800b) (w 0x1c1c002855510fa 0x1cc04382710db6 0x19942d440058c86 0x94c28587711ba2)) (q (w 0x1e9c041815302e2 0x1e643ce83990e86 0x1a2c346827104e6 0x1438086fd0116) (w 0x163218073010a 0x346c0af80430269 0x13e5ea828a8067 0x257a042c68b050d)))) (q (q (q (w 0x261201dc96d0076 0x99401d408782a2 0x1cc01c800501d6 0x1a4008801b0c86) (w 0x1ac0528070800b 0x3c9c12981cf02fa 0x1c14384868710a2 0x1c0c3418e9a80d7)) (q (w 0xe640f881690b06 0x1e643ce87a700d6 0x1ae039806d07f2 0x1c1438181e90731) (w 0x1e4146868704e2 0xf44b9406b80d6 0x8472189a280e3 0x3ac071803b00e2))) (q (q (w 0x1a4043800500d6 0x46a002c0110036 0x2d8c03a406988ee 0x38ec20386870eb2) (w 0x1dcc0dd40739eb2 0x88433a8ae10eb2 0x2d5c09b808900e6 0x1a403081811936)) (q (w 0xa32030c6451692 0x1f6c34387bb0602 0x7947ac8e3b1486 0x1c0c2bc8e9a80e7) (w 0x1e65b186870d16 0x1d5409b808300e9 0x2b82044cc190af2 0x1a1c36c828d0f7a)))))) (q (q (q (q (q (w 0x19d403c80890e06 0x79403080730442 0x1a632280691692 0x12e026804b045d) (w 0x4d40238043045d 0x10e2c088850096 0x350c33a822300a5 0x10c09581250af2)) (q (w 0x201c70d87d50782 0x1f6c20387df0b52 0x290c384802b0d06 0x19145a48f591c76) (w 0x1bfc017404381d6 0x21418083c1009e 0x1eec70d87d50fba 0x1f6c20387df0056))) (q (q (w 0x2ca406d80e301d6 0x884339867508c6 0x1a402182270456 0xae32281e51692) (w 0x1c44398b9b10d1 0x10ec33885a7097e 0xbe29e80870aba 0x10e30a8c2d0ce1)) (q (w 0xa3c01780f70279 0xbe00d828d16c6 0xec0388b9b0071 0x10c01780eb01c6) (w 0x1a1436c87090a7a 0x84c04386870d06 0x794322802b0462 0x16008801b000a)))) (q (q (q (w 0x260a00dc1a10031 0x2692015c8590a62 0x234043800f028a 0x281c002801a805f) (w 0x20c0dd40058022 0x21a201dc131026e 0x10e446887304ca 0x12e0df826512c1)) (q (w 0x19dc237850b0fb5 0x32c38086fd011e 0x94443b8273019a 0x1d2c3ab803b022e) (w 0x13604181310c86 0x13419a80511a35 0xcf401c81310096 0x136321874b00aa))) (q (q (w 0x13e421853112b5 0xa42028c87d04ca 0x1c1c1a9835516d6 0x1f6c23c88930db2) (w 0x14454982a70146 0x1340b981870096 0x13619e80390c86 0x185404784650205)) (q (w 0x33433986751d0a 0x45c128806f04e6 0x4c43a587570076 0x288a029c083026e) (w 0xcd468d8705004a 0x1e24098813700a6 0x13e5cd804e80a7 0x1a643e886b063e))))) (q (q (q (q (w 0x157c1fc843b0c1d 0x1a629e8069191e 0x21f4435804f10d9 0x21441ab8404809f) (w 0xa9c0518c8f0fb6 0x17c29e8069009e 0x1ff4026805302e6 0x1e8c3d0879d0fda)) (q (w 0xcf4021803900aa 0xcc2aa813e809b 0xb7c144879d089a 0x1440258cb1066a) (w 0xe4178877b0e92 0x36c075833d0086 0x142019c04d01ce 0x10c01c803302e6))) (q (q (w 0xce02680eb067a 0x1d5c0f589430075 0x12a01dc7a10e96 0x9401388290b5a) (w 0x4dc041803b02ca 0x1dc00c815d00aa 0x1752012c0190066 0x3ac015800d001e)) (q (w 0x41c36582c9004a 0xcc0ae808d02c6 0x36c411940258032 0x361433a88511c76) (w 0x39a432280ed0666 0x5cc5f340278492 0x941248027032e 0x1600c8011000a)))) (q (q (q (w 0x9648f82a91205 0xdb2013c0811229 0xaa4431402b947e 0x47c012403390c2) (w 0x14008823d0df6 0x2e6a012c0190346 0xaec435403b959e 0x56443688690076)) (q (w 0x25a201dc18b111a 0xec01c811f04ca 0x940028011067a 0x263c00789d4804b) (w 0x64012815d023e 0x24b2002c1c5000a 0x4da012c94104ca 0xee0ba8b730142))) (q (q (w 0x10e435818b0575 0x1600880250009 0x12012c0d900c9 0x319443e404b86ca) (w 0x1494020404d8316 0x12c19e80cf009a 0x2dc04a830b0486 0x2132002c0050992)) (q (w 0x3ac07189770a62 0xaac24580388083 0x1047df81ab05d6 0x32c44344039937a) (w 0x3c4b7802705d6 0x10600880050032 0x1402082650071 0x3141328280800b))))))))) (q (q (q (q (q (q (q (w 0x21a2002c011000a 0x2574007896f147e 0x3aac72040398032 0x4c0e9821500c2) (w 0x6045b98b57006e 0x14c4186401381c6 0x140e280130083 0x28fc019404b8022)) (q (w 0x12c026c019001e 0x2d94154404b8022 0x4402588f51222 0x12e00c800f000a) (w 0x326c0858cb5002d 0x5e36684f1095a 0xe402581631e2e 0xe600c800f0022))) (q (q (w 0x12e31e80370211 0x3a0431b837d0785 0x74c235846300e6 0x71400980370096) (w 0x4c075823a8027 0x1340028c9f0022 0x65a009c0390022 0x260c15480eb0076)) (q (w 0x714009819d02c6 0x440078039193e 0x2b42009c2af0032 0x4c264800b004a) (w 0x9605b81c48027 0xe62cb875b003d 0x10201dc33d0081 0xec47a892d002e)))) (q (q (q (w 0x5e0088013004a 0x5c64f888d0085 0x260a00bc0130992 0xcf442c853103da) (w 0x3c012801700fe 0x62c00c80110992 0x5bc0bc40178026 0x9444685c2804b)) (q (w 0x262a012c0170026 0x14c4067403b816e 0x402020c03b067a 0x24d40204043801a) (w 0x5c012804302de 0x257a009c0130032 0x1fa200bc91507de 0x3262012c0170042))) (q (q (w 0x4dc10d808301be 0x279455e404181d6 0x722026c0eb0e8a 0x157459387090426) (w 0x1f4c026801f0c8e 0x1d243a0878b0f2a 0x20c10d804116be 0x56a00fc0eb026e)) (q (w 0x18f401b8031083a 0x10745aa403181d6 0x390434186d91762 0xc410a823103a6) (w 0x3902018c0eb006e 0x2c9c03585a7043e 0xdc0148abd0062 0x5a40be80330c7a))))) (q (q (q (q (w 0x132437d801f006a 0x9403880eb00da 0x1341a1878a803f 0xce0e6823c8063) (w 0x3ac1be83131681 0x5c0258032806b 0x1924109801c802f 0x1c4075801f002e)) (q (w 0x5e26481c5004a 0x21c005816f0079 0x324c038401d864e 0x5e00e8025002e) (w 0x132400b802f0339 0x4b200bc019003a 0x1d2c38081210176 0x8540fb82930172))) (q (q (w 0x1a1c34582730052 0x24bc03688f706b6 0xbb40bf82ab144e 0x95200ec1c501c6) (w 0x1bc19a8d8501a6 0xc0988137022e 0x191c1e1401f8002 0x1a2c012c0b919e2)) (q (w 0x7c0b981170326 0x1d2c00180011aba 0x1e9c3c887a10fae 0x60e280550f32) (w 0xdf45d988350b7d 0x1a2c13987490007 0x1d1c3c280011d0a 0x602a81c50f42)))) (q (q (q (w 0xc3b78d5b0265 0xa443458273035e 0xbac6c28187051a 0x60008fbf1c6e) (w 0x1e443d087d70049 0x132400040038f32 0xe044cb401f802e 0x7400f8ee512be)) (q (w 0x2d0200fc0170992 0x2f2c1be8133008e 0x71402a89cf0006 0x962cb80170992) (w 0x1f344fb8f3b0b55 0xa62cb8e130512 0x39c0148cb10139 0x13240e2801f004a))) (q (q (w 0x440028013002e 0x157c3ea87f6803f 0x1b642dd843f0ed2 0x1c143848d850d06) (w 0x9632482150666 0x165c01a89cf0005 0x3ac000c4150002 0x13240e28025003e)) (q (w 0x140088013002e 0xc9c00e8ee48007 0x7600b8141002e 0x607580250001) (w 0xc01d801d0016 0x440028013002e 0x86c02280308007 0x760758131026e)))))) (q (q (q (q (q (w 0x24e449a80211261 0x7e04a892d1926 0xe00880130006 0x25bc4d280211305) (w 0xc7c0214025801e 0x1e82012c019004a 0x3c401a80f30686 0x7c03b801d1c6e)) (q (w 0x6402a800b00f6 0xc00b802501d6 0xe00280110026 0x4e001830f05aa) (w 0x844c98e0910f9 0x268c18889a312da 0xc00980111302 0xfc0a784bc802f))) (q (q (w 0x3ac494890d0d9a 0x25b425c824309ea 0x27244a980011346 0x1400980170016) (w 0x232000c0030022 0x640018001073a 0x654704810e8027 0x24a4397807d10fa)) (q (w 0x5e4d18019001a 0x268c00b833d0621 0x254c008896d0026 0x2344ed800d1392) (w 0x6400280030002 0xe1c682688003 0x160008a2f0055 0x4e4ae800f12dd)))) (q (q (q (w 0x5e42c800f108d 0x7600c80050345 0x440ae82650025 0x260a009c0050032) (w 0x22241b6401f801a 0x6b2012c0130043 0x122c1a382211112 0xbbc0c58d8f017a)) (q (w 0x4c0128029869e 0x7ba002c001000a 0x1f5c3c882b10072 0xa740f587a10f32) (w 0xd1c1108a2f00fe 0x62c6c780bd0916 0x4400e834f05de 0x4e00c80050002))) (q (q (w 0x39c3a1812f13f5 0x222469589df0006 0x64421a8547145e 0xe2bb83c91942) (w 0x4a00ec9f50325 0x4c00180290042 0x21b2001c001000a 0x38448a4005855a)) (q (w 0x2a3c30e8bc08027 0x9613289028043 0x3e448c402981b2 0xc3f480270052) (w 0x7c458a40298022 0x30f467982d91d4a 0x4a015c6d30cce 0xac11e87e9039a))))) (q (q (q (q (w 0xc00080110052 0x6c0ce401386da 0x4e0e280190026 0x240200dc05b1331) (w 0x247a014cf6900ba 0x6c01480d90332 0x120406b8b7901f6 0x1dc41df837d151e)) (q (w 0x1e8431788110e92 0x18c00e83910f46 0x12a419b8339178a 0x1a3424f83730d12) (w 0x1b4c6c082390ab6 0x6e6a581130992 0x243c41d819501fd 0x66c00c801f01b2))) (q (q (w 0x1fa4013800b003e 0x4c00d8e090032 0xc000801106da 0x156461d83228027) (w 0x1c02484d51f06 0x92468f875100ea 0x8c535834706b6 0x2f646bb81131a96)) (q (w 0xd3c05e8d4f02e6 0x7a003c2ef1462 0x1c00c800b02c2 0x51c071818c8037) (w 0x28bc437834f0036 0x3a94049401b800e 0x76333834f017a 0x28ac29282631095)))) (q (q (q (w 0x15c04d828c8047 0x2f41778e6700aa 0x8c4344027869e 0x7c013886f01c6) (w 0x6400d800b003a 0x3eda003c00705de 0x2f6408983471946 0xd3c05e82ef02e6)) (q (w 0x58400dc0db01ce 0x64005801f01c6 0x6c437401d87e6 0xc0038a2f003a) (w 0x3b9c00880010026 0x440038a2f003a 0x1e00080130006 0x44137800510d1))) (q (q (w 0x3ac00380130002 0x5c292801e800b 0x3ac0038019000a 0x3740d4400581c6) (w 0xc0008019000a 0x2001c0070026 0x6009800307e6 0x400a4003834e)) (q (w 0x1e000809e800b 0x148c47f8ddb10c1 0x1c47c890902c6 0xc0b7826301de) (w 0x4e00081848023 0x4600880071216 0x23ca00bc15502c5 0x6944304019802a))))))) (q (q (q (q (q (w 0x5c131801b91f2 0x2d141ef401791fe 0x149400a86e911e6 0x40b18011002e) (w 0x218422881288023 0x6409184c911ea 0x413188f90b3e 0x2f6440d40118022)) (q (w 0x1c00840159aee 0x460098001073e 0x6d200bc00511e5 0x43cd40198002) (w 0x600086ba803b 0x284417182f3042d 0x2422011c9fb13be 0x7c4bf402781de))) (q (q (w 0x93c1248218803f 0x3a2c6c283350aba 0x34a014c8610c7a 0xae31e83670286) (w 0x92401581bf1205 0x24146c28335049e 0x58c4308017004e 0x3da426480131216)) (q (w 0x325a008c0070022 0x23fa004c009003a 0x76002800702ae 0x1dc2000c0110001) (w 0x11142aa80230042 0x28e450889df1716 0x1b4c4bd8bd3066a 0x25c50240218002)))) (q (q (q (w 0x23ec54588f90047 0xc291800711ea 0xe0088001003a 0xa013c00710c1) (w 0x243ce4003839a 0x36145ec80211716 0x4369897b02e6 0x60e28003004e)) (q (w 0x4002800711e5 0x192000c0071212 0xe26488611612 0x1c00288f30002) (w 0x2600889008003 0x941ee80290001 0x9e291801c8043 0x2a2c00e88f50045))) (q (q (w 0x8447c802711f6 0x4400481c5121a 0x45668900803b 0x6003801d0022) (w 0x663a387850031 0x60038001002d 0x200cc02d0031 0x1c00b80070006)) (q (w 0x192001c1630003 0x5e48580030992 0x23fa00ec0031215 0x8e03380218a4a) (w 0x96c02c801510c1 0x2d140bf8b0706ba 0x7c48280231076 0x1ba42cb88f50016))))) (q (q (w 0x400e8009002e 0x44874009800e 0x2e00480248003 0x20ec006801b0041) (w 0xe00580010006 0x12cc483801917ad 0x88408f890914c6 0x2c1c17a8d0d17a2)) (q (w 0x240c032800302fe 0x400789051202 0x1c48580110012 0x1c00288f30026) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h64 h79 h92 h110 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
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
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1079 21),(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z191 u76 76),(R Z3981 u20 20),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1288,Z2044,Z2909⟩,⟨⟨Z505,(R Z4057 u27 27),Z505,Z505⟩,Z1524,(R Z2274 u76 76),Z3231⟩,⟨⟨(R u12 Z790 12),Z4122,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1723,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3471⟩⟩,⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R u21 Z1131 21),(R u37 Z1911 37),Z2776⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4002,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u92 Z1375 92),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4073,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1547,(R u110 Z2366 110),Z3293⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4138,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1755,Z2547,Z3524⟩⟩,⟨⟨⟨Z88,Z3948,Z88,Z88⟩,(R u85 Z1171 85),(R u37 Z1970 37),Z2813⟩,⟨⟨Z405,(R Z4024 u20 20),Z405,Z405⟩,(R u21 Z1449 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨⟨Z650,Z4089,Z650,Z650⟩,Z1583,Z2385,Z3319⟩,⟨⟨Z931,Z4154,Z931,Z931⟩,Z1786,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3965 u27 27) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,Z2017,Z2855⟩,⟨⟨(R u12 Z470 12),Z4040,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1503,Z2214,(R u121 Z3138 121)⟩,⟨⟨(R Z746 u143 143),Z4106,(R Z746 u143 143),(R Z746 u143 143)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2406,Z3382⟩,⟨(R u21 Z1044 21),Z1822,(R u116 Z2684 116),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1084 21),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z284,(R Z3985 u27 27),Z284,Z284⟩,Z1305,Z2048,(R u57 Z2926 57)⟩,⟨⟨(R Z511 u76 76),(R Z4061 u27 27),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1530,(R u37 Z2291 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u12 Z795 12),Z4126,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1728,(R u110 Z2472 110),Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R u110 (R u101 Z1933 101) 110),Z2793⟩,⟨⟨Z370,Z4010,Z370,Z370⟩,(R u92 Z1422 92),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z570 12),Z4077,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1552,(R u110 Z2370 110),Z3297⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4142,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1760,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1191,(R Z1983 u167 167),Z2824⟩,⟨⟨(R u1 Z415 1),(R Z4028 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1458 21),Z2170,(R u121 Z3039 121)⟩,⟨⟨(R (R Z693 u46 46) u142 142),Z4093,(R (R Z693 u46 46) u142 142),(R (R Z693 u46 46) u142 142)⟩,Z1592,Z2389,Z3325⟩,⟨⟨(R (R Z957 u20 20) u27 27),Z4158,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,Z1796,Z2639,Z3633⟩⟩,⟨⟨⟨Z141,(R Z3969 u79 79),Z141,Z141⟩,Z1227,Z2023,Z2862⟩,⟨⟨(R u12 Z474 12),Z4044,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1510,Z2220,Z3158⟩,⟨⟨(R u12 Z778 12),Z4110,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u92 Z1649 92),Z2411,Z3420⟩,⟨(R u21 Z1057 21),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 Z2688 116),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),(R u101 Z1894 101),Z2753⟩,⟨⟨(R Z298 u69 69),Z3989,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2053,(R u121 Z2930 121)⟩,⟨⟨(R u12 Z517 12),Z4065,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1537,(R u101 Z2313 101),Z3258⟩,⟨⟨Z817,Z4130,Z817,Z817⟩,Z1735,(R u110 Z2476 110),Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3940 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u110 (R u101 Z1939 101) 110),Z2797⟩,⟨⟨(R Z376 u136 136),Z4016,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u92 Z1429 92),(R u121 Z2100 121),(R u121 Z2977 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4081,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1561,(R u110 Z2374 110),Z3304⟩,⟨⟨Z901,Z4146,Z901,Z901⟩,Z1765,(R u116 Z2579 116),Z3553⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3956,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,(R u101 Z1995 101),Z2837⟩,⟨⟨(R u65 Z434 65),(R Z4032 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1475 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨(R u110 Z710 110),Z4098,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1608,Z2394,Z3351⟩,⟨⟨Z982,Z4162,Z982,Z982⟩,Z1809,(R u116 Z2676 116),Z3642⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3973 u79 79),(R u12 Z156 12),(R u12 Z156 12)⟩,(R u57 Z1242 57),Z2028,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z479,Z4049,Z479,Z479⟩,Z1514,Z2251,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u12 Z782 12),Z4114,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2420,Z3428⟩,⟨(R u85 Z1062 85),(R u116 Z1852 116),(R u116 Z2692 116),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),Z2767⟩,⟨⟨(R Z324 u5 5),Z3995,(R Z324 u5 5),(R Z324 u5 5)⟩,Z1339,Z2057,(R u121 Z2935 121)⟩,⟨⟨Z554,Z4069,Z554,Z554⟩,Z1543,(R u110 Z2359 110),Z3262⟩,⟨⟨(R (R Z824 u76 76) u79 79),Z4134,(R (R Z824 u76 76) u79 79),(R (R Z824 u76 76) u79 79)⟩,Z1751,Z2511,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u37 Z1959 37),Z2804⟩,⟨⟨Z401,(R Z4020 u20 20),Z401,Z401⟩,(R u92 (R Z1441 u76 76) 92),Z2117,(R u121 Z2981 121)⟩,⟨⟨(R Z639 u5 5),Z4085,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1573,(R u110 Z2379 110),Z3313⟩,⟨⟨Z924,Z4150,Z924,Z924⟩,Z1774,Z2594,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R u101 Z2000 101),Z2849⟩,⟨⟨(R u12 Z460 12),Z4036,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1493 85),Z2204,(R u57 Z3117 57)⟩,⟨⟨Z734,Z4102,Z734,Z734⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2400,Z3359⟩,⟨⟨(R u116 (R u92 Z1024 92) 116),Z4166,(R u116 (R u92 Z1024 92) 116),(R u116 (R u92 Z1024 92) 116)⟩,Z1815,(R u116 Z2680 116),Z3651⟩⟩,⟨⟨⟨Z177,(R Z3977 u79 79),Z177,Z177⟩,(R u121 Z1268 121),Z2033,(R u116 Z2886 116)⟩,⟨⟨Z495,(R Z4053 u27 27),Z495,Z495⟩,Z1518,Z2257,Z3206⟩,⟨⟨Z786,Z4118,Z786,Z786⟩,(R u101 (R u65 Z1698 65) 101),Z2444,Z3446⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1873 37),(R u116 Z2697 116),Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),(R u37 Z1880 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z268 u5 5),(R Z3982 u20 20),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1293,Z2045,(R u57 Z2923 57)⟩,⟨⟨(R Z506 u76 76),(R Z4058 u27 27),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1525,(R Z2275 u76 76),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z792,Z4123,Z792,Z792⟩,Z1724,(R u110 Z2465 110),Z3473⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3902 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1132 21),(R u37 Z1912 37),Z2777⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4004,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1384,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4074,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1549,(R u110 Z2367 110),Z3294⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4139,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1757,Z2548,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3949,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1180,(R u37 Z1971 37),Z2814⟩,⟨⟨Z406,(R Z4025 u20 20),Z406,Z406⟩,(R u21 Z1452 21),(R u110 Z2148 110),(R u121 Z3036 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4090,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1584,Z2386,Z3321⟩,⟨⟨Z932,Z4155,Z932,Z932⟩,Z1787,(R u116 Z2626 116),Z3612⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3966 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1223,Z2019,Z2856⟩,⟨⟨(R u12 Z471 12),Z4041,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1504,Z2217,(R u121 Z3143 121)⟩,⟨⟨(R Z747 u143 143),Z4107,(R Z747 u143 143),(R Z747 u143 143)⟩,(R u92 Z1637 92),Z2407,Z3384⟩,⟨(R u21 Z1046 21),Z1825,(R u116 Z2685 116),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z285,(R Z3986 u27 27),Z285,Z285⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2050,(R u57 Z2927 57)⟩,⟨⟨Z512,(R Z4062 u27 27),Z512,Z512⟩,Z1532,(R (R Z2299 u46 46) u173 173),Z3251⟩,⟨⟨(R u12 Z796 12),Z4127,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1729,(R u110 Z2473 110),Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3907,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1143 21),(R u101 Z1934 101),Z2794⟩,⟨⟨Z372,Z4012,Z372,Z372⟩,(R u92 Z1424 92),Z2086,(R u121 Z2945 121)⟩,⟨⟨(R u12 Z576 12),Z4078,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1553,(R u110 Z2371 110),Z3298⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4143,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1761,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3548⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3953,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,(R u101 Z1985 101),Z2829⟩,⟨⟨(R u1 Z417 1),(R Z4029 u20 20),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1461 21),Z2181,(R u121 Z3040 121)⟩,⟨⟨(R (R Z696 u46 46) u142 142),Z4095,(R (R Z696 u46 46) u142 142),(R (R Z696 u46 46) u142 142)⟩,Z1597,Z2390,Z3326⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z4159,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,Z1799,Z2646,Z3635⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z3970 u79 79),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1228,Z2025,Z2863⟩,⟨⟨(R u12 Z475 12),Z4045,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1511,Z2221,Z3167⟩,⟨⟨Z779,Z4111,Z779,Z779⟩,Z1656,Z2413,Z3422⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 Z2689 116),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u101 Z1895 101),Z2764⟩,⟨⟨Z305,Z3991,Z305,Z305⟩,(R u92 Z1325 92),Z2054,(R u121 Z2931 121)⟩,⟨⟨(R u12 Z519 12),Z4066,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1539,(R u101 Z2322 101),Z3259⟩,⟨⟨Z818,Z4131,Z818,Z818⟩,Z1737,Z2486,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u110 (R u101 Z1940 101) 110),Z2798⟩,⟨⟨(R Z378 u136 136),(R Z4017 u20 20),(R Z378 u136 136),(R Z378 u136 136)⟩,(R u92 Z1431 92),(R u121 Z2102 121),(R u121 Z2978 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4082,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1562,(R u110 Z2375 110),Z3305⟩,⟨⟨Z903,Z4147,Z903,Z903⟩,Z1770,(R u116 Z2580 116),Z3557⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3957,(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z1203 u20 20),(R u101 Z1996 101),Z2840⟩,⟨⟨(R u65 Z446 65),(R Z4033 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1482 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨⟨Z727,Z4099,Z727,Z727⟩,Z1609,Z2395,Z3352⟩,⟨⟨Z983,Z4163,Z983,Z983⟩,Z1811,(R u116 Z2677 116),Z3644⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3974 u79 79),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u57 Z1245 57),Z2029,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z484,(R Z4050 u27 27),Z484,Z484⟩,Z1515,Z2252,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u12 Z783 12),Z4115,(R u12 Z783 12),(R u12 Z783 12)⟩,(R u37 (R u1 Z1677 1) 37),Z2425,Z3430⟩,⟨(R u85 Z1065 85),(R u116 Z1854 116),(R u116 Z2693 116),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3897 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),Z1905,Z2768⟩,⟨⟨Z332,Z3996,Z332,Z332⟩,(R u92 Z1370 92),Z2058,(R u121 Z2937 121)⟩,⟨⟨Z558,Z4070,Z558,Z558⟩,Z1544,(R u110 Z2361 110),Z3263⟩,⟨⟨(R (R Z826 u76 76) u79 79),Z4135,(R (R Z826 u76 76) u79 79),(R (R Z826 u76 76) u79 79)⟩,Z1752,(R u121 Z2516 121),Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3945 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u37 Z1960 37),Z2806⟩,⟨⟨Z402,(R Z4021 u20 20),Z402,Z402⟩,(R u92 (R Z1445 u76 76) 92),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨⟨(R Z640 u5 5),Z4086,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1574 u27 27),(R u110 Z2380 110),Z3316⟩,⟨⟨Z926,Z4151,Z926,Z926⟩,Z1775,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3962 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1217,Z2009,Z2850⟩,⟨⟨(R u12 Z462 12),Z4037,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1496,Z2205,(R u57 Z3118 57)⟩,⟨⟨Z741,Z4103,Z741,Z741⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2401,Z3372⟩,⟨⟨(R u116 (R u92 Z1030 92) 116),Z4167,(R u116 (R u92 Z1030 92) 116),(R u116 (R u92 Z1030 92) 116)⟩,Z1817,(R u116 Z2681 116),Z3661⟩⟩,⟨⟨⟨Z179,(R Z3978 u79 79),Z179,Z179⟩,(R u121 Z1271 121),Z2034,(R u116 Z2890 116)⟩,⟨⟨Z502,(R Z4054 u27 27),Z502,Z502⟩,Z1519,Z2260,Z3211⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3447⟩,⟨Z1076,(R u37 Z1874 37),(R u116 Z2698 116),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z270 u5 5),Z3983,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1294,Z2046,(R u57 Z2924 57)⟩,⟨⟨(R Z507 u76 76),(R Z4059 u27 27),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1527,Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z793,Z4124,Z793,Z793⟩,Z1726,Z2467,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3903,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R (R Z1931 u46 46) u166 166),Z2778⟩,⟨⟨Z365,Z4007,Z365,Z365⟩,Z1393,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z566 12),Z4075,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1550,(R u110 Z2368 110),Z3295⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4140,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1758,Z2551,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3950,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,(R u37 Z1972 37),Z2815⟩,⟨⟨(R u1 Z408 1),(R Z4026 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1455 21),(R u110 Z2161 110),(R u121 Z3037 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4091,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1586,Z2387,Z3322⟩,⟨⟨Z936,Z4156,Z936,Z936⟩,Z1788,(R u116 Z2627 116),Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3967 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,Z2021,Z2858⟩,⟨⟨(R u12 Z472 12),Z4042,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1506,Z2218,(R u121 Z3144 121)⟩,⟨⟨(R Z749 u143 143),Z4108,(R Z749 u143 143),(R Z749 u143 143)⟩,(R u92 Z1638 92),Z2408,Z3388⟩,⟨(R u21 Z1050 21),Z1831,(R u116 Z2686 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z287,Z3987,Z287,Z287⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2051,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z513 12),(R Z4063 u27 27),(R u12 Z513 12),(R u12 Z513 12)⟩,Z1533,(R u110 (R u101 Z2304 101) 110),Z3252⟩,⟨⟨Z797,Z4128,Z797,Z797⟩,Z1732,(R u110 Z2474 110),Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3909,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u110 (R u101 Z1936 101) 110),Z2795⟩,⟨⟨Z373,Z4013,Z373,Z373⟩,(R u92 Z1425 92),(R u121 Z2093 121),(R u121 Z2973 121)⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z4079,(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,Z1556,(R u110 Z2372 110),Z3299⟩,⟨⟨Z883,Z4144,Z883,Z883⟩,Z1762,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,(R u101 Z1986 101),Z2830⟩,⟨⟨(R u1 Z421 1),(R Z4030 u20 20),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1462 21),Z2188,(R u121 Z3041 121)⟩,⟨⟨Z699,Z4096,Z699,Z699⟩,(R Z1600 u79 79),Z2391,Z3327⟩,⟨⟨Z971,Z4160,Z971,Z971⟩,Z1800,(R u116 Z2674 116),Z3639⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z3971 u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,Z1230,Z2026,Z2869⟩,⟨⟨Z476,Z4046,Z476,Z476⟩,Z1512,Z2222,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z780,Z4112,Z780,Z780⟩,Z1659,Z2414,Z3425⟩,⟨(R u85 Z1060 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u116 Z2690 116),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u101 Z1896 101),Z2765⟩,⟨⟨Z306,Z3992,Z306,Z306⟩,(R u92 Z1326 92),Z2055,(R u121 Z2932 121)⟩,⟨⟨(R u12 Z521 12),Z4067,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1540,(R u110 Z2356 110),Z3260⟩,⟨⟨Z819,Z4132,Z819,Z819⟩,Z1749,Z2488,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3942,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R u101 Z1941 101),Z2802⟩,⟨⟨(R Z379 u136 136),(R (R Z4018 u20 20) u27 27),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u92 Z1435 92),(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4083,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,Z1563,(R u110 Z2376 110),Z3306⟩,⟨⟨(R Z904 u20 20),Z4148,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1771,(R u116 Z2583 116),Z3559⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1205 u20 20),(R u101 Z1997 101),Z2841⟩,⟨⟨Z455,(R Z4034 u27 27),Z455,Z455⟩,(R u85 Z1488 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨⟨Z730,Z4100,Z730,Z730⟩,Z1614,Z2398,Z3353⟩,⟨⟨Z984,Z4164,Z984,Z984⟩,Z1813,(R u116 Z2678 116),Z3645⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3975 u79 79),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1256 u27 27),Z2030,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z491,(R Z4051 u27 27),Z491,Z491⟩,Z1516,Z2254,(R u110 Z3192 110)⟩,⟨⟨(R u12 Z784 12),Z4116,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2430 u79 79),Z3443⟩,⟨(R u85 Z1066 85),(R u116 Z1860 116),(R u116 Z2695 116),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u37 Z1906 37),Z2770⟩,⟨⟨Z333,Z3998,Z333,Z333⟩,(R u92 Z1372 92),Z2059,(R u121 Z2938 121)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4071,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1545,(R u110 Z2362 110),Z3291⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1753,Z2537,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3946,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u37 Z1961 37),Z2811⟩,⟨⟨Z403,(R Z4022 u20 20),Z403,Z403⟩,(R u92 (R Z1446 u76 76) 92),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2998⟩,⟨⟨(R Z642 u5 5),Z4087,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1579 u27 27),Z2382,Z3317⟩,⟨⟨Z927,Z4152,Z927,Z927⟩,Z1782,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3963 u20 20) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,Z2011,Z2851⟩,⟨⟨(R u12 Z463 12),Z4038,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1500,Z2209,(R u121 Z3132 121)⟩,⟨⟨Z743,Z4104,Z743,Z743⟩,(R (R Z1630 u64 64) u160 160),Z2402,Z3373⟩,⟨(R u116 (R u92 Z1033 92) 116),Z1818,(R u116 Z2682 116),Z3663⟩⟩,⟨⟨⟨Z180,(R Z3979 u79 79),Z180,Z180⟩,(R u121 Z1274 121),Z2035,(R u116 Z2902 116)⟩,⟨⟨Z503,(R Z4055 u27 27),Z503,Z503⟩,Z1520,Z2261,Z3226⟩,⟨⟨(R u12 Z788 12),Z4120,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3469⟩,⟨(R u21 Z1077 21),(R u37 Z1875 37),(R u116 Z2699 116),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3816,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1083 21),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z272 u5 5),Z3984,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1296,Z2047,(R u57 Z2925 57)⟩,⟨⟨(R Z508 u76 76),(R Z4060 u27 27),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1529,(R u37 Z2287 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u12 Z794 12),Z4125,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1727,Z2471,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z2790⟩,⟨⟨Z366,Z4008,Z366,Z366⟩,(R u92 Z1421 92),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z567 12),Z4076,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1551,(R u110 Z2369 110),Z3296⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4141,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1759,Z2560,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,(R u37 Z1974 37),Z2823⟩,⟨⟨(R u1 Z411 1),(R Z4027 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1456 21),Z2167,(R u121 Z3038 121)⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,Z1588,Z2388,Z3323⟩,⟨⟨Z955,Z4157,Z955,Z955⟩,Z1791,(R u116 Z2630 116),Z3632⟩⟩,⟨⟨⟨Z139,(R Z3968 u79 79),Z139,Z139⟩,Z1226,Z2022,Z2859⟩,⟨⟨(R u12 Z473 12),Z4043,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1507,Z2219,Z3155⟩,⟨⟨Z777,Z4109,Z777,Z777⟩,(R u92 Z1639 92),Z2409,Z3417⟩,⟨(R u21 Z1052 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u116 Z2687 116),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z288,Z3988,Z288,Z288⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2052,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z516 12),(R Z4064 u27 27),(R u12 Z516 12),(R u12 Z516 12)⟩,Z1536,(R u110 (R u101 Z2310 101) 110),Z3257⟩,⟨⟨Z801,Z4129,Z801,Z801⟩,Z1734,(R u110 Z2475 110),Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),(R u101 Z1938 101),Z2796⟩,⟨⟨(R Z374 u136 136),Z4014,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u92 Z1427 92),(R u121 Z2096 121),(R u121 Z2975 121)⟩,⟨⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z4080,(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,Z1557,(R u110 Z2373 110),Z3300⟩,⟨⟨Z900,Z4145,Z900,Z900⟩,Z1763,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3551⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,(R u101 Z1987 101),Z2832⟩,⟨⟨(R Z429 u137 137),(R Z4031 u20 20),(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1470 u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨(R u110 Z706 110),Z4097,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1606,Z2392,Z3328⟩,⟨⟨Z980,Z4161,Z980,Z980⟩,Z1808,(R u116 Z2675 116),Z3641⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3972 u79 79),(R u12 Z152 12),(R u12 Z152 12)⟩,Z1235,Z2027,Z2875⟩,⟨⟨Z478,Z4048,Z478,Z478⟩,Z1513,Z2250,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z781,Z4113,Z781,Z781⟩,(R u37 (R u1 Z1666 1) 37),Z2416,Z3427⟩,⟨(R u85 Z1061 85),(R u116 Z1847 116),(R u116 Z2691 116),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1110 85),(R u101 Z1898 101),Z2766⟩,⟨⟨(R Z323 u5 5),Z3994,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1328 92),Z2056,(R u121 Z2933 121)⟩,⟨⟨(R Z538 u27 27),Z4068,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1541,(R u110 Z2358 110),Z3261⟩,⟨⟨Z823,Z4133,Z823,Z823⟩,Z1750,(R u57 Z2490 57),Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3943 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z1958,Z2803⟩,⟨⟨Z400,(R Z4019 u20 20),Z400,Z400⟩,(R u92 Z1438 92),(R u121 Z2109 121),(R u121 Z2980 121)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4084,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,Z1569,(R u110 Z2377 110),Z3310⟩,⟨⟨(R Z906 u20 20),Z4149,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1773,Z2592,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R u101 Z1998 101),Z2842⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,(R u85 Z1490 85),Z2198,(R u57 Z3112 57)⟩,⟨⟨Z731,Z4101,Z731,Z731⟩,Z1620,Z2399,Z3357⟩,⟨⟨Z985,Z4165,Z985,Z985⟩,Z1814,(R u116 Z2679 116),Z3649⟩⟩,⟨⟨⟨Z174,(R Z3976 u79 79),Z174,Z174⟩,(R u121 Z1265 121),Z2031,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z492,(R Z4052 u27 27),Z492,Z492⟩,Z1517,Z2255,Z3193⟩,⟨⟨Z785,Z4117,Z785,Z785⟩,(R u101 (R u65 Z1692 65) 101),Z2435,Z3445⟩,⟨(R u85 Z1068 85),Z1866,(R u116 Z2696 116),Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3900 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u37 Z1908 37),Z2771⟩,⟨⟨Z336,Z4000,Z336,Z336⟩,(R u92 Z1373 92),Z2064,(R u121 Z2939 121)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4072,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1546,(R u110 Z2365 110),Z3292⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4137,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1754,Z2541,Z3522⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,(R u85 Z1170 85),(R u37 Z1969 37),Z2812⟩,⟨⟨Z404,(R Z4023 u20 20),Z404,Z404⟩,Z1447,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨(R Z643 u5 5),Z4088,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1580,Z2383,Z3318⟩,⟨⟨Z929,Z4153,Z929,Z929⟩,Z1785,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3608⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3964 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,Z2016,Z2852⟩,⟨⟨Z469,Z4039,Z469,Z469⟩,Z1501,Z2211,(R u121 Z3137 121)⟩,⟨⟨(R Z745 u143 143),Z4105,(R Z745 u143 143),(R Z745 u143 143)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2404,Z3378⟩,⟨(R u116 (R u92 Z1035 92) 116),Z1819,(R u116 Z2683 116),Z3665⟩⟩,⟨⟨⟨Z186,(R Z3980 u79 79),Z186,Z186⟩,(R u121 Z1277 121),Z2042,(R u116 Z2903 116)⟩,⟨⟨Z504,(R Z4056 u27 27),Z504,Z504⟩,Z1521,Z2266,Z3227⟩,⟨⟨(R u12 Z789 12),Z4121,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3470⟩,⟨(R u21 Z1078 21),(R u37 Z1878 37),Z2700,Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
