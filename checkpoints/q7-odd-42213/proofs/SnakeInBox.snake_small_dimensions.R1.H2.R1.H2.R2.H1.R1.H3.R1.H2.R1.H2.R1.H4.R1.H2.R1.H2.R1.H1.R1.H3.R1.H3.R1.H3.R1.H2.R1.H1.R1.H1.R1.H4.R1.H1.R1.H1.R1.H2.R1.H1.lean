import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10201423896) (lf 155655) (lf 155655)) (lf 125905692598437) (lf 57729259986953) (lf 811059)) (node (node (lf 95118293082253) (lf 15436415078) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 6107603027) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 14227767368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 16980353229) (lf 3375425)) (node (lf 102815008792731) (lf 106115691372719) (lf 127558852591782) (lf 3211631))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 1794255) (lf 16712007896)) (node (node (lf 927837190414786694) (lf 15772057652) (lf 927837190414786694) (lf 927837190414786694)) (lf 1369121227842879504) (lf 1540282755446358086) (lf 3277079)) (node (node (lf 47832447049751) (lf 139652204838996) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311925) (lf 17114587351) (lf 3195211)) (node (lf 85835946946058649289785356) (lf 1581121) (lf 893035) (lf 3539321))) (node (node (node (lf 9597689991) (lf 125354929586206) (lf 9597689991) (lf 9597689991)) (lf 1044931881915941000) (lf 15906513101) (lf 14020088513050138345532)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 14564384921) (lf 3227941)) (node (node (lf 100615985488007) (lf 136354877866086) (lf 100615985488007) (lf 100615985488007)) (lf 139101174472885) (lf 14899970264) (lf 3473751)) (node (lf 52228882915351) (lf 811075) (lf 15906480301) (lf 3211649))) (node (node (node (lf 40133852209157) (lf 15301640227) (lf 40133852209157) (lf 40133852209157)) (lf 3020201997) (lf 14966972615) (lf 8523849849)) (node (node (lf 46732801122309) (lf 14228676692) (lf 46732801122309) (lf 46732801122309)) (lf 12685058197) (lf 1810525) (lf 3277107)) (node (lf 1261025489527668744) (lf 35738356211759) (lf 1062977070777794724) (lf 3342691)) (node (lf 35736342749201) (lf 1630279) (lf 16040960177) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 12101532526851584983048) (lf 2040037)) (node (node (lf 112710479093893) (lf 16912810108) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 1744981) (lf 3178761)) (node (node (lf 17044108140563) (lf 876616) (lf 17044108140563) (lf 17044108140563)) (lf 4228341787) (lf 9298154428528259072156) (lf 3178821)) (node (lf 120409073901723) (lf 140200686117039) (lf 57731273498697) (lf 3342703))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 1053962173398220994) (lf 8523833435)) (node (node (lf 26939175837705) (lf 105565330604086) (lf 26939175837705) (lf 26939175837705)) (lf 106114751783057) (lf 12617996332616565440534) (lf 3490073)) (node (node (lf 87421443301523) (lf 15772336214) (lf 87421443301523) (lf 87421443301523)) (lf 33538661785629) (lf 17114587295) (lf 3342667)) (node (lf 103914386186389) (lf 11806208975238779502624) (lf 1941739) (lf 3309947))) (node (node (node (lf 11208351879) (lf 136350046027806) (lf 11208351879) (lf 11208351879)) (lf 483363) (lf 14832738445) (lf 8523833439)) (node (node (lf 29138736029715) (lf 116561118134336) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 16711884953) (lf 3227943)) (node (node (lf 6715326495144419672198) (lf 16644923512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996946589) (lf 6913040483) (lf 3244381)) (node (lf 86441664369572064459407374) (lf 46734412161093) (lf 69826438291503) (lf 11275468816))) (node (node (node (lf 92918464454791) (lf 16643981347) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 8781650092566125265038) (lf 211114689265728)) (node (node (lf 99516071190675) (lf 15302418532) (lf 99516071190675) (lf 99516071190675)) (lf 34638307581975) (lf 68725718556749) (lf 3473717)) (node (lf 84122707067016) (lf 69823350956079) (lf 61029808365607) (lf 3457381)) (node (lf 35736342700049) (lf 47833655336967) (lf 15906709713) (lf 10200834072)))) (node (node (node (node (lf 106662426886276) (lf 98966515908636) (lf 106662426886276) (lf 106662426886276)) (lf 1368103) (lf 745549) (lf 2072789)) (node (node (lf 17043571204103) (lf 12080144436) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 12544200348022960848916) (lf 3244301)) (node (node (lf 30238650343447) (lf 17046683720) (lf 30238650343447) (lf 30238650343447)) (lf 12819325083) (lf 69825364418639) (lf 3211591)) (node (lf 981886983818403986) (lf 140200551866527) (lf 128108608659625) (lf 3506547))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 128104984289447) (lf 7315529805) (lf 8389615709)) (node (node (lf 936845489248256136) (lf 116560447045686) (lf 936845489248256136) (lf 936845489248256136)) (lf 97318390276241) (lf 122609976533143) (lf 3326235)) (node (node (lf 100615985504407) (lf 126459138850916) (lf 100615985504407) (lf 100615985504407)) (lf 95509714830349899919622172) (lf 140202699579599) (lf 3391829)) (node (lf 990878240020267148) (lf 12953567420) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 5436465223) (lf 8523604031)) (node (node (lf 15944596496389) (lf 12885778496) (lf 15944596496389) (lf 15944596496389)) (lf 33538661834789) (lf 8255152219) (lf 3162411)) (node (node (lf 7896026205551489900678) (lf 17047576702) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9298023808194401697964) (lf 59930162520101) (lf 3277151)) (node (lf 999886538786652302) (lf 55530236715013) (lf 16040911055) (lf 9664225296))) (node (node (node (lf 92919001391241) (lf 12215189558) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 1712335) (lf 3195139)) (node (node (lf 99516339658901) (lf 1925187) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036613654) (lf 14832853205) (lf 3408183)) (node (lf 1269787) (lf 34638307647519) (lf 13208337187768711561254) (lf 3408231)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1071986469257216176) (lf 105563317338136)))) (node (node (node (node (lf 4630585349) (lf 13087506460) (lf 4630585349) (lf 4630585349)) (lf 10847144907794593103878) (lf 1679555) (lf 1745077)) (node (node (lf 96217938927759) (lf 117659824472116) (lf 96217938927759) (lf 96217938927759)) (lf 16040452239) (lf 1531274456545656852) (lf 3178773)) (node (node (lf 47832447000599) (lf 14227955796) (lf 47832447000599) (lf 47832447000599)) (lf 33539064504349) (lf 14967070935) (lf 3408201)) (node (lf 51129237069845) (lf 140200551768223) (lf 16712016101) (lf 3408249))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957412) (lf 7315496973) (lf 8389501021)) (node (node (lf 3422724115) (lf 12214689846) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 118761685827734) (lf 3440927)) (node (node (lf 118209782161559) (lf 138553766936676) (lf 118209782161559) (lf 118209782161559)) (lf 103916399665309) (lf 14967054545) (lf 3539285)) (node (lf 1302559) (lf 1597507) (lf 15906676941) (lf 3383707))) (node (node (node (lf 40133315338247) (lf 1597475) (lf 40133315338247) (lf 40133315338247)) (lf 1417261) (lf 7449862223) (lf 17114710206)) (node (node (lf 46730922074117) (lf 139650862661696) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136125460) (lf 14967087323) (lf 3309867)) (node (lf 10330320810210796666888) (lf 1564735) (lf 13134568226422340206660) (lf 3514795)) (node (lf 18144022470673) (lf 97926681079912863791333380) (lf 140203773452495) (lf 117657408552976))) (node (node (node (lf 1155085) (lf 1376328) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 14027432081) (lf 3293443)) (node (node (lf 117110136316053) (lf 16912449603) (lf 117110136316053) (lf 117110136316053)) (lf 12752183462) (lf 139103053766813) (lf 3178813)) (node (lf 10404369013426501156891) (lf 96114251527134608856825886) (lf 131407143297191) (lf 3178861)) (node (lf 10773132750418740527108) (lf 963883583311200390) (lf 1007715) (lf 116558433779736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771828248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 57729259970569) (lf 679987)) (node (node (lf 112710479126669) (lf 1376363) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 5704933395) (lf 3547567)) (node (node (lf 7822230220957885309074) (lf 14362001480) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4228358203) (lf 14832738461) (lf 3506497)) (node (lf 120407194837147) (lf 106115691372703) (lf 1071984270166769830) (lf 3244399))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 1925327) (lf 8523849851)) (node (node (lf 927837191354310790) (lf 136351522422836) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783081) (lf 1540282755446358038) (lf 3375385)) (node (node (lf 47832446984199) (lf 125358687682646) (lf 47832446984199) (lf 47832446984199)) (lf 35738221912093) (lf 14967038111) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 35738356260897) (lf 909419) (lf 3187075))) (node (node (node (lf 10134560903) (lf 126454441230366) (lf 10134560903) (lf 10134560903)) (lf 385059) (lf 14832738501) (lf 139104060407996)) (node (node (lf 84672462880915) (lf 12885450816) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 136903762043033) (lf 3309861)) (node (node (lf 118208171532423) (lf 138553901154406) (lf 118208171532423) (lf 118208171532423)) (lf 106115557073053) (lf 14899970256) (lf 3490135)) (node (lf 86440483642843358226989070) (lf 1614019) (lf 9298226494919463764140) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 15435874339) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 16040714439) (lf 8523849793)) (node (node (lf 83417800140907063963435012) (lf 14362001475) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241058964) (lf 68725718605909) (lf 3375413)) (node (lf 84122774184073) (lf 35738356211743) (lf 1892455) (lf 3375461)) (node (lf 18143888220177) (lf 47834058006599) (lf 16040927441) (lf 139647641436176)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (lf 125905692565637) (lf 12101532530700077023240) (lf 2040021)) (node (node (lf 112711552966797) (lf 17047027838) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 51132995625029) (lf 3211529)) (node (node (lf 30238247673875) (lf 1925192) (lf 30238247673875) (lf 30238247673875)) (lf 8254906427) (lf 1826911) (lf 3227973)) (node (lf 837756402579759250) (lf 140200686117023) (lf 66527500755017) (lf 3482023))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652230) (lf 1679437) (lf 114248139091603012690067514)) (node (node (lf 792713258540826760) (lf 12214362166) (lf 792713258540826760) (lf 792713258540826760)) (lf 12953460911) (lf 122610110881991) (lf 3522841)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 68723570810925) (lf 140202699612375) (lf 3539277)) (node (lf 121506572230805) (lf 106115691421873) (lf 1958123) (lf 3342715))) (node (node (node (lf 13355835527) (lf 138549069316126) (lf 13355835527) (lf 13355835527)) (lf 876603) (lf 15906480269) (lf 8523833407)) (node (node (lf 46730922074131) (lf 117660629778496) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 1117012018962530456) (lf 3260711)) (node (node (lf 7895918115861830975622) (lf 16912449643) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3277149)) (node (lf 87421577519247) (lf 55530505183301) (lf 13503516619794991923246) (lf 98965710602256))) (node (node (node (lf 92919001325703) (lf 16912449571) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 1712209) (lf 211114689232960)) (node (node (lf 117108257235091) (lf 15435874371) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036711974) (lf 51132995575837) (lf 3506485)) (node (lf 118757524684948) (lf 69823350956063) (lf 56631493189671) (lf 3506533)) (node (lf 303139) (lf 56629748359175) (lf 15906513073) (lf 11275534360)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 745551) (lf 2072757)) (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 1531274456545771540) (lf 3391763)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 104466222637210) (lf 52232641437727) (lf 3227975)) (node (lf 981886983952621714) (lf 105015642808479) (lf 16712016103) (lf 3539315))) (node (node (node (lf 1543577607) (lf 100066161770526) (lf 1543577607) (lf 1543577607)) (lf 128104447402121) (lf 6241755205) (lf 8389615677)) (node (node (lf 936845489248239752) (lf 117659958689846) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879686313) (lf 122060287959238) (lf 3440925)) (node (node (lf 118208171548823) (lf 15301697636) (lf 118208171548823) (lf 118208171548823)) (lf 106115557187765) (lf 140202699579551) (lf 3424597)) (node (lf 990895282651873428) (lf 106115624304816) (lf 13429720636300764741676) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 12214255651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 6376005711) (lf 14093884496544365527102)) (node (node (lf 29139004497941) (lf 15772155968) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 6241869851) (lf 3195179)) (node (node (lf 7896026205551422750854) (lf 138555109113976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9298023808194401697948) (lf 55531981545509) (lf 3293535)) (node (lf 999903581552459926) (lf 55531042086981) (lf 16040911023) (lf 13087408144))) (node (node (node (lf 684626317392527492) (lf 12886278208) (lf 684626317392527492) (lf 684626317392527492)) (lf 11611185293) (lf 14027448465) (lf 3227907)) (node (node (lf 117108525703317) (lf 1597547) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579116744491030) (lf 16980353243) (lf 3473719)) (node (lf 17044376608787) (lf 69823216672815) (lf 13208364209916567142438) (lf 3457383)) (node (lf 1351717) (lf 127008023109831) (lf 130857723101360) (lf 10201096216)))) (node (node (node (node (lf 2483200005) (lf 10469572636) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 1794253) (lf 1135043460841767092)) (node (node (lf 113810124972175) (lf 125356405981236) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 990910679573102740) (lf 3195157)) (node (node (lf 47830836371475) (lf 15772319828) (lf 47830836371475) (lf 47830836371475)) (lf 68723570860085) (lf 17114587355) (lf 3457353)) (node (lf 51131384569883) (lf 7084410014100092207262) (lf 15638241449) (lf 3449251))) (node (node (node (lf 4764917767) (lf 10603790366) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 100344827939109294114897932) (lf 8389500989)) (node (node (lf 82814444134824463330082835) (lf 15772074038) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 122060220711062) (lf 3490079)) (node (node (lf 100615985488019) (lf 139653278580836) (lf 100615985488019) (lf 100615985488019)) (lf 139100906021021) (lf 14832836817) (lf 3359063)) (node (lf 18144022454295) (lf 565315) (lf 15906676909) (lf 3506559))) (node (node (node (lf 40133852209159) (lf 589859) (lf 40133852209159) (lf 40133852209159)) (lf 3288703013) (lf 14027448519) (lf 17114579134)) (node (node (lf 46732801155093) (lf 589891) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 14832853147) (lf 3326251)) (node (lf 1261025489527685140) (lf 35738356244535) (lf 13134568226422340206628) (lf 3162467)) (node (lf 35736342749213) (lf 954875284410613892) (lf 140203773452463) (lf 126453501706256))) (node (node (node (lf 42333143965709) (lf 14228455508) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 14027432081) (lf 3326211)) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (lf 12752183446) (lf 14832804045) (lf 3277117)) (node (lf 10404369013426366930962) (lf 106115691405495) (lf 130857454854342) (lf 3195245)) (node (lf 10773348923200854310916) (lf 1035941177349128326) (lf 1007699) (lf 117657945423896))))) (node (node (node (node (node (lf 1106053) (lf 136349643374616) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 12101532530700077023300) (lf 1666398938913718322)) (node (node (lf 112711552868493) (lf 1925288) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 6107619411) (lf 3358983)) (node (node (lf 7822230220957683957892) (lf 15301640264) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094124083) (lf 16980353181) (lf 3522881)) (node (lf 120407060603027) (lf 140200686117047) (lf 1908841) (lf 3285391))) (node (node (node (lf 11074084997) (lf 15771861020) (lf 11074084997) (lf 11074084997)) (lf 127005875298439) (lf 1794243) (lf 8389615707)) (node (node (lf 9346855575561) (lf 138550545711156) (lf 9346855575561) (lf 9346855575561)) (lf 97318524493969) (lf 1540278906820018198) (lf 3408153)) (node (node (lf 84022336846697872777953286) (lf 126458199326806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723839311917) (lf 17114587343) (lf 3260747)) (node (lf 85837127663780156267462668) (lf 4362592289) (lf 876643) (lf 3219847))) (node (node (node (lf 11208302727) (lf 10604077086) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 13758931085) (lf 2089087)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 16711885013) (lf 3162407)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (lf 139101174472877) (lf 14899937488) (lf 3539287)) (node (lf 86441664369572614550798358) (lf 1630403) (lf 1957999) (lf 85771570872336))) (node (node (node (lf 9739988966106397196292) (lf 876579) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315365933) (lf 16040845519) (lf 8523817025)) (node (node (lf 83418980840616371454885892) (lf 14362894422) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1499191) (lf 51133398294557) (lf 3391797)) (node (lf 119307280507017) (lf 69823350956087) (lf 61029942616163) (lf 3391845)) (node (lf 35736342732825) (lf 56630151028807) (lf 16040927409) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 10469269532) (lf 1597575) (lf 1597575)) (lf 1026915284316102788) (lf 12101532530700077006856) (lf 2039989)) (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 51132995510293) (lf 3227913)) (node (node (lf 47830433718291) (lf 16643981384) (lf 47830433718291) (lf 47830433718291)) (lf 12819341499) (lf 69825364451415) (lf 3260741)) (node (lf 981871590655615122) (lf 105015911309471) (lf 66527500738633) (lf 3359091))) (node (node (node (lf 11074183301) (lf 10603487262) (lf 11074183301) (lf 11074183301)) (lf 97318121824421) (lf 5436448837) (lf 2072701)) (node (node (lf 936828446616682632) (lf 13087719478) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879702673) (lf 122610110881943) (lf 3244315)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 68723570810909) (lf 122610245099679) (lf 3178833)) (node (lf 121508719730843) (lf 106115624304816) (lf 1941613) (lf 3391869))) (node (node (node (lf 11208417415) (lf 139648580960286) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 8523735135)) (node (node (lf 46731190509587) (lf 125357211287616) (lf 46731190509587) (lf 46731190509587)) (lf 92484965266054652776169490) (lf 1794139) (lf 3309863)) (node (node (lf 7896026205551489900690) (lf 16913358972) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 139100905906333) (lf 1876069) (lf 3342685)) (node (lf 105014032031895) (lf 55531042054213) (lf 13503584176538449985582) (lf 100065222246416))) (node (node (node (lf 84122371432581) (lf 17046683683) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 44535523123217) (lf 3162371)) (node (node (lf 99516339626131) (lf 15436636262) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036711958) (lf 68725718556701) (lf 3522869)) (node (lf 118757524684936) (lf 34638576148511) (lf 13208364209916567371846) (lf 3539301)) (node (lf 319523) (lf 56630687948871) (lf 130857723298000) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 12175328519692063703106) (lf 1876181)) (node (node (lf 43433863667727) (lf 12080185396) (lf 43433863667727) (lf 43433863667727)) (lf 12819226767) (lf 1531270608053633044) (lf 3490067)) (node (node (lf 30238247673863) (lf 125358553464916) (lf 30238247673863) (lf 30238247673863)) (lf 1548349) (lf 69825364418591) (lf 3342663)) (node (lf 1286173) (lf 140200551833775) (lf 15638257833) (lf 3252619))) (node (node (node (lf 2617319431) (lf 105563719991326) (lf 2617319431) (lf 2617319431)) (lf 97318121808009) (lf 7315497029) (lf 68727732019293)) (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 999917878962077846) (lf 3490077)) (node (node (lf 100615582834823) (lf 15772450916) (lf 100615582834823) (lf 100615582834823)) (lf 106115557187741) (lf 140202699514015) (lf 3473749)) (node (lf 990895282651873420) (lf 12953567408) (lf 13429788191944845393964) (lf 3539325))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 7449747535) (lf 140203773386943)) (node (node (lf 46731190542357) (lf 136352327729216) (lf 46731190542357) (lf 46731190542357)) (lf 33538661720085) (lf 6376087635) (lf 3244331)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 9298010295745849426076) (lf 57731139018789) (lf 3318163)) (node (lf 999903581552427150) (lf 46734412128261) (lf 17114718415) (lf 9664266256))) (node (node (node (lf 756683911430455428) (lf 1376323) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218149) (lf 14027448465) (lf 3252619)) (node (node (lf 99516071190661) (lf 16643981379) (lf 99516071190661) (lf 99516071190661)) (lf 105015642742935) (lf 14832853149) (lf 3506487)) (node (lf 32437673631771) (lf 69823216672799) (lf 131407277777095) (lf 3506535)) (node (lf 55528894341157) (lf 127008023044231) (lf 130857454665904) (lf 13087473688)))) (node (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 1925325) (lf 2039929)) (node (node (lf 113810124955783) (lf 126455917625396) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622097) (lf 1761367) (lf 3277077)) (node (node (lf 47832446984211) (lf 136353669906516) (lf 47832446984211) (lf 47832446984211)) (lf 35738221977645) (lf 14967070879) (lf 3490121)) (node (lf 51129505521685) (lf 9371810785588751483038) (lf 16712016041) (lf 3473785))) (node (node (node (lf 4765048839) (lf 116558836432926) (lf 4765048839) (lf 4765048839)) (lf 1044928033423917192) (lf 14027432133) (lf 8389369917)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (lf 12953460905) (lf 14564384981) (lf 3522847)) (node (node (lf 118208171532435) (lf 15435915366) (lf 118208171532435) (lf 118208171532435)) (lf 106115557138605) (lf 122060556402896) (lf 3408215)) (node (lf 34636831121435) (lf 581699) (lf 16980484301) (lf 3539327))) (node (node (node (lf 13745036271621) (lf 14227767331) (lf 13745036271621) (lf 13745036271621)) (lf 7315267629) (lf 14966989007) (lf 140203706269886)) (node (node (lf 46731190509573) (lf 1597512) (lf 46731190509573) (lf 46731190509573)) (lf 11363464594523139899412) (lf 14967070875) (lf 3211569)) (node (lf 1261021641035644936) (lf 35738356244511) (lf 13134550210374361710628) (lf 3228003)) (node (lf 18144022437905) (lf 1026932878448541828) (lf 9372022478413690945710) (lf 15771762704))) (node (node (node (lf 9887797121270329483268) (lf 14362673238) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 1712273) (lf 3350935)) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (lf 12282282134) (lf 16980353237) (lf 3277119)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 130857454854310) (lf 3309933)) (node (lf 99517413531813) (lf 1035945575395639430) (lf 1007667) (lf 125354526933016))))) (node (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 12101424440460528091144) (lf 2072825)) (node (node (lf 95118293049477) (lf 16644374648) (lf 95118293049477) (lf 95118293049477)) (lf 7449468943) (lf 5839151123) (lf 3383707)) (node (node (lf 1237015) (lf 15435874376) (lf 1237015) (lf 1237015)) (lf 8254890043) (lf 139103053652125) (lf 3547567)) (node (lf 120409073885339) (lf 106115691307167) (lf 66527500755045) (lf 3309935))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (lf 819750800968704134) (lf 1925339) (lf 8389615675)) (node (node (lf 26939175854089) (lf 139650057355316) (lf 26939175854089) (lf 26939175854089)) (lf 11879702697) (lf 1540282755446259734) (lf 3473689)) (node (node (lf 84023517438318590189256710) (lf 14362173526) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311901) (lf 14966972575) (lf 3293515)) (node (lf 85837127663781805736230924) (lf 4362575905) (lf 1007723) (lf 3277179))) (node (node (node (lf 13355786375) (lf 15771877406) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 15906611405) (lf 8523833455)) (node (node (lf 15944596496403) (lf 12885491776) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 14564368537) (lf 3211559)) (node (node (lf 118209782145159) (lf 16643981419) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472861) (lf 14765719760) (lf 3178845)) (node (lf 86441664369572614550765582) (lf 1613893) (lf 69826438291535) (lf 86871082516496))) (node (node (node (lf 9740205138888510980100) (lf 1925155) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7315234829) (lf 16040714383) (lf 8389599297)) (node (node (lf 86321931657363) (lf 15301640259) (lf 86321931657363) (lf 86321931657363)) (lf 34638307680295) (lf 68725718605853) (lf 3424565)) (node (lf 119307280490633) (lf 35738356146207) (lf 57731273252903) (lf 3424613)) (node (lf 35736342732817) (lf 56630687899719) (lf 16040730801) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 11275567132) (lf 1597587) (lf 1597587)) (lf 1026919682631049348) (lf 647245) (lf 2072805)) (node (node (lf 1171471) (lf 105565196386356) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 1531274456545771588) (lf 3326217)) (node (node (lf 17044108140551) (lf 16912449608) (lf 17044108140551) (lf 17044108140551)) (lf 12685107355) (lf 52232909938719) (lf 3342661)) (node (lf 981886983952629915) (lf 140200551866551) (lf 15638257893) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 11275583518) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 6241787981) (lf 8389615725)) (node (node (lf 936845489248256140) (lf 12214403126) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751766697) (lf 119311441649815) (lf 3277083)) (node (node (lf 87421443301511) (lf 139652339056726) (lf 87421443301511) (lf 87421443301511)) (lf 95507501207548606221221916) (lf 140202699612319) (lf 3375445)) (node (lf 846763051944411276) (lf 106115624304816) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1376291) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 1695823) (lf 8523735103)) (node (node (lf 46732801122323) (lf 126456722931776) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 6376104027) (lf 3326247)) (node (node (lf 7896026202252887867526) (lf 17046683755) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7084401006900703232156) (lf 57731139264549) (lf 3211615)) (node (lf 122608365592731) (lf 46734143692805) (lf 17114718439) (lf 105562780467216))) (node (node (node (lf 92919001325701) (lf 12080971828) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 1513254010252525584) (lf 3187075)) (node (node (lf 86321931657349) (lf 876611) (lf 86321931657349) (lf 86321931657349)) (lf 1396146124410372118) (lf 12839492372788972978204) (lf 3359031)) (node (lf 118757524668552) (lf 69823216705591) (lf 13208364209916567371814) (lf 3359079)) (node (lf 417827) (lf 56630687883271) (lf 130857723297968) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (lf 10846928735012479320070) (lf 1695949) (lf 1876149)) (node (node (lf 87420906365063) (lf 116560312827956) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 12544200348022960848916) (lf 3522835)) (node (node (lf 47830433718279) (lf 126458065109076) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026805) (lf 12913288357382577569822) (lf 3375433)) (node (lf 51129505521691) (lf 140200551833759) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 792726454291169416) (lf 7315628109) (lf 68727731888189)) (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (lf 12953460909) (lf 122060287959190) (lf 3522845)) (node (node (lf 118207768879239) (lf 136354743648356) (lf 118207768879239) (lf 118207768879239)) (lf 139101174472891) (lf 14967087321) (lf 3490133)) (node (lf 990895282651824268) (lf 12953551024) (lf 16980484325) (lf 3359103))) (node (node (node (lf 13745036271623) (lf 548899) (lf 13745036271623) (lf 13745036271623)) (lf 128655344124076) (lf 6375989319) (lf 17114710238)) (node (node (lf 29138736029701) (lf 138551351017536) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125476) (lf 8255168603) (lf 3260715)) (node (node (lf 18143619768329) (lf 139654889193596) (lf 18143619768329) (lf 18143619768329)) (lf 9298023808193998979228) (lf 59930162274341) (lf 3342687)) (node (lf 18144022470681) (lf 55531042021381) (lf 17114718383) (lf 116557896908816))) (node (node (node (lf 756688309476966532) (lf 1597608) (lf 756688309476966532) (lf 756688309476966532)) (lf 12684992653) (lf 1712333) (lf 3260675)) (node (node (lf 117108257235077) (lf 16644595832) (lf 117108257235077) (lf 117108257235077)) (lf 104465886920854) (lf 121510733455517) (lf 3522871)) (node (lf 50029859676187) (lf 69823216607263) (lf 128108608413863) (lf 3539303)) (node (lf 55528894275589) (lf 1035945575865442498) (lf 129757943038128) (lf 10201137176)))) (node (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 1695939) (lf 25233924200)) (node (node (lf 783713206245908614) (lf 12080472116) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416605713) (lf 52232641372183) (lf 3211543)) (node (node (lf 47830836371463) (lf 138552693194836) (lf 47830836371463) (lf 47830836371463)) (lf 35738221977629) (lf 14967038159) (lf 3162443)) (node (lf 51131384602653) (lf 9371806279240076607646) (lf 1925227) (lf 3506553))) (node (node (node (lf 79187223900077411688054791) (lf 117658348077086) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1044931881915957384) (lf 14832771277) (lf 68726792364093)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 11879653521) (lf 16711885015) (lf 3178789)) (node (node (lf 118209782145171) (lf 15772467302) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138589) (lf 122060556402896) (lf 3424599)) (node (lf 52231030448159) (lf 680003) (lf 16980484269) (lf 3178881))) (node (node (node (lf 40133315338245) (lf 14362001443) (lf 40133315338245) (lf 40133315338245)) (lf 4094009381) (lf 16040730831) (lf 140203706269886)) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 122060556427418) (lf 3309873)) (node (lf 1261025489527685128) (lf 69823350956091) (lf 13134568226422339960868) (lf 3309923)) (node (lf 35736342749209) (lf 1026937276495052932) (lf 16040960209) (lf 136349106503696))) (node (node (node (lf 86321394720901) (lf 15302197348) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 5839167571) (lf 3416479)) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 104465886920854) (lf 14832803997) (lf 3350935)) (node (lf 87421711769747) (lf 140200686117051) (lf 1071984270166769830) (lf 3162479)) (node (lf 95119098552453) (lf 40136939708425) (lf 811091) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb8a315c5a70c55 0x82607d82090692 0x256607d820305c5 0x6ba4adc47f0945) (w 0x95a4aec27104e6 0x1d924afc37f0712 0x1cec25349618f5e 0x258e0af86a30d0e)) (q (w 0xb0c4b2c0db05b1 0x25a629884b292cf 0x1c5c4b5c7b90e75 0x25be3dc86ee92db) (w 0x25ce17689718d46 0x25d606d82c302b6 0xbfa3d6c7af0f59 0x95c1ca86590526))) (q (q (w 0x25de321833b069a 0x19b433786bf03f5 0xa6405049798006 0x25f608c815a92f7) (w 0x6c40db830f0325 0x26064b586a292ff 0x260e031815f0946 0xbb24c2c6030945)) (q (w 0x262609089878586 0x1eda4c5c47f0925 0x48425247b78f72 0xb624c7c47f131b) (w 0x180c18f899181a6 0x1b2e3c286ca9327 0x265645285b71135 0x265e306861312a5)))) (q (q (q (w 0xdf61be838704ad 0x24321c3c5490ad9 0x1cba4ccc7f70992 0x12444cdc73b0f72) (w 0x21ea248c47f0942 0x266c24a499d898e 0x268623f84a1133f 0x1e36343878d0c09)) (q (w 0x95a4d1c5290a81 0x1e6c37349a58732 0x269e26089028dcf 0x26a63b9878b0e81) (w 0xbac4d5c96f0dc5 0x26be2ff855c935b 0x1cc24d8c39705f5 0x26c445449b38f5e))) (q (q (w 0x1e6c39949b591b2 0x69c24b86b3136f 0x26ee29184b69373 0x95a34fc69f0249) (w 0xaf41db49bd855e 0x270616182da937f 0x18344e1c6071149 0x228c07c891c938b)) (q (w 0x27262db8642938f 0x2472340c6810d69 0x1c9a35ac6070c22 0x93420a86d90eaa) (w 0x273630388a29397 0xeba4e7c21f05f9 0x7f417149d1857a 0x16dc2eb85ee93a7))))) (q (q (q (q (w 0x275e1c583b493ab 0x1b6e126867d0db5 0x1e624d6c9ad1381 0x26b24ecc6e50f5e) (w 0xe2c0ea49ad8586 0x14e10f805293b7 0x1b924eec26904ad 0x23dc00849df8f5e)) (q (w 0x27862de864291ef 0x1d6437545078a0e 0xb6c4f2c73713c7 0x1cd24f3c2c3092a) (w 0x12544f4c7690f16 0x8842c149eb8aba 0x27be1c7825693db 0x90239bc7590e6d))) (q (q (w 0x190a4f8c205057a 0x26cc3cc49f38b5a 0x95a4fbc49513eb 0x148c25a49f984de) (w 0x27f63dc876e93f7 0x140429e49ff8ec6 0x280e2db85ee9403 0x932502c6030929)) (q (w 0x14a42a246d98db2 0xc34147839e940f 0x1a1c3b7856c9413 0x283615e83b49417) (w 0x1bc24edc52913b5 0xb0c37282ed0cfe 0x20e40084a0f9382 0x4d409580109073)))) (q (q (q (w 0xeda508c8ff1182 0x1b9c3d84a13868e 0x28563cd87b08dcf 0x5ba50bc36505d5) (w 0x1a0c3a24a1981de 0xb6250dc6f70952 0x1e543394a1d8c06 0x288600186d5143f)) (q (w 0x10540018a1f0e45 0x288e16182d6943f 0x1c62512c7950e45 0x1014513c7310f5e) (w 0x60c27c84de9453 0x28b616182ea9457 0x28be19d834d04ad 0x156233dc67d0cf5))) (q (q (w 0x1d94247867d8bfe 0x1d0a3b2c67f0e62 0x28ce37a8a318eb2 0x231a51ac37b0761) (w 0xeca51bc8cd079a 0x11fc2504a39862a 0x116c2e084289477 0x28f61e285f50bde)) (q (w 0x28fe2fa826f0bd9 0x290631084ab0cad 0x170a521ca33094d 0xbba522c5ed147e) (w 0xb0c2538a479466 0x1d6438e4a498232 0x1aae34186aa8e3b 0xedc1da834306f9)))))) (q (q (q (q (q (w 0x29361e6848e9497 0x1ec2527c0d51021 0x19cc00147b1936e 0x1a940b046738cea) (w 0xa3c14483ae8ceb 0xb6c3018492936f 0x294e23585ec94a3 0x17bc2fa84410b85)) (q (w 0x295e0c081d294ab 0x296644a83cd1135 0x296e45a83cd115d 0x95a37bc6830ded) (w 0x36c4e04a5d843a 0x1a0e34186ec94bf 0x1bb61eb83cf1209 0x1022510ca210499))) (q (q (w 0x1b541264a6182ae 0x1c8e39184148dab 0x95a531c33304ad 0x205419cc3490672) (w 0x18344534a6591a6 0x29a60c184de94cf 0x1540b04a6b8a5e 0x1b943d786a494db)) (q (w 0x29be4b087188dcb 0x25d2538c0db05b5 0x1c6a539c11106ea 0x29d6353871b8f16) (w 0x1252527c0db149d 0x18c3e44a77944e 0x29ee08882f094f3 0xa53ec9b30d49)))) (q (q (q (w 0x29ea336c66f0cda 0x1cc4249466f86ea 0x25ac371467f8cfe 0x29fe4c084a494f7) (w 0x2a0623f811912fa 0xb0c523ca470949 0xe1432c4a838232 0x2a1e53e815a950b)) (q (w 0x29f42494a898926 0x7ac0f78a709517 0x2a3e1108872951b 0xbc2548c2211115) (w 0x44c4194a9386c6 0x2a5e1e38406952b 0x58254cc6030949 0x1bbc1774a9b81ae))) (q (q (w 0x278c16c46878d0e 0x29d40af46ef8d52 0x29d6089883a93c7 0x30a54ec2b9015d) (w 0xe4432f4a9f82fe 0x2a3e54788a88cbf 0x124a550c7b90e2d 0x1540b44aa3818a)) (q (w 0x2ae14880aa954b 0x1292553c2910141 0x298a554c2f31466 0x9441ab4a63867a) (w 0x1324310435386a6 0x2a0e23f8a8286af 0xfe2555c9ab05b1 0xf14520865708c2))))) (q (q (q (q (w 0x15e62bc857700a2 0x13144978a831241 0x299c1f08621097e 0x15e410888091182) (w 0x15e4548857706ae 0x14fe22d853e8aef 0x17ba2bcc7b90ec5 0x28a520c5f50882)) (q (w 0x17e43294a678522 0x14542534a838ada 0x17fc2b64a9187ce 0xaa45314aad894a) (w 0x204a557c3b50762 0x13b44c54ab181aa 0x257a55ac0d51567 0x2ade1d883b7056a))) (q (q (w 0x56255cc4ed0925 0x9441ce4abb94fa 0x140a5439d849e 0x1c642064abd800e) (w 0x289e513840c957f 0x12ca50aca150ecd 0x14642594ac18a3e 0x2b1609f88f69587)) (q (w 0x2b1e1db826905c5 0xe14564c5210cb5 0x2b3628a89549597 0x2b3e4ad899b0925) (w 0x2b461a0894d14c5 0x13b43dc872f0925 0x11fc4ad8a4f0e76 0x2b4e408860b112e)))) (q (q (q (w 0xcd619a834304ad 0x64a56ac5290cb5 0x2b5e0d781b709ea 0x56256cc3b704da) (w 0x28dc24a4a8b9516 0x44c4da883495b7 0x1ebc3b849b5820e 0x13c02882fc95bb)) (q (w 0x2b860f982e295bf 0x272a571ca6f0811 0x15c22e4c5c70b92 0x25b42044ae58bfe) (w 0x2b9e147822892db 0x2b9a574c04502d9 0x12e417e82fb15be 0x2ba41144ae78272))) (q (q (w 0x2bae17e82fb051e 0xf9c4c5899b0949 0x1dd42b8498b88fe 0x1d0e3a186010eb2) (w 0xed41db83810669 0x95c19a8a3495db 0x28d657682b70556 0x1d0e25287431551)) (q (w 0x125c3d8c7b10c81 0x1d9e3cd87669553 0x68a4f4c9e90ab1 0xadc1be417782ee) (w 0x1dca577c3b1076e 0x2b7439847738f16 0x11fc52c849495bb 0x2bce238854495e3))))))) (q (q (q (q (q (q (w 0x151257ac5230a89 0x151a57bc4710a3e 0x13d42a04af98a06 0x8a257ec51915f7) (w 0xbe417d8289026a 0x13b44cd848e95ff 0x255c28a884a9603 0x41c17e4b03925a)) (q (w 0x157a583c211160b 0x1cbc3b1848f0c72 0x1da63c587689613 0x1e2e0b6802302d5) (w 0xed2585c5930c41 0xad41be4b0d8512 0x95a587c3b1076e 0xedc1bd8381056e))) (q (q (w 0xf842c04b118762 0x2c3417c4b138422 0x2b9657284a4962b 0x95a58bc96b0f2d) (w 0x6041894b1986f6 0x2c761c282f89637 0x2c7e011802505c5 0x124a590c1810365)) (q (w 0x13040b64b2393ea 0x2c9e330891e964b 0x15742bcc5790e75 0x15241f383cd094a) (w 0x277614589dc9653 0xeb2595c0470b01 0xa3432c4b2d873e 0x2cc64af83b5165f)))) (q (q (q (w 0xa220c4410a8d 0x146425a467b8cf6 0xed414b85f29667 0x148425a4b358556) (w 0xc541ac83b0896b 0x2ce61558a62966f 0x257c59dc6611181 0x2c561c08b14967b)) (q (w 0x298a112c22505f9 0x2cfe1db83b50702 0x68a5a0c09903a9 0x1cf435984a10382) (w 0x1cc439987af0f36 0x1ace1ca89ee8383 0x712398c5c50cb1 0x1ae424a848f0332))) (q (q (w 0x1cfc3dc879b0e5e 0x11fc1e684a30e76 0xa4e14982f88e67 0x17d239dc3950cb2) (w 0x15242b7473f88e2 0x27be29084b68f37 0x1c1253bca770811 0xa440ea47058e0e)) (q (w 0xbda5a1c39305ee 0x1acc17d4b458512 0x2d2623e80b2968f 0xf9c5a5c5490ae1) (w 0x2d3e1c282fa969b 0x53255dcabb0931 0xed20a6c1510016 0x2a84204415186fa))))) (q (q (q (q (w 0x14080476f8ede 0xffc24a4aa18016 0xd1419b825696a3 0x2d5606f8ab896a7) (w 0x2d5e127825506a9 0xed2597cb2f16a5 0x2b3a5a2c381168a 0xf9c2504acf88fe)) (q (w 0x1af638386bc96b3 0xbb45adc3590cb5 0x1c2a5afc5fd16bb 0x1c2e1ec8415144a) (w 0x196a512c1311361 0x173c32f89a5934a 0x212c09088be96c3 0x2cfc59c8b1096c7))) (q (q (w 0xcf415b83b69673 0x95c1c8865a967f 0x243c1e6893896cb 0xa4139820c96cf) (w 0x836233897a8053 0x2a9a4bdc04914cd 0x16ac2ee4a678092 0xfde1e283f68bbb)) (q (w 0xfe21fdc3c507f5 0xf0c1ed43f9878a 0xf761e183dc87b7 0xff21efc3c307bd) (w 0x16a42e143fd878a 0x16d62d085b48b87 0x85a2d9c5a10b65 0x7b410c421783da)))) (q (q (q (w 0xb360f782cc8433 0xfc21ecc3bb07b1 0x7ac0fc43f1877a 0x17362d185cc83f3) (w 0x152a2e5c5a30b95 0x7ac0fd454b8b4a 0x2a9e2c48b4c83f7 0x2a4a548c1131521)) (q (w 0x94c51e4b4d8242 0x26d608c89b484a7 0x2b622e4c5a30b91 0x18345694a3d84a2) (w 0x2b6645d8b3c95a7 0xa4bcc1eb12f1 0x19c400146798cf2 0xe33b80028ce3))) (q (q (w 0x2ea01fc685007d 0x1a5405d46778d26 0x2ee34b80ba8d0b 0x932349c6d10499) (w 0x1b5c12646958da6 0xb3637082cc849b 0x105234bc71f0829 0x1c9420a46d18e42)) (q (w 0x1b5e39384148da7 0x10ea20ac7290829 0x1d742a5443b8e56 0x1c7e3b0854a8dc3) (w 0x152a390c75f0a95 0x1e3c302454b8eb6 0x1c9e3c986048e4b 0x18aa302c7910c09)))))) (q (q (q (q (q (w 0x1eac31547298f4e 0x18ae3d4862a8e57 0x19da01fc7b9007d 0x1ebc39246778f5e) (w 0x1aa63ac86a88e4b 0x1a1235dc7590d75 0x1c1c35b46858eb2 0x2ee38380ba8d6f)) (q (w 0x1dfa362c7a30d89 0x1e8c34947078f46 0x1a5e3d186968d27 0x1a6a2a5c7a30a95) (w 0x1e943bd469b8f4a 0x19c63d286708eb3 0x1b4234ac7a50d29 0x1e5434646d18f4a))) (q (q (w 0x1b063ca86c08d1b 0x1c4a364c7950d91 0x1e5437047138f2a 0x1c363c2870c8dc3) (w 0x932001c7850005 0x1e14369424d8f0a 0x1d4e3aa87528da7 0x1b5a33cc7550cf1)) (q (w 0x1bfc35846d78eaa 0x1b3e37f86ce8d63 0x42347c6ff0d1d 0xf0c008441f883e) (w 0x1bfe42c80108787 0x423aac8f30021 0xf1400843b98772 0x106620c8010878b)))) (q (q (q (w 0x42212c4250021 0x23a4008475b90ee 0x1d7e46e80108ebb 0x423b0c8e10021) (w 0x23ec008477b918a 0x1e1647f80108eff 0x423c7c8e50021 0x23b40084791915a)) (q (w 0x1e563fa80108f27 0x423d1c8930021 0x206400847a58fa6 0x3e00784288023) (w 0x10a2004c0090851 0x7c438f400d801a 0x1c7e0f887208853 0x1b822a5c1f10a95))) (q (q (w 0xeac59746e183e2 0x1c861a18a3c8757 0x2ca23d3cad31389 0x4ac3bd47a98b12) (w 0xc8441447ab826a 0x3c47b47af863e 0x1ee64a48009001a 0x1f4e09a812b0785)) (q (w 0x1fd609a812b11ed 0x20661b1812105d9 0xbb242cc2210b01 0x7044c548778dee) (w 0x11fc06f832d16aa 0x320e0c4ed07ce 0x2622449c51b0a4a 0x276416c48ad86ea))))) (q (q (q (q (w 0x23764fb861e918b 0xf9c44e48e181be 0x173c2f748e5912a 0xa5c1cd48e98b2a) (w 0x19ca476c6570cb6 0x128c253848707d2 0x144c28786d691e7 0x24ec1e6891091f7)) (q (w 0x24442c6893a91ff 0x21042c6883a93ef 0x22d42c688ae947b 0x24542c6890095a7) (w 0x199c33289569653 0x2cf6238853c965f 0x163444d4b698a4a 0x16344874b6b912a))) (q (q (w 0xe3c4ee4b6d9272 0x165411f823d05f2 0x2aac4c44b6f8442 0x1e8a5b8c3630586) (w 0x19625b9c1350256 0x8842be4b758b9e 0x2de62cd8b778b9e 0x14cc5bdc38b0cb5)) (q (w 0xeac1c483b496fb 0xad458c43ab96a6 0x2c661db83b10552 0xaa45bfc3810769) (w 0xec25c0cb1916a6 0xa40db43ab8756 0x120450f4b8385c6 0x35424c4b858906)))) (q (q (q (w 0x2e2653e8498970f 0x281416c4b8b82c2 0x95a5c6c9df1366 0x19ca154c2b50552) (w 0x142c32b42b58216 0x28825c8c5c5171f 0x14b45154a218592 0x5fc09e80c28a5b)) (q (w 0xb2c176413d81da 0xbea5c9c10b1457 0x14cc32d4b958706 0x2e6600f8498972f) (w 0x2e6e460838b1065 0x2e6c1c183851099 0x32c084815a9737 0x2e7630182ec8213))) (q (q (w 0x1a8c4d9896f0926 0x2e7e088815b0d4a 0x19e234ec0030d39 0x3c3bd40c7818e) (w 0x1e125d0c009001a 0x2e8e4a88009001a 0x21825d2c38b0765 0x2e9e0f581f10ab6)) (q (w 0xbb215ac1150569 0x64c0da4ba98222 0xde412686fc9757 0xd641d94bad8606) (w 0x2b160a38ac4975f 0x2ec61df83bb091d 0x168434b87790b69 0x2ece34b872c8ef3)))))))) (q (q (q (q (q (q (q (w 0x195a5dac3970cb5 0xe1432d4bb78b9e 0x51c09f877e9773 0x16bc1e987649777) (w 0x39634e80e4977b 0x1e7234ec03b0ae1 0x152430f855b0ed2 0x12641e98b848f3b)) (q (w 0x15b25dfcbb10926 0xcfc4144bc188b2 0xe434e4bc38682 0x2f1635587a08d3b) (w 0x17d25e3c61f02be 0x15242ac4bc98b9e 0x2f3621b87789797 0x2f3e21984370abd))) (q (q (w 0x15625e8c6131295 0x173c32e4bd3886e 0x2f5e06a882097ab 0x24007800d0eb9) (w 0x2f6e38e879e97b3 0x1d925d0c8d31741 0x1562216c42d0862 0xbba2d0c5a10b4a)) (q (w 0x175432b4bdd8222 0x26c23a80ae97bf 0x2f8e10882fe97c3 0x2f9636b877d0b65) (w 0x3c004800d0f1d 0x1acc32d4be79252 0x2fae240848e97d3 0x10325f6c95f0cb5)))) (q (q (q (w 0x19625f7c6a70e36 0x10225f8c2b712be 0xb041d64bf387a2 0x1dde37b877697eb) (w 0xce45fbc3990cb5 0x57c4b882f097f3 0x25440078ba292e3 0xd8c08889709747)) (q (w 0x23f4299883692e3 0x2ff60a289b097f7 0x2ffe15b82ab04ad 0x30062d5865712a1) (w 0x12ea601c5db0cb9 0x1562602c10707c2 0x17143cd4c0792c2 0x302e2ea8a449813))) (q (q (w 0x30362eb83990cb1 0x2ae2607c111107d 0xf945e04c1181aa 0xf2c2d785589827) (w 0x30565d888de8797 0x197c15982a704ad 0xd8c176465f8be2 0x173c32f4c178222)) (q (w 0x3066115823a8cbf 0x306e1b0821305d5 0xad460ec21505dd 0x307e36c86d50cf2) (w 0x115622a84510ad9 0x173232fc5950cbd 0x101446d47818f02 0x2ba610c3bd0776))))) (q (q (q (q (w 0xbe2010c0b10042 0x1a940ad4c238436 0x309e29584b2984b 0x2dda614c26303f1) (w 0x4445494b778b2a 0xf5c06c84989527 0x15ec2bb857c9857 0x118c1fd45778c8a)) (q (w 0xfe22bac575185b 0x12c602784610962 0x492617c0c10325 0x282618c0030d42) (w 0x30ce0e981d1052a 0x2b1a61ac4210a3a 0x2222563c95f067a 0x170c2f94c378cce))) (q (q (w 0x30ee332888a9873 0x5b4082800b00e9 0xeaa61ec78b02d6 0x2ffc5bf43ab870a) (w 0x30fe588833716a6 0x21ba620c607110d 0x184443d4c438c26 0x311e2708540988b)) (q (w 0x2aa62fc85ff1551 0x125a624c5fb0c81 0x15642fd876b0e6e 0x5aa625caa90c82) (w 0x16ec4af4c4d8272 0x2fc2627c5ef076a 0x15d432b4c518b9e 0x314e33088888aeb)))) (q (q (q (w 0xfea62ac3cd0811 0x12dc25c851f008e 0x130409989ba98af 0x2cae0228b2a9377) (w 0x203a627c5cf189d 0x1a0c16e4c5981be 0x4e425b4c5b83e6 0x317e036816e98bb)) (q (w 0xcd2630c1390971 0xec2631c3431662 0x256a632cb3f12be 0x162c4404c678242) (w 0x10c0b74c6990f2 0x1c241ec4c6b82d6 0x142c32d4c6d8cda 0x31c64b5895a98df))) (q (q (w 0x125420680c51549 0xa4e14b829298e7 0x31d609d81410eb5 0x2a9a63bc0ed0eb5) (w 0xf345c34c798422 0x31ee1f384a6970f 0x1de263ec04d0451 0x45c33d4c7f84c6)) (q (w 0x1c8c20a88f3021a 0x129c4d4856c9903 0x321636087229907 0xcd2643c9a90ae1) (w 0xe2c1d8865d051a 0xf344f54c899496 0x322e0b881a293d7 0x2ab2646c6131111)))))) (q (q (q (q (q (w 0x1a8a556c96b13fa 0x14545674c8f98e2 0x1c5c2054c918226 0xbdc02481d49927) (w 0x325e4f48494992b 0x288263bc0fb18ed 0xbc41768b930426 0x133c26a84929443)) (q (w 0x7b40f782ea9933 0x327608c84a49937 0x11f420380630fa1 0x1f461dd83bd08d6) (w 0xedc1d8831113b9 0x32864b78796993f 0x1502651cb8902b5 0x12fc652c4db09ba))) (q (q (w 0x32a6069815a994f 0x101c655c46b0a85 0x32be0628494995b 0x32c606d860b11bd) (w 0x1504262849511bd 0x26cc30688911962 0xefc1de8c9d0e7a 0x238c26d84dd0776)) (q (w 0x32ce05f83b89963 0x1fca65ac59d10e9 0x22ac6538cb10992 0xef464e4ca7994a) (w 0x13b45d84cb1877e 0x32e64f282d8996f 0x75265dc5d70cb9 0x32ca65ec65d0532)))) (q (q (q (w 0x11f41064cb381ee 0x23f44ed838b0cba 0x263c3248107106e 0x25ac3c68a3b094a) (w 0x32fe1e083bf077a 0x60c0c2815302d1 0x15406280df102e 0x1c5c3978407092a)) (q (w 0x236c2a1846b197e 0x130426388e311be 0xefc1de82c30a82 0x22ac26e84db0776) (w 0x21d44f888e682a7 0x101c2c2858d00aa 0x101e1dd83bd080a 0x60c47c8cb7102d))) (q (q (w 0x25ac4c788370c26 0x101c38c87171366 0x131c47188df11b6 0x150c2a0846b0982) (w 0x224426d84dd077a 0x22ac65388f502a6 0x23f40438bec82a7 0x23e407d8661036e)) (q (w 0x61419f86130772 0x21e26d84dd11e2 0x20dc203c1d7173d 0x23f432d83590716) (w 0x27c606a866109da 0x205c4f8861311f1 0x237a043c4dd010e 0x236a043c0870c32))))) (q (q (q (q (w 0x1c924f8c8eb0b16 0x1d1439e86f716be 0xefc1de8119193a 0x198447e82c30782) (w 0x137425e8540973f 0x1e5c30f4cb789b6 0x238a660c96b197f 0x224426e8cb7173e)) (q (w 0x22ac0a987f3010e 0x259a5cfcca711ea 0x1cbc341878d0c66 0x237c06d84950e72) (w 0xf041dd83bf173e 0x1fcc04388910586 0x329c47a88ab02a6 0x32de2c688da973f))) (q (q (w 0x33163078cc391ce 0x12544d987990c3e 0xeec1df80db198f 0x332e30888de9993) (w 0x22445cf88f91992 0x22ac0a987f3010e 0x1562043cca711ea 0x16b42db88e70b1a)) (q (w 0x150a0a9c3c10776 0x130425b4b9f88fa 0x206417688e3020e 0x61c4764ccd86c6) (w 0x37c332881711fa 0x333437889b3092a 0x230c1dd83bf106e 0x137466487f30586)))) (q (q (q (w 0x32dc4704ccd9156 0xefc6668183102e 0x239c4488ccd8776 0x1844307861311be) (w 0x21c65388f511f2 0x334633388f4999f 0xef4260898f11c5 0xefc1de898c99a7)) (q (w 0x230c3338cce931b 0x21e65388f5010e 0x23f2653c66711f1 0x147c29f4ccf8cca) (w 0x25fe044897e8a7f 0x23c41dc818d0012 0x12cc060853f19ab 0x239a29fc52113de))) (q (q (w 0x333a66bc60f0b1a 0x14fe4dd84c10a7e 0x150259ec51f1679 0xee4077818d0a46) (w 0x14fe260853f017e 0x3352668ccd111f1 0x1bc43a4cd5801e 0x11dc238800899b3)) (q (w 0x142c66dc8f10a86 0x238c1df83bd0942 0x337604388c30a7e 0x150c23b8471001d) (w 0x23c41de84a10a16 0x238c66e83b9077e 0x14fe04388c30a7e 0x2da4294847719a9))))))) (q (q (q (q (q (q (w 0x335647885410a8e 0x199c662ccc511f1 0x14fc4b587970c3e 0x54c32f453f9186) (w 0x23f447c887511d6 0x20dc33286670b16 0x1da43cc8cd30c3e 0x1cbc39a89b312d6)) (q (w 0x14ec46f88db1762 0x138447884c70a6e 0x1e6466b861e8a6f 0x197232fcbb11366) (w 0x236a66bc5d50a4a 0x23e427e88df0cbe 0x2ec266ec4e10cce 0x151266fc98d1336))) (q (q (w 0x20dc66f88e30a42 0x241dc4ce1940e 0x33962388ce3801e 0x14fe4618cdd0a7d) (w 0xc3c66ec3110761 0x2fc0d58ce78322 0x327e64f82e299d3 0x41c0b44ceb835a)) (q (w 0x1cbc4b584a519b2 0xef42608bb111c6 0x11c46704ced877e 0x1cbc3c6862311fa) (w 0x22441618ced1762 0x140c47c800919d6 0x23c41dc8ce70a0a 0x33a427083c1077e)))) (q (q (q (w 0x5fc32f850899c3 0x5ac66988db106e 0x334e06088df09c2 0xcb4673c0df05b1) (w 0x140428188f9102e 0x1cbc341896b19a6 0x123c16188df0e72 0x237c27083bb077e)) (q (w 0x163430b88e699a7 0x236c39a871b0812 0x22440b480551762 0x33a467080c119a6) (w 0x237c27083bb077a 0x304263816a99a7 0x14fc2638cd299c3 0x5ba674c8ab010e))) (q (q (w 0x338467483b919b2 0x14fc4558cd31966 0x2f6c30f4cd3810e 0x33861a3864297b7) (w 0x142c0b480551959 0x238c25284a1020e 0x25ac1dd83bf077a 0x236c3cf871d0f2e)) (q (w 0x33a615e8a12995b 0x125406284c11959 0x26cc1dd83bf11be 0xaf44eb4cad8f32) (w 0x32b62638cac99d7 0x1634204805502dd 0xeec1de861511ce 0x236c659879f0e3a))))) (q (q (q (q (w 0x33641dc4ced995a 0x33660b5816f0182 0x237c6578cd3195a 0xefc3cc89b319da) (w 0x632657ccd30776 0xee4077878b0266 0x21c2608cd9017e 0xc3c4e8887499db)) (q (w 0x11746714cef8622 0x151c2a0849b087a 0x32ce65988f1098e 0x64c2dc8465001d) (w 0x14e40e785f70bea 0x11dc67241cf8622 0xed40e7854308cb 0x163443a88e7057a))) (q (q (w 0x73e2c288f111b6 0x336428580c51341 0xeec1de81cf0a82 0x238c30f8cb311be) (w 0x14fc0438caf19da 0xa8c0a841cf99a6 0xcfc19e8a63031e 0x63e4788c9f061e)) (q (w 0x21d229fccc11939 0x23aa657c087031e 0x8dc2ca82111696 0x21d402a82bd0482) (w 0x1e7c4fe871d0812 0xef42c6861f0f2e 0x32ce46d88e70776 0x32ca669c5290cb9)))) (q (q (q (w 0x2fc1dc802d0c2e 0x2b5447e4caf995e 0xc4430888f90cc2 0x2fc0c8818d0206) (w 0x63665b85588207 0x190c39a85ad0ed2 0x3f446f861b092a 0xeec1df81030356)) (q (w 0x314473861d0782 0x197207ec1030352 0xee2081c5d50a6a 0x73c04380bf01fa) (w 0x163429f40fd995e 0x335425e88db11c6 0xef433088fd09fe 0x184447c41a9877e))) (q (q (w 0x6a647381a90357 0x1e343b4862f0319 0xcb416c86e30dd2 0x205c069861111f2) (w 0xf041dd83bf0352 0xb0c0e787f3010e 0x239c65788911156 0x32dc30f40fd81fa)) (q (w 0x12544d98799031b 0x239c07e88df01b6 0x73c3f983bb077e 0x12ea07eccaf1122) (w 0x173c61781a987f6 0x196c32b838b0baa 0x14845f682510a42 0x23e230dc08711e2)))))) (q (q (q (q (q (w 0x186c47e86610c1e 0x2dd44f840fd81fa 0x187c1ac864b11fa 0x1bdc392879705da) (w 0x4643a2873d12d6 0xef407e88e3193a 0x73c3f983c1077e 0x32bc44888ab0586)) (q (w 0x186e36081fa81fb 0x230a325c7d111b5 0x1d123e8c0fd194e 0x162c475487790ee) (w 0x30be30987d093e3 0x77c08889751995 0x32be0bf883706c6 0x1bac39b84951995))) (q (q (w 0x205c18f80d305b2 0xb0c1dd83bf195e 0x73c3f98c2f1122 0x1f4407e88c31156) (w 0x197c2708cda985f 0x199447e852111b6 0x32be30988908cbf 0x1cf44d9849501b6)) (q (w 0xef432f88e3193a 0x151a32fc3bb077e 0x197c46f4cb388ee 0x73c3f980870c22) (w 0x1f4407e88c31156 0x23d207ecc2f0772 0x15120e7c0fd0c0e 0x1a0c3b6465f88e6)))) (q (q (q (w 0x26064c0815a8fa3 0x30be25b84610971 0x27e265bc4c902d5 0x23c41d883b70516) (w 0xefc1de84a493f3 0x33664c084a499ab 0x27e266dc0db1501 0x1b8c16c49f999ba)) (q (w 0xb0c5d44cdd8f1a 0x33b6038816899cb 0x196a678cb8d0e79 0x196a679c149039a) (w 0x23c44d24cf58622 0x11964788464934b 0x262267bc71b0811 0x238c1b181211436))) (q (q (w 0xef42948521106e 0x188250dc50b077e 0xd641da4cf9996a 0x33f665a835699f7) (w 0x230a67fc0fd11ea 0x22440628875031e 0x26cc16184950cc6 0x237c250873d0e4a)) (q (w 0x188425f84c511c6 0xeec1df83bd196a 0x63e28586230782 0x3054680c4e10a85) (w 0x238c64e873d1366 0xefc1de84bf098a 0x1fcc232818f19f2 0x73c47c808719fe))))) (q (q (q (q (w 0x21e45580fd11ea 0x18820c7c37519c9 0x30467941cf898a 0x32c2679c9ef0a42) (w 0x36c67988e3133e 0xeec1df860b11be 0x23f467f87f31156 0x21e07e88f5010e)) (q (w 0x237c65880db133d 0xefc25f84c511c6 0x22ac44880870776 0x3f447a8cff0fe6) (w 0x33ce38e8408810f 0x3f447a860d010d 0x12cc02784b6810f 0x33fe190896681fb))) (q (q (w 0x714681c6bb0de9 0x305e0888c1706c6 0x32d4682c4bf0c41 0xefc06d8494996b) (w 0x173c2bb4d078776 0x341c30688909a13 0x237c658873d1366 0x32c626487f3098a)) (q (w 0x33e22ccc5990c41 0x11dc0064cb19962 0x15042a384dd08ba 0x342e031815e99f3) (w 0x22ac65a8cb111c5 0x32d62708c149963 0x8fa686c2c305b1 0xcb416c4d0f80d6)))) (q (q (q (w 0x344e03588749a23 0x32d268ac06b02d1 0x37c6574cb59366 0x237c66388df102e) (w 0x23d41dd83bf0c22 0xd343214caf9962 0x150c0c989a50bbe 0x23f450d8cf50cae)) (q (w 0x239c66685050cca 0x2c309860f1122 0x23d41d08caf010e 0x190a4d2c8ab1962) (w 0x2694461834713f2 0x26966658caf0a0a 0x184c4488d071995 0xefc64e873d1366))) (q (q (w 0x332444849f9877a 0x14142a04caf8c26 0x71468182ec9993 0x110622086429997) (w 0x3342666c2c30e49 0x5b2668ccb1134a 0x33544714d03826e 0x2dd266ac107026e)) (q (w 0x162c47e88eb0716 0x26cc3cc861f0cc2 0x20dc1df83bb092a 0x1254397896b131a) (w 0x130447183bb077e 0xcd24c6c4c711be 0x257c1d883b50546 0x23f427688170e42))))))))) (q (q (q (q (q (q (q (q (w 0x4bc41b866119be 0x237c4c680c502d2 0x23c426084c711c6 0x1c8668988750016) (w 0x205c4c6c2c31a21 0x237c07c80f31122 0x1cf434189b3092a 0x5bc66a80c50e8a)) (q (w 0xefc689872102da 0x198447e47218776 0x1c8639088da99ab 0x2e92677ccef0325) (w 0x23f467c8bff035a 0x6b60c088f10cc2 0xc3c2a285e70765 0x644294838b0cba))) (q (q (w 0x6b43308ca511fa 0x148467a41ad8016 0x3052187c66111fa 0x33ba2f3c4e109fe) (w 0x230c00581ad194a 0x21c4d288f919a2 0x33ba0d6ccb111ea 0x162c5054ca589ba)) (q (w 0x173c32588eb0e2e 0x136c32b85430b8a 0xf041de830f0326 0xc3e33088fd11b6) (w 0x1d042a1871b0c95 0x238c2658c9d09fe 0x32941df83bd061e 0xc3e47a88f90fe6)))) (q (q (q (w 0x23f24f8c9f10c3d 0x62c128866117da 0x23e44788ca5061e 0x173c4f8430f91ea) (w 0x14a41c5865d0f2e 0x198464e88fd12d6 0xefc1de84bd11c6 0x276c02584ba93e3)) (q (w 0x132c47e8bfb0286 0x1fcc46d89f10cc2 0x23d4390830f0372 0x230c0d6800b11f2) (w 0x21c65889a519a2 0xcfc0d9404b9156 0x199c4fc88f8810f 0x23e20a1c4bd11c6))) (q (q (w 0x50c46f8667195e 0x21c40b41439156 0x138406280d51122 0xefc60a84951a0e) (w 0x17da043c8df0776 0x161443a8153057a 0x1e640a9c64b0c3e 0x1cd44d9871b0ed2)) (q (w 0x1e5c0a941ad91b6 0x1d044b589610e36 0x12f44718c9d0e7a 0xefc1de81ad010e) (w 0x230c46d88ab0096 0xaf45e441538286 0x162c43a88eb035b 0x1e5c325861f0b0a))))) (q (q (q (q (w 0x23f43a0896b0e36 0x12f44718661193a 0xc3e46d83bf077a 0x21d447581ad11f9) (w 0x187c2c2858b0cc2 0x26cc38d87990c96 0x23e418780870e6a 0x236c455804b02a6)) (q (w 0x32b2043c1431186 0x26fa0a1c799196a 0xa5c5a941538682 0xaf42f783b7076a) (w 0x163447388750b6e 0x236c478861f0b0a 0x313a0d6c4c70286 0x23ac15e8cd511e2))) (q (q (w 0x16342c588e710ea 0x6b447c861f0b0a 0x50e26388db0286 0x30840d6c50b1955) (w 0x1e7c4b5871d1476 0x238c1de861f0f2e 0x14dc26388df0982 0x21c3f981431186)) (q (w 0x183c653430f9156 0xc3c2c688e70a6f 0x1fcc46d81431186 0x342324087810e) (w 0x8f4153822a8287 0x148429e430f8482 0x3084235854688cb 0x163430f879f0e3a)))) (q (q (q (w 0x21c30b88e711b6 0x305427e8ca68c97 0x338a390c7991366 0xa3c1da48eb801a) (w 0x50a4d2c2a70472 0x10fc0a1c47111e2 0x634270872093e3 0x257c66a88f8831b)) (q (w 0x26fc59f83b50682 0x230c43a88f1057a 0x192c30b88e7031a 0x20dc09084a8831b) (w 0xef457b852711c6 0x23aa254c50b077e 0x12a42a2464b91e2 0x137a254c9f10c96))) (q (q (w 0x18cc66247218a32 0x1e343cc82d90c3e 0x1ce439789b30d06 0xeec1df80c5092a) (w 0x237c44882c30782 0x205c28281b2906f 0xeec1df8cc701be 0x20dc46f88910096)) (q (w 0x125241bc8ab031a 0xeec1df88eb9972 0x230c50d8cce93f3 0x205c28283470a82) (w 0x20dc18a89f901be 0x224445582c3010e 0x2be241bc8df031a 0x146c0a14a0b88ee)))))) (q (q (q (q (q (w 0x12a20a1c5470a82 0x179c27a872f12d6 0x37c40b8a0b0286 0x1cbc319878c8287) (w 0x23f40a1849513f2 0xefc41b88f90cc2 0xb0c04383c10776 0x237c0c688911156)) (q (w 0x63628d84de8287 0x6aa254ca7b05b1 0x63447e81ab8cc2 0x192a025c1430096) (w 0x6ac47e8b691966 0x12e0a180870096 0x198447e85250a89 0x13ec4f888f90c96))) (q (q (w 0x21c02584fd09e2 0xd94176404b8286 0x50e311878c810f 0x23d20d5c59d0c41) (w 0xb5a025c04b1962 0x20c05945e78642 0x90240bc47b0c97 0x3c40d9483783e6)) (q (w 0xbf41108c569157 0x8f24f8c04b0272 0xaf457f49f98442 0x23f41c283b518a2) (w 0x23c461f88f90cc2 0x14dc4614a1b8096 0x182447a45379436 0x2c5c25245378a6e)))) (q (q (q (w 0x286e1df83bd0c3e 0x1c9257cc2830b99 0x14dc6614aff85a6 0x5b258bccfd11ea) (w 0x12c09c887513e2 0x236c5ed840893e3 0x23d41dd83bd00aa 0x2fee0b68b1719fa)) (q (w 0x238c5fd81071435 0x33f447a8b1713e2 0x308427081ac93e3 0x25ac38e8c150942) (w 0x1e643cb879f1366 0x130447183bf077a 0x27c446d858d098e 0x14dc4738cfd11ea))) (q (q (w 0x23d446d858d0c3e 0x6b629b88e719fa 0x318229bc22105f9 0x132458549f1808e) (w 0x2c5e29086569437 0x30a5fdc52517bd 0xe5c17f40c3830a 0x305606d897c830b)) (q (w 0x302e20b84711815 0x1d82610c98505dd 0x246c0068009001e 0x315e1c88b1a989f) (w 0xae415682570672 0x3a407a8760855b 0x26f615189bc994b 0x28bc2e982a70bdd))))) (q (q (q (q (w 0xa9c11f4ca78c86 0x173c2c14cad843a 0x15c414182168b07 0x38433d4caf8ada) (w 0x3c3ca4cb1819e 0x32d64018009001a 0x642390c4f30e41 0x1acc32c41918622)) (q (w 0x33164c282ec9987 0x331e4b5896f0232 0x32a2667c30d04ad 0x8c11b4cd183ae) (w 0x6440e84cd5805a 0xb1c00f8c308323 0x123416c82df0586 0x338e2c888589863))) (q (q (w 0xec230dc61b0da9 0x1292631c38518c6 0x1bdc4b582ef007a 0x33be09187a10f2e) (w 0x179e0f581ef0bcd 0x33d637a8a3112b5 0x187a67cc9890242 0x34460ad8cfd978a)) (q (w 0x129a3d4c47f0f51 0x344e1f38aa71352 0x273a68bc26b046d 0x19844344d19828e) (w 0x347633388689a37 0x7ac68fc3cd0ab9 0x2f140b04d2183e2 0x348e2c6885a978b)))) (q (q (q (w 0x2152692c47d0161 0x349e43386671622 0x1bfa4f8c9f102d9 0x34a6004800d001e) (w 0x2e5a695c9bf109d 0x2f7464d882d06b2 0x213a416c1ef03da 0x11fc3924b978b3a)) (q (w 0x34725eec1f103de 0x34b6309886b0c1a 0x298a697c1e302c1 0x2cc66328b3f1662) (w 0x21ac433866110da 0x215430688690c26 0xe145064c659a5a 0x15f423183f89a5b))) (q (q (w 0x345609a8d149a63 0xb5c18a8d2b10a9 0x21444ef81eb0bce 0x2162695c1ef18ca) (w 0x182c4344d339a62 0x31942f388509a6b 0x34de31982d68bcf 0x11c469cc22307f1)) (q (w 0x31442fa857b0afa 0x199c43688550b9e 0x162c431884f0cc2 0x161424e886710b6) (w 0x34ac3cc861f10c7 0xd5a695c85d1a6a 0x31bc2504b97972e 0x1bf41e486d307c6))))))) (q (q (q (q (q (q (w 0x18dc4368379091e 0x179c16b86230c4a 0x1a0c4d98bdd12d6 0x187c3d087990f2e) (w 0xd64090885b10c6 0x2e5c4348c9b05de 0x90c0f581ef03da 0x214443288570492)) (q (w 0x90e695847f18ca 0x21a2124c59d06ad 0x34dc5ee4379972e 0x7bc12186f113be) (w 0x34ac632885103d6 0xb5c18a8d268487 0x319442881eb03de 0x21522f3c24310a6))) (q (q (w 0x21b4406866718c6 0x1e3439b862316aa 0x7bc2f386e30dd6 0x319442881f110ce) (w 0x34ac121885308fe 0x18c4249424386f2 0x1b8c375878d0e6e 0x90c3f480db151a)) (q (w 0x7c40f78d2b08fe 0x21520f8cc6510a2 0x90e4368665187e 0xde6435860f10c1) (w 0x183c28289f3174d 0xb6c18a80df101a 0x1e64341896105ae 0x7ac0f7861f0f42)))) (q (q (q (w 0x319442881f110d6 0x179c69183788bcf 0x1c441f8437983e2 0xde61bc88688bcf) (w 0x1bf63078d2310c1 0x7c4435860706f1 0x7c4308886a86f3 0x151a0f8c37910ba)) (q (w 0x1c921bcc54108ba 0x184442e48578c52 0x21962c98d0890c7 0x34125cbc9e50925) (w 0x7c442f8bdd8b3a 0x14842a04c6f909e 0x3426037816e9937 0x4dc09686ff109e))) (q (q (w 0x3140f8885f02d6 0x21440f581ef05b6 0x219c69446ff98ca 0x21a42c68d20909f) (w 0x1ba43b4885b18de 0x217430788610dfe 0x117c2ee46e98c22 0x1bfe2f785f708bf)) (q (w 0x7c442f84c10dd1 0x214454688628dd3 0x16fc321485b98ca 0xe543598a2f10c7) (w 0x219c28285210cb6 0x219c12181f110be 0x2e9a121cc6f10d2 0x183c2d688611a46))))) (q (q (q (q (w 0x199442a850519c2 0x216a430cc6f10d2 0x2184436882d1356 0x7c442f824310a6) (w 0x216a121c6e90fd2 0x1fa4121876d0d06 0x11dc2fb42438dd2 0x1bf430f482d8b7a)) (q (w 0x7bc16d89df0f32 0x90c40680d303d6 0x319442886e90fd2 0x11020f7cc6f10d2) (w 0x11f42a242438a02 0x1ba63cc861e8883 0x32ca37ec3470a0d 0x7bc435480d8a02))) (q (q (w 0x7bc6378d1c83df 0x7bc6378d1a90b7 0x21862e783fa83df 0x213c61380fd0cae) (w 0x213e2a28af708ee 0x7bc43685210982 0x213a433c1f110be 0x213e0f8885f0a42)) (q (w 0x196c42983591359 0x21440f581ed1596 0x7c442f852118ca 0x213c25e885d01b6) (w 0x216c42a81f110be 0x219c3f481ef10da 0xeda0f5cc6510a2 0x6b43f941ed862a)))) (q (q (q (w 0x7be1e0871e835b 0x10a20f8c3c10dc1 0xf042a544298782 0x152e68381ac8783) (w 0x2d2a370c0f91949 0x1654656471f8b0e 0x1fce19f88aa8fd3 0x302a3cec5870f39)) (q (w 0x77c60b484f8846 0x214e2ca8ca690a3 0x10b242ac4e91779 0x2f425c442d885e) (w 0x7ac06880c690b7 0x34657f8494818f 0xf9c2b68b910941 0x195a42ec7710e7a))) (q (q (w 0x1e6242fc5d90a4a 0x21a630f8867971a 0xb6a435c8c50c3d 0x289c247486d83ee) (w 0x231623f83cd1157 0x17da4d6c1eb18d9 0x2052546c5bf0572 0x11ac2054b4b8a0a)) (q (w 0x25bc4b58c20974f 0x121c08684a4977b 0x1f442ae4c0b87ce 0x132c2a047d185b6) (w 0x3086647815a982f 0x15b2632c1191315 0x31be2a48c6d87ce 0x2f62647c11902b9)))))) (q (q (q (q (q (w 0xd410b4bd9926a 0x329e512884a994b 0x32b640388bf12ae 0x8f2683c10d0945) (w 0x41268dc06b043e 0x287a68ec00b000a 0x256c250810d07da 0x1d3c28b4a1f83d6)) (q (w 0x23f44a78d218da2 0x349e1f384a49a47 0x7ac336869901c5 0x28ec229840a8d33) (w 0x3d462f4d2987c6 0x4b4074816a98bf 0x34d6660895a9a57 0x1a6269bc4c702dd))) (q (q (w 0x34ee08c811d0246 0x150a69ec5210975 0x2b5269fc4770a06 0x9dc6674d418716) (w 0x7440d881b3052a 0xe4093429583a6 0x128a093c2ed05d6 0xfc2667c1130a1e)) (q (w 0xdc06c867b0e2a 0x7ac084815f02b6 0x3641ea84949a87 0xfc438886d10ce2) (w 0x6fc1788b93007a 0x26cc4b58c9d1a86 0x1e5c28786f70d56 0x187c69a87a10f32)))) (q (q (q (w 0xf560f5811308fe 0x7ac28685111395 0x259616289648e23 0x350e23c84730011) (w 0x44c6a2c1df02bd 0x35263b287989a8f 0x19b22e4c1eb0b91 0x7ac001466d83d6)) (q (w 0x19c60f586708007 0x19ea5c2c1eb1709 0x7ac339467b83d6 0x19e60f586788ce7) (w 0x1b6a36cc1eb0db1 0x7ac36a46db83d6 0x1a4e0f586928dab 0x93234ac1eb0d29))) (q (q (w 0x7ac479424d83d6 0x2efe0f58bbe91e7 0x3924e5c1eb1395 0x7ac5d640e583d6) (w 0xad60f582b4975b 0x288260fc1eb183d 0x7ac6404a2183d6 0x30c60f58c309903)) (q (w 0x186a658c1eb1961 0x11ac2fb41eb83d6 0x1ac10f823e8c37 0x39c07788f69a97) (w 0x1bc3fa82fc9a9b 0x8626a7c22113f2 0x354e33c8d518d9a 0x7ea4f6c59513d9))))) (q (q (q (q (w 0x16442be4d558d7e 0x32c420a4d578442 0x356e30489389ab3 0x85e36a86c9042d) (w 0x3082364c54913d5 0x19ec20a49eb8232 0x357e1f184049abb 0x2aa26b0c335076d)) (q (w 0x1e34554c2dd0aa2 0x125c39c872f0d06 0x2aa63008aa8892f 0xe2c3f789890fcd) (w 0x8e26b1c359070a 0x29ca6b2c23f004a 0x34c40e4d6783ae 0x21ac6b5c0db1ad3))) (q (q (w 0x35be26085469adb 0x35c613d8279036d 0x15626b9ca5d0afd 0x6c4bc4ae395c6) (w 0x21826bac2d705b2 0x82c2b0486188b6 0x14441f184a08417 0xfa465884289aef)) (q (w 0x19c434f4d7987ce 0x77c0898c208d3f 0x88c1fa85809af7 0x35f618f8ce687eb) (w 0xbb26bfc3c91ab9 0x22126c0c2c30232 0x26cc5284d83857a 0x29463d087990d06)))) (q (q (q (w 0xfe26c2c6611299 0x158449a4d87808e 0x362e2c7857c9b13 0x3636391871307e1) (w 0xbf26c7c2830431 0x2f40b74d918272 0x7740b04d9382da 0x365e0ee815e9b2b)) (q (w 0x5726ccc0db02b9 0x26cc2474d9b8d56 0xbe463e82fa9b3b 0x367e07b8d3698fb) (w 0x5ba6d0c6131299 0x133c4e54da381ee 0x369e1f384049b4b 0x32726d4c1191779))) (q (q (w 0x5a26d5c2ef0c06 0x4742514dad81de 0x1360268ae89b5f 0x2532574c66512a1) (w 0xf346c44db18cce 0x35726c4c5a9078e 0x2d421784cf08a6 0x123c25084a5080a)) (q (w 0x167c23f83cd092a 0x13ac391459f91e2 0x13fc2a148f189ca 0x4645ce8c9c9b67) (w 0x1e5c4b587a10dee 0x234c3328c00973b 0x181c4a64c019b06 0x16ac2bb89510cc6)))))))) (q (q (q (q (q (q (q (w 0x36d625f83f88aef 0x30044a485970aed 0x15de4428d8311a6 0x2522600c5951109) (w 0x30042be4db78cca 0x15da6dcc5ab00a2 0x360c4698ae90a42 0x2ba4310894895d3)) (q (w 0xfe42bb84ab1802 0x27b2211c4231b72 0x30042bf44ab8b56 0x8c42bd45778b56) (w 0x108c44285ab0aee 0x15de098816c8847 0x24d24f6c2d50931 0x9942ad4ae98c2e))) (q (q (w 0x16ac58b4c0184be 0x25ac5c784a09b73 0x246c23f85ab0f2e 0x36e449486110c3e) (w 0x162c6dc892907ce 0x199c4a8894d1216 0x24fc6c188d30cca 0x36c6bd4b8f8846)) (q (w 0x211c31084c91006 0x228428585291252 0x183432b8db91236 0x360c46985ab0c16) (w 0x1dc26ddcb8f1292 0x33c46934dbd971a 0x24d40838321079a 0x181c30482fd129a)))) (q (q (q (w 0x234c30688a101b6 0x11fc5c789491b06 0x24fc494890b1236 0x294c2024cf18846) (w 0x22845748589079a 0x1d0437b871b1b02 0x22ec1b28c9d0e8a 0x242c23f83e719e2)) (q (w 0x12fc48d88031252 0x16a42d584c50992 0x2e3c4a48d8311a6 0x108c49f8dbb12a2) (w 0x2ba65c789490c42 0x2b961f7812315c9 0x2b52678c59b15d1 0x33c44424ad5872e))) (q (q (w 0x234c3088db099e3 0x17c2cf4dbb9b06 0xf3469380390812 0x242c3ee83e7154e) (w 0x36ec48d847f057e 0x26cc4b589fd0e3a 0x187c3cc87970f3e 0x24a45748585110a)) (q (w 0x24d4211893f1b72 0x1674442405f99e2 0x2ba402f89490b3f 0x33c60a284ba80bf) (w 0x22122cfc59f15d1 0x167c6db4ae98b36 0x360c469805f12a2 0x167e33288d280bf))))) (q (q (q (q (w 0x242a6dbcdb91251 0x18344a44dbb87ce 0xd5c4a44dbf971e 0x370602f8231171e) (w 0x24fc6c48dbd154d 0x8b411882110846 0xc84304893500be 0x360c4698607129a)) (q (w 0x2524305891b01b6 0x200c6df88a1171e 0x24a2116c90b1b82 0x2524310822d097e) (w 0x221402f8231171e 0x16a42d585ee80bf 0x25ac693422d80be 0x108e33c86cc8463))) (q (q (w 0x36c5c6494d995e 0x32be2ce822c971f 0x29be2ac8a6f0809 0x2212657ccaf1109) (w 0x360e02f85a911d2 0xf9c0318bdb0815 0x36e423e89290fba 0x360c49f890b08d6)) (q (w 0x17bc2c28caf1292 0x17c2d485ab0be6 0x2f6e2d58a849253 0x36126c1c0c9183d) (w 0x25241e6891b0c22 0x2ba449a4d89995e 0x1e7c38e840d1b12 0x161449489510c3e)))) (q (q (q (w 0x32bc4a4846b0bde 0x242c23e87dd00c6 0x17c2d485ab0be6 0x24a63308da08fbb) (w 0x200a574c31505b1 0x15441b47dd8fba 0x1562401c40d0aba 0x2e3241bc55d1852)) (q (w 0x2faa614c0db079a 0x11ba6c4c3cd09c6 0x32c0ae4bb39766 0x36c4344db9821a) (w 0x43408b867a9b7b 0x370618a86429b7f 0x370e24982d909c2 0x195a6e2c04f07f1))) (q (q (w 0xd46d54dc78b56 0x19ea6d5c119006e 0xc240bc4dc9807a 0x86434a86c69b97) (w 0xda41af86d88d2b 0xda61c183b486bf 0x24a665789291291 0x167e657859f1291)) (q (w 0x24d448583cd10d1 0x209418a80df0c1e 0x228402f8a13076e 0x246c65789491252) (w 0x141467049298c22 0x1a0c4d98dc299c3 0x187c23f87a10f32 0xb0c65789490b52)))))) (q (q (q (q (q (w 0x167c4948d849b87 0x36c22cfccaf1292 0x234c65789490c26 0x16ac29c85f29253) (w 0x16ac32b805f0b52 0x16ae23588aa8b53 0xf3423f84ed0a8e 0x186449a891b0a12)) (q (w 0x5bc02a86171216 0xcfc41285a905c2 0x24a46d0862d076e 0x1f7402f8427083a) (w 0x195a170c59f12a2 0x16a44a8441d8a52 0x262442344278b3e 0x24fa2d4c3590716))) (q (q (w 0xf8444284ab1b76 0x187c3cb896b0942 0x1844285891b08fe 0x12ae65789491b8e) (w 0x36c23eec47d0be5 0x32bc4a488d30956 0x14144d188468957 0x37c37b88251032)) (q (w 0x246c30f8dc30f42 0xb0c65789490c22 0x234c25588bb1b62 0xb84450859f12a2) (w 0x109e2138caf1292 0x16a4255c96f197d 0x109c5ed88bb076a 0x252402f82e11142)))) (q (q (q (w 0x36dc2cf8951195e 0x8b202fc59f12a2 0x36b202fc05f0b0a 0xd6c36a422d80de) (w 0x109e10a8ae485c3 0x167e14082850add 0x49e09380030d41 0x34422d4c3cd135d)) (q (w 0x1292412c1df0226 0x211e6df867b07de 0x75402482910451 0x123a024c185072e) (w 0x1e320c2c3d317a6 0x8a62d3824b059a 0x92e50f83ed1781 0x1c8a024c5290091))) (q (q (w 0xc33982290496 0x8a64fe896b08fe 0x92e369874b09dd 0x36fc64c874d09dd) (w 0x1e5c4b584a50942 0x124c24a84330776 0xa463cc89b308fe 0x2e7a166c41309dd)) (q (w 0xf3443c44138a52 0xe5c32e4885892a 0x22ae2e785291143 0x1c5420a8d8907e1) (w 0x184c61b47158cf6 0x20d456a88d89177 0x140c5d048d39152 0x115c34b490b89ea))))) (q (q (q (q (w 0x326427782910e8e 0x11fc24984950866 0x22ba148c7991366 0x12945cd810705f6) (w 0x25ac22b85110a26 0x20ba48dc47f0f2e 0x24a60838113172a 0x24a469a493590e2)) (q (w 0x24a643888bb10e6 0x20bc1c18c751929 0x1054347806703ba 0x36e42528d1108ae) (w 0x31dc0188229021a 0xb3c19f8b8301f6 0x25ac3d086ab0a9a 0x22ec43988710f2e))) (q (q (w 0x10cc2708c990a16 0x12541eb83cd0926 0x187c3cc89b308fe 0x152443a89291106) (w 0xc42f384a48453 0x246c63b89350da2 0x203c19f82291706 0xf3430988891566)) (q (w 0x125464c84e10866 0x21d42a6847f0926 0x25ac3cc89b31106 0x22ec439861f0f2e) (w 0x327c0d740319252 0x153419f82e30052 0x31406a880f00be 0xa645d88730062)))) (q (q (q (w 0x78c0ee8dcb0d09 0x19ec0338b930596 0x36ac20a86b10d1e 0x326421983cd07ae) (w 0x124c24a897d191e 0x256c23f8c9d08ae 0x2c6c12b40318232 0x1e6c10986d904b2)) (q (w 0xecc32e828d0b8a 0x1e3444582c90716 0x333c26b850d105e 0xfbc0c284150cf2) (w 0x220c43a8549108e 0x11fc64e845713fa 0x25ac08c895b0a16 0x141460b422980be))) (q (q (w 0x246e285849d0bcf 0x20bc3308b7b1115 0x115c38a83e907aa 0x2224285847f193a) (w 0x36406582291236 0xc406a880f12c2 0x1bdc35587991366 0x21d4441879f0f42)) (q (w 0x1e5c4b5811912b6 0x187424481550c3e 0xcfc48d888910aa 0x256c01880d5101e) (w 0x26cc4b580290232 0x1e5c3cf86f70d56 0x21cc30f87a10f32 0x187445d88751106))))))) (q (q (q (q (q (q (w 0x1602014c1550912 0xd041db42298422 0x246e30988be9177 0x24a619f83850761) (w 0x24d641088b51276 0x24fe4098bb91055 0xa6014861710fd 0x252600c83ff1359)) (q (w 0x115c00c83ff0e15 0x256c64c84a502ba 0x11fc24984950866 0x254631f82de87ff) (w 0x22344188ad5114d 0xcc412686fa935f 0x1bee0cf82de8663 0x36fc4d683e30829))) (q (q (w 0x287e1de8117021a 0x2b9618e81f505bd 0x41c43989b11875 0x44c417811910e2) (w 0x36c4424bc19a6a 0x1e644d9847f10de 0x3382442c0290c3e 0x203c4448bdb8b6e)) (q (w 0x220c50f84e509c6 0x222261bc87f0866 0x7c16f860f0c7a 0x2f04442887f186e) (w 0x1e843418d350942 0x124c24a879712d6 0x26cc23f886f01b6 0x2216014861f0f32)))) (q (q (q (w 0xb1c2a481430521 0x19c33d83f103c6 0x12940ae8d11006e 0x1c8c3478dbf0e26) (w 0x1e843558511082a 0x124c219879712d6 0x12541e683d71932 0x1e644d9847f01b6)) (q (w 0x142c60b41438c3e 0x138424e8489110a 0x11fc43780db0926 0xa430f87991366) (w 0x201a014c61d02aa 0x1a3e3f683f18c26 0x46c3f78ad50fcd 0x2b544884713823a))) (q (q (w 0x2f0645788859076 0x1e6a61bc61311ad 0xd245c14285850a 0x30ee307889a9707) (w 0xf8c6ae4c77914a 0xe0412b4c8f879e 0x325602f82fb06f6 0x37427284eb1ab9)) (q (w 0x11ac20688c6995f 0xbf445f4cbf8a86 0x169c2d2878c9b0b 0x35e4314878c9b43) (w 0x11fc1e683c9191e 0x30fc45a4dad819e 0x198446b4db180be 0x183c52d4db78cca))))) (q (q (q (q (w 0x36ee2e7857a9b73 0x2b544204dc38b1e 0xf626e3c8b51276 0x1d2c34b870d07c6) (w 0x13be21984ef0e8e 0xf8c1f386d703dd 0x1c241f683c083df 0x1e340f783d90e16)) (q (w 0x7be21984ef0c6e 0x1aca1e0c05f1985 0x138c39146b380be 0x2d3c466470989d2) (w 0x1414410470b916a 0x1d2e282881a8e1b 0x22d44108c631199 0xd9c36a4cc380be))) (q (q (w 0x103c166435d86ba 0x125421989ac859b 0xc1c39543678926 0x1684657430789a2) (w 0x1e324d6c3cd149a 0x26b2185c2eb0616 0x23324d6c47f07c6 0x28d44604db19b62)) (q (w 0x21026e6c05f1056 0x373e30788b5176a 0x175c2ef8a2f0c85 0x208438686570a86) (w 0xfa46474dd180be 0x2ed44574dd38792 0x47c6584bb59076 0xf246e98415094a)))) (q (q (q (w 0x143c6eac0cf08fe 0x183c6e84dd78a26 0x37666e688d89ba3 0x235c45f8c631051) (w 0x24ea6edc05f12ae 0xb1c33d4cc39986 0x1a1608e86849bbb 0x12926c5c5cf1b15)) (q (w 0x1a8422b8513024a 0x11fc6588003082a 0x49606780e1035a 0x2294350c6171271) (w 0x22345dc888e9bbf 0x3346574de1914e 0x32be2ed8656819b 0xec2515c11d1455))) (q (q (w 0x229a6f1c05f158e 0x17c4af4de58c26 0x95e02f825692bf 0xdf24bbc05f12ed) (w 0x17c525437d80be 0x295602f8a549497 0xce2517c05f145d 0x17c531433980be)) (q (w 0xcd602f833494c7 0x2bb2522c05f1489 0x17c5774aed80be 0x2d8602f8b6095df) (w 0x277259cc05f1671 0x17c58849dd80be 0x2c3e02f8b0e9623 0x2d4a0a8c05f02a1)))))) (q (q (q (q (q (w 0x17c5b24b5380be 0x2d1e02f8b4696cb 0x2dba557c05f155d 0x17c0044b6f80be) (w 0x2c6602f8b188013 0xaa255bc05f156d 0x17c00642a980be 0x3e02f800e801b)) (q (w 0x2fc2449c05f1125 0x17c5f64bf180be 0x2fe602f8bf897db 0x2ffa563c05f158d) (w 0x17c5984bff80be 0x314602f8c509663 0xeaa61fc05f187d 0x17c51a43ab80be))) (q (q (w 0x2fa602f8be8946b 0x322264fc05f193d 0x17c5c04c8980be 0x318e02f8c629703) (w 0x214a4dec05f1379 0x17c156485380be 0x350e02f8d42855b 0x358214ac05f0529)) (q (w 0x17c6b94d6180be 0x17e02f8a5c9ae7 0xc2a52ec2c90f19 0x2d434f430b8592) (w 0x2e7c3e540b5835a 0xed41468a628d3f 0x189c52e428d9bc6 0x2b1c146865c8c4f)))) (q (q (q (w 0x231c0838d26851b 0x243d14a5d82d2 0x379e0988b94958f 0xcba6f4c3610db1) (w 0xcfc1d8432f9802 0x1c461b987109803 0x1e426f5c0cd0929 0x22726f6c009001e)) (q (w 0x3c3bf4def8b9e 0x3c00687929be3 0xa43f54df38012 0xf4c42384149beb) (w 0x124c2478bb10196 0x233a5d8c47f1856 0xec26fbc8b71772 0xe2c58a8df994c6))) (q (q (w 0x1fc440487e70fde 0x30061c58c009bf7 0xbe26fecb9b17a9 0x20d44548a8f072e) (w 0xda26fecdf71bfa 0x30044098dff857a 0x380e19f89be9c03 0x2fa2700ce011016)) (q (w 0x22a440a8bf913a6 0x31406a8e01106a 0x38065cd8a0c97f3 0xbe432e82111811) (w 0x380441a88a9072e 0x2fe4249872f13fa 0x2fe62858dfd08fe 0x2fe44608b3911b1))))) (q (q (q (q (w 0x26f25fccdf51bf6 0x30261da83b10666 0x1fc440487e70716 0x212c60088289bf7) (w 0x1b6417382849bfb 0xcbc32085b11442 0x19b433c82c90df2 0x12c2a483ef0e4a)) (q (w 0x1eb44b0811905ca 0xbc41ac8c08850b 0x37f41428715007a 0x464172804b059e) (w 0x30ac4fe87a10dee 0x3543cb896b193a 0x123c1e984930196 0x11fc30f87991366))) (q (q (w 0x1e644d98a4d118e 0x235a173c47f0c3e 0xcfc577432f9bfa 0xb9c42688d91056) (w 0xf4c22b8d2109ae 0x124c2478c9d01aa 0x1e643cb89b312d6 0xb940258dfb0c3e)) (q (w 0xb9e6fa847f17f2 0x1fc205dc1730175 0x11043e646f99662 0x2a2c45784cb00c6) (w 0x380c49f80d503ae 0x11fc24e84891772 0x37d437c81130c3a 0x29345d883d48883)))) (q (q (q (w 0x1e643cb89b312d6 0xf5623f8cdf0c3e 0x31406a8a6505c5 0x24fe4c588c68e2b) (w 0x884510c5950b05 0xf8449f8df71517 0x124c397896b094a 0x2fa412781fd0e2a)) (q (w 0xf5422088a908fe 0x37d428586f90226 0x1106173850f0a26 0x23641ea8b391181) (w 0x144c28784411012 0x38046fa42e785ce 0x175427a8cb48883 0x1f9437ccc171a7e))) (q (q (w 0x19743cc89b316aa 0x1f9c3f6838b0c3e 0x11fc24e8489100e 0x37ba38ac50b0c3a) (w 0xe2c26b865d050a 0x115c45288311a42 0x36c06a80cb07a6 0x30ac249848f193a)) (q (w 0x1bdc4d9896b13fa 0x187c3d087990f2e 0x1104172804b0e2a 0xa16173850b08fe) (w 0x36c220cb230c3d 0x24fe44787f10e2b 0x2c8e45387151011 0x124a5d8cbb90fdd)))))))))) (q (q (q (q (w 0x1e644d988551ab2 0x2ec4161861f19de 0x24fc0d688070fda 0xa8c19a4bb188fe) (w 0xe141da83b117f3 0x302606d8a4f111a 0x110266fc9b30dd1 0x143c5d883d51812)) (q (w 0x24fc59182850a26 0x142c23f8df505ce 0xb9e1618cee850b 0x21bc06f8c89101d) (w 0x26cc52643d5905e 0x275c30f883b0f32 0x142c23f83d5057a 0x33ac41843d59662))) (q (q (w 0x11fc1ea84409763 0x115c229840487ab 0x173c63788ce9913 0x27f432b8ceb8b8a) (w 0x11fc4638a4d0e5e 0xf5628583d519df 0x5426f7c2e71961 0x29326fbc2bd167e)) (q (w 0x11fc4888dfb99be 0x2a8a1eac3d51bfb 0x187c3cc828d1366 0xcf44af4aa388fe) (w 0x38161da83b71c03 0xabc531895f0761 0x21c2702ce050546 0x203c6588c6305ce)))) (q (q (w 0x21542498b55082a 0x21bc30f87991366 0x5540d6847f1112 0xedc1a1895e9c0f) (w 0x382e15e8e09876a 0x4844cdc99b1a4d 0x2254446889d091e 0x206a706c47f14b2)) (q (w 0x23a470680df1bf6 0x11fc6b0895f04f2 0xe241c282bd0a9a 0x110415e83b5076e) (w 0x142c5518e0708fe 0xa141ea85130a1e 0x50b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(16,936845489248256133),(20,6198651001501764984857),(24,39190326541199315507543640824677730869109844025364),(31,124824173590529663033212935),(36,9408875406122756071574),(37,1491011),(38,118758464233607),(41,59848580340445931772117127),(47,1040433780048076967),(67,11437553318590417354774),(85,6494042135699504857224),(90,16321605477540953281576964),(93,1072080858845255452864521863187),(97,986374640124461203),(99,14942159953224739758086),(102,262471398990104467994314973190),(104,8458606640825314068308624958464037),(114,207993875794555023565875363844),(126,122060287959175),(129,140201625632927),(132,10330559504839942021139),(146,3813571724458719117348580249998586405498036230),(147,421964425521710937570674693505602948218884),(158,968373436358566035),(161,172883549119465926336102613196005376958489),(166,963870386419859607),(168,106114684649631),(169,139101174407337),(187,703177750965524787600768081940),(194,881516070503235683983752314957),(198,140202498285722),(199,11437553313092724842521),(200,549711270947250233615007760526),(212,8486502191234995634310),(213,16711876777),(214,548888),(224,2535556242401824443232662807896093),(231,16712007893),(245,32040223829836485148057604),(246,12953452605),(247,309052973786954584626116950843514064108943661542375428),(248,218259904036963),(252,1315079681447600132),(253,1315106069726666756),(260,99517413433477),(261,8707908163811694452869),(262,131401304367238),(267,32038674285319895036256262),(268,1324114368627269638),(274,127005875159175),(276,127558852591655),(278,761194658957279365),(280,15237474523479968129046),(289,139102718107836),(292,16711491737),(293,307041169708493860410606764060),(294,1806001728584532012),(297,8781695134059420057773),(299,12483674284),(322,23295492501575205175719203506620148309532519080000),(326,1148539963723653268),(328,513166414500880521990613024570865698897924),(329,16040517807),(330,67103500272163014149587092),(340,106115355779217),(342,9408654726441876037777),(346,14647012062339038109700),(358,1567320846287626268),(368,119687567144360528807575596),(371,13909236889828251312135),(387,15053110685878018875453),(389,124833028297934009629335590),(391,70126183859670450447646854),(407,77078318974665466071728156),(408,307041168638452088749129302044),(410,106115557081245),(412,103915996954781),(425,1135012671898681500),(427,16712007833),(430,14610298723676822274079),(431,14905541226988472623148),(435,56494218272293882079899336603882012676),(436,106115154444447),(444,14765719759),(446,106115691282591),(451,13208364209916567396422),(462,1144019871287582878),(469,140204712665271),(476,80273342496835),(480,140203705950380),(481,108311694327940),(482,109411205955716),(485,107599010100150317097787465),(492,11953940561512800755716),(493,116561924366468),(494,125358017388676),(495,125358554259588),(504,99516003876888),(506,1044962121572753543),(507,126458200178887),(508,117661570228358),(509,126457663250566),(510,126458200121478),(511,465562775817001839479646700767038520082452),(515,227806659189820761615267733524),(521,140202497794193),(522,15053020595190753755202),(524,112709740839044),(526,17114710175),(527,113809252466820),(529,1328598175166021636),(530,120406322233476),(531,108211478896886720403791879),(532,224307217989731),(534,15385052987366054699085),(541,130567973429475023482552332),(544,4464580490782197825556),(554,13208337187768711651407),(559,1144045712428376238),(562,1148538865755807952),(584,28413151353713249686683668),(587,170161456236156128327495548679529095905300),(596,1544767661094092820),(597,20871848040),(600,14966907031),(602,1148536666665304214),(631,168797668292200872429664898447055129903108),(643,139101979771037),(662,1139531116677685405),(667,127005875314838),(671,36573843357968116377640985),(677,186922681524277),(698,1148546012983910534),(699,972878135497531528),(700,2924887),(705,1148545463832068262),(716,16711983320),(719,13208337187768711503919),(720,1603340298196131908),(724,107598235323379625314820132),(725,517490371887182695882136518664),(729,1639370194458083372),(730,1639378441399271468),(737,1135037413527748780),(740,314470321470415540720478142508),(741,1648378493358686254),(742,1648386740299874350),(750,1144045712428351662),(755,76473708675602634486554776),(770,1927607717301207090),(781,129757942775889),(787,15237573608719084118071),(789,14905536733288342437946),(805,7674768869354344947848),(815,122060287893649),(822,1751936540138848260),(823,11437553313091718209561),(824,1769950938648330244),(825,1787965337157812228),(826,1873515038850056200),(827,126033542186047456325828627),(828,1823994134176776196),(829,1842008532686258180),(830,13134568226422340083780),(831,1878051627853299732),(832,3514653),(833,3547445),(834,1062178850868946647605405974547),(835,1860016886029533206),(838,3252489),(839,83571205636120),(841,1751958533056086060),(842,32040297616812779986280454),(843,14352044320389790793794),(844,163423802254450952530827460612),(845,3219733),(846,13208337187768711176199),(847,999920075635326992),(848,138550612820068),(852,3514649),(853,3547417),(856,3350811),(857,140200551833772),(858,16979525716),(859,3547421),(861,3514655),(862,3547423),(864,3252517),(866,3186983),(868,257522661737839327822798422036),(869,3285287),(871,3350823),(872,14499618272979467206722),(873,14794766178158820032578),(874,1783483730447679532),(875,14942340130748496445506),(876,1819512527466643500),(877,1842030525603495980),(880,815235655193903188),(882,2531609),(883,3121461),(884,27918278760),(886,125350030385157),(887,1265544484197122068),(891,3547447),(892,5172628539432170546952598300327960),(893,93090719443434730103742484),(894,139101979811997),(895,9372008966515296960686),(898,3547457),(899,3187055),(900,119688268305299409180672066),(901,9408866380776995291190),(902,1139536064882180124),(904,21103644603738430964414117323737587756),(905,9408524072565598248979),(906,36573843380487764587225113),(909,3481929),(910,3514697),(911,13208413748962578186278),(912,139102919516314),(913,14610298737421724516418),(914,1878068121400131634),(915,1945622115810689074),(916,14757962780698666025018),(917,15053110685878018850874),(920,17114316911),(921,16783410208714565355257269412828520470),(923,3514709),(925,17114259631),(927,130857454657712),(929,2109625640725028670359478737354774),(933,139103052562460),(937,3318111),(938,80273342496875),(940,3219821),(941,92368775725188),(942,1026900988382969956),(943,80273342496840),(944,954843394345042004),(946,126034501659974905484714052),(947,3449189),(948,3481957),(951,13245230659421577183240),(953,3481959),(955,2941239),(956,37480722203628425615786028),(957,864771401797632064),(959,1134987379439861884),(960,1765480330611507246),(962,1143994578694602878),(965,118757524684933),(966,1860053722890649650),(967,963850593599782998),(968,819735405523927094),(969,1035908187637710950),(970,684627416702812184),(973,13208364209916567396390),(974,544994935452770340),(977,810728206269186100),(978,657604719426961424),(979,75261388078547860724064278),(980,31133566489239492302766102),(981,7084373967159050666048),(982,3416445),(983,1134992872366907445),(984,12581242475300793319484),(987,3383679),(988,1117012568181407864),(1000,257522057164172478927826354196),(1001,887309742174822532),(1006,130857722839185),(1012,127005338443912),(1017,8117436686676624883865),(1018,9150409303414520447096),(1025,484616593549198387544603745687694238883908),(1030,16980312269),(1035,923334691171475592),(1036,11437373174605322534943),(1042,36573843357958767911313428),(1046,139103791849648),(1051,881501563393400308432514744324),(1052,711649014467035166),(1059,8296352310013454361379438493581316),(1063,1148556459015700687),(1064,28412155085398837223964697),(1065,9335115477817450897565),(1066,15385147564608570695757),(1067,15385156568508619440178),(1068,1044962120432017577),(1069,972895730300788883),(1070,1030043185543823513301073674313),(1071,17114652879),(1072,1148549310646378630),(1073,139102986404013),(1074,17114800359),(1075,13909227874932750721044),(1076,36573843348953219870400532),(1077,4464580473187864035348),(1078,11363649242107861958661),(1083,1544768760739938326),(1090,100613770248222),(1097,140202699489415),(1104,1148548761762848927),(1109,140203236188319),(1110,11437553330685045284895),(1117,139101174407344),(1122,257522056942897136030431387656),(1129,864760401983094814),(1134,4464580486933705687060),(1136,36573843348960916988665885),(1138,1035926876180766772),(1140,1148547662855143593),(1141,25692699239116721896177684),(1142,9408839382274747580574),(1144,119687567270473414545522717),(1145,983027757818548728225922727940),(1147,1116972980930379896),(1149,122407650373614628820762655),(1151,1144039658134085701),(1157,995408780232728640),(1165,100067705847862),(1172,1148524020133961885),(1178,68915892976467123343114268),(1183,3894668348258909184143526768296000),(1188,247610980067397176060280905734),(1190,59485062437019034444379789088444694532),(1192,93091900287288364071419924),(1196,846776247090651269),(1197,1540282755446382614),(1198,779213455781740692),(1199,140200686117036),(1200,3416421),(1201,28412966809682178847457288),(1202,11363577188362718978073),(1203,11363577188362450542617),(1204,1148536666665377990),(1205,3383639),(1206,12654934849062871531528),(1207,3383607),(1208,19647073881740212246355976),(1209,1265545583842967574),(1210,25691961310803128658108438),(1211,77078356115904377541337238),(1212,30225580658762184805892100),(1213,113260906135695),(1214,10330568524683647590420),(1215,544759511306613043529272934533),(1216,1544752266052026388),(1217,232759024547822918320613670929),(1218,1540282755446104086),(1219,1396149973036736534),(1220,11437373172956055117855),(1221,31133234447846165530722324),(1222,11363757329598631878676),(1223,12617964806318856790047),(1224,11363464594523139842073),(1225,11363568183911840456729),(1226,1067452076055625780),(1227,12147720312),(1228,119305065267224),(1229,12581143376865792696342),(1230,119308287156308),(1231,1544781406935744532),(1232,3468379745758919294996),(1233,140202498261151),(1234,1044941228167471268),(1235,119307279974472),(1236,2941271),(1237,2548021),(1238,32522202698870588043303341353592679073664773275654),(1239,810717205783543838),(1240,140200014766230),(1241,3416405),(1242,7084117225690567483415),(1243,106115489980583),(1244,1866192158128120523177374324523020),(1245,14429708441),(1246,106115355779241),(1247,12953551017),(1248,1387138925356941332),(1249,136901278269492),(1250,16711122996),(1251,9150274193224595308596),(1252,139103590645948),(1253,262470492037476332793191841836),(1254,139100301492276),(1255,100616656568455),(1256,106115624304809),(1257,846776247359185044),(1258,9408979015856314253487),(1259,140200685994143),(1260,3088693),(1261,1148524018523095182),(1262,105015844151461),(1263,3416373),(1264,139102986543292),(1265,1481701871268839432),(1266,2793781),(1267,25692699239113973116993556),(1268,12581165904211053658180),(1269,28412966877248818111520788),(1270,102762089250996398223433765),(1271,140202229817494),(1272,7969961814377993781383),(1273,139102986403949),(1274,3088725),(1275,1144039658134380649),(1276,8560329682331811217544),(1277,972895730300870806),(1278,3383655),(1279,2941285),(1280,1139532766012637389),(1281,1139541563179573424),(1282,1531270607113969684),(1283,140202229760159),(1284,9371806280889343991966),(1285,14497194141),(1286,12953567401),(1287,2287643992258964013076),(1288,9371635123209427206198),(1289,139101174366365),(1290,3121509),(1291,11437553318590417354790),(1292,972863841443577989),(1293,16711999641),(1294,1387154318989631508),(1295,17614299407966004495187798652459606020),(1296,1148544911861424294),(1297,1387141674270367780),(1298,140200014766233),(1299,12581147876616525348872),(1300,12581147876616525365316),(1301,1396163717401862163),(1302,1396149973036736550),(1303,139100905914525),(1304,3514711),(1305,2810167),(1306,12953510045),(1307,1026926273861558336),(1308,106115624206397),(1309,1540282755446382662),(1310,1026907584580100126),(1311,130857454665901),(1312,130857454641328),(1313,1400671166997774358),(1314,9298230997419579539660),(1315,26297162157928486757777430),(1316,28412966809694825110355993),(1317,106114684543133),(1318,12544240884268099321929),(1319,810733700538114069),(1320,13909259409475521249300),(1321,130857723297873),(1322,9298230997419579277484),(1323,8191210155471250104470),(1324,1026919676791791668),(1325,1026920776303419446),(1326,6937059499670830320067085173669952),(1327,11363577185613537116185),(1328,812120100536059364813488463895),(1329,106115557138606),(1330,7084401004151520624668),(1331,113260906021007),(1332,999920078253449373),(1333,1148538865956675741),(1334,1261083214357930004),(1335,267426484283635819374929559620),(1336,11363577184513824161817),(1337,38386530966984125631946777),(1338,711616574712389655),(1339,257517220870620737397615394824),(1340,756683907134595081),(1341,2810165),(1342,2793753),(1343,1265559329550417942),(1344,26297272838392927807021076),(1345,7748766872050519959116362566647870),(1346,140203706032311),(1347,1535745066797285396),(1348,27808430166941764950343700),(1349,1148544911861538985),(1350,1139538263033618577),(1351,1040437078246555702),(1352,103367843513964111937658905),(1353,11437274089914821238809),(1354,6715326459403781218327),(1355,12101951365465422479368),(1356,1540278906014556182),(1357,10330415389651463372805),(1358,936843839980814476),(1359,716158662482231443),(1360,954848893111279751),(1361,5172564152645967729701880517550165),(1362,84122707066889),(1363,13208332683068834390054),(1364,51177813389013529809865595747207389204),(1365,1400652473018236948),(1366,124825649627337670324174870),(1367,106115624247441),(1368,6715317451105014849557),(1369,12544348967910376710164),(1370,12544348967910376710169),(1371,140200686092433),(1372,12544348966810663755796),(1373,227806659411078104409348145160),(1374,963857191877664901),(1375,15348159487672958091272),(1376,118761685901510),(1377,120411020517574),(1378,9150553435095270719608),(1379,65894058146388948185825332),(1380,17114521790),(1381,140202162528439),(1382,9372062948129113825311),(1383,3468402264857574031380),(1384,869298644079460476),(1385,1026920778719633462),(1386,17114259615),(1387,56826376422338053885018252),(1388,58337718272391713299308598),(1389,102767107247278954608328724),(1390,2941269),(1391,13356163207),(1392,103366240927781),(1393,267426484283635815526437519368),(1394,11363649248705133256724),(1395,8486475169635688054937),(1396,1387212592636117012),(1397,8486475152042495254678),(1398,106115154444445),(1399,12953551007),(1400,102767107193236858792738836),(1401,14899937487),(1402,118761685909663),(1403,14497276111),(1404,1648386740299874343),(1405,122060489293981),(1406,120411020517533),(1407,126035018141776923609833493),(1408,12655029431252921384989),(1409,9372081014208897974367),(1410,12282282007),(1411,12281241623),(1412,1020100375140393981307286749220),(1413,16711999704),(1414,106115624198311),(1415,106115489849489),(1416,12953551031),(1417,127558851551271),(1418,12953510063),(1419,17114710231),(1420,106115490046097),(1421,855787295844065437),(1422,140200686051494),(1423,103366240837765),(1424,8117414171977157157012),(1425,5152177743685497294436784648396882),(1426,118207768871048),(1427,1135023662853726292),(1428,1026937271394050132),(1429,127558852092039),(1430,628931877564583126819287711902),(1431,139654889152577),(1432,17114341557),(1433,986407080079966358),(1434,129756332302511),(1435,12952526909),(1436,12953510069),(1437,1144014369299832886),(1438,120960776331471),(1439,12953493677),(1440,8191210148874180280465),(1441,999899734335545494),(1442,106115154436246),(1443,140200014872726),(1444,96766755176584),(1445,1139532214645030940),(1446,11437373174605322436639),(1447,140200686051478),(1448,102761830983071316857487369),(1449,139101174472878),(1450,12544348966810663952413),(1451,1135011022027219100),(1452,12618036868861838114889),(1453,17114579007),(1454,11438129865654383558678),(1455,11438129865658947002390),(1456,1148544913472061599),(1457,9297978755151536250903),(1458,1148539962448511135),(1459,1135032458745126981),(1460,140202498261199),(1461,1026919679208005684),(1462,1135032458745421929),(1463,1148544910854791304),(1464,26296534923593984560586772),(1465,6752319063033396625460),(1466,17114652862),(1467,140203236188329),(1468,1148544913941913769),(1469,140202632290463),(1470,140202162528415),(1471,106115154444463),(1472,139101174423697),(1473,68916889100672946746400916),(1474,262468981064678267941168398340),(1475,102762421323924269040902169),(1476,1265562078530797588),(1477,27808430103891370167140360),(1478,15384967400829514850324),(1479,15384967400829514850329),(1480,17113669727),(1481,1396149973036507155),(1482,106115154305174),(1483,1391662868097286164),(1484,12544200348019940556805),(1485,869299739899117598),(1486,13909236883231651323929),(1487,14899970193),(1488,981897982156210240),(1489,1144034165945630846),(1490,1148524020469465247),(1491,12102005421855090458632),(1492,11437260579116744433689),(1493,544759510679549846363074347148),(1494,311992928795602618697247981598),(1495,106115489988671),(1496,9408708771287342153758),(1497,32039854998555396720312336),(1498,1148539955602440222),(1499,17114652894),(1500,140202632290487),(1501,9298127387684947132540),(1502,15237433991081509568534),(1503,6896281739058667973788143892611076),(1504,69274064830494),(1505,869298644079050780),(1506,1697874653382606856),(1507,4464580457792821968904),(1508,1148545463832150192),(1509,13134568226422474448964),(1510,37480722217145821701881900),(1511,13134550210374026240036),(1512,12147720299),(1513,107598235323386772811522116),(1514,140203236507838),(1515,8412417914134711181333),(1516,1026940575633997924),(1517,139103590424733),(1518,16711868585),(1519,17114579151),(1520,932341890560434316),(1521,104465886789671),(1522,269902968788186869195566759980),(1523,981902380337037398),(1524,140202632208556),(1525,1531274456948449348),(1526,140202632290476),(1527,10367538587771379154952),(1528,140203706032305),(1529,99135754586070623149162501),(1530,106115624304785),(1531,140202632143007),(1532,869298643810984093),(1533,2089167),(1534,140202162446495),(1535,12953534641),(1536,1148524019999563933),(1537,1148544913472209071),(1538,122060219670551),(1539,15385071003414905503812),(1540,631407757347929367661565386773),(1541,12618036865012607426579),(1542,17114194079),(1543,7895918079571503816727),(1544,12544348966810663755801),(1545,108202698242201286787850313),(1546,84628017489329076144701465),(1547,9150584980637855940760),(1548,4706088535477877643381044008779910),(1549,11437445232199360462895),(1550,11437445226701466550279),(1551,3456759802610970293228846808983953707041439748),(1552,28412966877236173258014740),(1553,104465886994601),(1554,1873515038850072596),(1555,1148538315999994054),(1556,126034243319974085320417305),(1557,12544240884268098854917),(1558,131407076188294),(1559,118761685901462),(1560,419243330046222858619203263263967698673670),(1561,67102983763327300746215558),(1562,8080390061297998364806),(1563,105565263986752),(1564,76171108312835801694470316),(1565,139100301328436),(1566,534854176681308411147693768848),(1567,16980123831),(1568,16979918968),(1569,16979918900),(1570,16979918932),(1571,14899937373),(1572,14020088505352483135548),(1573,63140865368410444705342629295335899156),(1574,972895729294188692),(1575,981901280825409620),(1576,140203236270257),(1577,138549740429433),(1578,99135754586077220420763656),(1579,1148521271623147677),(1580,756690505009897493),(1581,15975623494759893843988),(1582,999917878961954969),(1583,972877035583185029),(1584,972895730301067417),(1585,140200686051485),(1586,255043456596755788029891911700),(1587,12617996332616766644255),(1588,126455112474729),(1589,118757524668551),(1590,108202919607636519910301769),(1591,108202919607636520111628361),(1592,1860038328989687830),(1593,56498842830063912923178385858779226180),(1594,824251101457080452),(1595,98964368818228),(1596,13208620914545437368393),(1597,12618036868861838041110),(1598,1035932380182200488),(1599,37480722203628425615786021),(1600,465523892125557326400555437718122614956036),(1601,272378244514564324466885181462),(1602,10810269458237556883522),(1603,12654934865557425012774),(1604,12101532538946816909380),(1605,85839452097665674579779604),(1606,12148080764),(1607,144294679154210597108698960016868626284550),(1608,38386789365533937760411668),(1609,15200585535083281694728),(1610,106115154411670),(1611,267426484283635822124312592404),(1612,1531276106215890964),(1613,140202498261207),(1614,12617964804669589348377),(1615,869298094323490964),(1616,3088695),(1617,27808430103891370167156756),(1618,1324087980348203017),(1619,9408974485313551302686),(1620,10330415389651731947542),(1621,14899970129),(1622,9297726534876007743512),(1623,140203236507823),(1624,15089819494550180372486),(1625,14765719757),(1626,981897982155882520),(1627,136899466543252),(1628,1535760461839351828),(1629,140202632265903),(1630,9408839381174497566870),(1631,812155769271630212992848101384),(1632,23019331688),(1633,8412282806144481017884),(1634,103374594981762692249214998),(1635,15237433991081979469849),(1636,139103120851101),(1637,232751467765222564116929134614),(1638,15385134050509878386741),(1639,12617982821817683009561),(1640,10330415389101976133654),(1641,140203706007711),(1642,792726454291046533),(1643,17114456254),(1644,26297162157915840696205332),(1645,26297272838392929216364569),(1646,36875853429412795251048468),(1647,22885113960),(1648,139104060186781),(1649,1040457421293019305),(1650,11437260579116945760281),(1651,11363577188362316300317),(1652,139101174309021),(1653,7261734059767735295841604593066048),(1654,761192459732680849),(1655,5172564152340895386132282000187456),(1656,999917328065290399),(1657,15827774829740914409480),(1658,1400671166997897238),(1659,15680200877151237996552),(1660,28412966877252667945951263),(1661,12953452607),(1662,18858582120),(1663,93091900179186579986096153),(1664,14899871837),(1665,972895727280783495),(1666,16712007895),(1667,12617996332616565071891),(1668,972870438513442949),(1669,10330505461644010897425),(1670,1387141674270367764),(1671,8560081976655523029127),(1672,4464580457792821968916),(1673,31133566520765789206003734),(1674,824251650810216583),(1675,6973648475517619568776),(1676,118209782292615),(1677,8560113501852780404871),(1678,954862087519248519),(1679,107598235323386772274618404),(1680,311992929939422357805041467422),(1681,76771438552926975259410462),(1682,96766755192968),(1683,12618036865013211799574),(1684,846850122625723134857041223688),(1685,972895729159970963),(1686,140200686051497),(1687,10330307299411780313096),(1688,8560329699376254730374),(1689,70126220897281482859790470),(1690,4464580491881843695638),(1691,117108257226888),(1692,8523359645637123842215),(1693,215421516141055859897210675204),(1694,140202162569366),(1695,14899847325),(1696,17114341535),(1697,119860794368133),(1698,10330469432297236119560),(1699,10330568530181138620424),(1700,113945243463828613737652292),(1701,8560113505701406646407),(1702,9150292209824074612856),(1703,614088385706306278547459874936),(1704,1819510327638024198),(1705,30830043577577798159613956),(1706,1747451633954234372),(1707,1071983720276615337),(1708,2150158272886700134584118252052486),(1709,138555176222820),(1710,262470492037476332790507159556),(1711,99135754523024077261185092),(1712,106114684666013),(1713,767599900499239686596781842456),(1714,1044931881915957381),(1715,38386530966984125564821529),(1716,7822122094977765023765),(1717,954848886466486293),(1718,524933729228546680282906247193),(1719,120960709165209),(1720,1067474069576982676),(1721,71939646596761015184359593),(1722,6247229765882061438279230744051718),(1723,12618144951404268740681),(1724,2028486098790218399601680219283477),(1725,28412966877254315602550804),(1726,11363577191111095369757),(1727,17614096571487847391846150224063021060),(1728,11437373172956055117849),(1729,28317776302989068642130713966038496449290116964356),(1730,1134998375629815862),(1731,117661570228361),(1732,12544348975607361216585),(1733,140203236565158),(1734,2150187984958800258232302042628102),(1735,1324119320187691014),(1736,118209782268057),(1737,118757524660360),(1738,10330316306611035054088),(1739,10330316306611169271816),(1740,10330559516384411435016),(1741,1950072384023330824),(1742,1878051627853299780),(1743,117108257128581),(1744,227056332455986),(1745,972894627769155717),(1746,2150170654704944627616125928456236),(1747,99135754595085519656919108),(1748,15237433991081509568537),(1749,103374594950219900188172295),(1750,37726427255218218923819748748294928732881879736326),(1751,12617996332616565317651),(1752,1139536056761712694),(1753,122060086575261),(1754,1121515618052923526),(1755,138551351042169),(1756,1139510766987681846),(1757,140203303690438),(1758,36573843348953219870400537),(1759,15089828501747556081668),(1760,139104060407869),(1761,140203236565190),(1762,117661570228375),(1763,1026889990984351774),(1764,15089756444154457636868),(1765,10404369016175280226331),(1766,1144020416680345628),(1767,9408979010350098071582),(1768,1148557008099377180),(1769,2150158273491421285300415744196626),(1770,3813571723627890767800320986483685151341797397),(1771,465523892145832307759323987083322233970709),(1772,1143983578880065564),(1773,9297726534876679028764),(1774,15089733919010300411908),(1775,138546787418164),(1776,8191165085933495566388),(1777,1148524020469506196),(1778,139654956302388),(1779,106115154305177),(1780,122105418783589787358388268),(1781,56494339986559451681841626718876704774),(1782,8043708269823003770934),(1783,8296438960980427272563871908798485),(1784,76170370343991457789018236),(1785,1035947774888738918),(1786,6198790622437203173461),(1787,106115020169375),(1788,106115624247470),(1790,628911625584871536198228303957),(1791,106115154387103),(1792,1148524020670898357),(1793,106115020169373),(1794,140200686035113),(1796,140200685994141),(1797,140200685936797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x349c52a85951289 0x1cbc090829712d6 0x29341da88c114c6 0xaf459c89bf167e) (w 0x222c2a6847f1222 0xa161428dfc87ab 0x23626fdca4d118d 0xa16285828519de)) (q (w 0x24ea703c21b14c5 0xa147028e0d8c2e 0x175c19a4e0f9bea 0xe2c15e865d174a) (w 0x384e2dd895e9c23 0xaf42cd865d0bde 0x1fb406f87e50df2 0x187424e84890ffa))) (q (q (w 0x11fc5918df50a16 0x2b1a37cc2851c1e 0x225270ac00f001a 0x3844418850f1ba6) (w 0x257a708c8910a16 0x385e1d883b7055e 0x25ac2478e111939 0x187c3cc87971366)) (q (w 0x293c60480cb01b6 0x383c5918df50df2 0x1be623f844108fe 0x21e2551c50b1545) (w 0x142c5bd882f1bae 0x2a8c4378155035a 0x26cc4b58493091e 0x222c30f87990f2e)))) (q (q (q (w 0x8aa551c6f908fe 0x90411c88e900d6 0x257c10085bb16f7 0xe1415e889b0b36) (w 0x166c5bd4c098712 0x257c41082010b76 0xe241c282bd066a 0xedc1da8c0901be)) (q (w 0x1be45518b31057a 0x16ec2b046f9850a 0x383e2cd820116f7 0x384610289a514c5) (w 0x1e8470cc6f71311 0x292c30f884d1c37 0x229c06f882b1bb2 0xed41db83591c22))) (q (q (w 0x1be449d82bd0b36 0x16aa37ccaa3050a 0x9042fb83c700aa 0x1be422045ab9c1e) (w 0x185c49f46f988fe 0xa1437c88cd08fe 0x6bc1868350927f 0x1dec046817f03a6)) (q (w 0x1bc038806b020e 0x2d844678a5d1a4e 0x375c40a88351a7e 0x185c44788c701be) (w 0x314461850b08fe 0x25ac24783c71c1e 0x11fc3cc87971366 0xa1449f88cd10e6))))) (q (q (q (q (w 0x902142c6f911b2 0x187a37cc3db00de 0x104428b4285850a 0xa14220440f881e) (w 0x179c527428588fe 0x26f41d644118912 0xec252ec37d127f 0xcdc4de4aa39736)) (q (w 0x24007875a9c3b 0x26cc52688789c3f 0x388623f861f0f32 0xcdc4af89bd0769) (w 0x3884711ce17068a 0x183c43f4e21850a 0xa147108e231c4b 0x6cc18889bc9c43))) (q (q (w 0xd1c2828a130762 0x3146f280df1056 0xec41bd89bc9bcb 0x26f45bf4e27876e) (w 0x389c5bfc33716a6 0x222c6f284409c53 0x3886142847f1c42 0x195a606cc0d16c9)) (q (w 0x38ae2a186430bbe 0x28bc5fb8be911d9 0x2d2c715833b069a 0x184c44780df102a) (w 0x6440ea433b8a16 0x110204ec12f013a 0xa1446c847f0676 0x36c3f741919c42)))) (q (q (q (w 0x37ba19dc88d050b 0xdc252444188fe 0x32c0898d470cf6 0x372425248ed88fe) (w 0xd8c0908b4d1456 0x243a6e4cd21082a 0x41c0b480551a52 0x34a623f8457094a)) (q (w 0x37be004800d1be1 0x37c623884cb0a89 0x123c710c61716cd 0x199c30f87991366) (w 0x862716c19108fe 0xbbc1b0856b8ad6 0xd42717c49f05da 0x60c0d981d30722))) (q (q (w 0x12946f7810709ea 0x11fc6e48c8f089e 0x206442583a10a16 0x95a1a8c8a50586) (w 0x1974718c3990722 0xd442668def0baa 0x34fc5b3890f1c1e 0x1d5c40c884b081e)) (q (w 0x110417382c31052 0x22fc45280df019e 0x743338b2f1112 0x124c24780c5078e) (w 0x1e5c37b89b312d6 0x38b430f87a10f32 0x644285847f0096 0x1336193880e86a3)))))) (q (q (q (q (q (w 0x2562719c6670321 0x4ec10d877f0672 0xe5c4d882f90282 0xf9c54589429c6b) (w 0x38de4878a8b87c2 0x28944258dd7121d 0x124c24780db100e 0x1e643cb89b312d6)) (q (w 0x255c716861f114a 0x11fc1a88e3311f2 0x38b62db856086a3 0x38bc1ad862b0e49) (w 0x405c8a2b094a 0x60d680e31a76 0x372205cc3e90949 0x1d7a071c5130a1e))) (q (q (w 0x38be0068009001e 0x32f2719c5490ab9 0x349c4984cbd8732 0x38ee30983509c73) (w 0x293c3f280df0fd9 0x38fe06d87fc9c7b 0x123a1ccc3991805 0x187c3cc89b31b72)) (q (w 0x862601c35108fe 0xc2c22b8459070e 0x135c3158d21048a 0xc2e36689fd0f1a) (w 0xb5c18a874b1c55 0x142c526830b0aa6 0x1e5c34183510c5a 0x11043ab840f032a)))) (q (q (q (w 0x123c00e82e70cf2 0x26cc24980cf0096 0xb0c40c847f0f32 0x187c3d086f71806) (w 0x41c71c430b8322 0x38ac5178cbd0732 0xc2c386884107b2 0x1c3c3ab8819081e)) (q (w 0x65452c84410586 0x1e8437b804b0a16 0x123c00e879712d6 0x187c3cc89b30926) (w 0xd4423f81911c76 0x293440d401d9806 0x7452c80df1042 0x1e644d98493091e))) (q (q (w 0x7623f8e3b0c3e 0x2e20c8c5c50cb9 0x183c1a8430b8246 0x2934488401d803a) (w 0x183c49d43999366 0x187c3cc801d0732 0x190a00ec35108fe 0x28bc4314399945e)) (q (w 0x124c71e85050d66 0xe5430f87991366 0x31ba1ecc47f0cb6 0x296444a848f15ba) (w 0x173c44e854d08fe 0x103e2e2862d18ee 0x135e5da8a4d1b9d 0xf4c1c383ef0249))))) (q (q (q (q (w 0x375c2e789071ba2 0x123c06f84d70a1e 0x26cc4b589fd0926 0x103c30f87990f2e) (w 0xb9423f86570b8a 0x741ec8155035a 0xf6628583511c76 0x1e12207ca2f1c55)) (q (w 0x5a414a806f02fe 0x24446eb884d0262 0x37c41585051a2a 0x25ac249848f018a) (w 0x187c3cc87971366 0x222c47e8b23114e 0xd4471d801d07b2 0x20a200ec50b08fe))) (q (q (w 0x22a21a8c84b1c6a 0x14fa1ecc8331802 0x32743f244d788fe 0x36ac33d453f9026) (w 0x25f40af810901b2 0xc41ff462b8242 0xbc401e867301b2 0x25ac31581bf1456)) (q (w 0x1e7c37b86ab1366 0x187c3d087990f2e 0x305a315c12109ae 0x1c3624e86cd8912) (w 0x1384387c50b0c3a 0xf62591c01d0e97 0x184c4098cad0cce 0x246a1eccb2302aa)))) (q (q (q (w 0xf6600e83d909da 0x243a197c613065d 0x2ed600a840d0c26 0x25ac38e84950002) (w 0x1e5c3cf86f71366 0xcbc30f87a10f32 0x1d443a9869b0d96 0x13a421784330e9e)) (q (w 0x133c23f8d210a2e 0xf640aa804b003a 0xa3443940019646 0x231c600883a851b) (w 0x1a6e30b88cc865f 0x18e4598801b0abe 0x25844b584a51a76 0x123420287190e2e))) (q (q (w 0x327a00dc47f065e 0x1b2e07887f3067e 0x185c51b8a2915b5 0x11fc197801b0d96) (w 0x381440a401b89c2 0x158200dc01b101e 0x166c2a182410bd6 0x115c333801a865f)) (q (w 0x184c694401b88a6 0x10123a8c0f10e9f 0x19b43a8881b079e 0x1c742528123023a) (w 0x187c3cb879f12d6 0x114c00d82cd0e8e 0x7423f800108ae 0x61ec8b230096))))))) (q (q (q (q (q (q (w 0x6e3098e0511ad 0x1ac5b38205065d 0x3a42858c8d0efe 0x31424a83c701ea) (w 0x25ac3cf871d0e9e 0x1e644d9847f0f2e 0x13ac69086130c3e 0x133c270800109da)) (q (w 0x6591804b003a 0x203c07886670519 0x2052146c4ed0a16 0x1524537432f8cce) (w 0x28dc5db88cf07ce 0x11ac31c8617119a 0x138436588c70a86 0x74591850b0cce))) (q (q (w 0xcbe702832e87b3 0x74276828d07b2 0xf6648d828d9646 0x20a23a3c6cb186d) (w 0x1d1e3a3874f8c26 0x129401e8bb50d31 0x1c745a68a2b092a 0x1e7c37b89b312d6)) (q (w 0x187c3d087990f2e 0x10bc219874706c6 0x12c270847f0496 0x1f5234cc12102aa) (w 0xc8c1d4829f173e 0x374c6c682131396 0xf416480dd092a 0x20640718a2b094a)))) (q (q (q (w 0x1bdc4d9896b169a 0x1e843cc87970e0a 0x6c1b181db0c3e 0x484646869909d6) (w 0x4289828d07b2 0x142c23f804b1646 0x600e84cf09c2 0x3c45f486171705)) (q (w 0x1dea00dcdf5101e 0x1acc61140dd8cce 0x1dea071c34914ca 0x1acc06082f9043e) (w 0x6cc1718273168e 0x274a139c959036e 0xa361ca86b30672 0x52c19c80c10365))) (q (q (w 0xbec17c821f0436 0x38c139414b851a 0x3c4365866704e7 0x1bc68b82e2853f) (w 0x4d44e7432383fa 0x2c8c14f832e87b3 0x138428584ed0036 0x52a00dc001003a)) (q (w 0x2ee446b8825018a 0x6543098e3506a2 0x41c4d8414b893a 0x235c412884b1a22) (w 0x184c70288d703ca 0x1a3c0a5874f01aa 0xbd432d414b991a 0x1acc191877e853f))))) (q (q (q (q (w 0xc8e17e82f90256 0x5a43ba805519e5 0x250c14f8aa707ce 0xf3419182110442) (w 0xa7e6ef8d15121e 0x3a407a83d90efd 0x32340a58613053e 0x138428580010036)) (q (w 0x18ac6904001803a 0x133c2748709082a 0x6e26b8457003a 0x223a0a5c95f0769) (w 0x21bc705829f8cce 0x400e84ed1022 0xcbe711888e8647 0x263c0838cbd1061))) (q (q (w 0x32bc44e88e51a4e 0x12521a8c89508fe 0x133c6e480cd079e 0x135e275847f0616) (w 0x135c64483cd1875 0x1e8437b88911022 0x1e7c38e87991366 0xcbc30f879712d6)) (q (w 0xc8c452889510de 0xd442078001003a 0x229430f879712d6 0x74270850b0646) (w 0x364476432f8002 0x133c20a8d21104a 0x2440e14351803a 0x2460668199023e)))) (q (q (q (w 0x2442ac87670d71 0x26cc42e4091891a 0x152423f8af10333 0x152404888951136) (w 0x22442da8bb7113a 0x2294307889b04b2 0xe54207409189d6 0xfa406643958cb6)) (q (w 0x26cc38e8495080a 0x135e23f87990f3e 0x23ec3be80910d3d 0xe5440884eb03b6) (w 0x144c32d83590d66 0xc8c4528de1135e 0x4448832f111a 0x600e84e10a16))) (q (q (w 0xf341eb803700cd 0xffc252815d03ba 0x3484346811302b6 0x125427484cf0e12) (w 0xacc12b409188fe 0x372c3424323854e 0x125400f86731456 0xb9c161844105b6)) (q (w 0x1a0c37b879f08fe 0x1ac43cc89b30f42 0xc408c83fe865f 0x5841d382de8063) (w 0x18ae0898cd08b6b 0x1a364148e231029 0x10cc3ab8cb10929 0x145e2678d210a2e)))))) (q (q (q (q (q (w 0xb343a6832f0e91 0x11fc17384cf0a2e 0x1fc2197c7991366 0x3442347c7e51c16) (w 0x22a234cc11303ae 0x1a7e43888131c16 0x1ac64078c6310e5 0x1ae67058a251069)) (q (w 0x1ac435c8a251015 0x16423746b98d3e 0x1d0438d84050812 0x47c46383e9094a) (w 0x6b423f848d1962 0x28da02cc4e902aa 0x11be1e38be91c1e 0x2edc38d8da7119d))) (q (q (w 0x11ac23784950e6a 0x1ac423f8543118e 0x382c02c846f8d3e 0x1a7c35886b909c2) (w 0x1645dc881480b3 0x13a420a86970e5a 0x6b4000801d099e 0x142c35c851302aa)) (q (w 0x205202ccb230d3e 0x1646ed8bb9072a 0x74270850b0d3e 0x145a35cc66700b3) (w 0x32242068405006e 0x1e7c38e87991366 0x1cb66dc88be806f 0xf9c2078caf116d)))) (q (q (q (w 0x11ac457872d080a 0x142c35c88bf0a86 0x187c3cf871d09c2 0x47c05c4747803a) (w 0xb641e78ddc8173 0x11fc05c8125092a 0x1d260d68513082a 0x22223a8c395194d)) (q (w 0xe544874753872a 0x10141ca8a8a8eaf 0x10bc21987530eae 0x1ae43a885130496) (w 0x133c270850b0e8e 0x1e7c38e8155035a 0x1ae600e8b230c3e 0x31bc3a3cbb71045))) (q (q (w 0x171440d860f1042 0x1ae433388290cae 0x16430f879713fa 0x1d2443c40598a16) (w 0x1a0c18f8155105e 0x25ac3cc89b30f42 0x20ba35cc61f0f2e 0x22fa3a8c87115aa)) (q (w 0x329a3a9c8a91c46 0x1d443a988d30756 0x21c45dc88728eaf 0x1df65dc88d68ecf) (w 0x183c51b84d70c3d 0x2ee42a188c708d6 0x144c3b387530efa 0x6b4270850b0eae))))) (q (q (q (q (w 0x1642768b2302aa 0x2b5435c44d7803a 0x14dc42146b990e2 0x1164252856d020e) (w 0x241a3abcd2108ae 0x12941f786570b9e 0x1d243918673023e 0x1cb451287570a26)) (q (w 0x1804163801f0d72 0x25ac4fe8d7d05be 0x1e643cb86831366 0xc7c470861f0f42) (w 0x37c27684eb09ae 0x2c8c0aa81ad00b2 0x74267850b08fe 0x18f416c40598002))) (q (q (w 0x1e843418037091a 0x349c1b88d5089af 0x4844c488fb05de 0x150c235887909ae) (w 0xb0c23f82e709c2 0x1e5c4b587a10dee 0xb9402584e90c3e 0x142c00e800100b2)) (q (w 0x1ae670588c689af 0x2704336832b1aa9 0x12341e683cf1862 0x187c3d08683006e) (w 0xb940258d2108a6 0x206a396c4e9099e 0x47439686b98d72 0x133c6908457094a)))) (q (q (q (w 0x1e5c4b5847f05ce 0x12c00d84e90c3e 0x74000805905ca 0x110416c44d789ae) (w 0x133c28984150c7a 0x1a0c172804b0586 0x1d5e274861f0f42 0x743ab866709ad)) (q (w 0x1e3226bc00100b2 0x19c439586c70ad6 0x125407080cf0882 0x12941b8836d0866) (w 0x4844c4824b05de 0x133c26b832f0a26 0xb0c23f82e7003a 0x1e8437b82e50096))) (q (q (w 0x1e5c4b587991366 0x135e00080590c3e 0x1afc3c6855303f5 0x1a1433d866d0e56) (w 0x7c18c819b0652 0x13b44e082d9092a 0x1a0c4d984d701be 0x1e843cc87970f3e)) (q (w 0x187c17382c30096 0x11fc000805905ca 0x95a000c01d099e 0x236202cc393071a) (w 0x13b46e643198cce 0x418c8001003a 0x47439689108633 0x34844b58457094a)))))))) (q (q (q (q (q (q (q (w 0x187c17387570f2e 0x11fc46c86cb114e 0x20ac27484cf09c2 0x6c404801d09da) (w 0x199c00088fd0632 0x255c0a988a68037 0xd1c713431991b2 0x135e70e8368871b)) (q (w 0x20ac34c884d1546 0x236418c80db071a 0x230400d89571116 0x255a18cc0011012) (w 0x400d856b8c26 0x6400f85b48d0b 0x1a0c355801b0522 0x125400088fd0f42))) (q (q (w 0x1e644d9847f01b6 0x2a403e42918c3e 0xd640d083a904c2 0x1a4435682ff02fa) (w 0x644a286730442 0xb140b082df0ada 0x35f40f2831f0c02 0x41c08b810d0522)) (q (w 0xd4422b8459094a 0x36c41284950866 0x25ac4fe8685114e 0x1aac34186b71366) (w 0x1e843cc87970e0a 0x11fc40483190c3e 0x23f4445801d099e 0x24fa054c0011182)))) (q (q (q (w 0x38a446c41a18302 0x183c47f42619182 0x8dc14d83a88523 0x7cc16a835d03c2) (w 0x1a245e781f500ca 0x338c339866d1276 0x10344a280cf0442 0x10cc69380b9092a)) (q (w 0x133c1258911085e 0x1e84382815511fa 0x1c743cc89611366 0x284403780130f3e) (w 0xf844608131109a 0x1e5c4b58107094a 0x98434288a70c3e 0x222c00d89570152))) (q (q (w 0xb5623f801d0002 0x13ac18f87491221 0x4c442682d50633 0x1a0c0aa88c1099e) (w 0x25ac3cc89b30f42 0x1a14453861f0f2e 0x6c4ab80a904c2 0xb5600e80011116)) (q (w 0x10bc21980371221 0xd4647e84cf1a46 0x2444217843318e5 0xd4418c88fd0496) (w 0x554267847f05aa 0x1e644d987a10d06 0x1e7c38e879712d6 0x98434288a70c3e))))) (q (q (q (q (w 0x222c00d89570152 0xda054c01d0002 0x114c47e89110522 0x229c30f80a90a26) (w 0x400d89570d0a 0x236201bc47f003a 0x2ba41d840a982a6 0x20641ac88d91bca)) (q (w 0x2bba130c2c31312 0xb6446c8291862a 0x213419780df1afa 0x1e8437b868304c2) (w 0x1a14453861f0586 0x23f400d8957006e 0x600e80011116 0x2d200dcb4f1369))) (q (q (w 0x46469a401d81c2 0x2d651781b2806f 0x21cc69a8107169d 0x184c447426190e2) (w 0x118c32b42d591ae 0xcbe69687528633 0x21c443983ab1111 0xd762df897686a3)) (q (w 0xe662ef85d70731 0x19ec2a983070f19 0x125416d82d910da 0x22045f1879a860f) (w 0x1acc1e08b750b8a 0x1166307835d10fe 0x23322dac1950d3d 0x223a2efc89b126a)))) (q (q (q (w 0x2ac43f746859c16 0xebc7038b1c8d97 0x2054395c385057a 0x185c7018a368e5b) (w 0x1cac3f847498d0a 0x38f4365872d01aa 0x123c5678df50e92 0x44ad873d1366)) (q (w 0x41c00d472b88fe 0x22a4702888c8037 0x2d3c00d87f08e5b 0x1cac00dc72d020e) (w 0x2b84584472b9bea 0x24a40ca82d501c6 0x31424686170bbe 0x389a071c5b5032a))) (q (q (w 0x185c56d45df867e 0x16d423f80e30bbe 0x38e6fa86851bea 0x16d640a84ed186d) (w 0x388c45245df9c0a 0x223c71e88111566 0x25ac4d980e30bbe 0x38e6fa895b0e7a)) (q (w 0x38a2efc113135d 0x37d4000872b0036 0x1fb470287f08037 0x46fa801b006e) (w 0x38146fd88cc8037 0x256c39e89b30c2e 0x1a1613080e388fe 0x231c2a48199091d)))))) (q (q (q (q (q (w 0x11fc30b870b146e 0x41c5a78537119e 0x1a16130872d0d0a 0x9843968d2d111d) (w 0x65407882728e17 0x205427682d484e7 0x13843968e0504e6 0x986130870b0d0a)) (q (w 0x14a41c58cbd1bf1 0x34d40838121105e 0x28da139c87310de 0x33bc46642d58c2e) (w 0x381441a85290c2e 0x15f2071c0e30242 0x233c19c821d0b2a 0x15640f9854905c6))) (q (q (w 0x1a6c23f8ceb1612 0x13b431c881505aa 0x25ac7028c37118e 0x1d043b9873d12c2) (w 0x3c42da42d592b6 0x38c70282d50b6b 0x5fc14a42d58002 0x12844d688150d0b)) (q (w 0x26cc4b0896b15b6 0x28dc65f87190e2e 0x1ac3bd8617119a 0x11fc0b4805500de) (w 0x16d44638155035a 0x47409188350a52 0x381416a81070242 0x98413980e309c2)))) (q (q (q (w 0x123a071c0010036 0x30244d9854d14b2 0xaf463383b50e7a 0x229440884ed1762) (w 0x38c4478e231c16 0x11fc00d826104e6 0x44c403401b8002 0x246c4d886131096)) (q (w 0x6c3338d35020e 0x3ec3ca40e38002 0x305a130c7e501da 0x1fbc08988330a52) (w 0x177c69a4273893a 0x38e00080e30fda 0x6c3f6866707e1 0x38e00080e3006e))) (q (q (w 0x1d7c41d85290d09 0x16d62ca8dba85ab 0x11ac2a185291086 0xf8416a83e7081a) (w 0x5a4035806f00aa 0x14a465542d5820e 0xb5440d880b081a 0xb56083816900aa)) (q (w 0x123c30b861316cd 0x11fc30f87991366 0x31da2efc01b0cce 0x26cc44a847f149a) (w 0x199c2ef861f0f32 0x28c425045df8036 0x2a9c1f3869b8eea 0x243c10882211286))))) (q (q (q (q (w 0x184c45f8ddf1b0a 0x34d40838c8d08fe 0x1c2e000801b0cce 0x12541f180cd05a9) (w 0x6b423f8e21121e 0x3362708c8d02aa 0x10cc2728c8f121d 0x31407884951052)) (q (w 0x5540d6847f019a 0x25ac38e84a10c26 0x48408e81231366 0x34d43cc87970f3e) (w 0x199c23f870b0c3e 0x177c000801b01c6 0xf8c6e98dea819b 0x2a9a16ac4e508fe))) (q (q (w 0x227444a88e50d36 0x31dc47482fd0422 0x22345a385bf0566 0x41c452886f08fe) (w 0x6c33380cd1a6a 0x103c408469b8002 0x32f4250889505aa 0x1e5c29489b312d6)) (q (w 0x48c30f88310f32 0x41c34d8121023a 0x138406688a51a6a 0x5540d686670bbe) (w 0x423f801b01c6 0x33600f83668037 0x7ba05dc2c70175 0x18dc271878d0aa6)))) (q (q (q (w 0x124c24a84a1003e 0x38e4e082d916aa 0x124c16d83070199 0x7d416b40cd892a) (w 0x1c921b3c31d03df 0x388c40345df89a2 0x1a6e15783b48c6f 0x41c4da8b9b05f5)) (q (w 0x1a3c34f870b8226 0x187c3cc89b316aa 0x37d423f80011a6a 0x18dc3f8468f8036) (w 0x34d434787530e16 0x68231bcdf50002 0xb5424941a1866a 0x1f9471e8b55019a))) (q (q (w 0x14a40e98cbd0342 0x25ac3f38d630942 0x47437b86831366 0x1e643cb81070242) (w 0x12c3f88d350f42 0xdc161861f05ce 0x423f863705ca 0x6866fa801b059e)) (q (w 0x149428d85bd1969 0x1a3e282835c8c6f 0x1a3c35986370cb5 0x38f4403850512ee) (w 0x41c16780db0676 0x6840008d350cce 0x15bc3ff46378036 0xbfc2e282110442))))))) (q (q (q (q (q (q (w 0xd7430086b30782 0x1a3e30787fc86bb 0x201c249854b060e 0x1f9416a87f68e57) (w 0x201c389872b06ba 0x1a0c0838df50fde 0xec2a589fd0f42 0x1e5c4b584a10cce)) (q (w 0x124c27080011a6a 0x1e644d9847f0c6e 0xd7600d81a10c3e 0x1384244861d04e5) (w 0x1e644d9847f0926 0x250a139cd350c3e 0x212a389cb6719c6 0x15bc421472b9362))) (q (q (w 0xbfc2e282110442 0x16fc30086b30782 0x3362a589fd019a 0xf344218ce31b8d) (w 0x202c4bb80cd07ce 0x41c6fa872b15aa 0xec1f087a10d06 0x1e5c4b584a10cce)) (q (w 0x11fc24984e1092a 0x44c30f87991366 0xd741398d35021a 0x400d81a10c6e) (w 0xea41ac82fa819b 0x1a2c36c8067053a 0x2524338867915ca 0xb1416f8161003e)))) (q (q (q (w 0x35f418f82d503ca 0xd740868273019a 0x18dc24984950866 0x1a0c3558705020e) (w 0x1e644d9854b0f42 0x1e5c4b584a10076 0x68469a847f0c3e 0x682033c0010036)) (q (w 0x32f420740cd8cce 0x201c1aec50504e7 0x1f942948107019a 0x1e8434182c31afa) (w 0x34d409087e70c3e 0x19c01b801b0342 0x318c41140678002 0x29346618ce3119e))) (q (q (w 0xf8c1f486730e12 0x6b423f83e107ce 0x330425040cd82aa 0x1a7c35886b9019a) (w 0x384067800108fe 0x336033801b01be 0x2840db85030019 0xecc12b82a904da)) (q (w 0x119c19a81810306 0x276c65e81d30cba 0x20bc40785290716 0x189439240a190e6) (w 0x29346e981a19af2 0x1ae41f18709091e 0x4844b584a10142 0x1e643cb8673020e))))) (q (q (q (q (w 0xb0c30f82e71a6a 0x6b4000847f019a 0x38406780c502aa 0x336033801b01be) (w 0x332136c537119d 0x25fc3d540cd99be 0x35c45a3454b8256 0x146c5d0854b12ee)) (q (w 0x2d2c40a83950a4a 0x1a7c6ed83ab15aa 0x152e657840e8757 0x235c46785291696) (w 0xf9c3468e0b106a 0x25ac05084a10d72 0x34d43cb81070242 0x37c06683ab0c3e))) (q (q (w 0x6c000847f018a 0x22401740a180ce 0x146c03780ef0012 0x1dec1e382070a4a) (w 0x125440a8adb08de 0x1cf427089b31a5a 0x4ac09a895b159e 0x1a7c358847f020e)) (q (w 0x2b6c1e38e0e805f 0x2882044c47f092a 0xf841f388cf151e 0x224397896b0942) (w 0x1ac435c847f1c16 0xe1434d40898d3e 0x3340448814819b 0x1a7c358802f168e)))) (q (q (q (w 0xbc66f8b54805f 0x19c00d800108fe 0x25ac071402f8142 0x1e643cb86831366) (w 0xbc161861f0f42 0x6b400d800108fe 0xbe050806702aa 0x9b2044c60f15b5)) (q (w 0x1cbc4b584a107ce 0x22446b40e38112 0x256c39e89b3065e 0x231a1d5c35108fe) (w 0x2d1c06688d701c6 0xd443a983ab020e 0xc1c4bc40cd88fe 0x124c24a801f04be))) (q (q (w 0x1a0c4d989c105b2 0x1e843cc8797023a 0xb0c30f82e71a6a 0x11fc050802f019a) (w 0x5540d6801b0002 0x1c24247402f80ce 0x28623f83e31ba6 0x2224407850508b1)) (q (w 0x16d445b40cd90e2 0x38e1f088af07ce 0xd462828d7112ed 0x206c1f385371045) (w 0x38c5a38e3706a2 0x1e5c4fe8107019a 0x37c06286670c3e 0x38e294835c819b)))))) (q (q (q (q (q (w 0x16542e782b30bdd 0xf9c5db894286bb 0xb945b1890f0a52 0x20ec29482728757) (w 0x14142a542738a0a 0x6cc1888b7488df 0x28b22a5ca2f04ae 0x16d610c86d906b6)) (q (w 0x9fc51788630a95 0x183c42083670b6a 0x141416180e31086 0x1bdc1d5827307ce) (w 0x1b1c33c87a10d06 0x6b401d80e10ce2 0x41c33380cf02aa 0x12840668121018a))) (q (q (w 0x11fc30f879712d6 0x6c000802f1a6a 0xf9c3a3427380ce 0x9cc405881b0a52) (w 0x128406f80cd0242 0x11fc30f879712d6 0x6c01780011a6a 0x9ce0068e1e819b)) (q (w 0x27f40838459101d 0x26cc066849309c2 0x1e5c33388890f32 0x469a847f0c3e) (w 0xb5443c43ab805e 0x21c43a8811b0756 0x124c01d8155035a 0x128406687991366)))) (q (q (q (w 0x11fc30f879712d6 0xeae03380011a6a 0x2eaa22cc00d1bd9 0xd3413d851b01ce) (w 0xe3c4bb839506a2 0x2d1c5e081b905f6 0x124c270890f115e 0x152e40d810708fe)) (q (w 0x24c2312c713117d 0x18946dc85370c1e 0x41c2a583e7079a 0x152e23f849507c2) (w 0x22bc1f68537120d 0x374c00f86730e46 0xc7c27282c705be 0x6b41d5854b1afa))) (q (q (w 0x1e84341810702aa 0x25ac25086670076 0x19c0008d350f2e 0x33424a84930866) (w 0x187c3cc89b308fe 0x25e21d5c01b005e 0xc1c2a5c01f063a 0xb0c08e89c105b2)) (q (w 0x33424984950756 0x25ac250803b0cce 0x1e643cb86831366 0xbc30f8d350f42) (w 0x6c0338155035a 0x95a00dc00108fe 0xf54706402f86f6 0x37dc415884d09da))))) (q (q (q (q (w 0x2a44ab888b1c06 0x6c46c888b114e 0x2a65aa8dd880cf 0x3361f385371289) (w 0x26cc05443079116 0x230418384a10e7a 0x37f40d040a988fe 0x38433987090142)) (q (w 0x47417382c311fa 0x12841f187991366 0x2a430f879712d6 0x34d4083891108fe) (w 0x28600d800100ce 0x125424984e31ba5 0x26cc4b584a10142 0x187c08e87990f2e))) (q (q (w 0x244447e847f0152 0x40338d35020e 0x2d145a940a18036 0xf344bc40a99c4e) (w 0xb6424a801f04be 0x1e6434189b31382 0x187c173811d0f42 0x379405488c10586)) (q (w 0x41c48880a112ae 0x11fc46c80671a6a 0x6c47e888b0002 0x6c2b5866700cf) (w 0x28bc59082568143 0xd9c2da827f0343 0x214c2df85b71276 0x14144a282c31116)))) (q (q (q (w 0x24441f3866712ae 0x1a0c37b8121109a 0x37c41580c50f42 0x38433886c70cf2) (w 0x1e5c4b584a10076 0x19c69a847f0c3e 0x229c06788fd0002 0x244201dc01b0142)) (q (w 0x222c01d88c1019a 0x25ac2508d35020e 0x11fc00d861f0f2e 0x183c4ab40018002) (w 0x424a88ff0cce 0x19c30f87991366 0x124a000c47f0036 0xa0410c401b988e))) (q (q (w 0x19e1e784088077 0x21bc000861318a5 0x3360c08a5c8143 0x198400043078366) (w 0x112415d808c86cf 0xdf418381af075a 0x179c58140cd819a 0x80c3a7850b019a)) (q (w 0x3365e182e303fa 0x122406680d507e1 0x201a066cc37018a 0x25ac018430782a6) (w 0x1e7c37b86ab1366 0x187c3d087990f2e 0xeb6172804b0757 0xd9c59c8153117d))))))))) (q (q (q (q (q (q (q (q (w 0xc1c1d683d58142 0x19140508367019a 0x30dc24e861d0002 0x10443f640cd86ce) (w 0xfc626b8e26875b 0x20c41d683ab111a 0x224444787ed114a 0x28430e849d019a)) (q (w 0xd9c00085150a16 0xf5401b8306819b 0xc1e06680a106ce 0xc1c1d5c367186d) (w 0x19841c688a4860f 0xdc446888f1c7a 0x18c44a43ad8fda 0x256c3a286ab02b2))) (q (q (w 0x78c1f888310226 0x2e041c687cb1022 0x22341d68367114a 0xc1c44787ed006e) (w 0x3360508001019a 0x12740a98df71605 0x2841b380010c8a 0x1ac0978168860f)) (q (w 0xf560948684875b 0xdf2183c3070755 0xabe1d883b7055e 0xcdc208c9bd02a1) (w 0x2292224c2af068a 0x20c422484d78cc2 0x428a8307111e 0xe0401743078142)))) (q (q (q (w 0x250c3d48938805f 0x8dc3f481f3040a 0x76439986a08ad7 0x2d8c2b580710fc2) (w 0x5441ac828f1096 0x243c4de8b39076a 0x2f0c19e833315a2 0xc1c1b389bf0682)) (q (w 0x2b8a066c0a1019a 0x3341d541d98b5a 0x8fc2cd820e819b 0x166c2f743ab846e) (w 0x2bc22b5c89b132a 0x15345268733033a 0x319c39e89b30ad6 0x2d4c1ac82970242))) (q (q (w 0xedc1da888d1022 0xaf461f88311426 0x225433088a50892 0xc1c066888f08fe) (w 0x1022050c0010142 0x3361e78495002a 0x19ea0cec3cf1afd 0xffa183c0cb01b2)) (q (w 0x1d7a2b5c495079a 0xcc20445b587aa 0x1e5c4b583e9094a 0x33231bc79f0e3a) (w 0x1e7c38e87991366 0x1a162148856819b 0x25844d985490309 0x433280a0830b))))) (q (q (q (q (w 0x212c61f88348143 0x1a366d889388d17 0x14dc46783f11285 0x4c433086650d37) (w 0x15cc01c801c8d3f 0x26cc4fe8aad092a 0x11ac20287190e2e 0x1a2c34f854307ce)) (q (w 0x55433286610c9a 0x145428580a108fe 0x22a200ec4e10002 0x112445f464d8892) (w 0x20cc33286611152 0x428a874b003a 0x1a6e1f3869a803b 0x7434fccdf091d))) (q (q (w 0x1bc2da401d88fe 0x206c41d813102d2 0x237406280df1a2a 0x145428580a108fe) (w 0x16d6000801d09c2 0x1a7a350c0c502d1 0x1fc22dac47f0b6a 0x1f9c358c80707e2)) (q (w 0x13842da870e8d73 0x23722dac47f0d3e 0x16d4457469f8676 0x11c42a1401d803a) (w 0x10bc552840c8b6b 0x31443c8637024a 0x25ac38e8495091e 0x1e643cb879f1366)))) (q (q (q (w 0x21c4417861f0262 0x11fc00e80291bea 0x428685150142 0x16452b8256803b) (w 0x49633280008053 0x18de51b83f116cd 0x383c387c05905f5 0xf1c33286370262)) (q (w 0x18de000801d06ce 0xd9c345c6650d15 0x18de00085150c6e 0x1932389c2bd1495) (w 0x20cc1b388bf0cca 0x18de00085150c6e 0x6400f86fb1535 0x2840a183ff1b7e))) (q (q (w 0x14342198415091a 0x1aac1dd80010a22 0x1e644d987a10d06 0x50e30f879712d6) (w 0x10cc12581250d72 0x4288850d0a2a 0xd9c31b801d0776 0x1f9c33286b08c9b)) (q (w 0x193438a80010a2a 0xd9c31b847f0142 0x10cc330824a8c9b 0x19343f787150286) (w 0x1434050847f0c6e 0x741dd80010a22 0xe0c5a983b0803b 0x21c409888731686)))))) (q (q (q (q (q (w 0x20bc1b38889024a 0x142c28a801d1bea 0x19cc384401d8002 0x125424780cf01c2) (w 0x50e4b684a0824b 0x36dc40a8853119d 0x7469a46378cca 0x28d4414464d820e)) (q (w 0x9b435cc0a90d63 0x50e1f381428df7 0x1c5648780a9118d 0x5a402a86fb0286) (w 0x11fc06280df0c9a 0x19941b3801d0142 0x1994136464d8002 0x2a429b894284db))) (q (q (w 0x1c5408383e704da 0x25ac4ad826d820e 0x193424a89a10e5e 0x74000847f0cca) (w 0x16542bf464d86ce 0x26841f083e7116e 0x2d4c14780df052e 0xedc1da88af1026)) (q (w 0x199445482bd1426 0x22fc00e80a10002 0x1fc2326c3670c9a 0x36c71e8807071a) (w 0x11fc33288dd059e 0x19341b380a10002 0xb3c23f864d0d3e 0xe34467464d8142)))) (q (q (q (w 0xe366d88ce31046 0x2ec34581310d35 0xf9c312838d05aa 0xeec23f83cd07d2) (w 0x2ee1f08665091a 0x243a1c6cc3f0d61 0x26cc05d88c7187e 0x19944ad87450e7a)) (q (w 0x36da05dc66504da 0xd52044c6650112 0xaf470783b506f6 0x389c1c6819516fe) (w 0xf1c1e680890d1a 0x38a4487426d8cca 0x1cf44d9826d118e 0x11fc33280bb0942))) (q (q (w 0x7405082cf0002 0x2ee326848d06ce 0x2a4136cdff1095 0x41c46387f70226) (w 0x22666f80888c4b 0x1a2e69a81070d71 0x128234dc68f100d 0x1e5c69a896b143e)) (q (w 0x1a2c272869b0c3e 0x11fc1e783cd0112 0x2260008433091a 0x1a2e6b2820f0471) (w 0x199404486251a69 0xd9c00e80010176 0x33a440d40898c9a 0x193205dc8c7121e))))) (q (q (q (q (w 0xd9c04488bf1b72 0x22a467488be8113 0xe343078db68c4b 0x199405d83cd0d1a) (w 0x337c247849301be 0x28404483670002 0x16546b940bb88fe 0x12841f383e1116e)) (q (w 0xa5c397896b115e 0xd1419b8b530926 0x204c1db83b501be 0x19944548625057a) (w 0xd9c04480bb117e 0x74050800108fe 0x22612f81fa803b 0x19844398c3f1111))) (q (q (w 0x400e88710cca 0x67433d8684803b 0x243a05dc3cf079a 0xd9e41d88c70892) (w 0x101433d842f0829 0x1e7c38e819d019a 0xd9e1b38878819b 0xb9402582e7019a)) (q (w 0x14343308665115a 0x127c515847f0a22 0xb0c000865105da 0x7430f87a10dee) (w 0x6741b340cd8142 0x194451580cd091e 0x11fc173850d0a22 0x1e644d982e50096)))) (q (q (q (w 0x187c3d086f7115a 0x1984332801d0142 0x363c32940cd8002 0xdbc36a438d945a) (w 0x17e40fa838d06e6 0x16dc46685590abe 0x19946db86370b5a 0x1b5418a81ee8c4b)) (q (w 0xd641b9836f0762 0x18a4392838d0852 0x154206842f0496 0x19c436386250d42) (w 0x384220848d0ce6 0x1edc4b086830586 0x41c330879f0e3a 0xb541f38d7709c2))) (q (q (w 0x25ac51d87991366 0x47423f82e70f2e 0xb9402580cd1a6a 0x430f87a10dee) (w 0x32d20f7c01d0142 0x1b34293851d0dfa 0x1f9c3f88e3d100e 0x2ffc1d9442f859e)) (q (w 0x16fc0d9837d0302 0x2224407834719c2 0x10bc0f7882f10e6 0xb5405d8495018a) (w 0x187424e8d7707ce 0x12c23f82e70586 0x22b43cc89b305ca 0x198433287a10dee))))))) (q (q (q (q (q (q (w 0x25ac51d80370002 0x34d408e861f0f2e 0x138400e80a1019a 0x1e8437b88ad06ce) (w 0x187c00086610cca 0xd9a01bc01d0142 0xdc24784931b5a 0x199433080cd1476)) (q (w 0x1bdc4d9896b115a 0x12c3d087990f2e 0xb94161861f05ce 0x11fc00080a1003a) (w 0x23440a9894a8003 0x444186650cc2 0x24f200ec001113e 0x168c10882210ade))) (q (q (w 0x27f44c28b050b4a 0x1e643cb872512d6 0x234201bc5a50b4e 0x227c44186671c0a) (w 0x76000801d129e 0x27f449e8c6d1211 0x28630f8797176e 0x444f801d17a1)) (q (w 0x2ee2828394803b 0x3367138bf915d9 0xb0c30f8da10f2d 0x1994050894e8303) (w 0x28600085a50b46 0x198442283f11295 0x2ee44a741ef8a2a 0x142c05088d103de)))) (q (q (q (w 0x740c088b91106 0x2d1a050c00108fe 0xdc30f41ef86a2 0x740c088b91106) (w 0x6050800108fe 0x2d54276832d0f61 0xde098816a803b 0x2860a0813b11ed)) (q (w 0x60669389a9154d 0xb562cb8d310b01 0x2012173c7190811 0xc4a1a8c82701aa) (w 0x23dc12b83138182 0xce4171895903fa 0xbec17c821b043e 0x18341b3c955051a))) (q (q (w 0x2b7c2c0442f8002 0x9ac359444185aa 0x29322d3c2f9046e 0x108c65241998332) (w 0x1896432889c8847 0x26e2219c4330495 0x1ee27583d300f6 0x2f400281350201)) (q (w 0x18a62a48ae28203 0x18de094812f11ed 0x1ee2326c5d30af9 0x34fc238867b89ea) (w 0x95a342c5450a82 0x140c3dc468d98ae 0x1a142a385250a36 0x29f44be469b88fa))))) (q (q (q (q (w 0x1ac623f84950d3f 0x2a7a35ccc871939 0x2a1c55c46cd81da 0x79434f46fb83ca) (w 0x11fc1a888051572 0x11f42a3469f904e 0x1cae29387b88e2b 0x16d2125c3d30495)) (q (w 0x794544472d8a4e 0x1cce402882706a2 0x1d1e23f899b1499 0x26cc3548a3107fd) (w 0x23da3a4c6f10dea 0x1d2e1d6816900de 0x1dfa3a7c06b0f09 0xb8a3a8c06f00d6))) (q (q (w 0x8f23a9c0f10672 0x171452947578422 0x1d9e1f38c6f080a 0xbb23bac3070829) (w 0x366c3a2477d8de2 0xfbc10a87428f57 0x54413883b68e87 0xb54002820e8f63)) (q (w 0x25b469347f384d2 0x209644a889d11ca 0x1ea40c081f30ead 0x1fcc11f418188fe) (w 0x27a42474757847a 0x1f7c0f489828fe7 0x201424e84cb0d36 0xc2c1f4896c90db)))) (q (q (q (w 0x234e01a8d52915b 0x28ba46ecbef02bd 0x198c46a48e1852e 0x3c41b380cd11db) (w 0x2a0a1b3c4ed104e 0x1d0451887730f76 0xfb428885c70942 0x41b389969237)) (q (w 0x152423f819886cf 0x2ddc4a0890d0333 0x198c4aa8617126e 0x2ce446a49298002) (w 0x265c0008929126b 0x445e880506ce 0xf3448643678c1a 0x25042a48c971253))) (q (q (w 0x31430b893716ee 0x23543318955085e 0x13b431c8827019a 0x24d2217c00108fe) (w 0x26c442449358cc6 0x243249fc1070226 0x2ddc49b89410e8e 0x44aa893f0c2e)) (q (w 0x265c000842f126a 0xd9c3068001117a 0x10be31c8c0686cf 0x11fc2a4819910ba) (w 0x34e42be4199879a 0x173c2ca885f0af6 0x127448681991282 0x24dc000866312aa)))))) (q (q (q (q (q (w 0x1fca49ac0010c2e 0xf342a487670b5a 0x1cd438d872f13fa 0x38424a4c47f149a) (w 0x26cc52689370b36 0x1454090895b0e7a 0x26fc6fb89551092 0x13b423f890d1c0a)) (q (w 0x24d446a8e03104e 0x25021b3c00106ce 0x44cb4935976e 0x142c342436786ce) (w 0x122448684cb10da 0x1a7c08c847f093a 0x1a7e0008955100a 0x1ee233dc5030cf5))) (q (q (w 0x1cf2436c51b0a4a 0x18341b3442f885e 0x25de304893092db 0x11023f9c3cd0fe5) (w 0x13b44a4889d0442 0x33430488111136 0x228c44a859d093a 0xa3c32644418002)) (q (w 0x23124c1c335076a 0x9042fb805508d6 0x20c40a887b104f2 0x20443d384ed0a2a) (w 0x46444a82bd1306 0xd5c3f68441111a 0x1e9e00088a30b3a 0x227441280550301)))) (q (q (q (w 0x296444d889508fe 0x6043d383b68303 0x223408c82bd1136 0x16741ab87ed0882) (w 0x223c30480011146 0x60600088a30cc6 0x226c43281991139 0x60445388950c12)) (q (w 0x29520c0c0011146 0x66619a83430bae 0x6064b681811149 0x15243a3842f1a4d) (w 0x1106031840a885f 0x27323d3c0630f95 0x17c32648258002 0x20940c048c584ae))) (q (q (w 0x140470a418192da 0x26cc068482589e6 0x11fc69387a90e7a 0x1572068c549079a) (w 0x2584392849505a6 0x32c4364455d9366 0x84411e841503e6 0x2a9c34e805508aa)) (q (w 0x1c643b88409080a 0x152406883e70aba 0x15761e6818108fe 0x5724b6c1310a6d) (w 0x2c0c6bd499580b6 0x320a4d4c49d1096 0x1d2a4d6c51107da 0x7a43ef49b987aa))))) (q (q (q (q (w 0x273e0ed81c0939b 0x12944ad83e31a41 0x1cdc1ff49d388fe 0x1b8c375896b0d52) (w 0xb524edc96707ff 0x4644ed42d58442 0x4bc094878493b7 0x88455389408253)) (q (w 0x165c48349e98422 0x24622b8090943f 0x291a510cadf0789 0x22b61f488ad006a) (w 0x27e2514c9e51af9 0x1bdc6c049f98b22 0x13a427189ca94a7 0x154e2a984949397))) (q (q (w 0x360417782811759 0x8347078a4494bb 0xf540e883db0a76 0x29960bf80e71a7e) (w 0x4537c66312a5 0x2a0e31a855894fb 0x15241e680d10e8e 0x11fc693873d12c2)) (q (w 0xbd43988572950f 0x166c103823d0422 0x1d043b98a87126e 0x2dbc4a083e71a4e) (w 0x2434083800108fe 0x254c0c087f500de 0x201446a8a7d12aa 0x1b2449b47318002)))) (q (q (q (w 0x352c11b859b03e6 0x31407388f7043e 0x273c413822d02d2 0xacc23f8b6f1282) (w 0x27a2364c001168e 0x1dbe00083cd0ede 0x383c2fb847707b5 0xf9c3b789370b76)) (q (w 0x14dc17e89410466 0xacc364805500de 0x28944248b470912 0x25544a981810002) (w 0x243400088d514fa 0x1b2600088050e62 0x44a98a871269 0x9041598b608e63))) (q (q (w 0x24dc2cd8207061e 0x18dc097806f0e62 0xc3e08380010a52 0x28c46ea80b90249) (w 0x1bd4289850f1366 0xd8c4c48cf90de2 0x2e6190847f16e2 0x60405c830f1091)) (q (w 0x29f44aa895311ea 0x49600088bd11aa 0xc3e1618a2916a9 0x201436481251219) (w 0xe4452b41258002 0x1cd41f38cf68723 0x13842ca8a4d1282 0xeb44dc805514ca)))))))) (q (q (q (q (q (w 0x314350874b19da 0x383c49b83cd11d6 0x11fc244822d07b6 0x1cc60008d3f1092) (w 0x150c0c184710f71 0x1a123a5cd3f052a 0x32f41c882570e62 0x2e400088490a52)) (q (w 0x29f44aa832111ea 0x22f418788270586 0x6044a988d50d92 0x494000880508fe) (w 0x255205cc001121a 0x1b2600081258cc6 0x24dc6938b791281 0x1a943518c2912d6))) (q (q (w 0x1a6c3ef81e902b6 0xc8423f86fb104e 0x55424e84cb01b6 0x1a7c45e893f0912) (w 0x1b24322818102aa 0x254c000890d0002 0x2e600088d50172 0x154449b859b0b55)) (q (w 0x1cbc3c6868305ba 0x13b400e82c30e72 0x22f413c80df16aa 0xda40a887b1104e) (w 0xaf41db83150e26 0xf9c29b89408b57 0x25ac083869b8942 0x2d54276872f159e)))) (q (q (q (w 0x11fc51a882701be 0x17d42388d868d3f 0x25042ca87e91ae6 0x1eec17986530ad2) (w 0x1cf451886f70e4a 0x93c14b895b0e8a 0x22f41cf82c30242 0x16ac42485150d3e)) (q (w 0x11fc24e89550c46 0xd641db830d0002 0x2502179c2bd076a 0x37c276835d1316) (w 0x22f441382790242 0x34b4705895f1092 0xedc1da82f313ae 0x448682bd0002))) (q (q (w 0x2e400089530302 0x1ee433d8cb28173 0xbce342851d0a4e 0x38622b4c65114a5) (w 0x2b3c5448739037e 0x44c06d847f0926 0x1fc433188088b57 0x23342ae88ce8d0b)) (q (w 0x50416a469f9186 0x198c34f86c98a6e 0x167424e84e909c6 0x1a7e31180b90c12) (w 0x23344a486c9119d 0x198c304859d093a 0x231a34fc0b90d3e 0x1a7e34f86fb8cc6))))) (q (q (q (w 0x16b43b386c91289 0x1c643b88601192e 0x24441908b8f11d6 0x127446c893b11fe) (w 0x36c304859d08fe 0x6ac26486850d3e 0x1fc2342c0b90302 0x1c444ad469f8cc6)) (q (w 0x25ac18d832b1b02 0x1ce439788eb0dee 0x36c23f8adb146e 0x2e430481190586) (w 0x15a456747118302 0x1c4427484930e72 0x11fc33188a90232 0x1a7c0c080db0096))) (q (q (w 0x15a634280b90492 0x256c22b8c991a45 0xf4c4b58737193a 0x23ac37186eb07fe) (w 0xc84161811912ce 0x202446c88c101b6 0x6e4342804b0ad2 0x2e4124818108fe)) (w 0x7a7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(13,12544785887992732074004),(14,37783433354946641343717405),(16,936845489248256133),(20,67102135280663800726134934),(23,106115691372716),(24,4783975407861244568791947826338316609762041876),(27,972878135497531540),(29,1324114369768120326),(31,124824173590529663033212935),(36,9408875406122756071574),(37,1491011),(38,118758464233607),(41,59848580340445931772117127),(44,105015642783903),(47,1040433780048076967),(51,99135754514013029111234565),(61,2048733844561317598386226358026257),(67,11437553318590417354774),(68,1315106070867517444),(72,255945842735259557154702854845249132692446238130511892),(78,549711271537546043973914738823),(80,9150409306713055330424),(84,1139516820879122582),(85,6494042135699504857224),(90,9335043388883103596692),(92,76171476981948816066011221),(93,1148557008100057245),(97,986374640124461203),(99,14942159953224739758086),(102,106115154387101),(104,302088503152122026567689216022),(110,7084207323526202368121),(113,1148557003871985814),(114,207993875794555023565875363844),(126,122060287959175),(128,7822243731756700311687),(129,140201625632927),(132,10330559504839942021139),(146,1144050653183541313),(147,421964425521710937570674693505602948218884),(148,9371662145907978174590),(158,968373436358566035),(161,257522661479593917990119702536),(165,140200685994156),(166,963870386419859607),(168,106114684649631),(169,139101174407337),(187,703177750965524787600768081940),(192,761165517469425716),(194,126034354081518715711144013),(198,140202498285722),(199,11437553313092724842521),(200,140202632265839),(204,631425590922495838868389363869),(206,2150158272886700121074969509773318),(208,76472675441738631336927380),(212,8486502191234995634310),(213,16711876777),(214,548888),(224,2535556242401824443232662807896093),(231,16712007893),(236,586815014419263926450411569160),(245,32040223829836485148057604),(246,12953452605),(247,9408978988913447321748),(248,218259904036963),(252,1315079681447600132),(253,1315106069726666756),(260,99517413433477),(261,8707908163811694452869),(262,131401304367238),(267,32038674285319895036256262),(268,1324114368627269638),(274,127005875159175),(276,127558852591655),(278,761194658957279365),(280,15237474523479968129046),(289,139102718107836),(292,16711491737),(293,20605184120176181888823585622546989084),(294,1806001728584532012),(297,8781695134059420057773),(299,12483674284),(304,6678405983748827086872),(310,9298028308494352875550),(313,119860593524904),(322,6715299436706505596949),(326,77076068480927015890034836),(328,12953313341),(329,16040517807),(330,67103500272163014149587092),(335,864790092891234356),(340,106115355779217),(342,9408654726441876037777),(343,106115489931423),(346,14647012062339038109700),(358,1567320846287626268),(362,9187518997881305768070),(368,119687567144360528807575596),(371,15348159483824466067464),(377,1117011465515278456),(387,15089819494548301324294),(389,12617964804669790674951),(391,37782068178780599597047837),(393,855787295843999891),(396,140202632405191),(401,12483698857),(407,9408708765237008400438),(408,307041168638452088749129302044),(410,106115557081245),(412,103915996954781),(413,6715425574331791884309),(424,9150287705672744869909),(425,1135012671898681500),(427,16712007833),(430,1148547662855119017),(431,14905541226988472623148),(435,9150400305008204243029),(436,106115154444447),(444,14765719759),(446,106115691282591),(451,13208364209916567396422),(454,520002970203373534781682071319324047876102),(456,9408839379524156366998),(458,9408979010358152192157),(460,9408979019704001241245),(462,1144019871287582878),(469,54408155911284314405404804),(470,761195758468890759),(476,80273342496835),(480,140203705950380),(481,108311694327940),(482,109411205955716),(485,107599010100150317097787465),(489,42208100508811257253735076189275086933),(490,67103500272163014082461843),(492,100616656593031),(493,116561924366468),(494,125358017388676),(495,125358554259588),(504,1139516820879122591),(506,1044962121572753543),(507,126458200178887),(508,117661570228358),(509,126457663250566),(510,126458200121478),(511,6267527041043050268294787979460628),(515,227806659189820761615267733524),(519,9408979010358152118429),(520,869296994207998111),(521,140202497794193),(522,15053020595190753755202),(524,112709740839044),(526,17114710175),(527,113809252466820),(529,163424407381511098843497807876),(530,120406322233476),(531,108211478896886720403791879),(532,224307217989731),(534,15385052987366054699085),(535,20771297059784266967696001725559767062),(537,307041169708493860410137002012),(541,130567973429475023482552332),(544,99135754491495030974521361),(548,139101174309023),(554,13208337187768711651407),(556,981897982156128310),(559,1144045712428376238),(562,1148538865755807952),(567,1148557008704356509),(584,28413151353713249686683668),(587,170161456236156128327495548679529095905300),(596,1544767661094092820),(597,20871848040),(600,14966907031),(602,1148536666665304214),(614,756690507694350397),(619,1135006070667681844),(631,168797668292200872429664898447055129903108),(643,139101979771037),(651,3791298203677332090391679878182972752723689478),(662,1139531116677685405),(667,127005875314838),(671,846805998752061319633449828380),(677,2028411816040262799992341643018246),(681,102762421355449467036540948),(686,21193658320342777589596655104587189931509539217474),(693,3813890259492879036830220177704968389874860052),(698,1148546012983910534),(699,972878135497531528),(700,2924887),(705,1148545463832068262),(716,16711983320),(719,13208337187768711503919),(720,1603340298196131908),(723,77075994693944123780792456),(724,107598235323379625314820132),(725,27808503967441504933503001),(729,1639370194458083372),(730,14899970255),(737,1135037413527748780),(740,314470321470415540720478142508),(741,1648378493358686254),(742,1648386740299874350),(750,1144045712428351662),(751,15385025961370646626354),(755,76473708675602634486554776),(770,1927607717301207090),(781,129757942775889),(786,1148554806257565748),(787,15237573608719084118071),(788,267426484357436302620157837320),(789,10330568523584068886553),(795,9150301217023463555192),(805,7674768869354344947848),(806,127558852403366),(815,122060287893649),(822,1751936540138848260),(823,11437553313091718209561),(824,1769950938648330244),(825,1787965337157812228),(826,1873515038850056200),(827,126033542186047456325828627),(828,1823994134176776196),(829,1117014217448464504),(830,13134568226422340083780),(831,1878051627853299732),(832,3514653),(833,3547445),(835,1860016886029533206),(837,70126110063690805182537894),(838,9408686249990872621213),(839,139098422280216),(841,1751958533056086060),(842,32040297616812779986280454),(843,14352044320389790793794),(844,36573843357940076079423508),(845,56829527310523996209794495192050057289),(846,13208337187768711176199),(847,864774699862695960),(848,84122706968597),(852,3514649),(853,3547417),(856,26297272829385728552280084),(857,140200551833772),(858,16979525716),(859,3547421),(860,2109625644049759195788039638269977),(861,3514655),(862,3547423),(864,3252517),(866,3186983),(868,9187518997881305768095),(869,6715317487940734992405),(870,815238954265788563),(871,3350823),(872,14499618272979467206722),(873,14794766178158820032578),(874,1783483730447679532),(875,14942340130748496445506),(876,1819512527466643500),(877,1842030525603495980),(880,815235655193903188),(882,2531609),(883,3121461),(884,27918278760),(886,125350030385157),(887,1265544484197122068),(891,3547447),(892,574468258824014910867908100249),(893,105561640116296),(894,139101979811997),(895,9372008966515296960686),(898,3547457),(899,3187055),(900,119688268305299409180672066),(901,55313005218724215127220247),(902,9150584980633694167125),(903,100616857968790),(905,106114214781085),(906,14765719697),(909,3481929),(910,3514697),(911,13208413748962578186278),(912,139102919516314),(913,14610298737421724516418),(914,1878068121400131634),(915,1945622115810689074),(916,14757962780698666025018),(917,9150589483137300160632),(918,14765645983),(921,5030423864941480082096186242637846),(923,3514709),(925,17114259631),(927,130857454657712),(929,257522661221316971963724513287),(931,31133566511758590756855830),(932,6308091860250353609142682482032660),(933,614085362985820779363846750328),(935,76773025234156882953797758),(936,9297920205609078169724),(937,815247201072816281),(938,80273342496875),(939,5050894465311373113922152805220488),(940,3219821),(941,92368775725188),(942,1026900988382969956),(943,80273342496840),(944,954843394345042004),(946,126034501659974905484714052),(947,59489606026102803137968252514868994116),(948,3481957),(953,3481959),(954,2150158272886700134584116373004294),(955,2941239),(956,37480722203628425615786028),(957,864771401797632064),(958,1873531533537984534),(959,1134987379439861884),(960,1765480330611507246),(962,1143994578694602878),(965,118757524684933),(966,1860053722890649650),(967,963850593599782998),(968,819735405523927094),(969,1035908187637710950),(970,684627416702812184),(973,13208364209916567396390),(974,544994935452770340),(977,810728206269186100),(978,657604719426961424),(979,6641476425017444212745),(980,31133566489239492302766102),(981,1544748417559986184),(982,3416445),(983,1134992872366907445),(984,106114684592287),(987,3383679),(988,1117012568181407864),(1000,257522057164172478927826354196),(1001,887309742174822532),(1006,130857722839185),(1012,127005338443912),(1017,267426484283635825972804730953),(1018,9150409303414520447096),(1025,484616593549198387544603745687694238883908),(1030,16980312269),(1035,923334691171475592),(1036,11437373174605322534943),(1042,1139532215585505332),(1046,139103791849648),(1051,881501563393400308432514744324),(1052,711649014467035166),(1059,8296352310013454361379438493581316),(1063,1148556459015700687),(1064,28412155085398837223964697),(1065,9335115477817450897565),(1066,15385147564608570695757),(1067,15385156568508619440178),(1068,1044962120432017577),(1069,972895730300788883),(1070,1030043185543823513301073674313),(1071,17114652879),(1072,1148549310646378630),(1073,139102986404013),(1074,17114800359),(1075,13909227874932750721044),(1076,36573843348953219870400532),(1077,4464580473187864035348),(1078,1148554259388268664),(1083,1544768760739938326),(1090,100613770248222),(1097,140202699489415),(1104,1148548761762848927),(1109,140203236188319),(1110,2109586025132282213268020843954183),(1117,139101174407344),(1122,1044962119626621097),(1129,30830043577577798159638532),(1134,257515709381282286892631638024),(1136,1139542110183596189),(1138,1035926876180766772),(1140,1148547662855143593),(1141,25692699239116721896177684),(1142,1116998269227999352),(1144,119687567270473414545522717),(1145,983027757818548728225922727940),(1147,1116972980930379896),(1149,122407650373614628820762655),(1151,1144039658134085701),(1157,995408780232728640),(1165,38387232159450403762200638),(1172,1116958685064241221),(1178,1148554259320471654),(1188,574435614100210621241642098761),(1190,59485062437019034444379789088444694532),(1192,93091900287288364071419924),(1196,846776247090651269),(1197,1540282755446382614),(1198,779213455781740692),(1199,140200686117036),(1200,3416421),(1201,28412966809682178847457288),(1202,11363577188362718978073),(1203,11363577188362450542617),(1204,1148536666665377990),(1205,3383639),(1206,1040432130579226777),(1207,3383607),(1208,19647073881740212246355976),(1209,1265545583842967574),(1210,25691961310803128658108438),(1211,136904633532516),(1212,30225580658762184805892100),(1213,113260906135695),(1214,10330568524683647590420),(1215,544759511306613043529272934533),(1216,1544752266052026388),(1217,8560329687830711632029),(1218,1540282755446104086),(1219,1396149973036736534),(1220,11437373172956055117855),(1221,31133234447846165530722324),(1222,11363757329598631878676),(1223,12617964806318856790047),(1224,11363464594523139842073),(1225,11363568183911840456729),(1226,10330505457795518857223),(1227,12147720312),(1228,119305065267224),(1229,12581143376865792696342),(1230,119308287156308),(1231,1544781406935744532),(1232,3468379745758919294996),(1233,140202498261151),(1234,1044941228167471268),(1235,119307279974472),(1236,5152356008864469178509184542646292),(1237,2548021),(1238,314470019275912684101796749334),(1239,810717205783543838),(1240,140200014766230),(1241,3416405),(1242,7084117225690567483415),(1243,106115489980583),(1244,41210571109009102999069938900563820664),(1245,14429708441),(1246,106115355779241),(1247,12953551017),(1248,1387138925356941332),(1249,136901278269492),(1250,16711122996),(1251,9150274193224595308596),(1252,139103590645948),(1253,2535563671855448907461402672087084),(1254,9150233644881338966041),(1256,106115624304809),(1257,465527215438935703934315996740172265013270),(1258,9408979015856314253487),(1259,140200685994143),(1260,3088693),(1261,17614299400537759427581280923683069972),(1262,105015844151461),(1263,3416373),(1264,139102986543292),(1265,1481701871268839432),(1266,2793781),(1267,25692699239113973116993556),(1268,7261716711681375559422779744510025),(1269,28412966877248818111520788),(1270,102762089250996398223433765),(1271,140202229817494),(1272,7969961814377993781383),(1273,139102986403949),(1274,3088725),(1275,1144039658134380649),(1276,8523427186985137373320),(1277,972895730300870806),(1278,3383655),(1279,2941285),(1280,1139532766012637389),(1281,1139541563179573424),(1282,1531270607113969684),(1283,140202229760159),(1284,9371806280889343991966),(1285,14497194141),(1286,12953567401),(1287,2287643992258964013076),(1288,9371635123209427206198),(1289,139101174366365),(1290,3121509),(1291,11437553318590417354790),(1292,972863841443577989),(1293,16711999641),(1294,1387154318989631508),(1295,1121524411662123080),(1296,109413689081988),(1297,1387141674270367780),(1298,140200014766233),(1299,12581147876616525348872),(1301,1396163717401862163),(1302,1396149973036736550),(1303,139100905914525),(1304,3514711),(1305,2810167),(1306,12953510045),(1307,1026926273861558336),(1308,106115624206397),(1309,1540282755446382662),(1310,1026907584580100126),(1311,130857454665901),(1312,130857454641328),(1313,1400671166997774358),(1314,9298230997419579539660),(1315,26297162157928486757777430),(1316,28412966809694825110355993),(1317,106114684543133),(1318,12544240884268099321929),(1319,810733700538114069),(1320,13909259409475521249300),(1322,9298230997419579277484),(1324,1026919676791791668),(1325,1026920776303419446),(1326,28317999314527931696611639795903146108757618139158),(1327,11363577185613537116185),(1328,812120100536059364813488463895),(1329,106115557138606),(1331,113260906021007),(1332,999920078253449373),(1333,1148538865956675741),(1334,1261083214357930004),(1335,1135043454063018049),(1336,11363577184513824161817),(1337,38386530966984125631946777),(1338,711616574712389655),(1339,257517220870620737397615394824),(1340,756683907134595081),(1341,2810165),(1343,1265559329550417942),(1344,26297272838392927807021076),(1345,881451091441421184915596877892),(1346,140203706032311),(1347,2535558723118196651330077731495958),(1348,27808430166941764950343700),(1350,1139538263033618577),(1352,103367843513964111937658905),(1353,11437274089914821238809),(1354,6715326459403781218327),(1355,12101951365465422479368),(1356,1540278906014556182),(1358,936843839980814476),(1359,716158662482231443),(1360,954848893111279751),(1363,13208332683068834390054),(1364,51177813389013529809865595747207389204),(1365,1400652473018236948),(1366,124825649627337670324174870),(1367,106115624247441),(1370,12544348967910376710169),(1371,140200686092433),(1373,227806659411078104409348145160),(1374,963857191877664901),(1375,15348159487672958091272),(1376,118761685901510),(1377,120411020517574),(1378,9150553435095270719608),(1379,65894058146388948185825332),(1380,17114521790),(1381,140202162528439),(1382,9372062948129113825311),(1383,3468402264857574031380),(1385,1026920778719633462),(1386,17114259615),(1387,56826376422338053885018252),(1388,58337718272391713299308598),(1389,102767107247278954608328724),(1390,2941269),(1391,13356163207),(1393,267426484283635815526437519368),(1394,11363649248705133256724),(1395,8486475169635688054937),(1397,8486475152042495254678),(1399,12953551007),(1401,14899937487),(1402,118761685909663),(1403,14497276111),(1404,1648386740299874343),(1405,122060489293981),(1406,120411020517533),(1407,126035018141776923609833493),(1408,12655029431252921384989),(1411,12281241623),(1413,16711999704),(1414,106115624198311),(1415,106115489849489),(1416,12953551031),(1417,127558851551271),(1418,12953510063),(1419,17114710231),(1420,106115490046097),(1421,855787295844065437),(1422,140200686051494),(1423,103366240837765),(1426,118207768871048),(1427,1135023662853726292),(1428,1026937271394050132),(1429,127558852092039),(1430,628931877564583126819287711902),(1431,139654889152577),(1432,17114341557),(1433,986407080079966358),(1434,129756332302511),(1435,12952526909),(1436,12953510069),(1437,1144014369299832886),(1438,120960776331471),(1439,12953493677),(1440,8191210148874180280465),(1443,140200014872726),(1444,96766755176584),(1445,1139532214645030940),(1446,11437373174605322436639),(1448,102761830983071316857487369),(1449,139101174472878),(1450,12544348966810663952413),(1451,1135011022027219100),(1452,12618036868861838114889),(1453,17114579007),(1454,11438129865654383558678),(1455,11438129865658947002390),(1456,1148544913472061599),(1458,1148539962448511135),(1459,1135032458745126981),(1460,140202498261199),(1461,1026919679208005684),(1462,1135032458745421929),(1463,1148544910854791304),(1464,26296534923593984560586772),(1465,6752319063033396625460),(1466,17114652862),(1467,140203236188329),(1469,1044961020786090148),(1470,140202162528415),(1474,262468981064678267941168398340),(1475,102762421323924269040902169),(1476,1265562078530797588),(1477,27808430103891370167140360),(1478,15384967400829514850324),(1479,15384967400829514850329),(1480,17113669727),(1481,1396149973036507155),(1482,106115154305174),(1483,1391662868097286164),(1484,12544200348019940556805),(1485,869299739899117598),(1486,13909236883231651323929),(1487,14899970193),(1488,981897982156210240),(1489,1144034165945630846),(1490,1148524020469465247),(1491,12102005421855090458632),(1492,11437260579116744433689),(1494,311992928795602618697247981598),(1495,106115489988671),(1497,32039854998555396720312336),(1499,17114652894),(1500,140202632290487),(1501,9298127387684947132540),(1502,15237433991081509568534),(1503,6896281739058667973788143892611076),(1504,69274064830494),(1505,869298644079050780),(1506,1697874653382606856),(1507,4464580457792821968904),(1508,1148545463832150192),(1509,13134568226422474448964),(1510,37480722217145821701881900),(1513,107598235323386772811522116),(1514,140203236507838),(1515,8412417914134711181333),(1516,1026940575633997924),(1517,139103590424733),(1518,16711868585),(1519,17114579151),(1520,932341890560434316),(1522,269902968788186869195566759980),(1523,981902380337037398),(1524,140202632208556),(1525,1531274456948449348),(1526,140202632290476),(1528,140203706032305),(1529,99135754586070623149162501),(1530,106115624304785),(1531,140202632143007),(1533,2089167),(1534,140202162446495),(1535,12953534641),(1538,122060219670551),(1541,12618036865012607426579),(1542,140202632118431),(1543,7895918079571503816727),(1544,12544348966810663755801),(1545,108202698242201286787850313),(1546,84628017489329076144701465),(1547,9150584980637855940760),(1548,4706088535477877643381044008779910),(1549,11437445232199360462895),(1550,11437445226701466550279),(1551,3456759802610970293228846808983953707041439748),(1552,28412966877236173258014740),(1554,1873515038850072596),(1555,1148538315999994054),(1556,126034243319974085320417305),(1557,12544240884268098854917),(1558,131407076188294),(1559,118761685901462),(1561,67102983763327300746215558),(1562,8080390061297998364806),(1564,76171108312835801694470316),(1566,534854176681308411147693768848),(1567,16980123831),(1568,16979918968),(1569,16979918900),(1570,16979918932),(1572,14020088505352483135548),(1573,63140865368410444705342629295335899156),(1574,972895729294188692),(1575,981901280825409620),(1576,140203236270257),(1577,138549740429433),(1578,99135754586077220420763656),(1580,756690505009897493),(1581,15975623494759893843988),(1582,999917878961954969),(1583,972877035583185029),(1584,972895730301067417),(1586,255043456596755788029891911700),(1587,12617996332616766644255),(1588,126455112474729),(1589,118757524668551),(1591,108202919607636520111628361),(1592,1860038328989687830),(1594,824251101457080452),(1595,98964368818228),(1596,13208620914545437368393),(1597,12618036868861838041110),(1598,1035932380182200488),(1599,37480722203628425615786021),(1600,465523892125557326400555437718122614956036),(1601,272378244514564324466885181462),(1602,10810269458237556883522),(1605,85839452097665674579779604),(1608,38386789365533937760411668),(1609,15200585535083281694728),(1610,106115154411670),(1611,267426484283635822124312592404),(1613,140202498261207),(1614,12617964804669589348377),(1616,3088695),(1617,27808430103891370167156756),(1620,10330415389651731947542),(1624,15089819494550180372486),(1625,14765719757),(1626,981897982155882520),(1627,136899466543252),(1628,1535760461839351828),(1629,140202632265903),(1630,1148539962515513494),(1632,23019331688),(1634,103374594981762692249214998),(1635,15237433991081979469849),(1636,139103120851101),(1637,232751467765222564116929134614),(1638,15385134050509878386741),(1639,12617982821817683009561),(1640,10330415389101976133654),(1641,140203706007711),(1642,792726454291046533),(1643,17114456254),(1644,26297162157915840696205332),(1645,26297272838392929216364569),(1646,36875853429412795251048468),(1648,139104060186781),(1649,1040457421293019305),(1650,11437260579116945760281),(1651,11363577188362316300317),(1652,139101174309021),(1654,761192459732680849),(1656,999917328065290399),(1658,1400671166997897238),(1659,15680200877151237996552),(1660,28412966877252667945951263),(1661,12953452607),(1662,18858582120),(1663,93091900179186579986096153),(1664,14899871837),(1665,972895727280783495),(1666,16712007895),(1667,12617996332616565071891),(1668,972870438513442949),(1669,10330505461644010897425),(1670,1387141674270367764),(1671,8560081976655523029127),(1672,4464580457792821968916),(1673,31133566520765789206003734),(1674,824251650810216583),(1676,118209782292615),(1677,8560113501852780404871),(1678,954862087519248519),(1679,107598235323386772274618404),(1682,96766755192968),(1683,12618036865013211799574),(1685,972895729159970963),(1686,140200686051497),(1687,10330307299411780313096),(1689,70126220897281482859790470),(1691,117108257226888),(1694,140202162569366),(1695,14899847325),(1696,17114341535),(1697,119860794368133),(1698,10330469432297236119560),(1699,10330568530181138620424),(1700,113945243463828613737652292),(1702,9150292209824074612856),(1703,614088385706306278547459874936),(1705,30830043577577798159613956),(1707,1071983720276615337),(1708,2150158272886700134584118252052486),(1709,138555176222820),(1710,262470492037476332790507159556),(1711,99135754523024077261185092),(1712,106114684666013),(1713,767599900499239686596781842456),(1714,1044931881915957381),(1715,38386530966984125564821529),(1716,7822122094977765023765),(1717,954848886466486293),(1718,524933729228546680282906247193),(1719,120960709165209),(1721,71939646596761015184359593),(1722,6247229765882061438279230744051718),(1726,11363577191111095369757),(1728,11437373172956055117849),(1729,28317776302989068642130713966038496449290116964356),(1731,117661570228361),(1732,12544348975607361216585),(1733,140203236565158),(1736,118209782268057),(1737,118757524660360),(1738,10330316306611035054088),(1739,10330316306611169271816),(1740,10330559516384411435016),(1742,1878051627853299780),(1743,117108257128581),(1744,227056332455986),(1745,972894627769155717),(1746,2150170654704944627616125928456236),(1748,15237433991081509568537),(1749,103374594950219900188172295),(1751,12617996332616565317651),(1753,122060086575261),(1754,1121515618052923526),(1755,138551351042169),(1757,140203303690438),(1758,36573843348953219870400537),(1759,15089828501747556081668),(1760,139104060407869),(1761,140203236565190),(1762,117661570228375),(1777,1148524020469506196),(1779,106115154305177),(1780,122105418783589787358388268),(1783,1135026966690889852),(1784,9150584977339186798744),(1785,1035947774888738918),(1791,106115154387103),(1792,1148524020670898357),(1794,140200686035113),(1796,140200685994141),(1797,140200685936797),(1799,125907236135081),(1801,1148548212476879039),(1802,981897982156111924),(1803,140200686092457),(1805,13909236878833135034399),(1809,140204712665257),(1810,16979918948),(1811,106115490046121),(1812,139101174423721),(1813,1148557008100360380),(1814,1139538264443093156),(1815,119860593524808),(1816,140200551743647),(1817,13134550211474074664996),(1822,810733705034899477),(1823,8412399899736201928725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c28a8c710e5d 0x11fc331883515b6 0x115e0c0869f01b6 0x44c0ef8b8f1849) (w 0x213447f80db0642 0x182422b880911b2 0xf4c05c82490302 0x6cc13b81b087a7)) (q (w 0x60c4758c0d018a 0x1ff465a83cd09ea 0x6c62948d3f109e 0x32c438d8d5f0829) (w 0x274c456846b0e82 0x13a4271848d0a86 0x115e161847f09c2 0x1ffc246c3e11b75))) (q (q (w 0x7aa2b4cd27094a 0x19041ad836104c6 0x1eb41768b5f05ae 0x1d1439e86f70d06) (w 0x191423f84570ad2 0x3842a683210586 0x140138c1883d7 0x8042dd83db06ba)) (q (w 0xe445b283231c1e 0x7ac25442d7997a 0x6c416b81070ad2 0x12c0dc859d0912) (w 0x1f9469f83210586 0x60456a87ef061e 0x14a405c824908fe 0x2e412487f10fee)))) (q (q (q (w 0xd745b041b187a6 0x325c2d68767116e 0x23ac38c87710c02 0x11fc45a8a5b1852) (w 0x123445b41eb81b6 0x7aa16bcd27094a 0x2b54294859d0c12 0x23ac1e683fe83d7)) (q (w 0xb0c08c830f92ce 0x2b54025847f03d6 0x7ae0c080db0172 0x32744ad80910925) (w 0x1bac4b586a90e6e 0x22bc08c89670dc6 0x191423f832103d6 0x60406d8ad50096))) (q (q (w 0x36c23f830e8123 0x233a0f5c1190586 0xc3e4668a87176e 0xc3c2a6874914b9) (w 0xb0c08c81eb0656 0x36c04888c71152 0x14a456a804b0362 0xf4c32281810372)) (q (w 0x15744b08a828123 0x152427484e310ba 0x1fdc3ff83cd1292 0x11fc30488650ffa) (w 0x6b405c82490b3a 0x77c0ad41b187a6 0x2a1c3528843061f 0xc8e19080db1852))))) (q (q (q (q (w 0x25dc0ef89811a4d 0x36c23f83231082 0x115e3b88aa68647 0x210442182111852) (w 0xc8c083811305fa 0xb1c42343238642 0x25ac20a82d907ae 0x138c28989df171a)) (q (w 0x308435286a309d2 0x44c0ef815b1512 0x236c41d8905120e 0x36c23f83210646) (w 0x2a1c46743238302 0xc8c4da88cd118e 0x19140c0860910ca 0x6c404880b907a6))) (q (q (w 0x1a8c4b582d68647 0x20cc08981df02b6 0x12c06d847f03d6 0x22bc5b8883a85af) (w 0xb5e19082d701b6 0x23345438865119d 0x1841e78142891b 0x1afc47d88cf03f6)) (q (w 0x84434986d91b16 0x297c6c082ef06e2 0x12342a683ff0e92 0x11fc0f5831b0656) (w 0x13a408c82c301b6 0x20d446381810b56 0xc8c02582d71152 0x6041e980910362)))) (q (q (q (w 0x325a048c0b90b3a 0x6c62a487670b5a 0x27f438d86c91286 0x2d9c24a872f0e6a) (w 0x12746ad8609121e 0x125216bc59d08fe 0x1d244d9854d16ce 0x4641b28d810de2)) (q (w 0x255c4d482d7117e 0x201c06d88f908fe 0xb5e0c080b90492 0x2e7c37884e10cfd) (w 0x7a41d187e11b02 0x3692191c0db08fe 0x2a241b083c907c6 0x25d43588a8113d6))) (q (q (w 0x7ac18e83170646 0x36c47c847f121e 0x14a456a88bf0232 0x2d9a18ec249100e) (w 0x26cc191c4950c12 0x44c0ef815b0d4a 0x36c16b831d1096 0x92404888d7100e)) (q (w 0x24605c818108fe 0x132416bc5970c41 0xd8611982fc863b 0xdc64c78a331031) (w 0x88416a8b2b0ead 0x36c4ed43d38b2e 0xbbc5898c9c87ff 0x18241e9448d92d6)))))) (q (q (q (q (q (w 0x77c1b1897487a7 0x15761c789dc8953 0x1ffa2b4c5bb0bed 0xd840b645ab8492) (w 0x25221b0c3570992 0x3343f284ed0b3a 0xd86543810706c2 0x16aa33fc9990355)) (q (w 0x127433f836107a6 0xeda1b0c2cf0002 0xcb424b467f9306 0xb3c71e87e509da) (w 0x125c15e867e892f 0xb0c1e6847f0c46 0x125c4328808892f 0x125e2cb83570fde))) (q (q (w 0x125a33fc29714a9 0x188224bc5ab06c2 0x424b8999143e 0x31402a8a76892f) (w 0x16ae2648cb702da 0x252438984ed0fc9 0x1fbc09087e70b3a 0xf341b0847f0b56)) (q (w 0x125c543810707ce 0x26640d580b886c3 0x2440c0800106c2 0x219446043618172) (w 0x16b430d4497916e 0x7455488030b57 0x1ce434184ed065a 0x125439a87690e36)))) (q (q (q (w 0x334411461b879a 0x93c33f468587a6 0xbba33fcd61076a 0x4641f082298452) (w 0x204c411853f0586 0x25ac39c86f702aa 0x186c342853f8e5e 0xf3424a82cf0c46)) (q (w 0x167415e80db08fe 0x142c4ad461b893a 0x2514342c70b1772 0xe8416782e507a6) (w 0xf3424a872f12d6 0x1a7e24e80db08fe 0x125c4b3832d0a7d 0x1ce4341861b0d3e))) (q (q (w 0x36c23f83cd092a 0xaf433f81b10b3a 0x1cbc4fe854d0b3a 0xf3424a87350e36) (w 0x83a0d8c0db08fe 0xcac5d6453f9aca 0x256c1778281037e 0x4646c08c1512ce)) (q (w 0x1a0c35586f70586 0x186e397896b0e72 0xd8405c81b10121 0xa4c22f41b18302) (w 0x16b422fc5ef0bee 0x1a7e3228623003a 0xf4c34f86851221 0x1a0c4b58967115e))))) (q (q (q (q (w 0x2d5419687390e5e 0x11fc24e867f1036 0x167415e83a1059e 0xd842a680b90122) (w 0x1ff20d8c1b10302 0x6c405c86090492 0x19fe1ab87fc86c3 0x20842ce82bd0d3d)) (q (w 0x11fc24e83d3019a 0x2cdc1764685859e 0xb0c08c874903d6 0x36c4738685116a) (w 0xc545d78d8083d7 0x18240f546858e92 0xd840d880b90122 0x182448241eb8302))) (q (q (w 0x6c405c81eb0d3f 0x24c43858d2683d7 0x186c4b588b507a6 0x382c4108b550e5e) (w 0xb3c23f849d1276 0x7ac34f86090742 0x6c405c80910302 0x92440341b186c2)) (q (w 0x9b20f5c1b10172 0x12741e989431522 0x2cdc4b3426d921e 0x25ac13688bf1b02) (w 0x1ce439786f70d06 0x24423f8323059e 0x7ac06d81b10172 0xb0c47541eb8302)))) (q (q (q (w 0x20a4197831501be 0x18247058b671c2e 0x7ac4ab83a108fe 0x6040d880b90122) (w 0xfbc1f68d5c8123 0x6c601a840a8173 0xc5c3a18cb105b1 0x1054369872906b6)) (q (w 0x11fc4ef81850e4a 0x60416180910c5a 0x33d440c41858a92 0xb0c0c2877c83d7) (w 0x26c05841858302 0x291c38d81b084db 0x6c618583e90e82 0x35f424a824b0925))) (q (q (w 0x13ba125c9df1366 0x125424984a5003e 0x26cc5188d7d05b6 0xbb437886f513be) (w 0x256a191c2c308fe 0x152c538432f90ee 0x26e21b0c0db05b2 0x255428a88490262)) (q (w 0xe56282850b072a 0xb3428b83630309 0x60423f8a4d099e 0x25044cd80910c5a) (w 0x24423f895508de 0x4413850b11ea 0x1bc5b78954830b 0x14dc42487f50a2a))))))) (q (q (q (q (q (q (w 0x25ac693894112da 0x24341e684950e5e 0x92c3be42cd88fe 0x11fc288850d06ca) (w 0x1bdc5ae424b8586 0x26641e684950e72 0xb0c23f85050a82 0x1cdc4cc801a87db)) (q (w 0x6e47586eb079a 0x5943f481830169 0x16d43a589410f72 0x105442480d10856) (w 0x144428a850d0c92 0x6c4658874d030a 0x22f423589990586 0x14141ca85430a82))) (q (q (w 0x11fc06280df104e 0x201447a80910302 0x1ee205ac0010a16 0x20120c2c4f30a02) (w 0x6c605a8001059a 0x209c18f801b1af9 0x92c4aa83ed0037 0x2d40d888bd0586)) (q (w 0x244316818108fe 0x2d6000850b11ea 0x11247118acd1091 0x1d2c42441b191aa) (w 0x14141ca88bd0242 0x406280df104e 0xbf2125c1070a16 0x125439789fd13d2)))) (q (q (q (w 0xb3623f890d079a 0x4402824b020e 0x26642358404872b 0x209c2828cc90a86) (w 0x23ac39a831f0e36 0x22f41618929092a 0x2d424f824b072a 0x2440c0847f0362)) (q (w 0x2d62858001100a 0x92e10a83ef148d 0x21a1cac1310d41 0xc5c1d440878586) (w 0x71405384d302f6 0x21241b581e1038e 0x19404388bd072a 0x19b400186890d5e))) (q (q (w 0x101420683e900aa 0x1af44d9871b149a 0x1cf43a087050dee 0x11fc4aa895b0e8a) (w 0x38406780b511ea 0x26641e6854308d6 0x209c04885050a82 0x4402818101be)) (q (w 0x19cc0fa82e08007 0xb0c45687a9065e 0x11bc45e827f1282 0xf3400180bb081e) (w 0x23d423f85411332 0x141407080cf016a 0x60406f88270122 0x50c4a040038002))))) (q (q (q (q (w 0x15fa032c0550a6e 0x1fd42588d650bc2 0x29e29b859510a6 0xf9c641864701a1) (w 0x27a405389410a92 0x1dcc04388bd121a 0x256c3a287410dee 0x209c048850512aa)) (q (w 0x2ee000818101be 0x7bc095897f0fe9 0xb0c0f540d18a0a 0x21243dc80d1117a) (w 0x2ec29485250a36 0x31406f88270006 0x2d440280910302 0x24a424a40038002))) (q (q (w 0x1cf4068c9b30177 0xc000847f12b6 0xfb44134003816a 0x37c67488268287) (w 0x1cf44d980bb038f 0x11fc00188d512b6 0x405a80910302 0x19603281688007)) (q (w 0x28ec20a88570e79 0x25042a483e71236 0x1ee421585bd10a6 0x32c4396874b0a3a) (w 0x4841b281231092 0x255403288bd0586 0x31405a88f508fe 0x37c41380910a0a)))) (q (q (q (w 0xc083890d079a 0x1960008181100a 0x212409081ef1179 0x235205dc10701c6) (w 0x209c05d8065038e 0x2440c080c501be 0x1a6a032c0030002 0xf3424a872f12d6)) (q (w 0x41c48680bb88fe 0x17e41c641c78002 0x1b1c2d68c1b192e 0x19c433c86430db2) (w 0xc5418b86f70f6e 0x1ce439781f503ee 0xb0c24a89e711d6 0x23d4282892906ca))) (q (q (w 0xc7c49488ea83d7 0x48c08e81eb104e 0x25540e388bd0586 0x2d4048818108fe) (w 0x2d603280030002 0xc08380650599 0x16fc12b411d8002 0x6c08380e2838f)) (q (w 0xb0c09088490a52 0x11fc05a811d117a 0xc00080910302 0x48445e401b80ca) (w 0x235422480a91092 0x24400181070036 0xd6c6f440038002 0x143c1b183228037)))))) (q (q (q (q (q (w 0x37c5cb8d7c80cb 0x2a62708505104e 0xc05ac60f126d 0xbca001c0010122) (w 0x127424480e38996 0x476000800302aa 0x77c0ad80d10d49 0x11fc08e88490226)) (q (w 0x40c0800301b6 0x1b6c14e83a881a3 0x1c0c572896506be 0x36c35286a913be) (w 0x36fa08ec1e5063e 0x4740ad816100ba 0x11fc03d84150dae 0x14440f2831f01b6))) (q (q (w 0x322c0e8405d8a1a 0x41c39c809b0d6e 0x140439984930f72 0x1f7c60b84e109e6) (w 0x1274244850b00ba 0x36c0aa88f508fe 0x17641381e5063e 0x1ee423b84cb0a8d)) (q (w 0x1ee60b872d0a3a 0x14043dc85271be1 0x1274244807b09e6 0xc00081550122) (w 0x1a94614890c80f7 0x1ec424811319a2 0x40688827063e 0xbfa03dc1810006)))) (q (q (q (w 0x1ec05a40d180b2 0x179a03dc0910002 0x55424e84890a16 0x1d143418966823b) (w 0x27ac4ad832f0746 0x7ae08c82c301b6 0x7946be86e51829 0x4740f541ef8586)) (q (w 0x24208ec1ef104e 0x403d88d51c52 0x142c0aa870c83d7 0x9fe1ac8a3883df) (w 0x1f7c6c089670576 0x1ce40f186f70d06 0x14145448493104e 0x36c23f81ef09c2))) (q (q (w 0x97c19841ef8232 0xa040cf8303053b 0x1a0c177896714be 0x2b3c19787450dee) (w 0x4640f789eb12b6 0x18b40f588bd0586 0x60400180db0122 0xe000807b11aa)) (q (w 0x2420cfc17b0391 0x1512048c0030c0e 0x44c18741c98992 0xb36711891083d7) (w 0x92a170c00507b5 0x17945f8424b8246 0xc3e3d5895a85e7 0x67218bc6cf0851))))) (q (q (q (q (w 0x75c610419d8776 0xcba191c1130a2a 0x257a198c51506ea 0x155424a435b8b7e) (w 0x1cf434189b314be 0x11fc08c895b0e8a 0x1b940ae435f81b6 0xbbc2b38c9c86cb)) (q (w 0xb0c66686f10e7a 0x2ffa1b5c11908fe 0xcc21c6c3b31636 0xe5616183318242) (w 0x181c0008003110d 0x2dd41ad85ee8747 0x1d121adcc510b9e 0x256c06f89a518b6))) (q (q (w 0x484413831516a6 0xaf44248a13076e 0xb0c44384490362 0x181c2c28c3f117a) (w 0x54c44341b18746 0x181c0d883ed9146 0x17bc2db820e88df 0x17c2e982391aca)) (q (w 0x26fc1a2833716a6 0x161443c82cf057a 0x38a445b44cf8746 0x22042248843072a) (w 0xd6c44544cf899e 0x176c2be44ef8b0a 0xcdc5a9805f1222 0x161427789bf068a)))) (q (q (q (w 0x251471188808a2f 0x133e1d184cf0a2e 0x225228bc9bf1886 0x133e26785170682) (w 0x27da277c4ef1101 0x145e2c2835b0c1e 0x16342a5c9bf1c49 0x1ff468783f88aab)) (q (w 0x17bc6b985b708b6 0xaf45a985d30bea 0x127419b834500be 0x17bc14b83b48bb7) (w 0x24c415e8b530b6e 0x163471285550bb6 0x11bc1d18585099e 0x24ca237c9090747))) (q (q (w 0x11bc2c684cf8c1e 0x181c1d189470002 0x11be303890c8747 0x22ba2aac9bf10f1) (w 0x112441d83951c52 0x275444545db90f2 0x16145ff82cd10fe 0xcdc5a980010b0e)) (q (w 0xe8c23785550bb6 0xb362aa8341112a 0x176e30389bf110d 0xed449b82971405) (w 0xc4de85850b12 0x176c19b8b53110e 0x181c4a382cd0746 0x176c2c580008bb7)))))))) (q (q (q (q (q (q (q (w 0x22f2166c3a3059a 0x251c0d843a39c52 0xe0c42441b18c0e 0x179608988488bb7) (w 0x6c630381b107d9 0xc1d1835f0169 0xe8e1668607128e 0x7bc42483f11179)) (q (w 0x181c16683a30a2a 0x22741ad88a683df 0x297c04489668747 0x1bc42a787248113) (w 0x19443248d81141e 0x423f82c30232 0x1afc04443ed912a 0x153e5ad8d8087e3))) (q (q (w 0xd7e000835f1129 0x2b4a2f3c21b0d15 0x16142a685e706be 0xfb4569435f8002) (w 0x179c1af80010a9a 0x16142a68879137a 0x22521afca4f0002 0x256c3a2868312ce)) (q (w 0x179c45a43ed8232 0x191e61f88ae8c37 0xffc44d43ed87da 0x1a26172804b1266) (w 0x41ff85a506d5 0x241c44a82e50096 0x1a242db85ef0ba6 0x191c00085850c92)))) (q (q (q (w 0x1b9416f436b87da 0x21e44de836a87db 0xd1418a8b5306be 0xd7e1a08347066e) (w 0xdae2c385850745 0x368435487370061 0x1b8c375896f12d6 0xc623f82c312ce)) (q (w 0x179c025836b115e 0x15342c384ef137a 0x22521b5c0010b0a 0x293c172804b0062) (w 0xe8e18a8341068e 0x21c41ffc5d70781 0x175c48844ef9116 0x26f430d85b70bde))) (q (q (w 0x2d4c1b583a309de 0xd1418a80010b0a 0xd041a38a4f066e 0xb340d8855506be) (w 0x228c0f7888686bf 0x10044d041ef8c0e 0x464000830f0806 0x1d242d28724861f)) (q (w 0x19443248d810de2 0x11fc06d82c3061e 0x12c08c80010b1a 0x183c5b5436b85ca) (w 0x38a430788b48747 0x42c68e2509df 0x7bc00083a306d6 0x54c0f7c35f059a))))) (q (q (q (q (w 0x152a1b5c607110e 0xdac000858d0682 0x25120f7c35f03de 0x133c28b87490a9e) (w 0x464187804b0a16 0x162c1d180db05ca 0x7bc0d880010b1a 0x389427782cd06be)) (q (w 0x6c4000835f0b1a 0xb9402580308363 0x184c0d8403181b6 0x163430788cc8363) (w 0xb362df835c83df 0x235400081ef118d 0x231a0d8c1b10c0e 0x17445d141ef8b1a))) (q (q (w 0x61c26f430f8b9e 0x28bc1a683fe86bb 0xd3e186834e869b 0x64a1afc2c31af9) (w 0x14ac25d436b89ba 0x133e1df8b8487ff 0x1a3226ec485199d 0x2c04e44ef8672)) (q (w 0x10ce1dd8432813b 0x12a205cc3bd0171 0x34c34c44a98222 0x103e282840e8a2f) (w 0x31ba2a5c5051c55 0x108404e454f8b12 0xf5607383d4813b 0x662191c0d50645)))) (q (q (q (w 0xf3424a4199868e 0x179e1ed85608aab 0x186e0f4806302c1 0x1caa323c3d71719) (w 0x41c06846498a3a 0x11f454681e51842 0x38c3ef882700ba 0x250435582210c36)) (q (w 0x12242aa85890e72 0x1ec2c2847f093a 0x25544a388050362 0x47202ec60715aa) (w 0x2122068c1b10c0e 0x1ce435581eb00ba 0x22f430789370aaa 0x6c4620890d01a2))) (q (q (w 0x181c451847f100a 0x16244b6894080bb 0x1ec02e890d016a 0x181c4a381b11882) (w 0x3bc04681b481a3 0x16fc3a58b9f0306 0x190c08386490f72 0x1cb441380870a0e)) (q (w 0x1ce418a831f0dee 0x24341e6855511d6 0xb0c0d880a900ba 0x181c45180d1117a) (w 0x162449a40a988fe 0x2a44aa890d0a52 0x251c0d88c4100f6 0x2a630380b50c0e)))))) (q (q (q (q (q (w 0x2ec397810718e1 0x22f4486847f0aaa 0x21244aa85151882 0x371205dc6070152) (w 0x355c671853708c6 0xe5405d80b481a3 0x228c054884912aa 0x48419740bb8c0e)) (q (w 0x353a071c2c306c6 0x2dd43fa8d650aba 0x16244a085370442 0x16143078937121a) (w 0x50c032411d917a 0x484071831f0a16 0x212405d811d16e2 0x174054807b02aa))) (q (q (w 0x251c31688a31882 0x1760d8860711ea 0xa602c8b410051 0x56a032c7770ae1) (w 0x1a1c351407b83ca 0x176309805c8153 0x291a05dc0d5101d 0x47608c86b90c02)) (q (w 0x150a05dc0bb0fd5 0x19242a1414388e6 0x224c0078ac6865f 0x150a2aec5250a36) (w 0x1fd40538d650bd6 0x141442985370442 0x25042c480b4814f 0x29e4868585014e)))) (q (q (q (w 0x68412a85d31ae5 0x16244a088530b7e 0x1cb41d6893707f2 0x243428285850c1e) (w 0x142c1f389348343 0xe54071837112aa 0x22f416181a11092 0xc0d8849d014e)) (q (w 0x37c413890d128e 0x36c40280c51882 0x181c451860700ba 0x163443f405d8c26) (w 0x40d0c879014f 0x1aca1d6c60f00ba 0x2166cb75059a 0x1e8a2b8c05d13ee))) (q (q (w 0x24007883919f2 0x14a428584591126 0x16f42f646878a36 0xd64166868708ee) (w 0x2dd42e78bb717f6 0x17400085850ae2 0x161c48343ad875a 0x17400085718b1a)) (q (w 0x24c42c589048bdb 0x41d685ed0d0f 0x15c434343ad80ba 0x6c433283ac8bdb) (w 0x199445341b180ba 0x6c630781b0875b 0x2252343c58b1221 0x20e2344c89d0b16))))) (q (q (q (q (w 0x184c0d8468b801e 0x1fa46c38d728363 0xbe2346c2550ba6 0x2ba34cc2210d66) (w 0x350c05642a98552 0x7520e5c1830396 0x140462741d58136 0x13c42c469b89e6)) (q (w 0x83a16ac59705aa 0x1a7e11c8d6504ea 0x34ca145c28b04ad 0xf1442c46a18442) (w 0x72e03f81ca8d63 0x354a35cc2c505b1 0x2ef42518373090e 0xb94025896b198e))) (q (q (w 0xf425346c98232 0x25ac08c8bbd0d92 0x1b3e0f187ca8d93 0x141a369c1e91a15) (w 0x46454a46db869a 0x19cc08f88f28e07 0x1c2e2438dae823f 0x2b2386c12b0a6d)) (q (w 0x6ac43c40ad812e 0x1ca60628d0c8e23 0xb62230c46107f1 0x1a8c4ef896b130a) (w 0x187a395c15b0d4a 0x16dc34f472d9c36 0x17e2ca805f0bde 0xdd40908a431311)))) (q (q (q (w 0x1bdc4b58cc48b6f 0x1cc630f87a10f2e 0x24321e8c3d10ce1 0xe7a399c7df00c6) (w 0x21423a0c24f04a2 0x1f9a05bc2cb016e 0xe6a165c1210232 0x5821cdc24f04a2)) (q (w 0x278c20543ed87da 0xbbc2ff80648e87 0x19608e8603148e 0x1cc208ec51b176d) (w 0x1d2e090851506ea 0x2a9a3a6c1b11889 0x25ac4fe84a7160e 0xe2c081475787ce))) (q (q (w 0x1d9e3278d808207 0x34323b7c1e31a15 0x14542db477781a6 0x1df623b85428b6f) (w 0x1caa3d5c4770a79 0x14942da47e98226 0x19608c80649007 0x2e7455683590321)) (q (w 0x36020c8c1190f2e 0x17742f948519556 0x245c2ca835a90a7 0x20f4090873090af) (w 0xf44202485986b2 0x173460984550e16 0x153c55384270506 0x1c7442b83e70a92))))))) (q (q (q (q (q (q (w 0x1e5c3cf896b13fa 0x1f043df861f0e0e 0x237c31683a10cd2 0x19142c681b10c22) (w 0x20643018d2687a3 0x171420e883d0242 0x109e30881b10a9e 0x2dd420e850b10b1)) (q (w 0x109c48b85cf176e 0x1e5c37b896b13fa 0xf44464861f0f42 0xf462c686110362) (w 0x1d2c213c4491079 0xf4449086651192 0xf462c681b10c22 0x146c2f98477189d))) (q (q (w 0xf0432b85bf0566 0x1e5c4fe854f0b8a 0xb345fd89170c3e 0x6c41e888b10b1a) (w 0x30fc46442cd8c22 0x22c416689210cca 0x1d340d8861107a2 0x184448a8901123a)) (q (w 0x129a166c6070362 0x1e5c0c8896b0a16 0x183c16641918232 0xf061558b52859b) (w 0xef61de83bf0941 0x46e479811b023d 0x47e2d1854f1279 0x2a9c36882830f01)))) (q (q (q (w 0x8a208fc11f0a9e 0x642114c3e1093e 0x46465443bf87ce 0x2ef42b384a687a3) (w 0x7bc466444992d6 0x127e343894483df 0x642043c119010d 0x34c688456791ca)) (q (w 0x19a6075874e8b9b 0x2fca343c78b02da 0x121c68346d180c2 0xf9c605894c8e0f) (w 0x2ab417485728e17 0x75c0af42e993fa 0x1441fc474b8226 0x1c2a3a6c57b0afa))) (q (q (w 0x8da385c96b13fa 0x80c3a982a50156 0x2dd2055c07100fe 0x14845db42a5870a) (w 0x24f44a789270e9f 0x12cc07e85748f03 0x3f418c83fa8aeb 0x14842b183198966)) (q (w 0x57c06c84228f7f 0x42425d81071a22 0xfac678884503be 0x27f42b6856f07c2) (w 0x187c3d087970d56 0x23bc2d285a3048e 0x2342123c58b1172 0x246448482471596))))) (q (q (q (q (w 0x22e429087bf097a 0x91e3c0894f124e 0x12fc29085750c41 0x249c12389470847) (w 0x3c3aa4247929e 0x12ca2b7c00d0012 0x91c4004575897a 0x4e426089ee848f)) (q (w 0x22e44a782470b47 0x19844a54247924e 0x199461f88d08f03 0x6ac44147818f02) (w 0x2f1430f47bf897e 0x1efc3c089469033 0x1efe1e685a08f03 0x15ba42bc5d10af5))) (q (q (w 0x91a2b7c4f30a02 0x91e45c89270f02 0x1f23c0ca1d0925 0x10d42d9407d8872) (w 0x114c2ff84a0886b 0x137c007443988aa 0x12bc56f83f88943 0x15f42c082fd0ba2)) (q (w 0x15ec0288226895f 0x1b9c32042278afa 0xcb406f84ed05b2 0x1b9e28a8c668b67) (w 0x2bbc0a8833317fd 0x33344514859967e 0x29544a082050aca 0x9e4238868d134a)))) (q (q (q (w 0xc342f785f5073e 0xc1da83b70b0a 0x194c2e28887057a 0x1cf451888d50f76) (w 0xdd428a86e70cc6 0x127423f89471092 0x254c45e86230c8a 0x28c42b5400380ba)) (q (w 0x159623f86a90e6e 0x15ae06f8cb916a9 0x1502373c28f1619 0x444688485d89e6) (w 0x22b607e83fa9127 0x236e495824910f9 0x102a46fc2cd1225 0x1aac38e815f180a))) (q (q (w 0x187c473c7a10f3e 0x11ac60b890100c6 0x1f5c0ee84f30c3a 0x2e7c27985430ff2) (w 0x237a475c4f3107a 0x2ca2475c8eb0a5a 0x184447588ef8c1e 0x23ce308891291d7)) (q (w 0x2e7c3eb491b859a 0x34c40c80631253 0x23bc4808613112e 0x24f40f18928927b) (w 0x246c25e87f9103a 0x23ae42e84f311d6 0x23ac26384c111bd 0xc7c6de48df90ba)))))) (q (q (q (q (q (w 0x7a40ef87c691d7 0x24a602882fe9237 0x1ad249ec34510c5 0x2ee202ec92b00ba) (w 0x18c48046b58a36 0xf345e5493f8fae 0x253623185f29293 0x21e24b2c1b110f9)) (q (w 0x259443d496d94f2 0x2f9c0d88c4e92cb 0x41403a816e92ef 0x260e6508a2c9303) (w 0x4b44c08af70011 0x14042608c3d026e 0xfea4c0c4f30a0a 0x9ca4c7c45b001a))) (q (q (w 0x34324ccc4f30a02 0x266e18a834718b2 0x1a0c4cd824304e5 0x266e1bc861f0f42) (w 0x221c4cd860f0341 0x13042a085190c0e 0x21bc61f887110f6 0x266a4c0c9811337)) (q (w 0x11cc4cc499b8912 0x151428f82729343 0x269627985010982 0x266c24489a11301) (w 0x313a4c0c99b134a 0x31124cdc4790c22 0x147c32f49819302 0x260630989808cbf)))) (q (q (q (w 0x58c1fd8b33001d 0xeac02f8d1d020a 0x93c0a984c10c22 0xa5c50986e704aa) (w 0x17e4c082a3076a 0x17c28084771add 0x37c4ef8d0c80bf 0xb0c17687610de2)) (q (w 0x1e4400887a30c22 0x5ac6358107025a 0x54c2608c3f00be 0xd641db83151426) (w 0x17e4c082a3076a 0x1b9c02f8cd51a11 0x17e4c084c10546 0x26fa0b1c51910b9))) (q (q (w 0x2bdc4c0805f16a6 0x13dc535405f8982 0x1b9e1f9857a84ab 0xcb43bb45d98bb2) (w 0x370c230865c8eef 0x57c00a815a9303 0x8541f78064802b 0x25242bc8b5887df)) (q (w 0xd141be457988fe 0x370c0288d8a868b 0x26861e284b280a3 0x22c24d2c6650f09) (w 0x237a4d4c8b30362 0x6ac43d49b58a3a 0x198c48f49b98992 0x2d5c6968c7c937b))))) (q (q (q (q (w 0x2baa4e7c3851622 0x129a4e9c4c90492 0x27564b58aad1722 0x2c4427897b047d) (w 0x21ec15f847d0b3a 0x20f46a38055127e 0x16244ea86a315aa 0x1fe430383e7122a)) (q (w 0x28d44e749db9372 0x158c16789db1192 0x135408f49cf8c0e 0x25ac4fe83cb1a4e) (w 0x1a94351845312c2 0x158c4b1815f0e86 0x114e1f385890a92 0x13564e7860d112d))) (q (q (w 0x13540898ad51079 0xec226ac9b90ff2 0x18341e94743866a 0x135448b887b07a7) (w 0x167411e44d5893a 0x273e48b8d130422 0x1f5c49f81e902bd 0x276e15e82bf1192)) (q (w 0x37fc4eec6631191 0x2af44f1c607123e 0x8fa4f3c9b9093a 0x273c10782b30b3a) (w 0x504021883d0a2a 0x24544f38761043e 0x183443d84d51242 0x21ec24e83d3020e)))) (q (q (q (w 0x278e4f1883c939f 0xbf41088d130a2a 0x44c4f149e7922e 0x24544e7853713ce) (w 0x135449089b90ff2 0x181c4de49cf90f6 0x26f609d8b951192 0x1a8c4ed869f0bdd)) (q (w 0x1d5c2ce82110b8a 0x44c28a8d131906 0x15241f389bd107a 0x24844dc87f9122a) (w 0x273c306887b09aa 0x17be24e83d289ab 0x17bc48b858909a9 0x214226ac91510f6))) (q (q (w 0x1bc35845ef8586 0x1c34110823d1a36 0x25ac4c98d268d3f 0x1ec35286a313be) (w 0xb3444c407b81a6 0x1c3626085448d63 0x115622a83e50809 0xb0c06780e1024d)) (q (w 0x8541f58572819f 0x15ce2418492824f 0x1c323abc45b07f5 0x29ec64e470d8a42) (w 0x26e627f849a90a3 0x12cc0a4875715e9 0x10fc2a049bd896e 0x276e2788540939f))))))))) (q (q (q (q (q (q (q (q (w 0xe1432e49e38a32 0x14841fd89bd08c6 0x279e4f98558937b 0xc5424c85ff09c2) (w 0x4cc4fd49e98aaa 0x36433c41338982 0x38143ad40cb8196 0x131c4dc475b8f46)) (q (w 0x276293809c9373 0x254a4f5c51901f9 0x87c11b49ef859a 0x17ec2fc87f293e7) (w 0x3a407a878e8bf3 0x4ac09a878e8fe7 0x280e078816893f7 0x131c4d383cd1225))) (q (q (w 0x1ac037878e934f 0x35f406f8a049427 0x19c2502c9b313be 0x36040724a1d8192) (w 0x287e172804b1456 0x214623f885112cd 0x15aa3f4c0db0fd1 0x16a4247456b865a)) (q (w 0x1c2a2d4c9b312c2 0x2482385c06100b6 0x28a64aa81ab098a 0x222a42bc3f310ad) (w 0x19a40b54a299452 0x5ba094c12902da 0x3de09480f7004a 0x93c12882711659)))) (q (q (q (w 0x854054815e8253 0xfcc56040a980b6 0x28ae27d8cb28cd3 0x2bdc51589e31745) (w 0x2cbc46c4a339242 0x248425e8a329473 0x1a1e343816a9467 0x2f605e80c1035d)) (q (w 0x9c40178a0d1115 0x304713888a8183 0x28ee30c89208183 0x1a0c6c0827f1445) (w 0x232521c2bd0dee 0x174c2fa8a4108fa 0x6dc0d9831104ae 0xecc1ac8a0f018a))) (q (q (w 0xc54196882b09fe 0x20ac3268334811b 0x32720d9c21101a6 0x1842008d53090e) (w 0xecc0d9815d1b56 0x360417783590502 0x1b8c375896f0d52 0x127c2c5808d1446)) (q (w 0xb344ab88fd1222 0x1d142c282c30232 0x81c0f982bd1486 0x23645389f70402) (w 0xf45e381bf094d 0x2eb460f8d531b56 0x32406b832b0636 0xbbc4e08a230502))))) (q (q (q (q (w 0x1bdc341896b1b02 0x23430f87a10f2e 0x253c51d88a70586 0xb344ab81f311fa) (w 0x24bc08c83a11242 0x28a406088c11466 0x24bc1668a391116 0x2cba046ca291466)) (q (w 0x28a4519892f059a 0xb60168d088183 0x83a0d9ca110d0d 0x8d430c81290c2a) (w 0x6cc17280f71a6e 0xeaa0dfc4c7005a 0x131c0168201057a 0x4a61348128846b))) (q (q (w 0x13407c8235041d 0x6fc075878500d6 0xb40d982e50252 0x236449084c701ee) (w 0x222c04688090182 0xc542ff89e6805b 0x26cc4b08b8f092a 0x30628c84b6811b)) (q (w 0x7207bc0f31371 0x16ca094c5fd0c06 0x6ce094856b0bf6 0x262205ac6070169) (w 0x166c2fb41bf86c6 0x10fc70a420f8b72 0x129a11ac4d908ba 0x4644b58da91626)))) (q (q (q (w 0xeae2788e1484d3 0x25fa200c24910dd 0x28a20dc41b0a06 0xa5c12b42998532) (w 0x20946598e14852f 0x385222ec16315ee 0x146426cc47108ee 0x21ba343c5410a8e)) (q (w 0x3f4616497f85ae 0x2c5c290897f0966 0x2f7443749b9897e 0x6042c488949423) (w 0x182444d860b112e 0x284444c889d10de 0x17d413c82969453 0x135a14bc30d0bee))) (q (q (w 0x28ee24e8a338d62 0x1a1c57b8a2b0755 0xfac20443ab897a 0x1b3e23e86ce8d0f) (w 0x3822521c3350765 0x228a179c62105e6 0x162431249b99372 0x21bc30481811136)) (q (w 0x226444b88a3112a 0x1896451860b1372 0x295225bc145096d 0x26e619a83430ba6) (w 0x292c57782ab0669 0x2ad452588108557 0x1fb44ad873d1366 0x270c30588970802)))))) (q (q (q (q (q (w 0xda44464a539146 0x10043f68a530232 0x28d44464a539146 0x8442e2857c94af) (w 0x295c1ba866f0ca6 0x1d1451886f70f76 0xc8c089881112b6 0x1fb43118a531062)) (q (w 0x164c30588970802 0x18944538a291386 0xaf4437466f9146 0x2844451466f8cde) (w 0x13b43678ca28f77 0x204452782970232 0xda438983b5111a 0x296443782af057a))) (q (q (w 0x20c420087ed1386 0x1eec44c866f0a2a 0x28a42c9860b112e 0x18244518625114e) (w 0x22b461343699146 0xa6623382988c4b 0x119e030805b0ce5 0x131c44c8001112d)) (q (w 0x18541ee466f8982 0x11721eec49b087a 0xfe2339c6b10a76 0x2dac367cdc300a2) (w 0x199c45247bb8d12 0x2edc33088a69423 0x229411a86891453 0x13c426c4a538ce6)))) (q (q (q (w 0x229411a8a2894af 0x27ac3ab4a298ce6 0x229c29d84d9184e 0x28a433988a50cc2) (w 0x452b88968ce7 0x19ce52986731132 0x270c1b48663111d 0x294e33988a31453)) (q (w 0x22341cb81eb1061 0x1aac20087ed193a 0x124c397896b0e72 0x21944724a5788fe) (w 0x225c71e8a5714bb 0x138427884f50cb6 0x10041b4888f046a 0x19cc4518a53114e))) (q (q (w 0x116c4b44a5789b2 0x309c4bf875692d3 0x22644b48e1501fa 0x14ec52988a714ae) (w 0x19cc451843f046a 0x19ce34e8c1c846b 0x223a10bc03d042d 0xd740e3469d8cca)) (q (w 0x141c70a84f90c86 0x14c432b41c7945e 0x163c42b45078baa 0x1ac402f869c8a63) (w 0x215e31689c31146 0x148442e84d90a79 0x228c358866f104a 0x229c29ec62d1386))))) (q (q (q (q (w 0x226c44a858d10ae 0x19be31689c31146 0x215e2a282350a81 0x217606c84cf091d) (w 0x1f724bfc13f05f9 0x148442b47dd8582 0x17c62cd85f0945f 0x157a529c4fb1c29)) (q (w 0x13dc534455f84be 0x146428f8e1489ef 0x229c25e8a2e94af 0x294e2788a52945f) (w 0x106e00380ef0835 0x1a6c46f877d189d 0xb3448985070a42 0x199c332891f1242))) (q (q (w 0xac22283da8d37 0x111606b8a1c8057 0x1d8221cc4510871 0xa2a228c1350256) (w 0xbfa135c30d04d6 0x1654110857f0962 0xbfe4b6815c8517 0x47a258c76f0f95)) (q (w 0x1984490411f8ac6 0x287633288d692db 0x29963fc81b10ff5 0x24aa534c47f0ad5) (w 0x9ca53bc91d0362 0x34ba53dc4f109f6 0x2be41c34a7d81a6 0xf450f4a838e3e)))) (q (q (q (w 0x2e744be82f1002a 0x1e8435586f70232 0xbb401d82ee92fb 0x32c24185548077) (w 0x18435f86c30cda 0xfec25c4a1f80b6 0x126225ccd190a6e 0x13242bb485d90ba)) (q (w 0x13c427d87b88aef 0x2a2e303805c950f 0x27ea03ec26700f9 0x14145cf42678272) (w 0x269e26089a693f7 0x266a546c58d18a9 0x9ac14b499b88e6 0x27c609a89f0852f))) (q (q (w 0x16a22e3c5c71359 0x93c34645a9879a 0x46e1de811a8d1b 0x2a21dec0511301) (w 0xeec1b040a9822a 0xeee4de83fc86c3 0x232067c1ad019d 0x162c4a1408d81b6)) (q (w 0x1be470741ad921e 0x162c45b43fd8402 0x36c45246f9915e 0x19844034981900e) (w 0x201c3308808935b 0x2a3e33088be937b 0x3400483c51b85 0x15aa54acba3001e))))))) (q (q (q (q (q (q (w 0x14742a141298252 0x13d42a14a9b89ea 0x2a9633388ce9547 0xc43a4827f05d9) (w 0x2f22554c1190586 0x16345ec4aab98a2 0x11c423b8e2f152a 0x16142e7811d147e)) (q (w 0x9c1204a3f8c8a 0x8042fb847707b6 0x17b415985bb1c1e 0x28fe2c28a3f18d2) (w 0x11dc10782bd1549 0x17b454ac9431be6 0xef40d04aa598d2 0x231a145c5cf0516))) (q (q (w 0x11dc10782bd0cce 0xef62c5890f1c5e 0xa2c63485ed154a 0x2fa435985250a36) (w 0x451f81b1093a 0xef4000428b8912 0x31a42f68a950362 0x7ba1dec1b10002)) (q (w 0x2db452a8c510cce 0x146c1de85cf0d9e 0x16140d8849d0a4a 0x7be2448001147e) (w 0x195a1dec47108d1 0x2e5c4e0446983de 0x37cc2c58e2e94ab 0x206c2c58822952b)))) (q (q (q (w 0x199c5b8884a954b 0x2ab606f81b10f5e 0x2a94556856b11ad 0xb0c23f81b10002) (w 0x2ac627a835c955b 0x2ac455686170d11 0x2a5414586f90bda 0x257c0f78bb70baa)) (q (w 0x11a42eb82571c62 0x196c0008489147e 0x7bc3be846983de 0x1a2406f8a548efb) (w 0x2a942b081f3040a 0x1df427085030886 0x17b437c84690b72 0xa2c0f78bb718d2))) (q (q (w 0x7be000858508fe 0xa2e24e80d11181 0xa2c547849d01a1 0x2aa440340d18362) (w 0x36dc15e8d0f1302 0x15340d886611296 0x42c286170446 0x7bc06882e50096)) (q (w 0xc406d86848517 0x343c40484438232 0x16140d88a39057a 0x253c172804b0002) (w 0x7bc068828b03de 0x229a068c2230a9a 0x185c068828b89ae 0x314c068c1ef0362))))) (q (q (q (q (w 0x7bc068888b0362 0x2db433089f681a3 0x40d880d108d3 0x11a400040d183de) (w 0x21da234c1ef0362 0x48c18582c306b2 0xaf446088a7076a 0x244444586a10c2e)) (q (w 0x1274597866111b2 0x42c2847f0362 0x1a1623480d103de 0x18cc01d83170c09) (w 0xc416187490aca 0x2304453811901b6 0x23f444586a10c2e 0x12743308911129e))) (q (q (w 0x7bc000858508fe 0x11a42a680d10ac6 0xff412b40318d0a 0xc3423884770d1a) (w 0xaf41db83b5052e 0x198446c88091116 0x12740188585165e 0x7bc0d880010912)) (q (w 0x11dc1fe403188d2 0xabc1da8151052e 0xe544258443100e 0x36dc30b82bd114a) (w 0x255c44486a1117e 0x1534018894b11f2 0x122424e80d108d2 0x7bc00085850362)))) (q (q (q (w 0x127c33081ac8063 0x6c40f7803101a3 0xaf40d040018002 0xf1463087908063) (w 0x11dc2388bd883df 0xc5e2e0844c855f 0x6a21fec25b0ab5 0x1da0d4c00b027e)) (q (w 0x232a221c0070016 0x11a646a88c90002 0xbb224fc32d1321 0x38ba181c3050606) (w 0x274a182c47308f2 0x381444a46339436 0x11fc705881b0ad6 0x2bd2342c1b1121e))) (q (q (w 0x37ca350c523139e 0x2bf44cd474988f2 0x24923bec5050a8e 0x1d2243bc1b115fa) (w 0x21dc2a3847388e6 0x19944a247498a0a 0x12fc4a089fb0a42 0x1d260d889250e92)) (q (w 0x1d2443bc6fd119d 0x37cc28f85428e93 0x249428284730e92 0x14644fd44738362) (w 0x11ce0d8892508e6 0x11cc48b84bd0ef9 0x1d26166892488e7 0x2cf46f9447388e6)))))) (q (q (q (q (q (w 0xd1c33288ce8efb 0x1d2429089450486 0x14143d586071282 0x1d2428281630efa) (w 0x11dc2da8df28487 0x14b63a4852d0a0a 0x186c1e6808d0d49 0x183c06d89310bda)) (q (w 0x1ffc4838613113a 0x1d2425e89170982 0x1f6c30389410486 0x17b23bec50508e6) (w 0x22dc0888bc71392 0x1df44678c3f068e 0x150c296884303ba 0x1ffc48380630a0a))) (q (q (w 0x250412187490982 0x90e23987db0c0e 0x37cc4a2866510ed 0x90c28f85190a42) (w 0x90e3a486071282 0x11ce48f80011259 0xb62296c4c70982 0x1d2616182ed166e)) (q (w 0x15123bec51d13b5 0x10fc2a247ab92d2 0x119c34348778a82 0x120c22a8723099e) (w 0x267c69346878902 0xd5c4c0472388fe 0x182c48f861d132e 0x24b24c8c8890b3a)))) (q (q (q (w 0x18245b3872317ba 0x266e305891f121e 0x201a456c8ad0965 0x266c444499f86ae) (w 0x12fc16b499b9322 0x9a41148c9c93a7 0x1ce439786f712d6 0x11fc45f85550586)) (q (w 0x243c4e9892d05aa 0x247c3048939138a 0x1552114c59d0c16 0x8a44cf426988fe) (w 0x16744c8899b1286 0x2f7444442299112 0x267e2c4890e9323 0x9a437a848d0e5d))) (q (q (w 0xd5c40389810aca 0x265c47c894b121e 0x167430489390c3a 0xb0c305891f08fe) (w 0x14dc45f892d138a 0x8a44c8899b1286 0x267c04842299112 0x46445f85371286)) (q (w 0x34144968249100e 0x247c2ce8229020e 0x252c304860b1272 0x36c2aa40919112) (w 0x123603187e08453 0x37ba4a5c1e51051 0x13d426f499188ee 0x11ca4cfc1831337))))) (q (q (q (q (w 0x14b43a886191a56 0x244000895288e7 0x23a47098b74938b 0x14bc32d48e9857a) (w 0x4dc096877e8a5f 0x2224239816e93b7 0x3e404884c712a6 0x5bc695875088e7)) (q (w 0x11cc48f89c5125a 0x247c4e2892d0982 0x120c0ce4a5588e6 0x1d445924a8f8902) (w 0x295407a80e913b6 0x11cc48f89c5125a 0x1264547849288e7 0x11ce23988888ea3))) (q (q (w 0x12642aa8437099d 0xf2c3ba4437879a 0x170a3bac54907d6 0xa6213dc27b0896) (w 0x112e05780b30082 0x1b5c3c38a8317c9 0x28ac2ae88568daf 0x1e1e3588a108abb)) (q (w 0xbb24edc1dd1061 0x29564b7896b1532 0x28a2149c29318f9 0x21944534a298c3a) (w 0x146c5514a8f9452 0x17d410785d51c2a 0x1b4c3e582bf08fa 0x162455a889b1022)))) (q (q (q (w 0x223c0c0859d1386 0x1aac08c861d06d2 0x2a3c44e873d1366 0x229c52e8c9d0e8a) (w 0x182c44b847f1452 0x225444684010fda 0xf4c2c4889c86d3 0xda430488951136)) (q (w 0x127430588970302 0x44c53f8d4686d3 0xda61b4886e8803 0x21bc1b48bdd1131) (w 0x270e06586d886d3 0x229a514c0811539 0x28ee1b488a31476 0x35943d181470a6d))) (q (q (w 0x165411082bd12fe 0x22641b488a30d3a 0x25fe43788a71476 0x1a7e2c882010d3d) (w 0x9bc03980270415 0x1a7c11c89f90562 0x164402786990402 0x8e2105c22119c6)) (q (w 0x164611082b30b2a 0x20c444781df178d 0x10c3d1813b163a 0x41c1b488a300aa) (w 0x7fc5b78b730fda 0x82c5b582210b22 0xda4451897f0a6e 0x20da0ffc97f0d32)))))))) (q (q (q (q (q (q (w 0x15540308a1f0bfe 0x7fc437420b82c2 0x26cc4b0820a83ff 0x3543d087990d56) (w 0x77c44b8a590c3e 0x1fb4308860f1022 0x175c29e8c77038e 0x141c44a86890a42)) (q (w 0x26bc45386b1162e 0x22443338665114a 0xda445181ff05ca 0x14f6015827c83ff) (w 0x22622c8c5bb0be1 0x17c61f088e50aea 0x225a34ccd2d10dd 0x44c25343ab8756))) (q (q (w 0x198434c88a68d3f 0xda44518c3f114a 0x2f220ffc1ff111e 0x157234cc2bd0b2a) (w 0x130442b455d898e 0x225c00088990a42 0x15761b488a30aba 0xda4451888f075a)) (q (w 0x1ac4260845c8f47 0x1ac658b86b088bb 0x2964105c1e50415 0x225444b8811149e) (w 0x18440e3854d0b0e 0x223c44888a518ee 0x1e8c3f683691146 0x1aac29085d50bae)))) (q (q (q (w 0x1e644b089b30f42 0xda414f88a2838f 0x1536022822a853f 0x166c10082390482) (w 0xa7c0e347a38566 0x199c63b41c7913a 0xda4451861f0b0e 0x71e44e888f038e)) (q (w 0x71c1b487871145 0x1ac450841c7911e 0x228c44781c7053f 0x1e9c20641c786d2) (w 0x16b42f9846b08fa 0x225444d8a591292 0x223c0e383ac8d63 0x228a0e3c3691146))) (q (q (w 0xa7a1d6c3690d3a 0x71c1d688a70b9e 0x71e1b488a3111e 0xda445186890acd) (w 0xa7e44e81ff111a 0x11ac21b80610819 0x1b5c09385f70eea 0x362422a85c50b5a)) (q (w 0x227c52c86b11292 0xf2c0ff888d1122 0x227444d8549112a 0xeac1b488a30d12) (w 0x14845f682b704b2 0x276a1d5c1c7114e 0x1f2c03188e71a82 0x14840e3846b08fa))))) (q (q (q (q (w 0xadc2b483aa875b 0x71c453852117da 0x2964680885c8757 0xe1c2f883e5112e) (w 0x227c44d85490796 0x1a240ff888d024e 0x227444a83691146 0x10de5fd8a52824f)) (q (w 0x38542f985c10295 0x314408e85cf09b2 0x10dc401861f053e 0x28bc44c83691146) (w 0x228a0a5c8a7038e 0x200c0a583690f76 0x52e4538a2f086e 0x22941d5859b024d))) (q (q (w 0x8d42e285d5104a 0x1c743cc89611366 0x187c3cb89fd0f3e 0x444c8521176e) (w 0x21bc45383691146 0x1ac2093c14b112e 0x258438e81270b22 0x2fb430f87990f3e)) (q (w 0x14845db889d057a 0xda445180011132 0x52c44b886f114e 0x2fb2093c235038e) (w 0x14840e38235947e 0x228c44b80011132 0xeb42a1429f86d2 0xa7c30f8127112a)))) (q (q (q (w 0x225c00088990a42 0xda445188a70296 0x1f742588810824f 0x194c2de86fd0b8a) (w 0x2ea433085fd114a 0x295c41883750222 0x1edc2a1850b0a46 0x1e843cb86f70d56)) (q (w 0x7fc44681c70c3e 0x28cc1b488a3024e 0x52e1b488a3024e 0xda445185191465) (w 0x237c3078a58838f 0x103426b83691146 0x71c30f879f0e3a 0x11f426c87cb00c6))) (q (q (w 0x228c44a814b08d6 0x135a0a5c12706d2 0xda44518b6b0c1e 0x26520a5c14b024e) (w 0x26cc3a881c7822a 0x187c3d087990d56 0x14142278a4f0746 0x7fc446889f104a)) (q (w 0x225c44a814b09c2 0x49c26b83691146 0x135a0ffc3691146 0x49c0a581ff09fa) (w 0xa2a093c3691146 0x49c3f6855d08ba 0x2f1a093c3691146 0x2bca0a5c06303ba)))))) (q (q (q (q (q (w 0x388c43e41ff8a4a 0xe2c5d4883e8517 0x162c481429f86b2 0x12042ef8bea86d3) (w 0x11540fa82d30ef2 0x252468f866f171a 0x132c3098315079a 0x18442a386431226)) (q (w 0x2f9c21584770b7a 0x1524481862d11c6 0xe8e4b089b31246 0x49c1cc8a05103d) (w 0x150c1e686130cae 0x200c1d1851b11be 0x27f43cc89030c3a 0x187c3cf871d0f2e))) (q (q (w 0x2f9a1b4c3691246 0xda4279850117f6 0x190c13585f286d3 0x2f9c23b85010b7a) (w 0x2dd408e85cf10be 0x232c3078369124a 0x2cc4093426b8516 0x11dc34c887c8517)) (q (w 0x167c1b68d8286d3 0xc546728d0d0586 0x49c1d988b303ea 0x249c70282bd1a5a) (w 0x21f42c3854911c6 0x15644d3801f0ff6 0x1bdc341896113fa 0x1e743d087990f2e)))) (q (q (q (w 0x16b42e0895f0c3e 0xe6649185870a92 0xaf42f986551419 0xda4492839910fa) (w 0x150c2a38529107e 0x24b433388cb08ee 0x178c0cc436984d6 0xa7c40f865d0766)) (q (w 0x29320ccc2c30eee 0x244c0fb8639099e 0x131c7198bcb08aa 0x19cc0cc87fb134e) (w 0x25844fe871d0796 0x1e7c37b86831366 0x187c3d087990f2e 0x381415e81270586))) (q (q (w 0x1ad44598541124e 0x9ac49686671196 0x47449285870a92 0x146c2a189031246) (w 0x21f41b4880317ce 0x37c19688668333 0x21f470281270c3e 0x13d4489881f079a)) (q (w 0x240c5f3858d09e2 0x1fea14fc471087e 0x149424f8545098e 0x13c427f8be7103e) (w 0x382c284436989f6 0xe8e06f898c8733 0x207c28184f50731 0x1a0c1b489130746))))) (q (q (q (w 0x161c161861f0f42 0x34b449281271166 0x24b414f86991c0a 0x232c491819910fa) (w 0x666135892d0cce 0x370c028846117a9 0x173c2c7822680a3 0xe243d1895e844f)) (q (w 0xb9443e88e9141a 0x22cc696887c853f 0x146c2a0429f853e 0x232c14f819886d3) (w 0x666135892d0cce 0x187a135ca63024d 0x37c479429f9306 0x16344814399903e))) (q (q (w 0x1e6430f860f1246 0xd1c1cc8d0d13be 0xe6661f88b3062a 0xe661cc89bf10f9) (w 0xe64093815310f9 0x199433088cb125a 0x237a0a9c199125e 0xd0409341998a36)) (w 0x146c2928be68733 0x757 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,74960116142588407275249749),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,1261025489527685125),(13,14905446628856175190060),(14,37783433354946641343717405),(16,936845489248256133),(20,67102135271649454511538321),(21,14228693133),(22,139649050722388),(23,106115691372716),(24,1026926829791813737),(27,972878135497531540),(29,93702598165046504173256710),(31,124824173590529663033212935),(36,9408875406122756071574),(37,1491011),(38,118758464233607),(40,1148544913942167742),(41,59848580340445931772117127),(44,105015642783903),(46,139104865665144),(47,139102650900633),(50,31435871731111196889497625),(51,99135754514013029111234565),(61,255041944922882352690147565590),(62,1207024624592855044),(67,93696436884977388666396697),(68,762659319474357768217977626628),(70,8458391268877382425687335111139353),(72,16913473660),(78,932332544510337159),(80,9150409306713055330424),(83,1026913082138239049),(84,31132533327436932286980103),(85,6678482549341814923397),(86,7674561686727914750087),(90,16979525732),(91,28412155085388391460806675),(92,262474421489161483201370275844),(93,756690509506453525),(94,846763051743076492),(96,120411020517526),(97,986374640124461203),(99,14942159953224739758086),(101,14942245541958624911366),(102,106115154387101),(103,51509329334359951176778211917119528966),(104,1144052859253235817),(110,7084207323526202368121),(113,28412966877254317213392927),(114,207993875794555023565875363844),(123,117111142981785),(126,122060287959175),(128,7822243731756700311687),(129,140201625657503),(132,10330559504839942021139),(141,119998505593084561550729220),(142,17114652891),(143,59485508650031222213458178638443257922),(146,1144050653183541313),(147,1474612),(148,4612172453921891459101),(153,118210788843673),(158,968373436358566035),(161,122060556329105),(165,36573843294889681027776529),(166,963870386419859607),(168,106114684649631),(169,14362288214),(177,139102919524567),(187,703177750965524787600768081940),(192,761165517469425716),(194,1139547059999326328),(198,140202498285722),(199,11437553313092724842521),(200,933483862479563845810486960153),(204,1148557007898222676),(206,262470492295739760873408970758),(207,389329884951174371177438964367626783047694),(208,125355600846953),(212,8486502191234995904659),(213,16711876777),(214,1135033558257049705),(216,16979255381),(217,563009332753899549),(223,11437373174605322559519),(224,2535556242401824443232662807896093),(227,10330505474288394600455),(228,136904097530009),(229,48060594305461619596001413),(231,16712007893),(234,8191286718314182787217),(236,586815014419263926450411569160),(245,10330568530181138620436),(246,12953452605),(247,65289927048272686871511094),(248,218259904036963),(252,1315079681447600132),(253,1315106069726666756),(255,17114529999),(260,99517413433477),(261,266421886471617520435987852708032078838904829782466580),(262,131401304367238),(263,1031438677635891369),(267,32039153918684608174850087),(268,1324114368627269638),(274,127005875159175),(275,9408879935012090527912),(276,102762421292397422382063641),(278,761194658957279365),(280,15237474523479968129046),(282,9408839393270333120617),(289,139103657238630),(291,7181353014),(292,16711491737),(293,3800421137435417001991),(294,1806001728584532012),(297,8781695134059420057773),(298,1148538315798208669),(299,12483674284),(304,6678405983748827086872),(307,824242854582845526),(308,12544240881519320178708),(309,106115557081140),(310,7674777876553733906568),(313,119860593524904),(317,138554371768461),(319,106114683756605),(322,6715299436706505596949),(325,17114341428),(326,77076068480927015890034836),(328,12953313341),(329,1076486767530926248),(330,67103500272163014149587092),(331,127557309030589),(332,131402243891334),(334,307041168638452088749129244700),(335,4464580474287509905446),(338,140203236270263),(340,7674714831655569309836),(341,12953313437),(342,9408654726441876037777),(343,125358957011044),(346,14647012062339038109700),(357,711652309847171095),(358,2072663),(362,9187518997881305768087),(363,136904701575337),(368,116561924366471),(371,15348159483824466067464),(372,1022571721747150195295640870967),(377,1148554808674230429),(383,10330933365181262250004),(385,1396149423549374486),(386,119860794368072),(387,15089819494548301324294),(389,12617964804669790674951),(391,1076487319165960318),(393,855787295843999891),(395,8117504253867792375948),(396,1148544363716608215),(398,136904701190297),(401,4685864854621132136473),(407,9150575966840859910264),(408,4685864854622742921247),(410,106115557081245),(412,103915996954781),(413,6715425574331791884309),(418,1139516821416157343),(422,1148557005885464733),(423,7084410015749225414812),(424,9150287705672744869909),(425,1135012671898681500),(427,16712007833),(429,1148557008771539137),(430,999920078253678749),(431,11363577191111229612061),(432,51177306289150289321057413483997577222),(434,1391626030229389320),(435,9150400305008204243029),(436,140202498285784),(437,1004404982089474194),(440,26297272838398426908868639),(444,14765719759),(446,106115691282591),(451,13208364209916567396422),(454,869299194304913565),(456,9408839379524156366998),(458,4685864854622742945823),(460,139101174472756),(461,864796144030818462),(462,1144019871287582878),(465,11363757346091440709661),(469,1148540514888941654),(476,80273342496835),(477,631418941240061543657545810054),(478,1071978770998018190),(479,933483862479563845810688286745),(480,139101174472881),(481,108311694327940),(482,109411205955716),(485,107599010100150317097787465),(488,84628017354219986402648089),(489,1121523315171057833),(490,8191345248066774179987),(492,100616656593031),(493,116561924366468),(494,8117540287063730061444),(495,125358554259588),(502,18135842811238431282331656),(503,3837386685925652897799),(504,960734561463297070718536327172),(506,1044962121572753543),(507,126458200178887),(508,117661570228358),(509,126457663250566),(510,107598382910851810972803117),(511,1148538315932745878),(512,26297162157933983040741384),(515,227806659189820761615267733524),(519,1148557008099983517),(520,869296994207998111),(521,140202497794193),(522,15053020595190753755202),(524,112709740839044),(525,923324795566891141),(526,17114710175),(527,113809252466820),(529,17114800343),(530,120406322233476),(531,9335007370532249829406),(532,224307217989731),(534,15385052987366054699085),(535,20771297059784266967696001725559767062),(537,37480611536681379444596764),(538,1639370194458026028),(540,108211478896886720404004943),(541,130567973429475023482552332),(544,99135754491495030974521361),(545,92369178484873),(546,14499438108649850052614),(548,124825465155388385798840342),(549,8818480512723286368396),(552,7822243730107432730708),(553,171523084204925404256942723121139979304968),(554,886464203882927368394676707396),(555,15348154995619142377510),(556,981897982156128310),(559,9372008966515297018032),(562,1148538865755807952),(563,14647043593583743614985),(564,1117010369560707136),(567,16979525704),(569,138550613057660),(582,9297807599670575439881),(584,28413151353713249686683668),(587,1121496371229933622),(591,11363757328498918924313),(592,8191345273908451557523),(596,3136239256746529644569),(597,20871848040),(599,1044962121707085990),(602,1148536666665304214),(603,999917878961954975),(604,7969961827024390922390),(614,756690507694350397),(615,32039670540121858879045636),(618,75264044941172009836642377),(622,1540281106178498585),(631,9408654724793481027741),(635,999919528094982301),(643,17114521807),(651,36573843357952170841579545),(662,1135026413377650809),(663,140202430939295),(664,127008962699471),(667,127005875314838),(670,71334445664062866655125668),(671,574473093641755076055350427813),(677,1148557008100098205),(678,1035927981531652233),(679,13208364209366677250121),(681,102762421355449467036540948),(682,12544240880419607224340),(687,107598382910851808959635501),(690,8701416189552167964401422949335060),(693,4612068869479248314397),(695,139103053660267),(696,126451958227045),(697,1531274456545263635),(698,122060220833990),(699,1121496923200757896),(700,267426484357436314166170918985),(705,1148545463832068262),(716,16711983320),(720,1603340298196131908),(721,140202162446489),(723,77075994693944123780792456),(724,126034354072506568654004260),(725,127555160875089),(729,37783433354946639397535773),(730,14899970255),(731,4685864846376405737503),(737,1135037413527748780),(739,38387232159456451411697686),(740,314470321470415540720478142508),(741,1648378493358686254),(742,36573843204818238504640534),(748,1148545463832207567),(749,9150454360303662465054),(750,1144045712428351662),(754,9150296695277598482455),(755,71335183677954199131553924),(758,126459139006569),(759,26296424243129542303227924),(764,37178453918299661143810121),(770,1927607717301207090),(781,10330505479785952739345),(786,77077507502626044578029774),(787,15237573608719084118071),(788,267426484357436302620157837320),(789,10330568523584068886553),(793,136901479833750),(795,9150301217023463555192),(803,126034243319966938024804357),(804,1117015316825890936),(805,7674768869354344947848),(806,127558852403366),(815,118761685901457),(820,127008090284239),(822,1751936540138848260),(824,1769950938648330244),(825,886458763716739102561779728391),(826,1873515038850056200),(827,126033542186047456325828627),(828,1823994134176776196),(829,1117014217448464504),(830,13134568226422340083780),(831,1121523865865715736),(832,3514653),(833,3547445),(834,77076142204801233260707890),(835,267917366081851534907446259885672749303423917843750916),(837,65894058146376852752597022),(838,8560329699376724566185),(839,139098422280216),(841,1751958533056086060),(842,32040297616812779986280454),(843,14352044320389790793794),(845,116556353404993),(847,12617996332615759814681),(848,118761685885087),(852,3514649),(853,3547417),(857,140200551833772),(859,3547421),(860,1387141674538803220),(861,3514655),(862,3547423),(864,3252517),(866,3186983),(868,1022576859608056048777141886980),(869,6715317487940734992405),(870,815238954265788563),(871,1148544913942167758),(872,99135754586070623149301765),(873,10330505479785952755729),(874,1783483730447679532),(876,1819512527466643500),(877,1148557006959206557),(880,815235655193903188),(882,2531609),(883,1071984270166909135),(884,27918278760),(886,125350030385157),(887,1265544484197122068),(891,3547447),(892,1035927977974374454),(893,105561640116296),(894,139101979811997),(895,9372008966515296960686),(897,819741999438700567),(898,3547457),(899,1540282755445891091),(900,119688268305299409180672066),(901,68623504908040331697814292930874253321),(902,140202162651289),(903,100616857968790),(904,16711876680),(905,106114214781085),(906,14765719697),(909,3481929),(910,3514697),(911,13208413748962578186278),(912,139102919516314),(913,31133049971391631775154196),(914,1878068121400131634),(915,1945622115810689074),(916,1387190602873364533),(917,232759023736076107084845989908),(918,36573843357957120254713887),(920,36573843389496062011432982),(921,1116971880478351369),(923,3514709),(925,17114259631),(927,130857454657712),(928,1144019320927789214),(929,106115624190109),(931,31133566511758590756855830),(932,93703115083708134332743700),(933,10330568511489306730504),(934,1071984270166900942),(935,17114652887),(936,841831266642862133021270769670),(937,815247201072816281),(938,80273342496875),(939,126457864577158),(940,3219821),(941,9408708752593296326708),(942,1026900988382969956),(943,80273342496840),(944,954843394345042004),(946,126034501659974905484714052),(947,93696436993075874351194137),(948,3481957),(951,10330505459994743455761),(953,3481959),(955,11363757329598631878681),(957,864771401797632064),(958,120411020501151),(959,1134987379439861884),(960,102770058275970783923052564),(962,1143994578694602878),(965,118757524684933),(966,1860053722890649650),(967,963850593599782998),(968,819735405523927094),(969,1035908187637710950),(970,684627416702812184),(973,13208364209916567396390),(978,657604719426961424),(980,31133566489239492302766102),(981,1148539965267435727),(982,3416445),(983,1134992872366907445),(984,106114684592287),(987,3383679),(988,1117012568181407864),(991,13134563722822712729673),(1000,257522057164172478927826354196),(1001,887309742174822532),(1006,130857722978449),(1012,232759024658444847513057091609),(1017,7896021699202881994838),(1018,9150409303414520447096),(1025,17114562767),(1030,16980312269),(1035,923334691171475592),(1036,4464580457792821952520),(1046,139103791849648),(1051,881501563393400308432514744324),(1052,711649014467035166),(1059,8296352310013454361379438493581316),(1063,1148556459015700687),(1064,26297272838395678129823769),(1065,76775497444674020832575662),(1066,15385147564608570695757),(1068,12953493663),(1069,972895730300788883),(1070,6896281736338326593711902633959430),(1072,1148549310646378630),(1073,139102986404013),(1074,17114800359),(1076,36573843348953219870400532),(1077,4464580473187864035348),(1078,1148554259388268664),(1083,14899937485),(1090,100613770248222),(1097,36573843213825437893599252),(1104,1148548761762848927),(1109,140203236188319),(1110,1035949974583173326),(1117,139101174407344),(1122,1044962119626621097),(1129,30830043577577798159638532),(1133,117658012811350),(1134,257515709381282286892631638024),(1136,1139542110183596189),(1139,7647018130937722546051923184918536),(1141,299612924714624779927100301337),(1142,1116998269227999352),(1143,1139527262078312532),(1144,119687567270473414545522717),(1147,1116972980930379896),(1149,122407650373614628820762655),(1151,1144039658134085701),(1157,995408780232728640),(1165,711647910324084761),(1172,896320791733518471),(1178,1148554259320471654),(1182,139102986444973),(1183,954842291477094409),(1188,107598382910852910686052425),(1189,9297861642865567080473),(1190,1062963875161890992),(1192,93091900287288364071419924),(1196,846776247090651269),(1197,1540282755446382614),(1198,779213455781740692),(1199,140200686117036),(1200,3416421),(1201,28412966809682178847457288),(1202,139102583947432),(1203,11363577188362450542617),(1204,1148536666665394383),(1205,3383639),(1206,1144030861974249556),(1207,3383607),(1208,19647073881740212246355976),(1209,1265545583842967574),(1210,25691961310803128658108438),(1211,9335034403677772824780),(1212,30225580658762184805892100),(1213,113260906135695),(1214,933433086857085603257308643353),(1216,9297969744653746610197),(1218,1540282755446104086),(1219,1396149973036736534),(1220,11437373172956055117855),(1221,31133234447846165530722324),(1223,1035947775090065607),(1224,1135026966892232828),(1225,11363568183911840456729),(1227,12147720312),(1228,139103053660328),(1229,122060488810650),(1230,119308287156308),(1231,122060488827037),(1232,8191327264453851922564),(1233,140202498261151),(1234,9371603588666186735681),(1236,1139528367697477686),(1237,2548021),(1238,1134990677504892952),(1240,140200014766230),(1241,3416405),(1242,1139531112919277652),(1243,106115489980583),(1244,623991906020791995925701984413),(1245,14429708441),(1246,1144052854018744344),(1247,12953551017),(1248,1387138925356941332),(1249,2150145887743171632728846970822662),(1250,138546787311701),(1251,9150274193224595308596),(1252,139103590645948),(1253,2535563671855448907461402672087084),(1254,9150233644881338966041),(1255,122060287910093),(1256,106115624304809),(1257,136904701567145),(1258,124830999183119046094143510),(1259,140200685994143),(1260,3088693),(1262,954868682642661460),(1263,3416373),(1264,139102986543292),(1265,120411020517589),(1266,2793781),(1267,881489780646695507367008419908),(1268,59157542458123093588501104699806031892),(1269,120411020517511),(1270,102762089250996398223433765),(1271,136347764326487),(1272,972895729294188679),(1273,6752301057431852613767),(1274,3088725),(1275,1144039658134380649),(1277,139103120367761),(1278,3383655),(1279,2941285),(1280,1139532766012637389),(1281,815237854485725320),(1283,140202229760159),(1284,9371806280889343991966),(1285,14497194141),(1286,12953567401),(1287,2287643992258964013076),(1289,7895967656007152246870),(1290,3121509),(1291,11437553318590417354790),(1292,972863841443577989),(1293,16711999641),(1294,1135012667737473145),(1295,841887784256970507512711421961),(1296,109413689081988),(1297,1387141674270367780),(1298,140200014766233),(1299,12581147876616525348872),(1300,936843840786145422),(1301,14497259725),(1302,1396149973036736550),(1304,3514711),(1306,12953510045),(1307,1026926273861558336),(1308,1144052856703139961),(1310,1026907584580100126),(1311,1148534464822845545),(1312,130857454641328),(1313,869299193499730077),(1314,9298230997419579539660),(1315,26297162157928486757777430),(1316,28412966809694825110355993),(1317,106114684543133),(1318,12544240884268099321929),(1319,810733700538114069),(1320,13909259409475521249300),(1322,15237402456538739040278),(1325,1026920776303419446),(1327,11363577185613537116185),(1328,812120100536059364813488463895),(1330,1139528367697231896),(1331,113260906021007),(1332,4612077878327770497053),(1333,1148538865956675741),(1334,1261083214357930004),(1335,1135043454063018049),(1336,11363577184513824161817),(1337,38386530966984125631946777),(1338,711616574712389655),(1339,1139547059529613432),(1340,756683907134595081),(1341,121510330745000),(1342,10330415388002196004872),(1344,26297272838392927807021076),(1345,7424248318090267605799171332358214),(1346,140203706032311),(1347,1117014217918627960),(1348,27808430166941764950343700),(1349,16980295800),(1350,99136381775375726545518600),(1352,103367843513964111937658905),(1353,11437274089914821238809),(1355,12101951365465422479368),(1357,120410483187869),(1359,716158662482231443),(1360,954848893111279751),(1361,122060489228445),(1363,13208332683068834390054),(1365,1148545463832150209),(1367,106115624247441),(1370,12544348967910376710169),(1371,140200686092433),(1373,227806659411078104409348145160),(1375,15348159487672958091272),(1377,120411020517574),(1378,9150553435095270719608),(1380,17114521790),(1381,140202162528439),(1383,3468402264857574031380),(1385,1026920778719633462),(1386,17114259615),(1387,56826376422338053885018252),(1388,58337718272391713299308598),(1389,102767107247278954608328724),(1390,2941269),(1393,267426484283635815526437519368),(1395,8486475169635688054937),(1399,12953551007),(1401,14899937487),(1403,14497276111),(1405,122060489293981),(1406,120411020517533),(1407,126035018141776923609833493),(1408,12655029431252921384989),(1413,16711999704),(1415,106115489849489),(1416,12953551031),(1418,12953510063),(1419,17114710231),(1420,106115490046097),(1423,103366240837765),(1426,118207768871048),(1427,1135023662853726292),(1429,127558852092039),(1431,139654889152577),(1434,129756332302511),(1436,12953510069),(1437,1144014369299832886),(1438,120960776331471),(1439,12953493677),(1443,140200014872726),(1444,96766755176584),(1445,1139532214645030940),(1446,11437373174605322436639),(1448,102761830983071316857487369),(1450,12544348966810663952413),(1451,1135011022027219100),(1452,12618036868861838114889),(1458,1148539962448511135),(1459,1135032458745126981),(1460,140202498261199),(1462,1135032458745421929),(1464,26296534923593984560586772),(1467,140203236188329),(1469,1044961020786090148),(1470,140202162528415),(1475,102762421323924269040902169),(1476,1265562078530797588),(1477,27808430103891370167140360),(1478,15384967400829514850324),(1479,15384967400829514850329),(1481,1396149973036507155),(1482,106115154305174),(1484,12544200348019940556805),(1485,869299739899117598),(1487,14899970193),(1488,981897982156210240),(1489,1144034165945630846),(1490,1148524020469465247),(1491,12102005421855090458632),(1492,11437260579116744433689),(1497,32039854998555396720312336),(1499,17114652894),(1500,140202632290487),(1501,9298127387684947132540),(1503,6896281739058667973788143892611076),(1504,69274064830494),(1505,869298644079050780),(1508,1148545463832150192),(1509,13134568226422474448964),(1510,37480722217145821701881900),(1513,107598235323386772811522116),(1514,140203236507838),(1515,8412417914134711181333),(1516,1026940575633997924),(1517,139103590424733),(1518,16711868585),(1519,17114579151),(1520,932341890560434316),(1523,981902380337037398),(1524,140202632208556),(1525,1531274456948449348),(1526,140202632290476),(1530,106115624304785),(1531,140202632143007),(1534,140202162446495),(1535,12953534641),(1541,12618036865012607426579),(1542,140202632118431),(1543,7895918079571503816727),(1544,12544348966810663755801),(1551,3456759802610970293228846808983953707041439748),(1555,1148538315999994054),(1556,126034243319974085320417305),(1557,12544240884268098854917),(1559,118761685901462),(1561,67102983763327300746215558),(1562,8080390061297998364806),(1564,76171108312835801694470316),(1567,16980123831),(1572,14020088505352483135548),(1573,63140865368410444705342629295335899156),(1574,972895729294188692),(1575,981901280825409620),(1576,140203236270257),(1582,999917878961954969),(1583,972877035583185029),(1586,255043456596755788029891911700),(1588,126455112474729),(1589,118757524668551),(1594,824251101457080452),(1596,13208620914545437368393),(1597,12618036868861838041110),(1598,1035932380182200488),(1599,37480722203628425615786021),(1600,465523892125557326400555437718122614956036),(1601,272378244514564324466885181462),(1602,10810269458237556883522),(1608,38386789365533937760411668),(1609,15200585535083281694728),(1610,106115154411670),(1613,140202498261207),(1614,12617964804669589348377),(1617,27808430103891370167156756),(1624,15089819494550180372486),(1625,14765719757),(1626,981897982155882520),(1627,136899466543252),(1629,140202632265903),(1630,1148539962515513494),(1632,23019331688),(1635,15237433991081979469849),(1637,232751467765222564116929134614),(1638,15385134050509878386741),(1641,140203706007711),(1643,17114456254),(1644,26297162157915840696205332),(1645,26297272838392929216364569),(1646,36875853429412795251048468),(1648,139104060186781),(1650,11437260579116945760281),(1651,11363577188362316300317),(1654,761192459732680849),(1656,999917328065290399),(1659,15680200877151237996552),(1661,12953452607),(1662,18858582120),(1663,93091900179186579986096153),(1665,972895727280783495),(1666,16712007895),(1668,972870438513442949),(1670,1387141674270367764),(1672,4464580457792821968916),(1673,31133566520765789206003734),(1674,824251650810216583),(1676,118209782292615),(1679,107598235323386772274618404),(1682,96766755192968),(1683,12618036865013211799574),(1685,972895729159970963),(1686,140200686051497),(1694,140202162569366),(1695,14899847325),(1696,17114341535),(1698,10330469432297236119560),(1699,10330568530181138620424),(1700,113945243463828613737652292),(1702,9150292209824074612856),(1705,30830043577577798159613956),(1708,2150158272886700134584118252052486),(1712,106114684666013),(1713,767599900499239686596781842456),(1715,38386530966984125564821529),(1716,7822122094977765023765),(1717,954848886466486293),(1718,524933729228546680282906247193),(1719,120960709165209),(1722,6247229765882061438279230744051718),(1726,11363577191111095369757),(1728,11437373172956055117849),(1732,12544348975607361216585),(1733,140203236565158),(1736,118209782268057),(1737,118757524660360),(1738,10330316306611035054088),(1739,10330316306611169271816),(1740,10330559516384411435016),(1742,1878051627853299780),(1743,117108257128581),(1745,972894627769155717),(1753,122060086575261),(1754,1121515618052923526),(1755,138551351042169),(1758,36573843348953219870400537),(1760,139104060407869),(1761,140203236565190),(1777,1148524020469506196),(1779,106115154305177),(1783,1135026966690889852),(1785,1035947774888738918),(1792,1148524020670898357),(1794,140200686035113),(1796,140200685994141),(1797,140200685936797),(1814,1139538264443093156),(1815,119860593524808),(1817,13134550211474074664996),(1822,810733705034899477),(1823,8412399899736201928725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a1d6c4bd13c5 0x49a21bc92d138a 0x4643a4443f8c1a 0x10d621a849888bb) (w 0x118624f86e514f9 0x21e2258cb5718f9 0x244425f89030d0a 0x182c16189010e22)) (q (w 0x219425844d7887e 0x28d45888d2d070a 0x135c48888af0c0e 0x2b3a258c43f059e) (w 0xaac40d44d781b6 0xe54487856b1076 0x240448181b108fe 0x1c4416184c5097e))) (q (q (w 0x1bfa26cc4b1087e 0x21e415e859d07a6 0x240c23f801d0b5a 0x24043118711097e) (w 0x182c487881b16ae 0x22bc61f8a351622 0xb3c258864509b2 0x13b440944b1887e)) (q (w 0x142628e899e89b3 0xa722aec4ff0a81 0xbbc17683030502 0xc0e2908be8853b) (w 0x159e0938a4f1ad1 0x24822b4c0db14a1 0x19842c8c92f0002 0x20722efc4370b3f)))) (q (q (q (w 0x313a2f8c81f0002 0x49a32acbe70002 0x10c17b466f9672 0x17044294043808a) (w 0xdec017838117fe 0x448b42f7882e 0xb040584381924a 0x1a26138802e8d0b)) (q (w 0x54a34cc473100d 0xb34459469d859a 0x1ad633188a88d63 0x1b5e16c80c91ae9) (w 0x4a643d8129101d 0x240237fc4631b69 0x358440944d589aa 0x296c24a4711803a))) (q (q (w 0x22d452d867d0676 0x1d2623c85468cfb 0x29123bac4c90fd5 0x1de66da841708e2) (w 0x2c2c2c986090af6 0x135626a89128f0f 0x2237fc6ff0ef1 0x21ca3bcc50309ea)) (q (w 0x16b40f285f70582 0x150c3bc8129101e 0xbfc4ad847d0a16 0x1cbc355896b02b6) (w 0x36c134847f0e72 0x21fc3f5887910fa 0x12fc2e883d309aa 0x49c50d8b0b0f0e))))) (q (q (q (q (w 0x164c30586090c1a 0x181c0488005020e 0x9245ee814e8253 0x14003812910e2) (w 0x8842578b0a800f 0x125c2c988651116 0x14ec25041298ac6 0xf4e02786fe829f)) (q (w 0x4a20a7c477029d 0x53a250c0910d6a 0x1e4428585f7039a 0x174426b85ad076a) (w 0x13b400e82bd0446 0x204c438857b0b02 0x49c58582ab07a6 0x24431184a10c1a))) (q (q (w 0x22cc4d4814d08fe 0x22c40948007020e 0x1fbc30485930c16 0x53650d85931a0a) (w 0x28d44178323101d 0x31d426a866310e6 0xb5443e84bf0fd6 0x286c5858091097e)) (q (w 0x1c094814d0c0e 0x21ca003c60b0c12 0x1454331882f172a 0x9a439787b70ca6) (w 0x1fac43f887901b6 0xd6431185c510fa 0x89417d888b0f0e 0x24425f84d50a6e)))) (q (q (q (w 0x18243038b0b10ca 0x49c30580070c66 0x78c3e640078c1a 0x26e414b881308fa) (w 0x68a094c3b5076e 0x137c409817109da 0x14e434684591ac2 0xaf423884770a76)) (q (w 0x174c2d68710829b 0x5320a7c5f50bee 0xaf4094814f03da 0x9a439c86b70d6a) (w 0x244459862308fe 0x181c585849717ba 0x158c093833b10e2 0x22bc0aa8609116a))) (q (q (w 0x164c30580071162 0x92443841298c1a 0x1e00381290fde 0x4a62e883f30afd) (w 0x259c190845d11b1 0x36c2b286f50dd6 0x12c26488090232 0x6c44e2894f05ca)) (q (w 0x1c488860d024e 0x53644582d7125e 0x5360a689d31115 0x53e10e82a30471) (w 0x5360a6860b1241 0x234a0e6ca6b1069 0xfa425342238502 0xc743fc41238246)))))) (q (q (q (q (q (w 0xd5c3fd42d58c16 0x1e342a882dc85af 0x7439c872f0d06 0x38f43f28269065a) (w 0xeda19dc12708fe 0x19fc161833b1372 0x183415e8609024e 0x181c16a84b1063a)) (q (w 0x53431180070b2e 0xb542448607086e 0xb5e432859705ae 0x1f9a19dca1b0ff5) (w 0x2edc285852901c6 0x1166331814c87a7 0x49c18e87f107a6 0xcec16a80070c1a))) (q (q (w 0xfa46ac42d585ae 0xdc45b8850f0a26 0xb0c172804b01c6 0xb5e303809081c7) (w 0xe406742d585aa 0x33e16182ed05d6 0x2c2a16ac9d305a9 0x1d4216ac2d50eea)) (q (w 0x10a40f88cb10e12 0xb9402589b3199a 0x13244e781c883e3 0x13a41e48d9c8393) (w 0x11fc0df80e30de2 0x2adc7008aae81c7 0x21e41e6887a85d7 0xcee08c8c0e863b)))) (q (q (q (w 0x195a1e9c4cd1111 0xf4c43943e98a6a 0x10a60888d4487a7 0x125e37a86a902b9) (w 0x128643d885110f9 0x304350865f189d 0x244c41e87d7097e 0xc2410c8a2c895f)) (q (w 0x1f40d2817d048a 0x19c434886ad0d8e 0x16cc30486ed056a 0x15ac24c85fb0902) (w 0x42c08a84af09da 0x11840ae81070222 0x34c172804b0ac6 0x1aa4371896f065a))) (q (q (w 0x127c37587370d02 0x10fc16186070122 0x28b20d2c2d5000e 0x5f412283091aa6) (w 0x55c15a81a30d5a 0xb940258111022a 0x1b8c4b7832d01a6 0xb0c24f86eb0d02)) (q (w 0xbbc111898682af 0x1204241801902ae 0x158c276856b0932 0x25bc06982e50096) (w 0x127c37587370dc6 0xb54003843f0586 0x244c4e9887a82af 0x181c04881a502ae))))) (q (q (q (q (w 0x14fc0a741578c16 0x53e127821d0546 0x2bf4505866904e5 0x55c4e9880f097e) (w 0x53c15e8d6082fb 0x207c167887d0b2e 0x18240be843f02ae 0x11f45e48458829f)) (q (w 0x1f6443e8597057e 0x259c37586a90c36 0xb54003891301b6 0x53c46583211206) (w 0x181c0be892d087e 0x1b94686414f8c16 0xd9424f415782b6 0x75c0ab417d81a6))) (q (q (w 0x181c3058436834b 0x129210cc14f093a 0x1cf439b815d16a2 0x1c9c39286050d56) (w 0x182c48c80db08fe 0x1c08c82c30b4a 0x88e16a814f087e 0x17dc059860904f5)) (q (w 0x21ec49f82bf08fa 0x154305860705aa 0xdcc19586948613 0x3604177896706de) (w 0xc242b286f50dd6 0x12c2b1815d00b6 0x1c08c82c305ca 0x88c16a814f087e)))) (q (q (q (w 0x21ea184c2190c46 0x198c1b2c8c90e26 0xb3c18480db0ace 0x8640a682d5087e) (w 0xd9440e43098c16 0xc2c28881f086cb 0x36c23f855512b6 0x25ac24f808706ca)) (q (w 0x1a8c4ef89b312de 0x158c30583090d4a 0x1c08c843f0586 0x534311822305aa) (w 0x7c62c9814f0432 0x8640f884b10df5 0xcc448041f1829a 0x21c41a43099076))) (q (q (w 0x36c2b283310dea 0x46416182e50096 0x17142bd408793ba 0x1bdc1f087bd0ca6) (w 0x63c1ba85150b6e 0x7c43058623107a 0x10fc0a78219029a 0x1172185c00705aa)) (q (w 0xcc62b286f50dd6 0x88c043830b01b6 0xb94025860b0612 0xb540a781190586) (w 0x534311843f000e 0x21942c981f10432 0x17bc1d28156800f 0x271406d81190642))))))) (q (q (q (q (q (q (w 0x148418c40878362 0x53e06f8268829b 0x147444585b7105d 0x20ba0f8cafb0a36) (w 0x198c2db88730556 0x72423882728433 0xf9c0f88529140e 0x72626480071102)) (q (w 0x20bc1b882f310e5 0x22041f384c90392 0x222a0e4c2c3000e 0x6c404881c90432) (w 0x726003888107ce 0x258439286351291 0x1d1c3d4873d05a6 0xc740838723094a))) (q (q (w 0x21fc31985850a92 0x72443886090c42 0x24423f84890992 0x1c44083e70362) (w 0x41c31941c9887e 0x37c161898b10e2 0x203c09384ed0ad6 0x1c44081c90c1a)) (q (w 0x7c60d8809108fe 0x41c0898049105d 0x1c5417f4049800e 0x262c3a284e10d56) (w 0xf9c23f8049094a 0x86606d80071102 0x28d441781df10e5 0xbfc0ad84e10826)))) (q (q (q (w 0x12943a286ab1316 0x22041f3847f0092 0x36c21f4049800e 0x1d22024c7eb0092) (w 0x41c5ca42238a06 0x36c632898b10e2 0xe141498a8485a7 0xcfc0934293800e)) (q (w 0x1bac34983f085ab 0x1594109831d079e 0xc6c1958a470e46 0x128423f89c501b6) (w 0x220c43a887b12ca 0x21f41f381190586 0xbae175812685e7 0x1c440860b05e5))) (q (q (w 0x21c217fc28b0962 0x21ea149c2ff0526 0xa4c3f5860b03e2 0xa4e21184b110fa) (w 0x16b431f86431111 0x12644a4831509c2 0x16244d989611852 0xbdc63e42ff81b6)) (q (w 0x63c23b8871162a 0xbfc28c86f104e6 0x183457b8127115a 0xa4c44580071102) (w 0x21ec2cc887f079a 0x21c217bc4b10c16 0x28d439289cb0592 0x1d1c64185c70506))))) (q (q (q (q (w 0x188c40785b10e7a 0x15e454881131a26 0x222428a832308fe 0xbdc43e896507ce) (w 0x222c258888310ea 0x152431085850526 0x166443f80071102 0x2d62141c60b10f6)) (q (w 0x145423f880f1602 0x22040d888890392 0x194a0e4c3cd000e 0x1b8c18087b70b92) (w 0xb642d88bff0902 0xcb42d985f319ba 0x2cd440785dd01be 0x11dc2a384470a06))) (q (q (w 0xdd416182730856 0x188c438850b0a32 0x49c4448ae7115a 0x21f4306860715ee) (w 0x21d414187eb0392 0x22042a482931116 0x21ec2cc887f000e 0x21f20e4c4b10c16)) (q (w 0x1bac39b814f1376 0x379c43882c305b2 0x203c06f8aef062a 0x20bc42c81270556) (w 0x21ec2cc887f0392 0x22b20a7c4b10c16 0xa0e003852315ee 0x2224169c4ed05a5)))) (q (q (q (w 0x1fac141887d12ca 0x21644078127029e 0x22040e4882f0556 0x182c43d84b1000e) (w 0x203c1698126829f 0x1c44082ab10b2 0x222426487eb0962 0x53c25f896510fa)) (q (w 0x10fa0e4c60b10f6 0x203c51a8871072a 0x21ec149888b0646 0x21f426487eb0c16) (w 0x20ba0a7c14f097e 0x2220a7c14f0392 0x1f420e4c6790d86 0x192a141c3d703ee))) (q (q (w 0xa9463442938582 0x75629a81d4854b 0xb4e03080d702b9 0x15142a3852514f5) (w 0xbfe089814a85ef 0x22042a183e7174d 0xe2c0818bd514f6 0x1c7417f882f0a52)) (q (w 0x21f4445861f0f3e 0x1f240a78887097a 0x12244ce87eb14f2 0x89c147805085ff) (w 0x31a40d082a51b16 0x6bc3a5880e80a3 0xe2c13c8193105e 0x8c32c895f06fe)))))) (q (q (q (q (q (w 0x154221804100ee 0x163c13d80b3015e 0x4742e78aab0fba 0x11f4166899d0fd6) (w 0x1aac43c82ff0582 0x222c028861f0f42 0x221c24484bd10fa 0x142c34f4023829e)) (q (w 0x29ec2098543105e 0x644438838519ae 0x25ac011888107ce 0x187c17f879708fa) (w 0x267443e87eb00a2 0x222c0a78887097a 0x9ca011c48910f2 0xbdc2388a7b06d2))) (q (q (w 0x4440a540519456 0x222c0118050815f 0x2bc5dc88708047 0x14845f68a3f10f2) (w 0x221c43d800110fa 0x64e011888b029e 0x21ec0008acb10f9 0x222c0a788870046)) (q (w 0x84c10a89c2844f 0x21fc6c58880851f 0x124c526828f0422 0x2ea417886030592) (w 0x1bdc4d983b506b2 0x44430f87a10f32 0x2e7c270822710e2 0x220c43a81930f92)))) (q (q (q (w 0x28fc15b825910f2 0x443e852117da 0x222c0a7888710f6 0x2df441741938046) (w 0x21ec000887d0326 0x222c0a788870046 0x3f43ab8c268327 0x2bdc23b8273023a)) (q (w 0x64c3f584c10e1a 0x21ec000887d0a42 0x222c0a788870046 0xed41e083b08047) (w 0x33944d5877681fb 0x17fc2a98a708327 0x26cc3d086830c02 0x682113c0db0f32))) (q (q (w 0x1da0d0cc690a62 0x21f2010c0b10042 0x21e40a6887b03e2 0x1de26480070c16) (w 0x7c657b880d04e5 0x2224331814d1115 0x21cc00384bf0c0e 0xbcc43842a5829e)) (q (w 0x21ec30681270432 0x222c43c80071102 0xb3444488730cc6 0x1443f5887d029e) (w 0xb3444486631116 0x1dc0a7887310fa 0xb3444486631116 0x1460a7887310fa))))) (q (q (q (q (w 0x23c271817b0385 0xa6c12e80b10c82 0xa3c35683250752 0x17f4164805508ce) (w 0x10045a681eb0212 0x4640ef837106c6 0x1af435586f70e0a 0x26cc60887ad0e8a)) (q (w 0x11fc1f38c9d0e7a 0x2045f0827280ef 0x13bc1568a9b1a7e 0x1dc417852917ee) (w 0x30443e4880f08fa 0x1cf435589b30da6 0x46464e81270e8a 0x21cc441887505e6))) (q (q (w 0x1c44083e7029e 0x1de43e887b08fe 0x15403c82b91691 0x14a45fb8b650f92) (w 0x20bc30d8161034e 0x1ce408986ab0d6e 0x7942768ab51316 0x12440780bb07a6)) (q (w 0x21ec3f5807710e2 0x14426284c910f2 0xb3444486631116 0x21cc003888110fa) (w 0x2802024c2a5029e 0x141c139805188ee 0x222444581630a42 0x12444386670cca)))) (q (q (q (w 0x22240b181f080ef 0x1dc43980230cc2 0x20b203bc049110e 0x2ffc161886b0b0a) (w 0xc541a08337024e 0x14042de80bb0c86 0x1e661f88710dfa 0x1d44047c4e10b69)) (q (w 0x220c05d8109838e 0x150a05dc44f0fd6 0x1aac4d980bb0a0a 0x11c430f87a10f32) (w 0x21c443c851f0342 0x25844f340bb987e 0xc744358799062a 0xb0c06d861f044e))) (q (q (w 0x183c093887f014e 0x2ec13984f30c26 0x21cc61f887100f2 0x13043f588790cca) (w 0x221c03b84bd10f6 0xc7404640798092 0x183c309887f024e 0x187c3cc899910f6)) (q (w 0x2c5c28385cf18d2 0x13043f580791116 0x1244438077097a 0x1984011887280ef) (w 0x1dc43e40238cce 0x221c0118889059a 0x14cc60640238092 0x1de07881268093)))))))) (q (q (q (q (q (q (q (w 0x1e6210852b0c49 0x49a053c9690e19 0x7f409340bb8692 0x53e104812681e3) (w 0x49a0bdc333024d 0x3e409341a1867a 0x7c6171812681f3 0x3fa0fec959024d)) (q (w 0x3ec09340ff859e 0x416167810481f7 0x49a076c0ed024d 0x3d409340e981d2) (w 0x826309812681eb 0x49a10cc619024d 0x80c09342738c2e 0xa3e16783548407))) (q (q (w 0xd4a102c205024d 0xd2c093429b859e 0xab64cb8126854b 0x49a15cc339024d) (w 0x2c7c09342c9967e 0xbce1678b5685c7 0x49a09ec13d024d 0x1b8409342f79786)) (q (w 0xc06695812685ff 0x49a184cc5f024d 0x378c093430b9176 0xc761678e3c8633) (w 0x49a130c261024d 0x1b34093432389de 0xcce7028126864b 0x49a146c28d024d)))) (q (q (q (w 0x1d4c093433786ce 0xcf6167834e8673 0x49a055c0ab024d 0x280c093433f90b2) (w 0xd2616789808683 0x49a1a5c473024d 0x1fcc093434f8d32 0xb3e167867c824f)) (q (w 0x5c24a860314e1 0x54c49540198032 0x2474003891686a7 0x1e6260807886ab) (w 0xe495800312a9 0x29f21b2c2c319cd 0x10f42b0436780c6 0xbba1b7c5b90bee))) (q (q (w 0x18244914371892e 0x13b43758737170e 0x244c49682c3093e 0x34004868a86e7) (w 0x1afc0b9866c86ff 0xe960f588d4872b 0x146c1d8c4f5173d 0x2f2c50a8c4a8783)) (q (w 0xf5e537895487a7 0x1dfa1f8c1ef0f29 0x2cec45f44018c22 0x10f633087848847) (w 0x7c2221c69d06a9 0x9741fe444781ea 0xff6295865684bb 0x2712177c2c305dd))))) (q (q (q (q (w 0x13c45d044598362 0x41c6cc445d89f6 0x125e29087aa88e7 0x221a250c5f1104d) (w 0x37c56781070a6e 0x2d644a0845909da 0x11fc5aa872f12d6 0x129622c8a35104e)) (q (w 0x142c28a8bb912a9 0x445e866f094a 0x11e404282a8894b 0x28c25c87b900ea) (w 0x1304060816d185e 0x4e464a8251049e 0x345444340758372 0x2c2448195020a))) (q (q (w 0x209c06688868017 0x2e03a800b0147 0x2c09c84c10f15 0x1d6377815a8017) (w 0x1e02010c47d0041 0x24aa060c9df1366 0x2e25288bd0016 0x3360dd81bd05d9)) (q (w 0x1cdc3da8c490925 0x1c320ddc6eb0d06 0x151a0dec521139e 0x2bba154caf7030a) (w 0x236a07ec0fd068a 0x133c114434582a6 0xdcc69688b28453 0x10fc3058e0b103e)))) (q (q (q (w 0x12c443e86070ff6 0x232c1a281531256 0x204c19688be86e7 0x12966db8a3888f3) (w 0xcee381833b1165 0x7365d081cd1029 0x24a2257c11902ad 0x21b42a2404f809e)) (q (w 0x133606d861a8973 0x317212dc25b1445 0x25442b444df8982 0x138e3d0868301b6) (w 0xfea067c0db019d 0x13be25f8ac313d6 0x1162289c0df0181 0x1084277451d8cc6))) (q (q (w 0xf246424421800e 0x126400f81fb0902 0x26cc06d85690926 0xe44c3401f8f32) (w 0x23843214039945a 0x7ee2828b171592 0x16a2132c2650abd 0x1a1a1e4c9b313da)) (q (w 0x13be24a815d002e 0x1262152c2a50c85 0x1a0c1b245338c7e 0x82e06a820a8a6b) (w 0x270229cc50113c1 0xa7229fc61f13b2 0x21ac3d081d70dee 0x44430f853f1126)))))) (q (q (q (q (q (w 0x6c40a945538586 0xa8e15180228abf 0x1721bcc4fd06f1 0x1a741bc84c5097a) (w 0x24aa1bcc379097a 0x1a722b3c90d18f6 0x27a41b2456b80be 0xd961e687e5063a)) (q (w 0x1a3c1b285050b69 0x1e6434189b312c2 0x1fe43fb861f0f42 0xde42b58a650a3e) (w 0x1ff429887fe8af3 0x29942bc858d0b16 0x15e61bc856b0fee 0x164e2bc86071009))) (q (q (w 0x164c02f82cd11b5 0x14140a145798af2 0x75c0ee88270fbe 0x3f4424414394e6) (w 0x26cc04784988b27 0x2ea41e680db0de2 0x50c4aa865b06b2 0x2474486851f0b26)) (q (w 0x15e41bc82c314ee 0x109a047c607016a 0x152a0a1c02306f2 0x35ac49083470a4a) (w 0x1bdc0a18553031e 0x18b42c6861f0f42 0x246404785790742 0x183c48a414386f2)))) (q (q (q (w 0x8a20a1c3790286 0x7dc1e485a117a6 0x25844d983cd044e 0x24cc08442298f32) (w 0x1aac4d981c70452 0x21ac29f87a10f32 0x147c06d82c30c3e 0x157c22785790c1e)) (q (w 0x1cfa084c08f0286 0x16142f680310ba2 0x23c30781090287 0x10cc2688ccc8213) (w 0x7dc5df85590916 0x4542d68905044e 0x206c14e8ce117b6 0x14fc161886b089e))) (q (q (w 0x25844d987a10dee 0x23c484861f0f32 0x15e41bc890101b6 0x7de084862d0742) (w 0xc540f18b0f0fa9 0x154c41d82c310d6 0xe842bc80db1212 0x23c1bc89010c5a)) (q (w 0x2efa14ec1f70212 0x42c15a897911e2 0x20642e680330032 0x1a0c4d981f7053a) (w 0x14fc3d0879904be 0xb94025861f10d6 0x23c484844f0586 0xde4084890101b6))))) (q (q (q (q (w 0x183c0a140338af2 0x1a12019c08f0066 0xaec11d847d12f6 0x7cc6cc80550046) (w 0x1bd450787d50d52 0x29cc0c7837503ba 0x20ec08880db0b0a 0x24442908234811f)) (q (w 0x240c2448033011e 0x181c48680fd0362 0x38bc018882c811f 0x240c25e81630c2a) (w 0xc62378585059a 0x240c02f808f0fed 0xcc01889010362 0x20846b38a3c8063))) (q (q (w 0x24f4462835d0312 0x13cc28c872113ee 0xcc3078bd906b6 0x8c15e882d0b1a) (w 0x17b2047c0310b0a 0x1a3c477808f0c1e 0x23e018858d00be 0x162c047855f0885)) (q (w 0x37ca047c6110062 0x212207ec7b9000e 0xd740c488271ace 0x25045db8955118a) (w 0x1084390893d100a 0xd5407e84f30a32 0x23c308805f0b12 0xaf441680330062)))) (q (q (q (w 0x23c05a80230b0a 0x1ee2018c08f1516 0x1bf44fd808f8a32 0x75c0ee88270fbe) (w 0x201448e803314e6 0x2fb205aca8b00be 0x2d42c940fd8a42 0x61449e80fd12aa)) (q (w 0x181c3088a8b0066 0x1fe429a87e4816b 0xb0c30f8d6d0f42 0x35ac18e87f881fb) (w 0x1bf432183151a1a 0x1e8434185010b7a 0x42605a80310c3e 0x66441e818f1241))) (q (q (w 0x62662787f9136a 0x21041e682270ab1 0x6663cc89611076 0x7de48487bf1265) (w 0x27242d681990aa6 0x25841d0862d0c86 0x259c18a80db0f32 0xc430f87a10d06)) (q (w 0x154c1bf4199816a 0x18b40cc84f30ade 0x2d401880330742 0x183c3ae419981b6) (w 0x3c00683cd046b 0x13cc24c8e2f0012 0x17ac1db425f89c2 0x148c12f86430a86))))))) (q (q (q (q (q (q (w 0x259c06d83150332 0x26cc3d086830066 0x2d4018861f0f32 0x26dc32687fe8333) (w 0x16b42f482571292 0x33841a38543030e 0x24f430787fd06ca 0x32d427985190e42)) (q (w 0x1a0c01981990fee 0x1e644b089b30f42 0x157c05a80310c3e 0x1e8437b81090312) (w 0x2d401880330c3e 0x82430880b50ad6 0xce10181f08063 0x29342498bd70ff9))) (q (q (w 0x1842758686816b 0x1cdc0b08b870aaa 0x1dac35589fd0e3a 0x15242c4876d0ec6) (w 0xd4a084c0d5079a 0x8a20c3c2cd0c0e 0xf346148a5f08aa 0x1e7c38e86830f32)) (q (w 0x15243d086f70ce6 0x6263cb89fd0586 0xf601a803d1519 0x26220ccc8db0ff5) (w 0xfd4011422986da 0xa3417c425f8b0a 0xad63328808853b 0x26b2100c2010045)))) (q (q (q (w 0xaee1c28809187e 0x20121a3c60b100a 0x166c01143558cc2 0xaec304880486b7) (w 0x14541f384908577 0x1c3ff8bdd0ff6 0x13b41e6831d0046 0x12c451a843f0fca)) (q (w 0xaec1aa87fd0ff2 0x1f9c61f8807068e 0xaee1c283831012 0x1fda1a3c5370045) (w 0x88401143558b16 0xd962c489488443 0x42e08581150cd9 0xbbc6cc80350075))) (q (q (w 0x22435f86c50216 0x22c400088b2806b 0xdb62608d088077 0x1d21bcc0710045) (w 0x3043cc437f81b6 0xfd62ca80228793 0x8a210c2030045 0xcc01144278482)) (q (w 0x3d41b680228067 0x19841a5436d868a 0x10fc47b805f0867 0x1d6a221c4c10602) (w 0x1e12237c4c10602 0x1304180846f0886 0x11be07880228887 0xdb61a2836d0885))))) (q (q (q (q (w 0x5b4035c06b0045 0x122e4e880228887 0x8a102c2050045 0x13042214491937e) (w 0xd161a2836d026e 0x23da184c3090fbd 0x8a09bc12d026e 0x8740114237846e)) (q (w 0xdb624e859e843b 0x12741b680031239 0xc6421f8219068a 0x19bc19f82090696) (w 0x127400080028633 0xdb64b6891c8007 0x5ec0d084110005 0x8641b6417b868a))) (q (q (w 0x10fc0bd83990696 0x8c19983190046 0xc660c0802282f7 0x10ca0bdc66f02f5) (w 0x433788b10062 0xcce0bd80f9068a 0x1274199828b0b21 0xcce1a2817b01f2)) (q (w 0xc621b6c43f138d 0x25541a283570b0a 0x5ec199836d0516 0x92612480228633) (w 0xa0d5c1ab0045 0x9244e3833f0cde 0x1914199817b068a 0x1674011417b8632)))) (q (q (q (w 0xcce70580228633 0x20ca1a2ca0d0045 0x130c0d543578556 0x8c15e820e86db) (w 0x8f611e8022841f 0x1b3c628845b0be9 0xe662c78dc30b9e 0x9f2208c139168d)) (q (w 0x1304053427d856e 0x77c56a883e814f 0xbe410d82b8856f 0x1ffc51288428867) (w 0x134621f88048987 0x8643fc44eb8002 0xbec0a287fb09d6 0x2f456b44eb872e))) (q (q (w 0x2ee12880bb0102 0x1e5205ec0010ff1 0x2ec0fe82570626 0xa7417d84330436) (w 0x7f63f28261051a 0x1acc15880f113e5 0x7f410f806905f2 0x76c0f087c30046)) (q (w 0x2c92034c4eb0fce 0x60440f81fd8272 0x7f441f4261903a 0x9840ed883d0302) (w 0x90410c83390b0a 0x1c412782b101e2 0x20f4276874681e3 0x8641a788411076)))))) (q (q (q (q (q (w 0x130c41f820904e6 0x2d1c083841103b6 0x6060348a2501e2 0x2ae055843f0941) (w 0x107c15f897b1a49 0x86405541fd80e2 0xbe4095818103fa 0x3c43598411168e)) (q (w 0x2ae03483d9144a 0x4e417a84330941 0x111c0b4843f0b4e 0x3d4101821900de) (w 0x1e940f0883881e3 0x10fc10c84a08303 0x130417d828d03fb 0x60409580e902d6))) (q (q (w 0x3c61ec8a2501e2 0x3c40f381db0f8d 0x1a60348a250156 0x20fc41e80011091) (w 0x1a603480228157 0x1142078c30911ed 0x4d400887d301ee 0x26c440541818256)) (q (w 0x80e03481e503be 0x87c0a780ed1071 0x26c417e8b47051a 0x77c101802305f6) (w 0x86441e420380d2 0x20fc21f88490002 0x9862908b9e8483 0x1acc1308cd70ef1)))) (q (q (q (w 0x51c41c80fb0176 0x2b5448d8241027e 0x2ee03481df0406 0x2ec405814503f9) (w 0x1a40ef81e50406 0x22c23b831680d3 0x1a45bb80228117 0x440ed883880d3)) (q (w 0x20fa05dc0f501d2 0x2aa09fc83d0002 0x132426084a103b6 0x1b43e340ab898e) (w 0x51e405883903ce 0x784008806d0f89 0x5bc095814703b6 0xbf20a3c16b18d6))) (q (q (w 0x3e405d8101009a 0x1f5a026c0ab028e 0x2ae3ec87df0002 0x4c4022c04505f9) (w 0x14c01140bb809a 0x12840f380ab012e 0x2ec0b4857701f2 0x27411289bb07ee)) (q (w 0x49a029c04d0262 0xbfc26088f70002 0x5b42bb80f501d2 0x1ee204ec13102d2) (w 0x109421f81270002 0xbfc20c841f07e2 0xb9407a80e902ce 0x33b401140bb82aa))))) (q (q (q (q (w 0x130425081e70156 0x2ec01b84c70992 0x1340988053013a 0x468a8760809b) (w 0xd040118a13045a 0x2a7c01b84c1098e 0xde026813100ee 0x11447b814f0e1d)) (q (w 0x32dc1a08a9f006e 0xde02680770262 0x20f441f8a3d066d 0x1c405581e11092) (w 0x131c65b803704e6 0x13403b816b0982 0x78407840458046 0x40c040539092))) (q (q (w 0x78409f407184ce 0x1c403682190156 0x4ac0b2843f00a6 0x6540228139026a) (w 0x2cba01bc037009a 0x494022c20900d2 0xd2c01b816f0992 0x1a4026820900ee)) (q (w 0x13668c8022806f 0x77c01b80690569 0x1a4332884c80a7 0x19942c8405380a6) (w 0xb8c0e581ae80db 0x1a4036407180fe 0x288467840698432 0x4f417d8059029e)))) (q (q (q (w 0x14c03481450a46 0x86c144802080a7 0xe4c17c80990282 0x1a607d80708043) (w 0xae4034843f0141 0x77c40240218042 0x8421f80699092 0x1342010c03700a6)) (q (w 0x1f7a036c053006e 0x1c603681e9087e 0x8a010c0530042 0x14c0384077843e) (w 0x192404180ac80e3 0x28a402c80290086 0x23da014c47d012e 0xbec02c814f064a))) (q (q (w 0x77c21f88490052 0x14c010807100da 0x209c0f288048043 0x84022843f0053) (w 0x17441de4021806e 0x10e2558ce4806f 0x10c45d940459182 0x674320840506ce)) (q (w 0x2e6c28685110c46 0x45c086811316b2 0x1aac4b5871b0f66 0x1cbc39a87371316) (w 0x11e455a84ed0e72 0xf9c45c804b1026 0x14e06d89c508fe 0x44c391860914b5))))))))) (q (q (q (q (q (q (q (q (w 0x1c45b805306ae 0x182445a405381b6 0x26a445880530b12 0x131445b87ef1166) (w 0x1c26484bf115e 0x1be41cc8b3a80a7 0x16635888bf15a6 0x6dc05f836b173d)) (q (w 0x13fc1a18081036a 0x145c0a588130f9a 0x94445781b90226 0x1ac445f88b315b2) (w 0xec26387ef00b2 0x1d02029c053117a 0x13c426383690efa 0x30fc018879080db))) (q (q (w 0x1fe11d802280e3 0x42041c58d0469 0x36c68881e5081e 0x41c2eb84c10f2a) (w 0x148469e8b171342 0x10642128977078a 0x20c2008761083e 0x1dfc038877b0ebe)) (q (w 0x1dfc038877b134a 0x1c430387b880e3 0x107c20c877f084a 0x20e29083aa80e3) (w 0x1a1204bcab508b1 0x11ec149409988fa 0x28626081bc813b 0x1162055c5050549)))) (q (q (q (w 0x38414140ad8382 0x2fe2c38a828177 0x62070c0e308b1 0x1984038401981b2) (w 0xd9431a8afe81b3 0x162423f842e81c7 0x8a074c3cd08b2 0xaf401140f18566)) (q (w 0x40615f802281f3 0x8a086c2a70045 0x8cc011406f80de 0x49e1038022822f) (w 0x8a09ec22f0045 0x8fc011413f8472 0x1dfc03882088047 0x16ec1be838c80e3))) (q (q (w 0x7cc008877b0ac2 0x14fc18a832d0642 0x1d8416180db10d6 0x33c43ca86150f22) (w 0xf0c13985230266 0x20e41ad83c500e2 0x1e4c6e1843c828b 0xf14038875f0b16)) (q (w 0x182447b4145828a 0x5220a2c145028f 0x20c69e84b30982 0x1c20a4c49d0606) (w 0x3e4011414f8cc2 0x5241008b7a82cf 0xf141e1814f0f0a 0x5140dc835b0832))))) (q (q (q (q (w 0x199c0384145828e 0x2a9c4ff8d1e828f 0xc3414741498a92 0x3dc1db83b50303) (w 0x1c407c80dc81ef 0x1e441c2843c833b 0x6be1ac80710e5a 0x6bc41c838b0879)) (q (w 0x20c2ba41af80e2 0x7bc09982e50e82 0x3dc1da81af0f1e 0x131c0ce81470ef6) (w 0xf1420c875f0b1a 0x18b41e186150eba 0x5ec06e408380e2 0x1c2041c0710106))) (q (q (w 0x1e1207bc17b01ba 0x13044d080d90a42 0x1064212841f0caa 0x23da041c08301ee) (w 0x1d7a041c0830492 0x187c06cc75d0b1a 0x14cc61440f7828a 0x26cc06d83cd06ca)) (q (w 0x14cc6de413392c2 0x26cc06d84e30aae 0xf343af419d8f32 0x89c4b0819d0ab2) (w 0x1c406c80f70f32 0x5143ae80830f2a 0x3de18c8d0481b3 0x1d8206cc0d911ee)))) (q (q (q (w 0x23da0a2c0d90c16 0x23da0cec145028e 0x1e120a7c145029e 0x15d20a7c14f0e9e) (w 0x10f425e85210776 0x1d840ce877b029e 0x23dc038808301b2 0x350421e40d9828a)) (q (w 0x20640ee81459072 0x23dc30a875d0b1a 0x1e9406280630c16 0x13fc38a849b0ebe) (w 0x1c404187950786 0x44c0eb872a829f 0x19843c285291072 0x34c28580d90f1e))) (q (q (w 0x1c419680830f2a 0x53c008860b11ee 0x151418287a4829f 0x12bc43581e30b16) (w 0x2ee43c987910586 0x23dc3308785176e 0x182c069832d09e2 0x157407f80110936)) (q (w 0x1e541e18071029e 0x3fe06c878f0106 0x1c4333860b11ed 0xd1207fc0ff0ef6) (w 0x34343c8814f8706 0xe0c6c08790833b 0x1e3c041879506b2 0xc5424541af81b2)))))) (q (q (q (q (q (w 0x1bdc0d78683033a 0x23dc0a3877b033b 0x1e4a0d7c0ff098a 0x162c294838b17aa) (w 0x1e84330861f0f0a 0x51c3bd8071035e 0x3fc3af84c511ee 0x1e4c1cc875c835f)) (q (w 0x187c3c2858b0b1a 0x3643af80710cc2 0x17cc1ad85c2836b 0x2cc14c80810bea) (w 0x27407c847d0132 0x440ee80550f4a 0x1aac315815b02ba 0x20e408981b50f42))) (q (q (w 0x18b40a3877b035e 0x23dc06c878f00e2 0x20c3ca80ff098a 0xf8c1e58c808133) (w 0x142c251869f0bfe 0x13740a587a5173e 0x1c43aa83b90226 0x3643c780830f2a)) (q (w 0x1c43ae81450b1a 0x1e5404c80d70ebe 0x25ac3cc89610106 0x131447b81b50f2e) (w 0x1c406e861501fe 0x26607f84c511ee 0x1aac315819d1071 0x199c3bd81b50f42)))) (q (q (q (w 0x26427f801101a6 0x1e5407f84c511ee 0x3643c780710106 0x44c5ca88388023) (w 0x18243ae80e9020e 0x3643c780830f2a 0x1c3c980110ec2 0x7b442840998962)) (q (w 0x12c41f380990f22 0x1d8406c878f01f2 0x1e4c04187950022 0xf9c3af4099800e) (w 0x1e3c003879310a2 0x443b0832101b2 0x37603880830f2a 0xf9c397870b05cd))) (q (q (w 0x9a42a483cd0266 0x18243ae875f0b12 0x1e4c04c877b01ba 0x36c03883b9000e) (w 0x3643c780110ec2 0x1e3a041c0830f2a 0x443b080d90002 0x4404188f68023)) (q (w 0x6aa041c43f0023 0x20c47b4099898a 0x1dec14587848107 0x4403886670cc2) (w 0x211c3c440718106 0x27f408f80bf090a 0x20e4b58c0b07ce 0x1f8205fc27b0be5))))) (q (q (q (q (w 0x17443b785f50582 0x13fc6f7882908e2 0x252c46b84fb09e2 0x2fc5f040d989fe) (w 0x163c3f085d10582 0x13c406c876f1bde 0x36cc2a1882909f6 0x1dbc2848828817f)) (q (w 0x11dc23e8def0fc2 0x212c46b80bf08e2 0x2d2205fcb271286 0x33f405f40d98202) (w 0x254c22c850b0a2a 0x2fe49681190122 0x35c0ae801705b5 0x24b41f3890e81bb))) (q (q (w 0x1c1c47c84a71aa6 0x1e5c4b5898501ba 0x33f430f87a10d06 0xfd403f40dd925a) (w 0x16040d640ff8442 0x51607c8a1c823f 0x51e078820100fd 0x51c027802f1439)) (q (w 0x47c6c5804712ae 0x13e03b8b6d035a 0x2eec093814500fd 0x5166c5895705fa) (w 0x9c2b085e1027d 0x4fa0a5cbbb004a 0x129407c8c950402 0x118c1fc81450296)))) (q (q (q (w 0x6b408f8d8b0afa 0x64033411f96da 0x1e644d987a10d06 0x47a00cc79f0e3a) (w 0x15cc33c404f809e 0xd440bb40678196 0x43412b40cb904e 0xc84686410d81e2)) (q (w 0x45e08b82fc823f 0x51627683cd07a5 0x243449583e70d3d 0x23e28f808e8297) (w 0x5de07c835b0bed 0x258a0cec477041d 0x6be28585290bca 0x22cc45b8c7b115d))) (q (q (w 0x6de037816e836b 0x367a0dec0eb02d5 0x4d403841c180de 0x6f209acd9302da) (w 0x1ac03841bd8256 0x7860e081350397 0x201a0f3ca750fed 0x1ac68141ef859a)) (q (w 0x3ae075807083fb 0xca09acda30269 0x76c056403381ea 0x76e093823c815b) (w 0x8e11083f50045 0x156a101c31b0d71 0x2532103c5b103ea 0x115463f420f88b6))))))) (q (q (q (q (q (q (w 0x86e2a483651c66 0x1b9a10fc3c90c3d 0x1932112cba3061e 0x1c210ec3f5043a) (w 0x89e004800d001e 0x232116c50109e6 0x8be45a87ef14b6 0x1ff424a8b9306c1)) (q (w 0x15b41c385ff1c7e 0xe408384bb07c2 0x27f411782c3130e 0x1e5c37b86831366) (w 0x8be30f87a10f32 0x1ffc41183cd11d5 0x54c11782431262 0x1132117c5ed059a))) (q (q (w 0xf1c1e68bd9055e 0xc5413b872110d2 0x7ec321831d0316 0x2b541c781a90b7e) (w 0x2b241ac822f17d2 0x82430785ed0b8a 0x2edc45684c1162e 0x54c2838521045a)) (q (w 0x77c5e0418b859a 0x34f40838d11130e 0x1bdc4fe838707c2 0x36c30f87a10f2e) (w 0xd6448289070fee 0x17b458b85c51592 0x22b4260869b0316 0x141c5db860f0412)))) (q (q (q (w 0x199416681530a42 0x86c2728bea8317 0x26cc4b089fd0e3a 0x7ee3cc87970f3e) (w 0x13040b18cb31745 0x8be33282cd02a6 0xd9441585ad0155 0x26cc4b0808d0416)) (q (w 0x187c3d087990d56 0x2ae332894511fa 0x20242608b3d045d 0xb340a980ab0417) (w 0xf8425940ab8cca 0x7ec38e842d080a 0x130430f87990f3e 0x20ac4a288fd0c5a))) (q (q (w 0x8b428f86650a0a 0x2e1a117c2cd02a6 0x8bc404861f13ea 0x199427085051056) (w 0x27dc47f893b0156 0x1ba2055c6651222 0x824105822f811a 0x82e16681530cca)) (q (w 0x8ce1f983f50af5 0x147c1f984c10965 0x8b41878232846b 0x2ac105850109e6) (w 0xb340a988ff13ee 0x248430786651276 0x22c2055c6650316 0x62e4648031187e))))) (q (q (q (q (w 0x2e82105c86317d1 0x2bdc2a3823388ee 0x130402f81630473 0x8ee05582cd02a6) (w 0x120422a82651799 0x152461483650932 0x183c4668a3715b6 0x26cc4b089fd0e3a)) (q (w 0x187c3cc87970f3e 0x162c461862d01b6 0x4342f9423d918e 0x1fc411e8208847f) (w 0x8ec055818b119e 0x16b46e08c28847b 0x258430782cf116a 0x1fbc30f87991366))) (q (q (w 0x1be4120c209115e 0x8ec11e8031187e 0x2bda11dc0ab0316 0xb340a9822d0982) (w 0x2e1c00f423d8476 0x87c3cc83291366 0x3542c582438c3e 0x2d2c11e87f10412)) (q (w 0x230c46888c7119e 0x113c27080ab0316 0xc2a06ac23b045a 0x204c36580f90486) (w 0x12c3f788af0df2 0xc402f8c3f048e 0x1414116844f01aa 0xb340a9823b09c2)))) (q (q (q (w 0x8e206ac0ab0316 0x54c26081630156 0x16341174239859a 0x231c30788cd146e) (w 0x2ac11c87f10316 0x2b4c120422f8412 0xc402f8c3f0c1e 0x54c055818b045e)) (q (w 0x1634121422f859a 0x231c5a588cd0fe2 0x8e627088c311a2 0x1fbc45782431025) (w 0x30fc0a182470096 0x62c18e82390062 0x183c28284e10156 0x8bc1168235089e))) (q (q (w 0x824166815301aa 0x2da44c840ab8c22 0x356260807908ca 0xd6c2dd80f10bed) (w 0x129429085428287 0x7a4473422d8156 0x11ac23e87e100c6 0x201c30f822d045f)) (q (w 0x199c48781ad01aa 0x35605584a50a42 0x1e42328b690465 0x11c40e642338982) (w 0x18c1b3816103ba 0x8b423b847d0f9e 0x36c30f87a10d56 0x7362c580ab094a)))))) (q (q (q (q (q (w 0x18e41f583e510b9 0x21544fe8bcb070e 0x1c6438b89b312c2 0x9cc51b88cd081a) (w 0x1f3c1fe80630b8a 0x11c423b847d1742 0x1fc40e6822d08d6 0x235c467858b0466)) (q (w 0x35446488d1118e 0x144a06ac0ab094a 0x37ba0e6c8290f5e 0x1e640e68503092e) (w 0x13041a580790c3e 0x2ac33381ad09c2 0x206402d8360839b 0x15cc1d382d1079a))) (q (q (w 0xd2410f85690932 0x1e644d987a10d06 0x199c05588070c3e 0x1f84080807e845b) (w 0x10a4057821100aa 0x12445f884b1526 0xd6c10281430606 0x1bdc33380ab094a)) (q (w 0x81630f87a10d56 0x10b42068a1f03f1 0x30ac5f582630436 0x24e45b385a90eca) (w 0x25844d9890f11f2 0x86c11782048437 0x1e7c4fe871d045a 0x201c30f87990f2e)))) (q (q (q (w 0x250c48781ad039a 0x129429086670d36 0x73606a84e10156 0x1e457988771741) (w 0x2ac25285210982 0x113c00f4205839a 0xcac09988151216 0x187c10f8799065a)) (q (w 0x234446184e101b6 0x2ac46b82730b16 0xfac38f401f8fe2 0x215422a885d007a) (w 0x234451b88cd0a92 0x7c4d988c70b16 0x1e5c3cf89fd0e3a 0x8143f8861f0f32))) (q (q (w 0x231c46b88cf0b16 0x35427081cd1192 0x199c234401f8156 0x2ac30e801f086e) (w 0xf625e814c803f 0x35600f80ab094a 0x12920e6c615003d 0x24e42a785c50cae)) (q (w 0x187c3cb89fd039a 0x243c06a8153035a 0x73605586671286 0x149428d8a2b1bdd) (w 0x2ac2528667039a 0x15020e6c01f098e 0x2f7c22e4205898e 0x2ac00f84a5040a))))) (q (q (q (q (w 0x28ac5d04205839a 0x73410285250a36 0x7c05584a5098e 0x11f4246840a803f) (w 0x2fa40a181cd88d6 0x1e7c1df871d117e 0x54c1f384a50c3e 0x2ac333894301aa)) (q (w 0x86e1df861e840b 0x250c06a8153094a 0x129210fc0ab0cce 0x212a116c0ab15aa) (w 0x153c6a385c51142 0x1e5c35589fd0e16 0x24e430f85490f42 0x3540a984a5040a))) (q (q (w 0x87c45f894311f2 0x1a7a102c6670156 0x14a4425821f9982 0x7bc1f382050a16) (w 0x199c4a1890f035a 0x54c00f80ab094a 0x86c45441ef81aa 0x275464942058b16)) (q (w 0x11ac23e87cf00c6 0x8b441a81130286 0x8145f4858b07ce 0x7c46388cf0fe2) (w 0x12940f780d502a6 0x10e4041421b8156 0x1c741e586d10816 0x25844b589fd0e16)))) (q (q (q (w 0xf9c3cc87970f3e 0x233430f85490b16 0x162c4618db70436 0x1fc446b820505ca) (w 0x7c0f788c7119e 0x2ac25280d502a6 0x14a410f88348107 0xf9c2c580830a16)) (q (w 0x7bc46388cf0fe2 0x54c05584a5003e 0x12945db801f81aa 0x173c3a640838156) (w 0x7c04185250a42 0x7c1fa80ab094a 0x343431e8750803f 0x10c425408381b6))) (q (q (w 0xd9206ac807117e 0x64430f41ef8c72 0x25ac09180dc8323 0xbbc6c082810f2e) (w 0x187c3d086f70232 0x48e1da801e81bb 0x28403c898f0969 0x35408384c10e1a)) (q (w 0x48c1ac838b130e 0x22fc30f87a10dee 0x3e40558437035a 0x340084205803e) (w 0x133a004c009001e 0x27f438e867308aa 0x1e5c3cf8ccd0dee 0x152405d87a10f32)))))))) (q (q (q (q (q (q (w 0x1ff4161861f079a 0x20043fc87ff0fde 0x22d409986e8801b 0x7a007c8b1116e) (w 0x1e400440bb868a 0x51c3fe4079814e 0x17141f08047070e 0xff41ff88610bc6)) (q (w 0xd92023c5211546 0x50c2f987fd0b5a 0x11c00484710baa 0xbb41d181070fca) (w 0x1bdc341896113fa 0x8443d087990f2e 0x1fbc161829f0c3e 0x81407c87f90ffe))) (q (q (w 0x2ec4af8a3f06b2 0x9f2023c01f00f2 0xf1c0158b8d062a 0x16ec30f85610f32) (w 0xa14007835b0402 0x6460f400f9162 0x20c109820307ca 0x211441e8843019e)) (q (w 0x26cc01c8ba91726 0x1e843cc86f70d06 0x3c161829f0c3e 0x8140258079008e) (w 0x28fc12c838b06b2 0x127400f80bb12be 0x18bc1e68d488033 0x343fe861f0c62)))) (q (q (q (w 0x624420400d8ff2 0x1bdc5d4883d1086 0x3c161861f0f42 0x10ac050819d001a) (w 0xe2c1ac82050032 0x7c05d895f147e 0x4396883c801f 0x1fda00cc1530076)) (q (w 0x28403c402b8086 0x22bc41d802b0073 0xe2c51f8019001e 0x7c05d835912be) (w 0x66294883c801f 0xae65d826b075d 0x8ac11b82e300e5 0xbac6b081f11542))) (q (q (w 0x257c1c4846f0342 0x3c00f80f902f6 0x7c00780f90056 0x162c0c8402b8a42) (w 0x448087f907ce 0xac0a983810076 0x600f800f02f6 0x7fc004400f807a)) (q (w 0x28ac186828f00da 0x5ec70483b7076a 0x204a015c0f9098e 0x14c28b850b0aba) (w 0x36043818b9b036a 0x1e5c37b896b1ac6 0x4322861f0f42 0xe2c1ac800f02a6))))) (q (q (q (q (w 0x24c36c403b803e 0x10ec0e281c311f6 0xc6c31d863d03ba 0x1b5c484883b0faa) (w 0x365a01ec3550b16 0x1ffc42187db00c6 0x29401e4043920e 0x7740af81c300ae)) (q (w 0xd542c5883b0faa 0x13c40c681710086 0xf1c4ef86a90d76 0x1bc437a86f70012) (w 0x11ac238847d0ac2 0x8040a185bb130e 0x15c416182cb033a 0x161402c81ad0bda))) (q (q (w 0x257c1c582590076 0xac02580bb06b2 0x54c055801f0002 0xb244af4001801e) (w 0x600f80010176 0x2f245208471044d 0x173c08e83f501f2 0x600f80010013)) (q (w 0xd12007c4c70a89 0x7c000803b870a 0x405580d08003 0x13042cf852c807b) (w 0x2ac2ef40438156 0x2ac5938920808f 0x2444330890e80af 0xa3a02cc0010156)))) (q (q (q (w 0xc34113874115f6 0xedc57b88771376 0x402380ab0086 0x352036c01f01f2) (w 0xf400f80ab0556 0x307a03cc0bb06b2 0x80c195863d1732 0x36c52f89670426)) (q (w 0x2024161829f1726 0x19844a788c1128a 0xa4407e40838096 0x20c45f80d500f2) (w 0x1e6437b86831366 0x2ac036861f0f42 0x402b803d003e 0xa3a03cc0bb06b2))) (q (q (w 0xedc6b7830d0a06 0x25140c4893a8107 0x187c330800d1182 0x3e40ce808301aa) (w 0x15c01e801f0156 0x148c3a0835900b2 0x89c23b842b0176 0x11c03c851f0a32)) (q (w 0x2fd43f0400d8002 0x34c4358367062a 0x22fc40388290586 0x1aac02c801f0156) (w 0x1e601e861f0f42 0x230440487771055 0x1e8434180790cc2 0x1e6000803d0c3e)))))) (q (w 0x250c40383e70399 0x1f8c1f384408107 0x20c33089451012 0x2e7c25e846b02a6) (w 0x1e427f855d0a86 0x2ac30f879f0e3a 0x3401e800100b2 0xf3)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089081),(1,9372062982218202144853),(3,2040039),(4,17114652865),(5,5030515472806618623608389731000351),(6,1035944474742562869),(7,122060086575257),(8,80273342496821),(10,1261025489527685125),(12,1148540514753740830),(13,14905446628856175190060),(14,37783433354946641343717405),(15,1572985),(16,100609676443681),(17,127005875372168),(20,9150287705672744706081),(21,9408974501808910549145),(22,139649050722388),(23,106115691372716),(24,16980123703),(25,103364361756724),(26,3457034780173342088990351197754152400674037764),(27,1040453573606424718),(28,1148544363246329909),(29,17114341559),(30,15436030057),(31,124824173590529663033212935),(33,1144033616592052345),(34,5152182687587452064437771486617625),(35,139652339761273),(36,140202162356383),(37,1491011),(38,14429905031),(39,76170886749221838834835561),(40,139103120851149),(41,537330661702507922006963822623),(43,139652204798036),(44,991304),(46,139104865665144),(47,139102650900633),(50,31435871731111196889497625),(51,1002834193910409017964586123268),(52,9150296712871999447073),(53,10268778631),(54,67103205268386766700617781),(55,10268778629),(56,9798992004),(58,18135842874288826065534996),(59,12282290311),(60,69521425837993899546583093),(61,255041944922882352690147565590),(62,1207024624592855044),(63,1044931881714614408),(67,3210116310531607797785),(68,762659319474357768217977626628),(69,990904631118110877),(70,8458391268877382425687335111139353),(71,1117015317564457080),(72,16913473660),(75,1531271707766267929),(76,2040021),(78,923344037020311688),(81,1116998822741868572),(84,31132533327436932286980103),(85,2072697),(86,255041945365640245854876196893),(87,36573843294902875569987601),(90,841868141241845369518342946889),(91,28412155085388391460806675),(92,262474421489161483201370275844),(93,1556601),(94,954846692007141400),(95,2810185197824952548556976725467603873101520921),(96,15384998935372755279892),(97,986374640124461203),(99,14942159953224739758086),(101,386601978054487695099226113023435073650719),(102,11437229051169432920091),(106,5111617878052699068743911937130549),(108,9731932296),(110,343040185220511621448535665445588989026329),(112,2150150845246279905318837460312095),(113,38094356125740295076283726161251867060432741376021),(114,207993875794555023565875363844),(116,3800484190580992712726),(117,959350843269759108),(118,86321663205428),(120,1450157),(122,84122639835188),(123,2040023),(124,1581233),(125,86321663090740),(127,1040432131049029768),(128,1450129),(129,140201625657503),(130,7822122130718134927413),(132,59318949502366034511406226078980874265),(133,14351864157159685283844),(134,1523889),(139,128105386786953),(141,119998505593084561550729220),(142,17114652891),(143,11363757335096324431892),(145,12752126073),(146,1144050653183541313),(147,15369281669),(148,1044962121573064870),(153,1032479775496354295908254785561),(154,972894629782560904),(155,9150553418602596302968),(158,11208532105),(159,127555161342116),(161,15369633965),(162,20771378191899166632367094494142898196),(163,1044961019242528904),(164,257522661737848336671320621092),(165,846825948167763167173962620953),(166,140203169349847),(167,12953510047),(168,106114684649631),(169,14362288214),(171,18135916674775919785852948),(177,139102919524567),(179,127556302192776),(187,129757741711553),(189,12953264180),(190,37780887443024900887068680),(192,9298019304593834606645),(194,1139547059999326328),(195,2072790),(197,139102448681024),(199,11437553313092724842521),(201,37781219506949420338094105),(204,117655797940248),(206,15369609409),(207,389329884951174371177438964367626783047694),(210,148569429399759833485304578068),(212,8486502191234995904659),(213,2040024),(215,5172628534592703560667818461700104),(216,16979255381),(217,563009332753899549),(219,118757524668549),(221,93394131737687874129592340),(222,972894629782560915),(223,11437373174605322559519),(224,14295441541),(227,10330505474288394600455),(228,51177306289149382257757807293560307716),(229,84122438541444),(230,812164835809142708315722661913),(231,16712007893),(234,9408771827179013193873),(236,586815014419263926450411569160),(237,1044961018772521093),(240,972894629782560914),(243,711652309847310359),(245,10330568530181138620436),(246,12953452605),(247,107599010095646717134938185),(248,103365100077108),(251,1603406818850963541),(252,1315079681447600132),(253,513166414460335514055178663519309865173021),(254,118761685459079),(256,15369347237),(259,107599010100150317097590829),(260,2072628),(261,9408979010358152233143),(262,131401304367238),(263,129756265242800),(267,32039153918684608174850087),(268,1744948),(270,1892527),(272,15503646887),(273,118761014403217),(274,76775349875230528945881214),(275,14631420108),(276,11437373171306787676191),(280,15237474523479968129046),(287,130857723101370),(292,2039961),(293,3800421137435417001991),(294,1806001728584532012),(297,8781695134059420057773),(298,1148538315798208669),(299,12483674284),(301,11363464595622852960301),(302,13134550210374361554989),(303,127008022519913),(308,12544240881519320178708),(309,106115557081140),(310,7674777876553733906568),(313,1876020),(319,106114683756605),(325,17114341428),(327,9298010295745312423989),(330,67103500272163014149587092),(331,127557309030589),(333,1135012671898484789),(335,4464580474287509905446),(337,12953460911),(340,9335169512766306910328),(341,12953313437),(342,8322482228),(347,77076917031102172746752025),(348,103915527053364),(349,869299743725125656),(357,711652309847171095),(358,2072663),(361,10330505473188882989061),(362,106115556941876),(363,2039932),(368,116561924366471),(372,1022571721747150195295640870967),(377,1135011021691519029),(379,869298640253255708),(384,972895727280873524),(385,140202162446508),(387,15089819494548301324294),(396,2040041),(398,702645110458195989),(401,9408623198495705374772),(407,9150575966840859910264),(408,262715601298688751318746439822847827427348),(409,17114341533),(410,106115557081245),(412,783716505653289012),(413,963870386418819095),(414,7084410015748688412725),(415,12953313332),(418,1581246),(419,15503646870),(420,9297843628468399939605),(422,1148557005885464733),(423,138546787024920),(424,9150287705672744869909),(425,16644751446),(429,1908965),(430,999920078253678749),(431,11363577191111229612061),(434,13134568225872584286281),(435,10330505473189151449105),(438,16711868569),(439,1044961021390094500),(440,16624574865259053319356424),(441,140202094542912),(444,10268844169),(446,106115691282591),(447,25691887514817985297719318),(451,13208364209916567396422),(456,9408839379524156366998),(458,88556251396616849887117316),(461,864796144030818462),(462,1144019871287582878),(466,693321382484719265042930016276),(470,14698602709),(472,122060488810641),(480,140202430668945),(488,84628017354219986402648089),(489,20771378191899166632398626289141383188),(490,8191345248066774179987),(491,1144052860461187137),(493,116561924366468),(494,8117540287063730061444),(495,125358554259588),(500,140203706146975),(502,18135842811238431282331656),(503,3837386685925652897799),(506,1908967),(509,126457663250566),(510,140203706245335),(515,227806659189820761615267733524),(521,140202497794193),(522,15053020595190753755202),(525,923324795566891141),(526,17114710175),(528,11074052148),(529,1144052856032010294),(531,127555161325704),(538,901323111316264702221071253524),(539,138552828133500),(543,2039860),(545,118757524684935),(546,14499438108649850052614),(548,124825465155388385798840342),(549,8818480512723286368396),(553,171523084204925404256942723121139979304968),(554,886464203882927368394676707396),(555,15348154995619142377510),(556,8322211925),(559,9372008966515297018032),(560,37780887443024900887027720),(563,14647043593583743614985),(564,1117010369560707136),(567,11611185204),(569,10330856771553883004936),(584,1581244),(591,11363757328498918924313),(592,1117010369560412188),(596,3136239256746529644569),(599,26296350433634148407255060),(600,16711688264),(603,999917878961954975),(604,9408956489060675321976),(614,84627943648315083336130577),(618,9187505487084369928276),(619,28413151353713248545480726),(620,6715317473097865142326),(622,1540281106178498585),(623,122060220588185),(631,147289733607811872718929441874794338998219815840086817359637168148),(635,999919528094982301),(643,17114521807),(644,14698143901),(651,36573843357952170841579545),(654,69824827531329),(662,1135026413377650809),(663,140202430939295),(664,127008962699471),(668,16980222140),(670,71334445664062866655125668),(671,4464580470439084851220),(678,1035927981531652233),(679,13208364209366677250121),(690,8701416189552167964401422949335060),(691,103372308125947652242915350),(705,1148545463832068262),(721,140202162446489),(725,127555160875089),(730,14899970255),(731,4685864846376405737503),(740,314470321470415540720478142508),(741,1648378493358686254),(748,1148545463832207567),(749,9150454360303662465054),(755,71335183677954199131553924),(759,26296424243129542303227924),(764,37178453918299661143810121),(781,10330505479785952739345),(787,15237573608719084118071),(788,267426484357436302620157837320),(795,9150301217023463555192),(803,126034243319966938024804357),(804,1117015316825890936),(822,1751936540138848260),(823,12953509940),(826,1873515038850056200),(827,126033542186047456325828627),(828,1823994134176776196),(829,1117014217448464504),(833,3547445),(836,869299744128032933),(841,1751958533056086060),(843,14352044320389790793794),(848,118761685885087),(852,3514649),(853,3547417),(859,3547421),(861,3514655),(864,3252517),(868,1022576859608056048777141886980),(873,10330505479785952755729),(874,1783483730447679532),(876,1819512527466643500),(877,1148557006959206557),(891,3547447),(897,819741999438700567),(899,1540282755445891091),(901,68623504908040331697814292930874253321),(906,14765719697),(909,3481929),(910,3514697),(913,31133049971391631775154196),(916,1387190602873364533),(917,232759023736076107084845989908),(920,36573843389496062011432982),(921,1116971880478351369),(923,3514709),(925,17114259631),(928,1144019320927789214),(929,106115624190109),(931,31133566511758590756855830),(934,1071984270166900942),(935,17114652887),(940,3219821),(947,93696436993075874351194137),(948,3481957),(953,3481959),(958,120411020501151),(965,118757524684933),(966,1860053722890649650),(973,13208364209916567396390),(984,106114684592287),(987,3383679),(988,1117012568181407864),(1012,232759024658444847513057091609),(1018,9150409303414520447096),(1025,17114562767),(1035,923334691171475592),(1036,4464580457792821952520),(1051,881501563393400308432514744324),(1063,1148556459015700687),(1064,26297272838395678129823769),(1066,15385147564608570695757),(1069,972895730300788883),(1070,6896281736338326593711902633959430),(1077,4464580473187864035348),(1078,1148554259388268664),(1090,100613770248222),(1109,140203236188319),(1134,257515709381282286892631638024),(1142,1116998269227999352),(1151,1144039658134085701),(1178,1148554259320471654),(1198,779213455781740692),(1200,3416421),(1201,28412966809682178847457288),(1203,11363577188362450542617),(1205,3383639),(1207,3383607),(1208,19647073881740212246355976),(1209,1265545583842967574),(1210,25691961310803128658108438),(1214,933433086857085603257308643353),(1219,1396149973036736534),(1221,31133234447846165530722324),(1225,11363568183911840456729),(1229,122060488810650),(1233,140202498261151),(1240,140200014766230),(1241,3416405),(1245,14429708441),(1246,1144052854018744344),(1254,9150233644881338966041),(1259,140200685994143),(1263,3416373),(1266,2793781),(1271,136347764326487),(1272,972895729294188679),(1275,1144039658134380649),(1277,139103120367761),(1278,3383655),(1283,140202229760159),(1284,9371806280889343991966),(1291,11437553318590417354790),(1292,972863841443577989),(1298,140200014766233),(1299,12581147876616525348872),(1301,14497259725),(1304,3514711),(1306,12953510045),(1307,1026926273861558336),(1312,130857454641328),(1313,869299193499730077),(1315,26297162157928486757777430),(1316,28412966809694825110355993),(1317,106114684543133),(1318,12544240884268099321929),(1322,15237402456538739040278),(1328,812120100536059364813488463895),(1331,113260906021007),(1332,4612077878327770497053),(1334,1261083214357930004),(1335,1135043454063018049),(1337,38386530966984125631946777),(1339,1139547059529613432),(1344,26297272838392927807021076),(1347,1117014217918627960),(1348,27808430166941764950343700),(1350,99136381775375726545518600),(1352,103367843513964111937658905),(1355,12101951365465422479368),(1363,13208332683068834390054),(1373,227806659411078104409348145160),(1375,15348159487672958091272),(1378,9150553435095270719608),(1380,17114521790),(1386,17114259615),(1389,102767107247278954608328724),(1390,2941269),(1393,267426484283635815526437519368),(1401,14899937487),(1403,14497276111),(1416,12953551031),(1420,106115490046097),(1429,127558852092039),(1438,120960776331471),(1443,140200014872726),(1450,12544348966810663952413),(1452,12618036868861838114889),(1458,1148539962448511135),(1459,1135032458745126981),(1462,1135032458745421929),(1469,1044961020786090148),(1470,140202162528415),(1475,102762421323924269040902169),(1476,1265562078530797588),(1477,27808430103891370167140360),(1478,15384967400829514850324),(1479,15384967400829514850329),(1485,869299739899117598),(1487,14899970193),(1490,1148524020469465247),(1492,11437260579116744433689),(1500,140202632290487),(1509,13134568226422474448964),(1524,140202632208556),(1526,140202632290476),(1531,140202632143007),(1534,140202162446495),(1544,12544348966810663755801),(1551,3456759802610970293228846808983953707041439748),(1556,126034243319974085320417305),(1561,67102983763327300746215558),(1562,8080390061297998364806),(1564,76171108312835801694470316),(1567,16980123831),(1574,972895729294188692),(1586,255043456596755788029891911700),(1596,13208620914545437368393),(1601,272378244514564324466885181462),(1608,38386789365533937760411668),(1613,140202498261207),(1617,27808430103891370167156756),(1630,1148539962515513494),(1635,15237433991081979469849),(1637,232751467765222564116929134614),(1641,140203706007711),(1643,17114456254),(1644,26297162157915840696205332),(1645,26297272838392929216364569),(1659,15680200877151237996552),(1661,12953452607),(1662,18858582120),(1663,93091900179186579986096153),(1670,1387141674270367764),(1679,107598235323386772274618404),(1683,12618036865013211799574),(1694,140202162569366),(1695,14899847325),(1699,10330568530181138620424),(1702,9150292209824074612856),(1717,954848886466486293),(1722,6247229765882061438279230744051718),(1726,11363577191111095369757),(1728,11437373172956055117849),(1732,12544348975607361216585),(1736,118209782268057),(1738,10330316306611035054088),(1753,122060086575261),(1814,1139538264443093156),(1817,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720930 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a041c0ab1379 0x147c28c80939456 0x13c411340a1897a 0x3c515854108e2) (w 0x2bdc113400f898e 0x29625e86a10efa 0x35433080451099 0x4041803d0156)) (q (w 0x22fc3308b9a808b 0x6e405281531b02 0x187c3d086f7008a 0x400f80ab0106) (w 0x1161ac800d007a 0x41c341872902d5 0x29630f87310f42 0x1e2053c0ab0845))) (q (q (w 0x1e6006800f008a 0x3e41db83150149 0x11426380a102a6 0x1e428580bb06b2) (w 0x29c01e801f001a 0x2bc3f0400d8002 0xd6c05a40459096 0x150c14b82d509c2)) (q (w 0x2ea423e8603076e 0x15c19f884b008a 0x1e644d987a10dee 0xf402c80ab0c3e) (w 0x4053817b0106 0x7c07c80bb06b2 0xb544154045801a 0x2ea43018c11076e)))) (q (q (q (w 0x114330833f109a 0x1e8437b805701f2 0xf430f87991366 0x7c006817b0106) (w 0x2ec1ac8001014e 0x7ec17b83b6808b 0x12c4a1893916ce 0x164055861f00ae)) (q (w 0x3407c842b007a 0x1464113801f033a 0x402380450a3e 0x105410a830680f3) (w 0x38cc22a82f109de 0x23fc08885491b12 0x19844a2884d1276 0x6741ac81f700f2))) (q (q (w 0x148c113842b0176 0x1c74022851f0a32 0x1aac4d9896113fa 0x1e643cb879f0dee) (w 0x11c02b861f0f42 0x20c02c804b007a 0x29c00f800d02f6 0x3600682190002)) (q (w 0x1e2c1fd885b0209 0x4e44f88af7189a 0x28d400080470086 0x2ca022c00d003e) (w 0x1f8423e8b1904ee 0x75c40c805500c6 0x2ac414884b01be 0x7c51a8059007a))))) (q (q (q (q (w 0x13b40604079801a 0xc74330882b065a 0x20c30f879900f2 0x48c0178383008a) (w 0xf400f80f9146a 0x1160008057001a 0x1e626381bd03c1 0x2ac022800d100e)) (q (w 0x9dc225823e8143 0xdec017838304f2 0x2be23e8b19076a 0x28d441483670fc2) (w 0xeb404940b581f2 0x2d2049c4bd15ee 0x28430f87a10d56 0xf402c801f0156))) (q (q (w 0x1e440440a1801a 0x2843308045001a 0x145c5cd40b58002 0x20ac04983b502a6) (w 0xb9400f80f9146a 0x2843308045001a 0xf600080b5007a 0x7c01e866f0019)) (q (w 0x146426f806c801b 0xed414b8477044e 0x7c1fa80f9076e 0x2bdc0008047001a) (w 0x2ac2968047007b 0x2db2022c0010106 0xd64052806d8c2a 0x1e41da8315014e)))) (q (q (q (w 0x14b400080f9076e 0x54c007850b0156 0x89a050c01f0126 0x112052c77d0a4e) (w 0x11600080830142 0x20c02380430079 0x28241da403d8002 0x3e41db8079027e)) (q (w 0x3c51580a507ea 0xf4244802d098e 0x7c04180450cc2 0x24e2007c00d0002) (w 0xf840e68a8d0286 0x41c03f84bb00aa 0x261c291837d0422 0x63c1ac884b053e))) (q (q (w 0x7cc37b871d0766 0x14fc3d0879f062a 0x255c02c861f10d6 0x402b8349008e) (w 0xfd400781550156 0xb0c00f80f9001a 0x74c2018472805b 0x2e7c27084db0932)) (q (w 0x63c1b3884b0fc2 0x1bac4b786a90e6e 0xc5441489670dc6 0x16400f83b31486) (w 0x2ac1a4800112ae 0x20a201ec00f02aa 0x7740eb87e10762 0x9c213404394e6)))))) (q (q (q (q (q (w 0x16ec013c56107b6 0x212c022c37d0402 0x87428c803d0086 0x2db40ce8531044e) (w 0x2ac4ab800f005a 0xfd4000804700ae 0xb600f80f9001a 0x2c441da8689027d)) (q (w 0x2ac01688bf0442 0x7c07c800d07ea 0x25f467e83d0805b 0x37430f8651017e) (w 0x342b1801f0742 0x4055895700b2 0x3c0a9802d0912 0xb4055809300da))) (q (q (w 0x212c0eb8818805b 0x15441487b101a6 0x8c51a813f009e 0x3e401688bf0442) (w 0x3c006801f07ea 0xf3c01a402d8156 0x1a0c4d98499079a 0x1e6431e86f70d56)) (q (w 0x158c30f886b0f42 0x198447e8059001a 0x405382c3005a 0x20aa01ac00f01b6) (w 0xecc5218315034a 0x266c415403d8222 0xd641cf81930622 0x198400f81b9007a)))) (q (q (q (w 0x11f43f1403d814e 0x16b4354817706ce 0x20ac4b381b30dd6 0x41d98a43062a) (w 0xb4330800f00b2 0x2134022801f01f2 0x89410e8519007a 0x36c01a89f7033a)) (q (w 0x1984007804700ae 0x3e400683f5005a 0xd600080a7003e 0x3e437b8cfb1b01) (w 0x187c30a89f6807b 0x24c0a9803d0f42 0xb4330800f006a 0xd600080a7003e))) (q (q (w 0x34c42681d707d9 0x20ac0f987b1065a 0x59c51a813f00aa 0xfd407c80350442) (w 0x3c0068001003e 0x9aa000c02d0cc2 0x3407c83b7043a 0x42000c01f0002)) (q (w 0x109a006c06b00de 0xce2007c26f04ea 0x14bc113401188de 0x26c113401f99ae) (w 0xd62ea85f2805b 0x179a008c0110645 0x13e4105403d8b76 0x1b6c1a682270a56))))) (q (q (q (q (w 0xa8c3a140438a0e 0x4340114045876a 0xbe4095838f001a 0x89a023c22105fa) (w 0x29042e783fd0bb2 0x13e07c85cf07ea 0x160a02bc5cf0839 0x8846c840598442)) (q (w 0x205c01680b080db 0xb423a8226805b 0x1f3402a8101102e 0x38b2016c61b02c2) (w 0x24dc1e381f306b6 0x36c6148b8d05be 0x14f42b0408393be 0x26e07885bb0402))) (q (q (w 0x3dc050c0931239 0x34fc2da8226814b 0x1a453640a78a46 0x404291808f102e) (w 0x36c26687df13f6 0xfcc01b40ab900a 0xd740538227013e 0x87412f89fb04ae)) (q (w 0x190c4a0808f0b7e 0x23418a85890a72 0xf3405586a50106 0x2014486860f126e) (w 0x29bc07b80a509c2 0x34fc113403781ee 0x1384284808d9006 0x3dc01b89550a42)))) (q (q (q (w 0xf1c1ad8b7a813f 0xfb45c7893703e6 0xc0c4a983210266 0x250425488bd0086) (w 0x1ccc26686a50e9e 0x36c5cf890d0fbe 0x21240348521100a 0x29401b8955013e)) (q (w 0x23a01bc0f709c2 0x10e154854108ee 0x27e2a085210249 0xdc260804312a6) (w 0xcf201bc0f709c2 0x29cc45e82fb073a 0x14e404984ad123a 0x14844aa808f0086))) (q (q (w 0xf5c40285231092 0x29601483a10a42 0x1440b18b3d044d 0x29e27680a080a3) (w 0x294413805112a6 0x14627080f7006e 0x1a942668b9f0fbd 0x243427689530106)) (q (w 0xc7c02884bd123a 0xdc0528827100a 0x10a01bc4e101ee 0xdc27080438982) (w 0x14607b8a6f01ee 0x13040288c9b12a9 0xde27080f7006e 0x1460b081330d49))))))) (q (q (q (q (q (q (w 0x332c4ef819b05b1 0x63c08883750de2 0x1cca041c0d30586 0x2d1a04ec055013a) (w 0x30fc45e40a5958a 0x29c41340318062 0xdc46a803112a6 0x2c60ee8a72814f)) (q (w 0xf342c48133157d 0x2c45258848816b 0x1f7c48e8a35117a 0x13840538b9f0126) (w 0xdc46a80f9100a 0xddc10b40b192aa 0x17243cd83870ca6 0x1a8c16289fd0f6e))) (q (q (w 0xfb40b0846103ea 0x75c19680d30c46 0x142c47a89470106 0x21240eb84e70856) (w 0x1c5439987df0a46 0x209c276891d097a 0x2014270803112a6 0x24dc4a0858912aa)) (q (w 0x2354058808f033a 0xbc17c40bb806e 0x20c45e402f8442 0xfd42fb85c1005e) (w 0x201441381d70176 0x255401b88d501f2 0x11dc29188490a16 0x2e32017c0b1011e)))) (q (q (q (w 0x36c1e686f10c7a 0x24c45e891d031e 0x67449b802f146a 0x2c4291808f1092) (w 0xc44a9880512aa 0x25d2017c03711aa 0x21241ac81dd0222 0x2df452187df117a)) (q (w 0x93c48e8b9f146a 0x14845f68093014e 0x3e440284e1005e 0x3dc486803711aa) (w 0x5ac096800c805f 0x3aa041c02f02de 0x13040fe808f8382 0x353409b8442814f))) (q (q (w 0x2474276882701de 0x254c2608083014e 0xdc46a802f00be 0x3652017c02f06da) (w 0x25ca01bc7df0e66 0x196c0e48359022a 0x126424183cd079e 0x1a944ef89b30926)) (q (w 0x12da041c0db0586 0x15406c40a78a46 0xdc088808102ba 0x11f40bb40379092) (w 0x2e1c1b389370fbe 0x19042d68093123a 0x1aa4196802f0c46 0x1a0c3da86eb0e6e))))) (q (q (q (q (w 0xc44a982c3093e 0x6ea040c80511aa 0x96448e8b87086a 0x1f045f680930eb2) (w 0x2044aa866b0a42 0xcb424f86eb0e6e 0xc44a9802f01a6 0x20640282c311aa)) (q (w 0x204058c2ab104d 0x22205dc8d5121a 0x19c24c86c3079a 0xb4c4ef89b3038e) (w 0x4441ba86f112e6 0x255405d8849031e 0x36c16188f5005e 0x20144868093123a))) (q (q (w 0x20c01b8bec80cf 0x36c033852116fa 0x2044138093123a 0x235440288f5005e) (w 0x1a941b34037921a 0xbc049891d0182 0xcb440280d3121a 0xc44a98a35104e)) (q (w 0xdc45e80af0fbe 0x212201bc8d501f2 0xc0c02488bd0952 0x247404d866312aa) (w 0x183c4a9829b0126 0xdc1d0880506b6 0x1f42c48bca8093 0x119c07f86911282)))) (q (q (q (w 0x40445e82c703e6 0xd7c6be82df034e 0x154399806100c6 0x2e2c34186b70ed2) (w 0x2e1c1e687390e6a 0x2014069890d11ea 0x12449b80a1063e 0xdc01788270052)) (q (w 0x12f427f809e8093 0x175433d4067806e 0x11f45cf81010bea 0x255426685210fbe) (w 0x36c06086630d4a 0x254c1908067123a 0xdc017835b0c1e 0x1f6024890d100a))) (q (q (w 0x36c1e68b890155 0x20140178093123a 0x16b401a4081806e 0x4042c483d30cf6) (w 0x1f7c4a0847d173e 0x255426685210e9e 0xf3461486630d4a 0xc84033891d01b6)) (q (w 0x1f449b808112a6 0x201401b802f0092 0x1ac115402f921a 0x60201ac13f084e) (w 0xed44dd83b70e82 0xe401bc05f01f2 0x212201cc8d5005e 0x130417280a70016)))))) (q (q (q (q (q (w 0x13c01b4049805e 0x24c48e80490072 0xde486802f11aa 0xe601784fd0085) (w 0x1260218af70309 0x2552027c02f0982 0x13c4a98663029a 0x13e01784c1006e)) (q (w 0x255401b803914dd 0x10a01cc04f0e9e 0x8444a98129030a 0x1b8c4b78a170cc6) (w 0xb0c01c891d06be 0xfd43a788bd12aa 0xdc017804f00da 0x39c0064037904e))) (q (q (w 0x286201cc16d02d6 0xe40968137001a 0xbc260802f006e 0xde5138498805f) (w 0xc7c0f280c10ce9 0x3dc017403981b6 0x4fc2a68426805f 0xb6352802c8087)) (q (w 0x1f7c39981e302b1 0xbc4f7892a809f 0x19e06981a480bf 0x1b635186030461) (w 0xc841d083a500ea 0x1f6017892b0226 0x343202ec02f00b9 0x1a8c4ef8a5504fe)))) (q (q (q (w 0xcba040c15d0d4a 0x5f2041c41708e2 0x24ac399804f00da 0x1b6069802f121a) (w 0x201403682c1015d 0xba2044c8bd0146 0x1b8c32786510892 0x34c196849f0bde)) (q (w 0x19245cf409f8586 0x320a050c733013a 0x15242c486f70ece 0x6742b389370e8a) (w 0xf9c2a1832f0a16 0xbc495890d100a 0x192427b87b88147 0x13fc04180a308ee))) (q (q (w 0xf9c402809f104e 0x224017892b121a 0x1744a988d512aa 0x2a1c20940839282) (w 0x334a036c80500da 0x209c5d283350bae 0xe2c08180f900da 0x250402e89530106)) (q (w 0x1944364405d91aa 0x5f42f786e300c2 0x1b6161832d093e 0x174c6c083591485) (w 0x844351857f12de 0x2041b8815d07c2 0x1b441384ff0142 0x158c48680f907ea))))) (q (q (q (q (w 0xbc49582cd12a6 0x1b640288bd0586 0x20e40280d30161 0x20c004806d12a9) (w 0x17646a805d029e 0x251c47a83311179 0x24ac40280db11aa 0x17448e814f005e)) (q (w 0x22f202ec90d11aa 0x201402e8119029e 0x17646a802f1256 0x24da033c32d00cd) (w 0x2e7c39984530c2a 0xf9c2db84ff11ea 0x44c0338827121a 0x174424802f1256))) (q (q (w 0x2354402803112a6 0x21b404e81ae80db 0x1b466d891c8107 0xf9c2db89550106) (w 0x44c0338827121a 0x174424802f1256 0x201446a803112a6 0x81c1148c1e80db)) (q (w 0x1bdc4b080d70192 0x84c04085490b12 0x27449b87450e7a 0x21b430a814b1492) (w 0x251c47a8db30a16 0xf9c2db89550586 0x44c0338827121a 0xc44a9802f1256)))) (q (q (q (w 0x7743ef847d11aa 0x174424880500da 0x132c11184b88103 0x7743ef847d0102) (w 0x2554033882700da 0x17442481130b6e 0x23540188953100a 0x2434017892b07ce)) (q (w 0x25542858bb880db 0x1a8c4b58a910ace 0x2bc41380d3009e 0x250403688bd146a) (w 0x24ac02e88490226 0x3e44868805005e 0xa1c0cf404f91aa 0x1ab43c185cb048a))) (q (q (w 0x137438386530236 0x1aec51887bd05a6 0x331c37a86f70d46 0x19c1ba818f07c6) (w 0x145431181130b6e 0x94595807280cf 0x88401180af027e 0xfd44aa8067117a)) (q (w 0x3e402785630012 0x2124402802f1256 0x2354018895300ba 0x11fc00e4023921a) (w 0x75c196872a804b 0x24da027c11301a6 0x11dc2e281430a9e 0xe5c4a0801f0cba)))))))) (q (q (q (q (q (q (q (w 0x198c4aa805717d2 0x142c48686a313fa 0x209c06984af117a 0x201401780291256) (w 0x176011805f0642 0x2fa41cb8085003d 0x404059866312aa 0x5843ef805508fa)) (q (w 0x142c486805d06ce 0x209c06984af117a 0x201401780291256 0x176011805f0642) (w 0x198c03e893512a9 0xa4069805d1092 0x17c402890d104e 0x23202ec50b0046))) (q (q (w 0x2554033c4ff04aa 0x4641bf8663123a 0xbc49588bd0586 0x8c02f8321100a) (w 0x8c331805e80db 0xe5c69f801e80e7 0x1f60398954803f 0x174285806d003e)) (q (w 0x20e6d984ca8103 0x1f4042c47d140e 0xbc04081e90fbe 0x1742858023100a) (w 0x15842358a9680fb 0xd6c0a185bb0402 0x23d41f38453126e 0x47412985828103)))) (q (q (q (w 0x25041fa82210b9e 0x22f45f480f10102 0x1a9c4b7871b037e 0x44c4868d470d46) (w 0x8c402866312aa 0x20602f802f1256 0x11f4041c0830a89 0x212403480810e66)) (q (w 0x2014017805d00fa 0x1b202ec50b0046 0x7e00f8085139a 0x2d644a088ab0249) (w 0x1a8c4ef896b1326 0x58442488bd0d4a 0xa4069804f095e 0xbc486892b104e))) (q (q (w 0x8c02f8321100a 0x14a400f406d80ba 0x2014017807312aa 0x22f200fc06d0046) (w 0x25040df83f500b2 0x1a8c1f083e712de 0x198c6a3896312aa 0x7c42480690226)) (q (w 0x2014017890d1256 0x7e02e802300be 0xe5c0ea8a870995 0x22f40838413140e) (w 0x13c257872b1092 0x24ac413802901a6 0x8c02f8321005e 0x7c399847d00ba))))) (q (q (q (q (w 0x8e0398955100a 0x8c40b886d0105 0x11f4080807312aa 0xbc00f80550e66) (w 0x134c0bc401f900a 0x19e42438677032e 0x8e12686d90d5e 0x18dc221808f02d5)) (q (w 0x151a027c1c1098e 0x13fc0e080f307ba 0xccc0014059898e 0x6741ad80268007) (w 0x1e3416e8551126e 0x2d5439c872f0d06 0x247423f80df003a 0x25543a08623009e))) (q (q (w 0x22f4161802f1256 0x9e4413831512a6 0xed4186828f04e2 0x7c07c83b70062) (w 0x1d1c49b401d91aa 0x21241ad84ed0242 0x275c4a08035123a 0x9c400e80090056)) (q (w 0x24ac41382f3051e 0xc44a988bd005e 0xedc1da830d121a 0x2646a801f01f2) (w 0x16415580031239 0xbc49588d50012 0x11c45434003803e 0x28ac43685450a82)))) (q (q (q (w 0xb344a9866312aa 0x131c001802f1256 0xb842b04009803e 0x51c10085bb0456) (w 0x2794134401d86b6 0xa52013c459023e 0xae294808d0306 0x1cbc2d685f90f19)) (q (w 0x14ec52685d5047e 0x31401584e10cf6 0x24dc2a48589004e 0x11fc1c88257003a) (w 0x34fc5fb80571282 0x212428e89550a52 0x209c190894701c2 0xb0c001890d14d2))) (q (q (w 0x2448e8459117a 0x76a00ec02f1256 0x3a4115893706b6 0x740838637025e) (w 0x14a45fb80571282 0x212400f851d12aa 0x1164190894701c2 0xc486802f1256)) (q (w 0x76004891d117a 0x16b42c283cd0c51 0x50c11f85f5126e 0x14ec0868257041a) (w 0x5fc1ea839103a2 0x34035837902ca 0x29a4413801d00aa 0xf9c2948bf70586)))))) (q (q (q (q (q (w 0x14744aa80571282 0x251c0708849003e 0x22f400184590642 0xbc4958009123a) (w 0x2bcc33d401d921a 0x209c294801d1346 0x38453489551092 0x247422c851d0642)) (q (w 0x24ac4a3890d0012 0x22f400182c3005e 0xd1400585da8007 0xb9400f8079123a) (w 0x131c09a40098006 0x32005c01f0006 0xc263800b037a 0x24476400b803e))) (q (q (w 0x24ac005891d08b2 0xbf200ec90d005e 0x209c0b48d4d00ee 0x25545128849015a) (w 0xc1a38941003a 0x247400488d5003e 0xbc495890d0016 0x21b40788be88057)) (q (w 0xd6c093841b084e 0x3a40568937104e 0x198c4aa80471282 0x41c09887f51092) (w 0x235400f80030056 0x2c48e84590012 0xae017892b121a 0x1ee2018c36f0079)))) (q (q (q (w 0xf7c427867b0116 0x209c6a680c30062 0x2124078813d015a 0x28945a3811705fa) (w 0xd1c4a0801d12aa 0x34035806f0256 0x2c48e8a770056 0x24ac486800911aa)) (q (w 0xe00f8003005e 0xa004c2490ff1 0x181c496400b85ae 0x26c409d8070801b) (w 0x102200ec9b10282 0x264001401f8e16 0xd601789130057 0x1ec40a8824f0085))) (q (q (w 0x25bc0c7883f007b 0x1c17289670dc6 0x3e41b9892f0632 0xd401780031196) (w 0x232c07c88b303da 0x16ac01b4043805e 0xcb40a284ed00c6 0x207c3ec83cd0b12)) (q (w 0x182451a80af1246 0x232c25880f90086 0xbc0068007124a 0xc18c803501b6) (w 0xbc0068663006f 0x16b40dd40438006 0x11f420985f709c2 0x2fdc5b287d901e2))))) (q (q (q (q (w 0x20fc3548529099a 0x36c67f84a90dd6 0x3401b83210632 0x10c017892f006a) (w 0x3c2fb40478006 0x41c23e8101168e 0x154031815b0fb2 0xadc09980510d4a)) (q (w 0x11c45986091246 0x1c4928043125e 0xd401b831901b6 0x240c001802f001a) (w 0x33ec2f7400d805e 0x3c1558d6a801f 0x3e42db81ed107a 0x34003891707ce))) (q (q (w 0x135201ac0030962 0xcb400740378c12 0x24841998d6b103a 0x131401b88b1006a) (w 0x3401781ab01f2 0x73c46440358006 0xc18c800b006a 0x36c0f6800e8017)) (q (w 0x135c02284d8806b 0x20cc381851500a6 0x116418c8007007a 0xc01a802f0356) (w 0x2b8a01bc00d01f2 0x15241e6858900c6 0x208c41087c507ce 0x2bc22f85ad004a)))) (q (q (q (w 0x188c01b8a350c12 0x116418c80070c8a 0xc25880f9001a 0x3c4c588b6804b) (w 0x36c22c832d09da 0x23041998812801f 0xf4381800f006a 0x18c0ec400f800e)) (q (w 0x117c1f385490b12 0x251449d88ff0fc6 0x3c30480af0076 0x1c25880f9004a) (w 0x3e00680030632 0xc6c19582130045 0x2a04523873d079e 0x3194693872310a2))) (q (q (w 0x46406d845907ce 0x231c23f82c30496 0xc00388cf1186 0x8e00688a911a2) (w 0xf3c06686770391 0x2a0439e86f50dd6 0x349c2b280e90e46 0x92c08c80db07ce)) (q (w 0x8c463847f0586 0x233c461800d1152 0x3c4688003000e 0x1c2c67b40238016) (w 0x1624397873507ce 0x28dc56d88c70a92 0x8c1728609119a 0x1c00788c3119e))))))) (q (q (q (q (q (q (w 0x2c06d847f0006 0x84c150400b801a 0xea43698d75154e 0x1c0435186e30ee6) (w 0x6c6c08a550de6 0xb0c05483e70232 0x6e0178186801f 0x1c04371825b0751)) (q (w 0x6432d402394aa 0x3c011835906c6 0x32422286790dba 0xb0c054815701ae) (w 0xf9c48c83210232 0x17d42ea8226801f 0x34fc23e81010782 0x20f43eb80198a52))) (q (q (w 0x248400781df03d2 0x245c03d8663103a 0xc6400d80910056 0xc003804b0016) (w 0x2402007c00d0232 0x22c2007c00f0056 0x1352007c00f0056 0xbc00786090c16)) (q (w 0x1474006400f8006 0x22d200dc00f0016 0x1cbc04d870b0b12 0x25c14d80390c02) (w 0xe840ca84ed14d2 0x12c22c81b10912 0x22d40f980308047 0x30cc05a83ed000a)))) (q (q (q (w 0x1f340c1846b00c6 0x104c04688030a86 0x9629480db0912 0x138427a80c10059) (w 0x3c40118813004a 0x36c2948bf716ca 0x41c19d84590642 0xc6401783e719b2)) (q (w 0x230445b80db08fe 0x2c0078007010e 0x22bc001801b001a 0x34005800f010e) (w 0x20cc00c87cc8047 0x7940ef81e91026 0x6c04388c10046 0x2c0018319001a))) (q (q (w 0x191c05c4019801e 0x1a9428782c709d2 0x1fa403a8a8919b2 0x1c2c397402383d6) (w 0x1524134858900a2 0x116447e89451276 0x30a4352402581b6 0x36c421893103d6)) (q (w 0x115a016c4590642 0xbf442082110266 0xc622c81070226 0x2b5401683e719b2) (w 0x36c23f8007004a 0x79c011402585ca 0x24144888ad51076 0x6c01289071212))))) (q (q (q (q (w 0x36c23f8155000e 0x3400784590642 0xc00c86090016 0x162438c8a608047) (w 0x23fc1f3813301d2 0x9622c89451276 0xb401880e91081 0x77c003802515aa)) (q (w 0x8c0ef801b110a 0x3400780190c12 0x62a005c00b0006 0xac004400d8362) (w 0xa004c00b0006 0xf4165400f8c12 0xaec17d401985ca 0x3a408380190fde))) (q (q (w 0x1fc407c800f0ffa 0x1ffc18c80090332 0xc003802f0492 0x10403f40198016) (w 0x74461a895d14ce 0x2d9408681830782 0x34fc5fb8391044e 0x31418e8529109e)) (q (w 0x147401382cb1012 0x41c00c83190362 0x66400787fd01d2 0x1c01782490ffe) (w 0x6e004800b0006 0x25845c680e31499 0x52455387711366 0x6c3f782fd0422)))) (q (q (q (w 0x15240748589020e 0xc8400787fd079a 0x1c12487ff0032 0x664004847f08b2) (w 0x1fdc001802f0016 0x400182490016 0x1e29480668007 0x19ba004c00304e5)) (q (w 0x5ec465400b8006 0xfa2007c0030ff6 0x448e40198baa 0x8e00181f08037) (w 0x7e2012c00301e9 0xc21f40278006 0xb600182088057 0xab2017c0030431))) (q (q (w 0xc15c40318006 0xde00180e4806b 0xc0201cc0030515 0xc19c403b8006) (w 0x1060018836807b 0x3b2021c003069d 0xc16a40458006 0x13e00180fa808f)) (q (w 0x5ea028c003067d 0xc21040538006 0x86001802080af 0xca02ec00308dd) (w 0xc00840338006 0x4602780708007 0x2012027c375080d 0x114008405f81ee)))))) (q (q (q (q (q (w 0x11612e82a08023 0x1242033c001126d 0x1e2c0e54047808e 0x181c024406982da) (w 0x17c33180430982 0x2352021c0010332 0x402f805306da 0xc2007c043001e)) (q (w 0x10e33180318002 0x24741a884ed009d 0x11c42488270126 0x2172024c15500a2) (w 0x2352027c9b310aa 0x400780430092 0xf345c5400f8062 0x3e07b800e8093))) (q (q (w 0x24741a884ed0091 0x2352024c82702aa 0x445e86630016 0x2e07b800f0062) (w 0x2c000802b1255 0x13b41e68aba8017 0x209c0aa891d06a2 0x23540298804801f)) (q (w 0x12742348053017a 0xd442768c908063 0xc4000891d1092 0x14c02380510942) (w 0xbc0068469086e 0xac021800b093a 0x4dc01281b68017 0x9a006c03b00d2)))) (q (q (q (w 0x19a012c6930d7e 0xb44a940278012 0x130400640318002 0x3600088051256) (w 0x11b44b081ef009d 0x25c446e86a5042a 0xf342c480630da6 0x30e201dc1df0222)) (q (w 0x19ec56485d50736 0x11f40808b9f1a7e 0xe840dc803b0fbe 0x14844a3862d004e) (w 0x344958031117a 0x2554017801b121a 0xee00580090002 0x142469f8019044d))) (q (q (w 0x24ac290803b1092 0x66005800112aa 0x328c020810b0d7d 0xd4408484ed00c2) (w 0x6441380290092 0x1624017801b079a 0x44a388bd121a 0x1524025800d02aa)) (q (w 0x2432006c0270062 0x32f4001401981d2 0x41c09088490a52 0x9c02c801b01d2) (w 0x201445e8955001a 0xe0058001121a 0x84c00b85b10049 0x2a9c2048d1f06ca))))) (q (q (q (q (w 0x27f4313871b0ed2 0x13b4247872f0e6a 0xbc00d847f079a 0x16241f38003104e) (w 0x9c0188549121a 0x445e8947001a 0x2e7c28580b68007 0x5e0ca84ff006e)) (q (w 0x31c1d486df0089 0x1f7c00b8827064e 0x1d8c00a86d302b6 0xd8c52a87010d46) (w 0xc42a4804b03be 0x464074801b07de 0xc1f380650426 0x9c4868589001a))) (q (q (w 0x114a00ac001117a 0x5e00581e900c6 0x5544aa80070051 0x15413640078016) (w 0x4042098453150e 0x5c3ef800708fa 0x3a400d80151092 0x22f40018119121a)) (q (w 0xc4006800112aa 0xe005804b004e 0xc4aa85a31009 0x292003c00b0002) (w 0x2c4aa805d00ae 0x4401a8022801b 0x3c410781a88023 0x5142d685211a7a)))) (q (q (q (w 0x1c45a3890d0b12 0x5541a88937158a 0x444138327000e 0xb44a9804d001a) (w 0xbc00d873b06a6 0x158c001800112aa 0xfa00ac0090016 0x2541f2810f00b6)) (q (w 0x1b0436a86970cda 0x1040b981750d7e 0x1adc3b480cb0346 0x1ce439787350b5e) (w 0x16241e68b87028a 0x2d1c1088259121a 0x23d44a3802105fa 0x2ff442489370a92))) (q (q (w 0xc9c003815506a2 0x34008882709da 0xd4c0168953009a 0x2554017801b0e76) (w 0x5400980030002 0x10200bc0090016 0x1adc3b481a3072a 0x3c39c873500b6)) (q (w 0x24342c483cd170e 0x540098017020e 0x209c1a8832709da 0x1c0aa800d0022) (w 0x134424802d12a6 0x23d4010835317fa 0xbc00d873b0a92 0x449b800312aa))))))))) (q (q (q (q (w 0x2932003c0090016 0x13b44868aa715ba 0x84402e803d104e 0x24dc3fa82fd168e) (w 0x6c23f84590e76 0x240058955005e 0xbf44fe8c78801b 0x3a452681070e5e)) (q (w 0xd441384ed121a 0x24dc402800d0066 0x1c23f84590e76 0x44aa802f0036) (w 0x36004800b0006 0x7442481130031 0xbc00d800d126e 0x1c001800112aa))) (q (q (w 0x7a007c0090016 0x24342c483e7079a 0x25c39787350e36 0x1402b8011104e) (w 0x6c003800d001e 0x25542a4873b005e 0xb9400088f5126e 0xe004800b0006)) (q (w 0x2554001874f1281 0x1600580011256 0xfd42e7884f0e99 0x29dc00189551282) (w 0x4002849d005e 0xe015800b0012 0x16005800112a9 0xc000803911a9)))) (w 0x2b000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h80 h81 h92 h100 h112 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3934,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,Z1828,(R u57 Z2927 57)⟩,⟨⟨Z287,(R Z4027 u20 20),Z287,Z287⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z3337⟩,⟨⟨Z507,(R Z4103 u100 100),Z507,Z507⟩,Z1447,(R u112 Z2369 112),Z3614⟩,⟨Z647,Z1584,(R (R Z2644 u113 113) u123 123),Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,(R u101 Z1895 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z349 u69 69),Z4045,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1205 u20 20) u56 56),(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,Z1513,(R u112 Z2414 112),Z3663⟩,⟨Z692,Z1606,(R u37 (R u21 Z2710 21) 37),Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1041 u92 92),(R u101 Z1934 101),(R Z3183 u58 58)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1228 120),(R u112 Z2256 112),Z3491⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,Z1539,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3721⟩,⟨Z737,(R u37 (R u1 Z1678 1) 37),(R u120 Z2795 120),Z3888⟩⟩,⟨⟨⟨Z156,Z4001,Z156,Z156⟩,(R u21 Z1082 21),(R u101 Z1995 101),(R u64 Z3265 64)⟩,⟨⟨Z479,Z4082,Z479,Z479⟩,(R u122 Z1333 122),Z2329,Z3559⟩,⟨(R (R Z591 u28 28) u44 44),Z1558,(R Z2590 u113 113),Z3774⟩,⟨Z785,Z1765,(R u120 Z2889 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R Z1842 u44 44),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z291,(R Z4032 u20 20),Z291,Z291⟩,(R u85 Z1156 85),Z2117,Z3351⟩,⟨⟨Z513,(R Z4108 u100 100),Z513,Z513⟩,(R u21 Z1461 21),Z2380,Z3632⟩,⟨Z660,Z1588,Z2650,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57)⟩,⟨⟨Z365,Z4050,Z365,Z365⟩,Z1216,(R Z2196 u59 59),Z3437⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,Z1517,(R u112 Z2418 112),Z3670⟩,⟨Z703,(R Z1627 u28 28),(R u101 (R u85 Z2736 85) 101),Z3871⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1053 21),(R u101 Z1940 101),(R u64 Z3214 64)⟩,⟨⟨Z462,Z4068,Z462,Z462⟩,(R u57 Z1248 57),(R u112 Z2268 112),Z3501⟩,⟨⟨Z559,Z4157,Z559,Z559⟩,Z1543,(R u57 Z2490 57),Z3745⟩,⟨Z750,Z1723,Z2824,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z173,Z4011,Z173,Z173⟩,(R u85 Z1103 85),Z2009,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z488,Z4088,Z488,Z488⟩,Z1358,Z2346,Z3568⟩,⟨(R (R Z612 u80 80) u92 92),Z1562,Z2607,Z3780⟩,⟨Z794,Z1774,(R u120 Z2897 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3944,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z936,(R u37 Z1875 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z305,Z4036,Z305,Z305⟩,(R u85 Z1167 85),(R Z2139 u44 44),Z3375⟩,⟨⟨Z518,(R Z4113 u100 100),Z518,Z518⟩,(R u85 Z1487 85),Z2399,Z3644⟩,⟨(R Z669 u69 69),Z1595,Z2677,Z3840⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,Z1022,(R u37 Z1908 37),(R u64 Z3161 64)⟩,⟨⟨(R Z404 u80 80),Z4054,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1220,Z2214,Z3449⟩,⟨⟨Z544,Z4141,Z544,Z544⟩,Z1524,Z2425,Z3708⟩,⟨(R Z719 u80 80),(R (R (R Z1655 u80 80) u92 92) u128 128),Z2771,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R u64 Z3221 64)⟩,⟨⟨Z470,Z4073,Z470,Z470⟩,Z1293,(R u37 Z2284 37),Z3517⟩,⟨⟨Z563,Z4161,Z563,Z563⟩,Z1548,Z2548,Z3754⟩,⟨(R Z772 u80 80),Z1728,(R u120 Z2838 120),Z3904⟩⟩,⟨⟨⟨Z184,(R Z4018 u20 20),Z184,Z184⟩,(R u85 Z1107 85),(R u120 (R u112 Z2045 112) 120),Z3319⟩,⟨⟨Z497,Z4092,Z497,Z497⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2356 112),Z3574⟩,⟨Z618,Z1570,(R Z2618 u59 59),Z3786⟩,⟨(R u21 (R u1 Z849 1) 21),Z1788,(R u120 Z2908 120),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z959 u20 20),(R u101 Z1890 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,(R u85 Z1171 85),(R (R Z2143 u44 44) u58 58),Z3412⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1506,(R u112 Z2409 112),Z3653⟩,⟨Z678,Z1599,(R u120 Z2684 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3968,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1037 u92 92),(R u37 Z1915 37),(R u64 Z3172 64)⟩,⟨⟨(R u1 Z414 1),Z4059,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1224 120),(R (R Z2220 u105 105) u123 123),Z3463⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,Z1532,(R u112 Z2466 112),Z3715⟩,⟨Z724,Z1659,(R u120 Z2791 120),Z3881⟩⟩,⟨⟨⟨Z148,Z3990,Z148,Z148⟩,Z1076,(R u37 Z1972 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z474,Z4078,Z474,Z474⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3524⟩,⟨(R Z587 u44 44),Z1553,(R Z2562 u58 58),Z3763⟩,⟨Z779,Z1735,Z2849,Z3908⟩⟩,⟨⟨⟨Z247,(R (R Z4022 u20 20) u100 100),Z247,Z247⟩,(R u85 Z1111 85),(R u112 Z2052 112),Z3325⟩,⟨⟨Z501,Z4099,Z501,Z501⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2365,Z3598⟩,⟨(R Z642 u5 5),Z1577,Z2639,Z3810⟩,⟨(R Z904 u20 20),(R Z1813 u100 100),(R u57 Z2923 57),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z923,Z1834,(R u57 Z2928 57)⟩,⟨⟨Z288,(R Z4028 u20 20),Z288,Z288⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z3339⟩,⟨⟨Z508,(R Z4104 u100 100),Z508,Z508⟩,(R u21 Z1449 21),(R u112 Z2370 112),Z3618⟩,⟨Z648,Z1585,(R Z2645 u123 123),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,(R u101 Z1896 101),(R u57 Z3106 57)⟩,⟨⟨(R Z352 u69 69),Z4047,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1213,(R (R Z2193 u44 44) u59 59),Z3432⟩,⟨⟨Z532,Z4125,Z532,Z532⟩,Z1514,(R u112 Z2415 112),Z3665⟩,⟨Z694,Z1609,(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1049 21),(R u101 Z1936 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4065,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u57 Z1239 57),Z2259,Z3495⟩,⟨⟨Z556,Z4152,Z556,Z556⟩,Z1540,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3722⟩,⟨Z745,(R u101 (R u65 Z1692 65) 101),Z2804,Z3895⟩⟩,⟨⟨⟨Z159,Z4003,Z159,Z159⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u64 Z3268 64)⟩,⟨⟨Z480,Z4083,Z480,Z480⟩,(R (R Z1335 u89 89) u92 92),Z2335,Z3563⟩,⟨Z593,Z1559,Z2594,Z3775⟩,⟨Z788,Z1770,(R u120 Z2891 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,(R Z1843 u44 44),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z293,(R Z4033 u20 20),Z293,Z293⟩,(R u85 Z1157 85),Z2122,Z3352⟩,⟨⟨Z515,(R Z4109 u100 100),Z515,Z515⟩,(R u21 Z1462 21),Z2382,Z3635⟩,⟨(R Z665 u69 69),Z1589,Z2655,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3960,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u81 81),Z1905,Z3129⟩,⟨⟨(R Z400 u80 80),Z4051,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u120 Z1217 120),Z2201,Z3439⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,Z1518,Z2420,Z3679⟩,⟨Z704,Z1634,(R u101 (R u85 Z2742 85) 101),Z3872⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3979,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1057 21),(R u101 Z1941 101),(R u64 Z3215 64)⟩,⟨⟨Z463,Z4069,Z463,Z463⟩,(R u57 Z1251 57),(R Z2273 u100 100),Z3503⟩,⟨⟨Z560,Z4158,Z560,Z560⟩,Z1545,Z2511,Z3746⟩,⟨Z761,Z1724,(R Z2829 u56 56),Z3901⟩⟩,⟨⟨⟨Z175,Z4013,Z175,Z175⟩,(R u85 Z1104 85),Z2011,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨Z489,Z4089,Z489,Z489⟩,(R (R Z1363 u28 28) u59 59),Z2347,Z3569⟩,⟨(R (R Z614 u80 80) u92 92),Z1563,Z2610,Z3782⟩,⟨(R u21 (R u1 Z836 1) 21),Z1775,(R u120 Z2901 120),(R Z3922 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,Z954,(R u37 Z1879 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z308,Z4037,Z308,Z308⟩,(R u85 Z1168 85),(R (R Z2140 u44 44) u58 58),Z3403⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R (R Z1496 u89 89) u125 125),Z2400,Z3645⟩,⟨(R Z670 u69 69),Z1596,(R u120 Z2678 120),Z3841⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3965,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1025,(R u37 Z1910 37),(R u64 Z3162 64)⟩,⟨⟨(R Z405 u80 80),Z4055,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u120 Z1221 120),(R (R Z2217 u105 105) u123 123),Z3454⟩,⟨⟨Z545,Z4142,Z545,Z545⟩,Z1527,Z2427,Z3710⟩,⟨(R Z720 u80 80),(R (R Z1656 u80 80) u128 128),(R Z2776 u56 56),Z3878⟩⟩,⟨⟨⟨Z139,Z3985,Z139,Z139⟩,(R u85 Z1064 85),(R u37 Z1960 37),(R Z3237 u59 59)⟩,⟨⟨Z471,Z4074,Z471,Z471⟩,Z1296,(R u37 Z2285 37),Z3519⟩,⟨⟨Z564,Z4165,Z564,Z564⟩,Z1549,Z2551,Z3755⟩,⟨(R Z773 u80 80),Z1729,(R u120 Z2839 120),Z3905⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4019 u20 20),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1108 85),(R u112 Z2046 112),Z3321⟩,⟨⟨Z498,Z4093,Z498,Z498⟩,(R Z1367 u59 59),(R u112 Z2358 112),Z3577⟩,⟨Z619,Z1571,(R Z2619 u59 59),Z3789⟩,⟨Z883,Z1808,(R (R u120 Z2909 120) u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3949 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z967,(R u101 Z1891 101),(R u122 Z2998 122)⟩,⟨⟨Z335,Z4042,Z335,Z335⟩,Z1182,(R Z2165 u105 105),Z3413⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,Z1507,(R u112 Z2411 112),Z3656⟩,⟨Z681,Z1600,(R u120 Z2686 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3969 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,Z1931,(R u64 Z3173 64)⟩,⟨⟨Z429,Z4060,Z429,Z429⟩,Z1225,(R (R Z2222 u105 105) u123 123),Z3465⟩,⟨⟨Z550,Z4147,Z550,Z550⟩,Z1536,(R u112 Z2472 112),Z3716⟩,⟨Z725,(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z3885⟩⟩,⟨⟨⟨Z150,(R Z3993 u100 100),Z150,Z150⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z475,(R Z4079 u100 100),Z475,Z475⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),Z3525⟩,⟨(R (R Z588 u28 28) u44 44),Z1554,(R Z2563 u58 58),Z3765⟩,⟨Z780,(R Z1760 u100 100),Z2850,Z3911⟩⟩,⟨⟨⟨Z262,(R Z4023 u20 20),Z262,Z262⟩,(R u85 Z1112 85),(R u120 Z2053 120),Z3327⟩,⟨⟨Z502,Z4100,Z502,Z502⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u112 Z2366 112),Z3602⟩,⟨(R Z643 u5 5),Z1580,(R (R Z2641 u113 113) u123 123),Z3811⟩,⟨(R Z906 u20 20),(R Z1814 u100 100),(R u57 Z2924 57),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3937,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,(R Z1839 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z289,(R Z4029 u20 20),Z289,Z289⟩,(R u21 Z1144 21),(R u57 Z2076 57),Z3340⟩,⟨⟨Z510,(R Z4106 u100 100),Z510,Z510⟩,(R u21 Z1452 21),(R u112 Z2371 112),Z3619⟩,⟨Z651,Z1586,Z2647,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,(R u101 Z1898 101),(R u57 Z3111 57)⟩,⟨⟨Z354,Z4048,Z354,Z354⟩,Z1214,(R (R Z2194 u44 44) u59 59),Z3433⟩,⟨⟨Z533,Z4126,Z533,Z533⟩,Z1515,(R u112 Z2416 112),Z3666⟩,⟨Z696,(R u64 Z1616 64),(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3975,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),(R u101 Z1938 101),Z3211⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,(R u57 Z1242 57),(R u112 Z2261 112),Z3498⟩,⟨⟨Z557,Z4153,Z557,Z557⟩,Z1541,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3724⟩,⟨Z747,(R u101 (R u65 Z1698 65) 101),Z2806,Z3896⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4005,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R u64 Z3271 64)⟩,⟨⟨Z484,Z4084,Z484,Z484⟩,Z1341,Z2336,Z3564⟩,⟨Z600,Z1560,Z2595,Z3776⟩,⟨Z789,Z1771,(R u120 Z2892 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z932 u81 81),(R Z1844 u44 44),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z296 u69 69),Z4034,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),Z2135,Z3353⟩,⟨⟨Z516,(R Z4111 u100 100),Z516,Z516⟩,(R u85 Z1475 85),Z2394,Z3637⟩,⟨(R Z666 u69 69),Z1591,Z2661,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3961,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1016,(R u37 Z1906 37),Z3158⟩,⟨⟨(R Z401 u80 80),Z4052,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u120 Z1218 120),Z2203,Z3445⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,Z1519,Z2421,Z3689⟩,⟨Z707,(R (R Z1653 u80 80) u92 92),Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R u64 Z3219 64)⟩,⟨⟨Z466,Z4071,Z466,Z466⟩,Z1256,Z2276,Z3505⟩,⟨⟨Z561,Z4159,Z561,Z561⟩,Z1546,Z2541,Z3749⟩,⟨Z762,Z1726,(R Z2830 u56 56),Z3902⟩⟩,⟨⟨⟨Z178,Z4015,Z178,Z178⟩,(R u85 Z1105 85),Z2018,Z3317⟩,⟨⟨Z491,Z4090,Z491,Z491⟩,(R (R Z1364 u28 28) u59 59),Z2348,Z3570⟩,⟨(R (R Z616 u80 80) u92 92),Z1565,(R Z2615 u59 59),Z3783⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,(R (R u120 Z2906 120) u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3946,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z320,(R Z4038 u100 100),Z320,Z320⟩,(R u85 Z1169 85),(R (R Z2141 u44 44) u58 58),Z3408⟩,⟨⟨Z520,Z4116,Z520,Z520⟩,Z1500,Z2401,Z3651⟩,⟨Z671,Z1597,(R u120 Z2680 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3966,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R u37 Z1911 37),Z3166⟩,⟨⟨(R u1 Z408 1),Z4057,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,(R Z2218 u105 105),Z3456⟩,⟨⟨Z546,Z4143,Z546,Z546⟩,Z1529,Z2428,Z3712⟩,⟨(R Z721 u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z2777 u56 56),Z3879⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,(R u85 Z1066 85),(R u37 Z1961 37),Z3257⟩,⟨⟨Z472,Z4076,Z472,Z472⟩,Z1305,(R u37 Z2287 37),Z3521⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,Z1551,Z2557,Z3756⟩,⟨(R Z775 u80 80),Z1730,(R u120 Z2840 120),(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4020 u20 20),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1109 85),(R u120 Z2047 120),Z3322⟩,⟨⟨Z499,Z4097,Z499,Z499⟩,Z1384,(R u112 Z2359 112),Z3578⟩,⟨Z621,Z1572,Z2626,Z3791⟩,⟨Z901,Z1811,(R (R u120 Z2910 120) u128 128),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u101 Z1892 101),Z3052⟩,⟨⟨Z344,Z4043,Z344,Z344⟩,Z1190,Z2170,Z3417⟩,⟨⟨Z528,Z4121,Z528,Z528⟩,Z1511,(R u112 Z2412 112),Z3658⟩,⟨Z684,Z1603,(R u120 Z2691 120),Z3862⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u92 92),(R u101 Z1932 101),(R u64 Z3174 64)⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1226 120),(R u112 Z2250 112),Z3467⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,Z1537,(R (R u112 Z2482 112) u128 128),Z3718⟩,⟨Z727,(R u37 (R u1 Z1672 1) 37),(R u120 Z2793 120),Z3886⟩⟩,⟨⟨⟨Z152,Z3995,Z152,Z152⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z477,(R Z4080 u100 100),Z477,Z477⟩,(R Z1313 u58 58),(R u101 Z2317 101),Z3546⟩,⟨(R (R Z589 u28 28) u44 44),Z1556,(R Z2565 u58 58),Z3769⟩,⟨Z782,(R Z1761 u100 100),Z2858,Z3913⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4024 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,(R u120 (R u112 Z2057 112) 120),Z3328⟩,⟨⟨Z503,Z4101,Z503,Z503⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u112 Z2367 112),Z3610⟩,⟨(R Z644 u5 5),Z1582,(R (R Z2642 u113 113) u123 123),Z3816⟩,⟨Z920,(R Z1815 u100 100),(R u57 Z2925 57),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,Z925,(R Z1840 u44 44),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z290,(R Z4031 u20 20),Z290,Z290⟩,(R u21 Z1145 21),(R u57 Z2080 57),Z3341⟩,⟨⟨Z512,(R Z4107 u100 100),Z512,Z512⟩,(R u21 Z1456 21),Z2375,Z3620⟩,⟨Z654,Z1587,Z2649,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3958,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z983 u81 81),(R u101 Z1901 101),(R u57 Z3112 57)⟩,⟨⟨Z359,Z4049,Z359,Z359⟩,(R u120 Z1215 120),(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨⟨Z534,Z4127,Z534,Z534⟩,Z1516,(R u112 Z2417 112),Z3668⟩,⟨Z697,(R u64 Z1622 64),(R u37 (R u21 Z2720 21) 37),Z3870⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),(R u101 Z1939 101),(R u64 Z3213 64)⟩,⟨⟨Z460,(R Z4067 u100 100),Z460,Z460⟩,(R u57 Z1245 57),(R u112 Z2262 112),Z3500⟩,⟨⟨Z558,Z4156,Z558,Z558⟩,Z1542,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3742⟩,⟨Z749,Z1712,Z2823,Z3897⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4006,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1086 21),(R u101 Z2000 101),(R u64 Z3277 64)⟩,⟨⟨Z486,Z4087,Z486,Z486⟩,Z1352,Z2339,Z3566⟩,⟨Z606,Z1561,Z2604,Z3778⟩,⟨Z791,Z1773,(R u120 Z2895 120),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3943 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z934 u81 81),(R u37 Z1873 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z300,Z4035,Z300,Z300⟩,(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z3359⟩,⟨⟨Z517,(R Z4112 u100 100),Z517,Z517⟩,(R u85 Z1481 85),Z2395,Z3641⟩,⟨(R Z668 u69 69),Z1592,(R u120 Z2674 120),Z3835⟩⟩,⟨⟨⟨Z87,(R Z3963 u20 20),Z87,Z87⟩,Z1018,(R u37 Z1907 37),(R u64 Z3160 64)⟩,⟨⟨(R Z403 u80 80),(R Z4053 u100 100),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1219,Z2205,Z3446⟩,⟨⟨Z543,Z4132,Z543,Z543⟩,Z1521,Z2424,Z3707⟩,⟨(R Z718 u80 80),(R (R Z1654 u92 92) u128 128),Z2770,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3981 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),Z1958,(R u64 Z3220 64)⟩,⟨⟨Z469,Z4072,Z469,Z469⟩,Z1288,(R u37 Z2278 37),Z3506⟩,⟨⟨Z562,Z4160,Z562,Z562⟩,Z1547,Z2545,Z3752⟩,⟨Z766,Z1727,(R u120 Z2837 120),Z3903⟩⟩,⟨⟨⟨Z181,(R Z4017 u20 20),Z181,Z181⟩,(R u85 Z1106 85),(R (R Z2035 u48 48) u56 56),Z3318⟩,⟨⟨Z496,Z4091,Z496,Z496⟩,(R (R Z1365 u28 28) u59 59),(R Z2353 u48 48),Z3572⟩,⟨(R (R Z617 u80 80) u92 92),Z1566,(R Z2616 u59 59),Z3784⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,(R (R u120 Z2907 120) u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z957 u20 20),(R u101 Z1889 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z331,Z4039,Z331,Z331⟩,(R u85 Z1170 85),(R Z2142 u58 58),Z3410⟩,⟨⟨Z521,Z4117,Z521,Z521⟩,Z1501,(R Z2406 u48 48),Z3652⟩,⟨Z675,Z1598,Z2682,Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1036 u92 92),(R u37 Z1913 37),Z3168⟩,⟨⟨(R u1 Z411 1),Z4058,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1223 120),(R (R Z2219 u105 105) u123 123),Z3458⟩,⟨⟨Z547,Z4145,Z547,Z547⟩,Z1530,(R u112 Z2462 112),Z3713⟩,⟨(R Z723 u80 80),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2790 120),Z3880⟩⟩,⟨⟨⟨Z146,Z3989,Z146,Z146⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1969 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z473,Z4077,Z473,Z473⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2290 37),Z3522⟩,⟨⟨Z570,Z4167,Z570,Z570⟩,Z1552,Z2560,Z3757⟩,⟨Z778,Z1732,(R u120 Z2841 120),Z3907⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4021 u20 20),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1110 85),(R u120 (R u112 Z2051 112) 120),Z3323⟩,⟨⟨Z500,Z4098,Z500,Z500⟩,(R (R Z1388 u89 89) u92 92),Z2362,Z3579⟩,⟨Z622,Z1573,Z2630,Z3792⟩,⟨Z903,(R Z1812 u100 100),(R (R u120 Z2911 120) u128 128),(R Z3928 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 Z1894 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z347 u69 69),Z4044,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1196,Z2188,Z3424⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,Z1512,(R u112 Z2413 112),Z3661⟩,⟨Z687,Z1605,Z2700,Z3863⟩⟩,⟨⟨⟨Z113,Z3971,Z113,Z113⟩,(R Z1040 u92 92),(R u101 Z1933 101),Z3178⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1227 120),(R u112 Z2255 112),Z3488⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,Z1538,(R u112 (R Z2483 u80 80) 112),Z3719⟩,⟨Z734,(R u37 (R u1 Z1677 1) 37),(R u120 Z2794 120),Z3887⟩⟩,⟨⟨⟨Z154,Z3997,Z154,Z154⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z478,Z4081,Z478,Z478⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2325 u105 105) u125 125),Z3550⟩,⟨(R (R Z590 u28 28) u44 44),Z1557,(R Z2567 u58 58),Z3773⟩,⟨Z783,(R Z1762 u100 100),(R u120 Z2888 120),Z3915⟩⟩,⟨⟨⟨Z284,(R Z4026 u20 20),Z284,Z284⟩,Z1129,(R u57 Z2067 57),Z3331⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,(R (R Z1393 u89 89) u123 123),(R u112 Z2368 112),Z3613⟩,⟨Z645,Z1583,(R Z2643 u113 113),Z3818⟩,⟨Z921,Z1822,(R u57 Z2926 57),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
