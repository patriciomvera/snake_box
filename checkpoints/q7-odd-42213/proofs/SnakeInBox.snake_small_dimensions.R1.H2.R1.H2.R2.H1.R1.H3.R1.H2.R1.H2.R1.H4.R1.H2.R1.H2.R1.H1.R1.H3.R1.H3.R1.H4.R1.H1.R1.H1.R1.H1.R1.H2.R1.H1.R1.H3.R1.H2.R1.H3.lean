import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2539748 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17047576702) (lf 286725) (lf 286725)) (lf 1368227) (lf 7449862223) (lf 3440961)) (node (lf 83572548509828) (lf 35737416622121) (lf 53332690034775) (lf 3383707)) (node (lf 47830433718291) (lf 106115557187765) (lf 16980484301) (lf 123155906297886)) (node (lf 103914654638229) (lf 7121298999747529801888) (lf 141304224555201) (lf 117659958689846))) (node (node (lf 1409392645) (lf 95668720124038) (lf 53331750363153) (lf 3195211)) (node (lf 96217938911367) (lf 12282388627) (lf 123710025162959) (lf 9664512016)) (node (lf 118208171548823) (lf 9298023808194401697964) (lf 2105553) (lf 1597603)) (node (lf 8191210140627843072142) (lf 1679557) (lf 3547567) (lf 139650862661696))) (node (node (lf 2617434119) (lf 4094042157) (lf 1720516) (lf 3375457)) (node (lf 10134659219) (lf 1396149973036613654) (lf 1843297) (lf 123155503644696)) (node (lf 10330320810210796666888) (lf 69823216607263) (lf 16980599003) (lf 17046986878)) (node (lf 53328528777233) (lf 44535120453641) (lf 3293467) (lf 17047249022))) (node (node (lf 40133852209159) (lf 4228259887) (lf 122060220711062) (lf 3342703)) (node (lf 10537312403) (lf 1531963) (lf 129757540286628) (lf 117658213859356)) (node (lf 1269787) (lf 140200551768223) (lf 210015244632158) (lf 105565196386356)) (node (lf 88521223381137) (lf 6241787981) (lf 3162411) (lf 15033221216)))) (node (node (node (lf 1204357) (lf 29140078370853) (lf 14027448463) (lf 3547567)) (node (lf 112710479126669) (lf 11215841098488869093392) (lf 69825498701911) (lf 83572547584016)) (node (lf 30238247673863) (lf 139100906021021) (lf 15906480301) (lf 138549069316126)) (node (lf 846764701413179532) (lf 9445602264933327044768) (lf 3187075) (lf 12214796342))) (node (node (lf 4630814725) (lf 1333091880732491784) (lf 123709085573265) (lf 3342667)) (node (lf 82209907356971112272592904) (lf 103916265447573) (lf 123710025097375) (lf 85772107743256)) (node (lf 100615985488019) (lf 35738356244511) (lf 2056403) (lf 14362632278)) (node (lf 35736342749213) (lf 47834058006599) (lf 3457297) (lf 14362894422))) (node (node (lf 10134560903) (lf 11879686309) (lf 1605780) (lf 3539297)) (node (lf 7748434236364146507923) (lf 855785096552530070) (lf 1585320401457348640) (lf 10201530392)) (node (lf 1261025489527668744) (lf 106115691372719) (lf 9372081034554964132026) (lf 548904)) (node (lf 53330676293657) (lf 1477224663142137864) (lf 3490079) (lf 876616))) (node (node (lf 40133852209157) (lf 7449600047) (lf 14967070931) (lf 3375481)) (node (lf 10537345173) (lf 12819325083) (lf 196819494158374) (lf 138548935098396)) (node (lf 102815008792731) (lf 35738356260897) (lf 1153061709118554334) (lf 117659824472116)) (node (lf 123705863938193) (lf 7315628109) (lf 3440941) (lf 138553498501216)))) (node (node (node (lf 1335431) (lf 12148056197) (lf 16040845519) (lf 3342661)) (node (lf 918828892453707908) (lf 11879702673) (lf 69825498701855) (lf 9664004112)) (node (lf 47832446984199) (lf 106115557073053) (lf 69826438094895) (lf 12080021539)) (node (lf 86441664369572614550798350) (lf 581699) (lf 3260675) (lf 13087801408))) (node (node (lf 13221568645) (lf 1433773) (lf 14027432081) (lf 3473751)) (node (lf 7674566190327676371080) (lf 846777897163571348) (lf 140202699612319) (lf 10200875032)) (node (lf 118208171532423) (lf 69823350956087) (lf 1728691) (lf 1925155)) (node (lf 53328528793625) (lf 56629748359175) (lf 3277079) (lf 1597542))) (node (node (lf 11208351879) (lf 12684992677) (lf 188022797295638) (lf 3506535)) (node (lf 15944596496389) (lf 106115288719541) (lf 123709957996704) (lf 10940022812)) (node (lf 101715631349909) (lf 140200686117039) (lf 139105067180221) (lf 15033172008)) (node (lf 106113677910173) (lf 1695949) (lf 3326245) (lf 17046683720))) (node (node (lf 40134926016521) (lf 16040468655) (lf 68725987057755) (lf 3506553)) (node (lf 99516339626117) (lf 35738222026781) (lf 909419) (lf 10603528222)) (node (lf 981886983818403986) (lf 1441187619047702560) (lf 1148555359906676926) (lf 15772057652)) (node (lf 123708011454617) (lf 13758931085) (lf 3522869) (lf 983142)))) (node (node (node (lf 873787397950718084) (lf 56628540153895) (lf 53331750412361) (lf 3457353)) (node (lf 113809185431687) (lf 12282405043) (lf 105785658223678075989245982) (lf 13087408144)) (node (lf 100615582834835) (lf 139100905971885) (lf 17114718383) (lf 12885426211)) (node (lf 7010483411371519295630) (lf 1859779) (lf 3350935) (lf 12885737536))) (node (node (lf 13221666949) (lf 1532067) (lf 1728659) (lf 3293533)) (node (lf 7674638256168252833928) (lf 1499191) (lf 140202699514015) (lf 10201096216)) (node (lf 7895918115861830975622) (lf 69823216705591) (lf 1024053) (lf 1335416)) (node (lf 18143888220177) (lf 118211393151111) (lf 3424537) (lf 1597560))) (node (node (lf 13356032135) (lf 15906218125) (lf 122609976631447) (lf 3211631)) (node (lf 10182836931262867980292) (lf 105565532897460) (lf 140752589553824) (lf 105563585773596)) (node (lf 828750302635278484) (lf 140200551866527) (lf 139105000063164) (lf 983080)) (node (lf 123705863954585) (lf 1794255) (lf 3424553) (lf 15772336214))) (node (node (lf 84122371432581) (lf 12819226767) (lf 68725987057693) (lf 3375485)) (node (lf 6641530511650192507012) (lf 68723839311925) (lf 1639370194860736556) (lf 10603749406)) (node (lf 85835946946058649289785356) (lf 106115691421857) (lf 17249067233) (lf 105565330604086)) (node (lf 1335331) (lf 5436465223) (lf 3506487) (lf 1925240))))) (node (node (node (node (node (lf 286727) (lf 16912449656) (lf 286727) (lf 286727)) (lf 1466531) (lf 14027448519) (lf 3473729)) (node (lf 86321394720901) (lf 35737416605737) (lf 69825498701915) (lf 3441023)) (node (lf 17044108140551) (lf 139101174472891) (lf 16980484269) (lf 10604036126)) (node (lf 720662262378037388) (lf 9445602264933595545776) (lf 17248821441) (lf 123157516910646))) (node (node (lf 2483134469) (lf 1333091880732508196) (lf 12396576851988690042896) (lf 3244363)) (node (lf 113810124955783) (lf 1482805) (lf 140202833862871) (lf 9664659472)) (node (lf 100615582834823) (lf 9298023808194401632412) (lf 2105521) (lf 589859)) (node (lf 8191210140077751713934) (lf 13758931077) (lf 3383707) (lf 589891))) (node (node (lf 4764917767) (lf 7315267629) (lf 1720468) (lf 3440993)) (node (lf 10403094675) (lf 1396149973036613654) (lf 53332690051153) (lf 10201382936)) (node (lf 1261025489527685140) (lf 106115691405495) (lf 16980598971) (lf 12080021544)) (node (lf 53330676293661) (lf 1477224663142154308) (lf 3326235) (lf 14362001480))) (node (node (lf 40134925950983) (lf 3288719375) (lf 999917328870719638) (lf 3482023)) (node (lf 12147925139) (lf 12819341499) (lf 61029808136231) (lf 123155772080156)) (node (lf 10404369013426366930962) (lf 7084410014100092207262) (lf 210015244632126) (lf 12080144436)) (node (lf 106113677893785) (lf 7315529805) (lf 3244331) (lf 15033262176)))) (node (node (node (lf 1335429) (lf 10773132750418740527108) (lf 14966972615) (lf 3178821)) (node (lf 112711552868493) (lf 11215908654132681342992) (lf 53332690001951) (lf 85771570872336)) (node (lf 47830433718279) (lf 106115557138605) (lf 1957999) (lf 139648580960286)) (node (lf 1302559) (lf 9445602263833815416992) (lf 3195139) (lf 138550679928886))) (node (node (lf 9463472261) (lf 385069) (lf 14027448465) (lf 3178833)) (node (lf 82209907429036952849055752) (lf 101716973625493) (lf 140202833862815) (lf 86871619387416)) (node (lf 118208171532435) (lf 69823350956091) (lf 2056371) (lf 15033720928)) (node (lf 53328528793629) (lf 56630151028807) (lf 3522833) (lf 15033172035))) (node (node (lf 11208302727) (lf 12685025453) (lf 1761367) (lf 3359079)) (node (lf 1220629) (lf 828762948696850582) (lf 1585320401457250336) (lf 138548666662936)) (node (lf 88520954929301) (lf 106115691372703) (lf 2072701) (lf 1597480)) (node (lf 53330676293649) (lf 647245) (lf 3522847) (lf 1925192))) (node (node (lf 40134925950981) (lf 11879702695) (lf 14967070875) (lf 3424633)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 1612349146650951718) (lf 139648446742556)) (node (lf 120407194837147) (lf 35738356162593) (lf 1153061709118554302) (lf 123157382692916)) (node (lf 123708011454621) (lf 6241755149) (lf 3178801) (lf 139653010145376)))) (node (node (node (lf 1597575) (lf 810742502000967812) (lf 14966972559) (lf 3227975)) (node (lf 17043571204103) (lf 12953460909) (lf 69825364451415) (lf 98965710602256)) (node (lf 84022336846697872777953286) (lf 139101174472877) (lf 13503516619794991923246) (lf 12080930868)) (node (lf 86441664369572614550765582) (lf 1614019) (lf 3293443) (lf 12885491776))) (node (node (lf 11074117765) (lf 1532077) (lf 15101206673) (lf 3490135)) (node (lf 7674638247921714299016) (lf 828761849185206420) (lf 140202699579599) (lf 98966247473176)) (node (lf 118209782210711) (lf 35738356146207) (lf 137454121795762) (lf 1335403)) (node (lf 35736342749201) (lf 56630687948871) (lf 3293463) (lf 1925187))) (node (node (lf 13355835527) (lf 11611185293) (lf 188022327394326) (lf 3539303)) (node (lf 29139004497941) (lf 101717107974297) (lf 140752589668512) (lf 10469310492)) (node (lf 101715094446217) (lf 140200686117023) (lf 140754468946156) (lf 835624)) (node (lf 123705863954589) (lf 1679555) (lf 3326247) (lf 123159664394326))) (node (node (lf 40134926082057) (lf 12819226791) (lf 53332555816989) (lf 3539321)) (node (lf 10537312389) (lf 68723839311931) (lf 1941739) (lf 98966650126366)) (node (lf 981886983952621714) (lf 11806208975238779502624) (lf 17249067261) (lf 12080578612)) (node (lf 123708011454609) (lf 15906480269) (lf 3359031) (lf 16912449638)))) (node (node (node (lf 872488965) (lf 56627600613383) (lf 53331750412305) (lf 3490121)) (node (lf 96217938927759) (lf 12550840499) (lf 123710025195735) (lf 9664266256)) (node (lf 118207768879251) (lf 139100905971869) (lf 16040714415) (lf 12886237248)) (node (lf 8191075032088930599054) (lf 1613893) (lf 3449251) (lf 15772155968))) (node (node (lf 13221798021) (lf 1053944579064430754) (lf 14698602707) (lf 3342685)) (node (lf 1204243) (lf 170428463505446) (lf 9371954918371161194702) (lf 13087473688)) (node (lf 7896026205551422750854) (lf 69823216705567) (lf 204517485248564) (lf 16912449571)) (node (lf 35736342732825) (lf 117661570228418) (lf 3473689) (lf 16912449603))) (node (node (lf 7305658333200028598407) (lf 8707709976289488437388) (lf 122060220809414) (lf 3244399)) (node (lf 86321931657363) (lf 101717040857240) (lf 1941669) (lf 10469531676)) (node (lf 828746454143238280) (lf 105015642808479) (lf 140754468831420) (lf 16912449576)) (node (lf 106113677910161) (lf 1794243) (lf 3457321) (lf 14362280022))) (node (node (lf 79174032212100) (lf 16040583343) (lf 68725718491165) (lf 3391869)) (node (lf 1237015) (lf 35738221912093) (lf 2072813) (lf 13087522846)) (node (lf 88521223397525) (lf 106115557171377) (lf 17249067201) (lf 12214362166)) (node (lf 303139) (lf 7449747535) (lf 3522871) (lf 16912449643))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1859747) (lf 14966989007) (lf 3506497)) (node (lf 112709673787525) (lf 35737416605713) (lf 53332690034719) (lf 3506559)) (node (lf 30238650343447) (lf 103916399665309) (lf 16980484301) (lf 10604077086)) (node (lf 846764701413228692) (lf 9445602264933595545760) (lf 1157564759124213952) (lf 12214648886))) (node (node (lf 2483200005) (lf 1333088032240467976) (lf 12396644407632502292496) (lf 3260747)) (node (lf 113811198828687) (lf 33538661720085) (lf 123710025162911) (lf 138548129792016)) (node (lf 118207768879239) (lf 1564735) (lf 1153052362329948336) (lf 1335368)) (node (lf 1318945) (lf 1613957) (lf 3490055) (lf 1597512))) (node (node (lf 79187223900077411688054791) (lf 4094009381) (lf 14094467220) (lf 3490145)) (node (lf 10403111059) (lf 101717107859607) (lf 53332689952801) (lf 10201423896)) (node (lf 1261021641035644936) (lf 106115691405471) (lf 17114816731) (lf 12214255656)) (node (lf 35736342700049) (lf 1477220814650114056) (lf 3391773) (lf 15033172040))) (node (node (lf 13745036271621) (lf 7449485359) (lf 6376104027) (lf 3309941)) (node (lf 86321931657349) (lf 12685107355) (lf 196819964190790) (lf 10469818396)) (node (lf 10404369013426501148690) (lf 9371810785588751483038) (lf 210015244501054) (lf 13087703092)) (node (lf 123705863938201) (lf 6241755205) (lf 3309867) (lf 15772418144)))) (node (node (node (lf 1597573) (lf 99517413499013) (lf 16040714439) (lf 3227973)) (node (lf 774704907479523460) (lf 106114751783057) (lf 69825498701903) (lf 86871082516496)) (node (lf 47832447000599) (lf 106115557138589) (lf 69826438291535) (lf 327715)) (node (lf 52228882882575) (lf 1597507) (lf 3227907) (lf 139650191573046))) (node (node (lf 10000343173) (lf 385059) (lf 15101206733) (lf 3359063)) (node (lf 114910844559501) (lf 103915996881045) (lf 140202699612375) (lf 10200834072)) (node (lf 118209782145171) (lf 35738356211759) (lf 1859795) (lf 835619)) (node (lf 18144022437905) (lf 56630687899719) (lf 3277077) (lf 15033983072))) (node (node (lf 13355786375) (lf 11879686285) (lf 52232641372183) (lf 3424615)) (node (lf 15944596496403) (lf 855785096552431766) (lf 1585320401323032608) (lf 139648178307096)) (node (lf 88520954929289) (lf 140200686117047) (lf 1711436585126035516) (lf 589864)) (node (lf 88521357631641) (lf 745551) (lf 3178789) (lf 983112))) (node (node (lf 22541666230281) (lf 12819243183) (lf 16846119067) (lf 3449251)) (node (lf 10268876933) (lf 1548349) (lf 1925227) (lf 10603487262)) (node (lf 120409073901723) (lf 11806208975238779502624) (lf 1153061709118423230) (lf 12080431156)) (node (lf 106113677861009) (lf 14027432077) (lf 3309873) (lf 876646)))) (node (node (node (lf 1335443) (lf 1368103) (lf 8781650092566125265038) (lf 3375433)) (node (lf 87420906365063) (lf 11879686289) (lf 69825364418639) (lf 105562780467216)) (node (lf 84023517546408279781031942) (lf 139101174472861) (lf 13503584176538449985582) (lf 12214255651)) (node (lf 105014032031887) (lf 1630403) (lf 3318163) (lf 117660629778496))) (node (node (lf 13221601413) (lf 1433763) (lf 1761491) (lf 3539287)) (node (lf 7674638256168252850316) (lf 846776247694688404) (lf 122609976598687) (lf 100065759117336)) (node (lf 118209782145159) (lf 69823350956079) (lf 1024121) (lf 1925283)) (node (lf 53328528793617) (lf 56630687883271) (lf 3375385) (lf 1597547))) (node (node (lf 11208417415) (lf 12684992653) (lf 1540282755446259734) (lf 3178861)) (node (lf 29138736029701) (lf 106115288719513) (lf 1153045214564843680) (lf 98966515908636)) (node (lf 6789122479188201341064) (lf 105015911309471) (lf 1153060609606910140) (lf 876584)) (node (lf 88521357598865) (lf 1794253) (lf 3375401) (lf 14362132566))) (node (node (lf 79791760533807327459983364) (lf 11745419407) (lf 68725987057741) (lf 3187075)) (node (lf 12147990677) (lf 35738221977645) (lf 1958123) (lf 100066161770526)) (node (lf 1286173) (lf 1441187619047604256) (lf 141304359002337) (lf 138550545711156)) (node (lf 8265006124671624773784) (lf 1062963875027648652) (lf 3424567) (lf 17046683750)))) (node (node (node (lf 1409359877) (lf 88859811120685952352403462) (lf 53331750395977) (lf 3539273)) (node (lf 113810124972175) (lf 12148170899) (lf 140202833862875) (lf 117657408552976)) (node (lf 87421443301511) (lf 139100905906333) (lf 140203773255855) (lf 1597475)) (node (lf 8191210140627843104918) (lf 42336097181701) (lf 3482023) (lf 12885884992))) (node (node (lf 1105927) (lf 1417261) (lf 14430134419) (lf 3211615)) (node (lf 1543675923) (lf 170428463505430) (lf 8265145767599913156766) (lf 10201137176)) (node (lf 1253401) (lf 69823216672815) (lf 3080313) (lf 16912769148)) (node (lf 53328528777241) (lf 113263053914246) (lf 3490073) (lf 16913031292))) (node (node (lf 1122313) (lf 1433647) (lf 122060220809366) (lf 3285391)) (node (lf 10268876947) (lf 105565532897432) (lf 1613989) (lf 13087506460)) (node (lf 828750302635278472) (lf 140200551833775) (lf 2089087) (lf 17046683688)) (node (lf 123705863954577) (lf 1053962173398220994) (lf 3506473) (lf 138552827412566))) (node (node (lf 83572078723204) (lf 8781505959783715618958) (lf 12839492372788972978204) (lf 3416479)) (node (lf 17044108140563) (lf 68723839311917) (lf 1941709) (lf 10603790366)) (node (lf 103914654638235) (lf 106115557171361) (lf 17249050849) (lf 13087719478)) (node (lf 319523) (lf 6375989319) (lf 3350935) (lf 16913358972))))) (node (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 16040730831) (lf 3522881)) (node (lf 95118293082253) (lf 35737416572945) (lf 53332690001999) (lf 3539327)) (node (lf 47830836387863) (lf 139100906021045) (lf 16980484269) (lf 10604183582)) (node (lf 846764701413228684) (lf 9445602264933595480224) (lf 3162371) (lf 12214689846))) (node (node (lf 4630683653) (lf 1333091880732508168) (lf 15101206735) (lf 3293515)) (node (lf 927837191354310790) (lf 1387141674136010772) (lf 140202833862863) (lf 139647641436176)) (node (lf 118209782161559) (lf 35738356244535) (lf 2056419) (lf 14362001443)) (node (lf 18144022470681) (lf 1630279) (lf 3326217) (lf 14362001475))) (node (node (lf 9597689991) (lf 90673421238059478307602444) (lf 14094467220) (lf 3514795)) (node (lf 14161207443) (lf 855785096552530086) (lf 1585320401457348688) (lf 15771828248)) (node (lf 1261025489527685128) (lf 140200686117051) (lf 17114816699) (lf 12885426216)) (node (lf 53328528744465) (lf 1477224663142154248) (lf 3522845) (lf 835656))) (node (node (lf 22541666164741) (lf 7449468967) (lf 6241869851) (lf 3252619)) (node (lf 99516339658901) (lf 16845873339) (lf 196819964190758) (lf 10469965852)) (node (lf 87421711769747) (lf 1581121) (lf 1720444884026638398) (lf 12080185396)) (node (lf 106113677893777) (lf 7315497029) (lf 3326251) (lf 15033368672)))) (node (node (node (lf 1204359) (lf 12148121765) (lf 13893165199) (lf 3293509)) (node (lf 918828891648401540) (lf 12953460911) (lf 53332689936415) (lf 10939924496)) (node (lf 47832447049751) (lf 139101174472885) (lf 69826438291503) (lf 1335336)) (node (lf 86441664369572614550798358) (lf 565315) (lf 3252619) (lf 12885450816))) (node (node (lf 11074084997) (lf 10994736881380318609442) (lf 123709085556881) (lf 3424599)) (node (lf 6493974569610265067656) (lf 846777897163571364) (lf 122610245099679) (lf 10939990040)) (node (lf 100615985488007) (lf 35738356211743) (lf 1859763) (lf 1335398)) (node (lf 35736342749209) (lf 47833655336967) (lf 3211543) (lf 835651))) (node (node (lf 10134610055) (lf 15906250925) (lf 188022797295686) (lf 3457383)) (node (lf 29138736029715) (lf 855784546461073558) (lf 140752589668560) (lf 86871887822876)) (node (lf 101715631349911) (lf 106115691307167) (lf 141304224768189) (lf 14362001448)) (node (lf 88521357631633) (lf 12175328519692063703106) (lf 3309861) (lf 16912449608))) (node (node (lf 40133852274697) (lf 11879702671) (lf 1126021967331868826) (lf 3473785)) (node (lf 12147957909) (lf 35738222026805) (lf 893035) (lf 10940039198)) (node (lf 837756402579759250) (lf 1441187619047702576) (lf 1153061708313116862) (lf 12080472116)) (node (lf 123705863905425) (lf 15906480325) (lf 3391797) (lf 1925222)))) (node (node (node (lf 1597587) (lf 56628003282983) (lf 1712209) (lf 3424585)) (node (lf 96216999387271) (lf 12953460881) (lf 69825364418591) (lf 9664225296)) (node (lf 87421443301523) (lf 103915996946589) (lf 17114718415) (lf 12215148598)) (node (lf 122608365592727) (lf 1728707) (lf 3326211) (lf 123158187999296))) (node (node (lf 11074183301) (lf 1532079) (lf 1794259) (lf 3277149)) (node (lf 7674638256168252850312) (lf 846777897163456660) (lf 140202699579551) (lf 105563317338136)) (node (lf 6715326495144419672198) (lf 69823350956063) (lf 991285) (lf 983075)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 3408153) (lf 983107))) (node (node (lf 13355901063) (lf 15906349229) (lf 1540282755446259734) (lf 3309933)) (node (lf 29139004465157) (lf 106115288703129) (lf 1153045214564843680) (lf 100066027552796)) (node (lf 720660063086346376) (lf 140200551866551) (lf 140754468946108) (lf 1925160)) (node (lf 106113677910169) (lf 1695939) (lf 3408169) (lf 14362173526))) (node (node (lf 84122371432583) (lf 16040452263) (lf 53332555702301) (lf 3219847)) (node (lf 12147925125) (lf 35738221977629) (lf 2056427) (lf 105563719991326)) (node (lf 51131384569869) (lf 1441187618913386528) (lf 141304359002305) (lf 139650057355316)) (node (lf 8265006124671490523280) (lf 1695823) (lf 3473719) (lf 983147)))) (node (node (node (lf 4630585349) (lf 100617059360903) (lf 53331750395921) (lf 3162443)) (node (lf 113811198713999) (lf 12550856883) (lf 123710025195679) (lf 123154966773776)) (node (lf 100615985504407) (lf 7084401006900703232156) (lf 1144045712696787118) (lf 1335363)) (node (lf 8191210140627843104910) (lf 1459208065340948484) (lf 3514795) (lf 138551351017536))) (node (node (lf 1543577607) (lf 3288703013) (lf 14161584277) (lf 3318163)) (node (lf 1812127763) (lf 170427993604118) (lf 9371954918371161129118) (lf 117657945423896)) (node (lf 13745439023113) (lf 69823216672799) (lf 17114833147) (lf 17046683683)) (node (lf 35736342732817) (lf 117661100425350) (lf 3522841) (lf 17046683715))) (node (node (lf 22541666164743) (lf 3288719399) (lf 118211594469526) (lf 3309935)) (node (lf 99516339626131) (lf 105565532881048) (lf 15906414757) (lf 10469572636)) (node (lf 828750302635262088) (lf 140200551833759) (lf 69826438225983) (lf 100067638165556)) (node (lf 123708011454623) (lf 5436448837) (lf 3522857) (lf 139652339056726))) (node (node (lf 83572548509830) (lf 1450033) (lf 1826911) (lf 3359103)) (node (lf 30238247673875) (lf 68723839311901) (lf 1941677) (lf 117658348077086)) (node (lf 103914386186381) (lf 141300197695649) (lf 17249050817) (lf 12214403126)) (node (lf 1351843) (lf 7449731143) (lf 3375425) (lf 17046683755))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1562404c3ad089d 0x116425e480b85da 0x11662988469059e 0x20362dc866d0c85) (w 0xa64164480f8992 0x204e19f85649023 0xd1e1a383510475 0x16d42d1862d08a9)) (q (w 0x20562458351828e 0x1152047c3f1011d 0xb5c15848178916 0x206e259845a9033) (w 0x185440ec6810c59 0x207e1d683c508aa 0x18c42ce864f09d1 0xeb410c84550b3b))) (q (q (w 0x208e34085f29043 0x209e15e88258b6a 0x124440948298286 0x19ee33e867a9057) (w 0x1504416c4fb0aa5 0x5ec061816e905f 0x624172817282df 0x20742da41738306)) (q (w 0x1a0c2b2483188a2 0x110a2cdc62f0b36 0x20d62a988338a52 0x154a41bc10f0579) (w 0x1a0433f48398a7e 0x45c08e80189077 0x205e0838816907b 0x1c2241fc4fb0ee9)))) (q (q (q (w 0x21063f4879f03be 0xd161a2834f0475 0x155a2e2c67d0b89 0x110a421c53f0aee) (w 0x77c3ce484581de 0x20e2423c7e70e0e 0x1e7c3d0884989f6 0x1d74424875a9097)) (q (w 0x213633b86209093 0x210a427c53f0aad 0x1b2c3668843861e 0x214e340864090a3) (w 0x215e26588558cfe 0x216629f83190aad 0x12dc42dc3530ad9 0x217e1af82c890bb))) (q (q (w 0x214e22788530c59 0x1814322c6470c89 0x1592431c4cb10c3 0x1a042ff48658662) (w 0x21a62ba884e90cf 0x17fa089c5af0225 0x21ae15d85af9046 0x1b52436c1cd0331)) (q (w 0x7340cd486f81de 0x21ce077877290e3 0x16ca43ac4fb0ab5 0x3bc0ad45958b2a) (w 0x21de07787768b67 0xf3c2f2863f0c4d 0xa741584879845e 0x38c00c487b81c6))))) (q (q (q (q (w 0x21fe187855690fb 0x22060eb83530711 0x179e11785990bcd 0x8ea441c4350885) (w 0x3a443748858a86 0x926124823a90df 0x622f7c67d0bdd 0xac233ec7390f72)) (q (w 0x8ea3dcc2990636 0x219c33f435786ae 0x1dac0f887608cff 0x7940f1879690cf) (w 0x19ae336866a910f 0x1a0432548898c02 0x17962f2822e9117 0x22360ec84ab09ad))) (q (q (w 0x223e2d1864b09c9 0x19042d1862d08a1 0x1bbc37d80189123 0x484092811b0df7) (w 0x1ea441e86fe9127 0x1c5a41ec8930e52 0x224e10082030596 0xafa44ac5af06e1)) (q (w 0x21f22f9c5a30be6 0xdc224487d81ee 0x22661d28444912f 0x226244dc43508b9) (w 0xe84220489d81ee 0x228619882ba913f 0x225619888950575 0x228e2ec866d0c01)))) (q (q (q (w 0x227a452c46b0975 0x6dc35548a7886a 0x167c319844e9153 0xcc424482bb0bf2) (w 0x18be336862e8b3f 0xcdc1ba48ab8d06 0x18b422748ad836e 0x19b430b45a38b46)) (q (w 0xf1c316c6430c2f 0x15a2458c4cb115f 0x19b42fa48b38a7e 0x1c434445f58d06) (w 0x22de18c823a916b 0x22da2ecc66d0bb1 0xa641594307860e 0x22e6244844e916f))) (q (q (w 0xdd245dc16b08dd 0xc7411d48bd8662 0x21542b243098612 0xcdc24884cb117f) (w 0x165e2cc85969183 0xac41aa82510475 0x166614c88110566 0x17e4319c6470c65)) (q (w 0x231643083709187 0x214c26448c78992 0x23262a3823a90a7 0x186a40ac1071029) (w 0xf1c2ee861b8c8e 0x16842df48cb844e 0x233607d81468b7f 0x16362c7858d0009)))))) (q (q (q (q (q (w 0x163e139826b0705 0x672407c80f0291 0x1b40a348cf82d2 0x234e2f3866091a3) (w 0x177a46ac299055d 0x16842fd45df8b42 0x16862d085f08bf7 0xf122f1c5e3045d)) (q (w 0x188c1e745f180e6 0x235e180823a8c47 0x236618b83050475 0x236e2a284b11175) (w 0xac246ec02f00f9 0x198c30c48df84a2 0x1a42470c5bb0c33 0x1332471c07300de))) (q (q (w 0xb02472c149101a 0x6f436c48e7820a 0x20940a348e98392 0x16242c38004904b) (w 0x162619f88e68b0f 0x16ec2edc6630bb5 0x23b60de84c891d7 0x51a464c4f71191)) (q (w 0x6c440a48ef8212 0x16e633685b8902b 0x14fc2b548f18c02 0x1bd608386f491e7) (w 0x9a4289832b11a5 0x522469c5610aca 0x32c22148f580d2 0xddc478814691ef)))) (q (q (q (w 0x1cc0a348f980e6 0x23f606a814891f7 0x2d247fc1670309 0x23840a34901810e) (w 0x240e14a80b491c3 0x1122482c34b0341 0x12442b24907874a 0x1d3c244875c9213)) (q (w 0x24360b380c89217 0x10e4150890f81c2 0x244e43084cc9223 0x110a340c6810ba9) (w 0x5ac0c249158872 0x30e061819a922f 0x12641e7884d0c79 0xb9617283208933))) (q (q (w 0x114a190c28706ed 0x235a161c2c31186 0x944191463d8616 0x230e25284d0909b) (w 0x134246bc39b0891 0x10d422249198806 0x125c19b85649237 0x41441288e6923b)) (q (w 0x23ae475814891cf 0x18f248fc073044d 0x24861c48385051a 0x1a0a491c09b016d) (w 0x1c09c466d8cda 0x10d422f49258012 0x24a6096867c924f 0x24ae039806d0d35))))) (q (q (q (q (w 0x24b618787fd0c79 0xb2a497c4ab0ad9 0x622498c05700b2 0x143c43c493384a6) (w 0xe5443e49358a1a 0x576025815c90fb 0x3ac0af802f0565 0x24e624b8812926f)) (q (w 0x193249dc0ef0565 0xa4c1a2464d8cda 0x193a336c3850716 0x109c26b464f8cc6) (w 0x224e0938892927b 0x135e21384a109ad 0x192a49fc49b09a5 0x48c110464b8d02))) (q (q (w 0xb1c164820104d6 0x250601884448d03 0xacc15882e31099 0x250e07782b0909b) (w 0x9f24a2c26b0711 0xa4c11d49478136 0xe141c583430692 0x252e40e86689293)) (q (w 0x5a4175494d88a2 0x253e1a682c685d7 0x5620aec05502b9 0x9b4124495183e2) (w 0x254e07784448493 0x9c42b54955886a 0xfce1f9809092af 0xf222cbc5970009)))) (q (q (q (w 0xa3c31e495980e2 0xd244a282c692b7 0xe241a4863c928b 0xeb4161495d8716) (w 0x257e04d81a08587 0xd5a4b0c2e306c9 0x8dc191435786ba 0x259610882b292c7)) (q (w 0xa6440882730595 0x19fe33f856684e7 0x259e2a182730475 0x2586408827312c1) (w 0x181a46fc8df0565 0x1a1c1b986078c12 0x25a61ab881086e7 0x13a24b5c0330311))) (q (q (w 0x16644b0496d875a 0x258614c82b104e6 0xe224b7c34d1021 0x224a4b8c1df068a) (w 0x80c49d48938572 0xc0c11d497383fe 0xd2c16649758626 0xdce1b9891c92ef)) (q (w 0x23222e5c6090b95 0x25e62b7856d0a32 0x217e14c811f10bd 0x25ee384810f0f15) (w 0x256e4ae895b1291 0x257618582930715 0x154c4bec52709c1 0x8ec1ac856c92ff))))))) (q (q (q (q (q (q (w 0xa7409d49819192 0xd404749838532 0x152627b8548811f 0xeea28fc4f50a3d) (w 0xe541de43bb872a 0x8861008220877b 0x84a1dfc395077d 0xb444b7421383fe)) (q (w 0x217e169885e92df 0x13e2124c1ff0491 0x7f410e44f989de 0xe7e1c7839e843b) (w 0x14521dbc391076d 0x13c4289451589e2 0x82e0fd820a8a27 0x166249ac4f11269))) (q (q (w 0x164c002459984e6 0x162e2c580048b27 0x112002c5910009 0x178411740458b4a) (w 0x91e2f48246845f 0xf3a2c8c61f079d 0x18941e745a58c42 0x17a631383ce8bc3)) (q (w 0x14ea1e7c629079d 0x198c2d4453b8cca 0x16f632385bc8b53 0x1122e4c6470b91) (w 0x18242e340458c8e 0x16ae30485aa8b8f 0x1642117c675045d 0x19dc2c545918cea)))) (q (q (q (w 0x169633b85a48b17 0x184a304c6670c19 0x1974002460d8cce 0x178632e85e0800b) (w 0x183a2e0c63f0b81 0x18fc31c460f8c7e 0x164e31f85928c27 0x17422f4c63f0bd1)) (q (w 0x17f42e145d18bfa 0x174e2fe85d28b87 0x622d3c5fd0b4d 0xe5c00c43d787ae) (w 0xe4e1c98018872f 0x622fec71d0031 0xe3400c461f8f6a 0xe561ca8018871b))) (q (q (w 0x621ccc3990031 0xf6c00c43d387a6 0x18863a5801887b7 0x62312c7a50031) (w 0x1ef400c46278f22 0x18e63e080188c53 0x6231fc7a90031 0x1ec400c46478efa)) (q (w 0x198e35d80188cbb 0x62332c7ad0031 0x1a6400c46678eca 0x6636e80188ceb) (w 0xf7200bc01707b9 0x341ee46778e42 0x4e00983dc801b 0x17f21eec7350ced))))) (q (q (q (q (w 0x1ccc30f45fd83f2 0xe3638f838c8c3f 0x18821ccc2050731 0x1c9431246218e1e) (w 0x189e38d86268c4b 0x18e2314c73d0c51 0x1ca431f46398e82 0x191e38b86468c7f)) (q (w 0x198a32ec72f0cb9 0x1cac33246638d5e 0x199e38986668ccb 0x6233ac68f0ce9) (w 0x6dc46040198da2 0x20dc2d7836c8cef 0x5c33e468f865e 0x1a663fc800d0026))) (q (q (w 0x1aee09181190725 0x1b7609181190cf9 0xaf238bc32f106d 0x24e4343871d8bf6) (w 0x4a390c10f067e 0xb22399c49d094e 0x22241b8473586ae 0x1d9c1d6876c8e97)) (q (w 0x15b413d83628ecb 0x133a3bec53f1166 0x1e962538791884e 0x21143d4c4390725) (w 0xbdc34747ad8892 0x1ec61a483888d1f 0x2ba3dac39b088d 0xaba3dec26d04f2)))) (q (q (q (w 0x93c44247c1806e 0x15b2127c55b0aae 0x3fc2c648378a7e 0x23062418564910b) (w 0x52249cc52b0ab1 0x1214264498581a2 0x262614d82ea930f 0x88e0fe81fb0445)) (q (w 0x1504257843b1175 0x10f409580c89317 0x263606f8167053a 0x16c608a80050b61) (w 0xaf242ac8550991 0x176c337498f81fe 0x264e24184c89323 0x23524cac4b7106d))) (q (q (w 0x12b434c499785a2 0x266e2a185569333 0x16b24cec353106d 0x3d42214005800a) (w 0x264a4cfc4350b5b 0xfc4048499388e6 0x268610c84e887e3 0x268e25a84af0d31)) (q (w 0x20da4d2c0cd0b25 0xb4416449a78aee 0xcee19d85649353 0xaf2442c1091109) (w 0x20ec2b249ab820a 0x4ac098867c935b 0x24a609a89288257 0x26be13082650ac5)))))) (q (q (q (q (q (w 0x98613082650acd 0xb724d8c0cb0291 0x26ce15b82b50532 0x26d6145822f0bd5) (w 0x108c315c5910c55 0xce619c82ba8847 0x26de14c82d10561 0x22ca4a3c35b128d)) (q (w 0xd7c41b49b98ae6 0x26f607d889a9377 0x20da4dfc4210f25 0x9dc18349c18ae6) (w 0x25e227ac20109ea 0xb441a683830616 0x4b431449c38af6 0x1406c49c5826a))) (q (q (w 0x1bdc25b87a0800b 0x1bde02184e881b3 0x10061fe840109c9 0x271e187830d0dd1) (w 0x19ca020c0410ded 0x12dc38446f78b7e 0x1cc11249c9900e 0x273620c86229397)) (q (w 0x273e168830f11a9 0x163431b80cd08f9 0x1e3a4e8c6230bc2 0x155a4e9c7bb0afe) (w 0x13c42b049d58a56 0x2766195856493af 0x276e2b9857f0f41 0x276c3cf857b100d)))) (q (q (q (w 0x1bde37b853c93b7 0x19bc29e49dd828e 0x277e112866f8bb6 0x123426583fb0ac1) (w 0x26a614c89a893c3 0xe4a002c0bd0009 0xca41b849e38076 0x17c47749e585e6)) (q (w 0x279e012822491df 0x18a24f4c39b1235 0x1bdc0a149eb81ee 0x14f44c8822893db) (w 0x27be30d86709323 0x24b6187873d1259 0x111a4f4c0cb13d1 0x278a4f8c43501ea))) (q (q (w 0x222429e49e383fe 0xb3a4f9c3771113 0x272442d49f58266 0x2d24fbc8070e12) (w 0x213a4fcc09d0856 0x854167484f8ae6 0xa4c1c349fb81f6 0x15ec1a981d112f2)) (q (w 0x17a432b84f893fb 0xa0414185e48caf 0x28062b9885893ff 0xd344e1829312f1) (w 0xd241c149c38af6 0x18b41e44a0385a2 0x26b42ff462d8996 0xdd44518226940b))))) (q (q (q (q (w 0x2826494845c940f 0x15cc42c83570ad9 0x181c1b84a0b8a7e 0x283e21a8462941b) (w 0xdc2457c8af0999 0x26c448d4a11940a 0x18b4324839b0b7e 0x276443c49b18996)) (q (w 0x285647881489427 0xaf233fc67f06e9 0x14a42204a179046 0xc3407a89b69433) (w 0x192e32582249437 0xb0250ec2190449 0x192c2744825904a 0xa5c0ed83868c97))) (q (q (w 0x28862858560943f 0x15922fac5f51055 0x9ec4c0482b90aa 0x215642c88371166) (w 0xaf242cc39b0789 0xd844bc4a238662 0x123424185e8944b 0x12342418622944f)) (q (w 0x28ae2fd82ba9453 0x239a1b6c8a306d9 0x218426448e7865e 0x28be23c84c8945b) (w 0xa4e149828f0475 0x118a518c52b0565 0x132a519c0fb074e 0x62406c149101a)))) (q (q (q (w 0x2d251ac0f501ee 0x285c2ff4a378522 0x28d60718a349473 0xdd250bc331142d) (w 0x38c2224a3b940a 0x281e10c8a06947b 0x6223e0c7c10561 0x140441c4a3f8112)) (q (w 0xa4404d80b49073 0x3d446c82b09483 0x29162df88cc9487 0x1bfa523c273060d) (w 0x10042654a49820a 0xfec1fc84e48803 0x1e8a200c4011497 0x29361c8838f0786))) (q (q (w 0x293e05b802b0169 0x132a142c28506ed 0x19143384a51891e 0x13e632a84f894a7) (w 0x71c32ac4210995 0x2dc015809094ab 0x15f42a9402b816a 0xd961b282c894af)) (q (w 0xc0c4ba82930f61 0x14c44a947b19292 0x254e49b80311293 0x2966165804b02b5) (w 0x117252dc8910991 0x15dc4794a5d824e 0x1ec62bf87b094bf 0x57a530c07902bd)))))))) (q (q (q (q (q (q (q (w 0x2e2531c1590092 0x14dc3a14a65810e 0x6dc24584ca94cf 0x39403c815494d3) (w 0x4a4097862081cb 0x11561d6845494d7 0xb32536c0550441 0x42c2cb4a6f842a)) (q (w 0x29c61e784510202 0x1bc2539c4350881 0xd341a5875d0922 0x29de40e845294eb) (w 0x158a53cc26b0441 0x3c44b245638c9a 0x29ee09a89268c9b 0x29f6238848114b5))) (q (q (w 0x114a53fc1fd0575 0xcc43df4a81821a 0x110401c84429507 0xac414e89e28073) (w 0x14642b74a85856e 0x122c0d58a5a950f 0x14dc3db4a89821e 0x15cc54183709517)) (q (w 0x2a0e2ac855305da 0x2a0a546c66b0a79 0x15f44164a839112 0x2a044a5853c951f) (w 0x2a4621984d49297 0x2940d04a938afa 0x1a163428564952b 0xe4445c84890b35)))) (q (q (q (w 0x2a5e29a87ba8b37 0xf1248cc4a11231 0x129c2b74a9993de 0xe441e24a9b8a2e) (w 0xe444d04a9d871e 0x2a8618a8556953f 0x1cc54e89ef0a79 0x2a8e3a487a313df)) (q (w 0x15ba54ac4a91529 0x1552552c5170972 0x2a9e283853f0626 0x241a554c4350071) (w 0x102c22f4aab81da 0x6dc2644aad88ba 0x2ac61438374955f 0x26aa559c6190789))) (q (q (w 0x10d422d4ab5867e 0x116c02b845c956f 0x117a55dc4351573 0xcc42cd445f80aa) (w 0x63c2e48684957b 0x17260748442831f 0x10d429b88450ec5 0x2afe21a85c88d0b)) (q (w 0x14f2342c6850f6d 0x6c42644ac18cd2 0x2b1654b87b69587 0x1c5a563c5291571) (w 0x11ac26945af8b5e 0x2b260d7837088d7 0x7bc26c857d152d 0x1c420b86b90d2e))))) (q (q (q (q (w 0x1e8c54e8a4d00e6 0x1d2454f86510c36 0xa4a328c77b0f5e 0xcc41b746978a86) (w 0x12742a2846e949b 0x1014203856e88df 0x15be55c8394880f 0x2a5e22085290aa5)) (q (w 0x159a328c6510f6d 0x1224404485790ae 0x486090889a953b 0x2e22cfc2190b3d) (w 0x2b2e2188a9f8112 0x2152566c31b10e9 0x2a8c3db48558ae6 0x2b3e0e183709547))) (q (q (w 0x2a0a22dc3bd08b5 0x1eac3bd81c309f6 0x1e3c29f87b70ca2 0x2a2c3b18ac51086) (w 0x2b1418d884e9087 0x1b6a541ca8b0ec6 0xe1236dca831086 0xc3c37c81d713a6)) (q (w 0x1e3c192833f05ae 0x1b6c3df8abd0b36 0x1ae43bd8a8b0ec6 0x1eac562854b1546) (w 0x3bc441459b8ca2 0x2a8c34286b88ca3 0x11722cdc59b0f4e 0x49c44d46858876)))) (q (q (q (w 0xb4c54587628db7 0x1e3e0918a588ef7 0xa640778a470561 0x14d429b87bb0ec6) (w 0x1edc2cd87b30e3e 0x3b414c89648e3f 0xe342cd85370ec6 0x166c38f81230232)) (q (w 0x1c7e2cd877b0f6e 0x154a3bdc57d10e9 0x14fc27d87ab8ae6 0x210e1af82ce8f67) (w 0x274e38f89ef0d71 0x23641acc3591311 0xa54148823b1192 0x27be04481829313))) (q (q (w 0x1a3236cc31b0db1 0x22a2523c1cb036e 0x15fc2ad48a98392 0x5c3314a59862a) (w 0x2a0e363800d0026 0x5c2061c0c10185 0xd5c47942e985d2 0x2a8e171823a9517)) (q (w 0x2af62ab855304ae 0x132a562c2e90335 0x13820dac421036a 0x122422845098a12) (w 0x2b4e41d891c95a3 0x4642fe80eb12c9 0x20522fec2990246 0x25b256ac073075a)))))) (q (q (q (q (q (w 0x7f44e5496d83fa 0x14d439b49cb83f6 0x1836306865a95af 0x2da4e5c66f1395) (w 0x16ca56cc43303de 0x19cc2ef822500ba 0x7ec0fe87370a7a 0xb4c2fe82d30e1a)) (q (w 0x17f624485608b67 0x16cc35689cb0e45 0x5222d9c70d0e6e 0x193c2734adb80da) (w 0x14c41594add8bee 0x2b864118ac095bf 0x1c3435689cb0e6d 0x2b8453f46ad8e46))) (q (q (w 0x19842d380748e47 0x8941118515050e 0x25b427384e90766 0x177c445872d00eb) (w 0x1c9c29e86730cd2 0xcbc39f86ed132a 0x2b8453f88a1064a 0x4f416b870d0e32)) (q (w 0xc00081fd0d5a 0x1c5439b822d03f6 0x7f403a42238b66 0x8b40fd80030002) (w 0x19a444586730bbe 0x2654393810d0e1a 0xc9439f832f0dda 0x1c5433985fb057e)))) (q (q (q (w 0x1c6429e81fd0b66 0x1cfc29f873710fe 0x16cc38a87370e46 0x7f445040018e5a) (w 0x21fc34b83828007 0xc3c111873103f2 0x1d4192872280eb 0x1d639b85b30e2a)) (q (w 0x1d438c8ae10005 0x1cdc2d987150002 0x19a429e87368003 0x1c540fe88a11046) (w 0x2001c73f0b66 0x15cc00140758afe 0x600080750e32 0x1cea001c1b90291))) (q (q (w 0x1cda000c00115ae 0x14a422340758a6e 0x7ee28c897483f3 0xdc20fec40509b1) (w 0xf8423e4223866e 0xbae14f82ea845b 0x2a421d9c4170995 0x1464479451583de)) (q (w 0x403a87108b4f 0x1d638f86b88003 0x1e922d9c577154d 0x7a44f746978af2) (w 0x1a3e0d4868e8d5b 0x256a35cc9db1095 0x3bc3d646ed85a2 0x1fc00380808e1b))))) (q (q (q (q (w 0x406889a480ff 0x24ac45a86bc8103 0x86c02f82248e23 0x1c662ba88b28e2b) (w 0xafa38fc5791521 0xfbc2ad47238432 0x1c9e20b83c687df 0x1cb61d6810108a5)) (q (w 0x1cc628183190ab5 0x114a39bc10108a1 0x10ec2314453875a 0x1cfe11f820a8e77) (w 0x57a3d2c0eb14c1 0x14d43fc47ad83e2 0x124424587de9097 0x1bfc244870a90ff))) (q (q (w 0x125c228487f90fe 0x14d43f448b5821e 0x25b629a87e692b7 0x1f724cac5310885) (w 0x7f426949a58a6a 0x272e21684d483fb 0x2a8a142c1c50509 0x60c0c2827904aa)) (q (w 0x1582438c19d10e2 0x15d44dd49ef8926 0x29fe296844694c3 0x2a8e08381af028d) (w 0x2a9e26583e10991 0x24d2469c00111a5 0x42c349358002 0x162e000858a8b0f)))) (q (q (q (w 0x16322cbc0010b2d 0x42c9458d8002 0x179600085e48b27 0x178a2f3c0010bcd) (w 0x411745e38002 0x16c600085b0845f 0x21e2509c0011425 0x44ff48798002)) (q (w 0x26d600089b493ff 0x124e8c00113a1 0x444240058002 0x60008a70910b) (w 0x2b22538c41910f1 0xcdc4844ac9866e 0x17862f086369213 0x163432d422d845a))) (q (q (w 0x22e41ff83af0a26 0x108435246379012 0x2834343465b8f9e 0x242619b8909141b) (w 0x4c3324ad7836e 0x2b8e3f28017001a 0xdc41bb832713fd 0x28be0e18a2e95cb)) (q (w 0x2b9e21e812d08b9 0x154a0fdc1fb14bd 0x95c0c44a5f8a56 0xb4c139425784b2) (w 0x2ba61de846084e7 0x44a575c3a9089d 0x8dc18f41138b16 0xb4c4b2431f8462))))))) (q (q (q (q (q (q (w 0xd5c2b840eb81d6 0x2bb607b84468b17 0x2522577c5350ff9 0x3bc53182b1150a) (w 0x2bc629b87709293 0x1ff43b8830f0aa9 0x13cc27b85350a6e 0x1dc60d681468aab)) (q (w 0x2bba2aac5550ff1 0x13cc2a94af38afe 0x8641134af589ee 0xb1c53682c895ef) (w 0xa64169893a94db 0xcdc0d7837495f3 0xbbc17a85e695f7 0x2bfe40e880895fb))) (q (q (w 0x8644504b018bfe 0x21e2450c6730bf6 0x7241ba4b0385fa 0x24be1af892e960b) (w 0x6bc583c10706a1 0x2c2e03982289613 0x117a450c8a10a79 0x1641de445f80b2)) (q (w 0xa961528376961b 0xa9a229c81d08a5 0x18bc4044b0f840e 0x17f624485fd0d06) (w 0x882516ca2d06ed 0x29dc2da415d82ba 0x2c4e50a83769623 0x8a2503c331140d)))) (q (q (q (w 0x2c5e1bb8b159146 0x1e6a58cc0530779 0xdc10945558aaa 0x1fe4579879a806f) (w 0x2bce19288c08f37 0x2c6e246850d0ac1 0x122aac79b0aa9 0x124c227479b804e)) (q (w 0x18ac2124b1d875a 0xa84094890e884b 0x202c1b8462b8872 0x202e27984f70656) (w 0x10741e483e50999 0xec42ca8114921f 0xdc41e289ff0662 0xbb41cd8ac906ee))) (q (q (w 0x10d44058559088e 0x13b427b8a9d0fb2 0x181c2b9880109e6 0x2f40658669103a) (w 0x19cc2df81470292 0x1cc29e86710c36 0x7243fc87cb0eae 0x15f43f286c70aaa)) (q (w 0x2bd43f7884b0ffa 0xf2208ac84b0ffa 0x42c2cb44ed80e6 0x129444d45558202) (w 0x26b433445958266 0x1d5e4a6853c8d8f 0x23b2363c6c70a79 0xcac2f2480b88f2))))) (q (q (q (q (w 0x222c560484b866a 0x1ff42be8af491db 0x241a3fec7f90a6a 0x1ff43f2494d81e6) (w 0x122440487ee8fcb 0x1f2c40e87e51002 0x1f2e3fc853d0cd2 0x1eaa1fdc3fb10f1)) (q (w 0x2bbc3e584f309ee 0x1d2c29e44f38ff2 0x1f64328811489ef 0x4563fc8af109e6) (w 0x2982279c1cb1561 0x15d441b474b8956 0x14413a82208aeb 0x210c1af81a10f57))) (q (q (w 0x210c36747cb83a6 0x1f2a3ecc6d70dd6 0xffc2b047cb8956 0x12ac38f47e5889e) (w 0x1b6618786d88fdf 0x25da3fcc57d1599 0x1ff63c5870905a2 0x1baa400c31b10d1)) (q (w 0x21d4416831b0a7e 0x89439f822690d3 0x916122822892ef 0xc464fe831112f1) (w 0x1b3435488010d95 0x1ee2400c6b30d82 0xb2a073c0e705a6 0x214435947b985a6)))) (q (q (q (w 0xb541a682c890a3 0x259e08a8966935b 0xd0c1a482010475 0x80608a82c90596) (w 0x8a2164c01d13cd 0x1e2a00ec01d004a 0x1ee2012c6cb05a6 0xbd415347b98532)) (q (w 0x25402d42098412 0xca419985e293cf 0xf3c2e9821c93fb 0x1dd210ec3a9075a) (w 0xada2e9c7770f66 0x1441104a6185ae 0xbb4587897e953b 0x1e5a560c4fb10ea))) (q (q (w 0x269a564c57d0afe 0x18c1e24aef869a 0x48c3144af1875e 0x7fc4b4811915eb) (w 0xa6445b896511be 0x1b2c3c58807004a 0xd1a587c1150eea 0x45411d4347822a)) (q (w 0xd1608a83448477 0xc222ccc1150b31 0x45446c4309822a 0x18f608a863c91b3) (w 0x1bb2336c1150cd9 0x45412446ed822a 0xd5e08a83568493 0x25d24b8c11512e1)))))) (q (q (q (q (q (w 0x4541834975822a 0x260608a8980860f 0x25a24b0c11512c1 0x4544904969822a) (w 0x1cd608a87349243 0x93a006c1150019 0x454009424f822a 0x5e08a80168027)) (q (w 0x282a399c1150e65 0x45442a4a0b822a 0x290e08a8a4290ab 0x1ec2149c1150525) (w 0x45455e47b1822a 0x2a2e08a8a8a957b 0x21c24c4c1151311 0x4542c54871822a))) (q (q (w 0x45608a81fa8b17 0x44e03a80bd0225 0x7ee16882d70d69 0x1bb258fc1170c51) (w 0x29bc11246ed8b06 0x2c8613f838094df 0x1baa591c00d0ccd 0x2c9636b86cf10be)) (q (w 0x2a42593c0170c51 0x4c5914b2983e6 0x3ec0ac4b23802e 0x3400b86209657) (w 0x2b1656281a0965b 0x2c9a051c11d0146 0x1792593c00d0026 0x1a2a597c2ef05ea)))) (q (q (q (w 0x7fc1594b31838a 0x7543454b338406 0x7843464b35839a 0x8ea59acb350d9e) (w 0x6240c2808702d2 0xd5411d4b378612 0x4c00c4b3986b6 0x21c259dc00d002e)) (q (w 0x3c4331487182ce 0x1e2a59ec6a901be 0x4c5964af595ea 0xd0e1a1823a965b) (w 0xd0a438c11710e1 0x4bc33243438692 0x544384b3f8252 0x2d062be893c90e3))) (q (q (w 0x233e59c88cf0475 0x2d0e2c1857d0f3d 0x5625a2c293070d 0x19f25a3c11f03b2) (w 0x25a25a4c12f0252 0x8044b04b4b8dba 0x19f25a6c29911be 0x1a625a7c117023a)) (q (w 0xd625a8c429085e 0x2a021acc23b1192 0x12a434c459d8b3a 0x2a062548b409193) (w 0x1a625a9c51b0a49 0x141c11d4b558962 0x191e08b864696af 0xf1a2b8c51d0ae1))))) (q (q (q (q (w 0x28944c04b598c32 0x114e22985b49303 0x289624e84a70d31 0x2c7a5aac4b916a9) (w 0x59c33e4b1f823a 0x191e08e864696b7 0xe52273c56309cd 0x4bc31445639262)) (q (w 0xeb455949318252 0x2d7621386989567 0xb3a4fec58d13f9 0x10b426c4b5f86b6) (w 0x285650a837096c3 0xf0a5b1c16b0305 0x2bbc4024b65882e 0xf1a577c47f092e))) (q (q (w 0x9b41274b678842 0x2da62108958849f 0x20da2d9c5b3068d 0x2dae29f856b0822) (w 0x29b2468c1c711a1 0x8ea2c7c2c70b1e 0x43c3834a6d8142 0x2dbe083870696db)) (q (w 0x2d1215fcadd057d 0x266c1494add868a 0x248e1488922968b 0x2a2a175c2eb0475) (w 0x2a2e184831d0a32 0x1b8a4ddcb551375 0xeb42cf4b718376 0x2dce59c81a08b3f)))) (q (q (q (w 0xbaa5abc54316ad 0xbae2ac85071672 0x51a283c5050aa5 0x1cc4064b7580be) (w 0x7a405b480d8392 0x155c5ab855a96ef 0x2c4a5bcc30916af 0x1382589c0730376)) (q (w 0x18c1134b7b84a2 0x2df603b867c80c7 0x1cea01ac03507e1 0xa6407543f1895a) (w 0x191e08f864681d7 0x215239dc1dd0fdd 0x23641ac47ef896e 0x21562b98a8a86b3))) (q (q (w 0x28a2cccb330b31 0x2ccc4b040a3801e 0xc461a9831092c3 0x234a10ec3af0439) (w 0x265415848d393ae 0x28a4cac31b01ea 0x36c43840a387b2 0xc462bd831081b7)) (q (w 0xbaa10ec3910439 0x1dc31242eb8612 0x14ac167430980f2 0x232624f88c890e3) (w 0x233e59c895f119d 0x50a306c60d0a25 0x17cc2da495f8376 0x2a2e0b5819c8be7))))))))) (q (q (q (q (q (q (q (q (w 0x1aa25bfc2d50f61 0x15c25c0c1c30392 0x2d2a1b0c4b906c2 0xb4c14c80eb11be) (w 0x86416145718e72 0x74c46484d48587 0x2e0e51586349697 0x134a5c2c3310acd)) (q (w 0x266c11d4b87893e 0x5c37d4b89860e 0x5c00683989717 0x20c40a143998026) (w 0x24325c6c1011063 0x10a4268490d8872 0x2e460708914971f 0x522510ca21128d))) (q (q (w 0x2e560398b938dee 0x1d825cbc5370ebd 0x26c4ba4b998a6e 0x2e761e088b89737) (w 0xc545bc828f070d 0x2de629b8776870f 0x1faa5cfc5370d65 0x6825d0c57d0ae6)) (q (w 0x2e962548ba3813a 0x2740d08405016d 0x2ea607c8442974f 0xe2a5d5c5370ed5) (w 0x8ea127c385049e 0x10640004bad84da 0x2d665ac85ba975f 0x17925d8c17f015d)))) (q (q (q (w 0x199a5d9c2f105f6 0x38447f4bb581c2 0xa9c11f837691ff 0xc0c14942f585ea) (w 0x1b225dbc24f0712 0x14dc3f34bb98a6e 0x2a4e0ee8a929777 0xf7400980170725)) (q (w 0x111a5dec3a50742 0x72427b4bbf872e 0xe461c8844e9783 0xebe03083af06a1) (w 0x27bc46083350c6d 0x18de24484190002 0xeba4f7c10b16e9 0x10dc45d43af8216))) (q (q (w 0x2d745a54b758a82 0x285e50b86689787 0x27fa152c2a50451 0xddc1b88bc58656) (w 0x112421b8bbc978f 0x1ed41e24bc98886 0x1bd608686f48f6b 0xa9630385df0549)) (q (w 0x27325e5c1cf166d 0x273655384cb1326 0x2c2089c11308a1 0x2eec3b54bcd812a) (w 0xe5c1c984409777 0x4c006801707ba 0x7f4417842d179f 0x2b725e8c57d09b2))))) (q (q (q (q (w 0x155c2ad85430a06 0x2f4e21b844295bb 0x18525eac4050a49 0x1c421083c715fe) (w 0x2bfc3204bd7875a 0x2f6e57f85b497b3 0x2b725eec1d716fd 0x10ac2924add83a2)) (q (w 0x10843e34bdf8d4e 0x22940d04be18d42 0x229604d8ba70332 0x1c5a5d3c30f10e9) (w 0x1bc3e64be39046 0xd1c08a4be58d46 0xeb41a841158626 0xe5c07c844697cf))) (q (q (w 0xf7400b800d0026 0x522282c505177a 0x23841e34b5996b2 0x2fa60f88bd091c3) (w 0x2fae22380cb1581 0x2d045f6c4110a49 0xdc2234b41884e 0xa4c5a9403789c2)) (q (w 0x2a8a181c30312ea 0x1ecc5bc4aa380e6 0x2066077881896a7 0xa1c292842b0d3d) (w 0x69c4184bef84fe 0x291430e4bf1892e 0xeb416e83c510e2 0x9b426e87f50566)))) (q (q (q (w 0x109c28d852504d6 0x1b34223839b177a 0x9b629487d1108a 0x16ec3fa839b1565) (w 0x32c156814912fe 0x2e240dd807304da 0x21243a086cd0fa2 0x1cc42a588690d72)) (q (w 0x150427d8a5f0f66 0x14a4422877b061e 0x25d45ab426d905a 0x2ace1a98aa4948b) (w 0x167610c83ad0b39 0x2de25abc1f103f9 0x30407c4bf3861e 0x1a3e143868e97eb))) (q (q (w 0x2a5e5de8505152d 0x4c5fbc3dd072d 0x2e444a685290a0e 0x141e5de8a970882) (w 0x2e224a6c1f116fd 0x125c5844a978e62 0x2b7618a8adc9613 0x27fa5bfc1ed16fd)) (q (w 0xa440154b898bd2 0x2ecc5724b918462 0x107423b84cc95cb 0x2fee140837497f3) (w 0x199a572cae5065a 0x6f43684bfd80ee 0x18341db4bff8d5e 0x22e4271826707fe)))))) (q (q (q (q (q (w 0xcc408885670576 0x44a088c48915a2 0xbec1424267803a 0xa164f0842310f2) (w 0x208c40e883b0221 0x2a9c4c982848223 0x19c430386450996 0x122441d89d90ce6)) (q (w 0xede19a8bfa850b 0x1d1c43a830f14cd 0x1ecc5f9887487ff 0x2d92211c54b0d72) (w 0xe6c29287670eca 0xc4c38980370526 0x149c43a84fb061e 0x138e41685430a52))) (q (q (w 0x111c292842b1779 0x1adc34a80ef0522 0x1a52306c8e90382 0x105c2928291137e) (w 0x2a5c36c860d0996 0x138c38d8761159a 0x15042b0850b0a6e 0x13ec41688750a52)) (q (w 0x19a441d84230912 0x14f433886450c36 0x2d412a802a8847 0x1c4c1818b2289c7) (w 0x191c0d0460d861e 0x1014215868d0d12 0xab422344098812 0xa1c5ef469592fe)))) (q (q (q (w 0x2ef428d89f304fe 0x2a5c43481c30d2a 0x152c42487770e82 0x150429487b309f6) (w 0x1ae643a82ed105a 0x9fc32283b30a49 0xece29e89f30ce2 0x70c35985c90da9)) (q (w 0x158428583b30392 0x13ec29e86691076 0x21d4176882d0a52 0x172629b86b90912) (w 0x1aa43238273152d 0x70c36b86cf0da2 0x219428583b30392 0x19a441d891d0ac2))) (q (q (w 0x1a541d284890a7a 0x14dc35c85c9159a 0x20b443a852905da 0x2eea1d9c42309f6) (w 0x8ea211c3b3174e 0x290434f45c98522 0x6fc0dd83250812 0xddc526836f034a)) (q (w 0x20ec48e870117de 0x14f433986690c0e 0xd41d28bbd0a36 0x1cc418386950dc6) (w 0x150429b876b159a 0x1cac27d882d0a52 0x1fac21187970ea2 0x21d417683b30f66))))) (q (q (q (q (w 0x108e50c85568767 0x191e0f682d50711 0x17a215fc219057d 0x1914553899313c2) (w 0x212c33486711076 0x27cc27b853d0506 0x47c5a646b98912 0x2368c0ef05a6)) (q (w 0x2c12000cb9d130a 0x4142833504c2 0x264c55384cb13c2 0x112c2b9875d1216) (w 0x16fc30387550e92 0x19a441d881d0ce6 0x60e186710c8a 0x3440a4801b02f1))) (q (q (w 0x11f200dc5c70b7e 0xb5c4a442858bc2 0x178603b81548b8f 0x261236bc0670aa9) (w 0x19c47e46d980ce 0x212641d89e080cf 0x21a633886450cd2 0x2444452808317f9)) (q (w 0x47c1ad82911482 0x1c4c379875f166e 0x1ffa47ec6d50d26 0x26c5c8494993ae) (w 0xedc4c98a1292ff 0xbec303883b0c8a 0x19cc334867110d2 0x70c244853d0d72)))) (q (q (q (w 0x1a0c31788b88d73 0x122426589e107f2 0x207441d87e487f3 0xfe624483f90c82) (w 0x202400e828311a5 0x177c1fc8b950c6e 0x1914265883b0ce6 0x114408081c90ce2)) (q (w 0x14f4334881d0912 0xbec1418376803b 0x18de2bf874687f3 0x276c341c48915fd) (w 0x15fc33487930f32 0x14f426083b30a96 0x158413485128fcb 0x158629b876684d3))) (q (q (w 0x182a434c0e90891 0x2bfc3fa49858b0e 0x20243a949bf8d72 0x276e334881d13af) (w 0x1f943d98949137e 0x4f403a86691076 0x14f4338864517f2 0x1b4429b85d2937f)) (q (w 0x1d042f48ae50f1a 0x1ecc485887f0ffe 0x26fc24484870902 0x181c3f2844b0a96) (w 0x2fe409e80750ce6 0x174e29e86710c8a 0x1e3624084730991 0x1ae44dfc5730fa1))))))) (q (q (q (q (q (q (w 0x14f43388645154e 0x12244df49e18f92 0xecc2e9874d13c2 0x1f9409e80750982) (w 0x13042b983b28ba7 0xa0c12289f2937f 0xf043a987f511a6 0x177c20c844f1012)) (q (w 0x19a441d881d0ce6 0x19c432284cb0fca 0x39c2b042458a7a 0x1f4436f81110efe) (w 0x174c29e8669048a 0x18e2122c7e5137e 0x26c52780b700ee 0x10843538bcb0522))) (q (q (w 0x15860e68741082e 0xf941e183ad0fe9 0x36c2b084cd050a 0x1bac3ff81cd01d2) (w 0x121c240887f0fa2 0x26fc122847f0912 0x191430d844b0a96 0x4f403a853d0ce2)) (q (w 0x435840db8ba6 0x1b645d789e08003 0x252400086b90d9a 0x20ec33985bf0ae6) (w 0x191455384cb0f1a 0x19a440e83910ce2 0x36c26083b30a7a 0x15540a342458fca)))) (q (q (q (w 0x2fe403986d9079e 0x1f443df86cd0ffe 0x19cc2df85730002 0x122433886450f1a) (w 0x13041d98245090e 0x63f2853d01b6 0x91640e89d70e99 0x1af42b0c8090d85)) (q (w 0x743fa45d3903a 0x19141c88aa71012 0x207441d89490ce2 0x156200ec53d0cd2) (w 0x1d9c18d85ad0a52 0x174c00e86df0a6e 0x15cc29e866909f6 0x36c26083b3048a))) (q (q (w 0x14f43f286690002 0x112c2b9890a8003 0x7600084c10766 0x32c22688590891) (w 0x1f440398b95028e 0x19c430d86730b7e 0x15cc24486cd0a7a 0xecc06d8001003a)) (q (w 0x276c29e40018982 0x2bac142401d8e9a 0x9161d686e481b7 0x22921c8c5730fe9) (w 0xbac59c844d8522 0xc6c16c872f0d42 0xbae27d8559063a 0x82410382b511f9))))) (q (q (q (q (w 0xda408982470812 0x2ef41d2832506d6 0x111c2b2886511a6 0x14a429585410a9e) (w 0x554381839105d6 0x914074845101f6 0xf241d6805d00d6 0xfac1f28af10786)) (q (w 0x131c06d83cb07d2 0x19ac1b3844b0a96 0x186c40e86730b42 0x6dc0d286710c8a) (w 0x72403a81cb0386 0x252400e87e50002 0x20ec26083b30ae6 0x113a035c53d0cd2))) (q (q (w 0x14f4334881d048a 0x144c5c2821c81b7 0x2f843818bcb04ba 0x27644ff82270e5e) (w 0x177c1d683c10fea 0x19a441d89490ce6 0x197c20e84190a7a 0x17a406d844f01d2)) (q (w 0x20740358419083a 0x72403a81c3036e 0x252400e87e50002 0x20ec26083b30ae6) (w 0x912035c53d0cd2 0x19a440e844f0386 0x39c3b240db8a7a 0xdac13382090f0a)))) (q (q (q (w 0x36c2b2886511a6 0x20ec33985a10bbe 0x20241e681b70392 0x207422784510086) (w 0x20243fa853d0cd2 0x14f4334881d00d6 0x15cc00e87e50002 0x229200ec4c10766)) (q (w 0x47c4888b390612 0x2f2c3bf82310522 0x1bf434d811101d2 0x743e886df0e4a) (w 0x69429e86690896 0x40e581c3036e 0x13041d985730fca 0x19a440e8560803b))) (q (q (w 0x72435e81c90a7a 0x763f28001003a 0xf1c02e8521016d 0x2f2c1d6809b0522) (w 0x1d0435380e90fea 0x15cc43f87d10dd6 0x13041d984890896 0x69429e86710c36)) (q (w 0x13143f281cb0386 0x1b32035c001003a 0x74244806b0ae6 0x13041d980010392) (w 0x11dc4e840018fca 0xd042b3401d88e6 0xf0c00f839e80d7 0x294c29e401f878e)))))) (q (q (q (q (q (w 0x354067859681b7 0x4465f1866881ab 0x44e21c80e30885 0x1e0c56488a11741) (w 0x43f083b30ea2 0x2f4429b88668413 0x8765cf82090002 0x91637e859d0e05)) (q (w 0x77c01b8a811779 0xffc1228b990626 0x19a440e88b5043a 0x1504293855b0a7a) (w 0x2d4c27d8a570a52 0x8765cb82090afa 0x1e643c9859d0d6d 0xc3c42287470ef2))) (q (q (w 0x14a42be855b043a 0x87610484fb14ae 0x2ef42168beb1645 0x9fc23f8b4109aa) (w 0x168441d8a4d10ca 0x19cc33481a50c0e 0xbb4198853d09ee 0x14a42a0857d0ab6)) (q (w 0x17c2122c4fb14ae 0x9145cb42478736 0x91610e820916a6 0x13dc13f81a51681) (w 0x181c2be8331149a 0x17c212ec53d0ce6 0x1dfc35a8267875a 0x186c12e87450f0a)))) (q (q (q (w 0xe6c5de853d0ce2 0x91413688450d2a 0xbb42948541043a 0x8242be855b14ae) (w 0x45d5420989f6 0x15cc39586d0843b 0x2e52122c0010766 0x112406580f516e2)) (q (w 0x1b0403983c50736 0x2b4c30d8701048a 0x14f41d686690ce2 0x2b245d087510f8a) (w 0x87610e80010766 0x13dc1bb80811789 0x16fc30381bb0292 0x1f82122c53d0ce6))) (q (q (w 0x8761048001043a 0x150c0a8814b06c9 0x1ecc52f8835063e 0x52e27d877b151e) (w 0x2fa45e8888703b2 0x14dc30641518afa 0xdc1d08bbd084e 0x1dec27d857d0626)) (q (w 0x2a3c2a085290a4e 0x1cc42c8bea84bb 0x9743c98761075a 0x2e7c5338a8f0a52) (w 0x19cc33885a10c36 0x82400081510a7a 0x20d2000c21d0afa 0x3bc49d844909be))))) (q (q (q (q (w 0x54614c857d05a6 0x1adc34a83ad048d 0xffc18785290f26 0x186c27d877b151e) (w 0x40a8853d0ce2 0x610e857d0412 0x874000825d0f31 0x91c1878a02848f)) (q (w 0x1cbc3cc8a45051e 0x8742be82090002 0x7640f2814a8003 0x52e1b3857d17a2) (w 0x2a0403781dd0d21 0x2fac1cd8bbd078a 0x1ac43a186f1075a 0x14a42be87530e9a))) (q (q (w 0x1c42123ca8f0a82 0xa1c34d425d83ba 0x2a040d281dd06ee 0xe6c5de82670dfa) (w 0x2a3c2a0877b05da 0xc265bd803685d7 0x2a0412281d30dc9 0x1f1c381807315e2)) (q (w 0x2ef417587af0fda 0x91c5cf83090736 0x149c2948541123a 0x1dec5478b5305da) (w 0x168441d861b09f6 0x19cc33486710c0e 0x874104814b0a7a 0x9ac292414b8002)))) (q (q (q (w 0x2a5c59c88710a36 0x1cc438786f114d6 0x2a0412e83c4848f 0x1af436186ab075a) (w 0x1cc578824484bb 0x1ebc3f687c70dca 0x109c123825d05d6 0x24741cd83a5177a)) (q (w 0xbb429485410d2a 0x13ec3bd8a8f04da 0x19c4303883b0c36 0x54429e86730cd2) (w 0x824000814b159a 0x29da000c21d0afa 0x1554308414b820e 0x1b640a3839f02a3))) (q (q (w 0x2045d942098376 0x91621b88da843b 0x91e10f812f059d 0xf1212ec0f70cc5) (w 0x69c0a3426d804e 0x164a18ec10705d7 0xad218fc08111ea 0x15fc3ce434189be)) (q (w 0xda630a83c486cb 0x42c02f83b506a1 0xe46195887880bf 0xece3ae83310e89) (w 0x1fea1dac4a31135 0x3dc4b243c98a6a 0x1ecc1e487f68797 0x2e6c50f43c98ffe)))))))) (q (q (q (q (q (q (q (w 0x133a1a5c34b0342 0xe9430f43cd8afa 0x2b9c21a8abb0882 0x29ca1f4c7870fae) (w 0x2ef422043eb977a 0x128424d83ea87ff 0xfa63eb83e907d7 0x118c1d384e50fd9)) (q (w 0x11fc24887050266 0x19a4445883b1292 0x13c43fb84350a7a 0xfa43f1855d0fae) (w 0x132a1e4c7870792 0xc0414943e98396 0x10264ae866d12e2 0xf1a227c0010f29))) (q (q (w 0x16fc30d81471466 0x1da2263c6730ce2 0x81429944f18a6e 0x6bc34645138406) (w 0x164167454f838a 0x15562c0882e80b3 0x1ca22b0c10717e1 0x2fa436445a18002)) (q (w 0x83c1a183848ba7 0x17c64e782d1061e 0x2a842a981fd0a09 0x14162c085550be2) (w 0xdc1bd8b411779 0xc4c4ba8551128a 0x17c429585270aaa 0x14143bd85290b02)))) (q (q (q (w 0xdee0008738806f 0xc3c2ad84df0845 0x2f9a211c581139e 0x1b243f887cd00de) (w 0x1a8c0838aef0002 0x130400088470d92 0xdc0f981a506ce 0x2aa45d4403786f6)) (q (w 0x7f41ee437b886a 0xdec18a81eb07de 0x160400a872914e6 0x2824250850686f7) (w 0xfbe3ed84351552 0x128455b8ae70add 0x137e21a8aa90a0e 0x155426f84f107dd))) (q (q (w 0x1554211837b0b02 0x10342924037806e 0x238c388874c86f7 0x1b6036877087df) (w 0xda211c8930e51 0x421144df929a 0xb5409e85d309be 0x4c1de4037806e)) (q (w 0x4b41c944238806 0xbf458b44df826a 0x15d2278c1c90506 0xc4c1a245058946) (w 0x141e23883ce8627 0x10f4150812d0191 0xa8612f82ba8193 0x2b5a15dc5350c51))))) (q (q (q (q (w 0xdb4114443d85ee 0xa4a1b6c28700e2 0x1084458429f853e 0x155622981468aa3) (w 0x155209cc0c10271 0x714190455581f6 0x34c229895e8adf 0x12cc2568b2288a7)) (q (w 0x174e00087688aeb 0x144a2f8c07313b9 0x1cf2306c53f086a 0x19ae000865f8a6a) (w 0x6dc27b469b8e52 0x19ae33587388d43 0x18fc29b86510e25 0x1a9e008800b002a))) (q (q (w 0x8140ff84fb09c1 0x1ce433586a6840b 0x70432a466b8d5e 0x1a9e20183bc8cab) (w 0x1ae638982d712e5 0x18fa372ca271095 0x28d415947058c1a 0x1c460ff80110406)) (q (w 0xbfc3898a350569 0x4410182ed05f2 0x4cc421472583fe 0x1cc60e28ada8e5f) (w 0xd7c1b881af0df5 0x440058015064a 0x1da609988ce8ecb 0xe161c282490715)))) (q (q (q (w 0xe2e23c8a35088d 0x24ca15dc0010575 0x94612b84e104a2 0x28e25481d90145) (w 0x2ae212bc4a11571 0x14d436547718936 0x1544a747798002 0x15614c82d112de)) (q (w 0x1e1608c81230c7d 0xdda190c1cb0641 0x17a23c3c2870366 0x11d42664799890e) (w 0xec44b47af883a 0x1f8e25786848f8f 0x1f9621089130641 0x2c823f6c53d1009))) (q (q (w 0x1c2c3d08229068a 0x6940d381bb0bbe 0x1d043f68b950ce6 0x1f440398805040e) (w 0xaac156875d0dd6 0x2de4065820f01ea 0x21da156c8050d9a 0xab640282ad0a6e)) (q (w 0x220a385c535100d 0x1cc50e42ad855a 0x1a405d858c8e83 0x1cc26347a180c2) (w 0x1fd621c8a3c8fdb 0x27fa3ffc08115c9 0x438548098102 0xab640282ad0fbe)))))) (q (q (q (q (q (w 0xb960c182e50311 0xdda1efc3df073d 0x1a12385c2ff037e 0x12bc5de46858936) (w 0x110c01887a890b3 0x7944348a6302be 0x21960d98ab08f53 0x110c01c8bf50d09)) (q (w 0x21bc22148678876 0xe84224487788f2 0x10bc2148b22910f 0x49408d86669127) (w 0x225e25683fe8ccf 0x199a07cc00701f1 0x2252333c4350072 0x14d43ba48b58432))) (q (q (w 0xc4625b831091a7 0x216214fc29f0705 0xe9c1f84859896a 0x174e2e988d287e3) (w 0xa3e14789751689 0x21e2469c17510dd 0x88c3b048db84c2 0x1564417857f05da)) (q (w 0x191426488770eea 0x14f433986710c0e 0x21de221886f0356 0x163247ac13308c5) (w 0x133247ec06900c2 0x840a440db81b6 0x7a010c0650152 0xcdc2b3401f8c12)))) (q (q (q (w 0x12d459140a98922 0x15fc1474609895e 0x76c04d84e2851f 0x6c4265428d851a) (w 0x12cc4dc49118922 0x9a42b245178a2e 0x15962b9883884d3 0x27323b4c1cf0ed1)) (q (w 0x230446d49138b1a 0x19a4120883b0676 0xcdc51d853d1782 0x8b246dc4910362) (w 0x2f42cb80d10a6a 0x24ce1e78149028e 0x1d8c49980730e85 0x19cc2df803d0ede))) (q (q (w 0x15fc1c349338a7a 0x1b543ba832503ce 0x24cc23984711182 0x1c4c29e86691076) (w 0x106446d87610362 0x2a9c26487630ede 0x12440da86930362 0x15fc52243879222)) (q (w 0x236e07689408ec3 0x21e2499c3a51235 0x2ab444b4485890a 0x1176333843508ba) (w 0x2ef42a0883f10ed 0x1bcc29a87750882 0x11fc24d86090ed6 0x2ef41d0845d0eee))))) (q (q (q (q (w 0x1d0a22ec4350882 0x23b43b684e90432 0x1b6c230875f074e 0x10d4556866708ba) (w 0xffa22ec7730cce 0x2ed21ffc49b0942 0x3041ca466781e6 0x30655b8abb1136)) (q (w 0xe5624888bf155d 0x2d823a1c4911585 0x22ec591475f8b06 0x4c42308ac70772) (w 0x1d9c1c386f30c12 0x229c44184350cce 0x1acc29e86710c8a 0x3e21c3c77308ba))) (q (q (w 0x26f44f640f9801e 0x1acc36a81bd0edb 0x220c1c387730196 0x1a4489477588ba) (w 0x182437980fd0ece 0x52401f877508fe 0xe1c36a81bd13da 0x19cc33885bf0c8a)) (q (w 0x1acc3b787630a7a 0x220c065877308ba 0x1284591403f914e 0x69c3b643878936) (w 0x117406587730d66 0x1a4c44988c28c13 0x1acc4f681a50372 0x24620dcc0cb08ba)))) (q (q (q (w 0x1a4e037869303ba 0x5240d280c31589 0x118420787670d26 0x19cc2df81b901f6) (w 0x1acc30486f30a7a 0x5d4065877308ba 0x1dac1c388831646 0x5d443388a7007e)) (q (w 0x30e01f876b08ba 0x30c36a8ab90ccd 0x229c01f876b070e 0x2f0201fc4351106) (w 0x9041ba40c38662 0xe1e50b853c8373 0x5ca22eca291399 0x1c7433940098012))) (q (q (w 0x227c2ba46098a7a 0xfe01f8777086a 0x2c141bb83331605 0x22ca2bac1c913ca) (w 0x14fc2b68abd04f6 0xe4060888284f7 0x1c4c01f80c1886a 0x199e20c8a50807f)) (q (w 0x232349c57304f5 0x2eb2046c08f10d2 0x512047c2e30496 0x34c37043ef87de) (w 0x247458746b38d7e 0x17fc411883b0e2e 0xe8c04283f48dab 0x3f408189fc810b))))))) (q (q (q (q (q (q (w 0x16fc1bb81470506 0x14f427b86730c0e 0x38c15a46f3835e 0x1cc54c853c8e27) (w 0x1c762178b768e2f 0x43b1c5350eb5 0x83c18c82b48ecf 0x1db63bc86be8ed7)) (q (w 0x1d3a3b7c5350e11 0x83c28447758ece 0x18f410789968a13 0x6bc36747778686) (w 0x237c39a8960907f 0x14e440147358532 0x1a7c0d9870090cf 0xb3414c82de90ef))) (q (q (w 0x3b41eb42df859e 0x38c12e40dd81ba 0x976143870a81db 0xa368c85f0da1) (w 0xf5425d400381a6 0x27bc2c6470b87a2 0x4742f0458d8db2 0x1a6c306865e8bc3)) (q (w 0x1c945e0469b868e 0x5400087049127 0x1c7a382c0110016 0x2a4433a41e983d2) (w 0x7141b185790956 0xdc43b2872b034a 0x19cc30387251126 0x1c6c382873d0a7a)))) (q (q (q (w 0x4411a82390cd6 0x8d619280150016 0x1324265847114e1 0x5a40cf4239954e) (w 0x1c7e2bd8ab286c7 0x3b2392c1270f09 0x7745d240ed81de 0x1dc621d87708ecb)) (q (w 0x2b723bbc3490eed 0x2ccc5a647858afe 0x229e0e788ce9127 0x1022181c57f0605) (w 0x2ccc39a44098b06 0x156e34a855a8e6b 0xa82116c3e10459 0x4f41f742a1867a))) (q (q (w 0xf860e587e4867b 0x8221f7c0730de5 0x9bc0534209871e 0x25e2053c0b90162) (w 0x8d41ab426f86ae 0x109c20a42358d36 0x1a561188962871f 0x2ae234dc5791119)) (q (w 0x6fc55846f38946 0x223625284d28fcb 0x88a45dc433146d 0x1d6a45fc337140a) (w 0xf7c1e248c38002 0x11ac59343df878e 0x15e40ce8aa516c2 0xf7a235c4ab03b2))))) (q (q (q (q (w 0x192442448cf930a 0x15b2424c5b50b7e 0x2bd2476c5450962 0x14c442249138232) (w 0x25ec41087f29233 0x12c16687cf0f16 0xde403d87090916 0x1fa43ad82b10796)) (q (w 0x75c0f6815b12a2 0x256248cc91902b2 0x1144318861911ae 0x1c2424587cf0cb6) (w 0x7b40eb87e90d4a 0x246407d875b03e2 0x260c49b870c83db 0x2464225873d0316))) (q (q (w 0x2c7a228c1ed14c6 0x57c228870912a6 0x1e2a0f6c1ed1232 0x254c38644519226) (w 0x235e39e815f14c6 0x244e03c80770c51 0x18a249bc92d132d 0x200a4a0c1250236)) (q (w 0xb0441186690a7a 0x44429e4823865e 0x208c10c87f28223 0x1d6c58f870901f6) (w 0x1dc386482388a2 0x1f9435281ef02ae 0x1d6c39e832f0daa 0x1e7c09e80250546)))) (q (q (q (w 0x11ac403494585ae 0xad2235c3250662 0x44c4894949841e 0x253607781d902ae) (w 0x62429889490119 0x1ba443484430062 0x18041b787e505da 0x25343528287151a)) (q (w 0x4f4012815708d6 0x3bc3ad82d70f3e 0x1fca018c1d91006 0x94038828715ee) (w 0x1d6c16b879f027a 0x1f3c29e86730bbe 0x288c403408d9006 0x23435284330d36))) (q (q (w 0x3ec29e86730bf6 0x9416b879f0062 0x2c7a018c803027a 0x10dc422408d920e) (w 0x11ae077888686df 0x1c24352832f06d9 0x1f3c0d281ef0f16 0x1d6c46b878f0146)) (q (w 0x1e7c10389e305da 0x1ea40f6893b1286 0xdbc2358b270e7a 0x14c407784490226) (w 0xdb632887dd108a 0x1f7407788231289 0x1c2416b879f0ca2 0x2b623c7c36d0062)))))) (q (q (q (q (q (w 0x1a9448980990a46 0x7940fe86d510ca 0x1cf4386878f0dd2 0x11ac59380ef0546) (w 0x19443ee811306de 0xc4384832f0eb6 0xb5c3cf813d004a 0x11241d287e906da)) (q (w 0xcbc350403181de 0xe6c40f87f28133 0x1f743fa87090916 0x1f3c4a08629163e) (w 0x57c07d805d12a6 0xc4077815914c6 0xdb632887dc8227 0x4f4012846b8222))) (q (q (w 0x44c40182d70f3e 0x1c24077808c8a47 0x5dc142408d8a46 0x2ac48783fd08ca) (w 0xc8426583c7099a 0x1a9432d81cb050e 0x55c02e89151226 0x16ac30d8645011a)) (q (w 0x14f433986710c0e 0x3bc3dd87fb0f9e 0xc416b879f0eb6 0x200a046c1131006) (w 0x1c2416b879f08d6 0xbb443d89128157 0xc427983710d4a 0x17fc5f1836c8227)))) (q (q (q (w 0x2340d2832f0226 0x2ac0ad875b0e12 0x24641b6411381de 0x44c3cf415781de) (w 0x1cd2055c0ab02ae 0x2ac3c5802502ae 0x1142012c0ef027a 0x2ae012878b01d6)) (q (w 0x255409282ed1509 0x44451c87dd06e2 0x1e7c19780fb01de 0x53c38481a51006) (w 0x2ae055808d004a 0x1f744aa83a51281 0x53c07780ab03da 0x2b7a012c08d004a))) (q (q (w 0xbe07788db005e 0x132c23284770f31 0x14f4338864501b6 0x106c3c688788157) (w 0x2b9419680ab083e 0x19c4303864509e6 0x14f417d82f10ce6 0x1eec3fd880313e6)) (q (w 0xa1c37481a50062 0x75c3cf81cd0eb6 0x23401281d50d4a 0xc4368878a8063) (w 0x1f72012c0250e7a 0x9607780251106 0x1422018c1d50bc1 0x3fc4f6408d8742))))) (q (q (q (q (w 0x181c57285930102 0x14f433985bf0db2 0x19414440ab8376 0x164c04085eb1726) (w 0x22f41508bb3045e 0x42407f86070bf6 0xe1c33982f105f6 0x2ac0e4853d0186)) (q (w 0xae42cd83870212 0x2ae43f84c880cb 0x522061c073101d 0x139a06dc1430dae) (w 0xe8c22441118432 0x53e14a85c88227 0x2b3a0abc3370729 0xea445841778662))) (q (q (w 0x120442941ed8832 0xdb604389028513 0x132a1c3c43309a1 0x82c38a43958832) (w 0x1dcc01f85d28417 0x97c13284ea807f 0xe8e04480b484cb 0xfca117c32d045d)) (q (w 0x103c58c425984b2 0x2dc1f68090878f 0xc2c04782790f7a 0x27544a1408f8c7a) (w 0x9e616b857f061e 0xfb607587251021 0x2a9c265824107f5 0x2a413088c10676)))) (q (q (q (w 0x181c41d86450446 0x28ec33986690ce2 0x24f2054c337036e 0x18f401f4241894e) (w 0xc3e187803e84c3 0x192a088c3310221 0x1d6c3e78073075a 0x24dc10380250d96)) (q (w 0x1ff219dc7f3042a 0xfce3c587091262 0x154403833b0ac2 0x26dc3e080cb0c52) (w 0xb4439e863d10f6 0x1e2c50d86e90532 0x1d5a02ac0250d96 0x3ec1e583f3092e))) (q (q (w 0xb444a782cd100e 0x277a19dc78b0532 0x38c4f543f3842a 0xff603987ce87f7) (w 0xfec159820707e6 0x1541a4833b043e 0xb4401286cb0eb6 0x156401878b0532)) (q (w 0xfec159803b1235 0x1f7414c8135138a 0x224c22f83fa8077 0x10d401d896f0596) (w 0xb4414c80550fba 0xff40a2403b8f16 0x18f410782ae80ab 0xcee39e834f068a)))))))))) (q (q (q (q (q (q (w 0x1c2408281a71051 0x9436583250676 0xcee06580f50dd2 0x1743de8033011d) (w 0x209c03681470d4a 0x24b418683250e7a 0x271c0d3810506f2 0xd1438480250d96)) (q (w 0x1cf415882b311be 0x152036c03b0eb6 0xcec0364055904e 0x234009406d8076) (w 0x2ab438483450fc6 0x32c02a80fb020a 0xc9401286cb0e7a 0x18f410782b6811b))) (q (q (w 0x23e39e834f068a 0x69c41383fd028d 0x23c384433b820a 0x1b2c046833b011f) (w 0x1ba2046c325004a 0x1822046c08d133e 0x1b2c04687dd021a 0x23a046c325004a)) (q (w 0xc9401286cb1356 0x14c404683fb15c2 0xec3ad806d0a5e 0xa7444e862880db) (w 0x19bc3a0408d8a62 0x10e426e8446811f 0x23415983cb0c52 0x95c009408d87f6)))) (q (q (q (w 0xcfc02a42578ee2 0x110c38480cb020a 0x1bcc4038ab9094a 0xec01286cb0eb6) (w 0x1f3a02ac435011a 0x3d437481bd172a 0x9436587e90196 0x945ca86ca8677)) (q (w 0x1914487845c8693 0xfce29e86710c36 0x187410c85df12ed 0x118c1d383df0fe6) (w 0x173c30883f31392 0x34404088850b2e 0x1fec15181bd0692 0x1cc21a803d0f76))) (q (q (w 0x41407d87e90f9e 0x20601286cb01fe 0xa6c1a4c2930701 0x271c37482b103a2) (w 0x1cf408287090102 0x20601286cb0676 0xadc103808f0fe5 0x17c2047c0250d96)) (q (w 0x20404789c7037a 0x1543f4833b0f9e 0xec01286cb0eb6 0x17c202ac08d00da) (w 0x6f4040c7cf021a 0x94365875b0fd2 0x1c244208408811b 0x23e260873d06ce))))) (q (q (q (q (w 0x1cc04786f70639 0x1f743ad808d0f9e 0x94365803b00aa 0x23e39e8348811b) (w 0xa6c04781a50101 0x271c37480f50562 0x1b402a87dd011a 0xec01286cb0eb6)) (q (w 0x15619c89b48077 0x3442df888511f5 0xfcc29e8b950ce6 0x2902036c073037a) (w 0x26c0e7819f02fe 0x23616987348103 0x23e218850107e9 0x26620bfc0010f85))) (q (q (w 0x5344a9419f8966 0xce62fa8ab4829b 0xfa19dc1eb09a5 0x104c0cc43498a6e) (w 0xb4401f4381833a 0xa7e14f858e85a3 0x1f3a1f9c9c3007d 0x286c01f43fd8a6a)) (q (w 0xd242bf8ba68827 0x87c04b827c8837 0x9f620d83fc812f 0x1f521fec0250d95) (w 0x43e9441b8002 0xedc5978bc6883f 0x117e2588a8a88a3 0x1872232c7370b19)))) (q (q (q (w 0x1c40e58b69054a 0x11ae07487a8854b 0x22b2240c2fd0bcd 0x23ea258c49110c6) (w 0x139e3e787090362 0x30a275c8d90311 0xa7438944f38922 0x14be089800c8a47)) (q (w 0x18142a6824306ed 0xbf42db85bd0cf6 0xcfc0d5882a8487 0x3bc01f41ab8922) (w 0xbf60db84b081df 0x2fda258c10d1491 0x2f4c009458f801a 0x14c421f83408b57))) (q (q (w 0x2c412680908683 0xbfc44a4091816e 0x3d401f424d8376 0x139e08284e6887f) (w 0xc7a2c7c0130b1d 0x2cc22e4cbb30212 0xc9c11745d38376 0x17860a78a4e845f)) (q (w 0x17ae34888e316cd 0x2cb2186c30d007d 0xb9c2a445f1895a 0x83c18582ae85cf) (w 0x206c20688b28a93 0x225c13d45f58966 0x43a784350bea 0x1d8c3ac870f0aee)))))) (q (q (q (w 0x79c14b8a9e84f7 0xe2e1c5803e8beb 0x1d6225cc4b91745 0xd2213dc75d04f6) (w 0x8cc2f043498ca2 0x18ac0e787690c42 0x9945d946098e1e 0x5c2132cacf06ea)) (q (w 0x6c11b83df0f42 0x68c5d9822102c2 0x994192833505be 0x16442f486230c16) (w 0x1d1c0e48bf91326 0xf6409e87550e92 0x222c339860707ee 0x19c4322861b0cd2))) (w 0x6e36987530a7a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,10330415388002196004872),(2,19949194611138482535448580),(4,65892360838755939798581381),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,11149401732042756646822739806225844742117788417453741480149017),(14,168797668231353639991157475904853425307652),(15,14648192019188727488582),(16,693328631907169929454030012421),(18,138550613057660),(21,515044718053547161499015979150),(23,828761847507263621),(24,6789117975588439728263),(26,108313439338637),(27,139103321989303),(28,1720453),(29,9298028309044913995897),(31,1474612),(32,196819493773319),(34,129659876868988179732037639),(42,51510160965147787008143367013698682896),(44,7342659925882862485639),(47,31133308234798268361678855),(49,10920801280799883444231),(50,314473343895676560885011423257),(51,10330415394599735599109),(53,14093884489946221633567),(54,21103948867120188807617410311779491865),(58,548888),(63,10201727113),(64,549708248595942827329437540497),(66,1062963875027230853),(70,7084373982552347820180),(71,1139523418821107852),(72,515044717463179285298995593348),(75,71938096854073946101915783),(76,4464548950739721314335),(81,8301967165713808564359),(83,515045321926098099812703469702),(84,933445176927096136221992689695),(85,106394844035934000012558368),(96,14899929250),(97,240188780772654411993527296020),(100,968374535534575763),(106,15089733919008555704326),(108,8228216236355917185054),(109,1012719580152844817852717539348),(110,932334193576419462),(114,55616491367525793297211525),(115,1139511323186667673),(117,100617461899397),(118,99515802632216),(119,10268876852),(124,810733705035423879),(136,4685968447310448222249),(137,13758529669),(138,1148557006153949346),(144,122060220391577),(149,968361341193584760),(156,7895918115861831000198),(165,1860034479557697561),(166,6789217054780443140229),(167,102266460979345),(168,11990775497364351410180),(171,572010485164548127),(174,828758000156278937),(183,837758051981418645),(185,65892360838755939798630540),(187,96718751479049958212427805),(191,139102583201864),(199,38386863039891104856227862),(207,1148540514956050552),(213,4685909894467307167773),(218,12986944728737324982289),(220,11806208975238846586912),(244,1148541614937055377),(246,29319919505397218072068104),(252,16845930644),(253,869296445055221784),(254,140752589545632),(256,7121271975400583823510),(258,16980148387),(260,5679290113561439890989706759053320),(261,6004316230795595622210219781709828),(265,98967590576260),(270,2150098845719558013830939430526982),(272,11678310534),(273,11806488200064943783967),(278,307041169708493862060008423452),(279,14352044306644888641580),(282,1148522920622260345),(284,479138343962291102634094280808997119688736),(285,102266259734690),(288,1153061707440578720),(289,10367633169960086642720),(290,140202430685341),(291,7010587004609718640775),(292,105015844151461),(294,38388006751547118584045593),(295,77380587377135658739187872),(296,8338811121962176454804),(299,1013428127752880263),(300,130302598029444),(302,11806479192864413949969),(304,869298643609600052),(306,549955794387681479532407685971797107539997),(307,99135717629532080812924953),(308,14094960859603549274190),(310,12101392913610580230149),(311,9445881505702342918306),(313,824258249356419222),(316,139101174407321),(317,12953042984),(318,12953002056),(322,307041169708493860410606764060),(324,3579082731498989207584),(326,515044718680813029445344657553),(327,139101174374562),(329,106115355779234),(335,77378373754336014711054498),(336,1396185707164606511),(338,1967574491354084945538468139933713),(342,17047003262),(349,657599221734514775),(351,495452587550908438),(353,31133049917342388060495894),(356,1333088032240345093),(360,106115288719412),(367,7084405508850123473046),(370,623979814880775734392358338700),(371,1144052860663316669),(372,981889732597473426),(373,10330316308810393894920),(378,96725429056282854917668884),(382,4685909887870908629023),(385,76473265890690621108625570),(387,1139514621721690274),(388,8707881131768569897140),(390,106115556941876),(391,139101174472756),(392,9408807857625500999837),(393,9334921801041160978591),(398,10330568511489306730504),(399,8215069157966257656968425051930630),(400,11806353092076122742801),(412,572010482681241625),(413,1153045214564720797),(414,1261087062178840596),(416,1067469123385524405),(417,869299743725289634),(418,869299742987010207),(419,1148524020670759074),(420,14429659257),(421,42540427864450746671282334585368789137),(424,28412966809682178847457288),(427,1148522920622260386),(428,77075699505508196780597405),(432,1148555357825917087),(433,67102393593621030745907342),(434,141304223694912),(436,1855523183349235720),(438,7674624745370176069774),(439,14698324121),(441,314463066513419193756636413983),(445,9445795929614452318384),(448,7637807818416556556438),(450,77378373745327715944538272),(451,123709957603473),(453,63475837256996001871011892),(454,80273342496835),(455,8781663611061588770958),(456,21103644591356310488466182758950354988),(457,887298196832829572),(458,12986944728737727979552),(459,950348591616016516),(460,124809201172684),(463,178125984538628),(465,62871706577752443885592718),(471,3468379739159299039239),(473,1144014365272825896),(474,140202833797270),(475,11806488200064071442464),(477,14362984647),(478,13826056326),(479,14362927238),(483,1630351),(484,7181353014),(485,101167217918085),(486,139103322226896),(487,15053020595190753755202),(489,923326993851793540),(491,932334193106534532),(493,986377388634980484),(494,119860593524899),(495,12102523318769606000644),(496,29319845655362830996938769),(500,12986944728737795022865),(501,15101321431),(502,7010591510958527684694),(503,20106723552424035064771149813984206852),(504,1148538315932352583),(505,9408839382824301903924),(508,11806208965891655467037),(509,1135006621899997308),(510,138550612819992),(511,123710025162962),(512,13209454080476232409120),(515,1153061706366836926),(516,68009198625297191075578015),(521,106115154288692),(525,139102583201894),(527,1139533865389334624),(529,119860794851527),(530,262472305868950137102397882384),(542,4685909879623765975069),(543,10537312308),(550,42207532655818064186526380050776989832),(551,1139528366354800704),(552,1000352270494106844472881258528),(553,255041944922882352690147565590),(554,12618036868861838041110),(556,554664542999747723825853546654),(557,999917328870785158),(558,65803925514002631188444720421774032925),(559,77077101530108795473338518),(562,65969876568185734030741041998471602201),(565,1013411082101039257),(567,1148541614736162970),(576,123617277219031559224901678),(578,17614238573113873849913672600012554271),(588,2555846082063747991168796903096350),(600,963857185367072791),(604,77076658808251026444042385),(611,7647018130941633255795549609861128),(619,1153045214095073440),(623,7932987261437885997188),(625,515044718533180521813973803150),(627,5679698658559412654551315064807449),(629,54710313534170732180963468),(630,12101424440460393652249),(632,309514328670750137590145556488),(633,2576106207839370768051042945015828),(634,1139542110049312935),(635,544971293200973856),(636,213312571277356),(642,1148557008301646014),(643,1010196854899879905402200621122),(644,1017926228882399405),(649,16778936483),(650,1153045214564393105),(651,140204712845519),(655,139654017433774),(657,103366241058963),(663,119860593066117),(669,222109671292980),(676,869295895300423853),(679,711647910324084761),(680,29319919442341872734969864),(682,45640750111584737416126472),(685,9445872506201481707701),(688,4685864824934183936020),(689,60150848751903525773131908),(690,17114833101),(695,11806208974137992618001),(696,9408663735839751307384),(698,3568289390562598732611920067987327424508715033),(707,1751936540138848260),(708,11437553313091718209561),(709,77078245444448234050519202),(710,8052809885368284702762095335383058),(711,981900731069595794),(713,1823994134176776196),(714,123709488029855),(715,1842008532686258180),(716,6789226077373397647508),(717,1491011),(718,3800421132487614603289),(719,314467903397401870129397424169),(720,139102583545977),(721,227055460081734),(722,14499618272979467206722),(723,1153061709319487663),(724,3481873),(725,113263389081735),(726,14094344349),(727,1445703313504264223),(728,212945636025492529259076435972),(729,1148557006153965730),(732,3449113),(734,3514649),(735,3547417),(736,3318043),(737,3350811),(738,3416349),(739,869298094323531929),(740,25577460692159741781977912399438903222636397125650),(741,3547423),(744,3350821),(745,702640711069343769),(748,3449129),(749,3481897),(751,3547433),(752,62871005538427247334113413),(753,1783483730447679532),(754,1819512527466643500),(755,1842030525603495980),(756,14942340130748496445506),(757,99137230307582121404071961),(759,3416373),(760,9408843898520101027880),(761,154485075001366),(762,7674768878700193783944),(765,3547447),(766,4685968447312595968073),(771,3547457),(772,36890438116134571147959118529842692136),(774,140204712845475),(775,3318085),(777,3318109),(779,3449161),(780,3481929),(781,3514697),(783,80273342496875),(784,80273342496808),(785,14610298737421724516418),(786,80273342496840),(787,864771401797632064),(788,1134987379439861884),(789,100615985537171),(790,29319919473868721810046984),(791,3449175),(793,3514711),(795,141304223236136),(796,1143994578694602878),(799,963850593599782998),(802,3514721),(803,77378373754333265394868369),(806,828761849185149061),(807,3481959),(808,14429888665),(810,12986944728737324965905),(811,32947139699609123953328172),(814,80273342496870),(815,16912769145),(817,684627416702812184),(818,1008886589873487968),(819,12986944720490987782175),(821,1335320),(822,77378373745326614956474527),(826,657604719426961424),(827,572010484359241759),(829,3416445),(830,80273342496888),(831,38387453479834795660148768),(832,7010591510958326554777),(833,15237582618668124790857),(834,123709756727446),(839,215421213909605466986906886161),(841,140204712902818),(842,1135012671898640540),(843,17114603727),(844,119860593524856),(845,1148541613997547673),(848,4464548950739855573023),(851,14027382918),(854,8301958157414907936913),(857,7895909108658213396501),(860,106113812078644),(861,7268841412844082880644),(867,69827109306430),(876,10330361346456203501573),(877,122060220588185),(878,824242854582845560),(882,2576128492272046993798201755557932),(886,8301904128514842706080),(889,1148541614467727495),(890,819741999438700567),(893,711649014467035166),(898,140204712419449),(901,1144037465621446861),(902,815240603264663684),(904,101167217795100),(906,10920936384940078211079),(907,4464440867097980248089),(908,1148557009174143198),(910,68009641311112967805321352),(911,140201625657503),(912,69824827285535),(913,1396172513025007638),(915,1477295581642145800),(918,12618036865012607426579),(919,9408807852129016660127),(920,10330469437794794242065),(921,1148541615004549255),(925,140202833338513),(927,1315079681783144452),(928,89464311009554755215458329),(929,12987079838376688607257),(933,1148557008301383839),(943,123708817023136),(944,139101174349986),(945,16912425000),(946,8301967182756440096913),(947,8120885288),(948,549710363957796167558068674705),(949,1139510223473844372),(950,117657945710616),(951,138549069291550),(954,14362288168),(955,869299743725363362),(956,83571004596248),(957,16980385980),(958,633902378470167539338148495518),(962,1139516819469754525),(963,11806208974137992667153),(968,140752589668559),(973,20856405592772658254225414),(978,6789217058628868120709),(981,1368207),(982,8301904129062719357064),(983,12987070831176427577376),(984,9334921797192467628192),(985,2089213),(986,12102009949643973640200),(988,824258248752439446),(995,1351813),(997,77077322859522378201014422),(1004,440756830163169145189180882972),(1014,7647018130941633255795550213898265),(1015,9408979006507244077215),(1020,139103321890973),(1023,435579043268545366038795617218795504050182),(1024,45943830283361617287807000),(1028,17613609744133712665672854680073576454),(1029,12987070831177568067609),(1030,240188780329932567419241570324),(1032,855785096552554646),(1033,1720444882952577055),(1034,3579060201952221798408),(1035,12618009843414641926169),(1036,869298094323679385),(1038,3383639),(1040,31133308234815862091358230),(1042,18740379517029239962648584),(1044,2287643980713353723924),(1045,4685909895569302077472),(1046,17181942010),(1047,17181941979),(1048,3468379716618840883220),(1049,2056340),(1050,140754468831380),(1051,1153061709319749822),(1052,140754603188429),(1053,3383679),(1054,689133764974657566),(1055,5829873724570430832665),(1057,9408663734191356371094),(1058,14094344345),(1059,725145517147291678),(1060,1265581320789680160),(1061,14905541226988472623148),(1062,623979815286658158755778363540),(1063,17114833084),(1064,7121127828872801714200),(1065,3579091739247999762464),(1066,9408978992213727133853),(1067,38387453493361538668937248),(1068,122609976516767),(1069,9445881521098123124895),(1070,9445881521097653362847),(1071,1148518522441425049),(1072,2892097),(1074,11806208975237504294929),(1075,16912416821),(1076,13154623641),(1077,176475777458214),(1078,57429843203460139597349006),(1079,84122639171612),(1080,1130507972356915350),(1081,84122639728692),(1082,17181941948),(1083,8264852992934283845665),(1084,262470492037476332793191841836),(1085,103366442524819),(1086,896315842521899142),(1087,1144031963700273247),(1088,77380661164109754017243289),(1089,1761428),(1090,14647012062339038109700),(1091,1679508),(1092,2629753),(1093,3383655),(1094,1153045214094688415),(1095,227056533954630),(1096,194070111248406),(1097,9371774752393350267028),(1098,4685765761687045324832),(1100,14094073989),(1101,14899929238),(1103,1720525),(1104,4686017986906349297705),(1105,2629929),(1106,345764107516461582118808967110381446242440),(1107,549700692145365843257385468049),(1108,711652310518341665),(1109,3137879),(1111,29319845686892427106058248),(1112,29319919473868721944264712),(1114,38387195094810625283792928),(1115,828762948898160788),(1116,1540300898059345990),(1117,8301823051074750234764),(1118,11806488200064608370720),(1119,4685896368825353633823),(1120,1720444883154198590),(1121,68177841807400),(1122,1589806406750928928),(1123,29319919527907518889558048),(1124,1013432525396369528),(1125,24181209932205710035435528),(1126,1261090910939324424),(1127,812110731250258845107149127684),(1128,10330613552982870114321),(1129,86321931657268),(1130,846777897297813668),(1132,851279847053607069),(1134,90719910961286),(1135,828761849185280148),(1136,24181209932196912868540424),(1137,79169736351753),(1138,29319845686869884097691656),(1139,19647073881740212246355976),(1140,864776896871931929),(1141,1337586683192967176),(1142,1153061707037786271),(1143,10330424401798990340103),(1144,2629913),(1145,1153061709319880894),(1146,8191322758108935544991),(1147,1720341),(1148,180758892994059742028757147670),(1149,10330505466592283009046),(1150,14647043593583743614985),(1151,846764701547470995),(1152,62870636653085369849487502),(1154,67102504256071074493677710),(1156,4685909879624235745311),(1157,1144031959606616104),(1158,6567757048903082606739),(1159,106397573627091220791820296),(1160,12987079838375883300889),(1163,8080520668986331078804),(1165,14430011540),(1166,1720444882482896927),(1167,10920801280799883444249),(1168,633883637795502616463772221585),(1169,7674633752569565028488),(1170,963857191877664901),(1171,14430027926),(1172,968374535333118072),(1173,79167588868105),(1175,9445881521098324369567),(1177,14429618309),(1178,314470321470415540720478142508),(1180,139104060145843),(1183,1153045214363574432),(1185,846777897163571353),(1187,71937838568131166416920721),(1189,544983388365709337),(1195,9445881521095975510191),(1197,138553498476640),(1202,828761849185075333),(1203,626473526762809314453939830934),(1204,77075810226509984157679766),(1205,6936718953624775065733),(1206,15033409632),(1207,1148524020133961878),(1210,1139516821281816738),(1211,89471283784231328468238340),(1214,138004548583588),(1215,62871669679760696973426833),(1216,9445881505701604638879),(1219,12986944727639021322271),(1220,77075699519013497903227025),(1221,1139531116677685405),(1222,968373436358566035),(1223,1396149973036507155),(1224,544961945942654984),(1225,12987079838376621506589),(1226,139100570427549),(1229,140754468438203),(1230,9445881522747390566559),(1231,14429888669),(1232,1612345296145539113),(1233,1004420928095117432),(1234,138552827387990),(1235,1148557008100139198),(1236,869299193969549462),(1238,9408708772937214402710),(1239,210015244132399),(1240,532343536812187386926017486856),(1241,7084396500551222886548),(1245,77380661434336727245512824),(1248,140204712902846),(1250,9298127387684947132540),(1252,9298163434072474353694),(1253,1153045214564819104),(1254,65803925514002631188525785215066701853),(1256,168797668150216573936684183442075429158916),(1257,66525352976425),(1265,108312969494662),(1266,11806479192865621934111),(1267,59847953106111429574983815),(1268,14428971029),(1270,544953148775776276),(1271,10330568516987066195975),(1272,118210654806173),(1274,7932955736241568268447),(1275,633901471665090839272347369502),(1276,7637744768021773295756),(1277,855784546460033047),(1279,14905446628855839596585),(1280,140204712566957),(1283,314467902216666120478404116488),(1285,9408979010355669147810),(1286,1724914395572043808),(1287,122060220711062),(1288,4685896368825488080928),(1289,519972560299795235629690440237428496515116),(1290,19647332235236435579535368),(1295,9445602264933595340945),(1296,7748333607848509722282904150597726),(1298,1148541615004549240),(1299,122408425186410819356295234),(1300,119688342092277903713206338),(1301,238048428613670),(1302,29319919527907518755242016),(1303,12987070831177568362525),(1304,1130504673687797908),(1306,99515802632220),(1311,7564011834922329342097),(1312,7674633752569565028492),(1313,6789217068525882196125),(1315,711647912471830561),(1317,196819494248527),(1319,7674638256168252850309),(1322,12986944728737324933137),(1324,139104060186781),(1325,3579091739247999451158),(1326,999917328870596761),(1328,7121289988698641997972),(1329,828750302635262087),(1330,62870636653085369849487496),(1332,12986944724889504325663),(1334,6862963503626974257287),(1335,732917934022602877949127720968),(1337,1761476),(1338,7121303500592538968104),(1340,11879637126),(1341,118210789040263),(1342,4612122917624860639254),(1343,15235317908),(1345,981897982155882520),(1347,1153061707239112879),(1348,3579082729297818148893),(1351,16980590817),(1353,1139534415682330769),(1354,68009715161149554038136982),(1355,1153060604975890594),(1357,1153061707440578750),(1358,11678310543),(1361,84628017435291377369079833),(1363,1585320401457225760),(1364,1761413),(1365,1253509),(1366,118211594543254),(1371,14899929286),(1372,122060220809351),(1373,14899929223),(1375,14429692057),(1376,11364347410011065327636),(1381,7563957791726800871560),(1383,11806353092076257116189),(1385,1860056470931382303),(1386,31133418915280303409061913),(1387,572010483352567839),(1391,950360688592978068),(1393,1008926177124515936),(1394,1000352269719158940293994381341),(1396,999917328601890950),(1398,115461875736709),(1401,1720480069539602523),(1403,10920936392637465042952),(1404,100617461989529),(1405,11806488200064138469401),(1406,15089914069593136472110),(1407,1860043277261791305),(1408,1445712111543705673),(1410,11806353092076257017881),(1411,28412966809682179250135048),(1412,38386604821521011883319304),(1413,10920801280799883427865),(1414,13826056359),(1416,154487222747158),(1417,180758892994059742028555821076),(1418,1445681871416754184),(1421,1720444883556900943),(1422,12618144960200965808201),(1426,54709649410832983379918876),(1428,1153045214564720785),(1429,828750302635261975),(1430,119860593524776),(1434,725163654659670032),(1436,860288145685758111),(1437,981897982155915292),(1438,6678405983748827086872),(1439,8264965591174996852832),(1441,141302344679488),(1443,8301863596116719902868),(1444,824246153117728888),(1445,77379554427030319830114424),(1447,716156463525953656),(1448,1013429776952729720),(1450,1148540514217484408),(1451,1153045213558087833),(1452,24181209932196912868524040),(1453,5866771765802279403640),(1454,1013429776953213048),(1455,6752310067929776644246),(1456,140752589529248),(1457,8080394567646874599564),(1461,1153061709319626942),(1462,711634717661126679),(1463,711634717660880919),(1464,8264843959344669401113),(1465,549700692145365843807275499662),(1466,1139532766213562525),(1470,5645361291824506896504),(1471,9334921796641302454417),(1472,702645111263600673),(1473,188570405363750),(1475,1153045214363123871),(1476,2150158270771006118245676664365097),(1477,65894058146376852752597022),(1478,3468379716618840866835),(1479,1013431975841890449),(1481,544953148775759880),(1482,4464440851152645595156),(1496,467994533489602041545992814728),(1497,14905446628856040898589),(1499,77380587377136758250815648),(1500,10200981528),(1502,14631420101),(1503,7231853341407437701252),(1504,4464548950739855573017),(1505,77379554472066316103819384),(1508,1687700),(1509,76470978287233507569860753),(1510,62870046294216368882516103),(1511,14631420108),(1512,16980385952),(1513,1794196),(1514,9445804952207943655600),(1515,31133418946813199529615377),(1516,1589827299619561545),(1517,1265568126448885833),(1518,9334921796641302503577),(1521,1860034479222349855),(1522,79172890468361),(1526,9445795937860856701104),(1530,6641530511650326749316),(1532,12986944719391476154397),(1535,734172511369699361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539748,get4 s2539748 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539748 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182400d81db1209 0xee4201840f0bd6 0x186c09988f5074e 0x10d425a853d0ce2) (w 0x2dc527807c8037 0x15fc27d852482c3 0x1bc4248880b0eb6 0x1034201816103b6)) (q (w 0xa5c1e3813d0772 0xdfc12c8552846f 0xb343ad80b70166 0x1d14405841710e2) (w 0x1b4c19c84911222 0x10c42114259800e 0x76c0d080b7095e 0x13402b82590de2))) (q (q (w 0xa5c11b8b0d077a 0x1b4c3a683c70bd6 0x19c4322861b074e 0x202c46142598a7a) (w 0x19142ae874f1216 0x1c9a19ac53d0ce2 0x76c4c780b711fa 0x28a453a86f10e8a)) (q (w 0xef402686c70922 0x2fe412c8237064a 0x1d2436981bd066a 0x191433985fb0eaa) (w 0x1d342f58297078e 0x9ec29e86710c36 0x1a9a11bc759074e 0x21c48080af009a)))) (q (q (q (w 0x1a9c0b04259878e 0x5ac0cc4161878e 0x108c48886f1068a 0x15c05b84170862) (w 0x79c12c8161009a 0xf1c2f58297046e 0xe9c09e870f0e9a 0x14f433886450c36)) (q (w 0x9a20b0c75904f6 0x2a20f3c5a50cb2 0x15942f842378922 0x9ee38785170d26) (w 0xe9c40b874f0ec6 0x8dc3ae8669103a 0x1d540b087470a7a 0x157c13243358e92))) (q (q (w 0xdfe5fc85e90932 0x10d41bf85ad0da5 0x100401f88c30e9e 0x1d543a4853709ca) (w 0x222c3398607074e 0x14f433886450cd2 0x1fbc3ae84830e8e 0x7243878537007e)) (q (w 0x1bc40b087470ea6 0x230c3a7875b066a 0xb7c00d8b0c86ff 0x1d7419283b301f6) (w 0x274413d826513da 0x1d543a484730bd2 0x181c3a983a7027a 0x1bc4334888b0ce6))))) (q (q (q (q (w 0x230c3a7875b066a 0x132c20c84c9154e 0x19c432281c906fe 0x1a40b087470a7a) (w 0x102c1b1401b80c2 0x2245828b2d064a 0x2dc058827f029e 0x6c36981cf1316)) (q (w 0x181c1e3870f00ba 0xe9c30d85eb0ce6 0x1d3c3ad83350de2 0xdfc26584171186) (w 0x14f433886450392 0x52200dc1610e8e 0x1d3c00d83c513d2 0x16fc0e483a71186))) (q (q (w 0x14f4338861b0ce6 0x6e29a81610e8e 0xf320b0c99f007d 0x12dc4c042df885a) (w 0xa262388288866b 0x6821b1c4870729 0x2cb20bdc1a302f6 0xa7401f437f896a)) (q (w 0x3d607a84ea853b 0x252a1d9c0010ff5 0xb5c01f43b9875a 0x6ec06982f485af) (w 0xef62e3803e85eb 0xfa1e2c8e913d9 0x83401f4317862e 0xabe157803e841b)))) (q (q (q (w 0xfa159c2b3007d 0xac401f43cd9022 0xc06180803e8563 0xfa185c30b007d) (w 0xadc01f42b5856a 0x3c6078803e856f 0xfa06fc0df007d 0xaa401f40e381c6)) (q (w 0x3de07b803e8553 0xfa155c2ab007d 0xa6401f42d385a6 0xa6e14d803e8533) (w 0xfa182c305007d 0x84401f420f841e 0xb6e15182da8423 0x84a16cc2a305b1))) (q (q (w 0xc6c01f42138546 0xc6618c803e8637 0xfa1ecc845007d 0x166401f43f791aa) (w 0x103646c803e8817 0xfa207c96f007d 0x237c01f442390be 0x1396426803e8933)) (q (w 0xfa183c307007d 0x259401f44eb92d2 0x157e490803e8aa7 0xfa2c8c98d007d) (w 0x26a401f45998e1a 0x16b6505803e8b4b 0xfa2e3ca01007d 0x27c401f45eb8fde)))))) (q (q (q (q (q (w 0x18264d9803e8be3 0xfa27ac4f5007d 0x28d401f463d9486 0x1936326803e8c97) (w 0xfa328c651007d 0x262401f4659916e 0x19be3fc803e8cb7 0xfa348c7a5007d)) (q (w 0x2bb401f46d190fa 0x9ce139803e8dab 0xfa075c0eb007d 0x39c01f46d792ce) (w 0x1bde3dc803e81cf 0xfa386c893007d 0x2cf401f41fb83f6 0xd661ac803e8e27))) (q (q (w 0xfa376c6ed007d 0x265401f4725964a 0x15c62b8803e8e4f 0xc2239ac819007d) (w 0x156c01f43098546 0x1cde54b803e8ab7 0xfa204c409007d 0xa8c5fa47118e22)) (q (w 0x1d8e530803e8eaf 0xb923b8c943007d 0x21ec01f42e58546 0x1dde3bb803e8ee7) (w 0xfa284c509007d 0x3b401f476b8ed6 0x3e615180f881db 0xfa151c3cb007d)))) (q (q (q (w 0x9401f436f86de 0xf2e518803e804b 0xfa3c6cadf007d 0xfb401f402f805e) (w 0x1e3e57c803e87db 0xfa1fec3fd007d 0xec01f427984f2 0x236046803e8077)) (q (w 0xfa291c523007d 0xfec01f414d829a 0xd061a0803e87f7 0xfa2a4c549007d) (w 0x1bc001403f81ea 0x4c0068b8a8007 0xa6c18282b481eb 0xa361468260860b))) (q (q (w 0x14ea3ccc88b1341 0xd8c5fc84730bd2 0x1fdc0e18a2f10a6 0x207432083ad0f6e) (w 0xb3407586dc8a77 0x85414c84990686 0x1d644d084e90f12 0x1f9c39c853b0f3a)) (q (w 0xb36318864f075a 0x11921a1c2f30901 0x17fc300881d0b72 0x264c5538a1288cb) (w 0x16fc424883b0c92 0x12061db83f90b6a 0x200a274c0cd1719 0x2014517853b8f66))))) (q (q (q (q (w 0x16342df84810c92 0x13a43db87f708ca 0x12060e989ca88cb 0x15162a284ad0ad1) (w 0x1c243ee85950f15 0x1a145de45698fd2 0x18c621a8a73155a 0x1f6c3ca82791349)) (q (w 0x193e29a87da84f3 0x15fc5db83130cd9 0xedc1fc83908627 0x1b521c8c1c3159e) (w 0x2aac2cc466d874a 0x2432342c0ef14c6 0xcbc27b46d5853a 0x1f6c13c878f0f02))) (q (q (w 0x1e0419283ec8f43 0x2663ed80990d42 0x26421f6c7290d09 0x1f0c34e828700e2) (w 0x81c108863f0062 0x9e407782b70ee6 0xa1c58a46858fb6 0x1743e9869d0642)) (q (w 0x5640ad81d903aa 0x1a14176827901de 0x1bfc1038211107a 0x56c3c6844282b7) (w 0x1e820adc74f01de 0x1a160ad83ed034a 0xa1c0388b150f0d 0x2643e981ef0d3a)))) (q (q (q (w 0x1d3c0ad83ed04f2 0xbb43e18685040e 0xac429883d88133 0xa7a04cc0ef0132) (w 0x77c204415b85aa 0xa7e29a802484f3 0xfb637a84b10f01 0x163a204c5350d49)) (q (w 0x256a21bc439086e 0x15c02c44b1883e 0x1662d989a680af 0x36e2c680cd01b5) (w 0x14fc383857710b5 0x5e401182a68aef 0xe1a011c5c50bde 0x23dc0a1833d034a))) (q (q (w 0x44c29b80f682f3 0x1d1409a812d0c42 0x1d743788b2d1026 0x11fc25184a50942) (w 0x44e29e86691076 0x19cc2df80fb02f1 0x10d41a486b10a7a 0x126c0bc41138226)) (q (w 0x16fc21a80fb0226 0xd24358853d0ce6 0x44e21a83ff1136 0x1dd2096c5791535) (w 0x83415a41138226 0x83610782b482f3 0x27e2153c42107d1 0xdfa19ec65b0106))))))) (q (q (q (q (q (q (w 0x5843a7437f895e 0x21d21c3c5370ece 0x1d6c18783670c6e 0x1d3a1f4c5370a6a) (w 0x14d43ad876704f6 0x23f423f89cc84f7 0x1914378814711ea 0x19c411b87450b7e)) (q (w 0x14f4032801b0ce6 0xffe0de87490eaa 0x4fc2d880430f69 0x32c06880cd07fe) (w 0x1b4c03286710c36 0x1d9c3a78435070e 0xfa43a3853d046e 0x1d343aa827b0eba))) (q (q (w 0x10e3a481130ea2 0x212c2a1823d0475 0x1d4c18382650ab2 0x17a431089e7043e) (w 0x2ec20c83c1010a 0x16c426584310a02 0x238c030847f06fe 0x4cc1e2805d00d2)) (q (w 0x10c0a48bf911ea 0x222c32286f11326 0x8dc3a286070b7e 0x6c33986690ce2) (w 0x9ec3ae853d00ca 0x6f41f487470a6e 0x10d43a4870f0eaa 0x14d43ad87670e9e)))) (q (q (q (w 0x1b4c08987510e9a 0x1944358401b870e 0x14dc3b3874f0036 0x247419b8a0c8037) (w 0x6e00d87588087 0x18604180f10311 0x2b3a042c1b909ed 0x20c43ed40bb9096)) (q (w 0xae41f681a50a6e 0x7f423f84a103be 0x1d5c23041138b02 0x160408987908373) (w 0x158442341138196 0x14dc40287db0dce 0x1acc00086e6847b 0xde45b5823d01a6))) (q (q (w 0x110c29484350aae 0x13040fe81eb0226 0x44e2c08b5706ce 0x7ae3e684550fb5) (w 0x133c22184030371 0x128455484350676 0x44c36480010d7e 0xc22089c58116ae)) (q (w 0x149c2948541177a 0x44c27d877b151e 0x6e624d86988227 0x44e089830f0ef5) (w 0xf44015809f0475 0x27e0ec8bd08057 0x1f1c22486bb0119 0x20a2046c78f01de))))) (q (q (q (q (w 0x7f60d88105067e 0x8f6033859308a1 0x7a132c0f31265 0x2ea00fc623084a) (w 0x3b444140bb9766 0x2d7a076c7790d7e 0x1afa13dc135043e 0x223a184c7791106)) (q (w 0x19a42398477126a 0x14f441582fb05e2 0x1dec3608b8109ee 0x15c23f82a9064a) (w 0x29ec55c83a70ac6 0xa6435b86af00ea 0x1aa4003800f086a 0x1b0c0768309087e))) (q (q (w 0x3b63bc86bf0d9a 0xaa63578bb90eed 0x121217dc5350d91 0x161a11cc2390cce) (w 0x1d02184c0ff0212 0x117219dc07311d6 0x50c5fc8069110a 0x1a62de86450292)) (q (w 0x50e08980370f01 0x15ba19fc33709ed 0x77435f869d1112 0xbb419f86ff013e) (w 0x6943d988750fbe 0x50c3ca801b0afa 0x26204fcbd10fb6 0x15aa0a1c65105ae)))) (q (q (q (w 0x81c15743798796 0xdfe3bb85a4855f 0x46e08d81250cf9 0x248c32d8a6506b1) (w 0x1c2c5a781a0824b 0x50c225828d0bc2 0x98404d8301061a 0x157c29081d70e72)) (q (w 0xb5c0eb84c10d46 0x296a146c739068a 0x70423c84891656 0x50c0eb88730dce) (w 0xc3c401830d05ae 0x706185828d100a 0xe0a146c52b0561 0x83c1a3823b12ae))) (q (q (w 0x7fc16b828d0af6 0x7fe39a829b0ec6 0xac638087210f05 0x1c1c37384790355) (w 0xac429a81ab8f12 0xef40eb81e3055a 0x1d8c14c814303fe 0x942bf855683c7)) (q (w 0x1dc416b828d03c6 0xa6c39a41e385ae 0x78c0f88583070a 0x110a0f1c2d70ec6) (w 0x50c225813b018e 0x7c416b815914c6 0xa5c0cb83888277 0xb5c0ac813b1652)))))) (q (q (q (q (q (w 0x298c03d413b83e2 0x7c416b87ad005e 0xf62017c5830276 0x1ee20384bd08d2) (w 0x1ec29284db06f1 0x9841a38519150e 0x78c18581430896 0xa4c16b8881005e)) (q (w 0x1ee35c81e30602 0x4ee0f1830f053d 0x1b9c38384791511 0x14d437341978f12) (w 0x7060e087e683ff 0x78c18780250a6a 0x2012130c07b005e 0xc3409d87e70356))) (q (q (w 0xbc0f1830f004a 0x25b203dc26100f6 0x78c1878025005e 0x50c09d81968357) (w 0x78c1878025061a 0x15ec0e041978356 0x1ec0f1802f032e 0x4ec3e6402f8276)) (q (w 0x21fc16688b880f7 0x112c2b882ad0382 0xeb418686e70f1e 0xbc16b81e30fe2) (w 0x1f9c0a1807b0276 0x1ae4376407b8276 0x3bc03d802f03e2 0x1ee10c88ca805f)))) (q (q (q (w 0x20ba09dc4ff0a49 0x1594571414386ca 0x49c16984ea832f 0xcac14185e68357) (w 0xedc57e837106ee 0x67404a8b5a8383 0x72447c41e38342 0x20c03c80ae84c3)) (q (w 0x48c08c82750df6 0x8d42758681058e 0x108c14c8317081a 0xb4c14c877105a6) (w 0x1c9438384230d1a 0x19ac2ae82b90846 0x9ac21880b48507 0xa36044803f0136))) (q (q (w 0xb3c22f84b91506 0xa4e1af866b0532 0x9144a3851d0a5d 0x91419e852e8537) (w 0x4bc09487130cc6 0x22a43448b810526 0x70c0db81cb0506 0xff2141c66b034a)) (q (w 0xa0c360874b05f6 0xa7e21783a28527 0x1c7405b84290b55 0x9c4236858a8563) (w 0x60c0b987330462 0x3c056842f007e 0x1ccc0f440ad887e 0xac405680b10112))))) (q (q (q (q (w 0x13c02480ad887e 0x157417d88008093 0xa0c14986ab0352 0x9cc0ae86f6809f) (w 0x1bea0aec2d30163 0x57409181190d22 0x6940df81a90d1a 0x57602782d30846)) (q (w 0x48c00c86bb10d1 0x57c0a6c14d0232 0x57433582d310de 0xb4c058804f034a) (w 0x2a72027c1a5009e 0x12ac1af81a10136 0xae42e986cf0fb2 0x6bc2ae81a50532))) (q (q (w 0x1dba058c04f0376 0xa7c07a415d8e32 0x1c1c0ae849d094e 0x88453c827504ee) (w 0xfa0aec2990f96 0xd5c043835d034a 0xb3c2a781af0dde 0x1f2c2a781a502ba)) (q (w 0x13c0d782990162 0xd74043803e82bb 0xa643e586ef06ae 0x12c02880ac807f) (w 0x1bbc0ae803f059e 0x69414c87cb0a9e 0xfe058804f035e 0x117c25c828d15c5)))) (q (q (q (w 0x1a7c380835f1086 0xa6401f86e30e56 0x6bc0e481c5034a 0x193201fc04f0376) (w 0x14659f8299058a 0x2b6078865b0535 0x2b41ac840d02f1 0x3c4395829900a2)) (q (w 0x1b8c34f8701167e 0x2b639d867480a3 0x4b424088ed0019 0x4a405684ab0af2) (w 0x6ec01f8051025e 0x13c0e281c9035e 0x129c5c7400d86be 0x31c356846f01ea))) (q (q (w 0x249437d8139018a 0x153c0b086ef0092 0x6ec01f8051001a 0x4f40e281c9035e) (w 0x1ba2006c1a5009e 0x34367874b03fe 0x6bc0dd803f00a2 0x3602781c50392)) (q (w 0x1aaa01fc53507f9 0x1aa2024c1bb0352 0x1b02024c049107e 0x1a32027cb8116e2) (w 0x1b3c37d81bf00f2 0x6403c868a80a3 0x46402881a90366 0x6940ac8a6302be)))))))) (q (q (q (q (q (q (q (w 0x29ba028c2d301de 0x196424c82071672 0x3bc5a340ad8532 0x562028c2d300a2) (w 0x14446982d3034a 0x4f433582d3029a 0x6940af805102ea 0x146169805111a6)) (q (w 0x2c633281b70df5 0x2c43488a4710ed 0x69408f81230232 0x1c32028c05105a6) (w 0x14400680b185a6 0x58435f405181de 0x31602881af0ef2 0x31429a87270e11))) (q (q (w 0x31e0258bcc818b 0x177c057892b0449 0x14f41cb86730066 0x85413a826b088e) (w 0xb1c4f1801b11ba 0x102c1ad8207025e 0x1c4431e862b0566 0x69414c876d087e)) (q (w 0x584062817500a2 0x1a240e4869e815f 0x1f9c0e486c8818b 0x198a07ac051015e) (w 0x22ea08cc7130aa6 0x2d24091c09b0106 0x1ce414c863c8273 0x6bc36441398272)))) (q (q (q (w 0x3d409c814d8e0e 0x2be02880af034a 0x1aac09781290231 0x14414c86890366) (w 0x19d207ac0af02ea 0x153c09781290c9a 0xa6405780f5038a 0x3421f870c815f)) (q (w 0x6ec36440af815e 0x9241fb40f58dce 0x12a459d808b016a 0x4bc00782e90336) (w 0x2541aa80111672 0x24402582ca8117 0x1c14c808b07aa 0x2d2003c095025e))) (q (q (w 0x10cc003824b04aa 0x6940dd85d3012a 0x1240088b39009e 0x1db2003c051015e) (w 0x13c003804b8b2a 0x3d402880af0092 0x4bc1e68051015e 0x1e02880af0092)) (q (w 0xf32045c0010dc1 0x14d4374808b0266 0x6ec02880af0092 0x22c32584e48123) (w 0xa640dd80910b2a 0x2bc027804906ce 0x124025800700a2 0x3d402880af009e))))) (q (q (q (q (w 0x3d2003c051015e 0x22a048c0510a6a 0x6ec04886e90b2a 0x12c02880f5009e) (w 0x12e028804f01ea 0xff2027c05105f5 0xd9c364804f01da 0x12a027c051001a)) (q (w 0xc5c030408b8cde 0x19f2048c1e3114e 0x29042068061018e 0xb3c04888c90112) (w 0x61a048c4330532 0x1034043836d032a 0x2be219835b1672 0x2bc0308b490121))) (q (q (w 0x22ec04488c88123 0x10cc20680810136 0x59c06f8184818f 0x2bc063809101bf) (w 0x2540cc40918d46 0x31e21f8184815f 0x3b609787650025 0x2240768393177d)) (q (w 0x31c0b5843f0312 0x622030c0df00c2 0x18459c8087087e 0x5c1cb853280c3) (w 0x224009839905ce 0x22ec09184a9093e 0x103459c80810136 0x1842198299062e)))) (q (q (q (w 0x340d2804b0116 0x12c0d280910812 0x4e045804f038a 0x22c009865f0e71) (w 0x10340a78a208027 0x81c10a82b5060a 0x177c41d8b0b123e 0x1f1429e86730cd2)) (q (w 0x1cac00d8299087e 0x714062804b0fce 0x4c00687eb00a2 0x1b1a00bc04f0392) (w 0x343f5801706d6 0x13c0e480130fce 0x96c1558bca801b 0x8c42818087052a))) (q (q (w 0x1f9c18d841f0ed2 0x3423f895b0e56 0x1440e280c50096 0x72400380130fce) (w 0x14d40a64007809e 0x1bfa006c051000e 0x34384800102c2 0x1240a6804f035e)) (q (w 0x1bf2003c051000e 0x13742f8400d972a 0x1bfc065831b0c12 0x4e383813d0002) (w 0x1bf447d80410b61 0x4c36786d9019a 0x19cc33485bf1116 0xd9c15c853d0e06)))))) (q (q (q (q (q (w 0x6c00086f9000e 0x1c00d800d0e0e 0x14f2006c7090e0e 0x15f420f84910152) (w 0x213c3d387df10ea 0x4e15c80010792 0x5e11a85730b4d 0x4003833f0fbd)) (q (w 0xbb418c8307002e 0xfba009c5a10026 0x1c3e88b9501a2 0xbb415c844b0792) (w 0xcfc18d86eb0f7e 0xbb4009801b000e 0xc1c22c85128083 0x23cc00b850509ea))) (q (q (w 0x14fc11a85731382 0x4c18c80410a2e 0x32c1568608802f 0x892020c7d1172a) (w 0x177c103814713f6 0x32c33986090b7e 0x1f140398b950a7a 0x4f400383670532)) (q (w 0x274c3d140498036 0x12c11b80408097 0x6c09e83670a7a 0x4c22583c9109e) (w 0x5c02480070572 0x43c04013801a 0x1064be8558802f 0x12624d84a107b9)))) (q (q (q (w 0x12438b83a7156d 0x19ac00d839b0742 0x126312867d0726 0x12431f82bb0e71) (w 0x296431340498726 0x12433281c917fe 0x19ac09e873d09f6 0x264c1c8404f8726)) (q (w 0xc6c18780190e36 0x191415a890f05da 0xeac06586070c36 0x1c5c5ca86730ce2) (w 0x183403986390a7a 0x1684335865d0036 0x14d429b873d009e 0x124332867d0c4a))) (q (q (w 0xe6c4f183930406 0x81400cc38d0c3e 0x434c40498c52 0xf5c1ed83d30c52) (w 0x64539404f8092 0x12200cc04f0c7e 0xbc4284049802a 0x1460f080e4809f)) (q (w 0x195a030c4310be9 0x121c0f6408189de 0x8e06b80228117 0xcf2046c02f0119) (w 0xa1c15240918016 0x2a60e484648137 0x283a062c471130d 0x14d400c40c7896e))))) (q (q (q (q (w 0x35e1a6815a8033 0x37e14c82d30ee1 0x51a00cc0190cf9 0x8244f78b950f36) (w 0x21d2072c073000e 0x12840dc40ed86ca 0x48e1d6814a8233 0x8a410d8029119d)) (q (w 0x18bc2ec872d123e 0x185c1338073075a 0x12ac5b783508053 0x11c05a412988fe) (w 0xcc10940478172 0x13f427083f504a6 0xb403e4033885a 0x47408b8018805b))) (q (q (w 0x12fc2088bd4816b 0x45e27d828f1576 0x59c0b48a6d0cf9 0x12c208ec19d0342) (w 0xdea09cc7e70896 0x2fb4231414b8806 0x107c28b819682b3 0x142c15f878282b7)) (q (w 0x56c256854504de 0x1f842e3841f0e56 0x1e0c11a801282b7 0x1c042e3815b020a) (w 0x1fa420f872b0bd6 0x20dc171899a8027 0x20e457184ad0efa 0x171c00986c10356)))) (q (q (q (w 0x145c3cb872b0bd6 0x4e29b87e9083e 0x12600580110091 0x283c0b880530345) (w 0xc4447681310a8e 0x1c244fb89c906a6 0x246a007c00f0092 0x62c2734049977a)) (q (w 0x14dc1fd844280a7 0x10142314131886a 0x5660a5815882b7 0x116a0aec4a10f21) (w 0xca0afc4a30de6 0x221c22080ef0a5a 0x16743c54033977a 0x127426a41678fe6))) (q (q (w 0x5ce5b08bce82e3 0x5ca0bcc1df1119 0x1f4a0b9c4d7127e 0x2b2c5e741838272) (w 0x4b44768bce830f 0x2745e741898af2 0x2c0088018832b 0x15145e7400b802a)) (q (w 0x4628b85731072 0x1ada00ac21b00c5 0xad2031c0d90362 0x29a06cc0f112d6) (w 0xc5c10640a780fa 0x65e3d7823881e3 0xc2409f85cd12ed 0xd3432341998592))))))) (q (q (q (q (q (q (w 0x4c2b987e88337 0x4428c83068027 0x1e40c34011909e 0x233450740918122) (w 0x3e20c3c3a70782 0x1c1434940f982f6 0x140c3826c82f7 0x10d40a38b93098e)) (q (w 0x19c430d86730b7e 0x5ee0bd895a800b 0x23d201fc537007d 0x1ffc00241a384b2) (w 0x181c0e48b9511de 0x1cc29e86730b7e 0x1fec3cf878b0036 0x166c29b869307fa))) (q (q (w 0x1a4c3e740058016 0x1c52002c00b000a 0x161c2e880150e7e 0x9c1cf860b0c22) (w 0x51c0c380bd0e2e 0x19cc20e85bf0bbe 0x14f43f98b950fda 0x1eec3cf8073000e)) (q (w 0x6c21a869307fa 0x16b43e740158016 0x2c29b8005002a 0x15ec0078130800b) (w 0x14f433985bf00a6 0x6c2ae804f00b2 0x3e0058537000a 0x16400783f30f15)))) (q (q (q (w 0x14d40058537000a 0x3e08282ea800b 0x220a002c00502f5 0x2adc37985370da2) (w 0x160058005086a 0x2b2a00ac0cb0091 0x724031404f83c2 0x5600a8b9480a7)) (q (w 0x16621f830d147d 0x12b45e78565007d 0x2201fc0050966 0x22402380a7005a) (w 0x1b3c218829700c2 0x6f40d880530d1a 0x5409e8bcf034a 0x14f4338864514aa))) (q (q (w 0x12cc23f855d007e 0x6c00284b7095a 0x241a486c08013 0x4a00ac0050946) (w 0x4143c1840f0a6a 0x12dc380814701f6 0x14f433985bf00e6 0x128c004801b002a)) (q (w 0x1a7a009c537000a 0x6b43cb86e300b2 0x4c0d281af034e 0x2438080150a6e) (w 0x12b45e784b70946 0x1f3a004c0050966 0x17c436f880b0aca 0x11fc29e86710c8a))))) (q (q (q (q (w 0xfc29b8bbd179e 0x1425984ad0012 0x4c00487c48027 0x58a002c0050946) (w 0x260c98191017e 0x73c5658195016d 0x562158bce8027 0x2741b684b516e5)) (q (w 0x2c0e781330856 0x13140e083ce805b 0x21e201fc483083a 0xe02029c93500d6) (w 0x97c515405982d2 0x14442b3867f0d0e 0x22030c331091a 0x19fc34382630b96))) (q (q (w 0x26115850f00a6 0x123420c850d10ad 0x1924329840080a7 0x1a4c2b2819e80c7) (w 0x2bf4462406b8016 0x1064030863b0996 0xcc4142847d091a 0x2f9421089b080c3)) (q (w 0x2c6a053c7cd0d46 0x123426586411076 0x1a430240b78832 0x19f2034c1c302ee) (w 0x33c2d8803d1266 0x19c47d81490196 0x1cc3db844b0b72 0x184c4ff82fc80cf)))) (q (q (q (w 0x2fe142847d0832 0x18ac26580670c85 0x18414287890832 0x1b9c0e487b70fee) (w 0x14e4401806b100a 0x200a030c7070036 0x18b2033c53900d6 0x2fe05f822d07ca)) (q (w 0x33e30385bf0479 0x63c343810301fa 0x14c05f84671182 0x72456b833705de) (w 0x216404740bf80e6 0x2fc38389a30112 0x11fc0358805014e 0x200c0e487b70fee))) (q (q (w 0x6c3e686e70a72 0x124405f40898fe2 0x1054026807c811f 0x294215851b0026) (w 0x2f2c02489330522 0x2bca009c00b1316 0x16d404a80f91076 0x3840a4812b0032)) (q (w 0x13609e80cb01e6 0x134406841d00c1 0x4f405380130196 0x1cc37388030392) (w 0x19c402808f0e0e 0x1edc3f887cd0112 0x13600d85390fee 0x32c04d80130d45)))))) (q (q (q (q (q (w 0x13b430e85bf0292 0x130c246828507ca 0x23c383804d0906 0x1cc0448067100a) (w 0x1edc3fb801b0f9a 0x72409e85391006 0xe42009c7f10dce 0x1ac302880500c6)) (q (w 0x1cc0a485bd0b7e 0x7243db87f70f9a 0x11cc17b80d30fe2 0x200c00d801308ee) (w 0x22d43c440138a72 0x10f4383885914ba 0x70c21a806b100a 0x200c55f86e705ee))) (q (q (w 0x6c21a84410fe2 0x4e00986c90a72 0xc601880510031 0x13639888f10add) (w 0x10ec25781a30ed1 0x5ca028c00b039e 0x220c3bd857d0302 0x18643380130fce)) (q (w 0x129440288bf0e0d 0x3d417b847f0946 0x5745e740898dce 0x23e2be82df105e) (w 0x1f9c030808910ce 0x128401940618026 0x22604781190936 0x219c00987e700c2)))) (q (q (q (w 0x1e7418a80ec8027 0x56c18140618026 0xe945de84df0296 0xa3c4168ac10a82) (w 0x10d400980ed09f6 0x5242db85ef0016 0x4c3ce87cd00e6 0x18437381bd01a6)) (q (w 0x1c1a030c6c90fce 0xc5412781d10672 0x52c231409b8016 0xe945de88590256) (w 0xa3c4168ac10a82 0x17bc005843509f6 0x7f40a487070b6e 0x34c0de87cd00e6))) (q (q (w 0x1e2416d809b0dce 0x4c3ce87e700c2 0x6c00983650d92 0x184035880480c3) (w 0x2f942a8406190ce 0x1e2204dc7cd0d46 0xde4338113006e 0x29e00980a58f3a)) (q (w 0x1841f5800b0181 0x2ef408d8aac80c3 0x14a42a080390882 0x1844018365105a) (w 0x2afc37340138026 0x1843f3801308f2 0x160c0b94013814e 0x18642c87068073))))) (q (q (q (q (w 0x29e005834f0ec1 0x1a8c5f2842111c9 0x27e434c40bf8f9a 0x13245fc86e48183) (w 0x181432482f5159e 0x16dc2de85bf0bde 0x1a4a070c2f70392 0x192440184c908fe)) (q (w 0x2c00985bf0a72 0x19e033880481e7 0xc4c16d81330695 0xd94383879d03b6) (w 0x2014401874301c2 0x16fc07985390c92 0x1cc061814908fe 0x1fdc00987cd017e))) (q (q (w 0x1f9c0de801b0f6e 0x1b9c00586c901a6 0x20140d884f2817f 0x2c3c2806b0e0e) (w 0x6c05f87cd10ce 0x1e7400986c90fce 0x106401f8804817f 0x192440184cd00d6)) (q (w 0x16f42df85390c0a 0x1f3403980c30292 0x7243db87f70026 0x6c3f386c9017e) (w 0x1362009c43511ee 0xfe0f9893f16a2 0x23d429887ab059d 0x2c11d40bf878e)))) (q (q (q (w 0x3ce005840c81c3 0x25d207cc00b06ad 0x2c18340fd8016 0x46600587b08227) (w 0x1b4208dc00b0cb5 0x2c36b41318016 0x56e0058b388297 0x1bb20aec00b06b1)) (q (w 0x2c45341638016 0x606005885482f7 0x2f2a08ac00b0229 0x2c5ee41878016) (w 0x6460058b7e831f 0x1cda0c9c00b0f09 0x2c26f41958016 0x68e0058776833f))) (q (q (w 0x3720d3c00b051d 0x2c13740dd8016 0x53e005814e8357 0x16620d6c00b0669) (w 0x2c13c41af8016 0x6ce00583128363 0xdfa0dcc00b08d5 0x2c01541d18016)) (q (w 0x49600581248057 0x2b2046c00b0119 0x2c08e40ad8016 0x35e00580d6823b) (w 0x4208bc00b022d 0xfac047400b8016 0x4e43380130023 0x4a047c0bf0341))))))))) (q (q (q (q (q (q (q (q (w 0x20d2090c9a30242 0x48408b84fb01ba 0xd940a1889f0d32 0x4c21a855d0f3a) (w 0xe2033c06710ce 0x4c3ce806703e2 0x6c45a88048073 0xbdc29c880300d6)) (q (w 0x19e01c86e70386 0x22643380890025 0x19e3f880670fce 0x2014220843d00c1) (w 0x10d4373803900d6 0x1e2400986db10ce 0x2afc04487e700ce 0x4cc04740138026))) (q (q (w 0x85c4d782268073 0x14414a817a80c3 0xdc3f34051895e 0x25c0b480e0806f) (w 0x293c5a4867d0702 0x19e215809d06da 0x1ae1e884271695 0x1864133839b1581)) (q (w 0x5242db85bb0bde 0x64c37380d3037a 0x4c3ed879d06ca 0x1fc400d86c900e6) (w 0x1e7401b88670f9a 0x1fc456a801a8113 0x1f6c04487070d92 0x1f9a044c0130f9a)))) (q (q (q (w 0x2732044c089014a 0x2f6c0a488fd17b2 0x40406981c90912 0x15944dd408f88a6) (w 0x1edc04788050ae6 0x114c08687890fee 0x1f6c36487cd0112 0x30a047c8670026)) (q (w 0x107411683cf01aa 0x2c740678634814b 0xd444588101014a 0x22c1d68489075e) (w 0x213a052c1c900e6 0x1b9c05288050302 0x16743838789011e 0x1edc40187f115aa))) (q (q (w 0x1f3404487db0fee 0x6c3f386c90026 0x2961d281f8811f 0x8a047c539011d) (w 0xcac2e0859302ca 0xbd4402884b0926 0x1e242f786050e96 0x42c08085b70b7a)) (q (w 0x114c0018a15021a 0x1fdc3db82f701a6 0x62c3ed87f10f9a 0x2a4c35181c517ca) (w 0x1b24047801308fe 0x12045e140038112 0x15f400186e716ea 0x2012001c47f011e))))) (q (q (q (q (w 0x1c1c24b80238f66 0x4c3ed88030006 0x33e2d185b48007 0x3564648b750d31) (w 0x3d406980cf0291 0x22400987db0dce 0x2d8406a40cf8d92 0x1ae2be81d300d6)) (q (w 0x1ac383814d160d 0xc00d8073019e 0x1f6c40187f1075a 0x1b2400987cd0112) (w 0x2a52001c539011e 0x23c4468406b86b6 0x122c2bb40898ade 0x23e00987db08fe))) (q (q (w 0x4c3ed88210fe1 0x22440da40cf8f9a 0x63c0c887070d46 0xc3e680cf0f12) (w 0x33e00987db0912 0x7aa069c11501ad 0x1c8c2fc8633011e 0x20143f880d30f12)) (q (w 0x200c1b2801b019e 0x14e43ce80030026 0x33e14b819a811f 0x1f6c3208aff0fe1) (w 0x3f2069c7cd0026 0x29c14b8a1f114a 0x2bfc1cd8368814f 0x10e43f88445075a)))) (q (q (q (w 0x1e402e81530032 0x195435180a700ee 0x75c402848901a6 0x13043ed87cd0006) (w 0x4c40181930dce 0x15945aa899c814f 0x1c1c07d8365014e 0x1e7416a8789021e)) (q (w 0x1f6c401808f0006 0x219a053c5390026 0x1c1c00181d70366 0x34e00987db021e) (w 0x1fc406ac3ad1161 0x69435180710842 0x1e7440181190322 0xc29c88050912))) (q (q (w 0x1e2400987db0f9a 0x23c00d80a701a6 0x2f5c3f840d78f3a 0x14ac2b686a308fe) (w 0x15ec4d6834d019e 0x1f34069878901ae 0x1e7400180130fb6 0x29c00d808f01f6)) (q (w 0x29e2cf87f0811f 0x1f6c067c7cd0036 0x34e0098805011e 0x35e2448b01159d) (w 0x356038842101a9 0x4c3ed86830f99 0xd8c1e740dd900a 0x19040e08bf91326)))))) (q (q (q (q (q (w 0xc8207ec1c30bfe 0x79a086c2a710c2 0x12245fc899306c6 0x45607e883b0386) (w 0x122413483a91171 0x207441d81c10cc2 0x37408a86490c0e 0x6c3db87f701fa)) (q (w 0x201404781c30f9a 0x2df206ec0130fb6 0x2b2c060407980f2 0x3a45b182e5052a) (w 0xd6c22640c18006 0x23c1b380c081fb 0x2540b4886c8183 0x21c33e815b01c2))) (q (q (w 0x3f40c380c10106 0x47c074862b00f2 0x43438386a3166a 0x2014244800315ae) (w 0x1f6c3e680d30f12 0x23c00d84c10026 0xbf2060c0dd0dce 0x35207ec421050e)) (q (w 0xd6c45240d58396 0x5a40c38079029e 0x47c0e688ff030a 0x22ac460407981d2) (w 0x2ac534822d163a 0xcdc56980530c82 0x1a8c03c8707036e 0xbe440187f101aa)))) (q (q (q (w 0x37437380c105da 0x1fdc3db87cd0036 0x122404784c10006 0x1e2400987db100a) (w 0x11e4429407981a6 0x14e429d408f8386 0x2e1c5ae407980f2 0x7642bc869b16c2)) (q (w 0xde03c80368157 0x1a8a03dc3ad00f5 0x7640f787070d1e 0x1f9c00180130fb6) (w 0x219a060c01b00f2 0x1e7406080d397a2 0x1e43f386e7006e 0x2d5c5e98698806f))) (q (q (w 0x3a40f285830ebe 0x30416c81b88183 0x1e43f38789006e 0xa1c1b940378006) (w 0x1c1c35182f7066e 0x7c40ec81ef0f3a 0xc00987db034a 0x4e03c87e70036)) (q (w 0x4c03c80d30fcd 0x10a009c6e7100a 0x127401940c18352 0x5bc2694033944a) (w 0x1a6421b846f0886 0x133c0d5842d0466 0xdc00180ab0066 0x1f9c00986970af2))))) (q (q (q (q (w 0x289428a401380f2 0xce0f7857916c2 0x1f9c00981e501a5 0x22ba001c00300f2) (w 0x1802009c475083a 0x125c1a840298052 0x11fc2634037820e 0x106c3f9407994aa)) (q (w 0x3ec1d3892681a7 0x32c1cd81450e2e 0x376039888314e6 0x3a609f815107bd) (w 0x29cc554819f0c61 0x71c2108078822b 0x201c00287dc80f3 0x19140378078822f))) (q (q (w 0xec41ef406f8ce2 0x178c307859311fa 0x14f4338861b0bca 0x5e00b878a80f3) (w 0x264c51383950bd1 0x47e0e1811997f2 0x11d41e183e70a99 0x56c4fa4121883a)) (q (w 0x50e13e8792827f 0x1f5a0a2c3b30791 0x4543bf414d8766 0x1f0c00287d082a3) (w 0x59623a850682a7 0x382001c5370005 0x10ac1b6815b00b2 0x28fc5e74059813a)))) (q (q (q (w 0x2bc00c416f922e 0x2d8c043808302b6 0x942041c62b02d6 0x12ec5de817b14fe) (w 0x5c45e740838106 0x21e2bc824116c2 0x2be08f8bb30721 0x1942058c1270161)) (q (w 0x228406941278006 0x113c04c82d3002e 0x94000801b005e 0x1f7a04cc003024e) (w 0x404c816b8f66 0x2660018127004a 0x5c6001831b0ab1 0xc0b8831b0681))) (q (q (w 0x29e05387cc82f7 0x5542ea805d0159 0xcdc38381d515fe 0x3ac36e82d301ae) (w 0x12243f880d50d46 0x1b9c176805d8006 0x33c3c480e701be 0xc00d80ef0f9a)) (q (w 0x1fc2056c7db0046 0x1c1c087832f0586 0x1f340bd87890146 0x20cc55581af011a) (w 0x60c5e484490886 0x1f6c077801b015a 0x49c04c879d0006 0x96001802f004a))))))) (q (q (q (q (q (q (w 0xadc10387410fe5 0x13dc33982ed0bbe 0x2e5416e853d0196 0xd9c15c83310036) (w 0x45c01286cb0392 0x122046c0030f9e 0xb6099802d00a2 0x47c2d885cf0415)) (q (w 0xb437486d907f2 0x343528147017a 0x181c2df85df0c8a 0x19c411b806f0196) (w 0x14f40398b950ce6 0x2343c587f30036 0x1b2c0e487fb0f76 0x1f7421a8117004a))) (q (q (w 0x34a024c0030f9e 0x112c01286cb0772 0x392028c7cf0092 0x6c0398717121e) (w 0x19c42df861b0c8a 0x34c1d6853d0ce6 0x1eec3e78051002e 0x112c01286cb0392)) (q (w 0x1722024c0030092 0x22f415082bd131e 0x19cc30385fb0b7e 0xcc40dd853d09ee) (w 0x2e54066807880a3 0x6c4d782f10db2 0x2bec11180850fe6 0x181c2df883b066e)))) (q (q (q (w 0x14433986690ad2 0x1ba43e781bb0a7a 0x1b2c3ee811702c2 0x12401287fb0f76) (w 0x59c3e740498006 0x94365804900a3 0x3a203cc01b0572 0x2e541d68147004e)) (q (w 0x19cc2df807304ce 0x1f3c29e86710c36 0x5c00380d30036 0x1b2c024844b00f2) (w 0x9e00187bb004a 0x10d43fd806f00a9 0x20ec03082190bf6 0x2bdc3a0823f0cd2))) (q (q (w 0x14f433985df00e6 0x1fa45a181788093 0x8642c487090092 0x14f433985fb0f3e) (w 0x9c36587cf0fe6 0x6c01281170fba 0xb4415189c48093 0x1243c5829903a2)) (q (w 0xc013879f0fba 0xb44028801a8093 0x124013879f0076 0x9e00180250d96) (w 0x1b7a01dc0250d79 0xd9c03282dd0e4e 0x12600187c90572 0x1462bf830f10e9))))) (q (q (q (q (w 0x1f443e280490f26 0xec00180050022 0x7da01dc027004a 0x164413580350166) (w 0x1a9c00c807d0442 0x23d401c80bf00ae 0x4cc21a83a510b2 0xc14c813f02b6)) (q (w 0x1dac01cc91b006b 0x2ae2024c0030532 0x3dc00c843510b2 0x52a02ac00301c6) (w 0x1042ac820f0556 0x6413d811300aa 0x4cc02480e301ee 0x50c13e8237001a))) (q (q (w 0x54c3d1814509f6 0x1dfc14c87c50002 0x9435e81510a7a 0x3600180270076) (w 0x1b0c45080510d6d 0xee00180050d9a 0x69c18781fb0705 0xc35a82a90afe)) (q (w 0x47c1fc80ba8083 0x1aac024843f0d52 0x1adc0038237076e 0x1b3436280750082) (w 0x19cc30384c1000a 0x1ad429e86710c8a 0x3401380030076 0x1b02002c0250036)))) (q (q (q (w 0x9c01280050022 0x2ecc4258bc0800b 0x1914025811f07f2 0x181c0e483b70ce2) (w 0xe0a008c53d0ce6 0x69c18782d10346 0x19cc2df80dc8077 0x6c00680050a7a)) (q (w 0x64c16e8726800b 0xce403686ff0dc2 0x43d386bf0572 0x20cc0b8400d8006) (w 0x2e5437080cb0083 0x4600081c90022 0x44227857f0075 0x1afc00d800d002e))) (q (q (w 0x5fc27d814d0002 0xc0128005004e 0x9c000800502d6 0x3404f87d2801b) (w 0x60138001000a 0x9436440059006 0xe8412b400d8002 0x2aa453980e30cfa)) (q (w 0x2252008c7e71106 0xadc103833b043a 0x20940848a070502 0x1cc19881c90432) (w 0x24e415740178006 0x72400b80cb0676 0x228c0cc40178006 0x5c176806902ee)))))) (q (q (q (q (q (w 0xb7441287270dce 0x9415c82190662 0x72403987b70fee 0x201427d800d0f3a) (w 0x1f3400287f10016 0x5e001801b0002 0xc6c2f884dd0569 0x1e2414c8005087e)) (q (w 0x9e0018001002e 0x1a640a784170055 0x15042a183a10cee 0x201427d85591236) (w 0x3f435180030016 0x6c012870703ea 0x20143e6879d0982 0xa643b580270016))) (q (q (w 0x1400080170f12 0xd4223402b8006 0x943b5802b0077 0xa6400284c1086a) (w 0xc00080170f12 0x264c5fc80ae8057 0x1814324806300c2 0x16f42df883b0bb6)) (q (w 0x72024c5b50b76 0xcdc08188c700a6 0x1c1a00ec1c90922 0xac176801d0076) (w 0x52447d80cb0ed6 0x9c37380490db2 0x1fc400b87890532 0x10d4012800b100a)))) (q (q (q (w 0x1cc3db87f7000a 0x1e740e484c10036 0xc00087cd001a 0xc21a80010022) (w 0xc3c1b380ec8017 0x14005800d8006 0x10fc02040058002 0x212c508400b8006)) (q (w 0xedc0a4831f043a 0x192430385bf07f2 0xebc05484e9139a 0x1cc3db87f70912) (w 0x1b9c01180118392 0x1b243e684fb0016 0x200c00287db004a 0x2e00d80010f3a))) (q (q (w 0x9fc3f8802906ed 0x2ef4213851b0a4a 0xbb429485410ab6 0x1dec547819501ea) (w 0x1edc27d857d0cde 0x1f6c01286c90f9a 0x1f9c00d879d000a 0xc00088030016)) (q (w 0x60008803001a 0xbea002c5350f39 0x70c45a400b805e 0x14d4000400d85fe) (w 0x4093864e802f 0x8e00186d4803b 0x140008535014d 0x2db422b40058002))))) (q (q (q (q (w 0x794268847f1192 0x2740df86a2804b 0x28c1df838f116a 0xbfc06087071192) (w 0x2e0c28580250dce 0x1fc41d682190222 0x109c3e683310896 0x4001836f179e)) (q (w 0x4e40778887002e 0x1e72002c003000a 0x6c00e8005002e 0x4005800105f6) (w 0x13c00a40058006 0x8c00c8077024a 0x3bc08d8091016a 0x2e0018245039a))) (q (q (w 0x5600186510fb5 0x27941b18b8906e9 0x29f42ff8641154e 0x60c5f1848b036e) (w 0x43c22582b90b36 0xcc3514019865e 0xc017879d10ca 0x64402832f0b5e)) (q (w 0x1fdc3e6802f0f3a 0x1ea00cc0030002 0x762108071050e 0x9610c886b159d) (w 0x21e2013c3ad0f31 0x19e430a83f90242 0xcb419380270bfe 0x23c1448487004a)))) (q (q (q (w 0x2c37382ff0386 0x166c1d6801d0d46 0x1e7440287f70572 0x43f88003005e) (w 0x60c00c87070f9a 0x6438380ab0896 0x6c00b8805002a 0x1600082fb000a)) (q (w 0x2e1e780d10b2d 0xc14e80e30565 0xc0b086e6802b 0xc7c5724019802e) (w 0xae42cd85ff0b6a 0xe9c3cc810901fe 0x760de80fb018e 0x8bc2a687af09f1))) (q (q (w 0x16fc121867b0c92 0x740a388250b6e 0x3447388050e0e 0x1f3403987f705fe) (w 0x3610c8479037a 0x19143d78a291015 0x1b640cc88850bba 0x1cc15c859b0292)) (q (w 0x760018219037a 0x8fc21085ed0515 0x1d0411384cd0232 0x20ec2ed864900c2) (w 0x166c2da85bb0b7e 0x8640de80730572 0x9400e8146804b 0x7623c81bd00e6)))))))) (q (q (q (q (q (q (w 0x2f3c5de85270a11 0x1c7c42e81ad11da 0x96001857b06a6 0x1c1c08285f3001d) (w 0x1e7400e8805004a 0x1cc3fb8001001a 0x1f3410c80050032 0x1f6c3f8801b002e)) (q (w 0x864126400d802e 0x24c1d88044801f 0x3444bb85cd0b0e 0x176c2de8141019a) (w 0x4142c485f70bf2 0x5cc38386a3034a 0x166c2c18179007e 0xc10c80730572))) (q (q (w 0x3e3e6800f0f3a 0x54291837d05b9 0x17dc2ed8741040e 0x21c09683250582) (w 0xc10c813d0572 0x3ec09581370d4e 0xed4379815f156e 0x400788050946)) (q (w 0x6c002813d0572 0x2aa400c84350f9a 0x5c3ed800d0fce 0x1fc2006c0170fe2) (w 0x343e6801b0b3a 0x2c2002c017000a 0x91a006c00301de 0x16a007c0030532)))) (q (q (q (w 0x2841dd816f00fe 0x5a4070806b043e 0x4bc0e9843f030a 0x8c01840158006) (w 0x17406a86e70d46 0x1b743f887cd0912 0x1c1c169801b01d6 0x37c17688050086)) (q (w 0x3bc2b8800d0fb6 0x1e24017879d000e 0x660018017000a 0x1c1c00c8b470305) (w 0x37c17682d30086 0xbc3ce8007100a 0x3bc2b8800d0fb6 0x5c36480050f12))) (q (q (w 0x241a1400d8006 0x11c40b282f30b86 0xcdc0ab890908ea 0xe438340098922) (w 0x1b9c21f80f10012 0x4f414c87b70fee 0x1c3f880b706ce 0x4543f380010f9a)) (q (w 0x5c00680050f12 0x56428f40098006 0x4fc27f82950276 0x6600182990442) (w 0xad413b84db0a49 0x8c434a8291027e 0xec445784170032 0x3342d880fb007a))))) (q (q (q (q (w 0x23ec38386a30196 0x24241f081490db2 0x5d417f84790092 0x152c2ae85850012) (w 0x1cc14c87b70fee 0x10d43f887cd0036 0x1f9c0038367001a 0x143c487db022a)) (q (w 0x260018001002e 0x16e42d480210b2d 0x59405e8103031a 0x1343008603091e) (w 0x1e1c08683e10112 0x5f45d840198842 0x1f416780c904ea 0x25c13289290cfa))) (q (q (w 0x146400c86a3029e 0xc1415a80e105da 0x1f343db87f70002 0x4543f3801b027a) (w 0x3c407c8007001a 0x5c3c4843f0532 0x15d200cc003000a 0x31433389e51712)) (q (w 0x186c3228603121e 0x85411285dd0bb6 0x81c1088929059e 0x1cc3db87f70032) (w 0x1c00687cd0036 0x3e400081150fce 0x1e2421f829901e2 0x660018005002e)))) (q (q (q (w 0x15c1c58421115d 0x31c01a86a3074e 0x643838133005a 0xa6421f80f101f2) (w 0x1f3400d8073027a 0x1c1b3800d086a 0x143c481150fce 0x660018001002e)) (q (w 0x11fc06188091459 0xc8c02b82e1141e 0x1c1b3829901f2 0x760018135007a) (w 0x10c445783f10d31 0x95402384170856 0x1fdc09a801d052a 0x1b9c00380730f6e))) (q (q (w 0x7600183e10d46 0xa04010c649032d 0x23ec13085bf0486 0xc8c16782e101f6) (w 0xd9c14c854b01f2 0x138a012c003000e 0x2ba41e386a707a2 0xc94463847f08c6)) (q (w 0xc0038299059e 0x9c5548928804f 0x741108025052a 0x1edc3fb854b0d2a) (w 0x11e41f086a3086a 0x1f3400086e705fe 0x62c0fa87e70036 0x5c3c481150032)))))) (q (q (q (w 0xd9c006813d000a 0xccc1948020803b 0x52450a85bf0486 0xad2010c47905fe) (w 0x840658299003a 0x1f9c00380190dce 0x1cc0028789022a 0x1edc3e6800d0036)) (q (w 0xc00080170fee 0x3143338080803b 0x186c322854d121e 0x8942eb85dd0cf6) (w 0x3e449482cf042a 0x81c107821109e2 0x1cc14c87b7003a 0x1c00687cd0036))) (w 0x64373847905fe 0x1e2408a87e70002 0x660018017000a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,124),(1,53),(2,55),(3,100609676443681),(4,8523530305),(5,17614096554156082120506435504072441862),(6,24),(7,855784546259689607),(8,2576163154592851823029369329393689),(9,37782510878124769542406152),(10,4564072055984705793070894891073671),(11,121),(12,140202161479711),(13,40),(15,54500498000311229117889759024435970064),(17,716158662482231443),(20,794788638271131481071851741209),(27,38386604821502869941461000),(28,554662124447028627077896274068),(43,896320791733747847),(44,512562491040582404105995206801),(47,31133308234798268361678855),(51,323983210937235315862179579319251872391288),(64,4021795574921199894572),(65,345764107516501198315132876777868848431249),(69,3579060206902842753032),(77,43525757161605186181136409),(82,16845537413),(91,4685936918815461416992),(97,240188780772654411993527296020),(99,1148536115768320150),(108,6936777500419930759220),(109,8296488536912743199085680914571289),(112,12483674284),(120,801735851965055028),(121,103915527053364),(138,15101255863),(142,4503165401215313196312055503683704),(145,15237474523479363805209),(148,5172571589350896433175173101985800),(152,109411407282228),(173,105015642783903),(174,9408623198495705374772),(177,1013416031312674868),(196,1148541613729366175),(213,1153061707239055532),(216,1013416031379775540),(256,7121271975400583823510),(263,11611185204),(272,11678310534),(289,10367633169960086642720),(302,11806479192864413949969),(307,99135717629532080812924953),(324,4612122917624860950560),(332,12282388532),(337,101167016222772),(346,846774597487591476),(360,106115288719412),(398,10330568511489306730504),(424,28412966809682178847457288),(432,1148555357825917087),(487,15053020595190753755202),(519,1148524020133707828),(521,106115154288692),(530,262472305868950137102397882384),(539,14161658060),(543,10537312308),(625,515044718533180521813973803150),(628,3468379716619109343251),(676,869295895099056180),(682,45640750111584737416126472),(713,1823994134176776196),(766,4685968447312595968073),(780,3481929),(785,14610298737421724516418),(789,100615985537171),(822,14093951028),(829,3416445),(830,80273342496888),(844,119860593524856),(919,9408807852129016660127),(946,8301967182756440096913),(1034,3579060201952221798408),(1038,3383639),(1091,1679508),(1093,3383655),(1100,14094073989),(1124,1013432525396369528),(1136,24181209932196912868540424),(1172,968374535333118072),(1175,9445881521098324369567),(1214,138004548583588),(1215,62871669679760696973426833),(1279,14905446628855839596585),(1290,19647332235236435579535368),(1317,196819494248527),(1354,68009715161149554038136982),(1361,84628017435291377369079833),(1412,38386604821521011883319304),(1416,154487222747158),(1417,180758892994059742028555821076),(1422,12618144960200965808201),(1444,824246153117728888),(1452,24181209932196912868524040),(1513,1794196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539748 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x4c411082310071 0xd7c39780c700ae 0x3409e82990266 0x1400b8789022a) (w 0x64383401d8006 0x1f6c0048805003a 0x24a2004c01706ce 0xb442a482010546)) (q (w 0xa643ed80090f3a 0xc00280170f12 0x16414880668013 0x3c4011808302b6) (w 0x1b9c07d81cf087e 0x441a8809b0a16 0xa642ae84890bfa 0x1c1c26080070896))) (q (q (w 0x1e243f883ad102a 0x6c0398009000a 0xc00b800d0f9a 0xd84052867c8023) (w 0x18ac0ae8699001e 0x10fc078888717a6 0x5c3c4835f0532 0x1532007c003000a)) (q (w 0x16dc121867b0102 0x1b9c17f847901b6 0x1c1c0088805001e 0xa241e78623102a) (w 0x1fdc3db83ad0026 0x1cc3f880010116 0x1f34004800d0036 0x1400b8789000e)))) (q (q (q (w 0x36433e400f8006 0x74c3158299002a 0x10dc33640118006 0x221c0e98a95023a) (w 0x3cc2aa8003087e 0x221c0ad88c90022 0x1fc414c843f01e2 0x1f3400d8073027a)) (q (w 0x1c00680090896 0x3c3f380050f12 0x1a62008c003002e 0xa412e401582da) (w 0x1d9400a4019850e 0x5646481dd033a 0x19ec23d83e30a99 0x16dc24a8493084a))) (q (q (w 0x760a3835111c2 0x560ad801501c1 0x2e421b889900f9 0x138c12a8095013a) (w 0x541078295056a 0x1e2414c888712fe 0x3409e8005002e 0x5600181dd0866)) (q (w 0x292c00f839d04cd 0x222c30c8593163a 0x16ec19589ff103a 0x28545898b590b6a) (w 0x42c00a80cb0292 0x1a8c00e80fb0202 0x4437382ff0032 0x1fdc0008b090e0e))))) (q (q (q (w 0x3400d80730f6e 0x1fc43e68009075a 0x1f9c0028789000e 0x460018017001e) (w 0xeb40838b111545 0x25f41d08188802b 0x54383892f06be 0x15e40d5820f09fe)) (q (w 0x1cc00888050252 0x241d6800d0036 0x1e2400387f10f9a 0x5c00787e7000a) (w 0x2c06140078006 0xa24009805f09d2 0x6f423c8489016e 0xda005c3ad00e6))) (q (q (w 0x6c40b18707034a 0x2c3f3800305a2 0x1cc3db87f70002 0x241d6800d0036) (w 0x104c37387f10f9a 0x5c3c480070f3a 0x16d2000c003000a 0x2d24383831d0246)) (q (w 0xa8c0008805081e 0x1e7420982d10dce 0x6c0398009000e 0x1e243f882990f9a) (w 0xc0068017000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h56 h58 h59 h64 h106 h108 h110 h114 h116 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2685 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539748 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4161,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1972 37),Z3616⟩,⟨(R (R Z193 u84 84) u100 100),Z1187,Z2383,Z3881⟩,⟨Z516,Z1527,(R u120 Z2793 120),Z3972⟩,⟨Z709,Z1653,Z3306,Z4055⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z985 u84 84) u115 115),Z2029,Z3663⟩,⟨Z343,(R u121 Z1277 121),Z2413,(R Z3911 u115 115)⟩,⟨Z545,Z1548,(R u120 (R u116 Z2902 116) 120),Z3992⟩,⟨Z775,(R u114 (R u106 Z1755 106) 114),Z3339,Z4078⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1078 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3758⟩,⟨(R u65 Z434 65),(R (R Z1366 u28 28) u59 59),Z2435,Z3931⟩,⟨(R Z586 u28 28),Z1573,(R u121 Z3137 121),Z4016⟩,⟨Z792,Z1825,Z3447,Z4102⟩⟩,⟨⟨Z150,(R u21 Z1131 21),(R (R Z2221 u108 108) u123 123),Z3825⟩,⟨(R u106 Z492 106),Z1447,(R (R u114 Z2592 114) u122 122),Z3951⟩,⟨Z618,Z1599,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4035⟩,⟨Z814,(R u37 Z1907 37),Z3517,(R Z4134 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z894,(R u101 Z1988 101),Z3620⟩,⟨Z288,(R Z1205 u56 56),Z2388,Z3895⟩,⟨Z520,Z1536,(R u114 Z2798 114),Z3979⟩,⟨(R Z723 u110 110),Z1657,Z3318,(R Z4062 u124 124)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1015 u28 28) u52 52),Z2046,Z3670⟩,⟨Z375,Z1326,Z2417,Z3918⟩,⟨Z550,Z1556,(R u121 Z2940 121),Z3998⟩,⟨Z780,Z1770,Z3395,Z4084⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1103 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3764⟩,⟨Z455,(R Z1390 u123 123),(R (R Z2458 u44 44) u64 64),(R Z3937 u124 124)⟩,⟨(R (R Z591 u28 28) u44 44),Z1584,Z3155,(R Z4020 u84 84)⟩,⟨Z796,(R (R Z1844 u44 44) u52 52),Z3465,(R Z4108 u100 100)⟩⟩,⟨⟨Z156,(R u21 Z1144 21),(R u101 Z2313 101),Z3858⟩,⟨(R u106 Z498 106),(R u85 Z1487 85),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3959⟩,⟨Z647,Z1609,(R Z3258 u123 123),Z4040⟩,⟨Z818,(R u37 Z1913 37),Z3530,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u114 Z929 114),(R u101 Z1998 101),Z3641⟩,⟨(R Z298 u69 69),(R u120 Z1218 120),Z2392,(R Z3900 u84 84)⟩,⟨Z532,Z1540,Z2826,Z3983⟩,⟨Z748,(R u37 (R u1 Z1672 1) 37),Z3323,Z4066⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1060 85),(R u120 Z2053 120),Z3721⟩,⟨Z401,(R Z1337 u122 122),Z2424,(R Z3922 u84 84)⟩,⟨Z556,Z1560,(R u121 Z2944 121),Z4006⟩,⟨Z784,Z1775,Z3427,(R Z4090 u115 115)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1107 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3791⟩,⟨Z470,Z1421,(R (R Z2483 u108 108) u110 110),Z3942⟩,⟨Z603,Z1588,Z3193,(R Z4025 u84 84)⟩,⟨Z806,(R u101 Z1889 101),Z3496,(R Z4113 u100 100)⟩⟩,⟨⟨Z160,(R u85 Z1159 85),Z2332,Z3863⟩,⟨Z502,Z1503,(R u37 (R u21 Z2716 21) 37),(R Z3963 u84 84)⟩,⟨(R Z669 u69 69),(R (R Z1629 u28 28) u64 64),(R Z3263 u123 123),Z4045⟩,⟨Z822,(R u101 Z1938 101),Z3570,(R (R Z4151 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z945,Z2016,Z3656⟩,⟨Z333,(R u121 Z1265 121),Z2408,Z3905⟩,⟨Z541,Z1544,(R u120 Z2841 120),Z3987⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),Z3328,(R Z4072 u115 115)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1069 85),(R u121 (R u106 Z2100 106) 121),Z3747⟩,⟨Z405,Z1341,Z2428,Z3926⟩,⟨Z560,Z1566,(R u58 (R u57 Z2953 57) 58),(R Z4012 u124 124)⟩,⟨Z788,Z1809,Z3434,(R Z4098 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1112 85),Z2209,Z3820⟩,⟨(R Z484 u42 42),(R (R Z1442 u84 84) u124 124),(R (R Z2487 u108 108) u110 110),Z3946⟩,⟨(R Z614 u108 108),Z1595,(R (R Z3209 u110 110) u122 122),(R (R Z4031 u84 84) u124 124)⟩,⟨Z810,(R u101 Z1895 101),Z3510,Z4128⟩⟩,⟨⟨Z178,(R u85 Z1169 85),Z2345,Z3873⟩,⟨Z506,Z1513,(R (R Z2776 u50 50) u56 56),Z3967⟩,⟨Z692,Z1635,(R u120 Z3298 120),Z4050⟩,⟨Z830,(R u37 Z1959 37),Z3578,(R Z4157 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4165 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1985 101),Z3617⟩,⟨Z284,Z1193,Z2385,Z3883⟩,⟨Z517,Z1530,(R u120 Z2794 120),(R Z3974 u115 115)⟩,⟨(R Z719 u110 110),Z1654,(R u120 Z3310 120),Z4056⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1011 u28 28) u52 52),(R Z2034 u56 56),Z3665⟩,⟨Z344,Z1288,Z2414,(R Z3915 u124 124)⟩,⟨Z546,Z1550,(R u120 (R u116 Z2903 116) 120),(R Z3993 u100 100)⟩,⟨Z776,(R u106 Z1756 106),Z3341,(R Z4079 u100 100)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1080 21),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3760⟩,⟨(R u65 Z437 65),(R (R Z1367 u25 25) u59 59),Z2437,(R Z3933 u115 115)⟩,⟨(R (R Z588 u28 28) u44 44),Z1580,(R u121 Z3138 121),(R Z4017 u84 84)⟩,⟨Z793,(R (R Z1839 u44 44) u52 52),Z3449,(R Z4104 u100 100)⟩⟩,⟨⟨Z151,(R u21 Z1132 21),(R Z2222 u123 123),Z3830⟩,⟨(R u106 Z495 106),(R u85 Z1475 85),Z2613,Z3952⟩,⟨(R Z643 u5 5),Z1600,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4036⟩,⟨Z815,(R u37 Z1908 37),Z3521,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z908 u50 50),(R u101 Z1995 101),Z3632⟩,⟨Z289,(R Z1206 u56 56),Z2389,Z3896⟩,⟨Z521,Z1537,Z2806,Z3980⟩,⟨Z724,Z1658,Z3319,Z4063⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1044 21),(R u120 Z2047 120),Z3689⟩,⟨Z379,Z1328,Z2418,Z3919⟩,⟨Z551,Z1557,(R u121 Z2941 121),Z4000⟩,⟨Z781,Z1771,Z3399,Z4085⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1104 85),Z2170,Z3784⟩,⟨Z459,(R Z1391 u123 123),(R (R Z2460 u44 44) u64 64),Z3938⟩,⟨Z592,Z1585,Z3158,(R Z4021 u84 84)⟩,⟨Z797,(R u37 Z1873 37),Z3467,(R Z4109 u100 100)⟩⟩,⟨⟨Z157,(R u85 Z1156 85),(R u101 Z2317 101),Z3860⟩,⟨Z499,Z1496,(R (R Z2619 u52 52) u59 59),Z3960⟩,⟨Z648,Z1614,(R Z3259 u123 123),Z4041⟩,⟨Z819,(R u37 Z1914 37),Z3545,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z930 u84 84),(R u101 Z1999 101),Z3645⟩,⟨Z305,(R u120 Z1223 120),Z2394,Z3901⟩,⟨Z533,Z1541,(R Z2829 u56 56),Z3984⟩,⟨Z749,(R u101 (R u65 Z1692 65) 101),Z3325,(R Z4067 u100 100)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1062 85),(R u120 Z2057 120),Z3722⟩,⟨Z402,(R Z1338 u122 122),Z2425,Z3923⟩,⟨Z557,Z1561,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4007⟩,⟨Z785,Z1782,Z3428,Z4092⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1108 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3792⟩,⟨Z471,Z1423,(R (R Z2484 u108 108) u110 110),(R Z3943 u84 84)⟩,⟨Z605,Z1589,(R (R Z3205 u110 110) u122 122),(R (R Z4027 u84 84) u115 115)⟩,⟨Z807,(R u101 Z1890 101),Z3506,Z4124⟩⟩,⟨⟨Z161,(R u85 Z1166 85),Z2333,Z3864⟩,⟨(R u106 Z503 106),Z1504,(R u101 (R u85 Z2736 85) 101),Z3964⟩,⟨(R Z670 u69 69),(R Z1630 u64 64),(R u120 Z3292 120),(R Z4047 u124 124)⟩,⟨Z823,(R u101 Z1941 101),Z3572,(R Z4152 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z946,Z2020,Z3658⟩,⟨Z334,(R u121 Z1268 121),Z2409,(R Z3906 u100 100)⟩,⟨Z542,Z1545,(R u120 Z2842 120),Z3988⟩,⟨Z772,Z1712,Z3333,Z4074⟩⟩,⟨⟨(R u65 Z71 65),(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),Z3749⟩,⟨Z406,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2429,Z3927⟩,⟨Z564,Z1569,(R u58 (R (R Z2972 u42 42) u50 50) 58),Z4013⟩,⟨Z789,(R (R Z1812 u100 100) u115 115),Z3436,Z4099⟩⟩,⟨⟨Z139,Z1128,(R (R Z2217 u108 108) u123 123),Z3821⟩,⟨Z486,(R (R Z1444 u84 84) u124 124),(R u116 (R u114 Z2580 114) 116),Z3947⟩,⟨(R Z615 u108 108),Z1596,(R (R Z3210 u110 110) u122 122),(R Z4032 u84 84)⟩,⟨Z811,(R u101 Z1898 101),Z3512,(R Z4130 u124 124)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u85 Z1170 85),Z2349,Z3874⟩,⟨Z512,Z1514,(R u120 (R u114 Z2790 114) 120),Z3968⟩,⟨Z698,Z1643,(R u120 Z3299 120),Z4051⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),Z3579,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4166 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1986 101),Z3618⟩,⟨Z286,Z1196,Z2386,Z3885⟩,⟨Z518,Z1532,(R u114 Z2796 114),Z3975⟩,⟨(R Z720 u110 110),Z1655,(R Z3313 u124 124),(R Z4058 u115 115)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1013 u28 28) u52 52),(R Z2035 u56 56),Z3666⟩,⟨Z346,Z1305,Z2415,Z3916⟩,⟨Z547,Z1553,(R u120 Z2909 120),(R Z3994 u100 100)⟩,⟨Z777,(R u114 (R u106 Z1758 106) 114),Z3347,(R Z4080 u100 100)⟩⟩,⟨⟨Z113,(R u21 Z1081 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3762⟩,⟨(R u65 Z443 65),Z1375,Z2444,Z3934⟩,⟨(R (R Z589 u28 28) u44 44),Z1582,(R u121 Z3143 121),(R Z4018 u84 84)⟩,⟨Z794,(R (R Z1842 u44 44) u52 52),Z3452,(R Z4105 u100 100)⟩⟩,⟨⟨Z152,(R u21 Z1133 21),(R u37 Z2278 37),Z3848⟩,⟨Z496,(R u85 Z1481 85),(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z3954 u115 115)⟩,⟨(R Z644 u5 5),Z1603,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4037⟩,⟨Z816,(R u37 Z1910 37),Z3524,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z926,(R u101 Z1996 101),Z3635⟩,⟨(R Z294 u69 69),Z1216,Z2390,Z3897⟩,⟨Z522,Z1538,Z2823,(R Z3981 u84 84)⟩,⟨Z742,Z1659,Z3321,Z4064⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1049 21),(R u120 Z2051 120),Z3716⟩,⟨Z395,Z1331,Z2420,Z3920⟩,⟨Z554,Z1558,(R u121 Z2942 121),(R Z4003 u115 115)⟩,⟨Z782,Z1773,Z3417,Z4086⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1105 85),Z2188,Z3787⟩,⟨Z460,(R Z1392 u123 123),(R (R Z2461 u44 44) u64 64),Z3939⟩,⟨Z596,Z1586,(R (R Z3182 u61 61) u64 64),(R (R Z4022 u84 84) u100 100)⟩,⟨Z804,(R u37 Z1879 37),Z3488,(R (R Z4111 u100 100) u124 124)⟩⟩,⟨⟨Z158,(R u85 Z1157 85),(R u101 Z2322 101),Z3861⟩,⟨(R u106 Z500 106),Z1500,Z2700,Z3961⟩,⟨Z660,(R Z1627 u28 28),(R Z3260 u123 123),(R Z4043 u115 115)⟩,⟨Z820,(R u101 Z1935 101),Z3550,(R Z4148 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z936,Z2009,Z3652⟩,⟨Z331,(R u120 Z1224 120),Z2399,Z3903⟩,⟨Z538,Z1542,(R Z2830 u56 56),Z3985⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),Z3326,Z4069⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1065 85),(R u121 (R u106 Z2093 106) 121),Z3724⟩,⟨Z403,(R Z1339 u122 122),Z2426,Z3924⟩,⟨Z558,Z1562,(R u58 (R u57 Z2947 57) 58),Z4008⟩,⟨Z786,Z1785,Z3432,Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1110 85),(R (R Z2195 u44 44) u59 59),Z3810⟩,⟨Z473,Z1426,(R Z2485 u110 110),Z3944⟩,⟨Z612,Z1591,(R Z3206 u122 122),(R Z4028 u84 84)⟩,⟨Z808,(R u101 Z1891 101),Z3508,(R Z4126 u115 115)⟩⟩,⟨⟨Z163,(R u85 Z1167 85),Z2343,Z3866⟩,⟨(R u106 Z504 106),Z1511,(R u101 (R u85 Z2742 85) 101),Z3965⟩,⟨Z671,(R (R Z1631 u28 28) u64 64),Z3293,Z4048⟩,⟨Z826,(R Z1957 u110 110),Z3575,(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z962,Z2022,Z3660⟩,⟨Z335,(R u121 Z1271 121),Z2411,Z3908⟩,⟨Z543,Z1546,Z2852,Z3990⟩,⟨Z773,Z1725,Z3335,(R Z4076 u124 124)⟩⟩,⟨⟨Z88,Z1076,(R u121 Z2106 121),Z3752⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2430,(R Z3928 u100 100)⟩,⟨Z565,Z1571,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4014⟩,⟨Z790,(R (R Z1814 u100 100) u115 115),Z3437,Z4100⟩⟩,⟨⟨Z141,Z1129,(R (R Z2219 u108 108) u123 123),Z3823⟩,⟨(R u106 Z489 106),(R (R Z1445 u84 84) u124 124),(R u116 (R u114 Z2583 114) 116),Z3948⟩,⟨(R Z616 u108 108),Z1597,Z3211,(R Z4033 u84 84)⟩,⟨Z812,(R u101 (R Z1904 u69 69) 101),Z3514,Z4131⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1180,(R Z2354 u42 42),Z3875⟩,⟨Z513,Z1515,(R u120 (R u114 Z2791 114) 120),(R Z3969 u100 100)⟩,⟨Z700,Z1644,(R u120 Z3304 120),Z4052⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),Z3613,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,(R u101 Z1987 101),Z3619⟩,⟨Z287,Z1199,Z2387,Z3886⟩,⟨Z519,Z1533,(R u114 Z2797 114),(R Z3978 u124 124)⟩,⟨(R Z721 u110 110),Z1656,Z3317,Z4059⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1014 u28 28) u52 52),(R u120 Z2045 120),Z3668⟩,⟨(R Z352 u69 69),(R (R Z1309 u25 25) u28 28),Z2416,Z3917⟩,⟨Z548,Z1554,(R u121 Z2939 121),Z3997⟩,⟨Z778,Z1765,Z3359,Z4083⟩⟩,⟨⟨(R u65 Z115 65),Z1102,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3763⟩,⟨(R u65 Z447 65),(R Z1389 u123 123),(R (R Z2456 u44 44) u64 64),Z3935⟩,⟨(R (R Z590 u28 28) u44 44),Z1583,(R u121 Z3144 121),(R Z4019 u84 84)⟩,⟨Z795,(R (R Z1843 u44 44) u52 52),Z3458,(R (R Z4107 u100 100) u115 115)⟩⟩,⟨⟨Z155,(R u21 Z1142 21),(R u37 Z2285 37),Z3854⟩,⟨Z497,(R u85 Z1482 85),(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z3958 u124 124)⟩,⟨Z645,Z1606,(R (R Z3236 u59 59) u64 64),(R Z4038 u100 100)⟩,⟨Z817,(R u37 Z1911 37),Z3525,(R Z4138 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u114 Z927 114),(R u101 Z1997 101),Z3639⟩,⟨(R Z296 u69 69),(R u120 Z1217 120),Z2391,Z3899⟩,⟨Z531,Z1539,Z2824,(R Z3982 u84 84)⟩,⟨Z747,(R u37 (R u1 Z1666 1) 37),Z3322,Z4065⟩⟩,⟨⟨(R u65 Z64 65),(R u21 (R Z1059 u5 5) 21),Z2052,Z3719⟩,⟨Z400,(R Z1336 u122 122),Z2421,Z3921⟩,⟨Z555,Z1559,(R u121 Z2943 121),(R Z4004 u115 115)⟩,⟨Z783,Z1774,Z3424,(R Z4089 u115 115)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1106 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3789⟩,⟨Z462,(R Z1393 u123 123),(R (R Z2482 u108 108) u110 110),Z3940⟩,⟨Z597,Z1587,Z3188,(R Z4024 u84 84)⟩,⟨Z805,(R u37 (R Z1888 u5 5) 37),Z3495,(R Z4112 u100 100)⟩⟩,⟨⟨Z159,(R u85 Z1158 85),(R Z2325 u110 110),Z3862⟩,⟨(R u106 Z501 106),Z1501,(R u37 (R u21 Z2710 21) 37),Z3962⟩,⟨(R Z665 u69 69),(R (R Z1628 u28 28) u64 64),(R Z3262 u123 123),Z4044⟩,⟨Z821,(R u101 Z1937 101),Z3564,(R Z4149 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z943,Z2011,Z3654⟩,⟨Z332,(R u120 Z1228 120),Z2401,Z3904⟩,⟨Z539,Z1543,(R u120 Z2840 120),Z3986⟩,⟨Z769,(R u101 (R u65 Z1703 65) 101),Z3327,Z4070⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1066 85),(R u121 (R u106 Z2096 106) 121),Z3746⟩,⟨Z404,(R Z1340 u122 122),Z2427,Z3925⟩,⟨Z559,Z1563,(R u58 (R u57 Z2950 57) 58),(R Z4011 u124 124)⟩,⟨Z787,Z1788,Z3433,(R Z4097 u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1111 85),(R (R Z2196 u41 41) u59 59),Z3816⟩,⟨Z476,Z1432,(R Z2486 u108 108),Z3945⟩,⟨(R Z613 u108 108),Z1592,(R (R Z3207 u110 110) u122 122),(R Z4029 u84 84)⟩,⟨Z809,(R u101 Z1894 101),Z3509,Z4127⟩⟩,⟨⟨Z172,(R u85 Z1168 85),Z2344,Z3868⟩,⟨(R u106 Z505 106),Z1512,(R u101 (R u85 Z2746 85) 101),Z3966⟩,⟨Z691,(R (R Z1632 u28 28) u64 64),Z3294,Z4049⟩,⟨Z829,Z1958,Z3577,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z979,Z2026,Z3661⟩,⟨Z336,(R u121 Z1274 121),Z2412,Z3909⟩,⟨Z544,Z1547,(R Z2858 u115 115),Z3991⟩,⟨Z774,(R (R Z1737 u42 42) u50 50),Z3337,Z4077⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1077 21),(R u106 Z2152 106),Z3756⟩,⟨(R u1 Z417 1),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2432,Z3930⟩,⟨Z567,Z1572,(R u121 Z3132 121),Z4015⟩,⟨Z791,(R (R Z1815 u100 100) u115 115),Z3439,Z4101⟩⟩,⟨⟨Z149,(R u21 Z1130 21),(R (R Z2220 u108 108) u123 123),Z3824⟩,⟨Z491,(R (R Z1446 u84 84) u124 124),(R u114 Z2586 114),(R Z3949 u100 100)⟩,⟨(R Z617 u108 108),Z1598,Z3231,Z4034⟩,⟨Z813,(R u37 Z1906 37),Z3515,Z4132⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z1182,Z2382,Z3880⟩,⟨Z515,Z1516,(R u120 (R u114 Z2792 114) 120),Z3971⟩,⟨Z705,Z1651,(R u120 Z3305 120),(R Z4053 u100 100)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1970 37),Z3614,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
