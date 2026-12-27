import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2749370 : Store4 := (node (node (node (node (node (lf 57349) (lf 4058562945784431820814) (lf 51132995510293) (lf 141304358969569)) (node (lf 95118293082253) (lf 12416639145) (lf 69825498701911) (lf 3227955)) (node (lf 101165137297544) (lf 11953940561512800755716) (lf 136904835915945) (lf 98965710602256)) (node (lf 10847144912193109417990) (lf 14027432133) (lf 62129655382064) (lf 139650191573046))) (node (node (lf 10000343173) (lf 3288703017) (lf 14899929238) (lf 3318163)) (node (lf 3422724115) (lf 12819325083) (lf 6510338141) (lf 3342661)) (node (lf 1946378261) (lf 47833655336967) (lf 68727060930637) (lf 123155772080156)) (node (lf 22542538801160) (lf 7449731087) (lf 2072825) (lf 139652204838996))) (node (node (lf 9597689991) (lf 3557187603) (lf 68725987057755) (lf 3227927)) (node (lf 46732801122309) (lf 95509714816837451367415836) (lf 55531981545509) (lf 3342673)) (node (lf 1351717) (lf 1035941177416278150) (lf 1135037413527748780) (lf 1966192)) (node (lf 163831125229612) (lf 62127843418185) (lf 8389615675) (lf 139653278580836))) (node (node (lf 9731907719) (lf 34638307680295) (lf 123709890977949) (lf 3260709)) (node (lf 1237015) (lf 140200551833775) (lf 131407277777095) (lf 3178861)) (node (lf 125905424130181) (lf 745549) (lf 132507192058031) (lf 109963242962996)) (node (lf 15906250925) (lf 123709085556881) (lf 69827243532351) (lf 15906250925)))) (node (node (node (lf 1106053) (lf 16040468655) (lf 414377900465750036) (lf 141304224686305)) (node (lf 113261375774854) (lf 16711622837) (lf 12913153249393756520526) (lf 3309885)) (node (lf 12349259912) (lf 117111478853765) (lf 128108474212521) (lf 117657408552976)) (node (lf 127005875314855) (lf 13758931085) (lf 9445818464107210014896) (lf 125357748158536))) (node (node (lf 13221601413) (lf 3288670225) (lf 6241869907) (lf 3211529)) (node (lf 5570224147) (lf 33539064504349) (lf 141302345490641) (lf 3260743)) (node (lf 6241361941) (lf 12027664488512367419398) (lf 13429734148748914294828) (lf 136349911810076)) (node (lf 97318121824393) (lf 16040730831) (lf 2072805) (lf 131955757547606))) (node (node (lf 11208351879) (lf 11289668611578937106450) (lf 53332555767885) (lf 3162395)) (node (lf 12147925139) (lf 139100905906333) (lf 55531914428452) (lf 3277149)) (node (lf 55528894308389) (lf 44535120437257) (lf 62129856897071) (lf 98967321215016)) (node (lf 12483674284) (lf 62128917192721) (lf 13946306041455445753914) (lf 138554572243056))) (node (node (lf 9731907717) (lf 34088551858214) (lf 139103322218709) (lf 3211559)) (node (lf 1252047976952643590) (lf 516145) (lf 130857454854310) (lf 3342701)) (node (lf 1026919682631049348) (lf 1794253) (lf 140203773452463) (lf 125356405981236)) (node (lf 15906349229) (lf 132506252353681) (lf 69827176415294) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 52232641372183) (lf 1157563659344281824)) (node (lf 792713258540826760) (lf 4094124083) (lf 140202833862875) (lf 3309887)) (node (lf 1270064574820999186) (lf 954875284611965060) (lf 136904835670185) (lf 131951059927056)) (node (lf 819750800968704134) (lf 5436465223) (lf 9445818463007429755056) (lf 139651399532616))) (node (node (lf 7231862348606289805445) (lf 91882494582086001678942224) (lf 6376087579) (lf 3244301)) (node (lf 84672462880915) (lf 4094074909) (lf 1153045214564942032) (lf 3195211)) (node (lf 990895282651873428) (lf 127007486189767) (lf 132507057823917) (lf 1474612)) (node (lf 8560118009301034123428) (lf 13893165199) (lf 1876149) (lf 125359358771296))) (node (node (lf 13356032135) (lf 29140480991253) (lf 68725987057693) (lf 3326235)) (node (lf 10537312389) (lf 8523341883) (lf 61029808365639) (lf 3277151)) (node (lf 55528894275589) (lf 43985364615176) (lf 69826438291503) (lf 117659019165736)) (node (lf 7315267629) (lf 114912858284177) (lf 68726792364093) (lf 7315267629))) (node (node (lf 13490004101) (lf 105015642742935) (lf 139103322218653) (lf 3326247)) (node (lf 12282159239) (lf 46734412161093) (lf 130857387475110) (lf 3342703)) (node (lf 56628003282983) (lf 5436448837) (lf 1144045712428351662) (lf 109963377180726)) (node (lf 3288719399) (lf 6107603027) (lf 140754603065566) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 3288719401) (lf 51682885550102) (lf 3227907)) (node (lf 936845489248239752) (lf 8254906427) (lf 140202699612375) (lf 3195205)) (node (lf 120409073885339) (lf 47834058006599) (lf 9150666052579047833768) (lf 100066027552796)) (node (lf 26940786663461) (lf 7449731143) (lf 811091) (lf 126458065109076))) (node (node (lf 4764803079) (lf 132503030800529) (lf 14967070875) (lf 3277077)) (node (lf 46732801122323) (lf 33538661785629) (lf 194620404039779) (lf 3342667)) (node (lf 6509797393) (lf 127008023109831) (lf 139104127590573) (lf 1753174)) (node (lf 8560118009301034107016) (lf 53331750412361) (lf 17249018041) (lf 139653010145376))) (node (node (lf 40134926016521) (lf 29140413874196) (lf 105180088500219139439820828) (lf 3326241)) (node (lf 14295408773) (lf 69823216705591) (lf 60480052543558) (lf 3162467)) (node (lf 99517413531813) (lf 1044945627757707400) (lf 13503584177088541343790) (lf 131952670539816)) (node (lf 7315365933) (lf 123709085556937) (lf 563017030879117372) (lf 7315365933))) (node (node (lf 13490266249) (lf 101167352037526) (lf 1826911) (lf 3260715)) (node (lf 118209782145159) (lf 55530236715013) (lf 136905372803303) (lf 3277179)) (node (lf 56628540203047) (lf 7315497029) (lf 62129722499121) (lf 125356540198966)) (node (lf 3154436111) (lf 12470404365078758055954) (lf 140203706269886) (lf 3154436111))))) (node (node (node (node (lf 155653) (lf 11879702695) (lf 50583239802948) (lf 141304358904033)) (node (lf 112710479126669) (lf 136901614297257) (lf 69825498701903) (lf 3277107)) (node (lf 10067542152) (lf 117111747322053) (lf 128108608430249) (lf 100065222246416)) (node (lf 100617059377319) (lf 15906513101) (lf 132507192107217) (lf 116561655005256))) (node (node (lf 11074084997) (lf 26941055115281) (lf 14430027926) (lf 3326211)) (node (lf 5570207763) (lf 1548349) (lf 6510338129) (lf 3162439)) (node (lf 33537051025429) (lf 56629748359175) (lf 68727060930605) (lf 125354795368476)) (node (lf 26391030841352) (lf 4058707078566841466894) (lf 2040037) (lf 123159664394326))) (node (node (lf 10134560903) (lf 3959873587) (lf 68725718605909) (lf 3277079)) (node (lf 10182836931262867980292) (lf 103916399665309) (lf 59930162274341) (lf 3277139)) (node (lf 29140078370853) (lf 1646665) (lf 1957999) (lf 2031736)) (node (lf 1433773) (lf 62128917192781) (lf 8523833435) (lf 131956831289446))) (node (node (lf 11342520455) (lf 34638307680279) (lf 121510733455517) (lf 3309861)) (node (lf 47832446984211) (lf 105015844192430) (lf 128108608413863) (lf 3195245)) (node (lf 99517413499013) (lf 745551) (lf 140203907735759) (lf 116560312827956)) (node (lf 12684992677) (lf 132505178579089) (lf 69826438225983) (lf 12684992677)))) (node (node (node (lf 1204357) (lf 12819226791) (lf 50583239688212) (lf 141303956250849)) (node (lf 3288473609) (lf 16711622825) (lf 12913288357932669026382) (lf 3162431)) (node (lf 12349243528) (lf 125907571875973) (lf 136905372803273) (lf 123154966773776)) (node (lf 127004935774343) (lf 15906611405) (lf 8892402629997261095088) (lf 126457259802696))) (node (node (lf 11074183301) (lf 7583703081) (lf 8255152219) (lf 3227913)) (node (lf 3025491222364862709779) (lf 68723570860085) (lf 1153045214564942032) (lf 3293511)) (node (lf 6241624093) (lf 12027736546106405347334) (lf 13429788193594314162220) (lf 138548935098396)) (node (lf 128104447402121) (lf 14027448463) (lf 2072789) (lf 136353804124246))) (node (node (lf 13355835527) (lf 1482805) (lf 68725987057749) (lf 3195163)) (node (lf 14295408787) (lf 1135011022429913260) (lf 59380406452260) (lf 3293533)) (node (lf 55528088969221) (lf 43985364631620) (lf 69826572574799) (lf 100066832859176)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 2072701) (lf 139654083887216))) (node (node (lf 92918464454789) (lf 34088551858198) (lf 123709890928797) (lf 3227943)) (node (lf 1252047979033059334) (lf 499761) (lf 1071984270166769830) (lf 3211631)) (node (lf 1368103) (lf 1794255) (lf 131407143362735) (lf 131953475846196)) (node (lf 15906218125) (lf 8855446076609906966728) (lf 69826371108926) (lf 15906218125)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 51682885648454) (lf 3162371)) (node (lf 936828446616682632) (lf 8254890043) (lf 123710025162959) (lf 3326271)) (node (lf 1270064576834273307) (lf 1026932878649892996) (lf 9150666052579048063176) (lf 138548129792016)) (node (lf 1035923583082487942) (lf 6376005711) (lf 1007715) (lf 117661971955796))) (node (node (lf 1105927) (lf 132503030849705) (lf 4501428942933745877018) (lf 3178773)) (node (lf 1220629) (lf 8389107765) (lf 140752589668560) (lf 3244363)) (node (lf 990895282651873420) (lf 127008023060679) (lf 139104396091597) (lf 1490998)) (node (lf 8560081976655523119240) (lf 16040845519) (lf 1745077) (lf 126458870415456))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 68725718556749) (lf 3211553)) (node (lf 12147990677) (lf 4228309039) (lf 61029808365607) (lf 3293535)) (node (lf 10773132750418941878276) (lf 1044949476249747652) (lf 69826438094895) (lf 123156577386536)) (node (lf 4094009381) (lf 132506252353743) (lf 68727664902236) (lf 4094009381))) (node (node (lf 110512261111941) (lf 855785096552431766) (lf 121510330736797) (lf 3162411)) (node (lf 14429642887) (lf 55530505183301) (lf 132506789404901) (lf 3252619)) (node (lf 30239321546759) (lf 6241787981) (lf 1974385) (lf 116560447045686)) (node (lf 4228259887) (lf 5704933395) (lf 140754603065534) (lf 4228259887)))) (node (node (node (lf 4630683653) (lf 26941189333009) (lf 122609976533143) (lf 3252619)) (node (lf 1204243) (lf 4501284810151336230938) (lf 140202699579599) (lf 3227973)) (node (lf 119859250954395) (lf 56630151028807) (lf 1941613) (lf 109961632350236)) (node (lf 22542605918217) (lf 5302181903) (lf 811059) (lf 131955623329876))) (node (node (lf 2617434119) (lf 1080961229026328744) (lf 122060556427418) (lf 3293461)) (node (lf 29139004465157) (lf 68723570810925) (lf 1876069) (lf 3178833)) (node (lf 794653) (lf 118211393151111) (lf 139104127393965) (lf 1835104)) (node (lf 385069) (lf 62127843434569) (lf 140754200363192) (lf 126459138850916))) (node (node (lf 9740061023700435124228) (lf 32988905898004) (lf 105181121531399715726917660) (lf 3178789)) (node (lf 14295670933) (lf 69823216672815) (lf 60480052543526) (lf 3228003)) (node (lf 125905692598437) (lf 1044949476249747592) (lf 13503584176538181550126) (lf 138549740404776)) (node (lf 3984766962290204639244) (lf 132505178579145) (lf 68726725247036) (lf 3984766962290204639244))) (node (node (lf 7379454313395251101828) (lf 104465886920854) (lf 53332690034775) (lf 3309867)) (node (lf 12416376981) (lf 55531042086981) (lf 132506789404873) (lf 3309947)) (node (lf 56628540137479) (lf 5167947789) (lf 62129789829200) (lf 126456051843126)) (node (lf 7449468967) (lf 1744981) (lf 141304359002353) (lf 7449468967))))) (node (node (node (node (lf 155655) (lf 12819243183) (lf 50583239802900) (lf 141304224751857)) (node (lf 112710479093893) (lf 16711622839) (lf 69825364451415) (lf 3309875)) (node (lf 12349259924) (lf 125907840344261) (lf 132506789388489) (lf 109960827043856)) (node (lf 127005338443943) (lf 14027432077) (lf 141303419363505) (lf 117661166649416))) (node (node (lf 13221568645) (lf 62125695672361) (lf 122060220711062) (lf 3350935)) (node (lf 1812127763) (lf 4094124085) (lf 6510321745) (lf 3211591)) (node (lf 51131384569883) (lf 56630687948871) (lf 68726792429645) (lf 126454307012636)) (node (lf 26391030824968) (lf 14027448519) (lf 2040021) (lf 125358687682646))) (node (node (lf 11208302727) (lf 3691405331) (lf 51133398294557) (lf 3293463)) (node (lf 10182981046450943836164) (lf 139100906021021) (lf 59380406698052) (lf 3178845)) (node (lf 55528357437477) (lf 44535120453701) (lf 69826572574823) (lf 2064508)) (node (lf 1532077) (lf 62128917192777) (lf 8523833403) (lf 138553901154406))) (node (node (lf 13490004103) (lf 30239992635415) (lf 139103053766813) (lf 3326245)) (node (lf 47832446984199) (lf 4228358193) (lf 131407143297191) (lf 3244397)) (node (lf 810742502202318980) (lf 181425459019852) (lf 140203907735727) (lf 117659824472116)) (node (lf 11611185293) (lf 132506252353737) (lf 69827176546398) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 120960574849172) (lf 1157564759124410608)) (node (lf 2951695233922430500872) (lf 1116994424628740264) (lf 12913288357382577635406) (lf 3211583)) (node (lf 1269787) (lf 125908377247941) (lf 136905372803241) (lf 125353990062096)) (node (lf 127005875364007) (lf 15906480269) (lf 9445818464107209818288) (lf 131954818023496))) (node (node (lf 13221666949) (lf 62125695639569) (lf 6376087635) (lf 3293449)) (node (lf 10134659219) (lf 68723570860061) (lf 123709958095056) (lf 3342663)) (node (lf 846763051944411276) (lf 12027736550504854511622) (lf 13429788191944442740780) (lf 139648446742556)) (node (lf 128105521225897) (lf 14966972615) (lf 2072757) (lf 138552827412566))) (node (node (lf 11208417415) (lf 33538661834789) (lf 53332555767837) (lf 3244315)) (node (lf 99516339626131) (lf 1564735) (lf 1062977070777794724) (lf 3342685)) (node (lf 29140078338053) (lf 40136872591368) (lf 69826572574767) (lf 109962437656616)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 68727732019293) (lf 139654889193596))) (node (node (lf 110510650499205) (lf 30239925518358) (lf 139103322218701) (lf 3260711)) (node (lf 12282159251) (lf 4161241136) (lf 127558852591782) (lf 3285391)) (node (lf 30239724216359) (lf 14631420108) (lf 1080995317645164718) (lf 138550545711156)) (node (lf 8707709976289488437388) (lf 8855378520966094717072) (lf 141304358887647) (lf 8707709976289488437388)))) (node (node (node (lf 2483101701) (lf 16040452239) (lf 51682885648406) (lf 3187075)) (node (lf 936845489248256140) (lf 4228341811) (lf 140202833862871) (lf 3350935)) (node (lf 102814874558611) (lf 1026937276964839556) (lf 9150666052579048063144) (lf 1277980)) (node (lf 1035927981531652230) (lf 7449747535) (lf 1007699) (lf 123159530176596))) (node (node (lf 1543577607) (lf 97318390276241) (lf 14967087323) (lf 3195157)) (node (lf 29139004465171) (lf 8389107757) (lf 140752589652176) (lf 3260747)) (node (lf 990895282651824268) (lf 118210990497927) (lf 139104396091565) (lf 1638472)) (node (lf 8560118005452542083208) (lf 16040714383) (lf 1135043460841767092) (lf 131956428636256))) (node (node (lf 1122313) (lf 32988906012708) (lf 51132995575837) (lf 3244321)) (node (lf 14295474325) (lf 8523341879) (lf 56631493189671) (lf 3318163)) (node (lf 10773348923201055662084) (lf 936859236700815496) (lf 13503584177088541540430) (lf 125355600674856)) (node (lf 3020201997) (lf 123709085573265) (lf 68727664902204) (lf 3020201997))) (node (node (lf 11342585993) (lf 104465954168998) (lf 139103053652125) (lf 3195179)) (node (lf 14429905047) (lf 55531042054213) (lf 128108608659657) (lf 3187075)) (node (lf 56628540153895) (lf 7315529805) (lf 62129856946257) (lf 117659958689846)) (node (lf 7449485359) (lf 6107619411) (lf 140754602934462) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 62125695688745) (lf 14899929286) (lf 3260675)) (node (lf 1543675923) (lf 12819341499) (lf 1144037465621479630) (lf 3260741)) (node (lf 119859250946194) (lf 43435608825863) (lf 68727060930661) (lf 116558702215196)) (node (lf 26940786647049) (lf 7449862223) (lf 679987) (lf 136353669906516))) (node (node (lf 4764917767) (lf 3691421747) (lf 1810525) (lf 3326229)) (node (lf 46731190509573) (lf 68723570810909) (lf 59930162520133) (lf 3211601)) (node (lf 794641) (lf 127008023044231) (lf 1080994217999302828) (lf 1867876)) (node (lf 483373) (lf 62128917192783) (lf 8523849851) (lf 131956697071716))) (node (node (lf 9740205138888510980100) (lf 846777897163456660) (lf 123709890978005) (lf 3195173)) (node (lf 99516339626117) (lf 11732696719070832541742) (lf 56631426072614) (lf 3309923)) (node (lf 99517145063557) (lf 1044949476249731208) (lf 140203907735783) (lf 139649252048936)) (node (lf 11879686309) (lf 114912724066449) (lf 1153060608667254972) (lf 11879686309))) (node (node (lf 9887797112474236461060) (lf 101717107974313) (lf 69825498701915) (lf 3326251)) (node (lf 12416376969) (lf 46734412128261) (lf 132506789404841) (lf 3342715)) (node (lf 10846928735012546469894) (lf 7315628109) (lf 62129789829168) (lf 131953610063926)) (node (lf 4228243471) (lf 51132995625029) (lf 141304359002337) (lf 4228243471))))) (node (node (node (node (lf 141838207991812) (lf 11879702671) (lf 46734747664404) (lf 141304224751841)) (node (lf 96216999387271) (lf 12416622761) (lf 69825364418639) (lf 3195197)) (node (lf 101165137297544) (lf 112713432342661) (lf 132506789388457) (lf 116557896908816)) (node (lf 100616656707719) (lf 14832738501) (lf 9445818464107210014928) (lf 123158724870216))) (node (node (lf 11074117765) (lf 7583703085) (lf 6376104027) (lf 3178761)) (node (lf 3422740499) (lf 8389107771) (lf 53332622934096) (lf 3227975)) (node (lf 4093878293) (lf 56630687883271) (lf 68726792429613) (lf 131951865233436)) (node (lf 101716705222823) (lf 14966989007) (lf 2039989) (lf 126458199326806))) (node (node (lf 13355786375) (lf 3959840787) (lf 68725718605853) (lf 3326231)) (node (lf 10537312403) (lf 103915996946589) (lf 59380406698020) (lf 3244381)) (node (lf 29139809902597) (lf 40136939708425) (lf 62129856897103) (lf 2080894)) (node (lf 1532079) (lf 62127843385361) (lf 8255135803) (lf 139653412798566))) (node (node (lf 110512261111943) (lf 34638307581975) (lf 123709890928845) (lf 3162407)) (node (lf 1252030384766599174) (lf 516157) (lf 130857454854342) (lf 3309933)) (node (lf 1026915284316102788) (lf 1695949) (lf 140203773452495) (lf 123157382692916)) (node (lf 15906218149) (lf 132505178546321) (lf 69827176546366) (lf 15906218149)))) (node (node (node (lf 9798992004) (lf 16040452263) (lf 1761367) (lf 1157564758855909600)) (node (lf 97316510998665) (lf 4228358203) (lf 123710025195735) (lf 3277119)) (node (lf 1270046982634954770) (lf 117111747289221) (lf 132506789159081) (lf 126453501706256)) (node (lf 127005875298439) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 138551887888456))) (node (node (lf 13221798021) (lf 7583703057) (lf 8255168603) (lf 3326217)) (node (lf 10403111059) (lf 4094074925) (lf 140752589668572) (lf 3162443)) (node (lf 990878240020267148) (lf 118211393167559) (lf 132507057823949) (lf 1376296)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 1876181) (lf 139652339056726))) (node (node (lf 13355901063) (lf 33538661834773) (lf 68725987057741) (lf 3293467)) (node (lf 117108525670547) (lf 4228341815) (lf 1892455) (lf 3211615)) (node (lf 55528894341157) (lf 43985364631560) (lf 69826438291535) (lf 116559507521576)) (node (lf 4094042157) (lf 123709085573321) (lf 68727731888189) (lf 4094042157))) (node (node (lf 11342520453) (lf 34088551759894) (lf 123709890863261) (lf 3309863)) (node (lf 14429642899) (lf 1613893) (lf 1071984270166769830) (lf 3309935)) (node (lf 25841275035655) (lf 1679437) (lf 1144046262788145326) (lf 139650057355316)) (node (lf 1433647) (lf 5839167571) (lf 141304358887615) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 47834259308566) (lf 3195139)) (node (lf 936845489248256136) (lf 4228341787) (lf 140202833862863) (lf 3178821)) (node (lf 120407060603027) (lf 1630279) (lf 9150634525732254580904) (lf 92369446043676)) (node (lf 1384489) (lf 6375989319) (lf 1007667) (lf 125358553464916))) (node (node (lf 2617319431) (lf 132503030833321) (lf 14832853147) (lf 3227925)) (node (lf 46731190509587) (lf 8389107741) (lf 6913040483) (lf 3293515)) (node (lf 237585) (lf 127007083520135) (lf 139104127590605) (lf 1736788)) (node (lf 8560118009301034123400) (lf 1712209) (lf 2039929) (lf 138553498501216))) (node (node (lf 40134925950983) (lf 32988906012692) (lf 68725718556701) (lf 3293473)) (node (lf 12147925125) (lf 8523341871) (lf 61029808136231) (lf 3342687)) (node (lf 10773348927599370608644) (lf 8560226109437932765320) (lf 13503521126143398363182) (lf 126455112319016)) (node (lf 7315234853) (lf 132505178595473) (lf 68727664771132) (lf 7315234853))) (node (node (lf 13490069641) (lf 104465954168982) (lf 9298167940976811344076) (lf 3244331)) (node (lf 118209782145171) (lf 46734143692805) (lf 128108608659625) (lf 3219847)) (node (lf 56627600613383) (lf 6241755205) (lf 62129856946225) (lf 123157516910646)) (node (lf 4228243495) (lf 5839151123) (lf 1153061708313116862) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 7583703087) (lf 122060220711062) (lf 3293443)) (node (lf 1812111379) (lf 12685107355) (lf 1843297) (lf 3293509)) (node (lf 1286173) (lf 56630687899719) (lf 62129722662957) (lf 117658213859356)) (node (lf 26391030841380) (lf 6375989263) (lf 67076786634802) (lf 138552693194836))) (node (node (lf 4765048839) (lf 3959857203) (lf 53332555817045) (lf 3211543)) (node (lf 46732801187861) (lf 68723570745373) (lf 59930162520101) (lf 3293521)) (node (lf 158336117080080) (lf 963883583378350214) (lf 1135039063399170220) (lf 1884262)) (node (lf 483375) (lf 53331750395977) (lf 8389615707) (lf 138553766936676))) (node (node (lf 9740205152082650513412) (lf 1499191) (lf 139103322218715) (lf 3227941)) (node (lf 117108525670533) (lf 140200551866551) (lf 60480052314150) (lf 3342691)) (node (lf 125906229469349) (lf 647245) (lf 132507192058063) (lf 100067638165556)) (node (lf 12685025453) (lf 132506252353741) (lf 2089087) (lf 12685025453))) (node (node (lf 86321394720901) (lf 12416639157) (lf 53332690001999) (lf 3244337)) (node (lf 12416360585) (lf 55531042021381) (lf 136904835915977) (lf 1179664)) (node (lf 10847144907794660253702) (lf 6241755149) (lf 62129789599792) (lf 138550679928886)) (node (lf 7449600047) (lf 51132995624981) (lf 141304358969585) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104a3e7c31f0825 0x9723e8c32508fe 0x58e06e8163058e 0x1f4e06e815d04b9) (w 0x10523eac5bd0bd1 0x165420147d787de 0xbd426547d98ba6 0x16542f447db8a3a)) (q (w 0x1f7e24d841c8fbb 0xb842f9820f04f5 0x177416282c90392 0xb6c0b682688fc3) (w 0x196c33b81550382 0x184c30c86150c36 0x15142f347e3800e 0x4d414f811c8fcb))) (q (q (w 0x165c13547e7825e 0x1fae11e826a8fd3 0x175a3f6c3ef0809 0xcbc20f47ef8b7a) (w 0x1bb433647f18926 0x1fce25b84d88cdb 0x12aa3fac6f70d61 0x14442dd47f787ca)) (q (w 0x1fee2cc84c88ff3 0x1d0c39a87f90e5d 0x1ffe0c484ec8ffb 0x1792400c3330845) (w 0x201620988038b2a 0x17a2403c335083d 0x1bdc325480985aa 0x142e28585ba8c97)))) (q (q (q (w 0x9a2405c63f01d1 0x10320fcc1fd03f2 0xf9425a41fd8606 0x203e11e8258901b) (w 0x1ada310c6210c89 0x7041b2867b0daa 0xe6c1d088048c8b 0x201619a800e8743)) (q (w 0x19f2408c15904b9 0x108a33ec1c10c4a 0x61c1394813866a 0x205e2cd84c8902b) (w 0x20663a882870ec9 0x1d7a320c6f30c81 0x1d2a40dc7490502 0x206e40d828704fe))) (q (q (w 0x207638b82810e31 0x207e1ac838106b5 0x722323c6250c8d 0x14cc2ee482183ba) (w 0x1032412c4751047 0x33e1818473019e 0x1772413c2df0391 0x123c40348298a36)) (q (w 0x20ae2e185e8900f 0x702416c59d080d 0x62413c467b8cf6 0x10d41c3836c905f) (w 0xe1e25984b5075a 0x6e208bc1170875 0x3bc0074831846e 0x20d639c883381e6))))) (q (q (q (q (w 0x20de07880ed001d 0xcc43c248398f02 0x11cc0fe483b8672 0x20fe03b8102907b) (w 0x21063d485ff0f5d 0x8f4421c2b304a9 0x1dd4423c149108b 0x1d9414582850ea2)) (q (w 0x1eb42d187a50b4e 0x147442047518b42 0x1d962eb85db0b7a 0x9a2144c2890ec5) (w 0x31c007476385aa 0x1fba424c0d11083 0x52412a484b8566 0x213e0598106909b))) (q (q (w 0x95a428c0d10215 0x1fd437548538b3a 0x215e2ab885586ca 0x19dc42cc6f30c31) (w 0x2164359485b800e 0x68242cc365000e 0x8f412a485d803a 0x218637986b290bf)) (q (w 0x104a431c593098d 0x166c13448658902 0x21a611e826890cf 0xb1616282c90391) (w 0x1322435c20d0111 0x1894311486d8292 0x18962cc84c48c47 0x5240cf486f8806)))) (q (q (q (w 0x21ce1f7841290e3 0x174a3edc1490fb5 0xb5443448758b7a 0x113405f840490ef) (w 0x1de428e877c90f3 0x163c0f0858690f7 0x21f62c3854103c3 0xd3a43fc1a70475)) (q (w 0x148c2ea4881878a 0x100a442c2b31107 0x1864003488785ea 0xe0c2a046198c36) (w 0x21ca30dc5890b1e 0xbd43b448898902 0x19f4378488b8ec2 0x1de417a8770911b))) (q (q (w 0x22461bc85d2911f 0x702449c2cd0bcd 0x165c12b485b90b6 0x19de33b81c0912b) (w 0x225e20285950ba5 0xd9244cc5930989 0xb0c0e446b38d66 0x16542eb42c3858e)) (q (w 0xd2a44ec4031137 0x8ac438489f85ea 0x228e03f81349143 0x1d8c452c5970bd1) (w 0x22a62248402914f 0x184e30a8613000d 0x1e9230ac0e10831 0x22323b2c7650b46)))))) (q (q (q (q (q (w 0x17a40ff855705a2 0x8f413648ab8bca 0x22be15985d4915b 0x175a458c0810129) (w 0x22d612b88b38b2e 0x412324c6f50c91 0x1a404948b78166 0x22ee2d087449173)) (q (w 0x25c048838507d5 0x220402a80590e1a 0x220624f87890f7a 0x220445088770ef9) (w 0x22f605f82569103 0x169439b48bf857a 0x230e3f787469183 0x22ec460844b0566))) (q (q (w 0x231e17a886c918b 0x212a464c51d0ba5 0x15408048cb8896 0xd943fa86ce919b) (w 0x22e2246c48d0feb 0xacc3b248b980fe 0xa7c16547658896 0x4d409781df053f)) (q (w 0x21fc08548cf812a 0x23e2ff8203011e 0x1d439e87db0e5d 0x2042d1808f012e) (w 0x92c2e58849119e 0x11dc37f813b0e2a 0xd9c1b583a50762 0x127c0288343067e)))) (q (q (q (w 0x23e09e83fb0b96 0xa2c23bc0790215 0x21fe09e86fe8fb7 0x10e438a88490261) (w 0xf741b685f9086a 0x83410582cb012e 0x1dc0e181c70406 0x42c1428190919f)) (q (w 0x2cc20248d18fb6 0xcc403b88cf11a2 0x92c2e584e500a2 0x21fc39a88bb0896) (w 0x23143b283ef011e 0x17fc3a0813b1176 0x38420b408f918a 0x23e04788c08ecb))) (q (q (w 0x1082467c5950825 0x3d439948d181ea 0x82c2fc48d38842 0x42a46ac28b0322) (w 0x82c419819100de 0x2cc46a85f90842 0x2344469823d04ae 0x147439e48d58566)) (q (w 0x1cd41e2874091af 0x112c46a8479094e 0x169439b85ff00a2 0x1394462808f0666) (w 0x169c398408f9176 0x16ea047c08f118b 0x1440c888d58516 0x16ea46cc08f09c6))))) (q (q (q (q (w 0x236e04784e3050a 0x120446ec5bd1011 0x1e5c450879a91bf 0x16ec14485a30c36) (w 0x1d3c2d285cb02d6 0x23243b442898b4a 0x16f422588810ed6 0x1d3c42587488e9f)) (q (w 0x22243a883330672 0x16ec2d385a30c36 0x8342e5831702d6 0x80c0c282890896) (w 0x23c46d88d90386 0x83645d84e309ca 0x186c3e088a10f95 0x172c2d385a30ede))) (q (q (w 0x6142f9820d0eba 0x23640e182030416 0x5ac45d808f11b6 0x2132047c4e509c6) (w 0x211c3e0420d847a 0x1dbc3c0875d0f9a 0xa1414585a10b46 0x642144c5bb0b4e)) (q (w 0x82c2dd82850516 0xa2602882890be6 0x186e01280290125 0xa2627284e30511) (w 0x1ebc271c3ef082d 0x41403780e11066 0x8f412b80b30216 0x22843ae81890f02)))) (q (q (q (w 0x16942dc87c10f42 0xc5c0b582b30b46 0x182c3e586070f9a 0x16e6144808f0f72) (w 0x1dba3a7c2ef0819 0x1cea2dcc5b90b4e 0x23c14485b90c02 0x16e622b85d68513)) (q (w 0x166c2634751857a 0x115c3f6476b84b2 0x1622440c0bf108f 0x17922c4c58f0706) (w 0x115c20248898a8a 0x2366249841c9193 0x108a46dc48f0839 0x1bdc34c48e181ee))) (q (q (w 0x13c02882788d33 0x23960a0825c91c7 0x1912473c3af0add 0x1372474c54f0aa2) (w 0x82c0c948eb8b32 0x23be022810891db 0x9e413b88e311d9 0x1362476c0f50846)) (q (w 0xf6425a48f18b26 0xf4c25948f388da 0xf4c24984b291eb 0x23e6038885091ef) (w 0x13c247dc51d0ba9 0x23fe2a188fd862e 0x9e2480c51d0995 0x84082490381c2))))))) (q (q (q (q (q (q (w 0x13e42dd40218212 0xd42483c60b120b 0x23ac20b4909878e 0x242e05988e491d7) (w 0x2082486c31f082d 0x13c428c4821840a 0x24461c184b4921f 0x107a311c623000d)) (q (w 0x1641a84913892a 0x209e1708826922b 0x9d248bc4570bb5 0x82c13c4919841e) (w 0x12dc26d491b84ee 0x247e24a8420923b 0x17e2472c2a311c9 0x8a438849218a86))) (q (q (w 0x115c3f747118456 0x1602492c2b71247 0x209c13b4927878e 0x24ae25b84dc9253) (w 0x13ec1ad492d863e 0x11e4257492f87ca 0x24ce05f88c89263 0x24ba49ac5bd0bcd)) (q (w 0xadc38d4937866e 0x218434d49398f1e 0x1484430c30106ca 0xbd43df493b8a3a) (w 0x7940b3493d8f1e 0x1244354027804e 0x59e24383a08093 0x1a1d0c61f000d)))) (q (q (q (w 0x187400346178c2e 0x187633981c0800f 0x70230fc6750381 0x1a0412441c18cf2) (w 0x19d634182488ce7 0xd92124c6850491 0x1ac41b246798d5e 0x1a0e35a83648d03)) (q (w 0xd92342c6b706c9 0x1b0c1fc43658d72 0x1abe36d84b887f3 0x12e2358c6df0971) (w 0x1b6425c46b58dba 0x1ade37c85c88973 0x172235cc6fd0b91 0x1bd434545c98df6))) (q (q (w 0x199e37a86668d17 0x1872351c6f50d45 0x1bd433c461d8dea 0x12e637a84b88cf3) (w 0x197231ac6f70c69 0x1bdc343465d8dee 0x1b0e37b86e28d0f 0x187a30bc6f70c2d)) (q (w 0x1bdc340461f8dee 0x18ae379862a8d03 0x197a31bc6f30c6d 0x1bcc335465f8de6) (w 0x1a6e379869a8cd7 0x19ca353c6f30d4d 0x1bcc35746738de6 0x198637686608d5f))))) (q (q (q (q (w 0x1aa234ec6ed0d39 0x1bb400346a98dda 0x70637681c0800f 0x18b2341c6ed0d05) (w 0x1b5431d462d8daa 0x193e36a864e8c77 0x1a7a32bc6d50cad 0x1b54355469f8daa)) (q (w 0x1afe36a86be8d57 0x1b4a365c6d50d95 0x1b541d046d38daa 0x1a1636a86848743) (w 0x1992349c6950d25 0x1a5432846658d2a 0x19c634a86708ca3 0x18f2317c6950c5d))) (q (q (w 0x1a5432c463d8d2a 0x1a560a4876a8cb3 0x95236ac1490995 0x1caa36cc149102e) (w 0x216a36dc2b10566 0x51c36ec241047e 0xd7236fc25b04ae 0x1b8e28283e50616)) (q (w 0x3a376c23d04ad 0x249a379c0cb01b2 0xd6a37ac22f0a3a 0xb8a37bc3e50a1e) (w 0xb8e2f885f50426 0x1be63e082f50f21 0x12aa37dc0f1001d 0x1dae24b86fd87a6)))) (q (q (q (w 0x205e13a82df1041 0x62427e81b7036a 0x23ec2cb884c9043 0x24fe2e2880890d7) (w 0x84610282110121 0x9e12e80270269 0x250626385930ba5 0x250e1f983f110b1)) (q (w 0x13224a2c3c506a1 0x2cc2cc825d0282 0x95a4a3c40b0806 0x5dc42d4949905a) (w 0x5d426d494b82e2 0x20aa4a6c4b70a8a 0xf0c1b2494f88fa 0x29408843c3877a))) (q (q (w 0x25460ba891c814b 0x14b24a9c2670345 0x9aa4aac6850dce 0x10fc2014957848a) (w 0x13040c0819e92b3 0x257621e882892b7 0x1f7a4afc4bd0b3d 0x151426c4961865e)) (q (w 0x165c1344963896e 0x259e0b9826c92cb 0x1b41b683d10131 0xe742bd496980fe) (w 0x25b608e813292d7 0x23ea4b7c51d0989 0x1e7c3cb89718b7a 0xe24014831292e7)))))) (q (q (q (q (q (w 0x25de2e085d692eb 0x7d42f34979855a 0x7d42f5497b83e6 0x1b84295497d83e6) (w 0x25944bd497f8cf2 0x132a4b2c1f303e2 0x19e435d49818036 0x260e199841c8d77)) (q (w 0x17c24c2c1d10a55 0x15742f849878bf6 0x262e2cd84dc9313 0x176a4c6c4b70b3d) (w 0xbec437498f839e 0xa9c4bb49918a4a 0x264e01e84dc92ef 0x26560fa81f11239))) (q (q (w 0x250a4cbc4b7098d 0x2666202840b05f6 0x264a4cdc39d09b1 0x15742c749938076) (w 0x267e25b84c4933b 0x132a4c0c14b1301 0x1ba24d0c37706fa 0x17a24d1c9850cfa)) (q (w 0x13124d2c2d10b8a 0xccc27349a786fa 0x26ae2ae84fb1353 0x132a1abc3e706ad) (w 0x12fc2cf49ad8a4e 0x17524d8c5cd135f 0x192c08849b39132 0x26de00c81a0936b)))) (q (q (q (w 0x263a4dcc37906c9 0x1574308498f83a2 0x107a4ddc5f50bf2 0x176a4dec31708f2) (w 0x17142f349bf8986 0x270e2b185f09383 0x1f62449c5431125 0x14a24e2c37106ea)) (q (w 0x155a4e3c6850dce 0x88433d49c98de2 0x63427449cb8432 0x1a3e34782dc939b) (w 0x108a4e7c3330849 0x274e19a89d181f2 0x19124eac8270be9 0x48c21949d7934a))) (q (q (w 0x27661f884028247 0x13724edc4b70991 0x5d425b89510732 0x277e18b841e93bb) (w 0xccc1ad49e181c2 0x26b60a289ac93c7 0x1aca4f2c16f0345 0x25624f3c48308fa)) (q (w 0x150c2f5495987e2 0x27ae28e858093d3 0x22724f6c44b0efd 0x21ba4a3c9470546) (w 0xdb24f7c44b0a3a 0xc541ac49f1865e 0x83c0c849f3903e 0xd4a4fac4ed09ce))))) (q (q (q (q (w 0xd4a4fbc35b004a 0x84c2b64315862a 0xd524fcc5f50be2 0xf741aa49fb8086) (w 0x1792036c06d060e 0x158c43e49fd8b7a 0x27fe041813490fb 0x13124cdc31b1335)) (q (w 0xca2179c2f30a4a 0x1a7c3734a01807e 0x9a2501c5290602 0x9b2502c2d302f2) (w 0xe4426c4a0782f6 0x146c2ed4a09872a 0x283624c841c9417 0x139a507c1d702a5))) (q (q (w 0x13a2508c55d09f6 0x284e2ef84e70512 0x13c1d6841b067d 0x18743708528942b) (w 0x1c32180e6942f 0x286e1e784b29433 0x42a50ec54513f9 0x251a50fc07101ae)) (q (w 0x14744d9494785ea 0x288e17a834c9443 0x124c512c0470681 0x41a513c4210846) (w 0x2882514c279008a 0x14742ed4a218566 0x1a40854a2b8566 0x28be07a8422945b)))) (q (q (q (w 0x1084518c3ad0681 0xc6c26c4a338846 0x15142f54a358a8e 0x414021810a946f) (w 0x184c34b83009473 0x28f61cc832a9477 0x13a2466c0b31199 0xd92047c4e7011e)) (q (w 0x40251fc3b90c7a 0x2462520c0d100d2 0x152c2f249198426 0x29160eb897e9487) (w 0x152c18c81670745 0xe8e17a84c882cf 0x1d42523c3e50b21 0xbd420547518b7a))) (q (q (w 0x292e1f284b29493 0x2936213842d0809 0x2142527c2b310d5 0xc24206485180de) (w 0xfa42584a5181be 0x108252ac60914a7 0x57c12e4a5781c2 0x2143f34a59850e)) (q (w 0x296e02a834c810b 0x41a52ec5bd0b3d 0x27dc18a4a5f80f2 0x4d400f8102862b) (w 0xeb4211401f81a2 0x150c26c49f78842 0x298e15988fa94c3 0x1082532c2d50bcd)))))))) (q (q (q (q (q (q (q (w 0x40a533c41d009e 0xcec20f4a6980aa 0x29ae16a87e48677 0x8f4536c2d504d5) (w 0x29ae2de8a6a94df 0x95a538c0b304ad 0x11c42574a738562 0x244648885dc94eb)) (q (w 0xd5253bc3d90959 0x2c253cc3d9060a 0xdb253dc0ef0192 0x1632403c7f1100e) (w 0x3cc19d4205840a 0x1c4371433b8926 0xcd453c88068dc7 0x14fa403c06501e6))) (q (q (w 0x123c21d453f83d6 0x29f616a82ec94f3 0x220a53fc07906b5 0xf1c2bf4883856a) (w 0x8ac2bf4a81845e 0x2a1615985da9507 0x262543c0d30209 0x13321f1c3e30106)) (q (w 0x65c28b4a898282 0x2a2e1a0841c8a2f 0xd72546c44b0805 0x1940844a8f87ca) (w 0x28a2549c0f11523 0x22dc2034a2981e2 0x2a560708104916f 0x177254bc2b312e1)))) (q (q (q (w 0x11c5174a99853a 0x2a761b4849c9537 0x42254fc4790959 0x125c4e14aa180f2) (w 0x2a8e33581809387 0x1afe1e686bf0cdd 0x180c1b383d310f9 0x2a9604e885a90fb)) (q (w 0x9a4502826d059e 0x2aa6104856e954f 0x2aae1be842706c9 0x1912277c55d09dd) (w 0x188a556c2d905b6 0x2272557c0b90182 0x117c53c4ab18896 0x2ace1ec836c94f3))) (q (q (w 0x209c2f94ab5879e 0x1b7636e8256956f 0x286255cc2bb0bad 0x96c11e8241003a) (w 0x107a55dc40104ae 0x13dc3ff4abd81ea 0x26c40eb8a16957f 0x2b062eb85d506fa)) (q (w 0x197c072896702a9 0x259e33d86770742 0x15b2561c1d70bb5 0x9522b6c215076a) (w 0xb2a562c2bb1586 0x105a0e3c1c3038e 0xb2e072826d007e 0x1722563c3910655))))) (q (q (q (q (w 0xfbc4864ac98d0a 0x2b360ef81ae9597 0x1052567c43d0fdd 0x15742f948039006) (w 0xfe634183f895a3 0x2b4e2de84810bc9 0x175256ac44b0fd9 0xd142534ad78a52)) (q (w 0x2b6e42a855895b3 0x2b7607880630201 0x284a56fc3170ec9 0x7ac29e4ae18aba) (w 0x2cc3a7453d871a 0x2b8e03c81028e9f 0x2b821d3c3a70969 0x12542574ae189f2))) (q (q (w 0x2576151895c95cb 0x1772573c0ef1001 0xf7c2c84ae98a6a 0x11b448845918a66) (w 0x2bae16685f49223 0x12d2576c3e90965 0x16bc4ba4aef87be 0xe3429f4975881a)) (q (w 0x2bc62fd8ad08a7f 0x2b723b5c6030ed5 0x114c4c84add8502 0x59e24381669323) (w 0x59a4e2c4531389 0xb44f941678776 0x524407402d86b2 0x10fc224836493e7)))) (q (q (q (w 0x2bd625b886c95e7 0x1b64443895d0da9 0x14f629e813495ef 0x264c42d4af98bba) (w 0x9540f9828f013a 0x21a4136819f04b2 0x95257dc175047a 0x8f457d819f039e)) (q (w 0x4c12c4afb82ea 0x167a57dc23d15f6 0x38c13186230d62 0x10543ea8321063e) (w 0xbd417b8afd8826 0x2bfe1f7840307de 0x221a580c15104b1 0x17f42f84b0387de))) (q (q (w 0x294e3018a52960b 0x2c1e2038aaf15e5 0xa441344b09910e 0x219c26d4b0b851e) (w 0x2c360fa81f310cf 0x2bb2587c31f09b1 0x1b3c2454aed892a 0x110c2014b118d02)) (q (w 0x188c51d8b1386ca 0x38c122826c962b 0x114c4488402962f 0x184c31980c29633) (w 0x2c7614381049637 0xc644398393069d 0x2c7e0e6815690e7 0x28b2590c65b02ad)))))) (q (q (q (q (q (w 0x3240824a2d81ae 0x12043a34b2381de 0x218c47d4b258e72 0xe9e1d384ae90c7) (w 0x2c9e07180e51635 0x2ca61ef846f0961 0x2cae0f881fb0afd 0x12c2521c5951485)) (q (w 0x2552596c3cf092e 0x2cbe2bd857f03a2 0x3a2598c2b50bad 0x2cce13582690076) (w 0x2cd60218047083d 0x179259bc33311b5 0x179a59cc5c3090a 0x1ab41954b3b8fd2))) (q (q (w 0x12142438644967b 0x2d0603a8702967f 0x2d0e1d0866f02fd 0x12725a2c2810efd) (w 0x13d44d44435886a 0x2d1e19184dc9353 0x7760f381dd0b15 0x198a0f3c6130c4d)) (q (w 0x17aa2c5c1550742 0xf142bf4b49890e 0x26642158ac89697 0x12042f549998b3e) (w 0x216235bc59f0d6e 0x166c26d4ac98722 0x52412c4b4d84da 0x6dc01181b0969f)))) (q (q (q (w 0x7ac0f481348047 0x246e13f891a83d3 0x2d460798b350205 0x116633c86c508b1) (w 0x95412b80190b15 0x24d40fd886896a7 0x114c2218aad0c8a 0x15ea5aac2bb0556)) (q (w 0x2d5e2a585e50726 0xbd420382530995 0x121c18c841296b3 0xc8455786b096b7) (w 0x53c12a4b5d863e 0x62c19e84ec96bf 0x2d8e04e8b1a96c3 0x2d9623f847b0d65))) (q (q (w 0x22d25b3c1f50aad 0x17e25b4c457017e 0xac445e4b6b904e 0x2db61788858917b) (w 0x211c20180bd016e 0x2dbe190831907de 0x2dc618480d90819 0xcfa47ec16b11f9)) (q (w 0x13cc2744b73808e 0x2dde0a481a496eb 0x2de635986a70655 0x2bfa5bdc0f504f1) (w 0x42a57fc5bd0902 0x21a25bec109015a 0x16f43f24b7f82ea 0x2e0e5338a8a9703))))) (q (q (q (q (w 0x68a5c2c5230c89 0x3640854b8782ea 0x2cf63118b3c9713 0x185613d83170c29) (w 0x10525c5c16b09d1 0x3c419f4b8d81c6 0x23be02688ee971f 0x2e4607780cb020d)) (q (w 0x40a5c9c0f50211 0x34c0814b959092 0x19a40e9861e972f 0x2e6e208826e9733) (w 0x2e7615282af0cf9 0x1dc1ad4b9f95e6 0x8fc120894a9743 0x5d44c587629747))) (q (q (w 0x2e9e31186ac974b 0xa9c5d4c2b50c89 0x2eb617a8af49757 0x914405c6171015) (w 0x79e0f3805c975f 0x23ae19380e511d5 0x174a5d8c65f0ced 0x9a25d9c5bf0886)) (q (w 0x40a4c5c1751316 0x229a512c423144a 0x5d416a8ba51736 0x2ed602883409737) (w 0x265a5dbc5490c89 0x17525dcc51d0292 0x11044744bbb8b7a 0x1f3c2cc8b0e977b)))) (q (q (q (w 0xf1424084a6961f 0x12e0258340977f 0x251a5e0c2f5080d 0x283c2624bc38896) (w 0x8fc12a4a0f8992 0x120c2a785e4978b 0xbd422189d8978f 0x2a9600c8aa49793)) (q (w 0x6925e5c4d70341 0xf325e6c1450442 0xbfc26446bb8d76 0xc9c4954bcf8296) (w 0x19cc2cf4bd182ee 0xe44521841297a7 0x19dc0b986189487 0x2f5e115858097ab))) (q (q (w 0x174a5ecc22b05d9 0x9da5edc5bf084e 0x73c322427d84fa 0x12dc17a896e97bb) (w 0x2f7e11382ec92df 0x44414d4be1856a 0xa5e14b811297c7 0x16025f2c61f0cd1)) (q (w 0xdcc2bd4be786e6 0x15ea5f4c5210ba6 0x2f940bf4beb8a3a 0xb5c168867a97cb) (w 0x1f9647887e497db 0x2fb258cc3ef1631 0x16417681a50286 0x942064bef8452))))))) (q (q (q (q (q (q (w 0x2fc61cc8364804b 0x136a5f9c0d31639 0x15144448bf58b26 0x2fe60ba8b1697ef) (w 0x19da5fdc0e50c31 0x6644344bfd859e 0x23aa600c2ed17ff 0x7fc26d48eb82f6)) (q (w 0x3640834c0383ee 0x2d1e0bb8b46980b 0x301e59980070c85 0x52425b8afb0341) (w 0x1fee17a87fa95f7 0x21e645e859d10f1 0x3026166816b10d1 0x15fa605c0c10c31))) (q (q (w 0xfc0d14c0d8732 0x15fa607c32b0072 0x2d8a608c39d0726 0x1f5c2098c13807a) (w 0x2742714c1587de 0x18f435380c3181e 0x69260bc3650d66 0x256a60cc0130296)) (q (w 0x170c59c859f0a9a 0x185c3408671014e 0xf460786a50d5a 0x256c5218c0c92b7) (w 0x2de420b495b8826 0x49e09382ec9487 0x17d2606c397082d 0x28ec2014c1b8bfa)))) (q (q (q (w 0x307e1938416983b 0xd94180842713b1 0xd427149d98d42 0xc9e0bb83270346) (w 0x218434f8bed1691 0xa441764c218602 0x100a14ac249052a 0x1efa4d3c2fb134e)) (q (w 0xe642ac4c238b5a 0x265c0cc891d1256 0x265437486f1130a 0x1a841808b12984b) (w 0x309e215859e9627 0x30a634186c908b5 0x2702615c36308b5 0x30b65f6848716ce))) (q (q (w 0x164c2f34c2f8cee 0x1bc41b28b67134e 0x166c4d386809863 0x17142ab829b0dd6) (w 0x194433e81111382 0x16fc2eb41119862 0x2c42619c4431863 0x149c2ea41118222)) (q (w 0x30de17d8402986b 0x30e63118af306ca 0x30ee0ba8b1710b1 0x6840d281f10301) (w 0x30fe01f81a0987b 0x1de2620c6c508b5 0x170456b4c438b52 0x19e432286e115af))))) (q (q (q (q (w 0x17042ea4c458886 0x68c0dd8180988f 0x312661e8b1f02ae 0x312e33c8c451881) (w 0x100a56bc2a715ad 0x17242cf4c4d86f2 0x19a43318c48989f 0x2cf2628c6170742)) (q (w 0x9bc0b9836505e2 0xe5c24282d51736 0x682629c3ef082e 0x198c0ba8b87163e) (w 0x68a62ac3a1167a 0x28ea62bc1a1163e 0x96a62cc017068e 0x31760a48c5b8562))) (q (q (w 0x317e4fe83990c89 0xd92630c3250c89 0x121424385bd1632 0xabc0a7825a98c7) (w 0x17ac2158bf098cb 0x2fc61d08bed0bd2 0x27f43ea81ff18bd 0x272c4ad855698bf)) (q (w 0x12dc19586ab0dde 0xb5c50c80a70b3e 0x26942f48b391012 0x10ac1b18413007a) (w 0xbfc1bb87d707de 0x2f345f6495b85ea 0x4dc095805d05da 0xd94342862f1396)))) (q (q (q (w 0xad461a4c67934a 0x19e46338c40986b 0x319e13f82769883 0x1cca634c6091019) (w 0x2d2416682d518ce 0xddc0708c410732 0x1f5c1f78413007a 0xcaa5a4c2f505fe)) (q (w 0x1a9c053898d931a 0xe641b286b30c46 0x310601e89fd0b7a 0x256c6208b490e61) (w 0x1f5c209840506ee 0xfbc20382f505fe 0xa541158c2492b7 0x167c05383a10c46))) (q (q (w 0xb041764295896e 0x6fc0dd81f70583 0x174114819f0302 0x19c431784c1187a) (w 0x1a94356859f0d0e 0xa5459e832b014e 0xa561bb8413007a 0x272c0cf81450581)) (q (w 0x5d42cf82630486 0xe8459e8689096e 0x104c01e829501c6 0xd8c21584450886) (w 0xbd417f87d707de 0xa5613f892884c7 0xb0627d83e506a5 0x1d12343c27f150d)))))) (q (q (q (q (q (w 0x13ec39f46898b5a 0x1cd43a083e506a6 0x2a1e2d687b686a7 0x24725a4c6890e61) (w 0xbb416e817103fe 0x167c2e085cf1396 0x1a143498623014e 0xf425b832506ca)) (q (w 0x1f1c16087ca8d27 0xb0625d82ef0df2 0x34c3e3c2c7004d 0x1dc438d827f052a) (w 0x3096301880c852b 0x30943be86870e4d 0xe6454182c1052a 0xfbc3498b790722))) (q (q (w 0xc5c1bb843d01c2 0xbd417f84bb007a 0xc945f58352852b 0x188c1b283910732) (w 0xddc177829501c6 0xfbc209803d062e 0x1cc417a82ff0fae 0x30ec349429584c6)) (q (w 0x139a160c03d064a 0x28443da46878aba 0x1ecc1c8839917d6 0x1e1c3dc82c116f2) (w 0x98c5a48847052a 0xc5c202837712b6 0xbfc3eb8413007a 0x98e1f7840705ea)))) (q (q (q (w 0x2ce419584d10b3d 0x17214ac3630856 0x116c1928c49026e 0x18bc363829510c2) (w 0x1a6c33386a30cca 0xc0405386970d42 0x104c01e83771476 0x196c3358c488583)) (q (w 0x3122349c6790d66 0x1994338862301c6 0xc641a3831f06ca 0xc7c57e8c4892b7) (w 0x19942de8861068e 0x2de2508c3650ce2 0xbdc00b801d1796 0x110c4fe83991422))) (q (q (w 0x196c3388c489423 0x167c57ec4b90d62 0xb040538347063e 0x104c01e88091432) (w 0x28ec07182c09673 0x256c209803d06ee 0xf41bb8b390856 0xb061f787d70826)) (q (w 0x31824adc9e909d5 0x19dc3398181052a 0x17aa4f4c61f0cd2 0x27a416a8b9b147a) (w 0x269411089cb0d56 0x740d281a103e2 0xb0400182f7002e 0xfbc209803d06ee))))) (q (q (q (q (w 0xf41bb8a110fae 0xb063eb83ef0826 0x1a4a4f4c5ad0e61 0x29c57e859f0856) (w 0x9fc13c469398a2 0x28f6621877e9423 0x2ce63b685a90ed1 0x1ed45e5c4f509dd)) (q (w 0x1ec43c387b90f66 0x30ee0ab819e984b 0xbb416e81bb03ee 0x167c2e085cf1396) (w 0x1a7c34584b90cca 0xc9405386970d42 0xddc4308a3b0602 0xa9c625468b807a))) (q (q (w 0x311a620c4430c8a 0x2b5c30f4c43854e 0x30f433486c38d86 0x8841158c41064a) (w 0x740d281a103e2 0x1a4a56bc377002e 0x1a2c18c8347063e 0xf41bb83ef15ae)) (q (w 0x217451d468b8886 0x1a4e62c831f02ea 0x217617b831910b1 0x5ac54183531849) (w 0x741c883990342 0x1a4c42e8a3b16f2 0x110c34580e318b2 0xbbc1608b49108e)))) (q (q (q (w 0xc5c202840706ee 0x1f5c1f78413007a 0x188c5f8426384c6 0xc940b886448583) (w 0x1a2e551867686a7 0x67a349c13d00b9 0x131a551c677028a 0xa6c13485930332)) (q (w 0x272c17482eb0486 0x2fc6149859e8333 0x994260867b05da 0x68c0d2816d04ce) (w 0x6665e6852b0332 0x3096398844b0d11 0x2184323800301cd 0x312e21f837715e6))) (q (q (w 0x98a5e5cbcb0f89 0x98e1f78405184a 0x2f4222845510b1 0x216600989b688ab) (w 0x26de00980190349 0x8ac110888d16cd 0x7ec22a8c15136e 0xb542f588a70732)) (q (w 0x104c01e809d1736 0x30964d287d707de 0x26dc4e5862101cd 0x2d8a62cc03d013a) (w 0x26946128c590252 0xfbc209803d04c6 0x28443bf4c258fae 0x31860b58a1098b3))))))))) (q (q (q (q (q (q (q (q (w 0x1aee18c86bb06a1 0x1df4301880d0ee2 0x110c63087810eee 0x5ac2d68c5908a6) (w 0x26dc0d082290456 0x10f460a80130032 0x104c3eb80e10802 0x1cd2630c12907de)) (q (w 0x31ae3a08603101a 0x1e1c636c4fb09dd 0x1aec63587b30f6a 0x1d1c3a284530886) (w 0x8ac0b581750b5a 0x644db81a10452 0x100421e8c150026 0x31841f78413062e))) (q (q (w 0x98c61281290d77 0x3842d68c58984b 0xe441cc857a98b3 0x31c61258c2498df) (w 0x104c639c03d1431 0xb544e5812698eb 0xbc41b24c77934a 0xe8463b8c7498f3)) (q (w 0x100c00d8b63013a 0xfbc209803d18e2 0x31c612582630fae 0x20aa10dc21b0ced) (w 0xbc462b885d04ce 0xf41d0866305ea 0x31de3eb83ef0826 0x31ee0a182af04b5)))) (q (q (q (w 0x96c0d282e51149 0x31f600b801d04b2 0x31fe06080b91431 0x31ec1bb8c7d0581) (w 0xabc53e42c1880e 0x18641d086771396 0x31c6638873098fb 0x17a41cc85c306c9)) (q (w 0x7440d24c818bd6 0xb9433e8c809907 0xe6461442e58432 0x32162f485eb0b86) (w 0xd1c18f81810345 0x19dc34f866b0602 0xb9464282d717da 0xb6441542e5917a))) (q (q (w 0x50c51d87e310ba 0x8f4071880f0292 0xddc3eb8413007a 0x1f8e1f78405080e) (w 0x269443b816d18f9 0x1f5c1f78413007a 0x20ae63880b90182 0x314600d82f518a1)) (q (w 0xfbc209834718ed 0x96c0ec852a98ef 0x1f8a63ec1490d2a 0x31d23f1c80f028e) (w 0x1b6263ac7d707de 0x1b5620186d512ba 0x30f24aec54d0bd5 0x31d2643c347063e))))) (q (q (q (q (w 0x52417f82590482 0xb92644c3ef080e 0x1f5c209803d134a 0xfbc202840706ee) (w 0xaac62f42e584ae 0x90412b82e50886 0x51c0a4814318ea 0x101420383770826)) (q (w 0x90416042e587de 0xf417282c184b2 0xfbc20287d70826 0x317e01e8c7e85cb) (w 0x1f5c1f7841305ca 0xb9441587e285cb 0x2f450c42e598e2 0x1f4461e482b813a))) (q (q (w 0x18fc32186810cda 0x322e3358c3c98e3 0x25642248c7101cd 0x4c00d80190806) (w 0x104c01e882b182a 0x31c63eb809d07de 0x28ec563894d0795 0x4e463b839106e2)) (q (w 0x1ab43608403094e 0xf45b18623089a 0x1f5c04e83ef0826 0x1bbc5b3413998e2) (w 0x171433e8685044a 0x17ac2f48c810732 0x25f413381750892 0x26dc0d0840312b2)))) (q (q (q (w 0x4e4009801b0032 0x104c3eb826318e2 0x218209cc2e507de 0x17a24a6c7d10f9e) (w 0x17aa638c5c5051e 0x25f40d18bed03f6 0x2de43428645068e 0x25f66388449087e)) (q (w 0x25f41cc83191841 0x31d41208257129a 0x104c01e81470286 0x112421f84070fae) (w 0xb041f784051912 0xfbc209803d080a 0x104c01e8c7f0fae 0x2cf2160c7d707de))) (q (q (w 0xe642ab8449177e 0x21a42f58c8102da 0x2abc37882d516fe 0xb0407187e30182) (w 0xfbc209803d0272 0x1a1a09cc2e50fae 0x51c50c42c189e6 0xbac0d242e5807a)) (q (w 0xb9412d8c73002e 0xfbc209840705cb 0x16a439e47e38fae 0x5244bec745129b) (w 0xc641804bbf8566 0x1b1436486790d3a 0x1ad2362c37708b6 0x308618c831f0d0a)))))) (q (q (q (q (q (w 0x218434b83250971 0x173c2cf8c210602 0x313a639c3770d8a 0x31d618c8c210d0a) (w 0x90412c8bbf04ad 0x1aca3f1c2630fc6 0x86a5dfc4530886 0x11c438d421b8446)) (q (w 0x79c0d042238f0e 0x186433b821b03e2 0x2f161558bc48437 0x3142612cc251671) (w 0x1762628c31f068e 0x30aa156c5c1055a 0x86c0cf4c2b86be 0x317c3f1494b9296))) (q (q (w 0x31de3eb83ef0826 0x8a411583730d7d 0x644db8351187a 0x100c22a8c150026) (w 0xfbc18c831f18a2 0x322604e8a188d7f 0x1f5c1f78413007a 0x1d8441f8700991b)) (q (w 0x26dc201822918c2 0x4e435f8c8d0036 0x1f8c04e80e10166 0x1f5c1f78413007a) (w 0x19c40c046bf98ee 0x1c0618c831f06ca 0xddc42e86b5184d 0x203c20284070292)))) (q (q (q (w 0x1d8618f83ef047a 0x21a43f1c19b06a1 0x1ae422d82cf06e6 0x5245ae859f0856) (w 0x1004366823d07de 0x67c0b6867698c3 0x5b40fc820098ef 0x171c4b389cb05a6)) (q (w 0x100c2cf82f110ba 0x15543b08c6116ba 0xe841f78319063e 0x8f445e86230de2) (w 0x28ea2aac1430292 0x259e202840706ee 0x30725aec175154d 0x1ae260ec35f1856))) (q (q (w 0x1c52149c42b0526 0x203a215c74508e2 0x259a646c0c1028e 0xe841f789f30ec2) (w 0xd1c4a94761991a 0x3184115840305da 0x188c1f7855504a6 0x3943b080bf191a)) (q (w 0x272c63b455581c6 0x8f412a82af054a 0x176c626836492a7 0x94c2aa8c33177e) (w 0x186431183ef12a6 0x3943b08c8d0742 0x100a2aac31901c6 0x1b3460e4c4d98f2))))) (q (q (q (q (w 0x50c5ae4c1d8c46 0x2fc60e8b3d047a 0x2c2c10d4c6187de 0x31840cf8255039e) (w 0x8f460e8b3d02ea 0x254a0e7c0bf07de 0xe840e78b0b8292 0xb4c33b41cf8c32)) (q (w 0x8a42cf82ed0532 0x50c5ae813f0d6a 0x195411e89530566 0x100c1bc85da96bb) (w 0x307630c8bbf162a 0x18641d083ef16b9 0x15540e78b0b017e 0x323430c83a10ec2))) (q (q (w 0x1d120e7c0e501c6 0x115420145558b52 0x221a585c1a5068e 0x4a42014c6188aa) (w 0x315409b81e698f3 0x4a42018a3b06be 0x323e07280e307de 0x324613482990b3d)) (q (w 0x315c649c26705d9 0x74c22a8403068e 0xe843318b0b02ae 0x272c2e3885c9617) (w 0xbc462b82650b3e 0x198c6128403068e 0xe8418f86b51616 0x73c1318c150632)))) (q (q (q (w 0x38c07284130272 0x2c2e1f786bf0fae 0x30541f78c8f0825 0x73c1318b0b0fae) (w 0x1afc3eb83ef0826 0x22c0f34b0b8272 0x22e51d835f18aa 0xfbc61985bf0245)) (q (w 0xafc61d412388ae 0xd7c6078c1d02ea 0x48c5b78a3b0116 0x305458584570806) (w 0xfbc20981cf04c6 0x198c31186ad0272 0x1f5c07280e30742 0xc64630408b8d7e))) (q (q (w 0xb3c5514b0b87de 0x1864093826705a6 0x98c60a808b1547 0xfbc2098139039e) (w 0x1afc3eb80e301ca 0x79c090819896df 0x1ba41d082290456 0x22c58582fb0c46)) (q (w 0x4e40e78263182a 0x38c07283ef0826 0x31e45b786bf0fae 0x4e40e78263182a) (w 0x1afc3eb83ef0826 0x38c0728aa28333 0x174a551cc150fae 0x272c5514b0b8b2e))))))) (q (q (q (q (q (q (w 0x22c0cc845712f2 0x3940718c150742 0xfbc20981cf04c6 0x22e09c86bf0fae) (w 0x100c05e86bb0e61 0x73c131808b0036 0x1afc09c87d70826 0xa9463a408b87de)) (q (w 0x129c21f8abb049a 0xd1c1a282f1034a 0x6661f78413007a 0xf40cc8b070805) (w 0xfbc20983190fae 0xf41758aba8333 0xc6401e83ef160e 0x93656c8402839f))) (q (q (w 0x95a0e7c3ef039e 0x21741208c7517e2 0x2abc20383ef1842 0xfbc21f844915e6) (w 0x73c0cc46bb8632 0x6661f787d70826 0x104c0cc844b0499 0x12e435b419987de)) (q (w 0x1a5c34e82a505ce 0x1f441cc830104ae 0xb9462580030482 0x1f5c1f78413007a) (w 0x73e2008449087e 0x73c01e80e30ec1 0x6641f784130fae 0x94c64941cf8802)))) (q (q (q (w 0x28640f389530346 0x3041d08619027a 0xfbc209803d013a 0x2ffc50c424d8fae) (w 0x8fc15282e904aa 0x27406083a11396 0x9341f78413007a 0x73c20381990fae)) (q (w 0xdc425341cf87de 0x100c04e80c11476 0x104c01e81cf080a 0x22c0cc87d707de) (w 0xdc458941cf8272 0x129c0608aaf0722 0x73c22584050806 0x1f5c209803d0332))) (q (q (w 0x666045813907de 0x1efa0e7c4a506a1 0x1f343c787c91796 0x31640ba81cf0b5a) (w 0x8ac0b583171672 0x640d281a10826 0xfbc3eb8c150026 0x22c226844b0272)) (q (w 0x4e60cc82630802 0x100c00d813b1829 0x6c60941cf87de 0xfbc3eb84030826) (w 0x98c09c81ce849b 0x31f209cc08b0332 0x1ba44388ac71656 0x252c33d821b0d5a))))) (q (q (q (q (w 0x90411f86230742 0x112c17f82f503b2 0x1a5412c825b0892 0x6660a48405080e) (w 0xe8430c89531431 0x1f5c1f78413007a 0xf40cc80c10172 0x22c0a484130fae)) (q (w 0xa6a0ccc13907de 0x60413380a505d6 0x268c37086490cce 0x7440f8803d130a) (w 0x166c2c984b70456 0x30645e789810342 0x113460a80130032 0x4e4045843f0892))) (q (q (w 0x104c3eb819904c6 0x73c04540a587de 0x2960cc8263014a 0x129c17f81231591) (w 0x112c4c88403049a 0x274209803d014a 0x4e404583ef0fae 0x1ed2045c19904c6)) (q (w 0x272a052c5fd0bf6 0xd3c1804123847e 0xbc4190885c8273 0x11fc3658c2a8303) (w 0x14ac4bf82b10dce 0x293463d825b1342 0x5241f784050d2a 0x98e238880c8333)))) (q (q (q (w 0xb9639a873b0e2a 0xb92295c039187d 0x1b543a080bf05ea 0x1cfa172c3ef014a) (w 0x18645e885fb1312 0x17ec36a82fb16ca 0xb943a0847907de 0x682172c0b90182)) (q (w 0xb943a24649806a 0x1be2172c08b0332 0x12ec30486d504c6 0x105c01d86488ccf) (w 0x11ec61c852b8a56 0x1cb433387b908fe 0x2e417287cd0f96 0x5240cc80bf0182))) (q (q (w 0xb9604583ef12fa 0xac445e812305d9 0x1a0c5f686c908b6 0x101c63d83770d0a) (w 0x2fbc1e64123880a 0x15c295834f04a6 0x218455786bd0302 0xfbc1b286850d02)) (q (w 0x4fa324c0b90182 0x16a43c446678452 0x1a0e39d86091496 0x1c32324c64905e2) (w 0x1a0a34eca550b52 0x22c23c869d122a 0x1cec1f78403087a 0x19242018c2906e6)))))) (q (q (q (q (q (w 0x121c09180bf08f2 0xb940458481090a 0x48e3a2874107de 0x188c1b289a1186d) (w 0x66429580c10172 0x121424381230292 0x48e04583ef05ca 0x109c614837d17cd)) (q (w 0x90431141999822 0x1a5412c82ff1556 0xb960a48405080e 0x19261cb8a19082d) (w 0x96417282ff0482 0xb960a483ef080e 0x147c341c23f1295 0x12dc4cb842f0b3e))) (q (q (w 0x105c1cb8b3d06ca 0x30417a82fb1432 0x14ac1728aaf0172 0x116a34ac3ef0292) (w 0x100c4d0842716ca 0x2abc30c86cd0d2a 0xb9405f80c10172 0x48c4be81490a56)) (q (w 0x2aa091c08b07de 0x38c20b445b81c6 0x167c14c86b88d2b 0x8f443484df0d62) (w 0xe8430c89528533 0x25f40a4880f0172 0x48c11e8c8d0596 0x3044294412387de)))) (q (q (q (w 0x864370869d86ca 0x31ec36f86130c46 0x95c120825b028e 0x15c4e589e48d6f) (w 0x1afe43086850c8a 0x68c37082190c39 0x2a0c01a803b0a52 0xe5c1c9839d082e)) (q (w 0x175435b86bf8d7e 0x95c0a38597047e 0x51e1598c7b04b6 0x5c424588e909bd) (w 0x1a0432286af0d9e 0x66c1a746b78d66 0x1a84358830109be 0x293422981468d93))) (q (q (w 0x51e1f78405080e 0x28ec50c8c87082d 0x165c20085d906f2 0x14ac30b8669049e) (w 0x2e406083ef04a2 0x18643248bbe849f 0x2e406083ef0a56 0x94412784030c93)) (q (w 0x1a72127c14707de 0x30cc56285db06f2 0x1ba415989771396 0x1a76217859e84a3) (w 0x94236ac55d16e9 0x2e40608aaf0742 0x1be60a38401049e 0x30cc2ed83790d7d))))) (q (q (q (q (w 0x50c12983ef12ee 0xfbc20086f90a56 0x22c09181470182 0xe5c07384168d7f) (w 0x1c1b286430df3 0x2e406083ef155e 0x8641158c44800f 0x2fb4245476188a6)) (q (w 0x1a04367876105da 0x114c213844b0d0a 0x19ec32b813e8ec3 0x14a435786e4922b) (w 0x1704623859f1297 0x8a44a9c219122a 0xd401d81a309be 0xe4c1ce84171506))) (q (q (w 0x112c1f78761072e 0x252c2ea497d88a6 0x25f4003494b8b3e 0x114c324814304a6) (w 0x93c35f8403084e 0x48c499808b028e 0x149c341414787de 0x2cf425b89970b3e)) (q (w 0x221c1b1842f082e 0x2e432480071432 0x264429582e50182 0x22c1f781470292) (w 0x188c36441478246 0x1adc0718393073a 0x173c639859f082e 0x112c22981430556)))) (q (q (q (w 0x101c4078a4d04ae 0xb2c6468933080a 0x137a127c3ef047a 0x112c5ae425382ea) (w 0x2e430c83a11266 0xfbc11e82cb049e 0x94420142e5991a 0x2e455783a105ca)) (q (w 0x3234091808b049e 0x51c1f7823d0596 0x21c40f98868849f 0xaec1d0867b02da) (w 0x203c12a80b90556 0x3234165824f0292 0xfbc0918147047a 0x24341a38c488247))) (q (q (w 0x188c0538147882e 0x19b461e424f8602 0xb96304874084a3 0x315c180869f0cc5) (w 0x105c01a803b069e 0x192600083970726 0x15c62b803b082d 0x1a1443086630642)) (q (w 0x1efa341c0010c92 0x1b263b686bf8b62 0x21c636485a91845 0x274331866f028d) (w 0x21c64388b38828f 0xfbc50c8c51082d 0x261651d897d8036 0x1a0c342814712f9)))))))) (q (q (q (q (q (q (q (w 0x51e1f7801b05e2 0x11524f2c01b10c2 0x48c4384455816e 0x29562f0859e90e3) (w 0x255a551c5a90f61 0x91452a895781c6 0xcac132841694ab 0x7417b80170342)) (q (w 0x1ad452a859f0c46 0x682563c48707de 0x2c5c311801d002e 0x2b6654187c89593) (w 0x8ac4db81271635 0x2c4e0098350960f 0x5cc20b803918ad 0x2ce632e861701ca))) (q (q (w 0x314c13781730c45 0x30ba5aec2d512ae 0xe8409382190442 0x3945938b070c32) (w 0x6c59c86eb16ba 0x2e6c16a895707de 0x2dbe121859e960f 0x30a5bac2431921)) (q (w 0x2c6a5e5cb1710b2 0x55a5e8c01b0276 0x55a5f3c6390cc2 0xa4433a4bef83ae) (w 0x196c33084b90b3e 0x10bc5ed8c3317de 0x1400d887113ca 0x22c09186490a56)))) (q (q (q (w 0x2bf2148c3ef032e 0x28420b859f068e 0x48c1f7897d013a 0x167a33ac01b032e) (w 0xc0405086970972 0x27942178675162a 0x21c4091808b07de 0x12e6148801b032e)) (q (w 0xa4425c8c891819 0xfbc0cb801b0116 0xec01a8c568523 0x2c7c60784b9882e) (w 0xcac20b46758a56 0x197435486751912 0x21d424586cf0da2 0xd7c1b082f106f2))) (q (q (w 0x48c04583ef0522 0x6c200819710e2 0x19841cb84b88523 0x30c31986390cf2) (w 0x2c4225cc0050002 0xe5c5bc8c2114ba 0x322458d84170142 0x1a0431086f88ceb)) (q (w 0x6461e86690cde 0x12e433a80030026 0x179c1128b668ceb 0x90c13089b7167e) (w 0x1bbc52a859f1636 0x1a14357817302da 0x114c5df863d1796 0xfbc63185bd08ae))))) (q (q (q (q (w 0x65c04584270246 0x1aa62e08b6e844b 0x18f4486809d0185 0x1be600d836510c2) (w 0x14ac1938661163d 0xfbc0618b1b0c72 0x105a193c1970246 0xd7c1cb86491912)) (q (w 0x19263018a4a8c73 0x2b243538175158d 0x318c5df86850d06 0x121c242812307de) (w 0x114c2de81970116 0x1a9e0b88c0e8cc3 0x18a4313861f0d46 0x694644805d082e))) (q (q (w 0x68a4bec52b033e 0x27402e84170d4e 0x18b431d80c3000a 0x196c33186a30c3a) (w 0xad4175897d02ae 0xde42ed813b027a 0x11fc09189e5028e 0x112c4bb808b08f6)) (q (w 0xfbc546801b032e 0x1a9e5fc8326828f 0x255c137817317a1 0x2cc458c864492fb) (w 0x2fbc2ed4a5592ee 0x272c1a382b5034a 0x1a1443086450cbe 0x25dc23d847f16ca)))) (q (q (q (w 0xde417385da868f 0x105c4be82d3068e 0x6c0a3813b164e 0x22c1f7844b151a) (w 0x26120a3c1970246 0x30cc2ed83790d06 0x2f422b82b70806 0x48c04583ef016e)) (q (w 0x5c40cf4347832e 0x176c15a861f02ae 0x1b4c1bc865d1396 0xa442458b110d9e) (w 0x25dc0a381230116 0xfbc0cb84030036 0x14ac5f380c28cbb 0x8640cf497d800a))) (q (q (w 0x1354332867d17de 0x105c486859f13b2 0x2f6c04e80a11662 0x19741938361085e) (w 0x51c091808b0522 0x100c00d8977068e 0x6c31c83ef032e 0x48c04583ef0806)) (q (w 0xe5c5884291832e 0xfbc5b18639882e 0x22c21381470246 0x18fa32ec453032e) (w 0x105c361c0e70d86 0x8841158c41072e 0x197400189b70432 0xa4421384530972)))))) (q (q (q (q (q (w 0x65c091808b07de 0x67a148c347028e 0x272c5f7812704ce 0x184c1d084170cb6) (w 0x165c24582cb072e 0x30cc2eb85db0d9e 0x115c4bc82b71672 0x22c1f780b7017a)) (q (w 0xa440a381970246 0x1abc34e848a8cbb 0x5b40e086770da2 0x25f458d80a1162e) (w 0x1a765938417072e 0x30cc2ed83791621 0x25dc0a3869d056a 0x2c9c20b83970d4e))) (q (q (w 0x197409184030036 0x65c04583ef0522 0xfbc59386388d3b 0x197414881470246) (w 0x114c0cb808b084e 0x1abc2cf46a78d3a 0xa9c2e786af8cee 0x105c132c26512a6)) (q (w 0x8ac0ba8c41072e 0x216410c82210452 0x1a7422986a7136e 0x65c04583ef0cba) (w 0x67a148c291028e 0x8a415a88831582 0x17416b82d117da 0x13542688c57126a)))) (q (q (q (w 0x28420b890d0b3e 0x1a1425c832716c6 0x16f458c8675090e 0x48c2428147068e) (w 0x318c317866507de 0xc9e0cb808b0522 0x864110822b1881 0x27942018327136e)) (q (w 0x12140a3812307de 0x16f458c808b090e 0x51e1a381970522 0x2c1c5cd82250805) (w 0xfbc1488487028e 0x51e0cb81230116 0xc04112c059027d 0x1ad432c82918d3e))) (q (q (w 0x173c2cf8afd0d62 0xc04112834e864f 0x1a8425cc657068f 0x137c0b8867d0cf6) (w 0x105c50c80a7064e 0x2c441cb8393073a 0xc9e15a82a70d06 0x18be10c82291229)) (q (w 0x55c33186570521 0x1a2a0abc19f0346 0x18bc176815703ee 0xd1a0abc94b0b82) (w 0x1ba437386590d3e 0x13642c985d50a52 0x1a6425c415782ae 0xbb416e868d0d22))))) (q (q (q (q (w 0x55c0de81bb0442 0x105c5418a19014e 0x2c441cb8393073a 0x101c09183270d06) (w 0x211c56a808b149a 0xfbc0a3840508a6 0x8ac3614157832e 0x69420b82190442)) (q (w 0xc00e801715ae 0x101c341884715aa 0x51c526840508a6 0xfbc0cb808b0246) (w 0xa9c15a86b68377 0x75c11281a4837b 0x6f43b085d50442 0x1a6c127859f1842))) (q (q (w 0x218433286710cb2 0x121c2de8c630d66 0x48c34181bb02ae 0x2b540458a4d080e) (w 0x51c2028453108e 0x19ea0abc19707de 0x194c11241bb85a6 0x211c4b38b3910e6)) (q (w 0x105c07181230d06 0x101c3308b11072e 0x10142298ad5149a 0xfbc0cb808b028e) (w 0x8a413241bd82ae 0x6940d082190442 0x2a0c0de801d002e 0xe4c1ce841704a6)))) (q (q (q (w 0x101c3308b11072e 0x114c4238ad5149a 0x51c0ab83ef080a 0x65c43881970116) (w 0x68c01a8416828f 0x250447285da82af 0xd4c4ca819e8343 0xe5c5bc8645037b)) (q (w 0x149c2958b63082e 0x175c2ed85c10986 0x65c091808b1866 0x100c17f88871322) (w 0x2c6a127c14707de 0x12f4295859f0142 0x9962178bdb0986 0xa4601d80350345))) (q (q (w 0x67c0fd81f71269 0x30f216ec5bd12f6 0x4c00c8bcf096e 0x19ea193c0c30002) (w 0x149c2cf8247037a 0x6f625b84c70b9a 0x68a1a3c5cd12bd 0x19f400281710d26)) (q (w 0x272c15a80c3182e 0xbfc127862b0c6e 0xd94342888712ee 0x112c5468ad516ca) (w 0x22c1f7847f08f6 0x65c0a389910246 0xd4e04e863882e3 0x272c1cb816f02ad))))))) (q (q (q (q (q (q (w 0x18cc31d86790c3a 0x21d20abc0c31636 0x2841a985bd12be 0xbfc15a826502ae) (w 0x1fb42018977049e 0x2644091808b07de 0x93e0b88197028e 0xb1c161891916d5)) (q (w 0x1c8413f80d304ba 0x9963b387b90eee 0x1c52163c4271621 0x12e602a8731172e) (w 0x692315c66f187a 0x17464544b98972 0x12e410c82290cee 0xa9c15a862b0c5a))) (q (q (w 0xbfc26385930baa 0x19243be44b985ea 0x1cc2315c7810ee2 0xbb4166862b18ce) (w 0x167c2e085cf0c5e 0x1fcc25c81450982 0x1cec07080a7068e 0xe4c1ce841717d6)) (q (w 0xfbc00282c7072e 0x264404584790246 0xbd41278171032e 0x311c31742c7828e) (w 0x173c5e986768973 0x130c10c84b9054e 0x14ac5e681a30982 0x105c50c803b006a)))) (q (q (q (w 0xbfc1638b11072e 0x51c4c8812307de 0x22c127842702e2 0x26c426242c7832e) (w 0x1c0225cc4b7037a 0x173e0cf82ed03ee 0xc9a1a9c42706a5 0x190a193c6370cd6)) (q (w 0x2c6c073801304a2 0x199c0d142518a56 0x6458d803b006a 0xe7420b87f304a2) (w 0xc9c32a8bbf072e 0xfbc163840706a6 0x5c40a389910246 0x9460cb808b049e))) (q (q (w 0x1434281bd16f1 0xd1c5d585d4837b 0xb740de8417014e 0x23a452141bd8b7a) (w 0x167c2f38247014e 0x6f40a284c117da 0x1a142de83ef05ea 0x109c0a38991090e)) (q (w 0x6f600281970116 0x174459f8c2d0b9d 0x132c16e85270a3a 0x121c5bc86850dde) (w 0x8940d14247884e 0xa9c32289cb03f6 0x26c45f689b30bce 0x12e45bc8247028a))))) (q (q (q (q (w 0x101c04e80a1082e 0x5c41f78005037a 0x264424386850b7a 0x19641278427028e) (w 0x65c045825118c6 0x1754153867282e3 0x14ac26084c30b3e 0xc9c20382ff0c32)) (q (w 0x121c2de86b302e2 0xfbc127842704a2 0x51c4c881230116 0x7dc33b4171832e) (w 0x86c30c8127033e 0x2f426185270a56 0x221c20185db016e 0x115c15b8979108e))) (q (q (w 0x5c60a383ef02e2 0x26b40decaad1621 0x5d41cb8b7905ea 0x38c58b8957082e) (w 0x5c44c883ef000a 0x22c213844b028e 0x6f40884225832e 0x26440cb808b07de)) (q (w 0x31da088c14702e2 0x149c35481bd8436 0x6f210dc619097a 0xafc2ec41bd8c32) (w 0xab426381bd0b26 0xadc4df852b0436 0x100c12780b7017a 0x5c41f78405110e)))) (q (q (q (w 0x14ac10d4247828e 0xad40de421b8986 0x131c2c985d5054e 0xb4c10041bd8a56) (w 0x272c1cf839d02da 0x18641d08bbf0cee 0x3945ae8638849f 0x51426086a9049e)) (q (w 0xbfc17a821b037a 0x51c0b8899107de 0x65c04584270896 0x187a0dec247044a) (w 0x4fc329864b17c6 0x4441cb841704ce 0x306442c82190452 0x14ac2cd84b71636))) (q (q (w 0x109c22581230992 0x89422b81970116 0x5c41f781bd080e 0x51c28e85270b9a) (w 0x55a088c2470ba2 0x44400c89b10486 0x109c4c881230a4e 0x89422b81970116)) (q (w 0xfbc0de8407048e 0x55a088c14702e2 0x26cc4c082a7056a 0x8940de84070222) (w 0xfbc123842708ae 0x26440cb81230116 0x1154203408b828e 0x22c0918b488223)))))) (q (q (q (w 0x1514541408b832e 0x51e2fe84ae8247 0xb2a0abc51d0341 0xe4c4b54171847a) (w 0x68628e8bdb1622 0x6f61cb83930695 0x2a3a10dc171155d 0x41a112c0790a1e)) (q (w 0x91e03c86f715be 0x122a127c035069d 0x2be2128c35f06c2 0x17742d48b050b06) (w 0xfbc10d42ad8962 0x1d428783568437 0xbbc381888f058f 0xc9e29385da85bb))) (q (w 0x19ec37c859f0b92 0xb3c173817f09aa 0x9144ab8b1705a6 0x18dc33580c3000a) (w 0x11ec23f8b650d0a 0x1a3c13b0036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924138447939215366),(15,990895282651840645),(16,12349259909),(17,8560118009301034123397),(18,990909025943101573),(19,564567155771016743521914953876),(22,70126110207819738898407560),(36,13825794191),(37,1035941177416278159),(54,923348437818286213),(66,66498963782544987180384389),(69,5839167529),(71,1121527164670107745),(82,1157565308946219104),(103,959379434061930643),(136,28110661621870713897197574),(139,999920078253432979),(145,572019281995890729),(147,34088081924117),(156,802215371554238147716746117124),(163,1148557008301703388),(171,55617266090229096805867612),(177,828761848849604741),(179,572019280922140745),(184,391858251249393671),(192,27204041057644087159070738),(204,37480869804611960045961244),(208,38085775512841536064446540),(221,1819488887966720044),(222,52232104517700),(224,220455974060076),(227,138551150149807),(231,29319919527919615060901909),(238,8892402627796626940069),(240,9445818464106941382829),(243,2656412220204165152772),(244,1067474069576982676),(252,30239925592079),(254,990909029768831124),(258,77380144857966262831538351),(262,454896551404675113),(264,860283745827127432),(269,15089828512194930057237),(273,9335047906772287815708),(274,1085491218744901801),(291,596755108429326488273796390994),(292,14905230450026009223186),(294,28413151353713248478396437),(295,360328107061862407),(296,1576329145255452749),(297,495452588557656105),(305,9445872508951267451037),(306,554664239033938537583967895580),(318,855784546662424726),(324,1121523314164293758),(328,26391030718471),(329,15053110685878018875453),(330,54168616924539339162553746534389137414),(331,1270064577169817627),(332,555361760671196352685141784152435233038374),(335,1135011022027194523),(342,5192928284427723297849235654025364),(352,1148550411634647238),(353,103915996954781),(354,139100905914525),(355,8892235975917911220369),(357,391858251249369095),(366,4888625274986510152498686886068240),(369,1153061707239080118),(370,141304224555120),(377,563005485335814217),(394,70126110207823587592184006),(403,563005484933021741),(413,123709488226439),(419,11510407109445576532757205844946147194118395461653),(434,224306412503116),(451,1153045213625245893),(464,222652312633348),(465,454917444139032612),(467,140752589652175),(481,1837530776884428881),(497,8892253978219175354504),(508,27204004159657838140555282),(533,123709890199580),(538,1144037465621504206),(554,3431477246561202905094),(556,29017651170518961356374044),(557,26297162090371741957390355),(571,110513268007060),(582,4649007398023202455628),(625,47834460635158),(631,9408924972660920205478),(645,1153058409979388088),(651,9150634525732254580777),(670,72544293960510362747117716),(671,138554573168781),(682,1876092),(694,131957436235919),(708,9445818464106941358256),(709,30224768984008543076139012),(712,77380587593332632860598448),(732,563017029335351325),(740,14905536733288342437946),(777,213856219611140),(778,7342659925882056720471),(779,216055242866692),(780,218254266122244),(781,936857034120347781),(782,213858904293420),(783,216057927548972),(784,3318039),(785,224851335888900),(786,59380406575172),(794,3219733),(795,3252501),(797,3318037),(798,3350805),(800,3252503),(802,3320765255823988736044),(803,3350807),(804,1148550411231936713),(807,3318043),(808,3350811),(815,3252517),(818,3350821),(821,3252519),(822,3285287),(824,3350823),(827,217707194990636),(828,213861052039244),(829,222105241501740),(830,224854020571180),(832,216060075294796),(834,222657145061452),(835,1148550411701772486),(836,1482876),(839,14757962747159199006766),(841,9740317759665520820228),(842,391858252256043027),(844,3219781),(847,3318085),(849,3187015),(853,3318087),(855,302088200883751101919889047596),(856,224307217989731),(857,217709342736460),(858,222108194734179),(860,15053110685878018850874),(861,171522917990568800625094639678160122585094),(863,138550612820068),(866,20605062413339159585956242541011763204),(868,138546787418164),(869,3318109),(873,3318111),(874,1148550411634647206),(876,454900949786730537),(877,138548934582325),(878,18135842856281024290144260),(879,18135842856281025699545094),(881,1085493419378811013),(886,32989040254996),(889,14295408774),(890,563012082606874641),(893,100615448576132),(894,9445818456959444811983),(904,131951059410985),(935,120960573808661),(936,572025877857476637),(945,69822679760934),(946,83018967040070),(949,1148550411231920335),(995,564567155623429275735309918356),(999,463922444504809545),(1000,463924093772251215),(1001,6936804533563372576901),(1002,69827377741886),(1003,51682885672982),(1004,563009333223923780),(1005,136902687924372),(1006,69825297276990),(1007,140202162643142),(1008,633902378470230605125892939926),(1009,2951807851952473432101),(1010,4685981961960171290686),(1011,8117549263472565567628),(1012,67624126308374),(1013,34088551882774),(1014,50583374045204),(1015,69827377725500),(1016,1013428127551529110),(1017,60480052568134),(1018,192970331111500),(1019,9445818456959444811977),(1020,1153058407294894249),(1021,454910297179234340),(1022,1153022667730255912),(1023,1044962120432017577),(1024,127008023060630),(1025,572017632124526614),(1026,968384434159108228),(1027,1031448024156020871),(1028,69827176415287),(1029,387322213545590788),(1030,1153054010859290825),(1031,30240126828564),(1032,6936804533563641110676),(1033,118210990096519),(1034,7010591510957722353799),(1035,9408668240540501065893),(1036,963872030854643752),(1037,101708449873960),(1038,833251696594714652),(1039,1044947826982305928),(1040,77077913371508819166044296),(1041,9445872508950931939516),(1042,9445872508949925167261),(1043,140200551833772),(1044,1153060607593250925),(1045,3136189702854964060166),(1046,46733808001044),(1047,1040432681274646678),(1048,72846340749789059542712456),(1049,14429642884),(1050,10134519894),(1051,12282159236),(1052,1143997327339405366),(1053,1040445326731427912),(1054,959379434061930644),(1055,110510986133649),(1056,86321663099012),(1057,68723033915428),(1058,68723168157732),(1060,10537312390),(1061,69827377725493),(1062,454896551270432809),(1063,101165137199125),(1064,101166412439685),(1065,45633759518740),(1066,201766424133708),(1067,33854018585810625662386222),(1068,22542538678277),(1069,2140029502323630850052),(1070,1825632291587963895034968969199622),(1071,32989040255012),(1072,30226466255621554296102916),(1073,4612194984565687156772),(1074,572010484829143110),(1075,495452588020785190),(1076,34088551882790),(1077,4612194980714644938793),(1078,454917442998018089),(1079,486444291267928132),(1081,391859902127611912),(1082,69827377856604),(1083,69822679785510),(1084,53332018634781),(1085,8855464076159572877366),(1086,77078319244940828349309135),(1087,1179745),(1088,562997787881807901),(1089,68727664943149),(1090,563017031214342189),(1091,454914145604223049),(1092,572024230469492830),(1093,8412616116498780954676),(1094,201764276387884),(1095,8412616117598292582454),(1096,563017029805252677),(1097,131404458352762),(1098,67623992074260),(1099,563009333223923732),(1100,67627213692996),(1101,68725651431484),(1102,563000536661000252),(1103,454910296977907782),(1104,508962286787174438),(1105,8117414155483744444549),(1106,69825297104947),(1107,572008833883758630),(1108,436895898602676292),(1109,38387896282777701094899756),(1110,30240126844950),(1111,68727664902197),(1112,7674638263315883761806),(1113,68725651243059),(1114,563000534983155732),(1115,828744800513179716),(1116,936835043887792261),(1117,2039932),(1118,46732801359901),(1119,562996686222671901),(1120,2039892),(1121,139646366089276),(1122,2039860),(1123,3726683702386955296809),(1124,562996688168656916),(1125,572025878663045173),(1126,101165136257033),(1127,67626274054214),(1128,14899929271),(1129,14899929142),(1130,140754200363177),(1131,125352715100269),(1132,123709488226502),(1133,123709756727494),(1134,69827377741879),(1135,572025878663061559),(1136,118210789040275),(1137,109413756493959),(1139,1144046262788087982),(1140,38387490413869084560539692),(1141,56630687752199),(1142,1035946124144730280),(1143,12349399175),(1144,67627347927110),(1145,1153060607928934601),(1146,1153054010859307215),(1147,1153054010859249871),(1148,110513267908741),(1149,563017031214735420),(1150,130857386434599),(1151,127004733988935),(1152,563012082606833700),(1153,101167352037399),(1154,1153058409979633848),(1155,1121528813870391480),(1156,508946894630821896),(1157,846777897162416149),(1158,463918595878494230),(1159,614090803816425121863823589542),(1160,1153060607928934588),(1161,1148541614467629206),(1163,563009332753956893),(1165,100617462079638),(1166,60480052568102),(1167,140202833797270),(1168,140202632265839),(1169,572025877857533981),(1170,69827377668125),(1171,508966136420106257),(1172,1148519072331563158),(1173,56631627399206),(1174,463926292795432998),(1175,8892371098750475092104),(1176,140752589652063),(1177,562996688168853533),(1178,69827377872958),(1179,8892371098750474584199),(1180,1135017067729715261),(1181,309519165997544756919897989124),(1182,9298185943824139460677),(1183,69825297080375),(1185,3136320334185749331972),(1186,508960089106317320),(1187,55617265986633109827395657),(1188,382843355748802580),(1190,2072676),(1191,69825498669118),(1192,495452590638030889),(1194,37480722248671019093557292),(1195,47832917008403),(1196,53332421550148),(1197,70126220825214540153864254),(1198,572019281391763503),(1200,140202162643145),(1201,572019281996062790),(1202,69822679752751),(1203,247613700556333164107648778244),(1204,65893984345899656180539525),(1206,66498963705999737037668492),(1207,4612194981816908292169),(1208,572025879736918076),(1209,76170739305852197136924732),(1210,990909029432852621),(1211,8389361723),(1213,69827176046639),(1215,37480832969667857997201452),(1217,127008492937417),(1219,1148557009375576286),(1220,1153061708514517214),(1221,463909248687333417),(1222,6612367618688432753611712451985414),(1223,68725651152941),(1224,68726255427661),(1225,56631425687559),(1227,59380540940324),(1228,11510708177673530382704159784512483238466725920772),(1229,463924644064911433),(1230,77380661380308928101482672),(1231,59380540940356),(1232,55531578957860),(1233,307042983687456031321362907180),(1234,8523595835),(1235,454917444139106381),(1236,1071983720276877513),(1237,1148550411634532553),(1239,4501496501875354517541),(1240,37782953708079925550268453),(1241,563009333827764284),(1242,1769964133459124242),(1243,26391030702085),(1244,1837528577391312965),(1245,77078319276465475716628670),(1246,118207567093831),(1248,69826370846779),(1249,1153061708514468047),(1250,68725181653069),(1251,33853944789827131569438764),(1252,15053047628335000698926),(1253,222105241526313),(1254,1071984270166646959),(1255,1040453574143320214),(1256,118210789040263),(1257,118210990366855),(1258,1153061707239055532),(1259,38386863166017186210103340),(1261,56631627382820),(1262,463926292258414633),(1263,122060220317767),(1264,122060219670551),(1265,8560329699926614810760),(1267,1783495277937418316),(1268,2072628),(1269,563012082606932016),(1270,9297978721614351212598),(1271,4612194980717128228932),(1272,981902929958609095),(1273,454893802491289620),(1274,8560329690579020873862),(1275,14430101654),(1276,9445881515601102094542),(1277,7674750867053080666247),(1278,69827377872990),(1279,8117490733720443977873),(1280,12027664488512367419431),(1281,277331515718200808123054522372),(1282,56628540227631),(1283,463901001544548359),(1284,56631426162767),(1285,130300517253180),(1286,140202431144134),(1287,88255311515560969450618884),(1288,100617462005910),(1289,1148554810150944999),(1290,122608969900183),(1291,33853944789819433645621292),(1292,243207025469734916),(1293,1153045214564835529),(1294,572025879736934494),(1295,110513268105349),(1296,563012082606833717),(1297,454910296508121096),(1298,8486470661089399062676),(1299,8486515702033475092617),(1300,101167351890055),(1301,563012082607030325),(1302,101167217647749),(1303,14430027959),(1304,1035950523265114246),(1305,1035946125218201734),(1306,508963389319012425),(1307,572019281996005438),(1308,12349243527),(1309,30225949719762040749342724),(1310,100063880446006),(1311,10219933115482406223945),(1312,828748653166469253),(1314,37480832969667857997201445),(1315,77380144848956865694474416),(1316,454914145604149268),(1317,1153054010859307209),(1318,52232909922324),(1319,563012082606710825),(1320,990909029500035205),(1321,9408924968812025708689),(1322,309521885453449596278091137070),(1323,14899929111),(1324,1031427680908943508),(1325,75321446023236),(1327,905324691513852052),(1328,131398552535110),(1329,563017031214735413),(1330,69827176546359),(1331,14899929223),(1332,10067542025),(1333,572025879736934455),(1334,69822679760918),(1335,69822679785494),(1336,81917643235378),(1337,29140413816852),(1338,1153060607929073821),(1339,1013431976714674377),(1340,1139534415481462938),(1341,118209647952019),(1342,69823015346224),(1343,1044949476249747625),(1344,62129789542417),(1345,62129789599785),(1346,68726725247029),(1347,123157450031200),(1348,1062977070777794597),(1349,8486502191234996043910),(1351,8892375602350102446216),(1352,110513267851399),(1353,110513268121735),(1354,12349243415),(1355,572025879736918069),(1356,9445872506202152755387),(1357,118209782030471),(1358,1144037465621381325),(1359,123709823778911),(1360,110513268007062),(1361,139103254118496),(1362,17531121683045630425079814),(1363,255032272667680624427061526532),(1364,1144046262788145329),(1365,1837528577726980174),(1366,38386715538020300621275180),(1367,1842018980395655174),(1368,563003285440069692),(1369,1013429776953229513),(1370,123709689569481),(1371,1153061708312797356),(1372,563017029805056045),(1373,28110661563314022130049030),(1374,122060220711095),(1375,1040457421293019305),(1377,563000534983090213),(1378,563000534513369133),(1381,463918596079820822),(1382,57128534157826009028919432),(1383,121504558719036),(1384,1153061708514517182),(1385,572025879535558743),(1388,9298239945237286486057),(1389,38085295888482371839295534),(1390,100616656552071),(1392,140204444623079),(1393,110512261218452),(1394,1153061707440685271),(1395,127008023060627),(1396,9445872508950931800237),(1397,140754602934335),(1398,9445881516150522306705),(1399,1153054010859290829),(1400,1148557009375518910),(1401,1837521980522930254),(1402,463926291520200745),(1403,5192923286723219292046818753814569),(1404,633901773527669423098173825172),(1405,3800484172986658922534),(1407,314474552489432276285918879799),(1408,454892702778163205),(1409,454914145738465353),(1410,1148557009174143198),(1412,2048763556029139360751868812107782),(1413,68726725247027),(1414,463901001477644326),(1415,495452590168531017),(1416,4649011904371877331020),(1417,360328106927628293),(1419,47832447107091),(1420,563017029469773901),(1421,1918587496001439842308),(1422,99517144940692),(1424,14315123789751604518916),(1425,118209849499795),(1426,139652338819167),(1427,26296165952668867930267652),(1428,9445818456959444689053),(1429,62127776063527),(1430,9445881507354093674697),(1431,307043285955912527111399260236),(1432,68727664771117),(1433,10256777048639016419346),(1434,122060220211335),(1435,1040455223679312073),(1437,572017629976780822),(1438,30830486416546749686530052),(1439,38386900045993434027507756),(1440,819748050108334096),(1441,30829305680793252013326340),(1442,1135008822265348150),(1443,463924642588205063),(1444,1015860),(1445,508967237542551600),(1446,495452587550883862),(1447,454892702778335252),(1448,122060220301447),(1449,247606143699950350403966746630),(1450,314474552341826793549437788213),(1451,572024230469533775),(1452,32644723754748930249170997),(1453,572004986935435337),(1455,454896551270432813),(1456,1044962121572753543),(1457,1918587497101152796676),(1458,1783478785128718412),(1459,13503521126143398363185),(1460,562996686692458525),(1461,1148548761762848940),(1462,222854899623056136557652131844),(1464,120960574890117),(1465,963883583378350217),(1466,441397847418920998),(1467,454892702644117512),(1468,30830929165428868883472390),(1469,118209849516198),(1470,12349235336),(1471,463904850171043881),(1472,572025879736934462),(1473,1035949974515990728),(1474,309519165997544756920166334510),(1475,463901001410486280),(1476,117110337503365),(1477,130857454854183),(1478,423386199232012307),(1479,7896134315035445354647),(1480,968391030222250120),(1481,118209849516168),(1482,86321730224262),(1484,1328595429071634469),(1486,224854221955118),(1487,29319882602901320837275694),(1488,1044949476249747601),(1489,31131795439656287464644612),(1490,572013782222954537),(1491,179771359150084),(1492,37782252628212985899728942),(1494,3800484189480675614761),(1495,3173087706696638316548),(1496,161082346160172),(1497,68726725238869),(1498,1035941177416278183),(1499,279808000370424894123485380652),(1500,4612194981816908029993),(1501,69827377856572),(1502,2576175538225075449395465706487852),(1503,1783494178157273166),(1504,454910297112125460),(1505,55617265986633110162939977),(1506,68723436593188),(1507,572024229798355023),(1508,563005484866117705),(1511,454917444138770437),(1514,143617668984422448746939432964),(1515,62129655382057),(1516,62126568210473),(1517,68726725271643),(1518,27203708975711765798461486),(1519,62126568210477),(1520,68727060545581),(1522,30829748429675369062522886),(1524,563017031214809165),(1525,563012083211083856),(1526,222109872152620),(1527,10773389486384832880644),(1529,99517144998038),(1530,67627347927078),(1531,572019281996005414),(1533,14647106637931078631428),(1534,1783460090746355756),(1536,2287666511357753499685),(1537,56631426015279),(1538,959367885767114885),(1539,25994192765705135744663556),(1540,105014568083509),(1541,14647097629632178044934),(1544,62128782958640),(1549,1148557008301703358),(1551,463918595878076423),(1555,441403896880578610),(1556,37480242601799905253621788),(1557,12839492374438441771036),(1560,68725651497020),(1561,68725584339004),(1562,68727664844845),(1569,8389492795),(1573,16617317571325542482092625746714615814),(1574,123313828206972439588618313),(1575,1000293637481139055464473378866),(1581,29139474292756),(1582,454892702174257172),(1583,3136266277794537988117),(1585,15053115190025522962517),(1586,55528894341140),(1588,1139543211977179337),(1589,1148541614802468936),(1590,9408924972109151125670),(1591,62129655373895),(1592,69825297096763),(1597,29140078370836),(1599,3136189716049103593478),(1600,15053115172981817532478),(1601,490917101146767368),(1602,2576173057811192995662985037332508),(1604,243207025671061508),(1606,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749370,get4 s2749370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc438682c70f11 0xc2163c2ef05f6 0x3c03a815d00fe 0x1c5416e8add10fe) (w 0x18dc061809b068e 0x105c18b82c716ca 0x1cbc2d88b1d01c2 0x22c125813b027a)) (q (w 0x100c00d82ef0166 0x16dc30887ed07de 0x130c0aa409b893e 0x954562865f058f) (w 0x175c1bc859716ca 0x1d241a9c2b30bb6 0xd1c20b43578eb6 0xd8610d8347964e))) (q (q (w 0x11ec23f83650e66 0x4ec1f784030036 0x1d7c542877e873f 0x176c17387e88973) (w 0x1db4593852b9632 0xfbc20183790036 0x160c54287448b07 0xe7c1bc84b90b07)) (q (w 0xe7e09d83ef0806 0x3840038c1f0e7d 0x1d408283791042 0x1cc43a2887f150a) (w 0x26c1ab839f04be 0x6c059847b0116 0x18443f683ef0806 0xd1a04dc49f0b6e)))) (q (q (q (w 0xe7e00d83478276 0x4ec1738b270fd1 0xe7c1bc8b190bb6 0x92c143881b0eb6) (w 0x17361f784030036 0x2b1412a84c30a51 0x12e415985d70b2e 0xd84140881b168a)) (q (w 0xd9434286e70276 0x17341ab847b08fe 0xfbc20187ed0036 0x4ec2c145cf8116) (w 0x173c2c1c3790972 0x26c2e683570502 0x22c2db86110ae6 0xfbc201801b093e))) (q (q (w 0x22c397409b8fda 0x22c1a387328ba3 0x1fb41f784030036 0x16c43bc43478496) (w 0x100c1bc852a8bb3 0x176435f852b87de 0xd1c17d8b1d01c2 0xfbc20187ed0166)) (q (w 0x56441843478ba2 0x1d0403c850f13aa 0x1cf444381570e6a 0x17441a385b10e8a) (w 0x1fb4059847907de 0x165c12a409b8136 0x148c2eb8155068f 0x12e43be82b30a3a))))) (q (q (q (q (w 0xd861b0875f0efe 0x26c39883530e89 0xfbc201801b0116 0x2c9c295409b8fda) (w 0x1fb404585cc86a7 0x15cc09d83608a57 0x2d941b285cf0cbe 0x6c23d847f0116)) (q (w 0x14ac3f683ef0806 0xfbc201852b0b06 0x1f021b0c09b0fda 0x92c1cf82fb0b62) (w 0x2a121cfc3ef0806 0xe7c3b7821b1372 0x22c1b087cd0f02 0x11ec1f784030fda))) (q (q (w 0x26c592436188fe 0xd84207827f0137 0xa04207809a873f 0x6c1b0839f06ae) (w 0x22c1f787ed0806 0x223c123877c8137 0x1ddc2ec84bb02ae 0x1fb4059808b0e96)) (q (w 0x1742123c3ef0806 0xe5c20b80e1163a 0xd5e3f683ef0166 0x55c3a686490eb1) (w 0xb4c1374361910e 0x2c6c319803f0c3a 0x19f4358439f8186 0x167c16984bd09aa)))) (q (q (q (w 0xe7c0508957162e 0x2cc415b8b27082e 0x2c442178bdb1866 0x26c4bb824706ae) (w 0xfbc201801b0496 0xd4a123c7450fda 0xde400d85db056e 0x1afc1a9c3ef0806)) (q (w 0x100c17d824b0bb2 0x91e3f6824707de 0x91e12382870ba1 0x133426c84f70ef5) (w 0x2c443bc8397073a 0x164c12a81410986 0x146c2eb8c330b2e 0x1d2c3af84b90566))) (q (q (w 0x100c177809b0116 0x2d4a1abc3ef048e 0xacc56282550986 0x2e40b8823d150a) (w 0xe7e1f78403080a 0x91c04583570e62 0x12e4542835286af 0x100c202835706f2)) (q (w 0xbb21a9c3ef048e 0xd5e12a8b53039a 0x19dc2cf81790d69 0xd5c15282af0b92) (w 0x24f425d829904ce 0xe7420b80e115c6 0x1d6c1f78b11072e 0x9441d086190116)))))) (q (q (q (q (q (w 0x5fa14cc6d7047a 0x9b416984b989aa 0x1562295c41104d6 0x99c26f813f124e) (w 0x2d4c1ab81cd03ae 0x19ea26fc23d04aa 0x137c2c1c2a5055e 0x1e3c25d86b5140a)) (q (w 0x105c0708ae3127a 0xd8c217859f0a56 0xe8432a866f0532 0x5c411e86f10c32) (w 0x1db405f80b90436 0x22c1a9875b0efe 0x100c00d80b30136 0x91e1f78247080a))) (q (q (w 0x1d4c1b085b10ea9 0x11e404583ef0eba 0x9fc3f680b30136 0x11dc3c44299848e) (w 0x1cd44a3873c86a7 0x9fc2d8829908ee 0xa663f680b3048e 0x130c1a3c3470bad)) (q (w 0xd8e54282b306c3 0x11dc44544df8e92 0x137c14083630976 0x137e14c873086c7) (w 0x198c01a869f0271 0xe5c1c98155082e 0x165c5888ac504aa 0xde42eb8c33000e)))) (q (q (q (w 0xd8c26f8a850566 0x2cc201801b0532 0x26c04583ef0fda 0x26e3a2824704be) (w 0x105c29582cf189d 0x2c9c00280a112ae 0x11dc39a41398186 0xa662d6809a848f)) (q (w 0x18dc335821b0271 0xfbc5b2868506ca 0x1cf21b1c47b08fe 0x22c08f836305f6) (w 0x1014201801b0b96 0x137e04d873307de 0x22c17d813b06c5 0x100c00d809b0b96))) (q (q (w 0x1c8a1b1c3ef080a 0x137c1b1876910f2 0x26a1b1c2990e66 0x1c621b1c3630b52) (w 0x1ddc05f85fd14ea 0xa6420284790ebe 0x137e1b1809b07de 0x1d9c2e6c5fd14e9)) (q (w 0x17362e687528b9f 0x176620b80e115c5 0x14ac2ec462b872e 0x18ac588842f0b3e) (w 0x5fc5ba86768a57 0x1fcc10f8227097a 0xe4c1ce8c110af6 0x7ec2be45d9872e))))) (q (q (q (q (w 0x19dc169821f10d2 0x130412a82a5055e 0x2c44217859f097a 0x5fa2ecc23d0bb2) (w 0x2dd41cb839d0fe6 0x10bc2e48b11037e 0xab20dfc66f0b3e 0x29429587870446)) (q (w 0x130412a82a30bb2 0x22c44385cd037e 0x2cc04d85cb08f2 0x1b5c1288619023e) (w 0x5c41d0866f0436 0x101405c84030036 0xd8c26f823d07de 0xa6423c85cf0e7a))) (q (q (w 0x1c520dfc3630136 0x10140df8731017e 0x17da0dfc3ef0532 0x16a40df42238a86) (w 0x42a0dfc7470136 0x1fb4059887f00ea 0x946045872f0502 0xdb2156c2c50559)) (q (w 0x20942ee836388ca 0x209c2b182c50a6a 0xb8405287b50e42 0xa6614c8730814b) (w 0x172c38a842b0559 0x1cec2fe85f505c2 0x1fb40598299017e 0x6fc04d847904a2)))) (q (q (q (w 0x6fe250809b8e8e 0x1d6c3c7828708ed 0x4c1a885ad04a3 0x19b420380b30272) (w 0x1b3c36886d30c6a 0x122c229837306ee 0x109c04583ef1622 0x4e60df87330136)) (q (w 0x40402a88730e69 0x34c2e8828708ee 0x1c541cb84e301c2 0x115c34441398272) (w 0x24a209cc09b0272 0xa660ac815d106e 0xa641328457150d 0x26c23c808b0ea6))) (q (q (w 0x4e413f825f037e 0x287c41b810484cb 0xab62d887c68533 0xb0c4b7818d0ead) (w 0x16c43ac8755004e 0x209c4ea82750c06 0x34c14c874d055a 0x9e13f808b0e2e)) (q (w 0xb8441382c31021 0xb0c3e9800e8533 0x9f413a80ed0306 0x34c56e80d30532) (w 0x2b3412e427d84fe 0xb860c38a108533 0x3c0ac806f0531 0x284413a80ed104e))))))) (q (q (q (q (q (q (w 0x62449687248533 0x1c8c38d829902d6 0x10be2d8847715ba 0x3c26fc0f105c1) (w 0x10bc271c0c901ae 0x11e422b802704fa 0x4e413f809b087a 0x51c3ad402784ca)) (q (w 0x24b43e2442f8116 0x94414c816b0312 0x9fc04586c915ba 0x9c217814709c6) (w 0x10f423c813904ca 0x2052013c7310136 0xa5c22d413981e2 0x101c00e861912ae))) (q (q (w 0x5c411e821b04b2 0x2662128c65107de 0x18641208257054a 0x99620382ff096e) (w 0x101a0dfc1bf0e75 0x122c1bb86d7155e 0x1b1a14bc4271622 0xa5c61586cd04a2)) (q (w 0x9461f78171084e 0x1dc214bc65b02a9 0x2cc2008ae3037a 0x1de427a84cc8533) (w 0x146c261877b0ee2 0xd42ea84d9069e 0x2aec2cb859b0282 0x101c12b825b05de)))) (q (q (q (w 0xe7420b80e10532 0xfbc58883970726 0x1d2c0df849f084e 0xacc04d84530116) (w 0x51c3bf4299804e 0x6fc21e84790532 0x6f439a42998136 0x10be059840115c6)) (q (w 0x166c41784d90e7d 0x1cbc140842f04ae 0xe5c1ce841701c2 0x109c04583ef1622) (w 0x114c14c81bf093e 0xa6601382b30136 0x11e414c81470e89 0xa6604d81bf087a))) (q (q (w 0x684608822716a5 0x26c44d941a18566 0x6f40d08c6a885f 0xacc20b8abb01c6) (w 0x22c2298b11072e 0x127c04d8427087a 0x8f41f78171037e 0x167a0d0c0270532)) (q (w 0x684128448b8972 0xa640df849f0136 0x13040aa41a1804e 0x184c35c865b0b3e) (w 0x49415c845b0c46 0x95c203801d0552 0x68405f8457101e 0x9c14c8171047a))))) (q (q (q (q (w 0x26c213808b07de 0x20e408440278e8e 0x26e3c8885100f2 0x104c01e8c7f0fd9) (w 0x1aea092c7d707de 0x73c20241a185ea 0xebc2f841bf87de 0x94629a87e0839f)) (q (w 0x188c26082930b3d 0xa6600e89670527 0x1aec18c81a11611 0x203a0d0c44b07de) (w 0x8f437684070532 0x95c58082928533 0x76a149c40704b2 0xabc28f814f044e))) (q (q (w 0x1f42cf85c70cee 0x18c41e58a05096e 0x1b0459e8365047a 0xd1409286191476) (w 0x6c55783710722 0x6fc09d813d013a 0xf43f684a70806 0x1f63eb83ef0826)) (q (w 0x1cc2092c5fb04a1 0x1f5c070872f17e6 0x113438a808b004e 0x21a20dfc02700fa) (w 0x15fc10f82e902fe 0x1f4225874483b7 0x4f416e4251804e 0xae662f84128553)))) (q (q (q (w 0x16a415442dd87de 0x4943a042a98efa 0x101c15482811252 0x104c18b80e105ba) (w 0x302457842a987de 0x1d0439f834598da 0x1c1403a81028797 0x2bcc3e8813d0796)) (q (w 0x38c14c80b3155e 0x10f418b80e10552 0x1f5c01e81a10896 0x1f40df83ef0826) (w 0xaa62e88251004e 0x2de435982651895 0x2aec175857f0732 0x112c21f803d094a))) (q (q (w 0xb74132c4070892 0x104c3eb803d0342 0xaa403e81bf07de 0xe640ed43cb804e) (w 0x2bcc1e186690fa2 0xa640608aaf0c2e 0x22c15483cb01c6 0xf40d0844b087e)) (q (w 0x6fc1f784130fae 0x1772154c02700fa 0x8dc29a81b903c6 0x1c9a0f1c5fb0a1e) (w 0x207449481e304ca 0x38404582dd0e32 0x1c6c03c8251087a 0xf40d0844d0552)))))) (q (q (q (q (q (w 0x6fc1f784130fae 0x78e2e8802700fa 0x1c941a281db0e4d 0x19a43e883910732) (w 0x304557861715e6 0x1c6c0f180e30532 0x6fc0d082510552 0xf403e844b089a)) (q (w 0xfbc3eb8413062e 0x10ca03ec0270116 0x20ac20241a18b7e 0x7c413441bf87de) (w 0x19dc0df82d3024e 0x16fc42e8a3b0a4e 0x176c2eb83790b2e 0x93405e82b70c32))) (q (q (w 0x10142018977013a 0x1f5c1f78413007a 0x1d4c5f98720824f 0x13bc0d4858e837f) (w 0xedc08084fd0aba 0x1dc418f83510ef6 0x6a63018a5f062e 0x20bc38d831f0e49)) (q (w 0xf1c5a041db84fa 0x6a41a8877d0202 0x6a652f81db0ee2 0x1d2c38b82ad1251) (w 0x10045b180130352 0x115c21e803d0166 0x6a6070808b1036 0x1c5c49480d30559)))) (q (q (q (w 0x13dc27341e38e96 0x29643bd82c30ad2 0x1dc44478719063e 0x78c18b8a5f03b6) (w 0xb8400741db8116 0x34c06480d70e32 0x6a420381e303b6 0x38404583ef1036)) (q (w 0x1a1a0d4c457087a 0x1cd418f873f09fa 0x38452f83170e82 0x1d42d8870c83b7) (w 0x78c484873483c7 0x2d8c00c81db1202 0x297c22b803d0802 0x76e070810100aa))) (q (q (w 0x76c203885d0e69 0xf407083ef14be 0x6a4071844308a6 0x6a406987148353) (w 0x1cba0d4c4570ba2 0x22c0df81a9050e 0x1f5c1f7841301c2 0x49e398812708ae)) (q (w 0x6a639a88870e79 0x9c03e81270d11 0xc640c08110824f 0x1cc2088c44507de) (w 0x21240824127824e 0x17542618966837f 0x165c120801d0302 0xfbc12b825b080e))))) (q (q (q (q (w 0x23409f41db9866 0x4fe0ea81cd011b 0x2d7a0eac07d0e75 0xa9433d41e3855e) (w 0x7a43f041f196a6 0x1f12126c4710bfa 0x100a128c93d157e 0xfbc18c8181177e)) (q (w 0xe6c09f8b5284cb 0x2aec5df842f0722 0x322411e839f04aa 0x18a4329826500be) (w 0x2e406086170c32 0x24cc1598c3303b6 0x4fe01e808b07de 0x4c457c82a115e1))) (q (q (w 0x21a2098c2c50392 0x76e0bf867b059e 0x4c42ee853515f1 0x78c0ed81ef058a) (w 0x8f439f85a90e7a 0x1cd418f84710bfa 0x185c33483a10e8a 0x2b8c05c803d0182)) (q (w 0x384045813f0e5e 0xfbc2098c5f0166 0x49c01387d703aa 0x49c05f871500fa) (w 0x2d14550878e8263 0x996248836c83b7 0x17f459684af11e6 0x1244063896c84fb)))) (q (q (q (w 0x51c12682c903d6 0x17f413b82df0fc2 0x9f43b882811252 0xfbc202843d03b6) (w 0x76c13e871b01c2 0xfbc202843d01c2 0x936128877e828f 0x1eea128c5a9111d)) (q (w 0x944140882f0b52 0xd0c18f82f5049a 0x101c18b80e1028e 0x20bc3c5414787de) (w 0x1acc3b883250502 0x740ed861904fa 0x1114120825b0302 0x17440a388bd0562))) (q (q (w 0x104c09f803d01c2 0x1f40ea80270fae 0x101c2028377087a 0x51e09383ef0262) (w 0xa4c00e82af0b15 0x8f4071880f04ae 0x4c42028407028e 0x1f5c209803d027e)) (q (w 0x22c1f7807d024e 0x15242bf4027804e 0x9e013874680fb 0x122a093c1f702fd) (w 0x9ac13685e105b6 0x11543118c4c8263 0x66205ec0bd016e 0x155c2018111044e)))))))) (q (q (q (q (q (q (q (w 0x1bc463182fd0656 0x1a0430b861f0d56 0x5fc334866f0ce2 0x135c0fd8243007e) (w 0x105c59d826b04de 0x4c1a6411187de 0x2db20a3c2f7080e 0xf0458941d585ee)) (q (w 0xbf41958557080e 0x1a0430b86ab0de2 0x5fc334866f0ce2 0x170c1cc84d703f6) (w 0x202407185eb114e 0x104c01e808b05aa 0x76e01387d707de 0x12f42cf80a10491))) (q (q (w 0x1004430897710ea 0x92634285bd0036 0x442126c5b10e79 0x121c24284810116) (w 0x44601382d512ae 0x14a4128c54d0bcd 0x295443a82f517da 0xfbc20082491662)) (q (w 0x16f458c86850dce 0x14050898c8493 0x644ed832a8143 0xd4c05080c30002) (w 0x13c2050c2870b62 0x1cfc0c482751126 0xc5c050890d0e66 0x1a942de8287082e)))) (q (q (q (w 0x28624284870d02 0x27407380010185 0x92420184570142 0x121c24285d107de) (w 0x191c31e85bd1632 0x932050c02718c6 0xa1c123824985ea 0x17441f780a1080e)) (q (w 0x105c01a834c8143 0x284344424d8642 0x2cc12484068143 0x2a4c007424987de) (w 0x9f639982870e6a 0x28406480d70492 0x2f459340a18ba2 0xfbc0ea8147080e))) (q (q (w 0x39401382d512ae 0x2f45508734817b 0x28408880e10822 0x9c2428487050e) (w 0x2a543eb40a18ba2 0x2f62e882870142 0x35c13e41118492 0x174408880bd0192)) (q (w 0x44625b89a6817b 0xc9444485c31851 0x2840ed80bc8493 0x6643a040a18e62) (w 0x6d40d784fd042e 0x2afc39e89a10282 0xc5c02a873f0312 0xdcc20b890d06a2))))) (q (q (q (q (w 0x2abc0038c7f18c6 0xfbc1268407017e 0x9c24284810142 0xfbc20187330502) (w 0x2f61408246800f 0x1c1f784070166 0x6660eb8254800f 0x91e2f38b6705d9)) (q (w 0x22c39780070e65 0x17540eb8154800f 0xf32126c2b304b6 0x4dc2f1834f0afa) (w 0x73420b82ed006a 0x5540ea818103ae 0xac445e825b0482 0x1204050808b07de))) (q (q (w 0x199434086bd0802 0x121c242837706ca 0x9f617a82f7004e 0x2afc39f42939852) (w 0xa6620b890d062e 0x22c17b82f50499 0x93601385bd0142 0x2a4c47c80ad001d)) (q (w 0x93439a80bd1542 0x100414084570e2a 0x12141bb83650cca 0xa4a056c027090e) (w 0x12042428377090e 0xbb205ec027015a 0x2fb459f824d92f6 0x74430829398ca)))) (q (q (q (w 0x22f412d8597047e 0x2b461480bd0562 0x28420083770d0a 0x9c24384850902) (w 0x212c01340ad800e 0x38414c40bd8142 0xf1c17284b08533 0x1d41a786ff076e)) (q (w 0x213c0c0842b00aa 0x2843f680b9017e 0x6a439a82990e8a 0x2f43f680b308ee) (w 0x121423c83ef015a 0x1cec1408007004e 0x1e39980270902 0x96c0eb801d058d))) (q (q (w 0xc02056c2b30baa 0x165c11f801d0526 0x9f415888bd04b6 0x1a5c34284010142) (w 0x121424383770cf2 0x12041bb8c29004e 0x2f60138487090a 0x1e04580070e5d)) (q (w 0x2e40608619177d 0x2b20d4c4070806 0x16f42008bbf0cbe 0xf44fe83990352) (w 0x216a056c3ef0826 0x2ae463880b90182 0x7fc05687ef080a 0x1f5c20989fd007a)))))) (q (q (q (q (q (w 0x22c1f785bd0faa 0x2b600380a1004e 0xfbc3eb82b9080d 0x1aba13ec0070142) (w 0x2aec50c82af0482 0x321436282d70b86 0x269401e837707de 0xa4e18f82f505ee)) (q (w 0xa5214cc2b11575 0x1aac34280e70482 0x1e2c5f683250c42 0x2aec0c48aa1055e) (w 0x321414982cd04e6 0xa0424f83770532 0xfbc209803d01c2 0x1c05080270fae))) (q (q (w 0xa62073c27d015a 0x75c2c04295807a 0x9c14a82928553 0x1c3eb83ef0826) (w 0x30ac19542938142 0x8c0b481b0852b 0x9040aa825882d3 0x2aec50c8665055e)) (q (w 0x284045829315e6 0xbdc3eb803d0802 0x104c0138b5b05ea 0x2b40d8c00707de) (w 0x23a42f5429384fa 0xabc55d42ad97da 0xab61bb8685055a 0x32141668139037d)))) (q (q (q (w 0x4e6140843f0e42 0x6fe01e83250559 0x17ac2cb82e704ad 0x2de41cc82ad8bca) (w 0x269414c8139037e 0xf407083770802 0xfbc3eb84130526 0x2b400380a1004e)) (q (w 0x2aea073c0e704fa 0x2de41cc85eb05ce 0x19ac3594139837e 0x12dc2228c0302fa) (w 0xc941248a3717ee 0x140c284877b0ef2 0x104c18b803d06b2 0x127c112877d0fae))) (q (q (w 0x1c013808b07de 0x9f41bb82ef015a 0x39c149877100f2 0xddc4d28138815b) (w 0x104c09cc03d087e 0xa4c05687770fae 0x1c050802707de 0x1f5a056c0e704fa)) (q (w 0xfbc20280070572 0x101a056c0a1015a 0x4fc0d880e798fe 0xfbc209803d0142) (w 0x5f624f80070fae 0x92435586cb0529 0x31a4157875917da 0xddc14c8c851576))))) (q (q (q (q (w 0x9c09f875b01ce 0xfbc209803d0142 0x10f424f80070fae 0x2b4045817d0e9a) (w 0x4fe63f840481cf 0x104c01e80a101ce 0x39e00387d707de 0x96412b81d302a9)) (q (w 0x60457982410cca 0xfbc5ad82f705ea 0x9f409c8401087e 0x1c3eb8413004e) (w 0x2841f780e70ea6 0x28409f808b015a 0x1f5c1f78413007a 0x2d645af4007800e))) (q (q (w 0x187c555859f0d62 0x19c40fb85e105b2 0x4c4136826b0cd2 0x8f41f78411063e) (w 0xdcc1a540ad890e 0x188c0ea836501cf 0x2b420b814701c6 0x1c1f781710116)) (q (w 0x9c24384850142 0x167c26a832a815b 0x9ac33785e10d56 0x121c208813104da) (w 0x25940fc808c8263 0xd5c15781f0811b 0x2340bf81110273 0x1954313866900be)))) (q (q (q (w 0x185c1d0837306fe 0x30461486190c26 0xb5443b84070352 0x2aea088c23d117a) (w 0x121408880bd16aa 0x4c420b80e3090e 0x9c11e8171015a 0x1c1f780a10116)) (q (w 0x1c0ed80270902 0xb540468138815b 0xbec1bd8371047a 0x121c0ea836500be) (w 0x9c0458481090a 0xe8410d80bf0806 0x184c31386190caa 0x101405c81710182))) (q (q (w 0x28400383ef015a 0x1d0a003c00703b6 0x239c2744027918a 0x133429f803080bf) (w 0x6bc0ef88268063 0x1c3a1408b84ea 0x9e0038026811b 0x2861ec830706a9)) (q (w 0x2482056c3771851 0x158427440bd88f2 0xf541f0836c8223 0x23ec17a88988263) (w 0x11bc1b641398a3a 0x18241f484b4827f 0x5c62a288f0828f 0x14340bec60b0b75))))))) (q (q (q (q (q (q (w 0x6a62258afe8303 0x9720d8c9390bb5 0x136a0dfc0d30586 0x2e120e9c54902f2) (w 0x112c58141db8a42 0x4fe230813e83e3 0x2d0a10dc1fb0bcd 0xe542be42259656)) (q (w 0x159c58242498b02 0x14bc18284cc84fb 0x117c236836c8527 0x93616b824c852b) (w 0xa66542840104ad 0x8f428e82b31442 0xacc47d87408573 0xbd445b42c7804e))) (q (q (w 0xae4428809b1072 0x16f43e589330e5a 0x180401383ef058e 0x2343a2828b0c16) (w 0xb1e2a184ea8137 0x9e204dc09b0e79 0x159c19f41ab8356 0xb8615986ec85bb)) (q (w 0x26a172c01d1291 0x2ac204dc08d0b46 0x130c54242fd85ea 0x112c1598ab104aa) (w 0x112c4614307847a 0xacc2ff83218e76 0x1f6c3c34325804e 0x34401382b30272)))) (q (q (q (w 0x3c3da89330e42 0xcae01383ef0f62 0x1cf41a2ca2b0e81 0xd56225802706a7) (w 0xc9407880ed0656 0x1ec415c87b48657 0xcac1aa83578eee 0x9c046809b064a)) (q (w 0x9c1598320864b 0x95425f85d48643 0x1ee411e85bd0b3e 0xacc1f787770f62) (w 0xc8604d83208657 0x41c42488e30059 0xa2c3c3851100f2 0x1ed449987210272))) (q (q (w 0xacc1f783fb0f62 0x9a1b8c5ff004e 0xdc422585ff068a 0xd5c01343458e7a) (w 0xc842ff834506aa 0x1d14046809b064a 0x65204dc08d0b46 0x85c2bf41958406)) (q (w 0x114c22186448407 0x60614581808643 0x1bc0074325811a 0x2cc082810b01da) (w 0x23414180b31452 0xd561f78bc0868b 0xd5e0848b7d0df5 0x168c1aac3550e79))))) (q (q (q (q (w 0x20dc0d5810886e3 0xdc4499871b10a2 0xa0c3fc83ef0b76 0x26c0468027068a) (w 0x1f0c54a8aca8357 0xd1615981390166 0xd143b882b90f19 0xae6013828b0e7a)) (q (w 0x140415c83550ff9 0xa2c2d187f90b76 0x23404d8197000e 0xae63a283250356) (w 0x213a192c44b110d 0xc7c070840714b6 0x1ecc14582f51596 0xbf21a2c3ef0f0e))) (q (q (w 0xc1c3b843558566 0x9c1a281f183e2 0xa2c3fc4307811a 0x23404d8307068b) (w 0x2b8409c87b4860f 0x9c15987870656 0xd1401381f10976 0x26e046809b060e)) (q (w 0x1cf20f8c5a30ef1 0x26c04683078b46 0xcae2d187888137 0x1d140d582b90135) (w 0x6ae0bd885a8137 0x15fa15cc317058d 0x2ec40aa42c78792 0x101c056840486e3)))) (q (q (q (w 0x6ee16781ba86e7 0x26e04685a10135 0x5fa1bdc3c11851 0xb545bf437f9732) (w 0x13602684ec8737 0x13b2104c2091399 0x46421d405f80be 0xe7e2d087428233)) (q (w 0x2ada1e1c23d1179 0xf2616282c90aca 0xb1215cc16b0571 0xf2e1648ab70ad2) (w 0x160a1e6c13b0e45 0x1dc37f43e18742 0x15c0bb81a287d3 0x72429d85dc82ef))) (q (q (w 0x151c5db4411858a 0xf74041838e8857 0xe3e29b830508ea 0x228a217c14304a9) (w 0x15c0d1444581a2 0xa4e2828292889b 0x164222ac60315d9 0x1824131445b8c12)) (q (w 0x122e0e889a284c7 0x2c321e4c5fb0791 0xaf45b444b982f2 0x135617a8af6897b) (w 0x2352271c13b0e29 0x22342ad44ef8c0e 0x13d624b8a1a89e3 0x1c6228fc0690205)))))) (q (q (q (q (q (w 0x17aa295c75f017e 0x120443288a70572 0x14be003839e8573 0x14de432831709d9) (w 0x1e3229dc0e114dd 0x54436e455b80f2 0x10320a8cc6504b6 0xb5c12845618056)) (q (w 0x7060e0868e84a3 0x13aa245c48b098d 0x179416685430c2a 0x120429b85950fba) (w 0x11a4238871c898f 0x5462c1815088d3 0x12141fa85c30865 0x162e12080aa8a6f))) (q (q (w 0x95a1c0c3810625 0x23fc4014591847e 0xabc37645ad8832 0x12043ee82b88b8f) (w 0x9b401f84188573 0xf2441240e581ca 0x9540a186768b93 0x184c31980c48b9b)) (q (w 0x17461fb8b8c8b9f 0x173c64483f70829 0xb6c0b68868882b 0x1b643a7825a8bb3) (w 0x178e33e89c88bc3 0x181e29785ab0e6d 0x244423483a706d9 0x2622234c2a30562)))) (q (q (q (w 0x125c13e46158922 0x125e0ba8afa84fb 0x173a315c2d90cf5 0x5d45a6462d8ba2) (w 0x17940ff85568c5f 0x18c62ca87dd0aaf 0x4ae09581290dd9 0x2fea31ac0190b9d)) (q (w 0xb3c30f463981c6 0x185c1fb86948c7b 0xd3c00b805b0c52 0x190e18f88eb0696) (w 0x19dc1d08639140d 0x7b231cc2cf0376 0x29f20f6c0810592 0x14419f464b842e))) (q (q (w 0xbb2329c4e709d2 0x2742e7465585ae 0x196617a89ee8caf 0x107232ec0f51001) (w 0x1c46024661892a 0x19ae22585d68ccf 0x17aa336c0f5123d 0x157c273467388f2)) (q (w 0x19d642984048abf 0xd9c1ed857103b9 0x540cf41dd8386 0x1a0e0b68bd48ae3) (w 0x1acc5df84470b9d 0xde429444478c32 0xe4c2cc84128b9f 0x17f44fc46899412))))) (q (q (q (q (w 0x1a3622f84ae8d17 0x267a347c32f0839 0x124c347469185ea 0xc5c2a1890e8d1f) (w 0x1a5e247868c8d2b 0x1a6e241854b0bd5 0x1a762b3833909cd 0x1cd2350c4951835)) (q (w 0x1b521f4c10b07d2 0x10ba160c2c100a2 0x18b420a442f8576 0x11062208364882b) (w 0x1dca058c0f70161 0x14b2316c7750a5e 0x9e2296c67d0dd2 0x23bc0c946a7831a))) (q (q (w 0x9dc13c820b0d53 0xbb2357c2850302 0x16ac3ca46b58566 0x16645e046b78a5e) (w 0x2dd430f46b9918e 0xca44a186bb8d4a 0x265c0e8819e8d7b 0x90c30f46bf828a)) (q (w 0x15644c986eb04da 0x142a2acc0070d7a 0x266c3e7450b8bfe 0x39e1bb80e68d7b) (w 0x2c12244c7f50911 0x10f42ed46c1892a 0x28c421146c3881a 0x1b0a362c0f511a2)))) (q (q (q (w 0xd2a361c2ef0986 0x2e8a363ca090636 0x11bc53b46c98036 0x2e40608c068d9f) (w 0x19fc11846d1847a 0x414571828c8463 0x1b4e05c8c0a8cff 0xd0236bc3f30809)) (q (w 0x226c20246e7874a 0x1bc616c89c08dd7 0x1bde17885210fb1 0x136e26d8a0109b1) (w 0x12ba37cc46b0819 0x232237dc48f08ba 0x1bda380c4571136 0x83c2b746f788a6))) (q (q (w 0x129a107c4ed09ce 0x123c533470d8896 0x105e2ca84168e2f 0x27f2346c5fd0d19) (w 0x5523a4cc110a96 0x8fc12a82570182 0x115c4a3474d854a 0x22f405f882c8e9f)) (q (w 0x12d42488ab28eaf 0x1d6e30084af074e 0xc5627f83310629 0x1f3227fc8b31099) (w 0x1fec201475d8896 0x157e19c855e8ebf 0x15823b0c1751159 0xeac048402f805e))))))))) (q (q (q (q (q (q (q (q (w 0x8ac0cf43ab8132 0x1ad611586b48ac3 0x10723b3c59711f5 0x27d21d9c4e70766) (w 0x118c1b6404d809a 0xce446c44e788e6 0x119c22e836c8ed3 0x123c210402f805e)) (q (w 0x1dbe10a856e8edb 0x4723c0c46715dd 0x148c2ed4437886e 0xa7c09a42bf857e) (w 0xeec1bd412f825e 0xf4c30584aa853f 0x1be606a86f886f7 0x2123e3c6031339))) (q (q (w 0x42a042c36908de 0x344081402b8056 0x85610a80888fa3 0x1aba3e9c47911b9) (w 0x20cc21046af920e 0x1f6625085ea8faf 0x12c23f0c3df06d9 0xcf44e847e9959e)) (q (w 0x1fce12186828fdb 0x8520b4c1c302d1 0x16bc1894215876a 0xe961d287de8627) (w 0x1f921dac69f0601 0xc4c20647df8a8a 0x1f964c98a068627 0x2a72345c4950d15)))) (q (q (q (w 0x126c4c347f586ce 0xbc445447fd8ac6 0x13ce279855e9003 0xd2a2abc5570bd1) (w 0x120c1dc85e50732 0xd4401c832c8abf 0xee425348038696 0xfe2408c4831013)) (q (w 0x108a1fcc42d0146 0x3dc13c442d867a 0x9606c8024902b 0x27f40ff8c711751) (w 0x15ba40ec5bd0bd2 0x34404242138426 0xe2418840858016 0x18945e040298052))) (q (q (w 0x1a22188c2f50a3a 0x165c21743898722 0x374007456f9106 0xbd443740cd819a) (w 0xfc422181a081bb 0xe7421388568343 0x17a42f381f50aee 0x16f4457837d05da)) (q (w 0x26ca2bbc2b30fde 0xf6c1ae46258566 0x1d8a344c30306bb 0xdf442a48218b2e) (w 0x16f43f785d5048e 0xe742de85d7084e 0x9b2123c9350faa 0x17e2093c26b024e))))) (q (q (q (q (w 0x1752213c59314c2 0x74615a82ed03a2 0xe5429482f90695 0x18620b3c68502ce) (w 0x19140b38395049e 0x106420983f507ee 0x19dc59f86e913fa 0x1a320b3c67b0cfa)) (q (w 0x11d4208424f8922 0xece19c83b285f3 0x1d7a18ac3670629 0x27dc512436785ea) (w 0x24c10380888823 0xf943e342078132 0xd1c28d8a888827 0xacc1778401150a))) (q (q (w 0x14fc0f4812e8833 0x14fe301861483d3 0x217a29bc10f0a6d 0x185615d8bbb03ae) (w 0x1a363d88af50f65 0x1d7e3d2852f0f2d 0x299a357c2850d5d 0x16ac3cc47c7892a)) (q (w 0x124c256482b8a5e 0xe4c4fe43d587aa 0xe942594393872a 0xe9603887d0872b) (w 0x1f46084804504f1 0x27d21c3c387151d 0x281431c482f867e 0x20c62ae808e8c73)))) (q (q (q (w 0x2e8241ccc7b12a9 0xfcc0ea48478666 0x213e205840507e2 0x2a42429c399069d) (w 0x3bc48f485581e6 0x2f041be894290b7 0x221a42ec2f50816 0xbce17984530b32)) (q (w 0xd9455686471665 0x21862ce83f107e6 0x7ae0f5838d0a81 0x2f625380bd0afd) (w 0x3a1c6c6030fed 0x42447c8b7d009e 0xc3e187840c90cb 0x21be19a80771729))) (q (q (w 0x124c55e441f883e 0x97c40d48718672 0x147a439c1971037 0xdd42e9451f81a2) (w 0x13721bac44f094e 0x16742cc826d13c2 0x174e169861c89bb 0x5e00b801d0349)) (q (w 0x9ba445c9df113d 0xb540ba8ba513c2 0x224e1b589f8911b 0x1362025c3b10095) (w 0xddc4484397872e 0x5d441085e686ef 0x2cc23b43b185aa 0x16843d682b30dda)))))) (q (q (q (q (q (w 0x1eac2d387310516 0x1c5c19d836c88ef 0x90c16c829a8f57 0x1d4146429b8b8a) (w 0x2ff216cc103020a 0x18ec062895705a6 0x640aa86630cbe 0x39607284148c77)) (q (w 0x3a20acc0110bd 0x5c44444663885a 0x2086233830e82e3 0x1fca216c0f30859) (w 0x126444947f3848a 0x101622584049113 0x15440bc84b90401 0x8020bcc2db03f2))) (q (q (w 0x14bc3cd420192ca 0x45c40244b98b56 0xde450141178932 0xd1c2ed84c31123) (w 0x16540608403158a 0x8f4225866b116a 0x9b40fb81aa9133 0x10820d5c23d0fd6)) (q (w 0x119c0fe48a38932 0x229e42a800e83fb 0x23b2454ca1f1646 0x2a84010800f15ce) (w 0x3a457c0f510aa 0x2752459c0f901ee 0xe2c2a048b7892a 0x1ebc00387a08717)))) (q (q (q (w 0x1c7c003871c8a83 0x231e2828a469187 0x116022804304e5 0x1e62139c48f0fed) (w 0x1e9a464c7a7000e 0x1adc3d1482b9056 0x23662278bbc8d6f 0x16ea1d4c3a907d5)) (q (w 0x13a41d782130bde 0xa0c28082750ffe 0xea2109c7330312 0x84c3974283870a) (w 0x168c39e88c5149e 0x5242f042139176 0xe1421e84fe870b 0x84e10987408753))) (q (q (w 0x218a1f5c8b30cc5 0xbd436c45e18a3a 0xa1448382128bdf 0x1cc42958c5c8cc7) (w 0x1c642d187790b4e 0x96a295c5a50ee6 0x1ffe0a482bd017e 0x4fa1c3c3e5070d)) (q (w 0x12cc257871907a6 0x3f41c38a150ffe 0x169c39889f50b76 0x168c33187790ee6) (w 0x84c27c860b0b4a 0x1ffe45d81970012 0x1d2a431c285120d 0x84c3ff86630302))))) (q (q (q (q (w 0x20bc50a88f48cc7 0x13c007838701de 0x60448380fd009a 0x198c109860b09f2) (w 0x1cec10988630e76 0x136109873b0d5e 0xc54295813f0969 0x182c2d285a307ca)) (q (w 0x84c02681810e96 0x17bc3b840fd8e76 0x1cc43a282b301fa 0x6042d3874b0b42) (w 0x169402687790ee6 0x13610985a30e76 0x1ccc14289050425 0x22ac18c816681fb))) (q (q (w 0x3f4302874482cf 0x19ac39b43158426 0xacc02685bd0b4a 0x17fc3a388c5062a) (w 0x1912026c21301fa 0x168c3e040fd938a 0xdb4273830e8427 0xa2c4838740861f)) (q (w 0x26c46043158e76 0x180446a43198f46 0x18044b88746870f 0xc64159850111aa) (w 0x169c1838731062a 0xf145f543159176 0x2b843d484770f0a 0x1e9415987ef0e8e)))) (q (q (q (w 0x23c2a185a30b6e 0x1342d387310a02 0xc662d087450896 0x1cf419287db0e69) (w 0x112c15988b50166 0x169c39885a307de 0x230418c85a10e8a 0xec3684315862a)) (q (w 0x29bc43b82590633 0x1ce2192c23d05aa 0x19cc20e44778a5e 0xc64134452b85aa) (w 0x109218cc23d04d6 0x6d2302ca6f01c2 0x3bc007806f0056 0x17b420e84210512))) (q (q (w 0xa2c2dd87471426 0x5a2015c50116c2 0x5a64738aa909ca 0x5a4274816b10ed) (w 0x14042d18731041e 0x1f5a0b4c04d0bbe 0x17a4390847910a2 0x23c3a288bf0b7a)) (q (w 0x140414585a1047a 0x23e026802b05aa 0x3c07786730841 0x161429584e50046) (w 0x5a4305808f0a86 0x2d841d9802b05aa 0x169c398828b0b76 0xc544608501009a))))))) (q (q (q (q (q (q (w 0x9ac3f9826e8047 0x13416a87468057 0x5a63038744811f 0x1cbc3a08739149e) (w 0x1cc42fa84950e7a 0x180457085a30b4e 0x8c047873b059a 0x83e15988c4811f)) (q (w 0x23c2d384150e61 0x83c02680230ea6 0xacc20a420f9176 0x23c2d087450513) (w 0x1f4c2574315809a 0x2b843a387ef087a 0xacc18a87590c16 0x83c2d08745009a))) (q (q (w 0x2a92107c8c50046 0x95412b821f0076 0xbb45f0886904d6 0x298c2e082b3047a) (w 0x169c39885a30eaa 0x169c39886b5009a 0x23c2d08745041e 0x16cc398408f8046)) (q (w 0x26cc36185e0841f 0xa2439743158a3a 0xb5441887468513 0x23e27c808f009a) (w 0x23143a08a4f0e5d 0xc1a1d9c023060e 0xa2439844e5949e 0x23c02680230b4e)))) (q (q (q (w 0x1f9a011c7450766 0x1684011404d88ea 0x23e15b871e8047 0xc4448082a31215) (w 0x17c2144c2f50272 0x2c2a188c5670936 0xece135802b0a46 0x1d8a27cc54b03b5)) (q (w 0x11d41b6450197ca 0x7bc02f447588ca 0x7be267816b17ca 0x66615d81990ba9) (w 0x18043ad84f5027d 0x26c2d2878289eb 0x2e0a295c3870a22 0x12540e7c41d039e))) (q (q (w 0x1804011852b0f0a 0x1e421c3c3870a22 0x16e44b9452b943a 0x169c2d28731057a) (w 0x115c3d045858b7a 0x14742d28731150a 0x168c2c287c10b4e 0x1e6a2c2c3870e8a)) (q (w 0x169c2d287310ea2 0x1d141c385850f96 0x1c9450e872c8b0b 0xe1c01185850e4e) (w 0x95a2c2c74508f2 0xadc11e87ef0252 0x21942548a7e8b4f 0x14442ad828b068a))))) (q (q (q (q (w 0x1e2a1a2c5850f1a 0x11e41c380230a56 0x1e44328a7e8a57 0x144414587f90952) (w 0xd142c287450a56 0xa6614c89b2868b 0xd160c085a10689 0x1e1420e831712c5)) (q (w 0x1e3404d80230f16 0xe1c3c883450302 0x26e2d2832b0f06 0x1e41ac82ef0989) (w 0x12dc28e8963062e 0xd6647c8356868b 0x1de43cb89250e46 0xd142d180790516))) (q (q (w 0x26c53587450a22 0x168c01643458e8a 0x1e428888650fb6 0x248c39244a98516) (w 0x1e6446282b30952 0x16942778745068a 0x26e04d85110046 0x1d1c04d81810e81)) (q (w 0x1d9c14c409b870e 0x5d42b041818a3a 0xd1616785d28533 0x18645a985250d65) (w 0x16fc05a80bb0596 0x175c37685db0b2a 0xb2e11e82bd158a 0xb2c2eb8391119d)))) (q (q (q (w 0x35441e4387857a 0x12a610a80908723 0xe4e1c98483094d 0xdea209c4fb0825) (w 0x8142f9437b8926 0x34c39842058aca 0x120e15988b481a7 0x1cc2277c0d91041)) (q (w 0x58c398415982b2 0x36e06d873082c7 0x1cc212ec25d0e61 0x35c39840c98192) (w 0x144612585b481af 0x1cc2295c5b10e61 0x5743984287850e 0x9fe13f873082bb))) (q (q (w 0xa320afc15f0e61 0x92c0b2428d8496 0xb0e161873082cb 0x71a2adca7b0e61) (w 0x2c8c39841c78496 0x161651687308ac3 0x1cc22d8c91b0e61 0x284439845b39786)) (q (w 0x55e0ab87308b6b 0x19fa0dfc1bf0e61 0x92c09745b98496 0x137e26f8730825f) (w 0x7a2066c0cd0e61 0x1d3c39841e98496 0x17ce45487308ba7 0x1cc2125c24b05b1)))))) (q (q (q (q (q (w 0x20b458042898512 0x8b40d242d985fe 0x1f541ce848885ff 0x24ea303c5bd0bce) (w 0xb9412d4663802e 0x1a5426642e58182 0x146c2bf834f02d6 0xf1c0d182ef0282)) (q (w 0x16448482ff124e 0xd0c2b985b7045a 0x23f41a74059832e 0x25ec5ee422d8346) (w 0x2d5c2be8bdb051e 0x2fa44fe89351776 0x1144165428f8b7a 0x11fc1c384a68597))) (q (q (w 0x1cda165c4510596 0x2cdc44942ff88ee 0x12542598a4b156a 0x1a0c22683a0870f) (w 0x148c5d88bee878f 0x27ec21144778a3a 0x32c00744b3866a 0xc0c0fe84b316e2)) (q (w 0x1eac007430387b2 0x3a1eccb710606 0x2bc21d43098612 0xf641b6848f0842) (w 0x1bb2057c3030d1e 0x1a3c1b643038db6 0x2be057845d08ce 0xf6622f846d13e1)))) (q (q (q (w 0x10ee06b828704b9 0x1d1222fc4990be1 0x12541ca44678a5e 0x9b43f2880a872b) (w 0x94a259c59d07e6 0x88e4c582cd0446 0x320a129c8c30e51 0x3cc081459d8286)) (q (w 0x10f4498467380ca 0x1a3e1a282968cff 0x1a56060831910be 0x120c15984191561) (w 0x7fc43444198896 0x14741b841ff83f6 0x175c56285db0b82 0x8740ff857e86e3))) (q (q (w 0x1b0e069810a8d5f 0x3a2394c0d30209 0x1d8c137803d048a 0x178c32081751316) (w 0x175a01ec2d50cee 0x87403e445188a2 0x87650584cc80fb 0x12aa311c0390c45)) (q (w 0x75c2be4641956a 0x1cc6157822704aa 0x30c23a5c2a50b21 0x25723a7c6450642) (w 0xf14386475185ae 0x7360e6885e8e1b 0xd0646d87170681 0x1c5e17883bf0695))))) (q (q (q (q (w 0x136a33ac0bf0ce9 0x179c30f85930d4a 0x220423344db9382 0x8c1b583408bcf) (w 0x187e019884e8683 0x1d4e434803b0fd5 0x120c11e8ac50d29 0x87c60846958566)) (q (w 0x1ba41dc8529094e 0x196c332861d0cf2 0xd1c4008a8502aa 0x19ac2ca85bf0b82) (w 0x120c06082b30976 0x14a62cb8ac4843f 0x87e159866b043e 0xfcc01c80c1174d))) (q (q (w 0x1c5c20589451006 0x16fe1e282f11002 0x21fa33cc6d3109d 0xd8455846e980ee) (w 0xd8622582b3150a 0x14cc41282050589 0xf1414f420587b6 0x18a409e805a853f)) (q (w 0x15fa1edc0b90c2e 0x21744a4839905d6 0xe41ed83c50696 0xb62299c3c50696) (w 0xe41ed42d98182 0xf6e1e289450696 0x157a0dec1bd1011 0x132c264897f0b26)))) (q (q (q (w 0x541968a228993 0x19943528a0f0002 0xe8c1f883650d02 0x93c32043a38b32) (w 0x208a127c4950bfa 0xf1c33d446d88da 0x16663a98be4878f 0x18f2320c7531685)) (q (w 0x49c3f5866905a6 0x49e11e8005013a 0x18e413383f71219 0xfde2d582fe84cf) (w 0x18e616982cf078d 0x21a231ec2a50d05 0x119a10dc2db0436 0xda41f641a98352))) (q (q (w 0xacc0c0436b86d6 0x25dc200859087db 0xfc26c4591854e 0x19dc2c98bf50da6) (w 0xacc4bb85d7116a 0xd2c0098622807f 0xe458d44d986a2 0x188e1a8834b0026)) (q (w 0xa5a38bc44b112d 0xacc421834505ca 0xb542bb4297847a 0xb6c30a862a8eab) (w 0x1d664f687728c57 0x1d6e3d0852f0f5d 0xb7627482dd09d9 0x1d9e3b980070ee9)))))))) (q (q (q (q (q (q (q (w 0x17e43a085430e61 0x8f413582cd052e 0x1c1c2978708852f 0x6e60dc872e8e0f) (w 0x21820afc15f0e5d 0x221c3c843938726 0x1fbc44d87c10f42 0x1f4e07a85b08f57)) (q (w 0x1de2023c0470845 0x1ec43e087890352 0x18e031872e8353 0x1cba3e0c5af0ef1) (w 0x163204dc09b10d6 0x6d4397458d8a62 0x1f6e573800e836b 0x24a21ffc3ff1361))) (q (q (w 0x178a3f3c0f504fe 0x229453285e3873a 0x6432b47f38b2e 0x1fe63f587530caf) (w 0x21cc13a81830585 0x1cf42d983e88307 0x9fc107852b0e6e 0x1c544f4874501a6)) (q (w 0x1ce21f4c13b027a 0x83c39b80271726 0x3a013c07504fe 0x60c12947ff8b0a) (w 0x231404580f504e2 0x83c037843b0202 0x22e13f80d702ba 0x3c07680c90209)))) (q (q (q (w 0x22e26f827f0116 0x9c04581370dfd 0x16c435485b4804f 0x3b43ff408b84fe) (w 0x4dc37f808b01e2 0x68a0c1c02704fe 0x42c37f80550452 0x209c13a816b0b0a)) (q (w 0x3c4076800f02c6 0x9fc38a808b01a6 0x9e01381830e5e 0x1cea045c0cd0269) (w 0x21fc39d40cd89c6 0x60e13f872882c7 0x9c606b80c9001d 0x1cdc21dc0070e71))) (q (q (w 0x4dc03486fe89bf 0x3b42c2c715001e 0x16c60828a390216 0x16c413880f10fa1) (w 0x137a0c1c18304fe 0x3d44628743041e 0x16ac46141838306 0x21d42ba893484e3)) (q (w 0x12c43f4843d05ce 0x1824236427f876e 0x12c62d5862c88db 0x137e24c849b06d9) (w 0x199455781510e99 0x31bc57986850c8a 0x11244a2834b0072 0x89c2bd81f5087e))))) (q (q (q (q (w 0x1320fac3c50b02 0xbac20a404d86d2 0xc643a9884e844f 0x15d642e869086d3) (w 0xc3a287c50f0e5d 0x126c4c140df81be 0x15ee30188b6861f 0x2c022d8c0231375)) (q (w 0x153427c45b58182 0x9362de824c89f3 0x16ec145c28b0e5d 0x1436286872e8b77) (w 0x1cba11ac2350e5d 0x5643974237846e 0x141e283872e82b3 0x1cba27bc4f70e5d))) (q (q (w 0x13f439745098a12 0x140e281872e89fb 0x1cba11cc2390e5d 0x6b439742338466) (w 0x69e0d3872e835b 0x1cba03ac0750e5d 0x1bc397407980f2 0x1ae035872e80df)) (q (w 0x1cba033c0670e5d 0xa04397415d82ba 0x6160c2872e8503 0x1cba0c5c18b0e5d) (w 0x56c39741898312 0x5860b0872e82b7 0x1cba039c0730e5d 0xa1c3974187830e)))) (q (q (q (w 0x6be0d7872e850f 0x1cba0dbc1b70e5d 0x65c0c841b38366 0x64e0cb81928323) (w 0x8ea0b2c19702c9 0x65c28c423b832e 0x14560cb85148a33 0xa3203dc19700f5)) (q (w 0x16745dd4197832e 0xacc1d4428d8576 0x64610581908753 0xadc0618a3f0c45) (w 0x221c558814b0146 0xbd41b38bc91492 0x5f2051c9910896 0x1fca0bec28b0a1a))) (q (q (w 0x9ac137824303f6 0x16f416a8a65186a 0x1bc40a800e8b3b 0x1e40db46238502) (w 0xa0403c81b48c5b 0x1aa61f289e28ccb 0x722394c28116f5 0x95a397c2370466)) (q (w 0xcb41cc8b4b05d6 0x189c30b86a30482 0xd4401c805b0c52 0xc0aa405b878a) (w 0x188430e80e90cb6 0x9642c182a5055e 0xc64135817b04ae 0x2a120bdc23d04d2)))))) (q (q (q (q (q (w 0xc2c01842698896 0x143c1ad426b82c2 0x17ec2e4430b80f2 0x2640208094865b) (w 0xd5c022800e8083 0x72408a800e808b 0x16b204ac18d031e 0x2f7a04cc1891206)) (q (w 0x2a6c42045ad855e 0x172607a8109020a 0x139c52846a38042 0x2834231811689cf) (w 0xdb208bc96109ce 0x20fc0b1446392c2 0x624394474d81ea 0x1fa640988488fa3))) (q (q (w 0x19e0398067001d 0x1ce239830d0819 0x36a186c5ff0b75 0xc5447d80b3112a) (w 0xcdc0c584ea81b7 0x50410b81ae8317 0x11ce037810a835f 0x1bc60244eb801e)) (q (w 0xc36286830c8b77 0xc5637680b30629 0x58a0b2c1dd02c9 0x14141ae41dd8472) (w 0x26f43ef4305860a 0x65c06b435d946e 0xd5a286c1030212 0xeb45da43579712)))) (q (q (q (w 0xeb64688729145e 0x97606b815d04b9 0x188a021c043008d 0x82c0c945ff8312) (w 0x3de07b881504ee 0x64e0dc81950369 0x6da0cac2370371 0x203a105c18909fa)) (q (w 0x1ec200ec01d0036 0x62413c42378a56 0x98613082668c47 0x99e0c484f709d9) (w 0x3172394c9e90f6d 0x1a34426891d0d92 0x16a415887b30f62 0x1ddc4ea80a50396))) (q (q (w 0x150c16687b316fe 0x126422f85f51312 0x2a8a052c6b70ae6 0x1e5405f8c5b0292) (w 0x8343d846c98b56 0xcb42d482a30eee 0xdb43648721104a 0x1adc3fe8729014a)) (q (w 0x46417140a58f6e 0x291208cc49908ca 0x12dc34889db0d8e 0x5243fd84d48d23) (w 0x13f40c2811089ab 0x1ade0ba88668223 0x2a62249c4930df9 0x12ac1b682e30706))))) (q (q (q (q (w 0xa5435088d10d2e 0x12a2171c4950622 0x1982035c00900d6 0x2752127c24f07b2) (w 0x1b6c33a431195d2 0x1f1c54543838e56 0x201c00743d9892a 0x2ca41b644a98dc6)) (q (w 0x1e7c05f88f50e56 0x145a255c79f0d72 0xf4c2b1858f0b1a 0xc5c070891287a7) (w 0x12540ba822304de 0x1bec3c0836c8a2f 0xa0c048456391ee 0x15b42bf8217012e))) (q (q (w 0x7b427140978a86 0x1cec4948163046a 0x3d4494853902b6 0x184428987330502) (w 0x1bc007415b8b6e 0x242141c06303db 0x6dc0f283ab0092 0x79603a82350372)) (q (w 0xa0407a892902c6 0x184417f873302b6 0x3e413c415b8b6e 0xdb207cc81b030e) (w 0x1d411a80810756 0x70c271816305f2 0xa0407a8929038a 0x1cec0ad88890e66)))) (q (q (q (w 0x87c3bc418785fe 0x1dfc3be87590cb2 0x87a0e1c7710ee6 0x1cd43a285130896) (w 0x24a42db816303ca 0x70c39b828101ea 0x1e920e1c73b030e 0x112c1b08785043e)) (q (w 0x1d1439b81e5800e 0x61e0c381c30e76 0x1bc12e81df0371 0x144c08d855b001e) (w 0x7140ac852b037e 0xa1c3f387d301f2 0x56c2db88890e66 0x60c3b340f9830e))) (q (q (w 0x227a07cc18701f2 0x2d2c434817b09ae 0x28141e282eb05ce 0x10041ed411b847a) (w 0xc6416682e9017a 0xf1408d86ed05ca 0x103c3a087350e7e 0xb64363857482b7)) (q (w 0x61e0bd84b705ea 0x70e18c823d140a 0x13620adc15b0e6d 0x3e211ac0b90802) (w 0x112c34a415b82b6 0xeae3a282f986c2 0x541f8829f06a1 0x74407840b080e))))))) (q (q (q (q (q (w 0x56c39d429f8182 0xba415481aa82b7 0xc6405c80e1059e 0x1c1c42f86ed0496) (w 0xf1409e811b14e2 0x1ea43c28745053e 0x1c0f288790f4e 0x46e11e825f0b6e)) (q (w 0xf14154c13d0c85 0x1e0c3cc879b0f26 0x3e40ad873b0236 0x1d404b85f081f3) (w 0xf1438684790dfe 0x172c3088741027a 0x1cdc39a85b71692 0xa2411b409781f2))) (q (q (w 0x1ed414389e90e8a 0x3e404b87950f0e 0x8e403a81b8812f 0x1de4381850702be) (w 0x87c1b0877881f3 0x3e208dc7590efe 0xd8c09240f98b66 0x3d449484e3065a)) (q (w 0x1ce43fe87330502 0x46e08d8770824b 0x173c0aa865f0dc9 0x112c17283471562) (w 0x1d14159826906c2 0x15cc07a89290396 0x7943a241558502 0x1cd208dc11b02aa)))) (q (q (q (w 0x1d1414383e901f2 0x1c09e81250236 0xf8c1b640f9812e 0x49611c80750237) (w 0x15408c82390235 0x1a441a887250e1e 0x172c2b98449094a 0x46e17a87fd0bf6)) (q (w 0x6ec1d087e50e7d 0xd9c18c80b9097e 0x256408d8a4901ba 0x1cf417a82d903c6) (w 0x8f409d813d04be 0x25c39c80070b52 0x49208dc0f9000e 0x1c6c38287fd0232))) (q (q (w 0x27a2092c5fb0f0a 0x97c04b81250236 0x4ec09e800701f2 0x3e400383aa812f) (w 0x14ac39e40f9812e 0x46c2d987348237 0x3e43a2811b850e 0x10a46134097812e)) (q (w 0x25e04b873681f3 0x1cea092c2f1142d 0xe543454097812e 0xa045c941558bfa) (w 0x216c141877f02b7 0x1ce40aa874482bf 0x1cca0aac097000e 0x216c14181b982b6))))) (q (q (w 0x1df40c0877883cb 0x6ac0f182968303 0x40c07087eb059e 0xb8405c80b3047a) (w 0x216c14181e50e7e 0x10ec15982e5092a 0x10aa0f2c155012e 0x13aa01fc03f0a42)) (w 0x1c5414380d316a2 0x10fc49510b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(11,37936372719621),(14,37936842579973),(15,990895282651840645),(16,12349259909),(17,2040039),(18,120960574365829),(19,140203169079348),(20,116561655931021),(21,2287643987311497232388),(22,70126110207819738898407560),(23,1013427027972497541),(24,5111761501465224958596606862622853),(30,21103766337809831973864869245690937385),(31,170159961016947383923131582445086633738284),(32,936845489248239751),(33,14429528199),(34,855785096552267908),(35,118207567437959),(36,13825794191),(37,126457260597391),(38,9334975825542240157836),(44,8449153783441192722449),(45,1260130955041317867268586819819171255475634180),(47,9372026980913873535142),(49,9195020328),(51,110510717607976),(53,8818336380491572224040),(54,923348437818286213),(55,9195003944),(57,1031441426414805140),(58,9731907624),(60,13490004008),(61,7379346223155702169641),(62,508963388110790697),(66,123708816728197),(69,8117414155483207483444),(70,16643711061),(71,963856090553565245),(74,69822218365786768201179268),(75,77077507511629394467561512),(76,69822255308792517060386856),(77,616562146253667680506291388469),(80,8301958181607116439685),(81,37782658542155949037486121),(82,77380661380304522873405481),(86,37480242601799905253564444),(87,123709488275657),(88,968374535534575763),(94,77076031272140709898616880),(100,10000425012),(102,1835164),(103,959379434061930643),(105,10537312308),(107,10000310324),(109,959335447690780732),(110,486444291267928137),(111,981901830580838533),(114,232759024621528839717965176836),(115,51132458672198),(123,69521167556555819269013545),(124,53882311630898),(126,309512213788597724866498904108),(136,132506654728232),(139,9408825884122061283485),(140,77380661434344975730393245),(141,7379260632769260585000),(145,572019281995890729),(146,2271899776763833066040989986439212),(147,30829637780736124196659219),(149,51130982113309),(151,76170443977819527712964661),(152,123709689569425),(156,4612194980716322824252),(159,123709890871453),(163,1139543211977179281),(168,14905424104259827433478),(170,5172608729671089888755034368942120),(171,55616048501530842670792756),(172,95118829191208),(173,118209782022184),(174,90718635196456),(175,77078319172873881481822248),(176,125905155432488),(177,1835152),(178,42207877501359258044382718646785843241),(179,11602063208965356537582268313438129229308526706732),(180,1015895),(184,572019281996005446),(187,463910897015136263),(188,572013781216280623),(189,2089335803179020477182021611143208),(190,136905372737576),(192,594280134343878405331507134517),(193,1499188),(194,127005338427432),(195,140210626096566909089051290334370109489158),(196,127005875298344),(197,8781695141206379520040),(200,860287595594170409),(201,574473698252265853157117050920),(202,72846340749789059206938664),(203,1116994424627699753),(204,563017027187785773),(208,563001636575420442),(211,101716705206312),(212,628942456993733378521336307797),(213,255033179546553311831286497284),(214,128105521225768),(215,6789149491433337847845),(216,76169706035981390422179912),(217,8560081975006121230376),(218,8560118003803140194344),(219,8560118009300832550952),(220,118206627233832),(221,222105577119788),(222,436899746692014148),(223,828757999954927668),(224,4648863265240792809516),(225,2089301140555246309772898112700422),(227,138551150108725),(230,270246217769164845),(231,9445881510103007027400),(232,68727664525357),(233,508963389318815791),(234,27203967239142594794635270),(237,37783101318059662709833774),(238,132506184982568),(240,9445818464106941382829),(241,55528894382125),(242,5172608729671089888753382685319208),(243,2656412220204165152772),(244,76171182140351087094431797),(245,138554371768461),(246,80273543839784),(247,5152326320672601464858069680054278),(248,136901412290614),(250,2292179709581007002943990134120488),(252,30239925592079),(254,1013427027905683604),(255,61026586763311),(256,38387453335714109019439118),(257,97314363261008),(258,77380661434357069687365789),(259,7674773355910401163398),(260,1044962119425335471),(261,72846303856306410151280680),(262,454896551404675113),(263,1744948),(264,860283745827127432),(265,139654687866980),(266,16040190086),(269,572024226576769071),(270,70126147029229946415054908),(271,9408852905709019660316),(273,77380661294669605875671081),(274,279805279438555332391464910852),(275,279253417023905833),(278,71939609023160595293478920),(280,119687788433222472697184272),(281,132503030849576),(282,123616096532843496781291541),(284,132503030603816),(285,1080961229026328617),(291,4686036006255144190012),(292,62129655373872),(293,9150404798165424414773),(294,69827377463343),(295,1148557008301646025),(296,69827176570927),(297,1117010369560412188),(302,846777893941313576),(304,255041944922873346591411200004),(305,1139543211977023645),(306,1148541615004565708),(307,1040457421293019176),(308,563009333559468085),(309,5111761501465224981105808101122088),(312,1139528363938881564),(313,77380144799410672321093833),(318,1148557008704381135),(319,77379554490038381133570129),(320,12416639016),(321,9799016488),(323,12415565864),(324,55615199897253658359308340),(325,16711622696),(326,4686035973815725793288),(327,572025879736991852),(328,26391030718471),(329,1085493418036633764),(330,139103322218702),(331,42374010693632229914014047554029027350),(332,508963386433019940),(333,571990141984759834),(335,307043285033453706992716840965),(340,31133418915284153847439400),(342,572017632124248084),(348,70126220505421030774784055),(351,563012082002665501),(352,1148550411634647175),(353,103915527053364),(354,139100905914525),(355,508967237542346769),(357,37782510923150869070675997),(364,55531041890309),(366,77077581330131986209357958),(368,68723168157716),(369,9445881522747994808535),(370,46733271146501),(377,563005484463398985),(380,37782510918663762252046376),(382,4612140935321771122748),(383,16980295892),(385,1134992871695753236),(386,1085493418036633736),(387,2039908),(388,959377234770149510),(389,1085481872896081960),(390,140204444622888),(391,1148544913002586313),(392,633902378470253124226024702135),(393,8117526771316441645188),(394,64379912089459718198059061),(396,3173222820734921252885),(400,37782363340203724858834988),(402,4685860351023115575332),(403,563005484933021741),(405,136902620250184),(406,9408979020802506023069),(413,123709488226439),(416,1121520016971981000),(418,213859239911468),(419,563000534983155748),(425,1080989263283847221),(426,4612140935321771122741),(427,117110337888392),(428,905324692453433480),(430,7932775561465785278526),(432,563005485268770869),(434,224306412503116),(435,454914145604149284),(436,227806962269929498546589327413),(437,1080984321119551632),(440,20771479574223626224264158461368246276),(441,307038147283241843596432998420),(442,563017030140936269),(443,68727664648261),(445,9187564039927376830671),(447,252558206272996199300352745478),(448,1026935627428962436),(449,9297861642867379445813),(450,8117526714682196795433),(451,1153061707440644297),(452,56630687965263),(453,1135037413527888044),(454,9408924968812025708745),(455,9335083938325132976273),(456,117111747322013),(457,21104029974474172029588672571012210732),(459,495452590437032015),(461,572013781216305193),(463,2072696),(464,222652312633348),(465,138851988951687378464763212895256414945320),(466,110511455912069),(467,140752589652175),(468,959335446885081129),(469,76165905691428238548967464),(470,1035946125218471976),(472,572017632728244265),(473,309519165370229344977742381060),(474,14942313101453748117508),(481,46732935602205),(483,1480759518735630159382039777918980),(484,9408979020801432281245),(485,77380661434351571055337629),(486,125354795368545),(489,348491517900040969106030820321029466202153),(490,1013430876867518609),(492,9408875429215654756552),(493,2292152471272627319398915786317828),(496,2250741493062791380996),(501,1040449723704688772),(502,563012082606972981),(507,2072790),(508,28715161434176124608938005),(511,309517956776590751757066608661),(514,563003285440184340),(520,1035946125218201748),(521,9408924972110761762992),(522,279256165937225769),(523,67625804152854),(524,8560320643241886785589),(527,8191322753158381486225),(531,9408839381171007447110),(533,34156250045217882449068076),(534,15503908999),(535,562979093835259945),(538,1144037465621504206),(539,121508518387858),(541,14362288213),(544,15053106167432971141196),(546,990895282651799685),(547,309513120224685469469543284740),(550,328789163828887559),(552,563017030140657693),(554,1148550411231879313),(556,29017651170518961356374044),(557,9335137996365679403184),(559,1153061708313092311),(561,1148537766176981193),(563,8322211925),(564,77380587521267332777746485),(566,1139543211977056444),(569,101165002956840),(570,139103053660317),(571,309519165997400627436425879556),(577,68725651185684),(580,3542202753600629358668),(581,2515296119950599907164331102814244),(582,4649007398023202455628),(585,9445818456959310553295),(587,463926290647785513),(596,8892362091552159899794),(597,2854838430085333532980427039431685799720427561),(600,139102583701558),(601,255045269948591727323793113092),(604,139104327958615),(606,68725181423645),(611,70126220757660545743331415),(612,172884047701651374452118925784127988138020),(618,77380586962747860722294825),(621,2576138397605417973879515526840364),(622,8191322699277344890918),(623,140202699579596),(625,1278049),(626,1121465034275725353),(627,959379983817744517),(631,123709353992325),(632,38085258954455229361668140),(633,1085494519158989007),(634,1148554809278275741),(635,128108608659496),(636,38388006967750691788636218),(638,132506789404712),(639,4612140932571314167849),(640,2576118576963230112882884507664390),(641,128108608430120),(644,128108474212392),(645,1148554810352017592),(646,9150404798164619010089),(647,132506789158952),(648,1135043460841766965),(650,9150666052579048063017),(651,633902377437118297076432035881),(652,9150666052579047833641),(655,86321730297989),(660,563017579560869933),(661,1876020),(662,37480722248663321169739820),(663,16979255381),(665,153825742628470310993020911241904322060292),(667,698236568946338024480699547666),(669,83021651173429),(670,72544293960510362747117716),(671,1148550411634614491),(672,1144031967324389497),(682,1876092),(683,110621398517234025747955790),(684,6328060360930043507487983795811380627117918050122161998577668),(685,118207835955252),(687,4686022487208381456452),(688,118209849221172),(689,1153054010859249877),(695,563012079385419817),(696,216195324652363781),(699,572025878998401077),(701,9408924968811555643564),(705,222105442885678),(706,85771705983110),(708,9445818464106941358256),(709,3025504733163744821267),(712,562996687296487477),(716,2068959301668795535373010177687591),(718,38388006963242143821783062),(723,572025875844210717),(726,62126568153133),(728,9408974511706595901630),(729,55615199843208263807606836),(730,454910295165779973),(732,9150490384150664740917),(733,959367885767090216),(735,18777414486429685263587256680030216245),(739,30240126902292),(740,968375087236620420),(742,119685870012375052243550249),(743,13429734148748914237484),(744,51682885427219),(745,55615199843201665932361757),(748,571987392802971689),(752,563012082606768164),(753,33854018585813373099032620),(755,47834460495901),(759,3726625148993857298473),(761,118210990374964),(767,8523364136588206456872),(770,8191322751507100000309),(771,38388006891177951707627582),(777,213856219611140),(778,572025875844210733),(779,216055242866692),(780,218254266122244),(781,936857034120347781),(782,213858904293420),(783,4981035277801776291860),(784,3318039),(785,1040432681274490920),(786,563009333827764277),(789,14905541237433698803765),(790,8560194574893215694888),(791,495452587550908438),(792,110621398472192531379150926),(794,3099219652963989602310),(795,3252501),(796,180758288346682495626945642500),(797,2028456387321474250498254615838741),(798,151045309478389147428267900932),(800,2068959300762027352157247196250116),(801,31133049948873632766033936),(802,3320765255823988736044),(803,3350807),(804,1148550411231936713),(805,97315302375479),(807,3318043),(808,3350811),(809,8781695141207252517064),(810,69823015288879),(811,3099219652964123844614),(814,127008023060663),(817,2535581007851886648687804327264297),(818,8560194574342788775976),(819,959377233897767045),(821,563017030140862524),(822,140202833797303),(824,3350823),(825,118210990080135),(827,217707194990636),(828,119989282180510362326441990),(829,222105241501740),(830,224854020571180),(831,140752588628061),(832,216060075294796),(833,17531453724441157293981700),(834,222657145061452),(835,1148550411701772486),(836,8892375595753301155976),(838,69521647351997886754103337),(839,30225470027841188217004036),(841,9740317759665520820228),(843,1153060607929049303),(844,3219781),(845,572019281593229374),(846,1148545463832207567),(847,3318085),(848,1148557008301646014),(849,968375087236620438),(851,1040432681274695830),(852,72846340961486832418758792),(853,3318087),(855,4169324478868675223593),(856,224307217989731),(857,217709342736460),(858,563012079989465129),(859,495452588020785193),(860,3726625148993387438100),(861,98833301684659791205859366),(862,3800470679781909323849),(863,463926289976598566),(864,1148557009174143191),(865,101165606961204),(866,1035946125218472070),(869,3318109),(871,1013431975708008605),(872,25995041347460474903633926),(873,1787975784867209222),(874,1148550411634647206),(875,50583239294995),(876,454900949786730537),(877,138548934582325),(878,18135842856281024290144260),(879,18135842856281025699545094),(881,1085493419378811013),(883,1035942826683719814),(884,13490004065),(885,563000536660934676),(886,32989040254996),(888,69826370822199),(889,14295408774),(890,563012082606874641),(891,563012081533165641),(892,123709353918621),(896,562996686692261908),(902,4612194978517903646793),(904,131951059410985),(907,563009333559468052),(919,132503634845736),(920,508967234589573165),(932,572025879736737840),(933,3959857172),(934,1008924527521357972),(935,309510702373046261654355296300),(936,69826572435503),(937,34088551882759),(938,572025878998343733),(939,46733808017437),(940,9298113876332685008950),(941,1144053407936053374),(942,9372080965826292457557),(943,1139536064413335652),(944,463901001746030614),(945,69822679760934),(946,83018967040070),(947,963886880704634934),(948,127008694264015),(949,1148550411231920335),(950,123709756727446),(951,1144046262788145295),(981,76775202215699644704063548),(992,117110202990646),(999,463922444504809545),(1000,127008022913064),(1002,69827377741886),(1003,14899929220),(1004,572017632325902398),(1005,1040449724912550020),(1006,69825297276990),(1008,1085491219885859022),(1009,2951807851952473432101),(1012,968384431340568725),(1013,34088551882774),(1014,127008022913159),(1015,69827377725500),(1016,1013428127551529110),(1018,139653010940109),(1019,9445818456959444811977),(1020,25389729855899471700000789),(1022,1148557009375387855),(1025,98531217821736868141146180),(1026,968384434159108228),(1027,1031448024156020871),(1030,1153054010859290825),(1031,30240126828564),(1032,572010485164662857),(1034,968375087236694163),(1035,9408668240540501065893),(1036,963872030854643752),(1038,38388006882170751916015677),(1039,1044947826982305928),(1042,9445872508949925167261),(1044,1153060607593250925),(1045,139103657705574),(1049,14429642884),(1050,10134519894),(1051,12282159236),(1052,2515288692007837601090940189351956),(1053,1040445326731427912),(1055,110510986133649),(1056,86321663099012),(1058,68723168157732),(1059,8560329699926614810769),(1060,10537312390),(1061,69827377725493),(1062,454896551270432809),(1065,499943544405434376),(1066,118210990375047),(1067,33854018585810625662386222),(1068,22542538678277),(1069,140202833797267),(1071,32989040255012),(1076,34088551882790),(1078,454917442998018089),(1079,7933005284632152948881),(1080,1040455223410811063),(1082,69827377856604),(1083,69822679785510),(1084,53332018634781),(1085,8855464076159572877366),(1086,77078319244940828349309135),(1087,1179745),(1089,68727664943149),(1090,563017031214342189),(1091,454914145604223049),(1093,67103315764159089451073609),(1094,8191322712472826601513),(1095,8412616117598292582454),(1096,33853944789817235360546820),(1100,309518863323345474196097916981),(1101,68725651431484),(1102,563000536661000252),(1103,454910296977907782),(1104,508962286787174438),(1105,140202431144086),(1107,968384433152475268),(1109,38387896282777701094899756),(1110,30240126844950),(1111,118210990375095),(1112,7674638263315883761806),(1114,563000534983155732),(1116,936835043887792261),(1117,2039932),(1118,46732801359901),(1120,2039892),(1121,963886878959804444),(1122,2039860),(1123,77380144848955216427032752),(1124,1035945576267456614),(1125,572025878663045173),(1126,101165136257033),(1128,14899929271),(1129,14899929142),(1131,125352715100269),(1132,314474553005990655443782287404),(1135,572025878663061559),(1136,118210789040275),(1140,38387490413869084560539692),(1141,56630687752199),(1148,110513267908741),(1160,1153060607928934588),(1163,563009332753956893),(1167,140202833797270),(1168,140202632265839),(1173,56631627399206),(1175,8892371098750475092104),(1177,562996688168853533),(1178,69827377872958),(1179,8892371098750474584199),(1182,9298185943824139460677),(1183,69825297080375),(1186,508960089106317320),(1190,2072676),(1191,69825498669118),(1192,495452590638030889),(1194,37480722248671019093557292),(1195,47832917008403),(1196,53332421550148),(1197,70126220825214540153864254),(1200,140202162643145),(1202,69822679752751),(1204,65893984345899656180539525),(1207,4612194981816908292169),(1208,572025879736918076),(1210,990909029432852621),(1211,8389361723),(1219,1148557009375576286),(1220,1153061708514517214),(1223,68725651152941),(1224,68726255427661),(1225,56631425687559),(1231,59380540940356),(1232,55531578957860),(1234,8523595835),(1236,1071983720276877513),(1237,1148550411634532553),(1239,4501496501875354517541),(1241,563009333827764284),(1242,1769964133459124242),(1243,26391030702085),(1249,1153061708514468047),(1251,33853944789827131569438764),(1253,222105241526313),(1255,1040453574143320214),(1257,118210990366855),(1259,38386863166017186210103340),(1262,463926292258414633),(1263,122060220317767),(1265,8560329699926614810760),(1267,1783495277937418316),(1268,2072628),(1269,563012082606932016),(1272,981902929958609095),(1273,454893802491289620),(1275,14430101654),(1279,8117490733720443977873),(1282,56628540227631),(1286,140202431144134),(1291,33853944789819433645621292),(1294,572025879736934494),(1297,454910296508121096),(1299,8486515702033475092617),(1301,563012082607030325),(1305,1035946125218201734),(1306,508963389319012425),(1310,100063880446006),(1312,828748653166469253),(1318,52232909922324),(1321,9408924968812025708689),(1323,14899929111),(1330,69827176546359),(1331,14899929223),(1332,10067542025),(1333,572025879736934455),(1334,69822679760918),(1335,69822679785494),(1336,81917643235378),(1337,29140413816852),(1340,1139534415481462938),(1342,69823015346224),(1344,62129789542417),(1345,62129789599785),(1346,68726725247029),(1351,8892375602350102446216),(1355,572025879736918069),(1359,123709823778911),(1361,139103254118496),(1363,255032272667680624427061526532),(1364,1144046262788145329),(1368,563003285440069692),(1370,123709689569481),(1372,563017029805056045),(1377,563000534983090213),(1378,563000534513369133),(1383,121504558719036),(1384,1153061708514517182),(1385,572025879535558743),(1388,9298239945237286486057),(1389,38085295888482371839295534),(1394,1153061707440685271),(1395,127008023060627),(1397,140754602934335),(1400,1148557009375518910),(1401,1837521980522930254),(1410,1148557009174143198),(1413,68726725247027),(1415,495452590168531017),(1424,14315123789751604518916),(1426,139652338819167),(1429,62127776063527),(1431,307043285955912527111399260236),(1433,10256777048639016419346),(1434,122060220211335),(1435,1040455223679312073),(1439,38386900045993434027507756),(1443,463924642588205063),(1444,1015860),(1445,508967237542551600),(1447,454892702778335252),(1448,122060220301447),(1449,247606143699950350403966746630),(1457,1918587497101152796676),(1461,1148548761762848940),(1464,120960574890117),(1465,963883583378350217),(1467,454892702644117512),(1470,12349235336),(1471,463904850171043881),(1472,572025879736934462),(1475,463901001410486280),(1477,130857454854183),(1479,7896134315035445354647),(1480,968391030222250120),(1486,224854221955118),(1487,29319882602901320837275694),(1488,1044949476249747601),(1490,572013782222954537),(1494,3800484189480675614761),(1495,3173087706696638316548),(1497,68726725238869),(1500,4612194981816908029993),(1501,69827377856572),(1504,454910297112125460),(1506,68723436593188),(1507,572024229798355023),(1508,563005484866117705),(1511,454917444138770437),(1515,62129655382057),(1516,62126568210473),(1520,68727060545581),(1522,30829748429675369062522886),(1530,67627347927078),(1537,56631426015279),(1539,25994192765705135744663556),(1544,62128782958640),(1557,12839492374438441771036),(1561,68725584339004),(1562,68727664844845),(1569,8389492795),(1582,454892702174257172),(1597,29140078370836),(1600,15053115172981817532478),(1606,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c082806f1069 0x1c10f87010166 0x18c084406f850e 0xa8c12e800f01e6) (w 0x79442d828700de 0x15fa031c09702aa 0x30cc215874f0776 0x135c136406f8dee)) (q (w 0x148c2cb84270afa 0xb3c166806f1106 0x14ac3d2406f85a6 0x232400387a912de) (w 0x1cd40f2815500c6 0x55626b842680c7 0x56a031c0630e6d 0x73a0f2c85b0506))) (q (q (w 0x18c0e7c4950c06 0xfdc3a24063812e 0x14d414a85dc812f 0x29e210fc6030ffa) (w 0x15941b681c90542 0x1b043fe846d043e 0x18c39c421f8d42 0x203a031c737000e)) (q (w 0x744a280150026 0x23e45be88a68027 0xd8420c8778846f 0x464102836c85e3) (w 0x6e208cc5fb0ffa 0x1fa20dcc06300f2 0x80c03540fb81f6 0x81c2fc83b70a86)))) (q (q (q (w 0x2e82035c32f0836 0xdb44b483d1035a 0x1fc026806b141a 0x58c077867300f2) (w 0x38441a87eb059a 0xbe43a280fb0b72 0x8dc12f840f0b6e 0x1d0403181b900f2)) (q (w 0xeaa026c73b09c6 0x138c12f8119081e 0x1cec02681b900c6 0x1ae07081aa809b) (w 0xc4207dc22f058d 0xf241b6849908ca 0x4662fd87fd065a 0x142400780d104d5))) (q (q (w 0x1e438c8181100e 0x57c25e82b303ca 0x1254324885b049e 0x93c17087448303) (w 0x6e61278744835b 0x1d0444281550e61 0x22b416682cf0356 0x16dc2dc80e10fd6)) (q (w 0x3a0aac23d04be 0x1eec339850904d6 0x6e40aa87c307da 0x6b405980b90182) (w 0x216c03c8495049e 0x13424a86490302 0x1ff414a404d80c6 0x60625e871882ab))))) (q (q (q (q (w 0x13621d804d0e6d 0x6ae03c828106b1 0x2a120d6c4a11589 0x13439b41b98a4a) (w 0x18ec0d680e4809b 0xb844228019047a 0x18c14385f2835b 0x5640ca404d809a)) (q (w 0x136026843a80c7 0x2ecc12480fd0b01 0x11bc230846281fb 0x56624a86030fee) (w 0x16dc129808f122d 0x27a43a2851d011f 0x1b0c003852b0f4a 0x10120cac079050e))) (q (q (w 0x8720f2c44b1136 0x1cda101c89d05de 0x1440c9404d809a 0x7d406e4051836a) (w 0xb644a280dd8a66 0x1df43bb8779111e 0xf6c02d41938ee2 0xa7c1e282f5113e)) (q (w 0x1d0409e87350e7a 0x133c02dc87905f2 0x6d639d84f7081e 0xf1417a80dd06a1) (w 0x6d40c940dd8026 0x10642aa419389ee 0x13b419e8214836b 0x6d2024c04909d2)))) (q (q (q (w 0x222a0c9c04d0326 0x64c02d41b5878a 0x134399840f099e 0x119c39c405b8e76) (w 0x13427b84190327 0x3743d241f580b6 0x7d400387850f52 0x16e02d873b0ece)) (q (w 0x13206ec28104f1 0x37202dc05b0fa2 0x13dc27682dd009e 0x16c21d404f8312) (w 0x146c30d84cc80b7 0x15fc2be8703076e 0x6cc2a182171502 0x3760b084f709d2))) (q (q (w 0x2420fac5fd05c5 0xdb41b581a70052 0x214256810b0062 0x12f438c813f01a2) (w 0x216c14180dd02be 0x12543eb81610092 0x1340fa84f70d3a 0xc414b87448063)) (q (w 0x125448f80e103ea 0x2d4a018c04d0976 0xc439a40498ea6 0x1d12018c74100b6) (w 0x7d439e809187da 0x26cc1ff889c81bb 0xb8442282b302bf 0x8f40fa82f50f92)))))) (q (q (q (q (q (w 0x3743c6877d0f7a 0xc602d804d0062 0x4bc0e5868f0091 0x10f40f484cd0052) (w 0xb9453882030172 0x211415982e10282 0x12ec27b85a90e8a 0xf0c461823d009a)) (q (w 0x242014c0310ece 0x1ea401487a507ee 0x19b4014c0070062 0x13c026403180b6) (w 0x14f406888368093 0xf2c2ee828104f2 0x17f4138827d052a 0xfb417a87450eae))) (q (q (w 0x1e143d480490f4a 0x1c01481890062 0xdb2014c04d00b6 0x1e4506830f103e) (w 0xa4018c3330a06 0x6da014c43b009a 0x1e41408665102e 0x1cea024c1890a06)) (q (w 0x16a427e87450832 0x162202dc04d0052 0x17ec22f836d03ba 0x13f42ae87450ffa) (w 0x1d6444e4091809a 0x3762e58777111e 0x1e1c3d882f502bd 0x8f442282e105f2)))) (q (q (q (w 0x1f4406e41418566 0x16c04882b30282 0x26ac207804d0052 0x194a02dc04d0052) (w 0x1c2411c858f07ae 0x1d143d185fb027a 0x13427e855d08ce 0x57e27e84188123)) (q (w 0xb7c141872f0415 0xa0413c827501da 0x57c06e81618312 0x37604882b3009a) (w 0x57c06e80070281 0xa402680910e76 0x124178409180b6 0xacc39d889909fa))) (q (q (w 0x13404883430326 0x12602d80290ae6 0x16e30184951311 0x13401480490876) (w 0x4c1e282248053 0x24601489e88093 0x1cf206ec0291691 0x50614380d302ae)) (q (w 0xf342d9851d0361 0x112c2e582870282 0xbd40de83a28283 0x1e343de82f3110e) (w 0xc4225840f0282 0xa402684cf0a56 0xa4295414181ba 0x1ec4143828882af))))) (q (q (q (q (w 0x374014878702ae 0x13401881410f6a 0x2d244d5811a8063 0x37602680310052) (w 0x6da08dc4fd0d0d 0x50627e8233030a 0x57400781150ab5 0x18c0a081bf0392)) (q (w 0xc5c19e8a2300aa 0xa1c2e987210236 0x1ec44f487b709fa 0xa4018878702ae) (w 0xc44d580dd009a 0x1c3d44031809a 0x37617f874480c7 0x11ca018c0310875))) (q (q (w 0x125414387d701ae 0xa2208ac0310052 0x6543c2411b9032 0x55c3d280290236) (w 0x45404887450f52 0x4cc0474091800e 0xf7c2c3851b000e 0x7ac150829d0c06)) (q (w 0x161c397838b15a2 0xdb41ef858903c2 0x27a43a2852b10fa 0x13f429f860300b6) (w 0xa402680910aba 0x18ca014c7370062 0x6406287f9068a 0x19e2018c14f024e)))) (q (q (q (w 0x151c5ce867715e6 0x2d2c1e2817700fa 0x16b439f82a50456 0x150c2fc82cd17b2) (w 0x31ea026c22b1696 0x1f64aa86b30da6 0x11245d681770a8e 0x11e4253873f087e)) (q (w 0xf145a58581009a 0x1d0439a85cb0456 0x58a026c0290e76 0xb2047c0f5083e) (w 0x3fc437838f0a2a 0xdb43a6887f115e 0x228c38a808f0936 0xa443c873301ea))) (q (q (w 0x13639d804d0b6e 0x151c21f844900f9 0x2d2c0bb8581017a 0x1f611583c5175a) (w 0x136297804d0e71 0x1d145dc84190e79 0x2cc41f408f8e7e 0x112c24180f510fe)) (q (w 0x1464048c7450e66 0x2f63a085b7011e 0x1ad43d38c030381 0x164c2e08063000e) (w 0xacc1a385d70286 0x177c05e87450896 0x13639d804d0052 0x1cd45bf82cd00f9))))))) (q (q (q (q (q (q (w 0x13c2031c5cb0e7e 0x8da03ec52d06be 0x1cfc38a8b8700aa 0xf0c2db825f032e) (w 0x2f6014822b009a 0xbfc014804d00c6 0x1462031c73b0e82 0x18c2db808f017a)) (q (w 0x25dc01f408f8052 0x10bc6198269140a 0x1d143d3844b0566 0x13411e8007011e) (w 0x226201fc0630052 0x9a4167889d024a 0x2dfc22582b3085e 0x1f0c3e48497140a))) (q (q (w 0xa4026823d007e 0x23345c3403f80c6 0x1d8411582e101c2 0xfc3d987b50f6e) (w 0x13412f819700c6 0x1cd201fc0290b6e 0x13623c87450e1a 0x234a031c0b90dad)) (q (w 0x2f601f808f892a 0x125405e8a570ec1 0x10ec39f8029007e 0x150c5a5873a807f) (w 0x8ac5ec82cd0bf2 0x2cc35c873c817b 0x1092062c1350b52 0x20406284750672)))) (q (q (q (w 0x2dac38a813d0dfe 0x3d401f8b4b0a86 0xac415180290456 0xa439980bd0e76) (w 0x1ccc07a89cf0e6a 0xb144144115807e 0x150c2b485ed0afa 0xb1442489fe8237)) (q (w 0xb3413d818d031e 0x312092cbd910fe 0x21e438a887f0106 0x197439a40c58e76) (w 0x11d409282a3018a 0xfc39d88790e2a 0xdb439980f50052 0x1d1408a849b0932))) (q (q (w 0x1ad43088aea822b 0x49e2db81258b96 0x1b72048c0910099 0x24439d41418da6) (w 0xa408a81270b96 0x1abc03e8bd68123 0xf145a582af054a 0x133c2ef81b5017a)) (q (w 0xa41158091007e 0x1f601f89cf0e6a 0x11d416284450dfd 0x150c2b3856901f6) (w 0x1fac38a82cd0bf2 0xfc03e80e11066 0x1cec3a280910786 0x1f601485b7024a))))) (q (q (q (q (w 0x95416781430a59 0x2f5c1518bd9109a 0x8f41e280c50d5e 0x2e431e40bd86de) (w 0x83416c88a103c6 0x1cd2062c23d13e6 0x11d408d80bd1352 0xfc3a287150e7a)) (q (w 0x126c1b683c30456 0x2f601480c50932 0x31405e8aa30f6d 0xc0455840bd8052) (w 0x6ec31c869f0e76 0xacc35a80b90182 0x31405e82e1085e 0x126c24c836d06de))) (q (q (w 0x8f4014822b00fa 0x10043f1407d8122 0x1704335409184aa 0x1f43a040bd8556) (w 0x21425e871480fb 0x21c407a88a306da 0xb4c1e38734810b 0x105447c80b9059e)) (q (w 0xacc2b787150dda 0x65c39984bd0456 0x1f5c0088745010a 0x125401f85b703ea) (w 0x10ec3a0802900fa 0xca203ecb49007f 0x74c25980390d76 0x12dc4ee892b0296)))) (q (q (q (w 0xa645c38175028a 0x216115873f0e7a 0x2482062c1830e65 0x5d4137862f059a) (w 0x4565b1840481f7 0x137413780150072 0xa640ba8b870446 0x4ec11587330e7e)) (q (w 0x3f201cc18315d6 0x2e1c2a4801508ee 0x2f8411586b70532 0x16dc308803881fb) (w 0xa401f807d0b96 0x34c33982068073 0x138c04183dd00ee 0x126c26f804d02c6))) (q (q (w 0x1f42e5803f0072 0x102c2bc86628073 0x1de1e2844b0e2e 0x68c137803516c5) (w 0x12340b68a4d10b2 0x129c1ce84f10a42 0x8ac2258a8317ae 0x10141f880768237)) (q (w 0xa445b14077877a 0x46c03b89b70766 0x4ec4bb8aeb17c2 0x112c20785df0456) (w 0xfc2db8611018a 0x133c03e85cb0052 0x1b43ed411b8072 0x58c02683330ce6)))))) (q (q (q (q (q (w 0x172c25380770166 0x46c26f84790896 0xe603e80290072 0x1365ec82a701f9) (w 0x17e201cc0390e75 0x4fc21b85670542 0x2424a808b025a 0x8442fc406d80fe)) (q (w 0x1fc03682c30ad2 0x35c42d849500d2 0x2cdc187836c80d3 0x1de047803880db) (w 0xc3c03880a106d9 0x1f63eb8333166e 0x8ac02682e700dd 0x1044070873f0e6a))) (q (q (w 0x27a43a2802900ee 0xe424a803f01a6 0x16602c873c809b 0x1cd403486ff0dea) (w 0x27a43a28029009a 0xfc0698b51001e 0x13601c885b092a 0xd0c207852b0109)) (q (w 0x134367806d00d3 0xe403b84950052 0x1614286404d807e 0x24336885b0b6e) (w 0xecc05b863880db 0x115c15b82bf0e02 0x1b407087150e6a 0x1f5c11580110e8a)))) (q (q (q (w 0xa403b89e9009a 0x4601f8039092a 0xa4008807d00d1 0x1dc01c8495007e) (w 0xe652b80fa8023 0x4621d80110e81 0xfe12283f30b3d 0x112008c0110e6d)) (q (w 0x15c40d140218042 0x2d3c2248300808b 0xfcc0318241080e 0x1c52001c0030172) (w 0x1ce43a287330232 0x4439d813b009b 0x184a036c46700d3 0x70437081f7089a))) (q (q (w 0x9a40a185cf1122 0x100c1a383610b22 0x22d406080b91136 0x1cd2037c2b30896) (w 0x9a203bc163107e 0x1ba03ecac51122 0xa400885730bbe 0xc9a037c73b00da)) (q (w 0x1bc062407f856a 0x19dc173814080df 0x5d401a819f0286 0xb4c1678b870ec2) (w 0x2bc43a24085991a 0x4401480850e7e 0x2165a4806f059a 0x10bc045c379142d))))) (q (q (q (q (w 0x8f41b082691562 0xd14590408f8566 0x28415a8ac28143 0x2e1c0ba819f002a) (w 0x2ac42e785da8143 0x1b8417380b78896 0x1b5439e40fb868a 0x75c0cf816b0e7e)) (q (w 0x28407d82b50bb6 0xb4c042808f0896 0x442b9806f059e 0x2f3c2ac40a18052) (w 0x277425b892b0d7e 0x1a4a07dc17512a2 0x130c06181a5000a 0x2ac42ed89b70276))) (q (q (w 0x18cc313844b0dd6 0x1fc051834505ce 0x214047844b0142 0x15cc03782cf05a6) (w 0x102a002c0290022 0x9b200bc017136e 0x2ac2037c245013a 0x285a00dc1e50036)) (q (w 0x1fe2eb85d508a6 0x17d2002c0050e75 0xb340088603092a 0x312002c43b000a) (w 0xbb403480858566 0x1cfa034c007000a 0x1d1457889e916fe 0x28601480050022)))) (q (q (q (w 0x5d401a84dd0229 0x3f62258017170e 0x45639e80a30e69 0xac07e85b10e7d) (w 0xacc2e5844b002e 0xa417680a1056e 0x1ada08dc069000a 0x16c43d941259242)) (q (w 0x2842e5811b024a 0x46e03480050052 0x2c2c0b6806f1665 0x271c32286470e2e) (w 0x68405183b906ca 0x4b4070810d00ee 0x129c06980830056 0x1c22584e3002e))) (q (q (w 0xbb415382b30546 0x1cec037c36f02c6 0x11e424d849906da 0x442b980a10236) (w 0x1a60348029000a 0x21a405e80630d05 0x46427140778896 0x4439d87450e66)) (q (w 0x21604282ec8143 0x282086c05703a9 0x1cfa042c005010a 0x261c4c485430d6e) (w 0x28600885fb0052 0x1264271882506d9 0x442fd87fd0142 0x1b5416081908143)))))))) (q (q (q (q (q (q (q (w 0x1cfc4e781150233 0x4ec12f801101fa 0xa8c05087450566 0x384002802905da) (w 0x1264037836c81fb 0xac07e84790936 0x2843a2844b002e 0xa8c03480110ae6)) (q (w 0x214002802905da 0x2942fd87b6802f 0x1ce400b873a80d3 0x2843994017800e) (w 0x1a40c187450e72 0xbb415182b5055e 0x1c00280110052 0x11543894005802e))) (q (q (w 0x180c1c381ce802f 0x1ce4002801100b6 0x4643bc4005800e 0x21642d84a880df) (w 0x2f4134808b1561 0x16a43bf808b8566 0x28625d85730eee 0x29607a886f1741)) (q (w 0x1c03488790099 0xd32026c0110052 0xdf44e3819d0636 0x310c4bb8591178a) (w 0x1a61598c330442 0x1fc0a08593168d 0x88410c80690cee 0x292034c2b305ca)))) (q (q (q (w 0x1a43c3850507ce 0x22c3d9870b0e42 0x8a425d8573097a 0x28402682210432) (w 0x1411082190022 0x12ec51e404d8052 0x2da045c04d004e 0x25dc30e86e105d6)) (q (w 0x9c3bb40a18896 0x884026808b0142 0x442b980290432 0x122a026c4bb000a) (w 0x1b642cd823f05f6 0x312045c149109a 0x88410c80a106c2 0x2de200825a814b))) (q (q (w 0xacc346814909fe 0x2943bb80270f62 0x442b9802900da 0x22a026c04d000a) (w 0x1d7c4f4821905d6 0x15cc00287450b52 0x9a062c0290022 0x88406280a106c2)) (q (w 0x1343b387a30432 0x442b98029000e 0x125c39e404d800a 0x2d24062c0290e7e) (w 0x23a07ec04d0aaa 0x323405e807703e6 0x1cfa03bc44b131e 0x2844c880a301f6))))) (q (q (q (q (w 0x1dc225898f0432 0xa40088573000a 0x13407e873b0bbe 0x27a41668226809b) (w 0x14008874515e2 0x136014806d009a 0x442b980a50051 0xaa036c04d000a)) (q (w 0x79400d80c3013a 0x18dc174813b05d6 0x263c10c89770cee 0xa403680770896) (w 0x13400280110ae6 0x13fc05b86d88037 0x1cea015c2b30292 0xf9c423401b8036))) (q (q (w 0x294c389404d89f6 0xe0a036c4950b52 0x1b421e8155027e 0x180c10b85b707a6) (w 0x15ec00280290452 0x44042801b0022 0x9c51e873d0036 0x6c008805b147a)) (q (w 0x16c2aa87a480b7 0x2eb43c7405b800e 0x87c39587c502b2 0x15cc04582a30562) (w 0xa40088b490432 0x1b600d805b000a 0x1e3c3bf84ab0305 0x157429f84130d82)))) (q (q (q (w 0x180c10b849500da 0x1401480110036 0x27a202dc09700b6 0x1b602d85a9018a) (w 0x1b43e282e90a2d 0x16c0088603000a 0x5a02dc0290036 0x8a402d855d0d82)) (q (w 0x4400d80050052 0x5643b84017812e 0x15cc3bd818100d2 0x6c00b80050022) (w 0x1154382405b8052 0x1c3a036c01b0022 0x15cc036806908aa 0x6c00282290022))) (q (q (w 0x231a034c0170052 0x1a40ac87230a62 0x85c25e805b0af6 0x5c0088603000a) (w 0x1154381405b8036 0x16c013c02700d3 0xa400282290022 0xac013405b8036)) (q (w 0xa411480170022 0x9e02d801b000a 0x15742fb88d100dd 0x1a202dc4950c06) (w 0x5c02d802b0306 0x6c00280290452 0x1c3a00bc0270022 0xa400884550072)))))) (q (q (q (q (q (w 0x5c0028229092a 0x180c4c480290036 0x10ec00d84950022 0x16ac30840058e6e) (w 0xb343f540118b6e 0x16ac002401781c2 0x4600880048037 0x5e2fa80170841)) (q (w 0xc5405980730e79 0x1d1415982e109c6 0x5c26f801b0e82 0x211200bc73b000a) (w 0x4400b40278ff2 0x46002820f0e66 0xb8200bc2b301b5 0x10c0844027804e))) (q (q (w 0x42014c28101ea 0x2e444024039875a 0x3d403c86670846 0x1400880390502) (w 0x138c45c887e8023 0x12c37380ef001e 0x1cec20e842114ce 0x1df406d87c08073)) (q (w 0x1fac16685f88097 0x247c07082b30096 0x1d14002841d075e 0x234420e83af160a) (w 0x83c002404b87b2 0x12e008804b00b7 0x12c00280af0021 0x1fac16685b08097)))) (q (q (q (w 0x12c21080e10e66 0x18943bc40698036 0x1d02036c77f10f6 0x85c25683b70afe) (w 0x17e42a184e10366 0x1fac45682cd02d6 0x117420682ef00da 0x3642d7802f06da)) (q (w 0x16ac3eb828309de 0x12c3b4841d10b6 0x14034891f01c2 0x27c2017c05b11a2) (w 0x139c08b8805019e 0xe420e80cd12c2 0xaf42284039800a 0x3845c588ac8097))) (q (q (w 0x13f42ae87330842 0x141078039005e 0x180c2b1403991a2 0xbe002802f0072) (w 0x1cf200dc01b0e89 0xbc01cc5af0752 0x14107801b000a 0x92c06f8832805f)) (q (w 0x4f405986ff0e2a 0x126c2db813b05c2 0x1cec002802f0932 0x6c01784950e66) (w 0x16ec40a83ea80b7 0x4414080f50312 0x16c0178495000a 0x1a60b086c48023))))) (q (q (q (q (w 0xd0c034802900b5 0x14107801100b6 0x16e2d587448023 0x6a034c5af0e79) (w 0x83c00280110072 0x16ac3db4011800a 0x1e4344401b8566 0xe4439a406d8a1e)) (q (w 0x12641b6800509c6 0x46008802f0936 0x4401784950e75 0xa0407a81008023) (w 0x1be16a8368805f 0xba039c0110e8d 0xa0403a8a411082 0x7fc1bf86ec80ef))) (q (q (w 0xec2f583190386 0x29b4192887705aa 0x1da01dc9a5047a 0x1bfc39980f50052) (w 0x4f420784a10076 0x1dc059861e8053 0x1ccc03a80f5005e 0x4f4207806f0dfe)) (q (w 0xa603980291022 0xbe16d81ff0bd5 0x18fc205801d0c2d 0x8f43a98b330632) (w 0xa439a401d80c6 0x1ac426088028053 0x19c42cf82590d56 0x5fc054809d0cde)))) (q (q (q (w 0x171437885450092 0x1cda01dcb2b047a 0x48a014c4e30052 0xa43a0873f078a) (w 0x8b2024c0730e6a 0x19e42a180570456 0x16fc23e89e7165e 0x12ec2678811094e)) (q (w 0x8d441c4077878a 0x1dc579843f0892 0x12ec56c8bd70a96 0xa42d488cb078a) (w 0x1d040398049081e 0x157c57940498e6a 0x21b41b382350b26 0x1cf203bc1490d72))) (q (q (w 0x442db860f09aa 0x2160148049093e 0x232c3df893d00ed 0x1cc01483c5010a) (w 0x76426440778092 0x268426589590db2 0xd540a482f506ce 0x1cc01480770f7a)) (q (w 0x1a6400140778092 0xdc02e81e70c52 0x8ac450813d034a 0x1e343c482d90292) (w 0xe014804900ee 0x23a4579823518f5 0xde224843f0a9e 0xb9c2cb809117e9))))))) (q (q (q (q (q (q (w 0xdc2f585e5055a 0xde25089a5094a 0x1261a5810d069d 0x128c02483170839) (w 0x2044031847908fa 0x272c0bb867880bb 0x193203bc6850d66 0xba408781770cf2)) (q (w 0xfc42e1894f0866 0x269425383bf00ee 0xdc031881100ba 0x75407580aa80bb) (w 0x19140fd8597089a 0xab42ab86311006 0x272c352811318f6 0x194432382350dde))) (q (q (w 0x10fc57986850d02 0x128425289a50892 0x3ac089858a80ef 0x15c310864f0c32) (w 0x19ec33b82f707fa 0xe642a9834b069e 0x1732042cc7b055a 0x165c16b82e70da6)) (q (w 0xd2c2af8c81063a 0x1dc0428401046a 0x112425089a5094a 0x277c0244077887e) (w 0x3d423c847d0946 0x6940a189d68093 0x19e4226805702de 0x269434286b31396)))) (q (q (q (w 0xd240a181a480af 0x253c4ac88ab05d2 0x129c1df80570b86 0x1dc03188110092) (w 0x15cc207802900ba 0x1ccc039811f0006 0x21e438a40038e6a 0xf1a001c0030093)) (q (w 0x217c16780b90286 0x17741518bd90dda 0x8ac2c086af0a36 0x32343e587cd078a) (w 0x16dc307844b087a 0x12941a74057893e 0x10540cd8b9d1902 0xb5443b84a1064a))) (q (q (w 0x4420780570bb2 0x129442940578892 0xdc2f5819b10ae 0xb5443b84a1064a) (w 0x15c2b980730bb2 0x10fc0018029081e 0x204403740378892 0xc01b840f00e6)) (q (w 0x27cc1da8406806f 0x105418c87dd0b06 0x176464682d50942 0x443c8840f0892) (w 0x10543a983e080af 0x18c02ec5d905aa 0x3234008879100ae 0xe0148003006e))))) (q (q (q (q (w 0x1d0c2d2844b0e6d 0x1a8a01bc39f0e8a 0xd0202bc0f5050a 0x12d43f0860b04e6) (w 0x2b92031c37b0c16 0x14ec1ae406f8c02 0x3407b407785aa 0x1e411b400d8046)) (q (w 0x22e01b873a810b 0x1cca047c43d00c5 0x1cfc3a0809194d6 0x10f403180570046) (w 0x15c037874680af 0x22c2d08745087a 0x18e1cd871880af 0x1c84045c4571175))) (q (q (w 0x82047c08f012f 0x3d414282cd001a 0x115c39380631702 0x3604785a10e8a) (w 0x8c006808b0e49 0x34045872c801b 0x3621e809700de 0x12dc50e8a350911)) (q (w 0x1cb439387230136 0x115c22184530e4a 0x168c2d087450db6 0x25c037800d02fa) (w 0x103c01180571182 0x363a18037087a 0x802010c75d0f41 0xde16d81f91656)))) (q (q (q (w 0x15e3f8876d06d9 0x301a031c0cb0505 0x1be11e80b50176 0xc14149807102c9) (w 0x31c141408b8a0a 0x1d12047c109020a 0x1cf204bc5a11096 0xd4c45d409d9456)) (q (w 0x28600687430b46 0x1d1a051c2b309fd 0x28c3a24097812e 0xc342d185a10e7a) (w 0x343a180a1012e 0x62427b84e8801b 0x286235838c812f 0x188a04cc2810131))) (q (q (w 0xd8403e40a38502 0x120c06082b3113a 0xa041ab407d8896 0x32c0768104814b) (w 0xb345ec40a98506 0x22c402080888157 0x4bc0e381df0102 0x2ac13d4081826a)) (q (w 0x16942f387368113 0x2ae00687390e86 0x1d0a04dc09b0655 0x3439c40b78b4a) (w 0x2ae05587148173 0x2ee02d800d01b9 0x27205bc0b70e6d 0x1d0c05d844b0b46)))))) (q (q (q (q (q (w 0x2763a0873b016e 0x1eea03ec23d00f9 0x8c3c585a30272 0x1d9404740bd8566) (w 0x2f418f83ef0516 0x2ac05d80b9016e 0x2743a1809b0e86 0xb82047c0bb0566)) (q (w 0x1e43bd810b0166 0x24401181ab0516 0x13d43a340238356 0x2ac3a1808f0046) (w 0x1d0a011c0bb013a 0x1d0405d802309ca 0x23e12686de8047 0x8f412b863510bd))) (q (q (w 0x26e0be873a8123 0xbf404ec3070e85 0x3439c84670566 0x8c3a1809b016e) (w 0x12d41d387e08137 0x182c25784910c16 0x272055c9c3027e 0x119c04d82b30bde)) (q (w 0x26e0068739016e 0x84a04ec50b0655 0x112c15987430fde 0x2dc006873908ce) (w 0x27414281f08173 0x15cc3a180b900fa 0x119c011873b0136 0xd8405b800d0e72)))) (q (q (q (w 0x1ce405b84670e76 0x26c39a407d801a 0xacc567880c8137 0x3439c80b708ce) (w 0x8c03e860b0136 0x2aa04dc7470e86 0x24cc38a409d8c16 0xfbc03e809b013a)) (q (w 0x8c3a180b708ce 0xda006c00d0e72 0x1f12011c23d03fe 0x16545e040379056) (w 0x170c1e0848880fb 0x944011802f1822 0x10c44da402f92ca 0x19a43768121013e))) (q (q (w 0x5fc152829b134a 0x16b43a9802f17ca 0xbe11e876305aa 0x343ca80290f25) (w 0x1f3400887ac8137 0x27e0c484c6813b 0x2ae00680030f31 0x2de15d85271775)) (q (w 0x1ee205cc0730e71 0x1dfa05dc7a30022 0xb5418c40bd8962 0xabc0e68a7c8183) (w 0x16f459f81668187 0x1d4c0608656818b 0x29bc2d382e110be 0x111a060c2b305aa))))) (q (q (q (q (w 0x39c2c985950d7a 0x38c5628199029a 0x8f447585c710be 0x8c2065c2bb063e) (w 0xbb40488619026e 0x64553826112ae 0x23ac50282e1108a 0xacc0068007047a)) (q (w 0x32c20b81988123 0x312065c31f047a 0x1fbc12682d106fa 0x21a2062c2471776) (w 0x26bc12a40cd8c82 0xb542cc8876819f 0x37655a89e281b3 0x37e3d480110f95))) (q (q (w 0x38e3cb82670ee5 0x18140b5847912b5 0x1e0a073c2d510ee 0xe5a075c78508ce) (w 0x299426d85eb0b26 0x143d040ed85aa 0x3ee227844081ef 0x99207ec5291571)) (q (w 0x11ac3a380a10ed6 0x2863a0871503fa 0xdb2047c2b3011d 0x11c4162849308da) (w 0x39a080c6090d2e 0x3b2085c5030666 0x24dc184410d8186 0x19e2878067151e)))) (q (q (q (w 0x20dc07886e3067d 0x1cec3d480f18146 0x25c13387d1075e 0x1455481b6821f) (w 0xebc3c285af00f2 0x62404b82670fa2 0x1eb2089c281001a 0xf7c54f411587ee)) (q (w 0x4fc2a1836d0bd6 0x38439584e90eda 0x21dc53788bd02d6 0x1dfc3cf82d5047a) (w 0x13cc2d785a9013a 0x150c378409d801a 0x1d4c0b581ef09d2 0x45e16a80c310ee))) (q (q (w 0x4404e80df0efa 0xf3c1ad409d801a 0x1dbc02940df9076 0x31c00783370316) (w 0x5ac07083a50b72 0x342db887714de 0x21f4329405380f2 0x1e435441198aba)) (q (w 0x1d54399411b89fa 0x40438c411f8fa2 0x1dcc17a87570222 0x46c3b887790efe) (w 0x1bc53941018fa2 0x1be16a8753047a 0x11b422d82a30c95 0x288c4248a688223))))))))) (q (q (q (q (q (q (q (w 0x1e3c3df879f0e56 0x1db41b6806f0222 0x38418b8339067a 0x16c0808a6f01ce) (w 0x39e08d84fd023e 0x39c080c0730019 0x1e428180dc81cf 0x1ce4073874081bb)) (q (w 0x14a073c73b0e7e 0x2a5c08a405381be 0x16ac3d640df8f4a 0x143d280170223) (w 0x39c00680df0f5e 0xacc4b8873c81bf 0x37659b80dc822b 0x1cfc090c7d10e65))) (q (q (w 0xbc39a412381be 0x39c39f80dd0246 0x37606f810101be 0x1ddc017810b0f0d) (w 0x1ecc06f80e70fa2 0x37600680dd0176 0x13dc087811f0139 0x1cfc3a3873901ba)) (q (w 0x27600687390022 0x15ac1a18b8f0d4d 0x25c133811300be 0x37e27b82810312) (w 0x177c1a1807900a5 0x14c017878480a7 0x1dd427b806f0e3e 0x15cc3d385df01be)))) (q (q (q (w 0x12017c0dd013a 0x3401787af0b5e 0x45c090402f81ba 0x37427b800d0022) (w 0x1cfc017809d0ae6 0xbe39d802f0202 0x2c39988370145 0x62413a400b80ce)) (q (w 0x2dc06240538502 0xb3402987790ee2 0x1cec159800b0aee 0x1d042d58745005e) (w 0x3401780070e6e 0x14e3aa81688017 0x1d12005c00b005e 0x19e00585ab022a))) (q (q (w 0x1e5c0178a9702d1 0xbc003800b00ce 0x5843a3400b801a 0xdb429f874680cf) (w 0x1e4497806d0662 0x1b6006800701ee 0x13f403681190e8d 0x2c07b85ab081e)) (q (w 0x34017873b000e 0x1bd439a406d8e82 0x27637f87450e7a 0x28e05980d50605) (w 0x1b439e80170e89 0x1c00580f70b56 0x16bc005c02f001a 0x2dcc10481b6802f))))) (q (q (q (q (w 0x25c133805f075e 0x13c27b82810312 0x4140318108809f 0x25c1d780f080bf) (w 0x13c554862c80c7 0x62404b83af00c6 0x12ec3b380e30502 0x18e006800509ee)) (q (w 0x18c00280530f41 0x34003800b002e 0x1cfc017840f0e76 0x3d42ff81068017) (w 0x10b437987330502 0x19c02740178e72 0x13e00b840f0e66 0x13dc027809f0e65))) (q (q (w 0x13e00b84cf0016 0x178403a81af13d5 0x1d0404e82b3078a 0x6243a287350e7a) (w 0x2c399828100ce 0x14e02785ab099e 0xacc05b8a970189 0x2643bc8771017a)) (q (w 0x103c02780530902 0x5e00b84cf0016 0x5c03c80a50e65 0xc416581ac802f) (w 0x2c42282cb05c2 0x16ac027c7450063 0x2e400b83fb099e 0x195c12b4053801a)))) (q (q (q (w 0x1084592406384aa 0x3640fd85eb08f2 0x1d8c3a98063054a 0x1fac070813b0186) (w 0x8f41fd84cf0016 0x14c00b82d50bbe 0x95400c80e4802f 0x6a2029c23d04ae)) (q (w 0x1e441f78419110e 0x127c46f87a10042 0x172c006825f000a 0x5c267800b0e72) (w 0x86c03e87a480cf 0x1b443a580d90b52 0x30c15c87530136 0x1d14075875b05aa))) (q (q (w 0x127c00284fd00ce 0x3400b84cf0016 0x13dc01087aa80db 0x172c03387550566) (w 0x5c267800b000a 0x1d440664021801a 0x12e424089570026 0x1912009c2d50016)) (q (w 0x1a6c01d84490046 0x26c3d4801d078a 0x1d8c3a9894f0026 0x1d6c16a80c314de) (w 0x1b4010874501d6 0x2c24f823d000a 0x4e0068017099e 0x1d5400680050a81)))))) (q (q (q (q (q (w 0x3640fd87d88043 0x1e4c18c801d0e96 0xb5406187630572 0x140c01087450eb6) (w 0x14267800b0026 0x4e006823d002e 0xa2010c00d00e6 0x2c00b80130216)) (q (w 0x4e010800d099e 0x4c04c88cb0ee5 0x133c0058481002e 0x5c00287468043) (w 0x843a24023801a 0x5c17f87390046 0xa432e87328043 0x2c00b80130042))) (q (q (w 0x6e2009c00d099e 0x11ec33e868501f6 0x14c16781bb08fe 0x6b40f182b3004e) (w 0xc4165823d140a 0x128c154401787f6 0xf141df8ada8043 0x4f41fa86430712)) (q (w 0x281401087cf161e 0x4c00b80370f1e 0x18ea010c5ab047a 0x24418a83710252) (w 0x8f450283fb0196 0x211417080190566 0x16ac3a2800b0e6a 0x1cf2005c7390042)))) (q (q (q (w 0x862d780a101b6 0x16e407e897700d5 0x2d412f85b70256 0x84159800d0dda) (w 0x28c376885f0032 0xfec2d5804f0566 0x1d1400580170e76 0xd5a005c7390b56)) (q (w 0x1ccc00bc2810152 0x5c3ba400b8016 0x121409584588033 0x1fbc3ea837d090e) (w 0xfec16a82b31776 0x207432785368043 0x24fc3158bc711b2 0x13c30a85d100a6))) (q (q (w 0x12042de85e915a6 0x2dc46c87ee8047 0x1dec3e082b3134a 0x12c56983750046) (w 0x16ac1fd80130902 0x1ccc00580210b7a 0xfe200bc01700b6 0x24d429280cf073a)) (q (w 0x1e945dd86ed0faa 0xfec11e82d50b5e 0x2c00c82b30b7a 0x2e00b8111002e) (w 0x3400bc0070e6d 0x1cc005c7390016 0x3043994019801a 0x2c20780190043))))) (q (q (q (q (w 0x103c010401980b6 0x2e7c37640218016 0x153c39b8319003a 0xa41a18179021a) (w 0x2c16a840f047a 0x4c00c873f001a 0x2c20780b90e66 0x31c4024023801a)) (q (w 0xf942dc83a50616 0x342db872b0f92 0x98c3cd40278016 0x1a5c23440318e3a) (w 0xde031879b0c12 0x1e52013c0270f6d 0x1dc01b40318062 0x267a01bc23d0f2a))) (q (q (w 0x191417d840906fa 0xe841f9803f0b86 0x1d2c0bd85830b6a 0x134c01380310dda) (w 0x3b403b80b30a9e 0x642db83430b72 0x8f40bc88770186 0x38416a8753005e)) (q (w 0x34037802314de 0x61a013c00b081e 0x103c3cf878f0632 0xdca018c00b0ea6) (w 0xfc2e1801d1856 0x5441d086cb07e6 0xc640bd84b70b6a 0x1d4c0138031006e)))) (q (q (q (w 0xb540378a6f02f2 0x8c0178019047a 0x2e4399800b081e 0x84005840f001a) (w 0x34005840f0172 0x7603c815a8033 0xa2010c00b0032 0x3d4140800d00be)) (q (w 0x289a011c00b0032 0x2c00c80f50026 0x8c39d401382b6 0x2c00c80130042) (w 0x65c084400b8042 0x4e005800d0b6e 0x2e400cca6f0e65 0x103c009802181c2))) (q (q (w 0x4e39d86e9001a 0x1dca00cc0e10031 0x2c05580030736 0x16ac3e24023801a) (w 0x103c005839b0182 0x412011c0230e66 0x65c00c842d0de6 0x8c006800b0b6e)) (q (w 0xc39b40198026 0x4c00680190007 0x4e006840f0172 0x101c61580f90159) (w 0x27cc1f986d70d62 0x1b3464686d300ba 0x6c5ce86770f2a 0x1bc0b98415054a))))))) (q (q (q (q (q (q (w 0x17641cd82d50182 0x2ec11e80c310ee 0x34005840f0eee 0x2c440240138026) (w 0x127421a843916e2 0x444e986f311a2 0x3d44fb8423001a 0x138c06a83128033)) (q (w 0x3400887f5086a 0x3d44fb8a330012 0x40a004c01911a2 0x1fd421a8313004a) (w 0x6400487ed0de6 0x27dc468800d0022 0x40a004c01301ea 0x10e4058800f00e2))) (q (q (w 0x4446889f7093a 0x4c339800d01ea 0x1fa402487368033 0x2400980f50032) (w 0x1cec00680090006 0x2c10c86548007 0xc843a4807e8013 0xdf430382d105d2)) (q (w 0xac6198bbb0fde 0x4e004800b0b7a 0x2c63d80090dbd 0x65c01081048013) (w 0x34207800b0b6e 0xe04040807a8033 0x10c4fb8975004a 0x16bc23586f90b56)))) (q (q (q (w 0x6e081800b015e 0x861ea89ff06d9 0x7c010804700f5 0x22c288401f88e2) (w 0x2c00685b70c1a 0x1cfc0b887408047 0x2b9c18b802304c6 0x3c25a847911c2)) (q (w 0xe9455a86cf08de 0x1db4008805700ca 0x3d400d800d0206 0x1d12008c0030032) (w 0x2c151801f0566 0x7e07a81030eda 0x1cdc3a2828d0025 0x7c02a840f093e))) (q (q (w 0x40c00d80110016 0x4e001801901ea 0x8a400dcb771299 0x25404440238016) (w 0x3c16487410162 0x10440308021028e 0x11c401186ff0a3e 0x1db4008801f0026)) (q (w 0x6407a810300aa 0x46080800b0006 0x16dc42a89d3032d 0x4e007800d0016) (w 0x244430487110035 0x2cd4247836d0e8a 0x65c084805500c2 0xa8c079833b0b6e))))) (q (q (q (q (w 0x3c019808f0012 0x344006800b18f6 0xc00880b3018e 0x1d0435c80588033) (w 0x35439a87370dfe 0x1db41b689110c12 0x24151833b01e6 0x34400780330166)) (q (w 0x6e006800b018e 0x21c08e81c50475 0x20c04980410266 0x2444304801b0262) (w 0x3fc1b6846f0e8a 0x4c00c85c90eda 0x31ec04780090546 0xcec01980b30016))) (q (q (w 0x34400780f30006 0x103c05c8011018e 0xe140344003801a 0x12f43f78737087a) (w 0xc36d87150e8a 0x31744a640098016 0x2c2d58737017e 0x2e400180090e2a)) (q (w 0xe39c800d081e 0x1cdc02d80390015 0xe0068003000e 0x83a004c4791119) (w 0xc462400b8006 0x8840228616801b 0x29c074803d0c7e 0x1d8c13783230486)))) (q (q (q (w 0x153c0ba8ba50aa2 0x14aa008c2d50762 0xc4f440138006 0x6e00181828033) (w 0xa1a00fc1db17ad 0x243ea40218006 0x191c356400985aa 0x9144c9832901d2)) (q (w 0x1d8c137854f09a2 0x5d41d88011174a 0x25dc27c401185aa 0x8e2258875126a) (w 0x35a012c0030191 0xc0a940278006 0xae00185608053 0x174a017c0030b65))) (q (q (w 0xc06940318006 0xde001815c8067 0x1b0a01cc00304b9 0x90c01e40038006) (w 0x15442a7876303a2 0x15042de82d50762 0xee0ba8005000e 0x24d415382b50bc5)) (q (w 0x1d0a01ec2470faa 0x2c39b4005800a 0x1c540428734807f 0x643a2813b005e) (w 0xbe009873d0042 0x221a00cc0190e89 0x16f42258c350726 0x13439a801905e6)))))) (q (q (q (q (q (w 0x4f400886ff0e7e 0x1d0439e8733005e 0xb2008c03f0026 0x41c0128027100a) (w 0x96009850f00f2 0x9e5e489910c0d 0x62008c0110e75 0x4416a894f0046)) (q (w 0x6c39d8733007e 0xdc00740118e72 0x8e00d8732801f 0x8c00888df0031) (w 0xb600d87668023 0x3a008c0110e75 0x9419a805101de 0xf94185850f00f2))) (q (q (w 0x1cf2007c021015e 0xac0f640258026 0x84019800316a2 0x3e08d800e8007) (w 0x1cdc38a80310e69 0x943ea84790006 0x97c00782d50042 0xb3401340038022)) (q (w 0x1cdc00e82770e6a 0x8424f873301ea 0x2c01280030022 0xe3a087390032) (w 0x1d8c00a8035175d 0x8640b681a3033e 0x24007c03d0b3a 0x8c012801905aa)))) (q (q (q (w 0xec00740098006 0x94001801905aa 0xb400580090f26 0x1d0a001c00b0012) (w 0xfa001c003001a 0xa004c003000e 0x24005879d011a 0x1d142d580168007)) (q (w 0xe00680028013 0x443ea867f0fdd 0x21d433f87d4801f 0x1f5a00ac7a50a3a) (w 0x5e15180210072 0x5c13f88d717ad 0xc00787d508f2 0x1834009801105aa))) (q (q (w 0x177c00185730b96 0x183400882d5002a 0xc2b980190b96 0x1dca007c0130bbe) (w 0x152c15382b50642 0xa3c5dd800b0a9a 0xc2b9887b10ea 0x6c00780130032)) (q (w 0x196c014400f801a 0x2400740158c3a 0x1c00587968013 0x1402003c013001e) (w 0x131400a859b0002 0x153459f83771342 0x24d43ea82a7056a 0x3c28e88751776))))) (q (q (w 0x240018a6b0b7a 0x7a000c00705aa 0x12145ec82a704fe 0x1f543a4854d08f2) (w 0xb54000822b126a 0x15cc306800f0022 0x16dc00485cb0006 0x1d0c00d87330bbe)) (q (w 0x2c0028747001a 0x1a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h44 h52 h58 h59 h64 h76 h79 h108 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2749370 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1154 u151 151),Z2135,Z3296⟩,⟨Z287,(R u76 Z1428 76),Z2388,Z3557⟩,⟨(R (R u76 Z612 76) u80 80),(R Z1735 u33 33),Z2682,Z3901⟩,⟨(R Z962 u17 17),(R u101 Z1932 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4064⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1193 32),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3326⟩,⟨(R u1 Z414 1),(R u85 Z1487 85),(R u16 Z2439 16),Z3641⟩,⟨(R u16 Z672 16),Z1774,Z2767,Z3952⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R u122 (R u121 Z2973 121) 122),Z4123⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1245 57),Z2332,Z3425⟩,⟨Z479,Z1525,Z2551,Z3696⟩,⟨Z883,(R Z1814 u97 97),(R Z2804 u117 117),(R (R Z3977 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2023,(R u57 Z3112 57),Z4147⟩⟩,⟨⟨(R u76 Z172 76),Z1352,Z2359,Z3493⟩,⟨Z512,Z1597,Z2626,Z3810⟩,⟨Z925,(R u37 Z1875 37),Z2839,Z4038⟩,⟨(R u85 Z1106 85),Z2052,Z3227,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1159 85),(R (R Z2142 u58 58) u170 170),Z3304⟩,⟨(R (R Z352 u69 69) u79 79),(R u76 Z1436 76),(R Z2404 u15 15),Z3603⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1753,Z2689,Z3908⟩,⟨Z971,(R u101 Z1938 101),Z2907,Z4106⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1199 32),(R u37 Z2281 37),Z3352⟩,⟨(R u1 Z421 1),Z1506,Z2469,Z3647⟩,⟨(R u16 Z684 16),(R Z1787 u33 33),(R Z2776 u53 53),Z3958⟩,⟨Z1021,(R u101 Z1987 101),(R u122 (R u121 Z2977 121) 122),Z4129⟩⟩,⟨⟨(R u65 Z126 65),(R Z1256 u17 17),Z2340,Z3441⟩,⟨(R u76 Z488 76),Z1546,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3746⟩,⟨Z898,Z1831,Z2813,Z4017⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2031,(R Z3129 u53 53),Z4163⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2367,Z3500⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 (R u16 Z1614 16) 32),(R (R Z2642 u113 113) u123 123),Z3817⟩,⟨(R Z934 u81 81),(R u101 Z1891 101),Z2850,Z4042⟩,⟨(R u85 Z1111 85),Z2057,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),Z2188,(R Z3316 u96 96)⟩,⟨(R Z400 u80 80),(R u21 Z1452 21),Z2411,Z3611⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1760 u97 97),Z2693,Z3914⟩,⟨(R Z983 u81 81),(R u37 Z1959 37),Z2911,Z4113⟩⟩,⟨⟨Z87,Z1205,(R u37 Z2291 37),Z3375⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1512 32),(R Z2485 u80 80),Z3663⟩,⟨(R Z720 u80 80),Z1797,Z2792,(R (R Z3964 u15 15) u79 79)⟩,⟨Z1037,(R u101 Z1997 101),(R u122 (R u121 Z2981 121) 122),Z4133⟩⟩,⟨⟨(R u65 Z130 65),Z1296,Z2345,Z3449⟩,⟨(R u76 Z496 76),(R u32 Z1557 32),Z2606,Z3754⟩,⟨Z903,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2824,Z4024⟩,⟨(R u21 Z1080 21),Z2044,Z3178,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1384,Z2371,Z3506⟩,⟨(R u76 Z546 76),Z1723,(R (R Z2646 u113 113) u123 123),Z3825⟩,⟨Z943,(R u37 Z1906 37),(R Z2858 u117 117),Z4053⟩,⟨(R u21 Z1130 21),(R u57 Z2070 57),(R (R Z3258 u123 123) u125 125),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1187 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨(R Z405 u80 80),(R u21 Z1462 21),Z2420,Z3633⟩,⟨Z654,Z1770,Z2698,Z3945⟩,⟨Z990,(R u37 Z1970 37),(R u57 Z2926 57),Z4117⟩⟩,⟨⟨(R u1 Z92 1),Z1227,(R u101 Z2317 101),Z3417⟩,⟨Z469,Z1517,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3670⟩,⟨(R u16 Z792 16),Z1808,Z2797,(R (R Z3971 u15 15) u79 79)⟩,⟨Z1041,Z2016,(R u122 Z3091 122),Z4140⟩⟩,⟨⟨Z160,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2351,Z3475⟩,⟨(R u76 Z500 76),Z1566,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3765⟩,⟨Z920,(R Z1868 u108 108),(R Z2830 u53 53),Z4030⟩,⟨(R u21 Z1085 21),Z2048,(R (R Z3183 u58 58) u190 190),(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z1391 u89 89) u123 123),Z2382,Z3522⟩,⟨Z558,Z1728,Z2678,Z3870⟩,⟨Z954,(R u37 Z1911 37),Z2875,Z4057⟩,⟨(R u21 Z1141 21),(R Z2086 u33 33),(R (R Z3263 u123 123) u125 125),(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3298⟩,⟨Z288,Z1429,Z2390,Z3559⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1749,Z2683,Z3902⟩,⟨Z967,(R u101 Z1934 101),Z2888,Z4103⟩⟩,⟨⟨(R u65 Z64 65),Z1194,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3327⟩,⟨(R u1 Z415 1),Z1500,(R u16 Z2444 16),Z3642⟩,⟨Z677,Z1775,Z2768,Z3953⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1983 u167 167),(R u122 (R u121 Z2974 121) 122),Z4124⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1248 57),Z2335,Z3427⟩,⟨(R Z480 u12 12),Z1532,Z2560,Z3703⟩,⟨Z894,Z1818,Z2806,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),Z2025,(R u57 Z3117 57),Z4150⟩⟩,⟨⟨(R u76 Z175 76),Z1353,Z2362,Z3495⟩,⟨Z528,(R (R Z1600 u79 79) u96 96),Z2630,Z3811⟩,⟨Z926,(R u37 Z1879 37),Z2840,Z4039⟩,⟨(R u85 Z1107 85),Z2053,Z3231,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3307⟩,⟨(R u16 Z370 16),(R u76 Z1440 76),(R Z2406 u15 15),Z3606⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1754,Z2690,Z3909⟩,⟨Z972,(R u101 Z1939 101),Z2908,Z4107⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1200 32),(R u37 Z2284 37),Z3353⟩,⟨(R Z429 u137 137),Z1507,(R Z2482 u108 108),Z3649⟩,⟨(R u16 Z687 16),(R Z1788 u33 33),(R Z2777 u53 53),Z3959⟩,⟨Z1025,(R u101 Z1988 101),(R u122 (R u121 Z2978 121) 122),Z4130⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2341,Z3443⟩,⟨(R u76 Z489 76),(R Z1548 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3747⟩,⟨Z899,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2814,Z4018⟩,⟨Z1076,Z2034,Z3158,Z4164⟩⟩,⟨⟨Z179,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2368,Z3501⟩,⟨(R (R Z537 u12 12) u15 15),(R u32 (R u16 Z1620 16) 32),(R Z2643 u113 113),Z3820⟩,⟨Z936,(R u101 Z1895 101),Z2851,Z4046⟩,⟨(R u85 Z1112 85),Z2058,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨(R Z401 u80 80),(R u21 Z1456 21),Z2413,Z3612⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1761 u97 97),Z2694,Z3916⟩,⟨(R Z985 u81 81),(R u37 Z1960 37),(R u57 Z2923 57),Z4114⟩⟩,⟨⟨Z88,Z1215,(R Z2299 u173 173),Z3412⟩,⟨Z459,(R u32 Z1513 32),(R (R Z2486 u80 80) u108 108),Z3665⟩,⟨(R Z721 u80 80),Z1799,Z2793,(R (R Z3965 u15 15) u79 79)⟩,⟨Z1038,(R u101 Z1998 101),(R u122 (R u121 Z2982 121) 122),Z4134⟩⟩,⟨⟨Z139,Z1305,Z2346,Z3470⟩,⟨(R u76 Z497 76),(R u32 Z1558 32),Z2607,Z3755⟩,⟨(R Z904 u17 17),(R Z1865 u108 108),Z2826,Z4025⟩,⟨(R u21 Z1081 21),Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1081 21)⟩⟩,⟨⟨Z183,(R Z1388 u89 89),Z2373,Z3517⟩,⟨(R u76 Z547 76),Z1724,Z2674,Z3854⟩,⟨Z944,(R u37 Z1907 37),Z2859,Z4054⟩,⟨(R u21 Z1131 21),(R u57 Z2074 57),(R (R Z3259 u123 123) u125 125),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1188,Z2214,Z3322⟩,⟨Z406,(R Z1470 u157 157),Z2425,Z3635⟩,⟨(R (R Z668 u69 69) u79 79),Z1771,Z2753,Z3949⟩,⟨Z992,(R u37 Z1971 37),(R u57 Z2927 57),Z4120⟩⟩,⟨⟨(R u1 Z102 1),(R Z1230 u96 96),(R (R Z2325 u105 105) u125 125),Z3418⟩,⟨Z476,Z1518,Z2541,Z3689⟩,⟨(R u32 (R u16 Z793 16) 32),Z1809,Z2799,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u21 Z1044 21),Z2017,(R (R Z3103 u108 108) u123 123),Z4141⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2353,Z3488⟩,⟨(R u76 Z501 76),Z1571,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3769⟩,⟨Z922,(R Z1869 u108 108),(R Z2832 u53 53),Z4032⟩,⟨(R Z1102 u150 150),Z2049,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1102 u150 150)⟩⟩,⟨⟨Z190,(R (R Z1393 u89 89) u123 123),Z2383,Z3524⟩,⟨(R u76 Z594 76),Z1729,Z2679,Z3871⟩,⟨Z956,(R u37 Z1912 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4058⟩,⟨(R u21 Z1142 21),Z2117,Z3292,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3301⟩,⟨Z291,(R u76 Z1430 76),Z2394,Z3560⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1750,Z2685,Z3906⟩,⟨Z969,(R u101 Z1935 101),Z2894,Z4104⟩⟩,⟨⟨(R u65 Z65 65),Z1195,(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨(R u1 Z417 1),(R u32 Z1501 32),(R u16 Z2450 16),Z3644⟩,⟨Z681,Z1782,Z2770,Z3954⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R u122 (R u121 Z2975 121) 122),Z4125⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1251 57),Z2336,Z3428⟩,⟨(R Z481 u12 12),Z1536,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3742⟩,⟨Z896,Z1819,Z2811,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),Z2028,(R u57 Z3118 57),Z4152⟩⟩,⟨⟨(R u76 Z176 76),Z1355,Z2365,Z3496⟩,⟨Z532,(R u32 Z1608 32),Z2639,Z3813⟩,⟨(R Z930 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2841,Z4040⟩,⟨(R u85 Z1108 85),Z2054,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),(R (R Z2165 u105 105) u108 108),(R Z3312 u96 96)⟩,⟨(R Z376 u136 136),(R Z1442 u96 96),(R Z2408 u15 15),Z3608⟩,⟨Z618,Z1755,Z2691,Z3910⟩,⟨Z980,(R u101 Z1941 101),Z2909,Z4110⟩⟩,⟨⟨(R u65 Z70 65),Z1201,(R u37 Z2287 37),Z3357⟩,⟨(R u65 Z434 65),Z1510,(R (R Z2483 u80 80) u108 108),Z3651⟩,⟨(R Z718 u80 80),(R Z1791 u33 33),(R Z2778 u53 53),Z3960⟩,⟨Z1033,(R u101 Z1995 101),(R u122 (R u121 Z2979 121) 122),Z4131⟩⟩,⟨⟨(R u65 Z128 65),Z1293,Z2342,Z3445⟩,⟨Z491,Z1553,(R Z2590 u113 113),Z3749⟩,⟨Z900,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2815,Z4022⟩,⟨(R u21 Z1077 21),Z2035,Z3166,Z4167⟩⟩,⟨⟨Z180,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2369,Z3503⟩,⟨(R u76 Z541 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3823⟩,⟨Z941,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2855 u117 117),Z4048⟩,⟨Z1128,Z2060,Z3245,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨(R Z403 u80 80),(R u21 Z1458 21),Z2414,Z3613⟩,⟨Z650,(R Z1763 u97 97),Z2695,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z988 u81 81),(R u37 Z1961 37),(R u57 Z2924 57),Z4115⟩⟩,⟨⟨(R u1 Z90 1),Z1220,(R u101 Z2304 101),Z3413⟩,⟨Z465,(R u32 Z1515 32),(R (R Z2487 u80 80) u108 108),Z3666⟩,⟨(R Z723 u80 80),Z1800,Z2794,(R (R Z3969 u15 15) u79 79)⟩,⟨Z1039,(R u101 Z2000 101),(R u122 Z2998 122),Z4137⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2347,Z3471⟩,⟨(R u76 Z498 76),(R u32 Z1560 32),Z2610,Z3756⟩,⟨(R Z906 u17 17),(R Z1866 u108 108),(R Z2827 u53 53),Z4026⟩,⟨(R u21 Z1082 21),Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1082 21)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1389 u89 89) u123 123),Z2375,Z3519⟩,⟨(R u76 Z548 76),Z1726,Z2676,Z3866⟩,⟨Z945,(R u37 Z1908 37),Z2862,Z4055⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),(R (R Z3260 u123 123) u125 125),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1189,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3323⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R Z2432 u79 79),Z3637⟩,⟨(R (R Z670 u69 69) u79 79),Z1772,Z2764,Z3950⟩,⟨Z1001,(R u37 Z1972 37),(R u57 Z2928 57),Z4121⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1239 57),Z2329,Z3420⟩,⟨Z477,Z1519,Z2547,Z3690⟩,⟨(R u32 (R u16 Z797 16) 32),Z1811,(R Z2802 u117 117),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u21 Z1046 21),Z2019,(R u57 Z3106 57),Z4144⟩⟩,⟨⟨(R Z163 u12 12),(R Z1335 u89 89),Z2356,Z3489⟩,⟨Z502,(R Z1579 u15 15),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3773⟩,⟨Z923,(R Z1870 u108 108),Z2837,Z4033⟩,⟨(R u85 Z1103 85),Z2050,(R Z3208 u125 125),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z269 u5 5),Z1422,Z2385,Z3525⟩,⟨(R u76 Z599 76),Z1730,Z2680,Z3872⟩,⟨(R Z957 u17 17),(R u37 Z1913 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4061⟩,⟨(R u21 Z1143 21),Z2122,Z3293,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3302⟩,⟨Z332,(R u76 Z1434 76),Z2399,Z3599⟩,⟨(R (R u76 Z615 76) u108 108),Z1751,Z2686,Z3907⟩,⟨Z970,(R u101 Z1936 101),Z2906,Z4105⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1197 32),(R u37 Z2278 37),Z3351⟩,⟨(R u1 Z420 1),(R u32 Z1504 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u16 Z683 16),Z1785,Z2771,Z3957⟩,⟨Z1020,(R u101 Z1986 101),(R u122 (R u121 Z2976 121) 122),Z4126⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1254 57),Z2339,Z3430⟩,⟨(R u76 Z486 76),Z1543,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3745⟩,⟨Z897,Z1822,Z2812,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u85 Z1066 85),Z2030,(R u57 Z3124 57),Z4153⟩⟩,⟨⟨Z177,Z1358,Z2366,Z3498⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 (R u16 Z1609 16) 32),(R (R Z2641 u113 113) u123 123),Z3816⟩,⟨(R Z932 u81 81),(R u101 Z1889 101),Z2849,Z4041⟩,⟨(R u85 Z1109 85),Z2056,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1168 85),Z2170,(R Z3315 u96 96)⟩,⟨Z391,(R u21 Z1449 21),Z2409,Z3610⟩,⟨(R (R Z639 u5 5) u15 15),Z1756,Z2692,Z3911⟩,⟨Z982,Z1957,Z2910,Z4112⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1202 32),(R u37 Z2290 37),Z3359⟩,⟨(R u65 Z443 65),(R u32 Z1511 32),(R (R Z2484 u80 80) u108 108),Z3661⟩,⟨(R Z719 u80 80),Z1796,Z2791,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1036,(R u101 Z1996 101),(R u122 (R u121 Z2980 121) 122),Z4132⟩⟩,⟨⟨(R u65 Z129 65),Z1294,Z2343,Z3447⟩,⟨Z492,(R u32 Z1554 32),Z2594,Z3752⟩,⟨Z901,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2823,Z4023⟩,⟨(R u21 Z1078 21),Z2042,Z3168,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2370,Z3505⟩,⟨(R u76 Z542 76),Z1712,(R Z2645 u123 123),Z3824⟩,⟨Z942,Z1905,(R Z2856 u117 117),Z4049⟩,⟨Z1129,(R u57 Z2067 57),Z3246,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨(R Z404 u80 80),(R u21 Z1461 21),Z2416,Z3632⟩,⟨Z651,Z1765,Z2697,Z3943⟩,⟨Z989,(R u37 Z1969 37),(R u57 Z2925 57),Z4116⟩⟩,⟨⟨(R u1 Z91 1),Z1221,(R u101 Z2311 101),Z3415⟩,⟨Z466,(R u32 Z1516 32),(R u57 Z2490 57),Z3668⟩,⟨(R u32 (R u16 Z791 16) 32),Z1801,Z2796,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1040,Z2011,Z3052,Z4139⟩⟩,⟨⟨Z151,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2348,Z3473⟩,⟨(R u76 Z499 76),(R u32 Z1562 32),Z2613,Z3757⟩,⟨(R Z908 u17 17),Z1867,(R Z2829 u53 53),Z4027⟩,⟨(R u21 Z1083 21),Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z1390 u89 89) u123 123),Z2376,Z3521⟩,⟨Z554,Z1727,Z2677,Z3868⟩,⟨Z946,(R u37 Z1910 37),Z2863,Z4056⟩,⟨(R u21 Z1140 21),(R u57 Z2080 57),(R Z3261 u125 125),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1191 32),(R (R Z2218 u105 105) u108 108),Z3325⟩,⟨(R u1 Z411 1),(R u85 Z1481 85),Z2435,Z3639⟩,⟨Z671,Z1773,Z2766,Z3951⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1973 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4122⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1242 57),Z2330,Z3424⟩,⟨Z478,Z1520,Z2548,Z3694⟩,⟨(R u16 (R (R Z799 u12 12) u15 15) 16),(R Z1813 u97 97),(R Z2803 u117 117),(R (R Z3974 u15 15) u79 79)⟩,⟨(R u21 Z1050 21),Z2022,(R u57 Z3111 57),Z4146⟩⟩,⟨⟨(R Z165 u12 12),Z1341,Z2358,Z3491⟩,⟨Z503,Z1592,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3774⟩,⟨Z924,(R u37 Z1873 37),Z2838,Z4034⟩,⟨(R u85 Z1104 85),Z2051,Z3211,(R u85 Z1104 85)⟩⟩,⟨⟨Z284,(R u76 Z1423 76),Z2387,Z3547⟩,⟨(R u76 Z605 76),Z1732,Z2681,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z959 u17 17),(R u37 Z1914 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4063⟩,⟨(R u21 Z1144 21),Z2124,Z3295,(R u21 Z1144 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
