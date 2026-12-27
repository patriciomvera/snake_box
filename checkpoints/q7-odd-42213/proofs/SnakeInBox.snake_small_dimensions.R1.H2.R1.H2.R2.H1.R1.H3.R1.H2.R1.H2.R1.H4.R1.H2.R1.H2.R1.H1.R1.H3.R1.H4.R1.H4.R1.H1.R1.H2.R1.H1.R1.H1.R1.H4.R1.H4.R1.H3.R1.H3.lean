import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553498501216) (lf 57349) (lf 57349)) (lf 26941055115281) (lf 8191327264458147414166) (lf 68726792364093)) (node (lf 13892706439) (lf 8389107765) (lf 12913288357932669026382) (lf 3326245)) (node (lf 1812111373) (lf 56630687883271) (lf 9076870068535266394278) (lf 3342715)) (node (lf 127005875364007) (lf 7449862223) (lf 1153052362329948336) (lf 12080472116))) (node (node (lf 2483200005) (lf 3691405331) (lf 6376104027) (lf 69826438225983)) (node (lf 10403111059) (lf 11732696719070832541742) (lf 17114587351) (lf 3277119)) (node (lf 999903581619536014) (lf 14027366537) (lf 15638241449) (lf 12080930868)) (node (lf 385069) (lf 1513254010252525584) (lf 2007251) (lf 1572931))) (node (node (lf 4764917767) (lf 531458844581576742) (lf 68725987057755) (lf 17249067233)) (node (lf 14295670933) (lf 106115691323553) (lf 9445746397716005126304) (lf 3195211)) (node (lf 1368227) (lf 1679555) (lf 13429788191944845393964) (lf 15302156388)) (node (lf 7315267629) (lf 5704933395) (lf 16443547861) (lf 15033983072))) (node (node (lf 1122439) (lf 4094124083) (lf 139103322218709) (lf 3350935)) (node (lf 14429905047) (lf 55531042086981) (lf 130307766132933) (lf 3309923)) (node (lf 125906229502117) (lf 7315628109) (lf 16040911055) (lf 123156577386536)) (node (lf 7449485359) (lf 121510330671253) (lf 16577781975) (lf 126458065109076)))) (node (node (node (node (lf 1106053) (lf 15772450916) (lf 1106053) (lf 1106053)) (lf 11879702673) (lf 9076798001593970114710) (lf 563017030879117372)) (node (lf 2951695233922430500872) (lf 139101174472891) (lf 15101321435) (lf 3195179)) (node (lf 4093911061) (lf 15503843527) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 22542605918217) (lf 14027448519) (lf 974931) (lf 12886392886))) (node (node (lf 10000343173) (lf 33538661720085) (lf 8255168603) (lf 572024230268092478)) (node (lf 3556941843) (lf 12953575607) (lf 53332622934096) (lf 3178821)) (node (lf 1319057) (lf 1044953874094915720) (lf 893035) (lf 1573027)) (node (lf 1433773) (lf 123709085573265) (lf 2023635) (lf 15033958496))) (node (node (lf 11208302727) (lf 105015642742935) (lf 53332555767885) (lf 17249050817)) (node (lf 47832446984211) (lf 17248559265) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 29140078370853) (lf 1794255) (lf 16980484301) (lf 1335403)) (node (lf 3984766962290204639244) (lf 14698586323) (lf 974951) (lf 15436636262))) (node (node (lf 1122437) (lf 8254873627) (lf 1135030266232520916) (lf 3211543)) (node (lf 14429905047) (lf 11953940561512599404548) (lf 9003056068993060733092) (lf 3244397)) (node (lf 8412526037914533249156) (lf 14832738501) (lf 16040714415) (lf 15771959336)) (node (lf 7449600047) (lf 9002984002601856041108) (lf 8523849851) (lf 139652204838996)))) (node (node (node (node (lf 1335431) (lf 15772467302) (lf 1335431) (lf 1335431)) (lf 12953460905) (lf 15101272279) (lf 9445872513900345131196)) (node (lf 7674638256168252850312) (lf 139101174472877) (lf 140202833862863) (lf 3326251)) (node (lf 6241296397) (lf 15503777927) (lf 7047274537) (lf 117657408552976)) (node (lf 57727649128485) (lf 16040714439) (lf 1007667) (lf 117659958689846))) (node (node (lf 11074117765) (lf 32988905898004) (lf 16846135515) (lf 9445881521099734106302)) (node (lf 5704425477) (lf 17114341567) (lf 53332622835744) (lf 3342661)) (node (lf 15101075617) (lf 745549) (lf 1941739) (lf 1597603)) (node (lf 1532079) (lf 14027432081) (lf 2056371) (lf 1925312))) (node (node (lf 11208417415) (lf 1581239) (lf 8389402717) (lf 3187075)) (node (lf 1237139) (lf 581699) (lf 59930162520101) (lf 3211615)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 139104127590573) (lf 17046986878)) (node (lf 15906250925) (lf 14698569875) (lf 8523800663) (lf 1925315))) (node (node (lf 1140957189) (lf 12819325083) (lf 1826911) (lf 3326231)) (node (lf 972865490509791368) (lf 15369674949) (lf 61029808365639) (lf 3244399)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 16040960209) (lf 12886376500)) (node (lf 16040468655) (lf 52232641372183) (lf 8523833403) (lf 14362173526)))) (node (node (node (node (lf 873787397950718084) (lf 16913358972) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691421747) (lf 15101272277) (lf 9445872510601273245884)) (node (lf 3422740499) (lf 1564735) (lf 14967070935) (lf 3309885)) (node (lf 414364153214615564) (lf 8486466157489704943750) (lf 15638257893) (lf 139647641436176)) (node (lf 468396903785332744) (lf 1712209) (lf 549504032302579762) (lf 12214689846))) (node (node (lf 1105927) (lf 34638307680279) (lf 16846119067) (lf 9408965512754617893054)) (node (lf 14295408787) (lf 17114325175) (lf 141302345474257) (lf 3260743)) (node (lf 319523) (lf 876623) (lf 1941613) (lf 14362632278)) (node (lf 1053944579064430754) (lf 1712273) (lf 9224480056518695862450) (lf 14228676692))) (node (node (lf 22541129293831) (lf 1482921) (lf 123709890978005) (lf 3260675)) (node (lf 1499287) (lf 1630403) (lf 486445941139456068) (lf 3342687)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 69826438291503) (lf 11274838056)) (node (lf 12684992653) (lf 50583239802900) (lf 7986667575) (lf 17047249022))) (node (node (lf 9731956871) (lf 68723570860085) (lf 69825498701911) (lf 3195173)) (node (lf 14698111123) (lf 125908377182341) (lf 4353927054535982596134) (lf 3252619)) (node (lf 56628540137479) (lf 7449747535) (lf 17248886961) (lf 117659824472116)) (node (lf 12819226767) (lf 531472590289027094) (lf 16980598971) (lf 125359358771296))))) (node (node (node (node (node (lf 155653) (lf 139653010145376) (lf 155653) (lf 155653)) (lf 1369121227842879504) (lf 9076798002144061571222) (lf 68727664902236)) (node (lf 927837190414786694) (lf 8389107757) (lf 12913288357382577635406) (lf 3227943)) (node (lf 4093861909) (lf 12027664488512300269574) (lf 8781695141208057757862) (lf 10939924496)) (node (lf 6715398561535624495238) (lf 6375989263) (lf 1153052362061512880) (lf 15772057652))) (node (node (lf 4630683653) (lf 92484965266054652776169490) (lf 6241869907) (lf 572024230805094494)) (node (lf 14161240211) (lf 1432213954964701230) (lf 17114587343) (lf 3309887)) (node (lf 1318945) (lf 1044953874766020804) (lf 15638241449) (lf 12214255651)) (node (lf 483373) (lf 15101206735) (lf 2007219) (lf 1597632))) (node (node (lf 4765048839) (lf 531458844581576726) (lf 6510321755) (lf 17249067201)) (node (lf 117110136283269) (lf 12953559217) (lf 9445746397715736690848) (lf 3244363)) (node (lf 1466531) (lf 1794253) (lf 16980484325) (lf 15435874339)) (node (lf 4094009381) (lf 6107619411) (lf 16443547829) (lf 15301640259))) (node (node (lf 9731907717) (lf 8254890043) (lf 139103322218701) (lf 3178761)) (node (lf 14429642899) (lf 46734412128261) (lf 9003074085041039229124) (lf 3342691)) (node (lf 125906229436549) (lf 14027432133) (lf 16040911023) (lf 125355600674856)) (node (lf 4228243495) (lf 9003002018649834406084) (lf 16577781943) (lf 14227955796)))) (node (node (node (node (lf 1335429) (lf 138553766936676) (lf 1335429) (lf 1335429)) (lf 11879686313) (lf 123709622509781) (lf 68726725247036)) (node (lf 2951695242168969052172) (lf 139100906021045) (lf 123710025162959) (lf 3244331)) (node (lf 6241394709) (lf 13893165191) (lf 1908841) (lf 12886081552)) (node (lf 57727112241189) (lf 14966989007) (lf 974899) (lf 12214362166))) (node (node (lf 11074084997) (lf 32988906012708) (lf 8255135771) (lf 572022031244836926)) (node (lf 5704425491) (lf 140200686117047) (lf 436900847076114464) (lf 3195205)) (node (lf 1581217) (lf 1044953874766020744) (lf 909419) (lf 548899)) (node (lf 1417379) (lf 14027448465) (lf 2023603) (lf 15302393956))) (node (node (lf 13355786375) (lf 9076653868811560468630) (lf 68725987057749) (lf 141304224555201)) (node (lf 47832446984199) (lf 9445602264933595480224) (lf 15504023779) (lf 3211601)) (node (lf 24741763391493) (lf 1925327) (lf 16980484269) (lf 1925283)) (node (lf 11879686309) (lf 14295916691) (lf 974935) (lf 876611))) (node (node (lf 11342585993) (lf 4501284810151336230938) (lf 1135030266232520908) (lf 3227927)) (node (lf 10134659209) (lf 14295867589) (lf 9003074083391570215076) (lf 3309933)) (node (lf 1368103) (lf 15906480325) (lf 140203773452495) (lf 138549740404776)) (node (lf 7449468943) (lf 9003002017000365523092) (lf 8389615707) (lf 123159664394326)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 11879653521) (lf 15101272279) (lf 9445872513900345000124)) (node (lf 1204243) (lf 139100905971885) (lf 15101321423) (lf 3178801)) (node (lf 6241624085) (lf 127008023109831) (lf 7047258153) (lf 125353990062096)) (node (lf 57727112224777) (lf 13893165199) (lf 811091) (lf 123157516910646))) (node (node (lf 11074183301) (lf 9002857884217955877012) (lf 14832853147) (lf 9445881521099733975230)) (node (lf 5704687637) (lf 140200551866551) (lf 53332488618016) (lf 3162439)) (node (lf 15101075617) (lf 876621) (lf 1958123) (lf 14227767331)) (node (lf 1925295) (lf 15101206733) (lf 1859795) (lf 16913006716))) (node (node (lf 13355901063) (lf 1499305) (lf 68725718556749) (lf 3195139)) (node (lf 12282159251) (lf 680003) (lf 55531981545509) (lf 3277151)) (node (lf 55528088969221) (lf 1679437) (lf 9298226494919463764140) (lf 98967321215016)) (node (lf 12684992677) (lf 1744981) (lf 8523800631) (lf 16912449603))) (node (node (lf 3020038157) (lf 9224227824150620029082) (lf 53332690034775) (lf 3277083)) (node (lf 1269787) (lf 14295801989) (lf 61029808365607) (lf 3285391)) (node (lf 56628540153895) (lf 1695823) (lf 16040960177) (lf 12080144436)) (node (lf 12819226791) (lf 531476438915366982) (lf 114248139091603012690067514) (lf 15772336214)))) (node (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 3959857203) (lf 1777877) (lf 2089087)) (node (lf 3025491222364862709779) (lf 69823216705591) (lf 17114587355) (lf 3162431)) (node (lf 855771900466610318) (lf 14027382981) (lf 1908967) (lf 11274616867)) (node (lf 468400752277372936) (lf 53331750412305) (lf 2023669) (lf 15772074038))) (node (node (lf 1543577607) (lf 30239992635415) (lf 9224371956933029675162) (lf 17249067261)) (node (lf 117110136283283) (lf 17114325167) (lf 9445746397716005191888) (lf 3293511)) (node (lf 417827) (lf 876635) (lf 68726792429645) (lf 15033172003)) (node (lf 1417261) (lf 1728595) (lf 16980549861) (lf 14362001475))) (node (node (lf 22541129293829) (lf 1581225) (lf 139103322218715) (lf 3293443)) (node (lf 1761431) (lf 1728707) (lf 486445941139456036) (lf 3162467)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 13503516619794991923246) (lf 13087604776)) (node (lf 15906349229) (lf 46734747664404) (lf 17114783975) (lf 117661971955796))) (node (node (lf 11745239183) (lf 8389107771) (lf 69825498701903) (lf 3227941)) (node (lf 14698373275) (lf 8412670172895966150788) (lf 4353900032388126785574) (lf 3162491)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 1153052362330144976) (lf 123157382692916)) (node (lf 16040452239) (lf 531476438915268630) (lf 17114816731) (lf 126458870415456))))) (node (node (node (node (node (lf 155655) (lf 126459138850916) (lf 155655) (lf 155655)) (lf 11879702697) (lf 9076770979996205891734) (lf 68727664902204)) (node (lf 26940249612297) (lf 11658900734477227950124) (lf 123710025195735) (lf 3309863)) (node (lf 6241345557) (lf 12027736546106338197510) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 1153051262549885104) (lf 138550545711156))) (node (node (lf 4630814725) (lf 12148170899) (lf 8255152219) (lf 572024230805094462)) (node (lf 7748434236364146507923) (lf 12953575611) (lf 1843297) (lf 3326271)) (node (lf 6509830161) (lf 972891882010476680) (lf 1908905) (lf 12215148598)) (node (lf 876603) (lf 1712335) (lf 2056439) (lf 14228652116))) (node (node (lf 9597689991) (lf 531454995955236886) (lf 68725718605909) (lf 141304358772929)) (node (lf 954862087049461892) (lf 12953559201) (lf 9445746396616225063072) (lf 3260747)) (node (lf 1859747) (lf 1925325) (lf 15906676941) (lf 15436374118)) (node (lf 7315234853) (lf 5839151123) (lf 16443416757) (lf 15302418532))) (node (node (lf 9731907717) (lf 4228341787) (lf 139103053717709) (lf 3211535)) (node (lf 118209782145171) (lf 55531042021381) (lf 9003074085041039229092) (lf 3342697)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 17114718415) (lf 126455112319016)) (node (lf 7449468967) (lf 8117540287063797563540) (lf 16577650871) (lf 15772319828)))) (node (node (node (node (lf 1597573) (lf 139653278580836) (lf 1597573) (lf 1597573)) (lf 12953460909) (lf 14564384981) (lf 139104127525053)) (node (lf 7674566190327676371080) (lf 106115557138605) (lf 140202833862871) (lf 3260715)) (node (lf 6241624097) (lf 15503909063) (lf 7047274597) (lf 9664225296)) (node (lf 26940786663433) (lf 16040730831) (lf 1007715) (lf 13087719478))) (node (node (lf 13221568645) (lf 32988906012692) (lf 4501428942933745877018) (lf 140203773386943)) (node (lf 46732801122323) (lf 12953575599) (lf 53332622934048) (lf 3227973)) (node (lf 1843361) (lf 1044953874766004360) (lf 876643) (lf 1597475)) (node (lf 1925293) (lf 15101206733) (lf 2056419) (lf 15436611686))) (node (node (lf 11208351879) (lf 12953510069) (lf 6510321749) (lf 17248821441)) (node (lf 1252030384766599174) (lf 1597507) (lf 1876069) (lf 3293521)) (node (lf 55528357437477) (lf 1794243) (lf 15906480301) (lf 16912449571)) (node (lf 12685025453) (lf 14698602707) (lf 974903) (lf 1925187))) (node (node (lf 1187977) (lf 12819341499) (lf 1135028616763703500) (lf 3277079)) (node (lf 1237141) (lf 15369609413) (lf 9003074085041038983332) (lf 3342701)) (node (lf 30239724216359) (lf 15906611405) (lf 140203773452463) (lf 139649252048936)) (node (lf 11879702695) (lf 9003002018649834291348) (lf 8389615675) (lf 125358687682646)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 12953460881) (lf 1777879) (lf 9445872513899808129212)) (node (lf 1543675923) (lf 864795044787683500) (lf 17114603743) (lf 3211569)) (node (lf 270233571573268492) (lf 118211393151111) (lf 1621353597059760168) (lf 15771762704)) (node (lf 216195324652584968) (lf 16040845519) (lf 811059) (lf 125356540198966))) (node (node (lf 13221666949) (lf 1499191) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 46732801122309) (lf 17114325179) (lf 141302345490653) (lf 3211591)) (node (lf 1335331) (lf 647235) (lf 1925347) (lf 14228414548)) (node (lf 1532067) (lf 123709085556881) (lf 1859763) (lf 17047224446))) (node (node (lf 13356032135) (lf 12953493673) (lf 6241820749) (lf 3227907)) (node (lf 14429642899) (lf 811075) (lf 59930430971973) (lf 3293535)) (node (lf 55528894341157) (lf 5436448837) (lf 1957999) (lf 100066832859176)) (node (lf 11611185293) (lf 51132995510293) (lf 7986798679) (lf 16913031292))) (node (node (lf 112161729912964) (lf 1548349) (lf 69825498701915) (lf 3211553)) (node (lf 1270064576834265106) (lf 15369543813) (lf 56631493189671) (lf 3309935)) (node (lf 56627600613383) (lf 5436465223) (lf 16040927409) (lf 13087703092)) (node (lf 11745419407) (lf 423386199232135190) (lf 17114833147) (lf 138552827412566)))) (node (node (node (node (lf 4630585349) (lf 17047576702) (lf 4630585349) (lf 4630585349)) (lf 3557187603) (lf 1843417) (lf 69827243663455)) (node (lf 10134659219) (lf 69823216672815) (lf 140202699579599) (lf 3211583)) (node (lf 999887088542466190) (lf 13356277897) (lf 15638257833) (lf 11275624488)) (node (lf 468400752277356552) (lf 53331750395921) (lf 2056437) (lf 138550679928886))) (node (node (lf 4764803079) (lf 34638307581975) (lf 1810525) (lf 141304359002337)) (node (lf 12147925125) (lf 12953575601) (lf 8302034753247350751392) (lf 3342663)) (node (lf 811043) (lf 12175328519692063703106) (lf 68726792429613) (lf 15033720928)) (node (lf 3288703013) (lf 5839167571) (lf 16980549845) (lf 14362894422))) (node (node (lf 1188959098322862084) (lf 105565331554472) (lf 139103053766869) (lf 3318163)) (node (lf 12282159239) (lf 1859779) (lf 468429893160960036) (lf 3195235)) (node (lf 125906229469349) (lf 7315497029) (lf 13503584176538449985582) (lf 116559507521576)) (node (lf 3288719399) (lf 50583239688212) (lf 17114783959) (lf 123159530176596))) (node (node (lf 13892722831) (lf 4094074925) (lf 69825364451415) (lf 3260709)) (node (lf 119859250946194) (lf 1630279) (lf 4353927054535982366758) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 1153052362330144944) (lf 125356405981236)) (node (lf 1450033) (lf 122610110881991) (lf 17114816699) (lf 15033262176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301697636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953460911) (lf 9076798002144061472918) (lf 68727664771132)) (node (lf 1771031555610981269512) (lf 106115557187765) (lf 140202833862875) (lf 3162411)) (node (lf 6241624091) (lf 14430101703) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 1384489) (lf 4058707078566841466894) (lf 1007735) (lf 139650057355316))) (node (node (lf 9463472261) (lf 1482805) (lf 6376087635) (lf 572024230804963390)) (node (lf 1220629) (lf 140200686117051) (lf 53332690051153) (lf 3350935)) (node (lf 158336117121040) (lf 1044949476048404616) (lf 1925227) (lf 1572899)) (node (lf 10994736881380318609442) (lf 15101206735) (lf 2023651) (lf 14362869846))) (node (node (lf 10134560903) (lf 531458844581478422) (lf 6241869909) (lf 17249050849)) (node (lf 1237015) (lf 17248559281) (lf 6913040483) (lf 3293515)) (node (lf 1351717) (lf 1695939) (lf 15906676909) (lf 1925155)) (node (lf 7315365933) (lf 14430150867) (lf 1040503) (lf 15435874371))) (node (node (lf 11342520453) (lf 8254906427) (lf 1008927827197329612) (lf 3244303)) (node (lf 14429642887) (lf 11953868503918561476612) (lf 8707908163813707907236) (lf 3178861)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 17114718383) (lf 11275165736)) (node (lf 4228243471) (lf 9003002018649834406036) (lf 2056315) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 15435915366) (lf 1204359) (lf 1204359)) (lf 11879686289) (lf 14564384981) (lf 9445872513900345131228)) (node (lf 7674638256168252850316) (lf 139101174472885) (lf 15101321431) (lf 3309867)) (node (lf 4093812749) (lf 14430036103) (lf 57731273498665) (lf 13087408144)) (node (lf 57727649128487) (lf 14966972615) (lf 1007699) (lf 116560447045686))) (node (node (lf 10000375941) (lf 29140413874196) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 3556941829) (lf 140200686117039) (lf 436900847076114464) (lf 3293509)) (node (lf 12953329809) (lf 647245) (lf 1007723) (lf 1335363)) (node (lf 1433763) (lf 1712333) (lf 2056403) (lf 1572971))) (node (node (lf 13355835527) (lf 1499317) (lf 68725987057741) (lf 3162371)) (node (lf 1252047976952643590) (lf 565315) (lf 59930162520133) (lf 3342673)) (node (lf 29139809902597) (lf 1925339) (lf 139104127590605) (lf 16912769148)) (node (lf 11879686285) (lf 14430134419) (lf 8523800679) (lf 1597547))) (node (node (lf 1384585) (lf 12685107355) (lf 1135030266232471756) (lf 3293463)) (node (lf 1319063) (lf 13758931077) (lf 1892455) (lf 3211631)) (node (lf 56628003282983) (lf 14832738445) (lf 9372022478413690945710) (lf 100067638165556)) (node (lf 12819243183) (lf 1761367) (lf 8523833435) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 16912449643) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 15101272277) (lf 9335178535360133824700)) (node (lf 3422724115) (lf 1135011022429913260) (lf 140202699612375) (lf 3277107)) (node (lf 414364153214615572) (lf 127008023044231) (lf 15638257893) (lf 138548129792016)) (node (lf 468400752277372964) (lf 8781650092566125265038) (lf 679987) (lf 126456051843126))) (node (node (lf 13221798021) (lf 34638307680295) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 12147925139) (lf 140200551833775) (lf 123709890961617) (lf 3227975)) (node (lf 303139) (lf 745551) (lf 2056427) (lf 14362001443)) (node (lf 1925307) (lf 1843409) (lf 1728691) (lf 14227767363))) (node (node (lf 1122313) (lf 1581237) (lf 8389369941) (lf 3252619)) (node (lf 1237127) (lf 1614019) (lf 59930162274341) (lf 3318163)) (node (lf 55528894275589) (lf 6241787981) (lf 69826438291535) (lf 12886278184)) (node (lf 15906218149) (lf 50583239802948) (lf 7986798647) (lf 17046683715))) (node (node (lf 1216014783430647814) (lf 4094124085) (lf 53332690001999) (lf 3178789)) (node (lf 12550627475) (lf 125908377247941) (lf 4353927054535982596166) (lf 3342703)) (node (lf 56628540203047) (lf 6376005711) (lf 17248919761) (lf 116560312827956)) (node (lf 16040452263) (lf 531476438915366934) (lf 16980599003) (lf 139652339056726)))) (node (node (node (node (lf 4630618117) (lf 139654889193596) (lf 4630618117) (lf 4630618117)) (lf 3959873587) (lf 1794139) (lf 69827243532351)) (node (lf 10403094675) (lf 1432179320012849198) (lf 14967038159) (lf 3244351)) (node (lf 999903581619568790) (lf 14564335815) (lf 1908965) (lf 12080021539)) (node (lf 8560081976655523119240) (lf 1513262256791076940) (lf 2007267) (lf 139650191573046))) (node (node (lf 2617434119) (lf 279253416822489110) (lf 53332555817045) (lf 141304359002305)) (node (lf 14295408773) (lf 17248559295) (lf 9445746397716005191840) (lf 3162443)) (node (lf 1351843) (lf 1695949) (lf 13429720636300764741676) (lf 15301640227)) (node (lf 4094042157) (lf 6107603027) (lf 16980549813) (lf 15033172035))) (node (node (lf 11342520455) (lf 4228358203) (lf 123709890928845) (lf 3326211)) (node (lf 14429642887) (lf 1613893) (lf 486445941139210276) (lf 3228003)) (node (lf 125905424130181) (lf 5167947789) (lf 17114718439) (lf 117659019165736)) (node (lf 4228259887) (lf 121510599237829) (lf 17114783927) (lf 125358553464916))) (node (node (lf 11745222791) (lf 68723570810925) (lf 69825364418639) (lf 3309861)) (node (lf 4093911067) (lf 56630687948871) (lf 9076870068535266394310) (lf 3219847)) (node (lf 127004935774343) (lf 5302181903) (lf 1071986469257216176) (lf 126455917625396)) (node (lf 26941189333009) (lf 9076798002144061571270) (lf 2072701) (lf 15772418144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfca2f9c52f0be5 0x189a410c2ff08ee 0xef41fb48238bd2 0x180c2c783d6904b) (w 0xa9c15781b8904f 0x16242c78626854f 0xfec2c483f49053 0x18642ce861487eb)) (q (w 0x177424e83fe87f7 0x13ec2ca82448c2b 0x139c2cf84ec8c33 0xa740b6824089cf) (w 0x19dc3458159034e 0x193c32a86510cae 0x18ba276c5d3000e 0x90a415c5a90b5e))) (q (q (w 0x165c1fb482d8b22 0x16841f2482f8b16 0x16bc1f343e587da 0x90a1f6c5bd0c1e) (w 0x17d430748318432 0xef41ec48338b7a 0x20de2ee8402906b 0x17a4303483981b6)) (q (w 0x34406b80189077 0x10042d48406907b 0x101e24583070803 0x30c41fc2f307d1) (w 0x210e2d7859d1083 0x21163c285430ef9 0x1d5a423c5a50c1d 0x6e2424c25904ae)))) (q (q (q (w 0x1dc2152c2a5055a 0x1dda425c75304b6 0x18fc309484d8836 0x3041f3484f8bea) (w 0x1eac2a1883290a3 0x214e3d287b30f6a 0x1d8242ac6ff0d81 0x17d430948578832)) (q (w 0xa3c2df884e90b3 0x217632284be90b7 0x2186098885f892a 0x6e2431c12d01e1) (w 0x106c3ee48658576 0x10543f54867883a 0xac43194869883a 0x21b62a184e290d7))) (q (q (w 0x138a437c41b0f49 0x94c3c448718a46 0x96c3aa48738eae 0x21de439887584a2) (w 0x9a6215826901e9 0x188a215c30d0809 0x86411748798bd2 0x21f6247840290f7)) (q (w 0x21fe1f9858f0c45 0x1ea2440c2eb07c5 0x10744014883883a 0x221e2fa8610910b) (w 0x1002428c5c510a1 0x18f442c4889861e 0x223628687f89117 0x332447c5c70c49))))) (q (q (q (q (w 0x19a406748918cd2 0x225617583e49127 0x12ba44bc3b70989 0x150c1fd44af88e2) (w 0x197632e866e9133 0x1dda337c8491095 0x1b1a425c5bf0b7a 0x69c19e868f0dae)) (q (w 0x14cc2b381b89137 0x21fa44ec2890522 0x621c2c37f070a 0x159c2be487f861e) (w 0x22862de8612913f 0x16fc451c28f0c25 0x69c3308690914b 0x229e2d084048d23))) (q (q (w 0x1372454c3bd07b5 0x17e40dc48ab8b2a 0x20e62508838915b 0xcaa335c6f90cd5) (w 0x19c2457c32906c6 0x94c3cc46718cc2 0xc3c20248b18ece 0xace15981b89167)) (q (w 0x22d63bd81330ee1 0x137243fc2d910fd 0x14e41fd48b7898e 0x22ee24288889173) (w 0x189a45ec48f0801 0x150c2bd48bf8bde 0x230e2cb83da9183 0x130a347c68f034d)))) (q (q (q (w 0xd42462c12d092a 0x13141c7842f06d2 0x1ef441e48c78986 0x181a41ec0db0e72) (w 0x16e2464c4510502 0x1b407848cb8862 0x233e17884e8919b 0x1bba468c5970459)) (q (w 0x234e2ad833d10aa 0x195246ac5f50c5d 0x1c34588d78df2 0xa2c14981b891b3) (w 0x1c46b86c291b7 0x86411548d7867a 0x237e37c86c291bb 0x23862e8847907e5))) (q (q (w 0x9022a7c54f09c5 0x198432f48e38432 0x198611280a48cbf 0x23961eb859309b1) (w 0xfca473c151032d 0x180a474c3bd0ba2 0x2cc1ec48eb8bd2 0xfca477c44d11db)) (q (w 0x9d416548f18bb2 0x23c61de88f091e7 0x15f41c4854d06a1 0x15ea2a6c2d90b06) (w 0x154c47ac58303a2 0x17f40dc48f78af6 0x195c32a800691f3 0x8bc2cb83d88cab)))))) (q (q (q (q (q (w 0x23ee34886f68caf 0xf7247ec35d0c05 0x23640d348ff814e 0x1a2e34581a691b3) (w 0x180a480c5950481 0xcf2481c3d90b1e 0xa1c0dc46c38d86 0x24162c78606850f)) (q (w 0x230c117490787ae 0x24262a884e49187 0x1a485c5910c4d 0xf62327c6510c9e) (w 0x11342564651889a 0x23a623c88e8921b 0xf5a47cc53711f1 0x17d4318490f85be))) (q (q (w 0x91c2c5823e9223 0x91e10c8244847f 0x181a489c2f909d1 0x245e11689158b22) (w 0x24663af84790ed9 0x20d248dc2b50c71 0x18c046491d889a 0x247e059891c80c7)) (q (w 0xfe2490c06b0121 0x2cc11649238bb2 0x100a493c281124b 0x21543684929878e) (w 0x246a42ac483067a 0x7d4041491b8bfa 0x24b606383f89257 0xa1a497c58f07e5)))) (q (q (q (w 0x84c4904287851a 0xa3624784bc8427 0xfa2490c2df07c9 0x165426d4931878e) (w 0x20d249ac22f1267 0xd9c2be483588ae 0x115c1ec49378b06 0x10441db83249273)) (q (w 0x24f624583fe9277 0x24fe1e6848507fd 0x13e24a0c4950c65 0x1bfc3554943898e) (w 0x17a422b86068d57 0x155c2ac889a928b 0x25262c984fa928f 0x118c4a5c3ad0989))) (q (q (w 0x253e29c8610929b 0x130a4a8c3a70985 0x122c2614953891e 0x25241fc4955874e) (w 0x255e16f83249293 0x13724acc5c71045 0x155427f495b85be 0x924028818292bb)) (q (w 0x150c308424983e6 0x25864a287e092bf 0x20924b1c04b0a09 0x3041f448258b96) (w 0x259e2e283c712cb 0x140232fc65f000d 0x121420049698bb6 0x25b6246840092d7))))) (q (q (q (q (w 0x132c28b85e10a09 0xace15b82b292df 0x20da15bc3110655 0x131c27d4971891a) (w 0x25d647c863092e7 0x25de1db851b0655 0x25e614882890371 0x24e24aec2fd12b9)) (q (w 0x132c27f497b8166 0x25fe188897692fb 0x18dc319856711f1 0x260e14c86329303) (w 0xba419e88df0d59 0x246c432898091bf 0x13aa432c5db0abe 0x261e30789858b5a))) (q (q (w 0x23e40dc82b50c65 0x18d42d286369313 0x18de026892a8c6b 0x15ba124c1410491) (w 0xb6418c456f8a66 0xbee16b82fa8633 0x60a203c411080d 0x5040c241838282)) (q (w 0x154e2988552830b 0x5920b3c13f02cd 0x4fc0b44165827e 0x24ae207896682d3) (w 0x14fa2a0c5290a81 0x4e40be453f8a52 0x5ee09c817a82fb 0xba2111c13b0445)))) (q (q (q (w 0xb4418142e9859e 0xc1616883048607 0xb9a2aec52b0ab9 0x14ac2ad42e7859e) (w 0x132629684c88ab7 0x56a0acc13702b1 0x1704467415b826e 0x24262dd8908919f)) (q (w 0x2592489c5c11225 0x175441049658b8a 0x20862dd89868bab 0x1532463c2d7118d) (w 0x11fc1c2454d835a 0x251e2958946870b 0x1a276c13709d9 0x194c003465b8cb6))) (q (q (w 0x1e32c80068ca7 0x69a32cc687034d 0x1a340d346878d12 0x88e34b8222834f) (w 0xcf2344c6bf0679 0x1b1419e468d8d82 0x1afe363833c8d2f 0x132219ec6c90679)) (q (w 0x1b8c26446c18dbe 0x1b1e36e84c88d8b 0x1322364c6e10991 0x1c042f944c98db6) (w 0x17ce37d85f28db7 0x1aca34dc6fd0d35 0x1bf432c46b38dfa 0x1a2637e86888cb3))))))) (q (q (q (q (q (q (w 0x17ca264c6fd0991 0x1bfc33c45f38dfa 0x194e37f86528cf3 0x1a32343c6ff0d0d) (w 0x1bfc363468d8dfe 0x19ee37c867a8d8f 0x1ab2341c6f90d05 0x1be435b46ad8df2)) (q (w 0x1b0637c86c08d6f 0x1ae233ec6f30cf9 0x1bcc00346b98de6 0x69e37981a6800f) (w 0x1aba34bc6f30d2d 0x1b5c35d46af8dae 0x1b3636b86cc8d77 0x196a36ac6d70da9))) (q (q (w 0x1b5c35f465b8dae 0x1a9635386a48d7f 0x62340c6a70d01 0xd1c00c46a78fa2) (w 0xb6e16d8018868f 0x6216bc2d70031 0x1f3c00c46d78e5a 0xb3616680188dbb)) (q (w 0x6216cc2d90031 0xd0400c42dd85ba 0xd361a680188683 0x6236fc75b0031) (w 0x1ee400c46e18f8a 0x1bce3d180188dc7 0x6237cc7d50031 0x1ef400c46fb8fb2)))) (q (q (q (w 0x1bfe3c680188dfb 0x62380c7c90031 0x1dd400c472d8f82 0x6638780188eb7) (w 0xd4200bc01706a1 0x341a8470f8e62 0x4e0098350801b 0x1a9a1a8c74b0e1d)) (q (w 0x4d436b46a78e96 0x1b763a486dc8daf 0xb72166c72f0599 0x4f436242dd828a) (w 0x1b2609e86c88d8b 0x1b1a264c13d0991 0x4f436046c7827a 0x1b7e38e86de8d83))) (q (q (w 0x1b8a370c7410dc1 0x1ca437946e38e6a 0x1be63a786f88de7 0x1bf237dc7510df5) (w 0x1c9437f46fd8e72 0x1c063a287008dff 0x1d6a387c73d0e59 0x1c0c00c472d8e42)) (q (w 0xe162e883848033 0x137a381c1511269 0x22ac115473182a2 0x1844bf474b82a2) (w 0x147c178832c8eb7 0xcb23c6c3b70eeb 0x1e8e28f83b705ea 0x1ee62a283b30af5))))) (q (q (q (q (w 0x8b23dec1db0c25 0x2cc1ed47c18432 0x2e405f86de8f8b 0xedc292832a8f93) (w 0x21441e582d68f9f 0x54411547d187ca 0xf041df88d68fab 0x184c0e888ac8fb3)) (q (w 0x5d446c41d187f6 0x17d431948ab82de 0x14261868508915b 0x10b245fc475117d) (w 0x16bc20248d78bde 0x259e0b98942926b 0x25fe09c8137032d 0xf724c3c44d0965))) (q (q (w 0x884121498b86ba 0x263e05383da931b 0x12b24c8c43f07ad 0x1284456499388ea) (w 0x177445649958bba 0xaa4158879e932f 0x26662fc86128553 0x265a4cdc07d011d)) (q (w 0x267631f84a10562 0x13ea221c4431325 0x267e263899382e6 0x22024d0c36d0c25) (w 0x5c37949a388ca 0x9124d2c00d0026 0x4c37d49a782e2 0x22b24d4c81d001a)))) (q (q (q (w 0xac416549ab8c7e 0x26be0738888935b 0x1a824d8c44b0965 0x26ce12f82a3034e) (w 0x180a4dac0a707cd 0x10341f349b78a5e 0x39e07388b29373 0x1002459c21f0b31)) (q (w 0x17b430349bb893e 0x18e24dfc27b137b 0x171442049c18bba 0x77c0f086249083) (w 0xb4c16783d69387 0x271e31f8886938b 0x1a2634486e70a81 0x1a224e4c6bf0dd5))) (q (q (w 0x190c4d646898a52 0x272e2ad8622935b 0x1a4e10186590d25 0xffa4e6c29b0481) (w 0x27324e7c5e1061a 0x197c35849cd843e 0x2746167802305ce 0x22b24e9c63b11a9)) (q (w 0x14b426d49d58572 0x276631d899693af 0x50429981f711b5 0x77c0ee823e93b7) (w 0x277e0ef824093bb 0x16624dbc529136d 0x4dc0cc49e1898e 0x6fc30549e38272)))))) (q (q (q (q (q (w 0x14ec17088e493cb 0x4be09789ac91cb 0x13ea4f3c4a10f69 0x7744a149e98082) (w 0x157c40949eb83c2 0x27be147823293db 0x27a24f8c4c709b5 0x128431949e9807e)) (q (w 0x1e242fa82b90bba 0x13724f9c7b30f6a 0xd5417349f58046 0x27e6250881e93ef) (w 0xa8a4fdc2990481 0x157c2c149fd84ce 0x280626384d893ff 0xcde19b83310741))) (q (q (w 0x280e1ad836109bd 0x28163e986490f41 0x281e2f280e90495 0x188a4dcc3c71371) (w 0x188a504c52f0a56 0x216c40d4a0b8b1a 0x1ed2506c8170f5e 0x207a507c63b0c92)) (q (w 0x284650787b30c86 0x13fa509c55f0c69 0x157c28d8a15861a 0x28661dc8326942f) (w 0x188a4b9c5c912e5 0x11ec2588a1b86f2 0x275e29489d6943b 0x66250fc03705ad)))) (q (q (q (w 0x4c3704a218042 0x2792511c00d002e 0x157c31c49e58382 0xf1c206842a944b) (w 0x28a62e48942944f 0x28ae2ee855f0a0d 0x269250fc13f143d 0x5cc4b949a58f62)) (q (w 0x28be10a8708945b 0x1c62518c20f0b01 0x14b426c4a33842a 0xda42354a358a52) (w 0x152c4434a3787d2 0x28c251cc5bf0526 0x18ec42c4a318aaa 0x5c16c48598b7e))) (q (q (w 0xd541ac88269477 0x1afc375853e947b 0x290637b855a947f 0x1402521c5eb0c0d) (w 0x1402522c51b0abe 0x259a0c0c5630302 0x18ec51c4a478b9a 0x3400986fc9493)) (q (w 0x13fa525c7f3002e 0xc342af84090b66 0x16b431c4a4d8a36 0x293427f8249149f) (w 0xc342f0855f1456 0x40e081842c8493 0x18a2515c3bf07ad 0x2602314c62b0b0e))))) (q (q (q (q (w 0x25d2315c643054e 0x190c1068207054e 0x92628d824892eb 0x13ea528c82b07fd) (w 0x131c287896706fa 0x24da4b3c1730bae 0x136a529c51b0abe 0x25d45294a558382)) (q (w 0x273a52bc6430abe 0x10024e7c40d078e 0xc341954a5985fa 0xd242354a5b8a36) (w 0x297e2fc861094bb 0x29861eb84d50c05 0x6e446d854b0c21 0x287e0098a1e94c7))) (q (q (w 0x13fa532c4510959 0x2602533c62f0b5a 0xefc4c84a698576 0x207400b89a89323) (w 0x29ae25087e89353 0x1f5a536c5550c51 0x127c4d24a6f8942 0x175c4c94a718932)) (q (w 0x29d62878a2c94e7 0x6e21cec39d0965 0xa9a53bc20d040e 0xbf42044a399472) (w 0xc3c51d4a79818e 0xbbc1964a3b860e 0x29f62f5860294f7 0x29fe183849f07fd)))) (q (q (q (w 0x2a0645782fb0651 0x141427f81f70305 0xcac01683229507 0x2a1e17d8322950b) (w 0xc92544c173032d 0xec41924a8b808e 0x253a1d8c06505de 0x1194419494f84ea)) (q (w 0xaec3184a8d8a92 0x16dc1194a8f8ace 0x2a4e1f082329523 0x23ee0bb88fb0ab9) (w 0xc0a54ac9c50f6d 0x1abc3754a978086 0x8c54cc53f05d2 0x209a54dc3d9038e))) (q (q (w 0x91254ec53b05c2 0x125c1ff4a9f82f2 0x157c28d84fe9543 0x285e2ee8a169547) (w 0x163431c855509f1 0x2a962e486070bce 0xd0e237834308d1 0x11a6003866d0199)) (q (w 0x23c048802700e9 0x11be2498950804f 0x47c08e81f90105 0x19b61a4848903f3) (w 0x73c017836f00e9 0x244203ac08d0122 0x35c36f408d8bbe 0x11c41f941cf81a2)))))))) (q (q (q (q (q (q (q (w 0x2a9e2a1860e86df 0x2aa62ed855f12e9 0x21f620980db10f9 0x258a555c53909cd) (w 0x15142c249638092 0x2abe06a86de955b 0x2442558c0e10805 0x18416d4ab38c7e)) (q (w 0x250e0bb8942956b 0xfda530c5e914c1 0x1aa41744ab78b96 0x17c43134ab98c9e) (w 0x2af626584e49577 0x101255fc5d11045 0x2ec36f4ac1878e 0xe141c340bb8186))) (q (q (w 0xe161e383e28187 0x223a1c3c3b70b09 0xedc261488f8bd2 0xb8e17183dc9587) (w 0x109e210842707b1 0x2b1609c813b0481 0x90a563c45707ad 0x1662564c2190b9a)) (q (w 0xd41f34acb8bd2 0x112c4e24acd87c6 0x2b4604f82cc959f 0xb4c569c2190b31) (w 0x159c31a4ad585aa 0x18d40fd812095af 0x2b4605f8ad083f7 0x2cc16782d307b5)))) (q (q (q (w 0x13da56dc77315b3 0x15542af87c70a1a 0x16642f487d70c5e 0x1f0c16a82d305a2) (w 0x2b7e05988a895bb 0x2142570c41d097d 0x104425d4ae38832 0xa043e04ae5876e)) (q (w 0x2ba62268a9495cf 0x176c5124aeb8f6e 0xb4c168892c944b 0x2bb618484fe925b) (w 0x2ba2577c5db0ad6 0x144c26e4ae987a6 0x176c2af862e95e3 0xb4c16888e095e7))) (q (q (w 0xf1c207883895eb 0x285257bc7b71073 0x124431a4a158bc2 0x341664af98aca) (w 0x2bf61d38afb802e 0x2712462c6411189 0xfa24e2c7b7087a 0x2c060518aff85e2)) (q (w 0x3c2496c5cd1259 0x2c0e166812b00d2 0x2bc2582c5e10809 0x2bc616a82cf02a2) (w 0x1f0c57fc5c115fd 0xf1c3ac877315e2 0x96c4e2825715a2 0x75c0b24b078f42))))) (q (q (q (q (w 0x17045808b029613 0x2bc41fc87c3018e 0x2b442e682d305a2 0x2c1c3dd82570ee6) (w 0x96c3ac878b138a 0x27164e2841b0f42 0x2a5420e844d0f7d 0x1d62580c41b0f6e)) (q (w 0xbc43e18af104b6 0x2b441f282570ee6 0x17842154ad19602 0xb5416889928857) (w 0x2b6e12b8ada9327 0x1e844e28ad10f6e 0xece1d98afc938b 0x2b462b284a30c69))) (q (q (w 0x8b2543ca85150d 0x17d45474afd8502 0xb4c16889229607 0x4a609488cc9247) (w 0x2c1e1f3836907d1 0xeca51bca3707cd 0x14c20143b38f9a 0xc542004b0b87fe)) (q (w 0x2c362a184e4862b 0x138a587c0510809 0x49408b4b1185e2 0x1dcc38684510502) (w 0x3c412b8079014e 0x11c4158812b0242 0x106c49183f3018e 0xb4c1688acf0f6e)))) (q (q (q (w 0x18fc3e980610b9a 0x3cc3d08af50fae 0x4a079c78b138a 0x16f44d14117893e) (w 0x268e1e3840d0e1b 0x3f2416c5cd1059 0x3c221cc5f90872 0x4ac16782d3131e)) (q (w 0x263e06f841500c2 0x268c2008435022d 0x1edc2078117861e 0x1e8406f87cd131e) (w 0xb2616480f0931f 0x1dca56ac5cd15a9 0x1f4c2f48ad504ae 0x1f5c3dd87a1131e))) (q (q (w 0x45e06f8116931f 0xc3c20a8a6f0801 0x1eec4c7861b01be 0x3ce3c589c501e6) (w 0x2bda4c7c30f115d 0x45c3e94a6f95d2 0x95c3b98ad50bd2 0x29bc3eb87cd081e)) (q (w 0x1e2c4e287a115d6 0x11940408012822f 0xac430981210866 0xa043e987a10b7a) (w 0x2b5411685e704ea 0x29c06087730432 0x29be06b87cd01e2 0x29bc57bc12b0f41)))))) (q (q (q (q (q (w 0x23843eb80610f6e 0xb442e683f308e2 0x10cc1f34a6f85a6 0x106c5374b13886e) (w 0x45c3dd8ae90f6e 0x3ce079878b138a 0xca208bc49f135d 0x24b40904a6f8622)) (q (w 0xab403f84350262 0x184c137897901fa 0x11842de87a10c96 0x1efc3c587cd0e5e) (w 0x2714007843901e6 0x24b62dd8aa68873 0x10e43db8adb0f41 0x192c09984be8873))) (q (q (w 0x37c2478888954f 0x10e43dd8adb8826 0x10e607987bf138a 0x3c258ac0a715fd) (w 0x248c3dd4b1781ae 0x1dca58cc0c701be 0x2c5c05380c115ce 0x2c5e20e80610266)) (q (w 0x2c6407882570189 0x4cc030841d162e 0xc9258bc009001e 0x1e8258cc3ad05da) (w 0x1efc21c87d3162e 0x3ce3c589c501e6 0x161221cc4950981 0x19343d049c58422)))) (q (q (q (w 0x4c1d94b17898a 0x2c5e1db8b168767 0x2c6e06082f107c9 0x2c5e580812d162d) (w 0x14943e389930eb1 0x2924c9c5cd0a36 0x35405b8225079e 0x101c45d8012963b)) (q (w 0x2c7e037832c9177 0x2bea590c5f914ed 0x150c52f4afb8026 0xe9c3e683b294bf) (w 0x255457d43b386ca 0x130c23883f30f76 0x2a5422c845f0766 0xb4409687a10c9a))) (q (q (w 0x1e2c2e682d30f9a 0xece58b843d1602 0x160254ac7cd15f5 0x37c18a4afb83de) (w 0x1e8e03487a2862b 0x37c1878b191175 0x29c07848bb80c2 0x2c5e06380f09603)) (q (w 0x12f258cc3cb15fd 0x192c4514b238926 0x257e2dd895e9147 0x2c961c5838d0c69) (w 0x2b2e16a82d31595 0x141a593c0a715cd 0x130a594c5e1061a 0x2e41664b2b8266))))) (q (q (q (q (w 0x2cbe1e7842a965b 0x15f2598c3a50b05 0x2c0a599c585071a 0xbc41914b038c76) (w 0x103c18383a50a3e 0x119422e8a95166b 0x2a1458e82cc966f 0x1bc3ac8af10ee6)) (q (w 0xc1c1d2832b00c2 0x142c4c94b3981e6 0x2cdc3e18b391327 0x117454a878b081e) (w 0x264c3c54b3788ca 0x18ec2b2857a9327 0xac5968afe9673 0xc8c19685b30616))) (q (q (w 0x106c17884e309ce 0x1bc184832a8057 0x144c28687590f8e 0x16f42a1802a8617) (w 0x2ce43eb402b874a 0xc2c26c88e10a72 0x106c1d2802b0f86 0xb3c16982d11326)) (q (w 0xae1d987bf05aa 0x1d603e80750251 0x2a5459b802b0f75 0xb32015c46508ba) (w 0xb32185c0df01aa 0xc2c20280a5061e 0x55447d40a581e6 0x13742f6897309ee)))) (q (q (q (w 0xb442868acb0b32 0x1f2c39582d3066a 0x8642e682d5059e 0x190c3d043358f16) (w 0x8642388add0e57 0x1f1c2ed84cd0bce 0x17a43eb85cd066a 0x1eea3e5c78b15aa)) (q (w 0x1f2c47dc3f31072 0x1f5c2e682d305a2 0x1f4c3c58ad50bd2 0xb4447d49938056) (w 0x23ee3c585cd05a6 0x18ca54ac2b10f41 0x2c52395c4710e56 0xa042d4822d0836))) (q (q (w 0x86447d8a950e56 0x2b542f487d70bce 0x1f0c01587d30f16 0x36c078402b9326) (w 0xb403082cc8e57 0x103c58e892b0e56 0xfcc25687bb0246 0x1efc07982d305a2)) (q (w 0x3043c585cd0766 0xc2c44482cc805b 0x3cc1e38b1d1082 0x1982185c02d08e2) (w 0x11403482cd0796 0x31c57b811d01e2 0x3cc18587bb1246 0x1e2c01684710182))))))) (q (q (q (q (q (q (w 0xac3b9802d8836 0xf5c3db402b887a 0xb3c169843d0056 0x11620d8b1a8057) (w 0x1efa185c44b07ad 0x1eda330c3b3159e 0x1efc2288661005a 0x292016c7d30766)) (q (w 0xf941f382f30b46 0x1dca052c3c70056 0x1f4c3c5802d164e 0x1eec3e583f28cc3) (w 0xcd43e385db014a 0xb4c16882f10f86 0xf9410c8acb0fae 0x2b3c3db86610056))) (q (q (w 0x1e2c2e6802d0ee6 0x106c1d987bf0fa6 0x1efc3e98acf0f6e 0x4ac08f402d8766) (w 0x31c23887a10562 0x238449183f30fae 0x173407982d305a2 0x2961d987bf0f16)) (q (w 0x2bc43ac825b0f41 0xcd610c892481e7 0x19861d98ae90f7d 0x16fc57580c11371) (w 0x1efc3e180f30ee6 0x1eec016802b0766 0x19843db40f3814a 0xe1617883848767)))) (q (q (q (w 0xb42dd84150766 0xac05287bb01e6 0xb614c824a8057 0x1e82052c3af0659) (w 0x100a079c02b04a2 0x126420143b3879a 0x16cc2714661879a 0x13a458484e28e57)) (q (w 0x12f23c5c5a10b66 0xedc19647c3876e 0x1f2e05c8b188f8f 0x183a3e9c6471131) (w 0x16ec2fa85430c76 0x22262f289288faf 0x230247dc1d502c9 0x23061db86470a3e))) (q (q (w 0xbea032c0650649 0x248e1918a8506d6 0x1b8a492c82f0489 0x1f94009800d002e) (w 0x24ae1de83f89253 0xbee01a83e105f5 0xcf24c9c5db09fd 0x289a1b0c3610842)) (q (w 0x176c2834a278bc2 0xa7444d4a958abe 0xdc0b24acb8536 0x2b3e09889ac806f) (w 0x2b5605680b50cbd 0x3f2483c44b120d 0xeb4009427184e2 0xacc0464add8746))))) (q (q (q (q (w 0x76c13681b8811b 0xd820edc6130c1e 0x8b430280210cbe 0xe121b0c22b0c0e) (w 0xf3455043858b82 0x9c408e4aa18bba 0x23262f488c895d3 0x11a2575c27f0c0d)) (q (w 0x8c410c821d004a 0x2202234c3d5045a 0x269c0ac488188be 0x1a2c32d867b0196) (w 0x7143054af18d1e 0xfe257bc27f0456 0x2c2606582450086 0x101258ac3750609))) (q (q (w 0x105439b4b1981c2 0x2cb620d88409637 0x1bc24b7c30d12dd 0x19243a64b378d6e) (w 0x2cee2658a169673 0xbf418689730e85 0x17845414b3d8272 0x2cfe02b89e29507)) (q (w 0x2bfa484c1611211 0x24425a0c3c7081a 0x10225a1c55f0bb6 0x18e631c8b458b5e) (w 0x2d1e2f484790c45 0x13e25a4c5db0c65 0x17745264b4b8a22 0x2d3612b8726949b)))) (q (q (q (w 0x1c7a1cac3950025 0x4ec1158b4d0502 0x2d3e5a6871f026e 0x8ba598c5651661) (w 0x2cc1174b51814e 0x243a5a9c1370276 0x107444b490f887a 0x2d5621e88ec912f)) (q (w 0x1c7a45cc2751171 0x8ba5abcb4d16a6 0x2d3438f81370276 0x144c4af873e96b3) (w 0x2486053892096b7 0xb2c5aec2750455 0x1c7c09b813b0256 0x7f43938299169a))) (q (q (w 0x2d8612d872696bf 0x2b145af897f0e36 0x4b424a84be92ff 0x2d8e2b3897896bf) (w 0xb2c38d8b2116b5 0x25fc115827504b6 0x1c7c09b8747026a 0x4ac5628299169a)) (q (w 0x2d3c3a6813b0e4e 0x25fe5a78b38826b 0x1c9a562c06f01e1 0x1c9a09ac13512fe) (w 0x4d609a872304a2 0x25fe1db84170989 0x28741ba858f11c1 0x4d62e58134943b)))))) (q (q (q (q (q (w 0x2c8609a8b3d0e6d 0x25ca59ccb570e65 0x1a419449738a1a 0x3545974b3d85ea) (w 0x22bc1e68394965f 0x37c4b1842b0802 0x13fc59e8b2f0dae 0x1d1c2f084cb061a)) (q (w 0x9121cac1350e6e 0x36c39b46d78b9a 0xe342b74747826a 0x1cfa59ec57d0b0a) (w 0x3c21cac513072a 0x2d4459fc12b167e 0x1c7c09b813b072a 0x96c38d4b51969a))) (q (q (w 0x144459f4b5196a2 0x96c38d8b59014e 0x238a59fcb510e86 0x2cfc3934b518b9a) (w 0x2d4c3994b3f8e8e 0x2cfc09a8737081e 0x10aa399cb4d0e3e 0x2d744af4b3f882a)) (q (w 0x10042d78b210e7e 0x1794070873f8806 0x4d439b81370276 0x1ccc2858b4d0e3e) (w 0x4ec3a3873e9643 0x1c7c09a8737026e 0x1cfe399850b169a 0x1d0c3a38a5909f5)))) (q (q (q (w 0x1c8c2e6873f0bc2 0x1cdc09e81391642 0x4e6399850b026a 0x1cdc09c840f1671) (w 0x4242564139826a 0x8bc09c84710226 0x1c7c09b874d0456 0x1cea09ec13b169a)) (q (w 0x1d3409c813d091e 0x4e65a781350e6e 0x21ea09ac1351635 0x2cc43d413d814e) (w 0x14441ca87428e47 0x2d8438d81350a16 0x1d1c1648726872b 0x29c4f18057026a))) (q (q (w 0x2d8438d8139045e 0x4dc5a6871f0276 0xb543644135872a 0x4e616a86c0826f) (w 0x132209dc2d50d89 0xb5436342c985aa 0xbee1b482fa85ab 0xe121cac63b1685)) (q (w 0x106c3e54385881a 0x1b0620a8b2e8993 0x1d6a362c4170f19 0x143451446c7883a) (w 0x4be10a812e8d93 0x1e8a38dc5bb14bd 0x16fc451471f883a 0x1cce28689f08e4f))))) (q (q (q (q (w 0x22ea39bc4531539 0x2844429473b882a 0x1d0e06087d08e7f 0x28e23a3c5db14ad) (w 0x172c495474d8c86 0x1e362ec8b088eb7 0x22da3d1c5bf14c5 0xcfc52e47cb8a1e)) (q (w 0x214e2ec89248fa3 0x140e28185a70a0d 0x2d1a283c50f148d 0xd143a348a38ba2) (w 0x22ee22988e48e8f 0x2012472c4531479 0x21ea492c5110a26 0x54426e492b82a2))) (q (q (w 0x5c50f49e3898e 0x278e28689e2943f 0x97c04a89e911b1 0x65c117822b03be) (w 0x175c10c88e3048a 0x8aa46cc13502e6 0x86446c8197037e 0x6c11748d982e6)) (q (w 0x8d4015821911b2 0x5cc28788d98332 0x14ac514c151098e 0x4ec2cc4a398a0e) (w 0x291e0ab822e947b 0x235252bc1351571 0x5cc1224a598c7a 0x297e1b583fa94bb)))) (q (q (q (w 0x9024eac5df13a9 0x13e2531c25f04c2 0x7840ef89019202 0x17d431f8b48953b) (w 0x288e4048a229573 0x16e62fa85df0b71 0x2c262a5829307f5 0x2c6e1db84170975)) (q (w 0x2c863c2824f0f39 0x312597c5130ed9 0x1202004c00f0012 0xf5a59cc68d0da2) (w 0x197c52b833d088a 0x8841224b43826a 0x23f41eb4b478192 0x6f40ad4b4988a6))) (q (q (w 0x2d3e09284b2969b 0x2d4e2e385cd0f3d 0x137426c81c50a81 0x5c00c4b578b26) (w 0x2d6638a8013001a 0x2d6e2ee848d0811 0x33a4a0c2b11281 0x33e1218241007e)) (q (w 0x12e023804b0801 0x24fe2f0830d127d 0x188a032c2f300c9 0x18925aec5ef08fa) (w 0x1af41824b61905a 0x11f423f889a96cb 0xea40064b67826a 0x18f44ea4b69876a))))))))) (q (q (q (q (q (q (q (q (w 0x12c41ab84ac96d7 0x251e09a894686af 0x193a455c1351155 0x4d4003464f826a) (w 0x194e09a8652800f 0x197a3ecc1350fb1 0x4d432a465f826a 0x196e09a865a8cab)) (q (w 0x1a42347c1350d1d 0x4d43454691826a 0x196609a86588d17 0x69a343c1350d0d) (w 0x4d444d41a7826a 0x1a4e09a86929137 0x26ca4e8c13513a1 0x4d456549b3826a))) (q (q (w 0x11a609a84689597 0x2b521b0c13506c1 0x4d45784ad5826a 0x162e2c5890a826b) (w 0x242e32d868502f5 0x15fa378c6550de1 0x198a0ebc1d70396 0x196c33f46638c9e)) (q (w 0x11fc3144af182b2 0x34009870e96db 0xcf25b7c7ff002e 0x165427c4b718cbe) (w 0x3942014b73848a 0x297a072c3cf0bca 0x544117436986d2 0x2d8e5b18ab294bf)))) (q (q (q (w 0x2dd62e385c91029 0x28e051843701f9 0x2bc221bc0e11111 0x2226115822d0042) (w 0x2332448c6531121 0x11cc36148cd882a 0x7842ad4b7788ee 0x115c059891683c3)) (q (w 0x2fc20d83e496f3 0xa41924b7b85e6 0x1da25bec2f307ca 0x2e062898b7f8422) (w 0x14c429983b70af5 0x2e1622583d89707 0x14c42e085191621 0x2e1e4048b118a6a))) (q (q (w 0x13fa5c4c5170a01 0x14d4299850100aa 0x1b0c35b83049717 0x2e3e0b98240971b) (w 0x2e3a5c8c1730335 0x2e4e2e48b8f8432 0x2dfa57ec0a715f9 0x17042714b7f8a22)) (q (w 0x2e5629a853105e2 0xd2c5b78125130d 0x2e543f2834f068a 0x14cc2bd83991706) (w 0xd2c10a8b590a62 0x261e28f8345069e 0xdc1268a890f35 0x15e427184e5028e))))) (q (q (q (q (w 0x14c40d681fd130e 0x15e65bf87690a6a 0x100a4c3c51f09c5 0x11e452580db082a) (w 0x2dbc22584a908e2 0x147c2bd8b830732 0xd3c1a583450a66 0x14dc318881d0a62)) (q (w 0x1f9440c82c70a66 0x166c2d085c10b76 0x15e640482bd0af2 0x13aa5bfc2510f35) (w 0x170429a853105e2 0x2e6620b84c2972f 0x5445cdc2570f05 0x1a9a5cec1fd032e))) (q (q (w 0x5cc47346a78172 0x65c0b98b7e973f 0x1da428781fd02a2 0x15e61088b9b0af2) (w 0x2d925cdc5db0c61 0x17842844b658cbe 0x20242cd84e48a13 0x5ac0a381510a02)) (q (w 0x14c4299819b033a 0xdc2714ba18a6a 0x14c40d6803789ca 0xb1c2bd4ba38a6a) (w 0x2e9629885330636 0x2dbc1f488e90fc9 0xb1c2bd8b83063e 0x62443d80a7174a)))) (q (q (q (w 0xd3c10887690a62 0x28543f983450696 0x15e440885330a6a 0x2e8c5118b9d05fa) (w 0x178c2ed879b103a 0x1404281859b0b52 0xd3c29a8ba1044e 0x1da429983450696)) (q (w 0x7f42bc88110422 0x2e2c1288182858f 0x2024272859b063f 0x5ac0cb814702a2) (w 0x14c40d981fd058e 0x15e440882110ed2 0xc7c28042c78a6a 0x2e044048ba30b36))) (q (q (w 0x89c0d98211058e 0x14cc29a85791022 0xb1e05687e48367 0x6cc2bc851b1021) (w 0xc7e30f85988367 0x2aca1a5c0c907ed 0x6cc3c145798bb6 0x27c16c41b384ae)) (q (w 0x11543614035806a 0x902559c655088e 0x6cc3d84b818b16 0x1a9e05f86a68367) (w 0x8fa4adc95b07d5 0x136a5c1c97307e2 0x20225c5c1c3038e 0x2e7a5cac50d172a)))))) (q (q (q (q (q (w 0x179443e4b9d8a1e 0x197c35e487d878e 0x224a5d0c303173f 0x19042bd48938ca6) (w 0x176331805c9747 0x198e18080cb1291 0x180a4a4c67b0d15 0x2c025d2c5eb088a)) (q (w 0xef441283d9018e 0x2e9e06d84009603 0x22425d4c4150801 0x147c4044bab815a) (w 0x2c3a5d6c22b02a2 0x1a4437b4b0f80aa 0x18162f48604975f 0x12a25d8c1470461))) (q (q (w 0x232440c4bb388f2 0x2ede0198164976b 0x129c22089470c45 0x86c11544a78bd2) (w 0x11ec2ab86229773 0x123c20584bc9777 0x2efe32c86e6977b 0x13760a982e509b9)) (q (w 0xc060ba830112e5 0x26e25e0c3b70b01 0x104414649b98b7a 0x1a2c0b88654851b) (w 0x2f162dd86169787 0x2f1e2f584210c05 0x2d225e4ca151021 0x19345e04bcb877a)))) (q (q (q (w 0x1ec40d985310a66 0x2f3612d87689783 0x181a3ffcbc10ffd 0x95c3d8482d905a) (w 0x2f3e2c684f89783 0x202409a8b11058d 0x8ac01081510292 0x172c3e685270f82)) (q (w 0x5cc5a342c78432 0x5440a48811026a 0x1f0411582c70042 0x8642e587cd0a4e) (w 0x2ed2163c29d0536 0xb1c13a82cb0c92 0x1ffc40e81b30532 0x1ec40958bc10f06))) (q (q (w 0x2c4608587c0858f 0x204417e851b0a05 0x20a45c7816b11c2 0x9443cd82c711c6) (w 0x207423c85cb0a66 0x1ec45e087830ffe 0xb1e3d8825b0ed2 0xe725dac2510f61)) (q (w 0x2f043c1439d889e 0x2e5e5cb880897a3 0x2eb25e9c0cb0ca9 0x190c4d6857d04ea) (w 0x6cc29885330256 0x1e6c5e887690432 0x1842163c2c7176a 0xb1c3d846118b36))))) (q (q (q (q (w 0x2eb612d87b0858f 0x5e433142c7858e 0x78c0f484f897a3 0x2334092871497ab) (w 0x1fcc38ac1230ffe 0x129a5ebc0a7058e 0x190c40c881d0536 0x145c2c088110c92)) (q (w 0x1f3429885330afe 0xe642e687ff0366 0x2f5c25684b106ae 0x5440a488090ffe) (w 0x8643e080db0456 0x2ed43cd82570f06 0x1da416387f30f62 0x2042253c7b104b6))) (q (q (w 0x2e3c0b585098a12 0x14d429985cd11c6 0x1ec45bf82c70fe6 0x2f043c18769094e) (w 0x1422253c7b104b6 0x14d4299816b02e6 0xa045e288188a13 0xd3c1a2853708ce)) (q (w 0x9d43ff84a50a62 0x8bc1a2c1511012 0x1e0c1e98219014e 0x2432253c4a71782) (w 0x129c16387f30e2a 0x129e3ff8bb50f36 0x2fc4958165172d 0x1da43c181ad014e)))) (q (q (q (w 0x54426388d8835b 0x6b457f88090a6f 0x2044128879b0a12 0xf1c3d88527167e) (w 0x1fcc25387e5081e 0x2f043c18769058e 0x96c16387f301b6 0xd1411641ad8f62)) (q (w 0x1e6c10c80b310f6 0x1ec45e0878304a2 0x3c21a2c76907a6 0x4ac2cd83e9063a) (w 0x103c20084030f62 0x11c41a287e5078e 0x129e0d682c70fe6 0x3f4027c04f0239))) (q (q (w 0x4ac25380b90d4e 0x1f9420784010f62 0x1fcc1a781b7068a 0x6b60d68471058e) (w 0x6b20dbc5bb09c9 0x1fcc06d87b104b6 0x2d432a41ad858e 0x20742258bb2858f)) (q (w 0xe6432486431032 0x14c4299857f0afa 0x1ffc0d6850b0366 0xd160a3887a8367) (w 0x6ce3d881b30fe5 0x14d429985111791 0x6cc5e681ad0a16 0x144c5c341b38f62))))))) (q (q (q (q (q (q (w 0x6cc3f28b951022 0x1da20d6c1ad0a16 0x66a0d6c1ad175a 0x6ce182803d0086) (w 0x6721a7c49516d5 0xdec1fc44a7804a 0x149e5cf8b148a13 0x28aa298c63d1159)) (q (w 0x1ac419e82e90842 0x69411185988a67 0xdf443c41a58a5e 0xfca29ac47f07e6) (w 0x111452146a7962a 0x2d1c2958b708e2b 0x1ed23b4c1730a0e 0x1e0e3d48789069e))) (q (q (w 0x6640ce81dd02f9 0x1e6e41a881682fb 0x2ae23d8c0430331 0x172c5ae47cd8562) (w 0xb3e1678a568fcb 0x5cc5c88b4d0331 0x1fce32d8b650cfe 0x1ffe0cc8b4d0335)) (q (w 0x295a404c1e90545 0xd3c3c34811803a 0x20663b787850ef6 0x226a40ec0170e59) (w 0xb4443c8a0906fa 0x17a45e5833c915b 0x207246cc47d08fe 0x22b240ec00d0026)))) (q (q (q (w 0x22b643c895903d2 0x324521c24f0f11 0x53452a81969573 0x17c411e829d0d1e) (w 0x290c3118b6d0b1a 0x196c32f833d06fa 0xfcc02080f31572 0x295617283bd0b96)) (q (w 0x29525aec647112d 0xc1252ac82506b6 0x197c35b809913c2 0x17a41be833d0d86) (w 0x2d724f0c04110f2 0x1dec3c28b6b825a 0x111c4f08a5516ff 0xf641ad843d01e6))) (q (q (w 0xb9441285cb07e6 0x24424f0c3bd07b6 0x29562ed856d0576 0x197c06487831641) (w 0xf641ad80f3067a 0xef41ed82e50082 0x2e1e1db83228f07 0x2e5620e8b8f8a36)) (q (w 0x220c3da863d16bd 0x4b424a87c296bf 0x2e5e40f87c3883a 0x27841ec843d16d6) (w 0x2a3c46d4b9f877a 0x17d42ed863b10b2 0x1cf440188010ff6 0x20943c182ff173e))))) (q (q (q (q (w 0x111c21e85cb07e6 0x6b41de83d913c2 0xbfc5c7877e8f07 0x32440c4a8f85fa) (w 0x1074547833d0cbe 0xb7c07987830ef6 0x172c1f9804106b6 0x278422382e5104a)) (q (w 0x20d41de83d907b6 0x206610f868e8f07 0x141c2cc814d0ab2 0x2dfa4f0c4c70e66) (w 0x107442f4a8f84ae 0x1e0c41a8a8e90bf 0x1e0e1de83d9087a 0x1c0d2876916c9))) (q (q (w 0xcec29685990132 0xb943c1852f0672 0xf641ed835b01e6 0xef42e583f30082) (w 0x147c2c241a5904a 0x2ae452b43398a86 0x3cc020835b0ee2 0x172c1f988250f07)) (q (w 0x29b42814ab9877a 0x8f40b987ad0a32 0x1dc43d5824f0f12 0xef42e583f305fa) (w 0x74012819902d6 0x1eca536c8251572 0x24b255cc7a916be 0x19ac0664b7f8bea)))) (q (q (q (w 0x332335c0f30d86 0xbfc0be86850cba 0x33602084470cd6 0x1f0c40a8885171d) (w 0x1fec28c8a948cbb 0x5cc32e87f91006 0x940cc816b019a 0x20943c18003003a)) (q (w 0xbf41ad82df087a 0x29b41de85cb07e6 0x19760ad8196819b 0x5cc52b80250331) (w 0x1074094466b9022 0xf6406683da8f07 0x2a3a066c1a5077a 0x9443b747c3887a))) (q (q (w 0x19fc35782e8910b 0x33441a87c294db 0x1e6a066c3bd07b2 0x282440d864116fe) (w 0xef42e583d9087a 0x69406687fd100e 0xbfc0b7889a819b 0x129e00e84a6834b)) (q (w 0xef41ec844d0199 0x1e6e0588ab2819b 0x4b43e1c43d16b9 0x6c5104ab38f52) (w 0x2d7622b87b29443 0x2c44484ab39566 0xfcc020809501e6 0x2dfe41283bd0b96)))))) (q (q (q (q (q (w 0x2e7e00d80210339 0x2d743d4843d16bd 0x2d7e28d8a9496bb 0x2242559c2571565) (w 0x2eb62e583f30082 0x2dac3d44bb581e6 0x15c4418b0096d7 0xcf42f789e09783)) (q (w 0x66417084d716ca 0x19fc32f83d70ffe 0x5cc5b249e18cb6 0x26941b989e1178b) (w 0x4b4231845b1782 0x2ed43d787a916d6 0x2acc1eb8023012a 0xef41f9804101e6))) (q (q (w 0x172c11380cd104a 0xa0c0f4868a93c3 0x251443c8959137e 0xef45d649458f66) (w 0x25125b5c0f3104a 0x8c32a89e10f5e 0x33404a8ab307ae 0xfcc02080f3044e)) (q (w 0x251641283bd0b96 0x25124f0c1ff0d15 0x2d45d5494584ae 0x2eae0118b649567) (w 0x8c25d6c9450ee1 0xcf25dac149037e 0x18a4313837d0bde 0x224607988908bdf)))) (q (q (q (w 0x2f2613a87d30f55 0x874117822d02a2 0xef41ec843d16d6 0x2f5e0a88a56979b) (w 0xfcc02080c910f6 0xf6c1ad88250b96 0x1ea25ecc3bd07b2 0x2f360798bd9179a)) (q (w 0xb941188bc90f51 0xf6c21e8bcd029e 0x2eb25e4c3bd07b2 0x2f265d68bc90166) (w 0x2534237845b1039 0x192c2ff8a8f083a 0x20760d6877b116a 0x10741db851f0645))) (q (q (w 0x251440e8bc8951f 0x8c40e38540979b 0x2f625edc1510e06 0x1e525ecc87b029e) (w 0x9d43e98bdd84a2 0x8bc11681510fa7 0xf6421e8b6b043a 0x1f4c1184bdf877a)) (q (w 0xf6c5ef814f05ca 0x2f641de83d9087a 0x22c02e47d381e6 0x2aea5f0c19d17bf) (w 0x5242764be38536 0x2cc3e94be58432 0x1e4a3e9cbcd1792 0x3cc5ec8be784a2))))) (q (q (q (q (w 0x2f960a88be497d3 0x2f343e980b317d1 0x28845b247d39792 0x8f411c859909e2) (w 0x256443c837d110a 0x1e1404a8bad0bd2 0x1044a280f3019a 0x20941de85cb07e6)) (q (w 0x9e445642398fa6 0x8b43d984f1888a 0x53c0a48b6b043a 0xf641ed835b07e6) (w 0x22b2442c5cb077a 0x86c3d9844504fe 0xfcc442822f0462 0xf641ed835b0b96))) (q (q (w 0x9443ce4885877a 0x87411684f1115b 0xf6c1ad85cb07e6 0x13c644283bd07b2) (w 0x22162958879102d 0x1a0c0be84470349 0x5f60ee8bb50d16 0x8bc0cc819d0436)) (q (w 0xfcc020814f003a 0xf6c1ad88250b96 0x13c20d2c3bd07b2 0x2dac10e822f0292) (w 0x172c44280f3034a 0xfcc02080f31566 0x6962e58825077a 0x8e40d280b317b1)))) (q (q (q (w 0xe820d2c0f30fa6 0x12a4092837506aa 0x113448686cf07ae 0xfcc02080f30cbe) (w 0x209404a83bd0b96 0x1afc37a81e08473 0x5cc224862906fa 0x6641eb8991047a)) (q (w 0x6c0118021173e 0x3cc0668b7f0472 0x28241de83f3104a 0x189a0f0c1a50b96) (w 0x78211cc5f104be 0x6960d283bd11de 0x145c2af84cb1325 0x3cc0a78bd683c3))) (q (q (w 0x18042a044f186b6 0x1bb452b87031716 0xf641ed835b0cbe 0xef42e583f30082) (w 0x8bc2ca8231104a 0x6640be819c8a83 0x8bc10d8541003a 0xf6c1ad80f309e2)) (q (w 0x172c1f9804107b2 0x16620bec825077a 0x1abc17f85f3026e 0x9dc17488df0d52) (w 0x8b40a8897b088e 0x5f4001821d045e 0xf641ed835b01e6 0xe1de85cb07e6)))))))) (q (q (q (q (q (q (q (w 0x5f63cc82510f5d 0xe0d280cd0006 0x1e7a10dc5df0495 0xaca125c7b504a2) (w 0x13c60d682ab0e52 0x114e22984450d85 0x139a2a0c20113c1 0x6622f9c5430a3e)) (q (w 0x1a2c2a081dd00ba 0x2ee20eec0f30caa 0x9ec304460184f2 0x220c5c746838bda) (w 0x1dfa357c7a90f5a 0x1f4e16f877b172a 0x66a442c58d04d5 0x1e043cd494597be))) (q (q (w 0x2ace04a889093c3 0x2512001cb7f0005 0x5b4345494581e6 0xd6c52b4b6b832e) (w 0x1b6a5cac3d907b6 0x21ea212c42504c6 0x2e525d6c0b5029e 0x2ed65d683bd1256)) (q (w 0x182a5dcc0f317c1 0x114c5a183d706ba 0x2cc5da44538caa 0x2ed606580c901e6) (w 0x1e045e4c2570f5d 0x95c20e877a979b 0x25140918bc11602 0x15c1eb8a5706aa)))) (q (q (q (w 0x1fcc03b879b02e6 0xef42e583f316ca 0x32c06486550cce 0x2502333c0f3104a) (w 0x1dec3bf8b018bb6 0x31c3c1871697af 0x1e1c2cd89408e2f 0x1c5e38b87270c1e)) (q (w 0x200c3bd885b1001 0x10f45ae85e70e2e 0x135c26883d70b32 0xef42e5805d033a) (w 0x14e4053882501e6 0x444085808a89a3 0x95c40e87848117 0xc4128bb51782))) (q (q (w 0x2d942ae85068e2f 0x1662393c65f0dee 0x1dea133c24104ce 0x2f063d4881d84ae) (w 0x17ac26b81030c11 0x2d940b98769032e 0x1f4a081c5cb07e6 0x1abe17f86af04ae)) (q (w 0x172c1f982fd0206 0x3cc41280cb0192 0x115c1eb82df1176 0x27ac3934103877a) (w 0x49c08c47d396ca 0x5cc0d0865c93d7 0xccc1af8b650cce 0x172c1f98a57065e))))) (q (q (q (q (w 0x32432d867f077a 0x199e41280cb01e6 0x1b6a506ca0d0f01 0x8ec0ad85990346) (w 0xbfc4a28bb9026e 0x28343cd837506fe 0x10f408884470216 0x172c1f9866707ae)) (q (w 0x196c33f865f077a 0x209406580f30192 0x9041328118888f 0x2142a0821f14c6) (w 0x2d943f9817300ba 0xf5452b832f06be 0x2c02042c0f30caa 0x1dfc3c285f50c8a))) (q (q (w 0x1e6c12b82ff0f0e 0x2f0404283d716ba 0x3240798447179a 0xfcc5da80cd0196) (w 0x69441283bd0b96 0xa0c32e42658006 0xcbc0d9845302e6 0xf5c4db8a57010a)) (q (w 0x2ed4066826508ae 0x1af41de85cb07e6 0x32432d867f0cbe 0xc41280cb01e6) (w 0x1644080842c810b 0x7a40f58241128a 0x197c3678727073e 0x3cc5b2850702e6)))) (q (q (q (w 0x2e443b487170246 0x3cc06480cb16ca 0xfcc5da80cd07aa 0xc41283bd0b96) (w 0x1abc04282e1034a 0xfcc5da82fd05be 0xc41283bd0b96 0x1a2c44284d88203)) (q (w 0x8f411d814d09a2 0x25145dc8a1102da 0x1e6c1ba837f0116 0x44c08881050216) (w 0x195408083d7146a 0x6945da80cd010a 0x32c1de85cb07e6 0x3cc00188250192))) (q (q (w 0xb7c35787d28117 0x6945da808505fa 0x32c1de85cb07e6 0x3cc00188250192) (w 0x217c3c3408b8116 0x2d745e082570256 0x2ed404583d7087a 0xc41283bd034a)) (q (w 0x4062c886028117 0x77c26b81118482 0x150434981dd02da 0x26dc4df810313ca) (w 0x214045845707ae 0x32c06480f30caa 0xef42e58bb5019a 0x3340588003104a)))))) (q (q (q (q (q (w 0xe0018825176a 0xa042cbdd0f55 0x1134001408b923e 0x1040118ab28207) (w 0x12ac092805c83d7 0x295c19783550fe6 0x8c02081eb01e6 0x209404a83d707e6)) (q (w 0x33400183bd0b96 0x12a20f5c1030116 0x1f4c5c8423d962a 0x4941ba8b1500ba) (w 0x1af45bf84ad0952 0x40c1eb82e50cbe 0x7ac00181a501e6 0x10404580cd012a))) (q (q (w 0x20941de85cb07e6 0x22e31d89d48007 0x157c10d804d0309 0x18cc31a85b10ace) (w 0x2ec441040cd8bbe 0x40e2a1889904ea 0x4820c2c41d1585 0x33606c82b9019a)) (q (w 0x6620d2c03d0f61 0x6941fc803f0076 0x7ae0818084834b 0x200410dc1330309) (w 0xb7c50881eb0f66 0xf641ed843d11de 0x9960598471077a 0xdfe32386490f51)))) (q (q (q (w 0x22b43d941eb83d6 0x10f416f81eb073f 0x11e405983d907b6 0x1ba20f5c3bd04ca) (w 0xb9410e8bdb0caa 0xf641ed822f1406 0x5440d280b302a2 0x3cc2e5800303d6)) (q (w 0xc447d41eb877a 0x177c15589aa8063 0x10b6325880284cb 0x111e31f863d0f51) (w 0x10b6223842d0f69 0x2a9a223c9d50f11 0x32404d4453883a 0x2eb40838b950137))) (q (q (w 0xf6410c822d0f1a 0x2f1412244ab877a 0x5cc30f8a3c89a3 0x134232ec2450486) (w 0x17cc3d544d187e2 0x1abe2af8b9a8ccf 0x7ac07980b30955 0x12ac0a887228957)) (q (w 0x157c5c441eb83d6 0x7aa255c5db0996 0x13f20f5c3bd12f6 0x93c3cc46cf82e6) (w 0x191c3bd46e98f02 0xfc53687fe8e2f 0x41bd83f90076 0x1c9e00088df0e47))))) (q (q (q (q (w 0x1dbc3d8c2510ee1 0x11c438b81848fa7 0x237a3f9c77b025a 0x612410c02301e6) (w 0x11c41278793025a 0x93c323879290bf 0x2ac3cd485f90be 0x1fce42f87f2910b)) (q (w 0x1f4c42fc2571485 0xc3f98b2091f7 0x22c3b747f383d6 0x22e23c84710f0e) (w 0x22a4d5c44d07ad 0xc3f98b2110be 0x114c3b8408b83d6 0x10f423887f38ef6))) (q (q (w 0x29624eac3bd07b2 0x28d646d85db0ada 0x263251ec51709c5 0x28d43d6498d8192) (w 0x16fc42d888b0e52 0x114c3da488b835a 0x1ea2445c88b146b 0x1b3c445880310b6)) (q (w 0x283459c837b0702 0x2632445c47101e6 0x1eaa18fc221063e 0x16fc452860f0a86) (w 0xc1411d83f8914b 0x197c012801d0332 0xef409b831f0b32 0x740cc4a5988fe)))) (q (q (q (w 0x29b65a3865f004a 0x179c452c37f1149 0x1ad4536817314b2 0x1c9c35f868d067a) (w 0x2f2423f80f3077a 0x109c2e589d51116 0xf641ed835b087a 0x2e5c400488b877a)) (q (w 0x804093811493ab 0x7400f819d037e 0x9a432f8b67004a 0x4dc52c831f0be2) (w 0x19cc536816d02e6 0x1a5c19e86750d6a 0x275423f86bf0d1a 0xd6c44588170e4e))) (q (q (w 0xf641ed8427087a 0x7e07983bd0b96 0x1df43c384ab0efd 0x206c255880e822b) (w 0x95c3da4427900e 0x296601e87fe9117 0x29641fc4aa782e2 0x19e432980cb02e2)) (q (w 0x15462a8816494b3 0x1acc580c1730609 0x1a043548aa714da 0xcc419d853305d2) (w 0x8c07985cb0a67 0x16544fd86348d67 0x5cc36784fb0aaa 0x2540658a569643))))))) (q (q (q (q (q (q (w 0x172c19886b307f2 0x7ac00180f3077a 0x2c041fc46b38046 0x1ae400280c9168e) (w 0x120436886d314b2 0x3cc1de85cb0d66 0x1ace01181eb0006 0x1c8c1fc809514ad)) (q (w 0x1ace359832f06f6 0x1e1a580c5330901 0xef4359488b9116 0x28f2359c02301e6) (w 0x21142dd8a3d8996 0xa9a422c77d0efe 0x6b40dc42a7835a 0x231e0d688c68373))) (q (q (w 0xa1a152c1ad0549 0x6b447b4287835a 0x21960d6886491ef 0x25e2159c1ad0565) (w 0x6b446d4979835a 0x26260d6898891b7 0x742006c1ad0019 0x6b400941d1835a)) (q (w 0x5e0d680168027 0x1e8a4bac1ad12e9 0x6b431547a3835a 0x29de0d68a768c57) (w 0x2aa23a6c1ad0e99 0x6b451d4aa9835a 0x1cee0d6873a9477 0x2320edc1ad03b5)))) (q (q (q (w 0x6b456e408d835a 0x2ce60d68b6895bb 0x2d8a50fc1ad143d 0x6f434941ad835a) (w 0x87c33d89dd0a82 0x1e340d28aa70366 0x296435a8bab037b 0xc1233dc023077a)) (q (w 0x1418f81370d76 0xef44228bc90cf6 0xfc423f82df01e6 0x4de2e5801f0d66) (w 0x10b455c885b17ad 0xf5c21e888b0bea 0xc0f5801f0d66 0xef42ff808b0b96))) (q (q (w 0x198c1bd879a863f 0xc7c0b98b21168e 0x1acc1eb843d141a 0x172c1de842d1116) (w 0x22c00f847101e6 0xc7e00181eb0bfe 0x32c04a80f313c1 0x1acc5e4879a8d67)) (q (w 0x172c1fc80950196 0x11fc0f5801f01e6 0x22c1eb8003063e 0x2d82359c3bd0bfe) (w 0x179c2ad8599046e 0x1aec45282d50dea 0xc140cc89dd0d6a 0x400d8021173e))))) (q (q (q (q (w 0x2d9435a81bc8003 0x3cc2e5800114b2 0xf5c21e831f08fe 0x2f2435983f1077a) (w 0x7ac2ff808b003e 0x7ac00f80ab0006 0x1fcc00185ff0116 0x11c41de83d7087a)) (q (w 0x1502000c00303d6 0x195402e818d139a 0x6fc4f5418d81e6 0x17c413481dd0a82) (w 0x6343ff823b0b32 0x1c3398655169a 0x6f6079864f0cee 0x1a3c5dc81090391))) (q (q (w 0x9040b6818900ee 0x196c2cc85f10c3e 0x27bc333418981e6 0x85c11d8197028e) (w 0x22409342378b7e 0x5b40e180770232 0x9a40ce819b09da 0x8dc2cc81890be2)) (q (w 0xd541ae835f037a 0xb7c0538bc9067a 0x1c339865f07aa 0x21140798023012a) (w 0x197c33286750276 0xfe404a80cb14b2 0x416f8023026e 0x7c07985cb077a)))) (q (q (q (w 0x11f42ff81eb0116 0x6001831f08fe 0x134412086210d9d 0x199c1478233042e) (w 0x2f240c68197028e 0xc7c23f80a70b7e 0x193c33b87ff05be 0x172c5a380f30cc6)) (q (w 0x7c011800102e6 0x17fc045800303d6 0x22d4325818480ef 0x11c403b877b0ee2) (w 0x221203bc00303d6 0x198c03b83d7179a 0xc7c23f800102e6 0xc2e583bd003e))) (q (q (w 0x17fc04580f303d6 0x1de10f82668003 0x1b6c2a082370b31 0x17fc3ff805d00ee) (w 0x193c33b86550cbe 0x80c0ce408981e6 0x56c08c812500ba 0x1b6c13481a304c6)) (q (w 0x2240b6823b0b32 0x1c339865f0bfe 0xd7c079864f0cee 0x2eac09d833d07f2) (w 0x11cc23c84770cbe 0xb7c05380030002 0x8c52c869507aa 0x3cc0f585ff0116)))))) (q (q (q (q (q (w 0xfe2003c5cb077a 0xef400380cb0cf6 0x22c07981eb0b96 0xc00084770bfe) (w 0x1f343bf40079792 0x1662044c7710f0e 0xb54352812793fa 0x5b418286b50d7a)) (q (w 0x25c5a3898d07f2 0x22400380050192 0x11c40f585cb077a 0x11e423b85ff0116) (w 0x902003c0030002 0x13ec2ae859503d2 0x17209bc1730d9e 0x11dc19e8355169e))) (q (q (w 0xf54001800108e6 0x193c33b87ff14da 0x3cc2e58b470cc6 0x22c011817303d6) (w 0xccc33541898bfe 0x5cc5a386630312 0x22c07985cb000e 0x41de89ab0bfe)) (q (w 0x600083bd0ca2 0x5b404b81271319 0x1a940118a6d0cbe 0x2ddc09c8727000f) (w 0x11cc23c8477067a 0x4e612b87b2824f 0x42425941898f0a 0xd740c4818d8c16)))) (q (q (q (w 0xf5400081eb06aa 0x80e4db8816837b 0x172c1de81bd024d 0x80c07981eb0006) (w 0x632093c00107aa 0x20840c6c35506ba 0x410181270116 0xf54001847308ee)) (q (w 0x6f60e2815a824f 0x49e1de81271355 0xb242cc82610445 0x1c540de86770cfa) (w 0x26dc4108429178e 0x1401183d50116 0xc0f58723034a 0x16620dec5cb077a))) (q (q (w 0xba404b86a90592 0xef441084291686 0x22c07980030b96 0x142204bc1bd0046) (w 0xc0de80971566 0x172c0f580230dd2 0xec3ff4097877a 0x2d340d983f9007e)) (q (w 0xc141fc41bd834a 0x1ae40de8ab30447 0x120436886d30cf2 0xcbc198835d11d6) (w 0xc2e583bd012e 0x8c1ea808b03d6 0x1d442558744812f 0x25a11bc1410e82))))) (q (q (q (q (w 0xef40458ac7024e 0x1c9c29983f8812f 0xc2e583bd0196 0x3cc52b80f303d6) (w 0x8ec3918a568477 0x7ac2e583bd0156 0x8c04b800301e6 0x7ac0c483d5136e)) (q (w 0x6f4003423b8002 0x1b6433c82d50d72 0x8c24086d10da6 0x1c4758188800f) (w 0x8ec197833106ba 0x7ac00185cb077a 0x25c093800101e6 0x6f4442400787aa))) (q (q (w 0x1b0c34086b70162 0x3cc0f585cb067a 0xc1de83d70842 0xef400383d708aa) (w 0xef40038ac6812f 0x404b847f13aa 0x1c1eb843d024e 0x22ca04bc003077a)) (q (w 0x115c40b41278bda 0xef400383d7012e 0x63446f40078002 0xc239847701e6) (w 0xef418580230896 0x51c0fe8196812f 0x7ac5e68096831b 0x25e00081eb0312)))) (q (q (q (w 0x22d43c386450199 0x217c3bd876f0ee2 0x61c001847103d6 0x2f2c41040cd812e) (w 0x33423e847f0bd2 0xc1de845707ae 0x1b3c1c08136819b 0x4dc1bd8b00826f)) (q (w 0x296437786d1012e 0xf5c001865f11b2 0x7ac0798a2108ae 0x1c0b98b470cc6) (w 0x2f341de85cb019a 0x40f5818903d6 0x1cb2003c8350003 0x194400f4097801a))) (q (q (w 0xc1de80070116 0x26da000c00103d6 0x7ac47d400788ae 0x7940f1888e803f) (w 0x3360ee8b6a8117 0x1954267853d024e 0x1954066413781e6 0xa0c30440cd81e6)) (q (w 0x1a0c26d80cd0b1a 0x3362e581a5026e 0x22ec26b8bc70d85 0x33407986550006) (w 0xf5c49c80ab0162 0x7c00083bd08ae 0x6f622b860a826f 0x43c4a281df0221)))))))))) (q (q (q (w 0xddc1c181bd0212 0x1954345816d026e 0x49c0a6800301e6 0x33426b85cb09a6) (w 0xf5c49c80ab0162 0x400f8457077a 0x49c080878c824f 0x2ac05880cd09ae)) (q (w 0xef422b893907ae 0x1e0038001003e 0x88a066ca430ee1 0x1600280c90ed2) (w 0x5340d981df0d1d 0xc041fc821f047e 0x32c3c68171034a 0x1afc35b80050caa))) (w 0x172c23b847316ee 0xb 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,468429342667087913),(1,468426044132204585),(2,1182081069770233212653215566135950157812146180),(3,563007133865123881),(4,116560313360519),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,468422195707035689),(19,62871669684270893737582734),(21,1491011),(22,9076622340864584368191),(24,98967322140813),(26,7342691439533838475398),(27,604186074354943536044875022504),(34,125908847075509),(37,999917878961578119),(39,8191250673024153862279),(46,2435051291319650533380),(49,7674566190327676371077),(50,7969952820925654245509),(58,547234787033175139237883945096),(59,4353872999242873102374),(66,15301640246),(68,9335052399378812420148),(69,69827377356839),(70,77380661434355418943291554),(75,65894058146388948185825332),(77,26297162090371741957390355),(81,14161494171),(82,1044953874564677768),(93,7859128219301800099880),(97,38387453479846891496267846),(102,12885344308),(103,84024698282161779601981458),(114,999917878961954963),(115,1108004270019068039),(121,67),(128,68726725247027),(129,77380587539282838314983444),(136,37783285780997898615840806),(138,6641575533349660557364),(139,118761685901447),(148,118757323341969),(151,140200686092433),(154,10779756650938334606390874889960962898313741484036),(156,16912916604),(157,224307217989731),(158,81917307691044),(172,10773348923201055662084),(173,10773348927599370608644),(178,810742502202318980),(179,1026915284316102788),(180,1026919682362613892),(189,10847144907794660253702),(190,876598),(192,9076843046387410460847),(193,819750800968704134),(194,140752589668512),(196,16912449588),(198,797227850733527078),(210,35667148993257142550298631),(211,1806001728584532012),(214,77078356160925530878091426),(217,98531291680769657035685929),(219,9335115478367811158180),(220,102266259734690),(231,92369111253032),(232,633901773675207329297907171490),(235,1071984268623061157),(237,633901773896676362166604251298),(240,140203236565190),(245,468422195707027497),(252,67102983767830900373586054),(253,77380661294717441678770326),(257,16912310364),(265,936841641964216462),(269,140752589668545),(283,89618654216292),(284,572022030170824763),(286,98531217871284161563123718),(287,34088551759894),(291,531454996156563478),(292,1148544913472413864),(293,17046683702),(306,1148557008100139191),(312,119859586490514),(323,869298644079460514),(326,1013430876867526816),(338,106115691282594),(339,1148524020670759074),(340,106115690905654),(345,1148522920622260386),(347,8560329700476370092167),(355,119989023840511190087385094),(358,80273342496835),(359,3689691126247949647876),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(369,414377900129812485),(371,1459212463857246212),(372,1459221259950268420),(381,125359158239381),(384,463926292795170823),(385,1468220762757849094),(386,1468229558850871302),(389,563003285440184388),(394,999917878962151559),(396,1035945575865442438),(410,46733271162933),(411,184724061036560),(412,1153060608197394608),(414,15053020595190753755202),(416,923326993851793540),(417,138553499295956),(418,90713400713236),(419,932334193106534532),(421,4353854987594686193683),(422,986377388634980484),(423,140204712927415),(424,119860593524899),(427,53332622811168),(432,170161456337575601869779096912309474443270),(436,1153060606586691772),(439,1004367593928802374),(447,17249050720),(450,125908847091925),(451,1153051262550024368),(458,140204712976574),(462,563003284902903825),(463,16912449590),(472,972890232742617221),(473,9076798003793396162710),(498,990910679573102740),(502,77380587570808037050065044),(506,51682885550102),(509,1153060608667254972),(512,999917878962077846),(515,123709488226454),(530,15053110685878018875453),(531,747666814557536356),(533,1040450275608510614),(534,141304223744096),(539,999917878962200759),(540,9445881507354093682848),(545,69825498669088),(547,9445881522747390558262),(553,1139534415682830529),(564,230282539526695494737429979142),(567,1153045214162182304),(595,468412297619251205),(597,140203236565158),(599,1004356049392238624),(612,15369674899),(622,3837377684775725506565),(627,1062977070777794724),(632,140200551833772),(641,1071984270166769830),(643,495452590638030889),(659,30830597092504843537399812),(664,9408979023552627589310),(666,4686036009552672604239),(667,262474724200294771623815618598),(671,1639370194458083372),(678,77380034150470326601253037),(679,76473561146694288360972484),(680,76473302878739515617616004),(681,1135037413527748780),(685,1648378493358686254),(686,1648386740299874350),(695,1144045712428351662),(700,9408979019154983493822),(709,69825297104947),(732,77078356151936474907336882),(746,463924093772251215),(759,8275537590727082831315641160974398),(761,139103590449316),(768,68723436593188),(770,69827377856572),(776,9445872513900546457788),(778,9408812373322977894598),(780,35667149065308140458000406),(788,69826371108926),(789,9408947485158948569250),(794,1153061708313116862),(795,113260906021007),(796,631423777755100336306609701014),(807,1751936540138848260),(808,53332018872340),(809,1769950938648330244),(810,1787965337157812228),(811,414377898519330836),(812,1751958533056086060),(813,1823994134176776196),(814,67793203943234449202328811394956599318),(815,1842008532686258180),(816,1108005919353659542),(822,68010157747887788702957702),(823,426024),(824,3350807),(832,3350821),(835,1769972931565568044),(836,37480722203628425615786028),(837,1783483730447679532),(838,14499618272979467206722),(839,1819512527466643500),(840,1842030525603495980),(841,3910970979345934680080),(843,14794766178158820032578),(845,3187007),(851,807172572689305748030863581190),(853,3219781),(854,3252549),(855,1153061709118496958),(859,3252551),(860,3285319),(861,3318087),(863,14942340130748496445506),(864,15503909011),(865,14610298737421724516418),(866,125909182619784),(867,15503990919),(868,60480052568102),(870,3318097),(871,35667370430758767548620841),(874,3318111),(875,30239925518358),(877,15053110685878018850874),(878,80273342496875),(879,756685010740740136),(880,1026900988382969956),(881,954843394345042004),(888,1652857348336697348),(889,105562915258500),(892,1134987379439861884),(893,1143994578694602878),(894,963850593599782998),(895,819735405523927094),(896,1035908187637710950),(897,3984965149811403989012),(902,1139529467276443853),(903,1008886589873487968),(906,68725584339004),(907,1157564204535513140),(909,1153060608197230779),(911,15369773189),(917,9003074085041039106244),(918,810728206269186100),(920,3984965149812410720297),(921,59380540940324),(923,68726255427661),(925,125909182636167),(927,8117432152838212714580),(929,66498890031610684440100996),(931,1148544912331382946),(933,3837377668281373466665),(934,9408978994413287415970),(941,47834460635158),(954,1031443076219535496),(961,123705125666961),(965,70126147096801536703266948),(966,391858251249369095),(977,77380587633839737786450082),(984,12282396724),(988,9445804950009323200717),(990,77380587633871627382128813),(992,32989040254996),(993,139103321718877),(994,46734747664437),(995,1044958823105200264),(996,959359089606967336),(997,463926291520102436),(999,1013428676703101064),(1000,138553499295951),(1001,12080037940),(1002,454896551270432809),(1003,140204712960220),(1004,262468981064678267941168398340),(1010,69826371084375),(1028,1432213958185967674),(1032,30225949706249592599814150),(1036,14905446623357811671084),(1038,123158255108148),(1040,32040223973969267557703701),(1041,572025880072405054),(1042,51682885672982),(1043,563009333223923780),(1044,69825297276990),(1045,1153061708313116883),(1046,4612100383681993433110),(1047,51682885394454),(1048,531458844581601302),(1049,9445881522748330311893),(1051,9408839395470833500310),(1052,17114521813),(1053,69827377725500),(1054,10134519894),(1055,9002984002601855647877),(1056,972894631594729605),(1057,1130522268021465221),(1058,76471790025018298937933876),(1059,9445872512251077689564),(1060,1482792),(1061,139104663273524),(1062,119309091897396),(1063,9408979022452780179644),(1064,990910679573217461),(1065,423386197419933718),(1066,311992929939422362203222278210),(1067,977398228402831400),(1068,1148557007965880501),(1069,1148557007965921461),(1070,77077323035185857238147232),(1072,1148541614803321025),(1073,1013428673481703560),(1074,9445881510652762488994),(1075,14563410004),(1076,14563410006),(1077,9445881521099733975233),(1078,9335151507164830122180),(1079,14564196436),(1080,9003074083391570215081),(1081,12885344296),(1082,12952453160),(1083,442408),(1084,572025880072536158),(1085,30240126828564),(1086,123709488275639),(1087,968383332164452484),(1088,9003024536647971258573),(1089,14564196448),(1091,9445881522748867313852),(1092,2028404386586195586886435954900998),(1094,1026943867390058592),(1095,69827377872958),(1096,243207025469734916),(1097,3173137230899041058820),(1098,990910679573176468),(1099,140752589652128),(1100,1153060608197492924),(1101,262470492037476332793191841836),(1102,9408979019702189138082),(1103,9445881513402212679855),(1104,9445872513898734330044),(1105,572025879535558743),(1107,9076901584935490994326),(1108,47834460618772),(1109,2150190453584585897409895756611588),(1110,138551418126390),(1111,1044953874564694152),(1112,7181090856),(1114,98966851813428),(1115,468430992873914404),(1116,1153060607592603709),(1117,563007134804648013),(1118,1013428677844189334),(1119,572022030372397118),(1120,139104194699489),(1121,382843355278901268),(1122,140202833805520),(1123,77379554463061318557016224),(1124,69827377766453),(1125,74357940935342691024781490),(1126,968361890882420881),(1127,1044961022799683748),(1128,45633759518740),(1129,274854729019115366590001463342),(1130,9445881522749001547998),(1131,4685896383670841393178),(1133,1139514621721690274),(1134,32989040255012),(1136,572010484829143110),(1137,531458844581601318),(1138,68725181653069),(1139,3837377660034230853670),(1140,572010484829167686),(1141,69827377856604),(1142,50583239802933),(1143,53332018872373),(1144,423386199433461815),(1145,9445602264932790042685),(1146,1153052362061512877),(1147,77380550686333686760734924),(1148,1148555905367113890),(1149,442420),(1150,563017029805252677),(1151,81919790981188),(1152,35667370430758767011749926),(1153,563009333223923732),(1154,68725651431484),(1155,563003285440069692),(1156,9335097462319832539309),(1157,252559716987521837668862312452),(1158,53332622876704),(1159,121509256011858),(1160,9445881522749001547966),(1161,8560320698775009263749),(1162,68725651243059),(1163,563000534983155732),(1164,9371909852130196578344),(1165,1148553160883421371),(1166,53332153114644),(1167,53332153114677),(1168,990910679572062229),(1169,71637415128356456358346950),(1170,126459138875433),(1171,68725181423666),(1172,981901280825409620),(1173,454893802491289620),(1174,1153060609606852828),(1175,554007631661555782),(1176,9002984003701568995476),(1177,486445941139071012),(1178,9261373529272213880982),(1179,1153052362061488304),(1180,68725181661204),(1181,1013428126947508360),(1182,74357239914028594649227462),(1183,1040455223679320279),(1184,9445881521099733999809),(1185,35667370430758769628995631),(1187,314470321470415540720478142508),(1188,1319612968828518444),(1189,9445746396616225038496),(1190,9445872500154570481824),(1191,9445872513900344090685),(1192,9445746397715736682656),(1193,9445746394417134698656),(1194,9445746394417134690464),(1195,972891882009985093),(1196,69827377741886),(1197,4949452701291341344343972727504932),(1198,9076843046387409870919),(1199,1153060609606852796),(1200,8486457106854774095932),(1201,9076843046387410083975),(1202,972894631594852533),(1203,463926292258414633),(1204,9408911461862038323366),(1205,8302021240249378193558),(1206,9408852906269715513494),(1207,127008962699430),(1208,9408852906269715611798),(1209,56631627399206),(1210,9408947493955041632418),(1211,1040455223477846152),(1212,1139516821281816738),(1213,68725181661237),(1214,9076870068535266418886),(1215,1153045214430666912),(1216,77380661402821425928437922),(1217,9445881521099733975103),(1218,9261364533069014925476),(1219,1099008066820260036),(1220,77380661402821424854696098),(1221,490942942623146004),(1222,531472588946726931),(1223,8560262145932002394247),(1224,53332421550148),(1225,9408911461862038323398),(1226,1153061709319692478),(1227,9445881522747390746814),(1228,9445872510600199241915),(1229,7674777876553801015436),(1230,140204712845505),(1231,35667149065325183895003177),(1232,77380587633871627382005948),(1233,139102651064525),(1234,119860593524928),(1235,4353679326865501896711),(1236,1144034165945630846),(1238,1148524020469465248),(1239,122060287959175),(1240,563003285440167968),(1241,4649056922774018572332),(1242,9003002018649834405909),(1243,8389484636),(1244,1139531666433941652),(1245,972895730905170070),(1246,68725651243067),(1247,8389361723),(1248,9408965508355497582782),(1249,572024230804594735),(1250,9445795942808658911401),(1251,9408979022453853921468),(1252,13466600604851732316226),(1253,906210496653208160525018054702),(1254,572022027821965350),(1255,127008492937429),(1256,3099395315889445421062),(1257,1148557009711120606),(1259,58830852235300),(1260,1148557008100319422),(1261,1139542110049312935),(1263,4353679326866038972454),(1265,463926291520200745),(1266,68725651152941),(1267,122609976475774),(1268,4353900032388126400519),(1270,1148556459484610662),(1272,486445941273698340),(1273,9445701345220748083254),(1274,3837377684772437008389),(1275,1459212464192790532),(1276,1135029716073300092),(1277,860252403705200678),(1279,9445881511203122577584),(1280,486445941273698372),(1281,468429892825489444),(1282,17247993923),(1283,968378385771675814),(1284,69826908086366),(1285,572022031244877918),(1287,17249050750),(1288,17248010364),(1289,1153061707843354814),(1290,1071984270166999255),(1291,140203236540631),(1292,1044943978355630216),(1293,4686022498754260246607),(1294,38387748641262869798314016),(1295,981897982156251301),(1296,468396903785209861),(1297,1026940575633997924),(1298,1148555359436914878),(1299,127008023158934),(1300,3911173669917072728105),(1301,50583642480708),(1302,3837386693623241170985),(1303,869294795519344656),(1304,9445795929612170174575),(1305,1144020420103487504),(1306,9372085523860135051390),(1307,623995532539951399431013286036),(1308,463926290647785513),(1309,8043748802220791185540),(1310,1099008066954502340),(1311,269902968788186869195566759980),(1312,1837529677708247086),(1313,12886384694),(1314,1148553160413692070),(1315,454892702778163205),(1316,140204712566957),(1317,981902380337037398),(1318,1148544913472413846),(1319,9408947493957323702462),(1320,633902378211985196394940653766),(1321,1153061707843215536),(1322,1153061709319823535),(1325,1040450275608494216),(1326,4353895502396998885398),(1327,454892702778335252),(1328,38388006931716396070641746),(1329,531458295094239270),(1330,68725987065888),(1331,633902378211985201893505482950),(1332,77380661402821424921804962),(1333,1004420928631717972),(1334,67959174866354879753200827082698178566),(1335,8560329700475564785799),(1336,122609976574144),(1337,3837386691973973729321),(1338,463926291654434857),(1339,106115355779234),(1340,9076798001593969074199),(1341,8560262142083711697029),(1342,68726725247067),(1343,1108004270019068111),(1344,70126110225840184721735812),(1345,574474002033395896488501248134),(1346,1044953874766020741),(1347,70126110225840185393381574),(1348,3837386668332997222436),(1349,7969930297429825085575),(1350,1153061709319676109),(1351,125909182496964),(1352,9002961470857877422228),(1353,604181540181999570305777287332),(1354,1148545463832068262),(1355,1468220762757849127),(1356,4021840609817492029444),(1357,269901155104287026273338302525),(1358,35667149065299893718212646),(1359,4353895502396998729735),(1360,1148538315999994054),(1361,1148553160413692102),(1362,42374132388109497791028127430919815206),(1364,1148544911525945506),(1365,1044961020786016365),(1366,9445777926760882086064),(1367,7932856639454627004456),(1368,9076798002144061571255),(1370,950348591616041092),(1371,51682885648406),(1372,990897479594508384),(1373,572022030170832955),(1374,9003074085041173471396),(1375,572025878461734974),(1376,9076770979996407218326),(1377,1153045214564909216),(1378,972870438983221396),(1379,68725181661252),(1380,34088551882774),(1381,2576128490155799620174094440783916),(1382,9003002018649834406021),(1383,1148541612991152304),(1384,140754602811582),(1385,4501537032622733451317),(1386,15089819494550180372486),(1387,1153061707239112879),(1388,5704802357),(1389,15101255815),(1390,123709689569415),(1391,47834460618805),(1392,1153045214564941984),(1393,1013430876733325493),(1394,1153045214564942039),(1395,68723168157716),(1396,67103426629303556386209934),(1397,563017029805056045),(1398,9076870068535266394319),(1399,1148545463832297679),(1400,247607956756593339174915981316),(1401,1153061709118496990),(1402,69825498636355),(1403,563000534513369133),(1404,1153061707440578750),(1405,9445804952206936891567),(1406,81922005311538),(1407,1031443076219551892),(1409,140204713099439),(1410,8523368657784919343254),(1411,9002984002601856114836),(1412,1153060607593193645),(1413,9076798002144061571207),(1414,9335151507164830122148),(1415,9076770979996205637767),(1416,418867754385711137),(1417,9002997515050206584980),(1418,1468229559052197894),(1419,972865490375475223),(1420,9076770979996205891767),(1421,1153045214564942037),(1422,118209647952019),(1423,1044953874766004393),(1425,8302025743848535875744),(1426,1153061706366836926),(1427,81922005327925),(1428,1071984270166909094),(1429,9445746397715736690881),(1430,117112082702469),(1431,1144006672785416293),(1432,1153061707910340784),(1433,1153051262549876912),(1434,125908511531215),(1435,3006791),(1436,1013429776952729733),(1437,140203236565207),(1438,77380624464302782478155950),(1439,127008023134358),(1440,125908511531156),(1442,9261373532570748764310),(1443,531472588476825619),(1444,563017029335531597),(1445,4353927053985890770982),(1447,53332488618001),(1448,34088551882790),(1449,17047142519),(1450,121501739794485),(1451,110016824845891427021455428),(1452,981897982155816976),(1453,9408852905719624155286),(1455,140203236311206),(1458,30830486412040401280090116),(1459,2576128491667288936085707345477676),(1462,572017631654699070),(1463,1008926177124515936),(1464,262470492037476332790507159556),(1465,35667370430758766541848598),(1466,17047535735),(1467,119687567288493311217205314),(1468,68725181481013),(1469,14765695109),(1470,8117540287063663362181),(1472,4686004471159463534630),(1473,31133566525269388095316006),(1474,563003285440184340),(1475,1044958823105216708),(1477,468429893160902701),(1478,262474119257666047147430658054),(1479,1040455223477846212),(1480,3837386668332997222408),(1481,463904850171043881),(1484,9445746397715535364256),(1485,9445881521099197178046),(1486,3800484172986658979881),(1487,468400752277233669),(1488,25994783133581884581265412),(1489,9408911464061128679632),(1490,68726725238869),(1491,122060287959238),(1492,122060220711062),(1494,382836208453361669),(1495,1652879341253935148),(1497,572010485164728400),(1499,810742502202318997),(1501,4686022498754864357455),(1502,8302025743299115614368),(1503,1643872141999194156),(1504,15033172020),(1505,17613609726801645310645872814238875652),(1509,563017029469773901),(1510,876596),(1511,4538430527368699109414),(1512,4353900032387388465159),(1513,119989097627488584571437060),(1514,4353900032388126728239),(1517,901257829137542566309928443924),(1518,125357278396470),(1521,572022030170808375),(1522,172881056005563541084963187352185109266436),(1523,123158255108150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e0a044c0890f09 0x141c0b980771012 0x222093c5cb098e 0x11bc4d2408984ae) (w 0x10b422d8463025a 0x1ecc55c87a91106 0x11c41de81270112 0x222093c69f0113)) (q (w 0x6cc0ef86870d3a 0x87c11f814d06f6 0x5c40d2830107f2 0x1adc32a80cb0f1a) (w 0x1405585cb024e 0xf5c17080f305ca 0x7c00083bd07b2 0x1600181eb000e))) (q (q (w 0x8fc0a6829d16cd 0x1e340b881a5043e 0x11fc36186550196 0xb84055800508fa) (w 0x7c1ec83d705ca 0x3cc00185cb077a 0x114c3c240018002 0x2002c2570ef6)) (q (w 0x7ac002401f889a 0x421e800708e2 0x2001c003003e 0x4b400387b30f86) (w 0x600f80030f52 0x1bfa001c3b70975 0xa002c00d002e 0x5c37c4003883a)))) (q (q (q (w 0x5c0098700800f 0x18f4570401f801a 0x7ac5e680008113 0x49e10c878c8003) (w 0x14943e3413795aa 0x4c04b41b380de 0x151c2724097802e 0x3400b86de837b)) (q (w 0x7ae15d8ad683bb 0xaec0dc422391b6 0x986477866e8477 0x35c0408ae90241) (w 0xef4476866e8103 0xef409b42638002 0x99e2c8822a826f 0x1a09dc6910275))) (q (q (w 0x2b12003c00d0026 0x13d40bd4269883a 0xb26059878482f7 0x1f3a133c2670c0d) (w 0x139a16ac41d00de 0x6ca172c5210a86 0xaec0fd41b3883a 0xaee2aa863483f7)) (q (w 0x1e1a18fc525070d 0x88c42c433391da 0x113413142238c76 0x4c00686de86bf) (w 0x1c74111876a8707 0x11c4000845704b2 0x98a214c263087a 0x11343bd442d88ae))))) (q (q (q (q (w 0xa229c42904c6 0x11c421687850c7a 0x10a42298263087a 0x81410581b88007) (w 0x1ea20cfc525033e 0x114e3b0842984b6 0x4b422ac00106be 0x1dac1a787548903)) (q (w 0x133e0008876869f 0x1e721a7c001069d 0x12041a782530112 0x98c21e847108ae) (w 0x5ec2cc408988aa 0x1664269815882f7 0x197c32786db0cee 0x9dc083827d0136))) (q (q (w 0x21ec11683db004a 0x86401580b308ae 0xc0448235024e 0x108400085cb077a) (w 0x28d4401400384c6 0xc216881f06be 0xe2388263087a 0x1c12044c5250651)) (q (w 0x10942cc4107824a 0x2692131c65f09a6 0x98a1a7c49b0946 0xf6c117822d148e) (w 0xd7e47a84f084c7 0x2cc210c0010cdd 0x70c1318af0884b 0x8b41ec83db004a)))) (q (q (q (w 0x49c41280c910f6 0x109421684cf0432 0xc00085cb077a 0x772001c0f30842) (w 0x4c00241dd8026 0x98e12d87b4800b 0x91430f829d02f5 0x191c3d9417b8486)) (q (w 0x1a7414f44258c9a 0x13d4182442d8d0e 0x1a1430f86bb0b32 0xfc40bd82450486) (w 0x945b8417b88fe 0x2cc1ed822f06b6 0x11fc0bd83f90192 0x86400085cb08fa))) (q (q (w 0x8d401583bd024e 0x5ee26784210006 0x1954345829d0bdd 0x8e401281c30cbe) (w 0xf541ad8469045e 0x23c441280c90f8a 0x49c10c85cb02f6 0xc11a802b077a)) (q (w 0xef447684cf0842 0x29dc16540038842 0x86400088b082f7 0xef429785cb0b32) (w 0x600184210a5a 0x1602001c0f90cd9 0x126c31a43d58ad2 0x10860bb84f887b7)))))) (q (q (q (q (q (w 0x13a22ac0d10e59 0x29a44c4404f80a6 0x151417684e688d3 0x116c23180968903) (w 0x13462aa8502899f 0x134e2cd85a709d1 0x13b606b80d10df5 0x8f65bb823d11e1)) (q (w 0x14fa278c1e31365 0x231c0d944f5977e 0x12a2284c3b705aa 0xbf426845338d4e) (w 0x150603e809089a3 0x1bca0acc94902b1 0x122ccc0d101ae 0x2f922f7c49b0946))) (q (q (w 0x14e43984609829e 0x54426d461f87f6 0x15d44ba463d898e 0x8c445c87028aeb) (w 0x19962b085028cc7 0xaca333c54b054d 0x221a335c3950a96 0x160a336c3950cce)) (q (w 0x7b428146758ac2 0x138c2a884e88cf3 0x199c2be45518b76 0x199e554855f072a) (w 0xf642998ad50d79 0x13fa299c5cb077a 0x184c2b9859b0b3e 0xa642f381230596)))) (q (q (q (w 0xdd45b686230962 0x10fc1fd8b8d06fa 0x104299843d0892 0x11e4470882505fa) (w 0x74221fc5cb077a 0x7461de820716aa 0x1126152854b070d 0x11243b045338ff2)) (q (w 0x142c16585330a26 0x118c2378a228893 0x1fe407d841d112e 0x118c23783828a67) (w 0x3dc07d841d112e 0x9cc29985130ec2 0x29dc0e885f90b46 0x287a07bc449057a))) (q (q (w 0x17dc53b82ed1666 0x1c6c0e8c4e509c6 0x16ec265854312be 0xd4207bc50b01ee) (w 0x225c231845b08de 0x4ac07b873d083a 0x428580f3087e 0x1d8428987f881ef)) (q (w 0x15f41db85430707 0xe1a21fc50b0b06 0x25e439e88970c1a 0xb0c477843f0ac6) (w 0x142c1de80f7058a 0x16ec58640f78002 0x51438e85130e82 0x3da162c50b027e))))) (q (q (q (q (w 0x16b40e840f784b6 0x150c2dd895f0e36 0xe1c47787fa83a3 0x150c0e8828914ee) (w 0x1d142858765124a 0x41de80f704b6 0xe1e597880c81ef 0x142c16281d10cce)) (q (w 0x15f42a1880c887f 0x25e43b685630a26 0x142c1628a770cce 0x15b42bc44498512) (w 0x96c224843e8a67 0x25e453b889e887f 0x24942a1895f0512 0x11262fa87450a16))) (q (q (w 0x2054224825b0ec9 0x3de00080f7087e 0x95c33785130ef9 0x1df42898752887f) (w 0xb140e8843e8893 0xb1607b80010a16 0x10fe53b85630af9 0x1c8422489790a86)) (q (w 0x142c1628289051e 0xb1612d80f70002 0x3dc16282570efd 0x2c4020852681ef) (w 0x238441284a9012a 0x113423c83bd07b2 0x3de32480f6858b 0x1d2428981d1100d)))) (q (q (q (w 0x96c3b345278a16 0x149e07b80010a4e 0x1ff440d84791411 0x172c293864b0c7e) (w 0x192421f452781ee 0x1d9c28988070a86 0x149c144897904b6 0x4285880f0e92)) (q (w 0x7443b140f781ee 0x4285825b0e3a 0x4288850d0c92 0xcd443b443f81ee) (w 0x4288843f04ea 0x4288866f01ee 0x146c33340f781ee 0xa441538532887f))) (q (q (w 0x147c0e8452792f2 0xce61db833883a3 0x5ea299c1d10ff1 0x2b4c3c0417b854a) (w 0x15f42b189788adb 0x15e638d8a768ae7 0x15f42fb85611349 0x74c0e5836912be)) (q (w 0x132c272803709c6 0x1eac3d685bb0a86 0x142c0c385130a22 0x220c096850886d3) (w 0xc2433245098f52 0x116c23189a48b47 0xef447785088ccb 0x41b487570ee2))))))) (q (q (q (q (q (q (w 0xbb42a7436981ee 0x153e1d286748a13 0x41b485131091 0x158c1d2857a8ceb) (w 0x1c6c2fb81b9134a 0x19ee2a1872912be 0x15ec2be831b0cf1 0xbb433d88db0ac6)) (q (w 0x1eb4265890909c6 0x16fc28587290a22 0xc840cf431b8a86 0x8142be858513b6) (w 0x16b44af88db0516 0x1d5c0ae82e509ca 0x19d43d585430636 0x3dc000850b0e52))) (q (q (w 0x1dc20cfc3690b7e 0x3dc0cf837f123e 0xdfc3d082c485cb 0x14442ff819f1422) (w 0xb9207bc0f70002 0x26a207bc0f71092 0x6e20cfc55f0ac2 0xad40dc42c58a96)) (q (w 0xc6e2b08aec85cb 0x133a1b4c50f13e1 0x158e096889708de 0x8ea268c16b09a1) (w 0x145c55e423b856a 0x183c2d680368ceb 0x19ee304822a8cf3 0x8aa33ec26d0529)))) (q (q (q (w 0xcc27446838292 0x1a1603482f501e2 0x10da34ac411127d 0x147c2404437881e) (w 0x168e28d85a28903 0x2d1a352c6451281 0x171c43c46a78bb2 0x1b462ec898c8d67)) (q (w 0x60219cc6470671 0x146c18d41818bc6 0x1b4e16987d88637 0x17236cc5111721) (w 0x17fc422405d81e6 0x1ba61688b648db7 0x1b3a391c2d11021 0x88404d46cf8bae))) (q (q (w 0x173e2e78bba8137 0x199a001c00f0005 0x174c5c046678c86 0x1cc62ec8bd08e4f) (w 0x202168c2d11719 0x5dc54e400f801e 0x5de287863c8103 0x4d22b1c41d0ac5)) (q (w 0xf439141358bb2 0x26e1e2809a8c7b 0x3a391c28116f1 0x175c040400f8692) (w 0x1da615a87a28103 0xb123cdc12d08dd 0xb1630983fb0bf2 0x1f0e1d285690b05))))) (q (q (q (q (w 0x21b23e2c2991725 0x2cdc2ad47cd8a3e 0xeb41d1800c8f9f 0x29543b483948fb3) (w 0x221a3b4c63b0bea 0x7b40c147f39342 0x153e28d85a30a9e 0x24943b1850d0ec9)) (q (w 0x1db428888148fff 0x1c9c26886289013 0x12fa268c47911c2 0x2c8a314c45b0912) (w 0x74c01b47278746 0xb6201bc4cb0cea 0x14343bf41d38622 0x22343fd48118efa))) (q (q (w 0x236c4cc81b8906b 0x14343a248458b7e 0x157c4b448498e82 0x217e0a081450ea2) (w 0x4c00b800d05b9 0x115606b845490db 0xfca331c1510cc5 0x1aec35f8b150846)) (q (w 0x1aee2fb860e8847 0x220e22e846503b9 0x16f42fa87bd1065 0x22160d288908f7b) (w 0x24a2381c5130e05 0x233a445c45b08c6 0x6e2446c4cb0a32 0x1194002489183de)))) (q (q (q (w 0x57c489489f88ba 0xf0c46b415f8996 0x9f434748a588fa 0x20a426848b184ee) (w 0x10c1fa44d188f2 0x10e2ec80cb048a 0xd44009801705ad 0x4d217bc2f905ee)) (q (w 0xac10c81510292 0x119404b4135846a 0xf141a542f988ba 0xa740b688e28697) (w 0x9a609682689167 0xd8e1b1838d0025 0xd2c32e81e30d21 0xf1406486a70da2))) (q (q (w 0x70c10c892b0c12 0x269a1e2c87b0f82 0x8641e2865d8196 0x22e613a874a878b) (w 0x4b43238461112d 0x231e49987d48c8f 0x5443a589210461 0x23663488a4091af)) (q (w 0x5ea46fc2510f51 0x184c1fd85f90a96 0x2a4057865a82f7 0x9dc45883c50bf3) (w 0x22cc10c865d0ffa 0x1fe42a18674878b 0xf1411587d5028e 0x8643d4825b0ec2)))))) (q (q (q (q (q (w 0x16f407988df0f26 0x17e62fc88b0878b 0x16ec33a48ed8cba 0x23c610c87d48ceb) (w 0x7222dcc3c90b71 0x1cac57f407380e6 0x16f42a182f10a3e 0x2cb40b382328393)) (q (w 0x291a0b3c5a90b56 0x8744e8472b815e 0x9d411589098462 0xc0429c835d138e) (w 0x3dc4f181510e66 0x11741e483e29227 0x149c33649218b7a 0x19b610c8a5c8a4f))) (q (q (w 0x126c427889d0c69 0x16f40ee8883113b 0x24ce1588ad1151a 0x213c4af845d1445) (w 0x24fe54685f50b7a 0x29c24d81c91445 0x9d44bc87c103f6 0x2a342de8913127e)) (q (w 0x91406382b115a2 0x7ee10c81730b96 0x7ec00f845d1139 0x2a342de825b1266) (w 0x7ee1588ad10256 0x278c44ec25b0e39 0x24843eb82df0e82 0x7ec1a8874508ba)))) (q (q (q (w 0x7ee54682b115a2 0x1ef430980fb0529 0x26942d4845d0876 0xd3c2de8ad10c66) (w 0x16023dec5f5151a 0x221c0e68913874a 0x6e44d2854b0aca 0x1ef40ed82b508ba)) (q (w 0x7ec394834f03d6 0x2a342fa82270b7a 0x7ac2ef85ee83b7 0x7ee1588979035a) (w 0x1174002c2510009 0x2a342de81fb109e 0xd420fdc2b115a2 0x50c0a287250b72))) (q (q (w 0x16f41588ad103f6 0x1ef20a1c1db151a 0x76c0a187890572 0x146c42f4143844e) (w 0x149c546834e83b7 0x186c2fa8af303b6 0x3f20fdc1430b7a 0x1fc090811b086a)) (q (w 0x2b341f380b905ae 0x145c01b443587c6 0x28c08d40378a86 0x8b41dd89b48147) (w 0x20322dcc82f07ee 0xfc416589730af2 0x5cc5c982450532 0x4ac128879f0432))))) (q (q (q (q (w 0x17be3b68751102a 0x1ef630d81db0a4d 0x217e1dd859312b5 0x25c0dc849b03d5) (w 0xa3c14882890e42 0x12ba4a0c2b115a2 0x1554358863513ee 0x1364398850714da)) (q (w 0xac0b9873302a6 0x131c28685cb046a 0x12bc12686fe895f 0x3409282551266) (w 0x7c04b8351002e 0x117429c8b590026 0x271c097893f087a 0x1ef45688941109e))) (q (q (w 0xac42de80f7151a 0x12be12b878684ab 0x584427ca9309d5 0x12be12a84ae927f) (w 0x1e8c4d282b515a1 0xa4415381ac856b 0x1a4c02d8654835b 0x22cc0e0829b0d16)) (q (w 0x238c0cc86a70cba 0x5cc5ce850f02ee 0x8d401582190bb2 0x253c3ea47a382a2) (w 0x24b24a0c21902ee 0x1e8c5f349458bee 0x1d843fc87fd0ff6 0x23b443d47a38ef6)))) (q (q (q (w 0x23b62e882191166 0xa442a1851f0cf1 0x15a448946798b7a 0x19e422e846516de) (w 0x1cf42a182c312f2 0xb0e39e84cd0a66 0x16f41f580a70205 0x13ac5db83ea8207)) (q (w 0x25e453b83d48ad3 0x121c57942898512 0x1ce100807287ab 0x136426387690ff5) (w 0x16f406083eb05be 0x80641985390e7a 0x236c10085a91605 0x7bc56842018e7a))) (q (q (w 0x18345b783a50b02 0x236c2b3820108ba 0x25920f7ca8d0e7a 0x136c16f81471522) (w 0x80606084c709b2 0x146c2a780490655 0xe3c10087fb16be 0x304433816711aa)) (q (w 0x16f4443853901ee 0x29242b2808d074a 0x2dbc3fc83830e7a 0x7bc546885908ba) (w 0x14ca024c7f90706 0x236266873d051e 0xb120b3c4a303d5 0xac456841ef92f2)))))))) (q (q (q (q (q (q (q (w 0xb1620d870c8403 0x2112299c35105b5 0x5cc29b460d9612 0x19e647a82b28a6f) (w 0x1c3613a89090fa9 0x136c1ae8539138e 0x131c0a8830113c6 0x1243bd44db81ee)) (q (w 0x2b440b382e48093 0x14e4386888682cf 0xc044f1873306ba 0x14da172c0f702a2) (w 0x23b2386c15113ae 0x12bc3da476981e6 0x6a41048026895f 0x1c74499876c908b))) (q (q (w 0xf2c55a48598eae 0x31c476c3e701e2 0x9d43e085b9014e 0x172c2de8b7b02f6) (w 0x15022dcc12b0836 0x1c142a0c21500da 0x12b4489c3a5024a 0x4ac2dc843d1106)) (q (w 0x1d4c43b84790e3a 0x1d5c12b875710b2 0x274421e861e9267 0x187e07b8357095a) (w 0x172c289834b0212 0x7ea4a4c2751256 0x3c2a7494f8836 0x5ec22e84651352)))) (q (q (q (w 0x1ed43a888150256 0x9d44a48471129e 0x86429b87d50cba 0x5444eb85bd046a) (w 0x231a007c5cb0a26 0x184c41982750a72 0x5ee2fa81510b7a 0xe542af835f0f11)) (q (w 0x50a1afc51b0f7a 0xe641af81438836 0x16f40bd843d0952 0x274445c417b8a26) (w 0x2adc0d280950c3e 0x10f433180a710be 0x16f407b8357095a 0xd7e0a885cb0a26))) (q (q (w 0x1e5a0bdc17b0495 0xb94579844704ca 0x5ec238824b0bea 0x1dc2007c5bd001e) (w 0x3c0bdc4af04aa 0xd3c111400f9266 0x996546885b0e52 0x11741a781eb0569)) (q (w 0x1ca454685f504ca 0x12bc0f5c22704aa 0x3e0078265844e 0x282410c87690fa9) (w 0xad60a885cb08f2 0xb9620d8b7b11d9 0x1f403d889f03dd 0x1c241dc806d0122))))) (q (q (q (q (w 0x16f41288125145e 0x1ee23c835f0246 0x6410a807d004d 0x1ec1288724869f) (w 0x2adc06382e480f7 0x16f433180a710be 0x1ca409181510a26 0x3640368074888f)) (q (w 0xe64092870b0836 0x117423284a9134a 0x1ec3c48447087a 0x11e41af8123056a) (w 0x35c06882d680eb 0x2dec20d82e507ca 0x10d403f80a280f7 0x1ec05c80ed0e5a))) (q (q (w 0x1c840f781b1055a 0x106c12b812b16f6 0x12b421e807f8b7a 0x150438340a388f2) (w 0x12a404b8399024a 0x1fc21e845d08ca 0x11e4051812304ae 0x54c26386e880ff)) (q (w 0x238426f84d90736 0xeec16f85390e16 0xf941f681290072 0x3042cc874310a2) (w 0x12b421e8b7b0836 0x1ca423c834b0962 0x192051c5cb0a26 0x31c2cc83f505fa)))) (q (q (q (w 0x3b606083b90252 0x28c092870b0836 0x1d423c807f0ee2 0x53403940a39266) (w 0x24cc03a807e80e7 0x1dc40518a4280ff 0x3c03f893300ea 0x95421f8142801f)) (q (w 0x1d63d58741101a 0x12b421e87410b71 0x288a03fcbdd08f2 0x1174232809100fa) (w 0x16e410a83b900da 0x11e43a081250e26 0x1eac03f80850246 0x95c3be407580ea))) (q (q (w 0x3e00787ab00ea 0x10fc02484db0ff5 0x1fe43b0873d0b7a 0xf143d140498706) (w 0x12440185cb044e 0x1ea440e800f0f52 0x15541ed400f801e 0x1d63e783048093)) (q (w 0x15a203fc5cb1439 0x16bc148828f05e2 0x21649688990b5a 0x244a048c5430b7a) (w 0x10f444184ad0246 0x1d5c42c84790122 0x21439f40a3801e 0x13342de80f70bfe)))))) (q (q (q (q (q (w 0x2bcc0a140858a86 0x17ba0d8c4710bea 0xa242bc85850a2e 0x6c43da87511352) (w 0x119422e85430b96 0x12cc1cc817b010a 0x6c6042843d095a 0x16f444380370285)) (q (w 0x1f1440a40378a86 0x92c144819f0596 0x1c6451983ab0b02 0x1ed43a889a9024a) (w 0x119422e8543006e 0x5ec0d88123010a 0xa6c33d403784ca 0x21610c865d0696))) (q (q (w 0x24b42d782f10205 0x16041d582f68207 0x1c2c060820907d6 0x147c2bd4143824a) (w 0x18340a184b10732 0x40c04887290ee2 0x179c2fb86230aaa 0x172c2de892d0b5e)) (q (w 0x24601b84790a86 0x8ac32e8abb0c11 0x282410c834b010a 0x11741448004810b) (w 0x4941a7400588ca 0x54005801106a2 0x9d41488085000a 0x119422e8af508f2)))) (q (q (q (w 0x49400c40058246 0x15e400a800b0022 0x188c2aa8581042a 0x150c002895f0bce) (w 0x764013400588f2 0x9bc08d4027811e 0x9c10782950cfa 0x9d4042878901b2)) (q (w 0x28c43114027844e 0x257c38d85e70372 0x1c2c03e8845004e 0x1439489a5024a) (w 0x2bd423c85430b96 0x16091846508ba 0xa3c3908289012d 0x4fc4278720804f))) (q (q (w 0x188c2aa85810af2 0x257c2d685b10bce 0x11742a185bd004e 0x24fc0dc402788ca) (w 0x257c38d85ad0b62 0x1c2c03e884511b6 0x1ca43b889a5024a 0x48c1cc8005004e)) (q (w 0x117423284ad0952 0x172c2de8091087a 0x28c01b84790a86 0x2341614005801e) (w 0x143d48005001e 0x30443783e4800b 0x20bc0578884801f 0x8c42cb8219043a))))) (q (q (q (q (w 0x1eac3b881510faa 0x2adc1dd8840804f 0x21bc09480c70b32 0x4ac16540378182) (w 0x266c38540858562 0x12a409181250732 0x106c1f1408d895a 0x106c036832c811f)) (q (w 0x23e178808e8123 0xfaa051c1a70d41 0x19243ab40d98182 0x27da081c4a5000a) (w 0x46e5ed874b015e 0x197c58a81530f95 0xeec01c834b11c2 0x21443a1878905be))) (q (q (w 0x46c3b8824f001e 0x1ca407b886f16f6 0x12b421e81030a26 0x1ab435f86eb067a) (w 0x12c403f86c30d6e 0xd5c50287af0886 0x1eac2ff8a1108f2 0x172c25280050c92)) (q (w 0x1ccc2c689ca801f 0x6840a681c71716 0x8e40898bdb050a 0x1a6437586f5001e) (w 0x12b4258807f0d7e 0x1ebc502844306ae 0x144c2ff8a1108f2 0x1432487ab0206)))) (q (q (q (w 0x9a007c5cb094a 0x284423c80f7006e 0x1eac08185130bfe 0x3c092870b0b96) (w 0x9e25280050c92 0x16441ac8a1b0d11 0xde13e8a5f0e06 0x21bc01b80ed0ee1)) (q (w 0x42407f84a9114a 0x4943858027021a 0x11e450280f7001e 0x1eac08185ff1422) (w 0x172c25280050c92 0x4340858230801f 0x1f54484874a804f 0x1fc258403782a2))) (q (q (w 0x3b6504881a80ff 0x40e5bd878b07c5 0x3dc43782f10a3e 0x14324800f0b7a) (w 0x10f40078045094a 0x17fc5088479095a 0x156a085c4a5000a 0x20a4089c62303d2)) (q (w 0x104168411b8b1e 0x26920a1c3f307ee 0x9c0e581d5011a 0x16cc3b88165058a) (w 0x138c0a380330182 0x17cc0e485431242 0x192443782f10a3e 0x3dc2ff8a1108f2))))))) (q (q (q (q (q (q (w 0x3c25280050b7a 0x9e12d800f8216 0x236254810d1621 0x7ea085c0bf0e59) (w 0x43607b87b510de 0x5ee3da81eb0ee1 0x5ec0cfc0270219 0x2d5a0bdc027141e)) (q (w 0xbf41f983c31392 0x1494196832b05be 0xe643d5886f00de 0x17fc03f84b106ae) (w 0x9c079800f01ee 0x5ee2e5817b1412 0x166405c845d05c9 0xbcc17582d7134a))) (q (q (w 0x84c196807d00f2 0x1494092870b0772 0x48c394886f00de 0x3c2de80f702f6) (w 0x61c43b4079804e 0x6c632489c482f7 0x6c443782f1163d 0xcb20d8c5210a86)) (q (w 0x1bc178841b0a46 0x3c258839903ab 0x2343b841d980f2 0x9640d880270732) (w 0x76403c800f01ee 0x2f4a03cc00f02f6 0x18ec0cf408d8192 0x22c404d865a82f7)))) (q (q (q (w 0x5ea04dc7c101fe 0x61c337807908f2 0x11e40078263001e 0xbf427e407980f2) (w 0x1bcc490801282f7 0xbc405f83a5075e 0x1eac0e481b10992 0x3c07b802710de)) (q (w 0xca20cfc0790a1a 0x1bc26482f103a6 0x4320afc15f0836 0x2382086c61b0c76) (w 0x1bd4195811b05fa 0xe64437842300de 0x10c25884ad06ae 0x4343da847900fe))) (q (q (w 0x1ebc3b887890432 0x172c07b819f004e 0xac03c850b001e 0x223409f815e804f) (w 0x9c12c800e80ff 0x1eb428687aa804f 0x1e4007825b0237 0x24841d289a482bf)) (q (w 0x106c0ea825b058a 0xbc427185b305e2 0x150c03c850b0b7a 0x214a0afc00f02be) (w 0x26c48580a7162e 0x10c1a5829d0e56 0x8643da847909a2 0x1ebc3b887ab021a))))) (q (q (q (q (w 0x172c20d806f04b6 0x1e4285800f030e 0x13bc01381230056 0x964285807f02be) (w 0x9e0af800f00f2 0x3c013825b0f11 0x9c129800e804f 0x9e00682da801f)) (q (w 0x12021c31d07d1 0x16323800f06fe 0x10a203cc1310ead 0x25fa002c005001e) (w 0x191c002400f8262 0xe941d7800c800b 0x297c2fc87d480ff 0x123420883fe8137))) (q (q (w 0x13fc2a681b8821b 0x16b42fd85fd0302 0x190c2af8aa91736 0x5444eb415f8556) (w 0x144427b4181900e 0x6c62258606833f 0x726296852b1695 0xffa0e9c56112f9)) (q (w 0x2a1416b41d98b42 0x7be46883d883d7 0xcfc1d7856f03ad 0x5b45e141a98352) (w 0x161c2f688e303af 0x122422c84bc83f7 0x1f9c362880a8413 0xd7429f420f9002)))) (q (q (q (w 0x8562e989428427 0x140427f80550305 0x8c62ee86a4843b 0x92e3bb80f70ef1) (w 0x95600280f70dc5 0x5400580110e72 0x99618383fe84c7 0x992137c4110985)) (q (w 0x2552132c48b0822 0x28ec5c742858822 0x5c006801f05ae 0x2c62144c4110026) (w 0x3dc494428f8bca 0x16cc1ff42919496 0x8642eb8a5c852b 0xb0e10c86d6856b))) (q (q (w 0x762168c59b108d 0xe245d341d98b36 0x4362ee810c85cb 0xc76099848f0309) (w 0x169449a434f8c96 0xb44453860e86af 0xc4c4c9435f86ae 0x1234298437f8ad6)) (q (w 0x1b438343838bba 0x78402a84aa8737 0x178418481d280ab 0xeae13f868283a7) (w 0x1e3a1e1c12514c9 0x1e9a1e2c79101ee 0x143ee43db8002 0x51428243ed81ee)))))) (q (q (q (q (q (w 0x1ce42f0830d0282 0x127424b80968847 0x7aa124c2490853 0x1b0420a8323161e) (w 0x92a0f5c30d0bc2 0x1a1a125c779000a 0xc0c36986b500ee 0xda40e0819680ef)) (q (w 0x87c343414d829a 0x15744f486ef048a 0x1de00085cd00ee 0x90401e80991741) (w 0x2045ea86d9047e 0xf603b81730b9a 0x108a04cc5430ce9 0x29c43143038a36))) (q (q (w 0x2c00a86f28847 0x142c46744358022 0x233a21fc145027e 0x12741a844438a3e) (w 0x18ec4af4447892e 0x150c27544af8bea 0x12c60a2813f0b76 0x13bc09f84811091)) (q (w 0xd4420a83b289b3 0x33a223c4470bba 0x2b416344db8782 0x137e1e083d8858f) (w 0xd2424f80fd023d 0x10d409581b5002a 0x31446640fd8532 0xd4424c81210106)))) (q (q (q (w 0x44005801501fa 0x10d40958227035e 0x226a07ec29907a6 0x1cbc2c983bf17aa) (w 0x97c0e188ef0e92 0x175c10c87c1045e 0x3f41a984d90166 0x5400586fd107a)) (q (w 0x3143c140fd8022 0x48420083930106 0x2c00a8413091e 0x1cf2041c1af0022) (w 0x89c14c808301fa 0x5437e84350256 0xf4c005883d0022 0x7e41c9811c8107))) (q (q (w 0x227421a40c58802 0x20e0418b9301fb 0x476277843f1091 0x6be0a2813f0885) (w 0x6bc370870d1139 0x540058435023a 0x5404186e30022 0x10d2041c0110016)) (q (w 0x1c3407e41f984b6 0x2f540fd443f823a 0x181c444868f0b1a 0x1d242288af7137e) (w 0x2a4057865b0432 0x1cbc2eb82810f82 0x191414d875083f7 0x7f404082cb0d1e))))) (q (q (q (q (w 0x2e4c1d586d90532 0x96c07886df00ae 0x196c0fd873d0832 0xa043e080a9015e) (w 0x2c00a81ab052e 0x1d2439781b50022 0x2bf421a812b044e 0x10fc10c874f023a)) (q (w 0x476002811d0e62 0x5412d8a5d0dbd 0x8642eb80110016 0x10d4041811d018e) (w 0x4288889c823b 0x47439a81b5886a 0x117c4a540838106 0x7ee12886fe823b))) (q (q (w 0x4400580150106 0x95c3904083886a 0x1ce2041c4350106 0xdec50541b5836a) (w 0x17240b986cf09f2 0x94437f80830aae 0x10d412d86df0a22 0xa5e00880150016)) (q (w 0x6bc22381b50e69 0x259c06387410902 0x20c1b9813f048a 0x96c36f81730b92) (w 0x1cb412886ff0432 0xa5c37d843504ae 0x20e0058011002a 0x6d6322848d04dd)))) (q (q (q (w 0x9be27c8a9709ed 0x182a14bc44d0cad 0x110453e42cb88a2 0x110e2258902887f) (w 0x12fa223c13112a5 0x116425f44d986ca 0x13e6482893889ef 0x13f622f845906a1)) (q (w 0x10e632281310871 0x148620980db1179 0x1284204453185b2 0x150620a84048a6f) (w 0x249a2a7c4710d65 0x105c235455b8432 0x3662e280d88ad3 0x2c2a2b5c48b1615))) (q (q (w 0x4cc42e456f890a 0x16c605f83e88b1b 0x34e06980dd0df9 0x11ba06ec9150fa9) (w 0x3e421d45b98262 0x120e24184a88bdf 0xc4e2f083131279 0x75a2f9c2991061)) (q (w 0x1bc42ae45fd84f2 0x12b41bb83a08abb 0x12141d9460d8966 0x187e1868b8e8c27) (w 0x27fa2d8c2f30b61 0x239425946478c82 0x35420246638896 0x28ec183800c8ceb))))))))) (q (q (q (q (q (q (q (q (w 0xe2c1b280968cf7 0x116404b467d885e 0x1a2606a872c8d07 0x87c0eb469981be) (w 0x1ab617e86ce8d4b 0x172c359895d07e5 0x1dec45a81848d6f 0x1d20c2c47108f2)) (q (w 0x2afc065837d053a 0x61441283f30d66 0x3dc3c283bd0b96 0xabc2fd863080eb) (w 0x294c2af8183012e 0x176c554805515de 0x1dbc03a8787022a 0x14443bf84cb04a2))) (q (q (w 0x428585130892 0x92203ac1870e42 0x32e3908aa914a6 0x1df417e84c7033d) (w 0x16142aa85451246 0x1dbc2e683d3126e 0x1d43bc80cb0efe 0xf208ac3af030e)) (q (w 0x137428384fb12ce 0x147c3be84c7029a 0x1e043b98353022a 0x1dbc0b984150b9a) (w 0x1e1c065877f0a22 0xf60c380750ef2 0x25cc2aa82fd14a1 0x4560b985dd0a0e)))) (q (q (q (w 0x25c2aa86ad1541 0x147c2a38b310afa 0x14443b781150efa 0x18ac0c380cb0efe) (w 0x1d43bc85dd0852 0x83431541158e42 0x17743908429022a 0x1df208ac0750ef2)) (q (w 0x15540a386c90902 0xf40fe8975032e 0x1dfc0b98511022a 0x61c39084150196) (w 0x1d43bc87870bba 0x2ab201ec2510ede 0x25e42bc4075875e 0xbac04b40cb840e))) (q (q (w 0xf1c189861f0d2a 0x2cd44408682822b 0x45440885c1070a 0x28f208ac40b078e) (w 0x19f419141858a8a 0x1c1a0cfc9cf061a 0x81e1cc83b9169e 0x7541c28249887a)) (q (w 0x67c3bf85110ea6 0x67e28582f1070a 0x1a620eac06f14b5 0x126404b42af96f6) (w 0x7541d7838b06a7 0x67c4088449139e 0x4543bd419f881a 0xcc1f54115833e))))) (q (q (q (q (w 0x151c4758165087a 0x28f427487850a72 0x13bc2e084cd0db6 0x1022019c5170996) (w 0x1dda0cfc0e90bca 0xf920eac7790002 0x10545d343218642 0x92c33e82e4870b)) (q (w 0xb94207846685cb 0x92c252834906ca 0xb94290877a85cb 0x1dea172c24b0712) (w 0xb9426782498492 0xfae2f28ab085cb 0xb961db82e50685 0xd9422c83a3012d))) (q (q (w 0xd9423542e585ca 0x92617282488687 0x165c1e081d70489 0x10a63218af285cb) (w 0xe341c4882b0c29 0x119e2388ba6871b 0x166c1f182eb06a5 0xabc20084050716)) (q (w 0xabe20683c70492 0x7421a9c9e9153d 0x12a21c5c64912f2 0x1dec1cc844d08ce) (w 0x105416a806f0656 0x112408a87770a16 0x133e408824b061a 0x1f0c1248945012d)))) (q (q (q (w 0x32c1c580750b0a 0x150c28587210c92 0x127c04b44cf899e 0x133c3b845798932) (w 0x32e32480ca899f 0x1aea315c7210ee2 0x16143e180970492 0x1dc4324838b00ea)) (q (w 0x1c842a1851f0c56 0x15e41c2438b8b76 0xcfc12583070496 0x18ae06d8128870b) (w 0x92a33ec30d1751 0x1a455a468381b6 0x9ae10f826a8d33 0x1ab606d85790801))) (q (q (w 0x2b32215c0db0855 0x17744e942f985f2 0x1dbc0b987528d77 0x133c27d825104b6) (w 0x1df426385c905fa 0x92c186877f0716 0x15242bc44cf8ee2 0x1dec38b85628d8b)) (q (w 0x119e20a84668ac7 0x126420089af0d11 0x1004362835e8d13 0x1c1a1afc4cf0496) (w 0x15e41d8890d024a 0x133c12586830802 0xf1c17c43b18ac6 0x92c1d887771096)))))) (q (q (q (q (q (w 0xc9417d835e85f3 0x4941cd80db01e2 0x268c3bb890d0246 0xbe43448097075e) (w 0x1dc432484cf0496 0x92c20a838b0ac6 0xe14267824b08ce 0x159424e86ba85f3)) (q (w 0x74e28b81d285f7 0x2c12089c1130c4d 0xbac2bc4317862e 0x37c1578401064a) (w 0xabe206830f00c2 0x19d4356859b160d 0x1df426384fb05fa 0x1dfc26480b902e6))) (q (q (w 0x1a459f87530e5a 0x103c1e382af00de 0x1dbc2e6811501b6 0xabc085435f8f62) (w 0x1dc409580f10172 0x42e06d835f081e 0x25a157c5e10805 0x8e414f409788be)) (q (w 0x17a4313887903d2 0x47214fc6bf0d46 0xd421d435f8c9a 0x190c509403587c6) (w 0xe2e31d8a8c870b 0x224204bc459012d 0x29120e6c26d039a 0x2eba136c59f0b36)))) (q (q (q (w 0x2afc089823903d2 0x17442f4847d0fca 0xb9e00e82e68763 0x1e3938489000d) (w 0x8ca1e8c3d11195 0xa4e2e181610526 0x1d7a267c4650c2d 0x138a2b1c75d01ee)) (q (w 0xdc22bcc5c105ee 0x117c0ee40318062 0x4b4104437188b2 0xb5c28d83288413) (w 0xbac052461785b2 0x150c28f81b68ceb 0x5160a2813f036f 0x21e2341c6131671))) (q (q (w 0x60a344cabf03d2 0xe5c2f1804d03ea 0x802026c4ff0a06 0x118444542018c86) (w 0x34e07080d288c3 0x1422356c41d0f35 0x17641a545098b76 0x23e2e0808e8697)) (q (w 0x2f8a362c4171101 0xf342b746d38ba6 0x1d628f80748adf 0xe3230fc4110c3d) (w 0x16f4267438d893a 0x149e31f8526899f 0x19720e8c64903a1 0x177c0af465d8bb2))))) (q (q (q (q (w 0x14ae29588d882bf 0x7222efc5110d9d 0xd4414441c98b92 0x7ae0a081ea8513) (w 0x2dca0a6c50f0299 0x170408143518bae 0xd4e2eb83528207 0xa7a169c2d305c9)) (q (w 0x1434405429f9412 0xedc32342e59026 0x14b42b687988a1f 0xb7c563452d8a5e) (w 0x29c06382688adb 0xbf416f88a90eb6 0x1202134c2d50366 0x1eca018c5450062))) (q (q (w 0x1b6e07b86d784a2 0x208210dc64d0435 0x1b7e1eb83d9136e 0x11f423f86e988ae) (w 0x1b6c2f48bcb0d6e 0x428583bd0bc6 0x2b1a36dc4cb099a 0x14e451e46eb877a)) (q (w 0x50c2cd8ba50ddf 0x13bc000850b0d6e 0x172c1de85350996 0x1bc423e86e88de3) (w 0x2f2c26686eb05be 0x14d436d852d0bd2 0x12f223ec5cb077a 0x2b7c3c24007800e)))) (q (q (q (w 0x1a296c2df01ee 0x10f4018841d025a 0x11f429682c907b2 0x9a41db83bd01ee) (w 0x4e607b8138800f 0x158424983090099 0xbb40c2404d876e 0x1e09c8006830b)) (q (w 0x1ba209cc0ed0285 0x14d42f48bcb083e 0x1ba2164c5cb077a 0xef429a85e91796) (w 0x71c1d8441f8b96 0x107c19d8715174a 0xef42e580070a6a 0x28aa003c4ef099a))) (q (q (w 0x111438a8ba51536 0x782198c3bd0662 0x5c009800d05b2 0x142c026833b9352) (w 0x76c13484cb0002 0x7b410e404d800e 0x1e1a10ec57f0a02 0x8742af881f12f6)) (q (w 0x15140c2859b0b86 0x142c1de80f7009a 0x9a426583b70002 0x157c5d1404d800e) (w 0x1514018843d0666 0x178c18d833b05da 0x142c1de804d049e 0x9a426583b70002))))))) (q (q (q (q (q (q (w 0xf52018c00703b6 0x225a026c6410bf6 0x616099821b085e 0x13b409687830005) (w 0xe4bd8787016e 0x1bea0c2c64d0309 0xef438f86c70006 0xc402680f7103e)) (q (w 0x15b40d94003800e 0x4404881f000f 0x22a2018c3bd01ee 0xc6416f80530846) (w 0x107403782d50366 0x1444409405387de 0x402982c90ed6 0xd2400184cd01ee))) (q (q (w 0x1dc2018c0030062 0x14443ab825912f6 0x121c10d41db8f5a 0xc1de800103b6) (w 0x243c25d41db8062 0xedc1de841d0366 0x76c40985110ed6 0x1904001800101ee)) (q (w 0x47a018c031090e 0xcfc23641db8866 0x1074029812d0e4e 0x14443b5803107a6) (w 0x3dc00080031026 0x2022029c4570063 0x1b7c5a485e9118a 0x1f1c030831906e6)))) (q (q (q (w 0xf5c16f81b3151e 0xef41f7833100a6 0xc26683b70a16 0xe000841d0062) (w 0x28aa018cbcb0dbd 0x11145d2833109aa 0x1c17240538002 0xef407b80010ffe)) (q (w 0x298436f40078006 0x4b425e843d0367 0x14d45e5813908e2 0xef400080530bd2) (w 0x172c00384ef076e 0x1daa09cc61b083a 0x12ea10ec80b0a26 0x248c1b682fd06de))) (q (q (w 0x157c32088f70af6 0x107410e8139070e 0x3dc1e985cb04d2 0xedc000850b077a) (w 0x1402001c0070006 0x176c2d688f903da 0x4e61d38396800f 0x65c0e081bf0c09)) (q (w 0x71446e414b8296 0xa220dfc27f0c0a 0x187c0e9869505da 0xa3c37f41c189de) (w 0x1f7a0e9c2d905b6 0xc3d3421d81ee 0x277c0cb42598f4a 0x7a41bc852a84d3))))) (q (q (q (q (w 0x256435984a9128e 0x150c4c2895e851f 0x254a164c5bb0c92 0x1f8216ac48f09b2) (w 0xb963f780f7000a 0xc6e1bd837d0d65 0xcc61bc83770d65 0xcee3b580050eb9)) (q (w 0x186219fc48909ed 0xd262e4851102e6 0xdb625080db0cf9 0x1e121b7c4150c55) (w 0x20041de825711de 0x18ca1bec7b30006 0xc621c3c5fb0936 0x17e443d43978a36))) (q (q (w 0x190c4ff43b191ba 0xf2422c8ae287ab 0x160c2708552883f 0x1fc19244238b02) (w 0x3541e78970888b 0x1434500447d8826 0x2b2c33880ce8913 0x165c1df83c1067a)) (q (w 0x12ee1db88c4819f 0x92419683970649 0x1154179806916f6 0x1df222ac10b01ae) (w 0xc9428f82fd12e6 0x12428344d9865a 0xbc4175877d0026 0xf52024c17309b2)))) (q (q (q (w 0x1243bf851b1552 0xac410086430e42 0x2fc05c872d040e 0x1d4c09580f108a2) (w 0x1e1425d877b04b6 0x1ddc100845505f2 0x81e12483208093 0x5ac136804316bd)) (q (w 0x15c36c819b0efe 0x259c0a9855c8087 0x5cc0cc83010a0e 0x1dfc28d83d484db) (w 0x7f40ff877104da 0x186c08587790ee6 0x112410387d30086 0xf2c05c84c90efa))) (q (q (w 0xe6c3a9872d0126 0x15c037806900c2 0x111a021c777109a 0x193418e40938822) (w 0x14f45c58604840f 0x12b407f883a84db 0x3fe23c8441114a 0xe1218ec4790d11)) (q (w 0x128431743218562 0xf2e2e885348737 0xc3bb864d001d 0x186c321803c801f) (w 0x12a41ac8602807b 0x164c5a44359889e 0x5cc288894709f6 0x119c17e830d0efe)))))) (q (q (q (q (q (w 0x1dcc45f888f0c4e 0x17a43d8876f0b9a 0xc342ef877e8883 0x1dbc233862105fa) (w 0xcc41d0444f8f62 0xd6448684a9024a 0xa7434386cb089e 0x71c3c089bf0882)) (q (w 0x112c2f486070c06 0x1e1c3d8876f0eee 0x1e143bb877b007a 0x50a1d0c75305f2) (w 0x17a429a8b4900a6 0xdf41de84790a22 0xe843bc824b03aa 0x17343c0803d0f0e))) (q (q (w 0x1ec43a9877b0ede 0x29e427d403d8eee 0x165c1dd8593048a 0xf601e877083ab) (w 0x9aa125c59709b5 0x122135c5f10536 0x1ec43b7884d0086 0x1dc401e878707a6)) (q (w 0x234c0b9814c8087 0x11445d940499596 0x1dcc3c0804906f2 0x2afc45185cd063a) (w 0x42c3bc847906b2 0x1262f487b10ede 0x173c1dd80330efd 0x1ec43b785cd0a6a)))) (q (q (q (w 0xe8608587790bd2 0x5cc398814b0cbd 0xe8456588d3067a 0x228c2e6831d0ee6) (w 0x11e41ac8abf0696 0x1243be82f10bd2 0x1dbc085877901fe 0x10c3a987810f62)) (q (w 0x1ada024c03d0ef6 0xcc23c85a90776 0xbc426587790086 0x144422481150efe) (w 0xbe43c280490a16 0x96c3bd8753007a 0xa5450a40338ee2 0x10e2fd8230807b))) (q (q (w 0x3e3b8800f0065 0xcc007848f0ef1 0x3c57287788093 0xcc3b8864d0092) (w 0x105c2dc8096801f 0x1dc432680030eee 0x1de2024c00f0066 0x1dc432680490126)) (q (w 0x3e00782490066 0x188c13e83791595 0xefc1aa87c11052 0x2cc47783dd0b1e) (w 0xce22684a90b8e 0x292a024c16d04d1 0x2542049c94d0c52 0x95c00740978922))))) (q (q (q (q (w 0x12040c680748217 0x1164243858c822b 0x6361ca87ee8297 0x1ce29e8b8b00e5) (w 0x8c622d84631495 0x4a124c35b11f9 0xd4212bc56f0ad6 0x104401e426982e6)) (q (w 0x87201ec5e1061a 0x37c18b421d800a 0xbe611086a4852b 0x50e23c85350285) (w 0xc5e3fa837d0fcd 0x2cf2109c21307b9 0xaf415282ad0a8e 0xab613c89bc854b))) (q (q (w 0x37215ec43d01b9 0xd7454c435188a2 0x99c30584d706ab 0x163c05a83d715ee) (w 0x86422581b1122e 0x9426b8a9886b7 0xde643d890307ba 0x101a1d0c45f1129)) (q (w 0x198c306444181c6 0xac447c82728893 0x93400742738372 0x111e3268446849b) (w 0x1f6a227c2810c09 0xc3f444558e46 0xc49444678fee 0x105c1d044879496)))) (q (q (q (w 0x1fbc00187e08743 0x93e127800e89b3 0x9ec07f8359051d 0x11442f4883b0506) (w 0xa6014834681ff 0x1fb2147c3ed0fd5 0x1a0c25e421d843a 0x235a074c48f01d2)) (q (w 0xd8c19542bd857a 0x8fa1b1c3290a06 0x8d4015824305f2 0x12432e809a85f3) (w 0x54410c82350056 0xac13f85fc8137 0x12f611583ed846a 0x26a26dc0db1375))) (q (q (w 0x2d41f644e18bb2 0x258c15b43ed815a 0x13b63ec8a84856f 0xeb41d18add004d) (w 0x13de0068532804f 0x11e023805106c5 0x1463d280f70f4d 0xb5a1b1c01309ed)) (q (w 0xf8c566843b013e 0x86425e8244813f 0xb4e2c482d2897b 0x772185c3bd0615) (w 0x131425f83ad090a 0xf9a142c2850822 0x17dc22e85bd006a 0x131644188a0806b)))))))) (q (q (q (q (q (q (q (w 0x77227bc27b128d 0x1e419f835f08de 0xbde17b83e286bf 0x2352027c04f0631) (w 0x177424e86150722 0xc640d684c48633 0x143af85dd078e 0xc6638e863f0bea)) (q (w 0x3a1c8c4a10ed9 0x16742e286330be6 0xa6441644c58b9a 0x28dc1f384310c66) (w 0x2c2c25282810f92 0xf1c20180c7098a 0x14b63b584510bba 0x28dc1f3843110d5))) (q (q (w 0x1314296800f0176 0x31c5858319094a 0x190c1e385dd0806 0x1b0a05dc76d0722) (w 0x1e3432a88890a76 0x163c2f580a9015e 0x2bdc30387c10c16 0x17521c8c2190502)) (q (w 0xa041c886070b1e 0x1ffc45b443188a2 0x9cc0a381610ec6 0x10c400782870466) (w 0x28dc1f48b1305be 0x18cc3b285a90b56 0x1d643218af315ae 0x1dac252871d0ece)))) (q (q (q (w 0x28da0b0c0a70632 0x29c0b085af0bf6 0x58618c82b1094a 0x1dac0b08ae70215) (w 0x190c31941618632 0xac40b0859b0b3a 0x181c1ba892e82c3 0x9ce2e682810722)) (q (w 0x58423884a90216 0x1dac22880bb0ebe 0x1db43b387590632 0xdf4391866e8177) (w 0x42a143c0f702c3 0x26743b543198e46 0x1d74143875f0632 0x58205dc76d0176))) (q (q (w 0x10541e9875f0ac6 0x58420d875c82c3 0x135436f40bb8176 0x5861de8bcb0c06) (w 0x21d2143c2510ea9 0x6d43b040bb8176 0x1db20dac76d0176 0x2e6405d8761092a)) (q (w 0xc3ae876d0c8a 0x2ec3b081b50ebe 0xe3402181dc836b 0x6d432284b706ca) (w 0x2ec3b080030ebe 0xc3af82850eda 0x1db405d87610c8a 0x1d7405d88568087))))) (q (q (q (q (w 0xdc443042858086 0x1d8432282b1164a 0x1d7414281b50176 0x1d8403c876d0086) (w 0x105c1af40438176 0x19343af80030eba 0xbf45424079840e 0x2ee06381cf07ea)) (q (w 0x2ec090807d020d 0xa6453281230836 0x171c3ae833b1046 0x186c48c850b074a) (w 0x1e43b080430ebe 0x2f2c02981b28177 0x1dac083c44b0bd2 0x2ec0d9c0f7077a))) (q (q (w 0x10c03c87610ebe 0x2a1455740bb86e6 0x105418383150802 0x2ee28583a50176) (w 0xf0c38241b5893e 0xcec20d832b00da 0x6d43af81b30eba 0x142c05d8471071e)) (q (w 0xdcc02180790ec2 0x105426d40bb874a 0x43af81b3860e 0xc1c26d40bb8176) (w 0x246407f833a836b 0x1d7420d81b50ebe 0x1d8430d87590176 0x2ca205dc04300f2)))) (q (q (q (w 0xcc33741b58a36 0x1d9c3ac82510eaa 0x73e03c87610086 0x1a3432980b105c5) (w 0x92e1e0824b0cd2 0x5e41258ad30cdd 0x13cc128844d0eaa 0xfbc2e387670eb2)) (q (w 0x1e43b084750aae 0x10c0e7861d0c42 0x171c471866e82f3 0x5e4125c2870086) (w 0x5e602181cf0c42 0x7aa0e7c4d707b9 0x92c31084a90732 0x6d42d9816b089a))) (q (q (w 0x146c18685e109fe 0x1d842aa81790eca 0x9820bcc04300f2 0x92e06d8b3f0776) (w 0xb2456582e10ec5 0x51c0e182750eaa 0x9442e7862505be 0xefc1ee8657045a)) (q (w 0x2cc3b585970b1e 0x1d9433788c911de 0x171c3b387590496 0x1d8422681790086) (w 0xc6c083417980f2 0x447483bd0ed6 0xf4c0bc875f0ac6 0x41e02180790ec2)))))) (q (q (q (q (q (w 0xc741ac82391135 0x1d9c3ac875f1232 0x171c30381c70c36 0x5e602185e90c06) (w 0x8b64118acb053d 0x1ffc26384f704dd 0x8b423889cf0eca 0x28fc34684cd0d6a)) (q (w 0x10c2e387670eb2 0x41c3ae83ef038e 0x26bc3e48b40845b 0xd6429d84710ec6) (w 0x1d740bc840d045a 0x1d843018607020e 0x5e602185e900f2 0x1a1c3658125066d))) (q (q (w 0x12b4254823903d2 0x1d9c23a88bf10f2 0x180c2e38607038e 0x10c2f480790ec2) (w 0xcc423d84a8845b 0x1e43b0822d02f2 0x1e43b084510086 0x12644d7809e8087)) (q (w 0x268c4dc81dd0bee 0x16f43af83c7081a 0x1c743b5833b1106 0x2ec08380430eba) (w 0x1e607184008087 0x27e20d82f10205 0x18c205dc51b0a1d 0x11a2071c56715f6)))) (q (q (q (w 0x89400741038942 0x205c00287e2820f 0x776356846082f3 0x3a112c0df144d) (w 0x8cc00740c18182 0x2de05b800e845b 0x3a05ec0bd001d 0x171400742338b7e)) (q (w 0x92e2e1800e8473 0x3a130c28b001d 0x58c007415d82ba 0x9be421800e82c7) (w 0x59212ec22704b9 0x89c0b44165844e 0xa164b2800e82d3 0x3a143c8db001d))) (q (q (w 0x1d34007428b9492 0x116022800e853f 0x1e2a164cb1d001d 0x89c00442e3844e) (w 0x88e111800e8013 0x3a18cc2270aa1 0x89c19940d981b2 0xa4e149800e8667)) (q (w 0x27a007c41f001d 0x11bc118409f844e 0x129443442278c96 0x124c2604227844e) (w 0x107404942318746 0x4c432582270462 0x42c22a83168127 0xfb40cc40938126))))) (q (q (q (q (w 0x1c8c126422790f6 0xcde14d86088463 0xcee280893710d9 0x12a21afc4510721) (w 0x14bc1af847704e6 0x8d401584510c0e 0x170417b42738502 0x2f3a17bc40b078e)) (q (w 0x19343d6435f8b0e 0xdc634a84851636 0x2741b9cadb0e01 0xc1c5be859b07ce) (w 0x101c1d1831304ca 0x2ef204ec3c70822 0x4c61d687ad0262 0x27604e83710511))) (q (q (w 0x274175861f0262 0xc3c5458ac0813b 0x2e404182d88263 0x20c1a0428996f6) (w 0x166c0988b7b0172 0xeb417583c70d8a 0x4c604e83a10822 0x1044203896b0025)) (q (w 0x3ac49d4371861e 0x95c14482d71582 0x2dec09883c70822 0x3ae04e80830172) (w 0xf8c16b80df06e1 0x2e404180eb0b36 0x2741e3841116f6 0x20c16b40eb8262)))) (q (q (q (w 0x95c1f282f3013a 0xf1c07583e70b36 0x10ea04ec4110262 0x5c24283b30142) (w 0x166c2ce8265013a 0x104409880eb07ce 0xa0448b409d878e 0x1934108831e8143)) (q (w 0x1164220801681d7 0xa2098c09d08be 0xa61f083250096 0xa41f482f306e5) (w 0xedc098809d0e8a 0xc1c24581d90626 0xd1a025c3c70822 0x7641e38029107e))) (q (q (w 0x12c18a8083060e 0x4c404e84110916 0x111c4d24029876e 0x116422f83b70052) (w 0x19ea014c411013a 0x29ca025c45b08c6 0x18ba04ec2410b2a 0x4c62ee85fb092e)) (q (w 0xde20ecc0f706f9 0x17a422583dd0492 0x240c4c5837884af 0xa26092839c84cb) (w 0xf0412283531125 0x175c04e43078b2e 0xaec367409d82e6 0x261a15dc09d0532))))))) (q (q (q (q (w 0x3c2189c2ed0a8a 0x37e030841501be 0x73648881cd0af9 0x238a183c593060d) (w 0x7962e681e503d2 0x69e0d386a10545 0x24dc28b88f10fd9 0x126c4d68a4b04ea)) (q (w 0x1ce41c28aa90abe 0xc5610082b10c86 0xaec24d81151495 0x288404a88930082) (w 0x190c3dd82750f82 0x1fb40b982470402 0x1fbc2e685111472 0x96c3af810b062a))) (q (q (w 0x25457340418256 0x1b6402d80591126 0x12bc38881fd0fea 0x1fb4020812f135a) (w 0x1fbc0b982471472 0x1d7c3dd85cd062a 0x106095810b04b6 0x1e9c02082510f21)) (q (w 0x4be13a88dc8083 0x1dd218ac2810f39 0x13240d786990836 0xc961c4800c863f) (w 0x6bc18f80270685 0x27a013c4c90792 0xd8a013c0270a3e 0x21c419483670712)))) (q (q (w 0x106c17885c10a46 0x6bc34c83c90b66 0xc9204fc31f0992 0x16cc19482e30a12) (w 0x106c17880270a3e 0xf240d7831f0d32 0xd8a013c09f0992 0x9c0228365074a)) (w 0x9e26483c9063e 0xb62022c51914dd 0x27e196832300c2 0x13e2598123009d))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,16980287575),(3,631425288912419899384035377314),(4,116558232870965),(6,119860593524869),(7,123709756710964),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,1035947774888738918),(19,15369674963),(20,15101255893),(21,1491011),(22,9076622340864584368191),(24,2535603288052584532427574646292558),(25,314468810091798112895806922805),(26,5131999341297973902823682334802054),(27,257522056647699677509469937670),(30,8781695141207990845655),(32,17114513494),(33,12953387048),(34,8523427205128890941575),(35,70126220915314025257164935),(36,35667148849124362691092516),(37,9335065932723656384674),(38,140203236532443),(39,4665503918902459210591946941366352),(40,139102583947456),(41,68725584355413),(42,140203236565127),(46,81073589989720068),(49,7674566190327676371077),(50,7969952820925654245509),(57,37782769240641934750720017),(58,140752857964720),(59,772460822341068900767429617575910729520143640027543683076),(60,999917878962077843),(61,9003002016997144002708),(63,14631444613),(64,468430989786751023),(65,1335399),(66,1153061705292939440),(68,972886384317898888),(69,69827377356839),(70,14647106643980540108804),(71,125908847075538),(72,1044952225498562705),(73,1013427578131193942),(75,9445881507353825239200),(76,139103724937380),(77,292185889642947211275721416745),(78,3837386676580274069545),(79,70125667467944820164673668),(80,68725651185684),(81,1436706559140151340),(82,1044953874564677768),(91,10000425012),(93,140203236532400),(94,10000310324),(96,14295408692),(97,38387453479846891496267846),(98,549710667369788644338594611334),(101,1139536612759576738),(102,12885344308),(103,172883050658922936315089959724831226650668),(105,100615448461398),(108,990909030104334388),(110,4612140932571314167849),(111,118208238616711),(113,77380661420849021664755887),(114,999917878961954963),(115,1108004270019068039),(116,4990029902014879386033711494602885),(117,129757473153193),(118,139645896450142),(121,67),(123,16979255381),(126,1335336),(127,4686035998008270315586),(128,68726725247027),(129,9445881518898629935266),(131,12013690932),(133,1581108),(134,1148541614467727558),(136,37783285780997898615840806),(137,110621398517237324282839118),(138,9445764402760879775782),(139,118761685901447),(141,126459139588201),(142,9445746394417000456352),(147,391858251249393671),(148,118757323341969),(151,103907540246564),(152,1153061708313092311),(154,17614035657403322253988199937570127876),(155,123615875171906914477318165),(156,8781663611061588770958),(157,32040297805993102333558828),(158,81917307691044),(161,21104030026471885510293152722150113356),(162,16980418723),(165,9408852907919050186945),(166,463926289976598566),(172,262473513614020486333089488900),(173,10773348927599370608644),(174,125905424130100),(175,9408884439711967797410),(176,2535603289563741806945861114642501),(177,125905155432500),(178,774711505958502453),(179,1153061706232332450),(180,1026913085091250229),(187,486445391383273513),(188,68176902283348),(189,7342335626572550955046),(190,876598),(192,1026879545892315177),(193,819750800968704134),(194,15101288641),(196,16912449588),(198,9408979005958091751510),(207,999917328870719671),(210,35667148993257142550298631),(211,4649056922773817245740),(212,9371990951015598104741),(214,9408979023550479835298),(215,15369674915),(216,563017030140862524),(217,1761487),(218,130857387614374),(219,139103590695076),(220,102266259734690),(222,9003056068993060544676),(223,572025875844210733),(224,127008962781399),(228,58830784634918),(230,5192928284428498133166724539195554),(231,4021845122214286106644),(232,1139536612759666850),(233,65289927088805083517845558),(234,4990022472859870337451784288002086),(235,2150098843603716459575852614696964),(236,8322211925),(237,8191349784653965033622),(238,1153060607929065556),(240,140203236565190),(242,61026586763311),(245,8560329699926749085863),(247,414377898989232148),(252,1384611),(253,869275001425002550),(256,17114456257),(257,16912310364),(259,15101255873),(260,1013430327178862800),(263,9297771570875368996948),(265,110016271425549869557055508),(266,38387453524891685272084527),(269,15101313217),(270,139103523487844),(273,9408979010358152020020),(274,127008023158919),(275,20771337627074517686963335886377615368),(278,9002857882567748780084),(280,106115154026581),(281,16980549684),(283,89618654216292),(284,16443416628),(285,140200551743650),(286,4415991295129868275898312370162379153385906182),(287,34088551759894),(291,531454996156563478),(292,68727664648261),(293,16443547700),(294,12953509940),(295,1499188),(298,1139490979067232343),(299,314474552489400733494193520660),(300,123709421158592),(302,105565331456053),(304,139100906020916),(305,16980295843),(306,37782326446702932720451604),(307,563000534983155748),(308,4058752127205888040982),(309,571990141984759834),(310,4686036001857030864941),(311,1130522268021071924),(312,119859586490514),(313,4612122915423690072104),(322,972894631594852404),(323,1139514621251829812),(324,68725986926609),(325,140204712501300),(326,1013430876867526816),(327,139103255052384),(328,9335034403677772824780),(329,9335083923479846879284),(330,1040450275608510599),(331,436895896656183316),(335,9408978994413287260212),(338,633902075463985433723507564706),(339,1148524020670759074),(340,106115690905654),(342,68725651234869),(343,8523395679932775022742),(345,1148522920622260386),(346,463901001746030614),(347,74357498236005668710121607),(349,633902377325937933076073472041),(350,534854476883333206077973372969),(353,30240126844950),(354,139102516822221),(355,14647097636781151133702),(356,118207835955252),(357,68726725287996),(358,80273342496835),(359,3689691126247949647876),(360,1153060609405583580),(361,2150145892881106406623418683408388),(362,9445746394417134674080),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(370,139103657705574),(371,1459212463857246217),(372,1459221259950268420),(379,69219305198682468769243342),(380,292185888093213519860820262916),(381,140204712845519),(384,463926292795170823),(385,15503482966),(386,1468229558850871302),(387,19608222563467932033285623397015142404),(389,563003285574426692),(393,134155788370125),(394,1135007165749575733),(395,138552828133500),(396,626467786025566774629265080373),(397,69827377619015),(398,4686036009553343733807),(400,140203236507841),(408,69827377635407),(409,9371513493580740706357),(410,46733271162933),(411,21103644531930654356122563617545666566),(412,139103590686896),(413,5192905996973802632397758341185702),(414,15053020595190753755202),(415,9445746396066469290144),(416,923326993851793540),(418,90713400713236),(419,932334193106534532),(420,463909248217456662),(421,51682885427219),(422,986377388634980484),(423,139103322169537),(424,4612140935320093237289),(426,490947339595644932),(427,1130522268155822230),(428,563017030140936269),(429,4612122914324514005045),(431,554003234286264358),(432,170161456337575601869779096912309474443270),(436,486445391383175204),(438,17114652887),(439,14429618321),(447,9408884439714182652111),(449,1148557008301646014),(450,1148544913472233662),(451,1153061708849963198),(453,140204712829133),(458,140204712976574),(459,1049456374747553926),(461,9445881521099734106327),(463,16912449590),(464,123709353992340),(469,562979093835259945),(472,32038969437732522441342982),(473,9076798003793396162710),(482,1139528367697477686),(485,572025877991931983),(488,74357940935342691024519315),(490,9408884439712974512304),(493,117660629925973),(501,999917878962176183),(502,2535563669436711720926666868187157),(506,51682885550102),(509,1153060608667254972),(512,999917878962077846),(528,35667370430758769427669039),(529,633901471222337462358005645484),(530,17248821372),(531,747666814557536356),(532,1148555359436914881),(533,127008090284242),(534,3910993502292410744876),(538,1573027),(539,122060220833975),(540,1148541614803255489),(543,68726725288027),(545,563009333559468052),(546,8043753302521682133125),(548,101554380970547025157554192),(551,69827377856565),(553,15033172008),(554,963886876879142965),(563,1144038014773264510),(567,1153045214162182304),(574,140202833797267),(576,15369609380),(577,866596112242166784197556568142),(579,8302016735550037934284),(580,59380540940356),(595,468412297619251205),(597,140203236565158),(599,140204712960188),(600,139103590449315),(605,17114603736),(606,20771581020932454425291869712919183364),(612,15369674899),(615,9335178530960543686844),(616,70126220505421030774784055),(617,1112516666678870180),(620,1035951623716372582),(622,3837377684775725506565),(623,50583239294995),(624,32040371597466399528099881),(627,1062977070777794724),(630,8560302679978654875781),(632,4649056922774018555943),(634,32947139744644019507281964),(636,563000536660934676),(638,1013431426489106595),(641,1071984270166769830),(643,495452590638030889),(656,15101255878),(659,9408979022453518377122),(661,4095636594410358423596),(664,8302003196159423725700),(667,9408947481311798935702),(671,1639370194458083372),(672,1108003719927611542),(678,77380034150470326601253037),(679,122604070346862),(681,1135037413527748780),(685,68725181440053),(692,9298154428528594690252),(697,5192923327529889717900547305373858),(698,9408947491206262562978),(700,71335183677961896652873934),(709,69825297104947),(716,12886139012),(721,15503843494),(728,1098997070630109317),(743,572024229798355023),(759,9224371956933029675155),(764,32038969464754120205443078),(768,68723436593188),(770,69827377856572),(772,21103644531929143198848045331077283846),(774,12396648917279309037584),(776,9445872513900546457788),(777,9076811514592278274198),(779,69823435805848090476331140),(783,127008694264004),(794,1153061708313116862),(795,113260906021007),(796,631423777755100336306609701014),(798,3689691127350883926025),(803,9408884439714115485872),(807,1751936540138848260),(808,53332018872340),(809,1769950938648330244),(810,1787965337157812228),(811,414377898519330836),(812,1751958533056086060),(813,1823994134176776196),(814,391843407506776071),(815,1842008532686258180),(816,1108005919353659542),(817,563003285440143392),(818,1139534415615606976),(819,9408979015856448610466),(821,9408979018605227597986),(822,4353895502397200211990),(823,426024),(826,1044953875101622408),(828,633902377916810261919564226722),(829,981902929958592674),(830,127008492937366),(832,3350821),(834,604184865318429940675660398725),(837,1783483730447679532),(839,1819512527466643500),(840,1842030525603495980),(841,3910970979345934680080),(842,127008694296791),(843,14794766178158820032578),(844,116009349562505),(845,3187007),(851,47832447107091),(853,3219781),(855,1153061709118496958),(857,69827377872990),(860,3285319),(861,1148557009174118615),(863,14942340130748496445506),(864,15503909011),(867,15503990919),(868,60480052568102),(870,3318097),(871,4058752127206894788649),(872,47832917008403),(873,69825297080375),(874,3318111),(875,16912932988),(876,463901001410486280),(878,80273342496875),(880,1026900988382969956),(881,954843394345042004),(887,1099005318040944749),(889,105562915258500),(892,1134987379439861884),(893,1143994578694602878),(894,963850593599782998),(895,819735405523927094),(896,1035908187637710950),(903,1008886589873487968),(909,1153060608197230779),(911,15369773189),(913,8389304373),(917,55528894382085),(920,468430991934283783),(921,59380540940324),(923,68726255427661),(925,125909182636167),(931,1148544912331382946),(933,3837377668281373466665),(988,9445804950009323200717),(992,32989040254996),(995,1044958823105200264),(998,1139544861513105604),(1000,138553499295951),(1003,140204712960220),(1017,77380661434362020106969276),(1036,14905446623357811671084),(1043,563009333223923780),(1045,1153061708313116883),(1048,531458844581601302),(1049,9445881522748330311893),(1050,1035953273654026336),(1051,9408839395470833500310),(1052,17114521813),(1053,69827377725500),(1066,311992929939422362203222278210),(1074,9445881510652762488994),(1075,14563410004),(1081,12885344296),(1083,442408),(1085,30240126828564),(1086,123709488275639),(1087,968383332164452484),(1091,9445881522748867313852),(1095,69827377872958),(1097,3173137230899041058820),(1099,140752589652128),(1101,262470492037476332793191841836),(1109,2150190453584585897409895756611588),(1110,138551418126390),(1111,1044953874564694152),(1113,4686004449718382747689),(1115,468430992873914404),(1117,563007134804648013),(1119,572022030372397118),(1120,139104194699489),(1121,382843355278901268),(1124,69827377766453),(1130,9445881522749001547998),(1134,32989040255012),(1135,15033884768),(1137,531458844581601318),(1138,68725181653069),(1139,3837377660034230853670),(1141,69827377856604),(1143,53332018872373),(1145,9445602264932790042685),(1146,1153052362061512877),(1149,442420),(1151,81919790981188),(1152,35667370430758767011749926),(1154,68725651431484),(1155,563003285440069692),(1158,53332622876704),(1160,9445881522749001547966),(1165,1148553160883421371),(1166,53332153114644),(1167,53332153114677),(1168,1139531116745236676),(1170,126459138875433),(1173,454893802491289620),(1176,9002984003701568995476),(1179,1153052362061488304),(1180,68725181661204),(1184,5192923331761572231898179614187561),(1194,9445746394417134690464),(1195,972891882009985093),(1196,69827377741886),(1200,8486457106854774095932),(1203,463926292258414633),(1206,9408852906269715513494),(1207,127008962699430),(1209,56631627399206),(1211,1040455223477846152),(1216,77380661402821425928437922),(1217,9445881521099733975103),(1223,8560262145932002394247),(1224,53332421550148),(1226,1153061709319692478),(1227,9445881522747390746814),(1230,140204712845505),(1231,35667149065325183895003177),(1233,139102651064525),(1234,119860593524928),(1239,122060287959175),(1240,563003285440167968),(1241,4649056922774018572332),(1244,1139531666433941652),(1247,8389361723),(1248,9408965508355497582782),(1249,572024230804594735),(1254,572022027821965350),(1260,1148557008100319422),(1265,463926291520200745),(1266,68725651152941),(1267,122609976475774),(1270,1148556459484610662),(1273,9445701345220748083254),(1274,3837377684772437008389),(1276,1135029716073300092),(1277,860252403705200678),(1281,468429892825489444),(1283,968378385771675814),(1288,17248010364),(1291,140203236540631),(1292,1044943978355630216),(1298,1148555359436914878),(1299,127008023158934),(1300,3911173669917072728105),(1302,3837386693623241170985),(1307,623995532539951399431013286036),(1308,463926290647785513),(1310,1099008066954502340),(1311,269902968788186869195566759980),(1315,454892702778163205),(1318,1148544913472413846),(1319,9408947493957323702462),(1327,454892702778335252),(1329,531458295094239270),(1331,633902378211985201893505482950),(1333,1004420928631717972),(1336,122609976574144),(1337,3837386691973973729321),(1338,463926291654434857),(1341,8560262142083711697029),(1343,1108004270019068111),(1344,70126110225840184721735812),(1345,574474002033395896488501248134),(1347,70126110225840185393381574),(1348,3837386668332997222436),(1351,125909182496964),(1354,1148545463832068262),(1360,1148538315999994054),(1361,1148553160413692102),(1362,42374132388109497791028127430919815206),(1364,1148544911525945506),(1365,1044961020786016365),(1376,9076770979996407218326),(1377,1153045214564909216),(1380,34088551882774),(1383,1148541612991152304),(1385,4501537032622733451317),(1387,1153061707239112879),(1388,5704802357),(1394,1153045214564942039),(1395,68723168157716),(1397,563017029805056045),(1403,563000534513369133),(1404,1153061707440578750),(1407,1031443076219551892),(1411,9002984002601856114836),(1426,1153061706366836926),(1427,81922005327925),(1429,9445746397715736690881),(1432,1153061707910340784),(1437,140203236565207),(1439,127008023134358),(1442,9261373532570748764310),(1444,563017029335531597),(1448,34088551882790),(1449,17047142519),(1453,9408852905719624155286),(1459,2576128491667288936085707345477676),(1463,1008926177124515936),(1466,17047535735),(1467,119687567288493311217205314),(1469,14765695109),(1474,563003285440184340),(1475,1044958823105216708),(1481,463904850171043881),(1485,9445881521099197178046),(1487,468400752277233669),(1490,68726725238869),(1494,382836208453361669),(1497,572010485164728400),(1504,15033172020),(1509,563017029469773901),(1514,4353900032388126728239),(1523,123158255108150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c02780a1041d 0xca4217843308ba 0x13340308013008a 0x10f457f80a707a6) (w 0xe9404783650732 0x17042d8851f013e 0x9c14281af0992 0xc62022c2f10836)) (q (w 0xb74194846b00de 0xedc02282d9069a 0x16c428f809f06ca 0x106c0138285011e) (w 0xbc42e081af0992 0x1162d38a4e804f 0x3fa027c2a70c61 0x190457c408f88f2))) (q (q (w 0x10e0218756813f 0x2b22050c1e50c49 0x104c1f540ff8532 0x83e05981ee8247) (w 0xfe471803f1061 0x8b2153c59115ed 0xef401842e391fe 0xc34290403183b2)) (q (w 0xf4c07b809285e3 0x4cc32588968633 0xd3c18c864b03ba 0xc6612d804283bb) (w 0x28614e85d30141 0xcc42ab847f0185 0xf628d803c8187 0x3de3f480f70fed)))) (q (q (q (w 0x1e4214ec1251361 0xc7e3c9878f0006 0x1e9a191c30d0219 0x107425d432583ba) (w 0xd0e02087f68663 0x1d120aec15d0085 0xc0c30b43538106 0x86010819486c7)) (q (w 0x2185c30b03b1 0xd9e37086e30a26 0x1fe21b8c0270fb9 0x14440004373804e) (w 0x17e02f804286eb 0xb2a1bcc0270f29 0x117400942cb8502 0x1b041b1437d88ca))) (q (q (w 0x2221b1c41507de 0xec2044c2d705b2 0x16b421443898092 0xc821bfc49d06fe) (w 0x2c945b7438d8942 0x1cf4554893707aa 0x176c15886310bf6 0xe4628d86430abe)) (q (w 0x2dba1cec045142d 0xe6a1d1c49f0932 0x19ea1cdc5f50bba 0xc3c1e389a3006a) (w 0xc3e1c0852a806b 0xe0629d82490911 0xf121d2c5f50fe5 0x2221d6c791000a))))) (q (q (q (q (w 0x2a0a044c06f082a 0x105437e43b18a36 0x9d430843bf84aa 0x31c46e840506ae) (w 0x5cc0bb82470a72 0x8d42e683b1003e 0x1bf416e83bf03a6 0xd1c16d82d904aa)) (q (w 0x1b840a88341069a 0x42c379401f8086 0x1bca123c01f02ef 0x1f32123c2470c92) (w 0xc0c1a942558b76 0xfbc1abc2d70607 0x130c16084228763 0x13f4248809f0aca))) (q (q (w 0xb5c0d5843907be 0xedc0ee864d05d6 0xefe0d782d68583 0x94437f809b0215) (w 0x154c07580430a26 0x1bec2e883bf0dc2 0x6ac36e81dd0582 0xbac1d886fd05ae)) (q (w 0x1b8a04dc2d7086a 0xec437e809b0006 0x1c3c16f830a8137 0x26e1ab86e30136) (w 0x10c28982810e95 0x42c16f86e103f2 0x26c1ab80050df2 0xb2075c2d7086a)))) (q (q (q (w 0x1144387402d8bca 0x3ac0d7809a8357 0x4f4498409b85ae 0x98c128840f0dfe) (w 0x12c4370810b02a2 0x1cd402185bd0136 0x3ae21a86f903f2 0x3ae07581d90605)) (q (w 0x1924075825b003d 0x13aa00fc10b0df2 0x29c00f8543068a 0x1bf420781d31262) (w 0x26c16e810b000a 0x1bcc37c85bd01d6 0xa440448246803f 0xd1c1a0834d003e))) (q (q (w 0x26c37c825501d6 0x1494021401f85ba 0x177406d85368113 0x5e60ec8178827b) (w 0xe8a075c01501d5 0x5140e841af891e 0x7462e988b2828b 0xc720fccbcb03b1)) (q (w 0x177408142478ba2 0xfe2e6803e8207 0x85212ac52909e9 0x14c0ec42158ab2) (w 0x96e2948a3e80a7 0x3a2131c0b5148d 0x18ec0e640e98bca 0x30e17f80c2839b)))))) (q (q (q (q (q (w 0x224a09ac14f0269 0x16240ea429181e6 0x82e105804283ab 0x10a108c2110085) (w 0x81402142c18a3a 0x1ae0358042840b 0x10a037c06f0085 0x94c021406780ce)) (q (w 0x10e0bf804284a7 0x5920bfc1870305 0x61c0b44165830e 0x60e0c3825c82d3) (w 0x50a0b0c16103b1 0x153c0cf41438ba2 0x1bec2aa81f702fe 0x7842f0850509fe))) (q (q (w 0xb6400f82dd030f 0x15020fbc51f05b6 0xb6c16c85e501a6 0x71c12a40d387de) (w 0x6c40f4825d8c06 0x25641ac86d30896 0x17a423881af0d66 0x6c41ac825c835f)) (q (w 0x7a41038b6f0896 0x1acc4ac86d30de6 0x17a41a3834d0682 0x166c0ea41e9803e) (w 0x14e412d84e31692 0x173c23a8603038e 0x17a4266844b0362 0x9762088b8684b7)))) (q (q (q (w 0x5cc0d7825b03d1 0xb7416680d30dfe 0x7dc38084cd003e 0xb6428f825d16de) (w 0xd041a3834d0136 0x402069c0270dc6 0x91427181af8a72 0x1bfc15a81730496)) (q (w 0x1284204819f018e 0x112c06986fb0bba 0x9c371825d16de 0xb740fb87010b92) (w 0xd0416d82d90136 0x7c28f8347069a 0x92c0ae84e881a7 0xb7404d8723033f))) (q (q (w 0xb2c0cf41e9803e 0x1b8c2bc85390136 0xd341a382dd03d2 0x1c3a0f4c01f0a3e) (w 0xb6406981e90a42 0x67c391801e81a7 0x7a616e809b0a3e 0x7a60f480270dc5)) (q (w 0x7a428881870e01 0xb6400f82dd01a6 0xca2069c51f05b6 0x28620c3c41500de) (w 0x61a035c08900d6 0x7a616c809b0112 0x7de3d580270f49 0x96e03780890651))))) (q (q (q (q (w 0xe64387829d0031 0x1bc1938a8f00d6 0x7c285850d0dc2 0x1b8c07e82d90136) (w 0x1ae2ed8aa28033 0x106c142816904b5 0x437e425d804e 0x1b840b4850d03d2)) (q (w 0x4288801882d3 0x1b8c0b480d30dfa 0x26c16d82d904ba 0x5741ba86fc8033) (w 0x4f437e416981a6 0x1b84286813d8002 0x974371801902d2 0x1ac38082db0136))) (q (q (w 0x4f200cc2dd05b2 0x1b8209ec2d905b6 0x142c2868511033e 0x1ac380809b027a) (w 0x13a09ec2dd05b2 0x16742a385770ae2 0x139c26983270de6 0x1444370806f09d2)) (q (w 0x1c0404d850b0a1a 0x6416e82d900d6 0x1b8451481d28033 0x1bf4069841503d2) (w 0x1b7409e80190002 0xb7416c806b0e02 0x1bfc12886f28033 0x1b84142825b1472)))) (q (q (q (w 0x6437180270836 0xb7404d806b0e02 0x108200cc2d905b6 0x106c12d404f83ca) (w 0x1ae04d80fd05b2 0x4f628980270dc1 0xaf406e84190355 0xe645d94169803e)) (q (w 0x7cc0bf419f8df6 0x7c14081688357 0x1ac01386e1027a 0xfa42b480d880d7) (w 0x10d416d8341069a 0x1ac11c810b0182 0x1ae00f85ff0136 0x3663878521090d))) (q (q (w 0x4f637d82370031 0x12f4345808d0df9 0x74405a80ad01a6 0x1bfc12b813f028e) (w 0x9e429c825109ce 0x171c41d88eb04fe 0x142c28886f3027a 0x5dc04d86dd059a)) (q (w 0x1ac371844b0dc2 0x2aac475413d803e 0x20c1a982370a2e 0x437e80d3027e) (w 0x7c04d844b027a 0x20e370806b0dc6 0x34c0a0896f06a5 0x20c38780030dfa))))))) (q (q (q (q (q (q (w 0x20e03586e30dc2 0x1bf404d861f06a5 0x1ac04184cd06ce 0x13341b386fd0a62) (w 0xa42069c06b0106 0x89c25e803b8076 0x99c37981fb0b9a 0x112c32b80b5015a)) (q (w 0x5441b380d30e1e 0x1b7404184cd0a26 0x5dc03586e3003e 0x640cf83268107) (w 0x112c16c809b00de 0x1bf4000850b003e 0x1b8c04180fd03d2 0xd341a380d900d6))) (q (q (w 0x20c07e82d90682 0x165c0d2401980d6 0x215200fc22b006e 0x6e201bc43f11d6) (w 0x1ba035c20b040a 0xcaa041c0f10306 0x6204dc06f0112 0x2702068c0d701a2)) (q (w 0x29cc2aa859513f6 0x34e0b985d70d9e 0x36618880430a05 0x29207ec1a902c9) (w 0xaf2052c2ed0a3e 0x219c01387f90502 0xa3c40080010fba 0x1ea4085845307de)))) (q (q (q (w 0x1e4c51c8372827b 0x30c22b8030827f 0x200428685e900a6 0x9c3ee83ef051e) (w 0xc6277813d106a 0xa6c13c86d106c1 0x4ec10c85e90da6 0x6fc050812715a6)) (q (w 0xdc41de83cb1782 0x17a43fe87bf099a 0x172c46f87930062 0x30e1f7828f1002) (w 0x4ee3d485130631 0x17a429d8b670225 0x1ff422786910dee 0x2840df80c30ff2))) (q (q (w 0xc43df85cb0bd2 0x1e4c1f7828f1002 0x55c4fa403191be 0xfd4046813b148e) (w 0xf2c23f831b0b26 0x1fe43fe868b0062 0x28410c81bf0186 0x237c3c987bf0bd2)) (q (w 0xc61f7828f1002 0x11fc368803f06c1 0xc4369829b04f2 0x17a43fe87bf0432) (w 0xa3c40088df0f26 0x239a018cbc107de 0xe44401403f8a26 0x8c43d40318062))))) (q (q (q (q (w 0xdec1fb40c3804a 0x94409f411387f2 0x42c28880010fba 0x1ea418c80310ff6) (w 0x1ea41c687fa8063 0xff4193413b9006 0x17740d6413d865a 0x156c41c87dc827f)) (q (w 0x5064008be70216 0x183c143836501c5 0x8cc2fa8549074a 0x26942b3813081c7) (w 0xbec2ee80e3050e 0x83c3d24157827e 0x9d421e845d02d3 0x12bc0ab813f0fae))) (q (q (w 0x26941c5816882ef 0x1f5c13a843d02ee 0x12bc0ab813f05f6 0x2c00880ea82af) (w 0x105406a883681d7 0x40a06ac3cf092e 0x2240b4c5850416 0x3544d2854906ca)) (q (w 0x5de00c82fb01d6 0x2242a483af02d1 0x269424b85ee82d3 0xbec2fa817702d2) (w 0x5a60758019079e 0x5de0a880b3052d 0xe2c071819f8f4a 0x1eac0b480d5134a)))) (q (q (q (w 0x3ac0ab82fb0bba 0x265a06ac99d0032 0x3fe25080c701fe 0x4f604480670279) (w 0x4fc3d589410f59 0x100c00685a1074a 0xbec2ee85f50766 0x1fc53d413f882a)) (q (w 0x105404483b3001a 0x1774075813f00ce 0x2e4c3d6413f85f6 0xa6431685810aea) (w 0x1f840bb880482d3 0x24442aa86cf034b 0xcb449282fd02d2 0x1fc177813d088a))) (q (q (w 0xe2c2ee8069082a 0xbec24b800d0a92 0x5a611a89f2827b 0x20ca0d4c55f0735) (w 0x1ccc29c819f06fa 0xcd4439419f82a2 0x1eb40cf83fb04ea 0x67e17d87ab0352)) (q (w 0x3ac0cf854b0205 0x1954027868a833f 0x5540f784df04ee 0x172410c887b04c6) (w 0x10f44f980b3098e 0x1ebc3d08039033e 0x1eac0d487ad0236 0x36201cc0eb02ae)))))) (q (q (q (q (q (w 0xc82027c0890abe 0x15cc0a240d993f2 0x3ae06585170a86 0x6208dc1731201) (w 0x360068013002e 0x1e92009c46308b6 0x1cec00c401783ba 0x3bc1d941558e3e)) (q (w 0x21fc3e382ef08da 0x1234044809b00de 0x11f41db84110bba 0x1e47a80068137) (w 0x32077c55f0c8e 0x20ac5ad419f8bf6 0x8fc17e8555018e 0x12340b982bb0236))) (q (q (w 0x4740a5800c83a7 0x2caa0a5c4190266 0x4400c41dd8832 0x32005c0150016) (w 0x47425f83a708b2 0x4620c813303ba 0xb5419f89550019 0x124c00640158816)) (q (w 0x4408ec11d067e 0x105c56140118832 0x17c033801883bb 0x19e1ed87a480bf) (w 0x1e420f2c0310fd5 0xa820f4c78f0002 0xe1c00640a38146 0x7ce13a8ace83df)))) (q (q (q (w 0x9920fdc5551381 0x4fa102c21915ee 0x55c06a80ff027a 0x1c8c3d98a110072) (w 0x1ea4439800b0c36 0x186c50881688073 0x3fe1db828c81ab 0x26c009c2fb0025)) (q (w 0xedc3208ae50986 0xe4208848d0016 0x1c8c18b40398f4a 0xe63d2803900a2) (w 0x139416f85b505c5 0x26e29c824b09ce 0x4f622589051709 0x3201cc0390cdd))) (q (q (w 0xc049413f892e 0x26e13a809a82d3 0xd8a01cc3190071 0xb04037818705ea) (w 0x10e4b78043061a 0x13b41e7804705b5 0x1a54186832312da 0x73444340478822)) (q (w 0x157c2ed863b0cd6 0x1ecc50881a8839b 0x2a8403f41a98c36 0x1bc20a81eb06c6) (w 0x157c0da804f0582 0xe450b85b3061a 0x1454170823c809f 0x4dc16386bd0dca))))) (q (q (q (q (w 0x21cc09383d7040a 0x1e9c3d983bd0896 0x1ebc3d4806700a2 0xe4277804f0f42) (w 0x23d411d8630826f 0x157c2ed83b701de 0xe416081370c82 0xdfc00640ef8016)) (q (w 0x4de2af86430262 0x12a42f384710851 0x4dc18b844b0c06 0x24dc33383990a72) (w 0xb041c883d50afa 0x2c10886430abe 0x11a09bc0ef0072 0x4dc0b4800b0582))) (q (q (w 0x32077c03901de 0xbec31d80e30262 0x4de2ed8a668263 0xcea077c0ef0cdd) (w 0x126c471820b02d6 0x235414c823b0946 0x157c2ed863b072a 0x9cc3f341b58582)) (q (w 0x1f7401c800b036a 0x1e3c02787db0b96 0x1532027c0ef04a6 0x246c432813700d6) (w 0xb042af85db092a 0xe40278641009a 0x42c3d240398016 0xe60778039009b)))) (q (q (q (w 0x31c17e8b450c65 0x2e4c33682bb0532 0x26743d6404f8bba 0x16bc17e80d280d7) (w 0x34e2ee84030802 0x6c2056c0ad09bd 0x4de13c80ef8bda 0x2b432a82ad0d15)) (q (w 0xa640fd41b595b2 0x7ae0b9823f04d2 0x7ac17e85af0219 0x34c063848d0692) (w 0x34e2888411091a 0x4362e682190711 0x69a02ec05d0335 0x7ae11f8245043e))) (q (q (w 0x53c05a84a71185 0x20041ca87fa829f 0x6360c6831683f7 0x144c49283951015) (w 0x3543c4420b8072 0x204a06ac1d90082 0x14441058b3b02ae 0x186c50880390016)) (q (w 0x27cc4ce88ac82af 0x186c0ec80411422 0x84659d8794841f 0x1e5a107c723041d) (w 0xc4c00642118422 0x57c59d87aa844f 0x8de08587888467 0x23ea11ec10b0f55)))))))) (q (q (q (q (q (q (q (w 0x38c09f420f841e 0x177431d89d905f6 0x1da09fc18901c7 0x131c4b9814d09ba) (w 0x1de0b9850712ce 0x40c3d9820d0109 0x2c19a8275132a 0x764020861b1422)) (q (w 0x4fc10780858532 0xa6400581d90082 0x2b45d6803a8207 0xd6c1148204829b) (w 0x75c161814d032a 0x86409b80ad0756 0x80c11a802b175a 0xd520a6c5ff0896))) (q (q (w 0x13e4483860b173e 0x84c22142058896 0x16430642138896 0x2ac084864f0cc6) (w 0x1a0436686ed0426 0x66c0ad86770cfe 0x8d401584f1032e 0x8142ff844b0406)) (q (w 0x129c5cf83dc80b3 0x135c02481a6840b 0x241c30585910bda 0x112c2ff82030c0e) (w 0x73c22140498b9a 0x25412241cf8896 0x135c4c840958442 0x12cc1bb803710aa)))) (q (q (q (w 0x65c0e78109121a 0x16445d804909e2 0x17fc10182350056 0xde2258205029a) (w 0xa8c34e80ab0ca5 0x182c0e2819702e2 0x81411a802b09f2 0x1260d081a30896)) (q (w 0xba419788e50905 0xdc141804880b3 0x182c0118354806f 0x126225813d120e) (w 0x43c08480870891 0x1a0436686ed0426 0x112c0c9815b0cfe 0xd541ee40878a26))) (q (q (w 0x402087c44b0886 0xb4c12283d706aa 0x65408780950076 0x13c40d381e7010e) (w 0x5342ff844b0406 0xdc289804904be 0x2c410940878b9a 0x65204ac6590dce)) (q (w 0x8200ec025003a 0x5b400e83dd0036 0x12412f8087012a 0x144c2ff844b0406) (w 0x1a6c151401b806e 0x182c1ae82e90d52 0x144c225861b120e 0x1b5402c401d8072))))) (q (q (q (q (w 0xa8c34e86a30d56 0x740e38ba5104e 0x144c1f7844b0c36 0x760d081a30072) (w 0x8609e8023120d 0x71c2218023104d 0xdc00d801d0042 0x83c01c861b07de)) (q (w 0x198a00dc1030896 0x40432e82cf0212 0x12427883550d4e 0x17fc22582030c36) (w 0xc2c01180010a26 0x197200ec039123a 0xfe40fc83050b22 0x1ae404682e90226))) (q (q (w 0x1a74350869f0d56 0x740d181a10546 0xc2c28885130046 0x10400083bd123a) (w 0xac30d81030036 0x83c2e68039046a 0x1fe40d684ae8037 0x38c51485dd0f52)) (q (w 0x76440081fb0fd6 0x863fe80390016 0x963fc8b3b03c9 0xe428885130ff6) (w 0x1fac0a087a8806f 0x17fc01b800100b3 0xa64107801b0042 0x860e581648037)))) (q (q (q (w 0x1abc05d851b000d 0x1e1db86410abe 0x16b42ce83130f29 0x94418987aa810f) (w 0x342d6859d010e 0x123404f86330bf6 0x10414c86410bba 0x1eb2043c01b0006)) (q (w 0xfc3648797049a 0x181c12f80a303c6 0xe430d808708ae 0x18cc2f3855502fa) (w 0x123431a855f073e 0xa641c186410bba 0x21e00d80030082 0x25601c80d31025))) (q (q (w 0xe406983131009 0x18d42af85ad0b3a 0x27c31985fb001a 0xc020848d0bba) (w 0x8340f940a38c82 0x141c22b87ad0c0e 0x179c00589810072 0x18cc31a855f0aaa)) (q (w 0xc020848d0bba 0x254051c0a30c82 0xe0c24686350abe 0x190400180870082) (w 0x89a043c2990036 0x24942ce85ad0bf6 0x177424680470c66 0x27c32080390016)))))) (q (q (q (q (q (w 0x1c26c40958a16 0xe40058511012a 0x17742468980800f 0x5a43d340958c82) (w 0xc04381bb012a 0x6e00582990036 0x186c5088995073d 0x92431e84fa810f)) (q (w 0xf641ee858f0b26 0x65c0cd8aa50452 0x53c09b88ab007e 0x3342e4844b015a) (w 0x1e840be85dd0072 0x1eb42af839c812b 0x25604387a9012a 0x254391824d046d))) (q (q (w 0x18e204ac4a1010e 0x8fc2aa82fd018e 0x17740b9811b013a 0x27c4f68634813f) (w 0x284425080b193b2 0x2ee2e680390c36 0x2d4409b80ad03ad 0x112c10182350056)) (q (w 0x42c3d6402b8bfe 0x31c0158a4d015b 0x112c101820505f2 0xe430d809f0276) (w 0x25405d85ff0b9a 0x1eca04ac4a10036 0x35204fc79d0556 0x1e2205dc61b0552)))) (q (q (q (w 0x25430d82a90572 0x12ac02a81aa819b 0x2e4c035881280ab 0x3640d4406b8072) (w 0x1774035855f11aa 0x46a035c61b1422 0x6243d686bb0aaa 0x34e2e680390216)) (q (w 0x34c2af81310311 0x12842ee800b00d6 0xf5c26b863c80d7 0x2ac2c881011692) (w 0x9040cb81d51272 0x173436c8173013a 0xac43d6409d8896 0x177404e8a4d0157))) (q (q (w 0x31c01c801b00d6 0x27415889e6813b 0x112c101820505f2 0x6c30d806b0bfe) (w 0x3342e68039012a 0x5045c9829e813b 0x33404e87a90276 0xe4005861b012a)) (q (w 0x25600080410036 0x10404ec0bb010d 0x9fc13340bb8002 0xe40a480bb0896) (w 0x5042ff80868177 0x2c3c987a90566 0x23ea043c0010082 0x2540dd80870176))))) (q (q (q (q (w 0x40358040810f 0x2ee10c83aa80d7 0x33630381c70c05 0x1042508a250159) (w 0x179c12081730476 0x112c05d80cd0b22 0x6ec00d800b00d6 0x173401c8001012a)) (q (w 0x2e4c0714095810e 0x1ea409d81410562 0x186c0208087012a 0x400d80390016) (w 0x12344ec839e810f 0x19040098ae4812b 0x27c04a4013891a 0x10447d87230026))) (q (q (w 0x2c2009c0870002 0x4020848d0146 0x25632080390b9a 0x254055855f0079) (w 0x4c01c85cd03a6 0x4020848d0036 0x82a009c0870c82 0x167c0e6403d9676)) (q (w 0x2c59d880b142e 0x21e01c85130a16 0xaac126872302ad 0x2c10882330f5a) (w 0xe428985110a16 0x1e5c11887ac812b 0x1040ec80390a22 0xe3c0cf409f812a)))) (q (q (q (w 0xe143a381e10d5e 0x28e3c487950c86 0x11dc51285e702c1 0x78417e83f308e2) (w 0x1ea43d5844b0616 0x76428580a302be 0x1543ca40a3877a 0x14c05182b90163)) (q (w 0x172c01c85130016 0x25604f80950082 0x2d2412a40a38026 0x51440940cd8202) (w 0x237443d827507da 0x24942e688e30316 0x42c069c511101e 0x4c288801b0f5a))) (q (q (w 0xc5a06ac0a30072 0xc342cf83ed0a4e 0x140446e887b0f56 0x62c2558427152a) (w 0x2c30d88e302d6 0x144c288850b0036 0x28c2e680390026 0x36606a855f0bb6)) (q (w 0xe42898b3b0479 0x28f40d7824081c7 0x406255824b02d6 0x40e158820103dd) (w 0x4043d587470c86 0x764185844b05be 0x176c06c80e30082 0x28c2e6803701aa))))))) (q (q (q (q (q (q (w 0x4c289801b0016 0xae43cb401b8072 0x4c00380390a22 0xedc33c40a38036) (w 0x2c051855f0162 0x190401c85130a16 0x28e00d8013000e 0x1c01c85110155)) (q (w 0x1fb2055c01b0026 0x2ac023805580aa 0xc00380a3046a 0x4c28585130036) (w 0x23ea003c0390016 0x4020809d0e46 0x159c1434013813e 0x6e2ee84af0262))) (q (q (w 0xa6409f80850025 0x104009800b00d6 0x77c0d340478002 0x80c5d681370056) (w 0xae22589e50bfe 0x16442cb821f0199 0x69c4d980ee80d7 0x5cc040806b0482)) (q (w 0x112c4f285ff0406 0x1cdc03b406b8b9a 0xac056808100d6 0x1c30d844b0406) (w 0x17fc02c85ff0072 0xae0098001008e 0x1fbc257812f0035 0x34a00dc1d91026)))) (q (q (q (w 0x177405684971306 0x2cc403a800d0bf6 0x144449287ad0c86 0xe4285800703fa) (w 0x8c1aa8110808f 0x10448e830b003a 0x112c4f28047003b 0x64449280370036)) (q (w 0xac2888513031e 0xe400580130b9a 0x16ec0e64013800e 0x4c1b680408037) (w 0x21c10840238002 0xae01c851309de 0x1e4418b801b0fd9 0x144c285800b0056))) (q (q (w 0x1540c6401b8072 0x238c071402b89de 0x1734015803d0532 0x4c0ec801b046a) (w 0x1c011818f0a26 0x254011401b8072 0x238c0ef89b28057 0x38c00e40378b9a)) (q (w 0x80c4f28049006e 0x17fc225802b0b9a 0x144c009861b0036 0xe40038023031e) (w 0x4c0118513004a 0x7a003c3310072 0x9443d2401382a2 0x29ac027401b800e))))) (q (q (q (q (w 0x14442e486430216 0x1c3d280390c36 0x51c0de81b8803b 0x166c2d3810d01f6) (w 0x126c1c38ad7023e 0x147c100812b001a 0xa643ef80c7022a 0x42c5c98a290cda)) (q (w 0x190c3db87e30016 0x14442e480070f4a 0x1f6c398803902e6 0x144400d878f003a) (w 0x6e00380390fc2 0x2c10087470019 0x190c1588b9b0bf6 0x1c00d855f0f4a))) (q (q (w 0x1f0413a84ce800f 0x2c1c1f180a706d6 0x1a00dc5bd08ca 0x1174006401d9072) (w 0x8e05f8018803f 0xf1c20780c1160d 0xaf43d540258472 0x22403786748057)) (q (w 0xe622687e8806f 0xb610b802d0b15 0xf61d483b50019 0x1063d4844b0f65) (w 0x122c17b40478f4a 0x19840064049890a 0x15625c832c809f 0x1d1a02cc00b0371)))) (q (q (q (w 0x2c33d406b8016 0x1de005822280eb 0x8ea03dc00b00f5 0x2c34c40858016) (w 0x25600580ca810f 0x12a04ec00b0549 0x2c43f404b8016 0x28e0058166813f)) (q (w 0x3aa01ac00b0069 0x9dc0ac400b8016 0xcd411780a104fa 0x3f2050c2190166) (w 0x147c052848100d2 0x12422f800c8157 0x226a024c4370916 0xec0cc40ad86ba))) (q (q (w 0x4632680108077 0x242011c0b90045 0xbcc03287d1072e 0x1961dc841b16f6) (w 0x24611585f9045d 0x204a058c0271015 0x5c3f340b985ca 0x2fe19287f4802f)) (q (w 0x10b44ac830f111d 0x205400e87ee818f 0x1e4400e879e8197 0x9fc29e8604819b) (w 0x1ed400e87a681a7 0x1fac00e880281ab 0x38e39187a481b3 0x21ea075c3ad0f39)))))) (q (q (q (q (q (w 0x9aa077c7c10386 0x15543dc40fb820a 0x270c045803e81fb 0x7a01fc5e90b8e) (w 0x2fc3f5401f88ca 0xcac1e7805e8117 0x10441db848f07fe 0x17e18682c10bc2)) (q (w 0x2fe406801d0fd9 0x3da080c1790fe1 0x1400b4105800e 0x5e147808b0006) (w 0x15640b7835f0c45 0x105c08e81dc8213 0x44600387e8821f 0x1e9a089c2a715d5))) (q (q (w 0x22fc05640938126 0x10b42e789e306d2 0xfc0698601018e 0xfe2f485c702a2) (w 0x172c06e8a030025 0x62009c51302a2 0x1d424f811700f2 0xfa422e801f05e6)) (q (w 0x16f41e3840d1372 0x46095801080eb 0x1e9a03ac9a300e9 0x17e02f80798632) (w 0x204c00a828112c1 0x1eb41a781330c9a 0x114c03c805f0196 0x3420c8208802b)))) (q (q (q (w 0xedc4bb80370612 0x54018841900de 0x17e18c8258806f 0x10645bd82f300a9) (w 0xfbc01b805e80ab 0x1eb200ac0150062 0xd8a00ac0150632 0xc34112818705e6)) (q (w 0x5201bc2c100de 0xf1c157405f84e6 0xdc1a140ad881e 0x17c18c87b2806f) (w 0x13bc01b805f800a 0x13bc02f403790ee 0x54464803680bf 0x17c43b403789de))) (q (q (w 0xf9c53f801e80bf 0xf1c2f082950046 0x1ecc3d385bd081e 0xde18c803700be) (w 0x50a02fc0070f69 0x1e9c1de805303f2 0x1ebc02f85e90f4a 0x31e028831680a7)) (q (w 0xdc277801500a6 0x1fc1e6842a802b 0x1bc54088af150e 0xb041868043082a) (w 0x5618c8037002a 0x105406d81b3009d 0x79419887b4806f 0xc6400287b304e6))))) (q (q (q (q (w 0x10e43b83190f4e 0x43c068808900a9 0x106c0968b270106 0x10c46481e500de) (w 0x1eca021c3190f12 0x10e0218319000a 0x10a027c8c903c9 0x1e9a021c07904a6)) (q (w 0xc6402f405384a2 0x79202ac8c90086 0x31c021805504b2 0x142021c3190086) (w 0xfbc06a405584a2 0x100202fc8c90086 0x36c1628a71006a 0x1ecc02183c7081e))) (q (q (w 0xa43d4403580be 0x282014c043006a 0x163c06780c305c2 0x23bc077847b07ba) (w 0x3cc0598033089a 0x1ebc00a8b7507de 0x1e24021801d0f6a 0x3fa00ac0290f4a)) (q (w 0x1ecc290812d0096 0x5602180150f52 0xc6400a802901c5 0xeec328401584a6) (w 0xa6486847107d6 0x24201ac1830029 0x4240b58175005a 0x7dc3d6815112e6)))) (q (q (q (w 0x8d40be80f3144e 0x11c41e980150b8e 0x179456082fd086e 0xa2016c03501c2) (w 0x4a438581250166 0x2cfc055402981c2 0x19440bb83bb0f56 0x1e9401b8029014e)) (q (w 0xd407085e5003a 0x3543d4802d002a 0x3c2014c41507de 0x36c072812d010e) (w 0xb624781230826 0x48450383930c6d 0x10e07280c504e2 0x1c8c3d280490055))) (q (q (w 0x179430980150502 0xae014841301c2 0xf4031807d0cc9 0x16dc021802f01d2) (w 0x184c00487b30032 0xb401580e50246 0x123c01a85e510fa 0x104c29080db025a)) (q (w 0x1b0400c40098052 0x1844c7402980d2 0x2ac492402b8a16 0xc34457402d802a) (w 0xdc015802d0052 0x242f2850b003a 0xc4a004c415006a 0x36c01b8b3f0b42))))))))) (q (q (q (q (q (q (q (w 0x2c2014c4cb0bc2 0x29c0068a5f0036 0x26bc06f85a50932 0x4ac20a801501ce) (w 0xf1c10c81b30012 0x204c51c880a8037 0x8c03a802b802a 0x6e46480270036)) (q (w 0x26bc08f80f90031 0x166c2d384990d0a 0x147c14c8037001a 0x204c0158b930156) (w 0x36c20a801d002a 0xae0d980090256 0x34168849903b5 0x147c2a1809d006e))) (q (q (w 0x105400e80150156 0x192409581b301b6 0x2eb4183402d8012 0x28e43ef80b30ca2) (w 0x69400a80f302e6 0xb61f78015005a 0x3e408f82bf0139 0x126434289af0032)) (q (w 0xdc006859b0b4e 0x7400a80ab0a3e 0x2409580db082a 0x2324015402f8366) (w 0x3200dc01b005a 0x5dc3c789211346 0xae0d98415002a 0xb7c015803f0f39)))) (q (q (q (w 0x6c3ca879713c6 0x2d4c017818101e6 0x1fe200dc015003a 0x6c3c987fb1472) (w 0xf6200dc015005e 0x3cc0598039060e 0x1fa45d6817307de 0x2fc0138015003a)) (q (w 0x200c40a80cd1472 0x2d4c00a83ef0036 0xcc3ef401b803a 0x3cc49587f9017e) (w 0x3b451383ef002a 0x29c00e867d08e2 0x1464004812b01e2 0x36c59f8087115e))) (q (q (w 0xdc18684150d82 0x23bc3c7402b8bc2 0x289c1dd802b0f26 0x2d4c06d801b167e) (w 0x6e0048207003a 0x7600a802f1249 0x2cfc01b8087115d 0x742f086c1061a)) (q (w 0x7606d84150a16 0x2400e82510035 0x6e47983348013 0x1b4c1a581350121) (w 0x404079865d08f2 0x540e882190012 0xae013821c803b 0x2a40b8803b0585))))) (q (q (q (q (w 0x544495872b0122 0x540798027043a 0x743fa82190012 0x24080801503a2) (w 0xbe27080b0805b 0x3ac08080150fea 0x141a140338012 0x24075802d0066)) (q (w 0x5c080802e805b 0xb400a80090116 0xd0a016c00901d6 0x172017c0091192) (w 0x2d4429f81df0512 0x4d432f81d70dda 0x43405480af055a 0x138457384510596))) (q (q (w 0xbc32e80bb01e6 0x602017c0150432 0xbe00a802f004e 0xbe017801103c9) (w 0xd2019c0970295 0xbe004802d005e 0x13a01cc0271019 0xd4008802d0012)) (q (w 0xf601783788077 0x79401e831506a1 0x2401685ff002a 0x1064019402d805e) (w 0x1e7c321802d0266 0xb601780350076 0x2e45c982990035 0x4ac32480950016)))) (q (q (q (w 0x1f6c18b801500a2 0x5dc10e400b8012 0x7a400a87db0016 0x740168009062e) (w 0x7a4003831701ee 0x6e004802d03ca 0x76004802d08aa 0x4017c8c90fd1)) (q (w 0x1c0f2801b003a 0xc5a00dc009005a 0xb400d84a5002e 0x24c00d401d8012) (w 0x1aca019c009005a 0x147c238848701fa 0x219c0c2821b08de 0x240038467094a))) (q (q (w 0x3ec30440358c9a 0xa0408680a91076 0x86432e80f315ce 0x7a401980010fc6) (w 0x740038467002a 0x6e01680090036 0x6a00ec00900a6 0xb600e80050dae)) (q (w 0xa04009825103ed 0x54000801b005a 0x9440334001803a 0x600080090036) (w 0x428980090055 0x23240584013802a 0x400a85130026 0x190c03581028027)))))) (q (q (q (q (q (w 0xe42ed83d303ee 0x9c49285130026 0x7da009c001002a 0x428983d30022) (w 0x2400981e5002a 0x242005c00b0023 0x134432e834b066e 0x3cc0e8800b08f2)) (q (w 0x144405c81010a16 0xc5c08280150002 0x2e10c80090022 0x1c7c04c80210671) (w 0x2e4075800b03ca 0x42888009062e 0x1152005c011002a 0x2a009c0090022))) (q (q (w 0x247c3f4401b9192 0x4400380130036 0x4cc01a40138016 0x79404982590006) (w 0x44004800b0026 0x91c22581b48017 0xc5c0df812703ca 0x1e541de8003175a)) (q (w 0x201c10e87ed101a 0x4289800b0fbe 0x240088007002a 0x2400880550017) (w 0x4e0088009062e 0x6e004801108aa 0x44003802f0025 0xd544758332803b)))) (q (q (q (w 0x24741858113016a 0x6c00e83bd0896 0x1c00a80010a26 0x962000c0130022) (w 0x4400081e504a2 0x1c6a000c00b0012 0x19ba004c00104c2 0x5b440c400b8002)) (q (w 0x460dd823f0486 0x23aa009c001049d 0x144454440158136 0x12042d380368037) (w 0x540d8401d836e 0x129401387a5008e 0x35200ac0010bd2 0x952010c0010216))) (q (q (w 0x298c04086930512 0x540e38147032e 0x6c4288817311d6 0x1e943d787ad008e) (w 0x1294266810b0052 0x42f480270a3e 0x8600080210312 0x26bc00c80f90591)) (q (w 0x15c052800d14e2 0x740a381630332 0x1eb428881730366 0x40858029082a) (w 0x9c0038b530042 0x7600082370016 0x86000810b0f4d 0x57400a401d803a))))) (q (q (q (q (w 0xfbc033850b00a2 0x1e940ec80070f6a 0x5600080270216 0x23ac3d682df0ddd) (w 0x92c00a851107ae 0xef400387b500ce 0x12943d2804103b2 0x9c1f7810b00a2)) (q (w 0x160a00ac01d0002 0x7d40f68139096a 0x1b1c18485a302fe 0x13200ec561074e) (w 0x8b2015c001004e 0x405b402d8002 0xce00080bc805f 0x8e201ac001020d))) (q (q (w 0x412540378002 0xee000826e8073 0x1da01ec0010515 0x4149403f8002) (w 0x10e00081888083 0x302007c001001d 0x408540478002 0x12e000823c8093)) (q (w 0x92026c001046d 0x10402c40018002 0x240f88035005e 0x109419c88c102aa) (w 0x54024808b0f52 0x2601581d90086 0x9600a80490f51 0x15fc195855502f5)))) (q (q (q (w 0x6c0cc81fd00ae 0x14e413a802d028e 0x17a422b88eb0c0e 0x5cc2eb851101aa) (w 0xedc20983ef0092 0x147c0aa802f006a 0x12412c401b8072 0x2c012801b004e)) (q (w 0x792004c02b0012 0x2400a87fb0052 0x240e087ac8037 0xc010801b0092) (w 0x1e22004c01b0056 0x2400a8793040e 0x540048027063e 0x5601880d88013))) (q (q (w 0x1eb2004c0130011 0x2c05682fd14ea 0x103c06d8a710802 0x1343d287a70002) (w 0x600980090f56 0xcc1ee809f12ad 0xdbc03680a7005e 0x12a409283990e16)) (q (w 0x6e20a844d095a 0x19f417e8a2d0f59 0x105400d84710802 0x144c00480db0f56) (w 0x1ea43c487ab0016 0x1e9c00980090002 0x9ec34840018092 0x14021401b8506))))))) (q (q (q (q (w 0x40ec87a50002 0x4079808e800b 0x144c0334005800a 0x12012c0090f56) (w 0x600080310092 0x1eb2002c0090095 0x148417e899f05e2 0x142e3800b0a26)) (q (w 0x8602480010042 0x12401080130f11 0x129400b80428043 0x5e010800107de) (w 0x54c0cc82e7116d 0x1a4434786b10cb6 0x9b40e486a7139a 0xc0410a838102e6))) (q (q (w 0x144c0008003098e 0x17a401085d1000a 0x1ec00e800c8007 0x4b43d683a10a36) (w 0xdc0248047001e 0x3e02487ae800b 0x402680030009 0x4c07980170016)) (q (w 0x402480248003 0x6010800b07de 0x7c006849b007d 0xe2c31d803d0146) (w 0x28dc01a83d08007 0xdc011801907ce 0x402487b4800b 0x340018042801b)))) (q (q (q (w 0x5e00081108007 0x7aa004c0090f55 0x40b9823f17aa 0x406a40198016) (w 0x7e06b8064803b 0x267c03983f10031 0x6600585d9098e 0x67408c81ff0035)) (q (w 0x3d40a9805b00e2 0x6e00580c9011a 0x2c14c80110109 0xec15b80048023) (w 0x4451280450b5e 0x176c2af851b0036 0x1afc33980190f5a 0x11dc1cc8697067a))) (q (q (w 0x12cc5bb847108e6 0x17fc0928289095a 0x11444df85130bb2 0x7c2cc40058016) (w 0x3c002870b0252 0xfbc2ff80f30836 0x5c00a8009008e 0xc000801d001a)) (q (w 0x4c0268049002e 0xe1e9800d0662 0xc00380010f69 0x92) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h58 h60 h64 h76 h79 h92 h100 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4139,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1194,Z2218,Z3178⟩,⟨(R u79 Z344 79),(R u14 Z1519 14),(R Z2406 u15 15),Z3496⟩,⟨(R u14 Z676 14),Z1785,Z2642,Z3872⟩,⟨Z980,(R u37 Z1972 37),(R u120 Z2909 120),Z4044⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1251 57),(R u37 Z2278 37),Z3231⟩,⟨(R u65 Z443 65),(R Z1575 u32 32),(R u79 Z2427 79),Z3610⟩,⟨(R u79 Z775 79),(R u100 Z1857 100),(R u120 Z2686 120),Z3984⟩,⟨(R u21 Z1044 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2933 121),(R Z4065 u32 32)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1363 u28 28) u155 155),Z2332,(R u120 Z3298 120)⟩,⟨(R u76 Z501 76),Z1640,Z2485,Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R Z2777 u56 56),Z4002⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),(R u121 Z2980 121),Z4086⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u21 Z1452 21),Z2367,Z3328⟩,⟨(R u76 Z548 76),Z1729,Z2579,Z3773⟩,⟨Z927,(R u37 Z1913 37),(R u120 Z2838 120),Z4025⟩,⟨(R u21 Z1133 21),Z2161,(R u121 Z3039 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4143,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1218 120),Z2222,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z376 u136 136),Z1530,(R u79 Z2412 79),Z3519⟩,⟨(R u14 Z683 14),(R u100 Z1797 100),Z2646,Z3902⟩,⟨Z992,(R u101 Z1985 101),(R u57 Z2921 57),(R Z4050 u32 32)⟩⟩,⟨⟨(R u65 Z63 65),Z1305,(R u37 Z2290 37),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z465 14),(R u79 Z1585 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u79 (R u76 Z808 76) 79),(R u100 Z1868 100),(R u37 (R u21 Z2710 21) 37),(R Z3988 u32 32)⟩,⟨(R u85 Z1060 85),Z2046,(R u121 Z2937 121),(R Z4070 u32 32)⟩⟩,⟨⟨(R u65 Z117 65),Z1384,Z2340,(R u120 Z3305 120)⟩,⟨Z528,(R u92 Z1651 92),Z2511,Z3670⟩,⟨Z894,(R u101 Z1895 101),(R u120 Z2793 120),Z4007⟩,⟨(R Z1102 u150 150),(R u121 Z2096 121),(R u60 (R u57 Z3001 57) 60),Z4090⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u21 Z1467 21),(R Z2378 u78 78),Z3424⟩,⟨(R u79 Z557 79),(R Z1735 u36 36),Z2591,Z3813⟩,⟨Z933,(R u101 Z1936 101),(R u120 Z2842 120),Z4029⟩,⟨(R u21 Z1144 21),Z2167,(R u57 Z3106 57),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u120 Z1226 120),(R u100 Z2254 100),Z3206⟩,⟨Z404,Z1541,Z2416,Z3525⟩,⟨(R u14 Z689 14),(R u100 Z1801 100),(R u60 Z2656 60),Z3908⟩,⟨Z1002,(R u101 Z1996 101),(R u57 Z2925 57),Z4055⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3259⟩,⟨(R u14 Z477 14),(R u79 Z1589 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u79 Z813 79),(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101),Z3992⟩,⟨(R u85 Z1066 85),(R u100 Z2050 100),(R u121 Z2941 121),(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u76 Z1426 76) 92),(R u14 Z2345 14),Z3318⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 (R u1 Z1672 1) 37),Z2548,Z3752⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),Z2797,Z4016⟩,⟨(R u85 Z1106 85),(R u121 Z2109 121),(R u57 Z3011 57),Z4094⟩⟩,⟨⟨(R u14 Z258 14),(R u85 Z1487 85),Z2382,Z3430⟩,⟨(R u76 Z613 76),(R u100 Z1752 100),Z2606,Z3821⟩,⟨Z944,Z1957,(R u120 Z2888 120),(R Z4035 u32 32)⟩,⟨(R u85 Z1159 85),Z2188,(R u57 Z3118 57),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4159,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1239 57),(R u76 Z2262 76),Z3210⟩,⟨(R u1 Z420 1),Z1553,(R u79 Z2421 79),Z3603⟩,⟨(R (R u14 Z695 14) u142 142),Z1817,(R u100 Z2676 100),Z3917⟩,⟨(R (R Z1013 u28 28) u148 148),Z2011,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4059⟩⟩,⟨⟨Z88,Z1353,(R u101 Z2322 101),Z3263⟩,⟨(R u76 Z489 76),(R u79 Z1598 79),Z2475,Z3647⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1880 37),Z2753,Z3998⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z2945 121),Z4082⟩⟩,⟨⟨Z147,(R u92 (R u76 Z1434 76) 92),Z2356,Z3323⟩,⟨(R u79 (R u76 Z544 76) 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3757⟩,⟨Z906,(R u37 Z1908 37),Z2824,Z4020⟩,⟨(R u85 Z1110 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3015 57),Z4102⟩⟩,⟨⟨(R u79 Z331 79),Z1507,Z2388,Z3489⟩,⟨(R u79 Z657 79),Z1758,(R Z2616 u179 179),Z3854⟩,⟨Z956,(R u37 Z1961 37),(R u120 Z2903 120),Z4040⟩,⟨(R u85 Z1169 85),(R (R Z2194 u44 44) u171 171),(R u121 Z3138 121),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1206 u32 32) u56 56),Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),(R u14 Z1520 14),(R Z2408 u15 15),Z3501⟩,⟨(R u14 Z677 14),(R Z1787 u36 36),Z2643,Z3899⟩,⟨Z983,(R u37 Z1973 37),(R u120 Z2910 120),Z4045⟩⟩,⟨⟨(R u1 Z44 1),Z1256,(R u37 Z2281 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z450 65),(R (R Z1577 u15 15) u32 32),(R u79 Z2428 79),Z3611⟩,⟨Z777,(R u100 Z1865 100),(R u100 Z2689 100),Z3985⟩,⟨(R u21 Z1046 21),(R u100 Z2042 100),(R u121 Z2934 121),(R Z4066 u32 32)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1364 u28 28) u155 155),(R u14 Z2333 14),(R u120 Z3299 120)⟩,⟨Z505,(R u92 Z1643 92),Z2486,Z3665⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u120 Z2790 120),Z4003⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),(R u121 Z2981 121),Z4087⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1456 21),Z2369,Z3351⟩,⟨(R u79 Z551 79),Z1730,Z2588,Z3774⟩,⟨Z929,(R u101 Z1932 101),(R u120 Z2839 120),Z4026⟩,⟨(R u21 Z1140 21),Z2164,(R u121 Z3040 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u120 Z1221 120),Z2250,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z377 u136 136),Z1533,Z2413,Z3521⟩,⟨(R u14 Z684 14),(R u100 Z1798 100),Z2647,(R Z3903 u32 32)⟩,⟨Z993,(R u101 Z1986 101),(R u57 Z2922 57),Z4051⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2296 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u14 Z466 14),Z1586,(R (R Z2457 u44 44) u176 176),Z3633⟩,⟨(R u79 (R u76 Z809 76) 79),(R u100 Z1869 100),(R u37 (R u21 Z2716 21) 37),Z3989⟩,⟨(R u85 Z1061 85),(R u120 Z2047 120),(R u121 Z2938 121),(R Z4071 u32 32)⟩⟩,⟨⟨(R u65 Z118 65),Z1393,Z2341,Z3306⟩,⟨Z532,Z1656,(R u121 Z2516 121),Z3690⟩,⟨Z895,(R u101 Z1896 101),(R u120 Z2794 120),Z4008⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),(R u60 (R u57 Z3002 57) 60),Z4091⟩⟩,⟨⟨(R u76 Z184 76),(R Z1470 u157 157),(R Z2379 u78 78),Z3425⟩,⟨(R u76 Z593 76),(R u100 Z1749 100),Z2592,Z3816⟩,⟨Z936,(R u101 Z1937 101),Z2849,Z4032⟩,⟨(R u21 Z1145 21),Z2168,(R u57 Z3111 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1227 120),(R u76 Z2256 76),Z3207⟩,⟨Z406,Z1544,(R u79 Z2417 79),Z3545⟩,⟨(R u14 Z690 14),Z1808,(R u60 Z2662 60),Z3910⟩,⟨Z1005,(R u101 Z1997 101),(R u57 Z2926 57),Z4056⟩⟩,⟨⟨(R u65 Z69 65),Z1339,(R u101 Z2311 101),Z3260⟩,⟨(R u14 Z478 14),Z1592,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642⟩,⟨(R u76 Z822 76),(R u37 Z1876 37),(R u101 (R u85 Z2742 85) 101),Z3995⟩,⟨(R u85 Z1068 85),(R u120 Z2051 120),(R u121 Z2942 121),(R Z4077 u32 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u76 Z1428 76) 92),Z2346,Z3319⟩,⟨(R u76 Z541 76),(R u37 (R u1 Z1677 1) 37),Z2551,Z3754⟩,⟨Z899,Z1905,Z2804,Z4017⟩,⟨(R u85 Z1107 85),Z2117,(R u57 Z3012 57),Z4099⟩⟩,⟨⟨(R u14 Z261 14),Z1496,Z2383,Z3446⟩,⟨Z618,(R u100 Z1753 100),Z2607,Z3823⟩,⟨Z945,Z1958,(R u120 Z2889 120),Z4036⟩,⟨(R u85 Z1166 85),(R (R Z2191 u44 44) u171 171),Z3129,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1242 57),(R u100 (R u76 Z2264 76) 100),Z3211⟩,⟨(R Z429 u137 137),Z1566,(R u79 Z2424 79),Z3606⟩,⟨(R u79 Z771 79),(R u100 Z1845 100),(R u120 (R u100 Z2679 100) 120),Z3981⟩,⟨(R (R Z1014 u28 28) u148 148),Z2020,(R u121 Z2930 121),Z4060⟩⟩,⟨⟨(R u1 Z90 1),Z1355,Z2325,(R u120 Z3292 120)⟩,⟨Z495,(R u79 Z1599 79),Z2482,Z3649⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1885 37),Z2770,Z3999⟩,⟨Z1076,Z2064,(R u121 Z2977 121),Z4083⟩⟩,⟨⟨Z153,(R u92 (R u76 Z1437 76) 92),Z2358,Z3325⟩,⟨(R u79 (R u76 Z545 76) 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),Z3765⟩,⟨Z908,(R u37 Z1910 37),(R Z2829 u56 56),Z4021⟩,⟨(R u85 Z1111 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121),Z4114⟩⟩,⟨⟨(R u79 Z334 79),(R u14 Z1510 14),Z2390,Z3491⟩,⟨(R u79 Z660 79),Z1763,(R Z2618 u179 179),Z3865⟩,⟨Z959,(R u37 Z1969 37),(R u120 Z2906 120),Z4041⟩,⟨(R u85 Z1171 85),(R (R Z2195 u44 44) u171 171),(R u121 Z3143 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u120 Z1215 120),Z2220,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z370,(R Z1522 u32 32),Z2409,Z3505⟩,⟨(R u14 Z678 14),(R Z1788 u36 36),Z2644,Z3900⟩,⟨Z985,(R u37 Z1974 37),(R u120 Z2911 120),Z4048⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1271 121),(R u37 Z2284 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z455,(R u79 Z1582 79),Z2435,Z3612⟩,⟨(R u14 Z792 14),(R u100 Z1866 100),(R u120 (R u100 Z2692 100) 120),Z3986⟩,⟨(R u21 Z1057 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z2935 121),(R Z4068 u32 32)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1365 u28 28) u155 155),Z2335,Z3300⟩,⟨(R Z510 u78 78),(R u92 Z1644 92),Z2487,Z3666⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u120 Z2791 120),Z4004⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u121 Z2982 121),Z4088⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1461 21),Z2372,Z3384⟩,⟨Z554,Z1732,Z2589,Z3800⟩,⟨Z930,(R u101 Z1933 101),(R u120 Z2840 120),Z4027⟩,⟨(R u21 Z1142 21),Z2165,(R u121 Z3041 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4147,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1223 120),(R u100 Z2251 100),Z3204⟩,⟨Z401,Z1537,Z2414,Z3522⟩,⟨(R u14 Z687 14),(R u100 Z1799 100),(R u60 Z2649 60),Z3904⟩,⟨Z995,(R u101 Z1987 101),(R u57 Z2923 57),Z4052⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3257⟩,⟨Z469,(R u79 Z1587 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u79 (R u76 Z810 76) 79),(R u100 Z1870 100),(R u37 (R u21 Z2719 21) 37),Z3990⟩,⟨(R u85 Z1064 85),(R u100 Z2048 100),(R u121 Z2939 121),(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1421 92),(R u14 Z2342 14),(R u120 Z3310 120)⟩,⟨(R (R Z533 u12 12) u15 15),Z1659,Z2541,Z3694⟩,⟨Z896,(R u101 Z1898 101),(R u120 Z2795 120),Z4013⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),(R u60 (R u57 Z3003 57) 60),Z4092⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u85 Z1475 85),(R Z2380 u78 78),Z3427⟩,⟨(R u92 (R u76 Z594 76) 92),(R u100 Z1750 100),Z2593,Z3817⟩,⟨Z941,(R u101 Z1939 101),Z2850,Z4033⟩,⟨(R u85 Z1156 85),Z2169,(R u57 Z3112 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1228 120),(R u100 (R u76 Z2258 76) 100),Z3208⟩,⟨(R u1 Z408 1),(R Z1547 u78 78),(R u79 Z2418 79),Z3546⟩,⟨(R (R u14 Z692 14) u142 142),Z1809,(R (R Z2670 u36 36) u56 56),Z3913⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1998 101),(R u57 Z2927 57),Z4057⟩⟩,⟨⟨(R u65 Z70 65),Z1341,(R u101 Z2317 101),Z3261⟩,⟨Z479,(R u79 Z1595 79),Z2464,Z3644⟩,⟨Z830,(R u37 Z1878 37),(R u101 (R u85 Z2745 85) 101),Z3996⟩,⟨(R u85 Z1069 85),Z2052,(R u121 Z2943 121),(R Z4078 u32 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1431 92),(R u14 Z2347 14),Z3321⟩,⟨(R u76 Z542 76),(R u37 (R u1 Z1678 1) 37),Z2553,Z3755⟩,⟨Z901,(R u37 Z1906 37),Z2806,Z4018⟩,⟨(R u85 Z1108 85),Z2135,(R u57 Z3013 57),Z4100⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1500,Z2385,Z3470⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1754 100),Z2610,Z3824⟩,⟨Z946,(R u37 Z1959 37),(R u120 Z2892 120),Z4037⟩,⟨(R u85 Z1167 85),(R (R Z2192 u44 44) u171 171),(R u121 Z3132 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1245 57),(R u100 (R u76 Z2267 76) 100),Z3225⟩,⟨(R u65 Z434 65),Z1571,Z2425,Z3608⟩,⟨(R u79 Z772 79),(R u100 Z1848 100),(R u120 Z2680 120),Z3982⟩,⟨(R (R Z1015 u28 28) u148 148),Z2026,(R u121 Z2931 121),Z4063⟩⟩,⟨⟨(R u1 Z92 1),Z1358,Z2329,Z3293⟩,⟨(R u76 Z499 76),(R u92 Z1637 92),Z2483,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),Z2771,Z4000⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R u121 Z2978 121),Z4084⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R u92 Z1442 92) u124 124),Z2361,Z3326⟩,⟨(R u76 Z546 76),(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),Z3767⟩,⟨Z924,(R u37 Z1911 37),(R Z2830 u56 56),Z4023⟩,⟨(R u21 Z1130 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3037 121),Z4115⟩⟩,⟨⟨(R u79 Z335 79),(R u14 Z1517 14),Z2394,Z3493⟩,⟨(R (R Z669 u69 69) u78 78),Z1765,(R Z2619 u179 179),Z3866⟩,⟨Z962,(R u37 Z1970 37),(R u120 Z2907 120),Z4042⟩,⟨Z1182,Z2201,(R u121 Z3144 121),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1217 120),Z2221,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z374 u136 136),Z1527,Z2411,Z3517⟩,⟨(R u14 Z681 14),(R u100 Z1796 100),Z2645,Z3901⟩,⟨Z989,(R Z1983 u167 167),(R u57 Z2919 57),Z4049⟩⟩,⟨⟨(R u65 Z62 65),Z1288,(R u37 Z2287 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z459,Z1583,Z2437,Z3613⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),(R u100 Z1867 100),Z2700,(R Z3987 u32 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2045 120),(R u121 Z2936 121),(R Z4069 u32 32)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1366 u28 28) u155 155),(R u14 Z2336 14),(R u120 Z3304 120)⟩,⟨Z512,(R u92 Z1650 92),(R u57 Z2490 57),Z3668⟩,⟨Z883,(R u101 Z1894 101),(R u120 Z2792 120),Z4006⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),(R u60 (R u57 Z3000 57) 60),Z4089⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1462 21),(R Z2377 u78 78),Z3385⟩,⟨(R u79 Z556 79),(R Z1734 u36 36),Z2590,Z3810⟩,⟨Z932,(R u101 Z1934 101),(R u120 Z2841 120),Z4028⟩,⟨(R u21 Z1143 21),Z2166,Z3105,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1224 120),(R u76 Z2253 76),Z3205⟩,⟨Z403,Z1539,(R u79 Z2415 79),Z3524⟩,⟨(R u14 Z688 14),(R u100 Z1800 100),Z2651,Z3905⟩,⟨Z996,(R u101 Z1995 101),(R u57 Z2924 57),Z4054⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3258⟩,⟨(R u14 Z476 14),Z1588,(R (R Z2459 u64 64) u176 176),Z3639⟩,⟨(R u79 Z811 79),(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z3991⟩,⟨(R u85 Z1065 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z2940 121),(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u76 Z1423 76) 92),Z2343,Z3317⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 (R u1 Z1666 1) 37),Z2547,Z3696⟩,⟨Z897,(R u101 Z1901 101),Z2796,Z4014⟩,⟨(R u85 Z1105 85),(R u121 Z2106 121),(R u57 Z3010 57),Z4093⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u85 Z1481 85),(R Z2381 u78 78),Z3428⟩,⟨(R u92 (R u76 Z597 76) 92),(R u100 Z1751 100),Z2594,Z3820⟩,⟨Z943,(R u101 Z1940 101),Z2858,Z4034⟩,⟨(R u85 Z1157 85),Z2170,(R u57 Z3117 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,(R u100 Z2260 100),Z3209⟩,⟨(R u1 Z414 1),(R Z1551 u78 78),Z2420,Z3559⟩,⟨(R (R u14 Z694 14) u142 142),Z1811,(R u120 Z2674 120),Z3916⟩,⟨(R (R Z1011 u28 28) u148 148),Z2009,(R u57 Z2928 57),Z4058⟩⟩,⟨⟨(R u65 Z71 65),Z1352,(R u101 Z2320 101),Z3262⟩,⟨(R u76 Z488 76),Z1597,Z2472,Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101),Z3997⟩,⟨(R u85 Z1073 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z2944 121),Z4081⟩⟩,⟨⟨Z141,(R u92 (R u76 Z1432 76) 92),(R u14 Z2348 14),Z3322⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 (R u65 Z1692 65) 101),Z2560,Z3756⟩,⟨Z903,(R u37 Z1907 37),Z2823,(R Z4019 u32 32)⟩,⟨(R u85 Z1109 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3014 57),Z4101⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u14 Z1506 14),Z2387,Z3488⟩,⟨(R u79 Z656 79),Z1755,(R Z2615 u179 179),Z3825⟩,⟨Z954,(R u37 Z1960 37),(R u120 Z2899 120),Z4039⟩,⟨(R u85 Z1168 85),(R (R Z2193 u44 44) u171 171),(R u121 Z3137 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4167,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1248 57),Z2276,Z3227⟩,⟨(R u65 Z437 65),(R (R Z1574 u15 15) u32 32),(R u79 Z2426 79),Z3609⟩,⟨(R u79 Z773 79),(R u100 Z1849 100),(R u120 (R u100 Z2685 100) 120),Z3983⟩,⟨Z1038,(R (R Z2032 u36 36) u56 56),(R u121 Z2932 121),Z4064⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1362 u28 28) u155 155),Z2330,Z3294⟩,⟨(R u76 Z500 76),(R u92 Z1639 92),Z2484,Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R Z2776 u56 56),Z4001⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),(R u121 Z2979 121),Z4085⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1449 21),Z2366,Z3327⟩,⟨(R u76 Z547 76),Z1712,(R (R Z2567 u58 58) u178 178),Z3769⟩,⟨Z925,(R u37 Z1912 37),(R u120 Z2837 120),Z4024⟩,⟨(R u21 Z1131 21),Z2154,(R u121 Z3038 121),Z4116⟩⟩,⟨⟨(R u79 Z343 79),Z1518,Z2399,Z3495⟩,⟨(R u14 Z674 14),Z1782,Z2641,Z3868⟩,⟨Z972,(R u37 Z1971 37),(R u120 Z2908 120),Z4043⟩,⟨Z1188,Z2217,Z3158,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
