import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2506578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436374118) (lf 57349) (lf 57349)) (lf 1532067) (lf 123709085573265) (lf 13503584176538449985582)) (node (node (lf 110510650499205) (lf 1597560) (lf 110510650499205) (lf 110510650499205)) (lf 1466535) (lf 15101272265) (lf 17114833147)) (node (lf 14295408773) (lf 117111478853765) (lf 69825498701911) (lf 3244301)) (node (lf 6509830173) (lf 1695949) (lf 9003074083391570215076) (lf 3309923))) (node (node (node (lf 1409359877) (lf 876584) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 5839151123) (lf 17248886961)) (node (node (lf 1140973575) (lf 123159530176596) (lf 1140973575) (lf 1140973575)) (lf 139100906021021) (lf 9224371956933029675162) (lf 139105067180221)) (node (lf 10805747849) (lf 56630151012359) (lf 140202833862863) (lf 3309861)) (node (lf 417827) (lf 5167947789) (lf 9076870068535266394278) (lf 3309947))) (node (node (node (lf 1105927) (lf 983092) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 9003002018649834406084) (lf 2007267)) (node (node (lf 7674566190327676371080) (lf 125359358771296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35738356162593) (lf 68725718556701) (lf 69826438225983)) (node (lf 119859250946194) (lf 8486430125394151096454) (lf 141302345490593) (lf 3227955)) (node (lf 94569074278532) (lf 6376005711) (lf 128108608659657) (lf 9664659472))) (node (node (node (lf 13355901063) (lf 13422362691) (lf 13355901063) (lf 13355901063)) (lf 11879686289) (lf 122609976533143) (lf 16443547861)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 1613893) (lf 139103322218653) (lf 17249050849)) (node (lf 4228128791) (lf 114912455614601) (lf 59930162520133) (lf 3244363)) (node (lf 468400752277372964) (lf 14966972559) (lf 13429788191944845590604) (lf 15771861020)))) (node (node (node (node (lf 548871) (lf 16912769148) (lf 548871) (lf 548871)) (lf 3288703013) (lf 15101206733) (lf 17114718415)) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 12819161239) (lf 8255152219) (lf 17114816699)) (node (lf 5838659603) (lf 125908377182341) (lf 8523620447) (lf 3227925)) (node (lf 35736342732817) (lf 1695939) (lf 61029808365639) (lf 3244397))) (node (node (node (lf 4630683653) (lf 17046683688) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 14295916691) (lf 1153052362329948336)) (node (node (lf 113809185431687) (lf 15772319828) (lf 113809185431687) (lf 113809185431687)) (lf 1564735) (lf 53332555816989) (lf 141304224653501)) (node (lf 1319049) (lf 98531217821735768159698950) (lf 1144037465621479638) (lf 3227943)) (node (lf 1466531) (lf 14027432133) (lf 1908841) (lf 9664004112))) (node (node (node (lf 4764852231) (lf 1597504) (lf 4764852231) (lf 4764852231)) (lf 16040583343) (lf 9003002017000365523092) (lf 2023651)) (node (node (lf 1204243) (lf 15033368672) (lf 1204243) (lf 1204243)) (lf 35738289045536) (lf 105181121517887267174711324) (lf 69826371108926)) (node (lf 414348759850500108) (lf 57729259987013) (lf 9445746397716005191888) (lf 3350935)) (node (lf 25841275035655) (lf 7449731143) (lf 1925227) (lf 10469310492))) (node (node (node (lf 40133315338247) (lf 14362001475) (lf 40133315338247) (lf 40133315338247)) (lf 3557187603) (lf 9076770979996205891734) (lf 2089207)) (node (node (lf 29139004465157) (lf 16912449643) (lf 29139004465157) (lf 29139004465157)) (lf 55531042054213) (lf 139103053652125) (lf 3227907)) (node (lf 1812127759) (lf 7969930299079227113608) (lf 57731139018789) (lf 3178833)) (node (lf 385069) (lf 44535523123217) (lf 15906676941) (lf 1335336)))) (node (node (node (node (lf 1335429) (lf 548904) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 123709085524113) (lf 9372022478413690945710)) (node (node (lf 9887797121271134789636) (lf 125357748158536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3959840795) (lf 8255135771) (lf 68727732019293)) (node (lf 1237127) (lf 1630279) (lf 69825364418639) (lf 3277083)) (node (lf 10625756967207516209168) (lf 1925339) (lf 495453140528414758) (lf 3244399))) (node (node (node (lf 11074084997) (lf 13422362676) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 1744981) (lf 1007699)) (node (node (lf 18143082815497) (lf 123159664394326) (lf 18143082815497) (lf 18143082815497)) (lf 69823350956079) (lf 53332555767885) (lf 9445872513900345131228)) (node (lf 6107144219) (lf 127008023060679) (lf 53332690051153) (lf 3195179)) (node (lf 55528357437477) (lf 15906480325) (lf 66527500755017) (lf 13087408144))) (node (node (node (lf 2582715319200744800263) (lf 15033172032) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 35737416622097) (lf 52232641372183) (lf 2056403)) (node (node (lf 5570207763) (lf 15301697636) (lf 5570207763) (lf 5570207763)) (lf 565315) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 121506572181645) (lf 468418346611163204) (lf 9445746397715736690848) (lf 3342661)) (node (lf 10847144907794593103878) (lf 4058707078566841466894) (lf 1007723) (lf 13087506460))) (node (node (node (lf 40134926016521) (lf 15301640259) (lf 40134926016521) (lf 40134926016521)) (lf 1466515) (lf 119311441764553) (lf 2056315)) (node (node (lf 10182836931262867980292) (lf 16912449656) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 55531042021381) (lf 9298167940976811278492) (lf 3326211)) (node (lf 6375858199) (lf 8560262142083443753096) (lf 468429893160960036) (lf 3162451)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 15906480301) (lf 548899)))) (node (node (node (node (lf 1597575) (lf 14362001448) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 5839167571) (lf 16040927441)) (node (node (lf 112710479126669) (lf 13422755912) (lf 112710479126669) (lf 112710479126669)) (lf 12685107379) (lf 16846135515) (lf 68727664902236)) (node (lf 14429642887) (lf 56630687899719) (lf 123710025195735) (lf 3326241)) (node (lf 15100813457) (lf 6241787981) (lf 131407277777095) (lf 3252619))) (node (node (node (lf 13221601413) (lf 15301640244) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 50583239802900) (lf 679987)) (node (node (lf 2951695233922430500872) (lf 15772336214) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11732696719620923932718) (lf 53332555702301) (lf 9335178535360133824700)) (node (lf 120407060603027) (lf 118211393151111) (lf 53332622934048) (lf 3178801)) (node (lf 55528894341157) (lf 15906480269) (lf 66527500738601) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 1925184) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 51682885550102) (lf 1728691)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 1614019) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 2214813719) (lf 114912455614661) (lf 106993846205060452603936802) (lf 3293511)) (node (lf 26940786663461) (lf 14966972615) (lf 2056427) (lf 123155772080156))) (node (node (node (lf 9731907719) (lf 876611) (lf 9731907719) (lf 9731907719)) (lf 3557179412) (lf 14564384969) (lf 8523833435)) (node (lf 14295408787) (lf 117111747322053) (lf 53332690034775) (lf 3227913)) (node (lf 423372451980951566) (lf 876621) (lf 9003074085041039229124) (lf 3342685)) (node (lf 1925293) (lf 123709085573321) (lf 1957999) (lf 14228414548))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 1925307) (lf 14027448465) (lf 17114718439)) (node (node (lf 13490004101) (lf 16912449603) (lf 13490004101) (lf 13490004101)) (lf 1564839) (lf 1794139) (lf 16980599003)) (node (lf 117108525670533) (lf 125907571875973) (lf 6510338135) (lf 3326221)) (node (lf 4362346513) (lf 1679555) (lf 9003074085041038983332) (lf 3342691))) (node (node (node (lf 4630585349) (lf 1925160) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 102157552558725185994768402) (lf 1153052362330144976)) (node (node (lf 3154255887) (lf 125358553464916) (lf 3154255887) (lf 3154255887)) (lf 139100905906333) (lf 1810525) (lf 141304224719085)) (node (lf 1319061) (lf 56630687883271) (lf 140202699612375) (lf 3326245)) (node (lf 811043) (lf 7315628109) (lf 9076843046387410583718) (lf 3342715))) (node (node (node (lf 1543577607) (lf 16912449588) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 8117540287063797563540) (lf 2007251)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738289045536) (lf 68725718491165) (lf 69827176546398)) (node (lf 1286173) (lf 8486466157489704943750) (lf 123709890961617) (lf 3277107)) (node (lf 1026915284114751620) (lf 7449747535) (lf 15638257865) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (lf 97318457409680) (lf 9076798002144061571270) (lf 138554908639444)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 46734412161093) (lf 139103053717709) (lf 3162371)) (node (lf 6375612439) (lf 128107668906183) (lf 59930162520101) (lf 3260747)) (node (lf 468396903785332744) (lf 16040714383) (lf 13429720636300764741676) (lf 10469965852)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046986878) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 123709085556881) (lf 17114718383)) (node (node (lf 15944059559941) (lf 116561655005256) (lf 15944059559941) (lf 15944059559941)) (lf 1107989973884518550) (lf 6241869851) (lf 16846119099)) (node (lf 5838659591) (lf 7822338331541218279556) (lf 69825364451415) (lf 3277077)) (node (lf 53328528777233) (lf 1794255) (lf 56631493189671) (lf 3309933))) (node (node (node (lf 4630814725) (lf 524340) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 14698602707) (lf 1153052362061512880)) (node (node (lf 113261375774854) (lf 14228062292) (lf 113261375774854) (lf 113261375774854)) (lf 4362592315) (lf 68725718605909) (lf 139104664527069)) (node (lf 1777801) (lf 118211393167559) (lf 1144037465621479630) (lf 3309863)) (node (lf 1859747) (lf 14832771277) (lf 66527500755045) (lf 9664102416))) (node (node (node (lf 2617434119) (lf 13422362688) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 9003002018649834291348) (lf 2023635)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 35738289045536) (lf 123709890978005) (lf 141304358756543)) (node (lf 103914654638235) (lf 40136939708425) (lf 8302034753247350751392) (lf 3178821)) (node (lf 56628003282983) (lf 5302181903) (lf 893035) (lf 10469408796))) (node (node (node (lf 40134925950983) (lf 14362894422) (lf 40134925950983) (lf 40134925950983)) (lf 3959840787) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 46731190509573) (lf 16913358972) (lf 46731190509573) (lf 46731190509573)) (lf 46734143692805) (lf 9298167940976811344076) (lf 3252619)) (node (lf 4228079639) (lf 8560226109437932765320) (lf 59930162274341) (lf 3211601)) (node (lf 483373) (lf 53331750412305) (lf 15906676909) (lf 426019)))) (node (node (node (node (lf 1597573) (lf 1597480) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 14027399313) (lf 16040960233)) (node (node (lf 86321394720901) (lf 126457259802696) (lf 86321394720901) (lf 86321394720901)) (lf 8254873627) (lf 4501428942933745877018) (lf 68727664902236)) (node (lf 14429642887) (lf 47834058006599) (lf 6376054863) (lf 3293467)) (node (lf 10805813393) (lf 1053962173398220994) (lf 468430992672604198) (lf 3285391))) (node (node (node (lf 13221568645) (lf 14227767348) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 51132995624981) (lf 1007667)) (node (node (lf 44533509398541) (lf 125358687682646) (lf 44533509398541) (lf 44533509398541)) (lf 8523358271) (lf 68725987057749) (lf 9445872513900345131196)) (node (lf 6107389979) (lf 118210990497927) (lf 53332555735073) (lf 3244331)) (node (lf 29139809902597) (lf 13758931085) (lf 66527500754985) (lf 109960827043856))) (node (node (node (lf 9597689991) (lf 15301640256) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 51682885648454) (lf 2056371)) (node (node (lf 3422740499) (lf 15772450916) (lf 3422740499) (lf 3422740499)) (lf 581699) (lf 121510733455517) (lf 9445881521099733975230)) (node (lf 8117288054694580748428) (lf 468414498119122952) (lf 9445746396616225063072) (lf 3162439)) (node (lf 15503581351) (lf 14027448519) (lf 1941739) (lf 109961632350236))) (node (node (node (lf 9740061023700435124228) (lf 15302418532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12550824083) (lf 14564384981) (lf 8523849851)) (node (node (lf 10182981046450943836164) (lf 17046683768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 97926090784102505085681668) (lf 9298154428528259072156) (lf 3350935)) (node (lf 279240770828025870) (lf 647245) (lf 486445941139210276) (lf 3178845)) (node (lf 1433773) (lf 12396644407632502292552) (lf 139104127590605) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 15033172008) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 6107603027) (lf 17248936145)) (node (node (lf 112710479093893) (lf 138551887888456) (lf 112710479093893) (lf 112710479093893)) (lf 12685107355) (lf 14967070931) (lf 8389492828)) (node (lf 10134659209) (lf 47833655336967) (lf 140202833862875) (lf 3178789)) (node (lf 123156108116112) (lf 7315529805) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 11074183301) (lf 15435874356) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 46734747664404) (lf 67076786634802)) (node (node (lf 2951695242168969052172) (lf 14362280022) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 17114325179) (lf 68725987057693) (lf 9445872510601273245884)) (node (lf 120409073885339) (lf 127007486173319) (lf 436900847076114464) (lf 3244337)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 57731139051561) (lf 125353990062096))) (node (node (node (lf 11208351879) (lf 983104) (lf 11208351879) (lf 11208351879)) (lf 11215841098488869093392) (lf 122610110882003) (lf 9224480056518695862450)) (node (node (lf 10403111059) (lf 15435915366) (lf 10403111059) (lf 10403111059)) (lf 1630403) (lf 123709890928797) (lf 17249067261)) (node (lf 4228128795) (lf 119310502125765) (lf 15504023779) (lf 3342663)) (node (lf 22542605918217) (lf 16040714439) (lf 1941613) (lf 125354795368476))) (node (node (node (lf 110510650499207) (lf 1925187) (lf 110510650499207) (lf 110510650499207)) (lf 29140413874196) (lf 123709622493385) (lf 8523833403)) (node (lf 117108525670547) (lf 125907840344261) (lf 69825498701915) (lf 3293449)) (node (lf 1318945) (lf 745551) (lf 9003074085041039229092) (lf 3318163)) (node (lf 1433763) (lf 14027448521) (lf 69826438291535) (lf 14362632278))))) (node (node (node (node (node (lf 548869) (lf 1925283) (lf 548869) (lf 548869)) (lf 1053944579064430754) (lf 123709085556937) (lf 16040911055)) (node (node (lf 13490069641) (lf 16913031292) (lf 13490069641) (lf 13490069641)) (lf 1564823) (lf 6376104027) (lf 16980598971)) (node (lf 954848892909928580) (lf 125908377247941) (lf 69825498701903) (lf 3244303)) (node (lf 6509830161) (lf 1794253) (lf 1892455) (lf 3178861))) (node (node (node (lf 2483134469) (lf 983080) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488437388) (lf 14430150867) (lf 1153052362330144944)) (node (node (lf 5301739535) (lf 126458065109076) (lf 5301739535) (lf 5301739535)) (lf 103916332482716) (lf 53332555817045) (lf 141304224719069)) (node (lf 1220745) (lf 98530627489893313900199942) (lf 140202699579599) (lf 3162407)) (node (lf 1351843) (lf 6241755149) (lf 9076870068535266164902) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 17046683700) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 9003002018649834406036) (lf 2007219)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362584112) (lf 105180088500219139439820828) (lf 69827176546366)) (node (lf 51129505521685) (lf 1646665) (lf 141302345474257) (lf 3309875)) (node (lf 125355399856260) (lf 5436465167) (lf 15638241481) (lf 139647641436176))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 8191327264458147414166) (lf 17114783975)) (node (node (lf 46731190509587) (lf 983147) (lf 46731190509587) (lf 46731190509587)) (lf 55530505183301) (lf 121510330736797) (lf 3187075)) (node (lf 6375612431) (lf 128106595147913) (lf 55531981545509) (lf 3293515)) (node (lf 468400752277372936) (lf 1712209) (lf 13429788191944845393964) (lf 138548935098396)))) (node (node (node (node (lf 1106053) (lf 426024) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 14027432081) (lf 140203773452495)) (node (node (lf 24740957921293) (lf 117661166649416) (lf 24740957921293) (lf 24740957921293)) (lf 4228341811) (lf 6376087635) (lf 9372081034554964132026)) (node (lf 1237139) (lf 8412634141899923931268) (lf 6376087639) (lf 3293461)) (node (lf 53330676293661) (lf 1925327) (lf 61029808136231) (lf 3342701))) (node (node (node (lf 2508919334607006007301) (lf 548916) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3288719375) (lf 14430134419) (lf 1153051262549885104)) (node (node (lf 1187857) (lf 138552693194836) (lf 1187857) (lf 1187857)) (lf 69823350956091) (lf 51133398294557) (lf 139104664527037)) (node (lf 972865490509791368) (lf 127007486189767) (lf 1144037465621446862) (lf 3326247)) (node (lf 1351717) (lf 15906513101) (lf 57731273498697) (lf 9664200720))) (node (node (node (lf 4764917767) (lf 14227767360) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 1761367) (lf 2023603)) (node (node (lf 1812111379) (lf 139653010145376) (lf 1812111379) (lf 1812111379)) (lf 4362469408) (lf 139103322218715) (lf 140203773386943)) (node (lf 103914386186381) (lf 44535120453641) (lf 9445746397716005191840) (lf 3227973)) (node (lf 56627600613383) (lf 7449862223) (lf 909419) (lf 10469507100))) (node (node (node (lf 40133315338245) (lf 15033172035) (lf 40133315338245) (lf 40133315338245)) (lf 11289668610479358230546) (lf 9076798001593970114710) (lf 2023655)) (node (node (lf 46732801187861) (lf 17046683755) (lf 46732801187861) (lf 46732801187861)) (lf 55530236715013) (lf 8265136760400524181660) (lf 3260675)) (node (lf 6375858203) (lf 8560262138234951729288) (lf 486445941139456068) (lf 3293521)) (node (lf 483375) (lf 53331750395977) (lf 16980484301) (lf 1335348)))) (node (node (node (node (lf 1204359) (lf 13422362664) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 15101206673) (lf 17248936173)) (node (node (lf 112709673787525) (lf 13422649416) (lf 112709673787525) (lf 112709673787525)) (lf 549473243359494170) (lf 14967087323) (lf 8389607532)) (node (lf 1761431) (lf 56630151028807) (lf 8523604055) (lf 3326235)) (node (lf 15100813469) (lf 1679437) (lf 495453140528185382) (lf 3309935))) (node (node (node (lf 10000375941) (lf 14362001460) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 51132995510293) (lf 811091)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 8523341883) (lf 53332555767837) (lf 9445872513900345000124)) (node (lf 10404369013426366930962) (lf 127007083520135) (lf 53332622934096) (lf 3309867)) (node (lf 55528894308389) (lf 15906611405) (lf 57731273269289) (lf 116557896908816))) (node (node (node (lf 10134560903) (lf 15435874368) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 51682885648406) (lf 1859795)) (node (node (lf 3025491222364862709779) (lf 15301804132) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 680003) (lf 139103053766813) (lf 9445881521099197104318)) (node (lf 8117414157133615939732) (lf 468418346611163144) (lf 1859683) (lf 3211591)) (node (lf 15503515783) (lf 14966989007) (lf 1958123) (lf 116558702215196))) (node (node (node (lf 9740205138888510980100) (lf 15435874371) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 29140480991253) (lf 123709622509769) (lf 8389615707)) (node (node (lf 10182981059645553156114) (lf 139654889193596) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 97926681079912863791333380) (lf 9298167940976408625308) (lf 3178761)) (node (lf 423355958903881742) (lf 630851) (lf 128108474179749) (lf 3244381)) (node (lf 1417379) (lf 12396576851988690042896) (lf 139104127590573) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 15301640232) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 5704933395) (lf 17248936113)) (node (node (lf 918828891648401540) (lf 139651399532616) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325083) (lf 16846151899) (lf 141304224768189)) (node (lf 1319063) (lf 56629748359175) (lf 123710025162959) (lf 3227941)) (node (lf 303139) (lf 6241755205) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 13221666949) (lf 876596) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 414377900465750036) (lf 2023669)) (node (node (lf 2951695242168969052168) (lf 138552827412566) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 17114325167) (lf 68725718556749) (lf 2089087)) (node (lf 102265051635858) (lf 127008023044231) (lf 53332622835744) (lf 3309873)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 66527500509225) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 16912449600) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681342992) (lf 122610110881991) (lf 16980549861)) (node (node (lf 12013723795) (lf 15772467302) (lf 12013723795) (lf 12013723795)) (lf 1728707) (lf 139103322218701) (lf 141304359002337)) (node (lf 6375612443) (lf 128106595147973) (lf 8634112179769926238370) (lf 3162443)) (node (lf 26940786663433) (lf 13893165199) (lf 68726792429645) (lf 126454307012636))) (node (node (node (lf 13490004103) (lf 1925315) (lf 13490004103) (lf 13490004103)) (lf 3557064724) (lf 15101272277) (lf 8255135803)) (node (lf 10537312389) (lf 112713432342661) (lf 6510338139) (lf 3326217)) (node (lf 2214830097) (lf 876635) (lf 8707908163813707907236) (lf 3162467)) (node (lf 1532079) (lf 114912858284177) (lf 69826438291503) (lf 15033720928))))) (node (node (node (node (node (lf 155655) (lf 1335416) (lf 155655) (lf 155655)) (lf 1417261) (lf 14027432137) (lf 16040911023)) (node (node (lf 900799099506311300) (lf 17046683715) (lf 900799099506311300) (lf 900799099506311300)) (lf 2023575) (lf 6241869907) (lf 17114816731)) (node (lf 1237015) (lf 125907840311429) (lf 6510338127) (lf 3178773)) (node (lf 6510092321) (lf 1925325) (lf 61029942616135) (lf 3195245))) (node (node (node (lf 2483200005) (lf 16912449576) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 14698586323) (lf 1071986469257216176)) (node (node (lf 9961593105863934074886) (lf 14227955796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 138551150198956) (lf 68725987057755) (lf 141304224719037)) (node (lf 1777813) (lf 98531217785703672605851654) (lf 1008928926708973774) (lf 3211559)) (node (lf 1368227) (lf 7315496973) (lf 9076870067985174806694) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 548928) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 9002984002601856041108) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362584096) (lf 105181121531399715726917660) (lf 69827176415294)) (node (lf 144131132739452940) (lf 44535120453701) (lf 123709890896033) (lf 3244351)) (node (lf 1368103) (lf 6375989319) (lf 128108541542600) (lf 10940022812))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 46732801122323) (lf 1925240) (lf 46732801122323) (lf 46732801122323)) (lf 42336097181701) (lf 139103053717661) (lf 3195139)) (node (lf 6375858209) (lf 8560262142083443769540) (lf 59930430971941) (lf 3342667)) (node (lf 468400752277356552) (lf 53331750412361) (lf 16980484325) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 524328) (lf 1204357) (lf 1204357)) (lf 486415151055273996) (lf 15101206729) (lf 140203773452463)) (node (node (lf 9887797121270329483268) (lf 123158724870216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8254906427) (lf 8255168603) (lf 2072701)) (node (lf 14429642899) (lf 8412670172895966150788) (lf 8523604059) (lf 3244315)) (node (lf 53330676293649) (lf 1794243) (lf 495453140528414790) (lf 3211631))) (node (node (node (lf 9463472261) (lf 1597492) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 14698569875) (lf 1007715)) (node (node (lf 9346855575561) (lf 139652204838996) (lf 9346855575561) (lf 9346855575561)) (lf 4362592303) (lf 68725718605853) (lf 139104127525053)) (node (lf 3959660571) (lf 113812943986823) (lf 1843297) (lf 3162411)) (node (lf 29140078370853) (lf 14832738501) (lf 57731273498665) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 14362001472) (lf 4765048839) (lf 4765048839)) (lf 26941189333009) (lf 47834326425623) (lf 2056419)) (node (node (lf 3422724115) (lf 126459138850916) (lf 3422724115) (lf 3422724115)) (lf 1597507) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 88521223348365) (lf 44535120437257) (lf 9445746397716005126304) (lf 3293509)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 876643) (lf 10469531676))) (node (node (node (lf 40134925950981) (lf 15033983072) (lf 40134925950981) (lf 40134925950981)) (lf 1532083) (lf 123709622509781) (lf 2023639)) (node (node (lf 46732801122309) (lf 17047576702) (lf 46732801122309) (lf 46732801122309)) (lf 55531042086981) (lf 9298167940976811344028) (lf 3293443)) (node (lf 4228046863) (lf 8560262142083443769480) (lf 486445941139456036) (lf 3342673)) (node (lf 876603) (lf 44535388905489) (lf 16980484269) (lf 1335360)))) (node (node (node (node (lf 1335431) (lf 14227767336) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 1728595) (lf 16040960209)) (node (node (lf 95118293082253) (lf 15772221512) (lf 95118293082253) (lf 95118293082253)) (lf 12819341499) (lf 14832853203) (lf 8389607516)) (node (lf 14429642899) (lf 43435608825863) (lf 8523604047) (lf 3244321)) (node (lf 123705863938193) (lf 5436448837) (lf 135805726957799) (lf 3342703))) (node (node (node (lf 11074117765) (lf 15033172020) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 50583239802948) (lf 811059)) (node (node (lf 2951623176328392572936) (lf 14362173526) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8523341871) (lf 68725987057741) (lf 9445872513899808129212)) (node (lf 102814874558611) (lf 127008023109831) (lf 436900847076114464) (lf 3326251)) (node (lf 55528088969221) (lf 14832738445) (lf 66527500738633) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 876608) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 47834259308566) (lf 1859763)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 811075) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 8117414157133615890572) (lf 468418346611146760) (lf 6913040483) (lf 3227975)) (node (lf 1035923583015338118) (lf 16040730831) (lf 1925347) (lf 117658213859356))) (node (node (node (lf 9740205152082650513412) (lf 15436636262) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 3557179428) (lf 15101272279) (lf 8389615675)) (node (lf 10537312403) (lf 97926681115943859833552900) (lf 1826911) (lf 3211529)) (node (lf 423372451980984334) (lf 745549) (lf 130307497435301) (lf 3277149)) (node (lf 1532077) (lf 12396644407632502292496) (lf 9298226494919463764140) (lf 13423108168)))) (node (node (node (node (lf 873787397950718084) (lf 15435874344) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 6107619411) (lf 17248919785)) (node (node (lf 918828892453707908) (lf 117661971955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 16845856923) (lf 14967070875) (lf 139105067180253)) (node (lf 1777815) (lf 56630687948871) (lf 140202833862871) (lf 3260709)) (node (lf 319523) (lf 7315497029) (lf 9076870068535266394310) (lf 3277179))) (node (node (node (lf 13221798021) (lf 1925172) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 50583239688212) (lf 2056437)) (node (node (lf 2951695242168969035784) (lf 139652339056726) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 139650796044462) (lf 51132995575837) (lf 69827243663423)) (node (lf 119859250954395) (lf 7896134315035445444742) (lf 53332488618016) (lf 3326257)) (node (lf 88255274414894044026257412) (lf 5436465223) (lf 15638257893) (lf 15771762704))) (node (node (node (lf 11208417415) (lf 17046683712) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 122609976631495) (lf 16980549845)) (node (node (lf 7748434236364146507923) (lf 15436021862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1859779) (lf 123709890863261) (lf 17249067233)) (node (lf 2214780943) (lf 110514274869385) (lf 1876069) (lf 3195211)) (node (lf 26940786647049) (lf 16040845519) (lf 68726792429613) (lf 10469859356))) (node (node (node (lf 9731907717) (lf 983107) (lf 9731907717) (lf 9731907717)) (lf 1564851) (lf 14564368585) (lf 114248139091603012690067514)) (node (lf 14295474325) (lf 125908377215173) (lf 53332690001999) (lf 3178765)) (node (lf 4362346525) (lf 12175328519692063703106) (lf 9003056068993060733092) (lf 3228003)) (node (lf 1925295) (lf 15101206735) (lf 13503516619794991923246) (lf 15302156388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114a33fc5d10cfd 0x13fc22948f78632 0x19cc36348f9863e 0x23f620c845491f7) (w 0x23fe3498631086d 0x272480c6310d8d 0x18fc35b409d8766 0x149423146b78d76)) (q (w 0x91c14546bb8cce 0xa8c10282bd0da2 0x160a481c6b70542 0x16822bec57d0c82) (w 0x1b3a2c1c64d0cae 0x1944367464d8cd2 0xf418649058c96 0x1ac422084450bce))) (q (q (w 0x241e213865f0d06 0x54c0ab829b0281 0x112c32184429213 0x1ac432884448887) (w 0x1a04358444b8cbe 0x106421c490b8cbe 0x243e3338466921b 0x11aa488c6730d2d)) (q (w 0xcac232c4650c96 0x179c41c446b8a3a 0x179c45149139086 0x191c3584915915a) (w 0x24662ab858e922f 0x246e46484811131 0x2476418847f1065 0x214c48fc5e71215)))) (q (q (q (w 0x2486426885d10be 0x20a4413891f1039 0x1e743af491f902e 0x249620785489247) (w 0x249e40b847d1035 0x2282494c6810d69 0x222a495c88f08fe 0x24ae495848108fa)) (q (w 0x24b644784791161 0x24b423b84811119 0x24be31a8570925b 0x2132498c5e70af1) (w 0x11a2499c84b08fe 0x18c436149358662 0x110249cc453126f 0x1204428493b85f2))) (q (q (w 0x1204466493d9096 0x1a04359493f913a 0x250e19984649283 0x1b7449449458a3e) (w 0x251e17c84429253 0x1f624a4c40f0aa5 0x1ada4a5c7d30902 0x197c455494d8bce)) (q (w 0x254632f8832929f 0xdfc39a877b0ec9 0x182c102495383e2 0xf2c1e7893892ab) (w 0x24e6199801e879f 0x1cde0f886f30e6d 0x15c24abc64308d1 0x3fc41949598c6e))))) (q (q (q (q (w 0xea41b7495b8f96 0x220400f495d86da 0x17b435b4881900e 0x11e445d495f89d2) (w 0x3ec22149619132 0x16924b1c2f909ca 0xaec10249658cda 0x24e616d893892cf)) (q (w 0x1ada4b4c19510a1 0x106421d496b8bb6 0x250e28c894292db 0x1b1a4b7c1950259) (w 0x1a0c25049718cf2 0x25d626e854892e7 0x7c24bbc6390875 0x191435847358e6a))) (q (q (w 0x1282481c90312f3 0x11524bdc42f0272 0x43400f497d9202 0x1a5a4bfc8890222) (w 0x6d413e49818976 0x261624c865a9307 0x4b24c3c4e5128d 0x1e6c3974989810a)) (q (w 0x263617f857e9317 0x23c0f8898b0dfd 0x1bfe2038370811f 0x9e24c5c6330d2d) (w 0x1404229498f8c72 0x264e28184529323 0x1e3a4cac1870a71 0x17fc491c37f1246)))) (q (q (q (w 0x266615982ca932f 0x2676125899b830e 0x1ba24cfc6810d9d 0x2c39989a18f32) (w 0x269625184489347 0x1d824d3c2b311f5 0x26861bf800b1342 0x1d824d4c5db0d29)) (q (w 0x18bc2b749ab8f32 0x26be1748436935b 0x15e24d8c4191321 0x17cc2bd49b38be6) (w 0x26de04c80c0936b 0xa8615082a30409 0x14f24dcc1b50ae1 0x1bcc37849bb8a12))) (q (q (w 0x10dc31a856c8de3 0x26f6137865a8de7 0xdc2345c42b0d16 0x6d40f049bf8102) (w 0x270e27b89a69383 0x10e24e2c6830cb5 0x272625a89c781da 0x272e0da85bb0ae1)) (q (w 0x273642982e91095 0x85e31582170c45 0x8124e7c6230bee 0xf9429f46898d12) (w 0x1bac374800a93a3 0x9ec31c84388dd3 0x274e28485388dd7 0x275641882e91071)))))) (q (q (q (q (q (w 0x1a4a4ebc7370f2d 0x268c0f849d9873e 0x276e31982789347 0x15b2399c73303e1) (w 0x1d841bf49dd8c5e 0x277e31886968ec3 0x179c2bd49e1886e 0x27964bb827a93c7)) (q (w 0x10ea4f3c5f50af5 0x18cc36349e985c2 0x27b6258843693d7 0x1b8e37286e30015) (w 0x1162372c4b50a71 0x176434449ef820e 0x27c627b85388d13 0x275a4f9c6810da1))) (q (q (w 0x1b1c11b85ff055a 0x25c06149d78d86 0x27de4c5827893eb 0x30a4fcc6731301) (w 0x140441449fb84c2 0x1fc06049fd9032 0x2806273844493ff 0x14e2501c0ed04f1)) (q (w 0x10942334a058302 0x28262818994940f 0xa9a4ffc09313fd 0x9641664a0b8536) (w 0x283e3188452941b 0x110a508c1ad04f9 0xf4c2a54a1385c2 0x285e2128446942b)))) (q (q (q (w 0x145450cc2b30d8d 0x287631b856e9437 0x13044864a1f84f6 0x1892511c0ed1443) (w 0x2aa512c62b075a 0x130421c4245848a 0x4bc0988952944f 0x7cc0fb82be825f)) (q (w 0x10ac28c84629453 0x45c21684689457 0x45c4404a2d8cde 0x28c61828440945f) (w 0x10ea519c2e10b01 0x17f44a949cd939a 0x18d42c94a358bf6 0x28e62078370946f))) (q (q (w 0x154a51dc55b0b41 0x10ea51ec4dd080a 0x28fe1a2841913aa 0x1542520c3ff0aa1) (w 0x1162521c3ff0a3a 0xb841dd4a458632 0x29262378a06948f 0x167a525c2e10ae1)) (q (w 0x16cc4494a4d8bf2 0x179c3594a4f8b7a 0x294e30186ce94a3 0x2a52ac66b0b4d) (w 0x19942d046f18de2 0x296628f846494af 0x156c2df866b0b45 0x2976038835694b7))))) (q (q (q (q (w 0x16424b3c2bd12cd 0x147c4874a5f8aae 0x298e2f3858094c3 0x2442532c6e110b9) (w 0x10540634a678982 0x29ae2ab859294d3 0x19cc50d4a6d8632 0x103c2e1836e94df)) (q (w 0x29ce26c844494e3 0x289a526c3111499 0x156c2cf4a2781da 0x29de019844694eb) (w 0x29c253cc6730d89 0x182c3444a7b866a 0x1b4a53ec6d70da6 0x26ac3a64a7f8552))) (q (q (w 0x16024d5c2f506fe 0x2a0e3588a818c9e 0x1b5636a86470dad 0x70e01b821b0385) (w 0x91204ec0390139 0x6940e1424580b6 0x1a362ec868c8387 0xd0a308c5d50c21)) (q (w 0xb6c1a0434385b6 0x157616f855c8683 0xc3a19fc2db067d 0xb64185430f85b2) (w 0xc3616c830c8617 0x75a235c47508d5 0x174c2fb41d7834e 0x7060d281c08bef)))) (q (q (q (w 0x17820e2c1a50389 0x172c2f245e18b96 0x178e2e585e28bcb 0x7420e7c19f039d) (w 0x684136419f833e 0x9b616a842283a3 0xbd217bc2d105ed 0xb4c19242f585a2)) (q (w 0xca61698328864b 0x1802193c2d3064d 0xb4417944238b9a 0x17fe2e685fe85e7) (w 0x6f22acc5cf0ab1 0x6740df41bd833a 0x180623a8944837f 0x26d236bc80b12fd))) (q (q (w 0x19844c649458cba 0x263632e89e692ff 0x29b24dac19313fd 0x197454149e78b5a) (w 0x241e1c7890693ff 0x28121e7c511079d 0x173451a4a6d8976 0x240e3408902946b)) (q (w 0x2a377c6ef0015 0x1bb400546e78dce 0x1bb639781f08017 0x7420f8c73103e1) (w 0x1d0c0e8472f8e82 0x7463a281d08e63 0xdfa3a0c75d06fd 0x1d8c1bf47438ebe))))))) (q (q (q (q (q (q (w 0x1d763b2837e8e8b 0x9b21bfc76706fd 0x1dfc2ac426d8ee2 0x1d8e3c185588ebf) (w 0x15623b2c7810ab1 0x1e7c33f45598efa 0x1dc63d1867e8ecf 0x1c9233fc7a10cfd)) (q (w 0x1e6c3a947258f36 0x1bb63cd86ec8ea7 0x9b23a0c79b0e81 0x1e6c2ac426d8f36) (w 0x1df63ce87868ab3 0x7c2373c79d0dcd 0x1e743a141f18f3a 0x1be63cc86f88e87))) (q (q (w 0x1c72384c7990e11 0x1e64394471d8f32 0x1d363cc874c8e53 0x1cba3abc7990ead) (w 0x1e643af472f8f32 0x1c7e3c9871e8ebf 0x1d12005c7930015 0x1dec37d47458f26)) (q (w 0x1c363bd870c8df7 0x1d3a389c77b0e25 0x1dec3ac474f8ef6 0x1db63bd876c8eb3) (w 0x1d72377c77b0ddd 0x1d24391475d8ef6 0x1c563a487148e47 0x1bf2396c7490e59)))) (q (q (q (w 0x1d2438146fd8e92 0x1c663a487188e07 0x7a39fc7490e7d 0xe2400f474990fa) (w 0xb7616e801e8713 0x7a16cc2d9003d 0xb6c00f42cf859e 0xb7e16f801e85b7)) (q (w 0x7a1c1c383003d 0x204c00f438f871e 0x1dfe439801e8ef7 0x7a3c0c863003d) (w 0x212400f478390ce 0x1e4e442801e8f0f 0x7a3ccc889003d 0x21dc00f479b90d6))) (q (q (w 0x1e7e437801e8f3b 0x7a3d0c82f003d 0x1f4400f47a38f62 0x7600e8392803f) (w 0xe4a3d8c7f50725 0x641c940138026 0xe4e40287b08033 0x15723a4c8050e91)) (q (w 0x1fcc167455d8356 0xb7e0d582de859f 0x1d923b1c1a30ec5 0x68c2ac47658346) (w 0x68e0d1875e8ab3 0x1dfa3afc7e90ef5 0x1fdc3c0477b8ffe 0x1e063fc87828eff))))) (q (q (q (q (w 0x1e4a3c1c7ef0f0d 0x202c3cc47879012 0x1e663fd879a8f27 0x1e7a3cdc8010f39) (w 0x1fb43d0479d8ffa 0x1e863d387a28f3f 0x241a00fc7c7003d 0x19a448147a3870a)) (q (w 0x1ec60da8a1e8f4f 0x1f46088810d0f05 0x195434d85db0b01 0x198422184470946) (w 0x204e4ac82768feb 0x1f453d482f836a 0x10a418082dc9093 0x197c26c84450886))) (q (q (w 0x16f42dc889090c7 0x9a413389a290cf 0x9f413c81b310d7 0x171417f837090df) (w 0x220243bc40f10e7 0x239c0098019003a 0x103c181837090fb 0x43416c48858b8a)) (q (w 0x43444048898222 0x102431149038222 0x148400c49078bd2 0x88435a49598a36) (w 0x29ee15982c6943f 0x254a541c0ed0875 0x15c42e5820b073e 0xc6441d4a858ade)))) (q (q (q (w 0xc6c3744a879062 0x2a2622a84590842 0x2a2e289850d0eb9 0x2a3629083ff0a91) (w 0x2a3e088810d0ebd 0x2a46088810d0f3d 0x2682549c2e10891 0x9e24d0c41d0836)) (q (w 0x7344d14a9592ee 0x1a0436949a38396 0x6b40e381e0952f 0x25c627d89709533) (w 0x14e254dc65108d1 0x129421b4a9d89fa 0x13ee27d8538953f 0x67c0f04aa1894a))) (q (q (w 0x2a963338a969547 0x2a724b5c4a312d5 0x148c43e4a9d894a 0x13ee25484fa954f) (w 0x1b22554c3b3013d 0xcbc1b44aab8a12 0x2ab619586ba865f 0x1e0a49dc4e31275)) (q (w 0x2abe0098019003a 0x23bc00980190f25 0x24c04080c69563 0x2ace25184388127) (w 0x269255ac2b50d8d 0x1a5447449a581c2 0x2ae62e585d1156f 0x2aee1d980390619)))))) (q (q (q (q (q (w 0x1a5a55ec5d10d25 0x4645174abf8cee 0x8ac11786c4945f 0xb5416884369583) (w 0x8ac11786c89587 0x1d0a563c25d158b 0x2b261fa876b153a 0x2b2e3a087850bc9)) (q (w 0x2b362e5820b0736 0x82c565c5cb1595 0x2b460148572959f 0xfd4569c7410ed1) (w 0x19ac198846295ab 0x2b6610585e495af 0xa417986f10ea1 0x11c42334adb85a2))) (q (q (w 0x1b6c4cf4add884a 0x2b862e7856e95bf 0x2af2571c6db1549 0xbbc3794abd8b96) (w 0x158c31d4ae58bba 0x2ba6026859295cf 0x2bae117822914bd 0x163a576c5570add)) (q (w 0x2bc61e38aef879a 0xbca574c04b15d1 0x180c31542f3872e 0x2bd62ab856c95e7) (w 0x2b4257bc13502ed 0xf9c3b04ad1836e 0xe741d1857295f3 0x121c068826c95f7)))) (q (q (q (w 0x1cdc3c6426d8866 0x1b0a243c5cb15b2 0x1b1a57ec5d10b9a 0x217a57fc2ad0cf6) (w 0x15b2580c85d0db6 0xcc42cf4b038746 0x2c1e30185c3160b 0x67a584c4250891)) (q (w 0x1b0a585c7850e4a 0x2c36282853d0786 0x1a52570c5cb15c1 0xab41634b0f8bbe) (w 0x2b9e3488ae69623 0xb624eec9dd0d29 0x155c31d4b13807e 0x2c5e15582c6962b))) (q (q (w 0x5ca57bc22d15ed 0x2c3a58cc22b045a 0x18ea587c5df135a 0x643bd44338866) (w 0x1a6a58dc013003a 0x180c36c4b1d8416 0x10942388934963f 0x2c8e15782ca9643)) (q (w 0x104c592c5c306d5 0x1a0436d86b4964f 0x199c30185a49653 0x2cb60ea828a9657) (w 0x2c4a597c2a90d8d 0x21645574b13834a 0xe5c1cd86f2955f 0x2cce33886d89663))))) (q (q (q (q (w 0x18a259ac7910bfd 0x19ec3624b3784c2 0x2cee2aa85709673 0x2cf622383af09e1) (w 0x250259fc609133d 0x71c1454b418bde 0xb6a5a2c1071687 0xe6c47f4b47803a)) (q (w 0x1e2c2f14b49872e 0x1e5c2ff4b4b8eba 0x25c2f78224969b 0x2d3e2ed862c844b) (w 0x1a5a5a8c4b30a71 0x94c39a4b538cea 0x74c2d04b55849a 0x643cc4b578c0e))) (q (q (w 0x2d6645c801d0026 0x14f25adc6690da1 0x19542cf4b5d87ce 0x170c198860308da) (w 0x2d8632786d896bf 0x2cac5af859f0512 0xa26198866b0c06 0x19bc199811908d1)) (q (w 0x2d8e57f89529657 0x1b225b2c41b086d 0x1a1435c4b678566 0xa262e1828896d3) (w 0x28962e186031449 0x2b5e238842515ad 0x8125b5c5f90d85 0x1a142d1859f048e)))) (q (q (q (w 0x1adc35a85ef0c9e 0x2dbe00a80aa96db 0x2dc61fd840710f9 0x14e25b9c1c903c9) (w 0x645894b758946 0x2de6009830c96ef 0x2ac254fc41b153d 0x1b62558c8ef003a)) (q (w 0x12ec29c4b7b87b6 0x176436788ee96fb 0xccc5a34b7f8baa 0xcc42324b478656) (w 0x6a44e283929703 0xdba4e2c2df05b6 0xdba040c4130102 0x15725c1c07b0826))) (q (q (w 0xcc1b3455d8bae 0x4642324b8586de 0x10b416e4b878666 0x2e2e18783689713) (w 0x273a5c6c6730d85 0x2640ab4b8f8c12 0x17b4271890a9723 0xd441e3853c9727)) (q (w 0x9445914b9587ce 0x2e5e57582ca9647 0x15b2577c31515dd 0x21925ccc2e50bba) (w 0x141c29e4b9b9586 0x2bc429e4b9d87ce 0xc96027832495e3 0x178c17a874f0f15)))))))) (q (q (q (q (q (q (q (w 0x177417788fe973f 0xf0c1df858e91ff 0x108a578caf11743 0xd444304ba38f1e) (w 0x118a5d2c2d305a2 0x170c2cf4ba78a46 0x199c5834ba98c06 0x1b642fc8590960f)) (q (w 0x2eae34b86710c5e 0x16662cc83db0681 0x13be27a838509dd 0x1bb427ac7850bc5) (w 0x314017809e975b 0x6343724baf8186 0x2ece1fc85509763 0xd41db8151013d))) (q (q (w 0xd606080c5042a 0x1b1a0a8c66913e5 0x1b843114bb589ee 0x2ee637086b0976f) (w 0x110a5ddc4f708a5 0x179c3584bbd89b2 0x2f063418bbf8cba 0xd4a5e1c6df0a99)) (q (w 0x1641a04bc585d2 0x119c234851d178f 0x2f2e2f4857c9793 0x119a5e6c5e90c59) (w 0x17bc35b4bcf822a 0x2f4e03e82dc97a3 0x207a5eac3d90681 0xbd25ebc8150b62)))) (q (q (q (w 0x14d25ecc6e30e96 0x28dc47b4bdb8a06 0x3dc07e875e946f 0x61c281853c97bb) (w 0x2f862ad857a97bf 0x18a25f1c42508d1 0x8345654be587ca 0x15b45f4c57117cf)) (q (w 0xf3e1e783d097d7 0x18b21e8c4250881 0x4645f14bed881e 0x129c27c853897df) (w 0x2fce58e82cc97e3 0x11d45fac40f0aa1 0x1214246843897ef 0x110401e8444891b))) (q (q (w 0x2fee2ad834097f3 0x10fa5fec4b31585 0x14045d84bff896a 0x300e4c888869803) (w 0x301620784750a91 0x40e08183010885 0x301e43882ff10c1 0x2212604c4150a9d)) (q (w 0x103c2a548858106 0xb34059808e9817 0x63429f814917e6 0x1443c87f10976) (w 0x199458f408f86ea 0x2c7e04287ae8167 0x1834606c32d0b3d 0x16e42b84c0f8cca))))) (q (q (q (q (w 0x294e3328a529823 0x13dc28f88fb110d 0x285628e8a149827 0x10ea04dc09b1211) (w 0xfe42a54c1581c2 0x19ac5824c178a3a 0xb5416984569833 0x30762de88109837)) (q (w 0xb44169806706a6 0x182429086d4983f 0x7400982ce9843 0x2942612c3ff1847) (w 0x307c4304a518cba 0x16f41a94c278106 0x11a2614c2d105a6 0x6d46084c2b8cd6))) (q (q (w 0x18ea608c2d705a2 0x8740e04c2d8ce6 0x30c617f87f4985f 0x24d2619c58f10e9) (w 0x102461249358cd6 0x30d617f8446984b 0x30de198840f1709 0x30e632f84e70d71)) (q (w 0x154261dc65f14e5 0xf642344c3d8802 0xf642954c3f88ce 0x310e342813e9883) (w 0x311622283af088d 0xb2a59ecb3d0889 0x17e42c74c4784b2 0x309643d8c249893)))) (q (q (q (w 0x119a625c4d70885 0x1192626c46300c2 0x61c1654c4f8672 0x314e4af830a98a3) (w 0x154a62ac05f08d1 0xbfc2bc4c578812 0x6b407087f498b3 0x30d23fac27704f2)) (q (w 0x197c49d4c358cc2 0x280249dc42508e2 0x11cc500c65f01fe 0x30540964c5b884a) (w 0x257260ac2d105aa 0x1944626495d8666 0x30a44084c5d8c8e 0x101417d836898bf))) (q (q (w 0x2fde28f8bf698c3 0x10241ff80191849 0x179c35885530d06 0x62612c87b0dc2) (w 0x15224a1c46b1286 0x10a42224c638a3e 0x21ec00c8c2298cb 0x319e11f86289847)) (q (w 0x1474627c113189d 0xccc630894298d3 0x4b24a1c07d0226 0x10a461a4c6181c2) (w 0x25ce28c897298d7 0xd4a636c5211845 0x308a637c2d105a6 0x21a2638c5190a3a)))))) (q (q (q (q (q (w 0x1a1c2504c7388a6 0xb546164c758a36 0x20c1b44c2d85ae 0x31e62158c4c98ef) (w 0x24d263dc0f9059d 0x40463d4c7d885a 0x31fe04c80c698f7 0x156c2bc4c81881a)) (q (w 0x13dc29e4c8385fe 0x171417f8366990b 0x15f2643c32b07f6 0x6341664c89835a) (w 0x32360c682c69917 0x119403e83d506d1 0x1f41c44c8f8226 0x324e03e812c9923))) (q (q (w 0x118a64ac5030a71 0x61c1634c978682 0xf4617f83d09933 0x308c5168c9106d9) (w 0x324643d87f3168e 0x3e43e78bff10c9 0x9c406f80e101ee 0x127c63882cf10da)) (q (w 0x324421584671656 0x2ffe08a866f05a2 0x2ffa648c2a90515 0x71c0f24bff8dfe) (w 0xb2c64dc2a90516 0x266264ec259031e 0x29844438c9f8306 0x211c12c8c9d10da)))) (q (q (q (w 0x10b449a88750b66 0x20443d782cf04e2 0x2ffc033808500fa 0x2ffe337887f022a) (w 0x31c464ec42b08cd 0x328633784051846 0x266412c84130f5d 0x119c2918887030e)) (q (w 0x308a651c66f0856 0x211c4088ca3080e 0xdb41e98ca110da 0x2ffc08a808306e2) (w 0x211c0c3853c97ff 0x119c27b8c7110da 0xf9408a866f0856 0xf4c1ea84649943))) (q (q (w 0x328608a8ca11846 0x2a0c3d789b50f9d 0x20444168c2900e2 0xce41ee8865059e) (w 0x119c2328425085a 0x21fc08a82d105aa 0xce65ff88610cde 0x21942f38bfd1105)) (q (w 0x195421285791947 0xf6443684690c86 0x19bc08a833918e2 0x1f3c0c987ae8673) (w 0xb4c1a886e507e2 0x329660a817b05a2 0x329443286610881 0x13dc638849510da))))) (q (q (q (q (w 0xce4611842b08ce 0x2ffc4308c1d1942 0xce6337811510fe 0x138c4368a6d1105) (w 0x11043e784f709ae 0x198422380ff08ce 0x31c608a866f084a 0x190c650c6550af1)) (q (w 0x329427b84670bd2 0x307419c8c7110ca 0x2184337887f022a 0x2a0c4064ca797fe) (w 0x6543d787cf00e2 0x21b46378c150332 0x219416882d5194e 0x45460e833918e2))) (q (q (w 0x307c5ff886110fe 0xce643f8bff10c2 0x2ffe2bf8c2f0af1 0x21b260ec6430caa) (w 0x128c27b85031816 0xb54169843708a6 0xb3c635886505a2 0x30a4430808300fa)) (q (w 0x204403381250252 0x307e19c886910fe 0x654617c50310d9 0x41c09687cf194f) (w 0x115c22980e101da 0xb4416a82d30876 0x764645886c9953 0x220c2d9859309b2)))) (q (q (q (w 0x176c2ad869910ea 0x18cc0d6857d0afe 0xb5c169827904fa 0x3843e784a30cc2) (w 0x198422380ff0882 0x204460f8ca910ca 0x21a4423882d10fe 0x1a6c4414cab8672)) (q (w 0x114c61784a309b2 0x15e408085db0886 0x19846558655183a 0x20b460f8ca910ca) (w 0xce443482d505a6 0xb5416989928673 0x3e46354c1f90d2 0x12541ec8c2298d7))) (q (q (w 0x31c4220846908ce 0x31c608a866f084a 0x21a2654c5c50671 0xb4c083811508ae) (w 0x304c4364cab85aa 0x16fc43a4c1397fa 0x29841598886995b 0x21945fe8c1310da)) (q (w 0x197433084671106 0xb3a609c66f0c86 0x21841b28943145a 0x30540338c2718be) (w 0x21ec54187cf032a 0x21fc41682d105aa 0x14c40338ca49507 0x2e6c4308ba51852))))))) (q (q (q (q (q (q (w 0x21b42e28c278862 0x21fc40885a91506 0x2a0c63888649507 0x2a0e42383391826) (w 0x32b2609c199185d 0x38413e81db0b26 0x1ebc2298c13025a 0x2184614806700e2)) (q (w 0xb5c16a82d31952 0x20b440883390b52 0xce643f8a8310d2 0xce2541c18f0599) (w 0x47e08f83399956 0x18fc4b385eb0af1 0x1b7c30186cf0daa 0x156c336887b0fe6))) (q (q (w 0xb54169845309ee 0x21b423b88690b7e 0x30a62818c138672 0x2ff4441865d1261) (w 0x30be19c847310ca 0x30bc4348c2908a5 0x16fc2ad82d505a6 0x14542294c139826)) (q (w 0x30be16a82d31853 0x11dc2398ca310d9 0xce42bc8c2f10d2 0x30be60988870ab6) (w 0xce423b8bfd10d9 0x1974441866110ca 0x30a44344c2f985e 0xb541698c2f18e3)))) (q (q (q (w 0x304e2df8c13110e 0xa2a617c6e11299 0x21a41328ca38cde 0x1b0435f84530c76) (w 0xb5c16a82d30552 0x1cc37d872a8d7f 0x140ee80b5039e 0xb1442340058012)) (q (w 0x71c11a86bf000a 0x31bc2c9858f174a 0x16c41a282d705a6 0x5c40b182ca8013) (w 0x11dc434845708a6 0x1ac235fc2d505a6 0x197434085e70db6 0x32965fe88830df7))) (q (q (w 0x329443686bf108d 0x2e942518235000a 0x31bc5cd85930b1e 0xb4c2188009110e) (w 0x162d8834505ae 0x11cc004cc1f10d9 0x1443286bf88fa 0x120423c8008800b)) (q (w 0x47c19c800510c2 0x2643f8c1310ea 0x20b443f8c111021 0x2419cc871023f) (w 0x136432f84408013 0x304e1c2852a9737 0x21a2503c66f140d 0x19a4337888714de))))) (q (q (q (q (w 0x21d41548b2c983f 0x77c1328593058a 0x31ec13e827903b6 0x20b416b82d301c2) (w 0x218440885bd18be 0x2408f887105fe 0x23a596c87f108e 0x8ac1558b7d02da)) (q (w 0xb1c166886d0f9e 0x23e0bd81990326 0x19c60f8b2d0259 0x317c03887af011e) (w 0x21c417f88611022 0x211c43f8009023e 0x146c636408f8d7e 0x1b7448586d30762))) (q (q (w 0x29ea0b6c4d90d02 0x316c63846bf82fe 0xb5416986bf0f9e 0x307e0478883165b) (w 0x8844b3866902d9 0x221c36e89291216 0x21ec3f984d9183e 0x23c441865f0012)) (q (w 0x308c2918c7282db 0x1ac427b83df0762 0xb541698a970da2 0x1b6c34086690012) (w 0x307e04788830cbe 0x307c62fc2a91931 0x30ca60fc16d10da 0xaa436c85f90c1a)))) (q (q (q (w 0x63429c82c709ee 0x13442738c230f9e 0x1a0460f84a309c6 0x21b416b82d30cd2) (w 0x5b6047888302da 0x220c0b68b2d110d 0x301a047c847011e 0x21fc40885b90b7a)) (q (w 0xce2047c009011e 0x1fcc04788890612 0xea4313408f8012 0xce628f86ce82db) (w 0x221a596c521167d 0x11dc34088691852 0xb4c2f38c251772 0x1f3c0ca84370946))) (q (q (w 0xb54168843b01da 0x19740478865105a 0xb1259fc11f10e2 0x2cfc4414c07851e) (w 0xea46114b3f90da 0x298450a854b0856 0x2423b8a590a3e 0x21a40b08c1a983f)) (q (w 0x10dc2518887183e 0x10ec07687cf032a 0x219465582d505a2 0x21b416282cd011e) (w 0x211a60dc847105a 0x94c5d64c258566 0x1a5461282c5049a 0x1fc4616867304ce)))))) (q (q (q (q (q (w 0x47c408837510f2 0xdd6423882d167e 0x114c20a84f70a9d 0x307c12c88690f5e) (w 0xdd44438c1b0dbe 0x128c3e781951956 0x21b421d843701da 0x211c16882d505a6)) (q (w 0x23c432882d1022 0x10dc2518ca486eb 0x21941ba82d505a2 0x1fc608f8871011e) (w 0x5ec0c78b1f0259 0xb4421d80e1108e 0x21a408a8811184e 0x21fc3f888871322))) (q (q (w 0x21941ba82d505a6 0x221c4238999011e 0x86c0e048798fe2 0x2e9429982cc963f) (w 0x10dc423887908f2 0x21a4047886505a2 0xb4c3f888871322 0x15ea299c37505aa)) (q (w 0x16fc04b80390382 0xf9443a80c70ab6 0x11e44308ba5000a 0x45432e80090256) (w 0x1fc4443899110d2 0x220c2f3824b05a6 0x9643d7819317fa 0x1f3c40888470a66)))) (q (q (q (w 0x21fc08f88711392 0x20b4047886506ea 0x2624613400585aa 0x9643d78193000a) (w 0x264443481150a66 0x3843e787f1110e 0xb4c1ba843b1392 0x21fc42382d105aa)) (q (w 0x23c432882d1022 0x28b40ea82ce800b 0x16cc43a833114b6 0x21c42de88610606) (w 0x21fc40880050b72 0x4e406f411f8012 0x18146118375885e 0x3dc096835f0b3e))) (q (q (w 0x16a414081d5059e 0x21d42ad866d05f6 0x218418188890b66 0x142dc88710b7a) (w 0x243f9887f1022 0x168c1af8c148503 0x19b42d4808f10ca 0x22242d988750ab6)) (q (w 0x21c42de88610606 0x21fc40880050b72 0x329c14080090fe6 0x25b407687cf08a6) (w 0xb54169811f10d2 0x20b4047886505a2 0x167c3018c02811f 0x11e41ad886d10d2))))) (q (q (q (q (w 0x19b42ad808f0902 0x16cc430887110ea 0x142d485bd0b72 0xb4c004887f1022) (w 0x1db4395400585aa 0xec4187400987ee 0x2e3a047c367170a 0x47e36f838107fe)) (q (w 0x64009801d0f01 0xcf45c442819152 0xb3e335846508ce 0xd0a299c41908ad) (w 0xd9c1b883db00b2 0x1f3e332859e8f5f 0x1fc61d1848506fd 0x26f2430c66b1641))) (q (q (w 0x19942d248758cda 0xfc0e045a58c06 0x164c11a81ce90f3 0xa845b448838b1e) (w 0x3bc3784b21840a 0x12cc4f04b3f81ce 0x1334215897296d3 0xfe4202801892e7)) (q (w 0x5464b381509713 0x1ac411082970409 0x21ac13c4b8f8d6a 0xf4633083d090d7) (w 0x2e96333842b174d 0x2e9e1f881850a79 0x2eb608a847708c9 0x300e13b820d0d35)))) (q (q (q (w 0x30560f981fd054d 0x9da60dc3bf064d 0x6763f5819d0342 0x68628a82b312f9) (w 0x11a23f5c6311435 0x128c488497d822a 0x308e0bf82c6983f 0x15c2612c51f1759)) (q (w 0x103c3134c2785d2 0x28ee0e98a3a985b 0x312619c5db0add 0x1152636c4150332) (w 0x156c5834937926e 0x10942388c3498df 0x180c33289f298e3 0x2c162ad8b0498e7))) (q (q (w 0x1b0a63dc39f06a1 0x2432652c6730a02 0x178c34a4ca78966 0x32ae1f8853e9953) (w 0x108a656c3470a69 0xf6c19f4caf9246 0x12044a44cb18b42 0x284e0708a129293)) (q (w 0x18ea659c3d50aa5 0xe642644cb58cf2 0x103c23d8552996f 0xefc31889909973) (w 0x19b451d4b0d961a 0x32ee25986969477 0xc2a63ec10f18f9 0x180c0a84cbd807e))))))))) (q (q (q (q (q (q (q (q (w 0x11e449a4cbf8bde 0x66420a8550926b 0x197c2378a729983 0x198455d4a73884a) (w 0x11140ab84431577 0x136c33084449987 0x331e08a8c3e998b 0x68a3b2c2d70ec9)) (q (w 0xb5c3b141a385ae 0xb5e16b85588ec7 0xf422acc6db18e5 0x11fc63543d188e2) (w 0x31ce23c8c7c98d7 0x212243bc47b10ed 0x1b7c54648498902 0x29ae2d58a6a951b))) (q (q (w 0x305a63ec5ab14bd 0x19bc5f74c1788ea 0x2216240888497df 0x1fc2643c471190d) (w 0x13443d147f18b96 0x218e23d88628f47 0x2bb25afc66716bd 0x12f447f4cc98b56)) (q (w 0x2c8e0c18b2291ff 0x47a4a1c4791285 0x2c04490411f871a 0x2c3e1048b0e9243) (w 0x14a6294838b0a59 0x2cc2296c4bd15c9 0x12f45a44ae58732 0x16cc2dc88ce9663)))) (q (q (q (w 0x1294258837e9693 0x26e62ab89b89997 0x2f5a5bbc01d16ed 0x16ac4dc4bd7949e) (w 0x333e2db882e999b 0x9ea668c7910845 0x6745ec4cd38376 0x335636e899e97b3)) (q (w 0x18b2604c6df1811 0x1ac266bc5ef04c2 0x13843e64ab39566 0x336e1d886b699b3) (w 0x32f266ec3e506a9 0x2cfc6654cdf875e 0x33860ce89af0876 0x311401f85750619))) (q (q (w 0x338e18c858e8aeb 0x105c5494ce58aae 0x2c6a673c45306a2 0x19a432d4b1b91a6) (w 0x137458d4ce98d02 0x2e3c53e4ceb899a 0x146c4cf860b0442 0x24a435885ed1636)) (q (w 0x1ffc4698b2d19d6 0x11ec2a449298d02 0x11dc6604ceb881e 0x5bc14a4ced8a3e) (w 0xdb2099c67d0266 0x43c3c94cef8b86 0x16e44144cf18226 0x54006810499e7))))) (q (q (q (q (w 0x33d618c8456820b 0x33de333842b08d9 0x33e61bf84ab086d 0x276625e89d9086d) (w 0x674371870701e1 0x33f610481be99f7 0x22fa0c5c18b0a7d 0x230a67fc5090a06)) (q (w 0x6143d24d018aae 0x32cc2a64d038302 0x199c28f846c9967 0x102426f854e9a0b) (w 0x34262378b9a9a0f 0x342e02a805908c9 0x343633583311455 0x2e2e006807b1715))) (q (q (w 0x343e33c850b0d85 0x254a688c75b064d 0x344e0ce850b0a22 0x14e268ac5b706a1) (w 0x275a68bc53d0732 0x67409749d7833a 0x28d60ce8a34825f 0x268a437c19d10dd)) (q (w 0x67454249a3833a 0x1b8e0ce86e2950b 0x1b9a005c19d0015 0x6744d046e7833a) (w 0x1bc60ce86f09343 0x1bba374c19d0dd1 0x67439a46ef833a 0x1cde0ce87368e6b)))) (q (q (q (w 0x1bb2399c19d0e65 0x6740f846ed833a 0x2a260ce8a8883e3 0x254a5b1c19d16c5) (w 0x6745aa4953833a 0x2b6e0ce8ada96ab 0x21aa243c19d090d 0x67459f486b833a)) (q (w 0x2cfe1f38952833b 0x115268cc4731175 0x1d143bb4d1b820e 0x14aa65bccb71a3b) (w 0x17045824d1f892a 0x34862e2897e960b 0x1cd2691c2b31931 0xc742c94d258dde))) (q (q (w 0x34a612b89529a4f 0x29c0bb4d2b95aa 0x22cc0da88189a5b 0x15bc1cf85e49a5f) (w 0x34c60da85571372 0x87610e82110c4d 0x2bda37ac6e30de9 0x1bbc37487350e1e)) (q (w 0x34ce28886c895ef 0x18ec3b385010d91 0x4c00c879c8ecf 0x188a69ac8c7003a) (w 0xdfa69bc5ed080e 0x34ee1df8d398de2 0x34f61f3831306a1 0x119a69fc18d16f9)))))) (q (q (q (q (q (w 0x3506216866f022e 0x336a6a1c5e70c59 0x1a0c2764cdb875e 0x25e26a2c6b30d6e) (w 0x8840ab49798ca6 0x342c0964d478446 0x4545034d0b8226 0x1d043b984c4940f)) (q (w 0x14441898452898b 0xc6c0ce87629a93 0x7f41524d4b8632 0x11e44c441fd83e6) (w 0x353e0658cfa9a9b 0x354627f84f90ec1 0x27da6a9c22f0bfd 0x1b626aac4c101da))) (q (q (w 0xb8c69c4d5792ce 0x356e25989949ab3 0x4046aec47f0885 0x18dc4e54d5f8602) (w 0x15ea6b0c27b1397 0x174c1c38579197a 0x170462c4d638bae 0x35962eb85d30cc2)) (q (w 0x234a6b3c4f711f5 0x6b40da8d698afa 0x167c0e3835b03c2 0x175c2e985d50b42) (w 0x35ae2df85a086b7 0x167a6b6c1b503cd 0x175c2ea85a100c6 0x1d843ab83269adf)))) (q (q (q (w 0x23ec2878a349ae3 0x6b45194d738d8a 0x175c2e981e706ae 0x35d628485349467) (w 0x35de2ea85d916b5 0x167a6bcc6650da1 0x34426bdc5d70cda 0x19cc3494d118de2)) (q (w 0x2d3639b8b4c9afb 0x27be145831113dd 0x16826bfc66d0b4e 0x6d441f4d818cda) (w 0x2c6c0388d6c9b07 0x16a42e185bf112e 0x36161c8838d070e 0x361e2bd88790af1))) (q (q (w 0x36262eb85d303f2 0x26626c5c6d911dd 0xacc1624d8d82fe 0x21646c8c24b1b1f) (w 0x188c36f8d9391de 0x7e413185d3082a 0x35ea6cac5d503fe 0xba46b44d7b8baa)) (q (w 0x20fa6b4c5d305c2 0x2684378843b01ce 0xfb454f83e706fe 0x11cc4548d6906a2) (w 0x784035806f035a 0xcc444b85bd03ca 0x365e188887b0b92 0xcfc4d8847f1151))))) (q (q (q (q (w 0x365c188838d1172 0x231c411824b11de 0x35bc0e388e71b2a 0x26c62ea85d70b42) (w 0x1b646cbc2a918a1 0x17542ec833f08ba 0x366642c824b071a 0x234c2dc835b107d)) (q (w 0x114c20c88a91aca 0x17542eb8c191172 0x366460c88b90a06 0x175c2ea8d6f1362) (w 0x231c47388230496 0xd6e33683111b2a 0x231c125899b11dd 0x7824d8c8591b2a))) (q (q (w 0x234c2dc8c199b06 0x114c20c88a91aca 0xe342268503067e 0x71c6b7831111ce) (w 0x17542eb86650b42 0x3f407b82da9acb 0x1f826ccc193025a 0x19c08a8d991916)) (q (w 0xcc444b85bd03ca 0x35bc0e38d651172 0xd6c4d886650b42 0x239c6ca88c71af6) (w 0x92c2eb88050baa 0x7e4131882310b2 0x92c166435b83fe 0x21644d8c17f10b2)))) (q (q (q (w 0x19c6b6883e9acb 0x4546b287e11b32 0x98c411824b100a 0x7e42df88d30b52) (w 0x359619e835b03fe 0xf9c4d08ce1107d 0xd44035806f07da 0x11cc45482e906a6)) (q (w 0xc446b28477118e 0x16a4411887b0b92 0x16fc46985c3112e 0x92c60c49a186b6) (w 0x26842d381c711a6 0x16fc33685d70baa 0x2686411835b0b52 0x114c27b851516fd))) (q (q (w 0x360c41f82770c72 0x22e446988230622 0x169c0e38c1896ff 0x175433689a116fe) (w 0x16a4411824b0bae 0xd6c2df88d30c42 0x26864cd88c686b7 0x11225bfc4251a11)) (q (w 0x128c21b4a4b9496 0x338629386d89833 0x2422684c1090de1 0xce26b2c039007a) (w 0xce62ea85d90cce 0x268a6b7c08506dd 0x20fa6bdc26704d2 0x6b406580d304f6))))))) (q (q (q (q (q (q (w 0x1ac0378d690dd2 0x1dac1fb835506a2 0x276428587610e86 0x10642998d4908a6) (w 0x172418c847d1152 0x16cc33988c710f6 0x22e26cac35b11ba 0x36564638d9508ee)) (q (w 0x234a64bcc4d192d 0x6b4170857d1b06 0x360e2e981e706a6 0x76c2be8a6b11a5) (w 0x20fa6cdc5d3035a 0x19842bd4d9d84fa 0xf4469830b1b3f 0x6b40ed8d9b14d6))) (q (q (w 0x19c09680e11b3a 0x175c2e983871b06 0xd6c46e85b30496 0x270c232403d912e) (w 0x4540cc803d0622 0x22e201ec85911ce 0x19cc01e8d839436 0x1b8447588971b2a)) (q (w 0x17542e984150c46 0x2b44738859118e 0x208c0ff81f904c6 0x281c27b8a189b2b) (w 0x3676378875a9b37 0x2045168b8305b1 0xafc145408186ce 0x80c0ff811704e2)))) (q (q (q (w 0x5ec0604da18cde 0xe340ff80ab1332 0xd7c01c88590496 0x7fc0fc8263082a) (w 0x1d244df83330e92 0x11d404083331b42 0x10546ca86bd100a 0x231c0ff81f904c6)) (q (w 0x1b8447586731b06 0x175446384150c46 0x7fc0fc82630ba6 0x267442c408190b2) (w 0x11e46b740818102 0x201617489b88e93 0x79a4dfc1b511a5 0x36244df4d6f8366))) (q (q (w 0x208c1458645107e 0x21641258d96937f 0xe3408a85269b07 0x9dc41f4d958722) (w 0x36544df828b04ca 0x17642978d830db2 0x20447786690baa 0x365636f8622937f)) (q (w 0x365e2e985d5082a 0x231a51bc319146d 0x2044778d97137e 0x2060ff81f904c6) (w 0x35da37ac6f500e9 0x26fe04086211b06 0x368633a84ab0d25 0xb126d1c6210101))))) (q (q (q (q (w 0x2d6a6d2c8590496 0x2d6e2ea85d90552 0x22a4330827f0cb5 0x176422984170832) (w 0x19a436784f70bae 0x35dc18c85d50bb2 0xd6c46e83391172 0x368c04085c5112e)) (q (w 0x318213fc9bf118e 0x106447e8439020e 0x136c4d887e098c3 0x128c27b8c611152) (w 0x120404289491982 0xce445c88590332 0x7fc0fc82630b8e 0x368c040833986b6))) (q (q (w 0x20613f89bf118e 0x9fe2348bc70259 0xb32040c0811b25 0x15c0eb49b18306) (w 0x75c0318bee937f 0x31560318c54978f 0xd6c04081ff178d 0x140c51b4d9388e6)) (q (w 0x23742d88081038e 0x1b7c3264da386b6 0x164c31a845309ee 0x2040e385d50bb2) (w 0xd6c46e83190b62 0x364c45c8da3118e 0x18bc50d4d93912e 0x2040e383190b26)))) (q (q (q (w 0x16c442c8d9311de 0x364e1ad88dd112e 0x364c45c8473178d 0x2f1e040835b03fe) (w 0xbfc4698ccd107d 0x104c4df836905c2 0x75c03181f904c6 0x208c04081ff178e)) (q (w 0x26826c9c35b11ba 0x21641258d9308f6 0x1b7c19c49a1978e 0x2044df88771b2e) (w 0x7e41318bc706b6 0x11fc5c1433983fe 0x231c6c186d10c42 0x268447786690672))) (q (q (w 0x7e413185d50bb2 0x2045e381d700c6 0x75a19cc1ff06b6 0x29ac18882631716) (w 0x23741c381f90abe 0x7fc1ad8081038e 0x75a4d0c40f0672 0x17141b78b8380c6)) (q (w 0x26fc20789a111a6 0x26861ad81ff0102 0xd42be86210aa5 0x10540d68199025a) (w 0xc2c411826303c2 0x7e4006805f00b6 0x71c12585d3070e 0x7fc1ad8081137e)))))) (q (q (q (q (q (w 0x7fc46981d70672 0xd64d0835b0102 0xf420a8bb711d5 0x22e441182630b8e) (w 0x225c01a855f13ce 0x7fc2ea81f91342 0x71c1ad88dd0ba6 0x16cc41140358102)) (q (w 0xd6c46e8035007b 0x16c42408896806b 0x16e01a835b11ba 0x120445c8319112d) (w 0x1b046d2405f88ee 0x22e42ca841908a6 0xd402d847700be 0xd6c46e8081038e))) (q (q (w 0x369201ac3391152 0xd447786df16b6 0x24444774035918e 0xaa44758d770966) (w 0xc2c2c08da50cba 0x784310800d035a 0xe1c0ff882303ae 0x71c12585d70ba6)) (q (w 0x225c2d880350102 0xce4454835b11ba 0x35a40d6827680b7 0x12cc34b8b690c66) (w 0x358c32e883f11d6 0xce4454889700b6 0xc844d5405b806a 0x18bc33a8bd90b26)))) (q (q (q (w 0x1a6c01480e7073e 0x17244fb8b690d2e 0x237404081c710f6 0x16c1a2855f06b6) (w 0xd419c88a90966 0x23ac32e8d88806b 0x16c2e2883f006a 0xd61ad88dd007a)) (q (w 0x71c12589c11045 0xd446985ab0102 0x239c41f835b11ba 0xf63398694806b) (w 0x16e47b863519c5 0x9da02fc419086d 0x105c21c4081836a 0xc86174843a83ff))) (q (q (w 0x9da19cc1ad0b01 0x17ec361435b84ce 0x12ac5b243878a0a 0x142c22945c985d2) (w 0x1e122ebc319083e 0x16340f146218dda 0x234e3778b5490f7 0x23760d8825303cd)) (q (w 0x15c24d0cad307ed 0x29aa4dfc1b705e2 0x2ce2569c1cd0646 0x10442a54b39855a) (w 0x19d4242869296cb 0x2ede33b86949717 0x14fa5e3c2e112d9 0xab439a4d638962))))) (q (q (q (q (w 0x10644ec4d698562 0x360e33685a69aef 0x1c42e3865d1465 0x225c41182591b0a) (w 0xf9420784150f7e 0x175437086250c52 0x20fc42c80350ba6 0x110a519c8c711d6)) (q (w 0x29bc42c4d858066 0x9641624d899466 0xacc3df88231b27 0x6544e1854b082a) (w 0x366c4548d550fc2 0x19cc6c488b908ee 0x231c41f89110946 0x18a241fca3310b2))) (q (q (w 0x9643df86df082a 0x28ce01a85d30baa 0x28cc16286df16b5 0x23bc46388591046) (w 0x30b444b483f907e 0xd42e985d50b7a 0x20fc2d488c711ce 0x345c59f40359046)) (q (w 0x2f7c4b88253049a 0x174e159899b030e 0x20ba41fc3e517bd 0x18bc2c8489785d2) (w 0xd469188ee918f 0x23be038835491cf 0x3382473c8e710b1 0xe342ea85d90552)))) (q (q (q (w 0x239c22686690722 0x216464c80350a5e 0x8dc2c8438d806a 0x61c01a43918462) (w 0x9945a14a33858e 0x349a5adc27703c2 0x35346614c2d839a 0x109423987bf0326)) (q (w 0x1f84454825901fe 0x34fc25982cd0946 0x23ac1538187132a 0x208c47386d10db6) (w 0x80c2ea85d903f2 0xe3445c866f022a 0x7e642c80350552 0x7e60fc8a3310b1))) (q (q (w 0x3582101c1810dc9 0x17923dfc1b505d2 0xbac21f47e18f12 0x22a6174892e9047) (w 0x176415485091b15 0xd40fc84f70baa 0xd61c688b90cde 0x28ca0fcc18f188d)) (q (w 0x272201ac859006a 0x24421c6ca030c72 0x3bc37445d58966 0x11c02781e48bb3) (w 0x1346a74859864e 0x106447e84531173 0x6dc0f348e7800a 0x367460d41b78042)))))))) (q (q (q (q (q (q (q (w 0x24be36e8a9691d7 0xa360e8828d0589 0x10da148c2910925 0x18ea519c2ef1606) (w 0x7be2e881ef0e62 0x297c53583c90845 0x1e5c56c8cc903b2 0x33e2398caeb0f1a)) (q (w 0x1642581c75105ea 0xf245c64cc38846 0x33e6288845319c3 0x349e3a28777098d) (w 0x114a6b0c37b098d 0x173c0f74d899836 0x2d4e2558b529b17 0x14e41df84a50ec1))) (q (q (w 0x106429e84531a2e 0x18cc14881d09b2f 0x79c114819e8523 0x137c5574d9b83c6) (w 0x13c0f14d9d899e 0x3696281881a9b47 0x1b0a3b9c773098d 0x32a26d3c6b90ce2)) (q (w 0x254c3c28da98cee 0x67a6d5c4ab0e82 0x33f40df81e503d2 0x1cb46cd41bf9b36) (w 0x36ac3b94dad86fe 0x2c5c5aa4daf8e82 0x1c9c39081be9b63 0x7926d9c6e70dde)))) (q (q (q (w 0x2f6267ec1e319fa 0x27fa6dac0230696 0x174434a4db78bce 0x2d541664db98b96) (w 0x1b226decaff1b77 0x743cf4dbf8b1a 0xdf61be84c69b83 0x7426e1c31f12a5)) (q (w 0x646e041d18dde 0x6e413e4dc58026 0x122450d882a9b8f 0xb1446e8d689b93) (w 0x2d546de818900ea 0x141bf875d0dfa 0x143a0877315fe 0x372e37089488ee7))) (q (q (w 0x1dcc1e482b31a65 0x34c58a83268ee7 0xdfc3b086f10eae 0x1345c686730792) (w 0x2c543b9882a962b 0x10e41ce80051b92 0xbc447e8453009a 0x1dce20c843b05d2)) (q (w 0x1bbc37887310519 0xa362ab863b01a6 0x7840cf82310589 0x366c03a8259162b) (w 0x18ec39686fd0aca 0x344419380d30eb6 0xa360268005051a 0x28f45c480131b81))))) (q (q (q (q (w 0x1b740ca8cb30aa6 0x210c42287cb0902 0x12b4255883713aa 0xd42af84a30906) (w 0x2e26684837e8acb 0x108c66481d914bd 0x103c1b34acf959e 0xc7c41d8d098b86)) (q (w 0x27542408b890622 0xe741708005106e 0x157c47e8453009a 0x10ec3b9856505e2) (w 0x7ba2b2c4190872 0x173c31d80d30016 0x1417885650ba2 0x1064229804d0876))) (q (q (w 0x162431d41ef91fa 0xdec2448d0f064e 0x6fc0c48074864f 0x26ac263831f1b7a) (w 0x1c8c37e8775064e 0x1d3c3a687250ea6 0xbd4069874b0ea2 0x1341ce800517b2)) (q (w 0x122450d456588a6 0x1c6c39481be8e4b 0x1c943a5c7410ec2 0x1594189834b0632) (w 0x114c026839d000a 0x179c2e2862c8acb 0x7842c6819e8e4b 0x1d4e3408bbe8b1b)))) (q (q (q (w 0x4245ec47738dba 0x2e2639681be8eeb 0x26ac1a58319037d 0x37061bf872d0e46) (w 0x8c015887b1ae1 0x2e341e48dc105d6 0x1c6c5c4487b8956 0x20aa16bc2d70ec6)) (q (w 0x159620c88fd0aca 0x1cbc0cf83271b85 0x1d640f887270e66 0x20ac57f825316aa) (w 0xac0f381e30452 0x159400182eb0046 0x114c026839d000a 0x1443d88fd0832))) (q (q (w 0x1064229804d073a 0x12243a5400391fa 0x36cc06982d70c76 0xc4c1a5831905af) (w 0x21143b98838864f 0x16922b2c8371086 0x223c46688c30b82 0x128c2b2471b9182)) (q (w 0xe743ba40038006 0x12ac6d7472f809a 0x1df46d481f08e97 0x1d2c18f8d9b0e4e) (w 0x79c0f1822904a6 0x1d661ce80230056 0x20ac3ac83270e5d 0xc9e026839d0832)))))) (q (q (q (q (q (w 0x1cbe17583131a71 0x140018a21064d 0x106422984390876 0xe41e81ef11fa) (w 0xf2429e82c11a65 0x2bfc1268953077e 0xc7c0e5895283df 0x7be12981ee864f)) (q (w 0x332c37e8a8300e9 0xa2a37ec005063e 0x34cc2d182a90cae 0x20ec1e4866d0b86) (w 0x7940e383271ae2 0xc441ce810711ba 0x1d6657f8453009a 0x14f40c78b270f55))) (q (q (w 0x1bf46b8883b077e 0x27540f7875900ce 0xe7417080051056 0x1064229804d0622) (w 0xbc42af84a511fa 0x1e5456741ef85d2 0x1bf6126875d1ae2 0x19fa3acc3bf17bd)) (q (w 0x143ae828d180e 0x2c9441d428d8eb2 0x1eac47c80850826 0xa3418882590dfa) (w 0xba40f7882b13aa 0xb84002855f05e2 0x1064229804d073a 0x7be25984a511fa)))) (q (q (q (w 0xbac189834b05ad 0x1341ce841911ee 0x79c12c83f4851b 0x1da4011802b17be) (w 0xe7400287411356 0xdaa16bc759094a 0x238c04284130b82 0x19fe46c889d0f8a)) (q (w 0x7bc14682d71055 0x23f420c8453000a 0xa361e48d7083df 0x10ec001883d03dd) (w 0x168a001c4190872 0x12fc69c41ef83aa 0x79a16bc0eb095a 0x36fa37ec021004e))) (q (q (w 0x1ccc3948d9b0566 0x1bf40f1824d04a6 0x1d8e0268021004e 0x1dce2e885cf0c75) (w 0x36f22d2c5c30b49 0x24f4630477582fe 0x114c21b80670696 0x93c399477d8832)) (q (w 0x23760d7827c90f7 0x39c3778b551b1d 0x1dd2541c00501de 0x143b18d4f0dde) (w 0x20ac57f80cb009a 0x10642298003107a 0x19ec55a476391fa 0xf2433c837e8eeb))))) (q (q (q (q (w 0x1cca55ac6c90d8e 0x1dd455a82b711ba 0x2c9610581e6959f 0x10e421d839d159d) (w 0x114c02686f10dd2 0x2bf400288fd0832 0x19e41e48d26959f 0x9e2593c6c70d92)) (q (w 0x2b3e5678b8984d2 0x2b3c603c1b304f9 0x89c1508c2e959f 0x6d40d788530e66) (w 0x318601a84e10fde 0x1ccc13b82b713d5 0x1b842f386289a67 0x92c12a87ad082a))) (q (q (w 0x16360f485f90b1a 0x1b0c6c7c63304ed 0x20bc4298d330b1a 0x13421a877518c2) (w 0x2bf447e841908a6 0x212a2c6c0ed0f9a 0x31846cd83191b96 0x13842c6877d0eea)) (q (w 0x114c02687cd12d2 0x3b457e88fd0832 0x318657f8a828b1b 0x1c9c3748afd0b1a) (w 0x114c02680e70dce 0x2b3c07788fd0832 0x352c65a458d800a 0x106417482e30e5e)))) (q (q (q (w 0x31844284cb581ce 0x1d8c57e8acf0b1a 0x23f420c8453009a 0xa41748db28b1b) (w 0x103c2e2836698c3 0xc646cd4d338902 0x2ec37a4da98696 0x333e1748cce9b5f)) (q (w 0x36ce2e68b8d11d1 0xf243b084ab0925 0x23ec5c689d902d6 0x1dd4541885d0ce6) (w 0x3bc07386e91b66 0x114c5678005009a 0x16343b188fd0832 0xc9c3948d9a8b1b))) (q (q (w 0x14f2541c1e30e66 0x332c55a83bf02c2 0x2ad26d9cafd0962 0x14d46dec161072e) (w 0x6746d984370a72 0x13457e8005159e 0x1d8c47e841908a6 0x32fc3d3458d8b1a)) (q (w 0x23643ff87db119e 0x1d8e1708db7006a 0x16fc301855b0f9d 0x32fe15782c4959f) (w 0x18ec133873316aa 0xc6439787650912 0x6d437486ef17b2 0xe7400284190366))))))) (q (q (q (q (q (q (w 0x36de46e827d009a 0x12ac580876310b9 0x2f6418c872f095a 0x140d681b3036a) (w 0x36dc13e839d0946 0x13421c843b020e 0x1d8e47e841908a6 0x1d92531c65d14c5)) (q (w 0xfcc05d4dbf8eba 0x1d8a6e0c1e500ea 0x2ae23b1c8fd0212 0x1ec446886df0ea6) (w 0x1d8c2e588c511da 0x106400184390946 0x60c16147638b1a 0x1ccc0f282af0dea))) (q (q (w 0x1437786e916aa 0x370c15582949b87 0x18ec6a587650b16 0x1bbc20c84890916) (w 0x6d4077800501ce 0x370a6e4c275035e 0x22426e1c0051346 0x1f6c0ca88c11b96)) (q (w 0x6546594dcd9182 0x23343f38ab1127e 0x37345df87530d06 0x373e0ca8948927f) (w 0xa2a1bec37906f9 0x1fbc0a84dd18cd2 0x1fbc4b34dd3806a 0x12ac3b04dd5806a)))) (q (q (q (w 0x95443d4dd7897a 0x230427087da90f7 0x223c27087d29bb3 0x179c2e2857c9bb7) (w 0x2d541078dc29bbb 0x377e00286ef04ce 0x34b266cccd910a1 0x25a43e64de18322)) (q (w 0x78a3bec1e70efa 0x1ccc43d82290dea 0x366a6f1c0050dd2 0xabc3994de58dea) (w 0xd2c6304de78556 0x24f46844c618632 0x24f6428884b10aa 0xb141cc81df06ad))) (q (q (w 0x6bc6e48de7098e 0x140ce877901da 0x2d5458a4de9886a 0x37a458ac27704ce) (w 0x6743bc837d0632 0xa526f4c0ed000a 0x34446f5c423118e 0x7641268b5502b2)) (q (w 0x131c16282c706e6 0x6bc13a8dc91bce 0x32c07786ef0dd2 0x6743bc837d0f2e) (w 0x3726076804d000a 0x1bd26b0c3731ac1 0x37b600281e71362 0x2d546f382670529))))) (q (q (q (q (w 0x12242458ded04a6 0x37be00286ef0dd2 0xe8c6efcddf04ed 0xdf46f784c7074a) (w 0x37240028d611a22 0x1bbc37480ed1bd2 0x1b9c393819d0ef2 0x14065804d01de)) (q (w 0x37265db8b5486fb 0x2ae46f385e3058a 0x6bc58a4de98d1e 0x2ae41bf831f1bd2) (w 0xdf43478b53097a 0x6743c686ef0dd2 0x13407786e70e4e 0x10d441780050196))) (q (q (w 0x19f45aa82c486fb 0x1dcc31d872f1bce 0xb8c6d481af04ea 0x1bbc37484191a96) (w 0x2c5607786e70e4e 0x7b40ec81591bd5 0x379c6e182c5058e 0x32c37481af04ea)) (q (w 0xe846888ddf000a 0x2f641b98379073e 0x1e5c06580ef162a 0xde60268005033a) (w 0x9dc1338b551bd9 0xde40da89af15c2 0x1bbc20c837d086e 0x14065804d01de)))) (q (q (q (w 0xd5c0388de086f3 0x131c0f6828f0732 0x1de424487710526 0x8c4119817686fb) (w 0x8b41158176962b 0x34b26e1cb1503c2 0x4d2696cdc30572 0x1c40c88d2d0916)) (q (w 0x18ec13382751b36 0xc646a58dd706fa 0x67420c84530626 0x1c5c38787050e8e) (w 0x3bc37387270dd2 0x10d40768857000a 0x37040b0823a86fb 0x1bdc0f286f50146))) (q (q (w 0x5da6efc0050dce 0x21ec116822b0322 0x1c5c3998ddf045b 0x1437487010122) (w 0xfcc05b825c9bbf 0xa540b08dc103be 0x16246ef81ed0266 0x1224245863b0b16)) (q (w 0x1cec38084c70122 0x344437386f70dd2 0x4ce002804d1ac2 0x28c11d81610175) (w 0x28e00281e50dea 0x4d431d8589045a 0x1c3c3b889a30e66 0x1402686e90e2e)))))) (q (q (q (q (q (w 0x5646d781e48477 0x18ec14a858b02d2 0x2e22c4c04d000a 0x29a05cc19102be) (w 0x76c05c8177017e 0x162431782930b22 0x344437487170e0a 0x29e0f68005009a)) (q (w 0x18ec37a858b03c9 0x5840b7828f0176 0x1346888423014e 0x330a053c1ed000a) (w 0x56414a40bf83da 0x5a414a415982c2 0x9740ac80b702de 0x7640ef80bf0c5e))) (q (q (w 0x29e11d81ed014e 0x4cc1bb83a50732 0x1e5c3b781af04ea 0x358468886e90e76) (w 0x32c002804d0ef2 0x268c6f181e0817f 0x17841074133800a 0x562058c0b102b3)) (q (w 0x1bd40588177015e 0x34b2057c00503ce 0x2bc058c87b0322 0x99c09981e90572) (w 0x1ba438b87050e8e 0x9dc0028d1110ae 0x2be6b084c70916 0x4d409980b1041d)))) (q (q (q (w 0x1c3c382874704ce 0x215c00286e90e2e 0xe941d180b184ee 0x344405f80af06ee) (w 0x32c3c687791ac2 0x2be42b8005009a 0x76c05cc0b91629 0x1437487170146)) (q (w 0x8ac0c88af68147 0x4d439980a310f6 0x9d4048863b0cee 0x1c5c3878701035e) (w 0x28e00280cb0dd2 0x5ec36f89491095 0x71c0cf8b150e36 0xc4409a887b03c2))) (q (q (w 0x217c42b86e90e1e 0x1b9c3938d9b0dea 0x23f420c8453009a 0x1d94051835b000a) (w 0x375c1df83c9063e 0xdf405784bd0956 0x1bbc374819d0946 0x13400280cb01de)) (q (w 0x1064229837910ae 0x792051c0ed11fa 0x19f4399822d0172 0x9d4048863b0922) (w 0xb8c6d4872f035e 0x10641a583471a96 0x1ba438b870101da 0x13407786e70e4e))))) (q (q (q (q (w 0x29a057c0050196 0x1e5c0d782750d36 0x13468886e90e76 0x344405880cb000a) (w 0xddc1cb839f0742 0x10dc0578bd906e6 0x134077819d0146 0xde442b80050196)) (q (w 0x3b447e841908a6 0x29e21a882e8147 0x366c37a887b0ef9 0x215c44b80a7036a) (w 0x1ba4373872706f2 0x163405180ed01de 0x23f40658453009a 0x2be20c80050ec6))) (q (q (w 0x3324099820b0ef9 0x215c44b80a7036a 0x28c07680ef06f2 0x32c229804d0b1a) (w 0x2bc20c876311fa 0x163405181b506b6 0xe6400440a38ec6 0x1bf41ab8d9b04b2)) (q (w 0xb5c4738021004e 0xc646308437107a 0x2600284190626 0x143748de7058d) (w 0x94c16640af82fe 0x5fc6c580af0163 0x32c00288e70016 0x23f420c8453009a)))) (q (q (q (w 0x12040cc8988815f 0x96441b88310f56 0x38400480af0dfa 0x1343b180cb020e) (w 0x28c47e841908a6 0x8e40be81768013 0x79452f86f5046e 0xdec0988d111346)) (q (w 0x2be00286e90e66 0xc641bf872d033d 0x28c41540b98626 0xe745ec40098012) (w 0x1a6a051c4390876 0xd1c5ef40bf873e 0x234437d88e88267 0x674665815991da))) (w 0x2bf 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,299612925046751752641841537044),(2,67),(4,36573843398507111234838569),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(26,235),(30,8523849836),(45,4058752127208505663561),(47,50583374045252),(64,55528894382121),(71,586853704731496090487578239174),(73,62871559003799854209179781),(77,544759511306622050728527675525),(78,108313439240333),(81,2028451434957481487536541967368196),(83,31435797971164746018529301),(87,649855940593098816412929311148478611856456159885428572164),(88,35737148137504),(89,1148555359436914878),(92,17614096576439003086086871210206224390),(95,68725651382341),(129,8117540287063193264261),(130,116558702747783),(143,9408974512256620175567),(151,262466865186185465618499870747),(153,3579060203604173955137),(168,77380661434355422365843618),(172,990861195576434788),(175,2453253494756359114369554030812492584051712006),(182,8781713156154913759408),(197,436899746758762513),(206,15089819494550180372486),(207,1324114368627269638),(208,69824827367446),(209,218259904036963),(219,3837377657284981858309),(222,10773348923201055662084),(223,48855051566222284086320996748709904388),(224,11544076420),(225,15302172813),(226,15302172804),(231,1324083581899038726),(232,19949416080169151068422148),(235,126455515504774),(247,9076843046387410583687),(248,1769972931565568044),(252,436884902143926289),(254,12685009052),(255,116004651442196),(257,53332622876701),(267,1153052362061512877),(270,1071984268623061157),(274,76471494859125663271723153),(290,13825794191),(310,1751951388109856789),(319,40878426359450087458638502489129926804),(320,981901280825409620),(324,1148544913472413897),(326,2251609940124593074095894045409286),(328,1000283964893958988116212998162),(336,9335106447525364908189),(359,69823657410009289765077124),(363,2150165700526935801809428260470790),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(377,11953868506667541897220),(378,11953940561512800755716),(379,11953940565911115702276),(389,954875284611965060),(390,1026932878649892996),(391,1026937276964839556),(400,454910297112125460),(402,12027664488512367419431),(403,144296839210555928168030771995941166981159),(404,12027736550504854511622),(407,65289669037080275546341511),(412,9003074083391570214949),(415,963883583378350214),(416,1035941177416278150),(417,1035945575865442438),(429,3959857188),(442,8080475631340185878675),(447,15053020595190753755202),(449,923326993851793540),(451,572024229798355023),(452,932334193106534532),(454,53332018634781),(455,986377388634980484),(456,468430992672546863),(457,119860593524899),(487,38387453479846891496267846),(488,1031445275377049801),(529,1648386740299874350),(537,4501446957881608257557),(545,990910679573102740),(549,77380587570808037050065044),(562,999917878962077846),(565,1013428127551529110),(579,37480722140567033904218156),(582,52232909922324),(610,2150173130585465956269840052797468),(631,1135030266232471708),(634,1747456585514975276),(637,572010485097168925),(660,139653010940118),(662,563007134804648013),(665,47834460635158),(684,140204712976574),(686,15436906723),(690,8117134914161683988532),(698,4949484888639168088682494141178004),(702,1062977070777794724),(705,1071984270166614182),(710,38387859353256358140616745),(716,1076488417469587590),(722,1148544912062988454),(740,563005484866117705),(745,21103644608692307147599860493128777769),(746,69827377766485),(747,572013783632502857),(748,119989023840511190087385094),(753,1639370194458083372),(754,1639378441399271468),(763,1135037413527748780),(767,1648378493358686254),(768,9408852905719019782279),(776,1144045712428351662),(784,1643872141999194156),(806,1153061709118554334),(831,628933389016735290321900470288),(836,1148555905367113890),(837,9076897086833690337467),(838,1144052860663316666),(859,1153060608667254972),(861,9408812373322977894598),(863,8523358237),(874,1153061708313116862),(875,139648111247486),(881,1751936540138848260),(882,436900846605959197),(883,1769950938648330244),(884,1787965337157812228),(885,414377898519330836),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(889,3984965149814021595204),(890,21763099804354644795244548),(892,3252489),(893,140204712960220),(894,468400752277233669),(895,8560262140434176311432),(897,3350797),(900,3252501),(902,3318037),(905,3318043),(906,3350811),(908,3350817),(910,3252517),(911,3285285),(913,3350821),(914,9445872502353056833712),(916,3252519),(919,144294679154210597108698960016868626284550),(920,67793183675686473214771921759121055785),(921,1783483730447679532),(922,1819512527466643500),(923,1842030525603495980),(927,3350833),(928,14352044320389790793794),(929,14499618272979467206722),(930,14794766178158820032578),(932,8560257638483816398993),(933,1393940871249035713170429693314288212014104604),(934,3252549),(935,3318085),(937,1153061709319807196),(939,3252551),(940,436896997912928321),(942,14942340130748496445506),(943,80273342496808),(944,14610298737421724516418),(946,222108194734179),(947,544472392338743929706584993514618278592562),(950,3318097),(952,15053110685878018850874),(953,7181320242),(954,8523595835),(957,1026900988382969956),(959,900800198816596040),(960,954843394345042004),(961,80273342496832),(963,1134987379439861884),(969,1143994578694602878),(972,963850593599782998),(973,1035908187637710950),(974,1008886589873487968),(975,80273342496820),(976,657604719426961424),(977,9445872496856035664072),(979,5192928284428129180262051047776406),(983,591805464962424588981524570308),(984,3984965149811403989012),(991,3726625148993387438100),(999,9408911461862038323398),(1000,10134519872),(1008,1783493629475127340),(1013,69824827514945),(1016,15053034108739421585474),(1018,69218973125751843936706610),(1026,31435871794169839217975337),(1033,468429891147571236),(1041,414377899861377029),(1047,468429891147571241),(1055,114905475375169),(1060,127008694149255),(1068,807168341448865030987638505513),(1072,1040449725718405270),(1073,76472860084835697019748486),(1075,1026930674324283433),(1077,262463237560086321246666539012),(1079,262463237560086321248075939846),(1081,8449581680390435315848),(1082,9224471042172615540923),(1083,1031448024021803144),(1084,13221855397),(1085,14610298719827592028177),(1086,119860593524856),(1088,80273342496888),(1089,88859885128367218314510342),(1090,125909182521477),(1092,108312768209028),(1099,3837377677628094717993),(1108,3837377677628765970468),(1116,21460868502579972841578500),(1123,554003234286264358),(1129,2150098845719447346883892655210500),(1134,29140078370836),(1139,28412966877247168575610884),(1141,252564251418715710793019604996),(1143,3837283095438648746001),(1147,463922444504809545),(1148,463924093772251215),(1149,69827377741886),(1150,51682885672982),(1151,68726255427661),(1152,69825297276990),(1153,10134519928),(1154,1153061708313116883),(1155,9445804950009323200717),(1156,66498963579883003948712076),(1157,9445881522748330311893),(1158,50583374045204),(1159,9408839395470833500310),(1160,8523849820),(1161,130300450209844),(1162,1067469668241670228),(1163,9445872512251077689564),(1164,495453140528439366),(1165,119305065463880),(1166,119302649348148),(1167,77379369590250428865085480),(1168,8117134914161683890240),(1169,13540387581146570522690),(1170,9445746397716005191881),(1171,119303454752808),(1172,633902378470275654319326634084),(1173,119303454752840),(1174,119303454769224),(1175,9408979023552627589310),(1176,9335151507164830122180),(1177,119302649348160),(1178,1040449725517078678),(1179,572017632124526614),(1180,7933005284632488460420),(1181,1139528917520589001),(1182,7305793414797483114560),(1183,5192923322693152948844808465088540),(1184,9445881522748867313852),(1185,8634107674520226177159),(1186,9335097462319832735908),(1187,8117540287063462060180),(1188,1153045214430568608),(1189,977366887489404956),(1190,1153060608197492924),(1191,139104663568468),(1192,139104663273524),(1193,262470492037476332793191841836),(1194,9408915966558156980386),(1195,9076901584935490994326),(1196,9408893443614701092999),(1197,81919253839900),(1198,70125667499474967975755911),(1199,1153060606586618013),(1200,119305065381960),(1201,7969952819276588228755),(1202,1071984270166769830),(1203,1148546560659128482),(1204,88521222914112),(1205,1153060605445120093),(1206,47834460618772),(1207,8302007697010540576904),(1208,69825498669118),(1209,1139534415481462938),(1210,77380587521269540660576461),(1211,46733808001044),(1212,1153060608667254963),(1213,9224371956933029240979),(1214,1108004270019068102),(1215,8560320698775009566884),(1216,68727664812061),(1217,55528894308372),(1218,74357940935342691024781490),(1219,7969952819276588228756),(1220,7969898751338625532049),(1221,8389361715),(1222,9335097462319832473764),(1223,5570469908),(1224,572010484829143110),(1225,53332153090118),(1226,53332622934081),(1227,274854729019115366590001463342),(1228,69823350833184),(1229,69825498456112),(1230,97315302678593),(1231,9445881522749001547998),(1232,262472305868950137102397882384),(1233,2150190453584585897409895756611588),(1234,9002970490152766119957),(1235,69827377741889),(1236,15905824890),(1237,2150183033198643116711202311913476),(1238,554002134774620196),(1239,454914145604223049),(1240,4362469393),(1241,76473561146694288360972484),(1242,936835043887792261),(1243,62871706505693199774892168),(1244,3837386693623106936873),(1245,69825498578976),(1246,9224480056518695862459),(1247,3837377684775725506565),(1248,3837377660034230853670),(1249,122604070346817),(1250,42041825443638678169279933591151755396),(1251,414377900465627165),(1252,436895898602479645),(1253,3726571103049080004649),(1254,8412616064271777267732),(1255,633901471222454571343560704204),(1256,114905475416096),(1257,69825498677280),(1258,1026930671908069428),(1259,314473646127153998484904353836),(1260,563017029335531597),(1261,8254824468),(1262,563009334029361220),(1263,8389361747),(1264,68725651447876),(1265,9335151507164830122148),(1266,382843355278901268),(1267,463926292795432998),(1268,108307600261140),(1269,69825297104947),(1270,436895898602676292),(1271,74356280566222827522080855),(1272,122602056810528),(1273,9445881522749001547966),(1274,62870636653085369849487502),(1275,68725651185684),(1276,69827377766429),(1277,7674624745369370738828),(1278,1144031959606616104),(1279,77380587570812985120686244),(1280,1139529467276443805),(1281,46732801359901),(1282,53332622934045),(1283,122060287959253),(1284,53332488675393),(1285,138551150084251),(1286,35736879628305),(1287,67626274054214),(1288,11073396756),(1289,990910679572062229),(1290,68010194893611054185111712),(1291,9002984003701568995476),(1292,69827176415297),(1293,69827176357953),(1294,486445941139071012),(1295,77380587633871627382128813),(1296,562997787881611284),(1297,562997787881807901),(1298,9445881510651621875888),(1299,562996688168853533),(1300,17047216301),(1301,9076811514592278274246),(1302,118761685827731),(1303,118207634505848),(1304,73752924596188818204934349),(1305,3837377684775725842509),(1306,314470321470415540720478142508),(1307,3837386689776091471910),(1308,8560302678878136598664),(1309,1071984270167023791),(1310,77380587521266241387438240),(1311,8412107157513280323604),(1312,9445746397715736682656),(1313,9445746394417134690464),(1314,463922444504735766),(1315,8707854109071897624645),(1316,9076811516241478590614),(1317,4949452701291341344343972727504932),(1318,9076843046387409870919),(1319,1035937873579024425),(1320,1153060609606852796),(1321,1153061709118496990),(1322,8781690634858913120422),(1323,9408911461862038323366),(1324,9408852906269715513494),(1325,1040457422433992870),(1326,3837283095438514528273),(1327,495453140528439334),(1328,9408852906269715611798),(1329,1139536614974324900),(1330,141302344679488),(1331,69827377668125),(1332,8301827554674377588872),(1333,544992186539229222),(1334,68725987065885),(1335,69827377684545),(1336,8523409190730717511816),(1337,1139534415213011092),(1338,9076870068535266418886),(1339,73752444949314401467441285),(1340,69827377872958),(1341,8523358240),(1342,77380661402821425928437922),(1343,9445881521099733975103),(1344,9261364533069014925476),(1345,79328117625517378872391409611159713054468502150250502),(1346,17282012711237326575327518455906025508),(1347,1035937871297044532),(1348,119989355976491107170304004),(1349,14942340133497879494722),(1350,1148541614803321039),(1351,10134519848),(1352,10134519860),(1353,9003002017000365129797),(1354,46733808017428),(1355,9445881522749001416894),(1356,752191854459879465),(1357,9261373529272213880982),(1358,53332421550112),(1359,53332421550148),(1360,572010485097603104),(1361,727940178934465571109608914950),(1362,9445881522747390746814),(1363,9408843898520101027960),(1364,887303695062114436),(1365,69826371133502),(1366,9408812373322977894601),(1367,119860593524800),(1368,1144034165945630846),(1369,633901773896676370955582980116),(1370,1010197459362776192571587182654),(1371,138546653266027),(1372,2064491),(1373,1103499020117516429),(1374,8389484636),(1375,8389361723),(1376,69827176046639),(1377,6174711875),(1378,69825296998447),(1379,91883048187080092137390096),(1380,17614238548355979832402798062946484240),(1381,37480722203628425615786028),(1382,37480722203630075017445425),(1383,140203236565190),(1384,3984965149810598518789),(1385,4464575992130506661895),(1386,262470492148165809933201719312),(1387,1040453574143418569),(1388,1639378441399271473),(1389,25390246441303524251942918),(1390,9076798001594171465878),(1391,1148557009711120606),(1392,58830852235300),(1393,1148557008100319422),(1394,468429892288651341),(1395,37782953708079925550268453),(1396,468430992672219143),(1397,468430992873758767),(1398,486445941273698340),(1399,3837386691975651647561),(1400,3837386691975785865248),(1401,9445881511203122577584),(1402,486445941273698372),(1404,980480551227314684194674253890),(1405,468429892825489444),(1406,8523702366),(1407,69825297129531),(1408,141295700901952),(1409,555361594152588743370374906468866600747012),(1410,9076870067985376272585),(1411,1148544913740849353),(1412,9003002018100078477460),(1413,1643869942170574854),(1414,4685909891720273322016),(1415,563007134804353069),(1416,69823350923296),(1417,108312969494662),(1419,4362559520),(1420,220702222412103702),(1421,1026940575633997924),(1422,68725651152941),(1423,11074117764),(1424,5132053815798301307210009802981533),(1425,4362461201),(1426,4021858607171692167176),(1427,172884047579944536523232365190066219761692),(1428,1148557009576755388),(1429,972895731106521223),(1430,9445881522749001441487),(1431,105011884277854),(1432,68725181653069),(1433,9408947493956987895931),(1434,1783486482179801134),(1435,9445804952206936744081),(1436,69826370871355),(1437,1022374296796299300),(1438,5111771402567281864138860839272596),(1439,17614238560735380151456110419145769004),(1440,9445881522748866920621),(1441,1107989973884387367),(1442,1107989973883478039),(1443,579421832775745762476176982148),(1444,1035953266741813289),(1445,269902968788186869195566759980),(1446,33551602663459632861003820),(1447,1153049061915754605),(1448,563003286044188704),(1449,8389353557),(1450,14905446628855839596585),(1451,1108013067185963183),(1452,981902380337037398),(1453,609123928839330415750559375396),(1454,436900846203641888),(1455,9408879931166014644374),(1456,9408947493957323702462),(1457,21103644601263457654040081686669410348),(1458,68010268698602296885641361),(1459,69826371108929),(1460,68725986992196),(1461,131400163344478),(1462,348491185552484632519179147932068046405794),(1463,113261375807631),(1464,119860794826872),(1465,3837138965954975301639),(1466,121502545199136),(1467,8634058124478226407589),(1468,70730573144651400432124101),(1469,77078245480477032680317118),(1470,563003286043754525),(1471,1139534415213011140),(1472,8523395679932774949014),(1473,126457193283751),(1474,8560262142083443769477),(1475,999917878962102407),(1476,3556933651),(1477,68726725271643),(1478,69827377872990),(1479,5192923331761572821935160869372066),(1480,66498484090639526938181777),(1481,1153061709319676109),(1482,3837359659931050475552),(1483,31435871794158843363450912),(1484,4612154448320548937801),(1485,9335065929974743187652),(1486,53331616145440),(1487,32946918275626545650696196),(1488,468430992672694351),(1489,1765480330611507246),(1490,1148538315999994054),(1491,53332622778385),(1492,9408947490108965724358),(1493,5172623582532897679568863211782182),(1494,123709958054086),(1495,515044718053547161499015979150),(1496,436900846606229533),(1497,77379554490087314904653984),(1498,122604070322238),(1499,8389492795),(1500,9335178535360133865692),(1501,122601385640006),(1502,9335065929974743072916),(1503,1153060609606852828),(1504,1153060608197492955),(1505,9408852909568586088608),(1506,3837377677628094857224),(1507,108307734503444),(1508,4990042282926429514369593045598345),(1509,1044961021390258340),(1510,9445777926760882086064),(1511,1108007568621101266),(1512,1153060607593250989),(1513,7785431311700773118084),(1514,1035950523265114246),(1515,126457259958377),(1516,247610980104290664207699984388),(1517,53332488675408),(1518,86321663098920),(1519,53332153073729),(1520,9003074085041173471396),(1521,9076770979996407218326),(1522,1153052362329686097),(1523,37480722203628425615786021),(1524,20605244974835051226356791550004461634),(1525,2515276312909971404141324428410946),(1526,9445795942809799827632),(1527,972895731307823239),(1528,563003285842878496),(1529,563000535318634528),(1530,9445746397715736633504),(1531,9445881507353758081184),(1532,9003002018649834406021),(1533,8449631216137508806790),(1534,68725986992195),(1535,9003056068993060733060),(1536,4685909891720541642781),(1537,563000534513369133),(1538,9445746397716005183689),(1539,29139809763333),(1540,9408852909568585629841),(1541,8302034753247350694048),(1542,74357719601440902302261449),(1543,9408884439714182586569),(1544,544991084745760809),(1545,1144037465621381325),(1546,16912982191),(1547,8302025743298712903840),(1548,121501739794500),(1549,12027736547755672788998),(1550,1044961021792911492),(1551,14832099453),(1552,1153061707440578750),(1553,4362584093),(1554,140202833797318),(1555,3837377684775725768740),(1556,69824827506758),(1557,8523368657784919343254),(1558,3837386691974174941191),(1559,1139536614907412668),(1560,69218973125754595333800061),(1561,1067410293070250020),(1562,8449581680390569533588),(1563,70126220946839223790018693),(1564,9335178530960543547549),(1565,9335065929974743187604),(1566,77379554490087314904318097),(1567,9076770979996205965462),(1568,1144037465621479623),(1569,1139548709065031835),(1570,9002984002601856114836),(1571,292768063391268881),(1572,1076417492459208774),(1573,8302007727800557535380),(1574,9076798002144061571207),(1575,999917878962151559),(1576,53330676531248),(1577,633901772494525641536488841348),(1578,9076770979996205637767),(1579,9445746396616225038496),(1580,73753182904656193365123273),(1581,139102651064477),(1582,1130525566757953671),(1583,12818587713),(1584,1159757182711809136869282310201778059092312070),(1585,77380661308244735987212496),(1586,9003002018649833898131),(1587,9445804952206936891567),(1588,1013428677844263047),(1589,125908377215123),(1590,1013406682913554568),(1591,1148544913942175945),(1592,1031442526463664276),(1593,127008023060627),(1594,9408852908469007302810),(1595,7969930299079227113605),(1596,9076798003793396162695),(1597,4021858626415561875526),(1598,544996034964398118),(1599,62871706577752443885592712),(1600,7563957791726800871560),(1601,73753182904657293078077641),(1602,122602056712224),(1603,1031442526463713481),(1604,1062977070777794597),(1605,53330676416541),(1606,53330676531229),(1607,65289927291497307614773383),(1608,1107983376009314367),(1609,7969898751338625532039),(1610,53332488675360),(1611,609136020754362200886062203080),(1612,6510092350),(1613,609120302061871577360593395720),(1614,9076798003793396162710),(1615,69823350833169),(1616,9003074085041039106244),(1617,968378385436033174),(1618,572025879535558743),(1619,563003285574426644),(1620,13429792702690895691820),(1621,436899746289025041),(1622,3579091739247060246597),(1623,311994441502525245713119985710),(1624,4990047236500344315685013342699654),(1625,9445746396616225054880),(1626,1416241614287347687134003805873288013120970758),(1627,20605184100368234344513846969725632540),(1628,9445746396616023679136),(1629,68727664812117),(1630,954875284611965093),(1631,4362469423),(1632,1153045214564909201),(1634,69219305180665321144688788),(1635,1108004270019068111),(1636,544994935452770340),(1637,123314344747336099095494722),(1638,4464575992129231691817),(1639,4464566976134219472937),(1640,1783494729120989230),(1641,454892702778163205),(1642,9408979023553500029150),(1643,9445872504002324045969),(1644,1139532208202579996),(1645,1153060606586691772),(1646,941309501624598536),(1647,995412079304810661),(1648,572025878461669447),(1649,4058752127208774099017),(1650,4058752127208975425609),(1651,40545916528959928319303275651009159238),(1652,9408979022453182972082),(1653,9445746397716005167305),(1654,1153061707440644241),(1655,8523368650087532626056),(1656,1144032512986611838),(1657,1143983582705688677),(1658,463918595878494230),(1659,9408839397120100843670),(1660,572025877991931983),(1661,19949194611137382822494212),(1662,722988418703555085364703068164),(1663,139652338819167),(1664,1035951066376331360),(1665,85771571437601),(1666,9408852905719624155286),(1667,9445746397714998100125),(1668,8523409190730717511876),(1669,8191327264454791561351),(1670,8523409192380991725769),(1671,69826371084375),(1673,2576128491667288936085707345477676),(1674,4464566973385440542788),(1675,53332622811168),(1676,119311306784854),(1677,83019436843090),(1678,12876304794493026664514),(1679,1144037465621504206),(1680,1031448573777617060),(1681,8523620417),(1682,262463237744553761983627837444),(1683,2515281263158786803703400460992540),(1684,17614096554156082120668583234478915601),(1685,144294679032498808326202026140991415001134),(1687,1026938368556441637),(1688,901257829137551587253078556713),(1689,1031448023216472260),(1690,1008926177124515936),(1691,9445872507302469804233),(1692,262470492037476332790507159556),(1693,2150158271677700505475193753354244),(1694,3837359664329499680836),(1695,563003286044024861),(1696,122060287959187),(1697,9445872504003733618864),(1698,5192923329947888899567644306800796),(1699,8744747577974843482260),(1700,572004986935435337),(1702,7933005263191206428817),(1703,19949194611138482535448580),(1704,119687567288493311217205314),(1705,1648378493358686257),(1706,68725181423645),(1707,631424986976139924156146090146),(1708,17614096571487847391846150224063021060),(1709,563003286044188737),(1710,990909029500354708),(1711,120960574890117),(1713,436895898468458528),(1714,66498963746517840032841861),(1715,122604070346814),(1716,14905541226988472623148),(1717,9076870067985376362662),(1718,3837377660034230853640),(1719,3837161484502867968005),(1720,2150187984958800258232302042628102),(1721,2576175541549621358745259415650348),(1722,69825498677328),(1723,563017029469773901),(1724,9445881521099197178046),(1725,2150190453584401461496005454520324),(1726,69827377856604),(1727,589329282504707858800415850583),(1728,1071984270166999206),(1729,1071983720075411622),(1730,8117540287059636330629),(1731,9003074085041039229100),(1732,807167736690847856388574085126),(1733,1801498680323637266),(1734,69823350833181),(1735,8254824484),(1736,11879309377),(1737,35738288988177),(1738,9408911464061128679632),(1739,980480551227332701892322541600),(1740,534850247008262334054359171206),(1741,88859885123832280323784710),(1742,1013431426018943040),(1743,8707908163813708046500),(1744,68726725238869),(1745,3837242545447534395399),(1746,123151678365736),(1747,626471413061253009550160543838),(1749,20771337617173416109866833921083555884),(1750,144297005607451744771218019579545409093638),(1752,14905446628855235551264),(1753,8275537584379779551982417139482647),(1754,247610980067397176060280905734),(1755,1182066095019696250395413900847059367463387154),(1756,1024107),(1757,14905446628855839531040),(1758,67793203913522074354191896891502108695),(1759,262474119626695511910847709250),(1761,31435539509557940829028378),(1762,1053962173398220852),(1763,55528894341140),(1764,122106119953543012267991081),(1765,1139534415548457120),(1766,76472970796769806901641244),(1767,1153045214430568605),(1768,1148522370530853014),(1769,9445881522748464136256),(1770,140200551743552),(1771,119688268305299409180672066),(1772,9335079443514820132892),(1773,9335047906772287815708),(1774,1139536613296603300),(1777,144297004998900219733260746104014727331844),(1778,400189345531952899826192584628656995876868),(1779,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506578,get4 s2506578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a642e875310a5 0x128c099815f0875 0xc4c02680050832 0x57e65684368267) (w 0x1cba099c4190266 0x67421d816f9712 0x106425284b11996 0x4cc42b815f0626)) (q (w 0x23f4229804d000a 0x12cc0af41338832 0x4ce20c84530266 0x10642298b891b6d) (w 0x128c0ac843511fa 0x2f646da8d6e82bf 0x8a442b8a8282fb 0x237413d81e304ce))) (q (q (w 0x2f646da817d0366 0x1421a815f1712 0x23f420c8453009a 0x57e25884a50266) (w 0x5f637481871b2d 0x13400280cb01de 0x23f40ac841908a6 0x10640af843b0946)) (q (w 0x7846e1819e82b3 0x7a61338275026a 0x1dc4149828f02ed 0x1d9a0f4c1e90c76) (w 0x79c0cf827503da 0x5840c286f503ca 0x1ba4387800b03d2 0x1406586e70e4e)))) (q (q (q (w 0x23e41e483cb0eca 0x114c02680cb0dde 0x21ec6f241e9800a 0x1c9c374826704ea) (w 0x972107c0050dce 0x7ac0f68177030a 0x18ec3b88293051e 0x1d94374873b041e)) (q (w 0x7a400280cb0dde 0x215c66588f90796 0x10ec077819d02b2 0x272400284a502be) (w 0x23f420c8453009a 0xe5c29a41598266 0x10dc06580ef17b2 0x13400281590872))) (q (q (w 0x4cc47e841908a6 0x2c0a0acc58d0012 0x3bc0ce83bf072e 0x10e421b8abd0a6a) (w 0x13409981590966 0x1420c88fd08a6 0x210a099c0090b1a 0x56642288390df6)) (q (w 0x2425984a30b1a 0xe5c29b415f8266 0x146308bd90302 0x239c02680290196) (w 0x23f421b84530052 0x4cc00180090832 0xa445c413382be 0x106447e843708a6))))) (q (q (q (q (w 0x1340be415f800a 0x1447e841908a6 0x29e053898282fb 0x7a60f387311b35) (w 0x217c3348dd516b5 0x306c05a8d31040e 0x7a437a81850a6e 0x1e343ad81b5020e)) (q (w 0x1402686e70e4e 0x5f4002819d0b1a 0x1344c180ef01ce 0x6d4570845311fa) (w 0x29c21b82ef135e 0x29e09984190012 0x14d41df8b5306fd 0x67405384b311fe))) (q (q (w 0x2b84229804d1306 0x1420c81b511fa 0x2b62053c1330012 0x155c114804d1616) (w 0x6dc4df8ad103c6 0x12d44738021004e 0xc09980090962 0x106422988fd014e)) (q (w 0x2bc0468148816b 0xa44098863b0cfa 0xdfc1fa85570e62 0x60429b83bf1836) (w 0x1d6c00586ef1b16 0x1402686f10ede 0xbbc00489af0b1a 0x2d421b82f111ce)))) (q (q (q (w 0x32c20c84530266 0x2e053800311fa 0x14d41788b531a75 0x12cc47f8abd086e) (w 0x32c229804d0016 0x24002841911fa 0xe05380030266 0x42c1bf8c070de1)) (q (w 0x1bec46885130212 0xf9447740098946 0x25242a787c31136 0x311a005c6df1812) (w 0x5ec0cc87c302e2 0x114400488cb0016 0x2625184f7000a 0x5fc161826716a9))) (q (q (w 0x2a5c26382a91406 0x1d743a286690eee 0x1bec46088d10dba 0xc6c0b7400b8946) (w 0x232c46b8d331136 0xc441e3800b11d2 0x13dc002800908ae 0xb8421c839d091a)) (q (w 0x2628184190876 0x1b84046ca1113fd 0x179c04640a78bce 0x29c28188cc811b) (w 0xb8400488f511b2 0x106421c843b0946 0x1c460487ba8013 0x37343ed8357032a)))))) (q (q (q (q (q (w 0xe6436d87531182 0x121428185130016 0x13dc00284a3086a 0xa8435b400b81da) (w 0x33542a7860b0c2e 0x1f6c6ec8669032a 0xd436d88c10ffe 0x231427087de815f)) (q (w 0x376c0d68ddc816b 0xdfc13382e304ee 0xb0c37886ef16aa 0x3bc0b181710216) (w 0x3b405a82e101ce 0x1cba098c50d0a26 0x2552099c2e30636 0x192453e899f052e))) (q (q (w 0x37742bc81a50432 0x29442f3865d0b8a 0x115a0a4c0350d02 0x106428681310266) (w 0x376c07680b501ce 0xb8427b80050292 0x1b6c057875301da 0x10dc28180ed09ee)) (q (w 0x672005c4190016 0x4cc1bf84570216 0x2d6073841905c6 0x2d2098c48117e9) (w 0x297205ac5130a1a 0x30242a787c307ca 0x226c05a84370946 0x106436f81950262)))) (q (q (q (w 0x3b43f288e909ee 0x52428188ca8293 0xc00480050016 0xffc3418ab08017) (w 0x654683854f1772 0x23320b7c4e10dc2 0x19742f3816f19fe 0x2c47a88d90fce)) (q (w 0x13dc226800901da 0x13846e740098006 0x115c0238da28017 0xdfc0ce816f8216) (w 0x5f620c85130a1a 0x20bc0da800505de 0x6de4c181b515c2 0xa004c0090006))) (q (q (w 0x214a004c0090a2a 0xb84580885d011a 0x106421c843b0946 0xe5466c893e83d3) (w 0x144c28680b51356 0x3b442b80ef000a 0x5260a488ca83db 0x2c0400281ed11ea)) (q (w 0x2be3a980ae83db 0x7b421b84a30292 0x217c27b80050832 0x7a42818b0101da) (w 0x7a637088508293 0x240db85150291 0xdc58f40098006 0x6de08584568293))))) (q (q (q (q (w 0x1bc20f6c9a30b21 0xbc43f8820f84d2 0x10e421d87b104f6 0x1420c8513036a) (w 0x8ee3018d78845b 0x6cc46e86e309e9 0xa3e13c826904fa 0x254c0358b5516e5)) (q (w 0x1bb2148c9ab0eba 0x178c0f28785049a 0xf1c22b80430096 0x99c34a828f0522) (w 0x9e455c81b30c66 0xa3e34788dd04fa 0x215c148c51306fd 0x9e400282690de2))) (q (q (w 0x123421c84bd051e 0xa3e20c80050876 0xd540f2824f07ed 0xc6c035876b0392) (w 0x7264d5874312a6 0xbd43a7878b1951 0xf0422b804306aa 0x99c6dc81c9078e)) (q (w 0x5bc0d780050c66 0x12f4259828f04f2 0x106421d848d0872 0xe7c0be41c9980e) (w 0x18cc21a86990b96 0x5f2147c00504ea 0x2ae4149c4bd000a 0x1a3c13a828f086e)))) (q (q (q (w 0x178a147c1c90832 0xde634d82b9873e 0x10643b980050169 0x156c3018d6a86f7) (w 0x2fc17a437d8cca 0x140ce875106f6 0x72421a828f01de 0x3bc05a89aa86f7)) (q (w 0x1e2c2f1869a8743 0x10c1aa82f50e9e 0xe841e383c108ae 0x10d43b980ef000a) (w 0x2fc20c816f035e 0xa3c21a837b16a6 0xdee00180090392 0xa46002819d0521))) (q (q (w 0xe9618d806b06a5 0x114625e824d1b55 0x122e16281670599 0x68c3c4445188a2) (w 0x1142246c63b0bc6 0x10643b980050a26 0x8ac0c881728923 0x19dc4a98135049e)) (q (w 0x1240f281a30c76 0x115c023804f0646 0xdfc38c87150216 0x146eb8773000a) (w 0x121425984190ee6 0xa442488513097a 0x121425e8293035e 0xa3c3b9837b086e))))))) (q (q (q (q (q (q (w 0x289c00181c901ce 0x8b2024c4190012 0x14b4570816f02fa 0x1420c8049036a) (w 0x375a004c0090006 0xd2c0df40498a26 0x20f20bec45719ea 0x1b8446641a38012)) (q (w 0x62416641bf8db6 0x8b637088368393 0x1c820dbc31b036d 0xd5467e82f50e9e) (w 0xf0422b80430096 0x115a127c001078e 0xc6c0358cfd0096 0x93c3ae89ab0e42))) (q (q (w 0x1b6c057424f8002 0xa3e0888786815f 0x133426e8b2d1b89 0x20dc42286dd0aca) (w 0xa4e4228669006a 0x1434289824f1a71 0x1c84395817c85eb 0x2a2c12789ab0196)) (q (w 0x1434289802905ea 0x93e149884282fb 0x93a149c0e505ad 0x140c00480030a2a) (w 0x16fc2bc424f8006 0xbd62fa81c085af 0x197416bc55b05ad 0xd2e41c883b1226)))) (q (q (q (w 0x1e9a102c0350409 0xd4150437b806a 0x124601a89ce8543 0x4a263c03512cd) (w 0xd400c4013806a 0x7601a801c8033 0x2db227ac03512b1 0xd45bc4537806a)) (q (w 0x162601a8b468acb 0x2e3a2c5c0351285 0xd40a8458d806a 0x178601a8b2082a3) (w 0x355a33ec03516ed 0x140c0014035806a 0x12c0218cfc8d33 0xdf440046f588ae))) (q (q (w 0x1c060d387ff1016 0x1d0438f83c70de9 0x3c441e87070e16 0x1bd600280070002) (w 0x1e7a382c0091055 0xe7c0be470b8026 0x20f421b817d8d36 0x2400184190982)) (q (w 0x42c6a7470f800a 0x5f40014715800a 0x106421b80050012 0x1144129848a82fb) (w 0x353c22b83c708a3 0x1c1400280090832 0x144c3a5448b8006 0x122c37e824d04a6))))) (q (q (q (q (w 0x5f424284bd0dea 0x1400480030832 0x20f438786990e0a 0x144c228417d8012) (w 0x5f421c8003000a 0x2441e87050832 0x74431d417d849e 0x2e2c2b5856102de)) (q (w 0x15ac34d41d1891e 0x144c3b086e902de 0xc002800903a2 0x5f429680eb01ca) (w 0x74655f8419086e 0x254c127caeb03c1 0xc9c1274451864e 0xf1c2288d70849f))) (q (q (w 0x177c0b78d4f08ae 0x1a5c34d86770ad6 0x14004800316a6 0x10dc17889af0a5a) (w 0x744228c17d0832 0x5ca0e8c4190872 0x2c640f082330462 0x5cc12e8aa282e7)) (q (w 0x366c6b880710322 0x33431d8ae70aae 0x115c0788007019e 0x1c2439487190e7e) (w 0x143b0837f0e2a 0x144c2ef8691090a 0x366c545872a82e7 0x8401389bf0aae)))) (q (q (q (w 0x10644ee81730002 0x130425e8003000a 0x10d4004817d0966 0x8c453c417383a2) (w 0x155c6cd4191846a 0x40108027137e 0x93c39a423381e2 0x1a442ef863b04d6)) (q (w 0x2ea127c5570ade 0x18cc1f980d502ba 0x297c34a80750472 0x1c57581cb03ca) (w 0x2ec5db89528177 0x93c0d8856b0122 0x1c0c3b484571ae2 0x1d743a081090df2))) (q (q (w 0x1214002876106fe 0x12f40018513000e 0x5cc21d82e905e2 0x74425984c10832) (w 0xb8449e409182fa 0x42c22b831105d2 0x10643b086e915a6 0x144c0be82f1000a)) (q (w 0x12f400184850122 0x12cc20c81730876 0x792048c85703a2 0x1be45aa8b2300ea) (w 0xc9c3b0875d12a6 0x114448640759ae2 0x2edc00280748177 0x35c412781b10ad6)))))) (q (q (q (q (q (w 0x143ae810908ae 0x10642898007090a 0x24405d852d0006 0x1d60be82e905e2) (w 0x115c2b58dc910b1 0x1ba40858ad302de 0x144c3b0875d0eae 0x106417882e900ea)) (q (w 0x12140be852d000a 0x1d600180910176 0x155c1278ae70ad9 0xb1411880b881ab) (w 0x59c14a417383c2 0x1a440b98db116aa 0xf1c6b8875d0ae6 0x2b9c4ee4173890a))) (q (q (w 0xf1c3ae80d502e6 0x32c06780cd08ae 0x8ca066c485000e 0x33402487090e52) (w 0x2420c80750876 0x2ec0be852d000a 0x1cca024c0030122 0x1ba416281e10462)) (q (w 0x15ac2ef816f1bc6 0x10dc34d80e501d6 0x130455f8a21135e 0x5f400284190092) (w 0x126004883d0122 0x1a6a03ac6330d29 0xa4c21d40918982 0x12400488428177)))) (q (q (q (w 0x66462387aa819b 0xaa4207855102f6 0x19a436e8481152e 0x33441b88451062) (w 0x1a6400184f70012 0x5f420c8705135e 0x20ea066c0030a2a 0x35651985570c06)) (q (w 0x28fa0b9c4811249 0x20c44ea83a50526 0x335406a8d2702e6 0x211436e86690a26) (w 0x2420c88371086 0x5f42af84f7000a 0x121425186990092 0xc28a8003019a))) (q (q (w 0x2600e87868007 0x4c00e80190f35 0xe0d180028093 0x203a066c5f90c55) (w 0x6438540d58006 0x743af4173803a 0x185c66a417d8026 0x1a0435a86b70c7a)) (q (w 0x2ba444141a38a9e 0x8ce301849083a3 0x2600980190011 0x1a5a11cc78d0bc5) (w 0x9762b5824f9b1e 0x2052135c80d0d36 0x10c40f85c106aa 0x6b422b858f0afa))))) (q (q (q (q (w 0x9dc1e383c1079a 0xa44319862f0742 0x176c1cf869716a6 0x2b0c406881d0d36) (w 0x106421b826b05c2 0xc4138003121a 0x9ae370854e8087 0x2032149c2a10d6d)) (q (w 0x6543e443278006 0xfce076881b0743 0x257c35b84d51a69 0x131c30482a10bde) (w 0xaf436d87fd0fb2 0x2464191829088a3 0x224c6ed80af05de 0x143405a86030262))) (q (q (w 0x10dc07683f308a2 0x2a5c2fc83270872 0xc20c86db133e 0x10c28180050cd2) (w 0x10e001882909ee 0x68a05ac503106d 0xaf40d1c6dd0542 0xc8e36e86810da6)) (q (w 0x1e721f9c2ab12a5 0x206a245c0f701fa 0x123e02180030966 0x1b6c5198a531a01) (w 0x10646938681015e 0x1402184850946 0x140c24788cb0a26 0xabc4a940af89ee)))) (q (q (q (w 0xb3416382670412 0x5fc0768a0304fa 0x2bc25f8851091f 0xc9c02184850a26) (w 0x1f32057c503000a 0x34a4166450d832a 0x14b625e8b171646 0x14b21d0c0030741)) (q (w 0x12045b2452d8306 0x9e4175820e8ac3 0x10640db82910876 0xa46002851306fe) (w 0xa443d485611029 0x14289852d097a 0xc27b84a3090a 0x2bc06a82918742))) (q (q (w 0x209a296c043064e 0x14b433487e90646 0xe8425184f70006 0x1f72191c043015e) (w 0x19743ed8ce514a6 0x17e415e894b0b1a 0x1b7466a8a970a9a 0x19a414887e50d02)) (q (w 0x3541d083230f8e 0xc9c02184a309ee 0x123a057c0af0a5e 0x2bc25f80d50a26) (w 0xc9c0218485000a 0x2be00188288087 0x6340af40438086 0x57e20c84390a72)))))))) (q (q (q (q (q (q (q (w 0x2a5c4f983df0a4d 0xc8e26a8aae8523 0xe8636d85ef06f5 0xefc1a3876f07e9) (w 0x57c0c7819d072e 0x14e44868535086e 0x1064229804d000a 0xc413415f91fa)) (q (w 0x10c06a815f0966 0x297c1378b42891f 0x17e4305881f040a 0x207426381510ab2) (w 0x1fa436d87530742 0x23f408384bf8cd2 0x57c25a87c90946 0x123c02180d50006))) (q (q (w 0x123e10c86b682bf 0x294a289c2171ba9 0x4cc05d452d8dbe 0x2ee25684190626) (w 0x4cc34a856b0145 0x10ec31982690056 0x2d4c20c827904fa 0x57c001881a8ac3)) (q (w 0x15ae0dc827682bf 0xc4c0998dd7086d 0x95c6f343138832 0x15ce0c182cd058e) (w 0x1ea40ca84811311 0x1e9230bc7c9102a 0x185a34cc1950332 0xc4c07081070ae6)))) (q (q (q (w 0x158407380ef0dd2 0xc20c8a2716a6 0x12fa189c04d000a 0xc41387c909c2) (w 0x114c0768313020e 0x35402188fd0832 0x2f22b0c32702be 0xefc1e5873504a2)) (q (w 0x1bdc3b08dc700ee 0x1b9c37786e90146 0x2ec133827d0056 0x1ea40848a03095a) (w 0xe7402680050f92 0x1de20c843b0872 0x1f22051c01902f9 0x10e42518107097e))) (q (q (w 0xc4c00188270ac2 0x10c47e841908a6 0x2f60af832701aa 0x214208848106d1) (w 0x5fc05d8077102a 0xc08480bd0286 0x10e40268311000a 0x114c2b0843b05c2)) (q (w 0x35402188fd0832 0x1f9a021c32702be 0x10c0574077896a 0x324a057c5150087) (w 0xbac6ac40bb8902 0x3560bd8a7a817b 0xd5a0afc2370bfd 0x155c519417d8732))))) (q (q (q (q (w 0xbae106827684a3 0x1b841e5c3ff0a9d 0x12fe56082c48823 0x1ce55a807302f9) (w 0x3bc02686f11b65 0x23f421d845301ce 0xc9c0218419000a 0xacc593417d815e)) (q (w 0x10c1ce82d10d7e 0x2f7c057841908a6 0x2bc20c8453068e 0xb446918d268ac3) (w 0x19e450d46f5873a 0x1bd618f86f48df3 0xb4437a87591ae1 0x13425a84a5073a))) (q (q (w 0x18cc0b584928deb 0x352465a80bd156a 0x674073843705c6 0x106421c8453009a) (w 0x15cc37b80728e07 0x67437486e70566 0x158421d80e701de 0x204419380430626)) (q (w 0x23f420c8453009a 0xc40780af0006 0x1f240ca8dca80e7 0x10c18988270d7e) (w 0x23f420c8453064e 0x1cc40a84a3015e 0x1ce001880f0006 0x1c0c30b8573101d)))) (q (q (q (w 0x39c07680ef0dd2 0x10c039843901c2 0x1340838811064e 0xc47e841908a6) (w 0x2e240994073815e 0x203a099c435094a 0x12cc0be81330dea 0x23f422988110086)) (q (w 0x1064039881b015e 0x36f2099c003064e 0x10e429c8535033a 0x1cc40d8133086e) (w 0x13440883270086 0xc47e841908a6 0xe641a84043815e 0xc410804280e7))) (q (q (w 0x10e65885a28007 0xdaa057c2bd0b19 0xbf41b4413385c2 0xc7c097417d880a) (w 0xc9e30385a08627 0x21f22b0c4cf10f9 0x15ce290851b09be 0x154a30bc18f1955)) (q (w 0x1bd637086e7882a 0x344a37bc6e1177d 0x137c00e47038bbe 0x137c2b04705899e) (w 0x17a417d857c8ac3 0x146c290887c8e13 0x133426e81728e1f 0x12fe15884be8e2b)))))) (q (q (q (q (q (w 0x2a5238bc31108a5 0xf741b447198056 0x188631085e28e37 0x23f238fcd890a69) (w 0x2dc409947218a02 0x4ce25184d5086e 0x1c9e26684dd10f9 0x133426e8b2d10f9)) (q (w 0x1cbe2f782048e5b 0x1ad2398c0af152d 0x3b43f3473b8542 0xc8e27483228e8f) (w 0x2a5a3a5c3f114b9 0x1d8e34086d107be 0x21ba05ec2d10179 0x18144b2476591ba))) (q (q (w 0x15642f784c68ecf 0x1dbe10c81c08ed3 0x188a3b8c6050c55 0x1dde43e8b710c0a) (w 0x21f2355c4d50d56 0x2c3f14779892a 0x15e417a857e8efb 0x6743ad42f58cba)) (q (w 0x1c7e20c84390e3e 0x1d6e40d85b91181 0x16e43ff865d13c5 0x16a40d281ab0fd2) (w 0x1f7e67988d88f4f 0x1fc641c85b91019 0x32c075804d11d5 0x10e44c888fd0a6a)))) (q (q (q (w 0x3ae25a85010832 0x25346a283ab0c59 0x1ec242cc65d0bce 0x235243dc43912d6) (w 0x103c39248838cba 0x4c00c877e8e4b 0x128c04648b9803a 0x1a0c3028aae91cf)) (q (w 0x84466d8a510c4a 0x15ec6c385790432 0x215432e85e70ab6 0x16a42dc85b310a6) (w 0x216c001880f11d7 0x1d9e196876691df 0x24f626684dd155d 0x26ca2b4c56904f9))) (q (q (w 0xfec3b8493f85f6 0x2436251890c8ee3 0x216c00185b9101d 0x1341468da69287) (w 0x264447e84a30962 0xb841518437153e 0x156c3e685791b0e 0x16f42d9885501d6)) (q (w 0x16a442b88470832 0x179c32e885b0006 0x7a4280894310a6 0x203c34788ef1602) (w 0x1f8c076887a81d7 0xcb429b428d8016 0x201c341869f10fa 0x1adc26a87768a6f))))) (q (q (q (q (w 0x1dde2f781508d3f 0x21f434284d50d69 0x201c3038605040a 0x191c29b48ef92be) (w 0x98c04281328a6f 0x18ac3b3832d047a 0x1ad426a8b7110fa 0x257c2f788ef0a6e)) (q (w 0x30043f1895f0d3e 0x18b2099c0eb0832 0x114c1258311011e 0x14540bf82b30586) (w 0x2324207800b0fc6 0x106421881331236 0x1ddc4a0413381d6 0x4cc40388f30c06))) (q (q (w 0x170c44c41339132 0x1892099c1330a6f 0x54434fc5ef0426 0x3aa3b3c8070c06) (w 0x21463648ef9a46 0x9643b887c10156 0xacc0bf82c30496 0x2c42487e303fa)) (q (w 0x348c3b8c5371192 0x14dc075876711e6 0x2d5a099c8990266 0x19b435c85e10c9e) (w 0x252e69188f29287 0x3ac37088c90db6 0x25663388a1a92ab 0x4ca4b3c4a30d72)))) (q (q (q (w 0x1ddc35b413392aa 0x303c69b887d092a 0x1b6c52986030ece 0x4ec2504767900e) (w 0x303209dc6430c7e 0x14a409d44a18c0a 0x21f435b85ef040a 0x30043f1895f0d56)) (q (w 0x201c075844d0a5e 0x19045ab84a111e6 0x3b413e46ab8c7a 0x232400587778fc6) (w 0x226442081b50d56 0x8f431246ab8a6e 0x1f8c1508607064e 0x1aac35687711802))) (q (q (w 0x190431e853701d6 0xc9e4798899100e 0x1f04042819318fd 0x1aae30e899b04b2) (w 0x98c0428193136d 0x1aac2d08627048a 0x81409d8b7110fa 0x18f432084a1100e)) (q (w 0xe3c0c980928d5b 0x21f412c897b0f82 0x186c30e86ab1336 0x1c5c2cf4093900e) (w 0x28a414581d50126 0x14a439081070d5a 0x18fc20c844d16ae 0x18f432084a10c8a))))))) (q (q (q (q (q (q (w 0x232460087e30a02 0x1b8435286a311e6 0x226446a8767064e 0x14dc099863f0c82) (w 0x184c0a8409381d6 0xc9e2d78aec8267 0x542294c3fb02e5 0x14de15082a30c16)) (q (w 0x131c30487790da5 0x1ad42f785ed02a2 0x1b6c34088071282 0x106443d46138cd2) (w 0x2dc230ec6db0b5e 0xbbc1b5837f0906 0x114c188857105c2 0x21fc472841911f2))) (q (q (w 0x4e45b8436b8aae 0x220409580df06ce 0xc44041807d061e 0x42c0ce845306d6) (w 0x21fc20c8431020e 0x190c2d781b51132 0x257c07086130c8a 0x140c30e80ed0fc6)) (q (w 0x23f436d88d511be 0x81c69841398a06 0x201c3478291098e 0xdae36d86690b5e) (w 0x1b6c35b83a10265 0x4cc26a836a8267 0x41c085819d0f1a 0x1f8c403887f089a)))) (q (q (q (w 0x187409c88fd01da 0x235404988df1082 0x1dda099c5030a5e 0x6d440381330a6e) (w 0x4ce36d884111aa 0x1b6c2d784190519 0x4e647988c91132 0x1f8c146c0ed1305)) (q (w 0x1b6c09981390a6e 0x237c420880711e6 0x1df2049c8d50126 0x23bc464413381da) (w 0x260c46a41398dc2 0x2324099884106d7 0x2104049813911de 0x84431640939132))) (q (q (w 0x10643408ab28267 0x15ea09cc5e70cba 0x193c5b88d870266 0x197435b86b309aa) (w 0x252a099c5c50bce 0x1cb209cc0eb0272 0x15ea1d0c7530cd2 0x3302309cd870422)) (q (w 0x84c1ef82631236 0x193c2ad8a510c22 0x188c12183a10c26 0x19744648725081e) (w 0xe8644c85c50bce 0x1f8c09985371295 0x3ac1d0813901da 0x24c44c8841100e))))) (q (q (q (q (w 0x1a0c26a86b88127 0x20944aa80928267 0x4e62dd88968127 0x23da113c2270541) (w 0x314c42c43a18a06 0x15ec3098219007e 0x16fc2ad8d870af2 0xe8230ec5e70cba)) (q (w 0x187446f88c90832 0x10c41a2813911aa 0x18760498841104a 0x1a8e31385f91b4d) (w 0xfc18583a909d2 0x15e42bd86130546 0x10c42df855b1b0e 0x14042f3865d068a))) (q (q (w 0x1aae47b88de8d4b 0x3ac60087e30d4a 0x2104412813911aa 0x187436d88f30a02) (w 0x187620c80931192 0x128c27089c70fc5 0x4e446a8419129a 0xc6461446a58dc2)) (q (w 0x193c6c385bf11be 0xa8c3a98bbf11e6 0x179c32e841909c2 0x1a94370813911aa) (w 0x24c42088250c3a 0x1c5e2df8be08d5b 0x27fc390c2e11529 0x2efc34282a50432)))) (q (q (q (w 0x4e446a85e7121a 0x1f8c07686a50dc2 0x209430e86ad1082 0x183c0a840938126) (w 0x1a963ae8d688c3b 0x1632356c26712a5 0x123c4c6472d8946 0x183c51d448f8bea)) (q (w 0x183e0d782768beb 0x2aa23a9c06b03c9 0x11d468647678072 0x1dde2918cf68ee3) (w 0x281a3bcc66b1609 0x1714384477d88e6 0x216636e8b2c8e13 0x33b243dc5af1371))) (q (q (w 0x1b8400548ef8dbe 0x1c9637087248017 0x128247ec66d16ad 0x82c24344a18b86) (w 0x24360028cfa890f 0x201201ac6690069 0x1a3c1a548058b76 0x14de36d85368697)) (q (w 0x26aa48dc6db1251 0xb4c6b8492985a2 0x68e27081a292ab 0x275a05cc31b0171) (w 0x16b4672431b95fa 0x2e616980b892d7 0x1ad435b86850e5d 0x1ebc31149898542)))))) (q (q (q (q (q (w 0x26ae1d786b0931b 0x26ce32386530515 0x4a498c5c51261 0x1b224dbc40507f2) (w 0x1fc09649b9949a 0x163411f862a937f 0x273e3a388449393 0x275e41d80ed0fb9)) (q (w 0x146c27a801d0e15 0x219c40a44f58a42 0x20742d5881e8e17 0x16cc46149e39692) (w 0x16dc40e49ff9036 0x238a503c8670e16 0x1aca510c8290b66 0x17bc34f85a10c82))) (q (q (w 0x156430184c70506 0x289e33686810db6 0x1d6620c87591321 0x1c7c25884a512a9) (w 0x1c7e20c8455009a 0x28ce2db85bd1039 0x14044c887590e3d 0x1afc3ed471f8832)) (q (w 0x234438f875b0016 0x1c2c4f18585000a 0x3ac00187f11466 0x15a44b647598126) (w 0x206c00587c901da 0x1d642dc88210e3e 0x16a43f88a270fbe 0x161400287a701d6)))) (q (q (q (w 0xc519870b13c6 0x273c4b645698126 0x128449f8ab10266 0xb8441485bd113a) (w 0x16a46c382190af2 0x1c5c2ad80930006 0x10da099c65d0bce 0x361c10c813312ce)) (q (w 0x3ac20c866d144e 0x15e417087170f4e 0x15a42f3865d0ab6 0x4ce04980030b52) (w 0xd661ac83a90615 0x128c20c89d70871 0x271c3e4470b8df6 0x14dc38585b3101a))) (q (q (w 0x1b6c37d8a510946 0x15a43d384190d02 0x1c2e04980030266 0x188c4eb8bc70f5d) (w 0x1b8420784810016 0x20ec46d871f13fe 0xd1400285a9089a 0x24c075800317ae)) (q (w 0x26442c38b668e3f 0xc3acc4190a02 0x1ebc0768bc692cf 0x120400586230f92) (w 0x259c40d86e1081e 0x288438f85b3101a 0x3ac2d4844d0e16 0x4cc5eb85690bce))))) (q (q (q (q (w 0x1eea049c0930006 0x8646c340eb99ae 0x114a099c55b0e2e 0x15a615985151372) (w 0x17e414582a90d91 0x41c2d189650cae 0x19b44c884550622 0x128c504470b8a02)) (q (w 0x92c4e8862c8e3f 0x161c22947af859a 0x1ffc2d588008b0f 0x202c3018a5692cf) (w 0x67a4dcc1a70356 0x4cc6174045808a 0x28a0cfc5bf0bce 0x110a4e3c4d109c6))) (q (q (w 0x77c13e49d18076 0x1a0450f890a93af 0x13dc5ba8a1f8cbe 0x1a042ac8a53098e) (w 0x28ce36d88cc944f 0xa0251fc1b31b35 0x67a52bc4cd09ba 0x17044bf4a5d8cba)) (q (w 0x138c43e4a838ab6 0x8fc1024aa389a2 0x2ace243856e9553 0x17e44b2858313dd) (w 0x18c448086c30552 0x160e33685010e16 0x286a385c3a90619 0x99c13c49658c66)))) (q (q (q (w 0x9f410482cc93df 0x197c273873a956b 0x19c45b58d7e8e77 0x19c4597864f0ca6) (w 0x2b0e12c81e68ca7 0xe4c00c801d05b1 0x112256cc309060a 0x4c2b2801d05ba)) (q (w 0x20ba2b2c3930032 0x74c4c44ae985c2 0xb542294aed834e 0xf2459a4af785a6) (w 0x24de22c89371512 0xb4e16982d51321 0x139c50f861d0e75 0x14dc4af42d58d02))) (q (q (w 0x134427181728c3b 0xe401980c09607 0x1c1c0794b05861a 0x2c2e00286e301e7) (w 0x2c56374810b1511 0x2c2c58cc02704ed 0x14f427d8af8963f 0x18e413b4af99a2e)) (q (w 0x2c9e0c38a269643 0xcec2d383e300c9 0xcee4f5827880cb 0x2c6c05180e11305) (w 0x32cc3d184090aca 0x136432f89490aa6 0x1f222b2c6e108fa 0x28343e24b2d8d7e))))))))) (q (q (q (q (q (q (q (q (w 0x66406a8829165f 0x197c0cf856502f6 0x2ba45de456589b2 0x214c475898301c2) (w 0x136432f819f101e 0x15962b286e108fa 0xe4c16e82d91735 0x102400c8013003a)) (q (w 0x25242a98cb30f46 0x2cd6370847d09b2 0x15944798a7b10b5 0x2022b2cb3502f6) (w 0x176c0da8b43943a 0x2d1e5df86b11182 0x260c41780e11525 0x6d42b74a938cbe))) (q (q (w 0x42c58f833a96af 0x1afc0d089eb0212 0x68604982b30a2a 0x6d44178a1304f9) (w 0x23340d088508677 0x96440641a18aca 0x1f2c0cc87ab1b1a 0x20dc4158b35032a)) (q (w 0x2020d0c1a1108a 0x1c94185456592ca 0x15e430984dd007e 0x156c2df819f0e2e) (w 0x159448a88a30cba 0x20cc450868f102e 0x159604981a1115e 0x21324b2c65d0e2d)))) (q (q (q (w 0x68604981a10aca 0xbfc2e28ca11869 0x2b6a2b2c65f0bce 0x1102509c27d04d2) (w 0x2c7e32f84d1084e 0x33225adc3d50c51 0x84c5ad4b65836a 0x16346ea899f0d5e)) (q (w 0x1a0455782910c12 0x203a357c6690fde 0x2c7c49082e1199a 0x2c7e35e868f09a2) (w 0xaf42f786af1281 0x113458f82911baa 0x2e4c297865f0126 0xcfa58fc66910aa))) (q (q (w 0x169c2e18b5b87b2 0x5c0d381ab1372 0x1abe26886ae96d7 0x4ce2f385bf0265) (w 0x292a5b6c63508a5 0x5a2525c4170c6a 0x14dc04081fd0d5e 0x113434788f70c72)) (q (w 0x2e4c3f7852f0cbe 0x1f820b4c80f0a06 0x37542b78b15040e 0x18dc13482e505da) (w 0x214c04081b5105e 0x5a442a85590266 0x197c049868f1266 0x203c4758503108e))))) (q (q (q (q (w 0xa9414c8ce882d3 0xa6637d8a1f0aba 0x542172c4d1084e 0x17bc2688aaf0c12) (w 0x197c0b489410d6a 0x5a65c987ef0d02 0x197c2ac82e50521 0x17bc109862885cb)) (q (w 0x1ad439d82e48d5f 0xa444f984d10c16 0x1aba148c6810cbe 0x2d9446142e587aa) (w 0x20dc464881b1182 0x2a4c3288b468e77 0x30cc5dc47e18cbe 0x2a4c04086510c6e))) (q (q (w 0x2a4e0da84d90cbe 0x2a4c3ff4b478b72 0x3840464b738f4e 0x18a2046c65f0892) (w 0x10461ff841107be 0x2dde33484c70521 0x19a40a882e5133d 0x14dc15242e58c12)) (q (w 0x13644148c750536 0x19a448d42a5884e 0x197c1528a9311b2 0x246e28d8a52854b) (w 0x1a8415287df13c6 0x2d1c05142a58bde 0x171c4e44b479636 0x182423d86650daa)))) (q (q (q (w 0x197c54688590a42 0x20a24e4c3ff09b2 0x2de646c87df1526 0x17b41528b471392) (w 0x242c5bc42a58d42 0x2dcc3f446a189b2 0x2d02152c6a1054a 0x138c69a46a185ca)) (q (w 0xe4c16e49c989a2 0x131c28d8a7c968f 0x2ee42f682210502 0x295c34087f90d6a) (w 0x131a110c66910b2 0x2bbc6684b73842e 0x25ac4f388f7046a 0x33c0148adb0dd2))) (q (q (w 0x33e040827d0c72 0x17e44a0869f1ba5 0x33244b585c70bb6 0x212c42981b50b0a) (w 0x1a84263469f901e 0x15640b487a30a4e 0x1fbc34f885514a6 0x1a0432f844d10a2)) (q (w 0xf9410b81508a4f 0x20544b58bdf0bf2 0xe7c067469f9036 0x2b4c6668c111992) (w 0x155c35e8093036a 0x33c3f4869e819f 0x3aa350c58517ae 0x2f7c5d384c707ca)))))) (q (q (q (q (q (w 0x230422682910a06 0x1a8444886690ffe 0x3ae29385850b8e 0x2502350c081103d) (w 0x109c2ed804905ca 0x99431b8ce90ade 0x207c40086a1036a 0x2e4c32f855d17ae)) (q (w 0x2dac593881a8d43 0x294c30186650d7a 0x1bba577c44d0d02 0x9a40148b5502de) (w 0x20bc13e863904ce 0x16e40da8ae10102 0x2bdc1628aef164f 0x294c2ac84f70552))) (q (q (w 0x149c07586810d42 0xb540c687da8d43 0x23043ff88cf144e 0x3ae29380eb0d42) (w 0x33452f42d59056 0xc9c16681d90496 0xf94251890b0bb6 0x140c0c38bdf0a72)) (q (w 0x149e34f80cd8b56 0x171c29380cd0fd1 0xb5407588370b0a 0xaa42ac883a819b) (w 0x20dc0668187058e 0x3ac41c82d501d6 0x23dc31c8080819b 0x33fc407884b01d7)))) (q (q (q (w 0x3a458a42d5889a 0x2be4293c98301c6 0x2b44585469f8302 0x5bc22a85db0212) (w 0x260c3298a4b0d62 0x1f342738aed01fe 0x197c04988550d3e 0x2b842268cff15ee)) (q (w 0x212c42f85b9036a 0x20216ac2d5101e 0x83e285837f041e 0x2b4c075839f05da) (w 0xef4461873b199a 0x1f844e488cd0342 0x231440d875b111e 0x214c06682d510da))) (q (q (w 0x176c41f862285ab 0x6d44b58cc90bf2 0x23da329c829113a 0x2b3234fc8150fd6) (w 0x2f7c4cd897115e2 0x6d466482b3030e 0x14042ab85ab0d3e 0x2c9c16642d385a6)) (q (w 0x194a39dc18d0d43 0x1a3c2c285c705a6 0xd1c59d85a685a7 0x33fc2298bdf0622) (w 0x292c4c48607089a 0x1f9c07f84e715da 0x22740da873b0cda 0x221c40587df11c6))))) (q (q (q (q (w 0xb4e169865f1052 0x174e2808afd0ba5 0xb540668d2305a5 0x1b0459382c485a7) (w 0x68446180eb12d6 0x21b440d888f119a 0xb4e16a80cd05a6 0x174e2808aff0ba5)) (q (w 0x21c4448881d11b2 0x33416a82d31182 0x14fa16ac82b05a7 0xb2a25cc3ed0972) (w 0x1d746dd4607849a 0xc6a3f5c4fb0ca7 0x20fe20f867911ee 0x203441685d31089))) (q (q (w 0x33606682d305aa 0xb5629e8b0d0fd5 0x33616980cd1061 0x20da2e9c0711585) (w 0x2f4a066c2d3019a 0xb4e222812d0852 0x6d448585db1685 0x156430185128fd7)) (q (w 0x14d41f288550b86 0x16e406787eb0946 0x32c56d882e819f 0x384525845502de) (w 0x345c29c84a31306 0x6d42dc865f0126 0x140c067885e8a27 0x33e066880f1056)))) (q (q (q (w 0xb4e23f8d5f05a5 0x3fc1698d5f0fa1 0x197c0c087cd09ce 0xd1428987ef02f6) (w 0x33c407882b0a02 0x33e4288853019a 0x140c15e872d0a71 0x197c2268291030e)) (q (w 0x20a433486810fd2 0x140c0c385128e5b 0x33c06683450e5a 0x287c3f68b768a27) (w 0x144c422871f089a 0x1be465b4513819e 0x33c69185128e5b 0x113433482908a27))) (q (q (w 0x144c16382a90ffe 0xa460678187019e 0x13ec166825915a9 0x14f468b8b0d0e5a) (w 0xd14049868f0a72 0x61c40e887111a2 0x144c14888d90a02 0x20da066c0cf019a)) (q (w 0xac430342918fc2 0x21b435088368a27 0x33406788c11036 0x139c0bf87d88c0f) (w 0x23043ad86070522 0x33606780cd1036 0x2482067c4a31409 0xa462af80930d1e))))))) (q (q (q (q (q (q (w 0x181e14884a31929 0x25040998169163d 0x1f9a0b4c5e70cbe 0xa4427381690302) (w 0x29120b4c82b0c0e 0x21544258a37168a 0x197c046813305fe 0x194432385e712f2)) (q (w 0x19c436382a9129a 0x20ac0b48501177e 0x181e0c087cc8523 0xa44251853909ce) (w 0x203c47581690a02 0x71c4d94169819a 0x291451b82a9020e 0x27f440f88150d8e))) (q (q (w 0x2f5c338844d123e 0x23dc0ed8b208523 0x92c06241db946e 0xd4c67f81da8d43) (w 0x1134471889d0632 0xbfc5eb82911a46 0x1a3c099808d05c2 0x1bec2af865f0126)) (q (w 0x2364a68bbf0ca2 0x2efa0edc6fb1089 0x1c7c04681db12b2 0x2722046c0cd02d2) (w 0x197c37d894105ca 0x2343fe80cd0bce 0x76e12f820482d3 0x5a44668a1b10a1)))) (q (q (q (w 0x3345df8671011a 0x1f6435f8850819b 0x233406684e70523 0xdc2046c08d02d2) (w 0x346a066c47f010a 0x11fc2204169882e 0x20fc1fa475b85fe 0x35a4586876d0eba)) (q (w 0x964163853d1a2e 0x1f8628082cd04a6 0x20a23f5c47f1869 0x20fe297808d0db6) (w 0x35a40dc8a1d0ad5 0xb34163822b090e 0x35a412b8ad48ad7 0x15ac16682c70b6e))) (q (q (w 0x14f4586875d101a 0x140427d8aff1a2e 0x2084408868f107e 0x15ae407818d103a) (w 0x14e429e8b0d0e59 0x24c3478d170e5b 0x27f441488211022 0x1134297808d0db6)) (q (w 0x15ae2b5880f030e 0x14f458685270ec1 0x149e27d85011a2e 0x20fe54481091629) (w 0x211c2b585271055 0x215c3478b0110a6 0xbca293c52f011a 0x20ac4c1882f01d2))))) (q (q (q (q (w 0x15ac2dc80930a4e 0x14f458687610e9a 0x345c423885709f6 0x214c3478b010a02) (w 0xbce0c0852f011a 0xd1c293c82f1055 0xb8429348eb90a6 0x24c47589330886)) (q (w 0x1f3407f84e710a6 0x2c3465b841f1322 0x24c68b85390a7a 0x2c042808857108e) (w 0x214c2b585b90d1e 0x149e297808d05e6 0x25c2264cd1d0991 0x2bec26448eb82c2))) (q (q (w 0xfb41a68dac923f 0x3524475891f0a6a 0x41c169884b11ee 0x292c0b7899108aa) (w 0x149c0bd882b036a 0xbcc3e684e701fe 0x1fbc423865f0126 0x1a3c580850110ae)) (q (w 0x234429856b0b72 0x5a416941078a5e 0x9f20b4c47f088a 0x284c41742d3828a) (w 0x14f2179c1b50102 0x14045804527961a 0x1439d884491d7 0xb5657f82d48e77)))) (q (q (q (w 0x247e0c68d1715fa 0x14bc04686db0e75 0x15ac0838005123e 0x1a3c2648a088e77) (w 0x1cec00281070126 0xd1c4178844923f 0x64c597434797be 0x22740b4892182f6)) (q (w 0x202c27380ff068e 0x1b6c2dc865f0fce 0x247c37c841f08a6 0x15ac083852f011a) (w 0x2bf447643478e76 0x247e0c38d168df3 0x1b6c37c8107068e 0x5a21a3c52f011a))) (q (q (w 0xfac44e87c50326 0x139c07f8bdf07ce 0x5a632f87e71016 0x1b6c0b481870a4d) (w 0xd1c39d852f011a 0x1b6c67f4169820e 0x5a4297808d089a 0x63428082d482d3)) (q (w 0xd1e0c687e085ab 0x21c446881070ad6 0x14bc04686db11b2 0x1a3c396456b82d2) (w 0x21c446881070126 0x23436d88d90a02 0x61c0b4856b0a5e 0x1404293456b820e)))))) (q (q (q (q (q (w 0x140448f856a8e5b 0x14bc04686db11b2 0x1d92083c169020e 0x18e421086e91632) (w 0x23dc52281cb0096 0x184c351404b946e 0x179c2df855b0266 0x357c60e844082d3)) (q (w 0x212c49982ff0b8a 0x20ac0b488550096 0x211c083865f0126 0x1a3c580850110ae) (w 0x13ec3b0852f011a 0x149c42b8847101e 0x14f41f285390946 0x2343478b010a02))) (q (q (w 0x24cc2b2456b8a5e 0x97c2f046a39096 0x16fc38b8627043a 0xfc447b87ad10aa) (w 0x107c68785f90d46 0x15ac3e68cb701fe 0x41c2f3865f0126 0x149c42b87ef108e)) (q (w 0x14f41f285390946 0x2343478b010a02 0x57c361425f8a5e 0x149e318890102bf) (w 0x114c22a804d12a9 0x115607f8442809b 0x1a3c12f88eb1a2d 0x215212fc52f011a)))) (q (q (q (w 0x197c2f3884b1906 0x16a42b5c5b30b7a 0x97e083880f04be 0x14d40a282791055) (w 0x12c41545e18c72 0x1d743b087950a4e 0x107c2f083ed07ce 0x12e5808857000a)) (q (w 0x178629a82d31055 0xd340f181c70b05 0x16fc38b81ad0bc2 0x12c22988f710aa) (w 0x113c49b404b9602 0xd5c673806f0632 0x240431886c3046e 0xd3620b844905c2))) (q (q (w 0x1e5429381611489 0x34f41a683ed0eba 0x107c480844905c2 0x167a1a6c005082e) (w 0x2c0433681690c36 0x21542ad85bf0d1e 0xd3422988f70622 0x12c3e684e701fe)) (q (w 0x197c3478b010bce 0x97c083852f011a 0x1a3c4758857101e 0x2812025c52f011a) (w 0x3fc41587cd05a6 0xbfc6ee8565035a 0x2c04280884b1266 0x14bc04680930d1e))))) (q (q (q (q (w 0x12e025825f020e 0xbfc23f84e708a9 0x203a0b4c89d0fce 0x41c02585a90ad6) (w 0x163c0e584228097 0x23dc18c8a370c6a 0x36346a986c884bf 0xd36414869f0566)) (q (w 0x238c6cd81ad0e2d 0xd3416a825f00de 0x1cac3ca883f0002 0x1be42f3875d0ec2) (w 0x128c25483e70df6 0x142818a0917be 0x12c083865f0972 0x13e4254853884bf))) (q (q (w 0x112636d889c869b 0xb5644a8d1705aa 0x205416a85010891 0x14297808d04be) (w 0x171460e425f8096 0x14e42518d5f0eb6 0x9f442242d585fe 0x1594224c1ad01c2)) (q (w 0x1b6c23f82ff1bba 0x197c12f82d50a02 0x97e083852f011a 0x113e29786db0119) (w 0x16fc0ab80971285 0x238c09980ff0326 0x286c3f3880b0f8a 0x122447b85e70cbe)))) (q (q (q (w 0xfc41f38cb7083e 0x1408380930d1e 0x128c37c8d1704be 0x122629e804b0a72) (w 0x122440a87e102d1 0x97c00281070df2 0x113e281804b089e 0xb5428086db02d1)) (q (w 0x197c12f844f068a 0x61c083852f011a 0xbfc6ae425f8096 0x1b6c5968828889f) (w 0x1226025852f011a 0x1444a83471139 0x197c16a43478b7a 0xd1c3e942d5820e))) (q (q (w 0x23436d804b05aa 0x97c24485bd0a5e 0x1f7464187d285ab 0x16cc2de82d5031a) (w 0x16a4025865f0912 0xb5608385e704be 0x197c09989591871 0x1b6c02588290bce)) (q (w 0x113c5eb852f011a 0x97c16a84e701fe 0x19c418d4347820e 0x4cc6c38c39040e) (w 0x16a4025865f0e5a 0x2f5c2ad85850bce 0x5a427380ff089e 0x1b6c12f83470b7a)))))))) (q (q (q (q (q (q (w 0xb540a1852f011a 0x12e0258187020e 0x16f42ad8c591139 0x1b6c2f389fd1442) (w 0x12c28085a90cbe 0x234226810704be 0xadc364404b8a5e 0x23b42ac88da820f)) (q (w 0x11041708bea8267 0x17344b588da82d3 0x1d0c11a8ba284bf 0x97c4b589e705ab) (w 0xd4401182f684bf 0x1d346a8431b86aa 0x128c3d743478636 0x122636d85e70df6))) (q (q (w 0xea61d683a90af1 0xeb647185b11139 0x149e41d85b11061 0x20ac4078a9310a5) (w 0xbb4288820e8ad7 0x2314436888f01d6 0x6d4193839f15a6 0x11fc22a40eb90f6)) (q (w 0x3ac1a282f2841f 0x21ec5698327073e 0x3ae0258093036a 0x286c28a863111ed) (w 0x7a40df888f08ab 0x15922c1c04b011a 0x6b413e80e11256 0x160c1a282ff1bba)))) (q (q (q (w 0x24c41b80eb1182 0x12c04681bf1036 0x3ae02588c313fe 0x6fe2f381230895) (w 0x136423e8b350ad6 0x112e5eb80eb0dc2 0x2cb441482a51651 0x1b8426c865f101a)) (q (w 0x159659a82a5832a 0x28343d58a930f75 0x6640bd85650b07 0x2cd40df8565966a) (w 0x112c37084d908fa 0x15aa0dfc0eb17ae 0x2632225c0eb13c6 0x17862f382ff0b8a))) (q (q (w 0x6fc23d840f0896 0x112e22680eb0dc2 0x136437082a51971 0x5ec0cc8582854b) (w 0x13643708cb9054a 0x103c2f089e30896 0x3ac37081bf08f6 0x59c52240eb889a)) (q (w 0x6fe16682c502c2 0x3072152c1990a95 0x15c145444b8202 0x17863178ce28b07) (w 0x167c2d08063067d 0x12c519808c8d3f 0x23435e81a0811b 0x15ac025c0eb0096))))) (q (q (q (q (w 0x2342b2804a811b 0x159615882c4811b 0x29c22b5ca070119 0x218c07c812105b6) (w 0x1e9c3708cb91092 0x15ac26c8d5f08f6 0x236075804b011a 0x67a065c0cb1615)) (q (w 0x136404680eb0cbe 0x128c4f8404b8096 0x22c036802c811b 0x3ae0dd82ed01d2) (w 0x2ada090c1151269 0x4ce2e885cb0266 0x22520cfc28306f9 0x180c3bc88210b7a))) (q (q (w 0x67c5ab88d08ad7 0x236c2e785cb0266 0x4ce41e882111da 0x236c47288d10ad6) (w 0x20820cfc8b711da 0x4cc0cf88e50b72 0x67e5b288d08267 0x2b8a2b5c5b30b1d)) (q (w 0x2efc0cf46a398be 0x13dc0c385390946 0x23a434086db0d46 0xc4461288c50d2a) (w 0x20f442b85b30b1e 0x17442e5882111ca 0x23b409985cf0b9a 0x63c5064133916e)))) (q (q (q (w 0x215c15986c4833f 0x4ce09985cd0ba2 0x118a2e7c60514e9 0x2e1416c45d18c86) (w 0x1cee4c784388d47 0xe0420386110439 0x28a4145477983e6 0x375c2578b0a8f5f)) (q (w 0x1ba600286e90ec2 0x112e221844b0881 0x226a3eec1150515 0x232c45688d710ee) (w 0x2e841e08b6c8fc3 0xa6c0a5813c8fdf 0x103c3d140db81b6 0x1e8e26689248297))) (q (q (w 0x16b617485ad15e9 0xd02431c63d08cd 0x36c09e8465002a 0x18f464b40db8536) (w 0x327206dc0db0d6a 0x36c335813d822a 0x15340ca842b12e6 0x1e8c26686830716)) (q (w 0x21c60768a9481b7 0x1f5c45982e9106a 0x65437b80db111a 0x24c266854d0d06) (w 0x29fc45740db8f46 0x1e8e31e86bf1846 0x1e8c11086bf115d 0x6540a587d5109a)))))) (q (q (q (q (w 0x13342a4854d0d06 0x11f442640db81b6 0x6540d1414b81b6 0xaf42c687a30faa) (w 0x11f43fc8669152e 0x68422a88a48347 0x52c0d1852f115e 0x11f423b892b113e)) (q (w 0x36c266852f0d06 0x6a40d5865a8297 0x886031828a8347 0xaf641980931069) (w 0x1e8e02580930f01 0x2bd2475c32b08c5 0x231c362490185d2 0x147423a88ea923f))) (q (q (w 0x11d428e8bb291d7 0xb642c48d08924b 0x6400e80130092 0x19bc4be493588ea) (w 0x2d640498280926f 0x25363338cd49287 0x25561e980190681 0x30f24acc40902e5)) (q (w 0x18f448b49738a3a 0x25e628c80da922f 0xc3a2e8c63d0ba1 0x2a6a187c36f0b8a) (w 0x255c358497d8c8e 0x14aa4abc97d122e 0x126e23284690936 0x183630683370f9d)))) (q (q (q (w 0x1b7c5678b5b0da9 0x199c28f892e931b 0x1eac0428830925f 0x2b3c031837c931f) (w 0x26ce26b844080c7 0x19443388bb508cd 0x196462249c98c8e 0x45c06f49f18c8a)) (q (w 0x152a4fec42d04e2 0xb1425181dd19ba 0x1b143c949ff8d2e 0x213a509c5f90c06) (w 0x26a42be4a1b8006 0x9f413c81ad0c66 0x289e1158952943b 0x28ce049804b1141))) (w 0x38432a833904f9 0x128c2ed844f0eb6 0xbfc33086970d2a 0x1497))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,67),(4,1135026966690889852),(5,139103322054813),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(26,9408965508355497230498),(30,8523849836),(33,609136625549358436973267959942),(34,1324114368627269641),(36,1035947774888738918),(37,139102516093015),(38,2150187986168168849249794175631432),(45,4058752127208505663561),(47,50583374045252),(49,140203236565127),(50,609136323133350497794323972231),(57,3837341644433029382212),(58,8389492787),(59,9371648620262064889941),(64,55528894382121),(70,122610378350624),(71,586853704731496090487578239174),(72,68726725189661),(73,16979255381),(77,544759511306622050728527675525),(78,108313439240333),(81,119860593524776),(83,76473007712841929865994260),(87,633902378470293668717298966690),(88,35737148137504),(89,1148555359436914878),(90,123151678365748),(92,262470492369517729969126883367),(93,8301940144665397461127),(94,262470492295739760873408970758),(95,68725651382341),(101,3099179117818564100100),(102,8560248631284561641617),(103,121502545199133),(106,10805567553),(109,9445872500154973249752),(117,3726571094801131905029),(121,14315051718961883398148),(129,8117540287063193264261),(130,116558702747783),(131,69826371108911),(143,9408974512256620175567),(144,127008023134409),(151,262466865186185465618499870747),(152,1153045214564786336),(153,876630),(156,454910296507981865),(157,9039904516195933970589),(158,1108007568822436055),(164,1351821),(165,9445872500154973249620),(168,9445881522748464136354),(172,990861195576377396),(175,110621398517228527652814911),(180,22290353345307467845843425777796589076138693328962),(182,8781713156154913759408),(183,3837314625581896466439),(185,119860593524788),(190,68010047270111171421732997),(197,436899746758762513),(200,69827377356839),(206,15089819494550180372486),(207,53330676359185),(208,1144053409075953751),(209,1126035163149123747),(219,47834259333127),(222,10773348923201055662084),(223,463918595274448944),(224,11544076420),(225,15302172813),(226,15302172804),(228,35737349365777),(231,1324083581899038726),(232,88859885128367218314510359),(235,126455515504774),(237,837766849014022289),(244,141304223498304),(246,149741855825782718108185127149784916967428),(247,9076843046387410583687),(248,1769972931565568044),(252,436884902143926289),(254,12685009052),(255,116004651442196),(257,53332622876701),(258,102266259734690),(263,990909029500354717),(267,1153052362061512877),(270,1071984268623061157),(272,9076694405056497369223),(274,76471494859125663271723153),(275,1139514620446482479),(278,141304223498292),(281,633902378433319108630298624204),(284,1837528578062385196),(285,1153061709118496958),(290,13825794191),(295,68725651185700),(296,3837386693624248025165),(302,4612176966318283071541),(303,38217860717472568246997265673957744706),(309,9335065933273747816608),(310,1751951388109856789),(319,40878426359450087458638502489129926804),(320,981901280825409620),(324,1148544913472413897),(326,454910295165706269),(327,1134990129024237692),(328,123155772334176),(329,77380587570808034231074973),(332,42540468506037651948772026893160915100),(336,1139514621251829917),(338,8302034753247350751377),(348,1639370194458026028),(350,139102583947316),(359,69823657410009289765077124),(361,418863904819781661),(362,311994441502525245713119985703),(363,1099008066954502340),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(370,9445881522746383900834),(373,59926940893229),(377,257522056647699684106539704326),(378,9335097462319832662148),(379,11953940565911115702276),(389,954875284611965060),(390,1026932878649892996),(391,4381525423837087609684344062410884),(393,17614360247763850483992877236247306267),(397,802216581217963559589350285382),(400,454910297112125460),(401,1139532215585316928),(402,12027664488512367419431),(403,486445391383175204),(404,12027736550504854511622),(407,65289669037080275546341511),(412,9003074083391570214949),(413,66498890031568349148127273),(415,963883583378350214),(416,1035941177416278150),(417,1035945575865442438),(419,1182081069604079713180101155827970467391127618),(421,1139518464710180916),(422,436899197472735261),(428,954878033323925636),(429,3959857188),(437,1026886689295245332),(442,8080475631340185878675),(444,13429792690595730858028),(445,633902378470230605124483653782),(446,140203236565158),(447,15053020595190753755202),(449,923326993851793540),(451,572024229798355023),(452,932334193106534532),(454,53332018634781),(455,986377388634980484),(456,468430992672546863),(457,119860593524899),(464,463924093772251209),(466,3837314620635906121735),(468,9003056068993060839629),(470,9371981927318366920809),(485,9445746397716005118112),(487,38387453479846891496267846),(488,1031445275377049801),(505,2150158270771006118245676999884844),(520,633901773380081959710890524832),(529,1648386740299874350),(537,4501446957881608257557),(545,990910679573102740),(548,139649050910846),(549,73753035317187856333185220),(551,1031445275242733716),(552,77078356129417375983075356),(554,572013783363952705),(562,999917878962077846),(565,1013428127551529110),(579,4575283464424686755886),(580,77078356097894921062064160),(581,1008892638194090080),(582,302090316577803481804960055340),(583,77380587552798587014054061),(584,77380550686333686760734924),(589,628947897159993720095716720790),(592,1108012517094449353),(604,436891499951816733),(607,69827176177711),(610,2150173130585465956269840052797468),(611,140200551743650),(612,2515281262251981731506388558430236),(631,1135030266232471708),(634,1148541615004549172),(637,572010485097168925),(646,123705863176220),(649,571992889958408224),(659,1035937873579024436),(660,981899631423725620),(662,1148555359436939486),(665,47834460635158),(667,1148557005885292701),(684,140204712976574),(686,15436906723),(688,1013431426018943096),(690,69823350833199),(692,609136625549358389136928161857),(693,4464607518428148318249),(697,9408852910118408527992),(698,4949484888639168088682494141178004),(702,1062977070777794724),(705,9076653866060902113415),(707,4095650118955552137298),(708,65894390187793823386845316),(709,1031448024156020871),(710,633901773896676362166604251298),(716,1076488417469587590),(722,1148544912062988454),(726,486445391383535689),(740,563005484866117705),(743,9076843046387611984070),(744,1103503968993730758),(745,3837251565841264443409),(746,69827377766485),(747,572013783632502857),(748,119989023840511190087385094),(752,4538394495273078022217),(753,1639370194458083372),(754,1639378441399271468),(762,1148545463832322223),(763,1135037413527748780),(767,1648378493358686254),(768,9408852905719019782279),(771,85768417050657),(774,9408884439714182652111),(775,29140413947945),(776,1144045712428351662),(777,9003074085041039229105),(779,436899746289295377),(782,9445881522746249461917),(784,32947139744644019507281964),(806,1153061709118554334),(809,2150158270771006118245676664299552),(830,981897982156251301),(831,628933389016735290321900470288),(836,1148555905367113890),(837,9076897086833690337467),(838,1144052860663316666),(844,123705862881296),(847,609138438975003871660595593416),(848,7674566190327676338225),(849,4706053881015717925533906032017542),(850,2576128490155799620174094575067180),(853,8486042757544563851337),(854,2150158270771006118239079124811820),(855,9445872507300859060397),(859,1153060608667254972),(861,9408812373322977894598),(863,8523358237),(874,1153061708313116862),(875,139648111247486),(881,1751936540138848260),(882,436900846605959197),(883,9445746396616224669841),(884,2535563671855190644012429787316228),(885,414377898519330836),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(889,3984965149814021595204),(890,9335065932173967360145),(891,1139548160047980764),(892,17046528094),(893,140204712960220),(894,468400752277233669),(895,8560262140434176311432),(896,89618654216292),(897,172884213794315999365151217887529065201710),(898,1013431426018943123),(900,125907840344228),(901,1026935627428962436),(902,3318037),(903,1148541615004549240),(905,3318043),(906,1139534415615606836),(907,1099008066954502308),(908,382835107867820037),(909,65289669037080275546398856),(910,3252517),(911,121502545141825),(912,108307600023572),(913,3350821),(914,1139536614907257008),(915,1139534415615606904),(916,3252519),(918,572010484829118496),(919,1139541010336301218),(920,5192928284428645743152508610248866),(921,1783483730447679532),(922,1819512527466643500),(923,1842030525603495980),(925,50583239565332),(927,3350833),(928,14352044320389790793794),(929,14499618272979467206722),(930,14794766178158820032578),(931,9371648620261259255829),(932,8560257638483816398993),(933,3837359656632179826705),(934,3252549),(935,3318085),(937,3837251556495415623687),(939,3252551),(940,38387269052944049075036225),(941,9003042553245503996105),(942,14942340130748496445506),(943,80273342496808),(944,14610298737421724516418),(945,9445881522749001294014),(946,32038969428721474560229382),(947,108313439338637),(948,1148557009107083426),(950,3318097),(951,12684927108),(952,1040455223679312073),(953,7181320242),(954,8523595835),(955,1148538315932745878),(956,76775349870719781553152165),(957,1026900988382969956),(958,14899929301),(959,900800198816596040),(960,954843394345042004),(961,80273342496832),(963,1134987379439861884),(969,1143994578694602878),(972,963850593599782998),(973,1035908187637710950),(974,1008886589873487968),(975,80273342496820),(976,657604719426961424),(977,9334710100518767632471),(979,139099160649833),(983,9372053972820931428502),(984,3984965149811403989012),(991,3726625148993387438100),(999,9408911461862038323398),(1000,10134519872),(1006,1108003718585270438),(1007,1144039658134380649),(1008,76167344708611022822998088),(1013,1031441426750709908),(1015,3837386685927398170694),(1016,125352446599220),(1018,69218973125751843936706610),(1026,3800484189480675614761),(1033,468429891147571236),(1041,414377899861377029),(1047,468429891147571241),(1055,14647138180724012105732),(1060,127008694149255),(1068,1148557009711014095),(1072,1040449725718405270),(1073,9039904513996642467990),(1075,1026930674324283433),(1077,262463237560086321246666539012),(1079,262463237560086321248075939846),(1080,46733808017437),(1081,8449581680390435315848),(1082,9224471042172615540923),(1083,1031448024021803144),(1084,13221855397),(1085,463926291520200745),(1086,119860593524856),(1088,80273342496888),(1089,139104663568484),(1090,125909182521477),(1092,108312768209028),(1099,3837377677628094717993),(1108,3837377677628765970468),(1116,981897982156275784),(1123,554003234286264358),(1129,2150098845719447346883892655210500),(1134,29140078370836),(1139,77380587539269637263237140),(1141,9076811512392852299977),(1143,140202833797265),(1147,463922444504809545),(1148,463924093772251215),(1149,69827377741886),(1150,127558852821167),(1151,68726255427661),(1152,3984965150914137202761),(1153,10134519928),(1154,1153061708313116883),(1155,9445804950009323200717),(1156,66498963579883003948712076),(1157,9445881522748330311893),(1158,1918587496001439842308),(1159,9408839395470833500310),(1160,8523849820),(1161,130300450209844),(1162,1067469668241670228),(1163,1153060609405583580),(1164,495453140528439366),(1165,9445881521098727366875),(1166,119302649348148),(1167,4685968447862754230310),(1168,9371671155304577900585),(1169,13540387581146570522690),(1170,9445746393866841956512),(1171,119303454752808),(1172,262473514794756239832910438404),(1173,119303454752840),(1174,119303454769224),(1175,1148557008301646014),(1176,9335151505515361149124),(1177,119302649348160),(1178,557138912068617926376649146470),(1179,118761685926086),(1180,7933005284632488460420),(1181,1139528917520589001),(1182,1139534415615606848),(1183,76473561146694288360972489),(1184,9445881522748867313852),(1185,9335034403677772824780),(1186,9335097462319832735908),(1187,8117540287063462060180),(1188,1153045214430568608),(1189,139646030585921),(1190,9408979019154581078231),(1191,139104663568468),(1192,139104663273524),(1193,262470492037476332793191841836),(1194,8486484173537817460935),(1195,633901773380059439514267467926),(1196,1013429776953229364),(1197,81919253839900),(1198,70125667499474967975755911),(1199,1153060606586618013),(1200,119305065381960),(1201,7969952819276588228755),(1202,1139540463600836772),(1203,1035953269560516713),(1204,88521222914112),(1205,495452590638293065),(1206,47834460618772),(1207,8302007697010540576904),(1208,69825498669118),(1209,77379554463065167384281233),(1210,77380587521269540660576461),(1211,46733808001044),(1212,9445872500154771898583),(1213,9224371956933029240979),(1214,1130522268155822230),(1215,8560320698775009566884),(1216,68727664812061),(1217,55528894308372),(1218,74357940935342691024781490),(1219,7969952819276588228756),(1220,77380587606836831250038941),(1221,8389361715),(1222,5172603778213791504075572200849542),(1223,75321378766864),(1224,572010484829143110),(1225,53332153090118),(1226,53332622934081),(1227,274854729019115366590001463342),(1228,69823350833184),(1229,69825498456112),(1230,97315302678593),(1231,9445881522749001547998),(1232,262472305868950137102397882384),(1233,2150190453584585897409895756611588),(1234,9002970490152766119957),(1235,69827377741889),(1236,15905824890),(1237,77380587633871627314897093),(1238,554002134774620196),(1239,454914145604223049),(1240,4362469393),(1241,73752777004220180550230212),(1242,936835043887792261),(1243,1013429776953188485),(1244,127558852305022),(1245,69825498578976),(1246,9224480056518695862459),(1247,7969714098256210960517),(1248,3837377660034230853670),(1249,122604070346817),(1250,42041825443638678169279933591151755396),(1251,1139532216055480360),(1252,9261238420729274294334),(1253,3726571103049080004649),(1254,8412616064271777267732),(1255,1144000075715485717),(1256,8117540287062857785477),(1257,69825498677280),(1258,1026930671908069428),(1259,238717721037144073),(1260,563017029335531597),(1261,8254824468),(1262,563009334029361220),(1263,8389361747),(1264,68725651447876),(1265,126459139006569),(1266,382843355278901268),(1267,463926292795432998),(1268,108307600261140),(1269,69825297104947),(1270,436895898602676292),(1271,3959857172),(1272,972894631259168916),(1273,9445881522749001547966),(1274,62870636653085369849487502),(1275,68725651185684),(1276,69827377766429),(1277,7674624745369370738828),(1278,118207835963539),(1279,20554842451713411301617848435424016577606195683367),(1280,1139529467276443805),(1281,46732801359901),(1282,53332622934045),(1283,125357748330601),(1284,53332488675393),(1285,138551150084251),(1286,35736879628305),(1287,67626274054214),(1288,11073396756),(1289,72241840775335368736063550),(1290,68010194893611054185111712),(1291,9002984003701568995476),(1292,69827176415297),(1293,963836847690784832),(1294,8560320682276428357652),(1295,9445881522747256512685),(1296,1144040757646008425),(1297,562997787881807901),(1298,9445881510651621875888),(1299,2150158270771006118244577152737324),(1300,17047216301),(1301,9076811514592278274246),(1302,118761685827731),(1303,118207634505848),(1304,73752924596188818204934349),(1305,1139533859148005463),(1306,314470321470415540720478142508),(1307,3837386689776091471910),(1308,8560302678878136598664),(1309,1071984270167023791),(1310,77380587521266241387438240),(1311,727940178934488086356751859717),(1312,9445746397715736682656),(1313,9445746394417134690464),(1314,463922444504735766),(1315,8707854109071897624645),(1316,9076811516241478590614),(1317,8449568162988912754741),(1318,9076843046387409870919),(1319,1035937873579024425),(1320,1153060609606852796),(1321,1153061709118496990),(1322,8781690634858913120422),(1323,9335065932723455115348),(1324,9408852906269715513494),(1325,1040457422433992870),(1326,1139537714687516892),(1328,9408852906269715611798),(1329,1139536614974324900),(1330,141302344679488),(1331,69827377668125),(1332,8301827554674377588872),(1333,544992186539229222),(1334,68725987065885),(1335,69827377684545),(1336,8523409190730717511816),(1337,1139534415213011092),(1339,73752444949314401467441285),(1340,69827377872958),(1341,8523358240),(1342,77380661402821425928437922),(1344,9261364533069014925476),(1345,1040457422299799716),(1346,17282012711237326575327518455906025508),(1347,1035937871297044532),(1349,14942340133497879494722),(1350,1148541614803321039),(1351,10134519848),(1352,10134519860),(1354,46733808017428),(1355,9445881522749001416894),(1356,752191854459879465),(1358,53332421550112),(1359,53332421550148),(1360,572010485097603104),(1361,1139532216055480440),(1362,9445881522747390746814),(1363,9408843898520101027960),(1364,860289795288826018),(1365,69826371133502),(1366,9408812373322977894601),(1367,119860593524800),(1368,1144034165945630846),(1369,2515276312909971341079932716826660),(1370,292763115857379348),(1372,2064491),(1373,1103499020117516429),(1374,8389484636),(1375,8389361723),(1376,69827176046639),(1378,69825296998447),(1379,91883048187080092137390096),(1380,17614238548355979832402798062946484240),(1381,37480722203628425615786028),(1382,37480722203630075017445425),(1383,140203236565190),(1385,4464575992130506661895),(1386,262470492148165809933201719312),(1387,1040453574143418569),(1388,1031444175731146949),(1390,9076798001594171465878),(1391,1148557009711120606),(1393,1148557008100319422),(1394,468429892288651341),(1395,37782953708079925550268453),(1396,887266307975061545),(1397,468430992873758767),(1400,3837386691975785865248),(1401,9445881511203122577584),(1402,486445941273698372),(1403,6308945987),(1407,69825297129531),(1408,141295700901952),(1409,1139532216055480372),(1410,564563529583925776382690467982),(1411,1148544913740849353),(1412,9003002018100078477460),(1413,3099179116718851145732),(1415,563007134804353069),(1416,69823350923296),(1417,108312969494662),(1419,4362559520),(1421,1026940575633997924),(1422,68725651152941),(1425,4362461201),(1426,4021858607171692167176),(1427,299612018094038038050802901033),(1428,1148557009576755388),(1429,972895731106521223),(1431,9371594577064388534304),(1432,68725181653069),(1433,9408947493956987895931),(1434,139103322153120),(1435,9445804952206936744081),(1436,69826370871355),(1438,5111771402567281864138860839272596),(1439,17614238560735380151456110419145769004),(1440,9445881522748866920621),(1443,65894242622850078675615876),(1444,1035953266741813289),(1445,269902968788186869195566759980),(1446,33551602663459632861003820),(1447,1153049061915754605),(1448,563003286044188704),(1449,8389353557),(1450,14905446628855839596585),(1452,981902380337037398),(1454,436900846203641888),(1455,9408879931166014644374),(1456,9408947493957323702462),(1457,21103644601263457654040081686669410348),(1459,69826371108929),(1460,68725986992196),(1463,113261375807631),(1464,119860794826872),(1465,77380661366798127675728034),(1466,121502545199136),(1469,77078245480477032680317118),(1470,563003286043754525),(1471,1139534415213011140),(1472,8523395679932774949014),(1473,126457193283751),(1474,8560262142083443769477),(1475,999917878962102407),(1477,68726725271643),(1478,69827377872990),(1480,66498484090639526938181777),(1481,1153061709319676109),(1482,3837359659931050475552),(1483,31435871794158843363450912),(1484,4612154448320548937801),(1486,53331616145440),(1487,32946918275626545650696196),(1488,468430992672694351),(1490,1148538315999994054),(1491,53332622778385),(1492,9408947490108965724358),(1493,5172623582532897679568863211782182),(1494,123709958054086),(1495,515044718053547161499015979150),(1496,436900846606229533),(1499,8389492795),(1501,122601385640006),(1503,1153060609606852828),(1504,1153060608197492955),(1505,9408852909568586088608),(1506,3837377677628094857224),(1507,108307734503444),(1508,4990042282926429514369593045598345),(1509,1044961021390258340),(1510,9445777926760882086064),(1511,1108007568621101266),(1512,1153060607593250989),(1513,7785431311700773118084),(1514,1035950523265114246),(1515,126457259958377),(1517,53332488675408),(1518,86321663098920),(1519,53332153073729),(1521,9076770979996407218326),(1522,1153052362329686097),(1523,37480722203628425615786021),(1524,20605244974835051226356791550004461634),(1526,9445795942809799827632),(1527,972895731307823239),(1528,563003285842878496),(1529,563000535318634528),(1531,9445881507353758081184),(1532,9003002018649834406021),(1533,8449631216137508806790),(1534,68725986992195),(1535,9003056068993060733060),(1537,563000534513369133),(1538,9445746397716005183689),(1540,9408852909568585629841),(1541,8302034753247350694048),(1543,9408884439714182586569),(1545,1144037465621381325),(1546,16912982191),(1547,8302025743298712903840),(1548,121501739794500),(1550,1044961021792911492),(1551,14832099453),(1552,1153061707440578750),(1553,4362584093),(1554,140202833797318),(1555,3837377684775725768740),(1557,8523368657784919343254),(1558,3837386691974174941191),(1559,1139536614907412668),(1560,69218973125754595333800061),(1562,8449581680390569533588),(1563,70126220946839223790018693),(1565,9335065929974743187604),(1567,9076770979996205965462),(1568,1144037465621479623),(1569,1139548709065031835),(1570,9002984002601856114836),(1571,292768063391268881),(1572,1076417492459208774),(1573,8302007727800557535380),(1574,9076798002144061571207),(1575,999917878962151559),(1576,53330676531248),(1578,9076770979996205637767),(1579,9445746396616225038496),(1581,139102651064477),(1582,1130525566757953671),(1583,12818587713),(1585,77380661308244735987212496),(1586,9003002018649833898131),(1587,9445804952206936891567),(1588,1013428677844263047),(1589,125908377215123),(1591,1148544913942175945),(1592,1031442526463664276),(1593,127008023060627),(1595,7969930299079227113605),(1596,9076798003793396162695),(1597,4021858626415561875526),(1598,544996034964398118),(1600,7563957791726800871560),(1602,122602056712224),(1603,1031442526463713481),(1604,1062977070777794597),(1605,53330676416541),(1606,53330676531229),(1607,65289927291497307614773383),(1608,1107983376009314367),(1612,6510092350),(1613,609120302061871577360593395720),(1614,9076798003793396162710),(1615,69823350833169),(1617,968378385436033174),(1618,572025879535558743),(1619,563003285574426644),(1623,311994441502525245713119985710),(1625,9445746396616225054880),(1628,9445746396616023679136),(1629,68727664812117),(1630,954875284611965093),(1631,4362469423),(1632,1153045214564909201),(1634,69219305180665321144688788),(1635,1108004270019068111),(1636,544994935452770340),(1637,123314344747336099095494722),(1638,4464575992129231691817),(1639,4464566976134219472937),(1641,454892702778163205),(1644,1139532208202579996),(1647,995412079304810661),(1648,572025878461669447),(1649,4058752127208774099017),(1651,40545916528959928319303275651009159238),(1653,9445746397716005167305),(1655,8523368650087532626056),(1656,1144032512986611838),(1658,463918595878494230),(1660,572025877991931983),(1663,139652338819167),(1665,85771571437601),(1666,9408852905719624155286),(1667,9445746397714998100125),(1668,8523409190730717511876),(1669,8191327264454791561351),(1674,4464566973385440542788),(1675,53332622811168),(1676,119311306784854),(1679,1144037465621504206),(1680,1031448573777617060),(1681,8523620417),(1682,262463237744553761983627837444),(1685,144294679032498808326202026140991415001134),(1687,1026938368556441637),(1689,1031448023216472260),(1690,1008926177124515936),(1691,9445872507302469804233),(1695,563003286044024861),(1696,122060287959187),(1697,9445872504003733618864),(1699,8744747577974843482260),(1700,572004986935435337),(1702,7933005263191206428817),(1705,1648378493358686257),(1706,68725181423645),(1709,563003286044188737),(1711,120960574890117),(1713,436895898468458528),(1714,66498963746517840032841861),(1715,122604070346814),(1718,3837377660034230853640),(1721,2576175541549621358745259415650348),(1722,69825498677328),(1723,563017029469773901),(1725,2150190453584401461496005454520324),(1726,69827377856604),(1728,1071984270166999206),(1729,1071983720075411622),(1730,8117540287059636330629),(1731,9003074085041039229100),(1734,69823350833181),(1735,8254824484),(1736,11879309377),(1737,35738288988177),(1738,9408911464061128679632),(1740,534850247008262334054359171206),(1742,1013431426018943040),(1743,8707908163813708046500),(1744,68726725238869),(1746,123151678365736),(1757,14905446628855839531040),(1759,262474119626695511910847709250),(1765,1139534415548457120),(1767,1153045214430568605),(1768,1148522370530853014),(1779,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc40d381ab0b45 0x5ca2d1c7fb0cd6 0x1a8a52fc5250a46 0x31cc23c836718aa) (w 0xaf2351c3310cd6 0x1e0215ec8350096 0x18bc27b8c270efa 0x17e44dc8a130d92)) (q (w 0x1f7415482df0b42 0x284e0d481a70cda 0x295253ac4cf0725 0x259252ac1ab034e) (w 0x6d450949658bce 0x1fb400b80110036 0x25943bd875f0f4e 0x6c0d287a30f32))) (q (q (w 0x68a3d3c0170022 0x1dfa0d1c4250cbe 0x6c00888090f4e 0xaa43ee47a7802e) (w 0x19ac53fc1a91427 0x137c53a4a89834e 0x17e453c89b894eb 0x69c0d5866b0b42)) (q (w 0x29e43804a939512 0x200454987a69537 0x69c00b80428f4f 0x20043d3866d0356) (w 0x1e9e0b182c68087 0x115c33886d90552 0x20244ef869708a6 0x19942d383110f46)))) (q (q (q (w 0x4400b801b0f26 0x115e0d381ab1002 0x2a4e20f848508a5 0x1fa2039c39d00e5) (w 0x200c3f9875d16aa 0x1d7c59387ec956f 0x5c3f982c50e02 0x1162561c0110036)) (q (w 0x2adc166816702c2 0x2a4c0398ac30556 0x169c18883d908ae 0x6ac0d387930cca) (w 0x4400d80171002 0x1dfc53783bd0b52 0x1e0c3d188090086 0x59e00b80110036))) (q (q (w 0x1fec0b3833f1b05 0x5c40081ab034e 0x115e27b877c82cf 0x6c008878111f6) (w 0x4544e44ac3802e 0x11cc56188090346 0x5c00d80110f02 0x2b4628f877c9587)) (q (w 0x2b0c3c98c990ffa 0x6c00887810f06 0x69c0d48a13002e 0x29fe0d38a7e9427) (w 0x2a260b38a891001 0x6a435e82bf0fb9 0x19ac10081fb034e 0x2532561c1671002))))) (q (q (q (q (w 0x32643fe494d8a3e 0x2f0a570c94d15b7 0x147c23b819514ea 0x2b844048d5b0ffa) (w 0x7a570ca55066e 0x4400d8ae11846 0x19ac56f4ae1802e 0x14fc5988ab695db)) (q (w 0x13f42838abf0596 0xe4a55bc4b3030e 0x29d42a5840b027a 0x5fc0c187c70f42) (w 0x1ff423b82c702f6 0x13dc5768809156e 0x2a24561879315c2 0x19ac52a83371426))) (q (q (w 0x44400878302ce 0x2d9a09ec01b002e 0x1ff20b3cbad09ee 0x166440581671556) (w 0x1e0c09e85f90086 0x29fc00b80110036 0x4f402188010b2e 0x10e400813d0c06)) (q (w 0x20243018a6f1015 0x4f402187fb0f46 0x5c008801b0f06 0xe8c38140439002) (w 0x2e3415682b10d2a 0x26e453c86731222 0xc3c08a830ef6 0x4400d85c30b46)))) (q (q (q (w 0x200c3f981a5002e 0x2a6c2dc87e8827b 0x26e20b3c801027a 0x4f42d481670566) (w 0x5c008801b0f06 0x168a09ec0431002 0x20243d182ad8b86 0x4400d85f9027a)) (q (w 0x4f60218801002e 0x248a2cbc33114a9 0xb1434a8d530bba 0x14442858a830ef6) (w 0x69400188fb0f02 0xacc0b388030fe6 0x1e8c40486731002 0x16a4008801b002e))) (q (q (w 0x1fec0d581a71b02 0x16820b3c8010b2e 0x59c3c986650b86 0x69c4008043027a) (w 0x4400d87830356 0x6d43f44043802e 0x18cc525877b027b 0x3843cf827904fa)) (q (w 0x59e00b80110036 0x15c43af81b50fd9 0x110c3bd82e10aae 0x6c34b84a3089e) (w 0x11fc2d480170022 0x1dec04087e8889f 0x113c319879f1862 0xc3c0847f02ce)))))) (q (q (q (q (q (w 0x202402181a50b52 0x5c008801b0f46 0x18cc040879e82cf 0x110c251875f0d2e) (w 0x6944bf877b08fe 0x5c3d188090356 0x1fb2227c0110036 0x113c1708571027a)) (q (w 0x25fc3bd89670aae 0x10c2c281ab034a 0x59c00b80110036 0xc2d987e8889f) (w 0x10c22787f90a17 0x4f609e827c889f 0x1e044bf879f0ef6 0x59c22780e10a16))) (q (q (w 0x6c02181ab034a 0x367a0b3c0170022 0x96a227c1ab034a 0x5ec23e818913fe) (w 0x1cf43fe84c5058a 0x13dc28086c1058e 0x17f42fd8b630eba 0x1dec4b589e70bbe)) (q (w 0x2a4c1d185db089e 0x1fcc33989110d2a 0xc3c083191006 0x5c3d188090b62) (w 0x1fa2262c0110036 0x189c1f2835503ba 0xc642ed81bf0496 0x16c44b589e70bf2)))) (q (q (q (w 0x1cac0d881d08a17 0x114c1e6875d12a6 0x15bc318867519ea 0x8d42858695176e) (w 0x155c4b589e71732 0x16c418c88030fe6 0x6c00b87a31012 0xb542c9450b8022)) (q (w 0x19d40398ba119c6 0x1a5434d83510c5e 0x113c2bf85db05c2 0x131428587ff0cc2) (w 0x200c3f981ab034a 0x16c400187810632 0x6c00b87a31012 0xf3465742d58022))) (q (q (w 0x338c2c98453046a 0x18c4339867500e6 0x1fcc34a869b0c5e 0x20242d883191006) (w 0x4400d80170f46 0x1d7c0ee81be889f 0x176c2c082e106a6 0x19840d581a5089e)) (q (w 0xc6400187810ffe 0x1dfc3c180430b62 0x5c008880702ce 0x14c44d041bf8036) (w 0x1a5c22980711526 0x164c31786350ebe 0xd4c1cd87ef037e 0x176c2c082e106a2))))) (q (q (q (q (w 0x6943ff8661089e 0xc6440187f30356 0x20242d880030f02 0x10c0b3877f0f46) (w 0x5c008801b100e 0x6fc2af85c6837f 0x1e0c0b3877f05aa 0x161400b80110036)) (q (w 0x11a20b3c8070086 0x4540dfc77d17aa 0x77623984250cde 0xb565d0831506a1) (w 0x1e643c0834503b9 0x5c2c2801b0022 0xa46bd444f8086 0x2045878a6b098b))) (q (q (w 0x1d7c162831110f6 0x1f7408a82a908d2 0x1fcc0d381a90cde 0x1e0423984251006) (w 0x6c00887990b56 0x2712285c13d002e 0x5c008801b0656 0x29fc28e8ada8b2f)) (q (w 0x1a0c2cb84630726 0x24ec32f866f0346 0x113c3fb850b1012 0x11cc21287830086) (w 0x6c00887990f02 0x7743c041a3802e 0x348400b801b0022 0x6ac0d281a30ffe)))) (q (q (q (w 0x1e643c080430b0a 0x1fb400b80110036 0x164c18887488347 0x18dc3ff81d90b8a) (w 0x38413c813d04fa 0x9643d08d4d0826 0x45416382c502f6 0x69c33787dd0552)) (q (w 0x443af85b30352 0x10c3c1801b002e 0x5c00d80110f32 0x148c2928392827b) (w 0x193430f8580889f 0x19443218c1d07b6 0x44232890f0682 0x142e0d581a5002e))) (q (q (w 0x165e34086db14a1 0x113c285847715b5 0x161410081fb057e 0x4402182a90f06) (w 0x298a227c01b002e 0x113a285c1ab034a 0x1f7408a84310616 0x1ffc0d481a70cde)) (q (w 0x10c09e877f100a 0x443cc875f0346 0x30a227c01b002e 0x1e8404c840d0156) (w 0x1f1c0bd824b04b2 0x7ec6aa82c7058a 0x5c008801b0f06 0xafa2ccc3810552))))))) (q (q (q (q (q (q (w 0x202428583af0df6 0x20143ff844f0b32 0x1f743af813d0efe 0x7ec0d381a90cde) (w 0x6c3cc80430402 0x460d180170022 0x176200bc3c712a5 0x443f6404381ce)) (q (w 0x10e2008c80702ce 0x348209ec0e7083a 0x10e20b3c1ab034a 0x141c29a41a393be) (w 0x1644192858e834b 0x6ae26d84428353 0xe4a0fdc51f1491 0x262a100c4d70996))) (q (q (w 0x2e2c22942bf8946 0x11f40d54325883e 0x113e28c8c4c8357 0x111a285c6dd01b5) (w 0x4443cc458f8202 0xe445cb4591821a 0x262c04045998aae 0x176612c89b08b47)) (q (w 0x187e200840b1561 0x19362ab85af15e1 0x14fa360c8a9086d 0x173a381c3ed096e) (w 0x15d4223472b866e 0x1cf601f89d08aeb 0x2ac23d0c66f11d5 0x147428c8ad91366)))) (q (q (q (w 0x1e4a3e3c661084a 0x11c42128c6b1656 0x1fce4578c710076 0x22bc23987c70ef9) (w 0x115e22b85388f8f 0x1114251812d02f6 0x11cc223803f19e2 0x22bc2248661084a)) (q (w 0x19f23e3c7c7119a 0x189c23283df092a 0xd4c12583e50622 0x6b441481e706ae) (w 0xb842ba8c45088a 0x111c01f8cf10aee 0x2274330842508e6 0x19c45787f30892))) (q (q (w 0xf6456c45758f8e 0x15de1678469092a 0x33c42ba83ad0cd6 0x11cc2238445007e) (w 0x198421288f31016 0x15d622487f3115e 0x15de33584250aed 0xf6e1ed83df08c9)) (q (w 0xf7e27284d30025 0x1cf426b84cb0025 0x1f1e2ba81c48cfb 0x11a423384951881) (w 0x11cc39e84470c7a 0x1f1c01d803f084a 0x1f1e45781150a5e 0x19f4223851d10c5))))) (q (q (q (q (w 0x71423784250076 0xec01f81c48077 0x22bc08a87c7119a 0x135c62b403b8aea) (w 0x19f610582cc8aeb 0x14fc29c83c107e9 0x1f1e03e879287eb 0x1fce635888510ee)) (q (w 0x1f140cc8085018d 0x70c166824b04b2 0x70e414840f0fe6 0x14fc27f839b15a9) (w 0x96433a869b1a7e 0x233425d82cd0d2e 0x221c47683450386 0x70e02588f51052))) (q (q (w 0x34fc55f83c112a5 0x12ec29f84b9069a 0x6b412788448fe7 0x86e10d87668fef) (w 0x19c0f180b906a5 0x110c170821b018e 0x1fdc25184c3095e 0x233423e8199082a)) (q (w 0x94c3e284490fe6 0xb341258259049a 0x20a40e1889d0b7a 0x6b444388ed0286) (w 0xec45f804b11ea 0x7120e1c8f3115e 0x14e20e2c4450cc2 0x136c466821b99fe)))) (q (q (q (w 0x4ac0e244498946 0x1e4c21480ff0892 0x1f1a224c03100f2 0x16f43ef889d18d6) (w 0x19c414825903ce 0xc422487c50ecf 0x1b5c0964449835a 0xa9a3e3c0ff08fa)) (q (w 0x54c0ab829b0432 0x1c7c07f81490537 0x1c7e45f87c7119a 0x12c50484a30535) (w 0x136c39e4037806e 0x1c7c01b88cd08fa 0x3fc22488291242 0x22fc02581c30fce))) (q (q (w 0xde47988af0076 0x11f40e1c1871199 0x70a224c73d0537 0x70a224c44909b6) (w 0x70e224817b0f8e 0x3d41cf83a70059 0xef4386875d0dde 0x2ac45aa867502de)) (q (w 0x93c34d869713be 0x128c27284d3157e 0x79c0a1888711da 0xec45f804b11ea) (w 0xb60d688f3115e 0x10a4016829b0389 0x22743c985bd0192 0x1d9c3e2808500f2)))))) (q (q (q (q (q (w 0x3fc22481c300ce 0xdc47988af035a 0x5fc3f3402d9052 0x55a016c037005a) (w 0x217a01bc1531416 0xb84473402d805a 0x327201dc43b0872 0xcc468440c98a32)) (q (w 0x54e180858e81eb 0x6aa0e1c4d30889 0x82413e41ab81fe 0xa6e36f8af2838b) (w 0xe9e2598b310a7d 0x5241dd84d70169 0x114c2c085790c32 0x18d42aa85e90cc2))) (q (q (w 0x17e44b58ce31072 0x20c454385c715b2 0x180c41d83850702 0x2d62d480031066) (w 0x2c40a385990625 0x53c2ab87cb0ad6 0x5ec41c808901c2 0x32e42e283bb0886)) (q (w 0x20ac26b847b05f2 0xc419880d016a 0xe5441e882d1082 0x20ec31685a90bf2) (w 0x22620486290c06 0x4a05ac10f08d1 0x5ca0a7c5890656 0xc4e24a83d50756)))) (q (q (q (w 0x128c25d895b0889 0xc14625443b8862 0x4741e984648893 0x47628e8cb30a92) (w 0x26e1c284df0135 0x1b9a1c2c0fd0259 0x43c3cf45898332 0x1c6c4da458f8226)) (q (w 0x211230cc08307fa 0x315c0b946e78a12 0x1bbe4bc8a430e2a 0xd4a386c3ff12b1) (w 0x58c47d471b863a 0x1cf619e8bee8e3f 0x14545c68a4d08a5 0x1f1e2038bcc8ecf))) (q (q (w 0x37a3f9c1c90f95 0x16f4406427384e6 0x127432d47f79062 0x35e06b80d908ce) (w 0x12642bb80dd0cb5 0x109406b8445088e 0x35e2ad866b0cc2 0xb5a06cc66b0e55)) (q (w 0x126656c80dd8bd2 0x2b5c198831306cd 0x15de2d9880c893b 0xf4424e872b9076) (w 0x12762d487f705fe 0x1fc23fccd5f0b1d 0x11c43fb449d893a 0x3c06b449d893a))))) (q (q (q (q (w 0xcf42c7846881af 0x243a3ffc66b0f3e 0x29ec415480194be 0x11144ad81811007) (w 0x31e41a048098862 0xc419480b974a 0x218e23b847d106a 0x2b7a43bc6610619)) (q (w 0x14d437383d70626 0x1b9e41b84a307ca 0x15142a185470ddd 0xf946ba4545857a) (w 0x151e2a288370946 0x151c42286670dcd 0x14fa2a2c2bd0a8a 0x1f2c25183e50302))) (q (q (w 0x20dc1d5817309aa 0x2f3a2a2c5450e2a 0x62c3d545478cde 0x62e25183e50826) (w 0x20aa373c4790a8d 0x20d441b84a31412 0x125c18987f70dce 0x13ae2a283ab09d6)) (q (w 0x15165678063067d 0x13ae3fb840f09d5 0x13ac443c4cb0e19 0x22a40c588369153) (w 0x13ac26987cb0fee 0x62e1d587f70a52 0x20dc275c1850a7d 0xf94209840f0f56)))) (q (q (q (w 0x14fc0c3882a8a53 0x151a454c4a307ca 0xc4c2a1870d092e 0x1aea189c8a9106e) (w 0x2f6c41b4497920a 0x20cc25183e5110e 0x62c18988350006 0x125a189c8410317)) (q (w 0xb5a1ebc3d707a6 0x83c3e545438bd6 0x110c43b8444841f 0xc61288348d77) (w 0xf0c2518168910f 0x60429e85391a2e 0x316c212849d0f96 0x20e441684730cbe))) (q (q (w 0x20da0b4c843057a 0xbbc29a883316fe 0x210415e839d072e 0x36321cbc2e11086) (w 0x138431487cb0496 0x19c42fc86f70316 0x20ac15986c70d92 0xe7642185e71082)) (q (w 0x22a636d89bb1089 0x2102473ca5f14a5 0x185435a48eb8fe2 0x2f040b946158d72) (w 0x1f1c316831307f6 0x1ad647585e70b52 0x104c3d5818f1151 0x1c9441b882b07ca)))))))) (q (q (q (q (q (q (q (w 0x2d9a0c7c6b511d6 0x1c9441b88a98a12 0x1ad436d88451056 0x179c0c786270bf2) (w 0x20ea0c7c5a911d6 0x203430985b30ab6 0x122442246b58b52 0x1ad40c748ed9332)) (q (w 0x2104475865d0bce 0x1bdc2358714831f 0x1f2a35ac841057a 0x1eac4c7818d1b32) (w 0x328c15481f90596 0xccc41b8593038e 0x1fb423486b50622 0xaf423c818f068a))) (q (q (w 0x61c47646b59082 0x1ad42c78885106e 0x210415e880d0b8a 0xf446438b028d6b) (w 0x20ea1e8c841057a 0x19542aa855b0d6a 0x184c324864f0cae 0x92c2e285e70cba)) (q (w 0x2a642bd45559056 0x20dc2e288ec8c27 0x20da32bc5550e4a 0x1ad62aa8725030e) (w 0x2b1469583c31151 0x20b457f8d170a7a 0x2a8432b8345107a 0x1ad42e28489108a)))) (q (q (q (w 0x20cc2aa8725106e 0xa449443d187a2 0x22a62fc81a88caf 0x1224422850907a1) (w 0x155439288370d6a 0x28121e8c82b0b8a 0x195c21c44898a12 0x53c2324555886e)) (q (w 0x11c449d88008d6b 0x1c9642082bd084a 0x117c1b483b11355 0x20c5e943b18c86) (w 0x23b61c08c1291d7 0x1522490c66715bd 0x8b420784750e2a 0x248e42082bd106e))) (q (q (w 0x1f2c37281691065 0x20ec2ab868f1082 0x5d20b4c4831072 0x74400380a1026a) (w 0x20aa050c593039e 0x50c0508255059a 0x1d84388872902d2 0x345c2fe8a350e8a)) (q (w 0x120c48c8af10eea 0x20b429781850a56 0xcac188818f107a 0x20e4198883b0aae) (w 0xaf427b87ab07a2 0x200a050c6bd1082 0x1c542a9816982f6 0x28441b822d081e))))) (q (q (q (q (w 0x210415e845d0656 0x1b9430e87ca8143 0x1c9441b8833030a 0x211436d851f14be) (w 0x1fb427b84610142 0x2863d58841057a 0x14f44b88d2b0591 0x142415987751a2e)) (q (w 0x17e411a8921108a 0x20b448c8af10b26 0xc440c78345107a 0x20e4198883b0aae) (w 0x284491818507a2 0x1eac42082bd0656 0x7644cd40a19056 0x155c2c985db0ade))) (q (q (w 0x24642fc8921108a 0xf4441c832b1246 0xcc441d818f0622 0x2104415880d057a) (w 0xaf421586e682eb 0x2a8456a41cf9082 0x31c251817b0a7e 0x24ec04a88330776)) (q (w 0x1e7c0e7814f072a 0xd8c1b2835d1a82 0x20b44ce81750c4e 0xccc1a287ed107a) (w 0x17ec0508413015a 0x24642fc8921108a 0xf4441c832b1246 0xcc441d818f0622)))) (q (q (q (w 0x2564158841057a 0x267442286db02a1 0x984415856b0bf2 0x20ec2ab83110fda) (w 0x20e442082bd0662 0x2b640680a107a2 0x266c68b8d2b1375 0x20b40a78483030e)) (q (w 0x2bfc1a287ed107a 0x17ec2fe809509ee 0xc44406882b0ad6 0x20ec1e888390aae) (w 0x211442082bd0662 0x25436d88ed0db6 0x1dd451a41758a5e 0x53c1cb81b10906))) (q (q (w 0x176c2f68af50ade 0x20b448c85f90c52 0x155c188818f0fda 0x210415e83311076) (w 0x104c1e888390d1e 0x203404a84f70142 0x15aa0d8c175015a 0x297c2f686290bf2)) (q (w 0x2b40ba81b1108a 0xcc441d85570622 0x28420983d11072 0x203442082bd012a) (w 0x5ec4018844815b 0x8b438a855314c2 0x118422e80ad106e 0x284209809508be)))))) (q (q (q (q (q (w 0x25642082bd0656 0x8b4050c1690ddd 0x210415e883708ea 0x216428f8922815b) (w 0x20dc05688450cce 0xda2056c841057a 0x5cc21683af11d6 0x2543f68ba508c6)) (q (w 0x21040c582bd0cce 0x5a642082bd08f2 0x5a42c684790ba1 0x2b8c12480950fda) (w 0x1b6c34082bd1242 0x1cba0b4c841108a 0x13544c486b70276 0x1fb4150895f02e6))) (q (q (w 0x128c14987ca8277 0x34dc12185390dca 0x101c36d87ed0c5a 0xaf449d88330bda) (w 0x2b520bac841015a 0x193454e853d033e 0x5d42e1880d1076 0x24ec419882b030e)) (q (w 0x5a427b8a5f072a 0xaf441e882d108a 0xf4441c83451082 0x2b946ba4169815a) (w 0x126a0c5c4b102eb 0x25415e866f022a 0x5a405686bd0a5e 0x210415e84791082)))) (q (q (q (w 0x19bc23c8cc682d3 0x6c60b48841057a 0x24820e7cbe915e9 0x73a0e8c6090a4a) (w 0x23ac1b482e1153e 0x20ec2ab825108f2 0x10b421284a11066 0x6c432584170caa)) (q (w 0x2b40b483bd07f6 0x63c1e88839012a 0x210415e87ed105a 0xb8c4f640958d1e) (w 0x3662df80d8815b 0x19ec41582b10e6d 0xd441e486c90d86 0x179428283e70f1a))) (q (q (w 0x20c441e882d1596 0x8340c5868f012a 0x16dc54f8c270ada 0x5a642080951062) (w 0x14c40afc15f0d8d 0x3c4003832906a2 0x1d0c38387570f1e 0xd42078c7410ec2)) (q (w 0x14141f386c30792 0x8419483528317 0x1d8407887570002 0x26bc19084b50316) (w 0x18bc31a8557015a 0x20b44ea8a9f02d2 0x16dc15e844d107a 0x210404a88311072))))) (q (q (q (q (w 0x2b2c0c084fa81e3 0x2bd416a8571041a 0x1ffc1ca883b0aae 0x3e44ad82e1061a) (w 0x2c0c222844117f2 0x20cc4a8842508e6 0x20c42db882d01e2 0x210415e8839012a)) (q (w 0x218c05041698d1e 0x16dc0b48837045a 0xaf441c80951062 0x1c342a440a19082) (w 0x218c38a851f0a16 0x5a636d8841057a 0x4541bd86e50f95 0x210415e81870fda))) (q (q (w 0x190c415854709ee 0x17b45c986b11066 0x20dc36d8681057a 0x16dc050884502d2) (w 0x210441c80951062 0x239c52f880a831f 0x199c04a818f02e6 0x1b6c3408841057a)) (q (w 0x2b320c7c0a1108a 0xf9c37982c9153e 0x12d4415818d0a7e 0x182c154813b0f96) (w 0x16dc416892115c6 0x25441886db057a 0x2ec20d8c68f1082 0x1f2a0e7c82b09ee)))) (q (q (q (w 0x17b435b81cf0a6e 0x20cc4ea81b114be 0xaf43f6818f08e6 0x21140b488370db6) (w 0x25441885b70142 0x1f2a0c7c8411072 0x13dc52f84e9140a 0x21042518845057a)) (q (w 0x1b0454f8be6839f 0x14fc1e083ed0de6 0x1f2c415818d0a72 0x73c490860b0276) (w 0x128c581883313aa 0x1b6c0b48837031e 0x16dc41680a1108a 0xaf441c80951062))) (q (q (w 0xca2050c68f1082 0x4ee1a88357008e 0x5a628283e70a69 0x63e2a883130a99) (w 0x15520e7c33d1855 0x53a121c41909f2 0x2d456e80df093e 0x110c17c87ed0ff2)) (q (w 0x11c422286450c7a 0x109459540b5884a 0x29da124c83108e2 0x46c6c242518202) (w 0x361208dc4730b1e 0x269c41542938202 0x1e7c07c8c3b1086 0x14640b984d70526))))))) (q (q (q (q (q (q (w 0x10943be84f70a3a 0x1645f742b188e6 0xac623982b10593 0xac4422811514c1) (w 0x13aa158c473084a 0x128c3d5883107e2 0x163c08d807f0106 0x20ac12c87f28237)) (q (w 0x28b424a814f09ca 0x203407c80b50efa 0x9244c780830f3e 0x2d623987ed1062) (w 0x1df427b89951055 0xc441a942498946 0x110c31e82e108d2 0x1e7c07c8249088a))) (q (q (w 0x12740338473084a 0x11cc1644249816a 0x61464284668593 0x9443d5863d07e2) (w 0x2d4164824900fe 0x20da05ac473084a 0x210405a82498562 0x2d408d8248816b)) (q (w 0x46e27e8952816b 0x1d0c33a84a70d2d 0x20f441684230f1e 0xe54096817b15e2) (w 0x924536895a8493 0x29ac11a80a11086 0x127405a85571232 0x30fc21886bd1002)))) (q (q (q (w 0x243c27b8a61106e 0x11cc33384690622 0x9262af8425022a 0x14e425d80a11085) (w 0x1eac6cc87cb0302 0xcc419e8831174e 0x1fb42af82491076 0x199c61f8469016a)) (q (w 0x243c27b8a61106e 0x2d608a842508e6 0x111c22080cf12b5 0x2d441c866115b2) (w 0x20dc3338c3f0862 0x243c29184f714c2 0x2d608a842508e6 0x197c2718a310141))) (q (q (w 0x13645df80a0819f 0x25ba124c837045a 0x2024124425181fe 0x2c0c06781730d06) (w 0x33e23984250cbe 0x210c41589c31089 0x10943378c3f019e 0x21143be8473022a)) (q (w 0x254a05ac841016a 0x33e57a85990cfa 0x1cc2124c6db1725 0x65c2a542b18d02) (w 0x197c36d82b08593 0x3c07e809a8563 0xecc18542d5832a 0xefc3f740398072))))) (q (q (q (q (w 0x44408687808617 0xa5c1098aa8861b 0x97e2c2825e8627 0xc8619f83d916f5) (w 0xca615782ab0dd9 0xcfe336833503dd 0x7ba1aec42f1309 0x20620f7c66d067a)) (q (w 0xa2a1b1c8170126 0x1ee21b2c5a70d9a 0x218c42043978306 0x210400188348767) (w 0x24c45d43c99066 0x5241dd43d19156 0xfc617486f28293 0x8bc1e68485132d))) (q (q (w 0x2ae416286c70d8a 0x19cc34a83a30d1e 0x4041c4442f9222 0x135c051444781f2) (w 0xbfc2a1445d8996 0xb64677445f8cc2 0xe6c4a9446185b6 0xb34163869b0456)) (q (w 0x259224ecbf3157e 0x13ae2f382d719be 0x302227cc5c31371 0x8fc34444fb832e) (w 0x7ea11fc29b14a6 0x129c59f41fb8cce 0x142e68b85390a7a 0x150e162820b0d29)))) (q (q (q (w 0x1cc6be839b18f5 0x23ec11b8b8c8aab 0x163e26c8a568b1b 0x24fa2c8c1150b21) (w 0x19843ad45a78cba 0x18b636d8b408ba3 0x173a358c66f0fb9 0x10ac22745cf8b7e)) (q (w 0x1b262e287c6889f 0xf5a07ac47501e9 0x11f412843d78a4a 0xb9636d82e484a3) (w 0x26a377c5b71789 0x11dc08e409b801e 0x125e2928496823b 0x1042383c5cd1699))) (q (q (w 0xe4c49a44118dc2 0x69e0d386a28727 0x20fa351c2e90d81 0x198422546c195ee) (w 0x1c46031898c8897 0xec213fcc3f04fd 0x2af424e43b18ca2 0x30412080aa893b)) (q (w 0x16c44704241818e 0x103c14d47259136 0x16a45e38a1c8e5f 0x176c64447318006) (w 0xb8421a869b049e 0x27604e80368e83 0x5262f481490e11 0x16a420c856910b9)))))) (q (q (q (q (q (w 0x24c2ad866d0006 0x10e455e86568e8b 0x1d9c3a24657886e 0xc2d484190cda) (w 0x1be402647458ab6 0xb6c56746f98a2a 0x2ac400e80190026 0x1d6e4e784388eaf)) (q (w 0x137c3ad86031b29 0xbec2f481490946 0x106433684a10eae 0x156c20780030b52) (w 0x246a0a4c74509f2 0xdd227cc6df0d0e 0x1b5c3c9837584e2 0x23d439880e1110a))) (q (q (w 0xc2d4833f0126 0x52427c88450ab6 0x35543f346d78e8a 0x13e447a88450dae) (w 0x52604987450292 0x120466085d90f79 0x30642a746d78b66 0x203a398c2cb02f6)) (q (w 0x1cc43a2c8550b66 0x92c108857d05c2 0xaa426385eb17da 0x1a1c28d86d30022) (w 0x103c2d486df0cd2 0x23842d988268423 0x288453787448afb 0x5242be84190422)))) (q (q (q (w 0x1be2108c0030126 0x1be63398d7719f2 0x14542c3c5871719 0x1d6e2638a7c8e63) (w 0x24c00181490af9 0x1d6e334875a8afb 0x2a323b3c011098d 0xbec21b80a30946)) (q (w 0xc446998a2105c2 0x52420c84530b0e 0x16cc240857d0422 0x14543f345878006) (w 0x15242a586df032a 0x15f420784a30982 0x195a3e3c4f70902 0x1f41a183bd017e))) (q (q (w 0x10dc1708d331472 0x11345a985870f8e 0x157c1a285a90832 0xc240857d0292) (w 0x33e46bb8656817f 0x1b5c36f8a210ce6 0x106400184f70f8e 0x2d4c0a480bf103e)) (q (w 0xd0e2be83450abe 0x12425e83bd0099 0x34cc17082fb086e 0x2d4c1a184530622) (w 0x15f410883450832 0x21540a480bf11b6 0xa024c149017e 0x1be205fc04913c6))))) (q (q (q (q (w 0xd1420c814996a6 0x84635e80bf0b0a 0xd0e46b85b9104d 0xed41888bbb0a91) (w 0x1b7c2488623011e 0xd0c10887df0c06 0x106404984310902 0x12420780030b52)) (q (w 0x8f42d04049817e 0x23e332864f0d12 0x22e43ab85b71635 0x13e410b83ff0812) (w 0x1b7c35e85a90c06 0x281a05fcbd703ea 0x1d9c5eb86030e22 0xc02480bf089a))) (q (q (w 0x1dcc6df863a817f 0x226c2de882683eb 0x39c37486968423 0x2f211ec67301de) (w 0x12ac29981f501a6 0x10644b684390692 0x34e00185b71aee 0x22720dbc419036d)) (q (w 0x10640db81498292 0x6de2c28049017e 0x19cc4b682d101a5 0x20a2069c41919f2) (w 0x7d600185bd017e 0x2084069823d0fed 0x33e400185bd0b0a 0x7d43398d770832)))) (q (q (q (w 0x10640a48049036e 0x34e2c28049017e 0x34c00180490421 0x29bc42a40d38126) (w 0x1241d680930e4a 0x34c00185b1017e 0x52439888928293 0x2fc06983ad0e4a)) (q (w 0xc04984190092 0x1dc417d83928093 0x2fe2c280f501b2 0x34e16d82dd126d) (w 0x3d6460887b1185 0x52633a84850d2d 0x22cc0dbc0931145 0x8461f68d6283eb))) (q (q (w 0x216c4268049109d 0x3ee07d8c64847b 0x2292168c30705ad 0x152a1a4c0930096) (w 0xd021c9c4010a3a 0x152462e8463080a 0xeb632886470702 0x2e321e3c3c719c1)) (q (w 0xb1a1e1c3c30782 0x46465144818306 0x209c0258816890b 0x8c411b85948923) (w 0x2620480088957 0x15421ebc3d70aa1 0x31a299c54d0756 0x16ec6b643b7876e))))))))) (q (q (q (q (q (q (q (q (w 0xe1604183848afb 0x23c22c3c4791701 0x156c2b445a18092 0x16a420c866d0686) (w 0x15a647888f50006 0xc2d087591195 0x23d42b488e111e2 0xc444c9456990ba)) (q (w 0x16cc4708623959e 0xc2b488270686 0x1684465841911e2 0x1fc03c87868687) (w 0x168627b85468ad3 0x10e420d841d0179 0x16fc46b463b887e 0x43c2168a608c8f))) (q (q (w 0x326c6c9465788ee 0x1914548882b04b2 0x263c03384450c7a 0x210463587f1101a) (w 0x1f43cf842901f2 0x20cc48e88310106 0x136c50488368c7b 0x20d441582590fe6)) (q (w 0x20cc406898f016a 0x17da31ec63d0946 0xf2111c2230772 0x14042c645f78bbe) (w 0x339c25d895a8c8b 0x115441546d78a6a 0xfb43ae87950846 0x338c11a86d70616)))) (q (q (q (w 0x23dc51b8635083e 0xc64419882d107a 0x15d427a818e8daf 0x283440644f58dbe) (w 0x6643d5882b02f6 0x85c11f46e9906e 0x180c27c86d50e1a 0x1cac11fc6df0fda)) (q (w 0xb1a37cc8410b52 0x194436987118552 0x63c0bd86670dce 0x1c9636f83b30a3e) (w 0x1b8c10387850571 0xa43ad80410d36 0xd044d789e101ca 0x210c44381a313be))) (q (q (w 0x20b43f6838109ba 0x128c41887cb0dbe 0x113c627817281cb 0x5cc1a08a2a8347) (w 0x21642798a8c8573 0x199c0d182b90716 0x1b7c0c78195016a 0xae636f8cea8347)) (q (w 0x21120edc26103b5 0xacc6c946e394de 0x1cc628389528e57 0x36623abc18713a5) (w 0x11943acc333010a 0x17e259805e8ee7 0x36823e3c4b30ead 0x1e363c6837f0bc6))))) (q (q (q (q (w 0x1f2e3ae879502bd 0x27ea3eec6610e2d 0x2ce44a947df812e 0xcdc28e8bac8fdf) (w 0x1c5452e80a08fe7 0x1fe642082bd0fe6 0x151c167864305a1 0x20aa168c5e9022a)) (q (w 0x21143f682d11386 0x11dc06487f302e6 0x1fe4421866d022a 0x1b8c42142d1906e) (w 0xb4441a882b0ff2 0x29bc41542d1906e 0x2d441a88450dc7 0x1ffe41b87f91086))) (q (q (w 0x172403883c31341 0x20c44ea86ef1a2a 0x5cc1888331072a 0x20ac4e180c908ca) (w 0x20cc1e481150fe6 0x20e43f883b30ffe 0x20dc3fc884305a2 0x2114336882d107a)) (q (w 0x1f1c41942d19082 0x1fba2e4c2d1108a 0x21e45ca8207132e 0x2a841a5896505c2) (w 0x20b441e85130422 0x25441888330b0a 0x3c43fb81870abe 0xb444228833012a)))) (q (q (q (w 0x172442140f19082 0x210a078c82b01e2 0x2d441a82bd0dc6 0x2034422884101e2) (w 0x20dc21d852881e3 0x29c41b786410caa 0x180c15e88430f9e 0x18f41e4847f0b86)) (q (w 0x20d44208003068a 0x103c5ef883685a3 0x127c36c434b87ca 0x10a407c868701be) (w 0x2a443cf817304e2 0xd2c1b8830105f2 0x18f4168832d066a 0x19b41a285c308fe))) (q (q (w 0x3c430180030792 0x210441a880d0b72 0x105c5dd86d885a3 0x1ba427a42f98ca2) (w 0x10ee41b83b30697 0x345c25383e70ca5 0x61c5048bdf162e 0xb4441884f58a06)) (q (w 0x210c41a882d107a 0x16e41e4843b057a 0x20ac0788841101a 0x1b7c483817285a3) (w 0x21d221dc60309f2 0x198422f82050d12 0x117e2e085f50ab6 0x1b6412186711aed)))))) (q (q (q (q (q (w 0x12cc22984f709fe 0xbe422f88330832 0x2b3c21d8311106e 0xd142e08c0f0c06) (w 0x3c4336883d0fda 0x210415e8843106a 0x90e16888390ab6 0x1a242f5821d0af5)) (q (w 0x15140e9832107a6 0xdf403185bf159e 0x3c43f6855b0cda 0x90c3fb83c90cc2) (w 0x180c16888391082 0x1954090406381e2 0x32ec41b4243960e 0x2d441986d50dbe))) (q (q (w 0x180c36c867100c6 0x3c42ac88430cda 0x20dc6ad882a85a3 0x210c16884f70a3e) (w 0x3c405a88330ab2 0xecc660406380c6 0x8fc2d48d930f56 0x364c3d5423f8dbe)) (q (w 0x5cc2f8808904c2 0x13e436f823f0a42 0x42409a4089906a 0x2b541e2817902ee) (w 0x1cd428584a70e26 0x14e45ef8d3f1a2e 0xb2c12c824d162e 0x22441b81870a06)))) (q (q (q (w 0x2d441a82bd1086 0x81c416883d1066 0x356a044c841101a 0x2a7458b83a70e62) (w 0x32644154109830e 0x20d209ac0630552 0x20ac044804911de 0x18c15488410ece)) (q (w 0x1eac09a883701e2 0xaa4415880d1b26 0x3942a4406380c6 0x1c9438681950346) (w 0x11dc37c80c9031e 0x210403186df022a 0x2e0c35840898cde 0x11dc5d684670cb2))) (q (q (w 0x18c0f98a29022a 0x28d2072c0890cde 0x152c2518abf13b2 0x150c6c987ab0332) (w 0x203453c88fb0a1e 0x19cc23b82b3105a 0x22442280631076 0x119c20b80c90e1a)) (q (w 0x226337811508ee 0x18a4078c1fd04c5 0x26bc4ea891314a2 0x128c38a83db086e) (w 0x63c6608549032a 0x210c04a822d1062 0x1c3432884170112 0x45423b80c908ce))))) (q (q (q (q (w 0x226072852f0cde 0x210c116839d0141 0x147427b852f1386 0x226044851f108a) (w 0x20dc04a8d5b1085 0x2c8c08440e58112 0x20341ca8ad50162 0x119464e814f0a7e)) (q (w 0x39427b850709fa 0x20f43f6811508f2 0xd140c3866f105a 0x20dc04a88430966) (w 0x1bec05040958112 0x210c691884503a2 0x61c29c84a31ab6 0x6c2050c089106e))) (q (q (w 0x210c0ac81d105d2 0x39642284a30966 0x8a411788c70d25 0xabc2cc82cb0bc6) (w 0x1e2c58b8bf312a6 0x1c4457141098eba 0x211407281091086 0x2e7405084f70a12)) (q (w 0x20c42938a9d0422 0x22441b8187012a 0x18c41d882d107a 0x15dc1e440899082) (w 0x2104031883b0112 0x11e43b940898862 0x28607e89be812b 0xaf44218a6f1069)))) (q (q (q (w 0x2244208833016a 0x1b5c330883881cb 0x20b41f3853104be 0x129c25b84a3106a) (w 0x20cc05a82bd1086 0x16c45048bdf1082 0x20cc05a88351082 0xb8458b80ce826b)) (q (w 0x256c2e884431072 0x345c25184a70616 0x20f45048bdf1a7e 0x210415e8843105a) (w 0x20cc05a88350a06 0x20c448e8577030e 0x18c41d8841026a 0xdfa05ac0e50112))) (q (q (w 0x127429f41358616 0x20da0b9c4bb02b3 0x8bc2ca40b5816a 0x5de25582cb0452) (w 0x211423e852f0695 0x20cc05a80e581ca 0x39441940b58112 0xe8441d40e58112)) (q (w 0x109441a841700c6 0x20dc0448833016a 0x128c107417981ca 0x20cc2818a091a7e) (w 0xbfc0678838831f 0x63c68b84a705c2 0x61c2818b171412 0x20c440685b311f2))))))) (q (q (q (q (q (q (w 0x210c072883702f2 0x105c2128835057a 0x20f40448833016a 0x18c41d8841105a) (w 0xe6c34940639056 0x79a044c4b70a6a 0x189a015c0230056 0x6340b940b58bd2)) (q (w 0x39626d82c8819f 0x18a20bcc5211481 0x18241ff86d50626 0x133426e8b590a42) (w 0x1fec37b85e714a2 0x14841e5418f8d02 0x6c62ac88b48347 0x83e26684dd16b1))) (q (q (w 0x2d620a5c51b0295 0x25d2116c51b0a42 0x12c0db423f8dc2 0x97e2928aa6836f) (w 0x1320e7c113039d 0x22b2026c50119f2 0x24e215ec8bd0686 0xb26343852312f6)) (q (w 0x3272165c39f173d 0x251a168c6670a46 0x147c3ad42f989ae 0x170c1988b848697) (w 0x22fc02488ae8737 0x1f5c02487d4873b 0xe9e2e28bec8743 0xa065ac80490501)))) (q (q (q (w 0x45c51680c9029d 0x6208bc66f08ea 0x11d408c844f08d6 0x45c06943b38cde) (w 0xbe21d9c3b308ea 0x12445242f988f6 0x198458443c5916a 0xf2e106827c8793)) (q (w 0xf4e25984bb0fa9 0x22c21a4c3491169 0x6dc45944379466 0xc1e1838012836f) (w 0x236221dc07504ed 0x102c2a9444f94de 0x1d603a827888bf 0x119e3ea80930fad))) (q (q (w 0x11ee19d84a30b45 0x29bc40744ab8b76 0x149e1ad88d28a27 0xd0a294c9cb0101) (w 0x5ca2bbc093194e 0x1e416e41738292 0x2aba2ccc12d0142 0x36742a645bb8812)) (q (w 0x1f322e4c7cd0a1a 0x109c0e1463d93f2 0x1b564d686948387 0x1b5e40a82e9102d) (w 0x2d1a371c9b71709 0x85404f46e98026 0x117a04fc0c50182 0x24c4274215832e))))) (q (q (q (q (w 0x64374445f909a 0xbae17586948dd3 0x15242a8819509e5 0x3ea37cc38b0702) (w 0x137c10a40fb89b6 0x101428c80a2842b 0x249423a85530a9a 0x1c3629180a2880b)) (q (w 0x28a220cad90881 0x13a627484d503a2 0x1172388c0ff130d 0x15462a885530a42) (w 0x1174051851b0a99 0x1c4e2ba855107fe 0x1f2a38ac32b191d 0x1272392c3e70a62))) (q (q (w 0x924386449d8292 0x199c3f481d10562 0x1cc600184908e1b 0x112e23f82ff0895) (w 0x315a397c5c30e5d 0x1dce52180a309ba 0x1b4211fc409047d 0x2d723cfc60b18ce)) (q (w 0x12ec4fb47ab89fe 0x1f2e504880e8f8f 0x1f3e1c585231015 0x8ac55a86ad04f1) (w 0x14e2356c2c7059a 0x18e417547ed894e 0x1fbe31f8a8085d7 0x1b0224cc6610931)))) (q (q (q (w 0x48c17c881501d6 0x276c40640eb80c6 0x178c224869501c2 0xca43c280eb103a) (w 0xb1c16682571bce 0x1ea427b851f1032 0x11f42a885890a92 0x1f2420483951042)) (q (w 0x205c53d88290dbe 0x1a541048d8e81d7 0x334a104c67d059a 0x3ca178c2f112ee) (w 0x1f3a068c26d01a2 0xf1c1aa40f388ee 0x1c6413e426d8786 0x1984220455181de))) (q (q (w 0x13ea220c46f084a 0x2ab227dc51b099e 0xbe233ec42508e2 0x6e00d811701f2) (w 0x357c08bc01101a5 0x6c23a84251656 0x1c663398d728037 0xeca3d0c4250f41)) (q (w 0x135c3d082010026 0x53a00dc01b0996 0x222a100c4cd09ba 0x312448243b391ee) (w 0x147c52c8a610622 0x1b3a3d0c6df08ea 0x1fc633386870a46 0x6bc0f0820b0079)))))) (q (q (q (q (q (w 0xd0e04983428417 0xf5a05fc0bf10a5 0xe843f143d78a3e 0x1fe60d78b248fef) (w 0x1ffe52187270aa5 0xbec2f485c50af1 0x3f407b83829003 0x178e1d185e29007)) (q (w 0x1892404c6970d2a 0x2da2312c9f30626 0x202e25989f70e82 0x1eda416c17f0fad) (w 0x6d42f141838306 0x178e0f5835b176e 0x1cc23f5c0ff0fd5 0x1cc640c88291222))) (q (q (w 0x1f2429c84ff02e5 0x21ca0b9c8191036 0x31ac0b388eb08fe 0x112e2e2844a89ff) (w 0x13fc1d583fb0dd1 0x112e2258c6b084e 0xb6a197c3fd065d 0xd9e1b8836700fa)) (q (w 0x1f821fecd030a7d 0x6426883fd13ee 0x10c41a2855f00fa 0x128c61a80e10fd6) (w 0x104c2e883ab07ca 0x54c2e2836707f6 0x18c0b38c6b0cc2 0xff617f847f0896)))) (q (q (q (w 0xe3c16f82f509e1 0xd9c1d5840f07fa 0x1fac2e881530b8a 0x59c635847f0896) (w 0x1ba20a9c2ff0cc2 0x8820b3c429084e 0x19245b0406180c2 0x1ee03d832e8443)) (q (w 0x960a3802504f9 0x2be34086cb015d 0x6344088173104d 0x51e40d880f0f92) (w 0x2f5a0b9c3430921 0x5ca17ac9e302a6 0xfa405b42ff94de 0x13e45eb40a5814a))) (q (q (w 0xb9c1f780a306ae 0x2de40a806d072a 0x107c33a84af0925 0x29405b8953025e) (w 0x3084360806d0116 0x95c1548b170e66 0xb3416387a90456 0x1b7c389817b0332)) (q (w 0x206c49382ff1052 0x20840b9880f1a7e 0x1f2440a84311022 0x22e568882880db) (w 0x29647d82b3101d 0x2cd40bd8a7b101d 0x209c2d080a4816f 0x11bc212808b016e))))) (q (q (q (q (w 0x1e4054809e8117 0x111c0cc80ff0202 0x27e20083810fd2 0x203c052c17f0599) (w 0x1004062824b0f92 0x7dc5d740b78332 0x37c166813f0496 0xe04407827102fe)) (q (w 0x10a454787c90716 0x2dc03c807f0712 0x66404f84010fd2 0x7dc14f8034816f) (w 0x9c406f813f0e62 0x1fa41c48a8f0852 0x2ccc34b40c58716 0x4b414382850e62))) (q (q (w 0x152c25180c500fe 0x2dc1f083e30152 0x1004045881902e6 0x20a204fc199013e) (w 0x27c07285210a26 0x1004045881902e6 0x2a65468828813f 0x1a9205bc6df1841)) (q (w 0x20a448884c3095e 0xb1c12b82a9016e 0x208440781890392 0x5cc3e483bd1022) (w 0x27c3d4808b1032 0x2a628980a8813f 0x20640b9809f09b6 0x2a40b9409f8116)))) (q (q (q (w 0x136c054c08b1032 0x47c4888828818b 0x20640b9804b02a6 0x2a425185a90116) (w 0x14b441440df813e 0x13dc34b89110ce2 0x128c17a80df00da 0x5cc04f80c50152)) (q (w 0x5ca04fc08b1032 0x2a604588190a26 0x18c070820910d5 0xb8401180690886) (w 0xc641a8835502ee 0x1ea427c881f05ea 0xf9420484150146 0x27c22e88111042))) (q (q (w 0x1b7c389817b101e 0x20640b980a91052 0x65403640238116 0x2054011854909ee) (w 0x27c22e808b1032 0x2a441486df0e26 0xbe407f80ea8047 0x8c15c851b0146)) (q (w 0x20a436f871302f6 0x5cc218880f0152 0x27c22e808b1032 0x11c378402388fa) (w 0x254c1f5825a808f 0xca4115873900d3 0xb1c68b87ed162e 0x61c5ef8209059a)))))))) (q (q (q (q (q (q (w 0x2044410880f0a06 0x2034011881b02e6 0x1774034853a80db 0x1ce43be81bd09ee) (w 0xabc6f383290e3a 0x20444108c8d059a 0x63425d806d1032 0x300c07480231036)) (q (w 0x206c25d87c7049e 0x218417a40698046 0x18cc33a80688117 0x12ec34d8abf0d2e) (w 0x1a640780231036 0x20745038b0f0a15 0x31144c38661102a 0x13dc29285230146))) (q (q (w 0xb34163822b0a8e 0x11cc07f8187162e 0x8c40d88111042 0x1f240368819084a) (w 0x1a6414880f00d2 0x1a404fc5090ee9 0x2b9a054c0231036 0x31613b81bb01a2)) (q (w 0x15c408a808b140d 0x10c4062863704ea 0x198440e844305c2 0x3fc21284a3088a) (w 0x1b440c84730f92 0x4840c588148117 0x28d411b881f132e 0x151c27b8b8d11f6)))) (q (q (q (w 0x177c045827d0ace 0x19cc4088821007a 0xb8425384b70152 0x1114330881d0886) (w 0x1f2407f84250946 0x8c40d806913f2 0x1a5c036881908e6 0x1a603180690ce6)) (q (w 0x14fc06783c11a7d 0x22e25d86970cea 0x271a054cd23101d 0x316414870d03a2) (w 0x3140118d231035 0x1a4413806d1032 0x1dca011c825101e 0x11dc034c97901aa))) (q (q (w 0x2064691881b0dc2 0x205c4d38343104e 0x269c413406d8046 0x1b6036880e818b) (w 0x20a437d8d5b104d 0x8c40b806d101e 0x102423b854881a3 0x2a3405140df8a3e)) (q (w 0x3014333847701e6 0x1b7c06f851f0b0a 0x206c036882901bf 0x12441240eb81a2) (w 0x4be0118817023f 0x206c07581739032 0x241c05140d181a2 0x16fc30184f90dbe))))) (q (q (q (q (w 0x205c024881901b2 0x205a075c8250046 0x18a0bbc0231ab6 0x5dc40d41bb9016) (w 0x1bec075880f104e 0x34440f806d1052 0x8c0dd881680db 0x142403640d1904e)) (q (w 0x3ac37d882881d7 0x1a2c10241c981a2 0x28c335855b1476 0xcdc3f485eb0bd2) (w 0x8de335855b0b3e 0xfc1ac821d1b0d 0x8c11b85790af6 0xfe335855b0b3e))) (q (q (w 0x13dc11bc4770a8d 0x190c0e4881b00da 0x186c2a6403f807e 0x1f2423b81950a96) (w 0x205c03684f71aaa 0xfc0e4881b0046 0xfc52e8826807f 0x1bda01fc1c91036)) (q (w 0xfc03141c98ce2 0x11dc152403f8b7e 0x1b140e4882684af 0x207c2fe82b714f2) (w 0x3ac40d41c9807e 0xfb41a841c98392 0x3b439d425b85c6 0x280c31c803a850b)))) (q (q (q (w 0xeb44aa403b81da 0x11dc32884630a92 0x1b8437b89170d06 0x13dc2f380eb1036) (w 0x3ae01f834500da 0x2d2c31083cd1671 0xa1c1598542850f 0xf40a48911097a)) (q (w 0x3ac4138673101e 0x205c40888210392 0x3ae036855f0046 0x726287851706fd) (w 0xa1e5608229118d 0x11d420780d50a95 0x1b427b85091036 0x3ae0758815101e))) (q (q (w 0xdb41b883a9029d 0x1954321857f0062 0x1fa42e283030856 0xc45c382dc8063) (w 0x1b427b87e9085a 0x11e403684f70a8e 0x8340568b4a8063 0x1a6c4ef824f0292)) (q (w 0x12cc2af88111042 0x20540118817104e 0x4260c38108853f 0x12cc408882109fa) (w 0x8c40b8827101e 0xc74010890c854b 0x33c1ab843f083a 0xb8c05683ed04b6)))))) (q (q (q (w 0xa9412dc4b306ee 0x209c41285b1053e 0xfc40f806d1022 0x205c0188815101e) (w 0x3ac41486fb0046 0x206a018c06d0a0e 0x3ac414803101be 0x3692018c03f103e)) (q (w 0xc440c806d0092 0xc64128023102e 0x203201fca230685 0x8c40b87c91aaa) (w 0x5ec23b83d680db 0x24bc36e82a9058e 0x8c40b80491032 0x1ea4370897281bf))) (q (q (w 0x206423b82c70312 0xacc01188170092 0x35405180df1052 0x133405180df1052) (w 0x1b4413803109ba 0x1b640787c9104a 0x209c06fcc1f0061 0x3ae036803109c2)) (q (w 0x3ac41486df07ad 0x654097881908ee 0x1b426f84cf0146 0x1c8c11c406d8062) (w 0x93c056869b037a 0x3bc2af8cbb0c62 0xad93ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,67),(4,9298172442926567243900),(5,139103322054813),(8,163),(9,119860593524869),(11,2150170653798176453410861072367660),(12,119860593524871),(13,123709488275657),(14,119860593524883),(15,702641815212294172),(17,1744936),(18,1955499002945951924229),(21,468412297619251205),(22,139649050722388),(24,15369732136),(26,9408965508355497230498),(27,76170443977821177584451724),(28,116561655931021),(29,9445872502344801230877),(30,8523849836),(31,47834460495901),(33,14647097636781151133702),(34,1324114368627269641),(35,15089756444153048276996),(36,123703179010133),(37,139102516093015),(38,21104029996760115457125443911306281032),(45,4058752127208505663561),(47,563003285574426692),(48,1107994922492248199),(49,52),(50,609136323133350497794323972231),(52,633901772974213054938485366824),(54,15369773096),(57,468425493705203782),(58,68726724927508),(59,9371648620262064889941),(61,7969925795479465107591),(64,55528894382121),(68,563017030140936269),(69,4612122903879488897053),(70,122610378350624),(71,631425288912419899384035377314),(72,68726725189661),(73,16979255381),(74,67103315993876210384027793),(77,8301958159064376705157),(78,623988277988702335302706036880),(79,8523620411),(80,7969714102104635875461),(81,119860593524776),(82,4362469405),(83,76473007712841929865994260),(84,8523620392),(86,4644981313565899581563069427712040),(87,77078356151934826311049378),(88,35737148137504),(89,1148555359436914878),(90,8781695140107338227888),(91,140202833731774),(92,262470492369517729969126883367),(93,8301940144665397461127),(94,262470492295739760873408970758),(95,8523409190180960895040),(98,1134976931394494504),(100,9076811514592278274198),(101,3099179117818564100100),(102,8560248631284561641617),(103,37782510936674313209126941),(104,1135034664814911528),(105,7969961802832651796612),(106,10805567553),(107,571997517233665424539738456211),(108,127008962699471),(109,9445872500154973249752),(110,1099005318041018564),(111,125902605230120),(114,68010268680586249578455185),(120,851277647896084624),(121,77078097834468499038855368),(122,69521647351997886754103337),(125,9003024536647970824339),(129,8117540287063193264261),(130,116558702747783),(131,69826371108911),(132,170158797841039025614715523517748735393857),(139,972895726811005060),(141,2150175607069564678944540112306220),(142,1153045214430683343),(143,123700897292328),(144,127008023134409),(151,15100207144),(152,1153045214564786336),(153,876630),(154,8275485593014081778220100504617026),(156,454910296507981865),(157,807168341448901064183173947460),(158,50583239565331),(163,9298167937124358914088),(164,8389386331),(165,9445881522747592106068),(167,8043748802220925706402),(168,9445881522748464136354),(169,15369674953),(172,309514329667076999896671723552),(175,13503588686185123004494),(179,117112150016204),(180,572010485164662857),(182,8781713156154913759408),(183,3837314625581896466439),(185,15101247528),(186,38387232150448702736736333),(187,563003286044024872),(188,9445881507353825239200),(190,68010047270111171421732997),(193,963849490866380833),(197,38387896246746154290192452),(199,77380661434350473959882838),(200,69827377356839),(206,15089819494550180372486),(207,53330676359185),(208,1144053409075953751),(209,9445881507354093674656),(210,53332488618063),(211,70126220901799928511668391),(212,807170154911494033511581073480),(213,123709353918621),(216,9408979005958091751510),(219,1139536064412590180),(221,1044961016020738133),(223,4990042280206309517741330728665222),(224,11544076420),(225,9002997515050206601364),(226,29140346839060),(228,15053115179580162408514),(231,1040450275608510599),(232,140204712845519),(235,126455515504774),(237,102266460979345),(238,1035946126091026566),(244,141304223498304),(246,149741855825782718108185127149784916967428),(247,1044962122311327879),(248,1769972931565568044),(250,1139536064413335652),(252,436884902143926289),(253,1148541614467752086),(254,12685009052),(255,116004651442196),(256,76472860120872193237770402),(257,53332622876701),(258,102266259734690),(260,562985691106353184),(261,38388006927186405009727526),(263,9335065932723589333078),(264,436895898267099168),(266,9445746394416463192209),(267,1153052362061512877),(269,1144031959606591520),(270,1071984268623061157),(272,1148548762098712766),(273,138554371768461),(274,76471494859125663271723153),(275,1139514620446482479),(278,9408852910117939150934),(281,633902378433319108630298624204),(283,123709958054098),(285,1153061709118496958),(286,123709421158464),(287,1139534415682797773),(288,62871743399174749788635270),(289,140203236450505),(290,13825794191),(292,140204712829133),(295,68725651185700),(296,1013427024684040328),(299,8302034753247283642513),(301,170158465513742810874330176351241626984500),(302,4612176966318283071541),(303,1148540514956050552),(309,9335065933273747816608),(310,4686036001855554265096),(313,7748474768760792842387),(319,4990042280206309504225031604060308),(320,68010121097625910757654649),(322,50583239565341),(323,4685968447862754123823),(324,1148544913472413897),(326,454910295165706269),(327,1134990129024237692),(328,123155772334176),(329,990910679572619397),(332,42540468506037651948772026893160915100),(333,9408884439714115485872),(336,1139514621251829917),(342,127007083225174),(344,77078356160941475810156706),(350,138552828133500),(351,14832082995),(356,5172559208745083154613084496306308),(357,4021840607618468773892),(359,69823657410009289765077124),(360,1148538315999994006),(361,418863904819781661),(362,123708816728197),(363,1099008066954502340),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(370,1148557007093473442),(373,563017029201076269),(376,454910295165534213),(377,257522056647699684106539704326),(379,11953940565911115702276),(380,1013427027905683604),(387,1031444175261311109),(389,468430991934496847),(390,116558367064148),(391,4381525423837087609684344062410884),(393,105016045478050),(397,802216581217963559589350285382),(400,631424986976031819071848169606),(401,1139532215585316928),(402,563009333156831302),(403,486445391383175204),(404,1751958533525987372),(412,9003074083391570214949),(413,66498890031568349148127273),(415,1044962122311213191),(416,1035941177416278150),(417,8322211925),(419,1182081069604079713180101155827970467391127618),(420,1139537163924217958),(421,9445881507353757843618),(422,436899197472735261),(429,3959857188),(430,74357940935342691024519315),(433,139102583947304),(434,5172623585254309380679531505172630),(437,1026886689295245332),(442,986374640124461203),(444,13429792690595730858028),(445,633902378470230605124483653782),(446,140203236565158),(447,15053020595190753755202),(449,923326993851793540),(450,7969898751339095310469),(451,572024229798355023),(452,932334193106534532),(454,53332018634781),(455,986377388634980484),(456,468430992672546863),(457,68010194893611054184792209),(459,1008885487811174433),(461,8523368657784785150085),(462,9371959417022582866041),(464,8301998720048258031644),(466,3837314620635906121735),(467,9445795941160532385968),(472,42540427866933579254128202743440547976),(473,64080447601127274584899666),(475,66800826302577616448790664),(481,69827377635407),(482,8486515701484524347494),(483,69827377619015),(484,8449599695888791928980),(485,59926940852244),(487,38387453479846891496267846),(488,139102583947384),(489,954848891298914397),(493,1076479072627450006),(495,995412629462950021),(504,3984965149814021595209),(505,2150158270771006118245676999884844),(506,101553347930352102320373776),(514,77379554481079565491109928),(520,76473265967258962538922144),(529,1648386740299874350),(535,4686036000755170156606),(537,4501446957881608257557),(539,1139533865389334624),(541,68726724927524),(544,69219305198682468769243342),(545,990910679573102740),(548,8449622214436684669076),(551,9371972878885681029185),(552,77078356129417375983075356),(554,572013783363952705),(555,968391024383328288),(559,139102583947328),(560,571993587560425658023180025988),(562,999917878962077846),(563,1139528367697264668),(565,1013428127551529110),(573,65289853135172510507507753),(576,4362584081),(578,968378385436033159),(579,4575283464424686755886),(580,69825498677277),(581,1008892638194090080),(582,302090316577803481804960055340),(583,77380587552798587014054061),(587,77380661366789332052598982),(588,8523427206229543993549),(589,628947897159993720095716720790),(590,309513725204126660185438036000),(592,1108012517094449353),(597,65289853135170859361017897),(604,436891499951816733),(607,69827176177711),(610,17614360203194986091019809019274780693),(611,140200551743650),(612,2515281262251981731506388558430236),(628,9408979009808060620840),(629,76473561142190688398115016),(631,1135030266232471708),(634,309517049934625060001749147689),(636,140203236532443),(637,1148541614735728785),(645,20771337609746077662833545067477958688),(646,123705863176220),(659,17613609744132201508398340241426006020),(660,454903699102670889),(665,9445746397715736666272),(667,1148557005885292701),(673,563017027993190445),(674,9408879935014238273736),(675,122060287959250),(680,5704687621),(682,4686036001855420047430),(684,140204712976574),(686,15436906723),(688,1013431426018943096),(690,69823350833199),(692,1134987380178100348),(693,4464607518428148318249),(697,9408852910118408527992),(698,9445746394417000456352),(699,53332153114644),(702,3726571094802407170056),(705,9076653866060902113415),(707,1040453574143320214),(708,1153045214430691473),(709,1031448024156020871),(710,69827377741871),(711,1139534415615606868),(712,10134519894),(715,140204712960188),(716,4381522934052738601692297142878353),(721,563005484932964393),(722,1148544912062988454),(723,9335097462319832735945),(726,486445391383535689),(733,1013429776953229376),(740,77379554490087314836422684),(743,1108012517295775942),(745,3837251565841264443409),(746,69827377766485),(747,572013783632502857),(748,4362412049),(752,4538394495273078022217),(753,13429792686745225437225),(754,1639378441399271468),(762,1148545463832322223),(763,69827377799213),(767,1648378493358686254),(768,9408852905719019782279),(771,85768417050657),(774,9408884439714182652111),(775,29140413947945),(776,1144045712428351662),(777,4949492321115697447272464794386473),(778,9335178535360335151292),(779,436899746289295377),(780,65289632116567778966773893),(782,9445881522746249461917),(783,9371959419221404950654),(784,32947139744644019507281964),(785,9408879935006385561682),(786,5192928284428498133166724539195554),(790,1148557009576493229),(797,32039928803546089866297350),(798,702631369247563840),(802,572025878663061551),(803,1135035214705164388),(806,3800484196078147936288),(809,2150158270771006118245676664299552),(811,140202833797267),(830,1148536116775346377),(831,628933389016735290321900470288),(836,1148555905367113890),(838,1144052860663316666),(844,123705862881296),(847,609138438975003871660595593416),(848,7674566190327676338225),(849,3837377681477190885412),(853,8486042757544563851337),(854,2150158270771006118245676328681492),(855,9445872507300859060397),(856,118210252128422),(858,549711271869839665271319838870),(859,1153060608667254972),(861,544758907139085354416674603140),(863,8523358237),(864,1787980734951661572),(868,1153047412447191216),(874,563009334029361188),(875,954873078943883304),(881,70125999554385140944257157),(882,436900846605959197),(883,122060220809417),(885,414377898519330836),(886,1751958533056086060),(887,4464566976134219612168),(888,1842008532686258180),(889,3984965149814021595204),(890,9335065932173967360145),(891,1139548160047980764),(892,633901470742785173434417152207),(893,140204712960220),(894,468400752277233669),(895,8560262140434176311432),(896,89618654216292),(897,563003284903239712),(898,1013431426018943123),(899,4095636594410358423596),(900,125907840344228),(901,1026935627428962436),(903,1148541615004549240),(904,972894631259349149),(906,7969961827575354916999),(907,1099008066954502308),(908,314474552710721136029979852844),(909,3837386678229943779335),(911,572025876313808919),(912,108307600023572),(914,172883715272960446481429991568464832700482),(915,1139534415615606904),(916,3252519),(917,69823350775825),(918,572010484829118496),(919,1148544913673625776),(921,1783483730447679532),(922,1819512527466643500),(923,1842030525603495980),(925,50583239565332),(926,1040450275608535175),(927,3350833),(928,70126146709430938404036629),(929,14499618272979467206722),(930,126451958227008),(931,9371648620261259255829),(932,8560257638483816398993),(933,3837359656632179826705),(934,3252549),(935,3318085),(937,3837251556495415623687),(939,69825498677313),(940,534855084150575988102627770513),(941,1153061707238965410),(942,14942340130748496445506),(943,80273342496808),(944,14610298737421724516418),(945,9445881522749001294014),(946,32038969428721474560229382),(947,17114325164),(948,1148557009107083426),(950,3318097),(951,12684927108),(952,1040455223679312073),(953,633901772974222062693402279976),(954,8523595835),(955,1148538315932745878),(956,76775349870719781553152165),(957,1026900988382969956),(958,14899929301),(959,900800198816596040),(960,954843394345042004),(961,80273342496832),(963,1134987379439861884),(966,8275532635339926829490472726577196),(969,1143994578694602878),(972,963850593599782998),(973,1035908187637710950),(974,1008886589873487968),(975,77380661420849021664755887),(976,631417430045902520780191490146),(977,9334710100518767632471),(979,52231164903447),(981,436896997912944672),(983,9372053972820931428502),(984,3984965149811403989012),(991,3726625148993387438100),(995,563003283292266516),(997,53332488675368),(999,77078097834465200302645448),(1000,10134519872),(1006,1062976521022120100),(1007,7674624745370176069774),(1014,563003286044237856),(1015,1130533264211607716),(1016,1153061708313092311),(1017,127008694264015),(1018,69218973125751843936706610),(1019,1013427578130890780),(1020,4021858611570007154696),(1023,633901772974213054943921963128),(1024,1099004218328064201),(1025,923326994590113926),(1026,3800484189480675614761),(1028,1639378992027697196),(1029,8560320643241886785589),(1033,468429891147571236),(1041,414377899861377029),(1046,963856087936147489),(1047,468429891147571241),(1060,127008694149255),(1068,1148557009711014095),(1075,1026930674324283433),(1077,262463237560086321246666539012),(1079,262463237560086321248075939846),(1080,46733808017437),(1083,9039863975001919627396),(1084,13221855397),(1085,463926291520200745),(1086,119860593524856),(1088,80273342496888),(1089,139104663568484),(1090,125909182521477),(1092,108312768209028),(1099,3837377677628094717993),(1108,807209142769176605302465347656),(1123,554003234286264358),(1134,29140078370836),(1142,139653010940109),(1143,140202833797265),(1147,463922444504809545),(1149,69827377741886),(1150,127558852821167),(1151,68726255427661),(1152,3984965150914137202761),(1153,10134519928),(1154,1153061708313116883),(1155,9445804950009323200717),(1156,66498963579883003948712076),(1157,9445881522748330311893),(1159,9408839395470833500310),(1160,8523849820),(1162,1067469668241670228),(1164,495453140528439366),(1167,4685968447862754230310),(1168,1148557009174118615),(1173,119303454752840),(1174,119303454769224),(1175,1148557008301646014),(1176,9335151505515361149124),(1177,119302649348160),(1180,7933005284632488460420),(1181,1139528917520589001),(1182,1139534415615606848),(1184,9445881522748867313852),(1185,9335034403677772824780),(1186,9335097462319832735908),(1188,1153045214430568608),(1189,139646030585921),(1190,1148557009174143191),(1191,139104663568468),(1193,262470492037476332793191841836),(1195,633901773380059439514267467926),(1198,70125667499474967975755911),(1199,1153060606586618013),(1200,119305065381960),(1201,7969952819276588228755),(1202,139103724937380),(1204,88521222914112),(1208,69825498669118),(1212,9445872500154771898583),(1213,9224371956933029240979),(1214,1130522268155822230),(1216,68727664812061),(1217,55528894308372),(1224,572010484829143110),(1227,274854729019115366590001463342),(1231,9445881522749001547998),(1232,262472305868950137102397882384),(1233,2150190453584585897409895756611588),(1234,9002970490152766119957),(1235,69827377741889),(1236,15905824890),(1239,454914145604223049),(1246,9224480056518695862459),(1248,3837377660034230853670),(1252,9261238420729274294334),(1254,8412616064271777267732),(1259,238717721037144073),(1260,563017029335531597),(1262,563009334029361220),(1263,8389361747),(1264,68725651447876),(1265,126459139006569),(1266,382843355278901268),(1267,463926292795432998),(1268,108307600261140),(1269,69825297104947),(1271,3959857172),(1272,972894631259168916),(1273,9445881522749001547966),(1274,62870636653085369849487502),(1275,68725651185684),(1278,118207835963539),(1280,1139529467276443805),(1281,46732801359901),(1283,125357748330601),(1284,53332488675393),(1287,67626274054214),(1288,11073396756),(1290,68010194893611054185111712),(1291,9002984003701568995476),(1292,69827176415297),(1293,963836847690784832),(1295,9445881522747256512685),(1298,9445881510651621875888),(1299,2150158270771006118244577152737324),(1302,118761685827731),(1303,118207634505848),(1306,314470321470415540720478142508),(1307,3837386689776091471910),(1310,77380587521266241387438240),(1311,727940178934488086356751859717),(1313,9445746394417134690464),(1314,463922444504735766),(1315,8707854109071897624645),(1319,1035937873579024425),(1321,1153061709118496990),(1324,9408852906269715513494),(1325,1040457422433992870),(1328,9408852906269715611798),(1330,141302344679488),(1331,69827377668125),(1332,8301827554674377588872),(1335,69827377684545),(1337,1139534415213011092),(1341,8523358240),(1342,77380661402821425928437922),(1346,17282012711237326575327518455906025508),(1349,14942340133497879494722),(1350,1148541614803321039),(1353,51133398310982),(1354,46733808017428),(1355,9445881522749001416894),(1358,53332421550112),(1359,53332421550148),(1360,572010485097603104),(1361,1139532216055480440),(1362,9445881522747390746814),(1367,119860593524800),(1369,2515276312909971341079932716826660),(1372,2064491),(1373,1103499020117516429),(1375,8389361723),(1376,69827176046639),(1379,91883048187080092137390096),(1380,17614238548355979832402798062946484240),(1381,37480722203628425615786028),(1383,140203236565190),(1385,4464575992130506661895),(1386,262470492148165809933201719312),(1388,1031444175731146949),(1393,1148557008100319422),(1394,468429892288651341),(1396,887266307975061545),(1397,468430992873758767),(1400,3837386691975785865248),(1407,69825297129531),(1408,141295700901952),(1410,564563529583925776382690467982),(1411,1148544913740849353),(1413,3099179116718851145732),(1416,69823350923296),(1417,108312969494662),(1419,4362559520),(1422,68725651152941),(1425,4362461201),(1428,1148557009576755388),(1429,972895731106521223),(1431,9371594577064388534304),(1434,139103322153120),(1435,9445804952206936744081),(1438,5111771402567281864138860839272596),(1444,1035953266741813289),(1445,269902968788186869195566759980),(1447,1153049061915754605),(1448,563003286044188704),(1449,8389353557),(1450,14905446628855839596585),(1452,981902380337037398),(1455,9408879931166014644374),(1460,68725986992196),(1463,113261375807631),(1464,119860794826872),(1465,77380661366798127675728034),(1466,121502545199136),(1470,563003286043754525),(1471,1139534415213011140),(1475,999917878962102407),(1478,69827377872990),(1480,66498484090639526938181777),(1486,53331616145440),(1488,468430992672694351),(1490,1148538315999994054),(1491,53332622778385),(1492,9408947490108965724358),(1493,5172623582532897679568863211782182),(1494,123709958054086),(1499,8389492795),(1503,1153060609606852828),(1508,4990042282926429514369593045598345),(1509,1044961021390258340),(1512,1153060607593250989),(1515,126457259958377),(1517,53332488675408),(1518,86321663098920),(1519,53332153073729),(1521,9076770979996407218326),(1522,1153052362329686097),(1528,563003285842878496),(1531,9445881507353758081184),(1533,8449631216137508806790),(1534,68725986992195),(1535,9003056068993060733060),(1537,563000534513369133),(1538,9445746397716005183689),(1540,9408852909568585629841),(1541,8302034753247350694048),(1546,16912982191),(1547,8302025743298712903840),(1553,4362584093),(1558,3837386691974174941191),(1559,1139536614907412668),(1563,70126220946839223790018693),(1565,9335065929974743187604),(1567,9076770979996205965462),(1569,1139548709065031835),(1570,9002984002601856114836),(1571,292768063391268881),(1576,53330676531248),(1581,139102651064477),(1583,12818587713),(1585,77380661308244735987212496),(1588,1013428677844263047),(1591,1148544913942175945),(1593,127008023060627),(1595,7969930299079227113605),(1596,9076798003793396162695),(1598,544996034964398118),(1600,7563957791726800871560),(1605,53330676416541),(1606,53330676531229),(1608,1107983376009314367),(1612,6510092350),(1615,69823350833169),(1617,968378385436033174),(1618,572025879535558743),(1628,9445746396616023679136),(1629,68727664812117),(1630,954875284611965093),(1631,4362469423),(1632,1153045214564909201),(1634,69219305180665321144688788),(1636,544994935452770340),(1637,123314344747336099095494722),(1638,4464575992129231691817),(1639,4464566976134219472937),(1644,1139532208202579996),(1658,463918595878494230),(1663,139652338819167),(1666,9408852905719624155286),(1667,9445746397714998100125),(1669,8191327264454791561351),(1675,53332622811168),(1676,119311306784854),(1679,1144037465621504206),(1681,8523620417),(1682,262463237744553761983627837444),(1687,1026938368556441637),(1690,1008926177124515936),(1695,563003286044024861),(1696,122060287959187),(1697,9445872504003733618864),(1699,8744747577974843482260),(1700,572004986935435337),(1702,7933005263191206428817),(1706,68725181423645),(1709,563003286044188737),(1711,120960574890117),(1714,66498963746517840032841861),(1715,122604070346814),(1725,2150190453584401461496005454520324),(1726,69827377856604),(1736,11879309377),(1737,35738288988177),(1740,534850247008262334054359171206),(1742,1013431426018943040),(1744,68726725238869),(1757,14905446628855839531040),(1765,1139534415548457120),(1767,1153045214430568605),(1768,1148522370530853014),(1779,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506578 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4075c6331805 0x128c01188171976 0x1b440d88150062 0x206c2df80d0815b) (w 0x422068c06d0d1e 0x141c12d84fd0a0e 0x128c40b88111042 0x207c5eb802302ee)) (q (w 0x2054056803101a2 0x203c036881b104a 0x8c1428816815b 0x34427487c881a3) (w 0x209c01884a300c6 0x205c05683431032 0x10c31d40ad8046 0x2a6054881a81a3))) (q (q (w 0x1b6056882900da 0x18c2c080ed1421 0x195427683b5075e 0x11e408a854705a2) (w 0xd8c3e4806d102e 0x8c01884ef0cba 0x348c41486e509ee 0x634011852f102e)) (q (w 0xf0424e40ad8f92 0x42427488268213 0x128c29f85391022 0x20a405681870062) (w 0x282440c40ad9a46 0x203c01884a3015a 0x2b4097881a815b 0x195c442875e8213)))) (q (q (q (w 0x206c2c580df1052 0x1b40848819015a 0xc0c63b40df904e 0xfe4235810f0ebe) (w 0x137426682010146 0x162c23a80310fd2 0x42440c80ad1036 0x11aa018c0df00da)) (q (w 0x133c051806d822a 0x146460540ad89be 0x43c3af809b0146 0x6540568c1708f2) (w 0x17dc38c409b97ba 0x1b8440788270566 0x146405183950eea 0x20441b0854b09ee))) (q (q (w 0x20742028c1708f2 0x20a4516881f0062 0x4b43af8c730cae 0x11e45ee809b070a) (w 0x203a04dc0ad032a 0x20a427b86e1018a 0xccc089860108ca 0x65405684050136)) (q (w 0x4541c2409b88f2 0x26c05440ad88f2 0x1a6c12e8b688153 0x25ec3af40c58966) (w 0x37e333852318f2 0x17b44af879f0541 0x2b406f80a3080e 0x209c36d868103a2))))) (q (q (q (q (w 0x20a43338063018a 0x8c40b87e90152 0x206c23c8031103a 0x1d5445440a98136) (w 0x13dc41387431242 0x14fc29e84b30962 0x2bc422688111042 0x20742ab8023102e)) (q (w 0x108c0d440ad8062 0x37e3a187550f1e 0x2a7457880ad15ca 0x207c4f185571646) (w 0x209469188290486 0x5ec0c9880f0f52 0x205c40888210152 0x1134018881d0046))) (q (q (w 0x2a604d881b068a 0xfac5918a9d01bd 0x278c2ab853f15ca 0x348c4148243103e) (w 0x8c40b88111042 0xd142268031103a 0x2e8456440ad904a 0x20844f1853f15ca)) (q (w 0x155c01188171022 0x37e018881d103e 0x348c06f82431051 0x203c1a28187015a) (w 0x2a425180ad904a 0x125a04dc09b1036 0xbc2054c14f0c12 0x1fa429b40df81de)))) (q (q (q (w 0x2a942f787668213 0x28c26a85230d6e 0x1b6c0e8810912be 0x28c5b488268147) (w 0x26c018881d0dae 0x209a051c023102e 0x42601188170baa 0x1d5431787250275)) (q (w 0x2b2c3a189010ada 0x10c3c4412f8962 0xd442b683170bca 0x4bc0c583e70c5e) (w 0x5d4565412f8962 0x6e409786f302d2 0x20444108a951026 0xc440e8a9f089a))) (q (q (w 0x281c0318023102e 0x2054018881d0dae 0x20a4084868f0046 0x28e412809b0146) (w 0x65423b89790ee5 0x2092084c8270dc2 0x1bba097c031140e 0x10ca09dc357077e)) (q (w 0x27842b1869104ea 0x205c4ee8813152a 0xc440e80230dae 0x424406809b025e) (w 0x5cc04dc0a31036 0x206c25987ca8147 0x26c40c83430146 0x51a04dc023102e)))))) (q (q (q (q (q (w 0x1304049844d023e 0x1f2401188170686 0x18e450140a38136 0x1a44074109887a) (w 0x1a6051881908ea 0x205c0348a67104d 0x1a604d87c90046 0x1e8405181151031)) (q (w 0xa2440f89e30aae 0x207403488290a3e 0x209405188190062 0x1f24438806280d3) (w 0xc440e86d70136 0x1a60348023102e 0x2a7c10680cf1595 0x14fc1f383ed0d46))) (q (q (w 0x205436b812f07e2 0x12d4018881d1022 0x1f240c68023102e 0x2b440c40318136) (w 0x8c40b84b50146 0x206c018809b0f92 0x20a2034c80f00d2 0x1b8436f882714ce)) (q (w 0x26c3e48023102e 0x2b4018406980d2 0x203c034881b096a 0x26c3e48023102e) (w 0x95a011c0a31032 0x16f43a940318816 0x26e59a83d080d3 0x255a051c51910f9)))) (q (q (q (w 0x1d3418d40ad8682 0xf3a067c7611342 0x47e1e185fb0a22 0x4be55f843513dd) (w 0x46e2858b9d0235 0x51e2e184130439 0x11a0b4c297054d 0x861ab83510042)) (q (w 0x11e4578093117d 0x2d62049c0ed0211 0x52c594824905ca 0x197c26c84310ff6) (w 0x19c450c41098dc2 0x1b840c788bf177e 0x1384416414b909e 0x13dc427814b02e7))) (q (q (w 0x22fc53d884e8297 0x9aa0bac6e1031e 0x52e0ba84090296 0x2d6420881db0305) (w 0x2efc34186850296 0x179c42786e10ff6 0x213c0ba817302ea 0x63c45f884f01aa)) (q (w 0x6644a440d58dc2 0x5ce2ec80228297 0x22fa0bac1990f6e 0x2cd4084817b14f6) (w 0x22cc69788128213 0x227c17485b700c6 0x354459888d0212 0x5d46e541099176))))) (q (q (q (q (w 0x21620bac109041e 0x22fa0bac1750cd2 0x2c3eb81750d7e 0xc3c38a41098212) (w 0x19632a806482eb 0x5de4338a5b149d 0xd0a0c1c2ad08c1 0x16e4001405f80be)) (q (w 0x22820c4c77b0f02 0x12ec34d418f8a06 0x6f62f586288353 0x80627184d10031) (w 0x11e42268c730305 0x8360da86d48307 0x2d62107cccf0045 0x32a10ec49509c6))) (q (q (w 0x6ac1864027804e 0x434088801f1112 0x32e0c38396803f 0x1edc3e080490f69) (w 0x1644024801e8473 0x96e3f786b884af 0x1e6423c820f0efd 0x1e64069877b0f46)) (q (w 0x11cc069420f8f46 0x1e64107878104bb 0x1974498420f8f46 0xa2600882d884d7) (w 0x1fb214bc6df18c5 0x19bc648429f8292 0x12c12e8798854b 0x9763c380111102)))) (q (q (q (w 0x165c3c98d230f05 0x19742f385810ede 0xa9e3c3828905be 0xa9c008820f0f0d) (w 0x1e7423b80d2841f 0xe3c12e8943041e 0x441c483830f0e 0xe241c1838f10fa)) (q (w 0x147c116420f8022 0x2860c980a0845b 0x12620d1c6df0345 0x11e438a425d8702) (w 0xab633387ce854f 0x13aa15ccb510685 0xa8c11242d98cba 0xb9e36f834a844b))) (q (q (w 0x1882079c66701e5 0x2d4c1a142f18b96 0xbfe2e6899685eb 0x1d62186c5cb1695) (w 0x8bc143430f88f2 0x960748024850f 0xec2197c00f1ac9 0x19cc25f434b88b6)) (q (w 0xd660c9859886af 0x4ea1b0c6db0c49 0xc7c08f413b8b6e 0xd8e23b8116823f) (w 0x356a107c20f00c5 0x269c3c9436789ee 0x83c6ad879d1a0a 0x13dc3c182dd05b6))))))) (q (q (q (q (q (q (w 0xb7416d859108da 0xdb63378781089a 0x7721b8c7f90079 0xdb61b685bf0b8a) (w 0x34c40584770f39 0x2ffc3308781041e 0xb7c144836d00c6 0x212c0a9884c81a7)) (q (w 0x19945d4436d90a6 0x11e41b3846286ef 0x83c00187990cce 0x8a1b3c2db05ba) (w 0x1e6c3c183670b66 0xd9e16f82db06ee 0x18c01185ab08f5 0x1e040a9847f0ef6))) (q (q (w 0xb7c1bb879b06ce 0x2c2a16dc2db041e 0x269413e43678976 0x54c3bf4383849e) (w 0xe262dc85bd0ef6 0x44069847b0ef5 0xe24107879908e6 0xd9c3ce438f8046)) (q (w 0x9a423e802902de 0x20bc2d1827d0c72 0x83c0da808108f6 0x269403a40298862) (w 0x6b42c085db0d36 0xa43bd86610706 0xb7c144801105ba 0xe3c0118389041e)))) (q (q (q (w 0xd8c3cc402980c6 0x2da20c4c55f0312 0x1c0416d428985d2 0x16f43bf85d50f26) (w 0x83c01487810b66 0x1e6400880d285b7 0x1e0416d800301a7 0x34a16dc77b0052)) (q (w 0x1dec16d879d0092 0x624069c0290f02 0x3143ce41898052 0x1e0410780d30312) (w 0x220401180630052 0xbcc31c816e8053 0x5240ac40d384ee 0x29a20a4c53f0782))) (q (q (w 0x4e44b04159832e 0x1ad20c4cd191156 0x1134403889912c2 0x1a6a0cbc38b0702) (w 0x1474051420f8966 0xb6e36d861c8147 0x7400c80130051 0xb765458734803b)) (q (w 0x14e06380530185 0x1b04000806f147d 0x12c44540018e52 0x31e159842e80df) (w 0xb2216fc3df0205 0x19f416f8ba509a6 0xd8e2dc847a8593 0x196432a836508c9))))) (q (q (q (q (w 0x45433381210662 0x4de09b827286cb 0x151a139c11505a1 0x10941398d350a4a) (w 0x232a139c8a11162 0x23040318c5b06c6 0x3fc2128c450cc2 0x228445882730046)) (q (w 0x1394182844284e7 0xd9e1848a16860b 0x7021c1c8770885 0x171437f43898ef2) (w 0x19424d42fb85f6 0x19633581cf067a 0x2f8a0dfc425037d 0x232a02ac05500b2))) (q (q (w 0x1134464843714de 0x16e44e0438f90a2 0x8c1268cbe872f 0xdf446043a990a2) (w 0x23dc0b887a68757 0x1a24190417199ea 0x7543ee8acf0bd6 0x5c4461837d03a6)) (q (w 0x19a4428844d0ffa 0x54c447838f119a 0xdf40b888c28643 0x21441c788cd0506) (w 0x1bf41698b0a8507 0xe8c17882530412 0x10ec127835b04d2 0xc840d6816f04ee)))) (q (q (q (w 0x54c44785bd0506 0x232c42883a90abe 0x228422688c9086e 0x177c69242838046) (w 0x5bc1ad826905da 0x204417820d1256 0x21b42dc8363036a 0x10dc46583a9118a)) (q (w 0xb4e450844d1192 0x8c16982831181 0x2e8418f831a8507 0x1d3c44788c3149e) (w 0x1e2c0a987dd0eba 0x6b446085db0746 0x20434a86971012 0x18d420f82770c1e))) (q (q (w 0x228414186390c62 0x232c01188c510da 0xa0e22688c9086e 0x9d60d782750919) (w 0x74c10386890069 0x1a4413a835b05e2 0xb7213ac8c30ffa 0x9d421d8bb7035e)) (q (w 0xc4425e845309ee 0x180c1be8acf13c2 0x16cc46088c30e82 0xc20c85a90b72) (w 0x2334462886d0506 0x232c01183a9071e 0x18c464844d086e 0x6d41d182f084eb)))))) (q (q (q (q (q (w 0x237403a89f713de 0x8c13a806304fa 0x232421b88cb0752 0x18bc34a4275889a) (w 0x2e341c880168507 0x155c51a86c51232 0x6e42b740178ce6 0x156c13541b98bbe)) (q (w 0x31f4262898284d7 0x21b446080f50102 0x2282169c8c3118a 0xb4c37d803b09a2) (w 0x17e43ad8451040e 0x148c3f88aa514a6 0xb4e34084370ffa 0x9f40da803b1181))) (q (q (w 0x34d412488a101da 0xee21b81d105a6 0x34d401d82db0fb1 0x7443fe883705a6) (w 0x8c01dc8cb086e 0xb76142884c85a7 0xc8c3e684a309a2 0xc7e03181d10df6)) (q (w 0xc7c557824905b9 0x1bec19187cd0946 0x1dda16ec06303a2 0x243a18fc341021e) (w 0x148c18f8479021e 0x1baa087c585085a 0xc7e0da80ed096a 0x148c529810f10a9)))) (q (q (q (w 0x1f32087c1d10d02 0x18c426831f05b6 0x8c0878aaf0492 0x4416e81d110a6) (w 0xd043bb410f8052 0x148c21586e7022a 0xc7c407432183a2 0x214c426838f8f9a)) (q (w 0xc8400982db0492 0xe3a009c01103a2 0x924426806305b6 0x1fc400c832190a6) (w 0x242a1c7c1d10c06 0xc8c1bd42018402 0x804426831f0f9a 0x6d408c8cc90bb6))) (q (q (w 0x214c1c788550046 0x46616e801103a2 0x80626e84cd0039 0x184435782630c51) (w 0xc8e5e8875a863f 0xc7a1bdc48f10f1 0x2a3400441fd83fa 0x2623b80f3052e)) (q (w 0x3cc14b8a8d0b75 0xa143f2431f88ee 0xe461ff86f8871f 0xea6442858b0051) (w 0x23a1d6c5bf120d 0x180c14d808f842e 0x18ac0de85c68763 0x153a0dec3ff0c12))))) (q (q (q (q (w 0x18a21dac4cb0a36 0x21321e0c4090be2 0x9d445843c39436 0x39c21a802084eb) (w 0x5260a485388043 0xf3600882db0fa5 0x52643283d30291 0xb4a0d2c3e70349)) (q (w 0x721e7c8cb0db6 0xaa4611423f847e 0xf4e08482bc87a3 0x721ebc4df0039) (w 0x3cc1c881950a66 0x3ce28f86df08ee 0xb7408c8013021d 0x4e35e885d1602))) (q (q (w 0x7429184d50645 0x1b6c0e882db0a6e 0x4660e88200821f 0xb6e4f782f100e9) (w 0x21343ea818d0291 0xb1c1858a268293 0x82416687ed162e 0x63c0c38bdf1a2e)) (q (w 0xc8e4508865114e 0x137c26780a90039 0x1b7c60284750022 0x2443fb40a98a3e) (w 0xd360c6834c8123 0x21720a4c1491159 0xf7e42588530512 0x25021f1c2d90df5)))) (q (q (q (w 0x199436d876906c2 0x1fc455743618c06 0x217458081d10642 0x72190c6030d7a) (w 0xec430683e98812 0x1b7c28f8a530c9e 0x73403443b189f2 0x374412381d687df)) (q (w 0x2e420ebc0610db2 0x10c43542478326 0xd940ea82408087 0x1eb404c8479010a) (w 0x32ea120c7cd1096 0x17042d343658cee 0x19440eb43f18ab6 0x147c3338a6114b2))) (q (q (w 0xfe637e882283af 0x1d721fec7030235 0x84654e8211173a 0x10163e9810f1135) (w 0x6cc077802b13c9 0x101e0c382cc8057 0x6c415e4411879e 0x107664583ce8363)) (q (w 0x4e1a18013109d 0x2c04169885d0ab2 0x43c3ed42d38d7a 0xaa420882d2884f) (w 0x223a208c4111056 0x1041f7848b1a9a 0xabc0218de687df 0x9940e386b08853)))))))) (q (q (q (q (q (q (q (w 0x10be0d7860f03c2 0x1a42be81c70755 0x230c6a6888f00d6 0x10a402083ef0916) (w 0x32c3ec8115085e 0xb34002817b030e 0x8c6aa82a90aa2 0x32e22681330822)) (q (w 0xeae4478c6f1181 0x16cc2de85b91186 0x9d401184070196 0x200400e40cb880e) (w 0x32c203883687df 0xb2c0d2830c8197 0x1a6c127839f035e 0x12cc2a88b6916a6))) (q (q (w 0x12cc2d18005080f 0x214c637884a885f 0x16f42dc88550867 0x10bc01144378b66) (w 0x8c4022442f9056 0x1160da89c103ce 0x214420880cb085d 0xe7c17840cb8196)) (q (w 0x12cc1bc8b688463 0x1a5425e82f086f3 0x194411b44118d2e 0x1b7c333851f0da6) (w 0x10ee065842f8552 0xf4e065804907a6 0x1c1e285f903d9 0xac021823b0da2)))) (q (q (q (w 0x104403186710c5e 0x12443486df0552 0xaac01180cb0cd2 0x10a2003cde7055e) (w 0x37c4e08045039a 0x4cc6f3872900c6 0x10ec003802310d2 0x32c024813307a6)) (q (w 0x1cbc2e1808e800f 0x103c36f86030476 0x124217884e808b 0xfba003c0cb000e) (w 0x293c31f864f0d0e 0x147c1d886d31692 0x1b7c01180110cce 0x2232047c5a9016e))) (q (q (w 0x16f404783c5008a 0x11601180110b66 0x1b7c333851f14f9 0x37e084884e811f) (w 0x137c04c80e1006d 0x18c11c83a111ba 0xb342ec817b02fe 0x8b4427802301be)) (q (w 0x81c04786df0eb6 0x32c0248045000e 0xf3a003c0110552 0x1c162408f98a2) (w 0x426169882a8197 0xac1b289a31755 0x8c41584b3027a 0x211c00181330cce))))) (q (q (q (q (w 0xdf42ed861283db 0x8c1ef86930b7e 0x19c458384b30d1e 0x180c05982210c7e) (w 0x42442881ed10aa 0xe5c20341ed8196 0x4f401583651346 0x71c034402b8966)) (q (w 0xf7c3c6837d0de2 0xd1414483f9034a 0xf9401588550482 0x14e429a817b030a) (w 0x12cc4158d55027a 0x4cc0118851108e 0x32c084868f0006 0x149400e839509ee))) (q (q (w 0x2152034c1ed0a46 0xae01180050056 0x4a047c007011d 0xb7441580110642) (w 0x2c0401d801390ba 0x23e01186bd011e 0x2d7c4258289080d 0xc09981150056)) (q (w 0x2f2015c02317fa 0xac03140bd80d6 0x17c459b87ac8057 0x1b3436584c7030a) (w 0xf942918525003a 0x13dc00885350a72 0xb1442884b30056 0xae0348007011e)))) (q (q (q (w 0xee01d86db1195 0xac4278c511161 0x213a003c003000e 0x93a015c0030026) (w 0x8c0d7802b0966 0x1c06588511056 0x216406d823e800f 0xae28f86670dbe)) (q (w 0x4645298c05063d 0x1a628f86df0d02 0xe442e4408f90ba 0x1a428f86df08ee) (w 0x213c415808f1aaa 0x1c065800300d3 0x31bc1f1889a800f 0x2c1c320836081b7))) (q (q (w 0x4406d886711ae 0x8c2dc85bd0b52 0x42621b802281b7 0x16e4428862310a5) (w 0x42442784190046 0x1c06581098e8a 0x11d46a083a88197 0x2d2452781ed8a3e)) (q (w 0x1c01185b3078a 0x103c5b9423f8196 0x8fc30183b1111a 0x8c2de85a90022) (w 0x1c02480450dbe 0x23437d40078196 0x84439a404595c6 0x36641b7408d8556)))))) (q (q (q (q (q (w 0x214209811508f2 0x23402084050b8a 0x1143f287c30852 0x4cc00882c10aa2) (w 0x14129824d04b2 0xc3c3a44045871a 0x2362e28413022a 0xc01d80451931)) (q (w 0x8c2065c023000e 0x12cc1078b69157e 0x77c18a8352841f 0x4bc1ad83a3061a) (w 0x141298bb7157e 0x18bc616412f96a6 0x4bc39984110086 0x15440028253049a))) (q (q (w 0x8c625e82da825f 0x1f64097808d111d 0x355410788c30f72 0x94c12682590abe) (w 0xec62f80ca811b 0xc0998011011a 0x2360318023000e 0x32e376878506f1)) (q (w 0xea107c4b3157e 0x32a009c0230026 0x12cc55f8007163a 0x1a5c46388548197) (w 0x32c114822f0966 0x32e0018133000e 0x214404680130abe 0x109c46b408d811a)))) (q (q (q (w 0x99c1778ab28453 0x6d4040882f0c6e 0x8c11fc24d045f 0x441c68229000e) (w 0x234011803b00c6 0x1db40c383f48483 0x2afc47f828916aa 0xc09984b3041e)) (q (w 0xb06129824d04b2 0x168c169c43504f9 0x20dc46080f5036a 0x1c01182410582) (w 0x168c065408d811a 0x214441584b30046 0x18a046c08d0026 0x8fc03140cb871a))) (q (q (w 0x14dc2cb81f501eb 0x4415e80cb0fae 0x8c001884f000e 0x83c062806283eb) (w 0x22c4126825303ea 0xc099808d109e 0x350a046c0070046 0x83c47040c58db6)) (q (w 0x94c3de8413018a 0x230c46d8259049a 0x16e45a48a4f0e8a 0x8c04685a90b66) (w 0x83a046c0070496 0x3162598b1d049a 0x18c64c82a90089 0x1160118003000e))))) (q (q (q (q (w 0xaf40fac65d06c1 0x23400885bf008a 0x103466787ba808b 0x17b45128629079a) (w 0x1b6c0e887f1003a 0x180c003824b0046 0x83c11788d6841f 0x1140468259071a)) (q (w 0x18c0038023049a 0x8940a3888c841f 0x131c0658467199e 0xaf403187b71166) (w 0x964022820f0362 0x1c12580230022 0xc04686030b0a 0xc009884e808b))) (q (q (w 0x4c022803a8027 0x37400e40138046 0x2d2022c63f0d0e 0x148c29a801d07ca) (w 0x17ac0b640b589ee 0x1a1c3448045003a 0x2d400885f50166 0x180c25985bf01b2)) (q (w 0x116003824b011a 0xd541a884fd0179 0x189c0d283e50a6a 0x11426384330bd6) (w 0x180c1258011027a 0xb0442781330966 0xc01180070026 0x2b3c18885bf0abe)))) (q (q (q (w 0x212a022c063011a 0x23442982890486 0x1c00982c1109e 0x11602280030046) (w 0xd4c0ef806b0a4d 0x27da05ac0e70e82 0xc442a880b50462 0x16fc56780630756)) (q (w 0x934462886d0abe 0x20ba05ac85104a6 0x2f60da85a305a6 0x1c05a88c1106e) (w 0x22c404680230026 0x22ca009c003008a 0x4406d82bd03ea 0x11601185b90b52))) (q (q (w 0x2d6009808d0686 0x2d400985a90375 0x32c46880c48197 0x8c00380130b72) (w 0x2d60098109016a 0x16e405a83ab04e9 0x8c04680130b7a 0x2637d80088027)) (q (w 0x4641c784cf07ad 0x92c0de80090946 0x4c17380070dbe 0x2600981ed0022) (w 0x235c11483d1125d 0x18c00980110012 0xec44a686468013 0x4c00880090c06))))))) (q (q (q (q (q (q (w 0x22cc06a82bc8013 0x2600980490012 0xd142d685c7169d 0x3d4011408d8abe) (w 0x213a004c009000e 0x23e0098049011e 0xf1446781190df5 0x16cc2dc804511c2)) (q (w 0x124011808f0012 0x23bc3d940098026 0x23bc3de40458026 0x1c12c8045025e) (w 0x11600480230026 0x1f6c047c5eb074d 0x355417380450152 0x1b7c003824b0022))) (q (q (w 0x4c02481330012 0x2f4031404580c6 0x11602280230012 0x1b7c3018905046d) (w 0x11602280130a3e 0x224c467808f05cd 0x16cc2de85b90762 0x8c00880450b52)) (q (w 0x4c36f80070496 0x2340978062808b 0x8b2046c8b70496 0x25240988085076e) (w 0x92c0cc808d111a 0x105400486df0092 0x1c01182590472 0x2360098045078a)))) (q (q (q (w 0xba44a980670275 0x36845db815911fe 0x176c11188b30122 0xa6c314888d0b7e) (w 0x92c04686030e5e 0x934004868f0dbe 0x12443488b704a6 0x9640228239082a)) (q (w 0x2600980070046 0x16a42d9829b0789 0x11411c84150012 0x1c125802304b2) (w 0x4c02480690026 0x82411583fc800f 0x61c64c82ab059a 0x22b443288a700c6))) (q (q (w 0x2600388a1000e 0x43c57183d10fa9 0x67c3da40138022 0x454004888b012a) (w 0x228400981490022 0x2bc2004c0070046 0x4e4a982f10506 0x12a4575864d07e5)) (q (w 0x228c20e8c230162 0x22b408786fb0faa 0x8c43288a70022 0x128c00388a1030e) (w 0x254c3268012808b 0xb1c0c3829f055e 0x2c5c0038865114e 0x11401181870162))))) (q (q (q (q (w 0x13dc0c385391a2e 0x1c45288a10012 0x1b6c62f8a968013 0x4e33480071142) (w 0x227c022c3231149 0x1c0048013115a 0x2b4c179401380c6 0x345c25186fb1146)) (q (w 0x1c45680230a72 0x27cc2fc805b030e 0x22b436d84f70cd2 0x76c5f24069800e) (w 0x7e42f787b517be 0xaa415d86cd098e 0x18a046c6db0022 0x2294456808d00d2))) (q (q (w 0x4c0228023000e 0x2400388a1113e 0x43c3ea400980c6 0xaa4046889f1846) (w 0x4436d8559133e 0x46a009c6030cca 0x222c25b80458556 0x8843388b070d2e)) (q (w 0xb34154824d0166 0x21944538209058e 0x2400988ad0c06 0x61c00380231142) (w 0x227c03180071142 0x6d40694069800e 0x13d468b82f1011b 0x19c40c786950556)))) (q (q (q (w 0xb1c12682a90166 0x21944538209059a 0x2400988ad00d2 0x61c00380231142) (w 0x1a603180071142 0x228c31385db0419 0xff44458c6f0b86 0xb3420682af0496)) (q (w 0x2c5c00e8209058e 0x229c2928523030e 0x1ed4004860310ca 0x1c01188a1033e) (w 0xefc5078808811f 0xca44a9808d0f0a 0x345c29e8b1709ea 0xb1c166824d053e))) (q (q (w 0x13dc43288a70412 0x227c0c380070046 0x2400988ad011e 0x1c03480231142) (w 0x934243400980c6 0x2043ea8267014a 0x176c1cf86b70a6e 0x228c66681b5064e)) (q (w 0x22b442c858f0df6 0x2436f80070022 0x1ed2034c6690046 0x2400385d911de) (w 0x277c0b8408f8046 0x3304604892b0946 0x2436f852f0332 0x1c01185d90f6a)))))) (q (q (q (q (q (w 0x320409582148123 0x5ac01240958332 0x228a012ca450d82 0x94445808d0d92) (w 0x92c6f380950faa 0x229c10482cd058e 0x961ca85d90f6a 0x9dc13c81b31615)) (q (w 0x291431c84210216 0x8540a5892b0766 0x940bf87d509be 0x13dc290851b0502) (w 0x14bc2ec87b50122 0x1a401180090dbe 0x22940478007113e 0x1ada012c063000e))) (q (q (w 0x163c00e83c10626 0x21642ac876902a2 0x13e430186690dbe 0x19c44d4862880d3) (w 0x180c3ad8a5304c2 0x5bc6118b0a811f 0xbb431c82691bce 0x20413e85df0002)) (q (w 0x6d4106808d105e 0x227c1ca83ad1146 0x13dc290851f003a 0x17643da8415011e) (w 0x161401186df114e 0x1a445684f90c06 0x1c0088009004a 0x1a84166400980c6)))) (q (q (q (w 0x2140c98187048a 0x524567832d06fa 0x4c0cf87b50826 0x16cc45285b91146) (w 0x8c00485bd1116 0xeb400e4013800e 0x9630186df09f2 0xcb401280131141)) (q (w 0x229444588a3159e 0x242d985bd0b72 0x1c42680070046 0x263a7831a800f) (w 0x53a009c18d0115 0xb7c164893912c6 0x96008867d08e2 0xb34163822b0089))) (q (q (w 0xc345db40458412 0x1df4003406983d6 0x23e33083668117 0x2302048c3630fb5) (w 0x256238815306c6 0xa7c58b8b9d0ca5 0x40401440a98e06 0x2d656c83c88167)) (q (w 0x1160228b7d0f99 0x2d42218ae911ad 0xfca05ec47301fe 0x107461180b1049a) (w 0x74124885c818b 0x1c04585250a46 0x1f9425480c48197 0x14e45ce84a3017a))))) (q (q (q (q (w 0x13dc47480cb030e 0x7412483950a3e 0x1c04585250a46 0x2f601185bd000a) (w 0x2d4062c47b10a5 0xe54054804501fe 0x2ae427b85390946 0x7412480230b7a)) (q (w 0x11cc04585250a46 0x11605e8005000e 0x24240f98b6f0fbd 0x26427280ff006e) (w 0x61c3d687cd081a 0x5ec00e8ba70302 0x74124804509ee 0x1c04585250a46))) (q (q (w 0x1984622404580c6 0x11ec16d88c101c2 0xb3415782530076 0xe542128851058e) (w 0x148c00e806308e6 0x8c2de80070a4a 0xee045851f008a 0xec0bf82730fb1)) (q (w 0x10c4226847310a2 0x22c28f8045000e 0x116124889a8077 0xb3415782ab1565) (w 0x4844708557058e 0x217446b85b9036a 0x1094022893b02a6 0x1494291801d072a)))) (q (q (q (w 0x116003803b0116 0x3fc18283631121 0x2d45be87d2816b 0x1494291801d09ee) (w 0x1c239803b0116 0xbc434d40b5808a 0xb3415782ab04a6 0x24425d8363058e)) (q (w 0x2d43888153072a 0x1494291801d08e6 0x24602280070116 0x6d405ec4bb049d) (w 0x10c4048836d0f9a 0x11cc05a87110076 0x22c2928523003a 0x1160118045000e))) (q (q (w 0x212a048c1870c0d 0x11c438840b5830e 0x1c0228091016a 0x22c2928523003a) (w 0x232a022c0630076 0xec447893b012a 0x1494291801d000e 0x8c045851f008a)) (q (w 0xe343f3403b80c6 0x1dc4574045915e 0x3dc07e879280ef 0x348c01d88288117) (w 0xa944f54095901e 0xaac6dd40b584ca 0x4cc64c81870422 0x254002885f089a))))))))) (q (q (q (q (q (q (q (q (w 0x200c0ab40cb8076 0x23f40f780390542 0x19742ad85bf05ae 0x1a8a069c0110bda) (w 0x348c06540d5836a 0x34c65e82d681b7 0xb644b285e70cba 0x96c113895281a7)) (q (w 0x4432e81ad035e 0x332c010872104fa 0x8625884a50946 0x17ec18a862f0ad5) (w 0x179c01040dd870e 0x28d408389528043 0x214c010885c81cf 0x7340f140218966))) (q (q (w 0xd3c0f340f580d6 0x3d40ce81c513ca 0x27c07381af0042 0x12c425288050a12) (w 0x113409980051996 0x25406580dd01b6 0x3440d780f48043 0x124a068c76101ce)) (q (w 0x106c33c897102b6 0x14d429c83ed01a2 0x3740108509013e 0x11340998095000a) (w 0x6bc56340218196 0x13c3a581e303ca 0x10d40ce806b06a6 0x14240af863304f2)))) (q (q (q (w 0x332c3ae873f0f2a 0x12c4252844d0266 0x21740698854809f 0x5ec44b80d190a6) (w 0x13c28283e70a7a 0x32c04a80050966 0x32a027c02101b6 0x5ec06840f58a12)) (q (w 0x35407a85d50a72 0x25406d8021009e 0x348c44e40218196 0x84425804f8076) (w 0x12d469187cc8043 0x256010803b00ee 0xec0108d230089 0x32c24487cc8197))) (q (q (w 0xec0108045012a 0x1d3c17b818a8043 0x2043c581b3061a 0x99c5db85e306b6) (w 0x129c25b867303d6 0x25632c8ca2808b 0x199c158824904bd 0x3464a580cb8022)) (q (w 0x199c0128a2f17c5 0x962388d2311e6 0x35606c825d10f9 0x1984170852911a9) (w 0x346407f84450886 0x36e212844d1132 0x36c23881030049 0x1f6a012c8ab0fc6))))) (q (q (q (q (w 0x12ec01240db81fe 0x9601184a30966 0x23c207ac011021d 0x9425188ab01a2) (w 0x23c407a894a81a3 0x34425a87e3004a 0x3460c98d4c804b 0x72081c8dd12a5)) (q (w 0x1f02083c4010816 0x12043e04109988e 0x153420480a28217 0xda087c6e10ffe) (w 0x30c09280ab03e6 0x364404c8c8100a6 0x23cc20482b30216 0x43c28e851f0146))) (q (q (w 0x8da061c477032a 0xffc204887d0856 0x11dc0ca80c30a96 0x128c01288c90187) (w 0xacc08480228217 0x11dc087817b0332 0x42c35f87e28213 0x7427c82ac8217)) (q (w 0xa5c546840f0812 0x11dc08588f30233 0x9625180251192 0x42e28c851d0881) (w 0x32a012c02510b5 0x72065c1d11546 0x46e23a846b0192 0x1a22095c0110409)))) (q (q (q (w 0x44444412f8022 0x4f600882ce8277 0x14da01ac0110069 0x4417241478022) (w 0x35e00880d68293 0x1d6a0a5c0110561 0x440ed414f8022 0x566008830e82a3)) (q (w 0xb9a0adc01106b1 0x44401415f8022 0x2be00880ae82d7 0x95a0b6c0111271) (w 0x4400f41818022 0x7e48888f28023 0x23a06bc0d70051 0x14940cb408f8202))) (q (q (w 0x62e3df88d48203 0x73c06a808f01ad 0x23e212844d1a32 0x252a06acd551155) (w 0x42447940d78196 0x63e23b802b09b2 0x216a06bc0d710b5 0x1b3410b41979a46)) (q (w 0x171c20687670d96 0x27c4330819b00c2 0x1f1c0708b3d04fe 0x65c47982ad04be) (w 0x1df45f180d711e2 0x11342128d1903ba 0x232408a866f0fc6 0x3b4012873a80c3)))))) (q (q (q (q (q (w 0x1863f180611156 0x216a06bcd5511e1 0x66e46481979296 0x22ac1f180ed0315) (w 0x22643f1819b0196 0x2352065c02300c2 0x94047818b8b46 0x32c478802300c2)) (q (w 0x1f8c06588f101aa 0x32e393810880c3 0x23cc06ac91111e1 0x18401281fb031e) (w 0x3c20c7c11510b6 0x18a432886b30426 0xf6c1ff8c3f1982 0x42426e87270146))) (q (q (w 0xac44185e711e6 0x45403084770dc2 0x216c40288d50cde 0x22640c788ab0046) (w 0xce42e9402b91be 0x17ac3e084f3075e 0x23bc08c86430caa 0x299c4798a6102be)) (q (w 0x201446a802b11e2 0x19bc064818f1156 0x226446f85b5022a 0x8c03084770fc6) (w 0x16fc5e5402b90b6 0x9f446a82e1035a 0x21f4076828d0126 0x63c3f980c91156)))) (q (q (q (w 0x11dc3f18025022a 0xac335802300c2 0x1c2404183888057 0x115a030c5c505f6) (w 0x24e3f1818d004a 0x1b24042821904c5 0x1b6c17d87090b2e 0x1b6c2f6879f06d6)) (q (w 0x22ac06b80ed0d02 0xb445b8887d0126 0x199c01181150202 0xd143f1885b1296) (w 0x24e464802b08f2 0x48424d86550941 0xcc43358479022a 0x19545b881a68147))) (q (q (w 0x35e1bb85a5174a 0x24c08a846b0195 0x23cc42d80d50056 0x19640eb40cb804a) (w 0xb0c08a86e70552 0x1f0442d817b04b2 0x147c477802317ee 0x24c23c80cb0dbe)) (q (w 0xe6c44040cb8056 0x103c0658c731092 0xae01584790126 0x24e13f842d02b5) (w 0x216c47980250ead 0x35607a88f08197 0x1e2c12781af06f1 0x6240c380d50422))))) (q (q (q (q (w 0x113423988ab0046 0xac472887f004a 0x3c6065885b1132 0x1f0408a81930125) (w 0x3544fb861701c2 0x216c065866701e2 0x232401580251132 0xb8443d88d48197)) (q (w 0xcac1b783690b8a 0x56424d847907f6 0x19bc39587c1010a 0x11e401588f3022a) (w 0x216c46f80cb0046 0x3c617d818a81ab 0x3c404285d90f81 0x21f2078c479004a))) (q (q (w 0x3c408a810105a2 0x8c06a80f511e2 0x32c1a2847910b6 0x11dc63440cb8056) (w 0x3c6270810e81ab 0x136c47880f3003d 0x9442d80c301e2 0xac065819508ee)) (q (w 0x30c0368560803f 0xac065801f10b6 0x226409c8022803f 0x23c425588d480db) (w 0xac62d8473011e 0x23e0118899003e 0x23cc1f1880b11e1 0x23542df88ab0eae)))) (q (q (q (w 0x9404788ab00da 0x9642d88c9003e 0x216c06187f30ac1 0x9600f802b004a) (w 0xae01280a3003d 0x170c198847901ad 0x2124371888080db 0x170c036802b0ee2)) (q (w 0x9423c8c730662 0xa1c0f2401f803e 0x4bc01a40258396 0x42c26b801c8057) (w 0x11a201ac77d0a3a 0x51c594406d82b2 0x30e53788f0811f 0x253c047c4e7011d))) (q (q (w 0x35e2da8a368197 0x2a8a059c0f90165 0x1a040a586cf0c12 0x140c69f40f18db6) (w 0x15744de812a81e7 0x59c30586fb143e 0x15643b189f31546 0x92436d86810cd2)) (q (w 0x3c45ba80ae81eb 0x3cc478894f01ea 0x140c334803f1156 0x22ec42d8197031a) (w 0x10c406540f3803e 0x23c427a80228197 0x65c472887f0196 0x7c45d889910b6))))))) (q (q (q (q (q (q (w 0xae2065c0f30fc6 0x32c45580f38a06 0x216c0c3801f1176 0x18b40a48aa28197) (w 0x3c407a8767015e 0x2be2188669129e 0x8c0da80bd0fc5 0x23c4065815311aa)) (q (w 0xa205ec197015e 0xcb419a887d06ea 0x190432a844481e3 0x237c48180f106ee) (w 0x11ec25185af1abe 0x8c0a988d50b46 0x3fc0cb80af11e2 0x32c23f80bd0e22))) (q (q (w 0x22ac0c380f2815f 0x7c45d885b015e 0x16fc4d788d4815f 0x22ec20c86050c56) (w 0x216a05ec1bd003e 0x22ec479834314de 0x14c05540cb803e 0x3054109809713ea)) (q (w 0x311a01bc157006e 0x66442d87c10566 0x2bc464802302f6 0x2ae59a80c2812f) (w 0x7c45d803f1156 0x216c3f188f3012e 0x22aa04bc0af1192 0x5cc42d40c38196)))) (q (q (q (w 0xfe01f88aa8197 0x11f42ba870f1981 0x1f0401f81990dbe 0x2bc46488bb0196) (w 0xfe00f80970fc6 0x65400f80ab1175 0x2bc464803f10b6 0x111204bc8f30186)) (q (w 0x198400880fb02b6 0xe2c1f08b05065e 0x10c40ca81430702 0x3fc0d5847d01ca) (w 0xc642da83548023 0xf9443e84f911be 0x68c36f854f1a0e 0x23542a286aa8157))) (q (q (w 0x11f445584190afa 0x13dc38784090aa6 0x22ec03882590156 0x216c00f88990046) (w 0x65404b81a30dbe 0x2ae05788c9007e 0x21f404c8127006d 0x1f0420a84fb0b12)) (q (w 0x65404d81a30156 0xfc04b86df003e 0x216a00fc0af1192 0x25c05b82a90902) (w 0x232401f801f0ac2 0x98405e409b815e 0xffc0a7809b0f82 0x137c2b088ab0e1e))))) (q (q (q (q (w 0x1b7c00f84a309b6 0x232444c803f012e 0x15cc098401f815e 0x1b7c01f81951b9e) (w 0x2bc464801f012e 0xfe0a988d6803f 0x2dc30482170ecd 0x26e2988346812f)) (q (w 0x22ba01fc03f1135 0x2382055c01f0042 0x12c3eb40af8692 0x57414a40bd8fca) (w 0x99c3ba82b50187 0x29cc45740cb8ce6 0xc740e6859481cb 0x213c539884c81e3))) (q (q (w 0xe7402588f481e7 0x58438f40f5889a 0x233401088be81f3 0x40600f8007115e) (w 0x42647a803b1179 0x19cc560819103c9 0x217c01d884e8217 0x46604c8036821f)) (q (w 0x2aec2224121803a 0x49e212846f0886 0x31a03ac3cb00e9 0x155c0dc40c7800a) (w 0x19cc17589908257 0xb5c100837a825f 0x16fc4b285e70cba 0x4c637080d90ab6)))) (q (q (q (w 0x7c2de8045157d 0xf1c07c8458808b 0x3294022850b0e0e 0xc00286450a02) (w 0x25a07cc01f0b7a 0x1b7c2a285bf07fe 0x19140228734812f 0x11600f85bd0006)) (q (w 0x1a4038802512a5 0x7c2de8555019e 0x6d41ad8016804b 0x15543ae8045004a) (w 0x16f400185d7023e 0x4d200bc319003e 0xc178831b064a 0x1cdc3a88319003e))) (q (q (w 0xfb425b8bda804b 0x7c2de8005004a 0x9c0e68a36808b 0xd6c25b84bb0136) (w 0xc00289ef157e 0x9e18c801f0b7a 0xc343c5830b0011 0x2edc0398a930bc6)) (q (w 0x7c2de8003157e 0x1c406740098632 0x5c0958371025e 0xc2eb811f0aaa) (w 0x5e18c801f0b7a 0x1e5c34b84230bc1 0x9439b837300e6 0xc6400f85bd0012)))))) (q (q (q (q (q (w 0xbb46bd4009802e 0x2443d89e70102 0x236401d88b28013 0x22341a1888a80d3) (w 0x11e003804680e7 0x17f40e582b7123d 0x1bc446409b8b66 0x72c46386c280df)) (q (w 0xec44e40cf8bfa 0xec3eb411f911a 0x3ac34b412b8fce 0x16e405f885481d7) (w 0x1d416d40bf8b66 0x168c1d1808c80eb 0x4d600f85b9041a 0x37e13a80df1179))) (q (q (w 0x277c10484c30049 0x5c40bf8b170456 0x9600280a51846 0xa62047c65f011d) (w 0x1d8c10e861502ce 0x32341548a9713e6 0x92436d808f0fae 0x1a0432f884f0cd2)) (q (w 0x32c2a187368273 0x141598a7b0392 0xe8c15988fb0ce6 0x32e33986951222) (w 0x51e450800b0fa9 0x336452183e90aa5 0x214423b89790a1a 0x109407f8cc48293)))) (q (q (q (w 0x1574331865a8297 0x357c4fe816c829f 0x1df42958d1f093e 0xec59580b302af) (w 0x109461f8be3003e 0x3fc1c181c282bb 0x454337815c82bf 0x38468b810282bb)) (q (w 0x120c0af86bb0122 0x23b42958d1f013e 0x37427b8023000a 0x6fc42a800d019e) (w 0x8c22681330076 0x4542128c3f003e 0x212c3be84f70cde 0x2172006cd2302ba))) (q (q (w 0x1eb432f80a10c7a 0x347c5d386bb088a 0x2cc42584f711da 0x348c0ae800d0e7a) (w 0xec212877d187e 0x3600f81150cde 0x23b424d83d502e9 0x2d40ce827a8123)) (q (w 0x6bc0f081c7039a 0x28c42a80e704aa 0x14e468b83eb1996 0x140c28aa10a7a) (w 0x113409981150076 0x7c011809f0a12 0x45c4f4807a813f 0x38407b849b082e))))) (q (q (q (q (w 0x3440ac806d0142 0x80c3e6809f0f5a 0x454337803b0a12 0x7c0068d23109a) (w 0x84691884c80f7 0x3600f800d00f6 0x105c45089e9054d 0x38407f848b0936)) (q (w 0x1ee4068815900da 0xec15982911b26 0x7c01181150cde 0x72036c00d10a2) (w 0x23b45168375066e 0x24c03c813d022e 0x19bc00f803b025a 0x1ee0c981150142))) (q (q (w 0x2374020809b10dd 0x27e00f8023000a 0x27c46181d500c9 0x1ec070848b024a) (w 0xacc1488d930f72 0x113409981150076 0x1b4428801f0046 0x9342b2400d801a)) (q (w 0x2e8446140658046 0x1b618b835512ca 0x4240ab80a9023d 0x10945f18a01187e) (w 0x4543378023000a 0x233422681870266 0x2cba03dc01f0076 0x8c03d80ab01a2)))) (q (q (q (w 0xec4668187022a 0x2df4084407b803e 0x13dc68f84450cbe 0x1134212877d187e) (w 0xec46681150cde 0x1dc142409f803e 0x1ec095809f115e 0xec466844d030e)) (q (w 0x2445c3407b803e 0x3f4055816d00fa 0x19bc04580ff01ee 0x7c01d88cd022a) (w 0xabc3b2408b80f6 0x140598041058e 0x38422681330046 0x22bc03b873a8123))) (q (q (w 0x1ec070808b0122 0x7c01d88cd030e 0x7c226800d021e 0x11346918100801b) (w 0x11cc23c8021109a 0x402010c01f001a 0x72203bc44d14f6 0x2a5439b89eb05c6)) (q (w 0x27bc46e806504f2 0x24b40118133000a 0x8442882b31142 0x3423984790202) (w 0x1ac38d407b889a 0x19ec0618afe8117 0xfda04fc2b304ce 0x22c1aa85fb05c6)))))))) (q (q (q (q (q (w 0x1dac035831d01e2 0x27c39981f10086 0x232c46080d31186 0xb140658253045e) (w 0x1ec077807700ca 0xacc6c987b90326 0x11e40808133000a 0x113449688510046)) (q (w 0x3423980211142 0x254c035806c8087 0x1d940d684ad1182 0x23744c188cb05c6) (w 0x9f439d863704ce 0x3b46aa887100ca 0x1ae01180051406 0x2374002806510dd))) (q (q (w 0x10c3ec406d8046 0x214449688a100d6 0x11cc23c81010042 0x362268133001a) (w 0xa4c3858037010d 0x30ec02a8c3f024e 0x6c0a584db0356 0x65423b812d084a)) (q (w 0xe4c123801c8037 0x142010c19508ee 0x5940b18bad0622 0xb1436381d909ee) (w 0x53a021c2b314f6 0x2c028c68d00c2 0x31cc138842d026e 0x46c03e8385022e)))) (q (q (q (w 0x11dc09680c90076 0x45400d801f032a 0x9f2035c00d0cde 0x1134099806d0086) (w 0x10e01182790c66 0x15a43f987050241 0x32c3e181070126 0x32422681330bb2)) (q (w 0x11dc08a812d0cde 0x340358065032a 0x1bdc3dd40778046 0x1a3c01187b5045e) (w 0x17644e482c50dea 0x6c0ca84770566 0x8c032866f022a 0x1de006807709c2))) (q (q (w 0xdc1a986a9148d 0x26410a83110042 0x45c00e8a2d0e0a 0x28404980790fe6) (w 0x47c2ec87c50c3e 0xec226802300d6 0x19c33780c9003e 0x65423b8115025a)) (q (w 0x1b2035c077001a 0x104070844d0266 0x1ac07b80fd0052 0xb141378c908083) (w 0x14c122824b02a2 0x1f1430f80990182 0x7c020803b02e6 0x32400c8195024a))))) (q (q (q (q (w 0x35423b81130cde 0x3dc07e8029001a 0x32c3f2404180d6 0x104029c0650d7e) (w 0x2512032c44d0266 0x1f6c0e0859d0b36 0x1bbc00e81f70516 0x14745e4813f053a)) (q (w 0x9c421689fd0622 0x1f4c0148a2d1a82 0x1f54033807f00f2 0x7c539812d1a9a) (w 0x11dc08a866f0192 0x14745fd865a80d7 0x28b46a08271085a 0x275c021406d8cde))) (q (q (w 0x1e9403580e1058a 0x1afc1598d930d32 0x3402080650046 0x196621806c8087) (w 0x1bd2035c02913fa 0x1a203bc73b0946 0x3554457803508f6 0x1134095803b0046)) (q (w 0x45433780c9003e 0x1d1c072407b88ee 0x22e00f803b01c2 0x1a44fe865d00c9) (w 0x1e403f87bf0052 0x353409688af023e 0xec226802314e6 0x45433780c9003e)))) (q (q (q (w 0x1960cc808b08ee 0x1940488077115d 0x22c0b987c50332 0x4ac0bf807b0212) (w 0x7c01d844d0086 0x106020800d08ee 0x19640a0829d0515 0x15c6ce846902aa)) (q (w 0x32400a80d500b2 0x14bc4b4812d0cde 0x30fa021c11508ee 0x142032c4a303fe) (w 0x10b409b811b18e6 0xec014808704e2 0x4b433780c9003e 0x1212028c11508ee))) (q (q (w 0x11a410f865902d2 0x16402b80431212 0x4b433780c9002a 0x14bc4b4811508ee) (w 0x19cc34b84a3001a 0xec020885f10ba 0xbc4844069803e 0x53401b400f801e)) (q (w 0x27f408380210726 0x1a4007802900a2 0x217433986970946 0x32400f803b10be) (w 0x45400d8477025a 0x10429789690cde 0x2f801a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,982955827027461095863823540265),(1,66527433515093),(2,67),(3,17114497145),(4,20771337624599242514073780016432644137),(5,139103322054813),(6,123159731568693),(7,66498963579883003948638341),(8,557139516457749766244853325969),(9,563003284164976669),(11,2576175536713918129830187176992809),(12,119860593524871),(13,74357239909523891952992404),(14,14631420108),(15,983093),(16,557139516642248721731094216849),(17,40),(18,20771337627079959292141765651811704861),(19,170158797820749188370643596799774424375319),(20,9798992004),(21,1148548761762775212),(22,139649050722388),(23,9298127373391094415413),(24,8302034753247283617937),(26,1031448024357462229),(28,116561655931021),(29,17114521721),(30,8523849836),(31,1135024212408041544),(32,118204479840309),(33,68010010300037637726068800),(34,1393940871747577351132312344979248485190959145),(35,1139528367697019001),(36,123703179010133),(37,139102516093015),(38,21104029996760115457125443911306281032),(39,7933000738147544924225),(40,343042014754930421654598895086239466160181),(41,9297861644517586247733),(42,9076770979996406718599),(45,4058752127208505663561),(47,53332153114692),(48,9371981943267326009545),(49,52),(50,609133300449902631084203089940),(53,2821376421257954124655794158509483592218886276),(54,5071206584871394052227383579271302),(55,9335016381576574042184),(57,963886881912619080),(58,4612136420175123955732),(64,55528894382121),(68,563017030140936269),(70,257522056758416179546114400297),(71,140204712829085),(74,968389931113431190),(75,9408879935014976536776),(77,572023680042131497),(78,623988277988702335302706036880),(81,1144041313979261129),(82,4362469405),(83,76473007712841929865994260),(84,309517049934562005758607958048),(86,348491185349625869929731716518047055528070),(87,1035945570361876582),(88,35737148137504),(89,14295408774),(90,7932847631705146376243),(91,140202833731774),(92,262470492369517729969126883367),(93,8301940144665397461127),(94,7896165816038547464220),(95,68010010358564638786322473),(98,564565947767268577862025125929),(99,69827377807425),(100,9076811514592278274198),(101,4686036002954126204974),(102,8560248631284561641617),(106,123709488226439),(107,3800452665382795550758),(108,127008962699471),(109,1026937823028871196),(111,117656066457686),(117,68725651185709),(121,9335065892582823985216),(122,9371959368638165622871),(124,21104029996760115457111925413896355881),(125,9003024536647970824339),(130,116558702747783),(131,123709689569425),(133,4686036001853406519304),(140,5111711976609250116000643437199505),(141,9076811512392449597590),(142,1153045214430683343),(143,900789202827526216),(151,38388006895679900993626157),(152,1139537714687516887),(154,37782658497119402940866601),(156,77078356088879483255005270),(157,13221683332),(163,9335007374925397393436),(164,9445872494648958124060),(169,15369674953),(173,65289779492336695667474577),(179,117112150016204),(181,112710479159430),(183,3837314625581896466439),(185,532497),(187,64987142393719795766599721),(188,9445881507353825239200),(190,68010047270111171421732997),(192,1013392938145619996),(193,8523364146483743998084),(207,53330676359185),(208,1144053409075953751),(212,68726725287965),(213,123709353918621),(219,1139536064412590180),(224,11544076420),(225,9002997515050206601364),(244,141304223498304),(247,1044962122311327879),(254,42540448223625630445408326642331517072),(256,139103322218702),(261,38388006927186405009727526),(266,9445746394416463192209),(269,1144031959606591520),(278,1148541615004549206),(281,633902378433319108630298624204),(285,1153061709118496958),(286,123709421158464),(290,13825794191),(295,68725651185700),(296,1013427024684040328),(309,1139537714687320260),(310,4686036001855554265096),(314,15034138720),(327,1134990129024237692),(350,138552828133500),(351,14832082995),(357,4021840607618468773892),(362,123708816728197),(367,7969952819826344042629),(376,4021840609816753848364),(378,6107619413),(379,11953940565911115702276),(380,1013427027905683604),(383,33551455035463848864268334),(387,1031444175261311109),(389,468430991934496847),(413,66498890031568349148127273),(415,1044962122311213191),(416,1035941177416278150),(417,8322211925),(421,5192923323600253524790751226568840),(422,436899197473005597),(427,69827377504303),(430,74357940935342691024519315),(433,65289853135181856356343849),(438,54981219123264),(446,140203236565158),(447,15053020595190753755202),(462,9371959417022582866041),(466,3837314620635906121735),(474,77380661308244186030014624),(481,963886876610854976),(482,8486515701484524347494),(504,1139537714687353033),(548,8449622214436684669076),(551,9371972878885681029185),(554,572013783363952705),(559,139102583947328),(562,999917878962077846),(565,1013428127551529110),(573,65289853135172510507507753),(589,628947897159993720095716720790),(592,1108012517094449353),(604,436891499951816733),(612,2515281262251981731506388558430236),(634,309517049934625060001749147689),(646,123705863176220),(674,9408879935014238273736),(684,140204712976574),(698,9445746394417000456352),(699,53332153114644),(705,9076653866060902113415),(707,1040453574143320214),(709,1031448024156020871),(710,69827377741871),(712,10134519894),(721,563005484932964393),(743,1108012517295775942),(745,3837251565841264443409),(746,69827377766485),(748,4362412049),(754,1639378441399271468),(767,1648378493358686254),(775,29140413947945),(780,65289632116567778966773893),(802,572025878663061551),(831,628933389016735290321900470288),(844,123705862881296),(847,609138438975003871660595593416),(854,2150158270771006118245676328681492),(863,8523358237),(886,1751958533056086060),(887,4464566976134219612168),(888,1842008532686258180),(891,1139548160047980764),(899,4095636594410358423596),(907,1099008066954502308),(918,572010484829118496),(921,1783483730447679532),(923,1842030525603495980),(926,1040450275608535175),(934,3252549),(944,14610298737421724516418),(954,8523595835),(957,1026900988382969956),(966,8275532635339926829490472726577196),(972,963850593599782998),(981,436896997912944672),(983,9372053972820931428502),(984,3984965149811403989012),(991,3726625148993387438100),(1000,10134519872),(1006,1062976521022120100),(1007,7674624745370176069774),(1018,69218973125751843936706610),(1028,1639378992027697196),(1047,468429891147571241),(1060,127008694149255),(1075,1026930674324283433),(1085,463926291520200745),(1123,554003234286264358),(1134,29140078370836),(1147,463922444504809545),(1149,69827377741886),(1156,66498963579883003948712076),(1160,8523849820),(1162,1067469668241670228),(1174,119303454769224),(1177,119302649348160),(1182,1139534415615606848),(1185,9335034403677772824780),(1193,262470492037476332793191841836),(1198,70125667499474967975755911),(1202,139103724937380),(1204,88521222914112),(1214,1130522268155822230),(1216,68727664812061),(1217,55528894308372),(1224,572010484829143110),(1254,8412616064271777267732),(1260,563017029335531597),(1271,3959857172),(1278,118207835963539),(1284,53332488675393),(1290,68010194893611054185111712),(1302,118761685827731),(1310,77380587521266241387438240),(1313,9445746394417134690464),(1314,463922444504735766),(1319,1035937873579024425),(1330,141302344679488),(1335,69827377684545),(1346,17282012711237326575327518455906025508),(1349,14942340133497879494722),(1350,1148541614803321039),(1353,51133398310982),(1372,2064491),(1375,8389361723),(1383,140203236565190),(1386,262470492148165809933201719312),(1388,1031444175731146949),(1413,3099179116718851145732),(1416,69823350923296),(1417,108312969494662),(1429,972895731106521223),(1444,1035953266741813289),(1450,14905446628855839596585),(1471,1139534415213011140),(1475,999917878962102407),(1478,69827377872990),(1491,53332622778385),(1519,53332153073729),(1528,563003285842878496),(1553,4362584093),(1559,1139536614907412668),(1563,70126220946839223790018693),(1593,127008023060627),(1615,69823350833169),(1618,572025879535558743),(1628,9445746396616023679136),(1632,1153045214564909201),(1663,139652338819167),(1669,8191327264454791561351),(1681,8523620417),(1696,122060287959187),(1699,8744747577974843482260),(1700,572004986935435337),(1706,68725181423645),(1715,122604070346814),(1726,69827377856604),(1742,1013431426018943040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506578 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10c010800b010d 0x4b401784e1001e 0x11dc08a866f0192 0x104006852f12d2) (w 0x2042c088528017 0xe41dc86430caa 0x6427b8469016a 0x342c02c80571212)) (q (w 0x217c00a80d50176 0x70400d801f0076 0x3c011800b0546 0x324096802f09c2) (w 0x25a423b81150cde 0x56020800d0a5e 0x28f41af86a90775 0x1b44294021881e))) (q (q (w 0x85437786a70d3a 0x7401080871096 0x27f41888a15029a 0x2c00a8029145a) (w 0x213401784e1001e 0x7c096801b00ce 0x25a408a866f0192 0x3423b80410a5e)) (q (w 0x162c4c188528017 0x3e00680230082 0x42c39b826d0f19 0x56011800500e2) (w 0x23ec23482a90129 0x30427b805d048a 0x1eb408380310132 0x3c42587bf002a)))) (q (q (q (w 0x217c42b88dd13de 0x38400f80230076 0x367409280ff109a 0x32406a8019072a) (w 0x14bc4b481150cde 0xa400684770082 0x2e00580fd01ee 0x21742978a650291)) (q (w 0x10400681430016 0x217425186f68017 0x355420b89cd0872 0x21344be846901da) (w 0x1f3402a80bb00b2 0x4b433780410016 0x3e08a800d08ee 0x355442680350189))) (q (q (w 0x10400587cd0046 0x11dc08a866f0192 0x7a451e4015801a 0x454337852f0236) (w 0x5442e800d08ee 0x290c49e401b8082 0x11dc01980a714ca 0x10400a885d001a)) (q (w 0x1efc429865d00d6 0x4b4007801b1096 0x45433780c90046 0x217407980ed08ee) (w 0x1f34226800d002a 0xd2a007c0410016 0x103c5c38b2b0a82 0x30bc20481fc8043))))) (q (q (q (q (w 0x214c2f98a650262 0x7c01d80230f7e 0x6400587cd01da 0x11dc08a866f0192) (w 0x217400680d50402 0x82017c041002a 0x64017884b00fa 0x45433780c901aa)) (q (w 0x10400a885d08ee 0x214a00cc00d0332 0x1e142f280a70f62 0xcc442a809b0dda) (w 0x27bc23b82fd02fa 0x11ac100802311ba 0x46c1ca801510ba 0xec42f81150cde))) (q (q (w 0x340208857003e 0x1a1437b88528043 0xa44fe813f1306 0x8c23582010042) (w 0x11dc08a866f0192 0x3cc007801901da 0x1134006801510ba 0x86020800b0f9a)) (q (w 0xbe1008307014d 0x19bc23b80650239 0x8040564031822a 0x299409885e70062) (w 0x8442587bf10a6 0x3b408a802308ee 0x2174079800f0032 0x1f34226800d002a)))) (q (q (q (w 0x3c09480410016 0x214c43d8854801f 0x2dfc01a873d05c2 0x19bc0648023020a) (w 0x21740068477022a 0x3c020800b002a 0x147409883408017 0x3423b8a2d1a82)) (q (w 0x212c01187bf10a6 0x38400580b3109a 0x10400a885d001e 0xbc0f480308033) (w 0x1efc42980190052 0x8c297801b1096 0x11dc08a866f0192 0x38400a885d001a))) (q (q (w 0x3c00580b3109a 0x2e00781230082 0x16403e805702ed 0x238a006c023003e) (w 0x19ac007c8c31a46 0x11941b783d50936 0x16cc2d4803b0666 0x340898023003e)) (q (w 0xcf406c849a802b 0x5452788670cd6 0x44c00f803b0046 0xa4639800e802b) (w 0x7c2d9803b0106 0x31cc01440198046 0x30dc0c1401b8106 0x16cc007401b8036)))))) (q (q (q (q (q (w 0x126a007c023003e 0xcc42c3836f07aa 0xec00a8019001e 0x2572007c5a9003e) (w 0x2d22006c5a9001a 0x46c006801b00c2 0x8c00f85a90076 0x19bc00781150cde)) (q (w 0x13c00f400d822a 0x5ac08c8050801f 0x1f4c0ca82d509be 0xd400e84090d7e) (w 0x3c44780c90262 0x16f408f81150cde 0x156c0f780d9089a 0x3452785a910ce))) (q (q (w 0x360058023003e 0x11e44968d23023d 0x2c2de844d001a 0x28a006c01f0046) (w 0x2fc2d988550076 0x8c00585bd1096 0x2c2a005c00d003e 0x18e413482ed02de)) (q (w 0x6d4040882f04fa 0x54c46c400d8046 0x129c05c400f913a 0x3e4097820b0d2e) (w 0x19cc0118005002e 0x18e46a440158c8a 0x1e4439985ff0c1e 0x163400280170002)))) (q (q (q (w 0x8c47d82b5171a 0x18e43078044802f 0x6606b8235004e 0x213a00dc00b01bd) (w 0x8600582751a46 0xb1c15485590271 0x213c04787d7031a 0x227c45e8021117e)) (q (w 0x6da010c00b04ea 0x14bc00d402782a6 0x11a010c021005f 0x2c21882751a46) (w 0x348c1e14031803e 0x10c400f8275008e 0xbc00588bd0042 0xbe0cf80228043))) (q (q (w 0x8c00280a91119 0xce0c3800b116e 0xd6180861905bd 0x11fc042812d0b22) (w 0x1edc019819301fe 0x8400587d7005e 0x227c2ea88be8067 0x7c0198007006f)) (q (w 0x2c42780210016 0x1eba019c00b04ea 0x944546809d00ae 0x19640b3879902b6) (w 0x111407d85910c96 0x65433084490612 0x136c0d580ff0016 0xd8c011403988fa))))) (q (q (q (q (w 0xe4459403b803e 0x84347847d0076 0xe600580330fae 0x22dc01083570195) (w 0x1c019839d109e 0xce005801f0072 0xcc01080050025 0xee35f80328073)) (q (w 0x330411681990ae9 0x1edc01d88bf0dbe 0xe413a847d02e6 0x2c42740398016) (w 0x355444f40398072 0x2c01080330072 0x9d469188f48043 0x7c010804b0016))) (q (q (w 0xc4456780ae8067 0x132420f8a9311ee 0x2f7c28183ed07ce 0xc00580051412) (w 0xfc019801f0042 0x840258ab90abe 0xce0058275003e 0x4b40868035051d)) (q (w 0x64c07f847f010a 0xe4006889a8073 0x235c01787c30006 0x2c05e82750066) (w 0xbe00f80210096 0x32e436f8c9f01e9 0x136c0ca801f0042 0x2ba019c02304b2)))) (q (q (q (w 0x235c18c86610e2e 0x1c40d681b506a6 0x351c019889b0ba6 0x8c00587c3013a) (w 0x7c010804b01fe 0x6ac17084db032a 0x19840e18ad88067 0xec19d88d68077)) (q (w 0xcc20a80390022 0xbc0d584db08fa 0x3fc010804b0046 0xbe00f800b017a) (w 0x4626d84010021 0xd140a981350f75 0x8c010819f0006 0x13d43d94033803e))) (q (q (w 0xbc0cf80050066 0x12c55c800b04ea 0xce00f80230042 0xef418585451125) (w 0x28241cc8bf115aa 0x2c0028bdf030e 0x84691889d033e 0x840258ab90046)) (q (w 0xaa01cc153003e 0x74c1ec83dd0fbe 0x15141be8acf0806 0x13d401c402b8c06) (w 0x2c13a802f000a 0x8c010804b1572 0xd43bd4039803e 0x214096810d0222))))))) (q (q (q (q (q (q (w 0x8c09a889108fe 0x3fc00f80210006 0x1401c84f50326 0x2ae40058275005e) (w 0x7c01180210096 0x3409a40338066 0x7c01080030046 0xcc01c87da8083)) (q (w 0x1ef2019c02f0082 0x9343d980090b9e 0xa2c15482c504b2 0x27402c8057040e) (w 0x44325865904a2 0x2b6422281810052 0x136c07d81c30612 0x1407f81950356))) (q (q (w 0x8402580231572 0xcc23e802f003e 0x72004c66102a6 0x1b7c0bc8575076a) (w 0x4402987e68023 0x5cc34c87a5082a 0x840258ab90012 0x26019847d003e)) (q (w 0xd8c00485d90f75 0xbc011801f08fa 0x4422740398066 0x1f6c0ca8039082a) (w 0xcc23e83630012 0xbc011801f0042 0x19642c182508013 0x11140c080290c96)))) (q (q (q (w 0x7c330830901f6 0x136c0d580ff08fa 0xbe025885c8053 0xce00f80210012) (w 0x1eb201cc1531095 0x1060108503174e 0x19cc28080890029 0x10401c40158042)) (q (w 0x10e00582750012 0x16a00ac01510bd 0x8c52288f70032 0xac42a40198042) (w 0x640c9800b002a 0xe428188570abe 0x2401080330086 0x560a9800b04ea))) (q (q (w 0xc00cc13506d9 0x2174010801f0046 0x10400f80210096 0xd43e840338012) (w 0x212c4998085025a 0x84001819301fe 0x344294035803e 0x3600f80210006)) (q (w 0x9d400a8033006a 0x243e680090016 0xc23d836c802b 0x5442e847d0046) (w 0x7c010804b0012 0x217c6b3854a8067 0xec1548a8d07fe 0x3fc286847d0052))))) (q (q (q (q (w 0x5442e84db0356 0x7c010804b0012 0x360048033001a 0x2600680090f99) (w 0xdcc31b82671509 0x9340da808d0102 0x63400982cd007e 0x8c0018005069a)) (q (w 0x7c01080090096 0x7c0178020801b 0x8c0018019001a 0x9d4006801f0042) (w 0xbdc1d2400d8016 0x38c13386f10102 0x1ab44a9874d01d2 0x1eac126837f0ec2))) (q (q (w 0x2ae416684b90162 0xc002834d031a 0x9d4004804b0046 0x3400f80210016) (w 0x1140e58592802b 0x343ee88550632 0x176c55f80eb1572 0x6b44c0862f0352)) (q (w 0x12ec2d18853049e 0x8c004800b04ea 0x7c010804b10ba 0x1f74471400d802a) (w 0x1afc07a401591b2 0x1f0c0cc80198022 0x217444d8173081e 0x11f400480210096)))) (q (q (q (w 0xbc2014c00d003e 0x1d40a280b11622 0xf448883570986 0xbe4449402f8046) (w 0x146c2fc801d118e 0x1b4c36880e103b2 0x19c413c82770476 0x2dc3c288090c66)) (q (w 0xaa415782530dda 0x1b7c61180a50556 0x3c334804b1572 0x11ec001836d005e) (w 0x24014800d08fa 0x7600f80230042 0x1f0c0cc84150031 0x11f4004804b02e6))) (q (q (w 0x217400f8021001a 0x66010801f0096 0x1a6c00084c31515 0x94c5aa85db0e66) (w 0x2941558015055e 0x7400280251846 0x2ae4006847d08f6 0xb402580230012)) (q (w 0xbc00f80210006 0x8c006847d08f6 0x1ef2000c0090032 0x11f423d801d004a) (w 0x12c0118ab9001a 0x2400f802102e6 0x66420a80108013 0x25c004401188fa)))))) (q (q (q (q (q (w 0x5cc00080110f76 0x11ec00e83450016 0x8c00c800d08fa 0x8428a80168003) (w 0x12c00c8ab9003a 0x1fd2004c01f0042 0x23dc1a9863905c2 0x74006847d0632)) (q (w 0x2442f40158042 0xafc2a440098002 0xb841f284f70fea 0x1c41a98355002a) (w 0x8c42a87ad0632 0x8400e800d08fa 0x1b7c0088853012e 0xd1400580010012))) (q (q (w 0x3423e847b003a 0x9d2000c0230032 0x1c457800b1a46 0x7c01080030002) (w 0x1bc35f81468013 0x14bc00388af0016 0x7c01080030002 0x68422a83c4801b)) (q (w 0x1c457800b001a 0x840018001115a 0x29bc004852f003e 0xc0008007115e) (w 0xf0a001c01f0042 0x7c00080030016 0x2c013806e8003 0x7c00085b90b7a)))) (q (q (q (w 0x22ca001c4310046 0x16f4005888d02a6 0x8c00f80010b72 0xef409787068013) (w 0x19b42cf869f0622 0x16cc2d4800b0eea 0x14040a98a4f0ab6 0x2465285f90c8a)) (q (w 0x16e42de8003007e 0x36011801f0002 0x1f4c3d981930055 0x3c1b68013033e) (w 0x140a98a4f001a 0xc01f84310016 0x7c00085b90b7a 0x29bc1b6400d8046))) (q (q (w 0xc01f80090862 0xc0409d812c8023 0x21420980cd0326 0x67c3ed80db0f76) (w 0x219c23f836d0026 0x10c42d48005001a 0x16e42de8003007e 0x36011801f0002)) (q (w 0x3a009c6df0465 0x54c52780970022 0x16e4005800d04ea 0x7c01180010b7a) (w 0x4c537800e8023 0x212420780b305f2 0xdb400888671692 0xfc004800d04ea))))) (q (q (q (q (w 0x16a400584310006 0x7c00085b90b7a 0x13413a40038046 0x12417a867313b2) (w 0x222c44a889d0832 0x16cc2de8073111a 0xc00380230002 0x227a004c00b003e)) (q (w 0xc297845f0062 0xd7435c400d8016 0x250c10c82710d06 0x128418181c11626) (w 0xd0c48a826b12ca 0xaf41f8865d0b72 0x156c19f866d0006 0x16cc00580af0012))) (q (q (w 0x42d4801f0046 0x24006801a8013 0x26001800b057a 0x7c0018007006e) (w 0x584396400d8016 0x264422c841f05fe 0x2242fc859f0622 0x32942ad866d11f6)) (q (w 0x229433985010c8a 0x16cc2d48005115e 0x1c01180090002 0x16006801f0006) (w 0x61422983110cfd 0xb2c6be8cff0436 0x17c07580ef05c2 0x1420c84b30aee)))) (q (q (w 0x16cc2dc85bd001a 0xc00380230002 0x16004800b003e 0x8f400380c70739) (w 0xc00282750012 0x8c00f85b30016 0x175413a40058002 0x22cc46c82bd0092)) (w 0x1c00288a3036e 0x2c00085b90006 0x31801f0046 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h28 h30 h44 h58 h59 h64 h76 h91 h92 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u90 := (R u92 (R u91 (R u76 Z1423 76) 91) 92)
  have u96 := (R u92 (R u91 (R u76 Z1426 76) 91) 92)
  have u84 := (R u92 (R u91 (R u76 Z1428 76) 91) 92)
  have u124 := (R u92 (R u91 (R u76 Z1430 76) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1069 85),Z2046,(R Z2830 u56 56)⟩,⟨⟨Z180,(R Z4098 u124 124),Z180,Z180⟩,(R u92 (R u91 Z1369 91) 92),(R u76 Z2267 76),(R u121 Z3132 121)⟩,⟨(R u76 Z500 76),Z1753,Z2388,Z3375⟩,⟨(R u15 Z781 15),(R u101 Z1889 101),Z2592,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4028 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u57 Z2080 57),(R u120 Z2903 120)⟩,⟨⟨(R u15 Z305 15),Z4115,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1536,Z2325,Z3193⟩,⟨(R u76 Z602 76),Z1784,Z2416,Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1912 37),Z2642,Z3871⟩⟩,⟨⟨⟨Z88,(R (R Z4047 u90 90) u124 124),Z88,Z88⟩,(R u85 Z1158 85),Z2164,(R u121 Z2932 121)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,Z1614,Z2348,Z3231⟩,⟨(R (R Z670 u69 69) u79 79),Z1814,Z2471,Z3557⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1960 37),Z2676,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1224 120),Z2214,(R u121 Z2980 121)⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,Z1712,Z2371,(R u120 Z3304 120)⟩,⟨(R u15 Z730 15),Z1851,Z2547,Z3665⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1999 101),(R Z2774 u56 56),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4014,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1077 21),(R u120 Z2051 120),(R u120 Z2840 120)⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,(R u91 Z1384 91),(R u37 Z2284 37),(R u121 Z3144 121)⟩,⟨(R u15 Z525 15),Z1758,(R u15 Z2392 15),Z3415⟩,⟨Z791,(R u101 Z1894 101),Z2606,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4033 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R u120 Z2909 120)⟩,⟨⟨Z333,Z4119,Z333,Z333⟩,Z1553,Z2333,Z3199⟩,⟨(R u92 (R u76 Z608 76) 92),Z1791,(R Z2431 u79 79),Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),Z2647,(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4066 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1170 85),Z2168,(R u121 Z2936 121)⟩,⟨⟨Z406,(R Z4138 u124 124),Z406,Z406⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2354,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z695 u30 30) u142 142),Z1821,Z2482,Z3613⟩,⟨Z942,(R u37 Z1970 37),Z2700,(R Z3943 u84 84)⟩⟩,⟨⟨⟨Z148,Z4083,Z148,Z148⟩,(R u57 Z1245 57),Z2220,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z476,Z4158,Z476,Z476⟩,Z1726,Z2375,Z3321⟩,⟨(R u15 Z735 15),Z1866,Z2557,Z3689⟩,⟨(R u21 Z1044 21),Z2018,(R u120 Z2791 120),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),Z2055,Z2858⟩,⟨⟨(R Z272 u5 5),Z4106,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1464 21),(R u37 Z2296 37),Z3166⟩,⟨(R u91 (R u76 Z546 76) 91),Z1765,Z2399,Z3446⟩,⟨(R Z803 u12 12),(R u101 Z1901 101),(R (R Z2616 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4038 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2117,(R u57 Z2924 57)⟩,⟨⟨Z364,Z4124,Z364,Z364⟩,Z1562,Z2340,Z3205⟩,⟨(R u15 Z622 15),Z1799,Z2437,Z3519⟩,⟨Z896,(R u101 Z1937 101),Z2655,Z3905⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z4070 u96 96),(R Z113 u131 131),(R Z113 u131 131)⟩,Z1190,Z2188,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z415 1),Z4142,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u37 (R u1 Z1666 1) 37),Z2361,Z3259⟩,⟨Z715,(R (R Z1839 u44 44) u164 164),Z2486,Z3641⟩,⟨(R Z962 u27 27),(R Z1983 u167 167),(R u37 (R u21 Z2720 21) 37),Z3948⟩⟩,⟨⟨⟨Z160,Z4087,Z160,Z160⟩,(R u121 (R u91 Z1277 91) 121),Z2251,Z3105⟩,⟨⟨(R Z480 u12 12),(R Z4165 u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1732,Z2379,Z3327⟩,⟨(R u15 Z743 15),Z1870,(R (R Z2565 u58 58) u178 178),Z3697⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,(R u120 Z2795 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4024 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u57 Z2067 57),(R u120 Z2891 120)⟩,⟨⟨Z288,(R Z4111 u124 124),Z288,Z288⟩,(R u85 Z1478 85),(R u101 Z2310 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u91 Z558 91),Z1773,Z2409,Z3475⟩,⟨(R u76 Z821 76),(R u37 Z1907 37),Z2626,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R Z376 u136 136),Z4128,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1575 u27 27),Z2344,Z3209⟩,⟨Z651,Z1809,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨Z901,(R u101 Z1941 101),Z2662,Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4074 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2367,Z3263⟩,⟨(R u15 Z725 15),Z1845,Z2511,Z3649⟩,⟨Z990,(R u101 Z1995 101),(R u101 (R u85 Z2746 85) 101),Z3952⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4091,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u76 Z2258 76),(R u57 Z3117 57)⟩,⟨(R u76 Z489 76),Z1749,Z2383,Z3353⟩,⟨(R (R u15 Z749 15) u143 143),(R u37 Z1876 37),Z2588,Z3749⟩,⟨(R u85 Z1064 85),Z2042,Z2806,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1073 85),(R u120 Z2047 120),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z182 76),Z4099,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u92 (R u91 Z1372 91) 92),Z2276,(R u121 Z3137 121)⟩,⟨Z503,Z1754,(R u15 Z2389 15),Z3380⟩,⟨(R u15 Z785 15),(R u101 Z1890 101),Z2593,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4029 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2086,(R u120 Z2906 120)⟩,⟨⟨(R u15 Z308 15),Z4116,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1546,Z2329,Z3195⟩,⟨(R u92 (R u76 Z603 76) 92),Z1785,Z2420,Z3496⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),Z2644,Z3872⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4048 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),Z2165,(R u121 Z2933 121)⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2349,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z671,Z1817,Z2472,Z3559⟩,⟨(R Z932 u84 84),(R u37 Z1961 37),(R u120 Z2679 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1229 u84 84) u96 96),Z2217,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z465,Z4153,Z465,Z465⟩,Z1723,Z2372,Z3317⟩,⟨(R u15 Z731 15),Z1852,Z2548,Z3666⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),(R Z2776 u56 56),(R Z3958 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),Z2052,(R u120 Z2841 120)⟩,⟨⟨Z258,Z4103,Z258,Z258⟩,(R u91 Z1393 91),(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨(R u15 Z530 15),Z1760,Z2394,Z3417⟩,⟨Z792,(R u101 Z1895 101),Z2610,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4035 u90 90) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u121 Z2102 121),(R u120 Z2910 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4121 u124 124),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u15 Z1556 15),Z2335,Z3201⟩,⟨(R u92 (R u76 Z611 76) 92),Z1796,(R Z2432 u79 79),Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),Z2649,(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4067 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,Z2169,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2356,Z3247⟩,⟨Z700,Z1822,Z2483,Z3632⟩,⟨Z943,(R u37 Z1971 37),(R u37 (R u21 Z2710 21) 37),(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z151,Z4084,Z151,Z151⟩,(R u57 Z1254 57),Z2221,(R u121 Z3039 121)⟩,⟨⟨Z477,Z4159,Z477,Z477⟩,Z1727,Z2376,Z3322⟩,⟨(R u15 Z736 15),Z1867,Z2560,Z3690⟩,⟨(R u21 Z1046 21),Z2020,(R u120 Z2792 120),(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4021 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R u120 Z2056 120),(R u120 Z2886 120)⟩,⟨⟨Z284,Z4107,Z284,Z284⟩,(R u21 Z1467 21),(R Z2299 u173 173),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z547 76),Z1770,(R u15 Z2400 15),Z3447⟩,⟨(R u76 Z814 76),(R u101 (R Z1904 u69 69) 101),(R (R Z2618 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4039 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),Z2124,(R u57 Z2925 57)⟩,⟨⟨Z369,Z4125,Z369,Z369⟩,(R u15 Z1563 15),Z2341,Z3206⟩,⟨(R u15 Z634 15),Z1800,Z2450,Z3521⟩,⟨Z897,(R u101 Z1938 101),Z2656,Z3906⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4071 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2362,Z3260⟩,⟨Z719,(R (R Z1842 u44 44) u164 164),Z2487,Z3642⟩,⟨(R u91 Z980 91),(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101),Z3949⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4088,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1280 121),(R u76 Z2253 76),(R u57 Z3106 57)⟩,⟨⟨(R Z481 u12 12),(R Z4166 u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1734,Z2380,Z3328⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 Z1873 37),(R (R Z2567 u58 58) u178 178),Z3742⟩,⟨(R u85 Z1060 85),(R Z2032 u56 56),Z2796,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4025 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R u57 Z2070 57),(R u120 Z2893 120)⟩,⟨⟨Z291,Z4112,Z291,Z291⟩,(R u85 Z1481 85),(R u101 Z2313 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u76 Z593 76),Z1774,Z2411,Z3488⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1908 37),Z2630,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4043 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z377 u136 136),(R Z4130 u124 124),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u91 Z1592 91),Z2345,Z3210⟩,⟨Z654,Z1810,(R (R Z2459 u64 64) u176 176),Z3547⟩,⟨Z903,Z1957,Z2663,Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4076 u96 96) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1205 u56 56),Z2197,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2368,(R u120 Z3292 120)⟩,⟨(R u15 Z727 15),Z1846,(R u121 Z2516 121),Z3651⟩,⟨Z992,(R u101 Z1996 101),Z2753,Z3953⟩⟩,⟨⟨⟨Z174,Z4092,Z174,Z174⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2260,(R u57 Z3118 57)⟩,⟨Z492,Z1750,Z2385,Z3357⟩,⟨Z777,(R u37 Z1879 37),Z2589,Z3756⟩,⟨(R u85 Z1065 85),(R u120 Z2043 120),Z2823,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2048,(R u120 Z2838 120)⟩,⟨⟨(R u76 Z185 76),Z4100,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u92 (R u91 Z1373 91) 92),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨(R Z510 u90 90),Z1755,Z2390,Z3385⟩,⟨(R u15 Z786 15),(R u101 Z1891 101),Z2594,Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4031 u84 84) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1128,(R u121 Z2093 121),(R u120 Z2907 120)⟩,⟨⟨(R u15 Z309 15),Z4117,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1547 u90 90) u96 96),Z2330,Z3196⟩,⟨(R u92 (R u76 Z605 76) 92),Z1787,Z2425,Z3498⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1914 37),Z2645,Z3896⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4049 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),Z2166,(R u121 Z2934 121)⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2351,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z684,Z1818,Z2475,Z3560⟩,⟨(R (R Z933 u84 84) u90 90),(R u37 Z1962 37),(R u120 Z2685 120),Z3917⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,Z1235,Z2218,(R u121 Z3036 121)⟩,⟨⟨Z466,(R Z4156 u124 124),Z466,Z466⟩,Z1724,Z2373,Z3318⟩,⟨(R u15 Z733 15),Z1854,Z2551,Z3668⟩,⟨(R (R Z1014 u28 28) u148 148),Z2011,(R Z2777 u56 56),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4017 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R u120 Z2053 120),Z2849⟩,⟨⟨Z261,Z4104,Z261,Z261⟩,(R u21 Z1458 21),(R u37 Z2287 37),Z3155⟩,⟨(R u91 (R u76 Z541 76) 91),Z1761,(R u15 Z2395 15),Z3418⟩,⟨Z793,(R u101 Z1896 101),Z2613,Z3817⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4036 u90 90),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1132 21),(R u121 Z2106 121),(R u120 Z2911 120)⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,Z1557,Z2336,Z3202⟩,⟨(R u76 Z613 76),Z1797,(R Z2433 u79 79),Z3506⟩,⟨Z883,(R u101 Z1934 101),Z2650,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4068 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,Z2170,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2358,Z3257⟩,⟨Z705,Z1825,Z2484,Z3635⟩,⟨Z946,(R u37 Z1972 37),(R u37 (R u21 Z2716 21) 37),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z154,Z4085,Z154,Z154⟩,(R Z1256 u27 27),Z2222,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,Z1728,Z2377,Z3323⟩,⟨(R u15 Z740 15),Z1868,(R (R Z2562 u58 58) u178 178),Z3694⟩,⟨(R u21 Z1050 21),Z2022,(R u120 Z2793 120),(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4022 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1105 85),(R u120 Z2057 120),(R u120 Z2887 120)⟩,⟨⟨Z286,Z4108,Z286,Z286⟩,(R (R Z1470 u30 30) u157 157),(R u101 Z2304 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u91 (R u76 Z548 76) 91),Z1771,(R u15 Z2401 15),Z3449⟩,⟨(R u76 Z816 76),Z1905,(R (R Z2619 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4040 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),Z2135,(R u57 Z2926 57)⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,(R u15 Z1569 15),Z2342,Z3207⟩,⟨(R Z643 u5 5),Z1801,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨Z898,(R u101 Z1939 101),Z2657,Z3907⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4072 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R Z429 u137 137),(R Z4145 u124 124),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u37 (R u1 Z1677 1) 37),Z2365,Z3261⟩,⟨Z720,(R (R Z1843 u44 44) u164 164),Z2488,Z3644⟩,⟨(R u91 Z982 91),(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101),Z3950⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4089,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1296,Z2254,(R u57 Z3111 57)⟩,⟨⟨(R Z482 u12 12),Z4167,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1735,Z2381,Z3351⟩,⟨(R (R u15 Z746 15) u143 143),(R u37 Z1874 37),Z2583,Z3745⟩,⟨(R u85 Z1061 85),(R Z2034 u56 56),Z2797,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4026 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u57 Z2074 57),(R u120 Z2894 120)⟩,⟨⟨(R Z296 u69 69),Z4113,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1487 85),(R u101 Z2316 101),Z3188⟩,⟨(R u92 (R u76 Z597 76) 92),Z1775,Z2413,Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),Z2636,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4044 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R (R Z2142 u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨(R Z378 u136 136),Z4131,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u91 Z1597 91),Z2346,Z3211⟩,⟨(R (R Z665 u69 69) u79 79),Z1811,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3550⟩,⟨Z906,Z1958,Z2667,Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4077 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1206 u56 56),Z2201,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2369,Z3293⟩,⟨(R u15 Z728 15),Z1847,Z2537,Z3661⟩,⟨Z995,(R u101 Z1997 101),Z2770,Z3954⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4094,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u76 Z2262 76),(R u57 Z3124 57)⟩,⟨(R u76 Z496 76),Z1751,(R u15 Z2386 15),Z3359⟩,⟨(R u15 Z779 15),(R u37 Z1885 37),Z2590,Z3765⟩,⟨(R u85 Z1066 85),Z2044,Z2824,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4012 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,(R u120 Z2049 120),(R u120 Z2839 120)⟩,⟨⟨(R Z190 u84 84),Z4101,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u92 (R u91 Z1377 91) 92),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨Z512,Z1757,(R u15 Z2391 15),Z3412⟩,⟨(R u15 Z787 15),(R u101 Z1892 101),Z2600,Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4032 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u121 Z2096 121),(R u120 Z2908 120)⟩,⟨⟨(R Z323 u5 5),Z4118,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1548 u90 90) u96 96),Z2332,Z3197⟩,⟨(R u92 (R u76 Z607 76) 92),Z1788,(R Z2430 u79 79),Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1915 37),Z2646,Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4065 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),Z2167,(R u121 Z2935 121)⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2353,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z692 u30 30) u142 142),Z1819,Z2476,Z3609⟩,⟨Z936,(R u37 Z1969 37),(R (R Z2697 u84 84) u124 124),Z3942⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u57 Z1242 57),Z2219,(R u121 Z3037 121)⟩,⟨⟨Z469,(R Z4157 u124 124),Z469,Z469⟩,Z1725,Z2374,Z3319⟩,⟨(R u15 Z734 15),Z1865,Z2554,Z3670⟩,⟨(R (R Z1015 u28 28) u148 148),Z2016,(R u120 Z2790 120),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4019 u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1102 u30 30) u150 150),(R u120 Z2054 120),Z2850⟩,⟨⟨(R Z270 u5 5),Z4105,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1462 21),(R u37 Z2290 37),Z3158⟩,⟨(R u76 Z542 76),Z1763,(R u15 Z2398 15),Z3445⟩,⟨Z797,(R u101 Z1898 101),(R (R Z2615 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4037 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨Z354,Z4123,Z354,Z354⟩,(R u15 Z1561 15),Z2339,Z3204⟩,⟨(R u15 Z621 15),Z1798,Z2435,Z3517⟩,⟨Z894,(R u101 Z1936 101),Z2651,Z3904⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4069 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1188,Z2185,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z414 1),Z4141,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1659,Z2359,Z3258⟩,⟨Z708,Z1831,Z2485,Z3639⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),(R u37 (R u21 Z2719 21) 37),Z3947⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,(R u121 (R u91 Z1274 91) 121),Z2250,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z479,Z4161,Z479,Z479⟩,Z1729,Z2378,Z3325⟩,⟨(R u15 Z741 15),Z1869,(R (R Z2563 u58 58) u178 178),Z3696⟩,⟨(R u21 Z1057 21),Z2024,(R u120 Z2794 120),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4023 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),Z2064,(R u120 Z2888 120)⟩,⟨⟨Z287,Z4109,Z287,Z287⟩,(R u85 Z1475 85),(R u101 Z2307 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u91 Z554 91),Z1772,(R u15 Z2402 15),Z3471⟩,⟨Z818,(R u37 Z1906 37),Z2625,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4041 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R Z375 u136 136),Z4127,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u15 Z1573 15),Z2343,Z3208⟩,⟨Z650,Z1808,(R (R Z2457 u44 44) u176 176),Z3525⟩,⟨Z899,(R u101 Z1940 101),Z2661,Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4073 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2366,Z3262⟩,⟨Z723,(R (R Z1844 u44 44) u164 164),(R u57 Z2490 57),Z3645⟩,⟨(R Z985 u84 84),(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101),Z3951⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4090,(R Z165 u12 12),(R Z165 u12 12)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u76 Z2256 76),(R u57 Z3112 57)⟩,⟨(R u76 Z486 76),Z1737,Z2382,Z3352⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 Z1875 37),Z2586,Z3746⟩,⟨(R u85 Z1062 85),(R Z2035 u56 56),Z2804,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4027 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),(R u57 Z2076 57),(R u120 Z2896 120)⟩,⟨⟨(R Z298 u69 69),Z4114,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1493 85),(R u101 Z2317 101),Z3192⟩,⟨(R u92 (R u76 Z601 76) 92),Z1782,Z2414,Z3493⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),Z2641,Z3870⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4045 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨(R Z379 u136 136),Z4132,(R Z379 u136 136),(R Z379 u136 136)⟩,(R (R Z1603 u79 79) u96 96),Z2347,Z3226⟩,⟨(R (R Z668 u69 69) u79 79),Z1813,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3551⟩,⟨Z908,(R u37 Z1959 37),(R u120 Z2674 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4078 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1218 120),Z2207,(R u121 Z2978 121)⟩,⟨⟨Z455,(R Z4151 u124 124),Z455,Z455⟩,(R u101 (R u65 Z1704 65) 101),Z2370,(R u120 Z3298 120)⟩,⟨(R u15 Z729 15),Z1848,Z2541,Z3663⟩,⟨Z1001,(R u101 Z1998 101),Z2771,Z3955⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4097 u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u92 (R u91 Z1368 91) 92),(R u76 Z2264 76),Z3129⟩,⟨(R u76 Z498 76),Z1752,Z2387,Z3372⟩,⟨(R u15 Z780 15),(R u37 (R Z1888 u5 5) 37),Z2591,Z3769⟩,⟨(R u85 Z1068 85),(R u120 Z2045 120),(R Z2829 u56 56),Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
