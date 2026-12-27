import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2614020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 1613893) (lf 53332690034775)) (node (node (lf 11342520455) (lf 3309923) (lf 11342520455) (lf 11342520455)) (lf 12685025453) (lf 8560262138234951729288) (lf 495453140528414758)) (node (node (lf 117108525670547) (lf 14362632278) (lf 117108525670547) (lf 117108525670547)) (lf 1532083) (lf 12396576851988690042896) (lf 131407143362735)) (node (node (lf 103914386137229) (lf 1925187) (lf 103914386137229) (lf 103914386137229)) (lf 106115557138589) (lf 119311441764553) (lf 141304224768237))) (node (node (node (lf 1597587) (lf 3260711) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 112711552868493) (lf 9663963152) (lf 112711552868493) (lf 112711552868493)) (lf 3154436111) (lf 1925327) (lf 1908967)) (node (node (lf 1252047976952643590) (lf 105564391079976) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1098977826827436180) (lf 15101206673) (lf 1153052362061512880)) (node (node (lf 6375858199) (lf 16913072200) (lf 6375858199) (lf 6375858199)) (lf 4362592303) (lf 9150593986187843240136) (lf 69827176415294))) (node (node (node (lf 13221601413) (lf 3326269) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 127007083520135) (lf 53332622835744)) (node (node (lf 2951695242168969035784) (lf 10469269532) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 26941189333009) (lf 15906480325) (lf 15638012073)) (node (node (lf 14563844233) (lf 109963242962996) (lf 14563844233) (lf 14563844233)) (lf 8254890043) (lf 51132995624981) (lf 1859795)) (node (node (lf 12953329821) (lf 139652339056726) (lf 12953329821) (lf 12953329821)) (lf 35738356260897) (lf 1810525) (lf 141304358969537))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 468418346611163204) (lf 1892579)) (node (node (lf 14161207443) (lf 139648446742556) (lf 14161207443) (lf 14161207443)) (lf 11879686313) (lf 14966989007) (lf 15906480301)) (node (node (lf 119859250946194) (lf 126456722931776) (lf 119859250946194) (lf 119859250946194)) (lf 35738222026805) (lf 1761367) (lf 140754200461544)) (node (node (lf 1368227) (lf 17046683755) (lf 1368227) (lf 1368227)) (lf 141300197728433) (lf 123709890928845) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 3244315) (lf 155655) (lf 155655)) (lf 10846892702916925472774) (lf 11953868503918561476612) (lf 69825498701911)) (node (node (lf 11342520453) (lf 3211631) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 745549) (lf 128108608413863)) (node (node (lf 14295474325) (lf 15436374118) (lf 14295474325) (lf 14295474325)) (lf 33538661834789) (lf 114912858284177) (lf 16040927409)) (node (node (lf 8117414157133615939724) (lf 16644595832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472861) (lf 136904298930391) (lf 141304224522429))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 47833655336967) (lf 140202833862863)) (node (node (lf 3154255887) (lf 105562780467216) (lf 3154255887) (lf 3154255887)) (lf 11879702695) (lf 1679437) (lf 15638257865)) (node (node (lf 14429642887) (lf 116559507521576) (lf 14429642887) (lf 14429642887)) (lf 12819259543) (lf 6107603027) (lf 1007667)) (node (node (lf 2214830097) (lf 126458065109076) (lf 2214830097) (lf 2214830097)) (lf 8523341871) (lf 6241869851) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (lf 1044928033423917192) (lf 127008023044231) (lf 141302345474257)) (node (node (lf 7674638256168252850316) (lf 105563585773596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 15906480269) (lf 876643)) (node (node (lf 118757994446996) (lf 126455917625396) (lf 118757994446996) (lf 118757994446996)) (lf 8254873627) (lf 46734747664404) (lf 16980582645)) (node (node (lf 123708011454621) (lf 136354475212896) (lf 123708011454621) (lf 123708011454621)) (lf 35738289143856) (lf 53332555767885) (lf 17249050873))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 114912455614661) (lf 1099008067021586628)) (node (node (lf 46731190509587) (lf 12080930868) (lf 46731190509587) (lf 46731190509587)) (lf 106114751733905) (lf 16040714439) (lf 69826438291535)) (node (node (lf 33537319477269) (lf 16913006656) (lf 33537319477269) (lf 33537319477269)) (lf 35738221977629) (lf 51682885648406) (lf 2056315)) (node (node (lf 29140078370853) (lf 17047715966) (lf 29140078370853) (lf 29140078370853)) (lf 1153027620231151776) (lf 123709890863261) (lf 3260675)))) (node (node (node (node (lf 1106053) (lf 3244321) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 14295834821) (lf 8523620447)) (node (node (lf 13490069641) (lf 3342703) (lf 13490069641) (lf 13490069641)) (lf 15906218125) (lf 876635) (lf 1071984270166999206)) (node (node (lf 99516339626117) (lf 1925283) (lf 99516339626117) (lf 99516339626117)) (lf 32988906012708) (lf 123709085556937) (lf 17248919761)) (node (node (lf 6375612443) (lf 17047249022) (lf 6375612443) (lf 6375612443)) (lf 139100905906333) (lf 123709622493385) (lf 9445872513900345000124))) (node (node (node (lf 4630683653) (lf 3244337) (lf 4630683653) (lf 4630683653)) (lf 468396903785332744) (lf 56630687883271) (lf 1144037465621479630)) (node (node (lf 26939175854089) (lf 116557896908816) (lf 26939175854089) (lf 26939175854089)) (lf 12819226791) (lf 7315497029) (lf 2040041)) (node (node (lf 10805764245) (lf 11275165736) (lf 10805764245) (lf 10805764245)) (lf 12752142486) (lf 14430150867) (lf 67076786634802)) (node (node (lf 6509830161) (lf 16913170516) (lf 6509830161) (lf 6509830161)) (lf 12953575599) (lf 14967087323) (lf 1153061708313116862))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (lf 368675) (lf 8486466154191170060422) (lf 9445746397716005191888)) (node (node (lf 3422724115) (lf 116558702215196) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 6376005711) (lf 1925347)) (node (node (lf 1946378259) (lf 16912908340) (lf 1946378259) (lf 1946378259)) (lf 12685107355) (lf 121510599237829) (lf 2072821)) (node (node (lf 123708011454609) (lf 15772467302) (lf 123708011454609) (lf 123708011454609)) (lf 35738154827808) (lf 12839366271999406604316) (lf 17249050817))) (node (node (node (lf 40134925950983) (lf 3178845) (lf 40134925950983) (lf 40134925950983)) (lf 1053944579064430754) (lf 119310502125705) (lf 1099008066618687652)) (node (node (lf 46732801187861) (lf 1597475) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 16040714383) (lf 17114718439)) (node (node (lf 51131384569877) (lf 14227767363) (lf 51131384569877) (lf 51131384569877)) (lf 11658617006051033448476) (lf 119311441649815) (lf 13946306040904549089338)) (node (lf 99517413531813) (lf 565315) (lf 139103053717661) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (lf 11745419399) (lf 13758931077) (lf 69825364418639)) (node (node (lf 9887797121271134789636) (lf 3277179) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228259887) (lf 1794253) (lf 1908841)) (node (node (lf 7822230220957683957892) (lf 2064547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 123709085556881) (lf 1153052362330144976)) (node (node (lf 6375612431) (lf 126457259802696) (lf 6375612431) (lf 6375612431)) (lf 9298010295745849426076) (lf 16711885013) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 127007486189767) (lf 53332622934096)) (node (node (lf 44533509398537) (lf 15771762704) (lf 44533509398537) (lf 44533509398537)) (lf 16040583343) (lf 14027432133) (lf 16712016041)) (node (node (lf 14563942551) (lf 139649252048936) (lf 14563942551) (lf 14563942551)) (lf 1531963) (lf 14430134419) (lf 2007219)) (node (node (lf 53330676293661) (lf 14362173526) (lf 53330676293661) (lf 53330676293661)) (lf 17114325167) (lf 16846151899) (lf 141304359002337))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (lf 483363) (lf 40136939708425) (lf 9445746397715736690848)) (node (node (lf 12013707411) (lf 10469859356) (lf 12013707411) (lf 12013707411)) (lf 12953460911) (lf 7449731143) (lf 1941709)) (node (node (lf 10404369013426366930962) (lf 109964048269376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12550824091) (lf 9003002018649834406036) (lf 2007221)) (node (node (lf 319523) (lf 16643981419) (lf 319523) (lf 319523)) (lf 106115691323553) (lf 123709890977949) (lf 141303956119745))) (node (node (node (lf 9740205138888510980100) (lf 3342685) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094009381) (lf 119310502109321) (lf 61029808365639)) (node (node (lf 10537312403) (lf 13423108168) (lf 10537312403) (lf 10537312403)) (lf 11289668610479358230546) (lf 53331750395977) (lf 17114718383)) (node (node (lf 103914654638235) (lf 15033172035) (lf 103914654638235) (lf 103914654638235)) (lf 103916399665309) (lf 972895731106496662) (lf 17114816731)) (node (lf 12148088997) (lf 1614019) (lf 9298167940976811278492) (lf 3244301))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (lf 1368103) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 13490004103) (lf 3342691) (lf 13490004103) (lf 13490004103)) (lf 11879686285) (lf 8560262142083443769480) (lf 468430992672604198)) (node (node (lf 117110136283283) (lf 15033172003) (lf 117110136283283) (lf 117110136283283)) (lf 1466515) (lf 12396644407632502292496) (lf 9372022478413690945710)) (node (node (lf 6936696433977169445004) (lf 1597547) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472885) (lf 136903762043093) (lf 141304224768189))) (node (node (node (lf 873787397950718084) (lf 3309863) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 56630151028807) (lf 140202833862875)) (node (node (lf 112710479093893) (lf 10939924496) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 1794243) (lf 16712016103)) (node (node (lf 1237139) (lf 11274838056) (lf 1237139) (lf 1237139)) (lf 9002857884217955877012) (lf 8265082710607389065360) (lf 1153051262549885104)) (node (node (lf 423355958903881742) (lf 139651399532616) (lf 423355958903881742) (lf 423355958903881742)) (lf 69823350956079) (lf 1794139) (lf 69826371108926))) (node (node (node (lf 11074183301) (lf 3244351) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 127008023109831) (lf 53332488618016)) (node (node (lf 6493974569610265067656) (lf 10940022812) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 13758931085) (lf 1925227)) (node (node (lf 14563942537) (lf 116560312827956) (lf 14563942537) (lf 14563942537)) (lf 4228341811) (lf 51132995510293) (lf 1859763)) (node (node (lf 15100813469) (lf 126458870415456) (lf 15100813469) (lf 15100813469)) (lf 35738356162593) (lf 53332555817045) (lf 17249067233))) (node (node (node (lf 13355786375) (lf 3260747) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 468414498119122952) (lf 15906709701)) (node (node (lf 7748434236364146507923) (lf 11274616867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 16040730831) (lf 16980484301)) (node (node (lf 1286173) (lf 12885778496) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 47834326425623) (lf 140754200461528)) (node (node (lf 1466531) (lf 17047576702) (lf 1466531) (lf 1466531)) (lf 141300197728417) (lf 139103322218709) (lf 3195139)))) (node (node (node (node (lf 548871) (lf 3277083) (lf 548871) (lf 548871)) (lf 10847144907794593103878) (lf 117111747322053) (lf 6510338135)) (node (node (lf 13490004101) (lf 3244399) (lf 13490004101) (lf 13490004101)) (lf 15906218149) (lf 876621) (lf 127008828350631)) (node (node (lf 12147925125) (lf 876579) (lf 12147925125) (lf 12147925125)) (lf 33538661834773) (lf 15101206735) (lf 17248936145)) (node (node (lf 8117414157133615890572) (lf 2064451) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103915996946589) (lf 15101272279) (lf 139104127525053))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (lf 26940786647049) (lf 56629748359175) (lf 140202699612375)) (node (node (lf 9961593105863934074886) (lf 9664225296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819243183) (lf 5436448837) (lf 15638257833)) (node (node (lf 1761431) (lf 117659019165736) (lf 1761431) (lf 1761431)) (lf 12013854871) (lf 5704933395) (lf 811091)) (node (node (lf 4362346525) (lf 14227955796) (lf 4362346525) (lf 4362346525)) (lf 11732696719620923932718) (lf 6376087635) (lf 1153061709118554334))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (lf 1044931881915957384) (lf 8486466157489772093634) (lf 123709890896033)) (node (node (lf 7674638256168252850312) (lf 10469531676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 8707854109071898083468) (lf 1007723)) (node (node (lf 118757323341960) (lf 12080472116) (lf 118757323341960) (lf 118757323341960)) (lf 4501284810151336230938) (lf 414377900465750036) (lf 2040053)) (node (node (lf 12953329809) (lf 16913268832) (lf 12953329809) (lf 12953329809)) (lf 35738289143840) (lf 53332555767837) (lf 141304224751841))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 119310502125765) (lf 1099008067021586596)) (node (node (lf 46732801122323) (lf 12885426211) (lf 46732801122323) (lf 46732801122323)) (lf 12953460905) (lf 13893165199) (lf 69826438291503)) (node (node (lf 51129505521685) (lf 139650862661696) (lf 51129505521685) (lf 51129505521685)) (lf 35738221912093) (lf 47834259308566) (lf 8523833435)) (node (lf 29139809902597) (lf 1153027620231053472) (lf 139103322218653) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (lf 11342766215) (lf 117111478853765) (lf 69825364451415)) (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (lf 8707709976289488437388) (lf 12175328519692063703106) (lf 1044962122311188646)) (node (node (lf 117108525670533) (lf 16643981347) (lf 117108525670533) (lf 117108525670533)) (lf 32988906012692) (lf 14027432137) (lf 17248919729)) (node (node (lf 2214780943) (lf 116561655005256) (lf 2214780943) (lf 2214780943)) (lf 7084401006900703232156) (lf 136904298930389) (lf 9445872513899808129212))) (node (node (node (lf 4630814725) (lf 3326257) (lf 4630814725) (lf 4630814725)) (lf 468400752277372936) (lf 98531217785703672605851654) (lf 1144036915530088654)) (node (node (lf 44533509398543) (lf 117657408552976) (lf 44533509398543) (lf 44533509398543)) (lf 11745419407) (lf 5167947789) (lf 1908937)) (node (node (lf 10134659209) (lf 15771959336) (lf 10134659209) (lf 10134659209)) (lf 11946737814) (lf 14698586323) (lf 2056437)) (node (node (lf 6510092321) (lf 139652204838996) (lf 6510092321) (lf 6510092321)) (lf 17114341567) (lf 16846135515) (lf 1148555359906676926))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (lf 483373) (lf 8486466157489704943750) (lf 8302034753247350751392)) (node (node (lf 3422740499) (lf 117658213859356) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 7449747535) (lf 2056427)) (node (node (lf 3959660571) (lf 139650057355316) (lf 3959660571) (lf 3959660571)) (lf 16845873339) (lf 121510330671253) (lf 16980549845)) (node (node (lf 1008911880453062800) (lf 136354877866086) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115691421873) (lf 12839352759550854397980) (lf 141304224555201))) (node (node (node (lf 40134925950981) (lf 3195229) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 128106595147913) (lf 1099008067021340836)) (node (node (lf 46732801122309) (lf 1335363) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 1712209) (lf 16040911055)) (node (node (lf 2213753419977885646860) (lf 14228676692) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 106115557187765) (lf 118211661586583) (lf 17114833147)) (node (lf 95119098552453) (lf 581699) (lf 139103053652125) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (lf 15503581351) (lf 14295801989) (lf 6376054863)) (node (node (lf 86321394720901) (lf 3309947) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 1925325) (lf 66527500755017)) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 14027432081) (lf 1153052362330144944)) (node (node (lf 1812127759) (lf 13422649416) (lf 1812127759) (lf 1812127759)) (lf 1564735) (lf 15101272265) (lf 69826438225983))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 113812943986823) (lf 436900847076114464)) (node (node (lf 2951623176328392572936) (lf 136349106503696) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040452239) (lf 14832771277) (lf 15638012073)) (node (node (lf 14563860617) (lf 105565196386356) (lf 14563860617) (lf 14563860617)) (lf 4228358203) (lf 14698569875) (lf 2056419)) (node (node (lf 53330676293649) (lf 15772336214) (lf 53330676293649) (lf 53330676293649)) (lf 1144019871287689390) (lf 14967070875) (lf 141304359002305))) (node (node (node (lf 2582715319200744800263) (lf 3342663) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 876603) (lf 57729796874311) (lf 9445746396616225063072)) (node (node (lf 14161191059) (lf 15771861020) (lf 14161191059) (lf 14161191059)) (lf 11879702673) (lf 5302181903) (lf 1941677)) (node (node (lf 102814874558611) (lf 116561118134336) (lf 102814874558611) (lf 102814874558611)) (lf 16845856923) (lf 9002984002601856041108) (lf 16443416757)) (node (node (lf 417827) (lf 16644923512) (lf 417827) (lf 417827)) (lf 141300197744817) (lf 139103053766869) (lf 17248821441))) (node (node (node (lf 9731907719) (lf 3318163) (lf 9731907719) (lf 9731907719)) (lf 3020201997) (lf 8560262142083443769540) (lf 56631493189671)) (node (node (lf 12147925139) (lf 14227767331) (lf 12147925139) (lf 12147925139)) (lf 1482931) (lf 44535388905489) (lf 16040714415)) (node (node (lf 103914386186381) (lf 15033983072) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021045) (lf 999917878962077846) (lf 17114816699)) (node (lf 11342749829) (lf 1630403) (lf 9298154428528259072156) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 46734143692805) (lf 6510338139)) (node (node (lf 110512261111943) (lf 3309933) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 8560262142083443753096) (lf 495453140528185382)) (node (node (lf 10537312389) (lf 15033720928) (lf 10537312389) (lf 10537312389)) (lf 12550824083) (lf 123709085573321) (lf 17248936173)) (node (node (lf 8117288054694580748428) (lf 1925315) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557073053) (lf 14564384981) (lf 141304224719037))) (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 43435608825863) (lf 123710025162959)) (node (node (lf 918828891648401540) (lf 92368640737296) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 1925339) (lf 15638257865)) (node (node (lf 14429642899) (lf 13087604776) (lf 14429642899) (lf 14429642899)) (lf 1098981675319459988) (lf 1728595) (lf 1007715)) (node (node (lf 423372451980984334) (lf 117661971955796) (lf 423372451980984334) (lf 423372451980984334)) (lf 8523358271) (lf 6376104027) (lf 572024230268092478))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 118211393151111) (lf 141302345490653)) (node (node (lf 7674566190327676371080) (lf 92369446043676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605737) (lf 15906611405) (lf 893035)) (node (node (lf 87970997764232) (lf 117659824472116) (lf 87970997764232) (lf 87970997764232)) (lf 8254906427) (lf 50583239802948) (lf 1728691)) (node (node (lf 106113677893777) (lf 15033262176) (lf 106113677893777) (lf 106113677893777)) (lf 35738221944865) (lf 53332555816989) (lf 17249067201))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 468418346611163144) (lf 15637979301)) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 14027448463) (lf 16980484269)) (node (node (lf 33537051025429) (lf 15772155968) (lf 33537051025429) (lf 33537051025429)) (lf 33539064504349) (lf 52232641372183) (lf 136905574121688)) (node (node (lf 1859747) (lf 16913465464) (lf 1859747) (lf 1859747)) (lf 869299194305052832) (lf 123709890928797) (lf 3227907)))) (node (node (node (node (lf 286739) (lf 3293467) (lf 286739) (lf 286739)) (lf 11745435815) (lf 13758963909) (lf 69825498701903)) (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 745551) (lf 131407143297191)) (node (node (lf 14295408773) (lf 1925155) (lf 14295408773) (lf 14295408773)) (lf 29140480991253) (lf 123709085573265) (lf 17248936113)) (node (node (lf 2214813719) (lf 2064579) (lf 2214813719) (lf 2214813719)) (lf 139100905971885) (lf 14564384969) (lf 9445872513900345131228))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (lf 216195324652584968) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 113261375774854) (lf 13087408144) (lf 113261375774854) (lf 113261375774854)) (lf 11879702671) (lf 6241787981) (lf 136904835915945)) (node (node (lf 14429642899) (lf 123156577386536) (lf 14429642899) (lf 14429642899)) (lf 12819161239) (lf 6107619411) (lf 811059)) (node (node (lf 6509830173) (lf 15772319828) (lf 6509830173) (lf 6509830173)) (lf 12953575611) (lf 8255135771) (lf 1153061709118554302))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (lf 1044931881915941000) (lf 7896134315035445444742) (lf 141302345474209)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215841098488869093392) (lf 1695823) (lf 1941739)) (node (node (lf 118757994446984) (lf 15772057652) (lf 118757994446984) (lf 118757994446984)) (lf 12819341499) (lf 50583239688212) (lf 16712114389)) (node (node (lf 15100813457) (lf 139653010145376) (lf 15100813457) (lf 15100813457)) (lf 292768064666468384) (lf 53332555702301) (lf 141304224751809))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 128106595147973) (lf 1062977070576468132)) (node (node (lf 29139004465157) (lf 12886237248) (lf 29139004465157) (lf 29139004465157)) (lf 11879653521) (lf 16040845519) (lf 13503516619794991923246)) (node (node (lf 51131384602653) (lf 13422362691) (lf 51131384602653) (lf 51131384602653)) (lf 33538661785629) (lf 51682885550102) (lf 8523833403)) (node (lf 10773096719422698307588) (lf 1153027620096835744) (lf 139103053717709) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (lf 15503532199) (lf 13490495621) (lf 6376087639)) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 1695949) (lf 1071984270166769830)) (node (node (lf 117110136348821) (lf 16644333688) (lf 117110136348821) (lf 117110136348821)) (lf 29140413874196) (lf 114912724066449) (lf 17248886993)) (node (node (lf 4228128791) (lf 117661166649416) (lf 4228128791) (lf 4228128791)) (lf 9298023808194401697964) (lf 15101272277) (lf 9335178535360133824700))) (node (node (node (lf 9463472261) (lf 3227955) (lf 9463472261) (lf 9463472261)) (lf 468400752277356552) (lf 98531217821735768159698950) (lf 1843297)) (node (node (lf 18143082815497) (lf 123154966773776) (lf 18143082815497) (lf 18143082815497)) (lf 16040452263) (lf 7315628109) (lf 1908905)) (node (node (lf 14563860629) (lf 136350717116456) (lf 14563860629) (lf 14563860629)) (lf 12752044182) (lf 14295916691) (lf 2007267)) (node (node (lf 35736342732817) (lf 123159664394326) (lf 35736342732817) (lf 35736342732817)) (lf 140200686117039) (lf 14832853147) (lf 141304359002361))) (node (node (node (lf 2617434119) (lf 3227975) (lf 2617434119) (lf 2617434119)) (lf 483375) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 3025491222364862709779) (lf 123155772080156) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702697) (lf 5436465167) (lf 200118431989836)) (node (node (lf 6107144219) (lf 12885450816) (lf 6107144219) (lf 6107144219)) (lf 12819325083) (lf 9003002018649834406084) (lf 16980549813)) (node (node (lf 1335331) (lf 16913317990) (lf 1335331) (lf 1335331)) (lf 106115691421857) (lf 123709890978005) (lf 17249018081))) (node (node (node (lf 40134926016521) (lf 3244381) (lf 40134926016521) (lf 40134926016521)) (lf 3288703013) (lf 119311039013061) (lf 1892455)) (node (node (lf 10182836931262867980292) (lf 1597603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3959857203) (lf 53331750412361) (lf 16040911023)) (node (node (lf 3394471143134332141580) (lf 14362001475) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 106115557187741) (lf 999917878962176198) (lf 16980599003)) (node (lf 11611218085) (lf 680003) (lf 8265136760400524181660) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 7822338331541218279556) (lf 8523604055)) (node (node (lf 95118293082253) (lf 3342715) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 1695939) (lf 66527500754985)) (node (node (lf 5838659603) (lf 17046986878) (lf 5838659603) (lf 5838659603)) (lf 1098981675319574692) (lf 15101206729) (lf 1071986469257216176)) (node (node (lf 4228079639) (lf 15772221512) (lf 4228079639) (lf 4228079639)) (lf 4362592315) (lf 16711950553) (lf 69827176546398))) (node (node (node (lf 10000375941) (lf 3244349) (lf 10000375941) (lf 10000375941)) (lf 128104984289447) (lf 127008023060679) (lf 53332622934048)) (node (node (lf 2951695233922430500872) (lf 16912613392) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1450033) (lf 15906513101) (lf 16712016073)) (node (node (lf 10805747849) (lf 12080144436) (lf 10805747849) (lf 10805747849)) (lf 4094124083) (lf 8043744303020015894674) (lf 2056403)) (node (node (lf 10625756967207516209168) (lf 136353804124246) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1581121) (lf 16846119067) (lf 17249067257))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 44535120453641) (lf 1859683)) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 7449862223) (lf 16980484301)) (node (node (lf 120409073868947) (lf 117660629778496) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 9003002017000365523092) (lf 2039929)) (node (node (lf 811043) (lf 2064491) (lf 811043) (lf 811043)) (lf 141300197744801) (lf 121510733455517) (lf 9482770506747171569856))) (node (node (node (lf 92918464454791) (lf 3162467) (lf 92918464454791) (lf 92918464454791)) (lf 3984766962290204639244) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 14295408787) (lf 14228414548) (lf 14295408787) (lf 14295408787)) (lf 12550840499) (lf 53331750363153) (lf 140203773452495)) (node (node (lf 103914654638229) (lf 15435874371) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021021) (lf 999917328870719638) (lf 16846119099)) (node (lf 12148121765) (lf 1728707) (lf 9298167940976408625308) (lf 3293455))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 548869) (lf 548869)) (lf 56627600613383) (lf 11953832472922519257092) (lf 53332690001999)) (node (node (lf 9731907717) (lf 3342701) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 647245) (lf 131407277777063)) (node (node (lf 12147990677) (lf 15435874339) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 14027448521) (lf 16040960177)) (node (node (lf 8117414157133615939732) (lf 16643981379) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472877) (lf 123709622509769) (lf 141304224653501))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 56630687899719) (lf 140202833862871)) (node (node (lf 918828892453707908) (lf 98965710602256) (lf 918828892453707908) (lf 918828892453707908)) (lf 4058562945784431820814) (lf 1053962173398220994) (lf 15638257833)) (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 12819259559) (lf 5839167571) (lf 1007699)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 8523341883) (lf 8255152219) (lf 141304358756543))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 127007486173319) (lf 123709890961617)) (node (node (lf 7674638247921714299016) (lf 98966515908636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 14832738445) (lf 909419)) (node (node (lf 972865490509791368) (lf 123157382692916) (lf 972865490509791368) (lf 972865490509791368)) (lf 3959840795) (lf 50583239802900) (lf 1126034062429536434)) (node (node (lf 123705863938193) (lf 15772418144) (lf 123705863938193) (lf 123705863938193)) (lf 292768064666468384) (lf 51133398294557) (lf 141304358772929))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 468418346611146760) (lf 15906414757)) (node (node (lf 29139004465171) (lf 12080021539) (lf 29139004465171) (lf 29139004465171)) (lf 11879686289) (lf 14966972615) (lf 1957999)) (node (node (lf 51129237069845) (lf 136352327729216) (lf 51129237069845) (lf 51129237069845)) (lf 35738221977645) (lf 51682885648454) (lf 140754200363224)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 1153027620231151792) (lf 139103322218701) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 112713432342661) (lf 6510338127)) (node (node (lf 11342585993) (lf 3309935) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 876623) (lf 1071984270166999238)) (node (node (lf 14295670933) (lf 1335403) (lf 14295670933) (lf 14295670933)) (lf 33538661720085) (lf 14027448465) (lf 17248919785)) (node (node (lf 4228128795) (lf 17046683715) (lf 4228128795) (lf 4228128795)) (lf 139100905971869) (lf 16711885015) (lf 9445872513900345131196))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (lf 468400752277372964) (lf 47834057990151) (lf 1008928926708973774)) (node (node (lf 9346855575561) (lf 109960827043856) (lf 9346855575561) (lf 9346855575561)) (lf 16040468655) (lf 6241755205) (lf 128108608430249)) (node (node (lf 14429642887) (lf 126455112319016) (lf 14429642887) (lf 14429642887)) (lf 12752142502) (lf 5839151123) (lf 679987)) (node (node (lf 4362346513) (lf 136353669906516) (lf 4362346513) (lf 4362346513)) (lf 140200686117051) (lf 4501428942933745877018) (lf 1153061709118423230))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 8486430125394151096454) (lf 141302345375905)) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 5436465223) (lf 1958123)) (node (node (lf 118757994430600) (lf 136351522422836) (lf 118757994430600) (lf 118757994430600)) (lf 12685107379) (lf 117112149942421) (lf 16712114357)) (node (node (lf 15101075617) (lf 15435915366) (lf 15101075617) (lf 15101075617)) (lf 35738289045536) (lf 51132995575837) (lf 17249050849))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 110514274869385) (lf 1099005867595432100)) (node (node (lf 46731190509573) (lf 548899) (lf 46731190509573) (lf 46731190509573)) (lf 12953460881) (lf 14966972559) (lf 13503584176538449985582)) (node (node (lf 51129237020685) (lf 13423370312) (lf 51129237020685) (lf 51129237020685)) (lf 11658630518499585654812) (lf 122610110881991) (lf 8255135803)) (node (lf 10773132750418740527108) (lf 1597507) (lf 121510330736797) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 14295867589) (lf 8523604059)) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 1679555) (lf 1071983720075411622)) (node (node (lf 117110136283269) (lf 2064419) (lf 117110136283269) (lf 117110136283269)) (lf 32988905898004) (lf 15101206733) (lf 17248886961)) (node (node (lf 6375612439) (lf 123158724870216) (lf 6375612439) (lf 6375612439)) (lf 9298023808194401632412) (lf 14564368585) (lf 9445872510601273245884))) (node (node (node (lf 10000343173) (lf 3277107) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 118211393167559) (lf 53332690051153)) (node (node (lf 26940249612297) (lf 126453501706256) (lf 26940249612297) (lf 26940249612297)) (lf 12819226767) (lf 6241755149) (lf 16712016073)) (node (node (lf 10805764233) (lf 16912810024) (lf 10805764233) (lf 10805764233)) (lf 104465551376534) (lf 14698602707) (lf 2007251)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 17114325179) (lf 14967070931) (lf 17249067261))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (lf 876591) (lf 44535120453701) (lf 9445746397716005126304)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 6375989319) (lf 2072813)) (node (node (lf 6107389979) (lf 13087801408) (lf 6107389979) (lf 6107389979)) (lf 16845889723) (lf 8117540287063797563540) (lf 2007253)) (node (node (lf 303139) (lf 139653412798566) (lf 303139) (lf 303139)) (lf 141300197744829) (lf 139103322218715) (lf 17249018049))) (node (node (node (lf 9740061023700435124228) (lf 3277149) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094042157) (lf 114912455598217) (lf 61029942616135)) (node (node (lf 10182981046450943836164) (lf 13422362659) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3557187603) (lf 53331750412305) (lf 17114718415)) (node (node (lf 3394471143134332092428) (lf 14362894422) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 139101174472891) (lf 999917878962176150) (lf 16980598971)) (node (lf 99517145063557) (lf 811075) (lf 9298167940976811344028) (lf 3326217)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (lf 15503515783) (lf 1630279) (lf 8523604047)) (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 1794255) (lf 66527500509225)) (node (node (lf 5838659591) (lf 98967321215016) (lf 5838659591) (lf 5838659591)) (lf 1098981675319574676) (lf 14027399313) (lf 1153052362329948336)) (node (node (lf 4228046863) (lf 136352864600136) (lf 4228046863) (lf 4228046863)) (lf 69823350956091) (lf 16711885001) (lf 69827176546366))) (node (node (node (lf 11074117765) (lf 3277117) (lf 11074117765) (lf 11074117765)) (lf 97318121808009) (lf 118210990497927) (lf 436900847076114464)) (node (node (lf 2951695242168969052172) (lf 139647641436176) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416622121) (lf 14832738501) (lf 16712016041)) (node (node (lf 14563942549) (lf 13087703092) (lf 14563942549) (lf 14563942549)) (lf 4094124059) (lf 1744981) (lf 2056371)) (node (node (lf 10805813393) (lf 16913186902) (lf 10805813393) (lf 10805813393)) (lf 35738356260913) (lf 9224371956933029675162) (lf 141304358969569))) (node (node (node (lf 10134560903) (lf 3195211) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 44535120437257) (lf 13060772241828601151522)) (node (node (lf 12013723795) (lf 16912711708) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 14027448519) (lf 16980484269)) (node (node (lf 119859250954395) (lf 123158187999296) (lf 119859250954395) (lf 119859250954395)) (lf 1548349) (lf 9003002018649834291348) (lf 1153058410180968664)) (node (node (lf 1351843) (lf 2064619) (lf 1351843) (lf 1351843)) (lf 106115557105825) (lf 139103053766813) (lf 3162371))) (node (node (node (lf 110510650499207) (lf 3228003) (lf 110510650499207) (lf 110510650499207)) (lf 11879686309) (lf 8560226109437932765320) (lf 495453140528414790)) (node (node (lf 99516339626131) (lf 14362001443) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 12396644407632502292552) (lf 140203773452463)) (node (node (lf 121508719763613) (lf 15436636262) (lf 121508719763613) (lf 121508719763613)) (lf 106115557138605) (lf 123709622509781) (lf 9372081034554964132026)) (node (lf 12148056197) (lf 1859779) (lf 1826911) (lf 3326223))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x159a3b8c6cb0ee1 0x181c2b349eb884e 0x17c446e49ed885a 0x27be1af83690f2a) (w 0xc6e18d87390649 0x15a24f8c2fb0661 0x41c10049f38a4e 0xed413849f5820a)) (q (w 0x1c9c3d043af875e 0x27e626180a493ef 0x1e4e3cb87330f25 0xc7a3cbc60b0ad9) (w 0x18b42ba49fb8702 0x1eb415a833693fb 0xdf41c882710772 0x1cd433949ff8f26))) (q (q (w 0x1d0c348466d8cda 0x28060fc83228ce7 0x1e32501c73d0f55 0x28163a987750dae) (w 0x6140c5835102c1 0x157c39b8556940f 0x1e3439e85588aaf 0x1dcc3c6455f8ea6)) (q (w 0x149c2a34a098ea6 0x3ec08580229417 0x189421b857a941b 0x20864468820941f) (w 0x26c2508c6d712a1 0x1d544f24a138dae 0x167c4c94a158e9e 0x165c4d74a178b32)))) (q (q (q (w 0x265a50bca17133e 0x267a50cc59f0b3a 0x286650c89c90b36 0x286e3b987bb0f21) (w 0x25a250ec10f0ab1 0x25aa3e0c7c10f6a 0x1f063e089e90f9a 0x25ac50fc6d71411)) (q (w 0x24da510c95b12d2 0x287e4948939143e 0x1942511c89710bd 0x16544964a258a3a) (w 0x1dcc3c84a279252 0x28ae3a6875e9453 0x1e42516c7c70ca9 0x28be3dc8773071a))) (q (q (w 0x28c64cb8597134d 0x28c42cd85951325 0x265c2c689b49463 0x162c2cd89949467) (w 0x1eec4b34a339466 0x1f063e089e513ce 0x28d649086bb12b1 0x256a51bc6d70cd1)) (q (w 0x19a251cc9590b2e 0x10f42bc4a3b8d76 0x28fe3a48762947b 0x159c520c7270f39) (w 0x291620585549487 0x291e4ac859b12bd 0x29264d1859b1399 0x2872525c7730f1d))))) (q (q (q (q (w 0x10fc2bd4a1d8eb6 0x28a2527c627149b 0x43c4684a518f72 0xb741384a53918e) (w 0x102e205855694ab 0x235252bc51d0cb5 0x247a52cc8cf0b36 0x250252dc929021e)) (q (w 0x254252ec993021e 0x1e4a52fc74f0e92 0x1cfc3c74a618dae 0x1d4c4d74a638e72) (w 0x43c4d94a658e92 0x21ec4324a6792a6 0x29a612e8493105a 0x253a535c6f904e1))) (q (q (w 0xcca536c7550e92 0xbfc18f4a6f8426 0x10fc0114a718206 0x29d60f8831a94e7) (w 0x20ba53bc39b0661 0x1562417c25d0fde 0x84c19a4a798a62 0x29f6181833094f7)) (q (w 0x201a53fc21300d9 0x4244a148079126 0x1562529ca53020e 0xc7a540c5f10ea6) (w 0x12e42414a8385f6 0x9fc1384a858902 0x24544c48022950f 0x2a2639b87909313)))) (q (q (q (w 0x17cc545c6dd0f25 0x16342cf89bc951b 0x267c2c78994951f 0x18243204a8f951e) (w 0x2a4e18180229523 0x1d4c54ac38f063d 0x83419a4115822a 0x2a661798314952f)) (q (w 0x24ea54dc3b704e1 0x29ca54ec947039e 0x73c4ad4a7387f6 0x7044af4a9f934e) (w 0x7841244aa18386 0x149c2a44aa383be 0x29363108a4c954b 0x1c62553c76b0f41))) (q (q (w 0x1d141994aa98dae 0x2ab63ba85be9557 0x1942557c6c11545 0x1b5c38d4ab18bce) (w 0x2ad639785489567 0x1c0a416c82d04b9 0x2a4c1994ab789d2 0x129a549c2150882)) (q (w 0x196c27385b1097e 0x1ce43c64ab98cb2 0x9324ffc9ff1577 0xb843914abd85c2) (w 0x41c0a74abf8dbe 0x78c1994ac18382 0xa2c38d4ac383c2 0x2a52562c6c1049a)))))) (q (q (q (q (q (w 0x8a54ac2fb0eaa 0x92a563c1270246 0x2b1a564c6c105d6 0xe241f64ac79322) (w 0x16cc3a34acb8382 0x102e2f7840a959b 0x51a2f7c4110ab5 0x2440a64acf8122)) (q (w 0x12e425e866895a3 0x2b5620b855495a7 0x52a56bc74b0ec9 0x4140a74ad981ca) (w 0x2b76208866e95b7 0x121256fc77d0e8d 0x1cbc1894ae18a26 0x2b96304856695c7))) (q (q (w 0x2b52573c60b0acd 0x6cc31e4ad58bda 0x124c511888895d3 0x79c33548898dda) (w 0xe941e74a23845e 0xaf4576c1b315d7 0x2bc63b987aa95df 0x20ac579c8930fc9)) (q (w 0x10043344af5801e 0xdec1c6827095ef 0x3c579886095f3 0xbec1904af38926) (w 0x2bf62938ae495f7 0x19a257fc6110c81 0x1b8c3354b018dc6 0xdf41c882709607)))) (q (q (q (w 0x2c1e0fc866a960b 0x1fb2584c2b30159 0xbfc07147ed8fde 0x2c2e18087468fdf) (w 0x1512586c1b3079d 0x211c2034af795ee 0x124c42e8b0f8fc2 0x2c4e18082709623)) (q (w 0x151a58ac7750e8d 0x2c662e58b1781e2 0xf4258dc1e70629 0xeb41f44b1d857a) (w 0x137c37084a6963f 0x2c861fd87210e36 0x2c8e39082850e31 0x9c2592c74b0ec1))) (q (q (w 0x13cc3214b278ef6 0x1f9c3f2800e9653 0x1f9e3a586688fcb 0xf9a595c72f0a8d) (w 0x1c62596c2b10552 0x2cac18a4b2f8a46 0x2cc63a787609657 0x2b7a599c6110c79)) (q (w 0x20bc4484b358a6e 0x86c5898330966f 0xbec18e4b3983c2 0xc041ab87469677) (w 0x86c0f082711672 0x8461088270967b 0x97259fc39b0f3d 0x7f459d4af595ea))))) (q (q (q (q (w 0x20ae415825c9683 0x9c2430c8610925 0xde41384b4386e6 0x1f244f443798716) (w 0x1b5c3354b458f7a 0x2d2655a8314968f 0xc7a5a5c3bb0661 0xa1c18f4b4d8086)) (q (w 0x2d4604d818a969f 0x19aa5a9c6e50f29 0x10042a44b558dca 0x2d663e4876096af) (w 0x3a5adc7290f41 0x151a3f0c7e10fbe 0x1f7a5aec8df0b96 0x18f23efc00f161e))) (q (q (w 0x46c2b64b0f8b96 0x2c9e3698b2696bf 0x1eb25b0c4010a89 0xe7c59b4b638ee6) (w 0x1e743d082a50dda 0x2d9626f8720966f 0x2c2e13887811615 0x27025b3c3a50795)) (q (w 0x106c3374b698c16 0x2db62ff857696d7 0x19025b7c09d0191 0x8dc3354b718c16) (w 0x2dd6179833096e7 0x12125bbc2e70191 0x10442aa4b798822 0x24ac304893896f7)))) (q (q (q (w 0x14d4181874696fb 0x1a242cc876496ff 0x1f244a84b8194be 0x1d1c091853c9707) (w 0x9c41a6835313e2 0x86c57d831f050e 0x127c5c18a0d05f6 0x163c2cf844d0942)) (q (w 0x1ac1fd81e10eca 0x2e0452f868b0d12 0x283652f86890ec2 0x2e0607885cb1415) (w 0x2e0e344858f15ad 0x26fc20f8afd1689 0x2e1e04380c4970b 0x2c2a5c2cb831709))) (q (q (w 0x4c3358b550a7a 0x1d1a585c41d008e 0x80418080130a7a 0x19bc3c086e504e2) (w 0x56c1dd453d8cd2 0x14f6585853c8f03 0x86c18381e1170a 0x11343a5849f092a)) (q (w 0x1a2c5c1806b07f6 0x2c2e3448a0d042a 0x1d2c585853d1361 0x2e0c2268495093e) (w 0xc1c03583fb03c2 0x1a2c50682150436 0x14f63448b250d12 0x28362cc874d0ec9))))))) (q (q (q (q (q (q (w 0x2c2e344859f15ad 0x11343a4858f0ec9 0x2c2c29e84a113be 0x1a2403583fb141a) (w 0x2c2e2f885588a7b 0xc4a592c2cb1179 0x6b431e4b8381e2 0x2e262988576970b)) (q (w 0xd661ad83590e8d 0x2ba21adc06f0289 0xacc0614b8b8c16 0x2e3604d8b868567) (w 0x53a5c7c3510729 0x46c2b54b918126 0x2e5616583d09727 0x2d0a5cbc74f0ec9))) (q (q (w 0xa1c1cb4b4386fe 0x2e6e0ff83209733 0x19aa5cec1e7062d 0x194a5cfc66f0982) (w 0xe943d04ba189be 0x1c6a5d2c61d1747 0x1d925d3c721097a 0x19fa5d4c74d0b06)) (q (w 0xc725d5c56b0e56 0xa143c7873f04fe 0x54c0aa8a68975b 0x97c13183ba82ab) (w 0xa041ba8270975f 0x2cea5d8c3eb07d2 0x2ece17d8b4d969a 0x2ed629b86210ae9)))) (q (q (q (w 0x2ede09685390af1 0x2ee61f6827f0635 0x1a1e38f86870e45 0x2eee1d986270f5d) (w 0x2d0a5dec61d13cd 0x9c25dfc38313be 0x19c25e0c375070a 0x1ac1994bc38802)) (q (w 0xa240c54bc580d2 0x1ba43758a68978f 0x2f2e39586829793 0x8825e6c6610d21) (w 0x2aac1988bcf8562 0x1840a64bd18e8a 0xcc45e28bce97a7 0x2f3e09585790666))) (q (q (w 0x42c0a780390641 0x2f5e16c83ea97ab 0xfac1f683b11781 0x9c45e08b1e97b3) (w 0x2c7e5ec82e505b2 0x179c5edc5110cb5 0x2f7e22b854497bb 0x2b0a5f0c50b0cb1)) (q (w 0x2f3e5e78be38256 0x2f9628586250cb1 0x2f9e31085d90ca9 0x78415481270441) (w 0x2b6a5f4c32f0662 0x19942ad4beb8116 0x2fbe20f869697db 0x2fc64df861d13d1))))) (q (q (q (q (w 0x2fce2bc86890665 0x2fd60a680370291 0xc8418f834d1731 0x2fde15483ea9733) (w 0xc7a5fcc11b0661 0x170407287910e7e 0x9c25fdc5450a92 0xfb41d683b105ca)) (q (w 0x86c1974bfd87d2 0x3006213856c97ff 0x9c2601c41f0d05 0xecc1974c05875a) (w 0x3026373868e980f 0x26625ddc7c71775 0x1e3a605c69f0d3a 0x1e3c4ef4c0d8dae))) (q (q (w 0x30462c5814c981f 0x1a4a543c2ab150d 0xbf45434c1380c6 0xc961f6831f064a) (w 0x27ca60ac10f0ab5 0x1d0c18e4c178c3a 0x1d0c1904c198e6a 0xabc1f54c1b8e6a)) (q (w 0x1d6c2988c14983b 0xfac15787ac983f 0x12f432d4c21875e 0x309626480a69847) (w 0x1c7a3f6c7ed001d 0x309e16c83eb0572 0x1a4a614c6270af5 0x119a615c6610d42)))) (q (q (q (w 0xb645a14c2d80ea 0xec45fb832e985f 0x4ac60b89ba97ef 0x1841994c178236) (w 0x87c1994c31829a 0x2fc44f989be9867 0x2d0a61ac11b0256 0x30de1f683eb0762)) (q (w 0xeea5cdc7591735 0x1bc41104c39869a 0x30ee3d6832f0df2 0x2a6a61ec6b30e45) (w 0x9a41cb4a9b8772 0x310615a832e987f 0x310e3b983b90f5a 0xbec4f882b10665))) (q (q (w 0x311e3bb8271188b 0x30e64f88c451871 0x15da5a7cb4f0641 0xe6c19a4c498c4e) (w 0x42c5cd4c4b8406 0x313e2138960989b 0xcd2326c64d029d 0x2a6c4f84c518552)) (q (w 0xbec61c831e98a7 0x31563ed8bfc9873 0x2be262bc3b313e1 0x1eb262cc2fb1886) (w 0x1aa42414c5b964e 0x1ac43b04c5d8a3a 0x31862f1855898bf 0x318e1c3837704e1)))))) (q (q (q (q (q (w 0x1e74604c41f1811 0x319e3a8878e98cb 0x31a612f82690731 0x31ae63182af16c5) (w 0xfaa636c6610d1d 0x156a628c3b118a2 0x110462e4c6f8076 0x1ebc37c8b2698bb)) (q (w 0x30bc5fe4c718f62 0x1cec3384c2f986e 0x1e3a639c78d186f 0xc7c192873f0d9a) (w 0x27e2192c38307d2 0x19458449f98082 0x1dfe369877e9613 0x114a381c6cf0e05))) (q (q (w 0xfec225445387f6 0x113e1fd844e8897 0x1072226c3fb0899 0x161c507441d87f2) (w 0x8860f08220941f 0x802228c3fb08a1 0x1b3c55b420183be 0x31d63a78b3a956f)) (q (w 0x307a57dc74f15f5 0x77c5434c1f8b0a 0x27ee08389fa950f 0x822362c6c50da9) (w 0x764105420983b2 0xbe60ed82f88417 0x102236ac1df13e9 0xfc4203440987e2)))) (q (q (q (w 0x10d61f98434880f 0x1bba219c3f30865 0x1b1c37646ef8d8e 0x197e364865e8ddb) (w 0x7ba0f6c1d703d9 0x1d5451741ef83ae 0x28be2c38a4e93eb 0x2c0a527c91d158d)) (q (w 0x1d5c56e4ac78ea2 0x2c0e3a88b5495bb 0x2daa5aac1bf1719 0x1d6c60a4b6b8eae) (w 0x30563a88c72971b 0x2b125d6c38d1759 0xfe455c4ac585c2 0x2c861328b209573))) (q (q (w 0x2a4a4f7c75313dd 0xf846354a9387f6 0x2f263638bc898d7 0x2fea4ffc77313fd) (w 0x1fac0074bfb8eaa 0x1f8e3f1800e8fd7 0x972007c7e9001d 0x20a412e47e9904e)) (q (w 0x209e41a82f884bb 0xbe2414c83705f1 0x217424942f99072 0x20de42f8492906b) (w 0x124a41cc8630925 0x219c249485d90ca 0x217e43f865e8927 0x197a431c8830cbd))))) (q (q (q (q (w 0x21f432f48659102 0x219e44c87708cbf 0x1dc243ec89d0ee1 0x225440d47719136) (w 0x214644a88509037 0x20d23f4c8950fd1 0x225432f4835912a 0x21ce44b88728cbf)) (q (w 0x9723f1c8970fc5 0x225c41b425d912e 0x200e4498802906f 0x207a40ac8931029) (w 0x224c424481f9126 0x215644988549093 0x217a413c893104d 0x2234425485f9126))) (q (q (w 0x215e44688569097 0x20e2007c88d001d 0x21ec3fa4839911a 0x1ff643d87fc8feb) (w 0x2132406c87b1019 0x21ec42c484d90f6 0x21b643d886c90b3 0x21723f5c87b0fd5)) (q (w 0x21143ff485d90f6 0x206642288188fff 0x2092407c845101d 0x21143fb4825908a) (w 0x201642288048fef 0x20ca420c8451081 0x26140114833908a 0x127624e8022908b)))) (q (q (q (w 0x8a1fec3fd0045 0x23c401143f987f2 0x21fe4c1802290f7 0x8a1f7c3ef0045) (w 0xffc01143fb87f6 0x125e24b802287ff 0x8a251c4a30045 0x25bc0114881924a)) (q (w 0x22364b980229107 0x8a449c9570045 0x26440114895931a 0x22664bb8022912f) (w 0x8a44dc97f0045 0x24fc011489d92f6 0x22b6456802291e3 0x129a011c8cd0045))) (q (q (w 0x23d425340218042 0x5e00b84a6919b 0x233200ec01d094d 0x244442244a79222) (w 0x21ee0ea887a908b 0xfba43fc90f10fd 0x7941ff43ef91e6 0x23363a78bb287ff)) (q (w 0x2192431c1dd10c5 0x77432f486583ba 0x217e0ee885e8cbf 0x220a440c8e51101) (w 0x23f4446488391f2 0x224e4768892911b 0x225a44ac9191129 0x240444c4897923a)))))))) (q (q (q (q (q (q (q (w 0x226e484889a9133 0x23c244ec9051139 0x228c45648f191d2 0x8e46180229147) (w 0xcd2456c7551759 0xf4c63548f59672 0x24fe3968314924b 0x255e09381231125)) (q (w 0x237a4b7c08318b9 0xbd457a497386d2 0xc4c0f5897785ee 0x1acc5bc497b862e) (w 0x26224c1c51d12ff 0x276c00b801d0042 0x147420a8484930b 0x48c1fc498d8d66))) (q (q (w 0x48c4c44991824e 0x8543494b39824e 0x1ddc170839296f3 0x1b5c3c9878d0e46) (w 0x1c625d6c6b50ea2 0xc7a5d9c6d90a2e 0x1cfc3bd8b4f072e 0x7e417f832098bb)) (q (w 0x31ce54d833098d7 0x152263bc36907a1 0x4344404c7981e2 0x1b042414c7b81fa) (w 0xda45b34c7d8a3a 0x2504213894898ff 0x320e378871a9903 0x15b429784290fc9)))) (q (q (q (w 0x185442e4c858ad2 0xfec2404c878c36 0x322609181271322 0xbec645c1f70641) (w 0x1ccc62e4c8d8eaa 0x323e285865098bb 0x48c4404c918c52 0x8543484c93824e)) (q (w 0x198464bc6f1192b 0xed41f54c998d6a 0x249663189251937 0xfa416b82e31809) (w 0xec41f542e387da 0x3276200855c980b 0x2bca492c92507d1 0x15f2579c52b0a52))) (q (q (w 0x2ad41894c9f8bfe 0x8141038af49943 0x328e3b987ae95eb 0x2a9a652c39b07c9) (w 0x1cf42bc4aa78c06 0x32a6302863c994f 0x32ae37385ff0f55 0x32b60ec81d7045d)) (q (w 0x1512657c0e50a91 0x180c31e4cb18b86 0x32a265ac5c31967 0x18ac4c24ca98b86) (w 0x32e63bb8790996f 0x1e82659c5c51965 0x10ec23e4cbb8bfe 0x29162f68a44997b))))) (q (q (q (q (w 0x5c00e80211125 0x5c00e8896997f 0x1eec6514cc193c6 0x33162e085469987) (w 0xe9c3d04cc78f2a 0x6260b08188874f 0x1e7a664c0e50ab1 0x1512665c299053a)) (q (w 0x1e8a666c3f507e2 0xb3c667c299053a 0x334e3dd8a4a99a3 0x3356280883510d1) (w 0x256266bc7b715e1 0x1edc6514cd989fa 0x1b3c15a8af899b7 0x4b444a4cdd83c2))) (q (q (w 0x75c1184cdf825e 0x21b42804ce183b2 0x339602b868299c7 0x137626b84dd0cfd) (w 0x339e1c1838111bd 0x33a63aa83831505 0x1c82672c05519c9 0x2be41914ceb8de2)) (q (w 0x13d44304ced8eaa 0x1d541c18b3a99df 0x262c3e8895499e3 0x1b2c363879c99e7) (w 0xe7c3b687a099eb 0x1edc3e8896a99ef 0x25a43e289e899f3 0x1d6c4d84cf999f2)))) (q (q (q (w 0x33f621e868e99f7 0x5ca67fc6f10d52 0x134c3ce4d0186c6 0xfe2681c60d0c82) (w 0x13f42334d05808e 0x33ee3aa8cfa9a0f 0x2efa684c1171129 0x1e82685c3831232)) (q (w 0x77c6824d0d8736 0x32fe4b28cbe9a0b 0xf3a445c88b0dd9 0xf3c4aa4d0f8742) (w 0x344e3b6879e9a23 0x34562ad84bf0bf1 0x292a68bc6f715e1 0x1d541c68d198dbe))) (q (q (w 0x34763db8a289a37 0x80c19b4d1f8eaa 0x841fd4d218236 0x349644886ec9a47) (w 0x349e3d9832d0af9 0x20b2694c6f10d21 0x1a42695c2bf058a 0x346a696c6f50436)) (q (w 0x7444c4d2f8f6e 0x34c64dd8021002e 0x17ba699c3b107cd 0x15e269ac75b0206) (w 0x1eba69bc43f025e 0x1dcc3db8d1b1536 0x34e610182309a37 0x261269dccf714d1)))))) (q (q (q (q (q (w 0x1e5269ec5f30bbe 0xebc6384d3f8eee 0xebc62d4d418f8a 0x316e3e282e505b2) (w 0x316c35486f1174d 0x120a6a1c7c50de2 0x26126a2c6a9087a 0x1e3a6a3c5070a26)) (q (w 0x18444f44d498eee 0x353636f878e9a97 0x34126a7c27115f2 0x300c2be4d51803a) (w 0x1834301885c9807 0x32c62948cb08c07 0x33064f180211981 0x9c26a9c5c10c79))) (q (q (w 0x278a6aac2e505b2 0xc726abc6d30f56 0x355a6acc1e303be 0x1cfc1904d578d9e) (w 0x357622485789ab7 0x348a6afc2ef07d9 0x322691c437087e 0x10f42bd4d6185b6)) (q (w 0x1fc28f84829ac7 0x120c01d847a9acb 0x15cc5618bd09acf 0x35a62d9877e8ae7) (w 0x35ae21f812f0af5 0x62a6b6c53907f9 0x1be43d64d6f813e 0x1b742f68a089ae3)))) (q (q (q (w 0x154e2a983229ae7 0x13d423084d70c81 0xb0e1618d0e9aeb 0x1902666cccd12e1) (w 0x9d416644dd89ba 0x134c267867e859b 0x25b226ec4dd1a1f 0x35de1f983f108c2)) (q (w 0xcba6bcc60f0c81 0x18ac2ba4d7b841a 0x325e3558c969afb 0xfea6bfc6e70d01) (w 0x17842ea80d7002e 0x360603485550ab6 0x17da6c1c58f0ec5 0x19022fbc5fd0932))) (q (q (w 0x1b5c3ca45fd89fa 0x361e0dc8b0e9b0b 0x28fa6c4c107063d 0x1d342ad4a3f8f96) (w 0x3ec04188809b17 0x53a6c6c149029a 0x2ee26c7c08b0216 0x2ee63e383af06fe)) (q (w 0x1f4c192c7550649 0x364e3e7878c9b23 0x167451f4d958dae 0x365e2f18556947f) (w 0x3012492c3b31249 0x2ff41bb8c631aaa 0x366e09581489b33 0x1f1c1d98c511761))))) (q (q (q (q (w 0x36763788c5a9763 0x18946cfc063089d 0x304a6d0c5770af2 0x1b643364c1380c2) (w 0x369636c87229b47 0x369e19980610295 0x334a6d4c12b0aed 0x1be463183e70e0e)) (q (w 0x86419a470796c6 0x36b637287929b57 0x882492c7bb1249 0x36be03582b50d1a) (w 0x36626d8c7bb16c5 0x21c0a74db38fa2 0x1d243e687629b6b 0x1d4435887648f9b))) (q (q (w 0x4ac55585789b6f 0xe146108bc09b73 0x36ee04183fc9843 0x22026dec75913f5) (w 0x139c2274dbf85fe 0x370e2bc85771b83 0x3716493869b125d 0x371e0a4805f029d)) (q (w 0x23126e4c4f308fd 0x1d6c18f4dcb8712 0x2f2e5e589ea9b9b 0x373e36d81fd0cd5) (w 0x1d143ca86670ab9 0x3941ad4dd18e7e 0x1a421adc54908ce 0x2dc229ec68f0a7a)))) (q (q (q (w 0x19843354b718366 0x37563de8c5e9ba7 0x375e08280870289 0x2e6a620c2b91881) (w 0x376e17d8dd9822e 0x22026eec5310af1 0x10442ab40ff81fe 0x37863e48c5e9bbf)) (q (w 0x8826f1c4f30e3d 0x17c450d4de580ce 0xa141f34de78712 0x37a63a58de0850b) (w 0x119240ac81510c1 0x14c42aa4deb884e 0x1ebc6208b269bdb 0x2dea6f7ca9b0f62))) (q (q (w 0xeb45434b7b8b22 0x178c3c94df19676 0x37d628e87229be7 0x2d026fbc0e5169d) (w 0x4bc6ee4df98716 0x3fe08880fe9bf7 0x151a088c51d0cb1 0x29822d5c5a50b56)) (q (w 0x19843a34dfd8fa2 0x155402285589bff 0x380e330844e9c03 0x25c2702c08915b5) (w 0x172c2a64e078a92 0x382e3048d869c13 0x1562706c60b1709 0x165450e4e0f8eae))))))) (q (q (q (q (q (q (w 0x44c20985569c23 0x384e208896c8227 0x2e4a70ac5210cad 0x1a3a70bc3f507e6) (w 0x386e37e8e198872 0x2b9270ec6f10f55 0x2e8270fc3f507e6 0x28c5034ba18c4a)) (q (w 0x1b5c3a8878c8147 0x1ec2711c7731c43 0xfba712c6f70c52 0x11f2713c021002e) (w 0x1d646354e29882a 0x38ae305863c98d7 0xfc41f9869f08c5 0x38be14582009c5b))) (q (q (w 0x1e4a718c67f12f9 0xbac5654e338712 0x38de049814a9c6b 0x25e446585cb1999) (w 0x38e64b881cf0382 0x1e4271dc56b12e9 0x38f63dd87510712 0x1e5271fc1f90635)) (q (w 0x1e3a720c7530be2 0x1b943a88773070e 0x62c01a81469c87 0x143432c4e45820a) (w 0x15dc27385789c8f 0x392e0e781489c93 0x39362bc84e70c61 0x512727c77702bd)))) (q (q (q (w 0x12fc2ad4e51811e 0x34542ac4e538ab2 0x395616583ce9a2b 0x1d9a6eac74b1ba9) (w 0x155a3ecc59d0fb2 0x1a42bb4e578bc2 0x11142bd4e598aea 0x3976546841c9cb7)) (q (w 0x397e2c487d50ebd 0x15e2730c41d0cdd 0x1da43984e6380ce 0x399e331875e9ccb) (w 0xc7a734c55f1b2e 0x10443344e6b8e9e 0x39be040824a9cdb 0x155c3a28789063d))) (q (q (w 0x39c62cb810f171a 0x29122f7c7570bdd 0x14c42c08a458ea6 0x1d4c0848b0a9ce7) (w 0x39d629885851617 0xfc41fa8caf028d 0x39e621f8a849cef 0x38fa544c73d1511)) (q (w 0x13cc31c4e7b8706 0x39fe39e87909cfb 0x1952611cc230f25 0x11f2740c7d3039e) (w 0x3332741c511081a 0x1c8a666c5c10bca 0x3945524e8585d6 0x3a2615787189d0f))))) (q (q (q (q (w 0x726efc10f1bbd 0x1942526ca0f149a 0x14d42ac4e8b8c4e 0x389e00e8e269d1b) (w 0x389a6a4c6d71a91 0xaac38f4e279302 0x396e0948e5a9d1f 0x22c4c64e918c4a)) (q (w 0x10fc7418a4c9d27 0x17ba526c0830252 0x19843374e838a6a 0x2ab63108aac9d2b) (w 0x118a74bc6291c4d 0xfb274cc3f107e6 0x1d446064e9b85d2 0x18843128e26981b))) (q (q (w 0x379e3a98de69d3b 0x16fa74fc56712e9 0x1ec22dfc6230ef2 0x11ea750c4e109c6) (w 0x22c7144ea38822 0x155439e878c9c53 0x3a963a984b9097a 0x3962753c1cf0cb1)) (q (w 0x3f41f74ea98a6e 0x3ab613f8b029d57 0x3aaa757c5391479 0xe3c5304eab821a) (w 0x1dcc1c78c0c9d63 0x3ad61af8c0c9d67 0x20f275bc5070e41 0x198433448039006)))) (q (q (q (w 0x1acc7514eb98822 0x1c6a751c4370a0e 0x6e41e54ebb8df6 0x3afe041849c9d7b) (w 0xfba760c083028d 0x377a761c0810112 0x6cc1e54ddf8b2e 0x43c2c28a789d8b)) (q (w 0x37b62088dec94f3 0x389c5db8ebf0901 0x3afe4c088f31a46 0x232c4b885cb0a95) (w 0x38c07280f901fa 0x3a741f789790606 0x14dc2bb8d370b76 0x4ac1f883f51d7e))) (q (q (w 0x3afe1cd83368a97 0x8ca2a5cae10a95 0x6bc5754ec78406 0x14e451e8bce9d93) (w 0x24c04183ef0606 0x15da2a5c12b0a96 0x389c74e8bcf8a6e 0x38244b84ecb8a22)) (q (w 0x394082810d1196 0x137c76589790296 0x152c04584850902 0x381a2a5c12b07e2) (w 0x69c3204e07821e 0x17fc74e8979029a 0x13cc09585370aee 0x137c270857a9c13)))))) (q (q (q (q (q (w 0x38260958e091c4e 0x31e44558b551195 0x248c49e8e2d00ea 0x25c41f781fb03fe) (w 0x14e422284eb0cde 0x15ec39b87410a62 0x4ac1f883f50aee 0x152c4b68ad7130e)) (q (w 0x19a436b898a96ab 0x139c2bc87370e82 0x22aa5aac12b16aa 0x13f44658ecb837e) (w 0xfc41f98461161e 0xc045434ecd834e 0x9241258333066a 0x1a7c4be8923042a))) (q (q (w 0x39da767c9810d36 0x1d5c2aa4e779d9a 0x16c44bc8e7712e2 0x14dc2bb85ff1d3a) (w 0x3b3c7048b551c4e 0x2b5c4c3854b12da 0x17b44c54b558256 0x382629887570aaa)) (q (w 0x152273bc7410cd1 0xfc41fa8e9d95b2 0x4ac5aa8e0912e2 0x19bc01c83ee96ab) (w 0x1ce43a1830300c2 0xcca768c331066a 0x8547618ed38606 0x1a6c34f897d1246)))) (q (q (q (w 0x1bc0958e991dab 0x261c2a5896d16aa 0x38bc334454b95ae 0x2d5639b87410cde) (w 0x25e276bc51d0909 0xfcc5734ed98c16 0x152c76dc97507ea 0x38b44b64edd92f2)) (q (w 0xfbc49180831c5b 0xda41e54edf9d86 0x15244b8810f127a 0x232c2b585670342) (w 0x73c0e180e512aa 0x385c0a6814b034e 0x25d41f883f507e6 0x294270bcedd0a96))) (q (q (w 0x262c4658751199a 0x65c1e5835f06d2 0x263a666ced10736 0x15ac76e8ccd0c3a) (w 0x152c4ba83f30ace 0x381a2a5ce1707ea 0x33361f883f501ca 0xf4449182cb1155)) (q (w 0xd7c0fc81a7039a 0x333418f83210292 0x152c49e82fb0eb2 0x3f476f454b9dba) (w 0x2fd4072854912e2 0x152c4aa81cf0292 0x1bc76e83f107ea 0x22c716454b9c2e))))) (q (q (q (q (w 0x48c76183ef1246 0x385c037854b00be 0x333610a82488a97 0x532703c0fd1d05) (w 0x38b60938e178106 0x152e2a58ad7130d 0x3a726d3c1271b4d 0xfc41fa8e9900de)) (q (w 0x16c42738e269d07 0x38242aa85790aee 0x25c2704c12b0a62 0x152c34c8e091d06) (w 0x11cc6dc4e098256 0x1a0c07282030296 0xfc41fa83f30a92 0x25f4095869907ee))) (q (q (w 0x4341f74e838d4a 0x14c4703855b1a6e 0x38244b68e8312e2 0x1acc2a54e098a96) (w 0x73476c85669d07 0x1bc03a814d1156 0x248c1fa83f31d32 0x25b42a586990d6a)) (q (w 0x2e4c70489751d06 0xfd41f98e0912ea 0x46c0958e3a8a97 0x38ee1fa83f31c13) (w 0x152e2a587511315 0x26044798a9b11e9 0x3a763a88a369d07 0x3b4635086611316)))) (q (q (q (w 0x3b3a76cc0e50289 0x18742b34ecf9daa 0x3b761fa83f31dab 0x3b6276fced512e9) (w 0x3b864558549039a 0x69c71c839b1a21 0x344629f8145066a 0x208a771c7cf14c1)) (q (w 0x2e410480770fea 0x344400580070452 0x35dc07282030546 0x1bc2a486830cfe) (w 0xfc41fa83f31d32 0x1e34d845507ee 0x1dcc36b87b70f19 0x343419a400b8ea2))) (q (q (w 0x8a676d89788173 0x25c43fac5950b0a 0x16341144d11800e 0x152c688896d0b36) (w 0x3b46768897d1c76 0x8a2772c2030d05 0x3b444c3859d0b1e 0x1ed43b142298a96)) (q (w 0x16643b1454b8e92 0x1d245ac474d8e9a 0x2d661d983348f6b 0x1552768c0930909) (w 0x2822773c5e30ea6 0xcca774c5e30f72 0x1d6c1904eeb842a 0x73c61c4eed821e))))))))) (q (q (q (q (q (q (q (q (w 0x11c4c8814918a6 0x43c3ad8eed169e 0xbec114898111e6 0x34142378bb69ddf) (w 0x3bc60958da70296 0x3bce01d80450295 0x153c6248b67131d 0x2554465811906d2)) (q (w 0x5340d381cf0386 0x8a40958ef3127a 0x18c6dc454f8032 0x12643184ef580c2) (w 0x3be620d89909def 0x3bd423781cb0129 0x3bee779814b0292 0x283262ac1cf18a9))) (q (q (w 0x13f46bb4efd8d62 0x3bfe0e589791156 0x3a5a767c6991d9d 0x28243d784c10c46) (w 0x3a5e2f187730f72 0x3b7a780c1ab18fd 0xfcc78088cb1cea 0x3c0e4c58edf87ea)) (q (w 0x28241478a9b1d2d 0x3c0c4c787b914a2 0x23cc2f18eef127a 0x1fd43a982291302) (w 0x18ac74f47f59316 0x17fc27684c11c4e 0xfcc65187ad0f1a 0x1edc3b9822907ea)))) (q (q (q (w 0x2d4a504c98b0ea6 0x2a6c0d983cb06be 0x26044798a090736 0x1dcc3fa89790ea6) (w 0x1bf47184a099316 0x17fc1cd87b30dce 0x6e41b4863d0796 0x176c2f88e271196)) (q (w 0x1dcc50485c10bda 0x1fd44bc83f707e6 0x3b7c4c747f59316 0x30e23fac98b0fea) (w 0xbec0878b4f18a6 0x260447987f5127a 0x1fd64c583bd0ea6 0x389a504c10f19d1))) (q (q (w 0x156472984e70bb6 0x161429885770af2 0x25b2713c98b0ea6 0x10fc0a6854f1dfe) (w 0x15e47138eab1dea 0x3b744ba85850a62 0x262c3fa89551412 0xa161428a4a8a9f)) (q (w 0xc0415a8c6304e2 0x36c43dd8331066a 0x25542a7898f0766 0x1d4c4c088f30fea) (w 0x3b3c709454f9316 0x1a641148a0d130e 0x8a44798ef90a9e 0x1fd63588ad68a9f))))) (q (q (q (q (w 0xfcc5728dd5131d 0x16743fa4e1387ea 0x384e70989791c4f 0x25d43fac58f0fe9) (w 0x1adc56b4e139c26 0xae413846b78b3e 0x7d419983350602 0x2b5e4c088f3042a)) (q (w 0x39431b8ecd0289 0x1bc2a485451aee 0x25c41f883f51d32 0x261c4b68ecf0a9e) (w 0x17043ca4d779c26 0x28f43a28ef09c63 0x2b9407289750b1a 0xfc41fa83f30a92))) (q (q (w 0x263c2a789710452 0x25d274bcd770de2 0xfcc6bb843d15fa 0x52a74fc54f12e2) (w 0x10f423789751d0e 0x25c411483f108d6 0x12e438e446b8a9e 0x3a0c13f846b083a)) (q (w 0x3a5c3478e9f131e 0x23cc4c886610a9e 0x3b82743c2290cce 0x3b3c74c806f00ea) (w 0x384c4c383f107ea 0x255274bc54f12e2 0x73c11688ab0596 0x52c0a4806f0122)))) (q (q (q (w 0x2edc4ba8aa501ca 0x1a4c101821f07de 0x3a5c4b6846b0b36 0x26442a7897107e2) (w 0x3a1c4bc822911e6 0xf2a743c66103ce 0x1514465895502e2 0x5240d381c3039e)) (q (w 0x25d41cd8aa501ca 0xfbc1818bb70662 0x11ac2cd8693043e 0xfc41fa8e9712da) (w 0x2644330854f12e2 0x25d274cc22911e6 0x2cf44c785391c3e 0x260458187511d06))) (q (q (w 0x87c1f7898b0cc2 0x2644330846b0d26 0x25e4743822911e6 0x2b1c4c5446b9d32) (w 0x19842a7846b083a 0x922235ce870452 0xccc56b83031d86 0x11ac49182150d22)) (q (w 0x198411488f31322 0x105474b896c88d7 0xec0238ccd1246 0x25e24bac22908d6) (w 0x11ac20a89751aee 0xc82235ce3b0452 0x25b24bac2fb0eb2 0x5240a28d1108f2)))))) (q (q (q (q (q (w 0x2b5e70989870452 0x5c459ec2cb078d 0x70c0e688cb1156 0xb2c76548ab834e) (w 0x25e42e583cf1196 0x38e41cd89551156 0x80c56b8335034e 0x15242a2868301ca)) (q (w 0xfd41f9869d1c76 0x153c4b883f707e2 0x3b6a455ce13130e 0x35dc049814b0b1a) (w 0x39470488ab1246 0xfc41fa83f30a92 0x34464be854f12e2 0x1d640fc80fb0641))) (q (q (w 0x38262ff8b0e9aef 0x532688c46b1a21 0x38e62cd8e1f8126 0x32ba71dc2810499) (w 0x153c4b883f107ea 0x70c63c88ca995f 0x35dc49e8caf15ae 0x23cc4c883ef0606)) (q (w 0x25c411483f107ea 0x25f445589230a9e 0x232e688897908d6 0x25b4124869b1dc9) (w 0xfcc01d8415008e 0x384c4c3822907ee 0x11ac4be88ab1246 0x166c0d3814c95af)))) (q (q (q (w 0x2554003896d079e 0xe6c15e8a87075a 0x20419a82490496 0x2b5c4c888cb0426) (w 0x22ac4918d1112f2 0x2604479846b12fa 0x25c470989870452 0x8a635a80078a9e)) (q (w 0x248c45586a112f9 0x512003c0070452 0x189c3d542298386 0x153e3148d1688d7) (w 0xf42455c81f0415 0xa2410048cb8366 0x140c436882291e7 0x25f60fc897492f3))) (q (q (w 0xcca56bc66119fd 0x8444645718ae2 0x32be4d6801d002e 0x15ec2bb84491ad9) (w 0x7e417e831c9a23 0x345e2168afc85fb 0x1c6a52ac2d114a9 0x1e4c58286f505aa)) (q (w 0x384e293856a9adb 0x1214274806308a5 0x1bc434a4e8388f6 0x28ae2c98a2a9d0f) (w 0x232274bc0470401 0xa8c1044e99871e 0x2de274fc67f0d06 0x1f443c94eab8cc2))))) (q (q (q (q (w 0x2c1469f4ec38712 0x3cc3f64d3f84e2 0x14dc5564ecb81d6 0x2a6c5b14aad8bae) (w 0xa3c1a682709d9b 0xc4a767c7910f1a 0x1d5c6f6497792ee 0x35f629b8d7c9bdb)) (q (w 0x3b6e0498597029d 0x3b7627e81b10c81 0x168276fc10b169d 0x3b860a281490122) (w 0x3bbe095858b0af5 0x2fda755c6a71d55 0xfa45e08c210e7e 0xe525fbc3b30f8e))) (q (q (w 0x10ca1cac25f04d2 0x18244f94c21899e 0x228404788e29de3 0x3bfe09588fe9df3) (w 0x692781c7c9122d 0x2bac1d281590166 0x6fc3b8880b1142 0x12b4460885d1072)) (q (w 0x18f45878ca9099e 0x149c398856716e2 0x9640ee800d03b6 0x202e305890b11de) (w 0x18741d289f70ad1 0x48c626887a9e0b 0x3782783c2fb024e 0x109c3414de18e9e)))) (q (q (q (w 0x3c2e1d88d7a9e13 0x3c3601b86b90499 0x151a787c4010cd9 0x7647844df79bee) (w 0x1f543b14f0983ba 0x2e32788c74f0b3a 0x378448b4f138b32 0x3c5e09585789e2b)) (q (w 0x238a78cc625089d 0x45c6454f1b8d6a 0x4bc53741178eb6 0x3c765a78c529917) (w 0x3bba78fc1ab0795 0x84c43d4f218c4e 0x25f46bb83330216 0x2302791c2fb1e0e))) (q (q (w 0x49c1994f258b96 0x3c942a64f278426 0x116461c80e5020e 0x1a8447b89070d06) (w 0x1d540ee86b31e0e 0x8c41de8799122e 0x238c34c81d703b2 0x18444fb4f258d6a)) (q (w 0x49c2a389f10736 0x42c460887b0b96 0x33a44fd80e501f6 0x1d5417d8f2511d6) (w 0xd7c5b34f25922e 0xc7c795c1b91e53 0x282408788c111d6 0xbec79288fb022a))))))) (q (q (q (q (q (q (w 0x314a08ac9170eaa 0x3ec43d812703fa 0x7545a6831f063a 0x245c3aa82fb121a) (w 0xe347838c52969b 0x75408a891b169a 0x36ca08ac917121a 0x245c48681d5039e)) (q (w 0x1c7a5a6c1151206 0x1b5c35089071afe 0xaf416588a10a42 0x7740ec87cf195a) (w 0x45448189170d32 0x323208acb4d11d6 0x45478d4b4d8216 0x49c091887a822b))) (q (q (w 0x3ec085887a991b 0x3c6e7838c449aff 0x2f32792c51d0e39 0x10f46154bcd8436) (w 0x2aa2796c69f11ee 0x2c540104aa98f9e 0x19a4682840d0a72 0x1bcc48b86d70cd6)) (q (w 0x3cb421e821f0d1e 0x1a744838661121a 0x151258ac69f11ee 0x23ec3bb85271c62) (w 0x7f4200841104e2 0x2be436b866b0cd2 0x75458a88ff122e 0x1d6478d82fb121a)))) (q (q (q (w 0x1a744838661022a 0x3c8c471869f11ee 0x2e1208acf151226 0x18445c24b158b96) (w 0x240a78ac5cb1c63 0x315c48d8f1518aa 0x3c6c48681d51686 0x14840e680ca98ab)) (q (w 0x11642558cd49e37 0x151c2a686430a52 0x3c6c48185cb0372 0x315447582cb1142) (w 0x241c341868109b2 0x87c03288fb1182 0x3946bf810f020e 0xaf448588ef03ba))) (q (q (w 0x764118806f195a 0x3c8c471811503ae 0x245a477c2fb0666 0xf2c1af831f0eaa) (w 0x242e0d381cb11d6 0xb2c4758ce9122d 0x23bc0a2890b1142 0x32b417d89f10736)) (q (w 0x75c0ec823100de 0x3c1c79188e3022a 0x23be5208568822b 0x29e2485cef50299) (w 0xc82520c7550bc6 0x8443d4c558e8a 0x3c1e00b8d7f803a 0x27ca791c6b90ec1))))) (q (q (q (q (w 0x7f45814f2d8c16 0x14c42c085ee9e5f 0x3cce3788b629e63 0x1e5279ac10f1c7d) (w 0x17fc3d84f3786be 0x130420e4f398dce 0x3cf6276801c9e77 0xbf269ac5351a69)) (q (w 0x18e279fc75906e6 0x165c2f74f4188ae 0x1a44274844c9e87 0x49c04081449e8b) (w 0x224181887a9e8f 0x8547a381450666 0x3d2408d87969e93 0x11542b0841f08a2))) (q (q (w 0x3aac48344519e8e 0x3c2634d8f088f2f 0x3ada7a5cf4516f1 0x7cc1264eb78dee) (w 0x295443d82710112 0xc0c1808213041a 0x24340ea8331066a 0x7ec1264f4d8766)) (q (w 0x2e4e20f8b929e9f 0x317a7a8c301065d 0x17045b04c5f8e96 0x295e2cd8a5696c3) (w 0x23027a9c7cf1c41 0x17042f5854701e2 0x2e427aac11511ce 0x3d547a94b918b36)))) (q (q (q (w 0x76c3988769122e 0x1e5a7aac52703ba 0x3cb2228cf0908a2 0x24c3cbc1450236) (w 0x1682228c45111ee 0x3c260a481450126 0x114648184511225 0x19a464684790291)) (q (w 0x1d4436b86610116 0x1a7c34e88f7120e 0x76403782310d32 0x1144471879703ae) (w 0x11464818913122e 0x15142e087511b09 0x3032646c4010f2f 0x3d542284d858f6e))) (q (q (w 0x70440588ea88a3 0x76c18a480b834e 0x3cb608a88e703ae 0x2304405845101ca) (w 0x149c7aa89031632 0x20fa228c11511ce 0x202e1b784071096 0x114448b87490ec1)) (q (w 0x11443e484510d62 0x17ac3c84451922e 0xc44078835f1182 0x239c0eb81db062a) (w 0x17c44604761822a 0x239c1af83690f22 0x318a41fc753022a 0x24c0a34f558df2)))))) (q (q (q (q (q (w 0x178c73f8c609eaf 0x1c1a73fc7530b2a 0x20fc36f88eb075e 0x24340ea87731496) (w 0x230241fc35f0ea6 0x69c0e0863d02e2 0xd7c48681d517fa 0x23042f88a609eb3)) (q (w 0x18247ac88eb06d2 0x454473883f1236 0x245c22888fb06be 0xdbc40180f6907f) (w 0x964128800d000a 0xc4441f831484a3 0x45447381d703b6 0x200e270865a84b3))) (q (q (w 0x23ac00e81cf1d02 0x230477383690982 0x3f439e877510f6 0x37cc3c8810d0212) (w 0x239c486835f1cfe 0x178c2ca8753022a 0x9644818311107f 0x23ec48b81d703b6)) (q (w 0x96608a88e708a2 0x39fe12c87cf122d 0x5a448d86090c79 0x23ac12887bb02e2) (w 0x1cc20b4c451122e 0x76c29682518ed6 0x12b42e94f5b83ba 0x3d6c5b88ae91ebb)))) (q (q (q (w 0x21e43db891b0c12 0x5a41b480f7100a 0x39fc4818f2d0622 0x3400281db04b2) (w 0x239c228891703ae 0x164432d4005822a 0x1c9c572400d8a3a 0x21ea0b4cd03099e)) (q (w 0x39bc04481371da6 0xbac35582150496 0x139c10a844e84b3 0x146c188fe88a3) (w 0x15e2402cf030e96 0x39146bf4d039df6 0x24342f581c30c42 0x3c1a6bfc00511fe))) (q (q (w 0x22c2404d83921a 0x4947574e6f882a 0x2a1429b8f3c9cff 0x4a46098a3d0af6) (w 0x1a3c7378e7f10f6 0x23fc4868661087a 0x1477f4a85800a 0x18946118d7e9827)) (q (w 0x23042bb85eb0386 0x23ec3b080f10e7a 0xc5400288ff107e 0x239c0eb831106be) (w 0x1c0a3b0c1db022a 0x20fe38d872309c6 0xec41d682710dbe 0x318a611c90d03aa))))) (q (q (q (q (w 0x308c1f38335041a 0x24340ea82eb1e9a 0xc540378ad89847 0x308c471869d19c2) (w 0x239c0eb81db120e 0x2b664028913022a 0x23ec2988d030ab5 0x45447380e501e2)) (q (w 0x23da611c00511fe 0x2014489869f150a 0x9646118314950b 0x36640e088c115b2) (w 0x75c48681d503b6 0x7563a8811511ce 0x96679680e50291 0x21ec76e853916d9))) (q (q (w 0x3bd4049808911ee 0x228416588e30296 0x9640d381bf079e 0x1d841b489031182) (w 0x76c79680e50622 0x23fc08a88e703ae 0x1d440ea88eb000a 0x292c1af831084b3)) (q (w 0x18b43158d830dba 0x1447f81d703b6 0x246a3b0c11511ce 0x1d443b088a1874a) (w 0x1d860ea88eb04b2 0x23ac1cd8cdb1141 0x304c3b0825903aa 0x966023841c83ab)))) (q (q (q (w 0x1e4c33586690be6 0xd7c606873b0ea2 0x3cb407888c10622 0x16142c688fb0dae) (w 0x23fc0eb81db03aa 0x75608a88e7000a 0x1d8636e85170e45 0x28f2450c2bd1595)) (q (w 0x300c48348c18b1a 0xd7c60686a10e7a 0x76c0ec812b0622 0x45447381dd03ae) (w 0x1447f81d50d32 0x734290865883ab 0x1d4c2bf8c6083b3 0x354c530490d8a62))) (q (q (w 0x7542ff81b3147b 0x3d644754ad986be 0xc540ea85ff15b2 0x239c0eb89170622) (w 0x23aa56cc1db022a 0x69c0e7835f16ce 0x1b7428b865b0f26 0x188448d8d830bce)) (q (w 0x240c2c586270c4a 0x23fc48b81d515b2 0x6fc72841d5800a 0x1504732879495b3) (w 0x7760ee81db0b82 0x6ec0a28cad1df1 0x304c59981a7078a 0xd7c0ee80e51206)))))))) (q (q (q (q (q (q (q (w 0x1d440ed81d70622 0x1f444758f2d0dae 0x1edc48d811511ce 0x161447d81d50b16) (w 0x2cca2a0c00511fe 0x241c4718f49034e 0x7742a0869b0d3e 0x1b5c3a8831106be)) (q (w 0x1edc48d8f2d01ca 0x201448981d703b6 0x754609811511ce 0x162c481858511f6) (w 0x75648b800511fe 0x23fc0ea858d11ed 0x179470741d5800a 0x5341ee833483bb))) (q (q (w 0x15dc22883328a83 0x21ec29c8bb70606 0x52c77a80930112 0x75400288ff1826) (w 0x241a002cf2d01ca 0x244c34c869d150a 0x1447181d5100a 0x754609814a88a3)) (q (w 0xc540728ce100de 0x239c0ed800511c6 0x1622881d7022a 0x217a08ac3f710c9) (w 0xfdc43141d587ee 0x76e1fb865e83af 0x3cca1fbc7bb1c85 0x16046f644518f6e)))) (q (q (q (w 0x20162cb8e068cbf 0x39fa42fc75b14f1 0x16444c148638b1a 0x21ee2cd896e90cb) (w 0x37e2471c7c31921 0x1d5c5bd48e78eb2 0x23de25d8ea491d7 0x3a4a47dc7511a91)) (q (w 0x1edc75948ff8b36 0x241e2c08ea29207 0x281217ec75905f9 0x1dcc62e49138bb6) (w 0xb0e0d782c2922f 0x288248dc58d1499 0x1d6c738496f99f2 0x28160e08bf69307))) (q (q (w 0x2ec2510c7551a9d 0x1eec3834a4d8392 0x29e63558d6c8e0f 0x350a542c2ff1aed) (w 0x7c46784b6d8936 0x170c2e4849296f7 0x2fde2f58eb09763 0x3712601c0211aa1)) (q (w 0x143ef4c139816 0x308e3dc8af08fbf 0x1e3262ec7c31c29 0x17ac4644c61998a) (w 0x2cc63588b309923 0x31aa656c4c10f25 0x12fc12c4c6b8206 0x33860858956998b))))) (q (q (q (q (w 0x3272681c4270cfd 0x32762b384610a4a 0x1e4a6a1c7730e8d 0x7626a4c6df071a) (w 0x151a6a7c6270b16 0x67c1a54d518e56 0x9220abc76f02ae 0x225a6b6c0810426)) (q (w 0x4626bbc129024a 0x15aa6bfc0190022 0x200407a4d83884e 0x7ba07ac0050fc2) (w 0x42c6da4d9984ea 0x49407d81489b6b 0x16540e7814e9b8b 0x37e615a82429bdb))) (q (q (w 0x381e3678b4314aa 0x7dc60d86b516d5 0x17e42ae4e15821e 0x390e24b84a307f2) (w 0x30045b4c61116d1 0x1eb44ce89bb13a2 0x1a5c1f083d314aa 0x390c03380690486)) (q (w 0x1cfc0f187451c0e 0x2a140fc83211836 0x43c3ad811b0276 0xe0c2c285971c2a) (w 0x342a1f0c38106e6 0x5141ef8243041e 0x78c3a28e430102 0x1d6c54281f90642)))) (q (q (q (w 0xe041c18e15021e 0xf860878e3f07c2 0x90a60dc20f0485 0x2a1444e4e0783f2) (w 0x38fa728c0811c7f 0x38547288e07041e 0x271c1b98a551686 0xf861f08f35120a)) (q (w 0x20452a8c1b04e1 0xbfc68a8e43094a 0x7e419081e30e8a 0xdfc1c183730702) (w 0x3854087875b1e6a 0x6c444f43e187c2 0x1ce47754b43835a 0x5c01088a29837))) (q (q (w 0x1952703c8b9003a 0x17ac3ca48039006 0x145c2f486569c7f 0x280617d8a009c87) (w 0x3946033806b0af5 0x399602f80630af5 0x1e72737c43d1769 0x10ca309c76b0c26)) (q (w 0x1b943c64e7190b6 0x1cd43a0855c9cff 0x1904256863c8e6b 0x2cde0028b369d27) (w 0x2f220aac00502a9 0x144bd4bc9800a 0x2bd60028af492f7 0x3a3f0c0050fc1)))))) (q (q (q (q (q (w 0x143f1400f800a 0x2bce0028af28fc7 0x1f923f6c0050fd9 0x143f547e5800a) (w 0x20b6002882c8fd7 0x20aa417c005105d 0x143f4482b800a 0x976002825c8fd3)) (q (w 0x34ea642c0051909 0x145344d3b800a 0x34ae0028d2a94d3 0x3b2a4bbc00512ed) (w 0x3ad41894005800a 0x3a9627a8a689d47 0x3abe2cc85851379 0x204758c2130495))) (q (q (w 0x3c8a75ac6b51d67 0x4144c44ecb8f92 0x2d6c1894ed381f2 0x3bee41c88769df3) (w 0x16c43184eff9eba 0x3c1e1d28ec49e07 0x29a2796c5db1c99 0x3a4c799ccd50592)) (q (w 0x2ac0d24f358c82 0x3d2633983329e7b 0x198410a86a70d21 0x268427e88bc9e9b) (w 0x3d6e381871c9eb3 0x34fc39f820d0665 0x8341384f5f8f2a 0x3d8639f87770666)))) (q (q (q (w 0x3d8e3a886d71ebd 0x3d96145827f0e39 0x3b2a3f8c7e10fe1 0x18643d14ecb8e92) (w 0x3da630487a29ecf 0x532433c73110ce 0x381459c89890102 0x5c00e889c9ed7)) (q (w 0x1c627b6c9c70042 0x124a7b7c6dd0a26 0x10842304f718fda 0x1ad438d4f7389ea) (w 0x14e409685769eeb 0x3de636b87229eef 0x12fc6564f7b8a3a 0x1e4c3ba85f4995b))) (q (q (w 0x3d546d84f7d8f1e 0x2aee39f8aba9eab 0x3dfe0e7858b0cb5 0x3e06148828f0315) (w 0x1a54108c1e10421 0x4a473281469f07 0x1d1409583309f0b 0x2e260958b889f0f)) (q (w 0x186630c84210acd 0x109c214800503ad 0x97c13483929f13 0x85c22486929f17) (w 0x3e362c68ace842f 0x1bb207ac0cf01e9 0x8345894f8f853a 0x1eca589c33518e6))))) (q (q (q (q (w 0x12f43294f919536 0xda45c14f93898a 0x3e562018f709707 0x4347cbc5970aad) (w 0xbac4994f998826 0x1b3c28e87189f37 0x1b4c6334f9d8d9a 0x3b1c3484c678d9a)) (q (w 0x19a412c866a9d8f 0x3e7e36886cd0936 0x3e6a7d0cc6713bd 0x1e4c4ef4fa38d3e) (w 0x39b27d2c6cd0b82 0x1b4436687570d4a 0x1b4c3a9878e9cdb 0x18c2264fa78d9a))) (q (q (w 0x19a41758e969f53 0x1b3413287570cd6 0x32527d5c6990da2 0x1a9c64ac6d10d9e) (w 0x3ebe35086909f5b 0x1b3c348806b0d1d 0x39b44ce4fb18da2 0x3ed606d88449f67)) (q (w 0x215643088550865 0xcca0eac1d510c1 0x1d411a4fb78256 0x1b4c3aa878e9f73) (w 0x18bc6ab4fbb8d9a 0x3e827dec4a50942 0x53a7d0c3d307b6 0x21127dfc14d01ae)))) (q (q (q (w 0x2cba7e0c123024e 0x128424d86cf05de 0x1a747cd4b2f8d9a 0x3f0e35889da9f37) (w 0x3db27e2c7370af9 0x1d5c3344fc78c22 0x3f2636886cd0822 0x164c7cf4fcb933a)) (q (w 0x1c643b38475165e 0x1f5c3a586b10fce 0x2cbe36886cd0d9e 0x381c15e8fb91339) (w 0x126c25284a105de 0x1b34368866b03ce 0x6dc2e586429f73 0x126c2508f6d11b6))) (q (q (w 0x11dc56089ad094a 0x3ee47ce8fc908ea 0x19ac38c8e9709e6 0x1b3436782650cd2) (w 0xbbc70389330da2 0x11d624d84a50942 0x8d423381e71785 0x34c2560c6d10d9a)) (q (w 0xcd423184270256 0x79c10186710802 0x128424d82350466 0x1d436886cd094a) (w 0xaf423a86b3133a 0xbbc70389331f42 0x3e6c24d84a50942 0x277a23acb2f13b6))))))) (q (q (q (q (q (q (w 0x11d623a8b2f8fa2 0x277a5e1c6110c71 0x11d623a8f9b8ea2 0x3e7636786d30f59) (w 0x37961978de50661 0x53a6f6c10d1bd9 0x14c43a34fb9821a 0x1d6c17d86d10da6)) (q (w 0x11d617584749f93 0x159c2938e6d1359 0x3f36368868e9cdb 0x2742738c7ed1ce1) (w 0x2d7a7e7c4750d42 0x236a5afc337083e 0x3db27e8c9df1c82 0x3eea3ecc7d90a7a))) (q (q (w 0x3f4e4ef826b1a16 0xaf47d180751d8d 0xbac49982ef1c0e 0x11d44e887d913b6) (w 0x126c25084a50da2 0x3a5c33447d98d9e 0x1b341328e078cd6 0x1b443484ec78da2)) (q (w 0x3e8e23a89d10d9e 0x3ec442281230661 0x19ac3368739082a 0x3e8c101822f03ce) (w 0x24cc7d086cd057a 0x1b4423a89d105d6 0x384a7d1c7d9133a 0x1ce4347841f17f2)))) (q (q (q (w 0x3e8c7d589ad1d8e 0x1f644ce8cfd1376 0x27441838fa105d6 0x11d636786d108ea) (w 0x29f23ecc1050289 0x11d253ec8451f82 0x31347e044759f9e 0x11d44a682fb13e2)) (q (w 0x17d43ca44759f42 0x277c7e987d30eaa 0x1b34252849b0da6 0x19e0338bd297f3) (w 0x52a5e9c1ab15d5 0x1c62709c12501fa 0x14f44e387d50a42 0x14f636886cd0d9e))) (q (q (w 0x5327d0c3a50791 0x1f3c4ef4fa38256 0x1b347d5c5210e32 0x99423a82f10d9e) (w 0x1b3c7e64fcf84d6 0x3c3e3668f0e9f9b 0x253417d87550641 0x1fb42a480eb01ca)) (q (w 0x32c427a849315e6 0x26b4787846109f2 0x1c403981e70b0a 0x267434f8233045e) (w 0x107c4c086c3087a 0x2bf42cb89ac9fab 0x107c25089bb089a 0x11840f38f0e9faf))))) (q (q (q (q (w 0x1a7c38c84f3045e 0x10f47ea899d0fba 0xaf436689e31fae 0x276c7e789c71266) (w 0x11d413282f10a7a 0x9ac7d88203083e 0x3c3e36786d10d22 0x1ecc7eac39b1619)) (q (w 0x1b3c369844d0ade 0x11d44b282bd0942 0x33f473689ba9faf 0x26ec30586cf0da2) (w 0x3ec47878fd719fa 0x3f3c4e386d10d9e 0x2bb44f14f0f883e 0x25947e789c7057a))) (q (q (w 0x39b42264fd788ea 0x107c25085610c16 0x3e41fd4e6d9f62 0x3f660df8147020a) (w 0xf3c1cd845113bd 0x4ac7ec88db0372 0x267434f823300de 0x80c73689bb087a)) (q (w 0x3c3c7eb86911f62 0x276c7e789c71f9a 0x1b4448886cf0a7a 0xbc44998965057a) (w 0x1a84135847504ca 0x1b4c3a9878c8a7b 0x1b3458349118d9a 0x2aac2bb4b078da2)))) (q (q (q (w 0x14f67d6853c9cdb 0x277c3ca86450f1d 0x1b3436983c906be 0x191623a8965057a) (w 0x1b4c1af83691fa1 0x2d843ca4f0f8d9a 0x26b43a885270cd2 0x1b4c1af8f0f13be)) (q (w 0xcba5b0c6d10d9a 0x3eb60f3831105e6 0xe6c7d68f9b0cd5 0x1b345b08fad8792) (w 0x11d44b282bd0da2 0x1b443668fac96c3 0x3eb623a8965057a 0x52c09481251089))) (q (q (w 0x17042a680e50b1a 0x3e7c11f81fb0802 0x1d4433586690f2a 0xd7c78789df135a) (w 0x1b4c5b089bb1f5a 0x11d44b286d10d9a 0x1b4c31387b296c3 0x1d645834fad8d9e)) (q (w 0x2d865b0894d160f 0x11aa7d8c69b1f95 0x27aa235c6cf0da6 0xeec1974fcb93ee) (w 0x3f3e04884829f9b 0x216a73ec5c11cf9 0x3eac4e34fd18fda 0x99417886cd0d9e)))))) (q (q (q (q (q (w 0x3eae23a8b6104d6 0x3eac23a8aef12c9 0x1ce417d8ec695df 0x3f3e2c68fce9f57) (w 0x3f527ebc1eb0469 0x3f5623a8965057a 0x1294250812b0c5d 0x12947d58336894b)) (q (w 0x1b4c31a8fd50f66 0x2bbc4f18b610d9e 0x3eae3e18718894b 0x3f6e36686cf0a42) (w 0x271a5e5c4271795 0x2bbc4f18fdb094a 0x9ac1328b6105e2 0x1fc403c44a588ea))) (q (q (w 0x1c5c7ea8f9c8fe3 0x1c5c2524aef894a 0x3e7635a84a496c3 0x2fd40a6807b1089) (w 0x26b43ab859516fe 0x15b42b3811b0a4e 0x17fc0e686d10da6 0x109c36786d30f56)) (q (w 0x14f44e8846b1376 0x3f762f18e209fb7 0xbc43598fdb1339 0x11d413582651f3a) (w 0x2bbc4e38b61094a 0x2d86095833495df 0x19127cec6b51265 0x162c73683370e72)))) (q (q (q (w 0xeec57689c70256 0x278c4b282bd04de 0x1916135847515de 0x1b34369835f181d) (w 0x15e46cf8146981f 0x25941d286449b3f 0x191657789e308ea 0x11d4137826b1f99)) (q (w 0x2bd41174fcd95de 0x1e6c0678c009fb7 0x89c03886850fca 0x2674200842708c6) (w 0xe8c41586b30ce2 0x79c0f581e9073e 0x303c18883130792 0x24cc38b82fb129a))) (q (q (w 0x260436886cd0d86 0x27442528699057a 0x278c23a89650a7a 0xbcc32289bb15de) (w 0x129435a8fcd0e72 0x18411d8220894b 0x8840358dfa8477 0x1e6e0358e628c8b)) (q (w 0x3eb42bf832d1891 0xf42577c531094a 0x45c0d9894d1e1e 0x2edc2bc88450656) (w 0x9ac322879b089e 0x11d44b282bd0942 0x271c298853d094a 0x2dca195c58515de))))) (q (q (q (q (w 0x182c5e54aef847a 0x274434d84a50406 0x1b345774b738a7a 0x1eaa577c4a50da2) (w 0x1cac2b385ff0f86 0x80c36786d30d06 0x2744213869b094a 0x26ec5b989c70a7a)) (q (w 0x2e92195c99d0656 0x80c21386830e4a 0x259419589e3094a 0x27444ce869b08ea) (w 0x1d5c577432b8a7a 0x2dcc2c2864496e7 0x14f4135832b1376 0x104423e432b894a))) (q (q (w 0x994178851f0476 0x9ac195822100d6 0x191629e8475094a 0x19142c88aed138d) (w 0xcac23a8965057a 0x129411d88648c8b 0x8ee135832b0a7a 0x1eb438b85971ac9)) (q (w 0x278c11d89c71faa 0xbc436786d30c8a 0x884035826508ea 0x9ac29e84a50656) (w 0x1ac227423b96e6 0x24cc7cd8aee8657 0x3e6c33844758d3a 0x8bc00881e7083a)))) (q (q (q (w 0x9ac11e89330442 0xaf436886cd0936 0x267434d84a50406 0x8f611d853d13a2) (w 0x8ec11e8f9b1f3d 0x1d6451189328477 0xaf436886cd160e 0x3b1a11ec4a50406)) (q (w 0x8f44ef875115de 0x274423a823b0d66 0x8f67e1823b8a7a 0x276c23ac7b513bd) (w 0x340a11dc23d0476 0x11d211ec9eb0e56 0x4240a444758d62 0x14f603d814c894b))) (q (q (w 0x1e72322c0430401 0x274238bc60d0dd2 0x1acc38e4a23992a 0x2dce1cf8d1295df) (w 0x1b4c3aa838f1c7d 0x63c2d74c0f8d9a 0x344e3a88794831f 0x1132488c5e31221)) (q (w 0x17243214e3f80d2 0x1b343a886709cc7 0x3944be4f9b8da2 0x3eb61cd83ca9f3f) (w 0x3f0e1d1839f1059 0x22e47e6c1b50795 0x1c7c7dd852106be 0x8ec36686cf0f9e)))))))))) (q (q (q (q (q (w 0x25941d28c0f11b6 0x277c3e98fd2981f 0x3eec60789de9f77 0x10c0228f9a981f) (w 0x119421389d09f77 0x267445c80750d42 0x1c7c279851d0a42 0x1b3436787cf0e36)) (q (w 0x10747cd4fd38476 0x3f4c7ce871a9fab 0x8ec36686cf0f9e 0x2b027cec9c713be) (w 0x24cc16580750ea2 0x3ed46d04ac1933a 0x5345fa81491dea 0x1e4a7dac12b0b16))) (q (q (w 0x3ed40e1864b0726 0x148445c8ac10d56 0x1c6c38f84f30a3a 0x9bc36782650f9e) (w 0x303c4b2823b0d9a 0x271c4ef8f9d1376 0x2b0626c849284df 0x12bc2e387a50fda)) (q (w 0x151c2b387290066 0x47c08e8313062e 0x187429389f31942 0x3ed607889810d86) (w 0x14e418187510e8d 0x4ac5fa81490232 0xd7c7da89bb0b16 0x2b2c1f6839b11b6)))) (q (q (q (w 0x8ec36886d307d6 0x26b40e78c0f129a 0x24464ef87d31222 0x11ce239846f0cd9) (w 0x9be4e3891104dd 0x305c7e081171359 0x148438f411785f6 0x26ec3e1846a9223)) (q (w 0x271c13789e31f3a 0x11ae792899c84df 0x8ec36686cf0d3e 0x1a644e3847513b6) (w 0x1a6c2354c0f84de 0x276c11d86cd0d9e 0x9bc34c89c708ea 0x1a6460789331446))) (q (q (w 0x3254499426f84de 0x28244fd8bf888d7 0x271e17d87550706 0x147c32081bb1171) (w 0x2bbc504c26f09e6 0x182411d86cd0d9e 0x3a4c7524a2384de 0x2dc455382c5057e)) (q (w 0x1b0c1d28aed0366 0x9bc3048cf71302 0x190427e88b895df 0x288c577899c981f) (w 0x277a511c93313c6 0x288c4b289c7938e 0x13744f58f349447 0x27dc5538725199e))))) (q (q (q (w 0xe945d28aed0366 0x182467b89810d86 0x45c77589d104de 0x45e51189e305f6) (w 0x70426ec1071e11 0x27cc08d8d0b17f2 0x45c4b283e1135a 0x158431a826b1446)) (q (w 0x11d413789e30c12 0xf861658c76822f 0x29a2511c7250d01 0x333c7498aef89a6) (w 0x2dc43d18aa706ce 0xe947838aed0366 0x18244c086c319ee 0x45c4a6826f13c6))) (q (q (w 0x2fe603a8464822f 0x190260bcb430c81 0x2b2c27988db035a 0x1b3c4ef87d10e3e) (w 0x278c304823b0d9a 0x45e08b896504de 0x277a752c7511d8d 0x15847de8ec78f6e)) (w 0x9bc31a81170f32 0x22f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,17114833116),(6,9445746396616023679136),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(51,118758464290951),(81,544759511306622050728527675525),(92,747680010039410782),(122,19949194611138482535448580),(127,6678478045741919027240),(136,9445746397715736633504),(137,8117540287063193264261),(138,27112816739),(139,15771435095),(170,262466865186185465618499870747),(171,3357577669831729274895),(180,4685909891720273322016),(196,544759510679549847462585974924),(199,36875705900513246224834593),(234,32040297801484556246286402),(235,27381252195),(236,1153045214564909201),(237,26106183779),(238,8302007727800892760212),(246,1315075283132653572),(247,1315079681447600132),(256,810742502202318980),(260,1324083581899038726),(261,1324114368627269638),(264,8634116660276118233255),(267,8560329705974398263431),(272,1035923583082487942),(276,1013396237888684168),(285,1925297),(286,4058752127208505663561),(296,572011034853392434),(300,954875284611965093),(302,1769972931565568044),(311,1925216),(322,633902378470266619079974944941),(345,53199193175658590463164552),(353,4362461201),(358,11215841098488600633360),(369,77379886400860856299815057),(380,1819486138784964626),(382,103366643851433),(397,103366241058964),(402,77380587377131808972079252),(405,1035941177416278183),(428,1099002567986733211),(429,396186151126862854947030507588),(444,8633927506343123763357),(458,1135012671898681519),(467,69827176415291),(471,9408893426020367302818),(496,2398315442904628437009),(503,80273342496835),(507,140204712665261),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(515,1459208065542299652),(516,1459212463857246212),(517,7969952819276588228756),(526,954875284611965060),(537,12027736546106405347334),(538,12027736550504854511622),(549,1035945575865450695),(550,963883583378350214),(551,1035941177416278150),(552,140204712976574),(553,1035945575865442438),(565,129208187412520),(569,1062960026334036105),(570,2040043),(585,15053020595190753755202),(587,923326993851793540),(590,932334193106534532),(593,986377388634980484),(594,972894628239089814),(595,119860593524899),(622,5030592243528567699616438848561302),(670,972865490509766791),(672,9482599337520234938504),(677,140204713124056),(679,1153061709319774415),(681,604181540181999570305777287332),(683,990910679573102740),(687,77380587570808037050065044),(696,977399329995505830),(697,8486470663838111170694),(725,52232909922324),(735,9408852908469007302810),(759,972894631594893460),(763,1135030266232471708),(766,436900845800652817),(769,122408425186410819356295234),(777,69826371084375),(780,572004986935435337),(802,810742502202318997),(806,9482639885313399488648),(815,120960709206217),(822,129757942939812),(825,1071984270166614182),(835,9445795942258902958247),(859,2040009),(866,24428519500),(874,774711505958707349),(886,1648378493358686254),(887,1648386740299874350),(897,1144045712428351662),(899,77078356151940871813054626),(907,572024229798355023),(922,1022438075987951764),(934,17181909205),(944,9445872504003465158832),(952,1819523526945357882),(959,1144052860663316666),(960,76773873955536453938405523),(969,1153060608667254972),(971,9335178504563673677892),(973,972895731106242695),(986,16980582632),(992,141295700869184),(998,139104932790465),(1004,720662262109503621),(1007,22972247214609227875139588),(1008,1751936540138848260),(1009,1769950938648330244),(1010,1787965337157812228),(1011,1121526065158439108),(1012,1751958533056086060),(1013,1823994134176776196),(1014,1842008532686258180),(1015,7748447747163028619411),(1016,21763099804354644795244548),(1018,2040023),(1019,3350793),(1022,3318031),(1023,3350799),(1025,9445746396616225054880),(1026,14295834771),(1027,3252503),(1029,1541641414099515893324830717739012),(1030,3318043),(1031,3350811),(1034,10810269458237556883522),(1036,3350821),(1037,3186983),(1039,3252519),(1040,3285287),(1042,3350823),(1043,1787960941393371154),(1044,1801471740275482642),(1045,1783483730447679532),(1046,1819512527466643500),(1047,1842030525603495980),(1049,3350833),(1050,14352044320389790793794),(1051,14499618272979467206722),(1052,14794766178158820032578),(1055,77380624464302782478155950),(1056,3350845),(1058,129202415255684),(1060,3252549),(1061,3285317),(1062,3318085),(1064,3187015),(1066,2150187984958800258232302042628102),(1067,3285319),(1068,3318087),(1070,14942340130748496445506),(1071,120960709206197),(1072,14610298737421724516418),(1073,127008023060627),(1074,123709353959560),(1075,66463631096967762800802967368812150834),(1078,3318097),(1081,3219805),(1085,127008694149255),(1086,1837537925454839866),(1087,80273342496875),(1088,756685010740740136),(1089,900800198816596040),(1092,274854729019115366590001463342),(1093,1783486482179801134),(1094,954843394345042004),(1097,864771401797632064),(1098,138548264091780),(1099,1143994578694602878),(1100,963850593599782998),(1101,1035908187637710950),(1102,1008886589873487968),(1104,1153060605781057585),(1105,657604719426961424),(1109,1787985130246430726),(1110,1153060604975915181),(1120,1040449725517078678),(1125,53330676514864),(1126,136901815607429),(1137,1148541614803321039),(1139,12148121757),(1141,1013430876733325513),(1143,572017632124526614),(1144,810728206269186100),(1145,810740302977540228),(1146,1053969319149797526),(1147,9445872495206566863053),(1149,140754468438203),(1151,15101141125),(1153,140204712566941),(1155,118211795869897),(1157,972895727750660231),(1158,1139534415213011092),(1160,9445804952208077619345),(1161,140754468692181),(1163,9408969986663605567636),(1165,1053966022292873351),(1170,9408979016953409847456),(1183,54429382639636),(1195,105563250786368),(1207,990897479594180672),(1209,1134992872366907445),(1210,12148048020),(1211,2150098844208105591415719610859524),(1212,10884011393588319059984),(1213,2150098844208105591415721020260358),(1214,12148088980),(1215,972894631460675720),(1217,9482765981703913111733),(1218,1117012568181407864),(1220,1116972980930379896),(1222,1013428676904157317),(1224,108312768209028),(1251,15772164277),(1269,463922444504809545),(1270,463924093772251215),(1271,5132068674705623946038599567777845),(1272,12752167062),(1273,51682885672982),(1274,9408979012007419617453),(1275,69825297276990),(1276,108313439240333),(1277,1098984424098644125),(1278,9408812373322977894598),(1279,5192928284428129180262051047776406),(1280,1098981675319500948),(1281,1153061708313116883),(1282,9408893443612687483037),(1283,66498963579883003948712076),(1284,1058460824886820929),(1285,50583374045204),(1286,16712007893),(1287,1013428127551529110),(1288,15906275380),(1289,15906537556),(1290,16443154552),(1291,119305065365576),(1292,119305065463880),(1293,9408979022452780179644),(1294,990910679573217461),(1295,9445723850024745074728),(1296,633901773896631307477961785506),(1297,554003234286264358),(1298,9445746397716005191881),(1299,977373484559269928),(1300,9445881522748867182780),(1301,1153058409375604949),(1302,77077323035185857238147232),(1303,9408852905719019782279),(1304,119303454752840),(1305,119303454769224),(1306,1049444271125954600),(1307,1139544861714432196),(1308,977386677893398592),(1309,9003074081740625051817),(1310,9445872479805618503712),(1311,16980582625),(1312,1139534415213011125),(1313,572017632124526662),(1314,9335025395928628043977),(1315,977386678698704960),(1316,1144033610820223048),(1317,9445881522748867313852),(1318,77077655090075135861039254),(1319,139648111247486),(1320,9408979022453115945148),(1321,81919253839900),(1322,8633945523490613698722),(1323,1153045214430568608),(1324,977366887489404956),(1325,756686656652083240),(1326,900801844728102964),(1327,16712114228),(1328,140754468700348),(1329,1153060608666992819),(1330,139104663568468),(1331,1143996227424780340),(1332,262470492037476332793191841836),(1333,9408915966558156980386),(1334,139104663568436),(1335,97867877499015),(1336,1098995419684708499),(1337,7933005284632488460420),(1338,846776247359185044),(1339,11946606655),(1340,5192923327529963504891684208263325),(1341,104464947265671),(1342,129205368045700),(1343,7305671843998910709895),(1344,9335025395928627650708),(1345,134153036538004),(1346,12148088979),(1347,1053947328648847525),(1348,1153060607593439420),(1349,1153060607593390268),(1350,1153060606586618013),(1351,119305065381960),(1352,572010484829126688),(1353,69822882570171711531171972),(1354,139100368904340),(1355,104465350074518),(1356,98409847750676),(1357,1148546560659128482),(1358,810736450055700532),(1359,954851638131720256),(1360,88521222914112),(1361,127554691555464),(1362,47834460618772),(1363,69825498669118),(1364,1139541563179540688),(1365,14161330326),(1366,1139534415481462938),(1367,110512261324936),(1368,77380587521269540660576461),(1369,1153060608801570992),(1370,46733808001044),(1371,1144045712428294318),(1372,633896030576569881606447734944),(1373,1153060608667254963),(1374,1044930232648499336),(1375,9445872504002324045993),(1376,123314529255307582965866562),(1377,1335446),(1378,9445804932963134414984),(1379,1139538264241840292),(1380,905329639316308104),(1381,1153060605781213341),(1382,9003029042996780351666),(1383,7969898751338625532049),(1384,972888031169265809),(1385,1099005867595538637),(1386,9335151498367663227085),(1387,140203236450505),(1388,761194658755936401),(1389,972865490979455109),(1390,1044959372659728548),(1391,9003029041896664555698),(1392,8560262140434176311432),(1393,45633759518740),(1394,572010484829143110),(1395,53332153090118),(1396,53332622934081),(1397,69823350833184),(1398,69825498456112),(1399,2251609936497483573855380341899308),(1400,1153061709319880926),(1401,262468981064678267941168398340),(1402,2150190453584585897409895756611588),(1403,73753182904654535104045138),(1404,9335106447525834768546),(1405,136901345706132),(1406,572010484829167686),(1407,69825498578976),(1408,9335151507164628623556),(1409,1139538264241578148),(1410,9335106447525364908189),(1411,129208187003049),(1412,13825794191),(1413,1139529467276443805),(1414,53330676531248),(1415,436900846605959197),(1416,262470492037476336092465086468),(1417,77077654932437604500783254),(1418,53332622876701),(1419,414377900465627165),(1420,436895898602479645),(1421,90713266470932),(1422,97311141625888),(1423,9445786914165840150685),(1424,77380034150470326601253037),(1425,1153052362061512877),(1426,1134986275297042473),(1427,1148555905367113890),(1428,114905475416096),(1429,414377898519330836),(1430,1153027620096827559),(1431,17248903361),(1432,17181909173),(1433,69825498677280),(1434,9003029041897000100018),(1435,314473646127153998484904353836),(1436,136349576364152),(1437,134153036538020),(1438,2398355985747239239697),(1439,105011884277870),(1440,134153036538029),(1441,85771571437601),(1442,17249017982),(1443,1139544861714432164),(1444,382843355278901268),(1445,9371810782839435542678),(1446,139100369002629),(1447,1098977826827509908),(1448,66497856775238581375606917),(1449,9335178535359059820717),(1450,8560239617486827618436),(1451,108307600261140),(1452,140200685912214),(1453,69825297104947),(1454,9297861628023502684180),(1455,7342659923133277651031),(1456,14429962406),(1457,1153061709319880894),(1458,9445804950007846592688),(1459,69823350931488),(1460,139652338819167),(1461,1044959372659425413),(1462,9408879921819226218658),(1463,62870636653085369849487502),(1464,53332153073729),(1465,69826370871355),(1466,12751913011),(1467,7674624745369370738828),(1468,1044962122311188649),(1469,1139516820744937641),(1470,9371909852130196578344),(1471,1126034062429560979),(1472,436896998315434013),(1473,382841706011574301),(1474,53332622934045),(1475,7674566190327676371077),(1476,122060287959253),(1477,53332488675393),(1478,972894631594852533),(1479,9298023808193998979227),(1480,1013420428419661972),(1481,109411541114962),(1482,292766963879641105),(1483,136904768684213),(1484,623995531359238162279860240532),(1485,99517748904069),(1486,90713736257556),(1487,1099005867595505828),(1488,68010194893611054185111712),(1489,69827176415297),(1490,69827176357953),(1491,1153052362061488304),(1492,136904768676053),(1493,4058752127208035762198),(1494,633901772789709572763544789148),(1495,139650863194285),(1496,123314344747336099095494722),(1497,1153052362061652173),(1498,1013430327178879174),(1499,118761685827731),(1500,5172593872878760172897590335242388),(1501,1148555359034204353),(1502,1144050652847792215),(1503,869298644079460514),(1504,8633945525139679756445),(1505,69825498677328),(1506,13356122247),(1507,66497856833789775383339156),(1508,314470321470415540720478142508),(1509,3837386689776091471910),(1510,130857454854319),(1511,999919528296767638),(1512,8486452625797618516102),(1513,69823350833181),(1514,9002983985007522218117),(1515,1153027620231045280),(1516,77379886400854259230048413),(1517,77379554481080115515695264),(1518,77380587521266241387438240),(1519,3394583760616297144391),(1520,9445746397715736682656),(1521,1761443),(1522,9445746394417134690464),(1523,77379554476576516559077533),(1524,1035932379846680744),(1525,972888031169323141),(1526,73753072152125359902728340),(1527,1071983720075149383),(1528,139654889914463),(1529,70428452361209934345814166),(1530,118757994446981),(1531,1153060607928737949),(1532,3837283095438648746001),(1533,77380587354613805667205188),(1534,9445786914167584997536),(1535,127006345150639),(1536,463922444504735766),(1537,8634058124478226407589),(1538,1153027619291521184),(1539,140200686010534),(1540,1044962122310475847),(1541,1035937873579024425),(1542,140754468946108),(1543,8670618286322453389344),(1544,1013428124396994696),(1545,1035937876733272169),(1546,9445872506202152796324),(1547,702640713217327184),(1548,124807187701924),(1549,134705677934742),(1550,9445809432165856174240),(1551,118211795779765),(1552,12027736547755672788998),(1553,1148557009174143198),(1554,1067447680156934276),(1555,9445795929613512597664),(1556,9408852906269715513494),(1557,15503769766),(1558,3837283095438514528273),(1559,9445786914167115235488),(1560,972875386785546375),(1561,127005539614855),(1562,139654889398357),(1563,1130537662727880868),(1564,9372044973318794821780),(1565,633902378359342952010025812102),(1566,1153051260939215024),(1567,9298023808193663434908),(1568,16040476847),(1569,1153061709319389359),(1570,12148138134),(1571,76473819410092127646138518),(1572,9408852906269715611798),(1573,10066845735),(1574,12148162693),(1575,8486367012868504215616),(1576,1153027619224289430),(1577,9408893419422022385814),(1578,1098994319703179412),(1579,140200686035094),(1580,77380661434353220322762914),(1581,9408911462958999412898),(1582,9408852909568585629841),(1583,2097401),(1584,633901773896676370955582980116),(1585,9335106449725394895010),(1586,70126220951293888907952199),(1587,140754468823228),(1588,1135011022027219100),(1589,117110136447123),(1590,130857454854342),(1591,73752444949314401467441285),(1592,9445881505702812680354),(1593,9408893417772754944150),(1594,136901815607460),(1595,292763116058705949),(1596,382851052867067933),(1597,959359089606967336),(1598,8302007721203017785480),(1599,571992890360987677),(1600,8486403092793753395252),(1601,9445881513402213130416),(1602,119989355976491107170304004),(1603,14942340133497879494722),(1604,70125667436400930337128580),(1605,118209446748295),(1606,9335178509518388240466),(1607,9445746397716005191887),(1608,9335065932722111774748),(1609,92369111253032),(1610,129208187412649),(1611,140203236540585),(1612,17114652841),(1613,9445881489758954578080),(1614,40545916528959928319303275651009159238),(1615,968389381894357087),(1616,382843355748802580),(1617,1153061709319749822),(1618,869298093987987519),(1619,1130522268155822230),(1620,53332421550112),(1621,1153061709117513823),(1622,1153060606586691772),(1623,981901280825409620),(1624,53332421550148),(1625,572010485097168925),(1626,572010485097603104),(1627,77078171589914098054824056),(1628,9445872510600199241915),(1629,122604070322238),(1630,65289669037080275546341511),(1631,981897982156210240),(1632,1144034165945630846),(1633,1148557008100139198),(1634,995412079304810661),(1635,626473226745202394264494555156),(1636,9003002018649834405909),(1637,69827176046639),(1638,1044962118485704840),(1639,69825296998447),(1640,91883048187080092137390096),(1641,9408979022453853921468),(1642,262470492148165809933201719312),(1643,140204713033950),(1644,7379562373944026071057),(1645,140204712902846),(1646,1139542110049312935),(1647,138552894742660),(1648,864790644392108096),(1649,14942227534160608165904),(1650,468430992672219143),(1651,106115557138460),(1652,139101174407316),(1653,9445881511203122577584),(1654,626468388717372965990725599380),(1655,980480551227314684194674253890),(1656,139101174407332),(1657,17247526976),(1658,8523702366),(1659,69825297129531),(1660,17248010304),(1661,16443154516),(1662,8781695141208057897161),(1663,1148544913740849353),(1664,19647221428669554555518988),(1665,4058752127208774099017),(1666,108312969494662),(1667,3837359656632179630088),(1668,9298118379386046660742),(1669,106115557138606),(1670,105011884277854),(1671,468430992672694351),(1672,69823657410009289765077124),(1673,1139548160517701820),(1674,5111771402567281864138860839272596),(1675,4685936918815998386255),(1676,9445881522748866920621),(1677,9408979016955356160162),(1678,1148557009576755388),(1679,1148557007965880501),(1680,104465550336023),(1681,579421832775745762476176982148),(1682,1837529677708247086),(1683,631424986680919950936589779111),(1684,1148545463832297638),(1685,14905446628855839596585),(1686,127558852821167),(1687,140204712566957),(1688,981902380337037398),(1689,1153027620096835759),(1690,972894630990749843),(1691,972895731106521223),(1692,752158315127275528),(1693,21103644601263457654040081686669410348),(1694,9335169515514481582200),(1695,5132053815798301307210009802981533),(1696,9408893441963420123298),(1697,9408979022453182972082),(1698,8523368657784785150088),(1699,1117012568382709880),(1700,1153060607593193645),(1701,139654888955999),(1702,9445872513900344737965),(1703,1153061707440644241),(1704,54432000286740),(1705,121502545199136),(1706,1053948428160475298),(1707,140753260757118),(1708,134153036538019),(1709,1130537659036631188),(1710,8523368657784918950023),(1711,1153027620096704657),(1712,7674633752568625479820),(1713,8523395679932774949014),(1714,8560262138234951311495),(1715,8560262142083443769477),(1716,1144052860663341242),(1717,999917878962102407),(1718,127554691563655),(1719,66498484090639526938181777),(1720,1153061709118161071),(1721,1153061709319676109),(1722,3837359659931050475552),(1723,1144032512986611838),(1724,53331683303456),(1725,104465551450281),(1726,1148538315999994054),(1727,954862087519248519),(1728,332154474597789664431181637717706300211351),(1729,463918595878494230),(1730,140204713132220),(1731,436900846606229533),(1732,1098981675319574685),(1733,9187451443338951557268),(1734,534850852172197961263704211496),(1735,972888032578633861),(1736,76472859994752709356159124),(1737,9335178535360133865692),(1738,1139548161054613724),(1739,9335065929974743072916),(1740,1315079681783144452),(1741,118761685516436),(1742,9408893446911222489250),(1743,4665489063924366846435385509331092),(1744,569520428118590078569229238409),(1745,127557107744932),(1746,1153049061915992240),(1747,118759202390151),(1748,122060287959250),(1749,104465349918855),(1750,1153060607593250989),(1751,131404995559591),(1752,1148557009173881022),(1753,1139539361538523296),(1754,972877036052947077),(1755,16980582616),(1756,118761685827750),(1757,7785431311700773118084),(1758,106115020243101),(1759,6678527591384127406120),(1760,1035950523265114246),(1761,69521204589670402100478086),(1762,972895729160028307),(1763,118757994430599),(1764,8560194582591139020881),(1765,9334921799940239065116),(1766,959370086871089300),(1767,1099005867595309229),(1768,626471412470925673997553410196),(1769,1099008067021627556),(1770,2089209),(1771,720662262109577349),(1772,117110136520837),(1773,14295670917),(1774,972895731307823254),(1775,120960574890165),(1776,16980582581),(1777,1153052362329686097),(1778,1035932379846656168),(1779,1148557007496159389),(1780,2072825),(1781,3837386685927331012616),(1782,1013427027099844741),(1783,77380661348778229594685602),(1784,73753108942018619788140721),(1785,9445872506202488479932),(1786,9445795942809799827632),(1787,73751153519582910117224530),(1788,8818336396986193051784),(1789,972895731307823239),(1790,139102986444988),(1791,1126034062765080754),(1792,9003002018649834406021),(1793,1022430378534166662),(1794,972870438983278725),(1795,73753182904654541010337960),(1796,1004356048922083357),(1797,4685909891720541642781),(1798,53332488675357),(1799,990910679573217428),(1800,1013430876733325493),(1801,972895731307405448),(1802,117110136447109),(1803,972888031169265799),(1804,8781695141208057831625),(1805,9408884439714182586569),(1806,1153061709118496990),(1807,972888031773327510),(1808,140754468946140),(1809,140754603188444),(1810,1153061707440578750),(1811,2040033),(1812,972891882211819653),(1813,53332488675360),(1814,118760745992327),(1815,1067452079008948356),(1816,69825498677277),(1817,9445872506202152771741),(1818,1153060605781155997),(1819,972888031773245588),(1820,1013420428419661974),(1821,8560140525649903517832),(1822,9408979025751315062941),(1823,963883583378350231),(1824,9335178530960543547549),(1825,9445746397714998100125),(1826,66498889919009148548333701),(1827,77379554490087314904318097),(1828,972895731106570390),(1829,1013428676367401108),(1830,628941248031101359237451366550),(1831,1139548709065031835),(1832,999917878961823879),(1833,9002984002601856114836),(1834,292768063391268881),(1835,8302007727800557535380),(1836,999917878962176135),(1837,999917878962151559),(1838,633901772494525641536488841348),(1839,1121530463204942039),(1840,604184865207686419244234604676),(1841,436895898468458528),(1842,999917878961578119),(1843,9445854496202830840005),(1844,5192923331459341326499108607402132),(1845,1121499673456427156),(1846,999917878961815702),(1847,8523409192380991725769),(1848,252563344724350999821138575364),(1849,1139528917520589001),(1850,139102651064477),(1851,1099008067021463748),(1852,70125667499474967975755911),(1853,1139516820744904852),(1854,121510061416542),(1855,9445872513900345000109),(1856,9335065933273747882177),(1857,591805464962424588981524570308),(1858,9445795942808658911401),(1859,1148545463832068262),(1860,9445795942808658780335),(1861,77380661308244735987212496),(1862,9003002018649833898131),(1863,9445804952206936891567),(1864,1013428677844263047),(1865,53332622811168),(1866,1099005867930976420),(1867,887308094182588581),(1868,9334917296341484306460),(1869,9445602263832808652945),(1870,139103792021700),(1871,88859885128367218314510342),(1872,1153061706366836926),(1873,9445872513887525814292),(1874,1139539913911730344),(1875,9445746397715736690881),(1876,999919528296767623),(1877,15503769769),(1878,1139538264241610925),(1879,119311306784854),(1880,1044931881915711623),(1881,127555161366663),(1882,11812544647),(1883,9445881511201511907504),(1884,9003074085041173340361),(1885,9445795942808591663279),(1886,436884902144081949),(1887,97867676172351),(1888,7969898751338625532039),(1889,1139540462862344349),(1890,53330676531260),(1891,17249067243),(1892,69823350833169),(1893,16980582569),(1894,77380661434355422365843618),(1895,5192923331761572821935160869372066),(1896,8560262142083443753129),(1897,1116979029250982008),(1898,69824827506758),(1899,8560302678878136598664),(1900,87970997665813),(1901,959377232891216020),(1902,53332622778385),(1903,1098977826827509893),(1904,614085967227608350223437562001),(1905,139103322210492),(1906,752158319288533062),(1907,9335065929974743187652),(1908,1148557009039925461),(1909,127005539770518),(1910,117110136520868),(1911,123709958054086),(1912,572010484829167638),(1913,118760477474949),(1914,118761685328007),(1915,1144037465621381325),(1916,4685896367176086364180),(1917,12876304794493026664514),(1918,2040021),(1919,2150165702038314504837535380291612),(1920,69823350874141),(1921,1144037465621504206),(1922,69824827367446),(1923,69825498456124),(1924,614085967227608355171910992020),(1925,106114818891945),(1926,9187271275161513533573),(1927,1058463014783000629),(1928,16711950517),(1929,1121513419298078901),(1930,69825498619933),(1931,118761685926086),(1932,69521536667095274670841990),(1933,1013406682913554568),(1934,631423173144431908474242384020),(1935,35738289143837),(1936,140202833797318),(1937,140754200461481),(1939,11946762375),(1940,103912372183072),(1941,851250155071479837),(1942,42208120870465346206040787860703559830),(1943,1139538264241643693),(1944,118211795820692),(1945,144294679032498808326202026140991415001134),(1946,1182071540700742911102716243291304700766699552),(1947,9335178535360133824573),(1948,1153061705090981983),(1949,1067469673342738564),(1950,5476483349289677751891024563798022),(1951,106115422920873),(1952,3579091739247060246597),(1953,117112082866324),(1954,574474002033391393989526339718),(1955,92919471177863),(1956,1071984270166507670),(1957,574474002033391393987513073798),(1958,15973802153),(1959,1044931881915711621),(1960,12752216230),(1961,139104999973084),(1962,77078356106882335349645474),(1963,7969898756287098962068),(1964,1135017066924613713),(1965,628944875140655635248625090734),(1966,12839352759550854438940),(1967,344406301565089253857095276144866987581590),(1968,76473819410087179642486934),(1969,5132029052160115004515682278940822),(1970,1071984268623061157),(1971,572017631654699070),(1972,572017632325853246),(1973,74961370570743159851204728),(1974,1008926177124515936),(1975,9445872507302469804233),(1976,262470492037476332790507159556),(1977,3837359664329499680836),(1978,1153052362329686185),(1979,122060287959187),(1980,1153060608398721200),(1981,9445872504003465126064),(1982,5192923329947888899567644306800796),(1983,9445746396616157954241),(1984,8744747577974843482260),(1985,589330189420618157237992784041),(1986,8191327264454791561351),(1987,14430134462),(1988,245138425051357206955090681877),(1989,864795044384989340),(1990,7933005263191206428817),(1991,1648378493358686257),(1992,77078245444454833737531554),(1993,8744770122914773704864),(1994,17614096571487847391846150224063021060),(1995,990909029500354708),(1996,120960574890117),(1997,139103993102500),(1999,12148088853),(2000,69823350931504),(2001,118761685516424),(2002,140753260478557),(2003,1153060608600088764),(2004,963883583378350217),(2005,9408911464061128679632),(2006,105007723020320),(2007,130857387704486),(2008,8671014666863148605543),(2009,129208120156232),(2011,14429864102),(2012,972894628238917765),(2013,139103992717445),(2015,118757994422408),(2017,14905541226988472623148),(2018,1103503968926482582),(2019,8265123243004034801759),(2020,129207046414517),(2021,4685936917166730846270),(2022,292768064666312721),(2023,8560257638483816398993),(2024,1472713363241877508),(2026,76473229015215223401119876),(2027,3837161484502867968005),(2028,534850247008262334054359171206),(2029,144297005627674727207321776929832091926532),(2030,1153060609606820053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614020,get4 s2614020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ba3ecc0890fb1 0x6cc1374f259d8a 0x3ed654a89de9f3b 0x9ba7dec10d0295) (w 0x3f064b289e31e0e 0x1b4c7e08ec70f59 0x25927e0c39b0d9e 0x15e2792cfc11e4a)) (q (w 0x1072236c58d08da 0x5142c28fc18076 0x303a7e9c49b0292 0x26747e981a70396) (w 0x79c338866b08da 0x1b34189831101ca 0x45c4dd826f0da2 0x253417987391e4a))) (q (q (w 0x4ac7c389f10662 0xe6c236c1171376 0x38de2c68e369fbf 0x236a4e3c9c71e49) (w 0x9bc0d381c1161e 0x5242c68fd29fc3 0xf541ee8c669fa7 0x3940f38f9b1fa6)) (q (w 0x277c5ad83130622 0x26ec23683b313c6 0x25347ef8f25022e 0x45c4dd812b138e) (w 0x236c0838fb488db 0x3f244d68f9d161e 0x3e3445c49c784de 0x3c9613781a70376)))) (q (q (q (w 0x253408b89c71375 0x1cdc2928cc6938f 0x34da663c6cd0da6 0x331c7ea8f9b8b1a) (w 0x3eec07c86d5108a 0x26b424d826501ca 0x18f42e08d1284cb 0x26ec36686d31e4a)) (q (w 0x11b44ef835f022e 0x2a9c5e4449b84de 0x1a844f189d10f46 0x18e41e084f90f6e) (w 0x319c3ca85c10c7a 0x1b343698ea50ea2 0xc1c137835f1302 0x11b44ef836106ce))) (q (q (w 0x99424d46d5938e 0x277c1af81171376 0x11b4787836911b6 0x4ac36a899d138e) (w 0x9964b281171376 0x322c12182f31635 0x2114040823b0426 0x26ec072810501f2)) (q (w 0x25941b488db022e 0xb0c27b8a688937 0x6fc2e188b90dab 0x51c31e86411d26) (w 0x1b0c2c680931e4a 0x29f2361c26f1302 0x18f24c0c3350426 0x349c0d987a71f4a))))) (q (q (q (q (w 0x3bac1998781089e 0x211429c830301c6 0x128413586cf0da6 0x3ad44c0826f12ca) (w 0x6fc607426b8476 0x512250c26f034e 0x2674250826b0112 0x1286202854c84d7)) (q (w 0x26ec24d86c304d5 0xd841b3835f022e 0x3c3c4d6836911b6 0x9944b289c708da) (w 0x45e08b89bb0256 0xfb2132c7591505 0xd7c11d8fe1165e 0x2b72135c11708da))) (q (q (w 0x1f447d3449b8d66 0x45c236835f13be 0x387a08bc26b135a 0x704252426b8b1a) (w 0x278c7638d5688db 0x9bc08b85ff0c22 0x12960dd8e54822f 0x1b0e5c1872f1631)) (q (w 0x2822369c7510cd5 0x1c7467e89bb0c16 0x1a7434f89d1133a 0x1b4436686cf1266) (w 0x276c08b86990476 0x26ea368c26f08ea 0x236c30580f91c6e 0x6ec3618641108a)))) (q (q (q (w 0x147c12688b903f6 0x1c744a6809309e6 0x274434d8b07133a 0x1b343678c951d66) (w 0x276c08b86990476 0x1b46368826f08ea 0x1c6a3c0c0f30fc9 0x8ec36686cf165e)) (q (w 0x1b444b281170d32 0x46c30585688477 0x9be13785270476 0x8ec137812b1375) (w 0x274434f8fb28477 0x276c11d89ad1f62 0x11ac08b869908ea 0x8ec4d68fb113a2))) (q (q (w 0x45c34c847513b6 0x14402c8232822f 0xdac7e1423b8866 0x15c07a426f87a2) (w 0x149c4f9856708d7 0x3f446104475800e 0x1b3e3dc8ca28d9b 0x2c444268fc31ecd)) (q (w 0x1cc2368c3f1080e 0x96e365825b1052 0x20a641c88770ba1 0x159a422c48d0ba1) (w 0x1b2412d48b99842 0x133c2e1886084b7 0x19042b38e930c7a 0xe0c74c48db8a4e)))))) (q (q (q (q (q (w 0x238462b88c89267 0xd0e1a182f8929b 0x8c411a82970415 0x17642f48cbe92cb) (w 0x267602c82309303 0x26b60f7825305f1 0x26ee3ca87690f39 0x271e4e687cf17ed)) (q (w 0x7bc119824f0415 0x25924e8c9651b32 0x1dcc47049db904a 0x277e5308e21071e) (w 0x27423b8c7710e61 0x1f8c3f5881d102e 0x27a44e388e093c7 0x28266738264938f))) (q (q (w 0x29f61188d990465 0x2b7601484590fbd 0x33dc695826f079d 0x2c1e1b4831684df) (w 0x23c258dc67d0f45 0x12442e84b2f8042 0x2fde2168a688923 0x2cbe00b801d165d)) (q (w 0x2b02607c27f0401 0x3f0c3d087a30b4e 0x1f3c52b4ac18fd6 0x25ac4fa8c529843) (w 0x319e08b88ed12d2 0x3256354851d08f5 0x1cc2663c0831129 0x169c30984330cf2)))) (q (q (q (w 0x6d403c4d13891a 0x1744216826f13a2 0x1fdc43a8d131622 0x212440d88511032) (w 0x34c423884f109a 0x12bc00387df080e 0x2e923fbc56700ae 0x207c4e848518b4e)) (q (w 0x21d641a88611026 0x108422c842710a2 0x15c25780070fee 0x1b5c61e47f78ace) (w 0x8bc33e820a90a3 0x349e3dc8e22987b 0x1c6abc11d0fbd 0x3a9641289d09d33))) (q (q (w 0x232475ac1071529 0x21d449d85c71d8f 0x355c2108459084e 0x3c3e02b84af12d2) (w 0x76c0eb88131d49 0x1c3fb8f0e9d4b 0x1fde293856713e6 0x80c787c2fb0665)) (q (w 0x2fda792c11b1276 0x20ac413820b1a26 0x34ac42c825d103a 0xa5c7928cf7058a) (w 0xa401982350462 0x1c3fb8003080a 0x149c2b38057095e 0x12bc74c47f793e6))))) (q (q (q (q (w 0x169c43a482780ae 0x278c0698ea50e62 0x108422c842710b3 0x12bc0038527104e) (w 0x319c4af482780ae 0x254a43ac11b1276 0xcca5fbc9511a4e 0x344e2d3873105e6)) (q (w 0x6ac0aa839d0349 0x21c43ff85d10156 0x1c41a849314d2 0x2fde5fb89468fff) (w 0x8c433d89db03ad 0xe740a981a483af 0x21cc12e85d10356 0x136c2168965103a))) (q (q (w 0x149c0eb8d130ffe 0x80c14b80570236 0x8d416282cb0462 0x276e3528e868fff) (w 0xa401987ff10e9 0x12bc2e089f3104e 0x1fde3fb85270ace 0x1d6408382fb1e39)) (q (w 0x24ec476896b129a 0x10847b847ff822e 0x1fdc2a44827880a 0x29f23fbc5270a8e) (w 0x213c39888190cf6 0x2c4420380d30b4e 0x21d602b84af0fbe 0x1f6c1f68c511a15)))) (q (q (q (w 0xe0c6fe4d13839e 0x3082689cd131396 0x251c4a08951153a 0xcc11a82bd1a26) (w 0x170408d88751a27 0x10b421383bd13e6 0x184a43ac5270ace 0x34c2d387310cf2)) (q (w 0x21d40148add1622 0x15c2578427085a 0x21d64f985270ace 0x213c40d881913a1) (w 0xef46898407108e 0x101421088589037 0x170408d85271036 0x2b7240dc057095e))) (q (q (w 0x21d440d8d13823a 0x149c2b38057095e 0x2d644a9481b93e6 0x4743f048759e1e) (w 0x8c40198d991026 0x344c02b80070466 0x46c00388750406 0xfb2409c057095e)) (q (w 0x204a689c3830fa6 0x149c2b380071036 0xe04132481393e6 0xe061de894d020e) (w 0xecc19881e31499 0xe044a38953118e 0x204c3fb481b822e 0x1fde29385470a92))))))) (q (q (q (q (q (q (w 0x27843e18e2313b9 0x151c2e08cf51027 0x1fde3fb89c50a4e 0x25a24a6c7ed1581) (w 0xf0c7b34a4d9d8e 0x29a426784d90c82 0x29a2560ccf7057e 0x20aa693c42d040a)) (q (w 0xb1456048ab9156 0x37f675a88e09583 0x216274cc3410e61 0x27ac202842108b2) (w 0x216602b84af0a4e 0x12bc2e18ac115d9 0x2b0600385270ace 0x2b04752ca4d1275))) (q (q (w 0x46c3ff4ac18b96 0x8d416585008fff 0x21a4014803316e2 0x12bc00388351622) (w 0x133c5b848698b86 0x2b043ff88691d8f 0x149c2b3800710b2 0x21523ffc5cb13e6)) (q (w 0xecc1984ac189b2 0x159c02b8d569e3b 0x19f442a4d57800e 0xcd41cd87a309b2) (w 0xa401982310406 0x15c003811b1aae 0x46c1c04d578ace 0x38f21c0c5cb13e6)))) (q (q (q (w 0x254c4638e3d8ee6 0x21646ab838112a2 0x159c4f980070ffe 0x170c25785c10a4e) (w 0x3ad446c43818b96 0x172c1c0894b13ba 0x149c2a385490fee 0x1fde62b89e88703)) (q (w 0x1a4a3ffc117188d 0x34341984859843e 0x7841384c478ed2 0xcc419983ad0762) (w 0x173c7b84d0d822e 0x8d26abc0ef0b8e 0x30e2792c027005e 0xe0408d875501ca))) (q (q (w 0x25a47b3c79913e6 0x25941d28b1a9f3b 0xafc162882b103e 0x9c0178f250462) (w 0x5c45b34b1b80ae 0x33dc58d80f502d6 0xe040038f9d19ea 0x27cc293856700ae)) (q (w 0x9c0178d3882e3 0x34e617d84750666 0x27cc08d85c118cd 0x46c69c4c6792be) (w 0x2fc03c4d3993e6 0xe741058d2b0466 0x108421681a50742 0x96c6ab84cf09b6))))) (q (q (q (q (w 0x1fac00787f3103a 0x5ac0b781670fc6 0x33c0038d3901de 0x27cc293856700ae) (w 0x1b2c36487309a73 0x5c469c8c669f3b 0x46c78741718702 0xe040728a089f4b)) (q (w 0x28261838171060e 0x150c1c187d117f5 0x166c4d04bfb8a4e 0x73c6ab81490842) (w 0x28245fd89cb13ba 0x46c067856700ae 0x1c29389f302e2 0x5c6183838101ca))) (q (q (w 0x3d9a137c1ab04dd 0x100c2494a09860e 0x96c137896897f7 0x159c02b800f0fd6) (w 0x282400389f30a4e 0x5c42a2803101ea 0x1c1838381019e 0x27cc293856700ae)) (q (w 0xb06160882a9413 0x33a27b3c1cf1a25 0x2824183838101ca 0x259421389a09f4f) (w 0x1bc53e82251f63 0x73c0a481450b36 0x149c2b380570236 0x25d27d9c9cb13e6)))) (q (q (q (w 0x514037823503ce 0x3ecc4e5811b039e 0x205c3f1881d060e 0x149c2b380570fd6) (w 0x28247d3800713e6 0x27cc06785450062 0xc1c1c080e50a4e 0xd9c18b417182e2)) (q (w 0xefc5ad4a0983d2 0xcc18a8317046a 0xa8c4154fa78052 0x1e8c1878367045e) (w 0x1fac69583a50792 0x1c07980eb0fca 0x12bc7d3894c9f67 0x9ba4a6c5491412))) (q (q (w 0x1c58d80f50fd6 0x24ec67b80cf00ae 0x159c0b883811296 0xc5a137c9f30a4e) (w 0xe9a58dc1e904ee 0x333c41543a78eda 0x1dac2494fa79636 0x3ed63d187a109b2)) (q (w 0x20ac0f48add0469 0xe9c7d38fb50752 0x1f942a38549095e 0x149c2b380570fda) (w 0x33d47d3c00713e6 0xefc4178fb49f77 0x13644144fc9857e 0x3f463d087a30ed6)))))) (q (q (q (q (q (w 0x1164213820b0465 0x20ac426881f080e 0x3f247e883a31f86 0x3eea7e4ccf71706) (w 0x3b8a7ddc9f3023a 0xc5c4af8fd386be 0x3eec00181eb129a 0x15c00385470b82)) (q (w 0x33d44f985270ace 0xa545828ee29f77 0x17ac47681e91056 0xea45ad4fd5822e) (w 0x20f41b7882b0622 0x1f3c36b871e9fbf 0xaf416388a90a42 0x30f612786e7187a))) (q (q (w 0x1e743948fd30621 0xe9c7ea8fdf187a 0x27cc293856700ae 0x3c446485eb19ea) (w 0x3f4e67b8fb2987b 0x20743f28cf5187a 0x159c02b80eb0fc6 0x3eec07989f30a4e)) (q (w 0x3e241284c3d800e 0x3ac2938403104e 0x30f47e9895e84a3 0x15c1378cf51f76) (w 0x9be4f985270ace 0x3c924f1c03113c5 0x355c23a88c71142 0x108421389e30a8a)))) (q (q (q (w 0x5142cd806f1282 0x15c08d80070292 0x3944a585270ace 0x22863e989f3019e) (w 0x166c28e86b308f5 0x251c54e88a0987b 0x9bc1de81710702 0x1e4439f8d0c9143)) (q (w 0x1f4c3c987510dca 0xc4c7e9c35f1f77 0x27cc08d8fa705ee 0x33d429385470b82) (w 0x7ac7e983169fab 0x17044f9811b1faa 0x233a7e9c5270a8e 0x17ac7dd4fd5987a))) (q (q (w 0x9447eacfd50712 0x3f7e078841f0802 0xe1c36b8abb1a19 0x15142e087d31f76) (w 0x33d41868fdf1f77 0x46c293856700ae 0x109c4b24fdf93e6 0x10047ea8fe188b2)) (q (w 0x1f8c40e80f1083e 0x159c02b80eb01e6 0x3eec4f9811b0a4e 0x27cc293811b1fbe) (w 0x1fc27ddc0071fa6 0x3eec1374fd3817e 0x1b943384fbb9142 0x7ac08e8fa69fbf))))) (q (q (q (q (w 0x2d6a7f1c9c513e6 0xbdc56e82311896 0x46c0038fe3062a 0x12bc4f9856700ae) (w 0x312e29385470a92 0x235455089051b65 0x45c1de8c4b01e2 0x9be13788a11f76)) (q (w 0x5c6137817112a1 0x159c02b8fc912d1 0x151c2a484af13e6 0xbdc1898cf50a4e) (w 0x1c0f581e91f4e 0x25344b448a199ea 0x33d4450831505ee 0x27cc2b38057000e))) (q (q (w 0x27ca450c5270a8e 0x171c1b74c4b823a 0x207c41d89651a4e 0xa5c58d882b0fd2) (w 0x8c411a82f51f77 0x7ac0148315062e 0x12bc4f9856700ae 0x3f2629385470a92)) (q (w 0xef47e48c4b1f4d 0x22864ee80071142 0x27741d38fb312d1 0x1dac4304c4b80ae) (w 0x15142338731095a 0x268421082511f12 0x5240a2859b00de 0x39429389cb039e)))) (q (q (q (w 0x1c07980eb0fca 0x15c4ee811b061a 0x27cc2b388a11896 0x1bc7d84fb38a4e) (w 0x73c0a481450b36 0x312c7d98fb19396 0x3cc07587e3103a 0x46c00388a101ca)) (q (w 0x27cc293856700ae 0x25920b8c26f02e2 0x8c44158d27103e 0x22860ca864084df) (w 0x27ac33e8cd50f46 0x133c4504c4b93da 0x209441b88a19f6a 0xb1c6258965103a))) (q (q (w 0x333c2e483a704de 0x3c9411885451962 0x11d40138031005e 0x15c67a8007162a) (w 0xe044f985270ace 0x27ac5884c4b82e2 0xcec3d04cd593da 0xa8c3d14d278eda)) (q (w 0x333c1b782331f86 0x2174534884108b2 0x170c67a8bb110aa 0x202a7d9cd270b92) (w 0x3ecc26c84210da2 0xbdc1898cd51a4e 0x1c0f581e91f4e 0x2c644f9856700ae)))))))) (q (q (q (q (q (q (q (w 0x151c2e485c30a92 0x3e9a368ccf50a4e 0xc5417b894d1f92 0x33d400385470da2) (w 0x27cc293856700ae 0x17244508bb08da3 0x12ac7da480b99ea 0x18f431c88a1832a)) (q (w 0x1b44002880b0a8a 0x159c02b8cf5000e 0x5c462589f30a4e 0x100436b8c1482e3) (w 0x1a843788c6c8da3 0x312e7f087de929b 0x20ac69583a10791 0x169c39882f50612))) (q (q (w 0x1f7c2138827022a 0x149c0f587e50fd6 0x349e02b84af000e 0xb0c7f087f10469) (w 0x1fac415881d1a56 0x15c00387e50fc6 0x12342d48f3c9f4f 0xefc1e2826f0ffa)) (q (w 0x8d414b8d2b0596 0xbd47d380290462 0x28246938315062e 0x123602b84af000e) (w 0x1b444f48f1d12d1 0x169c39882f319f2 0x1f7c2138827022a 0x149c0f381eb0fd6)))) (q (q (q (w 0x1b4625785c1000e 0x12bc3f1881d1895 0x159c02b85470a92 0x8d23fec9f30a4e) (w 0x1ff401482311f76 0x1b4418a831705ea 0x12bc08d8007091a 0x159c02b85470a92)) (q (w 0x101a368c9f30a4e 0x21dc41a884b0842 0x1ff625785d110e2 0x756210842703a9) (w 0x8cc03c84ff017d 0x75442e877080f3 0x45439847718842 0x27cc08e86d090e3))) (q (q (w 0x1b4440989c48da3 0x149c1c085470b82 0x6bc1e346d182e2 0x20ac11983a10fe2) (w 0x1c3f587e51a56 0x204c1ce834a9027 0x1cc47c481150cf6 0x1fac29385a70b52)) (q (w 0x7a4079800701d6 0x204a625c30f061a 0x200a409c00715ea 0x23846608a490386) (w 0x38847118775139a 0x3ece0e18a569a4f 0x1cc41b085a710f9 0x122c2484fbb8622))))) (q (q (q (q (w 0x27345248e4a8923 0x23b454d4fc992d6 0xb027f1c1170766 0x1d4451442c1858e) (w 0x236450289629453 0x45c48789c513c2 0x265c2f588ce9fcb 0x1b5c359866c9fcf)) (q (w 0x34ac13e88129fd3 0x1c3f582f50616 0x3246648895e9fd7 0x8c27f6c1bd1e79) (w 0x20ac16082970fe2 0x25927f7c0070fca 0xe844154ff18fe2 0x1fc41194ff3873a))) (q (q (w 0x20ac0d280a90542 0x6ac1e3836302ca 0x59600387e51fe6 0x59c6ab84db0349) (w 0x11644f1416782d6 0x319c49d49e3884e 0x3fd6787893a98cf 0xf24256822b08cd)) (q (w 0xc3c6258ff30ba2 0x1443c80f103d2 0x82a7fbc543000e 0x34ac11783c90742) (w 0x3fdc7dd82f50616 0x109c00380050a4e 0x1443c84911f12 0xd2a7ddc0f1000e)))) (q (q (q (w 0x39c47fbc6ef1446 0x89415f8d2b031a 0x17441e483cb090e 0xc341878c4b1fe6) (w 0x3cc3f587e503d2 0x21e42488891019e 0x3c402b8007000a 0x211624388449897)) (q (w 0x6bc398830b07a1 0x8d411787f10cf6 0xbd41a54ff9800e 0xb146958ff306c2) (w 0x1f942d385a91ff2 0x3f6a7fcc0070fd6 0xc441b383611a56 0x174425b84b51fd6))) (q (q (w 0x39c424887eb1ff2 0x3eec6258007108a 0x1fac3f280f10a4e 0x1f8c40e800510f2) (w 0x1c067805701e6 0x1dbc69583c88923 0x3e7439888271fe6 0x3f840f4830d061e)) (q (w 0x1f942938f890806 0x3cc3f1881d0fd6 0x8940c68ff69897 0x204c1e483cb04aa) (w 0x7a4186830f1fe6 0x204e00380cf0fca 0xc441b383611f4d 0x12cc73888131fd6)))))) (q (q (q (q (q (w 0x1f7c243848b0962 0x224406780f31896 0x151402b8007000a 0x3fb2245c5270922) (w 0xd14256846700ea 0x21f41a485d104aa 0x692248c8790b4e 0x69214fc29f0542)) (q (w 0xa7c117829b0532 0xa841d58f3c8543 0x204c2d481589027 0xc344b28075037a) (w 0x3e24248873105ea 0x149c2b38421084e 0x20243fd8843000a 0x1f8c40e87e51022))) (q (q (w 0x150c078800701e6 0x1e40ca82a68923 0x1fcc11987f10152 0x692625c0070fc6) (w 0xb0414d8299037a 0x20444158c4b0537 0x1c3f287f90132 0x13fc05d82ce9897)) (q (w 0xd2c0ca80790456 0x19e4625825502ae 0x169c2d487310cf6 0x20c43fc85d10132) (w 0x39c43f187f30fca 0x1e60038057108a 0x2a41538195017d 0xa6c00382330fe2)))) (q (q (q (w 0x20ac0ac87310cf2 0x2044404887d15ea 0x2a600380570fca 0x6340abcfd30465) (w 0x1cc41a5867b0336 0x2f2153c057000e 0x2aa05ec1bd0326 0x89c05e81a50182)) (q (w 0xa9c39283490d02 0x39c43f288110ff6 0x2ae12a800700ae 0x1cc43f8867b0465) (w 0x6540cf8345017e 0x15c73886ef0156 0x1a02055c255000e 0xd2a060c2550dde))) (q (q (w 0xd2a0c6c195031a 0x63405d819f0336 0x8ac0608725059e 0x2a412a80ab044a) (w 0x122425b84ad0153 0x7a4186830f00f2 0x1f94418889110de 0x15c43c88451ce2)) (q (w 0x8ba03cc0cf000e 0x2ae0038af51fde 0x2d405dc6c504f9 0x69405780ba816b) (w 0x1c11a87f1016a 0xb040de8812815f 0x93c1d580af016b 0x210c17a830b0156))))) (q (q (q (q (w 0x3f943f288110ff6 0x692057c0071ce2 0x2dc05882c10676 0x75c33d87f1045e) (w 0x16a405783110e62 0x3f943f285d10b4e 0x2be00388451ce2 0x56405580b504f9)) (q (w 0x1fec42182f50616 0x1c3f288111012 0x19ec11740ab9fca 0xdbc43e82770e62) (w 0x2dc05881a4816b 0x75c33d87f1045e 0xd0419d833f0e62 0x2ac18880b5016f))) (q (q (w 0x2bc24484b7096a 0x21e44228e7100f2 0x33c3f2883d110e 0x1e67f2800700ae) (w 0x1e2057c0bd053d 0x33c07980050922 0x159c2458057000e 0x1e607889f30a4e)) (q (w 0x20ac14d80af0465 0x26439885ad0ede 0x3f8441381e9061a 0x116422b8f890806) (w 0x20443fc80f10a4e 0x3cc3f1881d0fca 0x26600380cf00ae 0x7a4186830f0151)))) (q (q (q (w 0x39c43f288311122 0x2a6067800700ae 0x1c3f2883d0169 0x2a40558311016e) (w 0x12ac25884b31ce2 0x2643ef84870912 0x3cc00280790a8a 0x3f9400380cf00ae)) (q (w 0x27cc29385670916 0x1e6368817101e2 0x259416584ad12f1 0x9c0178f2508ce) (w 0x34e44a58d5708ea 0x108421389e30a8a 0xf2a04cc0070a4e 0x5947f98d2b06c6))) (q (q (w 0x6ac00387eb0fca 0xb141b583d08153 0x6ac12d80a90157 0x33c0038475001e) (w 0x27cc293856700ae 0x166c0e68ace8153 0x34e44a38941114e 0xc479285450596)) (q (w 0x46c07280990152 0x159c02b86d1019e 0x26603c89f30a4e 0x10844f18d570a89) (w 0x1c0ab40a98a4e 0xeac1a28870815f 0x21d410180af0532 0x133c26d842d0686))))))) (q (q (q (q (q (q (w 0x5bc0b58d5702ce 0x210c3f5811b18ce 0x3c12d80a90fca 0x149c2b3805708ea) (w 0x2be00389f3019e 0x6a405f819b02e9 0x1cc433d82330fe2 0x12ac17c8e7110fa)) (q (w 0x9e413d84870912 0x1fb40f787df04a6 0x15c00387eb102e 0x284452540b58a4e) (w 0x5d4674875106be 0x2fc67c819b1f62 0x20743ef84ab0966 0x8d43f881a90fc6))) (q (q (w 0x80c7fa800700ae 0x2d408d8fc9045e 0x1fac40b8d98816b 0x75c39840b7800e) (w 0xbe416087f110fa 0x96c3f587e50fda 0xb3a05dc007001e 0x2f600387e51062)) (q (w 0x69439880b103ad 0x5d419d833d0682 0x9540a980bd0352 0x122425980bb04a6) (w 0x2d405b80070fbe 0x96c05480af0a8a 0x3940038475001e 0x149c2b38057019e)))) (q (q (q (w 0x206c63340a993e6 0x2a407780310a8a 0x149c08d86d102e2 0x1e604c807913e6) (w 0x151c2a484af0fbd 0x1d443c586708133 0x2be5fd85448153 0x2772058c45716e1)) (q (w 0x2ec405ac9e10016 0xbcc78e40b7800a 0x2ee4f08f9d12c6 0x23644b18e3d13b9) (w 0x2dc2a440bd93c2 0x1c29385c10162 0x1512058c42100ae 0x149c05880b79e82))) (q (q (w 0x1dc474c83128163 0x149c0ea882705ee 0x2ec40028549017f 0x108429385c30b92) (w 0x2c405d80b70183 0x159c02b811b000e 0x219a058c52713e6 0x212c1b083c103b6)) (q (w 0x101c1898641108e 0xbdc4f684cf09b2 0x159c24688690006 0x17242e189f30a4e) (w 0x170405880b50a86 0x1f7c56e8fd6816f 0x1cc466a81148177 0x21041b783411f3a))))) (q (q (q (q (w 0xc54427884d03d2 0xc17b84070626 0x258c1d9833682a7 0x80c14b826f13c2) (w 0xc5411882f305ea 0x2b7405d81eb1636 0x150c05b81530fbe 0x15c58c811b000e)) (q (w 0x2c44f985270ace 0x236a05bc5c90b86 0x33c07987e50366 0x149c2b38057000e) (w 0x17044f980b50177 0x2d629380b70a92 0x56411782a10415 0x6920a9c2f5061a))) (q (q (w 0x1cc443e8349068a 0x954433415382a6 0x8cc11a820b061a 0x54c0ca81b10fe2) (w 0x20743f28809001e 0x45400380cf0fc6 0x1fac4f684d909b6 0x1c2b38057019e)) (q (w 0xc341608ff0801f 0x1f8c40e87e505ea 0x6c41674153800e 0xd141298255034a) (w 0x54c398887d0692 0x1fac08a87e51062 0x136c0078007019e 0x2d405e8bb113da)))) (q (q (q (w 0x2dc2a480f3000a 0x2c6400385c10b86 0x27cc293856700ae 0x12ac31c400f8162) (w 0x151406780f30fbe 0x15c003800f0a8e 0x2c44f985270ace 0x2542007c17100f2)) (q (w 0x3e94058c9530016 0x9c01782310406 0x17040b889f308ea 0x3c1c080790b96) (w 0x6b4255863a816b 0x33c00389e30fbe 0xc423a80570062 0x149c4f985450ace))) (q (q (w 0x2d4007838100f2 0x159c018846a801f 0x1c29389f30a8a 0x70458f4079962a) (w 0x2d608b891d11c2 0x24ec4768ced12d1 0x170400540b7822e 0x26842798bf8817b)) (q (w 0x317452b8657117a 0x68459e41538f86 0x70c0e68973117a 0x2f44e58153034e) (w 0x55e2e085ff0aca 0x2fe4d08429017d 0x2f44ee89cb187a 0x1c0ab856b083e)))))) (q (q (q (q (q (w 0x10042a384af0b56 0x55e30585270a92 0x5961af8b9d1829 0x59e36b8ee30f9e) (w 0x59636b816514c1 0x27a40b3860b1399 0x15242e0840102ae 0x23620abc5270a8e)) (q (w 0x3fa20b7c9c50bd6 0x100c1888fe703ce 0x1fac695849305ea 0x68408f83c70fda) (w 0x100407580f3032e 0x185430d80f102de 0x100c214882682e3 0x2bc41a68a6a82eb))) (q (q (w 0x3fa40ef828718e2 0x63608b8773181a 0x18540b881750ad5 0x3c40b780eb0a4e) (w 0x30341af818d1fce 0x10043b985ff000e 0x182c3db8e2301e2 0x5c629380bd0a8a)) (q (w 0x124c2b5811f0009 0x3ac293840302ea 0x4462cd81108327 0x64e30d86150325) (w 0x195c45e84f31859 0x64c2a285c118ba 0x1f0c0e181111342 0x237c4ee85ff0a4e)))) (q (q (q (w 0x182c4e5419b81e2 0x55c00381710336 0x1dd46604171801e 0x390c32b8d930a16) (w 0x67e2f587cf0386 0x1b5c0cf8b691399 0x5c44f488e10ea2 0x17fc2b0815701e2)) (q (w 0x17ac7d94157801e 0x15ac028899c82e3 0x1874007419f823e 0x2fc0a9415782ae) (w 0x25a44e581cf0222 0x1c0b289e913ba 0x12bc305840119f2 0x151c2a485ab0b82))) (q (q (w 0x2d205fc5ff0a4e 0x349c6488fe7031a 0x18540c98b110952 0x3cc2ff80070c36) (w 0x54e20080f11fca 0x27a40cdc19b1395 0x54e67c800702a6 0x66a0dec0b512d5)) (q (w 0x54c2a285c11c46 0x3c40de80070a4e 0x2fe05f860b19f2 0x54e3e787d112bd) (w 0x3c0ab861d017d 0x55e01f88f2817f 0x15aa0cdc3b31985 0x1f4c4e641bd823e))))) (q (q (q (q (w 0x78c0f0832e83ab 0x1eec3dc895e83af 0x76c0ea896a83b7 0x7be038846483ab) (w 0xc5a129cf370625 0x1fb212ac1e906da 0x1bc43d6426f85ee 0xa6e30d849284f7)) (q (w 0xa7e33086f11f5d 0xa6a150c3b30f5d 0x118a14dc007000a 0x2742153c42900e2) (w 0xb062b58d8308b2 0x34e20387ed01a6 0x293a167c9570665 0xb3e1678875180e))) (q (q (w 0x17440b981ab0c3a 0x80c003883910ee 0xd1c19e860b0462 0xcc014802d05f2) (w 0x211c06980250006 0x20d424988171046 0x16ac179800710ba 0x149c2a38549095e)) (q (w 0x205c4d640d38c36 0x135c26881ee82e7 0x5cc426885d080e 0x34c0048001033e) (w 0x151c2a485ab095e 0x2272004c0070a4e 0x2400740d3824e 0x18744f04009817e)))) (q (q (q (w 0x45c48785ff1a36 0x27820f7c9dd02e7 0x7bc4a542f99a36 0x2600480bf001e) (w 0x3560a8811d01a9 0xb1469581551a01 0x25941188235040a 0x1fb40198029005a)) (q (w 0x20a441181ab01aa 0x186c257885d0926 0x1f3c4a3402d800e 0x247ce802c82a3) (w 0x151c2a4800f0b56 0x10a40de402d8a4e 0x101c426881682ab 0x13402a846514fa))) (q (q (w 0x426b84d10ad6 0x29f402a856a837b 0x2c4440b842900e2 0x6f600081bd10ba) (w 0x254c49d83b31945 0xc2e0ea82fb03df 0xb3c18582fb12a1 0xcc01482310406)) (q (w 0x1c06a87ed004a 0x124c414861d0bfe 0x151c25781bd005a 0x247ce85490b56) (w 0x149c003800f017e 0x3c305800f0c36 0xb62e08bf68013 0x36642b584310475))))))))) (q (q (q (q (q (q (q (q (w 0x355c0cf82a7023e 0x205c42980e901de 0x149c42e88371052 0x2c4e3419f8a86) (w 0x173c0b9819e8477 0x16942e080070476 0x2252016c02d0c36 0x67e0918173824e)) (q (w 0x2e6c5a781df18a6 0x27a43ac82fb12ea 0x2cba167c11712a2 0x2fdc2eb85e70a9e) (w 0x45c4a389530f72 0x186c0de8f708617 0x243c17c430d8c2a 0x1f3c51242f9822e))) (q (q (w 0x2c4e689a31492 0x8ec074830d0806 0xbe401880070a4e 0x8ee2ff80e5059e) (w 0x33c40b88230581 0xc3464381bd1622 0x6f630a861b0062 0x45c68d818d11f1)) (q (w 0x13a438c42c18f6e 0x1acc28e8c3d1982 0x268c2eb86d70f9e 0x12a420182c1139a) (w 0x149c17c823b037a 0x39416785ff000e 0xb42a2830b0802 0xb629380e5059e)))) (q (q (q (w 0x355a0dec73b0cd1 0x1874016423b81d2 0x2600480bf001e 0x254c49d87bb03dd) (w 0x3c3058008805b 0x3e35086688013 0x119a05fc6610dae 0x1b9410041ef804e)) (q (w 0x3e330800e8583 0xbe64a48a110ea2 0x9c2186c117075d 0x45c4ff4271822e) (w 0xcf608b8ab88677 0x2c1219fc11711e9 0x45c1bc4341822e 0xd1608b8bc08687))) (q (q (w 0x30ba1a3c11717b1 0x45c5434349822e 0xe0608b8a9a86f3 0x318a1d5c11717f9) (w 0x45c57c43af822e 0x10a608b8c58878f 0x31ca22cc11718a5 0x45c00b446b822e)) (q (w 0xb8e08b82e2802f 0x8200ec1170039 0x45c68d4021822e 0x121e08b8c5a88eb) (w 0x3502244c1171441 0x45c5dc448b822e 0x124608b8706891b 0x3602258c1171aa9))))) (q (q (q (q (w 0x45c6ce44b3822e 0x12de08b8db2896b 0x2c7a26bc1171249 0x45c69144db822e) (w 0x159608b8dee89ff 0x37c22d4c1171235 0x45c50245ab822e 0x174608b8ece8b5b)) (q (w 0x295230ac1171d99 0x45c53c467b822e 0x1c1e08b8d3e8da3 0x3d7a3b7c1171805) (w 0x45c7c84771822e 0x1fe608b8f828fe3 0x3d52108c1170421 0x45c58947fb822e))) (q (q (w 0x204608b8f609013 0x7ba08bc1171ec5 0x48c06941ef895a 0x7040e788d481a7) (w 0xd263ed83489027 0x1a3a40bc01711e1 0x1fc240dc6a50de2 0xb44a848279882)) (q (w 0x20c611d8548805b 0xc7c3f88c41078d 0x273417d8773169e 0x22523f8c755120a) (w 0x4d432a48358246 0x78419083330262 0x1ee44fa856503be 0x225241bc2fb0eaa)))) (q (q (q (w 0x7444d48398042 0x3a1a41ec0170042 0xc32421c2150d56 0x21161f583ed06fe) (w 0xb745df830d07d1 0x3b5a422c84505a2 0x52a423c0930d82 0x166c0498c7d1726)) (q (w 0x8400e88169097 0xfb416e830c902f 0x1b6c335484d87d2 0x214e35a884f83ea) (w 0x19b2433c0f11025 0x21a635a81f50db6 0x301a437c56116d1 0x2202438c1e303c2))) (q (q (w 0xfaa43ac0170042 0x282a43bc30d0cf6 0x7d4126487981ca 0x344c79f867a90fb) (w 0xfa41d6867a910f 0x19ec602489b87da 0x236e44d8377075e 0x2802479ca350901)) (q (w 0x3a7a47ac7550852 0x23c457491b99ca 0x25e63538e94924b 0x20e600b801d1071) (w 0x20b24cec59b1ead 0x11aa4d6c36106ce 0x25d45cd81fd1926 0x39400488e51272)))))) (q (q (q (q (q (w 0x3944be82fb1416 0x210c4ea49c79416 0x31f24e8c41f084e 0x25f24f1c59b0126) (w 0x64c4d049ed90f2 0x3c446f81c31722 0x25442a3854501ca 0x24dc4c589cb138e)) (q (w 0x271e00485270c16 0x27fe35a86d70cd9 0x28160f181df0641 0x209a423c59b108d) (w 0x37dc2b248278ee6 0x239449c892d0f72 0xbec3aa80090a4e 0x23d63dc88f49443))) (q (q (w 0x21e43aa87f1140a 0x27b451047f19442 0x28864e385ff0c16 0x28a20c6c7b70319) (w 0x212c4674a258682 0x265a425c1c3118a 0x149c0c9884b031a 0x3c407285ff000e)) (q (w 0x177c7b6484b8802 0xd0436f8a8d0f26 0x241446a83810dee 0x2a514c3b90f6e) (w 0x28a40c981111fce 0x151c2a280f11096 0x1edc5788ca30616 0x182c00380090a4e)))) (q (q (q (w 0xc2e2ff89c71442 0x212e00f80151105 0x70c5c881931345 0x3c44708b69139a) (w 0x254c2a3854501ca 0x28841858939131e 0x64e00485270ac2 0x2cea185c827078d)) (q (w 0x1d541c7882783f2 0x28861af83ca938f 0x28d60fc86bb0491 0x10043ac81f912f1) (w 0x7dc069845892f3 0xc2a069c90503e2 0x272c3aa8b3b071a 0x24496890501a6))) (q (q (w 0xc2e17d860b0bfe 0xee41c0834314e9 0x2441b893694ab 0x1ee42148a5094d7) (w 0x166c0a54a758eaa 0x3c9c44a4a798126 0x20dc16780fb0216 0x17fc17d830b14d6)) (q (w 0x21da185c1930b82 0x1f1c4268375070a 0x21363dc8a2486eb 0x21de20f8eab1901) (w 0x1dcc3d783b91099 0x1d442e8484d8f72 0x1ebc535c3b9144b 0x254453ec7730f72))))) (q (q (q (q (w 0xc2c474860b128e 0xc2e0c985c10bfe 0x29ea543c39d14d1 0x41444e4a7b824e) (w 0x3aac4e14a9b81f2 0xb5417082709573 0x91e360824715bb 0x272a26bc87109ad)) (q (w 0x2be60c9860b017a 0xbd413a83a114d1 0x2e0c18b83d10796 0x2c160d5836901e2) (w 0xdd61d981d706e9 0x239446285ad1241 0x73c0e188c89627 0x291c70f89589637))) (q (q (w 0x31a416e8b26963f 0xecc44d82a107d6 0x2c46f4b2f8f8e 0x9ba5dcc5c10386) (w 0xa6c2a48313080a 0x186c249852702aa 0x213449b426f800e 0x212c426429b91ca)) (q (w 0x325c484484b9342 0x109c4e8884d03ca 0x3d1c5c8884b08c2 0x12bc2a480e50536) (w 0x149c30d8829095a 0x16942e085ff0012 0x2be45dc80070c6a 0x29f446f429b8326)))) (q (q (q (w 0x17042ff829b1186 0x29f214dcaf90326 0x17042ff896911da 0x212e57c81cf0326) (w 0x2746003861b1609 0xcc30d826f1621 0x212c1b48c79062e 0x3c400385a50a4e)) (q (w 0x64c14d85cf0616 0x24dc0cd892084df 0x246459789689097 0x328c4768a6a94fb) (w 0x29f43b987b90336 0x17042ff80091096 0xc2c0b18af9060e 0x274413781930536))) (q (q (w 0x64c2d2829b0b9e 0x1d64413426f8616 0x24c527814c8537 0xc2e52489a31c0a) (w 0x107c413ceab13ad 0x1f9408e856b1b06 0x149c0aa898f080a 0x7241c4889a9097)) (q (w 0x29ae0e788da93a3 0x25ac30589cd03aa 0x9bc43741d5923a 0x29e40aa89a290df) (w 0x263c29380e50476 0x225c1098a3482ab 0x268c0498a7901f6 0x273429385491096))))))) (q (q (q (q (q (q (w 0x212e0048939149e 0x263c2d2886102aa 0x37f42e7886f139a 0x27a45a68a4f0326) (w 0x186c13780091272 0x28d62e78b0482ab 0x16940e188e10c36 0x254c43789cd131e)) (q (w 0x24e44f481d502aa 0x293e0c9826f0012 0x23841858d83104d 0x15ac20f8a4f10de) (w 0x9bc00489390236 0x263c2d28a350a4e 0x27a40ea815512a6 0x64c13780091272))) (q (q (w 0x12b4257835a94fb 0x263c47088290616 0x16942938a7d146a 0x5544a9886f131e) (w 0x2449c89e903aa 0x186c527819304de 0x64e08d89f282ab 0x254203cc0791415)) (q (w 0x1b0423f41d58fee 0x115c4ac809304df 0xc2e2798401083e 0x18f41adc1a71e11) (w 0x158429f8a0b01ca 0x18ba30dc6350eba 0x18be6518b6309da 0x32fa3fbc3811011)))) (q (q (q (w 0x46c30d48098bbe 0xcc04c461b93e6 0x1c8c15783c690df 0x1b742898f6f0f1e) (w 0x115c3ef4a358eaa 0x151406780310956 0x15c0038a0b0c72 0x293e4f985270ace)) (q (w 0x25440838a5513e1 0x29f649b891911be 0x2be64628eb5123d 0x25043db86c1157d) (w 0x190445384f31dba 0x2d4a55fc1a7037e 0x23c410983330e72 0x2afc784810501f2))) (q (q (w 0x271c47487f70722 0x18d43ae85610a7e 0x2cea4e3c7730236 0x11643aa838d03e2) (w 0x2be44e388c71186 0x8a4e3c11b14fa 0x29f600b8021003a 0x17044f98009138d)) (q (w 0x271e0aa8a4f0b96 0x1fdc36082e110f9 0x24dc4d080931232 0x15c060811b0012) (w 0x271c293856713e6 0x3060038155149e 0x3040aa80bd149d 0x21f614387928183))))) (q (q (q (q (w 0x1b0417086df049a 0x25f44a349c78f6e 0x2afe0c987f6949f 0x25e62b38979189d) (w 0x228a57cc2fb14dd 0x2040478089150a 0x34c1c6831c960b 0x1d5448282fb08b2)) (q (w 0x24b44e589f30236 0x7444040d38012 0x18a431185e701f6 0x1fc44fa8b4f1dbe) (w 0x24dc17d84590eaa 0x46c4f68ac30012 0x55406080d313e6 0x19846408566871b))) (q (q (w 0x7d43a886e50ce2 0x247c29385450802 0x23a43fb89510012 0x29e23f8c009123e) (w 0x27cc08d87f110f2 0xe344a38009123e 0x27c21c6c1550182 0x1ee408d8c450ba2)) (q (w 0x24dc4f987730eaa 0x1c823f8c00911ca 0x225243cc51d0d82 0x23d416749f58426) (w 0x46c56185c10fe2 0x3041c680d313e6 0x27d478748f582aa 0x23d407d810b14ea)))) (q (q (q (w 0x1fc44f9811b1586 0x3041c680d30b82 0x5d441840d382aa 0x1fc62e385270842) (w 0xe342e080d317ed 0x109c55c40d38182 0x5d404c438d932e 0xe446c240998066)) (q (w 0x1fdc3b980f111aa 0x24496811b120a 0x152443783149063 0x1fdc04989c691eb) (w 0x151c2e0811b120a 0x24b429389cb1062 0x34c06089f30012 0x24496838d02aa))) (q (q (w 0x5542938567083e 0x3aac4ea438d8182 0x233c1ba89589063 0x235c48485ac86eb) (w 0x107c2138eab12c2 0x2c4c5c883750ace 0x3940aa80090a4e 0xe3406980f11636)) (q (w 0x16b61818eea86eb 0x1f1c1d982dd07d5 0x24dc0e784d685bb 0x1d4473f49f59242) (w 0x1fdc53ac5470b82 0x25a43b981db0326 0x27d429381cf11da 0x76c53a4b138012)))))) (q (q (q (q (q (w 0x1fdc16e89690ee6 0x2c4c4f9811b1586 0xdd4004852713ea 0x76e1c680c102aa) (w 0xf441e582c91fe5 0x166c56742dd835e 0x231449388a50386 0x70c0e6889e86eb)) (q (w 0x23142f5800a93eb 0x210c46b4a75926e 0x70c53c88cf084e 0x26b416e4843883e) (w 0x3e0419d42dd8586 0x22f2567c7b90bd6 0x3bac46b4b1385ba 0x233c01184270606))) (q (q (w 0x2240478b13159e 0x3d1c56187f7028a 0x2453a8843133a 0x1fac07880e50236) (w 0x3ac02b80f30fca 0xb8438d4843800e 0x159a4cec6ab0de2 0x5544f985271086)) (q (w 0x210e069838d03b6 0x237a437c86f062d 0x10042a385c102ce 0x29d60e185270a92) (w 0x171c17b8099062d 0x1c53a8b8306d2 0x149c2a4854700ae 0x21d600e88748133)))) (q (q (q (w 0x24dc42180bd0a8d 0x268253ac5270012 0x3e40c44b139c72 0x2b3c1c882910c46) (w 0xcc41db833b109a 0x1c08e88f505e6 0x2c4c56187f70f72 0x46c29385470b82)) (q (w 0x62608d8e39119e 0xcc45618c431449 0x45439882f30ee6 0x20c43dc811d0fd6) (w 0x108420288290b4e 0x46c0038189084e 0x12bc2e08057083e 0x45629385490a8e))) (q (q (w 0x21842168eeb1331 0x5d401987e51c72 0x171c17982f7062e 0x29d408a8b8306d2) (w 0x15c08d80070132 0xe340aa89f30ace 0x15242a384af0182 0x34c0ed85271086)) (q (w 0x3061d682708133 0x254c6fe85cb00f1 0x34e2e588e080f3 0x5544e6807913d1) (w 0x387c4d140798132 0x24741a441159492 0x25ac4a98079039e 0x2c6447040798132))))) (q (q (q (q (w 0x6264b585270382 0x16840edc6bb1d65 0x20453d814d07b6 0x41407c889b112e) (w 0x282c2e588e10712 0x3c2407289e9123a 0x27344f9811b0312 0x2449c815500f2)) (q (w 0x15843ae809912d6 0x109c41340798a7e 0x2449c8189883e 0x46c08a85270ace) (w 0x18d40e7815513e6 0x2449c896b00f2 0x31441d740798132 0xbec775433b9136))) (q (q (w 0x2647cf8938871b 0x209e50583db8012 0x210e2e58dfd13d1 0x159c216884b10c1) (w 0x275c1ed898f0a4e 0x268c53c810b071a 0x70c47085cf0b8e 0x2449c8193022a)) (q (w 0x2640aa8843139a 0xe344eb89eb104e 0x24e40aa85270326 0x225a08ac0090132) (w 0x109c04489d70b5a 0x70c4d18f47028a 0x238405d89cd14f2 0x2449c80e501e2)))) (q (q (q (w 0x254c2b389f30236 0x149c03c8099022a 0x37245b840bb82aa 0x100420f81158d76) (w 0xe3629389a30a92 0xf6e775874316f1 0x2ec1c645cf8d5e 0x149c2b389a30126)) (q (w 0x2449c815500f2 0x278c4e640798132 0x107c004893900f2 0x268c0aa85270ace) (w 0x24e42b381890132 0x2429381550132 0x247c674893680f3 0x36fa04cc0e50012))) (q (q (w 0x5144fd808b0106 0x46c3aa81070382 0x172c4f98937118a 0x2429385470c12) (w 0x170474089368177 0x166c00485270a8e 0x27cc08d8d8c82ab 0x166c6c781550bfe)) (q (w 0x26405d892d039e 0x231204cc009123e 0x5240d381c1161e 0x18242d089f30236) (w 0x1d742b0853f0c6a 0x187403c40bb8012 0x73c6c8893682ab 0x239407280bb125a)))))))) (q (q (q (q (q (q (w 0x1fc205dc0790012 0xe6c4628b5b01aa 0x248c17d89f11b7a 0x46c02b85270a8e) (w 0x2ec30e89f30ace 0x248448f8099124e 0x26603c80090a4e 0x21e205dc215065d)) (q (w 0x35617586c11d06 0x6260ef8cf11231 0x92a1c6cce911bd 0x1f4c4e846af95ba) (w 0x8ec3f680ae904f 0x1aec33d824c815f 0x8ee2d081f91e7e 0x2be07780e9015d))) (q (q (w 0x70430d85cb0719 0x3a473d89ca81d3 0x84c56440e9839e 0x227c0118edd119e) (w 0x7040e5861b0b96 0x3061d880c0871b 0x22744e58b7b14f6 0x42c09e838d120a)) (q (w 0x2640e780e901f6 0x8ec0a640e982aa 0x42c01180810477 0x137478488c301f6) (w 0x186c4f985cb0236 0x1d742b0853f0c6a 0x3d1c41a8d0c871b 0x7dc0f88ce905f6)))) (q (q (q (w 0x30d454b44dd8636 0x13741c18d0b0762 0x26407480790f32 0x27cc08d823a89bb) (w 0x2043ae85610a7e 0x8ee1c68905113a 0x166c4d084271061 0x46c44a8081029a)) (q (w 0x3564443438d883e 0xe342b348318eaa 0x8ec418852713e6 0x83c04082428477) (w 0xc6448c88950cf6 0x8ec1c183731a16 0x3a426e80fb0216 0x2802074c1550132))) (q (q (w 0x172c30d423b8eaa 0x25643f889ec86e7 0x47408f8a790ace 0x1c29389f30236) (w 0x8ec499837312be 0x90c1558a968477 0xa6c18c83c7041e 0x42c09e81311126)) (q (w 0x2644b4823b01f6 0x83e07488ed02aa 0xe364af83731d49 0x554074823b12d1) (w 0x25e42a4423b8132 0x149c4f9811b163e 0xe3431a823b01ca 0x55404c80e9041e))))) (q (q (q (q (w 0x7041b988c681d3 0x92a107c93b153a 0x28447ba423b8d6a 0x24ec47484b686e7) (w 0x5544a88099041e 0x166c716409981d2 0x83e2cd8ec081d3 0x2d9a1c6c4051f29)) (q (w 0x1d5461c44dd834e 0x20c61de8799126e 0x136442a836b1791 0x6ac3d181750796) (w 0x171c25783a5023a 0x41c5058549118a 0x46c02b883101ca 0x55467b89f30ace))) (q (q (w 0x26400485271246 0x2a5446b483180f2 0xfc4588483593aa 0x212e25684669087) (w 0x151407a81ef1fa1 0xe943b5838d015e 0x159c02b83f3174a 0x149c30c89f3019e)) (q (w 0x2be04c815500f2 0x69c32084fd1609 0x18d42d08f090296 0x1d742b0853f015e) (w 0x20c40aa89f30236 0x1fc47e840af88aa 0x15c1f983a5023a 0x18d41ad864083df)))) (q (q (q (w 0x1524257845703de 0x158429f80af1416 0x46c29385670eba 0x1e404c815513e6) (w 0x7bc2b340af9062 0x149c2a484af13e6 0x2dc403c80e51416 0x2bc072854908ae)) (q (w 0x26429381550ace 0x7be4be8830815f 0xd6e58987551b29 0x76e4cb81db1139) (w 0xd6c0e689e3115d 0xaf416481db083e 0x21545e4836b079a 0x1e8c7e884d90356))) (q (q (w 0x2e941d287690ed6 0x15c1f9811b19ee 0x1e44f985270ace 0x9ba0edc4af0b82) (w 0xf1c2e887950e22 0x29ec53f8c47056e 0x8c04982fb0eaa 0x382c46788c311be)) (q (w 0x15242e0840103b6 0x41c07d810b1416 0x20c405781ef01ca 0x159c20f89f30236) (w 0x1e404c852702aa 0x247c22a8876815f 0x5542938567015e 0xd7c08b41db8012)))))) (q (q (q (w 0x2f24059827304fa 0xe943d181a50d8a 0xac4428159114e 0x217440781bf005e) (w 0x2ec432088c701ea 0x345c70585c90b86 0x5144a48947034e 0x250404985cf14f2)) (q (w 0x2448f893d03b6 0x107c08d8cf711d2 0x33c072856700ae 0x15142e089f30a92) (w 0x5544a8852700f2 0x251a015c0af0132 0x107c04989e3022a 0x149c2b388770802))) (w 0x2bc004891f0132 0x15c1550056 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(4,57180443811881),(5,17114833116),(6,9445746396616023679136),(7,134156258173124),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(21,4464589504578656575540),(22,999898081778991156),(51,118758464290951),(60,4649124500410815144021),(81,544759511306622050728527675525),(84,9335070436322008604836),(85,292758717542432797),(88,120958359683124),(90,1153061155536617500),(91,58035007166108946034851892),(92,747680010039410782),(93,127006345150633),(94,17114832989),(95,139104597369028),(96,106115691282594),(105,9371648620262064889941),(106,42539961376464455385942970261061509289),(116,123708548317319),(127,6678478045741919027240),(136,1153045214564786336),(137,8117540287063193264261),(168,1157564204535513140),(169,141304223498304),(170,4464589504579193462869),(171,98967322140813),(178,9445872497404447989780),(179,9335065932172624306196),(180,4685909891720273322016),(183,1139532208941039644),(184,1153060607928901789),(185,138548599734404),(186,2150158273491421285300415744196626),(196,12953493667),(198,1148557008100204740),(199,36875705900513246224834593),(201,83019436843093),(205,140204712902849),(207,16912670852),(222,1130537662728175812),(234,1135013219036807220),(235,1556643),(236,1153045214564909201),(238,8302007727800892760212),(246,1315075283132653572),(256,810742502202318980),(260,1324083581899038726),(261,1324114368627269638),(263,8301940144665397461127),(264,1040433780048076967),(267,8560329705974398263431),(272,1035923583082487942),(276,1013396237888684168),(285,96768366002312),(286,4058752127208505663561),(291,60755385385630143480086664),(296,1416241614287347687134003805873288013120970758),(297,626473226745202411854532853780),(298,238715522013962260),(300,954875284611965093),(301,1801498680323637266),(302,1769972931565568044),(306,12617949332),(309,968384432145957014),(312,102266259734690),(317,1153061709118496958),(322,633902378470266619079974944941),(333,12617949353),(335,17114652838),(336,1153061709118423233),(339,3837314620635906121735),(345,53199193175658590463164552),(352,9335119953376042066052),(353,4362461201),(358,11215841098488600633360),(359,138548398243892),(366,14906752695288235204625),(369,9445602263832338890897),(380,1139518469944688692),(382,103366643851433),(389,7084310877176479653952),(390,1148524020670759074),(397,103366241058964),(402,77380587377131808972079252),(405,1035941177416278183),(413,77380587377125211902312598),(414,77379554463061318557016224),(415,127006345101462),(416,1139514621251829917),(417,851279847053607069),(418,869298643609600157),(419,9445602257235269124253),(420,1013416031178473632),(428,1099002567986733211),(441,9445804921418463649844),(442,557123798097534732572763062288),(444,105015844151461),(448,140200551743650),(454,2150158272886700121074969509773318),(458,1135012671898681519),(467,8523595835),(469,1153027620096721056),(471,1139516821281816738),(483,1139514621721690274),(493,1044962120431902870),(496,2398315442904628437009),(503,80273342496835),(507,140204712665261),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(515,1459208065542299652),(516,1459212463857246212),(517,7969952819276588228756),(526,954875284611965060),(532,9445881522745175875746),(537,12027736546106405347334),(538,12027736550504854511622),(549,1035945575865450695),(550,963883583378350214),(551,1035941177416278150),(552,140204712976574),(553,1035945575865442438),(556,1148517422325842070),(565,1148515773058400406),(566,972894630453682326),(569,1062960026334036105),(570,1148557008100040866),(579,1148548759816642722),(580,77380587633839737786450082),(581,1148539963723579554),(582,631417429234200762587020525716),(584,9408979022450968215714),(585,15053020595190753755202),(587,923326993851793540),(589,124259109773476),(590,932334193106534532),(592,414377899861377029),(593,986377388634980484),(594,436884902143926289),(595,119860593524899),(600,106115355779234),(601,40546017948455235769150623125876261015),(602,1148544911525945506),(603,139101174251680),(619,140204712665248),(621,1153027618351874205),(622,88519209394236),(639,65894390187793823386845316),(670,972865490509766791),(672,9482599337520234938504),(677,140204713124056),(679,1153061709319774415),(681,604181540181999570305777287332),(683,990910679573102740),(687,77380587570808037050065044),(690,9445881505702007373986),(696,977399329995505830),(697,8486470663838111170694),(724,123709488177287),(725,9002880407714322096305),(726,127004935635091),(735,9408852908469007302810),(743,1040442028130115734),(744,633901773896676362166604251298),(759,972894631594893460),(763,1135030266232471708),(766,436900845800652817),(769,122408425186410819356295234),(777,69826371084375),(778,9445881522748464136354),(780,572004986935435337),(781,51081580427684767418998869),(791,77380661434347724711051454),(802,810742502202318997),(806,9482639885313399488648),(815,120960709206217),(822,129757942939812),(825,1071984270166614182),(829,869296994543542434),(835,9445795942258902958247),(855,8560127012651796807816),(859,2040009),(865,436895897461628957),(870,252564251418715710793019604996),(871,1148557008301703358),(872,633901773380108981306104496285),(873,1139540463667921060),(874,17614238560735380151424584671998345233),(886,1648378493358686254),(887,1648386740299874350),(897,1144045712428351662),(899,626471413061253001856599474333),(907,572024229798355023),(922,1022438075987951764),(934,17181909205),(944,9445872504003465158832),(951,981897982156251301),(952,42041784859015451887695119537979760790),(959,1144052860663316666),(960,119989023840511190087385094),(969,1153060608667254972),(971,9335178504563673677892),(973,972895731106242695),(986,16980582632),(992,141295700869184),(998,139104932790465),(1004,761196308493156485),(1007,22972247214609227875139588),(1008,1751936540138848260),(1009,1769950938648330244),(1010,1787965337157812228),(1011,1121526065158439108),(1012,1751958533056086060),(1013,1823994134176776196),(1014,1842008532686258180),(1015,7748447747163028619411),(1016,17614157423670534124192275966462148614),(1018,2040023),(1019,1148512474322190486),(1020,71939646596761015184359593),(1021,9408978994413220372642),(1022,17614218285756137224411465109091876868),(1023,9335183004320849477782),(1025,9445746396616225054880),(1026,14295834771),(1027,3252503),(1028,76472712479359561232523328),(1029,8275537584379779551982417139482647),(1030,3318043),(1032,9335182999372845826198),(1033,106113677393948),(1034,10810269458237556883522),(1035,981897982156111924),(1036,3350821),(1037,1148544913740734662),(1039,3252519),(1040,3285287),(1042,3350823),(1043,9335065917327406284957),(1044,262472305979671133941301526556),(1045,1783483730447679532),(1046,1819512527466643500),(1047,1842030525603495980),(1049,3350833),(1050,1035927430030475292),(1051,9408979012007554154677),(1052,138553096519884),(1054,1035947774888738918),(1055,77380624464302782478155950),(1056,3350845),(1057,32039854985043498058162180),(1058,77380661164108104280064160),(1059,123708548612265),(1060,3252549),(1061,3837341644433029365768),(1062,77078356066365883634958493),(1063,1099005867595243689),(1064,1153060606788051120),(1065,134155586609321),(1066,2150187984958800258232302042628102),(1067,3285319),(1068,1044962122311188615),(1070,14942340130748496445506),(1071,120960709206197),(1072,14610298737421724516418),(1073,127008023060627),(1074,123709353959560),(1075,7121168344774156394517),(1076,13154754729),(1078,3318097),(1079,14124710791086452649301288474525188102),(1080,17114341539),(1081,3219805),(1082,981897982156013608),(1085,127008694149255),(1086,9445872506202152607909),(1087,80273342496875),(1088,756685010740740136),(1089,900800198816596040),(1092,274854729019115366590001463342),(1093,1783486482179801134),(1094,954843394345042004),(1097,864771401797632064),(1098,138548264091780),(1099,1143994578694602878),(1100,963850593599782998),(1101,9445602263832808669344),(1102,1008886589873487968),(1104,67793203913522074354191896891502108695),(1105,657604719426961424),(1109,32040297616812779986280454),(1110,1153060604975915181),(1116,807167736690847856388574085126),(1120,1040449725517078678),(1125,53330676514864),(1126,136901815607429),(1133,9445872482559229968544),(1137,1148541614803321039),(1139,12148121757),(1141,1013430876733325513),(1143,572017632124526614),(1144,810728206269186100),(1145,4381498186133613593810054096093224),(1147,9445872495206566863053),(1149,140754468438203),(1151,15101141125),(1153,140204712566941),(1155,118211795869897),(1157,972895727750660231),(1158,1139534415213011092),(1160,9445804952208077619345),(1161,140754468692181),(1163,9408969986663605567636),(1165,88859885128367218314510359),(1170,900812843401150480),(1177,1139514621720789020),(1183,54429382639636),(1190,17114652870),(1195,105563250786368),(1202,88859885123832280323784710),(1207,990897479594180672),(1209,1134992872366907445),(1210,12148048020),(1211,2150098844208105591415719610859524),(1213,2150098844208105591415721020260358),(1214,12148088980),(1215,972894631460675720),(1216,8302030241949530955840),(1217,9482765981703913111733),(1218,1117012568181407864),(1220,1116972980930379896),(1222,1013428676904157317),(1224,108312768209028),(1230,9445881513402145546409),(1238,14905446628856040955950),(1245,626471413061253009550160543838),(1251,77078356043836337471955080),(1261,1148544912062988454),(1263,9445872497403441954844),(1265,123708548628649),(1269,463922444504809545),(1271,5132068674705623946038599567777845),(1272,12752167062),(1273,51682885672982),(1274,123705862881296),(1275,69825297276990),(1276,108313439240333),(1277,1098984424098644125),(1278,9408812373322977894598),(1279,139101375635620),(1281,1153061708313116883),(1282,134152566628500),(1283,66498963579883003948712076),(1284,292763115857453076),(1285,50583374045204),(1286,16712007893),(1287,1013428127551529110),(1288,15906275380),(1289,15906537556),(1290,16443154552),(1291,119305065365576),(1292,119305065463880),(1293,9408979022452780179644),(1294,990910679573217461),(1295,9445723850024745074728),(1296,103908211408928),(1297,554003234286264358),(1299,977373484559269928),(1300,77078356129417375983075356),(1301,1153058409375604949),(1302,77077323035185857238147232),(1303,9408852905719019782279),(1304,119303454752840),(1305,119303454769224),(1306,633901773896622310725409743010),(1307,1139544861714432196),(1308,977386677893398592),(1309,9003074081740625051817),(1310,9445872479805618503712),(1311,16980582625),(1312,1139534415213011125),(1313,572017632124526662),(1314,9335025395928628043977),(1315,977386678698704960),(1317,9445881522748867313852),(1318,105565263495196),(1319,1008899235196436532),(1320,9408979022453115945148),(1321,81919253839900),(1322,77076068471913219095765140),(1323,1153045214430568608),(1324,977366887489404956),(1325,756686656652083240),(1326,900801844728102964),(1327,16712114228),(1328,140754468700348),(1329,1153060608666992819),(1330,139104663568468),(1331,1143996227424780340),(1332,262470492037476332793191841836),(1333,9445872500153026683042),(1334,139104663568436),(1335,97867877499015),(1336,1098995419684708499),(1337,7933005284632488460420),(1339,11946606655),(1340,1013420428419580052),(1341,12752068743),(1342,981897982155915292),(1344,9335025395928627650708),(1345,134153036538004),(1346,12148088979),(1347,2150158270771006118245676999884844),(1348,1153060607593439420),(1349,1153060607593390268),(1350,1153060606586618013),(1351,119305065381960),(1352,572010484829126688),(1353,69822882570171711531171972),(1355,104465350074518),(1356,98409847750676),(1357,1008892638194090080),(1358,810736450055700532),(1359,954851638131720256),(1360,88521222914112),(1361,127554691555464),(1362,47834460618772),(1363,69825498669118),(1364,1139541563179540688),(1365,14161330326),(1366,1139534415481462938),(1367,110512261324936),(1368,77380587521269540660576461),(1369,1153060608801570992),(1370,46733808001044),(1371,1144045712428294318),(1372,1008915179524374624),(1373,1153060608667254963),(1374,1044930232648499336),(1375,77075367441591369749684309),(1376,2251609940124593074095894045409286),(1377,1335446),(1378,9445804932963134414984),(1379,1139538264241840292),(1380,905329639316308104),(1381,1153060605781213341),(1382,9003029042996780351666),(1384,972888031169265809),(1385,1099005867595538637),(1386,9335151498367663227085),(1387,140203236450505),(1388,761194658755936401),(1389,972865490979455109),(1390,102266461036706),(1391,9003029041896664555698),(1392,8560262140434176311432),(1393,45633759518740),(1394,572010484829143110),(1395,53332153090118),(1396,53332622934081),(1397,69823350833184),(1398,69825498456112),(1399,2251609936497483573855380341899308),(1400,1153061709319880926),(1401,262468981064678267941168398340),(1402,2150190453584585897409895756611588),(1403,73753182904654535104045138),(1404,99517144940679),(1405,136901345706132),(1406,572010484829167686),(1407,69825498578976),(1408,9335151507164628623556),(1409,1139538264241578148),(1411,292763115253374996),(1412,13825794191),(1413,1139529467276443805),(1414,53330676531248),(1415,436900846605959197),(1417,9298172415985243570248),(1418,53332622876701),(1419,414377900465627165),(1420,436895898602479645),(1421,123705863176220),(1422,97311141625888),(1423,58034675061657524408746048),(1424,77380034150470326601253037),(1425,1153052362061512877),(1426,1134986275297042473),(1427,1148555905367113890),(1428,114905475416096),(1429,414377898519330836),(1430,1153027620096827559),(1432,17181909173),(1433,69825498677280),(1434,9003029041897000100018),(1435,314473646127153998484904353836),(1436,136349576364152),(1437,134153036538020),(1438,2398355985747239239697),(1439,105011884277870),(1440,134153036538029),(1441,85771571437601),(1442,17249017982),(1443,1139544861714432164),(1444,382843355278901268),(1445,9371810782839435542678),(1447,1098977826827509908),(1448,66497856775238581375606917),(1449,9335178535359059820717),(1450,8560239617486827618436),(1451,108307600261140),(1452,140200685912214),(1453,69825297104947),(1454,9297861628023502684180),(1455,7342659923133277651031),(1456,14429962406),(1457,1153061709319880894),(1458,9445804950007846592688),(1459,69823350931488),(1460,139652338819167),(1461,1044959372659425413),(1462,9408879921819226218658),(1463,62870636653085369849487502),(1464,53332153073729),(1465,69826370871355),(1466,12751913011),(1467,7674624745369370738828),(1468,1044962122311188649),(1470,9371909852130196578344),(1471,1126034062429560979),(1472,436896998315434013),(1473,382841706011574301),(1474,53332622934045),(1475,7674566190327676371077),(1476,122060287959253),(1477,53332488675393),(1478,972894631594852533),(1479,9298023808193998979227),(1480,1013420428419661972),(1481,109411541114962),(1482,292766963879641105),(1483,136904768684213),(1484,623995531359238162279860240532),(1485,99517748904069),(1486,90713736257556),(1487,1099005867595505828),(1488,68010194893611054185111712),(1489,69827176415297),(1490,69827176357953),(1491,1153052362061488304),(1492,136904768676053),(1493,4058752127208035762198),(1494,633901772789709572763544789148),(1495,139650863194285),(1496,123314344747336099095494722),(1497,1153052362061652173),(1498,1013430327178879174),(1499,118761685827731),(1501,1148555359034204353),(1502,1144050652847792215),(1503,869298644079460514),(1505,69825498677328),(1506,13356122247),(1507,66497856833789775383339156),(1508,314470321470415540720478142508),(1509,3837386689776091471910),(1510,130857454854319),(1511,999919528296767638),(1512,8486452625797618516102),(1513,69823350833181),(1514,9002983985007522218117),(1515,1153027620231045280),(1517,77379554481080115515695264),(1518,77380587521266241387438240),(1519,3394583760616297144391),(1520,9445746397715736682656),(1521,1761443),(1522,9445746394417134690464),(1523,77379554476576516559077533),(1524,1035932379846680744),(1525,972888031169323141),(1526,73753072152125359902728340),(1527,1071983720075149383),(1528,139654889914463),(1529,70428452361209934345814166),(1530,118757994446981),(1532,3837283095438648746001),(1535,127006345150639),(1536,463922444504735766),(1540,1044962122310475847),(1541,1035937873579024425),(1542,140754468946108),(1543,810745250981388420),(1544,1013428124396994696),(1545,1035937876733272169),(1546,9445872506202152796324),(1547,702640713217327184),(1548,124807187701924),(1549,134705677934742),(1550,9445809432165856174240),(1551,118211795779765),(1552,1139534415548457120),(1553,1148557009174143198),(1554,1067447680156934276),(1555,9445795929613512597664),(1556,9408852906269715513494),(1557,15503769766),(1558,3837283095438514528273),(1560,972875386785546375),(1561,127005539614855),(1562,139654889398357),(1563,1130537662727880868),(1564,9372044973318794821780),(1565,633902378359342952010025812102),(1567,9298023808193663434908),(1568,16040476847),(1569,1153061709319389359),(1570,12148138134),(1571,1130501373072236638),(1572,9408852906269715611798),(1574,12148162693),(1578,1098994319703179412),(1579,140200686035094),(1583,2097401),(1584,633901773896676370955582980116),(1586,70126220951293888907952199),(1588,1135011022027219100),(1589,117110136447123),(1590,130857454854342),(1591,73752444949314401467441285),(1592,9445881505702812680354),(1594,136901815607460),(1595,292763116058705949),(1596,382851052867067933),(1597,959359089606967336),(1599,571992890360987677),(1600,8486403092793753395252),(1601,9445881513402213130416),(1602,119989355976491107170304004),(1604,70125667436400930337128580),(1605,118209446748295),(1606,9335178509518388240466),(1607,9445746397716005191887),(1610,8523409190730717511876),(1611,140203236540585),(1612,17114652841),(1613,9445881489758954578080),(1614,40545916528959928319303275651009159238),(1615,968389381894357087),(1616,382843355748802580),(1617,1153061709319749822),(1618,869298093987987519),(1619,1130522268155822230),(1620,53332421550112),(1621,1153061709117513823),(1622,1153060606586691772),(1623,981901280825409620),(1624,53332421550148),(1625,572010485097168925),(1626,572010485097603104),(1627,77078171589914098054824056),(1628,9445872510600199241915),(1629,122604070322238),(1630,65289669037080275546341511),(1631,981897982156210240),(1632,1144034165945630846),(1634,995412079304810661),(1635,1135017616814973060),(1636,9003002018649834405909),(1637,69827176046639),(1638,1044962118485704840),(1639,69825296998447),(1640,91883048187080092137390096),(1641,9408979022453853921468),(1643,140204713033950),(1644,7379562373944026071057),(1645,140204712902846),(1646,1139542110049312935),(1647,138552894742660),(1648,864790644392108096),(1649,14942227534160608165904),(1651,106115557138460),(1652,139101174407316),(1653,9445881511203122577584),(1655,980480551227314684194674253890),(1656,139101174407332),(1657,17247526976),(1658,8523702366),(1659,69825297129531),(1660,17248010304),(1661,16443154516),(1662,8781695141208057897161),(1663,1148544913740849353),(1665,4058752127208774099017),(1666,108312969494662),(1667,3837359656632179630088),(1668,9298118379386046660742),(1669,106115557138606),(1670,106114818867350),(1671,468430992672694351),(1672,69823657410009289765077124),(1674,5111771402567281864138860839272596),(1676,9445881522748866920621),(1678,1148557009576755388),(1679,1148557007965880501),(1680,104465550336023),(1682,1837529677708247086),(1684,1148545463832297638),(1685,14905446628855839596585),(1686,127558852821167),(1687,140204712566957),(1688,981902380337037398),(1689,1153027620096835759),(1690,972894630990749843),(1691,972895731106521223),(1693,21103644601263457654040081686669410348),(1694,9335169515514481582200),(1697,9408979022453182972082),(1698,8523368657784785150088),(1699,1117012568382709880),(1700,1153060607593193645),(1701,139654888955999),(1702,9445872513900344737965),(1703,1153061707440644241),(1704,54432000286740),(1705,121502545199136),(1708,134153036538019),(1709,1130537659036631188),(1710,8523368657784918950023),(1711,1153027620096704657),(1712,7674633752568625479820),(1713,8523395679932774949014),(1714,8560262138234951311495),(1715,8560262142083443769477),(1716,1144052860663341242),(1717,999917878962102407),(1718,127554691563655),(1719,66498484090639526938181777),(1720,1153061709118161071),(1721,1153061709319676109),(1722,3837359659931050475552),(1723,1144032512986611838),(1724,53331683303456),(1725,104465551450281),(1726,1148538315999994054),(1727,954862087519248519),(1729,463918595878494230),(1730,140204713132220),(1731,436900846606229533),(1732,1098981675319574685),(1733,9187451443338951557268),(1737,9335178535360133865692),(1739,9335065929974743072916),(1741,118761685516436),(1743,4665489063924366846435385509331092),(1744,569520428118590078569229238409),(1745,127557107744932),(1746,1153049061915992240),(1747,118759202390151),(1748,122060287959250),(1749,104465349918855),(1750,1153060607593250989),(1751,131404995559591),(1752,1148557009173881022),(1754,972877036052947077),(1755,16980582616),(1756,118761685827750),(1757,7785431311700773118084),(1760,1035950523265114246),(1761,69521204589670402100478086),(1762,972895729160028307),(1763,118757994430599),(1765,9334921799940239065116),(1766,959370086871089300),(1767,1099005867595309229),(1768,626471412470925673997553410196),(1769,1099008067021627556),(1770,2089209),(1771,720662262109577349),(1772,117110136520837),(1773,14295670917),(1774,972895731307823254),(1775,120960574890165),(1776,16980582581),(1777,1153052362329686097),(1778,1035932379846656168),(1779,1148557007496159389),(1780,2072825),(1781,3837386685927331012616),(1782,1013427027099844741),(1785,9445872506202488479932),(1786,9445795942809799827632),(1788,8818336396986193051784),(1789,972895731307823239),(1790,1144053405720756252),(1791,1126034062765080754),(1792,9003002018649834406021),(1793,1022430378534166662),(1795,73753182904654541010337960),(1796,1004356048922083357),(1797,4685909891720541642781),(1798,53332488675357),(1799,990910679573217428),(1800,1013430876733325493),(1801,972895731307405448),(1802,117110136447109),(1803,972888031169265799),(1804,8781695141208057831625),(1805,9408884439714182586569),(1806,1153061709118496990),(1808,140754468946140),(1809,140754603188444),(1810,1153061707440578750),(1811,2040033),(1812,972891882211819653),(1813,53332488675360),(1814,118760745992327),(1815,1067452079008948356),(1816,69825498677277),(1817,9445872506202152771741),(1818,1153060605781155997),(1819,968384432145875092),(1820,1013420428419661974),(1821,8560140525649903517832),(1823,963883583378350231),(1824,9335178530960543547549),(1826,66498889919009148548333701),(1827,77379554490087314904318097),(1828,972895731106570390),(1829,1013428676367401108),(1830,628941248031101359237451366550),(1831,1139548709065031835),(1832,999917878961823879),(1833,9002984002601856114836),(1834,292768063391268881),(1835,8302007727800557535380),(1836,999917878962176135),(1837,999917878962151559),(1838,633901772494525641536488841348),(1839,1121530463204942039),(1840,604184865207686419244234604676),(1841,436895898468458528),(1842,999917878961578119),(1843,9445854496202830840005),(1844,5192923331459341326499108607402132),(1845,1121499673456427156),(1846,999917878961815702),(1847,8523409192380991725769),(1849,1139528917520589001),(1850,139102651064477),(1851,1099008067021463748),(1852,70125667499474967975755911),(1854,121510061416542),(1857,591805464962424588981524570308),(1858,9445795942808658911401),(1860,9445795942808658780335),(1861,77380661308244735987212496),(1862,9003002018649833898131),(1863,9445804952206936891567),(1864,1013428677844263047),(1865,53332622811168),(1867,887308094182588581),(1869,9445602263832808652945),(1870,139103792021700),(1872,1153061706366836926),(1873,9445872513887525814292),(1874,105557411659804),(1875,9445746397715736690881),(1876,999919528296767623),(1877,15503769769),(1878,1139538264241610925),(1879,119311306784854),(1880,1044931881915711623),(1881,127555161366663),(1882,16980025501),(1883,9445881511201511907504),(1884,9003074085041173340361),(1885,9445795942808591663279),(1886,436884902144081949),(1887,97867676172351),(1889,1139540462862344349),(1890,53330676531260),(1891,436896997912928321),(1892,69823350833169),(1893,16980582569),(1896,8560262142083443753129),(1897,1116979029250982008),(1898,69824827506758),(1899,8560302678878136598664),(1900,87970997665813),(1901,959377232891216020),(1902,53332622778385),(1903,1098977826827509893),(1904,614085967227608350223437562001),(1905,139103322210492),(1906,752158319288533062),(1907,9335065929974743187652),(1908,1148557009039925461),(1909,127005539770518),(1910,117110136520868),(1911,123709958054086),(1912,572010484829167638),(1913,118760477474949),(1914,118761685328007),(1915,1144037465621381325),(1916,4685896367176086364180),(1917,12876304794493026664514),(1918,2040021),(1919,2150165702038314504837535380291612),(1920,69823350874141),(1921,1144037465621504206),(1922,69824827367446),(1923,69825498456124),(1924,614085967227608355171910992020),(1925,106114818891945),(1926,9187271275161513533573),(1927,12148064406),(1928,16711950517),(1929,1121513419298078901),(1930,69825498619933),(1931,118761685926086),(1932,69521536667095274670841990),(1933,1013406682913554568),(1934,140200686010518),(1935,35738289143837),(1936,140202833797318),(1937,140754200461481),(1938,468400752277233669),(1940,103912372183072),(1941,851250155071479837),(1942,42208120870465346206040787860703559830),(1943,1139538264241643693),(1944,118211795820692),(1945,144294679032498808326202026140991415001134),(1946,1182071540700742911102716243291304700766699552),(1948,1153061705090981983),(1949,1067469673342738564),(1953,117112082866324),(1954,574474002033391393989526339718),(1955,92919471177863),(1956,1071984270166507670),(1957,574474002033391393987513073798),(1958,15973802153),(1959,1044931881915711621),(1960,12752216230),(1961,139104999973084),(1964,1135017066924613713),(1965,628944875140655635248625090734),(1966,12839352759550854438940),(1970,1071984268623061157),(1971,1139534413736353968),(1972,572017632325853246),(1973,74961370570743159851204728),(1974,1008926177124515936),(1977,3837359664329499680836),(1979,122060287959187),(1980,1153060608398721200),(1981,9445872504003465126064),(1982,5192923329947888899567644306800796),(1983,9445746396616157954241),(1984,8744747577974843482260),(1986,8191327264454791561351),(1987,14430134462),(1989,864795044384989340),(1990,7933005263191206428817),(1991,1648378493358686257),(1993,8744770122914773704864),(1995,990909029500354708),(1996,120960574890117),(1997,118211594494087),(2000,69823350931504),(2001,118761685516424),(2004,963883583378350217),(2005,9408911464061128679632),(2006,105007723020320),(2010,1010197459362776192571587182654),(2011,14429864102),(2012,972894628238917765),(2014,972894627567829125),(2015,118757994422408),(2016,954875284611965065),(2017,14905541226988472623148),(2018,1103503968926482582),(2019,8265123243004034801759),(2021,4685936917166730846270),(2022,292768064666312721),(2023,8560257638483816398993),(2024,21103644606216427290403542375573471260),(2026,626465669261549206818920136732),(2028,534850247008262334054359171206),(2030,1153060609606820053),(2031,9335151503864080212132),(2033,140200551743552),(2036,139101711401124),(2041,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bac23883010d5d 0x26636082150b9e 0x2be3e7850b0cad 0x25a2059c7db09b5) (w 0x249207ac7db0f9e 0x27d4256814508ce 0xe9416e8fb500ee 0x275208aca79000e)) (q (w 0x78446b8961104e 0xc041984117842a 0x20ac0f0827304e2 0xe6c1d48335152e) (w 0x2c4c7ea8958834b 0x12a4256841d08ce 0x1bc04481a51f6a 0x1fcc08a8b1b028a))) (q (q (w 0x1fac3f287ed074e 0x107c02b8a790fc6 0x39407580f101e6 0x27cc08d85490ace) (w 0x1e400485270a7e 0x45600381550056 0x6960f18eeb1211 0xcea0edc6ab07b5)) (q (w 0x38e45898b1f11f2 0x278c4ac41e38c6a 0x6fc16e88b483df 0x1fb440588d51542) (w 0x15c78487eb0fca 0x39407580f101e6 0x27cc08d85490ace 0x1d7429385610a7e)))) (q (q (q (w 0x1c0aa802b00f2 0x1dc4254115822a 0x1fb440540779f6a 0x159c07580f300ae) (w 0x149c00389f30a92 0x9be0aa802b00f2 0x9f678083a51fa1 0x18d419dc4af07e2)) (q (w 0x2e21adc5270ace 0xfc43fe81170ed6 0x4743f840b98c6a 0xfc420284270172) (w 0x2c7a05cc0570236 0x18d458981e30fa6 0x291c04988f2822f 0x2e408b81cf12b2))) (q (q (w 0x46c2b3841f06b6 0x1e4004852713e6 0x45420081550056 0x1d440de40b98c6a) (w 0x78e71086b50dae 0x149c2b3833b00f1 0x173a19dc02b02aa 0x2dc419d435b9526)) (q (w 0x554293856708ae 0xf3632089c28677 0x2ae42e1811d02e9 0x2e408a83f1084e) (w 0x27cc2938567083e 0x2f243d143db82aa 0x3c1a238cfc308af 0x20a442e847106ce))))) (q (q (q (q (w 0x2e92238c4af07e2 0x10b423846af8ed6 0xf0410a83cc88e3 0x1ca41cd8313066a) (w 0x133c26c879d0f46 0x3c04357847110aa 0x12bc2a183f119ee 0x26621e0c0570236)) (q (w 0x70425b43cd83b6 0x25844ea88d70d5f 0x6960d283cd0b9e 0x268446787d11c69) (w 0x6c445443cd92b2 0x1b04320847f0a3e 0x107c200895f0616 0x3e444a45cf8126))) (q (q (w 0x3c2425b804311be 0x11fc2798641034e 0xbac360824d1d66 0x24c55788290126) (w 0x272c40984b68d8b 0x2abc2e786c50b86 0x69421683cd0126 0x10043ae85610a7e)) (q (w 0x69620f84af07e2 0x92c10683af14c1 0x265c17586c10126 0x24144e5895f02a6) (w 0x170429381a51632 0x159c1ed83c10236 0xac03c852713e6 0x2e605c811502aa)))) (q (q (q (w 0x4562388ec710a9 0x4520d2c81f10c1 0x170c25783f119ee 0x258208ac0570b96) (w 0x6742d743c183b6 0x9441c68fb50e52 0x3ac2a284030c32 0x151c2b38057000a)) (q (w 0xb74492419d8a4e 0x233c0e18117028a 0x15c3f287eb033a 0x27cc08d8a790ace) (w 0x394003815500f2 0x151c07980f101d6 0x45e01580b90a4e 0x9463f287eb05b9))) (q (q (w 0x6fc5508057116a 0x3cc78488d50ace 0x46c07280eb01e2 0x14fc4f98a0b0c36) (w 0xac003875d0ac2 0x141c38143db8a4e 0x55408b83da885b 0x1fcc03b40b98172)) (q (w 0x1fac3f183a505ba 0x3ac07980050fca 0xac03c833b0a92 0x149c2b380571246) (w 0x55400480b913e6 0x73c25b893680ef 0x2e447280771242 0x9441ba40778012)))))) (q (q (q (q (q (w 0x31e407280eb01e6 0x45e08d89230a92 0x1e408b84af04f9 0x159c02b89230056) (w 0x18d40aa89f30a4e 0x45e05c800900ee 0x24840e78c21126d 0x170403b8927022e)) (q (w 0x52203bc0090172 0x6740e189270b36 0x151c07280f1118a 0x248c015807900ee) (w 0x2e44f985270236 0x7b203bc1550012 0x206418a831304f2 0x10140ba8bb105ee))) (q (q (w 0x150c2e185270c32 0x4543578920822f 0x1e41378937022e 0x27cc2b388e51246) (w 0x24b458c88c502aa 0x2e4015852700ee 0x1445041158012 0x15142a3863d0c72)) (q (w 0x1e403b892d022a 0x159c02b89230056 0x2405c89f30a4e 0x12b4230402b82aa) (w 0x273c1cd80ba80ef 0x1b1c3658d030f3e 0x3aac4e740798d92 0x15ac20f84310173)))) (q (q (q (w 0x1b2c30e879c8177 0x273a08ac02b0d8e 0x1b1c10182150d02 0x340c05c41178d92) (w 0xac49886c90d8e 0x1a0421940b98012 0x55641088570412 0x282c2e0883713b9)) (q (w 0x2e40aa825b01a2 0x15ac305841f138a 0x1cc408b83330236 0x95c24786cb0a4e) (w 0x2449886c90d8e 0x252c17d811513c2 0x2ea068c5ff0056 0x34408b83330236))) (q (q (w 0xbec00489310a4e 0xcca05dc02b1296 0x24c44f9811b022e 0x2ec068c0090056) (w 0x2ee015894b05f6 0x266a059c1c90165 0x21345c889e100f2 0x243c4e2816f0386)) (q (w 0x394078860b11b2 0xbcc004893113ba 0x2ec36486cb0e62 0x1e62ff802b0a4e) (w 0xbcc05c8b930665 0x149c3658731022e 0xac00489310d92 0x182c42389c48173))))) (q (q (q (q (w 0x24c403c85490802 0x2e44cd85270012 0x1cc417980d10056 0xac36485270d96) (w 0xd1c16883448013 0x1e60e0802b9136 0x77c4748afb1229 0x2ee7a286928173)) (q (w 0xe02068c3b90ba1 0x45619782430502 0x45e4a78ecb12a1 0x556288840f08f9) (w 0x30e20b7cb3908b1 0x5d617d8b4f1a1a 0x38320cecf0b177d 0x18240c942098b96))) (q (q (w 0x2ce4537898884a3 0x244be810b01f6 0x67c622425785f6 0x2e457d834303ee) (w 0xbec0838eb51b12 0x2e612b80090e9e 0x382c7b687cb1071 0x128c24b849d0ec6)) (q (w 0x49c08581350046 0x95c4be80d70e9e 0xeec0eb425b8172 0xef412d826704da) (w 0x28fc41c425b8f32 0x125c24e8e0b1eda 0x42c07d80230946 0xccc0f0821302ea)))) (q (q (q (w 0x1d3c17d879904b6 0x225a12dc0b904ae 0xbec0858133022a 0xe02099c31901ae) (w 0x233463a889703e2 0x35c17d832f0266 0xf1c08588948267 0x25f4099820d01ae)) (q (w 0x2252099c25704b6 0x225c1ff83fd1a86 0x1d3c17d8133119a 0x95c12d897d01ae) (w 0xe5c09a854a8267 0x984136891d1ab2 0xef44be81270266 0x96c05c82570e9e))) (q (q (w 0xc7c1e38b988267 0xffc1fc867084b7 0x3c34199821303c2 0x9c4140828f01f6) (w 0x78412d8319069a 0x1d3c4f88c450666 0x4cc14d82fb077a 0x279205cc2570172)) (q (w 0x42c4c4413399d2 0x259c09980d7024e 0x30454b41338012 0x343212bc37f177e) (w 0x95c50a8b3b03e2 0x2448a89670266 0x33844be413385f6 0x2efc0608d7a84af))))))) (q (q (q (q (q (q (w 0x1d3c17d8e6b169e 0x67617d819c84b7 0x233409a87cd1129 0x96c06b8127033a) (w 0x1d8a12bc13304ae 0x75c6ac83d7026a 0x1d3c12b88ed140a 0xf1c4b442578266)) (q (w 0xccc0f08c450536 0x7c463a425b85f6 0x78412d819d1a1a 0x2e409982570666) (w 0x2408b40b985f6 0x3ea412540b98172 0x9c41708099022f 0x2de43b282b909d2))) (q (q (w 0x1d0c19a86ad0ce6 0x3c8a099c3330602 0x7d4581419d8e96 0x96e37a869084af) (w 0x9863e785210cb5 0x19aa133c6fb0e3d 0x9c2137c6d70d6a 0x82446e427d8dca)) (q (w 0xb4658182708413 0xb4216ec4bf0839 0xaa41e382fd1832 0x1aec168c249049a) (w 0xf9217ec1f90126 0x20444a41c5838a 0x3cec335433b8112 0xd0c18d43758cde)))) (q (q (q (w 0x2a8c16843db820e 0x1f243b342d183f2 0x11479d44058d7e 0x82218c66f0cd6) (w 0x24ea219c5d90bd2 0xaa238c8c70712 0x2041ff402b8392 0x1ad4168826f0112)) (q (w 0x19b20e4c1f9150a 0x261223ec6d9081a 0x9ba247c6230c52 0x16c42fa44ad8cc2) (w 0x2b7437c83728ad7 0xdce474837d0682 0x16be2eb85e7102d 0x19cc2748add022d))) (q (q (w 0x85477581db0602 0x76e20f8566822f 0x120424284df08a5 0x306c10a81328b9f) (w 0x934389866c8267 0x1ad404681fb082a 0x186e00489e48c33 0x1aec0fd84150cd9)) (q (w 0x1abe0198ca08d5b 0x173a35fc7d50c35 0x49c0fd8415199a 0x1b1604986bb1672) (w 0x1a0a364cbc507f5 0x2d12027c463009e 0x2b944f4425184a2 0x26843de84271396))))) (q (q (q (q (w 0x4cc4ea47138d6e 0x149c2b082510e26 0x186c48c86bf1396 0x9460fd82428267) (w 0x14744f1833d108d 0x1c4e36d871e8d7f 0x22e431c47678dee 0x1f3658c88dc8f7b)) (q (w 0x145c32d47e38382 0x1fce28987228fe3 0x1ff609181271105 0x4ce30d81330339) (w 0x6760e0834507d9 0x186e0ef81e10489 0x2a440df84fd1175 0x259c09181b31ed6))) (q (q (w 0x24542b087d1022e 0x27ac4e9480b933e 0x267c35a880b101f 0x237429f85610b42) (w 0x272429386091632 0x20663e889669017 0x208600487cf1015 0x2084413c7b713cd)) (q (w 0x208609980b90012 0x1b162cd85610d89 0x193c241861d03b5 0x149c2cd86c51c72) (w 0x2ce2327c6bb0126 0x1b1600486198c32 0x1e543b8873b04ad 0x3c1c1af8d530ea2)))) (q (q (q (w 0x182435d89150366 0x272470588dd0dae 0x1f4432789670ee3 0x209c00481330d8a) (w 0x193e41080090266 0x17fc48a884d1779 0x179c4c246c58bd6 0x13cc23048218bae)) (q (w 0x3c436288dc904f 0x244e481330172 0x1b9408a8a4a8d8b 0x328c1c08329065a) (w 0x2240fd861d13ce 0x17fc3a889151672 0x20a60048bbc8653 0x1744418c5c11415))) (q (q (w 0x1dcc3fb8ca304be 0x17fc3a889151052 0xca4099864f0012 0x24099864f0d8a) (w 0x3d4c39d826e8653 0x7d440846c58ea2 0x1d4436b8d930d8a 0x17ac58b88dc9053)) (q (w 0x149c41488378b82 0x27cc08d8009122a 0x2e419480091392 0x212e30583298266) (w 0x6cc783835f1479 0x212c194864f0266 0xabc04482509097 0x1fdc30a820d1672)))))) (q (q (q (q (q (w 0x94648a83910682 0x1b942ef83810c5d 0x1d441288a4b0f22 0x279c3e689150ee6) (w 0x2e429385611096 0x18d4004864f0266 0x1e43e641338652 0x4cc4b389150a4e)) (q (w 0x193c00480b90652 0x142c28b876e8267 0x1b145d681e30eea 0x21bc65042519ea6) (w 0x3460688ca28653 0x2022327c0f111c1 0x77c13748098be6 0x213627e8c2c9097))) (q (q (w 0x27aa42bc3f70619 0x13b4651486f8c16 0x24ea43bc7730f5a 0xd7c18b48799bc2) (w 0xe361f8838c910b 0x3792443c1fd0181 0x25ea44dc32f165a 0x16c440b48a184aa)) (q (w 0x233636f830c9173 0x236622886df0701 0x8022cfc59f124d 0x233452548f3850e) (w 0x1bcc38c48cd88a2 0x24962d8898491eb 0xebc5258a1b098a 0x328c6d888770dfe)))) (q (q (q (w 0x1d4448a83f7061a 0x10741c38cac92f3 0x19a433580471d2e 0x19843a886d70d42) (w 0x3040c9833e931f 0x3ab406049d1870e 0x70456583e913db 0x274448a8b1911ba)) (q (w 0x182433089150a4e 0x267c352897913ce 0x25e66f4800913a6 0x27460e081070649) (w 0x1d44334840d1ef9 0x282e59c8d0c9403 0x280437282fb189a 0x25e44a7838313a2))) (q (q (w 0x245429f899f0d4a 0x246f489d30cc2 0xc1c4c749798c6a 0x285629f845513a3) (w 0x33c462681fd1415 0x25e450a894f05f6 0x37a400489d30266 0xfa44f683ec92f3)) (q (w 0x30460e8bcc93db 0x19844f68387075e 0x24544cf86a513db 0x2742505c9c9039e) (w 0x4ce22a81330a7e 0xe0c7b385ab07d1 0x73c5058133129e 0x274c3a889791392))))) (q (q (q (q (w 0x1a52099cde90012 0x245406045ab8552 0x4ce3e8813292f3 0xb0633482c10cdd) (w 0x1a6429387e313d9 0x37a448a89d30266 0xb063a882c093a3 0x12da4e8c7d113a1)) (q (w 0x286e4e481cf122a 0x27444e487d31415 0x28523e9cde913a6 0x245429387e311b6) (w 0x1f4c3e88de91436 0x28023e9cde913a6 0x27b246dc6610dae 0x25e467489f10262))) (q (q (w 0x1a6448a86611e5e 0x10540ff866e93a3 0x2806656841c93db 0x1f444e84a0b83fe) (w 0x37a44e987d3129e 0x1442d47d38266 0x1ef629385470f7a 0x10343b785070e45)) (q (w 0x19ac33487750962 0xebc37a8ab293a3 0x289634c8ab2942b 0x236a51ec8fb0961) (w 0x1a641f68acb039e 0x7943a88b4691b7 0x236a523c69903be 0x14fc183898f147a)))) (q (q (q (w 0x289246dc133148e 0xddc1d784b10dea 0x236e0998a4711b6 0x92c0498137022d) (w 0xfb4512c61b042a 0x186c50a82eb0ac2 0x19ec1254a4985d6 0x292446d4a6f9546)) (q (w 0x274246dc1330d32 0x1d4460688fb0e76 0x2c644e149d18dae 0xe2425888d71bea) (w 0x1a6436b89d106ee 0x149c46d89991212 0x12c450a48db8266 0xebc37f8db09493))) (q (q (w 0x24c5514a7590ae 0x1bfc3484a7f91f2 0x19a450589408dff 0x198436b89d10cd6) (w 0x1a6429f8a470ea2 0x2922548c8db0266 0x2a441bb838311d2 0x292646d81330d32)) (q (w 0x2742256c1f90959 0x25241c189090d32 0x236c0998a491332 0x19a41c18a0a91b7) (w 0x198436b898f0cd6 0x263e34c8c130ea2 0x1b5c0fd8a010cd1 0x28063a8866104de)))))))) (q (q (q (q (q (q (q (w 0x72c25d84e30a45 0xfb4391871b039e 0x1a6417586d714c2 0x282e29f8455131e) (w 0x186e175861b1429 0x29bc1f581370669 0x1b5c38d82b50572 0x186c48482eb075e)) (q (w 0x11544c78a0b06ee 0x4cc34c853f11b6 0x15c36641338fa6 0x27cc31c80cf01de) (w 0x1824293854715ca 0x1f4409940ef8b96 0x267c48a89d08267 0x1f446f4899f0d66))) (q (q (w 0x249c47289d08c37 0x3df425d87228d9b 0x1f4e3a886d714c2 0xbac56583ed039e) (w 0x2434c86cd0a7e 0x186c004869d0fa2 0x2c6450d461b8266 0x253c1c488dd0a4e)) (q (w 0x1b366f4861b0706 0x236e53782b50e35 0x24c1d789098dae 0x231446183cd0cf6) (w 0x24b21e6c38906ee 0x24224c7c9271ef6 0x29ac4cb49098126 0x12c45c0898f1212)))) (q (q (q (w 0xddc1d780090d32 0x242453f88e49213 0x1a7434c861b079a 0xf3609986cd0012) (w 0x24c1d7867b11b5 0x2504474891f1422 0x186c1c18377079a 0x1b34004869d0d32)) (q (w 0x2bda1e6c7d10266 0x298460685c10e76 0xeaa30dc7510dae 0x1f8c4e4467b922a) (w 0x19ec366c527039e 0x221c18e467b9bd2 0x3034258873f07ce 0x29b44a7891511f6))) (q (q (w 0x2f5a33dcde90cf6 0xebc4a786cd12f2 0x245433d83870706 0x2233dc7d11bd2) (w 0x4cc1e6867b0d36 0xf363718a4a8267 0x214233dc6b313a1 0x19ec4cb46cd8a3a)) (q (w 0x21462dd835c8fc7 0xeba443c5c102c9 0x32fa46dc71b0dea 0x303438d87750de6) (w 0x19a4143827f195a 0x1b5c330866b1c0e 0x88c34e89610ea2 0x141c40449098d32))))) (q (q (q (q (w 0x2b7436687230fa6 0x14fc47d86d714c2 0x2564490869911da 0x37a44b380091212) (w 0x179c65f49798266 0x28044b0498f8bae 0x14fc4bc84550d36 0x2448489210d32)) (q (w 0x25e60998de912ce 0x2b741a7834d065d 0x258454983c093a3 0x83411d43c191da) (w 0x1c6211dc34105aa 0x25640f7851d156e 0x7bc58c895e83df 0x19d411d88c91f16))) (q (q (w 0x1b5c35689570782 0x24ec34c88ed0a4e 0x248404989790f32 0x37a44b380091212) (w 0x2eb20f7c13312b2 0x107425c84bf0da2 0x1984137866903f6 0x1a6c4b086d70ea2)) (q (w 0x248434c88ed08aa 0xa1c71d43c19212 0x303435689570fee 0x1a6447680930dae) (w 0x1dcc4ac89091242 0x241e081ef12d6 0x4cc29f8de912ce 0xf0636f899c83df)))) (q (q (q (w 0x1bfe13882110dfd 0x1c623fbc40d1601 0x9c465f86f50a0e 0x23b460688fb0eea) (w 0x11a42d549798dae 0xf1c37a87190e36 0x3cbc334840d12f2 0x1a744ac89610cc2)) (q (w 0x1d5434c88ed0d3e 0x11dc12345ab8dae 0x256438d872319ba 0xf1c1bd869b05aa) (w 0x1cec3308c0d12c2 0x24840fc89ff0cd6 0x1a6447686d70b56 0x37a409989670012))) (q (q (w 0x1a420f7c1ef0eaa 0x32fc13882110e02 0x84647687750eee 0x91e49088ed05f9) (w 0x172402b8ac11375 0x32c457289f30b82 0x381c20083910a8a 0x3bc33088c90cd2)) (q (w 0x88c34f869d12c2 0x1a644b189550a4e 0x1d446f489670012 0x54c30481330dae) (w 0x151217ec1ef19f2 0x11a43fc44778a4e 0xdf437a82d50e3a 0x172c3ca88c90682)))))) (q (q (q (q (q (w 0x103410884770b82 0x198412b86690802 0x259c004869911da 0x1b5c0a987511bd2) (w 0x4cc4ac892103de 0x151418586388423 0x2b9433b89bb0b82 0x4cc4b380090a4e)) (q (w 0x33e40a986091bd2 0x95c408430b83de 0x1d44185437d8e76 0x8444b089210dae) (w 0x2322108c13305fa 0x24c108823b1702 0x54c49d88ed12b2 0x4cc17e892103de))) (q (q (w 0x1bd416a871c8423 0x107425f84b90e0e 0x95c137866903f6 0x2e044b088c90cc2) (w 0x248410884550d36 0x14fc0a986d705fa 0x259c004869911da 0x1d4449d81ef1bd2)) (q (w 0x1da463242118266 0x3bc4998c8d15ca 0x182434f89550a4e 0x19a40f78cf902a6) (w 0x1a744b086610dae 0x4cc4b380090d32 0x3be10887551bd2 0xccc07d821f1125)))) (q (q (q (w 0x7be17d8957063e 0x3bc108824712b1 0x12b44b042478266 0x259c00482470d36) (w 0x248410887551bd2 0x3302077c13301de 0x1e4a099c6f10de6 0x1cec3bb8d2d04fa)) (q (w 0x1cec69642118f22 0x2bb2123c7950e0e 0xd8408f87eb1a56 0x3ac0798f071de2) (w 0xbf63798e1884df 0x1852185c2a90e35 0x11a61a083910df2 0x1eba185c2b50615))) (q (q (w 0x18541c086f7124a 0x292c3c886df0dba 0x11de3db8773122a 0x3182256c27f0e45) (w 0x1b5c3a885270ee6 0x381c256866a8ff3 0x1e3c2ef873b1a8e 0x1acc36b87510f26)) (q (w 0x20461af8f06895b 0x279c70588dd095a 0x20823fcc0ef0ff2 0x19aa492ce230a9e) (w 0x7624aace0704fe 0xa0427682f11432 0x1cec3308c0d0e06 0x1c64157892512aa))))) (q (q (q (q (w 0x1d444e486cd0a3a 0x25e64cf86b30dae 0x11a44cecf0713cd 0x3c446e84ad06be) (w 0x3bc1de89790ff2 0x37a44cf894f122a 0x1dd42ef8794895b 0x27242e08ae88ff3)) (q (w 0x2d5c33449798f9e 0x1d444bc87950e76 0x149c40886b30dae 0x3bc3db89e70c12) (w 0x276413787cf1392 0x3bc3db89e7130e 0x12b44a787cf1392 0x1d7a137cde9133e))) (q (q (w 0x1d243e486bd0b3e 0x9be1378935124e 0x1ddc256cd2d04e1 0xa541a0459f8e76) (w 0x19ac6568258852b 0x1d24606873b0fce 0x1af635886d70f92 0xa1c0238e5d0fa5)) (q (w 0x381c334866b12aa 0x1b5c3a886a10cc2 0x2724293886e8e93 0x14fc22a874913a6) (w 0x26ea3a4c26f1bd2 0x17cc3afc71d0dce 0xe44023841d0972 0x381c334866b12aa)))) (q (q (q (w 0x115429f86a10cc2 0x1f4e30486d70ea2 0x203a437c7691749 0x3bc70588dd0fa6) (w 0x1d243db89e70c12 0x149c1378de91392 0x149c41b8a608e93 0x109c76a47d38f9e)) (q (w 0x1cec70386a113a6 0xe447118e2113ce 0x1b5c3a885270bd6 0x253c3a487d30f9e) (w 0x374a137c26f1bd2 0x100465048378d42 0x1ddc1c98287182a 0x3bc1de88311c42))) (q (q (w 0x1f4c1af87cf0dae 0x9bc4a788dd01e2 0x9f2137cde90e92 0x17cc3c6427d8eee) (w 0x1cec70347498dc6 0xbd453447d38f1a 0x1e4413e87929063 0xe4a4bcc34104fb)) (q (w 0x21f458149d9869a 0xe943d1487d8dca 0x25e62f589789403 0x582505c10516a1) (w 0x1c41194a158b76 0x286e2c38e6e9433 0x3132524c5851711 0x1acc23e4a6b85f6))))))) (q (q (q (q (q (q (w 0x153e3dc854e88fb 0x1d82536c7c31a9d 0x161470947618f9e 0x5c63e7817094df) (w 0x27b2425c1e51095 0x1f3c36649ed8eb2 0xbf635482fc8d9b 0x2bca3a4c7510e91)) (q (w 0xfc43ef4a9187ea 0x1afe2cd86be87e3 0x25e2234c7b708d1 0xfcc42a47df8ea2) (w 0x25e639f8c4690ab 0x45a1b9c7b706e5 0x16ac48441178d56 0x242667a8b368b57))) (q (q (w 0x722425c7511095 0xe3c1b941c98ea2 0x2a4e6f0826e86e7 0x1a3a54ac2031795) (w 0xa2c3c74a9789be 0x141c37d87209547 0x2a4e7658a92955f 0x278a559c73f066d)) (q (w 0x1dc20edc52703b6 0x1704530880b0c32 0x6cc783863d06be 0x279c137861d1392) (w 0x1866549894f01de 0x3aac08b84e91c7d 0x267c40787719e9a 0x2454293856103b6)))) (q (q (q (w 0x2a4c4f3826f0c3a 0x1bdc69e41db8c32 0x18663db8ac5138e 0x159413888510c5d) (w 0x1ce462186190702 0x1dcc48a846908ee 0x158404987cd0f6e 0x2a4c4e4894f0a4e)) (q (w 0x267a23bc1db04de 0x326423b89d313d6 0x182c0ed826f0a4e 0x2492137ca931392) (w 0x2a4c0ed826f0f72 0x10040de879483b7 0x1acc51b41bd8b82 0x11de041848284df))) (q (q (w 0x303418e81fd0ffd 0xf1a18ec2fb0eaa 0x2ce418e8565988a 0x76c48a87cf14d6) (w 0x141400b431d9526 0x1bd41e345118a22 0x107428b8cad0e32 0x198441b866903fe)) (q (w 0x1b5c3e787550d42 0x76c75a82088c33 0xc744e441db9526 0x1e8a0edca9303b6) (w 0x12ac1f842099812 0xaac2d887b0863b 0x1acc51a871b0bea 0x1be44818e210dae))))) (q (q (q (q (w 0x1edc3b98c0d078e 0x29ac5a7816e87e3 0x51a0b7c91505f6 0x3c44a044ab810e) (w 0x193c4a947cd919e 0x252407888d69017 0x2a940de8546901f 0x76c00486990a4e)) (q (w 0x24b434e89c2837b 0x34bc1c0845090a3 0x24e434e89d6924b 0x17242e18854938f) (w 0x149c2b480570f7a 0x1fe44058aa48f7b 0x268c17e87f71982 0x19a420089390d3e))) (q (q (w 0x2434c8e07050e 0x1b5c41b866103b6 0x136448447f98ea2 0x149c3048ae51376) (w 0x21563ca876901de 0x1d4417e87f71ed9 0xbf466049bb8cc2 0x19dc5004a358eea)) (q (w 0x28de293860915ca 0x14741e386f90e31 0x1dcc3db83f1181a 0x320c3fc4a938dae) (w 0x76c004869912aa 0x2ae633086d70ea2 0x3cbc1e3859f0f2d 0x1b5c3a886690802)))) (q (q (q (w 0x2ae2560c6611a5a 0x96a3fcc7f90f6e 0x198430d83c70616 0x1a7c4cb4ab98dae) (w 0x273449683f1158b 0x1fdc51a43f1948e 0x1a7c1c789a30f2e 0x172c3db893911c2)) (q (w 0x1fe41f885451572 0x14fc33086690802 0x2452386990a4e 0xfc636b875103b6) (w 0x18e406780570639 0x6342ff85690ace 0x151c2a280310802 0x271c22a800b0b82))) (q (q (w 0x149c1f88c1310a2 0x2b12018c1db0012 0x21543ba892d1376 0x19d413982870f2e) (w 0x10042a285c1106e 0x1b5c3a886610cd2 0xc429380090d32 0x2b04703405783b6)) (q (w 0x1b5c3a8866100ae 0x76c0048699148e 0x1ef44a440578a4e 0xfcc00484d90cee) (w 0x6363a18330819f 0x381c20082870f2d 0x25e40c686690cd6 0x1e8c1cd86d70ea2)))))) (q (q (q (q (q (w 0x304c22a8699019e 0x15a408d8cf515ca 0x2402b88510c12 0xc760ed85270062) (w 0x5d407283190379 0x1e6436b87511fd2 0x18242b4811b1826 0xc4004805710a2)) (q (w 0xfc618e81db0a4e 0xe3c41a869d1189 0x1004552879701ca 0x46c705897907e2) (w 0x15c42886090ad2 0x149c07780310012 0x21d2018c31d03b6 0x179c37b883d0d3a))) (q (q (w 0x147400587190bae 0x1b5c34c8c13138e 0x175c09940578f9e 0x2a4c51a87191b26) (w 0x19a430c840d0a3a 0x14fc02b86610ff2 0x76c0048a470d32 0xc43e786d70ea2)) (q (w 0x20dc1438e0680af 0xaf47d0431d8cc2 0x1a6418e8c130d9a 0xe3e1af86d70ea2) (w 0x304c28e8e890d99 0x186c1c78ab9078e 0x1b5c01887cf00ae 0x291c07786990a4e)))) (q (q (q (w 0x159a018c1db0012 0x15e1d2861d0412 0xe3e34c82098a4e 0x1edc22883c10701) (w 0xf040f28c968783 0xcdc1cd87a28783 0x1a4c34a87430dce 0x2b942b4841f0236)) (q (w 0xd0447043f18c12 0x167c4e687971702 0x212c2938c991a5a 0x19a4200803104ae) (w 0x1a643a886d70cc2 0xf044a981db0012 0xe3c00443c18062 0x26441ad8770871f))) (q (q (w 0x3bc1c783c08c33 0x1b421c7c1db0cc2 0x1f3c42586d70bd6 0x1dbc28e88f48783) (w 0x9442eb85e7083a 0x7ec1c787cf0782 0x14fc33088370cd2 0x3bc1de80090d32)) (q (w 0x1b5c3a8803103b6 0x170411d8794871f 0x46c31e809306fa 0x1a6c4f981b31346) (w 0x15844eb8b6911c2 0x76c004869901de 0xc442586d70ea2 0x17045c5423b871e))))) (q (q (q (q (w 0x8ec1e0c00b06fb 0x2af211dc0ef1702 0x2c5c46a461b8126 0x2c52584690b82) (w 0x149c11d89cd0f6e 0xc442586d70ea2 0xaf459487228477 0x231c0dc86d187a2)) (q (w 0x292c1b985c106be 0x254c05889470f6e 0x2434c80ef0476 0xc436b875103b6) (w 0x1e8c22d80ce8163 0x2b9467a83a516e2 0x3bc00485270c12 0x79c4ff40cf83b6))) (q (q (w 0x15241af8401062e 0x1d440188527037a 0x19dc2b341bd8dae 0xe9430e87a30477) (w 0x2429380cf1386 0x2c41c781db01de 0x3d1c0918d048163 0x70c362882903c6)) (q (w 0x212c40780cf8bd6 0x33a1b9c0e50f9e 0x29e2067c7cf1096 0x296435680931912) (w 0xdcc34d80cf0f9a 0x18d442586d70d32 0x240de80f101ca 0x2c41c7803103b6)))) (q (q (q (w 0x16bc27489e2819f 0x1c6416a87df04a2 0x1a6c4a0851d0d9a 0x2c43e780cf1292) (w 0x1a6436b884b071e 0x76c07783bd0012 0x72401840b18062 0x32e413840318162)) (q (w 0x2472058c755078e 0x33e0f081e51a52 0xcbc3a183010dfd 0x2b9a077c2150702) (w 0x70c6bf41bd883e 0x76e2298a791c72 0x1e32128c7cb1455 0xc7477143738eea))) (q (q (w 0x21d21c7c6a10dae 0x2a0233bc5db0bda 0x21da362c1010a6a 0x17c471946ff8766) (w 0x1ef602185568f2f 0x2b92115c22b062d 0xd8469547cd8a5a 0x1fe61cd8b748fbf)) (q (w 0x2732407c1690c81 0x2592414c7cf0f6e 0x179c657483583d6 0x17b44c248558bae) (w 0xaac13848f58bb6 0x27fe10a8f4a9377 0x28ae33081fb16d5 0x1b9c34a867316bd))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c4fb879d0736 0x2de21f8c60907e2 0x20b234ac3ff07f6 0x20b21b1c36306d6) (w 0xfc21b6c36506da 0xc4a51ac2150d4e 0x1d0c1974a5985ea 0x107c373839b0d2e)) (q (w 0x15a42b688ef13ee 0x1b9c5f7856694f3 0xf42540c7a313ee 0x2a4e1b3831704ea) (w 0x3d3420f86e71485 0xb2c11a4a439d56 0x86c08d8a78954b 0x7401083f89573))) (q (q (w 0x2af620d8417094e 0xfce1f983f50acd 0x23bc64284d91115 0x2af42ab43f58ada) (w 0x15a415289f69117 0x34aa477c3f511de 0xe7e1e883cb073e 0x205a546c4691519)) (q (w 0x1d043fb4ac18bda 0x2b062ed8ac0958b 0x3da1c9c3510725 0x3de00387e11002) (w 0x1f863f2811f1909 0x3dc017c02f0621 0x19046598cee81ef 0x1cbc18848019d26)))) (q (q (q (w 0x2b9608d8f04959f 0x16b2573c041140d 0x1da412945ad8246 0x1a52129c7a116b6) (w 0x145c253801d002e 0x178c32d88031226 0x16b435587cf0b2a 0xd7c0eb821095d3)) (q (w 0xaf41e783d10736 0x1aac57481a7144a 0x2bce3e785e30ea6 0xe3a57bcf011189) (w 0x178c3a9856115e6 0x8444e88a2495e7 0x1d4c355821515d2 0xe3c108c7cf0bc6))) (q (q (w 0x27462f1875311da 0x200c4898517094d 0x27440e784b70cb6 0x16542f1856115e6) (w 0xfe477349d18f9e 0x84512c4a707fa 0x244c28b801d002e 0x16542f1865b1006)) (q (w 0x22c0a64ae98f9e 0x26608b809906b6 0x1e54129835f01ed 0x47408f87690dae) (w 0x3c047828ba516b6 0xc43a983a50c3a 0x3dc2a880be81ef 0x98c05240bf8ea6))))) (q (q (q (q (w 0x22740b084c300f6 0x61c2ab81470a66 0x2c2c3628e450316 0xd7c1b488d50212) (w 0xc5c39e8cc8814b 0x20dc18e81e70f2a 0x1d4c05286d70d42 0x255454b871c814b)) (q (w 0x1bcc33086d70d42 0x2942ed85ed1eda 0x1d4c2b08099017e 0x3492052cae5120a) (w 0x159c66784d9105e 0x187457587a313ee 0x69c1b08367074a 0x19d405281a716ce))) (q (q (w 0x30419f40a5938a 0x25e43c786df017f 0xebc55c833e81ef 0x1f8a129c3d5070e) (w 0x48c44e802511de 0x94c07b811b024e 0x54c4af84b70c3a 0x1d4c0038675014a)) (q (w 0x2964e889cd120a 0x2f4c1658211123d 0x73445388e90ac2 0x2a7457481c3118e) (w 0x2944a9894715d2 0x11c366841c814b 0x20dc33489550bce 0x1d4433086a1071e)))) (q (q (q (w 0x158457280991426 0x2944d989a711fa 0x1d4441b40998062 0x26425b895a81ef) (w 0x26601880a511fa 0x2a7c0e18f0111a1 0x269c4d989430132 0x124204cc031014a)) (q (w 0xf546d542118766 0xf7c1334253875e 0x17ba1adc3af0f16 0x1b5c20886b31cee) (w 0x14cc2aa44918ea6 0x233226cc7530bb6 0x138438f455194ea 0x2336489862e8bdf))) (q (q (w 0x21c63a988710421 0x2bc43c582810bdd 0x18bc37b85d11fc6 0x17be4768773197e) (w 0x1e2e3cc85db12dd 0xee436f85ef1495 0x15843c5862f1fc6 0x35cc31a87530062)) (q (w 0x24c56445ef90e2 0x1e2e17583e68c5f 0xc7636b86a10639 0x1c7a438c72b0acd) (w 0x19c2477c8bf0a1e 0xc343fd45538aa6 0xa0438f430d870e 0x274627087fb8dbe)))))) (q (q (q (q (q (w 0x2af2202c5990809 0x78e71081e30eea 0x309a53ac7751c41 0x9c442b8ea106b6) (w 0x176c1bb89051eda 0xfdc0058cd31dd2 0xd6e36b87531ae6 0x2fe21fbc1cf15d1)) (q (w 0x143c4cb88b5084e 0x1bec38f84f30a0e 0x215e2ed85ed1eda 0x18742b6811b1a19) (w 0x1f4c3598997084e 0x270c1c386d71576 0x270c4288857063a 0xddc18e83af0962))) (q (q (w 0x1b5c49689050ea6 0x1d46f589c290a3 0x1c6c45a84f30d42 0x1e9437381cb0e3e) (w 0xfb41cd869f0c3a 0x303451e876907ce 0x272449688510fc6 0x5923d2c6d7120a)) (q (w 0x5963a9855d01ca 0x142c05784ed0e3d 0x19c4322855c815f 0xebc25882668c8b) (w 0x2744578426786ee 0x38721bbc6f70c2a 0x73457447e38c46 0x10042318075117e)))) (q (q (q (w 0x275c4d1842702ca 0x304c00589531272 0x1cf44758753071e 0xc7a1c7c5e31c42) (w 0x34cc1384851821e 0x154c0fe890510af 0x23ec530873b0e7e 0x1d4c1c18c0d147a)) (q (w 0x38422a9c6d7120a 0x27462f18e210e7a 0x120a13ec3af04f9 0x17b47b64a978a0e) (w 0x2a7e0f18a9d8bb6 0x95c56e8ebb04e1 0x1ad436b873b0eee 0xbac75d83ae9573))) (q (q (w 0x388455c81e29593 0x291255cc5e31096 0x3ce45d54a458b2e 0x3844585839295cb) (w 0x178c52885330b7e 0x27621c9c5950ea6 0x138c7508a031c22 0x165440186510386)) (q (w 0x111c34b45bf8c52 0x194210ec701043a 0x1cf477344478a0a 0x178c3a98e688d2f) (w 0x198c34b47018b26 0x178c3a98df30f22 0x1a5e25383fc8cc7 0x9462c9866304a1))))) (q (q (q (q (w 0x2c2331c1cf096d 0xb641d740b19a92 0x2c06591838095e7 0x24b235fc1cf0d7d) (w 0x12da581c3bd0bde 0x1c9c5d24b058396 0x190a588c92713d6 0xf3a58bc4f90b9a)) (q (w 0x27ac4844b1b857e 0x2a9258fc52d0ed6 0x165c23b4aa580ea 0x2c6e1d18b1a88ef) (w 0x2c0e4908b031271 0x2cbe1338427104d 0x104455e8699124e 0x19143e9892f0802))) (q (q (w 0x1dd41c38383063a 0x3884530873b0e7a 0x2cde47286d70ea6 0x2cdc59cc5c11709) (w 0x1e5c4628b030c12 0x268a581c6d71242 0x10042088abd165e 0xc7432289d7138e)) (q (w 0x1cf43ba83870706 0x3884530891d0e76 0x1d4c018896f0016 0x170471549c78dae) (w 0x6b44704b2f938e 0x271c2f885ef166f 0x75c13345ef965e 0x13cc2878c1684cf)))) (q (q (q (w 0x3002133c79704ce 0x25844ac8bcb1a42 0xc742088abd04ce 0x2aec3a9830702ca) (w 0x29843ba873d0dae 0x38843b487a10736 0x209a133c5ef0c12 0x100438f89411902)) (q (w 0x1f4c32284b10d66 0xe0c1c3831d11d2 0x1cec53086d70ea6 0x191671087770e7a) (w 0x157438f850f1579 0x6dc454810f05b6 0x1acc66c88a88a1f 0x13cc38f871905b6))) (q (q (w 0x2c4499850f0c82 0x99c32288ed1276 0x1da43ba879d0dce 0x1d4c7108a610e7a) (w 0x99e2f786090dae 0x143e0d38c27075d 0x17c428781ad1185 0x230c0db88a28a1f)) (q (w 0x28f400f80150036 0x1e74373871f05de 0x1b5c2878c0d0ed2 0x2322287c5f10c12) (w 0x17c42878645835a 0x143e31e863909e6 0x17bc30482670b82 0xe1c1c18e0684cf))))))) (q (q (q (q (q (q (w 0x1b5c7108a610e76 0x1704304850e8f2f 0x99c34c85ab0f2e 0x99e3a98b030bde) (w 0xe6c08d82031565 0x249c3d08c011796 0x158450f8b7d125e 0x2b3a287cc130ed2)) (q (w 0x2da45e589eb044e 0x275c4d1842708c6 0x304c2878f070ac2 0xc740b284010822) (w 0x2c3a98031060e 0x29841af8e210e7a 0x305418c855c82cb 0xb2c47742278ea6))) (q (q (w 0x2af437d83d1057a 0x2c44ef81b9044e 0x1b5c50f8953123a 0x38843ba873d0016) (w 0x3882113ca6106be 0xc40b2822710de 0x27320b2c26706fa 0x1d742a987a506b6)) (q (w 0xddc54e422782ca 0x1b5c3a9800b1496 0x9c2133c165120a 0x2e944af431985b6) (w 0x59413389cd044e 0x3ca21adce210ed2 0x17c446a895f0356 0x99c4e6822706b6)))) (q (q (q (w 0x21bc606435b82ca 0x257c13389cd06b6 0x11c20b2c165044e 0xffc05442279266) (w 0x7400b8abd0042 0xfaa054c5ed0bb6 0x30416b82678396 0xebc1c383891686)) (q (w 0x10442cb855486b7 0x11c610f832e86fb 0x1402287cd5911d1 0x5a4436885d163e) (w 0xf2c3208e931f86 0x18241e882c50596 0x32cc0b4885c8a03 0xb147e186411d26))) (q (q (w 0x5a630483d10796 0x9922a9c1ab18ed 0x4743f04265821e 0x3bec2e945ab990a) (w 0x5b40b583168ba7 0x1bee67a89e08bdf 0xdac58d8cb31a75 0x6e43048169101e)) (q (w 0x6e41b4850082d3 0x1e5e304880e86d7 0x5943d2c7d11241 0x1f440b247d38c6a) (w 0xbc45047e18c6a 0x1cbc297836d0fca 0x27ac600820500aa 0x25543af402f9796))))) (q (q (q (q (w 0x1b5c3508661063a 0x3e645aa855486db 0x256451c84110d66 0x24ec1b68961005e) (w 0x258c67987530062 0x59467c86090fa2 0x46c19a402f8c6a 0x80c4fb856d0736)) (q (w 0x14be5e589eb084e 0x209e67c875f8c12 0x7fc0f78d2d078d 0x25843508661106e) (w 0xbc6ef8959104e 0x1d4c659886110ba 0x23b467986d70fa6 0x170440787d112c6))) (q (q (w 0x182432084f30c7a 0xbe31a816519f2 0x7be4ac8a390921 0x1c747b282db0e0d) (w 0x22a44b086a1106e 0x1b9c0f784fd13d6 0x3bfc084852d0c26 0x1d4c018802f1192)) (q (w 0x258c4768cf30dae 0x18f42e0880f0fa2 0x33e4304864109e6 0x1bb2017c63502ca) (w 0x27dc0f7c79d054a 0x4242ab42db8e4e 0xbc3058e928ddb 0x256475c8960805f)))) (q (q (q (w 0x1a7c3a987d10dae 0xbc34c886d8d3a 0xbe31a81650fa6 0x108442e888f05b5) (w 0x24ec0878827193a 0x5b40b585cd0626 0x258c00386390b82 0x5ae296872f19f2)) (q (w 0x2174447882705b5 0x14b40b584f909ea 0x5ae67c8963000e 0x1bc49d810f0289) (w 0x69c31c84670bde 0x8c410183f082db 0x79c200816d08ba 0x1a8433088370cd2))) (q (q (w 0x27ac2b489610236 0x5ae67c816b0ace 0x1cc213856307e9 0x1e741528467193a) (w 0x157420089f70e4e 0x654600416d8a4a 0x13e442e888f05b6 0x15742008f7302da)) (q (w 0x1c292852d13ee 0xdb4385868e82db 0x19843508cf9149a 0x159c4f5841f12c2) (w 0x23242f8810902da 0x1d4c67c86d702d6 0x1f4c017863502ca 0x5ae30587e112c6)))))) (q (q (q (q (q (w 0x24ec46485ef1709 0x12440f3810f0212 0x256451c84111fd2 0xc467c86090fa2) (w 0x5ac017863502ca 0x165c2f886ec805f 0x5ae4d188e10822 0x24820b6c7410ce1)) (q (w 0xbc34c87e110da 0x1bba017c63502ca 0x2f2c395867f040a 0x1e8a0cac9eb084e) (w 0x2c441d28bd31f1e 0x79c41b42a59272 0x65403989d712ca 0x16ac00082a502d2))) (q (q (w 0x21744308823111e 0x13d400586fb0dae 0x2e2c5b885c10b8a 0x65658b80070c16) (w 0x109c395891b0ad9 0x1d4c0ca42a593d6 0x171431e4195805e 0x1edc4d142db8c02)) (q (w 0x182c4cd8e9302d2 0x18d40b28195124e 0x2d520b4c02f000e 0x3e641be8ddf0d66) (w 0x656208863d0b82 0x1d4c0b483f58c16 0x18d43db816482d3 0x62c04e824688bb)))) (q (q (q (w 0xc7408481bf0d42 0x238448e88bf13ae 0x1b5c3a98ba51bfa 0x3bfc29685a713d6) (w 0x1c01884fd09ea 0x170437d8e9302d2 0x91e320802f0c7a 0x19e411783090e61)) (q (w 0x14044cc83bf0cfa 0x3ad42b3894106da 0x14b42d38aa70c26 0x5ac46787971dfe) (w 0x17042798247124e 0x18f43208e930df6 0x5a400387530062 0xfd4305802f08ba))) (q (q (w 0x10447cb41698ea6 0xbc0d98168848f 0xc7c4c8856482d3 0x2bdc48f8a5b05f6) (w 0x1984334841b0062 0x1a643a984551826 0x24e436b8169148e 0xbc31a81650f6e)) (q (w 0xc240ca89268613 0xbc3a988c50372 0x106c4c88c388613 0xdac3348a5d1282) (w 0x304c4cd89a30cc2 0x1a7c0038699077a 0x6563a9819486d7 0xc40ca836b119d))))) (q (q (q (q (w 0x1edc523802f0ea6 0x1a7c36b863502ca 0x233a0cac1690612 0x6540dc88d71d72) (w 0x1d4c184869d0d3e 0x1b5c0b48699005e 0xc744378e40832b 0x24e436b87531d6a)) (q (w 0x18d40b287b7005e 0x17c408482471826 0x2422184c169032a 0x381c72082730ed2) (w 0x1d4c3cb8eb5063a 0x19d436b8699005e 0x4241238c130cc2 0xc2434f816b0be2))) (q (q (w 0x18d40b287b702d2 0xbc0d9819502c6 0xea43d1402f8c16 0x65615b83ae82d3) (w 0x69c1ad8e9b1685 0x20744398f5c8613 0xd6e4f582a50a5a 0xdae51a852f12c1)) (q (w 0x2bb45538ccf1e65 0xdb667a83a7074a 0x38b47df810d1125 0x256451c80931db6) (w 0x155c4c8814a8753 0x22bc56c88ce87eb 0x14063e88e8488bb 0x14be4b78a4312c1)))) (q (q (q (w 0xf2c18b82990599 0xb361b48c7701da 0x16aa2aec7711291 0xa94297855d059a) (w 0x124c43088251066 0x1714280800b0df6 0x13cc27a84fd0b82 0x1584320863d1d26)) (q (w 0x115400382230062 0x212c0e486d70d6a 0xc263e88308859b 0xb3601781ad0599) (w 0x275a1b5c36b12dd 0x2c7438e4117822e 0x184c48486e706ce 0x15a408d836b022e))) (q (q (w 0x1bec2e9852d0b4e 0x1704280855d0016 0x3a4c27984f506b6 0xc42b086410c7a) (w 0x1ad422a80070446 0x45e42581c90dae 0x1f441758acb0611 0x23242f8836a8393)) (q (w 0x45c42580310392 0x45c0d9802f059a 0x3b4208bc2cd005e 0x14044ac8a390822) (w 0x12120e4c6b50dae 0x165c166c0930d76 0x233c27983098822 0xd6e2e085f10c72)))))))) (q (q (q (q (q (q (w 0x145426c850914f9 0x227c20885970612 0xc40e4436b919e 0x3eb453d41c989e6) (w 0x3f452e888306d2 0x2c4d14515821a 0xc2431e85c11e02 0x25f44a0864109e6)) (q (w 0xc240e480310a2a 0xbc08b864109e6 0x5ac407836c8a2b 0x3a4c32080070016) (w 0x14540b5c63d0b82 0x45c01786410392 0x22bc04d87fc8393 0xe24123845d0316))) (q (q (w 0xd6c0d8836b0212 0x69c01883a9035a 0xbc08b81c90366 0x250452e897c822f) (w 0x45e30581168393 0x1b4205ec0bd0c79 0x2c60685c106be 0x1edc123c7730dae)) (q (w 0x745628a4486b7 0x136424084df08a6 0x1d4c2cb80930612 0x17b429143098822) (w 0x2c1438d84e303c6 0x1b5c17587d10a02 0x1a6c4ac436b9096 0xc241b5836d92c2)))) (q (q (q (w 0x1a6401786350ac2 0x8ec30943a9822e 0x1864334423b8a5a 0x1b5c3308a2b1096) (w 0x1d4c2b083a908bb 0xea608b8699005e 0xddc054828713b1 0x2c52585f1119a)) (q (w 0x212c36b87530f6e 0x275c34d89a28153 0x1406780894889b3 0x333c67b823b1e69) (w 0x7244cd836907a2 0x6e43cb85010d36 0x72626c8609000e 0x3a4c22d87cd1dfd))) (q (q (w 0x18243cb863d0c82 0xc434d89cf0366 0x8ee00383a9022e 0x72411d81b302d5) (w 0x2a426c86090062 0x18d401783a9077a 0x22120b5c1170ac2 0x1d4c39a879501ca)) (q (w 0xc240b541c98e76 0xbc08b86990ac2 0x2b74106824482d7 0x7e414d837b078e) (w 0x1a64017884b02d6 0x1d4c2b0845d022e 0xbe08b8699005e 0x2e9430e872713d5))))) (q (q (q (q (w 0x20a40b5c997022f 0x8ee017816502a6 0xc5c0728a310921 0x7242f888d506d2) (w 0x1acc7f4866903ce 0x1b5c11d84550822 0x54c3a98031128e 0x260a0e4c02f02ca)) (q (w 0x5940e4823b0822 0x2d2a0e4c02f1386 0x157c7c587770262 0x3b8c7a9800b1576) (w 0x16545748aa10dae 0xbc3e785e307ee 0x157a1d4c1c90477 0x16547768d970cce))) (q (q (w 0xbec3e785e3021e 0xe3a1d4c1c90752 0x1f3c2f18f5310de 0x1f3c4e883a90392) (w 0x4345aa41c98392 0xea61b48f1e871f 0x3b8c0f18ac912dd 0x212c36b86b50bc6)) (q (w 0x2a7c5648cd283c7 0x1d4c0f1895f139a 0x212c41486d70d6a 0x158405489cc83c7) (w 0xc40f183bd060e 0x2a601788291572 0x365a0f1c6bb0611 0x16542df8393157a)))) (q (q (q (w 0x178c3a98a510f72 0x2892184cee90dca 0xe4c07e810d003a 0x1ee42ca83090b7e) (w 0x1b8c2f1875314a2 0x722184cee90dca 0x1ad41b540a98152 0xbc2b0895f03c6)) (q (w 0x54c55c436b8392 0xdae01781c906d6 0xbc2b081e302d5 0x2a61b580a90392) (w 0x2a40b5c7cf1571 0x43c52740a98392 0xbc0e480a9128e 0x2a054c1c902d6))) (q (q (w 0x5ac4e141e38be2 0x2a605481c9005e 0x2920b5c3a30791 0xbc0b280a90f6e) (w 0x21446e8831a8393 0xc8a1b5c3830ea6 0xff21c9c7950cce 0x1d1c5bf8c45024e)) (q (w 0x29ac17d8783078e 0x2414330875304ca 0xbc05481650392 0x241407780a482cb) (w 0x19843538257005e 0x20444e40ef8152 0x28ac0778a8505a2 0x2a401781650d4e)))))) (q (q (q (w 0x2dc333879481df 0x224c65f821d078e 0x14cc47684170836 0x365c39e87450a6a) (w 0x16540878e1106d6 0xc1c2f186610ea6 0x2de05480ef0476 0x2a401783090149)) (q (w 0xfe410e83c6805f 0x106c55e8393140a 0x1cf43a285350a66 0x16540878e111b2e) (w 0xbc2f186610ea6 0x3bc05480b7077a 0x2963e48818805f 0xf6c16982b30485))) (q (q (w 0x6fc00a809b03ee 0x4ac46040a9811e 0x1a3c5908270816f 0x1cec3bc877b1a5a) (w 0x1f1437884b50f5a 0x59635080ef8766 0x3ef20e4c32b0669 0x8444b1421d8116)) (q (w 0x3612108c9e1121e 0x5c43f423b8ee6 0x1cdc2e885e7003a 0x243c7bb8c49179e) (w 0xee43138ca30ee6 0x308c3dc8ca309d2 0x19fa12bcc290c4e 0x2658d3a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(4,66527433515093),(5,17114833116),(6,9445746396616023679136),(7,134156258173124),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(21,9445746381769663594653),(22,999898081778991156),(23,139102516093015),(24,16979255381),(39,31435871780652443064893447),(43,70126220951293886559043649),(51,118758464290951),(59,3837341644433029382212),(60,1153027618821652637),(76,9372085527155850346583),(81,544759511306622050728527675525),(82,141304223694912),(84,815244451823886469),(85,292758717542432797),(87,633901773380081959710890524832),(88,9445872497403442348194),(89,123708011462813),(90,1153061155536617500),(91,127008023134409),(92,761165517469425716),(93,70126220951341722898841734),(94,1148556999710720032),(95,1040437628338716822),(96,106115691282594),(103,127558852305022),(104,633902378470293668717433421986),(105,9371648620262064889941),(106,42539961376464455385942970261061509289),(116,123708548317319),(119,1148545463832027298),(122,17248821312),(123,139104060498084),(127,6678478045741919027240),(136,1153045214564786336),(137,8117540287063193264261),(138,631406548348322821275156496520),(139,572013783363952705),(153,1076487319165960318),(168,1157564204535513140),(169,141304223498304),(170,68010047270111171421732997),(171,98967322140813),(178,140203236270242),(179,9335065932172624306196),(180,69826371108911),(181,571992890830880815),(182,1099008065612054692),(183,9408956504452025712760),(184,139103322054813),(185,138548599734404),(186,1144048457918627988),(196,12953493667),(198,15235268758),(199,36875705900513246224834593),(201,83019436843093),(202,9334921801041160978575),(205,140204712902849),(206,9445602257236074447005),(207,16912670852),(210,10884056434532395089986),(222,109407917236306),(226,7121298999746992775313),(228,8486430125394151063702),(234,1135013219036807220),(235,1556643),(236,1153045214564909201),(237,38219868950879570455376065424608534678),(238,8302007727800892760212),(241,140204712829085),(246,1315075283132653572),(247,110621398517228527652814911),(256,810742502202318980),(260,70126220951293886559068225),(261,1324114368627269638),(263,8301940144665397461127),(264,1139544854599917632),(267,8560329705974398263431),(270,972894630990495877),(272,1035923583082487942),(275,1139514613868953628),(276,1013396237888684168),(277,2213848006566183337993),(285,17114833084),(286,4058752127208505663561),(291,77380661434352114636169248),(296,9445872513349314060476),(297,76471679385107148007719047),(298,238715522013962260),(299,77078356066362584764432491),(300,954875284611965093),(301,1044962122311000230),(302,1769972931565568044),(304,9335065932173967360145),(306,4464607518428148318249),(307,1153027620231053457),(309,968384432145957014),(311,1139544861311574212),(312,102266259734690),(317,1153061709118496958),(318,77380587606836832525205666),(322,633902378470266619079974944941),(330,1139514620446482479),(333,12617949353),(335,17114652838),(336,1153061709118423233),(338,88859885128365020432375848),(339,3837314620635906121735),(345,53199193175658590463164552),(352,76473118397796776538341508),(353,4362461201),(358,972891882211803305),(359,138548398243892),(365,436899197472735261),(366,995412079304810628),(369,9445602263832338890897),(380,1139518469944688692),(382,127008761307337),(389,1153051262549614759),(390,1148557006153949346),(396,837766849014022289),(397,103366241058964),(398,9335151506612389576872),(402,77380587377131808972079252),(404,1724207860239934781926770663899142),(405,1035941177416278183),(413,138549807693961),(414,77379554463061318557016224),(415,127006345101462),(416,1139514621251829917),(417,851279847053607069),(418,869298643609600157),(419,9445602257235269124253),(420,1013416031178473632),(428,1099002567986733211),(429,9408979015847454973984),(433,14905446628856040898589),(438,8486403099393105141824),(441,9445872510601273245915),(442,73753035303672658330419332),(443,9445881522746383900834),(444,105015844151461),(446,1098999269653364937),(448,140200551743650),(454,262470492295739760873408970758),(455,70125556800991177997615253),(458,1135012671898681519),(463,122106193731489567527477280),(467,8523595835),(468,35738289086493),(469,1153027620096721056),(471,1139516821281816738),(480,1148556999710662721),(483,1139514621721690274),(486,9445881522748867059900),(493,815247201072857245),(496,2398315442904628437009),(503,80273342496835),(504,8560329672983143260247),(505,6308945987),(506,66498890031600238140129412),(507,139103322153153),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(514,139104932765865),(515,1459208065542299652),(516,1459212463857246212),(517,7969952819276588228756),(526,954875284611965060),(532,9445881522745175875746),(534,9372022476213258363054),(536,73753035303672658330419349),(537,1013431426018943123),(538,12027736550504854511622),(547,77379554490089514531938505),(549,1035945575865450695),(550,963883583378350214),(551,1035941177416278150),(552,140204712976574),(553,1035945575865442438),(555,2576121063724932449364843182899244),(556,1148517422325842070),(564,1148557005885292701),(565,1148515773058400406),(566,972894630453682326),(568,127006345150599),(569,1062960026334036105),(570,1148557008100040866),(571,8560248631284561657991),(574,13758963876),(579,1148548759816642722),(580,77380587633839737786450082),(581,1148539963723579554),(582,631417429234200762587020525716),(583,9408956494009484279928),(585,15053020595190753755202),(587,923326993851793540),(589,124259109773476),(590,932334193106534532),(592,414377899861377029),(593,986377388634980484),(594,436884902143926289),(595,119860593524899),(597,7969714098256210960517),(598,8560329705972452130978),(600,106115355779234),(601,40546017948455235769150623125876261015),(602,1148544911525945506),(603,139101174251680),(619,140204712665248),(620,9371981927318366920809),(621,1153027618351874205),(622,88519209394236),(639,65894390187793823386845316),(647,134153036390452),(648,1013429776953188485),(670,972865490509766791),(672,9482599337520234938504),(677,140204713124056),(679,140204712927439),(680,77380661434358720699572386),(681,35737685065757),(683,990910679573102740),(687,77380587570808037050065044),(693,8265145769249046364316),(696,977399329995505830),(697,8486470663838111170694),(719,9335183032362355490978),(724,123709488177287),(725,14647138180724012105732),(726,15503532179),(727,9335065932723052249140),(743,574473699433001609407595872390),(745,262471399174598936929398964252),(763,1135030266232471708),(766,436900845800652817),(769,122408425186410819356295234),(778,9445881522748464136354),(781,1044945626079764644),(791,110513871986854),(802,864776896872185889),(806,9482639885313399488648),(807,9371648620261259255829),(815,120960709206217),(817,139103321989282),(822,129757942939812),(825,1071984270166614182),(827,9335047913926496157736),(829,9445872486958887305378),(835,9445795942258902958247),(842,70126220694607953212260484),(843,65894242622850078675615876),(854,129755862343813),(855,3136216737647807332357),(859,2040009),(862,1139547609151111356),(863,1153045213155434665),(865,436895897461628957),(866,1139529467276009619),(868,896314193254432900),(870,139103322054832),(871,1148557008301703358),(873,1139540463667921060),(874,17614238560735380151424584671998345233),(887,1648386740299874350),(893,17046528094),(895,1153061709319626945),(896,9445872513349314060436),(897,1144045712428351662),(899,626471413061253001856599474333),(905,1153052360450637997),(907,572024229798355023),(932,1153060609606656157),(934,17181909205),(943,4685941425714831745097),(944,1139538264174731440),(947,9445881498007372169389),(951,981897982156251301),(952,1040449175089914018),(959,1144052860663316666),(960,119989023840511190087385094),(965,1153027620231151785),(969,1153060608667254972),(973,972895731106242695),(978,1157564203729944616),(986,16980582632),(990,8117540287062857785477),(992,141295700869184),(1004,761196308493156485),(1007,122105418783588687511167017),(1009,9445881521098727366875),(1010,1787965337157812228),(1011,1121526065158439108),(1012,1751958533056086060),(1013,1823994134176776196),(1014,1842008532686258180),(1015,7748447747163028619411),(1016,9445746396616225038496),(1017,9445795942808457650352),(1018,2040023),(1019,9335151507164628623561),(1020,10066845747),(1021,9445872507300859060397),(1022,109961297297480),(1023,9335183004320849477782),(1024,8032148671856153285989410246230045),(1025,9445746396616225054880),(1026,14295834771),(1027,3252503),(1028,9335047910077265846336),(1029,9371756723147742289941),(1030,3318043),(1032,103912372445249),(1033,106113677393948),(1034,10810269458237556883522),(1035,981897982156111924),(1037,1148544913740734662),(1039,3252519),(1040,9335169517714511872120),(1044,141304223744096),(1045,1783483730447679532),(1046,1819512527466643500),(1047,1842030525603495980),(1048,2150158270771006118239079124811820),(1049,3350833),(1050,727940178934488086356751859717),(1051,134156258173092),(1052,138553096519884),(1054,1035947774888738918),(1055,77380624464302782478155950),(1056,3350845),(1057,32039854985043498058162180),(1058,77380661164108104280064160),(1059,123708548612265),(1060,3252549),(1062,3837359656632179826705),(1063,1099005867595243689),(1065,134155586609321),(1066,9335065932723455115348),(1067,77378373745327715407724706),(1068,1044962122311188615),(1070,14942340130748496445506),(1071,120960709206197),(1072,14610298737421724516418),(1073,127008023060627),(1074,123709353959560),(1075,7121168344774156394517),(1076,13154754729),(1080,54432134520902),(1082,981897982156013608),(1083,1153061709319626942),(1084,1139547607807819828),(1085,127008694149255),(1086,9445872504003532390573),(1087,80273342496875),(1088,756685010740740136),(1089,900800198816596040),(1091,9445872484203396243476),(1092,274854729019115366590001463342),(1093,8117549295912521154708),(1094,954843394345042004),(1097,864771401797632064),(1098,138548264091780),(1099,1143994578694602878),(1100,963850593599782998),(1101,77379738826909367880007848),(1102,1008886589873487968),(1104,2150098844208105591414070947512326),(1105,657604719426961424),(1109,32040297616812779986280454),(1110,1153060604975915181),(1116,8228243265655498244148),(1125,53330676514864),(1132,1148557009107083426),(1133,5192923327529889717900547305373858),(1137,1148541614803321039),(1139,12148121757),(1141,1013430876733325513),(1144,810728206269186100),(1145,851279296895164548),(1146,9335169515514951745656),(1147,9445872495206566863053),(1149,140754468438203),(1151,15101141125),(1153,140204712566941),(1155,118211795869897),(1157,972895727750660231),(1158,1139534415213011092),(1160,9445804952208077619345),(1161,140754468692181),(1163,9408969986663605567636),(1165,88859885128367218314510359),(1170,1148557008704020642),(1183,54429382639636),(1190,17114652870),(1194,73753182904654541010378920),(1195,105563250786368),(1209,1134992872366907445),(1210,12148048020),(1211,2150098844208105591415719610859524),(1212,137998776655966),(1213,2150098844208105591415721020260358),(1214,12148088980),(1215,972894631460675720),(1216,8302030241949530955840),(1218,1117012568181407864),(1220,1116972980930379896),(1222,1013428676904157317),(1223,9335065932723052347456),(1224,108312768209028),(1230,9372062948129247862844),(1238,14905446628856040955950),(1245,860289795288826018),(1260,7084410015749225414812),(1261,1148544912062988454),(1265,123708548628649),(1269,463922444504809545),(1270,1044959371854258309),(1271,5132068674705623946038599567777845),(1272,12752167062),(1273,51682885672982),(1274,123705862881296),(1275,69825297276990),(1276,108313439240333),(1277,1098984424098644125),(1278,9408812373322977894598),(1279,70126220951341722898866310),(1280,69826371108929),(1281,1153061708313116883),(1282,134152566628500),(1283,66498963579883003948712076),(1284,292763115857453076),(1285,8117414157133615865989),(1286,16712007893),(1287,1013428127551529110),(1288,15906275380),(1289,15906537556),(1290,122608030015634),(1291,119305065365576),(1292,3837251556495415623687),(1293,1040455223679312073),(1294,990910679573217461),(1296,103908211408928),(1297,554003234286264358),(1299,977373484559269928),(1300,77078356129417375983075356),(1301,1044962121438535813),(1302,77077323035185857238147232),(1303,9408852905719019782279),(1305,119303454769224),(1307,38387269052944049075036225),(1309,9003074081740625051817),(1310,9445872482560505159842),(1311,16980582625),(1312,1139534415213011125),(1316,14899929301),(1317,9445881522748867313852),(1321,81919253839900),(1322,77076068471913219095765140),(1323,1153045214430568608),(1324,32989308690452),(1326,900801844728102964),(1327,16712114228),(1328,140754468700348),(1329,1153060608666992819),(1330,139104663568468),(1331,1143996227424780340),(1332,262470492037476332793191841836),(1333,1482885),(1334,140202833797265),(1335,118211795378312),(1336,1098995419684708499),(1337,7933005284632488460420),(1338,140754468700379),(1339,11946606655),(1340,8523143429417253658646),(1343,127554691555400),(1344,69823804758733514997424190),(1345,134153036538004),(1346,12148088979),(1347,2150158270771006118245676999884844),(1348,1153060607593439420),(1349,1153060607593390268),(1350,9445881522746249461917),(1351,119305065381960),(1352,32039670540121858879045636),(1353,292763115857379348),(1354,6161680951611394547785),(1355,8560262141533687955592),(1356,98409847750676),(1357,1008892638194090080),(1360,88521222914112),(1361,77380587633871624093409445),(1362,3837251565841264443409),(1363,69825498669118),(1364,1139541563179540688),(1365,14161330326),(1366,1139534415481462938),(1367,9445777914665784180911),(1368,77380587521269540660576461),(1370,46733808001044),(1371,1144045712428294318),(1373,1153060608667254963),(1374,119861063303365),(1375,77075367441591369749684309),(1376,9335047913926496256052),(1377,1335446),(1379,1139538264241840292),(1381,1153060605781213341),(1382,9003029042996780351666),(1384,972888031169265809),(1385,1099005867595538637),(1386,9335151498367663227085),(1387,140203236450505),(1389,972865490979455109),(1390,102266461036706),(1391,9003029041896664555698),(1392,8560262140434176311432),(1393,45633759518740),(1394,5192928265382676990855906528378902),(1395,544759511011474145549174849669),(1396,139103322153120),(1397,69823350833184),(1398,69825498456112),(1399,2251609936497483573855380341899308),(1400,1153061709319880926),(1401,1139516821281841314),(1402,2150190453584585897409895756611588),(1404,99517144940679),(1405,136901345706132),(1406,572010484829167686),(1407,69825498578976),(1408,77380661366798127675728034),(1410,139101174251665),(1411,292763115253374996),(1412,13825794191),(1413,1139529467276443805),(1414,53330676531248),(1415,436900846605959197),(1417,9298172415985243570248),(1418,53332622876701),(1419,436891499951816733),(1420,436895898602479645),(1421,571992889958408224),(1425,1153052362061512877),(1426,1134986275297042473),(1427,1148555905367113890),(1428,114905475416096),(1429,414377898519330836),(1430,1153027620096827559),(1432,17181909173),(1433,69825498677280),(1434,9003029041897000100018),(1435,1144000075715584033),(1436,121502545199133),(1437,134153036538020),(1438,2398355985747239239697),(1439,105011884277870),(1440,134153036538029),(1441,85771571437601),(1442,17249017982),(1444,382843355278901268),(1447,1098977826827509908),(1449,9335178535359059820717),(1451,108307600261140),(1452,140200685912214),(1453,69825297104947),(1454,9297861628023502684180),(1456,14429962406),(1457,1153061709319880894),(1458,9445804950007846592688),(1459,69823350931488),(1460,139652338819167),(1461,1044959372659425413),(1462,9408879921819226218658),(1463,62870636653085369849487502),(1464,53332153073729),(1465,69826370871355),(1467,7674624745369370738828),(1471,1126034062429560979),(1473,382841706011574301),(1475,7674566190327676371077),(1477,53332488675393),(1478,972894631594852533),(1479,9298023808193998979227),(1482,292766963879641105),(1483,136904768684213),(1484,623995531359238162279860240532),(1485,99517748904069),(1486,90713736257556),(1487,1099005867595505828),(1488,68010194893611054185111712),(1489,69827176415297),(1491,1153052362061488304),(1492,136904768676053),(1493,4058752127208035762198),(1495,139650863194285),(1496,123314344747336099095494722),(1497,1153052362061652173),(1498,1013430327178879174),(1499,118761685827731),(1501,1148555359034204353),(1503,869298644079460514),(1505,69825498677328),(1506,13356122247),(1507,66497856833789775383339156),(1508,314470321470415540720478142508),(1510,130857454854319),(1511,999919528296767638),(1512,8486452625797618516102),(1513,69823350833181),(1514,9002983985007522218117),(1517,77379554481080115515695264),(1518,77380587521266241387438240),(1519,3394583760616297144391),(1520,9445746397715736682656),(1521,1761443),(1522,9445746394417134690464),(1523,77379554476576516559077533),(1524,1035932379846680744),(1525,972888031169323141),(1526,73753072152125359902728340),(1528,139654889914463),(1529,70428452361209934345814166),(1530,118757994446981),(1535,127006345150639),(1536,463922444504735766),(1541,1035937873579024425),(1542,140754468946108),(1543,810745250981388420),(1544,1013428124396994696),(1545,1035937876733272169),(1549,134705677934742),(1551,118211795779765),(1553,1148557009174143198),(1554,1067447680156934276),(1556,9408852906269715513494),(1557,15503769766),(1558,3837283095438514528273),(1560,972875386785546375),(1561,127005539614855),(1562,139654889398357),(1563,1130537662727880868),(1564,9372044973318794821780),(1565,633902378359342952010025812102),(1567,9298023808193663434908),(1568,16040476847),(1570,12148138134),(1572,9408852906269715611798),(1578,1098994319703179412),(1579,140200686035094),(1583,2097401),(1588,1135011022027219100),(1589,117110136447123),(1590,130857454854342),(1591,73752444949314401467441285),(1592,9445881505702812680354),(1597,959359089606967336),(1599,571992890360987677),(1602,119989355976491107170304004),(1604,70125667436400930337128580),(1605,118209446748295),(1607,9445746397716005191887),(1610,8523409190730717511876),(1613,9445881489758954578080),(1615,968389381894357087),(1616,382843355748802580),(1617,1153061709319749822),(1618,869298093987987519),(1619,1130522268155822230),(1620,53332421550112),(1621,1153061709117513823),(1622,1153060606586691772),(1623,981901280825409620),(1625,572010485097168925),(1626,572010485097603104),(1627,77078171589914098054824056),(1629,122604070322238),(1630,65289669037080275546341511),(1631,981897982156210240),(1632,1144034165945630846),(1634,995412079304810661),(1635,1135017616814973060),(1637,69827176046639),(1639,69825296998447),(1640,91883048187080092137390096),(1641,9408979022453853921468),(1643,140204713033950),(1645,140204712902846),(1647,138552894742660),(1649,14942227534160608165904),(1651,106115557138460),(1653,9445881511203122577584),(1659,69825297129531),(1660,17248010304),(1661,16443154516),(1662,8781695141208057897161),(1663,1148544913740849353),(1666,108312969494662),(1667,3837359656632179630088),(1668,9298118379386046660742),(1669,106115557138606),(1670,106114818867350),(1671,468430992672694351),(1672,69823657410009289765077124),(1674,5111771402567281864138860839272596),(1676,9445881522748866920621),(1678,1148557009576755388),(1679,1148557007965880501),(1685,14905446628855839596585),(1686,127558852821167),(1687,140204712566957),(1688,981902380337037398),(1690,972894630990749843),(1691,972895731106521223),(1693,21103644601263457654040081686669410348),(1694,9335169515514481582200),(1697,9408979022453182972082),(1698,8523368657784785150088),(1699,1117012568382709880),(1701,139654888955999),(1702,9445872513900344737965),(1704,54432000286740),(1705,121502545199136),(1709,1130537659036631188),(1710,8523368657784918950023),(1711,1153027620096704657),(1712,7674633752568625479820),(1713,8523395679932774949014),(1714,8560262138234951311495),(1715,8560262142083443769477),(1716,1144052860663341242),(1717,999917878962102407),(1718,127554691563655),(1719,66498484090639526938181777),(1720,1153061709118161071),(1721,1153061709319676109),(1722,3837359659931050475552),(1723,1144032512986611838),(1724,53331683303456),(1726,1148538315999994054),(1727,954862087519248519),(1729,463918595878494230),(1731,436900846606229533),(1733,9187451443338951557268),(1741,118761685516436),(1743,4665489063924366846435385509331092),(1744,569520428118590078569229238409),(1745,127557107744932),(1746,1153049061915992240),(1747,118759202390151),(1748,122060287959250),(1750,1153060607593250989),(1751,131404995559591),(1754,972877036052947077),(1755,16980582616),(1756,118761685827750),(1757,7785431311700773118084),(1760,1035950523265114246),(1761,69521204589670402100478086),(1762,972895729160028307),(1763,118757994430599),(1765,9334921799940239065116),(1766,959370086871089300),(1767,1099005867595309229),(1770,2089209),(1771,720662262109577349),(1772,117110136520837),(1773,14295670917),(1774,972895731307823254),(1775,120960574890165),(1777,1153052362329686097),(1778,1035932379846656168),(1779,1148557007496159389),(1780,2072825),(1782,1013427027099844741),(1786,9445795942809799827632),(1788,8818336396986193051784),(1789,972895731307823239),(1790,1144053405720756252),(1791,1126034062765080754),(1792,9003002018649834406021),(1793,1022430378534166662),(1795,73753182904654541010337960),(1796,1004356048922083357),(1798,53332488675357),(1799,990910679573217428),(1800,1013430876733325493),(1802,117110136447109),(1803,972888031169265799),(1805,9408884439714182586569),(1806,1153061709118496990),(1808,140754468946140),(1810,1153061707440578750),(1811,2040033),(1812,972891882211819653),(1815,1067452079008948356),(1816,69825498677277),(1819,968384432145875092),(1826,66498889919009148548333701),(1827,77379554490087314904318097),(1828,972895731106570390),(1829,1013428676367401108),(1830,628941248031101359237451366550),(1831,1139548709065031835),(1832,999917878961823879),(1833,9002984002601856114836),(1834,292768063391268881),(1835,8302007727800557535380),(1836,999917878962176135),(1837,999917878962151559),(1839,1121530463204942039),(1840,604184865207686419244234604676),(1841,436895898468458528),(1842,999917878961578119),(1843,9445854496202830840005),(1846,999917878961815702),(1849,1139528917520589001),(1850,139102651064477),(1852,70125667499474967975755911),(1854,121510061416542),(1857,591805464962424588981524570308),(1861,77380661308244735987212496),(1862,9003002018649833898131),(1863,9445804952206936891567),(1864,1013428677844263047),(1865,53332622811168),(1867,887308094182588581),(1870,139103792021700),(1872,1153061706366836926),(1873,9445872513887525814292),(1874,105557411659804),(1875,9445746397715736690881),(1876,999919528296767623),(1879,119311306784854),(1880,1044931881915711623),(1882,16980025501),(1883,9445881511201511907504),(1886,436884902144081949),(1887,97867676172351),(1889,1139540462862344349),(1890,53330676531260),(1892,69823350833169),(1897,1116979029250982008),(1899,8560302678878136598664),(1900,87970997665813),(1902,53332622778385),(1903,1098977826827509893),(1904,614085967227608350223437562001),(1905,139103322210492),(1906,752158319288533062),(1909,127005539770518),(1910,117110136520868),(1911,123709958054086),(1912,572010484829167638),(1913,118760477474949),(1914,118761685328007),(1915,1144037465621381325),(1916,4685896367176086364180),(1918,2040021),(1920,69823350874141),(1921,1144037465621504206),(1923,69825498456124),(1924,614085967227608355171910992020),(1927,12148064406),(1928,16711950517),(1929,1121513419298078901),(1930,69825498619933),(1931,118761685926086),(1932,69521536667095274670841990),(1933,1013406682913554568),(1934,140200686010518),(1936,140202833797318),(1938,468400752277233669),(1940,103912372183072),(1941,851250155071479837),(1942,42208120870465346206040787860703559830),(1943,1139538264241643693),(1944,118211795820692),(1945,144294679032498808326202026140991415001134),(1953,117112082866324),(1956,1071984270166507670),(1958,15973802153),(1959,1044931881915711621),(1960,12752216230),(1961,139104999973084),(1964,1135017066924613713),(1965,628944875140655635248625090734),(1970,1071984268623061157),(1972,572017632325853246),(1974,1008926177124515936),(1979,122060287959187),(1980,1153060608398721200),(1982,5192923329947888899567644306800796),(1983,9445746396616157954241),(1984,8744747577974843482260),(1986,8191327264454791561351),(1987,14430134462),(1989,864795044384989340),(1990,7933005263191206428817),(1993,8744770122914773704864),(1997,118211594494087),(2001,118761685516424),(2005,9408911464061128679632),(2006,105007723020320),(2011,14429864102),(2012,972894628238917765),(2014,972894627567829125),(2015,118757994422408),(2016,954875284611965065),(2017,14905541226988472623148),(2018,1103503968926482582),(2019,8265123243004034801759),(2021,4685936917166730846270),(2022,292768064666312721),(2023,8560257638483816398993),(2028,534850247008262334054359171206),(2030,1153060609606820053),(2031,9335151503864080212132),(2041,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb46298857f0ae9 0xc261e5835f1a31 0x69c0d984d712c5 0x84439c8f1c86d7) (w 0x2f2108c9e112c6 0xe4e1b580bd8bfe 0xe6c1c0836b0611 0x1d4448787b719b6)) (q (w 0x278409582110726 0x27142c582568423 0x277409589e10422 0x18444e242119372) (w 0x1d142ff85770b16 0x1e6437d812b0662 0x95e36386cb167e 0x36da184c1bb1729))) (q (q (w 0x14e46d0436b8b1e 0xe8e3798c6c8727 0x8464dc82570421 0x1d8a12bcabd0aa9) (w 0x359c1fc445b8e9e 0x1246571854688bb 0x125428987031ec9 0x1f544e544d784be)) (q (w 0x155c1c785548a03 0x26c443289a0871f 0x134443845159396 0x175c7a944d19a1e) (w 0xbc4ae452f8eea 0x6d41f0455d92b6 0x1cbc17b83288ac7 0x1b7c1c3879285ef)))) (q (q (q (w 0x250c01889448653 0x169e31182a08acb 0x16fe01780311119 0x7c00a801b1202) (w 0xfde1fb89ae8b9b 0x111a2e8c4370ae9 0x161c2e844478c4a 0x359c1fe45d18c4a)) (q (w 0x10dc2e88d6b1eee 0x174631285870a0a 0x20f41fc84ff1929 0x161c00e8021002e) (w 0x18065f189008bdf 0x184e480803111f9 0x18666988031195d 0x184e3318be30c25))) (q (q (w 0xfdc331802f0c01 0xfde51f86130a7e 0x391a300c7410ae9 0x16dc31846138c4a) (w 0x1a3a2dbc57b0af2 0xfe2331c6fd0886 0x1b3a33cc12f025a 0x2444a0467d8c4e)) (q (w 0x1ac14f46c7914e 0x17842aa46cb929a 0x1da465d85768d9f 0x1d1472946d18e7a) (w 0x4b407146e58e72 0x15d2376c5390606 0x257237ec3fb07fa 0xda4783470b8012))))) (q (q (q (q (w 0xcfc15c8f488e63 0x12c219fc25f0436 0x37941f587358602 0x1e5e6f489b08e9f) (w 0xecc3e6ca950669 0x1d8e3a587628fa7 0x1f565d58cab0ad9 0x12e624a84b91eb5)) (q (w 0x9246b680890d29 0x269a34ac5ad042a 0x1a4a3f0c031005e 0x10f4407c1e103ca) (w 0x1e6c22e48199202 0x10f4431858d08f6 0x2514017856488bb 0x19bc71787e68acb))) (q (q (w 0x10723f3c6b10e96 0x130400a86b7141a 0x77c358866f0cd6 0x207648a81e50e96) (w 0x77c07bc6d701ed 0x20962c586589047 0x2ea413c6271491 0x2ee0f281e10036)) (q (w 0x212e29685a50acd 0x292203bc4af00ed 0x189c61148518bfe 0x2066352881890cb) (w 0x5400f85bf1231 0x15e22dfc81d0036 0x14c40958a491b82 0x2f8c44c481d8b0a)))) (q (q (q (w 0x7c00a85bf8b7e 0x3ac3c0486d8036 0x1f9621587e48f03 0x3ac437c52b0a8d) (w 0x7940ef849a90e3 0x6de0db85fc8937 0x2f6a2fec4df089d 0x16743b148738bc2)) (q (w 0x1f5e3eb8c5e8ec7 0x143a442c01f0b7d 0x143e47483830eaa 0x20963e386271049) (w 0x22be0f281df173d 0x1952460c5e50aad 0x350a461c6210baa 0x3c5a466c2fb0eaa))) (q (q (w 0x3f1a477c3fd07f6 0x127425186fd0b16 0xa1c5e34909892e 0x2302487cf810ce2) (w 0x188472c48c18b2a 0x258e0e78a2c9267 0x22624b2c10d0ab5 0x2be24b7c0fb0216)) (q (w 0x49c44c4983824e 0x43c6e649998246 0x8a60838228938b 0x271e043807b1131) (w 0x274604080891131 0x277e5c180f11569 0x287e18d86651b15 0x289616581af07a1)))))) (q (q (q (q (q (w 0x1d4c2ab8e670abd 0x1d1450f87648abf 0x110c1d14a1f938a 0x9fc145883e8747) (w 0xda45ce428b84be 0x1ef602387bc907f 0x139606684e50185 0xd12516c6d90cd1)) (q (w 0x19343de42d785ae 0x279a326c10d0072 0x9c2518c9b31dfa 0x330251acd0d0602) (w 0x18943108abd0d9e 0xcda367c7570a62 0x2dfc10a827106ae 0x28e60968d2d0606))) (q (q (w 0x14c44028d37112d 0x26cc79880430b02 0x16c43c889e8947f 0x534318873f07aa) (w 0x25ac5e283350a82 0x1b3c2228063160e 0x1d5c5248dfb0f36 0x225c47085310b0a)) (q (w 0x3f46bb8a670212 0x79c4d980e50086 0x16143678a48888b 0x214431e46cf9366) (w 0x15642e08147034e 0x16142ad80471aee 0x26cc22287570a62 0x1dba428c6cf139a)))) (q (q (q (w 0x1c742bd84ed0b62 0x118c15e84f3083e 0x79c49c823508ce 0x10045f68e530ab2) (w 0x156c0238d770cce 0x268c3ab85310b0a 0x1bc4d98a3f088a 0x341c45f466790a2)) (q (w 0x156c2008667011e 0x268c3ab85310b0a 0x27344d98a3f088a 0x199e428806f0d9e) (w 0x15e42d884e71579 0x199c26c86cf9a22 0x156c2ac80471aee 0x14c4518891d0b0a))) (q (q (w 0x111451f89b30eae 0x199e29886ce888b 0x13b627484ed0af5 0x1a4a367c5e10fe1) (w 0x3740c1476f8cc2 0x16d40b040dd81ae 0x2e3c0c545b58316 0xbc4f44185830a)) (q (w 0x28c422289c110a3 0x4240ee44459366 0x151c200888683bb 0x18845e748878a92) (w 0x28c62c78b96923b 0x259251fc43d1929 0x17742ac49658826 0x230608488c08bbb))))) (q (q (q (q (w 0x1d6c29a81030ab1 0x9dc13a83169487 0x10c06c83fa948b 0x3ddc47f86fc948f) (w 0x1e6448c8bf11ad6 0x26fa37ec5ff0b36 0x198444a88630412 0x82647f86b310f6)) (q (w 0x11f43738c0f0e39 0x283c41c87a30db2 0x2461a89bf123a 0x23fc10489d50d3a) (w 0x166c3cc83070d66 0x24dc37e83a50a3a 0x1bf60d78e548413 0x1fca526c7c319d5))) (q (q (w 0x10dc00b4a4f8dc2 0x12ec40b44ff89fe 0x395a528c5b109c2 0x17a40514417882e) (w 0x4140a340a38932 0xaee15d80ac94b7 0x299e094812511e1 0x205a53dcde912a1)) (q (w 0x14bc5f285af0fe2 0x142c28b881694fb 0x2a762b28950952b 0x37ea54fc42b08c5) (w 0x3a8432c4ab38892 0x2ae639a83e6956b 0x6760e08c9b0339 0x254a562c7d7129d)))) (q (q (q (w 0xb5c1714ac98c22 0x16f43bf42d7868e 0x3692171c3590e8e 0xd6635983478a26) (w 0x16f616c83af1479 0x396472486d91171 0x299c10088f10cda 0x156c1c7810d01fa)) (q (w 0x1dfe29887570b0a 0x1d1a071c30501c5 0x35c06c85770b72 0x199c06f874681b3) (w 0x3642ac855b0b66 0x36633087570a62 0x2af406fc6d9001d 0x16ce00980d8860b))) (q (q (w 0x85c5158a3911e1 0x19843ab86a1109e 0x2af42ad421791d2 0x14c42c280fd01b2) (w 0x357425140d98eae 0x106c55e8a6701b2 0x1dfa06cc53111d2 0x1a843ab800f0db6)) (q (w 0x16e42c280d88b73 0x36635083a3042e 0x1f441af8b671275 0x6b44a887951226) (w 0x85e29f855914a6 0x16e66be8ea9089d 0x24ea15dc4f10575 0x294457887bb0366))))))) (q (q (q (q (q (q (w 0x18e43218ac909c6 0x13c64a385c109e6 0x1924323864b14f9 0x190a278c4f10aca) (w 0x231c2e084f3035a 0x251c25d88170bbe 0x2ca2278c4f10b5e 0x1b2c22646478b82)) (q (w 0x13c44a84649929a 0x192e3e28e1c89e3 0x27f2333c4230719 0x389c4a3477f9406) (w 0x1dfa427c4f1129e 0x213a271c4e309be 0x2b1449d81b30c8e 0x18fa323c4f1109e))) (q (q (w 0x1b6c007463f8c22 0x231c15e8bd28eff 0x3d4c27885eb0e3e 0x1e843d187690dce) (w 0x253c1fb893b074a 0x13c64a886d714f6 0x213e3db8aff12a5 0x22e63e883af0cf5)) (q (w 0x1c163ca87050f21 0x1cdc3a08cfd0e7a 0x28ae53a88168f23 0xd1c3918aaf0c8e) (w 0x23a43e885bd1172 0x28aa51cc6d70d32 0xd1c39186470a0e 0x213a515c6d70d32)))) (q (q (q (w 0x13cc28f88a70376 0x1b344a38a391276 0x1844500484f9456 0x24ec36689471403) (w 0x28ac3db89531472 0x1b5c427871d0dce 0x19844a4484f8d32 0x1a6448f89550d3a)) (q (w 0x28f629789469457 0x278a528c35b12a5 0x3d4c2f388e909fe 0x2b743bb8947147a) (w 0x23a43a886d71456 0x213c53d894f0aca 0x12142b8847e947b 0x11f42068237047e))) (q (q (w 0x2bac528423f8a26 0x13fc54b881688ff 0x6ec23f457191d2 0x28ac17688a7147a) (w 0x28e449d884f057a 0x253c34c87510dae 0x24740e9484f94f6 0x38dc2b888f101f2)) (q (w 0xc0411f8c8b04d6 0x2b74176858d0d66 0x299c04982eb11d2 0x3d4c50785ae847f) (w 0x9ae53d894f0aca 0x253c2b286ad047d 0x231a11fc6d714f6 0x229c36381b91fb2))))) (q (q (q (q (w 0xcdc1cd84a5079e 0x10fc4a386830406 0x23a42bc826b083e 0x15942c6884f08aa) (w 0x11fa135ca7b129e 0x299c47f89470366 0x159448f86b304d6 0x16f2135ca7b129e)) (q (w 0x241c56045718fa2 0x29ec4a785650cbe 0x198413589488b7b 0x1cec3a187410cba) (w 0x1b5c3a8823f12aa 0x15c449d82bd0d66 0x1acc23f423f91d2 0x9ae11f86cd128e))) (q (q (w 0x8fc36681b3128d 0x19763088b0e88ff 0x333c79984d31401 0x24f467b8e930c82) (w 0x32d413584551296 0x11fc359835b12a6 0x250c11f86cd128e 0xd6c4a986110b7a)) (q (w 0x8fc366894708fe 0x191c1b9426b8d66 0xd1c3918aaf102e 0x9ac49d87d11172) (w 0x23a436b86b3047e 0x13fc2bd423f8ea2 0xd1e0458dba84d7 0x335a1adc4951ded)))) (q (q (q (w 0x115a1b9c6f70c5a 0x1a841d1447f99ee 0x7be0f787a08747 0x134e30684f50c71) (w 0x1a0c29585290ccd 0x16f66a885470a9a 0x197e32c86470ca9 0x199e181812d0665)) (q (w 0xb62ff86110059 0x1ab617787db1221 0x37ea363c10d18dd 0xbbc066484f80c6) (w 0x2ce452948c78396 0x1d5c55e855b0aaa 0x31244a38e490a7e 0x16142bb862b0bfe))) (q (q (w 0x13c22adc12b0a62 0x1d4c56a44f182a2 0x251c0a88fdc91e3 0x205c36b8775042e) (w 0x14c43a98ac111e2 0x14c472489510b0a 0x156c4a985850256 0x156e3ed86ce842f)) (q (w 0x35ca483c34507c9 0x1dcc06849118f6e 0x255627a8d7881a3 0x28ae3a987b701a1) (w 0x15622b7c56f0f65 0x4140514a399d5e 0x1072051c1c30026 0xcba020c0410986)))))) (q (q (q (q (q (w 0x2b72261c7b30e7e 0x1dee39087ab0ef6 0x2232267c4cf09a1 0x26ea268c1270246) (w 0x246a4ddc34d0502 0x15b62b685670e56 0x1fa61d0839d0fd1 0x2b32220c44110b1)) (q (w 0x19846e74a3d8a76 0x2b7a528c6a50eb2 0x34b441c82710a76 0xbec36c891905fa) (w 0x11044f688950eb2 0x14ee52886a50cc2 0x19840fe8a5106e9 0xae419b43758eb2))) (q (q (w 0xc7a15cc21b179a 0x27c2528c2fb069a 0x1d6406d8a5101c2 0x2a0c06b89f081b7) (w 0x36c3a3835306ae 0x36e3ac82fb0cc2 0x198410d8dcf04e1 0x38606d801f0eb2)) (q (w 0x38417d80d70665 0x19ac147832281af 0x9c2191c75903fa 0x38406b832304b6) (w 0xbec330801f01b6 0x27b42188b9a803f 0x19a206bc75903fe 0x1b5c2cf870505ba)))) (q (q (q (w 0x1a4403482b9078e 0xbec220821f0d26 0x36e3308f2f0eb2 0x36c36b83f90cd1) (w 0xbec330882301ae 0x11c206dc01f0eb2 0x6241ba88950182 0x198417d80d7003e)) (q (w 0x10c422083f881af 0x7f4191866f008a 0x7c3ac82fb0cc2 0x87c5e2869281c3) (w 0x7c44a82fb0cc2 0x2ea06dca6b01b6 0x1d646e740bb8936 0x2af4516801c8313))) (q (q (w 0xcdc1ab87470a66 0xbec346844d00d2 0x34b40c482710eb2 0x1bcc06d80bb0cc2) (w 0x19bc5b583f880d3 0x7fc36b88948313 0x1a4349821f0312 0x2ec3308759003e)) (q (w 0x624682866901b6 0x19840348693043e 0x36c05d801f0eb2 0xfec0ff818880d3) (w 0x1984348868f043e 0x36c05d801f0eb2 0x19a436b853a8177 0x36c05d80690822))))) (q (q (q (q (w 0x307a034c7590cc2 0x1a400f81891a0a 0x217a05dc7590cc2 0x9b4411829f1ad2) (w 0x14c43a380bb03c2 0x1d6433082fb00d2 0x36e22488588177 0xfe420c86f3002d)) (q (w 0x96e2ff89088313 0x1d1c09987690f3a 0x19bc0ff849707fa 0x3841388b350312) (w 0x1a3c407821b0dce 0x7c3ac82fb0d26 0x198403480db0176 0x5c59a84ac8267))) (q (q (w 0xfec0ff866f0832 0x7c3ac82fb01c2 0x110c33080db0176 0x398200fc0690266) (w 0x7c00a81df115e 0x36c05d8133087a 0x7e3ac866100d2 0x1d640ff84190ce1)) (q (w 0x7e350801e80d3 0x1d640608bbf1681 0x2d3c2358c388177 0xc449540e185f6) (w 0x7f47ef41339252 0x2af433441898eb2 0x253c004894484db 0x1d5c13642b99286)))) (q (q (q (w 0x26bc01889bc84db 0x55e0ab84ca85bb 0x1272191c7bf08b5 0x21d21a9c0fd021a) (w 0xde21abc5d50bc2 0x165c10e43758602 0x1d5c208877e843b 0xfe4354848086f3)) (q (w 0x331407b443187f6 0x33a238c6d7001e 0x1acc36940cf8d52 0x7960f281df0dae) (w 0x293470e82ab164d 0x12b63ab8dfe8557 0x215229dc7bb0dfd 0x4ac4cc459f8bc6))) (q (q (w 0x1a363ad8a708cd7 0x282a349c1df148d 0x1d443fb46d3837e 0x1afe3ed86be8dff) (w 0x942380c7cb0e01 0x1d5c1be42518f96 0x1c163db8d1886fb 0x169a3bfc1cf1049)) (q (w 0x161c22345a78ef2 0x1efe29b8932888f 0x138a3fbc587147d 0xec405d44e38c5a) (w 0x15463dd85508177 0xc7233dc7d10cf5 0x1f4413e431d8ea2 0xdde3db837684fb)))))))) (q (q (q (q (q (q (q (w 0x1932407c1271215 0x1d640b7464d8b2a 0x94e00d825282df 0x17ba057c7cf015d) (w 0x130425c45ef894e 0x11760f0845c8973 0x3212070ca0501c1 0xfcc2d5482387e6)) (q (w 0xe3e3ab838e87e7 0x2b9a2d5ce491b3d 0xab40564825808a 0x2752156c0cd018a) (w 0xfea42ac9a10d36 0x29ac54281f91ada 0x1474526485993c6 0x24264fc8184915f))) (q (q (w 0x1a6422a8a7f0d29 0x21ec21849338012 0x115453f859b0126 0x7ec2d680090d32) (w 0x2fc42b345ad9266 0x1e6429380310ac2 0x2434c876f083e 0x3c405988de9267)) (q (w 0x11f24ccc9511232 0x2fa0abc6d902ae 0x1a1c4f982e50236 0x78428e87db0c3a) (w 0x1a1c02b89688d0f 0x198400486990a4e 0x25a2343c0311266 0x82601889510412)))) (q (q (q (w 0xbdc421842f0acd 0xd7c18b831303d6 0xc44c589dd06ba 0x151c257877d0b46) (w 0x225217bc5270a92 0x187417b815d11fe 0x115410489990182 0x25442d689370882)) (q (w 0xc436c8839003e 0x1b6c138830105fa 0x1a643308d2d0d0e 0x57649981e10012) (w 0x4463ed81cf0221 0x25320f0c40d01bd 0x8400e801707f6 0x202c2a342099982))) (q (q (w 0xbdc3788faa85ef 0x1b640ab85c10bd2 0x7c17e8209081a 0x147400486990a4e) (w 0x57406785ad0cc2 0x1f0c3bc87e2819f 0x57406789e902af 0x16c452b40cf8062)) (q (w 0x1f6c0aec1cf0222 0x278c4c881da8413 0x23fc49b82cd10b2 0x24644ea869d0b36) (w 0x14fc2b0851d0d32 0x127c06780310012 0xb361c08c7083b7 0x1bdc41c840d10d2))))) (q (q (q (q (w 0x3d4217bc9190ef6 0x2b7411b835d8702 0x103423e835910d2 0x1f0c17b86291072) (w 0x237a17bc9190a3a 0x32247808b130386 0x1afc049895112d2 0x11542cd88ff10b2)) (q (w 0x1a6417b89e91232 0x275434e893703b6 0x33e0188009019e 0x29320edc86d0701) (w 0xaa434842f7896a 0x235a154c73b164e 0x1dc2217c8cf0d36 0x6e067801b0ac2))) (q (q (w 0x12be4d0869f126d 0x247a2b3c01f1281 0x159e2b3869f003e 0x6c0048031095d) (w 0x27fc257401b819e 0x1a6433080cf0ac2 0x2154018801b0012 0x6e0048031019e)) (q (w 0xe8c50d840d0bdd 0x30fa2d6c6750fee 0x13e473145ef84be 0x1a46060832e8d0f) (w 0x259c4ad801b12b9 0x1dc6095846a8d7f 0x1f4436b8c371819 0x1ae4518477b8ea2)))) (q (q (q (w 0x4060808e8c8fc7 0x35823fbc6b11cbd 0x146441e480b8a42 0x16245f386130cb6) (w 0x4244d44589838e 0x1f2c2c489b70062 0xbc4d445898bd6 0x71c13046138062)) (q (w 0x26dc2c588438bd6 0x189432948598062 0x15fc42146538a1a 0x157a421c8591352) (w 0x274c3e585930b12 0x26a442189b7005e 0x20f22afc5eb10b2 0x164c2f588030a5e))) (q (q (w 0x26a430989d30f96 0x9422c4c9b70062 0x1624380817d82fa 0x274c2c987cb11ee) (w 0x26dc01889a90c26 0x9440be865a84a3 0x274c2c985eb0f96 0x26dc01889a90c26)) (q (w 0x184c4d489d30e02 0x2a2a0bec9b70062 0x6bc5b342518bd6 0x9441af838912c2) (w 0x157c45b877313ae 0x189464742518e92 0x14bc128883d0abf 0x162c3e7817d0bd6)))))) (q (q (q (q (q (w 0x214c138417d82fa 0x24a2128c7430602 0x26fa2c4c937005e 0x16542c589b10036) (w 0x1c0628b88388b27 0x140631a85010ec5 0x3b5a3b1c08b14b5 0x175447547cb867a)) (q (w 0x4ac4df48038a66 0x16346b1483d8036 0x140400d89e49087 0x149c33080568a03) (w 0x27944f480090d32 0x140451b89ca80af 0x15c4ea89e50012 0x2c5446f405793d2))) (q (q (w 0x136a03cc91900f2 0x254458c88df0382 0x24dc34e89d501ae 0x246402b896900f2) (w 0x2434c85270a7e 0x272c4f289e90c12 0x32947b440578a02 0xd1434786e70e1a)) (q (w 0x2bf446f841f0382 0x35c69689511632 0x1a64293853f1232 0x15c3ee89cb13d2) (w 0x1a744ea86610a02 0x1e64f28009126e 0x272c4f486091629 0x225206bc8df0a02)))) (q (q (q (w 0x3c2407c833b1d62 0x7044f9811b0fb2 0x1f7403c82eb01ae 0x15844f4860900ae) (w 0x1a6428089cb0a7e 0x225202bc9e50012 0x260c03cc10b01f6 0x1a5430d885481af)) (q (w 0x2afc0fa86991232 0x14044e589190c16 0x186e02b89e50012 0x2532347cc691659) (w 0x24dc34e89d5037a 0x279400480570c36 0x15e28089cb0a4e 0x6f6072810716b9))) (q (q (w 0x15a30dc08b198d 0x29ea34ac9690fae 0x382386c0571662 0x172c46f81070326) (w 0x1a541de85011396 0x29ec52f86951716 0x15c3868b450c12 0x15a0c9c5011396)) (q (w 0x37544f446b78d6e 0x272c77880570e1b 0x108457e47d98a02 0x14044e586b71342) (w 0x145d885448843 0x474553838d0a92 0x262c4ee83a5023e 0x1adc4d081930a4e))))) (q (q (q (q (w 0x108428089cb0d2a 0x15e02b870d0fb2 0x9c208ecf590c81 0x1a345a783510bde) (w 0x47e29a82ff0fde 0xcd20c9c5931c95 0x201404a442180c2 0x37641ea8421112a)) (q (w 0x15c67d89b1063e 0x10860a481cb0296 0x20c280cf590c75 0x1b1c50e88950b82) (w 0x182c210874505fe 0x5240a581a70396 0x272c02b8cfb1362 0x1f344ea44218326))) (q (q (w 0x75400f80bb0c12 0x12bc4d083071232 0x15c4d884210b2e 0x64e4be81931396) (w 0x1d340a483e3143d 0x26c40c989e50b32 0x114a0c9c05719f6 0x1d145ea41d58d52)) (q (w 0x376c4d843e38d8e 0x10860c9819f00ae 0x5240a783e3033d 0x21c03d88948a4f) (w 0x1df429984ac8b27 0xbf413888390602 0xde433089191a5a 0x15c4d8875703c2)))) (q (q (q (w 0x12bc49b869d13aa 0x163423d41e18d32 0x2da1bcc40d0a26 0xe8c1bc88390a6e) (w 0x27540f089bf087a 0x24dc34c84af0d3a 0x14cc2ea8e1083c3 0x1654087841686f3)) (q (w 0x3bb46d38d04882f 0x165408785571486 0x12b64e58e110e8a 0x2e64776864d1875) (w 0x38417d819f024e 0x43c48b875b1232 0x12b64e584ad0bca 0x73c3e3848d1569))) (q (q (w 0x43c48c8629095a 0xde420b88390b2a 0x43c29343799396 0x272c2ca84178eb6) (w 0x12b61d286fc891b 0x73c0e68969117a 0x24dc1bc89e9091a 0xde6087897d1396)) (q (w 0x43c0a58d350c35 0x1a340bf811e891b 0x399208fc75b1486 0xec68a80950b62) (w 0x26fc42f8c1f0a62 0x1d6c0e581c10326 0x52c20b83790c6a 0xcec0a5417f821e))))))) (q (q (q (q (q (q (w 0x4720c9c10f18d6 0x47c23585931a96 0xbec0a5817f169e 0x43c48c848d0326) (w 0x105c0d383790eb6 0x47e535819e823b 0x20444e2411d823a 0x27a41bc896905f6)) (q (w 0x5fc3cc82ce82ff 0x43c17d830713f6 0x208c41541938eb6 0xe84162860b004a) (w 0xf2c1e8811b033e 0x24dc19c81b908d6 0x25f41cb896902fe 0xd7c0c988df0842))) (q (q (w 0x26fc17d89c5169e 0x4742cb85851342 0x2774087875b06f2 0x16f44ea40259232) (w 0x22540f080491866 0x3b7c07280fb01ae 0x24643b889dd01c2 0x26fc09583330406)) (q (w 0xbec01289b100ae 0x239c46f411d8eb2 0xbec48c87710b96 0x944d88057137e) (w 0x39446a28bd082ff 0x22f42ff80911b52 0x190c27986fd0c7a 0x6cc0958919126e)))) (q (q (q (w 0x35c71b41938b1a 0x26c402b89bf0256 0x26840c981e1804a 0xccc1cd817f023a) (w 0x25a409582fb0662 0x944d88057137e 0x41c0df8186823b 0x190446f85c11eb2)) (q (w 0x944d88d870c7a 0x2ebc1388355069a 0x4ac17d8331188a 0x15c4df891908aa) (w 0x25a40d980251362 0x5fe08e89e90c22 0x26820c9cd4b1b0d 0x356a0bfc1e102fe))) (q (q (w 0xef467c41e18e66 0x1ecc31389cb02fe 0x15c4df87990f5a 0x272a167c0251362) (w 0xf5c2bb811d107a 0x26c402b89bf0f4e 0xf544224339804a 0x1eac31389cb02fe)) (q (w 0x26fc48c82cf0672 0xce601289b100ae 0x37e21bcc73718a9 0x272c0bf8d0b07be) (w 0xcec0a5814f107a 0xde418d81e10672 0x57a19cc0251362 0x15dc1a881790b76))))) (q (q (q (q (w 0x4943f78dc502f3 0x26c402b89bf0672 0xce61bc831b004a 0x52c19d81790fdd) (w 0x944d88057137e 0x339a0bcc3790636 0x5fc1a8cd4b161e 0x69c0bc883d1396)) (q (w 0x5e618d80251362 0x5e40a78dc50675 0x26c402b89bf0672 0x33e44224179804a) (w 0x24644f4811d077a 0x5fc58a8ce68673 0x26c419c87991a96 0xd444d84339804a))) (q (q (w 0xb3a19dc1a7004a 0xf541ef833b1bf2 0xce40f0817f1a16 0x272c19c81430636) (w 0x26fc18d81790b16 0x7e401289b100ae 0x15c3f189be82f3 0x5e44f280251362)) (q (w 0x14ac1c640d781ae 0x5e62a685470a52 0x164c7ac8d4b0c71 0x134c0bc80e5028a) (w 0x12400c89e913ba 0x268402b89bf0252 0x242a0bfc0251362 0x4a40bf89cb0b16)))) (q (q (q (w 0x944d88057137e 0x4a42c68e1682ff 0x237c2e589ca83c3 0x5140a681070b16) (w 0x944d88057137e 0xb3c0308f0e859f 0x26fc09481e102fe 0x5fe01289b100ae)) (q (w 0x5d219cc0391129 0x5fc03c812b0eb2 0x944d88057137e 0x4ac62b811c82ff) (w 0x944d88057137e 0x312219dc17f1396 0xd462c581250a72 0x162c5178079028d))) (q (q (w 0x5fc19d83510c36 0x944d88057137e 0x26c402b89bf0256 0x1e40a44397804a) (w 0x162c08f86271cb6 0x15c4df817f0676 0x2521ebc0251362 0x51c7c2859300d2)) (q (w 0x1d041cb835101ae 0xf5c41c8f931892 0x5fc313811f123a 0x26c402b89bf0b16) (w 0xb3a1cbc33b004a 0x39403c854700c6 0x31242928c29072e 0x26fc2c5817f023e)))))) (q (q (q (q (q (w 0xcec01289b100ae 0x53477a8078823f 0x47c4f2858f0292 0x944d88057137e) (w 0x26c402b89bf0256 0xce41bc411f804a 0x5fe2bb8e650a72 0x15c4df86b11461)) (q (w 0xb3e4f280251362 0x1f7457581cd1649 0x25a43ae81a713d2 0x9441e89b08673) (w 0x1f0c4e5433b859e 0x47c49b8339023a 0x3c3a19cc2cf01ae 0x31246148a031b5e))) (q (q (w 0x26fc06b86270676 0xcee01289b100ae 0xb3c19d811d1395 0x272c0c988de8677) (w 0xb2c45e81cd037e 0x64e0d389e915d6 0xcea08ec11d059d 0x4744e5858b0672)) (q (w 0x25a40c98057137e 0x26c406b8937023e 0x38240bf40d7804a 0x70446f81a70296) (w 0x73c4e58057137e 0x944d8811f01ae 0x17fc21f8500823b 0x6f429285770af2)))) (q (q (q (w 0x172c0e581a700f2 0x15c4df81c111be 0x47c06b81cf1396 0x4ac08e80251362) (w 0x944d88057137e 0x16347ac864280f3 0x69c02b89bf00f2 0x70446f85cb0396)) (q (w 0x73c4e580251362 0xa12012c11f01ae 0x36bc2b74079870e 0x2a5459182aa81af) (w 0x23a437881570f62 0x8fc4a8411d8f86 0x5fe2f38950823f 0x64e3df8e5b102d))) (q (q (w 0x6f640b844f1769 0x127c2a785fb11c5 0x70c10b8193037a 0x2b420c9c7c30cbe) (w 0x31046f241bd8396 0xaae1738318850b 0x2cca167c74b0fed 0x2447ec42e78366)) (q (w 0x14943634319887e 0xcee27a86408673 0x29a21cbc09d16ed 0x189477743d796e6) (w 0xc7477144178886 0x253c2b284170b5e 0x251c4a8822314f6 0x9cc44483d68843))))) (q (q (q (q (w 0x3dc2008e971aea 0x2c6c3438cb505f2 0x88c33a893d1296 0x6cc11f89411286) (w 0x254c111823f0ace 0x254453d894f0842 0x89c3a88b5285f3 0x18e42e085cb12a2)) (q (w 0x2c144a8422792f2 0x2b2411384fd114e 0x159c15c812b017e 0xbe449d811f1282) (w 0x108411188e91286 0x89e4a98a7b129e 0x89c10bc2171539 0x942113ca7b129e))) (q (q (w 0x306c47486ab067e 0x253c2b2812b1dd6 0x2544113891f14f6 0x9463e385a6844f) (w 0xae6113845112a1 0x2a7208ec6a10239 0x29ec4a7894301b2 0x1e4c323871e81b3)) (q (w 0x1bc44a887b70dbe 0xf3c1e582bd06be 0x76c1d9893b0366 0xae611382b90736) (w 0x6c4a286270239 0x89c53d894f01b2 0x194206cc2b9128e 0x47c54a819302fe)))) (q (q (q (w 0x1f0c095858b123a 0x1d14198411d81b2 0x2ebc095858b0aee 0xbc208ec11d077a) (w 0x19a43388f8b0482 0x10045088c0d0e3e 0x17042d784ed0a8a 0x197c0ec86510386)) (q (w 0x14943a0895102a2 0x15dc54a873d0e6e 0xef4095858b123a 0x254208ec11d0c6a) (w 0x254c2ff863509e2 0x211c10041518c4e 0x11f420688ff09ae 0x54408e417f8d66))) (q (q (w 0x3c1c13b847e823b 0x254a0a8c3a515da 0x32a449e81510016 0x18f42e089510d0e) (w 0x252408f89410366 0x36608e894701b2 0x336c1cd8a211819 0x254c4a887730f6e)) (q (w 0x6cc06c85ff0c22 0x15a06cc11d128e 0x253c06c89450aca 0x41425540d994f6) (w 0x47e39c8794823b 0x253c06c82171285 0x3b744a040d994f6 0x3644a8802d047e))))))))) (q (q (q (q (q (q (q (q (w 0x36a439f80d6805b 0x3e1c78e8b590afa 0x2c1206bc3b30256 0x254406c893b11d2) (w 0x3d3a016c02d114e 0xfdc4a8408d811a 0x36449d802d128e 0xa40198234805b)) (q (w 0x3661488c248053 0x2c520a8c31d14c1 0x19ac4f8419396d2 0x9dc577421794d6) (w 0x2a9c1d38e930c82 0xf3c5b38a01199e 0x2f82113c3a50366 0x1c24741423f8c52))) (q (q (w 0x9061d983eb090e 0x142c3d889bb0e3d 0x179c69886290dee 0x3d4c36b8c0d0bae) (w 0x2fa213bc7731202 0xb2148c3eb0e6a 0x1aa417b42b9977e 0x147406a42f78a3a)) (q (w 0x175c2f38d3081ab 0xcfe1c1802c85f3 0x230a081c1031a11 0x172c4d843d78afe) (w 0x11fe3e78ab08843 0x2652243c73701c1 0x32da246c99f005e 0x7c01644ab8c5a)))) (q (q (q (w 0x12be0948d5c803f 0x1d6c09d813707c5 0xf8e17d8eec826f 0x13b64df80571361) (w 0x13c61c1857107d9 0x10b6391842d0e35 0x232280c62b179d 0xb32046c2eb0d82)) (q (w 0x1a3c51a45138c4e 0x149e06089f1066a 0x31a41cc834f1bc9 0x159655c889a869f) (w 0x1aa414282fb069d 0xfdc1ef8df50e3e 0x359a2b3c51d0fb6 0x1c822b7c6a9087a))) (q (q (w 0x15de28e85d10e06 0x189422382d10bf5 0x1c0c55b8495093e 0xf4c147871f05a3) (w 0x1f6c1fb80c10762 0xf7c3a743d38a3a 0x97c16843df85b2 0x14741fb871f0ace)) (q (w 0xf4c1ef87db07d6 0xa12168c0b30fb6 0x189c5dd87b10e7e 0xdc4ba43d38766) (w 0xa3c1a781ff131a 0x2cc1fb856505a2 0x14742b783d3002a 0xb463ed8587011a))))) (q (q (q (q (w 0xec425886b30aed 0x1f6c1e982d1075a 0x161c2b7808d002a 0xb9452740158a3a) (w 0x3b5c0ea8154811b 0x1254008859b0116 0x38a200ac015081e 0x5c0e7865909ce)) (q (w 0x55628e87db0412 0x7564e0801b1365 0x5600a859b02a9 0x33e47e80cf1201) (w 0x2cc0ae85fb14ad 0x5563ed83f7039e 0x576469801b11a1 0x32ba0aac0cf02a9))) (q (q (w 0xa42104cd310036 0xbdc1fc80d5039e 0x3894253801d0042 0x3563ed83b30b4e) (w 0x164406a86330221 0x18402f833481ab 0x3a41a9814880bf 0xfdc0e78919033e)) (q (w 0x200c0aa80d50b22 0x11ea06ac01502aa 0x4bc096867907f6 0x841fc847a81d3) (w 0x3a448e84ff003a 0x14745f185870ba2 0x35600a80d50d66 0x149a0aac1df08f9)))) (q (q (q (w 0x1b04015808d01d2 0x161c28e87db07ee 0x1c7c1e987028057 0xb9452786e10d52) (w 0xfdc059852704be 0xac24a851d0fb6 0x4b424b402b82aa 0xae0aa802b025e)) (q (w 0x2364db801b1351 0x2ce2c881cf10e5 0x18cc25f8b6d0481 0x73c2cd811114ae) (w 0x126424a851d0fb6 0x35401580b3019e 0x268400ac7db002a 0x2ccc4d1402b87ee))) (q (q (w 0xfb41f381a70766 0x2682059c8cf0b96 0x2ce17280b3070e 0x69c186865d1345) (w 0x233c47c89a1096e 0x3563c58564819f 0x23e405980c1019e 0x4ac7068994819f)) (q (w 0x1f444d040e98b96 0x23e405f80b30223 0x2cc08880ce8167 0x2682059c8cf01d2) (w 0x3a60e080cf896e 0xac47c89970166 0x4462da81828167 0x1b1c0a54155870a)))))) (q (q (q (q (q (w 0x16140cfc5310256 0x26840868753091a 0x90622889a083bf 0x14c40958f2d1491) (w 0x1d4c246827d0b0a 0x23e41d983b11342 0x1f441298d4c8523 0x220c10c8a351342)) (q (w 0xcd439f87390606 0x23e40ef87fd0662 0x94e3cd8b5883bf 0x33c4c9829103bd) (w 0xac47c87d70166 0x33e244802c8167 0xb20efcb0f1361 0xe0c33d4025804a))) (q (q (w 0xa4601680250a1e 0xec445c42d18166 0xbde05981e50166 0x26d21a7c613136d) (w 0x19ec05943538fc2 0x1c6c3a182848707 0x1d4436b831d1c0e 0xb4418380b30d66)) (q (w 0xb641c382f70fa2 0x18ba142c383075e 0xe0c1d78285041a 0x2ce05981e50166) (w 0xa1658d89ad073d 0x1d94506858f09d9 0xb466f486a30e96 0x196a16cc419002d)))) (q (q (q (w 0xc446942f78a32 0xec45ff431d91a2 0x1e61d980788707 0x15a1c3c51d0f95) (w 0x1ec1fe40578062 0x17721cfc147023a 0x14446b343ad8a66 0xf7e00b869687a7)) (q (w 0x32c0628283014d 0x71e0e382f6814f 0xa0e4ad803112b9 0x17ea17bc01d07bd) (w 0x125432886590386 0x179408043df893e 0x71e2f481c68203 0x44a209c4130b9d))) (q (q (w 0x188443a41138be2 0x111e31588748833 0x17042e58dcb0f25 0x27f42748af08913) (w 0x18ac55e448d8c5a 0x123433b80d10aaa 0xbc3a9892b0a62 0x1f5c49a88e50f76)) (q (w 0x1614084888a81a3 0x102e084840a891b 0x24aa24cc1091e85 0x129e2ff860b01ae) (w 0x99a16bc7c505ad 0x3b7445287c505de 0x129e49384a70766 0x143e495802f0265))))) (q (q (q (q (w 0x39cc49486e30911 0x143c3dd862b10ea 0x1f5c49a853b0336 0x3e1a0cdc4a7126e) (w 0x3c72253cf9b0766 0x129c440850f8606 0x4bc0968880894f 0x4140a444a7894e)) (q (w 0x129c0e0812b0b1a 0x3b7416b88a4894f 0x23940e080d70bfe 0x24a216bc4a7124e) (w 0x31ec37244a7961e 0x16145ac8f1d0f36 0x17fc25385310256 0x23140d688c501ae))) (q (q (w 0x18ac3168874894f 0x35e16b84a701ae 0x35c495819b1c19 0xb5e6f381328337) (w 0x24da253c0571255 0x35c0cd88c505ae 0x18a41ab40d79272 0x289a0cdc6590cb6)) (q (w 0x195216bc53f01ae 0x142c1ab88750c46 0xb5c0e786cf0336 0x24e406b892d0f8e) (w 0x3aa42fe8d7c8337 0x2f9428b887502ae 0x189c2c581cf0efe 0x66c494801b1256)))) (q (q (q (w 0x24b43e387d7126a 0x24b400a893901ae 0x563eb893501ae 0x24d422a80b3126d) (w 0x2bcc1f440d78fae 0x14bc43a419b87d6 0xd5e50d83d285af 0x24aa1e9c3a31825)) (q (w 0x89a1f4c9290012 0x244422342278c22 0x111e47283731456 0xe3e2cb8411071d) (w 0x1fc2288c6a9115d 0x149e5f288750bce 0x1eb223fc51708fd 0x15ca29dc6f91d1e))) (q (q (w 0x36a4736857b00d6 0x181c19d45658256 0x41e083802c8acf 0x16e22b9c9f10059) (w 0xb22bbc49f0c56 0x20c418942ff85fe 0xf2c1e882991526 0x15f63998c368533)) (q (w 0x26aa182c7570609 0xca22c7c9dd005e 0x6b446843298fa2 0x1dfc3e384e28b23) (w 0xe2e1c5802c89c7 0xb20f8c1f10059 0xc7c01643218642 0xdfe1bf802c863f))))))) (q (q (q (q (q (q (w 0xb2087c10f0059 0x1d64016431b8636 0x46618381188b4f 0xb207dc0fb0059) (w 0x1d54016410b8216 0x16d63ad802c8b5f 0xb20fbc1f70059 0xc1c1cc42fb85f6)) (q (w 0xdee1bd802c8733 0xb20fcc1f90059 0x7fc01641fd83fa 0x806183820083ff) (w 0xb22dcca1d0059 0xd0c01645bb9676 0x16f657d802c8687 0xb22e7cb8d0059))) (q (q (w 0x22b401645d1983e 0xf1e1e3802c8bbb 0xb22f7cc390059 0x116401644298852) (w 0x17ee5ea802c88b3 0xb2192c3250059 0x34bc016447588ea 0x181e68f802c8bfb)) (q (w 0xb2309ca830059 0x3fc016461b9bbe 0x18a6708802c81ff 0xb2317ca410059) (w 0x3bb401646339206 0xe5618383948c77 0xb2323c7ef0059 0x25d4016464d92fa)))) (q (q (q (w 0x196642f802c8ca3 0xb232fca850059 0xc1c6bf46799b6a 0x1a3e70a802c8d1b) (w 0xb234acc450059 0xc1c7c5469794d6 0x1aae6fe802c8d47 0xb2358c7ff0059)) (q (w 0x3c3c01646b79d6a 0x5d60ba802c8d8f 0xb214dc29b0059 0x295401643498692) (w 0xf6e1ed802c8dc3 0xb2160c3070581 0x2494016416f82de 0x1c8618389d88e13))) (q (q (w 0xb204cc3070131 0x2a401640b18162 0x1cd618387e68153 0xb23a5cf110059) (w 0xc1c0c242298452 0x1d36789802c830b 0xb23a7c30711e5 0x233401647559306)) (q (w 0xc8e191802c8eb3 0xb205dc0bb0059 0x1a401640e181c2 0x1d6e183890880d3) (w 0x5fa0c4c1890059 0xc1c0a8417f860e 0xde61bc802c82a3 0xb210bc2170059))))) (q (q (q (q (w 0x13c401643e387c6 0x1d964b7802c89e3 0xb2243c4870059 0x40c0164137826e) (w 0xb622d802c8207 0x26a2183c307071d 0x15da1c7c9af05a2 0x1acc241445b8b16)) (q (w 0xc5a3bec51d0ee3 0x26da357c0f30d5e 0x95a1c7c38f0062 0x95e2bf85310eae) (w 0x264a3c5c86d11dd 0x42c18d47a793d6 0x1de431587aa8f67 0x11cc23c85748f57))) (q (q (w 0x13fc54b8cbe88e7 0x57446e447991da 0x1efe2d386128aeb 0x22ea3e3c7d113c9) (w 0x13f431f47cb9dba 0x12dc4f247cd8b96 0x55613181548fb3 0x18fa3ecc9150fb1)) (q (w 0x1e231fc5cb034e 0x3c7439c89e50f76 0x70446e863f13ce 0x27240e588bb09fa) (w 0x1f043d64079839e 0xad439f87cd13ce 0x30451a8d0d066a 0x272445d88dd00f2)))) (q (q (q (w 0x69c0e781cb0382 0x24541de812b0fb2 0x258a03cc057137a 0xad6313877f0976) (w 0x18fe5f288210cb5 0x103436c86b30cd1 0x41407c84968eff 0x66e3e8819a8f77)) (q (w 0x1f0608787570c25 0x25743e0833f137d 0x1f6634b866a8f9b 0x1c6e5b189bb0e35) (w 0x1f764de8de9137d 0x22ca3f0c1e70641 0x1f8e15e82cb0186 0x85a326c10f0c99))) (q (q (w 0x52210bcec50736 0x85c4da85950cd6 0xf8a3f3c7cd021e 0x184a0ffc7e703fe) (w 0x43c2d381ff06be 0x73451288b283ff 0x7fc3e68217136a 0x184c1af864d1256)) (q (w 0x30320ffc5a7021e 0x1ac40c989b50f9e 0x19ac2dd81fd08b2 0x41c08588d3137e) (w 0x26942d389010f7e 0x234a0c9c35f03fe 0x69c0d58145020e 0xf2c1cd857283fb)))))) (q (q (q (q (q (w 0x197c4e8819303fa 0x49c3b28650842f 0x1f8210bc1f9042e 0x1bc4e3823105fe) (w 0x6ac4694613828a 0x197e0d788b28c9b 0x80c114806f0465 0xe6c0da833511a6)) (q (w 0xc241e483d1136a 0xadc405406f8596 0xd0c0bd8203066a 0xc7c30989c70c8e) (w 0x6fc0a28ee1090e 0xef42d38901020e 0x1a7403788b305f6 0x24ac3ec801f136e))) (q (q (w 0x1d740ff8193042e 0x1d9407042298fba 0x22cc1de85a700f6 0x7c4db869d00de) (w 0x64c10b892b0fb2 0x7f47d642b78fba 0x29a032c065066a 0x19c2053c4950a1a)) (q (w 0x8bc1cd81e7031a 0xaf402080d90792 0x80c29080cb018a 0x166c053844b00da) (w 0x5343ee89b70d3a 0x5dc04b87e280db 0x26d40dc85cb07a2 0x3943b2806500da)))) (q (q (q (w 0x1a5c2d382b7028a 0x1a7403788b3134a 0x24ac3ec801f136e 0x1f740ff8193042e) (w 0xf2a032c22911a6 0x194036c1a714ee 0x1960c987d905f6 0xbec05d87d90661)) (q (w 0x196032895d1202 0x1be1d98451137d 0x2574480830d137d 0x1f141d9806f01aa) (w 0x25fa037c90112ba 0x201424d83470b2e 0x12ec28382f6812f 0x20142998097014f))) (q (q (w 0x3143598306818b 0x12f426f82f6818b 0x1d5c35d8a3b0902 0x14cc3a085970822) (w 0x25c402849b068e 0x29c30d40c5818a 0x20142998097018a 0x29e2848cbc812f)) (q (w 0x121423d808307f5 0x14545a18642818b 0x1154041801d0bb6 0x13cc2e084990a7e) (w 0x141c28f837d0976 0x1d5c4b286b3018a 0x165c04b849b100a 0x24c16040d98822))))) (q (q (q (q (w 0x128c1ff84810bf2 0x12ec28e80d907f6 0xdf44b286b3018a 0x165c04b85cf0932) (w 0x10443ab849b100a 0x14d429982f6812f 0x1de43bf8f6c818b 0x1f146b840d98e76)) (q (w 0x1fe03f80a682ef 0x24e2053c0570b11 0x31fc4904193904e 0x18bc57483f7034e) (w 0x64e4628193126e 0x64c0eec53103b9 0x1f0c71241938afe 0x64c053892a83fb))) (q (q (w 0x7fe02887ec8327 0x18ac43a87571ca5 0x16140848a490c5a 0x85e053892b0a62) (w 0x89a114c611074d 0x24e415bc9231262 0x64c49682170583 0xe243d28a60842f)) (q (w 0x24dc2f882171242 0x111c1b98676842f 0xadc49642f79272 0x29c49582f70326) (w 0x393472c42f7926e 0x14c42ac8c7b0252 0x1e9448980d10ea6 0x64c17b89210b0a)))) (q (q (q (w 0x29e49b80a71256 0x5405385c11c61 0x85c46282f71242 0x36da053c193125a) (w 0x37a449b40d18b06 0x2962053c0a7126a 0x1374293419386c2 0x3b8c2c5852f06be)) (q (w 0x24ac15b892d0f9e 0x29c4948057126e 0x2f9428b8418842f 0x73c2c58f7f0caa) (w 0x19d460983e90fb6 0x1f5c49a80a701ae 0x231217bc2171242 0x3b0c24483079c62))) (q (q (w 0x248449b86d70f4a 0x24b4184c0a71252 0x24da10bc21705ee 0x85c17bc9390016) (w 0x6c7138934842f 0x195a1a3c0a71252 0xabc058437d8f9e 0x1f3c3b08aa902a2)) (q (w 0x1d4433086a115a6 0x24ac1d1893705ae 0x29c49488e50036 0x85c49782d1126a) (w 0x24b411383088163 0xbdc49189310162 0x5462c58da88163 0x221a10bc0f10921)))))))) (q (q (q (q (q (q (q (w 0xb5e0788b830e5e 0xbde30b861f0925 0xc2666582971445 0x29c49482cf094d) (w 0x6c777892a859f 0x15921c4c0a71252 0x18942c583890886 0x24dc2f385d710ea)) (q (w 0xb3c49a801b1256 0xb3e05880a71252 0x39407f804902f1 0x3fe05389291262) (w 0x7b429484031029 0x18cc49b40338066 0x1b5c29d83c683db 0x190c27987b7181a))) (q (q (w 0x23940f688c50372 0xb3c49680b10b82 0x5449089370ee6 0xda424841ed8f32) (w 0x2484053892901e2 0x21d200ac799002a 0xe262ef85f306e6 0x17040f68015118a)) (q (w 0x15c49589370162 0x5e200ac0a71252 0x17045e141ed8f02 0x24e4167892d074f) (w 0x1c7a1f4c0b1002a 0x89c49087a50ae2 0x24c437383e909e6 0x24dc36b892311ca)))) (q (q (q (w 0x5449c82cf125a 0x1c9c5ef867e87d3 0x24a4308879d0e4a 0xf4c1f483a7014e) (w 0xb3c49685c1126a 0x21d41d1892f124e 0x24dc05885df0be6 0x29c49480571256)) (q (w 0x24821d3c0151272 0xe9c3eb86bd1022 0x24dc05382cf125a 0xca1d3c0151272) (w 0x9e458c854d09a6 0x23140788b2b0922 0x17044918931074e 0x249c167892d0162))) (q (q (w 0x5449c80a71252 0x2c42e083068067 0x5449c82cf125a 0x7043d2832484f3) (w 0x3fc47282c11242 0xb3c49684d30066 0x170449380151272 0x5649b80b104f2)) (q (w 0x1a433880f1107d 0x17d444084c5097e 0x14046b58f770e82 0x24a42c6812b1b52) (w 0x1d4409988c5002a 0x17fc05380b10bee 0x24a415b8939161e 0x23140dc80a70c6a))))) (q (q (q (q (w 0x2c41c489368067 0xce15b89390066 0x17040198b8b1255 0x35c49040338162) (w 0x24b2019c0150066 0x21d2034c033068e 0x24b405885e90bb2 0x38a444040a78066)) (q (w 0x13fc2828a0f024a 0x9e42f485d9014e 0x1a449585870b52 0x2c400a8033125a) (w 0x1a7c50c401591ca 0x1a62f38a8a8067 0x121a053c6211309 0x18a43de85571322))) (q (q (w 0x52058c3e3021e 0xa6c00a40d79e9a 0x118401381fe81ff 0x108446f402788ce) (w 0x26cc01889c08267 0x5c16c8da283ff 0x22c401888b284f3 0x7e60fc80148063)) (q (w 0xa6e24a849f0be9 0x2e8a15bc3bd00dd 0x9dc4e08e210ed2 0xb061fb895d0f9e) (w 0xb04167c5eb0c99 0xb062ff83f712ba 0x2572183c2bd15d5 0x9dc4e083f716ce)))) (q (q (q (w 0xdf2192c35f0f9e 0xb0619285170582 0x34c405782ab0cbd 0x38843ba87770582) (w 0xfdc4ae87cf1202 0xc9416783250dae 0x3ca2057c3f712ba 0xfdc4ae80af034e)) (q (w 0x2be3e782771382 0xb0638f86e70f3d 0x142c0d583a5060e 0x17ac17c876911a6) (w 0x27040578ee3181a 0x25743e782770dae 0x93400a40af87ee 0x11241d185b684ef))) (q (q (w 0xbe66158c0a859f 0xbfe07d82ff0641 0x2f8c09580bb0ae5 0x206421840bb80ca) (w 0xc960958144860f 0x22ea1a3c7d109e1 0x4ac34a437d8cf2 0x49409489888713)) (q (w 0xe9e0e5853c824b 0x22d21e9c60b134d 0x6a65a188d50352 0xf8e3df833f0049) (w 0xd221f4c16f13cd 0x334a1a4c1cf10da 0x169c012833f1426 0x22c21fdc3e3021e)))))) (q (q (q (q (q (w 0x941a381cb1dba 0x21b41fd89b30c12 0x43c4d3829114ba 0x15c05d834907c6) (w 0x20400a40bb8176 0x17a428b8f7e8103 0xd1e04b89a08523 0x94a1a4c6b90029)) (q (w 0x94e43688ef0252 0xec41ec8ab70e25 0x21b42a083350182 0xd6c5398523029a) (w 0x39643cd8ddd1c92 0x5340e783a704a6 0x29bc43688ef0252 0x94e537878b095e))) (q (q (w 0x521adcedd113d 0x218c18342498492 0x2d92183c58d0ac2 0x25343788649096a) (w 0x3db21d3c6a10f8a 0xec61d186a1174e 0x18b4331873b0c95 0x1bc43d583b087b3)) (q (w 0xec648284b50f8a 0x1a841d38e1b01b1 0x1cec39983b1120a 0x1f1437883b30f5a) (w 0x33fc21e860081b3 0xf8e0958458874f 0x138a149c2e50525 0x131469842e58b16)))) (q (q (q (w 0x17b469843fb8b62 0x8341a144118b62 0x75e17d81d7065e 0xe2c04e80dd0221) (w 0x4ac60840dd84c6 0x234446a80b911a6 0x18ec1ed86990356 0x97c16f81f1049a)) (q (w 0x2e604781a705f6 0x7dc46a85bd0ae9 0x2c2478d40a98152 0x23c44e849d05da) (w 0x42c34780a88223 0xcbc09181ab0222 0x2e41c083e308b2 0x1d540d9886d05f6))) (q (q (w 0x75c2ba81a88153 0x16f408a812b065a 0x1a3c04487b3028a 0x69c17d810b03ee) (w 0x4460d788a28173 0x297c2da85750b41 0x3840a480930dc2 0x6a208ac573028a)) (q (w 0x52437081150b16 0x444091857301f6 0x1d540d383bd0172 0x2a643680a90356) (w 0x134205cc37d1311 0x49c01189911182 0x4dc45841118246 0x294c0a781110cf2))))) (q (q (q (q (w 0x22cc33c8898822b 0xc8c05c81150036 0x45609181270256 0x5bc00d86970221) (w 0x45409a859d0fb2 0x69c0d581af10da 0xcbc1598de4822b 0x374043838117d2)) (q (w 0x22d444e81070136 0x49c091811511aa 0x6ac0d7886d05f6 0x3760d381b30152) (w 0x2354790859d0ae9 0x19c0a28107021e 0x1b1c110806100d6 0x2a40d580dd0d2a))) (q (q (w 0x8a033c1a70366 0x1ae08580fb0356 0x15d2033c01f00cd 0x16542ce858b0356) (w 0x8c043889e8153 0x53c09181ab035e 0x3760d381491b8e 0x37403581271861)) (q (w 0x1ae0d382fb0152 0x22cc45d801b1161 0x41c2d385ee8153 0x1ac03383bd01bb) (w 0x6c3a58984822b 0x44424b849d0946 0x49c43686970fb2 0x6bc05c416f8246)))) (q (q (q (w 0x6c08840b9834e 0x6bc05441d78cd6 0x2e40eb8087026e 0x49c091813b0e96) (w 0x58c43681150256 0x5bc0a240a980d6 0x41c0d380a902c6 0x6cc44e406b80d6)) (q (w 0x1ac09381230d2e 0x6cc06e88d48153 0xef403580a90356 0x21dc1fd406780ce) (w 0x34743db84751496 0x1ae2e685af03b6 0x2a628e86b31551 0x1e52034c7cf00d1))) (q (q (w 0x1ad474e40b98afa 0x4563a8826e81bb 0xfe209bc7c31d15 0x1614477413b90da) (w 0x101439a416f8b7e 0x5bc44c802f130a 0x128c24e813b07fe 0x5be44a85bf092e)) (q (w 0x1d3444c802f1311 0x225409d816f0ba2 0x520b7c5bf07fa 0x39f438941af8d82) (w 0x184444987d104fa 0x16fc1f7887f044e 0x4ec1ff867104fe 0x97c44a86d70ea2))))))) (q (q (q (q (q (w 0x8ec12f88970e06 0x19c4007874f0402 0xffc06e87510dae 0x16fc24e88950276) (w 0x22742c588ee81bb 0x128c0b7861901ba 0x16fc24e8497112a 0x9362e0860681bb)) (q (w 0xe3a137c0570b1d 0x2ec752427d869e 0xace43380ba84ff 0x4720f2c1e50cf5) (w 0x6fc6eb411d837e 0xc1624a83048647 0x5da15ac58b0569 0x1d442384177876a))) (q (q (w 0xd0e17d8690865b 0x144a1becac31469 0x163418c438b8f86 0xc2614e83088633) (w 0x2092058c0bb0161 0x6fc1cf438f8026 0xed63db871a873f 0xf6e17d8ac308d5)) (q (w 0x5216fc2df0029 0x7cc00a42e185c2 0x7c60f8801483e7 0x52174c2e90029) (w 0x1ad400a42eb85d6 0xfee353801487f3 0x52176c2ed0029 0xb5400a4237846e)))) (q (q (q (w 0xb4e169801485ab 0x52047c08f0029 0x22400a40938126 0x1f603e80148113) (w 0x52042c0850029 0x83400a41f783ee 0x85610a8014841b 0x520fac1f50029)) (q (w 0x8e400a41fb83f6 0x84e10980148473 0x52122c2450029 0x92c00a42438486) (w 0x8861118220802b 0xbc2100c2230401 0x88c04a424b8446 0x96c6c38022812b))) (q (q (w 0x127425186190d6e 0x2ec4498885092e 0x22540b7888d01ba 0x15c447d88568047) (w 0x62444287d1067e 0x37444a83ff0276 0x1f3c29082c082df 0xaac11383a5113a)) (q (w 0x1d1c44b87690eee 0x2a94451875905f6 0xfe40f3816f1126 0x19a433888830d32) (w 0xfbc43f86d7022a 0x3742d7813b07fe 0x37644a888507fa 0x256a09dc2eb0029))))) (q (q (q (w 0x84c449416f812e 0x24c0d784808313 0x96e09e82768447 0xb060e080c1120d) (w 0x19c2178c3b301a9 0x199c06e433f8eae 0xfba1ffc03907df 0x84c06e43ef8112)) (q (w 0x106643787ea880b 0x108617082d504e1 0x24544cf8a8f04d5 0x9ae24f84950ac2) (w 0x10fc218c2131b71 0x1634095814b1da6 0x165c20944438126 0x6bc24144138022))) (w 0x189405344478126 0x14f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(4,66527433515093),(5,17114833116),(6,9445746396616023679136),(7,134156258173124),(10,1044931881714384936),(11,119860593524869),(13,123703179010133),(14,119860593524871),(15,1892404),(16,119860593524883),(17,657599221734563937),(18,2064436),(19,1012666387158558897180176982034),(20,468412297619251205),(21,123708011126856),(22,140754200231988),(23,139102516093015),(24,1139528367697166352),(25,4464440855001540378631),(32,116561655931021),(39,31435871780652443064893447),(43,712789),(47,12751806599),(50,14362001460),(51,4362502177),(52,139103322087612),(53,631425892489687800337608130612),(54,801729254424846396),(55,140202094542912),(59,468425493705203782),(60,1116998818513723465),(62,79723788034088),(63,7969925795479465107591),(64,9195020328),(66,110510113611816),(68,9195003944),(70,8486515701484524347494),(71,9731907624),(73,13490004008),(74,7379346223155702169641),(75,1745097),(76,9372085527150213128245),(81,123708816728197),(82,141304223694912),(83,9150598493086072537208),(84,139104194666697),(85,292758717542432797),(87,139103322161238),(88,8302025743848871051316),(89,139101173915720),(90,1153061155536617500),(91,127008023134409),(92,76473561164703737054724260),(93,1581108),(94,1148557008166461472),(95,1040437628338716822),(96,106115691282594),(98,117112150016204),(103,77380587633839737316589620),(104,139104932782293),(105,9371648620262064889941),(106,9445768899769209946274),(107,15973802024),(108,1148544913606451296),(109,1044962122311327879),(110,9798992004),(111,134155922415812),(112,1098983872262209588),(113,7748474768760792842387),(116,900826039219101768),(119,1148545463832027298),(122,17248821312),(123,16980435108),(125,10000425012),(127,12616892456),(128,9003024536647970824339),(129,1135024214086041652),(131,10537312308),(133,10000310324),(135,14295408692),(136,8301764499330919202844),(137,9335025395928023670917),(138,139103389163716),(139,572013783363952705),(140,7822122130718134927413),(142,972863841242325125),(143,9335178530961013309619),(146,1117010915222388856),(153,1135023664799686749),(155,9408852908468806017232),(157,1044941227563221032),(168,123709958054098),(169,141304223498304),(170,58337054090517623159799948),(171,140203236532443),(174,8301998720048258031644),(178,140203236270242),(179,9335065932172624306196),(180,69826371108911),(181,571992890830880815),(182,1099008065612054692),(183,110513804181568),(184,139103322054813),(185,138548599734404),(186,1144048455838236724),(187,140204511338671),(188,32039928803546089866297350),(190,1139537164662710374),(191,9371981941067564523573),(194,5111711971772292256281481385705525),(196,7084301905715446415400),(198,15235268758),(199,36875705900513246224834593),(201,35738087759892),(202,9334921801041160978575),(205,1139516821348827296),(206,9445881489758954471581),(207,9002984003701568602245),(210,10884056434532395089986),(212,123155772473377),(215,15638011944),(219,436900845800628241),(222,972888033383858321),(226,7121298999746992775313),(227,9445746394416463192209),(228,8486430125394151063702),(234,9371959417022582866041),(235,8301764499330919505948),(236,1153045214564909201),(237,17114325164),(238,1013428677844312221),(239,9298113829603239002141),(240,118210990178439),(241,140204712829085),(242,139101711376572),(246,8052379083746471807875246555832326),(247,13503588686185123004494),(248,95118829191208),(249,95118829854760),(250,11611185192),(251,90718635196456),(252,11073388584),(253,11074052136),(254,140202833731774),(255,1144053407936053374),(256,774709854475821097),(260,68010121097625910757654649),(261,1324114368627269638),(262,11745419304),(263,8301940144665397461127),(264,876630),(265,11208286248),(266,15503515688),(267,414377898989232157),(270,117111478468741),(272,1035923583015108649),(273,972888033719779368),(275,572015433302425665),(276,8523620411),(277,2213848006566183337993),(283,97317987590184),(284,128104313167912),(285,17114833084),(286,4058752127208505663561),(287,9445881507353825239200),(288,1148544911995813960),(289,792724804889280552),(290,1044931881714614312),(291,77380661434352114636169248),(292,1044926384022028328),(293,7084346957107567919145),(294,1148557005817618484),(296,140202833830081),(297,65289927318523852845285508),(298,238715522013962260),(299,8302025744948517314766),(300,954875284611965093),(301,8560081973906408382504),(302,1769972931565568044),(304,9335065932173967360145),(306,4464607518428148318249),(307,1153027620231053457),(309,74961592138863465278144584),(310,8707908162163903733966),(311,8121049175),(312,102266259734690),(315,1044931881580167208),(316,1044954974143152261),(317,1153061709118496958),(318,1139537163924963430),(319,4295393308),(321,1139528367697559616),(322,122106193731489567057715232),(325,9445877007603427811493),(328,9445746393866707673245),(329,8707732500884695056524),(330,1139514620446482479),(332,17614096554156082120668584334258864148),(333,1008927826794635420),(335,17114652838),(336,1153061709118423233),(338,88859885128365020432375848),(339,3837314620635906121735),(340,631425288912419899384035377314),(341,102266460979345),(342,62871743399174749788635270),(345,869283245211688981),(346,1148541614467686593),(347,140202095419478),(348,869298643609600052),(349,16040190086),(352,7121235941655359799453),(353,4362461201),(358,1153061707238965410),(359,76775312950216084623114375),(360,2040039),(361,97318524297256),(362,11879702568),(363,9445872423178621853725),(364,119860593467525),(365,436899197472735261),(366,1139547059529613432),(367,97318390079528),(368,11879686184),(369,76776087803544670194516123),(370,1148541614467702977),(371,69825498677313),(372,106114751537192),(373,12953460776),(374,11879456808),(376,9445881510101060649122),(379,15053115179580162408514),(380,7379589433477626142761),(381,1466420),(382,127008761307337),(383,134151425646644),(386,127008224485581),(387,8523364146483743998084),(388,572014334193311791),(389,1153051262549614759),(390,1148557006153949346),(396,64987179291709346206105745),(397,103365100077108),(398,1139528367697264668),(399,1098981675118002228),(400,1098976176620339252),(401,86321730297989),(402,118208238616712),(404,139102986444973),(405,1035941177416278183),(406,1139537714150539464),(412,9002984002596956577875),(413,436900846203641888),(414,77379554463061318557016224),(415,1062973771169169572),(416,1139514621251829917),(417,869289297223893044),(418,869298643609600157),(419,16913178696),(420,16712015912),(423,1139537163924217958),(424,140202833797267),(425,1139533865389334624),(427,574474001996506921287833665669),(428,140751247319216),(429,5756032722676344234012),(430,1148520720860758178),(433,14905446628856040898589),(437,16980582615),(438,8486403099393105141824),(441,140204712845519),(442,105015374389413),(443,1148557007093473442),(444,116009483796532),(445,139100906020916),(446,106114550431894),(447,106115557072948),(448,140200551743650),(449,127006546477231),(451,633895426113660070443569381512),(452,14429839412),(453,1148541614467416226),(454,262470492295739760873408970758),(455,8117549285463603519621),(457,569520428118590073068315631753),(458,1135012671898640437),(459,7674624745370176069774),(460,9298010295745312423989),(463,534853873785721177942084698257),(465,15503909071),(467,9408879931166081867977),(468,35738289086493),(469,1153027620096721056),(470,9002997515050206601364),(471,1139516821281816738),(472,9408879932265526206560),(474,77078356124920376177696930),(480,1148556999710662721),(483,1139514621251829812),(486,9445881522748867059900),(489,1008922871139590228),(491,9445746396066402181280),(492,9408884439713444389057),(493,140199276494900),(495,633901470742785173434417152207),(496,2398315442904628437009),(497,1148536114023514164),(500,1116974079905038388),(503,968365188544774184),(504,8560329672983143260247),(505,1787980734951661572),(506,66498890031600238140129412),(507,16980385985),(508,1908776),(509,15638257704),(510,950348591616016516),(511,968365190423847046),(514,91819019894824),(515,1459208065542299652),(516,1459212463857246212),(517,972894631259349149),(520,76472786333895349449113686),(521,70126184003809830262341765),(523,127008694264015),(524,122407133819733020048932868),(526,954875284611965060),(528,102266460979240),(532,9445881522745175719988),(534,633902075611568394062731280558),(535,8486403079601895841820),(536,972895730300674088),(537,1013431426018943123),(538,12027736550504854511622),(544,1044962122311213191),(545,9150553444991277924392),(546,139649050722388),(547,972891882211819560),(550,963883583378350214),(551,1035941177416278150),(552,140204712976574),(553,1035945575865442438),(555,2576121063724932449364843182899244),(557,9408875429215923265736),(558,70126220901799928511668391),(564,1148557005885292701),(565,1148515773058400406),(566,972894630453682326),(569,584374801858733919802578206857),(570,1148557008099885108),(571,8560248631284561657991),(572,4706058835194243242142126646034496),(574,13758963876),(575,1139534415682797773),(581,1148539963723579554),(582,8117549295362765340829),(583,9408956494009484279928),(584,414377898989232148),(585,15053020595190753755202),(592,414377899861377029),(594,436884902143926289),(597,9408956492909435781240),(598,69823350775825),(599,1040450275608510599),(600,106115355779234),(601,40546017948455235769150623125876261015),(603,139101174251680),(604,76775349870719781284741294),(609,1148548761762906278),(615,468430991934496847),(616,116558367064148),(619,76775349870719781553152165),(620,9371981927318366920809),(621,1153027618351874205),(626,7637744768020833730696),(630,16913187028),(639,8043748802220925706402),(640,1148538315999994006),(647,140200685781139),(648,1148544913673625776),(663,16980386011),(669,9445881521099062771887),(677,140204713124056),(679,140204712927439),(680,9408979022453518377122),(681,35737685065757),(685,8302007727800557510816),(686,9335016377178527531072),(687,9445746396616225120463),(689,292763115588919313),(691,436896997912944672),(693,8265145769249046364316),(694,88859885128365020432351272),(695,8523368657784785150085),(696,139101174374562),(699,9408875425917187055816),(712,954848889419759649),(713,138548264181897),(719,1139534415615606868),(723,2007092),(724,123709488177287),(725,569517707998579934007787700372),(726,127008694264009),(727,16980549684),(729,69823546729544850930417811),(730,16443416628),(731,76775054659769705311027350),(732,990910679573217332),(733,134153036398644),(744,118211795779636),(745,262471399174598936929398964252),(750,1153060604707446836),(765,9002983983357046595636),(766,140204712501300),(769,122408425186410819356295234),(778,9445881522748464136354),(780,9335034403677772824780),(799,5192923331156408854785504388055160),(802,864776896872185889),(807,9371648620261259255829),(808,11007066164),(809,68010194893611054184792209),(812,120960709206068),(814,572010484694515741),(817,9408884439714182652111),(819,14429765779),(821,10134519894),(822,129757942939812),(825,1071984270166614182),(830,1148557008301646014),(835,436895898267099168),(838,954848892909838389),(841,896314743211597958),(842,11745280052),(843,1089588),(849,864795044049289269),(853,1144053402029162524),(854,1071986468787331217),(855,46733271146501),(859,16979828788),(863,9150598488138068787264),(865,436895897461628957),(866,1139529467276009619),(867,11141300276),(868,896314193254432900),(869,17114652807),(870,139103322054832),(871,9445746394417000456352),(872,9261238420729274294334),(873,990895282651799685),(874,17614238560735380151424584671998345233),(882,972894631259168916),(886,118207835963539),(887,1648386740299874350),(893,17046528094),(894,35738288988177),(895,1139538264241840329),(896,1135030815786934478),(897,1144045712428351662),(898,1148557009576493229),(899,626471413061253001856599474333),(900,1148557008703864884),(901,7896071221203576725568),(902,16913473662),(907,572024229798355023),(912,7084410015748688412725),(920,572010483352510493),(932,1153060609606656157),(941,41875144485144063628145144922815725621),(943,4685941425714831745097),(945,7969898751339095310469),(947,9445881498007372169389),(951,127558852591782),(952,972891882211819656),(957,1139518470817808548),(958,1013428676904665224),(959,134155586871497),(960,14647097636781151133702),(965,972895726811005060),(968,626467786099326739774585774268),(969,1153060608667254972),(971,16711843924),(973,972895731106242695),(979,64080447601127274584899666),(981,1153061708313092311),(986,16980582632),(989,923326994590113926),(992,14295728180),(995,141303888748664),(997,9150233644883486949449),(1001,631407756240831999161502720073),(1002,633902378358955601204949336086),(1003,2040001),(1006,14362280022),(1007,122105418783588687511167017),(1010,119989687954832939647385604),(1012,1751958533525987372),(1013,1823994134176776196),(1014,1842008532686258180),(1017,9445795942808457650352),(1018,2040023),(1020,10066845747),(1021,9445872507300859060397),(1024,8032148671856153285989410246230045),(1027,3252503),(1028,9335047910077265846336),(1030,3318043),(1031,118761685516423),(1033,106113677393948),(1037,1148544913740734662),(1038,1035946126091026566),(1039,3252519),(1040,9335169517714511872120),(1044,141304223744096),(1045,1783483730447679532),(1046,1819512527466643500),(1047,1842030525603495980),(1049,3350833),(1050,727940178934488086356751859717),(1051,134156258173092),(1056,3350845),(1057,1040453574143320214),(1060,3252549),(1061,51133398310982),(1062,3837359656632179826705),(1063,972895731307323527),(1064,1144031411797172311),(1066,1135033563357323369),(1070,14942340130748496445506),(1072,14610298737421724516418),(1073,127008023060627),(1074,1148557009174143191),(1078,163),(1080,50583239565331),(1083,1153061709319626942),(1084,1139547607807819828),(1085,127008694149255),(1086,9445872504003532390573),(1099,1143994578694602878),(1102,1008886589873487968),(1104,2150098844208105591414070947512326),(1109,32040297616812779986280454),(1120,123709353918621),(1123,936854835097075848),(1125,53330676514864),(1132,1148557009107083426),(1133,5192923327529889717900547305373858),(1137,1148541614803321039),(1144,1139529467276443853),(1146,9335169515514951745656),(1149,140754468438203),(1151,15101141125),(1158,1139534415213011092),(1159,604183051597523993776805355668),(1160,140204712829133),(1161,140754468692181),(1165,88859885128367218314510359),(1166,1013430327178879126),(1183,54429382639636),(1190,17114652870),(1194,53331616145440),(1195,105563250786368),(1209,1134992872366907445),(1211,2150098844208105591415719610859524),(1212,137998776655966),(1213,2150098844208105591415721020260358),(1216,8302030241949530955840),(1218,1117012568181407864),(1220,1116972980930379896),(1223,9335065932723052347456),(1224,108312768209028),(1230,9372062948129247862844),(1238,14905446628856040955950),(1245,105016045478050),(1261,1148544912062988454),(1263,382843356084346909),(1269,463922444504809545),(1271,5132068674705623946038599567777845),(1274,123705862881296),(1275,69825297276990),(1280,69826371133505),(1283,66498963579883003948712076),(1284,292763115857453076),(1287,1013428127551529110),(1289,15906537556),(1290,122608030015634),(1291,119305065365576),(1297,554003234286264358),(1298,35738154770449),(1300,77078356129417375983075356),(1301,9408979010358152437922),(1305,119303454769224),(1308,73752592523266991143714902),(1310,9003029042996780089491),(1314,29140346839060),(1316,14899929301),(1317,9445881522748867313852),(1318,9408884439714115485872),(1328,140754468700348),(1329,1153060608666992819),(1330,139104663568468),(1332,262470492037476332793191841836),(1334,140202833797265),(1335,118211795378312),(1337,7933005284632488460420),(1339,11946606655),(1340,8523143429417253658646),(1344,69823804758733514997424190),(1347,2150158270771006118245676999884844),(1348,1153060607593439420),(1350,9445881522746249461917),(1351,119305065381960),(1352,32039670540121858879045636),(1353,292763115857379348),(1356,98409847750676),(1357,1008892638194090080),(1359,3837386678229943779335),(1360,88521222914112),(1361,77380587633871624093409445),(1362,3837251565841264443409),(1363,69825498669118),(1365,14161330326),(1366,1139534415481462938),(1369,1040450275608535175),(1373,1153060608667254963),(1374,119861063303365),(1379,1139538264241840292),(1381,1153060605781213341),(1387,140203236450505),(1389,972865490979455109),(1392,8560262140434176311432),(1394,5192928265382676990855906528378902),(1396,139103322153120),(1397,69823350833184),(1398,69825498456112),(1400,1153061709319880926),(1402,2150190453584585897409895756611588),(1408,77380661366798127675728034),(1410,139101174251665),(1412,13825794191),(1413,1139529467276443805),(1414,53330676531248),(1415,436900846605959197),(1418,53332622876701),(1419,436891499951816733),(1421,571992889958408224),(1425,1153052362061512877),(1429,414377898519330836),(1435,1144000075715584033),(1438,2398355985747239239697),(1441,85771571437601),(1444,382843355278901268),(1451,108307600261140),(1452,140200685912214),(1453,69825297104947),(1456,14429962406),(1459,69823350931488),(1460,139652338819167),(1461,1044959372659425413),(1463,62870636653085369849487502),(1464,53332153073729),(1473,382841706011574301),(1475,7674566190327676371077),(1477,53332488675393),(1488,68010194893611054185111712),(1491,1153052362061488304),(1492,136904768676053),(1493,4058752127208035762198),(1495,139650863194285),(1496,123314344747336099095494722),(1497,1153052362061652173),(1499,118761685827731),(1506,13356122247),(1508,314470321470415540720478142508),(1511,999919528296767638),(1518,77380587521266241387438240),(1522,9445746394417134690464),(1523,77379554476576516559077533),(1525,972888031169323141),(1529,70428452361209934345814166),(1530,118757994446981),(1536,463922444504735766),(1541,1035937873579024425),(1542,140754468946108),(1558,3837283095438514528273),(1604,70125667436400930337128580),(1615,968389381894357087),(1616,382843355748802580),(1617,1153061709319749822),(1619,1130522268155822230),(1620,53332421550112),(1622,1153060606586691772),(1625,572010485097168925),(1626,572010485097603104),(1631,981897982156210240),(1639,69825296998447),(1640,91883048187080092137390096),(1645,140204712902846),(1647,138552894742660),(1649,14942227534160608165904),(1659,69825297129531),(1660,17248010304),(1666,108312969494662),(1670,106114818867350),(1671,468430992672694351),(1685,14905446628855839596585),(1686,127558852821167),(1691,972895731106521223),(1693,21103644601263457654040081686669410348),(1694,9335169515514481582200),(1699,1117012568382709880),(1701,139654888955999),(1704,54432000286740),(1705,121502545199136),(1711,1153027620096704657),(1714,8560262138234951311495),(1717,999917878962102407),(1719,66498484090639526938181777),(1723,1144032512986611838),(1726,1148538315999994054),(1729,463918595878494230),(1731,436900846606229533),(1741,118761685516436),(1744,569520428118590078569229238409),(1750,1153060607593250989),(1756,118761685827750),(1761,69521204589670402100478086),(1774,972895731307823254),(1777,1153052362329686097),(1780,2072825),(1782,1013427027099844741),(1792,9003002018649834406021),(1793,1022430378534166662),(1799,990910679573217428),(1806,1153061709118496990),(1811,2040033),(1816,69825498677277),(1826,66498889919009148548333701),(1828,972895731106570390),(1831,1139548709065031835),(1833,9002984002601856114836),(1837,999917878962151559),(1846,999917878961815702),(1850,139102651064477),(1852,70125667499474967975755911),(1864,1013428677844263047),(1865,53332622811168),(1873,9445872513887525814292),(1875,9445746397715736690881),(1879,119311306784854),(1883,9445881511201511907504),(1886,436884902144081949),(1887,97867676172351),(1889,1139540462862344349),(1890,53330676531260),(1892,69823350833169),(1900,87970997665813),(1902,53332622778385),(1905,139103322210492),(1906,752158319288533062),(1911,123709958054086),(1913,118760477474949),(1914,118761685328007),(1916,4685896367176086364180),(1918,2040021),(1920,69823350874141),(1921,1144037465621504206),(1923,69825498456124),(1930,69825498619933),(1932,69521536667095274670841990),(1934,140200686010518),(1938,468400752277233669),(1941,851250155071479837),(1956,1071984270166507670),(1961,139104999973084),(1974,1008926177124515936),(1979,122060287959187),(1980,1153060608398721200),(1982,5192923329947888899567644306800796),(1984,8744747577974843482260),(1986,8191327264454791561351),(1987,14430134462),(1990,7933005263191206428817),(2001,118761685516424),(2011,14429864102),(2012,972894628238917765),(2014,972894627567829125),(2015,118757994422408),(2016,954875284611965065),(2017,14905541226988472623148),(2018,1103503968926482582),(2021,4685936917166730846270),(2022,292768064666312721),(2023,8560257638483816398993),(2028,534850247008262334054359171206),(2041,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2614020 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8a224c7b71519 0x1b6417587db07f2 0x174064444b8a2e 0xfc100405d819a) (w 0x116607e8148807f 0x372230c0891bd9 0x119e7df814d024e 0x37222cc12308b1)) (q (w 0x75a238c46700be 0x424236814f0076 0x53e2ca81cf1182 0xccc1cd87431501) (w 0x85453c811b066a 0x119c04080dc83af 0x4039883488db 0x264a1f9c81f07e6))) (q (q (w 0x3e406e447b805e 0x366c5fa880f0903 0x370a243c12b0382 0x4ac19a8f870f36) (w 0x125604082528913 0x125e109812f0669 0x14c46ee8e490391 0x1266047814c8393)) (q (w 0x5340a48ef50901 0xee411044818256 0x218c18186670662 0x22c049808301ba) (w 0x38a1dcc12b0296 0x4ac0e440e382b6 0x7260448fbc82b7 0x1742063c51b018d)))) (q (q (q (w 0x7ec5b5441b8836 0x94a24dc3fb0cc2 0x127629880111dea 0x1252251cf031c1d) (w 0x80224ac0110a62 0x85455544a789ae 0x108225ac12b016e 0x12f67db80150602)) (q (w 0x103620686b315c1 0xcaa25fcfb908cd 0x1e242dc44c589ce 0x135e10a83ee89a7) (w 0x8820bac5b502e9 0x4b433383310562 0xdd400a412d8606 0x9c2158c3350666))) (q (q (w 0xe041808335041a 0x37a44e5437588d6 0x13760fc865088d7 0x137e10a83fb0029) (w 0xf2a271c1230a1d 0x360c4f581a1032e 0x27241a989ca89cf 0x13c62b0846b88d6)) (q (w 0x141610a83fb0edd 0x452284c2b10491 0x1d2446a41158cc2 0x8e611c828a8a1f) (w 0x3df42b5844f1f89 0x84c10a881d0536 0xa4c53184c70666 0xf9c06083290dbe))))) (q (q (q (q (w 0x2b2a149c12b05d6 0x2af419f429b85d6 0x2ec18982b3134e 0x3c7417983b3031a) (w 0xcfe1fc8276831b 0xfac143828f0319 0x12c4138862b0c5a 0x1cfc18081770542)) (q (w 0x241409583b31e3a 0x36448282f106be 0xae4106834281b3 0x12ec29d418d86fe) (w 0x1b741e6878d078e 0xf8a150c5af0ee6 0xd4c48282b98bfa 0x176c4d343439396))) (q (q (w 0x328c514800b05ae 0xdfe1a9862b0f56 0x3db448882d7134d 0x143c1a9837306fe) (w 0x257c1a1837f1eda 0x272c1a983730ee6 0x32fc37c87aa85af 0xc341b982a1078e)) (q (w 0xdfe10b895a8687 0x23241af85c10bb6 0xc341b9800b1012 0x10821e6c23b0686) (w 0xdfa11bc23706ba 0x17041e68cbf1222 0x2c40488c906be 0x8ec1a1830d06e6)))) (q (q (q (w 0x12441af82f08687 0x21b436580bb01e2 0xd7646f853f0266 0x2140d782130275) (w 0x1a740b987d2810b 0x12721bfc06f0c16 0x25c4d0837f0b0a 0x27544d880110032)) (q (w 0xd1c4d840118d96 0xf3622a881c86ff 0xdfc1e6886d02c9 0x1bc4110437f9362) (w 0x3c7439f81770f5a 0x5de1d98b610256 0xdd2110c09710a9 0xa1c19f41398272))) (q (q (w 0x29840f2832c879b 0x14fc1f1c6d711b6 0x3da1f3c2eb07f6 0x3dda1f3c3e7088a) (w 0x374258cbb7098a 0x204044814307de 0xdf411c82928287 0x4ac14d820d075e)) (q (w 0x3041ea8aa28473 0x2d84121873f0e72 0x11540a182390666 0xbac05984b70256) (w 0xf8a149c3e70473 0x1dea1d7c5710d42 0xd7c0f38f7d195a 0x1b5c3a884911656)))))) (q (q (q (q (q (w 0xf8e29f85cb01e2 0x3721f3c1af0fe5 0x5e00b801d0042 0x2c010c5e70bae) (w 0xb5438144bb86e6 0xb560d783e70e32 0x1c0c3fd824b0e3d 0x13161fb895a87cf)) (q (w 0x802263cdad0599 0xf9a287c87d008e 0x238c38043e78d46 0x144e2c5845b026e) (w 0xfe436d82e10e45 0x85a28dc2cd0a2b 0xf7a291c8df12e6 0x16a406e43df8a16))) (q (q (w 0x2eca293c35111fe 0x2c8c15445338d42 0x14f63788a4d0553 0x5a2a0c1cf07d9) (w 0xad615a82e508b6 0x195a172c50b0ecd 0x3a9a2abc5d50c46 0x1b3c00b45658b2a)) (q (w 0x142c2ea80168ad7 0x73c2b286cf0caa 0x1184236450b8b2a 0x11862ca81cf08b2) (w 0x15fc5f283d70ad5 0x2f9c148801687af 0xf2a148c1cf17ca 0x3722b2c3130ff2)))) (q (q (q (w 0x30a2b5c0810112 0x5414484e51612 0x30e04782df04ee 0xa2615881f30809) (w 0x16ea158c3030ad5 0x1a541ed83c703e2 0x3820f8c5af0256 0x11b216fc12301f6)) (q (w 0x10121e3c2fb0bf6 0xb7c07086c70216 0x84c03e824287b7 0x84c09786c680fb) (w 0x90e385895a825f 0x9e0758543004d 0x2aea0f8c86d03e1 0x336c19885ff1aa6))) (q (q (w 0xcac64f44058f6e 0x1cdc2e08fb70c7a 0xd7c3c7879314c6 0x1b7c202839b0796) (w 0x1dcc436812b06ea 0x8ea202c3730f6e 0x101418e846d88d2 0xcfa272c6c310da)) (q (w 0xc0c2b580dd03e6 0xdd41708331092e 0x30a0f9c86d0256 0xb0c45e81bf07f2) (w 0xd84654895514d2 0x237c0f9839b0796 0x9cc34386c3000e 0x13b4436812b06ea))))) (q (q (q (q (w 0x2410884e51342 0x7c4214806a83e7 0x9443687b70bfa 0x1ae0d9800903e6) (w 0x190c2ff84f30a35 0x1704234842f1b0e 0x21b43db800b0476 0x4d409883c683e3)) (q (w 0x169c26e83db05be 0x6cc0f888548263 0xfe4123406b80d6 0x6cc20241358f6e) (w 0x22c20f8c06b1362 0x69c0dd814d011e 0x109c3ea811b026a 0x1a6c3db8773134a))) (q (q (w 0x1d740f885a11362 0x1ae03589931352 0x90c47687b70685 0x1ac4ac89610d36) (w 0xb5a035c06b12d2 0x1ac09ac9cb0f6e 0x3e8c3a2806c80d7 0x15ac2c5812b02a2)) (q (w 0x5a036c62706a2 0xe6c1d441bb88fe 0x1b6036806a83e3 0x1b40f9c0af09d9) (w 0x1e4a036c06b0036 0x1f0c1b986df0042 0x9c41aa8aac848f 0x1a412386f9002e)))) (q (q (q (w 0x91e33e886506e6 0xf7c19fc5e9002d 0x1f0c2c5845b0a26 0xd7c12389730c4e) (w 0x7cc035886d00da 0x113a036c06b0036 0xf7c1a8c745178a 0xf1e2c581511dde)) (q (w 0x189c1edc4750049 0xf7e036806b10da 0x1b41ef801b00c9 0xdcc1a8406d80d6) (w 0x1f0c1e381511dde 0x167c00543518c4e 0x1b41e3c9b10a9e 0xd4435f406d80d6))) (q (q (w 0x1ae036806b0eba 0x1f144e5830d05e1 0xdd4144827680db 0x138c09583f90ad6) (w 0xa2603582eb10da 0x6363e2818d05e1 0xef41a8c05700dd 0x6921efc28900d6)) (q (w 0x1e9c2b68e930a5a 0x23441e981ad12aa 0x25c44d5886d033a 0x264c34d8427134e) (w 0x26a44d282eb0f8a 0x676144806b07be 0x9440fe844b0411 0xa24035819d0766))))))) (q (q (q (q (q (q (w 0xb840fa825a80d7 0x3e8c1dc8375035e 0x1634049886d0256 0x33e41a1419d80d6) (w 0x946436879912d2 0x5c31585df098d 0x1edc1b9844908d2 0xa261b9802084b7)) (q (w 0xee61af823b09d9 0x21b4469846d09d9 0x11ac361805707bf 0x70c0ae4405833a) (w 0x120c200833d13be 0x166c3dc851d090a 0x24c5f58466867b 0xcf427644298386))) (q (q (w 0x10a219ec1af0126 0xcf403544298b36 0x13b219ec19d080a 0xcf60ce833d0506) (w 0x26944d883c1134d 0x8dc23e43c192b6 0x7f4311820906b2 0x1f0c28a81db059a)) (q (w 0x67419e83c10a3a 0x4c6098806b10da 0x5a0cec1b905b5 0xba40e241db8c56) (w 0x9dc239866c838b 0x14dc24581f50db6 0x3adc1ac80170c56 0x21b43e281af05d6)))) (q (q (q (w 0xa1c09c82228413 0x24c27182771a0a 0xecc1f58085035e 0x82422982eb0f8a) (w 0x1ac04281af1d6e 0xbac3e2886d05e2 0xe1c3be406b8262 0x6bc049859b039e)) (q (w 0x4ac26b85088263 0xfec33080db042a 0x162c0958e6c8273 0x8de196800a8447) (w 0x292a14fc215053d 0x1bc43db88d9076a 0x15ac21084de859b 0x3d241978123076e))) (q (q (w 0x1bc41fd82150ce6 0xcbe28b801685b7 0x387439d853d0cc6 0xcf60ab87c30c4e) (w 0x1f143d583d9002d 0x1bc41fd8ba70de2 0x1aa1c3c2eb0f8a 0x1f7c1e543b5853e)) (q (w 0x6fc6b743c1879e 0x10163c0897687b3 0x108633086a50dfd 0x11c2224cf250941) (w 0xecc133444b97ea 0x1a1c4aa885c84cf 0x96c4d044539952 0x101c2a4445b919e))))) (q (q (q (q (w 0x4843c080030a56 0x1c0d080551d26 0x101a02ac849100e 0x14ac43885490b92) (w 0x2752001c00301d6 0x17fc203ccdb074e 0x1fac57a80530346 0x3cc0148b4880a7)) (q (w 0x154029402983d6 0x84400384530736 0x1a144ea405380ae 0x183c66d83a70dde) (w 0x14402581a30bfe 0x16340298233009a 0xe6c436879908b6 0x32a40ac882f1122))) (q (q (w 0xa43f5880d0aa6 0x20b40d984530006 0x2124003839d0742 0xed402b82111fe6) (w 0x4d40d983d10772 0x41054029877a 0x15c108882d00a6 0x11f400b4001903e)) (q (w 0x8b45d881e7099a 0x68402685010c7a 0x4842c683b50236 0x19045d884d50346) (w 0x420385ff0c7a 0x32a422d81590b1a 0x21b40d986c30006 0x201c41780070736)))) (q (q (q (w 0x20b44068ff31092 0x15c108839d0742 0x61da869f0d3a 0xe4e584511385) (w 0xc361800107bd 0x15c1cd80290d3a 0x9046054001876a 0x11d2001c3b50d3e)) (q (w 0x361c1b8402990da 0xef416b81b307a2 0x943db80290bfe 0x8443f4883b0002) (w 0x4d2000c39d00ae 0x12e1b383bd1196 0xf4431e835f0499 0x1edc1de82d70366))) (q (q (w 0x12c01280290bfe 0x6e41e840018002 0xa61b483bd026a 0x12e02b825100dd) (w 0x1144025830d01a9 0x12e3cc8cf910da 0x87c178834506b9 0x25a40bb8b610432)) (q (w 0x33e41da886d0096 0x12e02b806f0f32 0x12c16b83b100d9 0x33e402b806f10da) (w 0xd0c4ea404b8f32 0x21b434e800315ae 0xe3cc8cf9076a 0x12a026c86d0685)))))) (q (q (q (q (q (w 0x3fca000c39b0002 0x5a028c3a1080a 0x2b5c4ac40538efe 0xa840ed405581de) (w 0x1b63db8cdb06e6 0x54206cc7c501b1 0x1f0c31387af0e7a 0x6c0f980010736)) (q (w 0x1aa415440018002 0x1f0c378827b0a22 0x115415a40ef8a3a 0x14a090c9690056) (w 0x302c399873b0ef2 0x21b4313833d0f5e 0x1a640fe87c3076a 0x234077899480a7))) (q (q (w 0x21b434e869f00a6 0x2c3409a4053876a 0x12c077c001077a 0x5661d9896882a3) (w 0x5643cc8cf90099 0x5460a880ef009b 0x5440378b0d1369 0x12a0a8c0090002)) (q (w 0x29b445e404b809a 0xf241af82470dfa 0x153c29781ba809b 0x21b402641a18c4e) (w 0x7cc1da81510002 0x482000c1510012 0x1f0c66d87b10de2 0x13625d81590c4e)))) (q (q (q (w 0x1ba090c6a10679 0x4004804d809a 0x8dc4d0400182a2 0x5461da869f15ae) (w 0x1544b083b30005 0x1a7c34e869910da 0x3bc001c351076a 0x149c60540558002)) (q (w 0x41da869d011a 0x147458040ef80aa 0x3bc378833d132a 0xed434f869910da) (w 0x400d80530f86 0x2f466d400180aa 0xe74229882c80a7 0x16347ec848280ab))) (q (q (w 0x1acc048851f0256 0x14402a804908b6 0x1abc02988df117a 0x84443683c3077e) (w 0x1c16282bf0596 0x6cc02940518d86 0x15622983c080a7 0xed400380090422)) (q (w 0x4ac18c8fce817b 0x3be4d086b30a3e 0x237c45e81b3017a 0x4d4361805100a6) (w 0xb2c1de800910da 0x152028c3b50002 0x22f2029c0070366 0xd7c11d88df01de))))) (q (q (q (q (w 0xe6c0d980530796 0x21b409a80510d86 0xb2c1de80090422 0x92028c3b50002) (w 0x156028886d00da 0x1541c085fd0049 0x12e025805110da 0x1b0c6c385ff08e9)) (q (w 0x11b4469405190da 0x1bc43684ed00a2 0x2402589b50012 0x27543db8f788097) (w 0xc16588b70a3e 0x12c34c869d1816 0xe00082bd076a 0x54427687510599))) (q (q (w 0x12c001869910da 0x12e00585128007 0xa2429185d9067d 0xaf4172804b0b82) (w 0xc1c580010f86 0x6001852710da 0x189c000886d07b5 0xc43681210006)) (q (w 0x6001801b03e6 0x4001801b0099 0x336c0f888d08003 0x26c4436825b08ea) (w 0x2c4d840038002 0x6cc31e85c10002 0x269c001804b8bfe 0x133c67140038002)))) (q (q (q (w 0x8f42528e930782 0x1b9c1cd81b316e2 0x11d45788ca307a6 0x269c4d5886d0f6e) (w 0xc00089a51352 0xe00089b1076a 0x22c45b882ab1bc5 0x1ea41c084a50dbe)) (q (w 0x1edc436839b076e 0x269c0258002809b 0x96c46840038002 0xe6c02689a50752) (w 0x1edc384845115e2 0x12e4d886f110da 0x41da89a70006 0xc00083c68007))) (q (q (w 0x13629980168007 0xc34e804b1351 0x132025c001076a 0x13637887c302ae) (w 0x10e4026804b134d 0x1a7c4d48993129a 0x41da80030d3a 0xbc418689b08007)) (q (w 0xc4ad87c510da 0x256c43681650002 0x34da000c0010006 0x1f141d981771f0e) (w 0x12e2c2815a8007 0x8742bc8a6f14e5 0x1604298812b0126 0x1462ed8016809b)))))))) (q (q (q (q (q (q (q (w 0x202ac1fb04ed 0x7dc66f406d9492 0x16d408180e10642 0x67a05ec12f05f6) (w 0xdfa077c10d0eae 0x43406e40118022 0x12c10a83348207 0x2444000410d8256)) (q (w 0x1b4316862b002e 0x25cc08486e48243 0xe6c1958ec51f6e 0x4ac08682db0af2) (w 0x5c00085310b0a 0x189c4e5862d0c56 0x21b422a812100da 0x4bc0ac810c825f))) (q (q (w 0x43622a80010242 0x48405e83870319 0x2f64368001021a 0x14c42c2810f1ca5) (w 0xafc543410d8b6a 0xa601483a90156 0x244429f801112d1 0x1b4316862b002e)) (q (w 0x171401440118002 0x25542e0848d11be 0x277400881b30c7a 0x244425486270bfe) (w 0x1b4316862b002e 0x4605e80070002 0x432014c2ef04cd 0x18ac00b80010022)))) (q (q (q (w 0x4d4008c06d0c5a 0x362055c06d0c4e 0x2ac03686270022 0x25c47889a08023) (w 0x18b431580170a62 0x42c2801100da 0x1b60d986448023 0x2382055c6111365)) (q (w 0x2f64b589b30d86 0x225a069c0d31365 0x233a06cc0f9020a 0x4364c989a30cba) (w 0x1f434081e7127d 0x51426f80d913ae 0x23c0df86d31aee 0x22fc15e829d052e))) (q (q (w 0xd7c1d082c3079e 0x278442e8299135a 0x33e414d41218022 0x9c090812f92d6) (w 0x17042e48bb113d2 0x4d600889e10c86 0x4d20a8c6670ad5 0x4d632185a50c1e)) (q (w 0x7b402480d90289 0x35dc4f0860510c2 0x6fc17680cd0136 0x13d431b88bf011e) (w 0x4409a84f309fa 0x3b6409041358d0e 0x48409789e88243 0xbb4066809b1aee))))) (q (q (q (q (w 0x170c45f808f037e 0x13cc27e84f50b82 0x1a1c09a86410c7a 0x48600380111366) (w 0xa6a097c10501b9 0x184409041358fa2 0x3f0c66783ce82b7 0x13a0b2c85d1a76)) (q (w 0x1ca439681ef0856 0x142a182750622 0x5941b38a9307a2 0x217444784930c7a) (w 0x1a1c65a864109ea 0x6241fc84bc809f 0x6fc047832501f2 0x33404d816590da))) (q (q (w 0x22a404781bf05da 0x60406081c482ef 0x26c04e8cdf028a 0x4d445e808f118e) (w 0x5dc04dc86d0382 0x13f4027864109e6 0x440ad86fb0c82 0x89a0a2c121000e)) (q (w 0x4d44d8415b9356 0x4840a2815b12b6 0x89c4d94121800e 0x5164b889ab0022) (w 0x268409a822712b1 0x444d1899b12da 0x1f4414941218242 0x444f480bd10da)))) (q (q (q (w 0x484308815b8c6a 0x66c0ca83ec82ef 0x32e0e587d10196 0x232446f808f05da) (w 0x13c27984fd113e 0x5dc37d8641161e 0x484008800702b6 0x44055404f90da)) (q (w 0x26cc39888d08157 0x32c4ad415b8022 0x22c404782ed02b6 0x2ac32084f309fa) (w 0x484027886d1362 0x13e0088121021a 0x15ac06e81050649 0x2ae24b83310606))) (q (q (w 0x4ba065c1b3009d 0xc8c0b2410d81f2 0x4860d8812b1152 0x22f406087150185) (w 0x4ac05584db0136 0x69c09081350362 0x26e02780cb10da 0x1844055c011166d)) (q (w 0x2322061c04f0136 0x21b409985cb096e 0x27dc1818a768197 0x39401e85470232) (w 0x4ac0478325019a 0x69c5a1806d05d2 0x69c065863909e6 0x26c05581b30186)))))) (q (q (q (q (q (w 0x13c04d8591009e 0x4409c84d8809f 0xc94109810c8137 0x84411340ab8a12) (w 0x32e00385610187 0xdb204dc04f0136 0x4d442a40cd8272 0x704055808109ae)) (q (w 0x13c34c812b019a 0x2ae1ff82448103 0x10ba040c09b0101 0x8e204dc6c30272) (w 0x215443680110fa2 0x54426f410d8c6a 0x334175810d042a 0x20602780810136))) (q (q (w 0x256c17580ab0275 0x198410a80db028a 0x2044c9869b1352 0x89a027c04f0d32) (w 0x26e1088081800e 0x2ae1798ebf16b5 0xe7469589ad07a1 0x14c0d984530742)) (q (w 0x2d2029c5610422 0x14c4b5816319f2 0x14e008804f000e 0x104487803f0171) (w 0x1d443ca818b0e76 0xd043dd818a807f 0x3c69680db0082 0x1b743a886610d42)))) (q (q (q (w 0x89c02940b590da 0x3362b08211000e 0x1d4405a8259001d 0x2d619680f70dae) (w 0x21b445484b71179 0x2e414a8a68821b 0x21b43a881e703d2 0x2e413982008243)) (q (w 0xc5c1af836f0da6 0x2e63a881630242 0x3284090c1e906dd 0x9c05c84011692) (w 0x17040b18bb11082 0x99205cc5c90b86 0x1c5c37484230e4a 0x2e636b80b8825f))) (q (q (w 0x4d65e4816914d1 0x2e44b48a991a19 0x190401381a7021a 0x70408640279762) (w 0x81c11840b99152 0x117c11a413b80e2 0x4ec0028a451692 0x4d413981e9004e)) (q (w 0x170c30882291dba 0x8440038bb10b92 0x4bc066812b0ac2 0x4ea013c04f00a6) (w 0x218409a81ed03d2 0x1dac0c78aa6828b 0x18f427c81450a52 0x9c30882290c72))))) (q (q (q (q (w 0x8440278007025e 0xc52013c0530ac2 0x3342090c3130242 0x2134118823303d2) (w 0x14038846300b2 0x1ca43b681210a86 0x20cc447861103de 0x8445d8885d1082)) (q (w 0x17242e181630ac2 0x2d4582896080b3 0x3e40c5412190da 0xe14191809d0046) (w 0x198435080bf01b6 0x4ac090896913aa 0x6c4086402390da 0x13d432081a70046))) (q (q (w 0x1c2e080590c1a 0x9c0668053009e 0x14e30880528047 0x1b6c1cb82bb0e39) (w 0x198435080bf01b6 0x4844b489d505de 0x13cc27e81a70172 0x8c02986390c7a)) (q (w 0x21b409580cd004e 0x4404089a28047 0x9c0748958804f 0x21b42b082110046) (w 0x2aec0958d0c8047 0x30c46487d10652 0x34c09985cb0dae 0x158400380110b82)))) (q (q (q (w 0x33e41f140538046 0x238405e86c313d2 0x8c06580598c6a 0x38c446440b98022) (w 0x184431e81a7096e 0x38c446f40bd90da 0x16402980b9017a 0x1ed2011c0110046)) (q (w 0x93c09a40538692 0x1ba43d140598c22 0x1cfc08f40b98c1a 0xd9c1b08456817b) (w 0x4e44e986111e0e 0x96c4f38987074a 0x21b42e185c900a6 0x28ac48884aa817f))) (q (q (w 0x39d44d740c390da 0xc144c240bf817e 0x2fe02980be819b 0x30c074c73113cd) (w 0x172c4d7810d91ba 0x14c05f85c111ba 0x29a205fc9e500a7 0xd9c1b080b900b2)) (q (w 0x17242e18f07074a 0x262c1a48ba91362 0x1c3416889d513ba 0x332029c053017e) (w 0x21b412d40598746 0xd845e48a008173 0x2e44f38f0706ce 0x17242e189e5130e))))))) (q (q (q (q (q (q (w 0x43205fc5cb11ba 0x17044d789e51cea 0x4361658aec819b 0x10741af83d91176) (w 0x3c4f380471e0e 0x1d4407b800b0dae 0x11e072853f13ca 0x3c1c1af8791016d)) (q (w 0x11c05c89e70d52 0x23744f280530b82 0x2d22023c0cd0b96 0x1b5c00781e70802) (w 0x3344f2875101ee 0x3e32023c9d3008e 0x2fc0664053837e 0x9545344047808e))) (q (q (w 0x11e3fa80468173 0x5a05fc17d1385 0x29a066c50d0a32 0x1f3c31f86550a2e) (w 0x162c0e189e5023f 0x1fd42e080471392 0x4ce5d787208243 0x11fc297855f002d)) (q (w 0x2aec19841458f9e 0x1a4099812b0dba 0xef40a287cf014e 0x1262053c7990b16) (w 0x3c0446e4145839a 0x15da090c7f50242 0x147428b801702ae 0x279c2c5813711c6)))) (q (q (q (w 0x11c3fa89c90242 0x189412b40478b82 0x127406e41218c42 0x3abc51c8e0101fa) (w 0x15844d78a650a62 0x279402389670b82 0x158403c8a8e826f 0x121c0238967026e)) (q (w 0x272409b85cb11ba 0x279209bc04712ce 0x4dc023896707ee 0x162c3ed8290826f) (w 0x11c1b5896882a3 0x30a023c1370fae 0x2a061c37311ea 0x4de4f283731a7a))) (q (q (w 0x161c507891d002d 0x56e436827082af 0xeaa0b2c86d0689 0x21b4644416990da) (w 0x5f643683fc82ef 0x33a0c0c86d1321 0x21b425940cf90da 0x63643684b68313)) (q (w 0x13fa0c7c86d09b5 0x21b430a419590da 0x67e43687068337 0x1542060c86d0181) (w 0x21b418641a390da 0x71643683768377 0xfd20edc86d1609 0x21b42d941ed90da))))) (q (q (q (q (w 0x7c6436857083df 0x1b220f9c86d1375 0x21b418c41f790da 0x82e436839e83fb) (w 0x35210fc86d0f75 0x21b453940d590da 0x4464368110845b 0xbc2058c86d0161)) (q (w 0x21b40a7423790da 0x8f643682c0829f 0xeba120c86d0979 0x21b411c424790da) (w 0x93643683748473 0x132127c86d0571 0xaec356404d90da 0xa34147805d0192))) (q (q (w 0x7446af83eb0182 0xd5a064c7db0a42 0x49472441d1887a 0x7be0f780dc824b) (w 0x9aa128c0fd0ad5 0x11844d742578c5a 0x1e44d7425980f2 0x16407781ee80f3)) (q (w 0x14c42b08eaf095e 0x3abc24e881c80b3 0x3be4cf80790ac2 0x7be1798a7716b5) (w 0x267c03c805901dd 0x30c074405992ce 0x31a061c8dd00b2 0x9340e982e10142)))) (q (q (q (w 0x2792050c12b1f46 0x1242061c9c90186 0x3c402c8369008e 0x30e46e80c3135e) (w 0x1d1419881331819 0x29c4108e490e7a 0xef43e781a113ce 0x30c2c5812b00b2)) (q (w 0x3bcc0fd866e814f 0x3ddc06e87370e82 0x4ac3128e5b1c92 0x29c4f240c38b16) (w 0xdf43e3828a814f 0x5413b812b041a 0x29c04981af05d6 0x564b380a70412))) (q (q (w 0x10b41ea830b16c1 0x1acc0f886d703ca 0x29c4b3818d0fa2 0x259c00a800313ca) (w 0x129a001c0a70b1a 0x1acc206847d0116 0x31e07488dc802b 0x140458480a11309)) (q (w 0x24c095824104ae 0x29c2c68455035e 0x272400180c7077a 0x244143824a8143) (w 0x103423e823b06b2 0x1edc36e853b0f6e 0x26144f283bd0ee6 0x4ac12b85011a8e)))))) (q (q (q (q (q (w 0x115400180c70142 0xe4e480a70b1a 0x2dc2db874105f9 0x28621e858d0256) (w 0x117205bc0a70006 0x276c6be87411a8e 0x1aa421e80b71036 0xe053858d0006)) (q (w 0xc095817f02ad 0x29c0018527014e 0x21ec2b78988816f 0xc28e80b710c6) (w 0x15aa001c0a70b1a 0x29e0a6814901f2 0x2de2d585390415 0x1644f3804705cd))) (q (q (w 0x11c09b8002808f 0x121c4b340479392 0xa02cc58d0006 0x16402340c78886) (w 0x141c21b844680b3 0x10dc3b840e98b1a 0x7f42db858d0a0e 0x4ac25688bb0122)) (q (w 0x31c2c6800313ce 0xc09b8059008e 0x1662c58e90808f 0x162c4f285eb023d) (w 0xe00180470386 0x772023c7d1048d 0xc2411940c78b16 0x178400b40ef840a)))) (q (q (q (w 0x47e52486250242 0x3f02090c1fd0af1 0x7d413b866d0972 0x4ce12f82e10db6) (w 0xb72001c7f50005 0xc4f28137812e 0x86c339838282ff 0x4da0b2c1650dea)) (q (w 0x76c3e541a18006 0xc4de8609133e 0x6ec11b41a18342 0x2940d089e70346) (w 0x26f44f2805714ca 0xf92052c9670006 0x306177809d0182 0x14220d0c20101ed))) (q (q (w 0xfec10a83330562 0x3f607e81028347 0x40e4f387310149 0x267c4f381170149) (w 0x274a0ddc003137a 0x279c30481bb03ae 0x2920ddc003137a 0x2740d041d7933a)) (q (w 0x22ec0df86d30316 0xd7c0dd89e7021a 0x279416e81090be2 0x237400180a503ae) (w 0x45c4e941038206 0x2944cf8103021b 0x40e00189bd13ce 0x10ec388870f08ed))))) (q (q (q (q (w 0x3140be8a8913de 0x1b14089840b0e7a 0x26bc50b85f11616 0x15c4f288dd06be) (w 0xc4de87311e0e 0x40c22a89e7014a 0x1bdc382819a814b 0x1edc00588f5038a)) (q (w 0x26bc4f2810394ca 0xc4de80a500ae 0x44e02b89ae814b 0x15aa081c53f0205) (w 0x13ac5c3417d8246 0x9644e4419b855a 0x26408641a1814a 0xc4de810313ce))) (q (q (w 0x267c0d08967014a 0x84c1fc85088207 0x44c08189e4821b 0x4c2081c003137a) (w 0x5fc08141318fb6 0x5fe3ab83ac8207 0x73c2ad848f0a15 0x26f20d0c7c30b2a)) (q (w 0x2b20ddc00300ae 0xa0404e8b6f00ba 0x1760c58185072a 0x22ec1b483a51679) (w 0x69c0e781cd12ce 0x27605289c90206 0x26bc056cae913c9 0x26f405289c900ae)))) (q (q (q (w 0x23744f3809d0006 0x32617780c8813b 0x1e20c2c1bb135d 0x2944e4899f0342) (w 0x6d41f0810280f3 0x237404e807912ce 0x1b3c24781d880f3 0x44c0e687c30b2a)) (q (w 0x27244de80791176 0x1e6001809d014a 0x272403c81c30159 0x156203cc185014a) (w 0x1d5c08881010416 0x70c0b1849f071e 0x42446085950a7e 0xc09b8078813b))) (q (q (w 0xecc238407993ca 0x23c25f40a589c6 0x12406e408f839a 0x1e5c77e8078815b) (w 0x15c3ee407980f2 0x26ca001c0790006 0x275203cc0030046 0xbc4694101869e)) (q (w 0x2b94600410391be 0xfdc4ae4111884e 0x4de0c8834a8227 0x26fa0b1c4c51361) (w 0x24344d941138226 0x10ac1038684830b 0x44c48681628323 0x158442881d48343))))))))) (q (q (q (q (q (q (q (q (w 0x2be05789be8377 0x2702037c06f1381 0x44d989cd0046 0x444db41c58006) (w 0x444df41d593ae 0x8c4d841d793d2 0x444ae41d98006 0x444e641dd92d6)) (q (w 0x27c02e41e5936a 0x25a204fc01700bb 0xcec42e41f18aba 0x7d658b8cb30c06) (w 0x143a0fdc7e50d05 0x1b5c3a8800f0042 0xe8c33086a101ee 0x17b4028400f8f9e))) (q (q (w 0x275405f88d680a3 0xbd41b28312817f 0x44e08989b48413 0x27320b1c163134d) (w 0x75c089801107ee 0x86e059895c8417 0x264a119c0b312b5 0x84211bc0030046)) (q (w 0x15c4c9423b84de 0x9bc4dc424b932a 0x95e00081fe849b 0x2652105c20b03b9) (w 0x288c3ce425988f6 0xa102c6eb040a 0x444d1402b8056 0x44469425b932a)))) (q (q (q (w 0x44d9425f91c2 0x1a742d6896084cb 0x49c47f844c84cf 0x11ac0d1866b024f) (w 0x35c282813909d2 0x9be057846a84d7 0xe9405f83691f99 0x162c0958145116e)) (q (w 0x2b6a05fc00303aa 0x226053866b0112 0xe62053c26b136d 0x15041eb834d0266) (w 0xfdc0e7813107d6 0xfe40a882eb0fb6 0x29c00880bf12c2 0x270a053c26b0006))) (q (q (w 0x29e053846b0272 0x92205fc1810345 0x68c22281230ad6 0x48e1fd8215053e) (w 0x1bcc06f80c50311 0x35c28281a3017e 0x13c42ca849b0eae 0x9440a640bf814e)) (q (w 0x49c26840c58292 0x141406b84e90346 0x13c400d8561017e 0x40200dc003014e) (w 0xc053801b0ac2 0x6c04d81228037 0x48a04dc53f0cea 0x277400382270a7e))))) (q (q (q (q (w 0x26c01786750036 0x182c1ad409b8006 0x68a053c1c10396 0x26e04d849b12ae) (w 0xbac0d1817d09bd 0x12d4027409b8136 0x40ff84ec817f 0x89c14140d78006)) (q (w 0x1c06b84ed0476 0xc04d86750036 0x37e0e0808881af 0x26c06b804709d9) (w 0x19d400d809b017e 0x5f4062401b8006 0x159c0d2409b897e 0x6cc1528e931096))) (q (q (w 0x8ec003860b1716 0x44205fc003084e 0x3fcc3e1881f1236 0x139c164839b0e56) (w 0x237c4b985530752 0x23c04d88bd0386 0x109c05f846b0b2a 0x8ec4b489e91342)) (q (w 0xbc00d88550202 0x52a047c0970006 0xf341be409b81fa 0x354271856b05d6) (w 0x2fe3e2801b0766 0x1cac3738ee50985 0x30046c18bab0bfe 0x83405f40d5884e)))) (q (q (q (w 0x56406a811b16b2 0x215408089e91342 0xef4001802f0036 0x2a047c097011e) (w 0xe6c65188770822 0x78c46983691d7a 0x26fc005c95d0f6e 0x23c137808f1382)) (q (w 0x2fc1de806e817f 0x5dc04d406f811e 0x24c0d780850826 0x45c037408f8b2e) (w 0xd1c001801b0202 0x26e001802f12d2 0x11ac3af808f1341 0x404110809b08c2))) (q (q (w 0x1bc001801b005e 0x26e4dc8080811f 0x23c137808f00de 0x3b740ed88b2817f) (w 0x257408980d596d2 0x1bc3cc8995017e 0x1be04b808f137e 0x1bc03580571365)) (q (w 0x1d7a047c0030036 0x20404740bf8d36 0x1bc2768283049a 0x45c4c940d78006) (w 0x15c00d8101011e 0xc03784ed0506 0x10a4780815c8223 0xa0c06b83530222)))))) (q (q (q (q (q (w 0x23c037800309da 0x58c05f80b281af 0xef4276810100ae 0x6c037808f01ae) (w 0x26c4e0408f8006 0x6c037806b011e 0x35e047826f0006 0x86c0ed8edd0061)) (q (w 0x1ac5b480030506 0x35c08984ed0036 0xc6001806f011e 0x1ae4d3817111a1) (w 0x121423c84c105a9 0x24c28e81af01d2 0xcbc32d406f8b16 0x23e414852f17ca))) (q (q (w 0x73c07a82eb07d9 0x232206bc3bd1396 0x256a088c007044e 0x18440888731161e) (w 0x69c02685610422 0xc42c680931f46 0x1e2c11684308223 0x24c0a580f9020a)) (q (w 0x1a2089c12b0b1a 0x237c0ab8b6706be 0x69c09588d51192 0x4442c680931f46) (w 0x1ba091c0310226 0x257c48e895f02a6 0x6c0918f0112d2 0x4ac2c680030022)))) (q (q (q (w 0x1be01881130222 0x74c169866500f9 0xc042aa81090776 0x3c0c0f685090e72) (w 0x39240a18213178a 0x12c5248ddd0392 0x161429880c5103a 0x4400d8635009e)) (q (w 0x12e018812b0006 0x52c03ec10d1535 0x158404481430386 0x12c018812b0036) (w 0x1f419240c580de 0x43203ec0310256 0xeea086c0310256 0x199c0718331041a))) (q (q (w 0x152071c3030a72 0x434071889d07f2 0x69c09f8aeb057a 0x162c4af812b00fa) (w 0x44062806f0096 0x38a02ac0030062 0xc008856b0282 0x31402a80310256)) (q (w 0x257c78088d480ab 0x88c78c8db880fb 0xfe40618278818b 0x31425881190086) (w 0x247400d810d103a 0x30e018812b0296 0x4ac00d83930ad5 0x1f406180c58062))))) (q (q (q (q (w 0x162c037804b00aa 0x12c018805500fa 0x3942b2405580de 0x4ac7d1814b034e) (w 0x70c044406f8062 0x44c02581e50b16 0x12e01885610006 0x15ac4d9858500dd)) (q (w 0x4417983031706 0x1be1b480030062 0x79445f858b0289 0xe6c1e58ebd036a) (w 0x97c1b4806f0662 0x158402a81dd0096 0xc409580030022 0xcc41ee828a8097))) (q (q (w 0x16dc106869306fa 0x6bc074824104ee 0x24c0a58fa305d6 0x52c34680558256) (w 0x37c026812b0126 0xc400180110ac2 0x2072026c04b0036 0xc026804f092a)) (q (w 0x13602580310036 0x35a02ac08500a9 0x3e8c1ee83d50472 0xc00880550912) (w 0x1be02580310036 0x3bd42b584b107dd 0x44026805500de 0x12c01880030036)))) (q (q (q (w 0x3e8c04980c4809b 0x1340258031039e 0x6c3e88238809b 0x12c00180310022) (w 0x162c2c6804f1396 0xc018804d0b0a 0xc6084817e8037 0x2acc025c0fd0945)) (q (w 0x13e29f816e809b 0x23240728e930171 0x168c0188e0f00da 0x1c3188f030452) (w 0x81409785ff0036 0x1584108801112c2 0x14c472480030036 0x256452485ff0256))) (q (q (w 0x392402680cb009e 0x4ac00885311492 0x1418a40318006 0x8bc10182070156) (w 0x258409a82c703d2 0x3a4c27b8bb10142 0x6c465a86410c7a 0x8440958011000e)) (q (w 0x6c11486110ac2 0x2d5c03f40058006 0x3e42db85250f16 0x7f4090811d01ca) (w 0x232400288a900a6 0x4ac0088611162a 0xc01880cb12b6 0x6e40fa8284800b))))))) (q (q (q (q (q (q (w 0x256a026c01b000e 0x14027c023044e 0x158410880070062 0x133400e40058006) (w 0x6fc240403182f2 0x1f437e88b5023a 0x257c00d812b074a 0xafc0b54005800a)) (q (w 0x343c4e140558036 0x1be212846501ee 0x15842988b0b03ad 0x3a4c36a407d8006) (w 0x1fe0d980070c82 0x2f3c42e84a90329 0x1fc2ff860f0af6 0xe741b389ad1952))) (q (q (w 0xb2c1e783d10742 0x1e44d98053117e 0x4ac00d800700fa 0x27342b081b30422) (w 0x75a029c0030022 0x392478185590ea6 0x4ac2b085311492 0x85a03ec0030022)) (q (w 0xda403e89b301a6 0x27342b0805304be 0x1dc2029c0030022 0x20c6b585b709c2) (w 0x3e40828079045a 0x273409580d90212 0x1f602980030022 0x1241e583a11141)))) (q (q (q (w 0x84400d800701fa 0x1fe1b480e50ac2 0x1fc4d980d30921 0x39403e825f06d2) (w 0x27342b081b300a6 0x140ee80030022 0x13a002c0030ac2 0x16340e28211000e)) (q (w 0xc00285610b0a 0x7ac11281fa809f 0x170459588711aa2 0x2d436b89c3007e) (w 0x2bac415835f1396 0x8440038b1b16ce 0xe9437e88b5037e 0x28240c98561038a))) (q (q (w 0xfa029c01b134e 0x1bf445a81bf0dae 0x6c4e5895f074a 0x29a41518032807f) (w 0x14a42668a910f3e 0x112400b84030e4e 0x17cc2ef854d0a8e 0xf144e5803f0b82)) (q (w 0xe944d3800706be 0x6c4af8a090326 0x100c17b40338006 0xc4c650882f16b6) (w 0x2824029803300aa 0x6c10880070326 0x257c1d289a71466 0x16142c681c5009e))))) (q (q (q (q (w 0x270a019c561000a 0xc3c4e5813b016a 0x1c1428b670fd6 0x1bf445a81bf0422) (w 0x6c2b081c5074a 0xfe4d380f301d6 0x10d41c680770a89 0x187c30b82f70e4e)) (q (w 0xa8c42d87a30f3e 0x2bd403888ab0fda 0xf14187822f046a 0x844003836706c2) (w 0x3cc07583a50036 0x1de0388a9e80a7 0xbd43b6813719ed 0x100c281407d874a))) (q (q (w 0x64403b84650dd2 0x101443580710856 0x270c03e882b04ba 0xf2416289cb016a) (w 0x3cc01f805300aa 0x1bf445a81bf0066 0x7141088007074a 0x28cc4af801b0b1a)) (q (w 0x161402789a70ac2 0x1c40374033800a 0x22840f385c714d2 0xbd450489cb0806) (w 0x15418b84910e5a 0xda45c180f113be 0xeea01fc01b000e 0xccc19887770432)))) (q (q (q (w 0x1b5c029c0bd0f2a 0xc2037c9cb0ea2 0x1242e085f30bbe 0x39454d89cb00de) (w 0xc64af803f11aa 0x2824003805512f5 0xd7c01840558036 0x39454d804900aa)) (q (w 0x269c01f88d50066 0x714027895f1466 0x84400285850b1a 0xc00885610256) (w 0x194c1ec8016800b 0x67a018c1c30b16 0x98c13484c90e6e 0x18c50a801d0af2))) (q (q (w 0x25400c80591f0a 0x39140c581870062 0x107c02d40338bd6 0x17fc0cc81971dde) (w 0x2d9c1e487a1044a 0x5400d403f874a 0x1d8c3c5804f90c6 0x51c00881570106)) (q (w 0x4ac00181c30b16 0x105c219405b800a 0x22f405b85930062 0x247400d83a50dfa) (w 0x70c2c5812b028e 0x6c1af803306be 0x162c0958147123a 0xfc18b40338386)))))) (q (q (q (q (q (w 0x1ca42b0821100aa 0x27a01fc01b0626 0x2dc2c984170866 0x247451288bd019a) (w 0x70c2c5812b028e 0x6c002805b0066 0xe943688f528067 0xcc2f5812b0b16)) (q (w 0x17ac0474033800a 0x70c2c5863503ae 0x1401980030ac2 0x70c2c584808067) (w 0xcc02ac105000a 0x16e512801a8067 0x1be0198f0111bd 0x8043458689158d))) (q (q (w 0xd5400b8263066e 0x1bb43128da102be 0x2edc7bb83030a72 0x3e34043807b01ba) (w 0x4ac48e801b028e 0x1a40ab40718b16 0x247408f868c80d3 0x1d1a03bc58b0256)) (q (w 0xc0c29c86251c06 0x3bba03ecbb71eee 0x2e1c156819b09de 0x1d4403e8119007a) (w 0x1b44034807701fa 0x162c095891d019a 0x1bf44fa889f00e2 0xf600d8f01074a)))) (q (q (q (w 0x5c5d78201158d 0x18941988bf30d16 0x4b418185390cce 0x1ec06e8bb71eee) (w 0xc008801b006e 0x1a62c5812b123a 0xd7c1e4822b007d 0x1c40728069007a)) (q (w 0xe9437e89f5113e 0xcc037801b1e02 0x158c00d403d800a 0x1a6727807c807f) (w 0x612037c0dd0dda 0xc00880e50c9e 0x1bb43a8806880e3 0x51c03d808701ba))) (q (q (w 0x162c095891d1f1a 0x17041304069839a 0x1a403f89b30922 0x1c402d88bf039a) (w 0x97c1b481ab03ae 0xc0088561007a 0xce01980050b16 0x1d140b08355066d)) (q (w 0x1844c08579030e 0x247400c805900c6 0x162c31a8aa1028e 0x13c0ab403d8256) (w 0x4400d80dd012a 0x4ac2c581470006 0x4c01a8a06809f 0xd601989688027))))) (q (q (q (q (w 0xf401881710129 0xd42f580130036 0x162c095891d028e 0xcc00286351542) (w 0x132439b816c8063 0x281c00e85790082 0x6402c820f00c6 0xc41c88201018e)) (q (w 0xd42f580130036 0x162c095891d028e 0xcc00286351542 0x11bc3c384ca8033) (w 0x1f201ec51d17ba 0x2540e387850f06 0x2e840bd8017007a 0x6406e8bb70dda))) (q (q (w 0xd42f580130062 0x4ac48e801b028e 0x162c01986351542 0x3d4a009c055000a) (w 0x14942a389690b82 0x256c653857901e2 0x4c464884f00c6 0x142c581470066)) (q (w 0x54c5ee40198256 0x162c095863502ae 0xc60198969000a 0x59c07a8be5131d) (w 0x25a4002858b0076 0xc43a8806f0066 0x4ac48e81470032 0x25a40d080f10b16)))) (q (q (q (w 0x4c4648561000a 0x145c1f340198066 0x1b8c07a800f1dc6 0x4c00180110036) (w 0x162c095891d003a 0x25a400280590042 0x7600281cd0066 0x283c010840f02cd)) (q (w 0xcc095815712d2 0xb640b34035800a 0x162c0a540218042 0x4b201dc0050256) (w 0x6c04580dd10c6 0x1b5c0b68da0807b 0xe47798751001e 0x7401d803d012a))) (q (q (w 0x162c00d8019039a 0xcc4b4812b000a 0x4c03b80048033 0x3c227401d8032) (w 0x162c5db8f770c4a 0x25a400e801b000a 0xc1c09640398066 0x4c00d80350232)) (q (w 0x6400e80fd01ca 0x392436b816c806b 0x11402187510042 0x247401a803901ba) (w 0x25a4002858b0256 0xcc00c801d01ca 0xc401c8118800b 0x3f40028037027a)))))))) (q (q (q (q (q (q (w 0x160098019003a 0x18c041806105f1 0x89a009c01b0006 0x664e189d7139e) (w 0x7624184e10b6d 0x1a64008843f0af6 0x8600981290006 0x6c01082cf1815)) (q (w 0x8609480030022 0x218c00cc0070031 0x1a74008808b01ba 0x372018c01b0006) (w 0xc1a019c08b10c6 0x62019c03303a2 0x6600d80030d3a 0x6421e801d1085))) (q (q (w 0xc00880210062 0x4c73c40198d32 0xcc00a40138d32 0x1a6400881570026) (w 0x64095801b0006 0x9c00140138256 0x87c02e804e802b 0x233c0e180a30bd2)) (q (w 0x3c00b85171e02 0x4ac00a8997123a 0x158434f825b0422 0x1a6433080db0746) (w 0x6c00180131816 0x89c12d400f800a 0x844007858d1466 0x1434f8561000e)))) (q (q (q (w 0x282007c0030036 0x99c34e89610022 0x6c002869f12b2 0x237a002c00f0006) (w 0x3e4e58d4b03be 0x127410e803d04a5 0x4ac002858d0a62 0x6a4059800e8027)) (q (w 0x16340de848708aa 0x44009812b000a 0xac002400f8006 0x12a007c00f08aa) (w 0x14c4524849d1c92 0x22c2009c12b0b0a 0x7643088edd03b6 0x4c03c82370046))) (q (q (w 0x1400180110c6a 0x7bc7514015801e 0x100c616401992f2 0x20bc00c82f709f6) (w 0x11c03a89c301de 0xacc45a82550412 0x6343e881db1026 0x8440958005000e)) (q (w 0x3c4cb801b0ac2 0x444e5801302c6 0x141de80150416 0x252009c0030ac2) (w 0x2fd40a6880f0192 0x6c00981cf0b16 0x4e0958005001e 0x1b5c123891304d9))))) (q (q (q (q (w 0x26841d186610fa2 0x4c34c869f1816 0xc00d8005001e 0x140f88002800b) (w 0x4e002826e801f 0x17c47618227001d 0x26fc36b89b9000e 0x3e002846b134a)) (q (w 0x234c02680d512b9 0x26e404b8995001e 0x1423589a5137e 0x7040c6400f8f32) (w 0x270415b800a802b 0x11ac4d289bf001e 0x2e00280af000a 0x14fc235809b04ad))) (q (q (w 0x90c007c003000a 0x14fc18e8003002a 0x3c5400289bf0016 0x14fc4df825708d6) (w 0x2e00180050016 0x2e00586350025 0x11ac4ee808113d1 0xc005802f000a)) (q (w 0x107c4a681008033 0x174c296884b13d6 0x2dc430584f909ea 0x2400280071716) (w 0xd1c00c80030016 0xc005802f13ba 0x6ea00cc00508d6 0x2c00687c31d92)))) (q (q (q (w 0xb2c2f281c30006 0x20dc080400d8036 0x79c23184270eae 0x344d08aa500ea) (w 0x1445e875b1f02 0xbc08483bd0036 0x17940e180030016 0x2af2006c8c10802)) (q (w 0x3404e8757075a 0x6446085e50b2a 0xc00281030212 0x1b3c2ab8016801b) (w 0xb8a00bc7c3047e 0x60c19381550a6a 0xbbc06083e5047a 0x5946968edd117a))) (q (q (w 0x404350866107e2 0x33e43e28609017e 0x25a41a380a7031e 0x2c006802f000a) (w 0x11ac3ab81090006 0x40c0014019800a 0x6600c801d800a 0x3400c814f12d1)) (q (w 0x74001800b005e 0x2c0178346801b 0x102415340198006 0x212407680e70fda) (w 0x159c24988610532 0xda40dc89dd162e 0x6c0048007033a 0x14235800d005e)))))) (q (q (q (q (w 0x7600c80030016 0xc005802f12d1 0x182c0054021803a 0x2002011c00508d6) (w 0x6c00381ad07e6 0x93405f80278016 0x11ac00680190046 0xae001800b000a)) (q (w 0xac4f48cf90051 0xbc01181b7117a 0x64005846b001a 0xc0028021003a) (w 0x5c78081ba8033 0x22f42908595039a 0x2c017800d007e 0x3be2006c0190006))) (q (q (w 0x52422580e50736 0x5cc19c8568802f 0x2944f4401d8236 0x2c0178bf5002e) (w 0x16540e784590006 0x1d5c00e40178032 0x5a42ff835f002e 0x73c28584bf08b2)) (q (w 0xbc006896901ea 0x2c00180190b2a 0x26cc113846a801b 0x1400389ab0002) (w 0xc0058009001a 0x964780806a802f 0x18d400089b3000a 0xc0058009001a)))) (w 0x26408b808c8033 0x44d980050032 0x2c004800d1362 0x5e00b86350006)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,17114497145),(1,983093),(2,1761333),(3,67),(4,66527433515093),(5,6980026421),(6,14295040053),(7,9335061354898268889141),(8,17114521721),(9,6443155509),(10,16980123805),(11,6979854389),(13,434216),(15,1892404),(18,2064436),(19,2576128494387925527131820619374621),(22,140754200231988),(23,139102516093015),(40,139103053717710),(41,5152358510740585540694355104415879),(43,712789),(47,12751806599),(50,14362001460),(51,4362502177),(54,105563586043937),(75,1745097),(84,139104194666697),(86,9798975495),(88,1013430876934676532),(89,139101173915720),(93,1581108),(103,9445872513896452309044),(104,139104932782293),(110,9798992004),(112,1098983872262209588),(123,16980435108),(125,10000425012),(127,12616892456),(128,126458199482470),(131,10537312308),(133,10000310324),(135,14295408692),(138,139103724708036),(146,74961370777936233856270456),(173,12483674284),(177,116554675683392),(186,1144031413408006196),(188,32039928803546089866297350),(235,138546921807958),(238,864760405808562240),(240,118210990178439),(242,1008875593884500054),(249,12819341489),(251,109413353537668),(252,11073388584),(256,774709854475821097),(264,876630),(265,11208286248),(275,572015433302425665),(281,9335007330944126877760),(289,7896161332229927927872),(290,1044931881714614312),(292,1044926384022028328),(293,117661972889672),(295,140204712845364),(300,9335016381576574042184),(301,900789202827526216),(306,116556689252436),(318,1139537163924963430),(319,4295393308),(321,1139528367697559616),(367,134153304694836),(381,1466420),(382,127008761307337),(383,134151425646644),(397,103365100077108),(398,1139528367697264668),(399,1098981675118002228),(419,16913178696),(433,14905446628856040898589),(444,116009483796532),(445,139100906020916),(452,14429839412),(500,1116974079905038388),(508,1908776),(524,122407133819733020048932868),(525,118211795263540),(528,139103724740809),(544,1044962122311213191),(546,139649050722388),(565,15034138720),(617,77682818935635853102784564),(630,16913187028),(677,140204713124056),(723,2007092),(733,134153036398644),(750,1153060604707446836),(780,9335034403677772824780),(812,120960709206068),(814,572010484694515741),(821,10134519894),(843,1089588),(853,1144053402029162524),(859,16979828788),(867,11141300276),(870,139103322054832),(894,35738288988177),(943,4685941425714831745097),(971,16711843924),(992,14295728180),(1003,2040001),(1018,2040023),(1084,1139547607807819828),(1149,140754468438203),(1195,105563250786368),(1289,15906537556),(1305,119303454769224),(1310,9003029042996780089491),(1415,436900846605959197),(1421,571992889958408224),(1459,69823350931488),(1619,1130522268155822230),(1666,108312969494662),(1714,8560262138234951311495),(1811,2040033),(1941,851250155071479837),(2021,4685936917166730846270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2614020 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x543af80270639 0x26c412189ab0466 0x5c0b18609000a 0x2400680011366) (w 0x962004c00b0006 0x2434f8005012e 0xd1c29f801b0006 0x6c00180090d3e)) (q (w 0x2434f824a8017 0x14001800b0036 0xa0c00789a4801b 0x18d4004869f0166) (w 0x14001800b0036 0x1dd451e8794801f 0x341430c82870606 0x3dc17e84150402))) (q (q (w 0x1d4402b8a13022a 0x110400584ed0842 0x14080800d0cc2 0x1a64001801b0d3a) (w 0x3c00940038012 0x2c00284ed0006 0x4409581748007 0x492002c003021e)) (q (w 0x106c028800501a2 0x942c285310cb2 0xbc03240058006 0x260018005004a) (w 0xc3e485990059 0x1f0479588dc8017 0x2e001800b0d6e 0xc005810f07d1)))) (q (q (q (w 0xde4269831a801b 0x1664016854b088a 0x43c29f800b001a 0x178c058400b8006) (w 0xc005846b0b2a 0x2c43c89668017 0x2ec01280050012 0xdec47d40058006)) (q (w 0xc03240098006 0x9240f9805e8017 0x361fc8213048a 0x42c07d80ad02f1) (w 0xc7a007c00301ca 0xc2d340118006 0x5600182fa8027 0x177200bc0030b75))) (q (q (w 0xc06740198006 0x7600186968037 0x1ada010c0030d55 0xc36340238006) (w 0xa6001827e804f 0x7a015c00301c1 0xc012401f8006 0xb60018106804b)) (q (w 0x2ea017c00303f1 0xc03340318006 0xd600183888067 0x3fa01bc00305fd) (w 0xc16f40398006 0xe001824e8077 0x1b3400c82af02b5 0x663e780090152))))) (q (q (q (q (w 0x272201ec265135d 0x7744b3403f83ca 0x7401b80dc8083 0xbc006802f0026) (w 0x89c4d3400d8072 0x26cc4b885610422 0x6a017c0050006 0x162c01a81f7194e)) (q (w 0x4c00e866b0076 0x1f3c0048561002a 0x26c41de802f0013 0x7dc241401b800a) (w 0x28cc35980910a3e 0x1bf445a801d0076 0x5400983a5044e 0x342b08211077a))) (q (q (w 0x74a017c455000e 0x3740fb81e11aca 0x74011803b0b1a 0xd635980150026) (w 0x8c42e080730831 0x80c1b1804900a6 0x235406e80e503ce 0x1b5c0088017004e)) (q (w 0x74011866b0076 0x89c5b3899706be 0x8441de80150026 0x6c3cc8b1b0ac2) (w 0xbc003800d0066 0x46012800d0d3a 0x1c00882271385 0x4600f85610422)))) (q (q (q (w 0xcc011865d11b9 0x444f289c90036 0x190c27a800e8023 0xd42e5802b04b6) (w 0x4c010801d0cd6 0xfc1088033077a 0x6c00280010ac2 0x62b0801103ae)) (q (w 0x44f2800313cd 0xef400440018022 0x63fa8001004a 0x15c4d582270079) (w 0x11ac0058007000a 0x15c3cb40038002 0x400580050006 0x647e589928007))) (q (q (w 0x9f401e83a50c3a 0x7c00284ed00ae 0x389c00180010016 0xc44ad40018006) (w 0x2c3a001c001000a 0x1844016802900da 0x744ab895f0056 0xc00080130062)) (q (w 0xc400489688007 0xe00580030002 0x25844b3869d0485 0x7c00285610062) (w 0x102003c001001a 0xc00380010062 0x25743fa8003800e 0x144ad80570002)))))) (q (w 0x187d70002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h15 h28 h44 h58 h59 h62 h64 h76 h91 h92 h114 h120 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,Z1712,Z2383⟩,⟨⟨(R u76 Z175 76),Z3773,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1104 85),Z1868,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z492,Z3998,Z492,Z492⟩,(R u121 (R u91 Z1274 91) 121),(R Z2034 u56 56),Z2851⟩,⟨⟨Z714,Z4092,Z714,Z714⟩,Z1538,Z2251,Z3186⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R u65 Z32 65),(R u65 Z32 65)⟩,Z985,Z1770,Z2409⟩,⟨⟨Z289,Z3898,Z289,Z289⟩,(R u21 Z1141 21),(R u101 Z1896 101),(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4019,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,(R Z1338 u92 92),(R u120 Z2057 120),(R u120 Z2910 120)⟩,⟨⟨(R u15 Z743 15),(R Z4112 u62 62),(R u15 Z743 15),(R u15 Z743 15)⟩,(R u15 Z1561 15),Z2270,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3604,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,Z1801,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z379 u136 136),Z3941,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1188,(R u101 Z1937 101),(R u120 Z2692 120)⟩,⟨⟨(R u76 Z606 76),Z4038,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u21 Z1456 21),Z2124,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z815 76),Z4132,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1609,Z2329,Z3297⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),(R (R Z1839 u44 44) u164 164),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z447 65),Z3960,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1221 120),(R u101 Z1986 101),(R u120 Z2795 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4072,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1501,Z2170,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4160,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1647,Z2366,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z957 u27 27),(R Z1737 u50 50),Z2388⟩,⟨⟨(R u76 Z181 76),Z3820,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1108 85),(R u37 Z1875 37),Z2630⟩,⟨⟨(R u76 Z498 76),Z4004,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1293,Z2044,(R u120 Z2892 120)⟩,⟨⟨Z721,Z4098,Z721,Z721⟩,Z1542,Z2255,Z3200⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,Z1774,Z2416⟩,⟨⟨(R u15 Z308 15),Z3903,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1156 85),Z1905,(R u120 Z2679 120)⟩,⟨⟨(R u76 Z547 76),Z4023,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u91 Z1379 91),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R u15 Z779 15),Z4117,(R u15 Z779 15),(R u15 Z779 15)⟩,(R u15 Z1573 15),(R u37 Z2285 37),Z3257⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,(R Z1039 u92 92),Z1811,Z2475⟩,⟨⟨Z403,Z3946,Z403,Z403⟩,Z1196,(R u101 Z1941 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4043,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,(R u21 Z1467 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨⟨Z819,Z4138,Z819,Z819⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2340,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),Z1845,(R u114 Z2588 114)⟩,⟨⟨Z466,Z3984,Z466,Z466⟩,Z1225,(R u101 Z1996 101),Z2823⟩,⟨⟨Z683,(R Z4077 u62 62),Z683,Z683⟩,Z1512,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨Z894,(R Z4167 u62 62),Z894,Z894⟩,(R Z1655 u92 92),Z2370,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3471,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u114 Z1752 114),(R u15 Z2392 15)⟩,⟨⟨(R u76 Z185 76),Z3825,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1112 85),(R u37 Z1885 37),(R Z2642 u123 123)⟩,⟨⟨Z502,Z4008,Z502,Z502⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2048,(R u120 Z2899 120)⟩,⟨⟨(R u15 Z728 15),Z4102,(R u15 Z728 15),(R u15 Z728 15)⟩,Z1546,Z2260,Z3207⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1013 u28 28) u148 148),Z1785,(R Z2432 u79 79)⟩,⟨⟨Z359,Z3907,Z359,Z359⟩,(R u85 Z1166 85),(R u37 Z1911 37),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨(R u76 Z592 76),Z4028,(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u121 Z2093 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u15 Z786 15),(R Z4122 u62 62),(R u15 Z786 15),(R u15 Z786 15)⟩,(R u91 Z1584 91),(R u101 Z2304 101),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1045 21),Z1815,Z2482⟩,⟨⟨(R u1 Z414 1),Z3950,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1213,(R u37 Z1960 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u15 Z619 15),(R Z4048 u62 62),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u85 Z1481 85),Z2154,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z823,Z4149,Z823,Z823⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2353 u62 62),(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z151,Z3742,Z151,Z151⟩,(R u85 (R Z1075 u69 69) 85),Z1853,(R u114 Z2592 114)⟩,⟨⟨Z478,Z3990,Z478,Z478⟩,Z1229,(R u101 Z2000 101),(R u120 Z2837 120)⟩,⟨⟨Z690,Z4081,Z690,Z690⟩,(R Z1525 u62 62),Z2205,(R Z3129 u62 62)⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),Z2374,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z979 91),(R u114 Z1757 114),Z2399⟩,⟨⟨(R Z272 u5 5),Z3870,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1891 101),Z2647⟩,⟨⟨Z510,(R Z4014 u62 62),Z510,Z510⟩,Z1331,Z2052,(R u120 Z2906 120)⟩,⟨⟨(R u15 Z733 15),Z4107,(R u15 Z733 15),(R u15 Z733 15)⟩,Z1551,(R u76 Z2265 76),Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,Z1797,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z372,Z3913,Z372,Z372⟩,(R u85 Z1170 85),(R u101 Z1932 101),(R u114 Z2688 114)⟩,⟨⟨(R u76 Z598 76),Z4033,(R u76 Z598 76),(R u76 Z598 76)⟩,Z1447,(R u121 Z2106 121),(R u121 Z2934 121)⟩,⟨⟨Z793,Z4127,Z793,Z793⟩,(R u91 Z1597 91),(R u101 Z2316 101),Z3293⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1053 21),Z1822,Z2486⟩,⟨⟨(R u65 Z440 65),Z3955,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1217 120),(R u37 Z1970 37),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R Z643 u5 5),Z4067,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1490 85),Z2166,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4156,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1640,Z2359,Z3309⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3749,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1081 21),Z1859,Z2606⟩,⟨⟨(R u76 Z486 76),Z3994,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1256 u27 27),Z2022,(R u120 Z2841 120)⟩,⟨⟨Z700,Z4085,Z700,Z700⟩,Z1532,(R Z2220 u123 123),(R u121 Z3143 121)⟩,⟨(R u114 Z924 114),(R u101 (R u65 Z1692 65) 101),Z2379,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,Z1723,Z2385⟩,⟨⟨(R u76 Z176 76),Z3774,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1105 85),Z1869,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z495,Z3999,Z495,Z495⟩,(R u121 (R u91 Z1277 91) 121),(R Z2035 u56 56),Z2858⟩,⟨⟨Z718,Z4093,Z718,Z718⟩,Z1539,Z2252,Z3188⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3505,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,Z1771,Z2411⟩,⟨⟨Z291,Z3899,Z291,Z291⟩,(R u21 Z1142 21),(R u101 Z1898 101),(R u114 Z2675 114)⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z4020,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,Z1339,Z2059,(R u120 Z2911 120)⟩,⟨⟨(R (R u15 Z746 15) u143 143),Z4113,(R (R u15 Z746 15) u143 143),(R (R u15 Z746 15) u143 143)⟩,Z1562,Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1036 u92 92),Z1808,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z400,Z3942,Z400,Z400⟩,Z1190,(R u101 Z1938 101),Z2700⟩,⟨⟨(R u76 Z609 76),Z4039,(R u76 Z609 76),(R u76 Z609 76)⟩,(R u21 Z1458 21),Z2135,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z816 76),Z4134,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1614,Z2330,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R (R Z1842 u44 44) u164 164),(R u114 Z2579 114)⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,Z1222,(R u101 Z1987 101),(R u114 Z2796 114)⟩,⟨⟨Z671,Z4073,Z671,Z671⟩,Z1503,Z2185,(R (R Z3101 u92 92) u123 123)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4161,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1648,Z2367,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z962 u27 27),Z1749,(R u15 Z2389 15)⟩,⟨⟨(R u76 Z182 76),Z3821,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1109 85),(R u37 Z1876 37),Z2636⟩,⟨⟨(R u76 Z499 76),Z4005,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1294,(R u120 Z2045 120),(R u120 Z2893 120)⟩,⟨⟨Z723,(R Z4099 u62 62),Z723,Z723⟩,Z1543,(R u76 Z2256 76),Z3204⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1001,Z1775,Z2420⟩,⟨⟨(R Z323 u5 5),Z3904,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1157 85),(R u37 Z1906 37),(R u120 Z2680 120)⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z4024,(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,(R u91 Z1381 91),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R u15 Z780 15),Z4118,(R u15 Z780 15),(R u15 Z780 15)⟩,(R Z1575 u27 27),(R u37 Z2287 37),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1040 u92 92),Z1812,Z2476⟩,⟨⟨Z404,Z3947,Z404,Z404⟩,Z1199,Z1957,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4044,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R Z1470 u157 157),(R (R Z2142 u58 58) u170 170),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u76 Z820 76),(R Z4139 u62 62),(R u76 Z820 76),(R u76 Z820 76)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2342,Z3302⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),Z1846,(R u114 Z2589 114)⟩,⟨⟨Z469,Z3987,Z469,Z469⟩,(R u120 Z1226 120),(R u101 Z1997 101),Z2824⟩,⟨⟨Z684,Z4078,Z684,Z684⟩,Z1514,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z897,(R Z1657 u92 92),Z2371,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z970 91),Z1753,Z2394⟩,⟨⟨(R u76 Z187 76),Z3854,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1128,(R u37 (R Z1888 u5 5) 37),(R Z2644 u123 123)⟩,⟨⟨Z503,Z4011,Z503,Z503⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2049 120),(R u120 Z2900 120)⟩,⟨⟨(R u15 Z729 15),Z4103,(R u15 Z729 15),(R u15 Z729 15)⟩,Z1547,Z2261,Z3208⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1014 u28 28) u148 148),Z1788,(R Z2434 u79 79)⟩,⟨⟨Z363,Z3908,Z363,Z363⟩,(R u85 Z1167 85),(R u37 Z1912 37),(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨(R u76 Z593 76),Z4029,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u121 Z2096 121),(R u121 Z2931 121)⟩,⟨⟨(R u15 Z787 15),Z4123,(R u15 Z787 15),(R u15 Z787 15)⟩,(R u91 Z1586 91),(R u101 Z2310 101),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1046 21),Z1817,Z2483⟩,⟨⟨(R u1 Z420 1),Z3951,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,(R u37 Z1961 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u15 Z621 15),Z4049,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u85 Z1482 85),Z2161,(R u121 Z2978 121)⟩,⟨⟨(R Z827 u79 79),Z4151,(R Z827 u79 79),(R Z827 u79 79)⟩,Z1634,(R Z2354 u62 62),Z3306⟩⟩,⟨⟨⟨Z157,Z3743,Z157,Z157⟩,Z1076,Z1854,(R u114 Z2593 114)⟩,⟨⟨Z479,Z3991,Z479,Z479⟩,Z1235,Z2011,(R u120 Z2838 120)⟩,⟨⟨(R Z692 u142 142),Z4082,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1527,Z2211,(R u121 Z3132 121)⟩,⟨Z921,(R u37 (R u1 Z1672 1) 37),Z2375,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z980 91),(R u114 Z1758 114),(R u15 Z2400 15)⟩,⟨⟨Z284,Z3871,Z284,Z284⟩,(R u21 Z1132 21),(R u101 Z1892 101),Z2655⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R Z1335 u92 92),(R u120 Z2053 120),(R u120 Z2907 120)⟩,⟨⟨(R u15 Z735 15),Z4108,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1553,(R u76 Z2267 76),Z3231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,Z1798,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R Z375 u136 136),Z3915,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1171 85),(R u101 Z1933 101),(R u114 Z2689 114)⟩,⟨⟨(R u76 Z600 76),Z4035,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u21 Z1449 21),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨Z797,Z4128,Z797,Z797⟩,(R Z1603 u79 79),(R u101 Z2317 101),Z3294⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3651,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1057 21),Z1824,Z2487⟩,⟨⟨(R u65 Z441 65),Z3956,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1218 120),(R u37 Z1971 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z650,Z4068,Z650,Z650⟩,(R u85 Z1493 85),Z2167,(R u121 Z2982 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4157,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1641,Z2361,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3756,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1082 21),Z1865,Z2610⟩,⟨⟨(R u76 Z488 76),Z3995,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u121 (R u91 Z1265 91) 121),Z2024,(R u120 Z2842 120)⟩,⟨⟨Z705,Z4086,Z705,Z705⟩,Z1533,(R Z2221 u123 123),(R u121 Z3144 121)⟩,⟨(R u114 Z925 114),(R u101 (R u65 Z1698 65) 101),Z2380,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R u1 Z6 1),(R u1 Z6 1)⟩,Z943,Z1727,(R u15 Z2386 15)⟩,⟨⟨Z177,Z3816,Z177,Z177⟩,(R u85 Z1106 85),Z1870,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u76 Z496 76),Z4000,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1280 121),Z2042,(R u120 Z2887 120)⟩,⟨⟨Z719,Z4094,Z719,Z719⟩,Z1540,(R u76 Z2253 76),Z3197⟩⟩,⟨⟨⟨Z35,Z3506,Z35,Z35⟩,Z990,Z1772,Z2413⟩,⟨⟨(R Z296 u69 69),Z3900,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1901 101),(R u114 Z2676 114)⟩,⟨⟨(R u76 Z542 76),Z4021,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1340 u92 92),Z2064,(R u57 Z2923 57)⟩,⟨⟨(R (R u15 Z748 15) u143 143),Z4114,(R (R u15 Z748 15) u143 143),(R (R u15 Z748 15) u143 143)⟩,(R u15 Z1563 15),(R u37 Z2278 37),(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u92 92),Z1809,Z2464⟩,⟨⟨Z401,Z3943,Z401,Z401⟩,Z1193,(R u101 Z1939 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4040,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R u21 Z1462 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨Z817,Z4135,Z817,Z817⟩,Z1620,Z2333,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R (R Z1843 u44 44) u164 164),(R u114 Z2583 114)⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,(R u120 Z1223 120),(R u101 Z1988 101),(R u114 Z2797 114)⟩,⟨⟨Z677,Z4074,Z677,Z677⟩,Z1506,Z2188,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4165 u62 62),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1653 u92 92),Z2368,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3447,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z967 91),(R u114 Z1750 114),Z2390⟩,⟨⟨Z183,Z3823,Z183,Z183⟩,(R u85 Z1110 85),(R u37 Z1879 37),Z2639⟩,⟨⟨(R u76 Z500 76),Z4006,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1296,Z2046,(R u120 Z2894 120)⟩,⟨⟨(R u15 Z725 15),(R Z4100 u62 62),(R u15 Z725 15),(R u15 Z725 15)⟩,Z1544,(R u76 Z2258 76),Z3205⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1010 u28 28) u148 148),Z1782,Z2425⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3905,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1158 85),(R u37 Z1907 37),Z2682⟩,⟨⟨(R u91 Z554 91),Z4025,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1384 91),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R u15 Z781 15),Z4119,(R u15 Z781 15),(R u15 Z781 15)⟩,(R u91 Z1580 91),(R u37 Z2296 37),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1041 u92 92),Z1813,Z2477⟩,⟨⟨Z405,Z3948,Z405,Z405⟩,(R Z1205 u56 56),Z1958,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4045,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,(R u85 Z1475 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨⟨(R u76 Z821 76),Z4140,(R u76 Z821 76),(R u76 Z821 76)⟩,(R (R Z1630 u64 64) u160 160),Z2344,Z3303⟩⟩,⟨⟨⟨Z139,Z3694,Z139,Z139⟩,(R u85 Z1069 85),Z1847,(R u114 Z2590 114)⟩,⟨⟨Z476,Z3988,Z476,Z476⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R Z2829 u56 56)⟩,⟨⟨Z687,Z4079,Z687,Z687⟩,Z1517,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R Z906 u50 50),(R Z1658 u92 92),Z2372,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z971 91),(R u114 Z1754 114),(R u15 Z2395 15)⟩,⟨⟨Z190,Z3866,Z190,Z190⟩,Z1129,(R u101 Z1889 101),(R Z2645 u123 123)⟩,⟨⟨Z504,Z4012,Z504,Z504⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2050,(R u120 Z2902 120)⟩,⟨⟨(R u15 Z730 15),Z4104,(R u15 Z730 15),(R u15 Z730 15)⟩,Z1548,(R u76 Z2262 76),Z3209⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1015 u28 28) u148 148),Z1791,Z2435⟩,⟨⟨Z364,Z3909,Z364,Z364⟩,(R u85 Z1168 85),(R u37 Z1913 37),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R u76 Z595 76),Z4031,(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u121 Z2100 121),(R u121 Z2932 121)⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,Z1588,(R u101 Z2311 101),Z3291⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1050 21),Z1818,Z2484⟩,⟨⟨(R Z429 u137 137),Z3952,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u120 Z1215 120),(R u37 Z1962 37),(R (R (R Z2774 u50 50) u56 56) u62 62)⟩,⟨⟨(R u15 Z622 15),Z4065,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u85 Z1487 85),Z2164,(R u121 Z2979 121)⟩,⟨⟨Z830,(R Z4152 u62 62),Z830,Z830⟩,Z1635,Z2356,(R u120 Z3307 120)⟩⟩,⟨⟨⟨Z160,Z3745,Z160,Z160⟩,(R u21 Z1077 21),Z1855,Z2594⟩,⟨⟨(R Z480 u12 12),Z3992,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u57 Z1242 57),Z2016,(R u120 Z2839 120)⟩,⟨⟨(R Z695 u142 142),Z4083,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1529,(R Z2217 u123 123),(R u121 Z3137 121)⟩,⟨(R u114 Z922 114),(R u37 (R u1 Z1677 1) 37),Z2377,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,Z1760,(R u15 Z2401 15)⟩,⟨⟨Z287,Z3872,Z287,Z287⟩,(R u21 Z1133 21),(R u101 Z1894 101),Z2656⟩,⟨⟨(R u15 Z525 15),Z4016,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1336 u92 92),(R u120 Z2054 120),(R u120 Z2908 120)⟩,⟨⟨(R u15 Z736 15),Z4109,(R u15 Z736 15),(R u15 Z736 15)⟩,(R u15 Z1556 15),(R u76 Z2268 76),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1022,Z1799,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z376 u136 136),(R Z3916 u62 62),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1182,(R u101 Z1934 101),(R u120 Z2690 120)⟩,⟨⟨(R u76 Z602 76),Z4036,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u21 Z1452 21),Z2112,(R u121 Z2940 121)⟩,⟨⟨(R Z803 u12 12),Z4130,(R Z803 u12 12),(R Z803 u12 12)⟩,Z1606,(R u101 Z2322 101),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1825,Z2488⟩,⟨⟨(R u65 Z443 65),Z3958,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,(R u37 Z1972 37),(R u120 Z2793 120)⟩,⟨⟨Z663,Z4069,Z663,Z663⟩,Z1496,Z2168,Z3052⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4158 u62 62),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1642,Z2362,Z3313⟩⟩,⟨⟨⟨Z173,Z3765,Z173,Z173⟩,(R Z1102 u150 150),Z1866,Z2613⟩,⟨⟨(R u76 Z489 76),Z3996,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u121 Z1268 121),Z2029,Z2849⟩,⟨⟨Z709,Z4089,Z709,Z709⟩,Z1536,(R Z2222 u123 123),(R u121 Z3150 121)⟩,⟨(R u114 Z927 114),(R u101 (R u65 Z1703 65) 101),Z2381,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R u1 Z7 1),(R u1 Z7 1)⟩,Z946,(R Z1735 u50 50),Z2387⟩,⟨⟨(R u76 Z178 76),Z3817,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1107 85),(R u37 Z1873 37),Z2627⟩,⟨⟨(R u76 Z497 76),Z4003,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1288,(R u120 Z2043 120),(R u120 Z2889 120)⟩,⟨⟨Z720,Z4097,Z720,Z720⟩,Z1541,Z2254,Z3199⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,Z1773,Z2414⟩,⟨⟨(R Z298 u69 69),Z3901,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1154 u151 151),(R u101 (R Z1904 u69 69) 101),(R u114 Z2677 114)⟩,⟨⟨(R u91 (R u76 Z546 76) 91),Z4022,(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,(R u91 Z1378 91),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z777,Z4115,Z777,Z777⟩,(R u15 Z1569 15),(R u37 Z2284 37),Z3247⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,Z1810,Z2472⟩,⟨⟨Z402,Z3944,Z402,Z402⟩,Z1194,(R u101 Z1940 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z613 76),Z4041,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u21 Z1464 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z818,Z4136,Z818,Z818⟩,(R (R Z1627 u28 28) u160 160),Z2336,Z3300⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R (R Z1844 u44 44) u164 164),(R u114 Z2586 114)⟩,⟨⟨Z465,Z3983,Z465,Z465⟩,(R u120 Z1224 120),(R u101 Z1995 101),Z2806⟩,⟨⟨Z678,Z4076,Z678,Z678⟩,Z1511,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z883,Z4166,Z883,Z883⟩,(R Z1654 u92 92),Z2369,Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3449,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,Z1751,(R u15 Z2391 15)⟩,⟨⟨(R u76 Z184 76),Z3824,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1111 85),(R u37 Z1880 37),(R Z2641 u123 123)⟩,⟨⟨(R u76 Z501 76),Z4007,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1305,(R u120 Z2047 120),(R u120 Z2896 120)⟩,⟨⟨(R u15 Z727 15),Z4101,(R u15 Z727 15),(R u15 Z727 15)⟩,Z1545,(R u76 Z2259 76),Z3206⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1011 u28 28) u148 148),Z1783,(R Z2430 u79 79)⟩,⟨⟨Z354,Z3906,Z354,Z354⟩,(R u85 Z1159 85),(R u37 Z1910 37),Z2683⟩,⟨⟨(R u91 Z558 91),Z4027,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u15 Z785 15),Z4121,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1583,(R Z2299 u173 173),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),Z1814,Z2481⟩,⟨⟨(R u1 Z408 1),Z3949,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1206 u56 56),(R u37 Z1959 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4047,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,(R u85 Z1478 85),Z2152,(R u121 Z2976 121)⟩,⟨⟨(R u76 Z822 76),Z4148,(R u76 Z822 76),(R u76 Z822 76)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2347,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,(R u85 Z1073 85),Z1848,(R u114 Z2591 114)⟩,⟨⟨Z477,Z3989,Z477,Z477⟩,(R u120 Z1228 120),(R u101 Z1999 101),(R Z2830 u56 56)⟩,⟨⟨Z689,Z4080,Z689,Z689⟩,(R Z1524 u62 62),Z2201,(R u57 Z3124 57)⟩,⟨(R Z908 u50 50),Z1659,Z2373,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,(R u114 Z1755 114),(R u15 Z2398 15)⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,(R u21 Z1130 21),(R u101 Z1890 101),(R Z2646 u123 123)⟩,⟨⟨Z505,(R Z4013 u62 62),Z505,Z505⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2051 120),(R u120 Z2903 120)⟩,⟨⟨(R u15 Z731 15),Z4105,(R u15 Z731 15),(R u15 Z731 15)⟩,Z1550,(R u76 Z2264 76),Z3210⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,Z1796,Z2437⟩,⟨⟨Z370,Z3911,Z370,Z370⟩,(R u85 Z1169 85),(R u37 Z1914 37),(R u114 Z2687 114)⟩,⟨⟨(R u76 Z596 76),(R Z4032 u62 62),(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R u91 Z1393 91) u123 123),(R u121 Z2102 121),(R u121 Z2933 121)⟩,⟨⟨Z792,Z4126,Z792,Z792⟩,(R u91 Z1592 91),(R u101 Z2313 101),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1052 21),Z1819,Z2485⟩,⟨⟨(R u65 Z434 65),Z3954,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,(R u37 Z1969 37),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R u15 Z634 15),Z4066,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u85 Z1488 85),Z2165,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4153,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1636,Z2358,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3746,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1078 21),Z1857,Z2600⟩,⟨⟨(R Z481 u12 12),Z3993,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 Z1245 57),Z2020,(R u120 Z2840 120)⟩,⟨⟨(R Z697 u142 142),Z4084,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1530,(R Z2219 u123 123),(R u121 Z3138 121)⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),Z2378,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z982 91),Z1765,(R u15 Z2402 15)⟩,⟨⟨Z288,Z3896,Z288,Z288⟩,(R u21 Z1140 21),(R u101 Z1895 101),Z2667⟩,⟨⟨(R u15 Z530 15),Z4017,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1337 u92 92),(R u120 Z2056 120),(R u120 Z2909 120)⟩,⟨⟨(R u15 Z741 15),Z4111,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1557,(R u76 Z2269 76),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1027,Z1800,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z377 u136 136),Z3917,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1187,(R u101 Z1936 101),(R u120 Z2691 120)⟩,⟨⟨(R u76 Z604 76),Z4037,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u21 Z1455 21),Z2117,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z814 76),(R Z4131 u62 62),(R u76 Z814 76),(R u76 Z814 76)⟩,Z1608,Z2325,Z3296⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z1831,(R Z2511 u50 50)⟩,⟨⟨(R u65 Z446 65),(R Z3959 u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1220,(R u101 Z1985 101),(R u120 Z2794 120)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4070,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1500,Z2169,(R Z3099 u123 123)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4159 u62 62),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1646,Z2365,Z3317⟩⟩,⟨⟨⟨Z174,Z3769,Z174,Z174⟩,(R u85 Z1103 85),Z1867,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z491,Z3997,Z491,Z491⟩,(R u121 Z1271 121),(R Z2032 u56 56),Z2850⟩,⟨⟨Z713,Z4090,Z713,Z713⟩,Z1537,Z2250,Z3155⟩,⟨(R u114 Z929 114),(R u101 (R u65 Z1704 65) 101),Z2382,Z3390⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
