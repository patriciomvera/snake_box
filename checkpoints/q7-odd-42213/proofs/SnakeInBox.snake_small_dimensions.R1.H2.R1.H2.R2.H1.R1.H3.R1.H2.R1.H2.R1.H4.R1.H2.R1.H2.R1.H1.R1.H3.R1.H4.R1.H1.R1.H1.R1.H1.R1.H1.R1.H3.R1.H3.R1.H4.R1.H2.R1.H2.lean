import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2755598 : Store4 := (node (node (node (node (node (lf 286727) (lf 4362592289) (lf 3383707) (lf 286727)) (node (lf 5838725143) (lf 12249124497688531337228) (lf 3539297) (lf 5838725143)) (node (lf 125905692598437) (lf 1827035) (lf 10603749406) (lf 125905692598437)) (node (lf 106114751733905) (lf 66527500738601) (lf 12885737536) (lf 106114751733905))) (node (node (lf 13221601413) (lf 1630403) (lf 3309867) (lf 13221601413)) (node (lf 981871590655615122) (lf 7449862223) (lf 3359091) (lf 981871590655615122)) (node (lf 57727112241161) (lf 14295867549) (lf 835619) (lf 57727112241161)) (node (lf 1396149973036711958) (lf 139104127590573) (lf 1925187) (lf 1396149973036711958))) (node (node (lf 4899020805) (lf 1630279) (lf 3350935) (lf 4899020805)) (node (lf 35736342749213) (lf 14027448465) (lf 85771570872336) (lf 35736342749213)) (node (lf 7315267629) (lf 14966972575) (lf 138549740404776) (lf 7315267629)) (node (lf 35738221977629) (lf 1007699) (lf 14227914836) (lf 35738221977629))) (node (node (lf 6493974569610265067656) (lf 114912455598217) (lf 3391829) (lf 6493974569610265067656)) (node (lf 123705863954577) (lf 22817710162) (lf 98966515908636) (lf 123705863954577)) (node (lf 12819226791) (lf 15839568036) (lf 13422362678) (lf 12819226791)) (node (lf 139101174472861) (lf 8389599329) (lf 15301656676) (lf 139101174472861)))) (node (node (node (lf 1204359) (lf 106115691421857) (lf 3490073) (lf 1204359)) (node (lf 47832446984211) (lf 1679557) (lf 3539301) (lf 47832446984211)) (node (lf 125906229436549) (lf 16980386011) (lf 123155906297886) (lf 125906229436549)) (node (lf 3691421747) (lf 1007723) (lf 13422362691) (lf 3691421747))) (node (node (lf 4764803079) (lf 55530236715013) (lf 3391797) (lf 4764803079)) (node (lf 1286173) (lf 14027448463) (lf 3408249) (lf 1286173)) (node (lf 97318121824421) (lf 1008926177527169180) (lf 11274731560) (lf 97318121824421)) (node (lf 12953493673) (lf 1958095) (lf 16913031292) (lf 12953493673))) (node (node (lf 4899282953) (lf 56630687883271) (lf 3342661) (lf 4899282953)) (node (lf 6509830175) (lf 123709085556881) (lf 9664225296) (lf 6509830175)) (node (lf 15906250925) (lf 1585320401457250336) (lf 13087703092) (lf 15906250925)) (node (lf 68723570810909) (lf 679987) (lf 15033172054) (lf 68723570810909))) (node (node (lf 7674638256168252833928) (lf 972891882211819656) (lf 3539285) (lf 7674638256168252833928)) (node (lf 123708011454609) (lf 118761551593620) (lf 13087506460) (lf 123708011454609)) (node (lf 35737416572945) (lf 57731273252903) (lf 15301640246) (lf 35737416572945)) (node (lf 1564735) (lf 211114555015232) (lf 138553766936676) (lf 1564735)))) (node (node (node (lf 872488965) (lf 12953460897) (lf 3522845) (lf 872488965)) (node (lf 18790744086) (lf 1679501) (lf 3506535) (lf 18790744086)) (node (lf 56628540153895) (lf 16980336797) (lf 138549069316126) (lf 56628540153895)) (node (lf 1387141674136125476) (lf 68726792429645) (lf 704579) (lf 1387141674136125476))) (node (node (lf 9597689991) (lf 97926681079912863791333380) (lf 3359031) (lf 9597689991)) (node (lf 6936696433977169445004) (lf 16040845519) (lf 3539321) (lf 6936696433977169445004)) (node (lf 792726454291169416) (lf 1826911) (lf 109962437656616) (lf 792726454291169416)) (node (lf 8254906427) (lf 16040960177) (lf 125357748158536) (lf 8254906427))) (node (node (lf 756683911430455428) (lf 109964519030918) (lf 3457353) (lf 756683911430455428)) (node (lf 53328528777233) (lf 15101206673) (lf 123154966773776) (lf 53328528777233)) (node (lf 15906218125) (lf 6913040483) (lf 123157382692916) (lf 15906218125)) (node (lf 139101174472891) (lf 2072701) (lf 1925206) (lf 139101174472891))) (node (node (lf 117108525670547) (lf 1794253) (lf 3490135) (lf 117108525670547)) (node (lf 417827) (lf 1540278906820018198) (lf 125354795368476) (lf 417827)) (node (lf 106114751783057) (lf 13208364209916567142438) (lf 16912449590) (lf 106114751783057)) (node (lf 11732417495893935505438) (lf 3227907) (lf 16912449638) (lf 11732417495893935505438)))) (node (node (node (lf 10000343173) (lf 581699) (lf 3522857) (lf 10000343173)) (node (lf 10404369013426501148690) (lf 6376005711) (lf 3244399) (lf 10404369013426501148690)) (node (lf 88859811084653856798556166) (lf 16980385997) (lf 12885426211) (lf 88859811084653856798556166)) (node (lf 12685058213) (lf 15906676909) (lf 15301640259) (lf 12685058213))) (node (node (lf 1122313) (lf 117111478853765) (lf 3162431) (lf 1122313)) (node (lf 8191210140627843104918) (lf 123709085573321) (lf 3441021) (lf 8191210140627843104918)) (node (lf 10994736881380318609442) (lf 15101321435) (lf 125355600674856) (lf 10994736881380318609442)) (node (lf 104466222637210) (lf 130857723101360) (lf 138551887888456) (lf 104466222637210))) (node (node (lf 96217938927759) (lf 12101532526851584983048) (lf 3293515) (lf 96217938927759)) (node (lf 6510092321) (lf 6107619411) (lf 138548129792016) (lf 6510092321)) (node (lf 7449468967) (lf 13134568226422340206628) (lf 138550545711156) (lf 7449468967)) (node (lf 106115557138589) (lf 16980484285) (lf 15033221216) (lf 106115557138589))) (node (node (lf 810733704834072708) (lf 1925339) (lf 3318163) (lf 810733704834072708)) (node (lf 55528894308389) (lf 14564360392) (lf 92369580261406) (lf 55528894308389)) (node (lf 11879686313) (lf 66527500755017) (lf 116561118134336) (lf 11879686313)) (node (lf 12819325087) (lf 3350935) (lf 16912449656) (lf 12819325087))))) (node (node (node (node (lf 9518817198302440767492) (lf 4362575905) (lf 3375385) (lf 9518817198302440767492)) (node (lf 3691175943) (lf 14027432133) (lf 3391845) (lf 3691175943)) (node (lf 125906229469349) (lf 1794203) (lf 13087522846) (lf 125906229469349)) (node (lf 12953460905) (lf 66527500509225) (lf 15772155968) (lf 12953460905))) (node (node (lf 13221666949) (lf 1613893) (lf 3326251) (lf 13221666949)) (node (lf 981886983952629915) (lf 14027448519) (lf 3391859) (lf 981886983952629915)) (node (lf 10920940892388331929636) (lf 16980287645) (lf 983075) (lf 10920940892388331929636)) (node (lf 1396146124410372118) (lf 9298226494919463764140) (lf 983107) (lf 1396146124410372118))) (node (node (lf 2751602697) (lf 56630151028807) (lf 3375425) (lf 2751602697)) (node (lf 53328528793629) (lf 123709085556937) (lf 86871082516496) (lf 53328528793629)) (node (lf 4094009381) (lf 1008928926708908190) (lf 12080037940) (lf 4094009381)) (node (lf 68723839311925) (lf 1007667) (lf 15772319828) (lf 68723839311925))) (node (node (lf 7674638247921714299016) (lf 972891882211819716) (lf 3424597) (lf 7674638247921714299016)) (node (lf 123708011454623) (lf 186922681647172) (lf 10469425180) (lf 123708011454623)) (node (lf 12819226767) (lf 129757741613220) (lf 14227767350) (lf 12819226767)) (node (lf 103915996946589) (lf 8389599297) (lf 15301697636) (lf 103915996946589)))) (node (node (node (lf 1597575) (lf 12953575601) (lf 3522841) (lf 1597575)) (node (lf 47832447049751) (lf 15906480325) (lf 3359079) (lf 47832447049751)) (node (lf 810742502202318980) (lf 15101288605) (lf 125354929586206) (lf 810742502202318980)) (node (lf 3959873587) (lf 1941739) (lf 13423370312) (lf 3959873587))) (node (node (lf 2617434119) (lf 55531042086981) (lf 3424565) (lf 2617434119)) (node (lf 1279055281468424204) (lf 14966972615) (lf 3449251) (lf 1279055281468424204)) (node (lf 11342766245) (lf 1135030266031145116) (lf 105564391079976) (lf 11342766245)) (node (lf 1474728) (lf 1958063) (lf 116561655005256) (lf 1474728))) (node (node (lf 110510650499207) (lf 98530627489893313900199942) (lf 3211591) (lf 110510650499207)) (node (lf 2214830097) (lf 15101206729) (lf 13087408144) (lf 2214830097)) (node (lf 15906218149) (lf 15101321425) (lf 109963242962996) (lf 15906218149)) (node (lf 68723570745373) (lf 1666398938913718322) (lf 15301640278) (lf 68723570745373))) (node (node (lf 3422740499) (lf 972891882211803272) (lf 3359063) (lf 3422740499)) (node (lf 864779649745649808) (lf 52232641372183) (lf 116558702215196) (lf 864779649745649808)) (node (lf 11215908654132681342992) (lf 13208364209916567371846) (lf 835638) (lf 11215908654132681342992)) (node (lf 35738356211743) (lf 211114554818624) (lf 876646) (lf 35738356211743)))) (node (node (node (lf 4630585349) (lf 869299194305052832) (lf 3211559) (lf 4630585349)) (node (lf 18790662152) (lf 15906480269) (lf 3539303) (lf 18790662152)) (node (lf 56628540203047) (lf 15101239501) (lf 11274616867) (lf 56628540203047)) (node (lf 169328817643570) (lf 68726792429613) (lf 1597526) (lf 169328817643570))) (node (node (lf 13355786375) (lf 117111747322053) (lf 3408183) (lf 13355786375)) (node (lf 1302559) (lf 8781650092566125265038) (lf 3187075) (lf 1302559)) (node (lf 368675) (lf 53332690001951) (lf 116559507521576) (lf 368675)) (node (lf 12819341499) (lf 16040730801) (lf 13422608456) (lf 12819341499))) (node (node (lf 95118293082253) (lf 113263053914246) (lf 3490121) (lf 95118293082253)) (node (lf 53330676293661) (lf 5839167571) (lf 9664512016) (lf 53330676293661)) (node (lf 4228259887) (lf 1876069) (lf 125356405981236) (lf 4228259887)) (node (lf 103916399665309) (lf 8389615677) (lf 983126) (lf 103916399665309))) (node (node (lf 117110136283283) (lf 1925325) (lf 3539287) (lf 117110136283283)) (node (lf 811043) (lf 1540282755446259734) (lf 10469818396) (lf 811043)) (node (lf 12953460911) (lf 66527500755045) (lf 12885450816) (lf 12953460911)) (node (lf 12953575611) (lf 3252619) (lf 983147) (lf 12953575611)))) (node (node (node (lf 11074084997) (lf 680003) (lf 3195179) (lf 11074084997)) (node (lf 102815008792731) (lf 7449747535) (lf 3285391) (lf 102815008792731)) (node (lf 11275657350) (lf 15101173917) (lf 704547) (lf 11275657350)) (node (lf 12148056213) (lf 16980484301) (lf 15302418532) (lf 12148056213))) (node (node (lf 2751537159) (lf 125907571875973) (lf 3211583) (lf 2751537159)) (node (lf 8191210140627843104910) (lf 14027448521) (lf 3383707) (lf 8191210140627843104910)) (node (lf 1433773) (lf 15101321423) (lf 11275124776) (lf 1433773)) (node (lf 1548349) (lf 130857723101360) (lf 14227783764) (lf 1548349))) (node (node (lf 113810124972175) (lf 12101532530700077023240) (lf 3457357) (lf 113810124972175)) (node (lf 106113677910173) (lf 5839151123) (lf 86871887822876) (lf 106113677910173)) (node (lf 7449600047) (lf 13134550210374361710628) (lf 12885426230) (lf 7449600047)) (node (lf 139101174472885) (lf 16980476092) (lf 15772418144) (lf 139101174472885))) (node (node (lf 3691175955) (lf 1053962173398220994) (lf 3342687) (lf 3691175955)) (node (lf 55528088969221) (lf 15034163400) (lf 98966650126366) (lf 55528088969221)) (node (lf 106114751766673) (lf 66527500754985) (lf 12885606464) (lf 106114751766673)) (node (lf 12819226783) (lf 3416479) (lf 12819226783) (lf 12819226783))))) (node (node (node (node (lf 1106053) (lf 11806208975238779502624) (lf 3408153) (lf 1106053)) (node (lf 5838659591) (lf 1712333) (lf 3424613) (lf 5838659591)) (node (lf 125905424130181) (lf 14967070875) (lf 116558836432926) (lf 125905424130181)) (node (lf 11879653521) (lf 909419) (lf 12885884992) (lf 11879653521))) (node (node (lf 13221798021) (lf 55530505183301) (lf 3326257) (lf 13221798021)) (node (lf 981886983818403986) (lf 14966989007) (lf 3252619) (lf 981886983818403986)) (node (lf 10920940888539839889416) (lf 16980222109) (lf 16912449571) (lf 10920940888539839889416)) (node (lf 1396149973036613654) (lf 1957999) (lf 1597560) (lf 1396149973036613654))) (node (node (lf 4899086345) (lf 56630687899719) (lf 3547567) (lf 4899086345)) (node (lf 2214846481) (lf 14027432137) (lf 9664118800) (lf 2214846481)) (node (lf 11879686309) (lf 1843297) (lf 105565196386356) (lf 11879686309)) (node (lf 33538661785629) (lf 811091) (lf 14228062292) (lf 33538661785629))) (node (node (lf 7674638256168252850316) (lf 936859236700815496) (lf 3473749) (lf 7674638256168252850316)) (node (lf 106113677893777) (lf 186922681647172) (lf 105563585773596) (lf 106113677893777)) (node (lf 8781505959783715618958) (lf 15369535652) (lf 704566) (lf 8781505959783715618958)) (node (lf 139100905971885) (lf 8389402689) (lf 15772450916) (lf 139100905971885)))) (node (node (node (lf 1597587) (lf 12953575585) (lf 3195163) (lf 1597587)) (node (lf 47832446984199) (lf 13758931085) (lf 3408231) (lf 47832446984199)) (node (lf 1026915284316102788) (lf 16980336853) (lf 10604036126) (lf 1026915284316102788)) (node (lf 3691405331) (lf 1958123) (lf 14227767363) (lf 3691405331))) (node (node (lf 4764917767) (lf 55531042021381) (lf 3506485) (lf 4764917767)) (node (lf 1279055281669775372) (lf 16040714439) (lf 3473785) (lf 1279055281669775372)) (node (lf 97318121808009) (lf 1135030266031079580) (lf 11274838056) (lf 97318121808009)) (node (lf 1573032) (lf 16040714415) (lf 13422477384) (lf 1573032))) (node (node (lf 110512261111943) (lf 98531217785703672605851654) (lf 3293511) (lf 110512261111943)) (node (lf 4362346525) (lf 123709085524113) (lf 116557896908816) (lf 4362346525)) (node (lf 12684992653) (lf 15101206689) (lf 116560312827956) (lf 12684992653)) (node (lf 106115557187765) (lf 25233924200) (lf 835670) (lf 106115557187765))) (node (node (lf 5570224147) (lf 12175328519692063703106) (lf 3408215) (lf 5570224147)) (node (lf 303139) (lf 1540282755446358086) (lf 10469687324) (lf 303139)) (node (lf 106114751783081) (lf 13208364209916567371814) (lf 1925174) (lf 106114751783081)) (node (lf 34638576148511) (lf 3162371) (lf 1925222) (lf 34638576148511)))) (node (node (node (lf 4630814725) (lf 1597507) (lf 3309863) (lf 4630814725)) (node (lf 153933775552520) (lf 1695823) (lf 3162479) (lf 153933775552520)) (node (lf 56628540137479) (lf 16980386005) (lf 12080021539) (lf 56628540137479)) (node (lf 169328347856932) (lf 16980484325) (lf 15033172035) (lf 169328347856932))) (node (node (lf 10134610055) (lf 125907840344261) (lf 3506487) (lf 10134610055)) (node (lf 52231030448159) (lf 1712209) (lf 3219847) (lf 52231030448159)) (node (lf 385059) (lf 52232909938719) (lf 11274993704) (lf 385059)) (node (lf 12685107355) (lf 15973843152) (lf 15772221512) (lf 12685107355))) (node (node (lf 918828892453707908) (lf 1646665) (lf 3195211) (lf 918828892453707908)) (node (lf 4362346513) (lf 6107603027) (lf 15771762704) (lf 4362346513)) (node (lf 7449485359) (lf 57731139018789) (lf 12080431156) (lf 7449485359)) (node (lf 139100906021045) (lf 8389500989) (lf 16912449622) (lf 139100906021045))) (node (node (lf 99516339626117) (lf 1794255) (lf 3211615) (lf 99516339626117)) (node (lf 1351717) (lf 123709622493385) (lf 10469965852) (lf 1351717)) (node (lf 11879702673) (lf 57731273498697) (lf 13087801408) (lf 11879702673)) (node (lf 12953575599) (lf 3293443) (lf 1925240) (lf 12953575599)))) (node (node (node (lf 13221568645) (lf 811075) (lf 3244331) (lf 13221568645)) (node (lf 120409073901723) (lf 6375989319) (lf 3342703) (lf 120409073901723)) (node (lf 11678310534) (lf 16980385949) (lf 15033172003) (lf 11678310534)) (node (lf 103366241058964) (lf 16980484269) (lf 835651) (lf 103366241058964))) (node (node (lf 4899020807) (lf 7822338331541218279556) (lf 3277119) (lf 4899020807)) (node (lf 1318945) (lf 15101206735) (lf 3178881) (lf 1318945)) (node (lf 128655344124076) (lf 15101321375) (lf 15771959336) (lf 128655344124076)) (node (lf 33539064504349) (lf 15973613744) (lf 123159530176596) (lf 33539064504349))) (node (node (lf 783713206245908614) (lf 12101532530700077006856) (lf 3260753) (lf 783713206245908614)) (node (lf 123705863954589) (lf 1744981) (lf 10469269532) (lf 123705863954589)) (node (lf 12819243183) (lf 130307497435301) (lf 548918) (lf 12819243183)) (node (lf 106115557073053) (lf 1958111) (lf 15033368672) (lf 106115557073053))) (node (node (lf 5838659603) (lf 5436448837) (lf 3490145) (lf 5838659603)) (node (lf 55528894341157) (lf 1794139) (lf 10603642910) (lf 55528894341157)) (node (lf 12953460909) (lf 57731273269289) (lf 123158187999296) (lf 12953460909)) (node (lf 1581121) (lf 3514795) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1597573) (lf 12953575613) (lf 3473689) (lf 1597573)) (node (lf 5838921751) (lf 15906513101) (lf 3457381) (lf 5838921751)) (node (lf 125906229502117) (lf 15101288661) (lf 10603905054) (lf 125906229502117)) (node (lf 12953460881) (lf 876643) (lf 138551351017536) (lf 12953460881))) (node (node (lf 1543577607) (lf 55531042054213) (lf 3375413) (lf 1543577607)) (node (lf 981886983952621714) (lf 16040730831) (lf 3375481) (lf 981886983952621714)) (node (lf 10920940892388331929608) (lf 1135030266031145164) (lf 98967321215016) (lf 10920940892388331929608)) (node (lf 11437260579116744491030) (lf 1648378493627121710) (lf 16912449603) (lf 11437260579116744491030))) (node (node (lf 40134926016521) (lf 56630687948871) (lf 3178821) (lf 40134926016521)) (node (lf 4362346527) (lf 15101206733) (lf 105562780467216) (lf 4362346527)) (node (lf 12685025453) (lf 6510338081) (lf 12080144436) (lf 12685025453)) (node (lf 68723570810925) (lf 811059) (lf 138552693194836) (lf 68723570810925))) (node (node (lf 7674638256168252850312) (lf 972888033719779464) (lf 3490133) (lf 7674638256168252850312)) (node (lf 123708011454621) (lf 22817710148) (lf 10469531676) (lf 123708011454621)) (node (lf 1450033) (lf 57731273482311) (lf 15033172022) (lf 1450033)) (node (lf 139100905971869) (lf 8120967233) (lf 15301804132) (lf 139100905971869)))) (node (node (node (lf 106662426886276) (lf 12953559217) (lf 3490077) (lf 106662426886276)) (node (lf 153933775552520) (lf 1941709) (lf 3457383) (lf 153933775552520)) (node (lf 1368103) (lf 14698586269) (lf 10604183582) (lf 1368103)) (node (lf 1482805) (lf 1941613) (lf 14228676692) (lf 1482805))) (node (node (lf 4765048839) (lf 97926090784102505085681668) (lf 3522869) (lf 4765048839)) (node (lf 12684861595) (lf 13893165199) (lf 3506553) (lf 12684861595)) (node (lf 11342749833) (lf 1135030265628426396) (lf 13087604776) (lf 11342749833)) (node (lf 4228358203) (lf 16040960209) (lf 123158724870216) (lf 4228358203))) (node (node (lf 110512261177481) (lf 113812943986823) (lf 3342663) (lf 110512261177481)) (node (lf 6509830173) (lf 14027399313) (lf 9664380944) (lf 6509830173)) (node (lf 15906349229) (lf 1013431976446263456) (lf 12080300084) (lf 15906349229)) (node (lf 106115557187741) (lf 8389615675) (lf 876630) (lf 106115557187741))) (node (node (lf 99516339626131) (lf 1695949) (lf 3473751) (lf 99516339626131)) (node (lf 319523) (lf 1540282755446358038) (lf 123155772080156) (lf 319523)) (node (lf 11879702697) (lf 13208337187768711561254) (lf 983094) (lf 11879702697)) (node (lf 34638307647519) (lf 3187075) (lf 983142) (lf 34638307647519)))) (node (node (node (lf 9463472261) (lf 565315) (lf 3457321) (lf 9463472261)) (node (lf 18790744072) (lf 5436465223) (lf 3211631) (lf 18790744072)) (node (lf 88858040197222780681601030) (lf 15101239453) (lf 442403) (lf 88858040197222780681601030)) (node (lf 169328817643556) (lf 15906676941) (lf 15033983072) (lf 169328817643556))) (node (node (lf 13355835527) (lf 125908377215173) (lf 3522871) (lf 13355835527)) (node (lf 52231030431767) (lf 12396644407632502259728) (lf 3416479) (lf 52231030431767)) (node (lf 876591) (lf 12913153249393756454942) (lf 123156577386536) (lf 876591)) (node (lf 12819325083) (lf 15973843120) (lf 13422755912) (lf 12819325083))) (node (node (lf 87420906365063) (lf 12101532530700077023300) (lf 3244363) (lf 87420906365063)) (node (lf 6509830161) (lf 5704933395) (lf 9664659472) (lf 6509830161)) (node (lf 4228243495) (lf 13134568226422340206660) (lf 12080578612) (lf 4228243495)) (node (lf 106115557138605) (lf 1711436586065690684) (lf 125359358771296) (lf 106115557138605))) (node (node (lf 117110136283269) (lf 1925327) (lf 3277151) (lf 117110136283269)) (node (lf 55528357437477) (lf 15034163412) (lf 138548935098396) (lf 55528357437477)) (node (lf 106114751766697) (lf 57731273498665) (lf 109964048269376) (lf 106114751766697)) (node (lf 12953575583) (lf 3326211) (lf 16913358972) (lf 12953575583)))) (node (node (node (lf 11074117765) (lf 1614019) (lf 3260715) (lf 11074117765)) (node (lf 120409073868947) (lf 7449731143) (lf 3482023) (lf 120409073868947)) (node (lf 1384489) (lf 16980287693) (lf 15301640227) (lf 1384489)) (node (lf 1396149973036711974) (lf 15906480301) (lf 1597542) (lf 1396149973036711974))) (node (node (lf 2751537157) (lf 8412670172895966150788) (lf 3326271) (lf 2751537157)) (node (lf 2214846493) (lf 123709085573265) (lf 3342721) (lf 2214846493)) (node (lf 3288703013) (lf 14967070879) (lf 11275272232) (lf 3288703013)) (node (lf 68723570860085) (lf 15839396016) (lf 125358553464916) (lf 68723570860085))) (node (node (lf 927837191354310790) (lf 114912455614601) (lf 3375445) (lf 927837191354310790)) (node (lf 106113677910161) (lf 186922681647172) (lf 92369446043676) (lf 106113677910161)) (node (lf 16040468655) (lf 15839568068) (lf 1597494) (lf 16040468655)) (node (lf 139101174472877) (lf 15973728446) (lf 138553498501216) (lf 139101174472877))) (node (node (lf 3691241495) (lf 5167947789) (lf 3514795) (lf 3691241495)) (node (lf 55528894275589) (lf 6376087635) (lf 105563719991326) (lf 55528894275589)) (node (lf 11879686289) (lf 66527500738633) (lf 125357211287616) (lf 11879686289)) (node (lf 4362592317) (lf 3547567) (lf 4362592317) (lf 4362592317))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d22fdc24505d9 0xb4c17745fd8646 0x7cc0fa813c8bff 0x180e25b84828c03) (w 0x100c200846b05e5 0xccc1794605812a 0x18260c481928c0f 0x68a305c4bb08d5)) (q (w 0x10c2306c36f078e 0x1846201860f8976 0x184e0c480910342 0x100a30ac0870121) (w 0xf2417746178c16 0x186e0c481a08c33 0xb4c170461d8116 0x1dc11c82e88c3f))) (q (q (w 0x18860e081928473 0x154a303c0810c0d 0x16fa311c559072a 0xdaa312c5c7072a) (w 0x12ec22f462786a2 0x38c2c2446b88d6 0x592314c5dd0a1e 0x12841e541658756)) (q (w 0x12ac21544a18802 0x123c24f846e8857 0x18ae307842688df 0xd7a316c4b708c1) (w 0x11fc23e462f872a 0x118e255846288fb 0x9a2318c3730bad 0x12d420646338596)))) (q (q (q (w 0x5de0bb813c881b 0x103a31ac1890329 0x11e422c43fd87fa 0x103e09c826d0842) (w 0x77c1c683ab0279 0x11661ed83b703a2 0xe5431bc3ab076d 0x4e41fc84228c73)) (q (w 0x10a425b84a88847 0x99c14182688c77 0x18f625b842884d3 0x10b22d2c5a5001d) (w 0x65431fc46708fe 0xb92320c18905c6 0x11fc23346438792 0x191631684a888cf))) (q (q (w 0x4e2245c4bb0915 0xa2c1da44218842 0xe740bc83be8977 0x140e281800e8c8f) (w 0x12e2215c42b0971 0x8dc1b244ab8956 0x129625283f08c93 0x192e0ea81e50279)) (q (w 0x9b400184a508ad 0x12960c4819e88af 0xd5a1fbc3f907ed 0x118424182df078a) (w 0x11fc23843f987f6 0x6ec1094483886a 0x193e16982ec8c9b 0x5261de81490769))))) (q (q (q (q (w 0x68a328c3b50746 0x11fc22946538906 0x102e1ff840a88a7 0x89c16f4655812e) (w 0x118e23184b88caf 0xfc61f983f10005 0xedc1de82870745 0x2e604d80b887e7)) (q (w 0x106225cc0430129 0xffc21b441987fe 0xffe1ff842e886f 0x107409c442f8c6a) (w 0x19661e3819e883b 0x4f20e6c1cd0279 0xd820e9c1e303a6 0x12dc20241e3872a))) (q (q (w 0x127c22844298852 0x11841734451880e 0x1fc0d2465b87f6 0x184630880948cbb) (w 0xa32fc62d0809 0xb821f6c3ef07da 0x2421f7c3fb08c2 0x127c20b43fb81b2)) (q (w 0xbc2203c407082f 0x21c330c6150c2e 0x194c178466385a6 0xb8432f80908ca7) (w 0x199e32f82e08ccb 0x692334c043099d 0xb4c332466b83d6 0x19be04084fc8cdb)))) (q (q (q (w 0x252338c1890345 0x10c40d146738092 0x14c03244018802 0x114622880948863) (w 0x139233ac0490b59 0x120c17846778392 0x75c0e641a7834e 0x120e3158192839b)) (q (w 0xd62315c4190245 0xa1c1db4679878e 0xf141b54287877a 0x12ac242467b85e2) (w 0x12ae23582e0890b 0x4f233ec2d30bfe 0x23a33fc1cf03ba 0x12dc246408f8cce))) (q (q (w 0x199e1e2836e891b 0x1a0630f846b05e1 0xdba341c2d3048a 0x11c41e3847f0922) (w 0xf5a0d3c2f1034e 0x12141ac446388c6 0x11c61c980f707ae 0x123a242c38f07b5)) (q (w 0x1234230448f893e 0xb841a8836f08c3 0x72e0e58470891b 0x121a172c63f05c9) (w 0x199c1784471893e 0x124604d81b8890f 0x16ca342c1b90279 0xf6a343c38306f6)))))) (q (q (q (q (q (w 0xb2c1de4689872a 0x1a3614980548d17 0x17ba1fbc3f70005 0x11c12e468f8222) (w 0x1a4602b806684bb 0xdba349c35106d9 0x1a5e122869586a2 0x1a661cb823506bd)) (q (w 0x1a6e0ef81d10279 0x1a76288808b0ae1 0x1a7e286808b0ad5 0x8fa129c22104a5) (w 0x87c11e423f843e 0x9461108250847b 0x45a1d1c38b0745 0x3bc08c411781de))) (q (q (w 0x8c610b82308233 0x932125c2190495 0xe141d3424d8432 0x8be10b822e874f) (w 0x19aa34bc3750d2d 0xfd4001466b8116 0xfd620d81388007 0x9b209cc41f0271)) (q (w 0x116c140426d88aa 0x12dc25183ca8503 0xa0624f82808797 0x1042204c47f0811) (w 0x12cc21c4411888a 0x107e25984948837 0x9b21fac4b507e9 0x126c22e426d896a)))) (q (q (q (w 0x4e624d81388873 0xa222c4790899 0x110421f400388f2 0x10962208424887f) (w 0x3a10fc21f001d 0x8840074215842a 0x1106297800e8443 0x3a226c59b001d)) (q (w 0x163c00744558b16 0x11762ba800e88b7 0x3a23cc5a9001d 0x157c007447f8b26) (w 0x126e2cf800e892b 0x3a24fc597001d 0x132c00744a38a92 0x3e274800e8967))) (q (q (w 0x9ea006c00d04f5 0x2c13d4007800e 0x7040e184f68017 0xb2c11b826a84f7) (w 0x2c00685a4896b 0x68225bc5f5000e 0x682265c1eb0116 0xb1c1da44e9886e)) (q (w 0xcec005452f872e 0x18ec0c945498672 0xb5c16a84568abf 0x18b4321819285ab) (w 0x5c409e42d78c7a 0x1ec1f8417b82f6 0x115e088869280f7 0x5ee109849102f5))))) (q (q (q (q (w 0x15d607780ed0245 0x8742cc848506ad 0x7dc27e4485842e 0x163e1e481a08b17) (w 0x252146c28d00a9 0x4441b7459380fe 0x1cc03b82148b2f 0x2c006845c80ef)) (q (w 0x12c348445d800e 0x166e0fb82128097 0x68203dc08300f5 0x4e421e408380fe) (w 0x84a09cc1af03e2 0xc3c25b443d83d2 0x86c10b82de8b3f 0x18ee1ce83da8b53))) (q (q (w 0x166a321c39d0c01 0xfc04b469181b6 0x3bc0768124807f 0xe4411583f88d43) (w 0x1a9606f859a8d47 0x12b2016c02d06dd 0xf341ac847188e2 0x8ac16a46a786a2)) (q (w 0x8ae2d482e105ce 0xa74150c2a106d5 0x76c0ec84f68d53 0xae015802c8d57) (w 0xb61e686550961 0xfe432ac4a90799 0x102425783cc87f3 0x25420584b08d5b)))) (q (q (q (w 0x9f411746af879a 0xf6c1c58642845f 0x190e1a8835684fb 0xf32358c0490249) (w 0x49420bc417095a 0x1b603682e08d67 0x1c006800b0899 0x1ade22984ae8d6b)) (q (w 0x117235cc1730279 0xf842c3445d8b06 0x1fc0d146bb87ce 0x1afe20580908d7b) (w 0x1b0e1e686c18962 0x123c25646c580fe 0x18ea256c3cd091f 0x87c17441e583ca))) (q (q (w 0x1b2622b85cc8d8f 0x1b22365c3e70af5 0x1b261c083df074a 0x34003800b08fd) (w 0x12b436446cd8ba2 0x79430083810aca 0x1fc35f44ad8ba2 0x141c1e685650962)) (q (w 0x12b418086cd0682 0x17540ed83db051e 0x1b2c2e5838107c2 0x7640c38690895b) (w 0x13b42bd8507099e 0x33c06c80c901ae 0xc4425b44ad895a 0x8a412c4311864a))))))) (q (q (q (q (q (q (w 0xc9630881a48453 0x18460c380df0425 0xddc22b829f06dd 0x167a35fc11106a2) (w 0x12b42e9459f8642 0x4f4325863a895b 0x124e21b84928d93 0x101e09384070129)) (q (w 0x180235cc17d0d71 0x180c1ab46cb83ca 0x9a411f82668d9f 0x1ce03982e8847f) (w 0x141a134c3a90ca1 0x90c15046d180fe 0x8941c883568487 0xa862d4858c844b))) (q (q (w 0x68a369c11d0261 0x1074001807b022a 0xa5c1b5407b8842 0x125c1d342978536) (w 0x107611682e68537 0xcaa210c3a506d9 0x152138c32f04e2 0x5e0328067002e)) (q (w 0xefa155c2ab04a5 0xde429d432b872e 0x111c118432f8a62 0x199c2fd423187da) (w 0x111e11382e687db 0x19ea237c46f06dd 0xefa2fdc60b0916 0x21c17846678596)))) (q (q (q (w 0x10c06285928cf7 0x61c04d84c90a02 0x129a2c9c5a10d72 0x86433d46d58c1e) (w 0x18fc0c946d78436 0xeac1ef46d985c2 0x1b760d4852c8db7 0x164236fc4a70799)) (q (w 0xf9c2b946e18cf6 0x1b961f385948dc7 0x1672373c3e30b4d 0xf7a374c3cd06f2) (w 0x852375c3a90676 0xaf4376c00d000e 0x64a377c5a1050a 0x11c41ad46f185ca))) (q (q (w 0x11c62968381079a 0x85c10c838304b1 0x1bce0ed819c84b3 0x85c2cc81a908e1) (w 0x1bd607a8471843a 0x1bd2174c23705d1 0x1bce0ed86f30d12 0x1bd61e6837b0b39)) (q (w 0x164433d860b094e 0x86c10c81030a5a 0x11c607a84710aba 0x28c1d5833d07bd) (w 0x6d410381d9039a 0xf842ca85a1033a 0xc0c37985a708e2 0x81e30586e08147))))) (q (q (q (q (w 0x1dc2c682e308be 0x85c10d82190146 0xd041ef40778aba 0xc5c2ca40a38752) (w 0xc8c2d3447187c2 0x6ec242447188e2 0x12a41ff86030326 0x1672242c3cd0962)) (q (w 0x62424286e186e6 0x81c21344858b32 0x12142d381c90326 0x86c10c847109ce) (w 0x1dc2a3855d0312 0x182c36b8590840f 0x1634171845f08e3 0x157410b821b040e))) (q (q (w 0xe840ef83da840f 0x12161e981928743 0x1bce30481bb0d11 0xffc1e584850b4e) (w 0x164433d847308da 0x62410e821b0432 0x81c03b85470aba 0x1dc373857280ef)) (q (w 0xf2e2748472840f 0x139c06686630b21 0xc542c6831d0432 0x81c03b85730aba) (w 0x1de03b85730dca 0x20a103c62b0911 0x10dc30e44858312 0x85c10d86f08913)))) (q (q (q (w 0x864067866089d3 0xf7a315c0870436 0x182c36b46618752 0x16342d4c5a908be) (w 0x1de03b85a28daf 0x1642372c23d06c9 0x6641b046f18dae 0xc542ca419987b6)) (q (w 0x1be602280948def 0x2a37dc1c90325 0xc161828341063e 0x28237ec3830799) (w 0x169c19180a18606 0xc1433046ff87c2 0xc0c18f81f70016 0x16841f086ff0b4e))) (q (q (w 0x16a42c843058012 0x1b8c18286f08b53 0xc162ae85a300ee 0x16442ae86d70dee) (w 0x962330c5a30dce 0x9661c183cd0d6e 0x14b236bc1890df5 0x11cc0c1840b0b26)) (q (w 0x86c10c867b0426 0x1a420dbc1b7036a 0x26c2d086b9015e 0xd3c1d98212815f) (w 0xcf40fb83df036a 0x38c0578303014a 0x6dc2c840a58012 0x2840738303014e)))))) (q (q (q (q (q (w 0x19842b98009014a 0x157403b83050b2a 0x28617a86f080ef 0x19ec30584a70dd1) (w 0x2842c480a58b22 0x29e2d1821b0432 0x162410d82190149 0x16540538076814b)) (q (w 0x157203bc55d060a 0xc542d340a18142 0x60c1df40a787c6 0x284052855c815f) (w 0x29602382588143 0xf320dac00b0ddd 0x29c15041b78702 0x129a053c4a90c5a))) (q (q (w 0x157437083cd08e2 0x57c32583da84b3 0x16841ca83bf076a 0x1b9c1a682590b32) (w 0xeac0e68684860b 0xefc1de83990c02 0xc142b982110b42 0x1dc1a682590b32)) (q (w 0x73430081b88423 0x16840b9817d0d72 0x2c376407780ee 0xef414782b104b3) (w 0xc1618085a1077e 0x1b7203bc34b00ee 0xb442c484c9014a 0x28403b834f0596)))) (q (q (q (w 0x192c37340778422 0x1a242d340a58b42 0x2960b780a507c6 0x6d2182c305069d) (w 0x1b9a0dac2bd0b42 0xa140da434b8612 0x2840528304836b 0x15cc1a581b50422)) (q (w 0x29c37a40a580ee 0x1dc2b980a50a5a 0xcec2a486ec80ef 0xd3c1f185a70632) (w 0x2962d0834b036a 0xd3c19882ed0b21 0x182c1508307036a 0x6dc25484a70c5a))) (q (q (w 0x2942b981a90a5a 0x86410880770b32 0x96203bc0a10436 0x19141e640a58b42) (w 0x1a243708598814f 0xb8c31684a9079a 0x8462c682170436 0x62410881bb09d1)) (q (w 0x163403b85470aba 0x117c1e984a08423 0x8442d382e309d2 0x62410e82170436) (w 0x163403b85470aba 0x121212cc3170423 0x38c0f485010906 0xcec1d4834f07be))))) (q (q (q (q (w 0x2941f181c90ae6 0xc1c18981b50b4e 0x15740c480a1062a 0x139c10880770a8e) (w 0xa9c1ef407784b2 0x1dc2d140a1854a 0x6d60f3868880ef 0x11b20f3c5a90ab9)) (q (w 0x167417683730d9e 0xea41ef83310b22 0xe742cc80a50c02 0x1a2418f830d071e) (w 0x86c2d0821907b6 0x2962d1821d042e 0x1632108c2bb0779 0xeda052c1e7014a))) (q (q (w 0x16420f3c3bf054e 0x2940f084e70c56 0x1dc2ca855d0b4e 0x1dc2ca83e10ae6) (w 0x1dc2ca83e70b46 0xea41da40778b46 0x8661d483bc814b 0xd8a10ec0a10775)) (q (w 0x5641d342598732 0xe640bc86668543 0x9bc15e8268854b 0xa9e30c81a284d3) (w 0x2c003800d08b5 0x7e424842ed8b86 0x5b60b68176860b 0x9ac156803304a5)))) (q (q (q (w 0x94085417784c6 0xdbc0ac81168697 0x38c2cd411786d6 0xae4161800a8767) (w 0x11c630c81a087a7 0x1216305860f010e 0x1ac2264c0bf0121 0x148a273c0ed01de)) (q (w 0xcc41ef44e987c6 0x105e20b84e68a03 0x1b7a053c0a705c1 0x1b540d144e78c1e) (w 0x3c4077852d879a 0x1526043851a8a8f 0x157607880ef0346 0x137406686150a35))) (q (q (w 0x157421a8409063a 0x15242a344dd8a2e 0x6a428945498a2e 0x76c344455d8702) (w 0x162626e85190ae7 0x15242c4855d0a3d 0x137629184dd0a32 0x151a2a4c0870345)) (q (w 0x12b42894547810e 0x14640ed81a90d12 0x148c26e851d07ce 0x144c0db851e8abb) (w 0x14640ed81a90d12 0x129c26e851d07ce 0x157404381a30c1e 0x3c407785170a46)))))))) (q (q (q (q (q (q (q (w 0x14761d2850089bb 0xf7a145c28b0479 0x13a429244218842 0x6a428c44dd89ba) (w 0x151c28b44e989ba 0xdec1e645198a46 0x148427485130a3f 0x10940b545258a46)) (q (w 0x10c14f824b089e 0x15d4350836d06de 0x12c425384190916 0x3cc00080ef0a4a) (w 0x137428c81350266 0x1484274851306f6 0x144c1bd84170a46 0x6290852309d2))) (q (q (w 0x3c400081950a29 0x842000c63d01da 0x152428b40ed8752 0x421980f101de) (w 0x10b423382e08003 0x3c631e865481df 0x146a079c0250479 0xbd425a40018002)) (q (w 0x4d61b986948267 0x1a920b5c3730d25 0xdcc3534211830e 0x9a613b8268882f) (w 0x115a0bdc0db02f5 0x7840bd442586ee 0xdec1c085e082f7 0xcbe343832e88af)))) (q (q (q (w 0xf3216bc2d70951 0x3fc0ca44b58abe 0x8c6000823089bb 0x6ec170863f032d) (w 0x21c33e44e987b6 0x118623086968a27 0xa9a28ac30d08b9 0x242153c60f0c16)) (q (w 0x1f417845178806 0x17fa28cc24505b6 0x1a0a28dc0910c2e 0x19641b64521810e) (w 0xdaa0a9c15502a6 0x24a0aac351048a 0x179435a436b810e 0x149603e82ee8a47))) (q (q (w 0x1fc1e686d50341 0x9b423a83368a8f 0x157612282f08a93 0x636044818d0345) (w 0x21c0db82a7094d 0x1c00684b28abf 0xbba26ac4d50016 0xb522bac081066a)) (q (w 0x41fb42d58002 0xfc600083f087ef 0x108a001c0010005 0x41fa44238002) (w 0x8ae000822a87eb 0x4e2207c001081d 0x403d41398002 0x15a41b9856a8003))))) (q (q (q (q (w 0x52c0a283b880f7 0xee6043851a828b 0x34003800b093d 0xb141da45898bb6) (w 0x394109458d8736 0x68c1e3836c8b27 0x129c2cac4370916 0x123c21245998962)) (q (w 0xb2c1ca83be8b37 0x65607c81948b3b 0x6822d0c0810a35 0x14f22d4c189010e) (w 0xb4c05346178306 0xe3416583b4814f 0xe2c1ed462b8716 0xd7c07983608c8b))) (q (q (w 0x69a079c38b04e6 0x44425241a78116 0x185e1bd86168cab 0x25232cc1110cb9) (w 0x18ac193465d818a 0x191413c827301e6 0x19161c5835e864f 0x106409381110ad9)) (q (w 0x16d402383cd0962 0x83c1938645046e 0x61c26a853d02ce 0x185c139827904ee) (w 0x102c04940478bea 0x11e02385e4841f 0x15b4139c1110abd 0x14f41ef83310ba2)))) (q (q (q (w 0x11c1c6820b0bea 0x49e0888126808f 0x11a103c20706b1 0xa9a023c5ed0306) (w 0xd2c1af4277810e 0x163c33d427986c2 0x12c421b8087064f 0x17921a5c4a70c16)) (q (w 0x114c12b822701e6 0xf342e185b5095e 0xde42e88245062a 0x18ac1da85b5056a) (w 0xf8c1f385f70bb6 0x11c2c1838b071a 0x113a023c5f50bda 0xfb2079c24b07ee))) (q (q (w 0x2342434257848a 0x122c12b43ed8492 0xe341db42578c16 0x1052023c0470716) (w 0x187a001c1170006 0xe2e216811788ce 0xd6a1c6c0f90321 0xfda116c0fb045a)) (q (w 0x104a03ec07d010a 0x132a042c11907ea 0xd6e199808b0c32 0xfc2209c1e90a01) (w 0x4541f643f1811a 0x55c0ad836c822b 0x3e607c842e86db 0x1f41fb824905e1)))))) (q (q (q (q (q (w 0x13cc18e85f080fb 0x15c12942498bb2 0x15e1328067055e 0x7c2157c62d0c3d) (w 0x14221f6c3f50876 0x84a217c0db01ce 0xf842a0443b830e 0x121e1f08558889f)) (q (w 0x1282280c2cb04c5 0x12821c3c389070e 0xdc20d8c19f0362 0x4c09243718222) (w 0x4e0c683f7002a 0x4f200ac0470c01 0x11c1f94125808e 0x74e02381d2827b))) (q (q (w 0x19fa0e6c0470399 0x11c3284389808e 0xfde023869a87e7 0x1a29ec0470c95) (w 0x11c0bd4007808e 0x2e023800a82f7 0x1b22006c0470019 0x11c35c455f808e)) (q (w 0x160e02386ca8adb 0xf4a0b6c04702d9 0x62c2504047808e 0x6c60c581b087a7) (w 0x48a1e7c3cf07a5 0x128a091c0f502ce 0x3424a43d3800e 0x3423c44a1800e)))) (q (q (q (w 0xae402380070947 0x2c24d40478586 0xc6415cc007001a 0x11ac2ae42c38612) (w 0x1a441d5838888d7 0x163e0fb818307be 0xf4e006800b07a5 0x11022dac10104b1)) (q (w 0x1b6a220c007001a 0x174629e85c383f6 0x128e003800b0945 0x176e0fd81f90249) (w 0xa8409a45e587be 0xe941ef42a18c4e 0x17d61f1855a8bdb 0x4922fbc3e309fd))) (q (q (w 0x1322300c16f02f2 0x38c27e46178102 0x20405f86c28c4f 0xefc0af853c8c57) (w 0xe6c162858d07b6 0xcfc1a0845c82bf 0x18041d583ba8b1b 0xf6c14281d50a7a)) (q (w 0x2c00741d58736 0x16221cdc007001a 0x1102322c33f0682 0x2c25044418016) (w 0x4660ab81188943 0x118a313c6270acd 0x12da231c2e10392 0xc6c134864b8616))))) (q (q (q (q (w 0xc1618281248ca3 0x19ea330c65f0c29 0x334332446f88de 0xb8406686608cff) (w 0xeb41dd466185a6 0x1a1633f84f48d07 0xcfc25b4693863a 0xb4c23586568d2b)) (q (w 0xabe157843288d7 0xa2a107c20f08e5 0x8e1b283610046 0x1a2a145c31b0c95) (w 0xd8a325c3ab02de 0x12da34dc397046a 0x1a52350c3390676 0x7e430046958682))) (q (q (w 0x21c06c86648d4b 0x32c33246a785a6 0x4f61d5813c8d63 0x19b20eec38903ba) (w 0xc641e946b5810e 0xa8c12946b98612 0x992151c26704d6 0xe2c30446c9846a)) (q (w 0xb8431f86208d97 0x1b3e0ab81388c7f 0x15ba36dc3e50bf1 0x14842f746dd810e) (w 0x2fc33245218ade 0x1b8605e86648dbf 0x1222371c2c5077d 0x19f43328469016a)))) (q (q (q (w 0x122604082d305c2 0x1854373c4290c11 0xe412082648dd3 0x1bbe15785a88ddb) (w 0x184a378c3ef0865 0x4e237ac0c703d6 0x4e60d181570286 0x68202dc05b00cd)) (q (w 0x19e0c482d30de2 0x19a0a1c3cb0bfd 0x18fc27a406783d6 0x62416985dd063a) (w 0x18fe0f4864c8797 0x135c2d486090302 0x11a4065843707fe 0xc7433282e109ea))) (q (q (w 0x21c2ee82d301c6 0x604244850e8303 0x1bc606786648303 0xcc4199858f0a1d) (w 0x1bfe02780568def 0x12ae12284ab0c9d 0x5200fc01f0161 0x183c0d840b18742)) (q (w 0x12e606b84b88363 0x17fa28dc0c90a35 0x3bc31a420f841e 0x62415781a28c9f) (w 0xb8a381c0870e03 0xffc316863506aa 0x21c2ff847308da 0x10a404942e385a6))))))) (q (q (q (q (q (q (w 0xfdc2b6863686ab 0x18de1ca868903a2 0x1c1e29d870588ae 0x1c261bb86890bcd) (w 0x142a385c6890a71 0x1bc427a470d8d12 0x13d20c0c1810dee 0x15ba0bdc4d702f6)) (q (w 0x44438146f78d96 0x1c3e289856e8e07 0x199437880d702f5 0xb4c199850f03ee) (w 0x165422f417b810e 0x18522cac2e108d2 0x143c21a80bf0812 0xf7c0f481f7034a))) (q (q (w 0xc7427a8595074a 0x1c3c198817b0bba 0x444043870905a6 0x6a42ab417b8ade) (w 0xb4c0c085128e13 0x14fc2b78709010e 0x1bda0bdc5ef02f6 0x5ec0ed85570376)) (q (w 0x606344856882f7 0x29a289c6890bad 0x2c22a46f78e0a 0x189a384c00d000e) (w 0x1c1a313c0870102 0x15aa383c70b06e6 0x29c1b9855505c6 0x50c05e843c85c7)))) (q (q (q (w 0x154c04381890772 0x60c17186890302 0x1bdc05387070352 0xb4c1a386648287) (w 0xecc28642e3810e 0x155424481830bb2 0xdcc0d5814305c6 0xdcc2b5817b014e)) (q (w 0x13c2171c17b014e 0x1c342c786890de2 0x50c19882d30666 0x21c0bd82e30356) (w 0x1c3424485528287 0x60c28983b30d12 0x50e0a182e30356 0x1b2c31a81390b51))) (q (q (w 0x624043838b055e 0x50c0c041398aaa 0x6a4383414385c6 0x5ec37b8143014e) (w 0xb8e36585528287 0x15520cbc429032d 0x1b2c2b5434786e6 0xe2e0538373068e)) (q (w 0x1384378864b0aa1 0x21c36585270a96 0x76c0f083f705a6 0x18e42b444298376) (w 0x10a4294816d0a27 0x6ec37b83f70716 0x5ec0a181db03a2 0x17ac24481388287))))) (q (q (q (q (w 0x5ec05383790aaa 0x50c1bc856b0286 0xcbc0d4817b014e 0x50c12a817b014e) (w 0x50e1bd85808273 0x161405383730b01 0x1b2c2ad416d8272 0x5b42bf86890376)) (q (w 0xd820bdc1390a8a 0xe540a1852b0206 0x1614053816d0afe 0xeda09cc17b0272) (w 0xa320b6c39d028e 0x86c16a40218042 0x86e16c857482f7 0x49a10bc2170461))) (q (q (w 0x74c182412786f6 0x8c603f86f483a7 0x5520a9c11302a5 0x7840ee415586ea) (w 0x786024836a83bb 0x195a146c4690816 0x69a16ac2d308c2 0xe540cc41a783d6)) (q (w 0xaec1d683bc8333 0x4e4353856e860b 0xf2c2b7438b8bba 0x155c1c583450272) (w 0x3b435283de8717 0x124c1b743ad8752 0xddc0cc85e68797 0x170a0ccc38b0bde)))) (q (q (q (w 0x1a240af853d0d2a 0x10a424685e68853 0xb4c04582eb0a1e 0x17bc2db838b0ade) (w 0x143c1d285e485d7 0x79416983330b2a 0xcc42f7838b0ade 0x118634985dc8853)) (q (w 0x17bc08882eb0852 0x4e416981990e1e 0x12ac2f741998ade 0x174434442eb85a6) (w 0xb540d385e70a1e 0x17bc122837d0222 0xb4c0cc82eb0662 0x6661c5856f0272))) (q (q (w 0xb4c1d683110d09 0x66429f85b70dba 0x66638783310272 0x664287833308c1) (w 0x4e416986dd0e1e 0x33404841998a42 0xb562008402834f 0x21c23783c70ca5)) (q (w 0x57418083de85d7 0xe540af83b70652 0x1a2429e83ab036a 0x14e41b9853a82bf) (w 0xdec2ec41b588ae 0x6b2194c5370623 0x4e21c5c13903fa 0x154a200c19907ce)))))) (q (q (q (q (q (w 0x18c42ec4347868e 0x4e405383e70853 0xeb416144618332 0x29c1bf83730b66) (w 0xb0e19e838b0332 0xb8c15781ff0341 0xb0c2b48189010e 0x66409c80a7068e)) (q (w 0x188427942c388c2 0x1874219831d0c7a 0x15ac28681eb0312 0x66409c80a706e6) (w 0x15a4045806685c7 0x118416182e30a16 0x66409c80a7068e 0x88c172819080cf))) (q (q (w 0xe540f1835f01ea 0x159c1ed81890376 0x19c1ca82d30802 0xb0c1f385508587) (w 0x78a161c1990272 0xb4c1ca84e901ea 0xea435c42e380ce 0xde42a582cb076a)) (q (w 0xe5416182e30aaa 0x19e0cc80a700ce 0x78a161c37309e1 0x118403381e38206) (w 0xdcc2d942e38716 0xde42f042e586fe 0x922172c2e50b62 0xf4418e867f0586)))) (q (q (q (w 0x4e4171834505a6 0x664053807b010e 0x19e1c5806703c6 0x110209cc04309ad) (w 0xbb20ccc30d063e 0x12da0f1c3090632 0xb0e1868249863e 0xe6a171c15d0249)) (q (w 0x16f21c5c30d063e 0x69c1fd84ef0646 0x15b20d3c067010e 0xbc179439b83a2) (w 0x1be2046c08d0346 0x21c33743fb81aa 0x65631e81948803 0xa9a0e0c1c10bf9))) (q (q (w 0x71436744618222 0x183c30485a90346 0x24420284030c7a 0x10ca237c0870312) (w 0x7140c94195832a 0x12140f781ed0846 0x185c20284030c7a 0x64a211c3330312)) (q (w 0x55c21181f1035e 0x18f430785a90346 0x62404884050806 0x106c067856f010e) (w 0xfa427a84bd097e 0x17cc1e881fd0646 0x70424184ca82af 0xe741db41af8312))))) (q (q (q (q (w 0x7ec0fc8601024a 0xc3425b83a907be 0xc7c0d7850f0d2a 0x135a1f4c1570b0a) (w 0x51c0b483bb0582 0xe7422183db040a 0x7e432a81250c1e 0xea41ef81e903f6)) (q (w 0x34c1f4853f0586 0x6bc28786950382 0xc7c0ab85850bde 0x1c32069c56f0bfa) (w 0x68c0dd83690c0e 0x18f4307860b0c12 0x1b0c202840306e6 0x10040c480cf0122))) (q (q (w 0x7061b986c2835f 0x7ee0dd868909e2 0xe2a1f4c6e70121 0xfa20f3c39503ce) (w 0x6bc26d80c903f6 0x21220dc4010646 0x7140de808d03de 0x183c3058485054e)) (q (w 0x30c30b840307d2 0x17ac28684f30666 0x106c042c4010312 0x1b5435e408d8646) (w 0xdec08884db079a 0x13ca0dec189035e 0x6f4382850d0c56 0x178a046c323011a)))) (q (q (q (w 0x6ec2f5868906e6 0x33c36183e908de 0x3d409841bd810e 0x7ec04a81910072) (w 0x68c08783ff0816 0xdcc1e684b1086e 0xc8c0c181e709e2 0x5920e2c189010e)) (q (w 0x13041fb816580b2 0x71405e80d70426 0x12c421b81a3021e 0x79c2788373079a) (w 0x7dc19181890306 0x44429641c5810e 0x137a0f3c18906f6 0x6f427981e7038a))) (q (q (w 0x2340598323010e 0x7dc0518198838b 0x1a2418685228333 0xc8c27241fb863e) (w 0x6ec1f4441b8c56 0x106c1b9857f0d12 0x145220dc08b0192 0xf6a211c31f0146)) (q (w 0x11741ce83a902da 0x108c0fc830d024a 0x106c27f858d0b86 0x5b618f81c50b02) (w 0xfda0e2c62b09c5 0x60c1b981810a26 0xc8c0e24181838a 0x7141bd8528838b))))))))) (q (q (q (q (q (q (q (q (w 0x60627e83230302 0xc341ec821d0685 0x6042b541c587be 0x1e4363421d82da) (w 0xc340058007001a 0x7dc0518323063e 0x5b42ad818f043a 0x6aa0b6c0d307ce)) (q (w 0x18640c9421d831e 0x1014201863d0c16 0x2421ecc4c90687 0x11821a1c0810686) (w 0xeac0e2441b8116 0xae40d78180838b 0xd1417d818301da 0x6020d7c31f061a))) (q (q (w 0x6bc19184f3011a 0x15b40e2408d843a 0x77c0e883f7002a 0x6be08882568303) (w 0xc341c581bd0941 0xc7c059832303fa 0x55c04681f70146 0x21c0f3408d82da)) (q (w 0xccc064834282af 0x2120b6c1bb09fe 0x156c315814306e6 0x1a24191857f09ca) (w 0x1392042c4ff02da 0x2cc2ad8323037a 0x34c04683e7010a 0x6dc20d84a6810b)))) (q (q (q (w 0x149c0c183bc811b 0xf4c1d480a1011a 0xc7c1e884fb0c46 0xc341ed839d002a) (w 0x1b0a069c3450302 0x9cc27c81438192 0x106c28b416d8802 0x142c29c80c9037b)) (q (w 0x6a40da840102da 0xd140c0868901a6 0x14ec36081b681a7 0x1a7c2f081a90186) (w 0x34c2aa850d09e6 0xd140c086890646 0x6dc1d2859a81a7 0x6a42c184f907be))) (q (q (w 0xccc27d850d0a16 0x60434480d30662 0x100436140d3868a 0x13f4271807b0186) (w 0xd140c080d30d12 0x712069c0850646 0x13fc046852b02de 0x182c238408d8a7a)) (q (w 0xf3425884a7086e 0xd141b9808d03d2 0x151427f808b0666 0xeac05083b4811b) (w 0xc7c186845d072a 0x5b40ae83b682db 0xeac046857f072a 0x2362c085450a7a))))) (q (q (q (q (w 0x1a242bf808b0381 0x1394061808d0b02 0x34c2ad84ff0646 0x170a046c3e7010a) (w 0x7441e98125067e 0x7dc05181db03be 0x8bc198834881a7 0x4c1d2844907be)) (q (w 0xd5c08a84250d2e 0x180c305848b08fa 0x12bc07d84370832 0x105c25884a9094e) (w 0xdcc03b8111036e 0x6a40cc849506a2 0xf4c006800701a2 0xe3c26a800b0572))) (q (q (w 0x8440fd830d0716 0xc7c05180d307b6 0x4e0fb832300ce 0x12e2068c5990799) (w 0x21400940d3810e 0x7e40514013811a 0xc342af845d01f7 0x151418f858d0b86)) (q (w 0x2141f3808d0026 0x14fc0de85ee8027 0x2362b7808b0352 0x456307860b06b5) (w 0xd1408a8403034d 0x2342c2856f0a1e 0x13d428780c30666 0x4c04285570646)))) (q (q (q (w 0xb0c07d8124811b 0xc7c0f286950b86 0x23404280130aae 0x2161ff838c8027) (w 0x96a046c197012d 0xf141e540c388a2 0xbac1e486530346 0xfdc2b68682822b)) (q (w 0x139c252415d83a2 0xf7c198827282db 0x16242b383a902df 0x14dc2c1830d0bb2) (w 0x17740d6831f0bae 0x170a0c0c0130356 0xb0426841978682 0x8140b381690776))) (q (q (w 0x7ac335860f0886 0x4440cb85090182 0x16241d585d90ace 0xf6c18681bb0a7a) (w 0xe542b9857d063e 0x4c29b84ef0302 0x30618a81ab0646 0x1424051c1f70145)) (q (w 0x10a419184ef0c56 0x4c18f830d0b12 0x159a0b4c0130bba 0x33436141818dd2) (w 0x10a42b38197810e 0x5a42be832309de 0x16220b4c0130bba 0x18020ccc30d063e)))))) (q (q (q (q (q (w 0xed41db80a10366 0xe540cc86890752 0x4e060801302d2 0x1b0a060c33907bd) (w 0xc540094169810e 0x91404381148027 0x7a42f641158222 0x21c253834b0bf6)) (q (w 0x69e24185a88333 0x21c0cc833105e5 0xf340ccc4a70c16 0x1704122837f037b) (w 0x19c2b1801300ce 0x16ac2df85c50026 0x95a0e0c0670026 0xf7c08884a70662))) (q (q (w 0xfdc1d585630dfa 0x15e405886890b82 0x16ac0e083e70706 0x4520e2c0670026) (w 0x7142e2411586fa 0x19c00985bd0a66 0x18940c18458838b 0xd4c1e883e70af2)) (q (w 0x16f40e281d18b8a 0x7160e0801300ce 0x18940f182bd0149 0xd4c009806707a2) (w 0x5ba052c1c50382 0xe9407c854d0b06 0x12c4253848b084a 0x170429985bf036e)))) (q (q (q (w 0x4c2b1801300ce 0x19c00985c500ce 0xe840af827882df 0x5bc1a983d10c4a) (w 0x57e0098067014a 0x7062bc83e70b89 0x4c03385bd02be 0x7160dd84b482bf)) (q (w 0x4c41338025047d 0x84c05e80950072 0x9040f4810f038a 0x21c0cc85a90346) (w 0x12c421b840b05ee 0x17040c48373079a 0x6a40c1854d0ac6 0x16fc0af80a50b8a))) (q (q (w 0x16f40e880670026 0x7040af801300ce 0x9600980670b7a 0x57e344839b0b39) (w 0x5be01280a502de 0x6dc10180850961 0x5bc2bc818902d2 0x4c03385330702)) (q (w 0x444273866a810b 0x3ec2af41c18702 0x141419e85c303c6 0x2142a685c10382) (w 0x5bc2bc80250a66 0x171403380130b7e 0x4c2b180670026 0xea40f1408580ce))))) (q (q (q (q (w 0xf4431282cb076a 0x19c04280fb86a6 0x21601280a50026 0x5be0c180ed03c5) (w 0xc7427581970ac5 0x5bc2bc85c106e6 0x16fc0428025014a 0x19c2e2801300ce)) (q (w 0x29401280fb0026 0x1472009c0670026 0x5d400b402583d2 0x53400b40858276) (w 0x33c30a401780ca 0x3ee0b3843c814b 0xfc2042c0590109 0x5542f540898112))) (q (q (w 0x56414d414d870a 0x5340aa869704da 0x5561228198829b 0xbca0b7c4450829) (w 0x5d630582a706d2 0x65e2c083730afd 0x7062aa83790a95 0x71615d82c5000d)) (q (w 0x14920e8c0410451 0x146400141df85b6 0x2fc04a4003848a 0x122c00141e58102) (w 0x2dc04840038c16 0x10ac1eb40b5816a 0xb205bc1c90326 0x130a016c0430196)))) (q (q (q (w 0x131a0c9c0d5018e 0x64e0c984ff018a 0x172a0fcc2270c85 0xe542e541fb888e) (w 0x816021865c8407 0x14d42e983810b95 0x1b3403382ec8453 0x8fe27381a4845f)) (q (w 0x1a212bc2c707a5 0x8aa136c2cf02fe 0x10740488097004e 0xd9400e8130804f) (w 0xbfc0a64105820a 0x182c24582250aba 0x101420182990c06 0xd4430280950186))) (q (q (w 0x69a061c24506ea 0x4c2a741a78312 0x112c0d883f48457 0xfd20bdc24b02f6) (w 0xac24b81a30316 0x129c053817b074e 0x3ca015c4b1086e 0x6940cf802900d6)) (q (w 0x4440a9836d024e 0xac014c419086e 0x180c33c84dc8057 0x195a035c0ff0c7a) (w 0x3ce16981e10cbe 0x12e207fc0130bf1 0x72436c415380fe 0x10401e800282f7))))))) (q (q (q (q (q (q (w 0x4441a882068007 0x1a41548060807b 0x1860e2826a8083 0x118a0d8c2f50a01) (w 0x2da0e2c3c30792 0x2de0e2817b0782 0xec024827f042d 0x25c05682e700da)) (q (w 0xff42338091007e 0xa4c1b1403b8812 0x1b8a010c0550042 0x9d4196403f873e) (w 0xc1c1e9405584de 0x25e002807880db 0x1b2056c2bd04ad 0xe24109406d8626))) (q (q (w 0x81e146861e83c3 0x156410bc3e10aa1 0xdbc35f802a8497 0xb14195402b884a) (w 0x9ae1fb868884af 0x92a137c2cb0381 0x2b2125c26f0456 0x8ac2ac8217060e)) (q (w 0x92c2a780a70a9a 0x16400b40ad8aae 0x164a00bc17101be 0x8ac2434217830e) (w 0x2600480968497 0x25e0d9814705c5 0x64413d86770b0d 0x646169817a828f)))) (q (q (q (w 0x6ce2e280670ba5 0x9be18383130881 0x46213ac3e50bb9 0x69208cc24d02de) (w 0xc4c25b416f86d2 0x26c05d424d860e 0x78e18a81e28177 0x46213cc33d0c89)) (q (w 0xddc01e402f805e 0xe0248002807b 0x4662dc83790be1 0x9ee2f883730bd1) (w 0x9fe2b083790ad5 0x17fc090829d005d 0x1014236836b0cf6 0xfbc04382d3014e))) (q (q (w 0x62415781a30342 0xbc2017c08705a6 0x101416980930dda 0x764042409388da) (w 0x61c3088257039a 0x4860e2817a810b 0x1b2c0dd86e10425 0xe6400a81a909c2)) (q (w 0xb4c26f8183077e 0x15220bdc0870596 0x2ac09b83d50502 0x4404c82b703e2) (w 0x1f42068439087e 0x88c23a847708f6 0xcdc0d2818d079e 0xa741b4836704ca))))) (q (q (q (q (w 0xdac33d80390482 0x10dc20584110c16 0x117c23280cb017e 0x187c33e866508d2) (w 0xb4c1a2837b02f6 0x21c1658255014e 0x7dc042401187c6 0x32c05f84d30a1a)) (q (w 0x1554042c665017a 0xc2c00884f3005e 0xbf4165825505a6 0x8204cc08700ee) (w 0x1a408183990476 0x151412083bf04ca 0x1b5c33d8185009e 0x32c1ff860b098e))) (q (q (w 0x1994234845f017a 0x21c16984e50c3e 0x16041bd852b0616 0xb2c05383e30132) (w 0x161c10080908043 0x68c0c485590352 0x182c33d8369034a 0x11a422f84370816)) (q (w 0xb84043837b0a82 0xb4c03380210be2 0x4842a14021814e 0x138c1df81a9071e) (w 0xf8c2ad830b0306 0x19c2b882cb05a6 0x29c2b5837b0a52 0xdec29540218042)))) (q (q (q (w 0x5bc331404f8b02 0xf7c1d6819303d2 0xea419d8183030a 0x16a204cc08701da) (w 0x15642c386cb03fe 0x1a6c12b81030306 0x15c415780990946 0x19c2f8837b0a82)) (q (w 0x151204cc021014e 0x11cc1f183ff0c6a 0x9042fa82d30cf6 0x8d40c1812d04ca) (w 0x2ae34d810301ea 0x21c10f83ef0125 0x128400680070016 0x95c01082d301da))) (q (q (w 0x64c35a40938596 0x11742ad833b075a 0x6140c1802107c6 0x24c16580990156) (w 0x2ae10583de8127 0x48607683a90676 0x4de19d831b0881 0x2ae07683a90155)) (q (w 0x4409b831b0882 0x14ec1f1852b0042 0xb4c34040118132 0x1b242204137810e) (w 0x13e41b580a30072 0x19f423483350816 0x4409b824105c2 0x14a404383e30a56)))))) (q (q (q (q (q (w 0x8416582d30126 0xae2008c0770132 0x13ca049c31b0156 0x8142694085810a) (w 0x11cc12b840b030e 0xcec2ff850d0572 0x2140498331067a 0x155404383e3009e)) (q (w 0x47c1bd856b005e 0x95405382d30022 0x4604c80210596 0x86008806704d1) (w 0xbe07381dd0425 0x13cc05b81a90aa9 0x9ec1cf8015005e 0x60c1df838f00ce))) (q (q (w 0xb2c0538011036a 0xc2c36f84f2805f 0x53c1d984010a1a 0x8401782b90746) (w 0xb2c1df806705a6 0x4405381b50306 0x2dc0d483468043 0xefc1c7806704f6)) (q (w 0xb2c00881b50306 0x18fc0d0402f814e 0x21c0c486cb055e 0x39c0d4807b0aa6) (w 0x841b9802f09e2 0x4405381b50306 0x841f181968043 0x4403380a704f6)))) (q (q (q (w 0x8625d83f28023 0x8f4002801d0da5 0x16d408083bf058e 0xcbc17281790732) (w 0xf8c2c0402f8276 0xae4163832b0306 0xf8c2bb404f8be2 0x1c24163832b0306)) (q (w 0x19c05383790b72 0xcbc172804f0022 0xce40088067014e 0x4a4372404f8676) (w 0x1ee1da83bd072e 0xb1c11e812b06c9 0x58408e800500f6 0x51a03dc3df05ba))) (q (q (w 0xb4c033830b01de 0x3d408181c10312 0x2c11e8365010b 0xb9419782bd058e) (w 0x13c1ef801504fe 0xb740538011005e 0x17dc34e4093800a 0x70204cc1a10c3a)) (q (w 0x2ae07a81030c9e 0xed41cb823d06ca 0xcbc16980050126 0x29c008827f05ca) (w 0xde4384409385ba 0x61402e40ef8572 0xaf415983bd02c6 0xb94042832e80bb))))) (q (q (q (q (w 0x29c00880ef04fe 0x11a421b8098810b 0x6740e0818905be 0x88c11e8105012e) (w 0x17404283650046 0x1ec04982510a5e 0xf7c0f480150bb6 0xb9419782d300ce)) (q (w 0xb74017804f04fe 0x2aa011c0a70022 0x9fc172832f05a6 0x1b4a017c0a70022) (w 0x8f400e83b1000a 0xcbc017836506c2 0x4405382dd05ca 0xd8a002c0230756))) (q (q (w 0x141cb82890156 0xb4c19782e504fe 0xd62002c011014e 0x142bd4011827e) (w 0x1c2200ec5850af2 0x184a011c2bf0592 0x4bc324402f83d2 0x1760ca81a2809f)) (q (w 0x129c21b848b0c19 0xdec088851f0962 0x1cc11c847880f7 0x4cc2e34073846e) (w 0xf7a042c5f9000a 0x1cc2ac861b03d2 0x5dc15584030c1e 0x21401c803306d6)))) (q (q (q (w 0x21c11b8307008e 0x17e400285c705ea 0x9ec0de40338baa 0x17542fc82410066) (w 0x1418385c68067 0xe431940738bf2 0x21c1a780bd0d5e 0x9ec00285c705ea)) (q (w 0x128a042c2cb0bf2 0x98c11980210562 0xbd41658073010a 0x862fc80050b8e) (w 0x8dc183804704c5 0x171c17a80330042 0x862ea85f9000a 0x9b2019c0d709b1))) (q (q (w 0x142fc404780a6 0x19b4043857080e7 0xa1c19f84a2810b 0x28c1c483ab0b86) (w 0x13640fb8611030e 0x13dc06c858701ae 0x2140648511019e 0xf2039c0730bbe)) (q (w 0xa44032403d81ee 0x15041bd85f0810b 0x6dc32d84a88127 0xc9a04cc2270ba6) (w 0x1562055c60f0c16 0x12a077c3e30456 0xbca025c187059e 0x92c2ab40f78102)))))))) (q (q (q (q (q (q (q (w 0x54434641058aa2 0x155c07785448253 0xf7c0a4801481df 0x2b403683a90676) (w 0x153a036c10501de 0x1b42a68557000a 0xb1c195406d820a 0x11406286ae815b)) (q (w 0xc4c05186cc81df 0x4ae0ae83da820b 0x7a40fb80830a0d 0xc2418c822e8107) (w 0x7ea09bc1e305ba 0x12a4050862d0162 0x16ec17c83cd069e 0x16b409b833b062a))) (q (q (w 0x109401483a6826f 0x122c11686bf026a 0x12c425484a70c06 0x164429a81110a3e) (w 0x54326402986a2 0x1b43238189096a 0x172c01481a90306 0xc54165815f0b76)) (q (w 0x17342b2813704aa 0x16b4325826a8053 0xdec1bc85cb0a6a 0x107c2e6802906e6) (w 0xd140fe83eb097a 0xea4366402987a2 0xb2c1848319076a 0x172c2d68137872a)))) (q (q (q (w 0x9a09dc37306f2 0x13b43668295019a 0x173c184831d0632 0x4dc2e583150b76) (w 0x12c4254840b0c5a 0xf6a09bc13b079a 0xe3c1ef83bb012e 0x7e419d83a9057a)) (q (w 0xc2418c85bb0d9a 0xf342548603062a 0x4dc2d6813b0b96 0xf7c04b83ba826f) (w 0x1b3419d83a9057a 0xe5434483090632 0x4fc09b85cc827f 0x972014c0290af6))) (q (q (w 0x4de29a851f0d6e 0x1b41e681c905ad 0x13b411381370352 0xc1c18585bb0b9a) (w 0x16b436684cf06fe 0xb2c15e828505a2 0x1bec2764137856a 0x1a2c17c4147862e)) (q (w 0x1b3419d83a9069e 0x13b418d830b0306 0x12c41ff81470dae 0x15941b98189079a) (w 0x4dc0d485cd00da 0xbd433a41478baa 0x2fc03f834f012a 0x1b3427685070676))))) (q (q (q (q (w 0xc4c1838317020a 0x6dc258840b026e 0x15ec0a385350aca 0x172c01485d507c6) (w 0x173c088802a820b 0x129c24584b10b22 0xf041e281cb0b9a 0x18b420e84ed05c2)) (q (w 0x17540db84a90d46 0x1b32015c5bb0132 0xac18d830b04d2 0x14d41148565020a) (w 0xf8c2bd85cb028e 0x95a015c0290baa 0x108204cc69b0246 0xb841e483c50106))) (q (q (w 0x44404c86cd0672 0x1064316848b0242 0x12c425484a7086e 0x2662e6851f06f6) (w 0x84c05b838909d9 0x1b43338015071e 0x6a40c1864b054a 0x84a04cc0990a6a)) (q (w 0x12c40dd84370106 0xde40c483cd096a 0x6a40c185cd00da 0x7dc32c85068107) (w 0xcf4283410583d2 0xeac01d83df017e 0x6ec0ec81cd09da 0x59c08282130356)))) (q (q (q (w 0x10dc20c85cd024e 0x1241e684b1095e 0x16b404185350706 0xee2b283530132) (w 0x59c0c38669024d 0x2660e6806c8107 0x1064041821d0426 0x14d428f85650962)) (q (w 0xc1c36640838b9a 0xea40418183015a 0xee01d85bb0756 0xce419d852f0d99) (w 0x147a01dc03b07be 0x14d42e686590daa 0x3bc26740838aca 0xefc2d682d106f2))) (q (q (w 0x1fc04182a50b9a 0x1594283856d0732 0x7a40fb81f3002a 0xf8c2bd802b0076) (w 0x151a014c0290baa 0x141c0f485cd06e6 0x62405885cb03ee 0xae2b2858300da)) (q (w 0xee0ed86890959 0xffc07c86f30b95 0xec03683cd0962 0x14d42b285cd06f6) (w 0xdcc10183b68077 0x6ec1fb83ab096a 0x1b42b282130312 0x173401d81a90306)))))) (q (q (q (q (q (w 0xf842bd85d50056 0xa601485c907ce 0x1732015c3090d99 0x1fc05e86c30276) (w 0x159401480e30a0e 0xa5c35483488077 0x18b4245847d004e 0x12a425384af0816)) (q (w 0xdcc1a883cd0962 0x173401480bd0b9e 0x9e01d85bb0b92 0x9e01386370b95) (w 0x141c01480bd0d89 0xe542e583730146 0xc3436680a10256 0x9e2e68027063e))) (q (q (w 0xa4013820904f9 0x6a403640278aca 0x14d431e86d70077 0x1b0c048837b080a) (w 0x1fc07384ed017a 0xf842e480e30a0e 0x159401385d50052 0xc642ea40278b9a)) (q (w 0x15ec1f385c907c6 0x1bac0154083804e 0x176c0c280ea8057 0xac04b831d0c76) (w 0x17241f185d50106 0xa4013857b07ce 0x6b2015c027035a 0xc542e44083804e)))) (q (q (q (w 0x15ec1f185d507ce 0x89c1fc4097804e 0x1a2c1dd85ad071e 0xc241a686cd0752) (w 0x20c0ea80970b76 0x173409d813f0b96 0xf9c2e4802b0052 0x9c2bd83e30baa)) (q (w 0x3c4310402b80da 0xf8c2ea85cd0276 0x9c2bd83e70b92 0x141a041c02b0312) (w 0x20c27680dd0462 0x9c2bd83e70b92 0x9e2b2802b0052 0xa62ef80cf02d1))) (q (q (w 0x1fc015c0430d5d 0x36c072851109b2 0x21c2ea4083817a 0x177c06b80430d5e) (w 0x20c355843b09b2 0x15042b8809309ee 0x16e402384d8812f 0x25433981530072)) (q (w 0x144403f80c90d5a 0x13dc041801503ee 0x15042b885df012e 0x11e27b83170126) (w 0xa2041c11101a1 0x175408a85b90042 0x15c404980470be2 0x171a010c5f90a82))))) (q (q (q (q (w 0x1b3a014c5d500e6 0x68c1778387016a 0x182404385a9038e 0x102c21b82d30312) (w 0x117c305846907fe 0x44402e40478c3e 0x24e1e4866480bb 0x98a02ec18900b9)) (q (w 0x540dc4097849e 0xa3c1d140ad824a 0xfe0be803e8163 0x2d6276800509d5) (w 0x36e366800505d9 0x3762e680050b81 0x1b2075c0130b91 0xf942c240ef895a))) (q (q (w 0x11e1f2804681e3 0x1b4207cc06700e6 0xd5437d4105810e 0x72405f83e88243) (w 0x49e27585050247 0x1ac2095c1d900d9 0x4c29a413785a6 0x4fe29f844f0277)) (q (w 0x9ba0a3c56d0d21 0x14a20a4c34f0676 0xf3429d82450332 0x14c429f8535065e) (w 0x5460028534829f 0xbd40a441538a66 0x14fa0a4c2cb02a6 0x54609f853702a2)))) (q (q (q (w 0x9bc0a9c20d0dd5 0x53c0a481510a66 0x14ac29f813f0a6e 0x4ec2a0413f87c6) (w 0x1b209dc53f027e 0x674036413f83ae 0x1e60c780788293 0x1b203ac07500d9)) (q (w 0x66c036406f80de 0x40e081806c829f 0x1b2083c10700d9 0x63c08541098212) (w 0x5460e9806c8217 0x1b2004c18f0011 0x9c2e940218042 0xefc141836280db))) (q (q (w 0x5c04c415d872e 0x57e00986da802f 0x122c0cf83c70b2d 0x58625884a7086e) (w 0x1ca008c1410021 0xc1c22e407380ce 0x4440b041418626 0x7a42f6837082c3)) (q (w 0x58625381610916 0x5b205ac0b509e9 0x1420acc15902b6 0xb3c1748019009e) (w 0x13e11b826704c6 0x4c0adc05504a5 0x58e0138345009e 0x13a0b3c31501d5))))))) (q (q (q (q (q (q (w 0x56e0b1816702b6 0x3409682ad0779 0x6c0a580790216 0x8dc1b2835f05d2) (w 0x4cc18983070596 0xba200dc04f02b6 0x4b434540198032 0x15415681450216)) (q (w 0xa8c129825f0032 0x174c009804f046e 0x6e11b83650036 0x2600d800905d1) (w 0x6e00582bb012d 0x1924167812f00a1 0x1c4110826704c6 0xc84187801b05d2))) (q (q (w 0x18200dc2370012 0x24187801b0032 0xf842b84009846e 0x100408285648033) (w 0x14dc194802c8037 0x1922016c4ef09a2 0x2600482e9029e 0x861f080210d75)) (q (w 0x842f881570ae1 0x13e013813b07c2 0x13c028c013004d 0xf7c1d7835e809f) (w 0x128c00a830100ab 0x9c1f380130b0e 0x13c2da82bb058a 0x13ba027c3e1046e)))) (q (q (q (w 0x5d42b34061861e 0x20404886c30806 0xcc413c8509018a 0x15f42ec801500aa) (w 0x134411b85b507c6 0x3ac2ef85c9059e 0x2417a82c5009e 0x1624187802c80e3)) (q (w 0xb1415d804f059e 0xb6038800905ea 0x13e2be81810075 0x2fc26886ff0a11) (w 0x72402780bd0196 0x8dc0c1803b0b92 0x18400482f50afa 0x3ac2ef802d07c6))) (q (q (w 0x3b2027c00905ea 0x177c1f1857d0306 0x18600482f501d6 0x15f2038c18304ad) (w 0x16241cb83e3015e 0x177c016804f00c2 0x13e00482f501d6 0x1861cc810706c5)) (q (w 0x44403d86ed0d65 0x159c2ec8329010e 0x1724016836501ea 0x2417a804f0a6e) (w 0x55c2f8404f846e 0x4c09d83e10042 0x8dc3174021809e 0x86010802680f3))))) (q (q (q (q (w 0x33c1f481bb0159 0xeac187830309ee 0x60c07683bd0946 0xb404383e10d76) (w 0x4c11b85b5009e 0x843248103004e 0x27419640218d32 0x2640a886990372)) (q (w 0x2417a85c3024a 0x62016c23700c2 0x66027802100f2 0x8600482f504ea) (w 0x143a027c01501e1 0xf441988333005a 0x174c11b8061009e 0x2400c82f50bba))) (q (q (w 0xdc0948062805b 0x9941df80ed04a6 0x25426b8039030e 0xde2e9808701a6) (w 0x18e201868f04ed 0x174c05480cf006e 0x135c03184b8806f 0x4ac031c087042e)) (q (w 0x1614016803709ea 0x14fc02781090042 0x1842b786490206 0xbd42ee85d3046e) (w 0x3c2010c0090032 0x35c15a8349005a 0x135c25c840b0902 0x40c29f8021059e)))) (q (q (q (w 0x174c2b780870c92 0x2400c82f50bba 0x8600c85d301fe 0x17e2016c0130ba5) (w 0x5cc182403781e2 0x13e18784b70712 0x33c030c6e90add 0x1a6401b804f09ea)) (q (w 0x1e42e982f50bba 0x6ec01080090032 0x8dc1cc835e806f 0x33c0e486e8809f) (w 0xc3c27a856f00f7 0x4e404640978bf2 0x1c412b853f030e 0x13d419680cf0392))) (q (q (w 0x15ba038c5f90bba 0x60c198853f00c6 0x12dc1d480ed07be 0x5404b80710642) (w 0x174c17a85dd009e 0x2400c80790042 0x3c432480f5006e 0xbd42ee80790bf2)) (q (w 0x212004c0090032 0x26400b817100b2 0x1a841a7401781be 0x86009806c8033) (w 0x187201bc03b0275 0x142b2403b83da 0x4ea027c5670ac6 0x40c09d40598306)))))) (q (q (q (w 0x1c61f0849e80c7 0x84a03cc08b054d 0x142664085802a 0x8a045c4cf09ae) (w 0x31c2874023859a 0x25e06684f4811b 0x276315831709c5 0x2a623f801308f1)) (q (w 0x6ba025c0df0095 0x4ac00b40af86fa 0x3361b982a0802f 0x4ea06fc1790275) (w 0x13409d40f1830a 0x406080813a809b 0x4ea081c12f0275 0x47c08d41058262))) (w 0x42608f810c820f 0x872085c11f0359 0xf84054410d823e 0x47e03183648237))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749342159459622661963987299036446724),(1,8376892688969767052955846305038345),(2,123703179010133),(3,119860593524869),(4,15369674953),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,13134550210374361554989),(9,2072663),(10,12953575596),(11,7674714833305776300084),(12,8302007725051711062136),(13,1294359),(14,123709286776896),(15,56825601668094157741260933),(16,253),(17,1013429776952729672),(18,7449862207),(19,991318),(20,16913170556),(21,4464580462741094055953),(22,2072696),(23,860217768954560534),(25,1134986279256858657),(27,12952436776),(29,11437373171306787676191),(30,32644797613767974040477737),(31,112713432309933),(32,7637744768020833730696),(35,4612122915425703354421),(37,905329638645047431),(38,110510113611816),(39,116556353503286),(40,2072697),(42,1031446374485885118),(43,515043812097070227874227822728),(44,12953460776),(45,62871780364728738858016904),(46,3800484172986658922518),(48,540479788067233824),(49,125905154768936),(51,16979255381),(53,15385071003414905135109),(54,86),(55,86321663205428),(56,8264798944243613671545),(57,8322211925),(58,86321663090740),(59,67),(60,15237433991081509568543),(61,4612122915423690072093),(62,1012738319093439253098075930628),(65,36574064795469738422902806),(66,869298093988085920),(68,14647106643980540108804),(69,123709286383632),(70,86869472190497),(71,382851050450894856),(73,46732666994710),(75,85769960562721),(76,106115557081140),(78,68009936211291026701598751),(80,14027448510),(81,13893116063),(82,1261061227816607773),(83,66527433515093),(84,80273342496892),(85,15237402456538739040278),(86,869298093853868186),(87,124825391327875845084078121),(88,138554371768492),(90,123709286481948),(91,563009332753899549),(92,67102393593621030745907350),(93,67102393593621030745907342),(96,130856984993982),(97,2535556246633138598867306583080968),(102,110629920908487532063866950),(104,36574064795469738422878230),(105,10330613578273650974737),(109,8302016734450123636857),(110,123709286195302),(111,11879686184),(117,16980377696),(118,13893181616),(119,1026874047126208553),(120,11879456808),(121,3726634162791054237737),(123,1540282755446259743),(124,436896998315450421),(125,869298092913451057),(127,8322482263),(128,125905692565544),(129,11074084904),(130,792724804889280552),(131,11208278057),(132,1026915284114505769),(133,1572905),(134,434217),(138,463918595274367017),(139,28790415445),(140,1135017065582633065),(141,657599221734514785),(143,125907235143720),(144,4611924736697375571976),(145,4611933745546032029718),(146,12483674284),(147,524934334982823161543610769430),(149,106115556941876),(154,13208413748962578186278),(155,391859898771750929),(158,1135032462235525292),(159,106115557072948),(160,1013427027972718656),(161,544992736026288150),(163,869298094659068061),(164,103365100077108),(166,7261357684284088551168453196193858),(168,783720903834050612),(169,123708951240865),(170,13909313462568936349751),(171,4464575984431777882153),(172,4464612022574645682223),(174,125907840139428),(175,65977207939137),(176,113949449321478517550407721),(178,7010555477762455625873),(181,13208413752811003355174),(186,124825465155388385798840342),(187,1076479072157638852),(200,4612077878327770497053),(204,13909313462568936325175),(211,391847256468676661),(216,1013427027637223620),(217,16980279416),(219,206716307021865),(222,4464580496829645897783),(232,12101532542244949114885),(238,1026926830597570717),(239,188022797295635),(240,7121298993149788815517),(242,1261055726500159496),(243,4464575966839457521686),(259,391859901724811305),(263,423386199433068552),(264,106115489849489),(266,80273342496835),(267,869299194304897169),(268,13960339632),(269,188022595969055),(271,108311694327940),(274,107599010100150317097787465),(287,4464580474287509782550),(289,108202698242201286787850313),(292,1139530566788038776),(294,123709354000504),(299,125907840344240),(300,125907236135076),(308,138553767764175),(312,138553499222172),(313,36573806527536961952342057),(316,122609238007904),(317,1135032458745421929),(323,15973589168),(325,123708883837048),(331,13208337187768711651407),(339,15237433991081509568534),(343,20871569493),(348,119860593524838),(362,1265541735216627734),(370,125357748330601),(386,113812943798447),(392,1008872844031688745),(402,2287643984012358369288),(438,13208337187768711503919),(452,106115557081245),(467,201218077605934),(476,423386199433338912),(492,28412966764657727848554518),(500,270246217769025558),(502,32038895686787773401235486),(509,1261048032200409105),(511,3547445),(515,31433842382079912250097672),(517,3547417),(519,262470492037476332793191841836),(521,15972687935),(525,124825391327875843876003871),(530,13208364209366676987945),(532,1026943868463816800),(535,869283249305419806),(536,62870636653085369849487502),(539,3547447),(550,1026900988382969956),(553,3514697),(554,900800198816596040),(555,125352446599209),(557,954843394345042004),(565,3800484190580992712726),(575,80273342496854),(581,3383655),(583,3088743),(584,855787295844065437),(586,80273342496822),(589,80273342496870),(591,1008886589873487968),(592,119860593524790),(593,1135026966690889852),(601,657604719426961424),(602,544992733543440434),(622,1387164214124494853),(641,711649014467035166),(651,27649114134),(652,1540287703248609299),(653,3579091736499086155798),(655,206716307038249),(686,12618036865013211799574),(694,12953534641),(708,1008926177124515936),(709,106115690315806),(719,117111814070392),(720,423386199433150495),(722,80273342496888),(724,1396163717401862197),(737,14899601567),(769,3416421),(771,1540284404713701407),(772,169328817659957),(773,3383639),(775,3383607),(776,869299194304913553),(777,279253417023766550),(781,1396149973036736534),(787,869283245211705367),(788,725145517147291678),(794,169328482099236),(799,869291495843684413),(800,3136315825087154921508),(808,1135032465523712120),(816,391859901187940381),(817,391859901523484704),(819,129757473218736),(824,1396146124611698710),(829,1540278906820018231),(835,109959283810345),(839,65974388989991),(840,869298093987979421),(845,125907840344228),(848,123710025072760),(854,18858582120),(855,544992731664138248),(858,47834460512288),(861,138551350992993),(866,544992733207724063),(875,1387177408398270493),(877,138546518958145),(879,382851050383843350),(884,391846156621488160),(885,15101190334),(887,391859900986613813),(893,1387177408264028189),(896,3210116305033915318294),(897,3800421139084684468265),(900,981897982156275784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2755598,get4 s2755598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2755598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x127a080c10104b1 0x2041ec411b8236 0xcc423f833d0a06 0xc5c00780a90392) (w 0xd3c01184b28253 0x12d405e80cb06f2 0x126c24a81890dd2 0x3c0e483070b4a)) (q (w 0x11fc0548129062e 0xf341bc849a8047 0x1b5c24a412988aa 0x3c09484b107fe) (w 0x8c17a85a5062e 0x3e2d2811b0152 0x2a4011c00500e1 0x1694007845b08fe))) (q (q (w 0x2a401185a4801f 0xdcc24d402388fe 0x90c0a6411b8b4a 0x21c33d82f305b2) (w 0xd4424582450c16 0xb6403e849c8253 0x914245814d019a 0x96c14b860b0a32)) (q (w 0x8940e881290006 0x12a43018215048a 0xd4425784530916 0x46c1e684a70936) (w 0xe2d2847f0152 0x87c12081b100e1 0xc22a802308b6 0x126c0cc85a50152)))) (q (q (q (w 0x169423f811b079a 0x692001c44d092a 0x10941398025804a 0x126a038c0870222) (w 0x47c22a8495022a 0x8c22d80030012 0xe10f800f08fe 0x17a41e6848f02d5)) (q (w 0x9ec04081428047 0x1f601485b90012 0x16dc2e9824501ed 0xe5c02c83be8153) (w 0xc403240cd858e 0x242d7403180d2 0xe4c07e835880cb 0x10a41bc806480d3))) (q (q (w 0x43c38040658bb2 0x3de0438105006e 0x3dc07a864100c5 0x3f6169822304c2) (w 0x3f4080801500a9 0x9c202ac0590ace 0xc04f80ad039e 0x49411d80f7009a)) (q (w 0xeac0bb839906ba 0x159c02a83bd077e 0x172417b80eb0b7a 0x16407682570b12) (w 0x10a403283dd00ab 0x177a04fc3bd0afa 0x27c056c3e301d6 0xc44056857d00b2))))) (q (q (q (q (w 0x142406285a0813f 0x16f402a833104f2 0x15f421480650b92 0xb3c26882c5015a) (w 0x176202ac311013e 0x15602a85af06f2 0x84c05e86c5085d 0x186c0f381e900b2)) (q (w 0xffc37d84ef086e 0x1960c483cd0962 0x9621b8025054d 0x12c425381110106) (w 0x21c03283cd006e 0x262032c5d90ace 0x13bc36b813f027a 0x175c038805903ba))) (q (q (w 0x122c12285af0012 0x129c0cc843707fe 0x16f42ec83cd0962 0x159c2ef8065014e) (w 0x15602a80eb0b92 0x15602a80ad0af9 0x1962e080830ac5 0x14404fc2dd0051)) (q (w 0x18d2053c05507c2 0x1262056c10501ea 0xa7c1d3806d0112 0x8c338813502b2) (w 0x122c26e80ad021e 0x12c4253843707fe 0x1342d38189079a 0x15c42f4837300b2)))) (q (q (q (w 0x8e00485f1006e 0xf342b88155004d 0x171c01185b906f2 0xf842f883e10d76) (w 0x10dc24580708047 0x15c40db84b1094e 0x58419880ae809b 0x9142b883cd094e)) (q (w 0x1342f480090b72 0xdec1f085c700da 0xf8405385f10046 0x15c2011c05500a2) (w 0x14403685f1022a 0x17a2038c05507c2 0x171c2dc8009009a 0x14403680710be2))) (q (q (w 0xf8404f805507c2 0x462026c05500a2 0x9a038c27b0012 0xbc2b84089810e) (w 0xe41ff80ac805f 0x1c41e686af0962 0x15c402c83ab023a 0x2b60aa83cc814f)) (q (w 0x1b42f8807100fa 0x284251833f0a22 0x29c1de828707be 0xbe2b88059005e) (w 0x128c1c483ab050d 0x1444051830f0422 0x33c01980c909ee 0x1642b88089005e)))))) (q (q (q (q (q (w 0x8c026809f0b8e 0x1541f080510d76 0x14435d804d006e 0x37c1df402380aa) (w 0xf8c00e402f8732 0xce02880230052 0xf8c2f880ad004d 0xf8c028857100a2)) (q (w 0x1441f185b90232 0xde4056855a809b 0x13401385770b02 0xc1c13484a2809b) (w 0xcc004831307c6 0x1560118051009a 0x2402a82690281 0x8c028804d0066))) (q (q (w 0x34005800e8067 0xaf410c400f800e 0x9141bc81bc809b 0x37402780050b56) (w 0x1560118345004e 0x782007c307001d 0x1bac007407181ce 0x8c02a83130046)) (q (w 0x16a404e858a80fb 0x8c1e684b1086e 0xcc0f4802700aa 0xbc15e800e8113) (w 0x5404482e5019a 0x8c019805500fa 0x1282007c033006e 0x8c02a83070626)))) (q (q (q (w 0x1c241d280c080fb 0x8c37581150106 0xc1c15c4083810e 0x8c37586870106) (w 0x154375807d0626 0x20e013800f0046 0xae2044c111047d 0x79418384f30636)) (q (w 0x2242d9850d0092 0x13403e80870d5a 0x7a400a81f702fa 0x9c00786870106) (w 0x3e019802300aa 0x3400580070005 0x1a005c313000f 0xc1c005400d860e))) (q (q (w 0x41408786708017 0x48421380390c1e 0x1a024c1890dae 0xb2c183834f0676) (w 0x36a02ac2f50626 0xe24042803f0616 0xef41d580ed0066 0xfe00780230596)) (q (w 0x2c4045835d00ad 0x1ba4081814b0196 0x2d409381c90092 0x199c0278087007e) (w 0xd142e382cb00b2 0x9c002803300a2 0x13a01fc00f0046 0x15401f80dd02ae))))) (q (q (q (q (w 0x3c0118345004e 0x158c05b84e2807f 0x1409340498ae2 0x12401380290036) (w 0x14402c8667071e 0xfc07180e7001e 0x3200dc0230066 0x3b41de81770466)) (q (w 0x6c17a82cb00b2 0x43400780330046 0x692006c033006e 0x94253401b8826) (w 0xdec28f80650962 0x1404385c10222 0xd140068027009e 0x189c01540058046))) (q (q (w 0x340138345098a 0xcc01180e9017a 0x10dc00d8078804b 0x34425884a7074a) (w 0x4440138087079a 0x3c0028055004a 0x134c261800d0046 0x9404386af0086)) (q (w 0x2f4006802708ae 0x2401980e901c6 0x3c002802300aa 0x5740268006800b) (w 0x62c1f6400d80c6 0x199a007c1a50346 0x7bc207401b8732 0x1fc1f48613037e)))) (q (q (q (w 0x8c0e383e88047 0xc3c003402380fe 0x3fc2e940078642 0xc340518248804b) (w 0xc5c27a40278b0a 0x33c12685dc8053 0xae2e981c90dd2 0x28c015859f09e9)) (q (w 0x161401385f90ade 0xae0ee8690804f 0x16a430480590c7d 0x10d42168629040e) (w 0x16142b78117008e 0x9c2e285d300e6 0x1a013c5b70166 0x1ec07f40338146))) (q (q (w 0x13d201fc5d30ade 0x9c004803f0056 0x179a015c58500b2 0x1714004802b00ba) (w 0x15bc043802701f2 0xa2a015c5ef0ba6 0x13d402c8071060a 0x1542e281890322)) (q (w 0xfe01085f90ba6 0x171401f81e90ddd 0x4342b785d300aa 0x161401585dd0c52) (w 0x242013c0270166 0x9c28780c90102 0x2a4239840b0ba6 0x9c28783330bde))))))) (q (q (q (q (q (q (w 0xe44035402b8ba6 0x1a412380230002 0x181c10d81df0226 0x182c03c81750076) (w 0x101420186030c1e 0x62419980c90102 0x179c012809106a2 0x168c07c85c50012)) (q (w 0x143c06480810be6 0x174c2f7802b004e 0x48c01440018ade 0x9c28785d30102) (w 0x42ee80210bf2 0x8c33185c48047 0xa62e985b7048a 0x8c17c831b0031))) (q (q (w 0xa406284d705a2 0x20409184f501ce 0x842fc80270a1e 0x174c2c280010bba) (w 0xa2a00cc5ef0ade 0x17742c2805901da 0xc5c2e287030002 0x143c040812309ea)) (q (w 0x842fc85d3004e 0x15bc00c80010bba 0xb436d40018bde 0x174c04b80608033) (w 0x8600080250386 0x940e180610ba5 0xc8c0d940238002 0x8040d340278bf2)))) (q (q (q (w 0x9c0e185d30ade 0x601180210002 0x51a010c3170bb9 0xccc28781f70922) (w 0x15b410580b88047 0x10c4018805e804f 0x14000402980a6 0x24134800a8003)) (q (w 0x5fc02080068017 0x401b400780a6 0x9600280248057 0x92016c1150bdd) (w 0xdc2c2403187ca 0x400285dd0062 0xee0158584806f 0xfe0f486eb0499))) (q (q (w 0xb441de83a90499 0x100c1fd84d701e2 0x21c2db82450156 0xdc01f800900da) (w 0xec00285ef000a 0xb40364037800a 0x242db8037005b 0x26002856f000a)) (q (w 0x17141f280730ba5 0x143a01bc0050012 0x35c06484d70422 0x174c01183b8807f) (w 0x4ac01f80090b8a 0xb42db40418002 0xdc0208584805b 0x174a01bc0050ade))))) (q (q (q (q (w 0x24c16a40418d6a 0x33c02040478122 0xdc27a80090b8a 0x171201bc0050ade) (w 0x40a44041800a 0x13600080988093 0x542027c00101dd 0x403740518002)) (q (w 0x15e000812a80a7 0x5a02cc00100e9 0x403140178002 0x6000800c80bb) (w 0x1772006c2af0349 0xa01bc037000a 0x170c028400380b2 0x14404686b480a3))) (q (q (w 0x1a84330802f016a 0xb2c34d85c50ba6 0x2017c05d0012 0xfec26b80f10616) (w 0x2d42ae84730816 0x21c16986610bde 0xbc2e285d30b6e 0x1bac14540018012)) (q (w 0x198405a800d03d2 0x17142e980870d1e 0xdc00280010012 0x36002803a8003) (w 0x5e16880170c21 0x5c05a81370115 0x76004801c805f 0x11a00dc17d0035)))) (q (q (q (w 0x21c14580b5017e 0x144017403b8b8a 0x1bac01d850f067a 0x17142db801b002a) (w 0x740158111022a 0x1b40438037000a 0x142f780090002 0x26002856e8003)) (q (w 0x1b7c05a40018002 0xa00ac5d305a6 0x4027400380a6 0x7600f81088037) (w 0x12200fc0050bcd 0x2ea00ec001003a 0x83c1988027006a 0x10c04d801d0006))) (q (q (w 0x84c045856d02fa 0xe02b80e30c22 0x2a00ec001003d 0x941f285dd07a2) (w 0x4328400b800a 0x198427a80310bba 0x941e8800b0082 0x2e03680050ade)) (q (w 0x31c0f580ab0a2d 0x16dc0368245010e 0x7e002856f0016 0x9e06a80450185) (w 0x8606c8021012d 0x384126803900b5 0x177416880f10186 0x9c26b802102be)))))) (q (q (q (q (w 0x11ac020801f0a1e 0x15bc043800b0b6e 0x74012806d000a 0x3400285ef00ee) (w 0x6941b6800e8017 0x2a006c00b0222 0x1c042400f8036 0x135c01c80e5030e)) (q (w 0xfc04380d3012a 0x17ba003c00b00ae 0x1c201801b8836 0x15c01980230a1e) (w 0x29427a40078016 0x6a003c585000e 0xf200dc00b0666 0xd4400680110726))) (q (q (w 0x17e400d85ef06ee 0x180c307848b0026 0x6400384050806 0x179c2f9800f010e) (w 0x142b780010016 0x16da003c0050bba 0x7f4085400d800a 0x54c126400f8016)) (q (w 0x3c002858500aa 0x1e020800d000e 0x15ba006c10b0015 0x1412a800b005a) (w 0x3e16e8007800e 0x1c03680810029 0xccc28d4011801e 0x23a009c007010e)))) (q (q (q (w 0x21c169804301ae 0x13200ac0070016 0x8440c3810702ca 0x143c26b804b03ee) (w 0x1b40028013002a 0xa2009c00b001a 0x85c04281f504d2 0x15c07382cb030e)) (q (w 0xc92000c00d0002 0x10c062840701f6 0x44428780010116 0x21c033801d06ee) (w 0x177402b80e700da 0x2c00680050026 0xa000c007001e 0x1b4043800103ee))) (q (q (w 0x1c00280130bba 0x6005800d001e 0x4dc0fb80170115 0x405a80110a1e) (w 0x1b404380130bba 0x1c007800d000a 0x400285ee8003 0x16dc079806c8003)) (w 0x1c000801d000a 0x90016 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h116 h120 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755598 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z1616 64),Z3341,(R u1 Z10 1)⟩,⟨(R u12 Z519 12),(R Z1931 u46 46),Z3764,(R u12 Z519 12)⟩,⟨Z922,(R u110 (R u101 Z2304 101) 110),Z3967,Z922⟩,⟨Z1225,Z2662,(R Z4072 u115 115),Z1225⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1698 65) 101),Z3524,(R u65 Z68 65)⟩,⟨(R Z666 u69 69),(R u37 Z1972 37),Z3833,(R Z666 u69 69)⟩,⟨Z999,(R u110 Z2373 110),(R Z4003 u115 115),Z999⟩,⟨(R (R Z1364 u28 28) u59 59),Z2797,Z4092,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z156 12),Z1765,Z3613,(R u12 Z156 12)⟩,⟨Z780,(R u120 Z2047 120),Z3896,Z780⟩,⟨(R u21 Z1080 21),(R u127 Z2428 127),Z4032,(R u21 Z1080 21)⟩,⟨Z1512,(R u57 Z2924 57),(R Z4117 u115 115),Z1512⟩⟩,⟨⟨Z400,Z1857,Z3708,Z400⟩,⟨Z812,(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3944,Z812⟩,⟨(R u85 Z1166 85),(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z4053 u91 91),(R u85 Z1166 85)⟩,⟨Z1542,(R u64 Z3276 64),(R Z4141 u115 115),Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1635,Z3437,(R u65 Z25 65)⟩,⟨Z528,(R u110 (R u101 Z1936 101) 110),Z3783,Z528⟩,⟨Z929,(R u110 Z2358 110),Z3972,Z929⟩,⟨(R u57 Z1239 57),(R u37 (R u21 Z2720 21) 37),Z4079,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1728,Z3564,(R u1 Z92 1)⟩,⟨Z671,(R u101 Z1988 101),Z3859,Z671⟩,⟨Z1016,(R u110 Z2377 110),(R Z4018 u91 91),Z1016⟩,⟨(R u92 Z1431 92),(R u127 (R u120 Z2840 120) 127),Z4100,(R u92 Z1431 92)⟩⟩,⟨⟨(R u12 Z161 12),Z1785,Z3641,(R u12 Z161 12)⟩,⟨(R u12 Z784 12),Z2052,Z3904,(R u12 Z784 12)⟩,⟨(R u85 Z1106 85),(R (R Z2457 u44 44) u46 46),Z4037,(R u85 Z1106 85)⟩,⟨Z1519,(R u57 Z2928 57),(R Z4124 u107 107),Z1519⟩⟩,⟨⟨Z405,(R Z1869 u116 116),Z3715,Z405⟩,⟨Z823,(R (R Z2167 u105 105) u122 122),Z3948,Z823⟩,⟨Z1199,Z2604,(R Z4057 u91 91),Z1199⟩,⟨Z1553,(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4146,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 Z1649 92),Z3458,(R u1 Z36 1)⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R u110 (R u101 Z1940 101) 110),Z3791,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,⟨Z945,(R u110 Z2365 110),Z3979,Z945⟩,⟨(R (R Z1310 u28 28) u58 58),Z2770,(R Z4083 u107 107),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z115 65),Z1735,Z3572,(R u65 Z115 65)⟩,⟨Z718,(R u101 Z1998 101),Z3864,Z718⟩,⟨(R Z1038 u116 116),Z2382,Z4022,(R Z1038 u116 116)⟩,⟨(R u21 Z1462 21),(R u120 Z2889 120),Z4106,(R u21 Z1462 21)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z1815 u107 107) u115 115),Z3656,(R Z188 u76 76)⟩,⟨Z792,(R u120 Z2057 120),Z3909,Z792⟩,⟨(R u85 Z1112 85),(R u57 Z2490 57),Z4041,(R u85 Z1112 85)⟩,⟨Z1530,Z3158,(R Z4128 u107 107),Z1530⟩⟩,⟨⟨Z492,(R u101 Z1891 101),Z3722,Z492⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2194 u44 44) u59 59),Z3953,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1216,(R Z2619 u59 59),(R Z4063 u91 91),Z1216⟩,⟨(R Z1577 u63 63),Z3321,(R Z4152 u115 115),(R Z1577 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1672 1) 37),Z3515,(R u65 Z63 65)⟩,⟨(R Z644 u5 5),(R u37 Z1960 37),Z3821,(R Z644 u5 5)⟩,⟨Z959,(R u110 Z2369 110),Z3987,Z959⟩,⟨(R u92 Z1325 92),(R u120 Z2792 120),Z4087,(R u92 Z1325 92)⟩⟩,⟨⟨Z141,Z1753,Z3606,Z141⟩,⟨Z773,Z2042,Z3876,Z773⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u127 Z2411 127),Z4026,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u120 (R Z2908 u116 116) 120),Z4112,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z334,(R Z1842 u44 44),Z3668,Z334⟩,⟨(R u12 Z796 12),(R u57 Z2076 57),Z3916,(R u12 Z796 12)⟩,⟨(R u21 Z1142 21),(R Z2563 u58 58),Z4048,(R u21 Z1142 21)⟩,⟨Z1538,(R u110 Z3204 110),(R Z4134 u115 115),Z1538⟩⟩,⟨⟨(R Z506 u76 76),(R u101 Z1901 101),Z3756,(R Z506 u76 76)⟩,⟨Z898,(R (R (R Z2273 u76 76) u107 107) u124 124),Z3963,Z898⟩,⟨(R u120 Z1221 120),Z2655,Z4068,(R u120 Z1221 120)⟩,⟨(R u127 Z1595 127),Z3328,(R Z4165 u124 124),(R u127 Z1595 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z1622 64),Z3432,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z520 12),(R u101 Z1932 101),Z3776,(R u12 Z520 12)⟩,⟨Z924,(R u110 (R u101 Z2311 101) 110),Z3968,Z924⟩,⟨(R u120 Z1226 120),Z2667,Z4074,(R u120 Z1226 120)⟩⟩,⟨⟨(R u65 Z70 65),Z1712,Z3525,(R u65 Z70 65)⟩,⟨(R Z668 u69 69),(R u101 Z1985 101),Z3835,(R Z668 u69 69)⟩,⟨(R Z1011 u28 28),(R u110 Z2374 110),(R Z4011 u124 124),(R Z1011 u28 28)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2804,(R Z4097 u124 124),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z158 12),Z1771,Z3614,(R u12 Z158 12)⟩,⟨Z781,Z2048,Z3897,Z781⟩,⟨(R u21 Z1081 21),(R Z2430 u107 107),(R Z4034 u91 91),(R u21 Z1081 21)⟩,⟨Z1513,(R u57 Z2925 57),Z4119,Z1513⟩⟩,⟨⟨Z402,(R Z1865 u116 116),Z3710,Z402⟩,⟨Z813,(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z3945 u91 91),Z813⟩,⟨(R u85 Z1169 85),(R (R Z2590 u113 113) u116 116),(R Z4054 u91 91),(R u85 Z1169 85)⟩,⟨Z1543,(R u64 Z3277 64),Z4142,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1637 92),Z3439,(R u65 Z27 65)⟩,⟨Z531,(R u101 Z1937 101),Z3784,Z531⟩,⟨(R Z930 u81 81),(R u110 Z2359 110),Z3973,(R Z930 u81 81)⟩,⟨(R u57 Z1248 57),(R u101 (R u85 Z2736 85) 101),Z4080,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z102 1),Z1729,Z3566,(R u1 Z102 1)⟩,⟨(R (R Z696 u10 10) u46 46),(R u101 Z1995 101),Z3861,(R (R Z696 u10 10) u46 46)⟩,⟨(R u92 Z1017 92),(R u110 Z2378 110),Z4019,(R u92 Z1017 92)⟩,⟨(R (R u92 (R (R Z1444 u76 76) u91 91) 92) u124 124),(R u127 (R u120 Z2841 120) 127),Z4103,(R (R u92 (R (R Z1444 u76 76) u91 91) 92) u124 124)⟩⟩,⟨⟨Z174,Z1787,Z3644,Z174⟩,⟨(R u12 Z788 12),(R u120 Z2054 120),Z3905,(R u12 Z788 12)⟩,⟨(R u85 Z1109 85),(R u110 Z2463 110),Z4038,(R u85 Z1109 85)⟩,⟨Z1520,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4125 u107 107),Z1520⟩⟩,⟨⟨(R u1 Z420 1),(R Z1870 u116 116),Z3716,(R u1 Z420 1)⟩,⟨(R Z824 u76 76),Z2188,Z3950,(R Z824 u76 76)⟩,⟨(R Z1206 u56 56),(R Z2615 u59 59),(R (R Z4058 u91 91) u115 115),(R Z1206 u56 56)⟩,⟨Z1559,(R u64 (R (R Z3288 u56 56) u63 63) 64),(R Z4148 u115 115),Z1559⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1656 u128 128),Z3500,(R u1 Z39 1)⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u101 Z1941 101),Z3792,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,⟨Z954,(R u110 Z2366 110),Z3981,Z954⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),Z2771,(R Z4084 u107 107),(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z118 65),Z1749,Z3574,(R u65 Z118 65)⟩,⟨Z724,Z2009,Z3866,Z724⟩,⟨(R u21 Z1045 21),Z2389,Z4023,(R u21 Z1045 21)⟩,⟨(R u85 Z1475 85),(R u120 Z2895 120),(R Z4107 u115 115),(R u85 Z1475 85)⟩⟩,⟨⟨Z287,(R (R Z1817 u107 107) u115 115),Z3658,Z287⟩,⟨Z793,(R u57 Z2067 57),(R Z3911 u115 115),Z793⟩,⟨(R u21 Z1131 21),Z2541,Z4042,(R u21 Z1131 21)⟩,⟨Z1532,(R u64 Z3162 64),(R (R Z4130 u107 107) u124 124),Z1532⟩⟩,⟨⟨Z495,(R u101 Z1892 101),Z3724,Z495⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2195 u44 44) u59 59),(R Z3954 u115 115),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u120 Z1217 120),Z2649,Z4065,(R u120 Z1217 120)⟩,⟨(R u127 Z1583 127),Z3322,(R Z4156 u124 124),(R u127 Z1583 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 (R u1 Z1677 1) 37),Z3519,(R u65 Z64 65)⟩,⟨Z647,(R u37 Z1961 37),Z3823,Z647⟩,⟨(R (R (R Z986 u81 81) u91 91) u115 115),(R u110 Z2370 110),(R Z3997 u107 107),(R (R (R Z986 u81 81) u91 91) u115 115)⟩,⟨(R u92 Z1328 92),(R u120 Z2793 120),Z4088,(R u92 Z1328 92)⟩⟩,⟨⟨(R u12 Z149 12),Z1754,Z3608,(R u12 Z149 12)⟩,⟨Z774,(R u120 Z2043 120),Z3881,Z774⟩,⟨(R u85 Z1060 85),(R u127 Z2416 127),(R Z4027 u115 115),(R u85 Z1060 85)⟩,⟨Z1500,(R (R u120 Z2909 120) u128 128),(R Z4114 u107 107),Z1500⟩⟩,⟨⟨Z335,(R Z1843 u44 44),Z3675,Z335⟩,⟨Z806,(R u57 Z2080 57),Z3940,Z806⟩,⟨(R u21 Z1144 21),(R Z2565 u58 58),(R Z4050 u91 91),(R u21 Z1144 21)⟩,⟨Z1539,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4136,Z1539⟩⟩,⟨⟨(R u12 Z515 12),(R u101 (R Z1904 u69 69) 101),Z3757,(R u12 Z515 12)⟩,⟨Z899,(R (R (R Z2274 u76 76) u107 107) u124 124),Z3964,Z899⟩,⟨Z1222,Z2656,(R Z4069 u107 107),Z1222⟩,⟨(R u127 Z1599 127),Z3331,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1627 u28 28),Z3433,(R u65 Z19 65)⟩,⟨(R u12 Z521 12),(R u110 (R u101 Z1933 101) 110),Z3778,(R u12 Z521 12)⟩,⟨Z925,(R u101 Z2317 101),Z3970,Z925⟩,⟨(R u120 Z1227 120),(R u37 (R u21 Z2716 21) 37),(R Z4076 u124 124),(R u120 Z1227 120)⟩⟩,⟨⟨(R u65 Z71 65),Z1724,Z3551,(R u65 Z71 65)⟩,⟨(R Z669 u69 69),(R u101 Z1986 101),Z3854,(R Z669 u69 69)⟩,⟨(R Z1013 u28 28),(R u110 Z2375 110),Z4013,(R Z1013 u28 28)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2806,(R Z4098 u124 124),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z159 12),Z1773,Z3620,(R u12 Z159 12)⟩,⟨(R u12 Z782 12),(R u120 Z2049 120),(R Z3902 u91 91),(R u12 Z782 12)⟩,⟨(R u85 Z1103 85),Z2435,Z4035,(R u85 Z1103 85)⟩,⟨Z1517,(R u57 Z2926 57),(R Z4121 u124 124),Z1517⟩⟩,⟨⟨Z403,(R Z1867 u116 116),Z3712,Z403⟩,⟨Z817,(R (R (R Z2142 u10 10) u46 46) u58 58),Z3946,Z817⟩,⟨Z1180,(R (R (R Z2591 u113 113) u116 116) u122 122),(R (R Z4055 u91 91) u107 107),Z1180⟩,⟨Z1544,(R u64 Z3280 64),Z4143,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1638 92),Z3443,(R u65 Z32 65)⟩,⟨Z532,(R u101 Z1938 101),Z3786,Z532⟩,⟨(R Z932 u81 81),(R u110 Z2361 110),(R Z3974 u115 115),(R Z932 u81 81)⟩,⟨(R u57 Z1251 57),(R u101 (R u85 Z2742 85) 101),Z4081,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z103 1),Z1732,Z3569,(R u1 Z103 1)⟩,⟨(R (R Z697 u10 10) u46 46),(R u101 Z1996 101),Z3862,(R (R Z697 u10 10) u46 46)⟩,⟨Z1027,(R u110 Z2379 110),Z4020,Z1027⟩,⟨(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u124 124),(R u120 Z2842 120),(R Z4104 u107 107),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u124 124)⟩⟩,⟨⟨Z177,Z1788,Z3649,Z177⟩,⟨(R u12 Z789 12),Z2055,Z3907,(R u12 Z789 12)⟩,⟨(R u85 Z1110 85),(R u110 Z2476 110),Z4039,(R u85 Z1110 85)⟩,⟨Z1527,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z4126 u107 107) u115 115),Z1527⟩⟩,⟨⟨(R u1 Z421 1),(R u37 (R Z1888 u5 5) 37),Z3718,(R u1 Z421 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2191 u44 44) u59 59),(R Z3951 u107 107),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1213,(R Z2616 u59 59),(R Z4060 u91 91),Z1213⟩,⟨Z1565,Z3317,(R Z4149 u115 115),Z1565⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1659,Z3505,(R u1 Z45 1)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1958,Z3818,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z956,(R u110 Z2367 110),Z3983,Z956⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R u120 Z2790 120),Z4085,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z125 65),Z1750,Z3578,(R u65 Z125 65)⟩,⟨Z734,Z2011,Z3868,Z734⟩,⟨(R u21 Z1049 21),Z2395,(R Z4024 u107 107),(R u21 Z1049 21)⟩,⟨(R u85 Z1481 85),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4109,(R u85 Z1481 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1818,Z3663,(R Z298 u69 69)⟩,⟨(R u12 Z794 12),(R u57 Z2070 57),Z3913,(R u12 Z794 12)⟩,⟨(R u21 Z1133 21),Z2557,(R Z4043 u115 115),(R u21 Z1133 21)⟩,⟨Z1533,(R u64 Z3173 64),(R Z4131 u107 107),Z1533⟩⟩,⟨⟨Z502,(R u101 Z1895 101),Z3752,Z502⟩,⟨Z883,Z2260,(R Z3958 u124 124),Z883⟩,⟨(R u120 Z1218 120),Z2650,Z4066,(R u120 Z1218 120)⟩,⟨(R u127 Z1588 127),Z3325,(R Z4157 u124 124),(R u127 Z1588 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1678 1) 37),Z3521,(R u65 Z65 65)⟩,⟨Z660,(R u37 Z1969 37),Z3825,Z660⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u110 Z2371 110),Z3999,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u120 Z2794 120),(R Z4089 u115 115),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u12 Z150 12),Z1760,Z3610,(R u12 Z150 12)⟩,⟨Z777,(R u120 Z2045 120),Z3887,Z777⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u127 Z2418 127),Z4029,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1506,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4115,Z1506⟩⟩,⟨⟨(R Z347 u69 69),(R Z1844 u44 44),Z3692,(R Z347 u69 69)⟩,⟨Z807,Z2117,Z3941,Z807⟩,⟨(R u85 Z1157 85),Z2586,(R Z4051 u91 91),(R u85 Z1157 85)⟩,⟨Z1540,(R u127 (R u123 Z3254 123) 127),(R Z4138 u124 124),Z1540⟩⟩,⟨⟨(R u12 Z516 12),(R u37 Z1906 37),Z3762,(R u12 Z516 12)⟩,⟨Z901,Z2276,(R Z3965 u91 91),Z901⟩,⟨(R u120 Z1223 120),Z2657,Z4070,(R u120 Z1223 120)⟩,⟨Z1606,Z3337,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u92 Z1633 92),Z3436,(R u65 Z23 65)⟩,⟨(R u12 Z522 12),(R u101 Z1934 101),Z3780,(R u12 Z522 12)⟩,⟨Z927,(R u110 Z2356 110),(R Z3971 u107 107),Z927⟩,⟨(R u120 Z1228 120),(R u37 (R u21 Z2719 21) 37),Z4077,(R u120 Z1228 120)⟩⟩,⟨⟨(R u1 Z90 1),Z1726,Z3563,(R u1 Z90 1)⟩,⟨(R Z670 u69 69),(R u101 Z1987 101),Z3858,(R Z670 u69 69)⟩,⟨(R Z1014 u28 28),(R u110 Z2376 110),Z4017,(R Z1014 u28 28)⟩,⟨(R Z1367 u59 59),(R (R Z2830 u56 56) u63 63),Z4099,(R Z1367 u59 59)⟩⟩,⟨⟨Z160,Z1782,Z3632,Z160⟩,⟨(R u12 Z783 12),(R u120 Z2051 120),Z3903,(R u12 Z783 12)⟩,⟨(R u85 Z1104 85),(R u64 Z2445 64),Z4036,(R u85 Z1104 85)⟩,⟨Z1518,(R u57 Z2927 57),Z4122,Z1518⟩⟩,⟨⟨Z404,(R Z1868 u116 116),Z3713,Z404⟩,⟨Z819,(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3947,Z819⟩,⟨Z1182,Z2597,(R Z4056 u91 91),Z1182⟩,⟨Z1545,(R u64 Z3283 64),(R Z4145 u124 124),Z1545⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u92 Z1643 92),Z3456,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R u12 (R Z587 u10 10) 12) u44 44),(R u110 (R u101 Z1939 101) 110),Z3789,(R (R u12 (R Z587 u10 10) 12) u44 44)⟩,⟨Z936,(R u110 Z2362 110),(R Z3978 u124 124),Z936⟩,⟨Z1288,Z2753,Z4082,Z1288⟩⟩,⟨⟨(R u1 Z104 1),Z1734,Z3570,(R u1 Z104 1)⟩,⟨(R u110 Z707 110),(R u101 Z1997 101),Z3863,(R u110 Z707 110)⟩,⟨(R u92 Z1029 92),(R u110 Z2381 110),Z4021,(R u92 Z1029 92)⟩,⟨(R u21 Z1449 21),(R u120 Z2888 120),Z4105,(R u21 Z1449 21)⟩⟩,⟨⟨Z186,Z1798,Z3651,Z186⟩,⟨(R u12 Z790 12),(R u120 Z2056 120),(R Z3908 u107 107),(R u12 Z790 12)⟩,⟨(R u85 Z1111 85),(R Z2486 u128 128),(R Z4040 u107 107),(R u85 Z1111 85)⟩,⟨Z1529,(R u57 Z3112 57),(R Z4127 u107 107),Z1529⟩⟩,⟨⟨Z491,(R u101 Z1889 101),Z3721,Z491⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2193 u44 44) u59 59),Z3952,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1215 120),(R Z2618 u59 59),(R (R Z4062 u91 91) u124 124),(R u120 Z1215 120)⟩,⟨Z1570,Z3318,(R (R Z4151 u115 115) u124 124),Z1570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 (R u1 Z1666 1) 37),Z3512,(R u65 Z62 65)⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R u37 Z1959 37),Z3820,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,⟨Z957,(R u110 Z2368 110),(R Z3985 u91 91),Z957⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),(R u120 Z2791 120),Z4086,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z127 65),Z1752,Z3579,(R u65 Z127 65)⟩,⟨Z743,(R Z2036 u56 56),Z3875,Z743⟩,⟨(R u21 Z1052 21),(R Z2406 u63 63),Z4025,(R u21 Z1052 21)⟩,⟨(R u85 Z1487 85),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4111 u124 124),(R u85 Z1487 85)⟩⟩,⟨⟨Z331,(R Z1839 u44 44),Z3665,Z331⟩,⟨(R u12 Z795 12),(R u57 Z2074 57),(R Z3915 u124 124),(R u12 Z795 12)⟩,⟨(R u21 Z1140 21),(R Z2562 u58 58),(R Z4047 u124 124),(R u21 Z1140 21)⟩,⟨Z1537,(R (R Z3183 u46 46) u58 58),Z4133,Z1537⟩⟩,⟨⟨Z505,(R u101 Z1896 101),Z3754,Z505⟩,⟨Z896,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3959,Z896⟩,⟨Z1219,Z2651,Z4067,Z1219⟩,⟨(R u127 Z1589 127),Z3327,Z4159,(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1692 65) 101),Z3522,(R u65 Z67 65)⟩,⟨Z663,(R u37 Z1970 37),Z3830,Z663⟩,⟨Z989,(R u110 Z2372 110),Z4001,Z989⟩,⟨(R (R Z1363 u28 28) u59 59),(R u120 Z2795 120),(R Z4090 u115 115),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z155 12),Z1763,Z3612,(R u12 Z155 12)⟩,⟨(R u12 Z778 12),Z2046,Z3892,(R u12 Z778 12)⟩,⟨(R u21 Z1077 21),(R u127 Z2424 127),(R Z4031 u124 124),(R u21 Z1077 21)⟩,⟨Z1507,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4116,Z1507⟩⟩,⟨⟨(R Z352 u69 69),Z1851,Z3707,(R Z352 u69 69)⟩,⟨Z811,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3943,Z811⟩,⟨(R u85 Z1159 85),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z4052 u91 91),(R u85 Z1159 85)⟩,⟨Z1541,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4139,Z1541⟩⟩,⟨⟨(R u12 Z518 12),(R u37 Z1912 37),Z3763,(R u12 Z518 12)⟩,⟨Z903,(R u37 Z2287 37),Z3966,Z903⟩,⟨(R u120 Z1224 120),Z2661,Z4071,(R u120 Z1224 120)⟩,⟨(R u64 Z1610 64),Z3339,(R u64 Z1610 64),(R u64 Z1610 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
