import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 860289795624386718) (lf 127008828350631)) (node (node (lf 1155085) (lf 13087408144) (lf 1155085) (lf 1155085)) (lf 11879686309) (lf 14027382981) (lf 62129856946225)) (node (node (lf 3691175955) (lf 1925155) (lf 3691175955) (lf 3691175955)) (lf 3959857203) (lf 15101206735) (lf 1711436586065756268)) (node (node (lf 18144022470673) (lf 15302418532) (lf 18144022470673) (lf 18144022470673)) (lf 16845889723) (lf 15101173917) (lf 3522847))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 106115557171377) (lf 1925227)) (node (node (lf 87420906365063) (lf 105563585773596) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 1925325) (lf 1153054011731837104)) (node (node (lf 819742003734659206) (lf 125355600674856) (lf 819742003734659206) (lf 819742003734659206)) (lf 93091568025196665124454420) (lf 6107586579) (lf 210014103650366)) (node (node (lf 6510092321) (lf 15772336214) (lf 6510092321) (lf 6510092321)) (lf 68723839311901) (lf 105784551419033653416149022) (lf 3309867))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 680003) (lf 68726792429613)) (node (node (lf 7674638247921714299016) (lf 100066161770526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688745) (lf 15906480325) (lf 2056419)) (node (node (lf 10404369013426501148690) (lf 15772057652) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1396149973036613654) (lf 5839052823) (lf 3162371)) (node (node (lf 303139) (lf 138553766936676) (lf 303139) (lf 303139)) (lf 139101174472877) (lf 15101321425) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 15369543813) (lf 7584211023)) (node (node (lf 1946329107) (lf 12080930868) (lf 1946329107) (lf 1946329107)) (lf 132504104607919) (lf 14966972615) (lf 17181909176)) (node (node (lf 12684894365) (lf 12885450816) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 6376087635) (lf 3244303)) (node (lf 88253503491431971867082756) (lf 4228341815) (lf 107598678058756990325784612) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 35738221944865) (lf 130857387475110)) (node (node (lf 9887797121270329483268) (lf 126453501706256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 13960265924) (lf 62129722499121)) (node (node (lf 3691175943) (lf 16107462768) (lf 3691175943) (lf 3691175943)) (lf 12282405043) (lf 132505178595473) (lf 14020088513050675347516)) (node (node (lf 4362346527) (lf 1597547) (lf 4362346527) (lf 4362346527)) (lf 1548349) (lf 16980222109) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 106115288670369) (lf 1007723)) (node (node (lf 113811198713999) (lf 123155772080156) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 1794243) (lf 1153054011597390000)) (node (node (lf 1543675913) (lf 131952670539816) (lf 1543675913) (lf 1543675913)) (lf 101716973625493) (lf 1728659) (lf 141304224751809)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (lf 68723570745373) (lf 123710025162911) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (lf 101716168335497) (lf 1728707) (lf 132507057823917)) (node (node (lf 1204243) (lf 117658348077086) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 1695823) (lf 1859763)) (node (node (lf 102815008776339) (lf 105565330604086) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 122609976533143) (lf 3252619)) (node (node (lf 1351843) (lf 136354877866086) (lf 1351843) (lf 1351843)) (lf 139100905971869) (lf 15101206689) (lf 3408193))) (node (node (node (lf 1140924421) (lf 3441023) (lf 1140924421) (lf 1140924421)) (lf 1433763) (lf 12027664488512300269574) (lf 110620845065368920025317422)) (node (node (lf 3556941829) (lf 12886237248) (lf 3556941829) (lf 3556941829)) (lf 106114751766673) (lf 14966972559) (lf 2056315)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 2056411) (lf 3375385)) (node (lf 125905692598437) (lf 4228309023) (lf 129757741858980) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 1441187618913386528) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 136349106503696) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 13960265864) (lf 13577312604388730732592)) (node (node (lf 47832447049751) (lf 16912769148) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 132506252353741) (lf 17249050861)) (node (node (lf 2214830097) (lf 16643981379) (lf 2214830097) (lf 2214830097)) (lf 33539064504349) (lf 6510338135) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 9445602264933595545776) (lf 2056427)) (node (node (lf 927837190414786694) (lf 15771861020) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 5436448837) (lf 958515)) (node (node (lf 188425) (lf 105565196386356) (lf 188425) (lf 188425)) (lf 846776247694688404) (lf 1728709) (lf 141303956250849)) (node (node (lf 123705863938193) (lf 131956428636256) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187741) (lf 1008928926708973774) (lf 3522869))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (lf 101716705222793) (lf 1679557) (lf 139104127590573)) (node (node (lf 10134659219) (lf 10604077086) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 5436465167) (lf 8121131109)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (lf 855785096552530070) (lf 122060220711062) (lf 3416479)) (node (node (lf 1351717) (lf 16643981419) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 6913040483) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 85771570872336) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 15503909063) (lf 131407143362735)) (node (node (lf 12147925139) (lf 14362001443) (lf 12147925139) (lf 12147925139)) (lf 132504104607913) (lf 62128917192783) (lf 1007707)) (node (node (lf 7010483411371519295630) (lf 131954281152576) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1116998273120764072) (lf 1843419) (lf 3522841)) (node (lf 99517413499013) (lf 106115691405471) (lf 1892455) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 100616656707719) (lf 106115691389105) (lf 66528037642341)) (node (node (lf 25840603766799) (lf 10940022812) (lf 25840603766799) (lf 25840603766799)) (lf 4228259887) (lf 12175328519692063703106) (lf 141303419363505)) (node (node (lf 100615985488007) (lf 11274838056) (lf 100615985488007) (lf 100615985488007)) (lf 11363464594523139899412) (lf 16174948497) (lf 7449862207)) (node (node (lf 53328528777233) (lf 123159664394326) (lf 53328528777233) (lf 53328528777233)) (lf 35738221977629) (lf 6376087583) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 9445602263833815416992) (lf 62129722662957)) (node (node (lf 82209907429036952849055752) (lf 10603487262) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715618958) (lf 14027432133) (lf 811091)) (node (node (lf 17044376608787) (lf 123157382692916) (lf 17044376608787) (lf 17044376608787)) (lf 34638307581975) (lf 1761367) (lf 1157563659344281792)) (node (node (lf 1008911880453079196) (lf 15301697636) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557138605) (lf 1004422578034032798) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 828755251310133384) (lf 1613957) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 14027448519) (lf 7852564533)) (node (node (lf 10478020867438799912972) (lf 15772074038) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 106115288719541) (lf 991319) (lf 3383707)) (node (node (lf 55528894308389) (lf 136355548954736) (lf 55528894308389) (lf 55528894308389)) (lf 4362592311) (lf 1876069) (lf 3293509))) (node (node (node (lf 9731907717) (lf 92368640737296) (lf 9731907717) (lf 9731907717)) (lf 7315267629) (lf 118211393151111) (lf 1076488969238724782)) (node (node (lf 12147925125) (lf 15301640227) (lf 12147925125) (lf 12147925125)) (lf 8855301943827497320616) (lf 53331750395921) (lf 16980598971)) (node (node (lf 8191210140627843072142) (lf 14362894422) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12819341499) (lf 1843405) (lf 3490077)) (node (lf 6641602578041397330052) (lf 105015911309471) (lf 13208364209916567371814) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 1581121) (lf 130857387704518)) (node (node (lf 15944059559941) (lf 117657408552976) (lf 15944059559941) (lf 15944059559941)) (lf 12685025453) (lf 13356277897) (lf 62129856913457)) (node (node (lf 2080563207) (lf 1335403) (lf 2080563207) (lf 2080563207)) (lf 3557187603) (lf 16174948559) (lf 14020088513050675347516)) (node (node (lf 35736342749213) (lf 15435874371) (lf 35736342749213) (lf 35736342749213)) (lf 12550824091) (lf 2072781) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (lf 127005875298439) (lf 141300197728441) (lf 893035)) (node (node (lf 113809185431687) (lf 10469531676) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 1695939) (lf 1085498367919390896)) (node (node (lf 963857191810515078) (lf 126455112319016) (lf 963857191810515078) (lf 963857191810515078)) (lf 11363716799950764670996) (lf 12470404365078690807826) (lf 1720442135247568958)) (node (node (lf 53330676293649) (lf 131955757547606) (lf 53330676293649) (lf 53330676293649)) (lf 33538661785629) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (lf 97318121824421) (lf 811075) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252850316) (lf 105563719991326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622097) (lf 1941709) (lf 2056403)) (node (node (lf 87421711769747) (lf 131953475846196) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 52232641470535) (lf 3187075)) (node (node (lf 319523) (lf 15435915366) (lf 319523) (lf 319523)) (lf 139101174472861) (lf 17248821471) (lf 3211583))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 1630279) (lf 7584210991)) (node (node (lf 3556941843) (lf 12214255651) (lf 3556941843) (lf 3556941843)) (lf 132503030849681) (lf 16040714439) (lf 17181909176)) (node (node (lf 10537312397) (lf 13087801408) (lf 10537312397) (lf 10537312397)) (lf 136901614297257) (lf 6376087579) (lf 3293455)) (node (lf 88255274378863047984037892) (lf 4228341791) (lf 107598678076771388835266596) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 1441187619047702576) (lf 1071983720075411622)) (node (node (lf 86321394720901) (lf 9664552976) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 114362498449544) (lf 13577312605488510992464)) (node (node (lf 5838659591) (lf 16643981347) (lf 5838659591) (lf 5838659591)) (lf 12550840499) (lf 15101206733) (lf 1711436585663037500)) (node (node (lf 6509830175) (lf 1925315) (lf 6509830175) (lf 6509830175)) (lf 35738222026805) (lf 1135030266031079580) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 8486322024707295297670) (lf 141300197695665) (lf 1941739)) (node (node (lf 113810124955783) (lf 125354795368476) (lf 113810124955783) (lf 113810124955783)) (lf 11879702671) (lf 1925339) (lf 1007733)) (node (node (lf 188437) (lf 136350717116456) (lf 188437) (lf 188437)) (lf 846777897163571364) (lf 14698602707) (lf 141304224686305)) (node (node (lf 106113677910161) (lf 126458870415456) (lf 106113677910161) (lf 106113677910161)) (lf 95507501207548606221221916) (lf 123710025097375) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (lf 101716705222821) (lf 1859779) (lf 139104396091565)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 5436465223) (lf 1728691)) (node (node (lf 120407194820755) (lf 12214362166) (lf 120407194820755) (lf 120407194820755)) (lf 101717107859607) (lf 122060220809414) (lf 3293443)) (node (node (lf 1368227) (lf 138553901154406) (lf 1368227) (lf 1368227)) (lf 9298023808194401632412) (lf 17248821409) (lf 3440961))) (node (node (node (lf 2751537157) (lf 3473791) (lf 2751537157) (lf 2751537157)) (lf 1532079) (lf 14430101703) (lf 132507192058063)) (node (node (lf 29139004465157) (lf 1597475) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607917) (lf 16040714383) (lf 1024123)) (node (node (lf 86441664369572614550798358) (lf 126456722931776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184553) (lf 1794203) (lf 3408153)) (node (lf 99517145063557) (lf 4228243487) (lf 125909249589412) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 106115691421873) (lf 66528037642343)) (node (node (lf 112711552868493) (lf 138548129792016) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 13960249480) (lf 141303419363565)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 132505178579089) (lf 17249050813)) (node (node (lf 4362346525) (lf 16644595832) (lf 4362346525) (lf 4362346525)) (lf 68723570860085) (lf 6510338127) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (lf 26940786663433) (lf 9445602264933595545760) (lf 1941613)) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 7315529805) (lf 1007715)) (node (node (lf 270357) (lf 12080144436) (lf 270357) (lf 270357)) (lf 846777897163456660) (lf 1728661) (lf 141303956250817)) (node (node (lf 123708011454621) (lf 136354475212896) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472891) (lf 1008928926708973726) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 15369609413) (lf 130307497500845)) (node (node (lf 10403094675) (lf 15771877406) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 7449731143) (lf 8121131061)) (node (node (lf 33537051025429) (lf 125356540198966) (lf 33537051025429) (lf 33537051025429)) (lf 828762948696850582) (lf 999917328870719638) (lf 3449251)) (node (node (lf 29140078370853) (lf 16644923512) (lf 29140078370853) (lf 29140078370853)) (lf 4362592315) (lf 106993846205060452603936802) (lf 3547567))) (node (node (node (lf 9731907719) (lf 86871082516496) (lf 9731907719) (lf 9731907719)) (lf 1053944579064430754) (lf 14430036103) (lf 1080995317913796814)) (node (node (lf 99516339626117) (lf 14362632278) (lf 99516339626117) (lf 99516339626117)) (lf 132503030800529) (lf 53331750412305) (lf 1007675)) (node (node (lf 8191075032088930599054) (lf 136352327729216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4228358203) (lf 2072795) (lf 3277083)) (node (lf 125906229502117) (lf 106115691372719) (lf 57731273252903) (lf 3293521)))) (node (node (node (node (lf 873787397950718084) (lf 3506533) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 141300197744825) (lf 62129454227497)) (node (node (lf 43432789811215) (lf 92369446043676) (lf 43432789811215) (lf 43432789811215)) (lf 3288719375) (lf 1695949) (lf 141303419347153)) (node (node (lf 118208171532423) (lf 13087604776) (lf 118208171532423) (lf 118208171532423)) (lf 11363716799950764785700) (lf 132506252353681) (lf 210014909087838)) (node (node (lf 53330676293661) (lf 125358687682646) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 6376054863) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 1597507) (lf 68727060930637)) (node (node (lf 97317584773257) (lf 10940039198) (lf 97317584773257) (lf 97317584773257)) (lf 1450033) (lf 1712333) (lf 811059)) (node (node (lf 32437673631771) (lf 125356405981236) (lf 32437673631771) (lf 32437673631771)) (lf 1396149973036711974) (lf 6376054867) (lf 1157563659344150720)) (node (node (lf 1008911880453079184) (lf 15772450916) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115557138589) (lf 1843297) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 828759099802173576) (lf 15369543813) (lf 1957999)) (node (node (lf 14161207443) (lf 11274616867) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 14966989007) (lf 2039929)) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 991329) (lf 3178761)) (node (node (lf 55528088969221) (lf 138554572243056) (lf 55528088969221) (lf 55528088969221)) (lf 35738356146207) (lf 59930430971941) (lf 3342661))) (node (node (node (lf 11342520453) (lf 98965710602256) (lf 11342520453) (lf 11342520453)) (lf 4094009381) (lf 127007486173319) (lf 1974385)) (node (node (lf 810733704834072708) (lf 15302156388) (lf 810733704834072708) (lf 810733704834072708)) (lf 8855301943827497320592) (lf 62128917192721) (lf 16846119099)) (node (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12685107355) (lf 2072801) (lf 3522845)) (node (lf 8412490009117514285188) (lf 105015642808479) (lf 13208337187768711561254) (lf 3211609))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (lf 30239321546759) (lf 35738356260913) (lf 130857387704486)) (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (lf 11879686285) (lf 14027382921) (lf 62129856716849)) (node (node (lf 3691241495) (lf 1925283) (lf 3691241495) (lf 3691241495)) (lf 3959873587) (lf 14027448465) (lf 1711436586065756220)) (node (node (lf 53328528793629) (lf 15436636262) (lf 53328528793629) (lf 53328528793629)) (lf 16845856923) (lf 1679517) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 106115557105825) (lf 909419)) (node (node (lf 96217938927759) (lf 13087506460) (lf 96217938927759) (lf 96217938927759)) (lf 7449468943) (lf 1794255) (lf 9445818464107209818288)) (node (node (lf 963870385950048390) (lf 11275165736) (lf 963870385950048390) (lf 963870385950048390)) (lf 101716973740197) (lf 1761491) (lf 141304224751857)) (node (node (lf 88521357631633) (lf 136353804124246) (lf 88521357631633) (lf 88521357631633)) (lf 68723570810925) (lf 123710025195679) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (lf 101716168335525) (lf 1614019) (lf 139104396091621)) (node (node (lf 7674638256168252850312) (lf 10603749406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446959) (lf 1679501) (lf 2056371)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957927) (lf 52232641372183) (lf 3195139)) (node (node (lf 417827) (lf 15772467302) (lf 417827) (lf 417827)) (lf 103915996946589) (lf 15101321377) (lf 3350935))) (node (node (node (lf 1140924423) (lf 3383707) (lf 1140924423) (lf 1140924423)) (lf 1532077) (lf 56630687948871) (lf 7449927759)) (node (node (lf 1946329093) (lf 12215148598) (lf 1946329093) (lf 1946329093)) (lf 106114751766697) (lf 13893165199) (lf 2039992)) (node (node (lf 12684861581) (lf 117660629778496) (lf 12684861581) (lf 12684861581)) (lf 106115288703145) (lf 1827035) (lf 3326223)) (node (lf 99517413531813) (lf 34638307647519) (lf 107598678076773038304034852) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (lf 56628540137479) (lf 1441187619047702560) (lf 62129454243941)) (node (node (lf 95117487743109) (lf 15771762704) (lf 95117487743109) (lf 95117487743109)) (lf 15906218149) (lf 114362498449544) (lf 13577312605488510992432)) (node (node (lf 5838921751) (lf 16644333688) (lf 5838921751) (lf 5838921751)) (lf 12148170899) (lf 16174948557) (lf 17249050875)) (node (node (lf 35736342749201) (lf 16107044931) (lf 35736342749201) (lf 35736342749201)) (lf 35738222026781) (lf 1826911) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 141300197695649) (lf 1958123)) (node (node (lf 113811198697607) (lf 126454307012636) (lf 113811198697607) (lf 113811198697607)) (lf 16040468655) (lf 1053962173398220994) (lf 958563)) (node (node (lf 2214780937) (lf 138549740404776) (lf 2214780937) (lf 2214780937)) (lf 846777897163571348) (lf 14430134419) (lf 141304224686273)) (node (node (lf 123705863954577) (lf 15033262176) (lf 123705863954577) (lf 123705863954577)) (lf 95509714816837451367415836) (lf 122610245099679) (lf 3473717))) (node (node (node (lf 2617434119) (lf 3473785) (lf 2617434119) (lf 2617434119)) (lf 97318121808009) (lf 1613893) (lf 132507057627309)) (node (node (lf 1812111379) (lf 125354929586206) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 6376005711) (lf 137454121795762)) (node (node (lf 981871590655615122) (lf 13087719478) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 122060220809366) (lf 3326211)) (node (node (lf 1466531) (lf 16107044971) (lf 1466531) (lf 1466531)) (lf 1564735) (lf 1153045214564843680) (lf 3473729))) (node (node (node (lf 2751602697) (lf 3506559) (lf 2751602697) (lf 2751602697)) (lf 1925295) (lf 15503843527) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 1335363) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 8781650092566125265038) (lf 8389615707)) (node (node (lf 86441664369572614550765582) (lf 12885778496) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 864792845495992488) (lf 16846151899) (lf 3424537)) (node (lf 125906229469349) (lf 96111964126363120197550110) (lf 1062975421309026468) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 106115691421857) (lf 62129454243881)) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 745549) (lf 132507192107217)) (node (node (lf 118208171532435) (lf 100066832859176) (lf 118208171532435) (lf 118208171532435)) (lf 6863008549520194945170) (lf 16175079633) (lf 16980484285)) (node (node (lf 6509830173) (lf 16912449603) (lf 6509830173) (lf 6509830173)) (lf 68723570860061) (lf 6510338079) (lf 3506473))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (lf 57727649128487) (lf 9445602264933595480224) (lf 68727060930661)) (node (node (lf 44533509398543) (lf 136349911810076) (lf 44533509398543) (lf 44533509398543)) (lf 16040583343) (lf 5436448781) (lf 1007699)) (node (node (lf 270345) (lf 13087703092) (lf 270345) (lf 270345)) (lf 1499191) (lf 1613973) (lf 141303956119745)) (node (node (lf 123708011454609) (lf 138553498501216) (lf 123708011454609) (lf 123708011454609)) (lf 103916399665309) (lf 1008928926708908190) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (lf 828759099802173604) (lf 13758931077) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 131951999451166) (lf 12013707411) (lf 12013707411)) (lf 91882494582086001678942224) (lf 5302181903) (lf 8389566565)) (node (node (lf 10478020867438799962132) (lf 126456051843126) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 855785096552431766) (lf 8120967255) (lf 3514795)) (node (node (lf 55528357437477) (lf 16912449643) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 15504023779) (lf 3195205))) (node (node (node (lf 11342520455) (lf 9663963152) (lf 11342520455) (lf 11342520455)) (lf 3288703013) (lf 15503777927) (lf 1080995317913796782)) (node (node (lf 10537312389) (lf 15033172003) (lf 10537312389) (lf 10537312389)) (lf 132504104607889) (lf 62127843434513) (lf 8255135803)) (node (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124083) (lf 1794205) (lf 3293467)) (node (lf 125905692565637) (lf 106115691372703) (lf 56631493189671) (lf 3227987)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 106115691323553) (lf 66527500738601)) (node (node (lf 9961593105863934074886) (lf 98966515908636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 1679555) (lf 132507057660081)) (node (node (lf 118209782210711) (lf 117659019165736) (lf 118209782210711) (lf 118209782210711)) (lf 11363716799950764785684) (lf 8855446076609906966672) (lf 210014909087806)) (node (node (lf 4362346513) (lf 126458199326806) (lf 4362346513) (lf 4362346513)) (lf 35738221912093) (lf 6376054815) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 565315) (lf 68727060930605)) (node (node (lf 6493974569610265067656) (lf 92369580261406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 15906513101) (lf 679987)) (node (node (lf 50029859676187) (lf 126455917625396) (lf 50029859676187) (lf 50029859676187)) (lf 1396149973036711958) (lf 6376054855) (lf 1157563658807279808)) (node (node (lf 1008911880453062800) (lf 131956697071716) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 139101174472885) (lf 6510338129) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (lf 828759099802157192) (lf 15369609413) (lf 7584211047)) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 16040730831) (lf 206716307144808)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 189124053827670) (lf 3293453)) (node (node (lf 55528894341157) (lf 138555109113976) (lf 55528894341157) (lf 55528894341157)) (lf 4362592303) (lf 107598678076773038304280644) (lf 3211591))) (node (node (node (lf 11342585993) (lf 100065222246416) (lf 11342585993) (lf 11342585993)) (lf 7315234853) (lf 127008023044231) (lf 62129856946281)) (node (node (lf 1237015) (lf 15435874339) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 12396644407632502292496) (lf 1135045110511911098)) (node (node (lf 1318945) (lf 15033983072) (lf 1318945) (lf 1318945)) (lf 16845873339) (lf 1843357) (lf 3359007)) (node (lf 8412526040113556504708) (lf 864796144299327662) (lf 13208364209916567142438) (lf 3227993))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 35738356260897) (lf 127008761233574)) (node (node (lf 42333143965709) (lf 125353990062096) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 14027366537) (lf 62129722695729)) (node (node (lf 5838725143) (lf 16107044899) (lf 5838725143) (lf 5838725143)) (lf 3691405331) (lf 132506252353743) (lf 1711436586065690684)) (node (node (lf 2214846481) (lf 1925187) (lf 2214846481) (lf 2214846481)) (lf 9224227824150620029082) (lf 2072733) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (lf 8486322024707362447522) (lf 141300197728433) (lf 876643)) (node (node (lf 113810124972175) (lf 117658213859356) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 1925327) (lf 1153054011731607728)) (node (node (lf 2214780949) (lf 15771959336) (lf 2214780949) (lf 2214780949)) (lf 103916265447573) (lf 1794259) (lf 141304224751841)) (node (node (lf 106113677910173) (lf 138552827412566) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810909) (lf 123710025162959) (lf 3375413))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (lf 101716705222823) (lf 1630403) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 13087522846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 15906480269) (lf 1859795)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957911) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 811043) (lf 131956831289446) (lf 811043) (lf 811043)) (lf 139100905971885) (lf 17248821457) (lf 3375425))) (node (node (node (lf 2751537159) (lf 3408255) (lf 2751537159) (lf 2751537159)) (lf 1925293) (lf 56630687883271) (lf 7449927727)) (node (node (lf 3557007381) (lf 12885426211) (lf 3557007381) (lf 3557007381)) (lf 97318390276241) (lf 16040845519) (lf 17181909176)) (node (node (lf 6936696433977169445004) (lf 123158187999296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184565) (lf 1794259) (lf 3457297)) (node (lf 95119098552453) (lf 4228309039) (lf 129757741859012) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 1441187619047604256) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 131951059927056) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 13289160840) (lf 13577312605488242360368)) (node (node (lf 47832446984211) (lf 16912449571) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 14027432081) (lf 16980599021)) (node (node (lf 53330676293663) (lf 16107724912) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 6510338139) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 7121298999747529801888) (lf 1925347)) (node (node (lf 113811198828687) (lf 10469859356) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 1679437) (lf 958547)) (node (node (lf 270359) (lf 100067638165556) (lf 270359) (lf 270359)) (lf 828761849185206420) (lf 14698569875) (lf 141304224555201)) (node (node (lf 123708011454623) (lf 15772418144) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187765) (lf 122609976598687) (lf 3506485))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (lf 101716168319113) (lf 1459208065340948484) (lf 139104127590605)) (node (node (lf 3422773267) (lf 126454441230366) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 7449747535) (lf 8389599349)) (node (node (lf 981886983818403986) (lf 117659958689846) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552530086) (lf 118211594469526) (lf 3350935)) (node (node (lf 1859747) (lf 16108052592) (lf 1859747) (lf 1859747)) (lf 35738356244535) (lf 1859683) (lf 3506497))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532067) (lf 13893165191) (lf 132507191861423)) (node (node (lf 10537312403) (lf 1597603) (lf 10537312403) (lf 10537312403)) (lf 106114751733905) (lf 1712209) (lf 8389615675)) (node (node (lf 122606218043535) (lf 15772155968) (lf 122606218043535) (lf 122606218043535)) (lf 1116998273120780456) (lf 14967070875) (lf 3490073)) (node (lf 125905424130181) (lf 106115691405495) (lf 129757741613220) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 141300197744829) (lf 66527500754985)) (node (node (lf 17043571204103) (lf 10469269532) (lf 17043571204103) (lf 17043571204103)) (lf 3288719399) (lf 745551) (lf 141303419363537)) (node (node (lf 118209782145171) (lf 105564391079976) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 15101206673) (lf 1153060609606910140)) (node (node (lf 35736342732817) (lf 16913031292) (lf 35736342732817) (lf 35736342732817)) (lf 35738221977645) (lf 6376087639) (lf 3522857))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (lf 57727649128485) (lf 9445602264933327044768) (lf 62129722662989)) (node (node (lf 82209907429036952849072136) (lf 138548935098396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 7315497029) (lf 1007667)) (node (node (lf 1261025489326342152) (lf 117659824472116) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 34638307680295) (lf 14094467220) (lf 141303419248833)) (node (node (lf 1008894837821505680) (lf 126459138850916) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021045) (lf 1008928926440472734) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 1876165) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 136350046027806) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491191824) (lf 7449731087) (lf 8389566517)) (node (node (lf 10478020867438799962124) (lf 12214689846) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 855784546461073558) (lf 794711) (lf 3547567)) (node (node (lf 29139809902597) (lf 16913358972) (lf 29139809902597) (lf 29139809902597)) (lf 35738356211743) (lf 8634112179769926238370) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 10939924496) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 127008023109831) (lf 1080995317913600174)) (node (node (lf 12147990677) (lf 15033720928) (lf 12147990677) (lf 12147990677)) (lf 7084346957107568115856) (lf 62128917192781) (lf 16980599003)) (node (node (lf 8191210140627843104910) (lf 14362001475) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341787) (lf 16980336797) (lf 3391773)) (node (lf 125906229436549) (lf 106115691307167) (lf 13208364209916567371846) (lf 3359063)))) (node (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (lf 100617059360903) (lf 141300197744817) (lf 66528037642281)) (node (node (lf 9961593105864873598982) (lf 100066027552796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228243495) (lf 1794253) (lf 1153054011731837136)) (node (node (lf 118209782145159) (lf 123156577386536) (lf 118209782145159) (lf 118209782145159)) (lf 11363716796102272647188) (lf 1728595) (lf 210014908956734)) (node (node (lf 6509830161) (lf 14362173526) (lf 6509830161) (lf 6509830161)) (lf 68723839311917) (lf 6375989279) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 581699) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 98966650126366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189333009) (lf 1679557) (lf 13651140117477859147826)) (node (node (lf 10404369013426366930962) (lf 12080472116) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1396146124410372118) (lf 6376054807) (lf 1157561459784024256)) (node (node (lf 1335331) (lf 136354743648356) (lf 1335331) (lf 1335331)) (lf 106115557073053) (lf 1585320401457250336) (lf 3178813))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 125907840311429) (lf 62129856897071)) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 14027448463) (lf 2097401)) (node (node (lf 10805813397) (lf 138550679928886) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 1794139) (lf 3211535)) (node (lf 55528894275589) (lf 4362592287) (lf 107598678076773038304280612) (lf 3227975))) (node (node (node (lf 756683911430455428) (lf 105562780467216) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315365933) (lf 8486466157489704943750) (lf 62129856946257)) (node (node (lf 2080563219) (lf 15436374118) (lf 2080563219) (lf 2080563219)) (lf 3691421747) (lf 12396716465226540220432) (lf 2072701)) (node (node (lf 2214846493) (lf 15301640259) (lf 2214846493) (lf 2214846493)) (lf 12819325083) (lf 16980385997) (lf 3490079)) (node (lf 1368103) (lf 864796144299262110) (lf 13208364209366475784230) (lf 3293529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277e0c183d70819 0x3cc0f883c50665 0x278e184835093c3 0xfa44f2c6eb0e3d) (w 0x205642c881493cf 0x21943d949e99062 0x27b62ca89e693d7 0x20244f7c85910ad)) (q (w 0xf9c100833a93e3 0x1e0c3ce81e304be 0x1d043a387430e92 0xadc05849f3800e) (w 0x27de32e871c93eb 0x12b404a80a30181 0x30635b833c8147 0x169425649f98e3e))) (q (q (w 0xbfc19e49fb8b56 0x27fe432886293fb 0x1c1438f8a0190aa 0x2816375859d1407) (w 0x281e198824f0659 0x28262d3846b0aa1 0x3e4505c4590a6d 0x283e4f78830941b)) (q (w 0xc72508c68b0e02 0x1abc1cc8a1381ce 0x1c9c4b34a158d7a 0x1cd44ba4a178e52) (w 0x9ca50bca17136a 0x17da1f8c3f107ee 0x21643bb4a198ba2 0x218c43288448eef)))) (q (q (q (w 0x235c0d789729437 0x21643e44a1d9366 0x28861b586e6943f 0x1d7c511c8530fcd) (w 0x201a04fc09f0932 0x1afa3afc86310ca 0x1c7a41dc7591076 0x28963e3875910c6)) (q (w 0x1e6a513c84b0f55 0x184c3474a2990a6 0x28b64f587a69457 0x1c6a517c6e712b9) (w 0x181a518c75910c6 0x28d62388a338436 0x1ea2405c80d1015 0x11c42a74a37943e))) (q (q (w 0x28ee375871a9473 0x153251ec01f063d 0x1bac38e4a3f8b52 0x290e3e484109483) (w 0x7940f689bb04e5 0x11cc2a84a458392 0x29261ec871e948f 0xda43734a4b8dd6)) (q (w 0x293e43287c6949b 0x1242528c60f1351 0x1f1c2074a538a2a 0x1c7452ac8630eb2) (w 0x2966432885494af 0xcec52dc9eb0f8d 0xb941394a5d881e 0x29861ec840e94bf))))) (q (q (q (q (w 0xc7a531c7b30675 0x1adc38d4a6585fe 0xc8c358831894cf 0xc8e432882e8633) (w 0x29ae3478a69903e 0x1c72536c58d0b7d 0x1d543bc4a6f8d6e 0x1de6355871e8eab)) (q (w 0x12643d088050fd5 0x8641a94a7184be 0x29d6186832c94e7 0x3c400d4a7781e2) (w 0x29ee178843094f3 0x1e8a53ec4730035 0x211a3d1c25f0e9e 0x178253fc7a910b2))) (q (q (w 0x1d7c4f34a818d76 0x19743904a838b7e 0x15d42c284ac950b 0x123c25c8490950f) (w 0x2a2e14082729513 0x6a546c8590f51 0x153a4c9c90d1326 0xf241964a8f88e6)) (q (w 0x2a4e10983549523 0x1c8254aca4f10c5 0x28dc2084a9794aa 0x19743068a109533) (w 0x29f254dc6eb0c6a 0x1b2c2a74a7d888e 0x7240e58258953b 0x2a864258848953f)))) (q (q (q (w 0x2a9636e8aa38f96 0x219440f4aa7881e 0x1c7a555c8131553 0x1adc38f4aad8de2) (w 0x1e863d0825e955f 0x1c74191c32310c5 0x2ace10e825a9563 0x1a9a55ac7370d4d)) (q (w 0x207c2fb4ab785e2 0x29544fb4ab98eb2 0xcf43a887b49577 0x1b4c53282ff0f52) (w 0x22ec463801a957b 0x7341a988e4918f 0xc245484abf8396 0x2b06178825a9523))) (q (q (w 0xd9c112826b0629 0x1032561c1cb06d6 0x289c42d4ac594b6 0xe9c382831d144f) (w 0x1bac563c6d701ce 0x216a565c2ff1593 0x289c3824acd9096 0x29e2568c319159f)) (q (w 0x2a6418c4a7981f2 0x103254cc1d9059e 0x1d443e48ad387b2 0x2b5617f831d0f52) (w 0x86c1b5894f12ca 0x1bac3824ad78db2 0x1c9456dc9a715b3 0x25943948ada95bb)))))) (q (q (q (q (q (w 0x216c56e89a31532 0x76418c87ab0ea6 0x1d4e36c8ad7123a 0xe644d3872912c9) (w 0x130c25647ab874e 0x7e401c85370a4e 0x179c2f58245051a 0x1eac3a9899b08ae)) (q (w 0x26840e5893701ce 0x1d4e0ca86df0dca 0xf2c249802f0661 0x6c22885830976) (w 0x1b2c2938529095a 0x2b5e2b486cc8f57 0x114400d84ad061a 0x29e43d5853708b2))) (q (q (w 0xd74112826104d6 0x5443a9836706d2 0x1d4e37289a10396 0x26843a98a87114d) (w 0x184223846d08e2 0x6642df46018c02 0x1d4e37587028333 0x9b4135856d0df9)) (q (w 0x29e642a87048f57 0xf6419d87b310ca 0x2b6e36b839b0dd6 0xcea501c6eb1405) (w 0x1d643d98add87b2 0xf64562833a95bf 0x287e50f885695c3 0x212c3e54ae3881a)))) (q (q (q (w 0x1c343664ae58f22 0x298456f87c68e1b 0x2b9e22b85ea95bf 0x1802574c6fb0d99) (w 0x74411d46018aae 0x63c1ef840e95d7 0x1ede42587b695db 0x1c7c19d8aef90d2)) (q (w 0x1e74421874695e3 0xa3432b4af3800e 0x97257ac5e70bd6 0x2bde32b8287051a) (w 0x1e4257cc3c704e5 0x2bee41987919096 0x1c121dbc3b715f1 0xe8457cc75110ae))) (q (q (w 0x2bfe17f831a95fb 0xcba580c8570e05 0x1d645314b038612 0x193e32785e694c7) (w 0xcea582c6bb0675 0xdfc1fe4b0785fe 0x1d321fec17902e6 0xc3406e474d8e9e)) (q (w 0xfe414482728e9f 0xc244f1832f065a 0x2c2e201873c9613 0x29d2586c0790925) (w 0x1ba438f4a7581da 0x2c460ec823a961f 0x3cc5484b138c36 0x2c5637587009523))))) (q (q (q (q (w 0x2bc258bc3d9160d 0x1bdc3664b1987b2 0x16541f48af09637 0x74418f4b1d8dd6) (w 0x2c865718704963f 0xc74591ca370819 0x1a9c143869e964b 0x892593c69f0cb2)) (q (w 0x1c0a594c2a7048e 0x1b5c2088b2b943e 0x18f43814b2d8736 0x2c063a88b00965f) (w 0x1dc2598c6810e05 0x1d1c00347718eae 0xa9c21847478e92 0x5140ba4749855e))) (q (q (w 0x16442ca88c89667 0x2cde31986a2966b 0xcaa59cc4b70e01 0x1d5c3cb4b3b8612) (w 0x2cf63ab87bc8f2f 0x85c1394b3f8676 0x1d5e3ab87b09683 0x1c02579caf304bd)) (q (w 0xd745814b438c66 0x1e763ce825e9607 0x12625a2c6b30bb9 0xebc13947e98fd2) (w 0xf141da8272968f 0xf164b788a1076b 0x20d25a4ca1f0e15 0xd845614835906e)))) (q (q (q (w 0x20543c74ac38d9a 0x2d3601c832c9697 0x29225a7c2890659 0x218c56e8b518d6e) (w 0x2cea431c7590f66 0xd744f14b5386ba 0x2d5e32885e896ab 0x22825acc1050681)) (q (w 0x1a5adc1a1032a 0x2d623a0c7430e82 0x20dc3c9474387d2 0x1d4442b8ad88f27) (w 0x2b4c5afc7c916bb 0x51e0a384ac96c3 0xe1a3b6c84b0ed9 0x72c5944387861e))) (q (q (w 0x25941b0894e9653 0x1fde52787f696c7 0x17aa527c2ff067d 0x1ac45904b6588c2) (w 0x2d9e3758ae107b2 0x1d663ac87b3067d 0x2a1e4b78a871141 0xc745b4c6b70e09)) (q (w 0x1d443d4885716d7 0x1ea615d8b368ea3 0x1b3242bc2ed0185 0x37259bc5290622) (w 0x2d9a5b6c0ef0286 0x1bac3834b6f8742 0x217c3d78b6a8e0f 0x21943c6485f8dae))))))) (q (q (q (q (q (q (w 0x5ca3d9c7b316d7 0xbfc58e4b7181a6 0x2dce591831a963b 0x15325bac6350e01) (w 0xe0c3664b778a4a 0xe943814383870a 0x288c40043858c7a 0xb3420848018932)) (q (w 0x2d1e1dc8b469447 0x1cf25bcc2890795 0xc8c3464b7b8cf6 0x28b418e4b7d8e36) (w 0x103c52d834096ff 0x5d427281469703 0x51e22389fb02f2 0x17ac4fdc4c10bd1))) (q (q (w 0x2e1601784929707 0x10425c3c5250a6d 0x1c7a5c4c3a10326 0x177a5c5c59d07be) (w 0x2e3e18f8b8d8d76 0x1f4c42587b1102e 0x1a823d8c86110b6 0x1a325c8c6a7097a)) (q (w 0xb7c5a34ab19562 0xcaa5c9c4370866 0xa1c38b86c50502 0x2e5e05280c4972b) (w 0x29c25ccc65d0e35 0x21a25cdc13b027a 0x28a43c44b9d9096 0xffa3c4c21104be)))) (q (q (q (w 0x181a514c26104ca 0x240914b9f8baa 0x1cd43714ba18016 0x2e9656688169747) (w 0x2d4a5d3c5a70a95 0x152a5a6c309169a 0x153a5d4c52b0b46 0x2eb608b8bab8a5a)) (q (w 0x1c025d7c1171325 0x275c5a34bb18d66 0xefc1394bb3877a 0x296440f43b18762) (w 0x174431a85f90e06 0x1f5642987d4877f 0xcaa1dfc6d5077d 0x2966132830b03f6))) (q (q (w 0x2ed602f806106a5 0x2cec06880391325 0x19da5dbc309065a 0x199c5384bb989c6) (w 0x29a42fb4bbb8cca 0x17543024a698d1a 0x1a344258832977b 0x165c5384bbf9046)) (q (w 0x12cc31e83e107ce 0x1a3438e871b099a 0x212c41788690d1e 0x17f440f882310ca) (w 0x2f0632e86eb040e 0x18d45dfcbbf0bf1 0x1bac32e83be9787 0x174432e8bc2877f))))) (q (q (q (q (w 0x2f162ce89e69787 0x1ee439186b70685 0x2094425883710d2 0x27a43464bc79046) (w 0x2f2632e85f693d3 0x17da5e5c65d0d19 0x1ef41a14bcd8d66 0x21bc2fc87d30d76)) (q (w 0x4442ce8bc5178e 0x2f1c2fc434387d2 0x205e42588168f7b 0x7543848ba50bbd) (w 0x206a5e3c6d50c82 0x2e74411481b901a 0x10e417583f0973b 0x20dc4124bcf8866))) (q (q (w 0x2f1a5e8c5fb104b 0x169c2e64bc78752 0x2dac40f4bd38a0e 0x2dae04c8b9a903f) (w 0x4e404b809915e5 0x6040b5816d0276 0x26631a8702812f 0x1b9a40cc8371031)) (q (w 0xde45bc4bd58e62 0x10da5bcc32f065a 0x2d1c1f88bd7854e 0xba41f84bd98772) (w 0xae25edc4330872 0x2f641f882df014a 0x2f665ed83b9168e 0xfbc1f982eb04e5)))) (q (q (q (w 0xd3a5eec4330872 0x2b344244bdf8442 0x2b361f782729093 0x2f86016802f0665) (w 0x17e25f1c6450e2d 0xaa45454be58cba 0x2f9e02c86069517 0xcb4199830b1515)) (q (w 0x283c3484be98872 0xc42f54beb8e02 0x2fbe364832a97db 0x1d340034bf18bd2) (w 0x5640428b9a8e9b 0x2faa5f9c18102aa 0xf342194beb8dd6 0xb845a34bf58712))) (q (q (w 0xfcc5eb834e97ef 0x187c30e89bc97af 0x2fee111835297f3 0x10e421b83f3168d) (w 0xd0e32e834297fb 0x5e25ffc5170189 0x2840624c01814a 0x30161bc83fe9807)) (q (w 0xf2a502c3df1409 0x7dc1974c0784d6 0x278c15783529813 0x17442fc4c0b8612) (w 0x278c6058c04981b 0x303e23a8490980b 0x223a5a7cb4f065d 0x1f42608c2cf059a)))))) (q (q (q (q (q (w 0x17442fd47d18fa6 0x302c5848c049827 0x13b2584c309065a 0x115c0fd4c05814e) (w 0x178260ac32f0a6e 0x206c3b74c179556 0x15c02d80bc9037 0x6bc1f884369833)) (q (w 0x307602e834e9837 0x208a60fcb9d0e41 0x114c2f348239096 0xecc1394c218c8e) (w 0x19845cd4c238782 0x309e2ea8602984b 0x30a643f82d112e1 0x294a3c0c7d30f01))) (q (q (w 0x1bac5c54c2b88ea 0x257c1d0889e985b 0x272c1d088ac985f 0x30b41ef8a549863) (w 0x2ff45fb8bdc94ab 0xee4175843897ef 0x30d636085ec9867 0x2fa4362862b0e2d)) (q (w 0x2fa61de8433065a 0x7ea61bc59d13c9 0x27d261cc0350516 0x72461c49f589d6) (w 0x89e0e582269873 0x1bf218ac1cd0629 0x18b433c46fd8c62 0x19ce31686728cf3)))) (q (q (q (w 0x19d223fc44708fd 0x112c2eb46758c5a 0x8960e582248baf 0x8a2115c1cb0455) (w 0x18b433b42298396 0x195631586548cef 0x196232bc62b0cad 0x7240fd46598c56)) (q (w 0x7e60e481f883f7 0x2a2a0fec1c903f9 0x18b45dc4a8b8392 0x190e31186429773) (w 0x842107c1c3041d 0x110429142118386 0x11a621f84688a47 0x113a0f0c1c103c1))) (q (q (w 0x1894334444f887a 0x174e31385d28cd3 0x29920f1c1c103c5 0x1d45594a658da6) (w 0xf1647483c49567 0x1b925a6c35d1699 0xf1c5ca4c3b86c6 0x2bde3158af6972b)) (q (w 0x51a3d8c6d90f61 0x9bc52c41478352 0x29660d58bda8353 0xefa5e1c60d1785) (w 0x18945dd43bf8c1a 0x2f660d58bd89777 0x28a543c963150d 0x18545e040a3802a))))) (q (q (q (q (w 0x27ce0e089f29783 0x1a3a5c74b000d 0x1e6412f40078e8a 0x1e663cd825e8e8b) (w 0x126212fc79f04bd 0x1f9c24c479b8fca 0x1f963f584988f3f 0x148a24cc7ed0931)) (q (w 0x20442e945238fea 0x1f9e41e86be8ba7 0x1afa3f5c83f0d7d 0x21943be46bf9082) (w 0x1f9e42c87e68efb 0x1faa3b3c8370ecd 0x20343b747eb9096 0x1dfe406877e8edf))) (q (q (w 0x1d123bdc7d30ef5 0x21443cd474590a2 0x1e42980068f37 0x1e7a3ccc8530f31) (w 0x210c3c2479f90a6 0x1e2e421878a8f0b 0x1f7a3e9c8430fad 0x210c3fe47d79086)) (q (w 0x148e42185228fbf 0x1d7212fc82b04bd 0x20143b1475d900a 0x1dd640287748ec7) (w 0x1f823ecc8050fb1 0x20143f947e1900a 0x1fce40287fe8fdb 0x1f923a5c8050e95)))) (q (q (q (w 0x1f143b247e5900a 0x1f164c5801a8ecb 0x6a251c4a30035 0x111400d44498892) (w 0x1fd6475801a888b 0x6a3fec9890035 0x111c00d443b8876 0x112e225801a888f)) (q (w 0x6a24ec49d0035 0x246c00d44a98952 0x20164c0801a8fff 0x6a406c9630035) (w 0x263c00d4811932e 0x20de4bc801a9057 0x6a41ec94d0035 0x25f400d483f930a))) (q (q (w 0x210e49a801a9083 0x6a425c8810035 0x64256401b914a 0x214647784ac8033) (w 0x12b2007c00f0959 0x24144284015802a 0x1f1648287c4895b 0x1fd22ebc1cf0bad)) (q (w 0x240c3fe47f5837e 0x10ee476843a8ffb 0x174a225c1cf0895 0x23743ff45d3838e) (w 0x201647d88048fff 0x2042406c8e91019 0x242441548119222 0x20de47988369057)))))))) (q (q (q (q (q (q (q (w 0x20fa41ec8e51079 0x23dc420483f91fe 0x210e47088429083 0x6a425c8771095) (w 0x24051401b9132 0x21460ec8b8e8147 0x1792429caa50821 0x2a0418d485983b2)) (q (w 0xf7c553486583b2 0xe641cd88b690ef 0xc0c1808af29103 0xc6418e81d7114b) (w 0x145422b849291d7 0x2a3440a886491df 0x644c948658db2 0x23fe4e9800f002a))) (q (q (w 0x1d5c40b8b8d0635 0x18d4381886110b6 0x246e36b81d90c36 0xcf204cc6d50131) (w 0x25364378935967a 0x44417f83e9178a 0x219c4f7870092c7 0x18d43758bc512f3)) (q (w 0x1b7453f831c92fb 0xc34197498185fe 0x26262268536930b 0x262e36e8aa30819) (w 0x197449e498f87be 0x7ac19749979286 0x250c30c893a94ff 0xe6c1d0889c9503)))) (q (q (q (w 0x25f636a897c9547 0x5b2552c44d0bb9 0x5b404d816b16d6 0x2a9e10d86048137) (w 0x13ec1208afb0d21 0x4144a64afb80da 0x224452c88d713da 0x10cc15d83cd15f6)) (q (w 0xe241cd89730872 0x186c4e986eb1236 0x253631a82ff03b2 0x177a57dc2d115f5) (w 0xc6c35987ad1032 0x76436c861b1236 0x161c45a4b6b8c6a 0xc7c5c7c0e7171b))) (q (q (w 0xb44120878f151a 0x1d825edc2ff00da 0x80426b809d0e8e 0x1c8407180e9040a) (w 0x21a418f8b1302da 0x1edc54687930efe 0xcf43da87b90f76 0x235c0c581050b2a)) (q (w 0x10cc52c82bb079a 0x26444e9890b0872 0x27745ed889105fe 0x186c36c81d9129a) (w 0x1d8608288d689af 0x27ac1e683f7067a 0xc6c16f87a7086e 0x274c26b83891846))))) (q (q (q (q (w 0x27745ed889105fe 0x186c36c81d9129a 0xc7c094824089af 0x27ac5468791067a) (w 0x103c3e387c90f96 0x25cc0d082cf07b2 0x76436c861b09ae 0xba456644d785fe)) (q (w 0x1ede21c843305be 0x22441c4839b12e6 0x18d43758afb1236 0x25360ec861b13a6) (w 0xfd446b85950b7d 0xbf45eb4a598866 0x29641c48c230636 0x1e3c3ca8a8d1016))) (q (q (w 0x67c27d82d10482 0x10da52cc9d300da 0x308c16f8acd87e6 0x274c52c88910f6e) (w 0x1a3c38c85be94b3 0x202c3e68833081e 0x9043ca87930f22 0xb3c0d0806d09f6)) (q (w 0x25cc1cc8b8c8e33 0x1e545c78a988f2b 0x277452c89730342 0x76436c861b129a) (w 0x26fc4ec84d712ba 0x1adc5b544d79256 0x135c4a247959236 0x47c60c835289af)))) (q (q (q (w 0x103c572823a9067 0x278c1a983cd03fe 0x22445ca8833176e 0x30e401c871903f6) (w 0xc2459d832d03a2 0xb3c0d089bf0c36 0x196c38e48339256 0x246e36086e90c16)) (q (w 0x13bc5ca8293018d 0x18cc26186910caa 0x2724238891b0e2e 0x22440ff820700c6) (w 0x186c38c823b0482 0x1e443e389ff137e 0x103c3e688350f96 0x276416781a107b2))) (q (q (w 0x1e743798a488cab 0x18cc3a386910b7a 0x1c5c10282010202 0xbf43628adf067a) (w 0x7440ea81db0656 0x27ac4ff88350caa 0xf6420787c70f9a 0x2744485883312ba)) (q (w 0x6844df861b1322 0x19564ec892b059e 0x2f461c8033065d 0x47c15482b31326) (w 0xc24605834f022e 0x20ce2b2854a8d8b 0x12ec30588ff0d8e 0x2f406382b709be)))))) (q (q (q (q (q (w 0x13bc536854a89bf 0xaac30580bf0d8e 0x11c44d984df055a 0xcbc17e833c8557) (w 0x30e40ac80df0252 0x1f1c4f582ab0102 0x1f3c40587c90eee 0xb3c4d981a10822)) (q (w 0x1b144ae892b13b2 0xf6410389c900c6 0x7fc03186c512ba 0x1c6411d82411122) (w 0xf2445a89bf0c36 0xe2420887cb0f22 0xb3c4d981a10caa 0x2bca26fc92b13b2))) (q (q (w 0x19c56f8305060e 0x1b2c29b42318462 0x25406f8037065e 0x22d404084c502b2) (w 0xcbc068854e806f 0x1cc4c9830d0a5a 0x272423882ab00f2 0x8c411f81ff040e)) (q (w 0x6844c889d11216 0x27640e88295059e 0x3e44c942ab9366 0x302c1978117023e) (w 0xdc15546c58612 0x202c3c887c90eee 0x744362895d0f9e 0x276416784110f96)))) (q (q (q (w 0x153a01bc9b30342 0x165404f42ab81fa 0x2dc04385930b1e 0x224427d80b90b7e) (w 0x8c411f8205006e 0x7540ed86c512ba 0x1d9c40584df03a2 0x1f2c3e687cf0f22)) (q (w 0xedc20888b5052a 0x19541c483c9078e 0x26444e989d11216 0xb3c0d089bf0c36) (w 0xde4d989d91256 0xc2c04fc0390655 0xaa413980b78352 0x2fa421c8433172a))) (q (q (w 0x274c01b8973077a 0x2e65a48410806f 0x6a616786350daa 0xf6402385d10f11) (w 0x8ec12085df07ba 0x1f443cb8817081e 0x1bac380886110b6 0x2ec42ef40478daa)) (q (w 0x8c636a881513de 0x18d430d890b008d 0x6a41c7839f059e 0xcca023c9d10342) (w 0x22d402381d101ee 0x6840d483890742 0x182a023c9bf1256 0x272415a82af08e2))))) (q (q (q (q (w 0x22442e785d11726 0x186c4e98afb0bbe 0x30c04081568353 0xb7c46b82b31736) (w 0x196c4488bd91726 0x13bc27d84f109ee 0x274448586910d1a 0x20614a899113a6)) (q (w 0xf341fb87610681 0x8bc5fe843712ba 0x6a40ea80810576 0x2cf43bd8817106a) (w 0x1c2c430885b10ba 0xeec5a388b5032a 0x1b5430d89d30712 0x27b44ae40818c6a))) (q (q (w 0x22445ec87b711ae 0x1a4434684fb0cb6 0x215442e89ff106a 0x2c5421c82bb13a6) (w 0x18d402389730102 0x26cc01b89dd0daa 0x24ac4ec89bf0c36 0xde4d289b309ae)) (q (w 0x11e101820915e5 0x20618580b70659 0x2de17482df04e5 0x17e20abc1010e8d) (w 0x6a62e8865d040e 0x29c23886770c15 0x163c55642af814a 0x13c427b849885bf)))) (q (q (q (w 0x135e378871a87ef 0x153a26fc6370d15 0x163c26b46558d86 0x1e8a26bc68507ee) (w 0x1a141fb871d0de6 0x81c60646c585be 0x76c1828af28e33 0x10423b0c23d0676)) (q (w 0x70411d4767859e 0x45406e47778386 0x50c18687898a5a 0x2dc44847b781da) (w 0x2eda3e7c90d13a6 0xc241ac8351023e 0x1ac033874c9237 0x18dc3308498929b))) (q (q (w 0xcf252cc6910d1e 0x1e8c3a683050202 0x76c0ea82050402 0xcf2536c241047e) (w 0x2c4e0808aad860e 0x2536589894d14d9 0x29b608e83f506a1 0x2d2630f861b137d)) (q (w 0x1f025b5c3591675 0x112a1d6c3ad04be 0x153c22c811b022a 0x1b342eb84710916) (w 0xfdc52c47c18a4a 0x228252cc94d05be 0x15325c7c87f034a 0x81c2fd4b93823a))))))) (q (q (q (q (q (q (w 0xfa42ca8720972b 0x3c407c843a9763 0x2f5e237848a976f 0x25325ecc1951719) (w 0x27e24a6cb3d0f2e 0x152c2a7858d01fa 0x2fa625f88fe97b7 0x23fa5fec5af11fd)) (q (w 0x153461ec5af0b5a 0x30fe2928583023a 0x4dc620c0e10e95 0x75410283390f42) (w 0x1dc4120823f03b6 0xabc4e443398f2e 0x1f3c0ff8207018a 0xbf4364830b067e))) (q (q (w 0x22440d589d30f82 0x1adc435871a855f 0x81c0d4833f104a 0x1bdc5fe47c18cba) (w 0x272423882af0a96 0xce403181310f82 0xf641f383e112e6 0x27444858b490cf6)) (q (w 0x161c45a89bf1322 0xabe59e85250b06 0xce623585af0a95 0x25341fb855f11fe) (w 0x27444858b49055e 0x14942c189bf1322 0xabe2de84fb09de 0x5ac4a6813d07ed)))) (q (q (q (w 0xabc46b810507d2 0x27444858b490f02 0x161c45a89bf1322 0x7542ef42af8b7a) (w 0x1aac35986f30f46 0x1c7c33f866307ee 0x235c1f48bb105be 0x2724238854b187a)) (q (w 0x2074413886f0352 0x242c5a485bd055e 0x160c4df899113a2 0x15cc47f42af8a4a) (w 0x160c61e854b08d6 0x29ac0d443f78a4a 0x18dc612467f8cba 0x20d4348868f0c72))) (q (q (w 0x2f6c0b5820110d6 0x3f459e87810e86 0xfa42a5858d0a9e 0x253640785be8f83) (w 0x152c46b858d0f82 0x19fc4e4847107ee 0x27444858b49055e 0x22d45ec89bf1322)) (q (w 0x25ca157c5250b0e 0xfde1e683df1236 0x264c0ff811f06a5 0x74401c80f10476) (w 0x25cc1ac8b3b065a 0xc243e88797081e 0x1f062e88bc88cff 0x246e23184711392))))) (q (q (q (q (w 0x153c08f8a0d1325 0x19fc413891b175a 0x257461f88d707ee 0x2f644df8b49055e) (w 0xabe2ad89a50a4a 0x3c00a80191019 0x19fe1ec8bda87ef 0xdc4c983271415)) (q (w 0x2eb42a781b9023e 0x246c33f895d187e 0x2aa44ff85250e7e 0x25cc20887c713d6) (w 0x156c48689bf134a 0xe241de83c916b6 0x19ec11685bb055e 0x1adc19d40379692))) (q (q (w 0x22c03c80c6855f 0x19fe0398c02864f 0xd4248dc359085d 0xfd448d4a6b86b2) (w 0x2ff61f1871e9237 0x7040e385df11f1 0x55e08481569807 0x1e8a612c4711159)) (q (w 0x135e26b86c507c2 0x153a362c1050679 0x3e44c9811f176a 0xc241ac832d01e2) (w 0x291a5dac525077a 0x165446b4c438236 0x45403c8992988b 0x14142a884910236)))) (q (q (q (w 0x30f42b988ff08d6 0x1e040b54c478b06 0x13dc26b8b9b10de 0x135e2ca83e909e2) (w 0x201c59e89ff13f1 0x135c2df8c49901e 0x235c08283e90b2a 0x242c16482c1188e)) (q (w 0x25745ec899113a2 0x26942c388b5176a 0xb3c4b982d11122 0x177201bc55b006e) (w 0x25fc4ca84d78c6a 0x2625dac43d0886 0x1efc1d54bd98dd6 0x1efe31487008757))) (q (q (w 0x1c12623c11b151d 0x312e1ca86ef8dde 0x19fe193867f1325 0x313636a86351629) (w 0x174407889890bb9 0x11c423989c91326 0x264a4c4c525141a 0x2eba627c1150236)) (q (w 0x27b44ae8baf823e 0x26242a78c4f11ae 0x215442d89ff102e 0x2d242928a0d189a) (w 0x26fc36a8635134a 0xde01b855b13ba 0x262614c829d0e39 0xccc198830906dd)))))) (q (q (q (q (q (w 0x314e08e854e98a3 0xb5e16b87450f49 0x1e6e27f879b0fdd 0x190a3f7c4710a95) (w 0x1d343ed464384f2 0x10f401387db889e 0xc241ac832c98ab 0x31663a687e298af)) (q (w 0x17ea62dc6270bbd 0x45c4084c5d8d76 0xa5c1a04c5f823e 0x188c3df4c618532) (w 0x70c0e0823c8f7f 0x31961c786ee98c7 0x3032633c04f0bf5 0x213214ec29d052e))) (q (q (w 0xef462b4c699032 0x319e0268c6698d7 0x190a636c4b1089d 0x17442ee46438966) (w 0xd641de8b3a98df 0x125c24a84fe98e3 0x18a4312871a892b 0x31d6379871e98e7)) (q (w 0xa6c0b64c7787a6 0x11c4301429b8532 0x31ee2e785de98f3 0x103262dc62318b5) (w 0xc245354c7d87a6 0x31fe01e844494d7 0x2012640c0250479 0x320e0078019002a)))) (q (q (q (w 0x32160ed806b0481 0x2eca643c5251471 0x31fa5d9c3bd1222 0x4741ab4c7f8392) (w 0x322e2c685509913 0x322a1fbc96f07ed 0x164c38f4c8b88c6 0x323e1ed840e991b)) (q (w 0xcfa648c6f30e39 0x12fc2c54c93820a 0x14240614c958a6e 0x642234c97814e) (w 0x326e41686689933 0x1e8263ec38f18f9 0x181264ec2bd058e 0x20da64fc66d0442))) (q (q (w 0x268400c800f002a 0xd641fa84309943 0x32960d2867e9947 0x31966328a1f18f9) (w 0x2b962078ae5047d 0x22421eac20107aa 0xaec16686a90a32 0x32a65d7854c994f)) (q (w 0xc340788b4f1829 0x46c6224c15941a 0x30544c984730aa2 0x24342c68ca906de) (w 0x153a622c525141a 0x2fa2655c473023e 0x2eb429b856f08d6 0x264c08b80f101ba))))) (q (q (q (q (w 0x28341848ca91956 0x18cc6534be98a4a 0x1f444f7840f0e02 0xf64524886f10ce) (w 0x2fa44ae873b0dd6 0x16ec37f86d5188a 0x27644d289bf045a 0x329e2ad8973006e)) (q (w 0x1c7a656c7d10819 0x31dc5384caf90de 0x32c608e88d698ef 0x32ce6278c3d0aa1) (w 0x146465ac0730921 0x25cc1668891196f 0x27fc5a8833c9973 0x103c3e38b5193d6))) (q (q (w 0x235c0828cb91977 0x30544c984731966 0x160c4ae836f07b2 0x14946228be9141a) (w 0x8b44b98ca713ba 0x156c4ec89a5121a 0x207c11f4c45806e 0x32e65d285dc994f)) (q (w 0x1b5431f84b10e02 0x32fe1f087a0997b 0x14945068c4f16ed 0x16342ca88d71983) (w 0x17ea661c55b134a 0x1744308871909a6 0xf945794cc5840e 0x324c1a08305060e)))) (q (q (q (w 0x9e42ef43e5820a 0xf9435881d50476 0x2cf43cb88151926 0x25721f2c8271042) (w 0x14943f74be997d2 0x332632d871a998f 0x1f8c0b687650139 0x199c3dd84690efe)) (q (w 0x1ef43a18cc50bf6 0x27242e8820707ca 0x330446b8cc707d2 0x26444e8890b0262) (w 0x26946618be9137e 0x1b4033806b0ab6 0x332e23884908ecb 0x14643b286111392))) (q (q (w 0x26fc031806d1122 0xdc2ad89a513b2 0x33462c84688ecb 0x5b40b581db0096) (w 0x1dfc11e85fb026e 0x19943c988250ede 0x1d0c3de87b90f76 0x4144e485d1040e)) (q (w 0x330446b8cc707d2 0x3364d289911216 0x3343088cc71391 0x26944df8be90eca) (w 0x1c8a066ccc30ab6 0x143447f47658cb6 0x2bbc4f64c598a06 0x31a666c7431983))))))))) (q (q (q (q (q (q (q (q (w 0x333e61e81ab098a 0x1f7445a8139000d 0x1dfc234858702d6 0x1eec66285fb13ba) (w 0xfa43a183e5199a 0x17441038ccf11ae 0x146466589c90c22 0x1b4098889105ea)) (q (w 0x242c031806b00ce 0xf964d2899113a2 0x19ac667c5650b69 0x16ec66681ff0c12) (w 0x1a9c17a807e99a3 0x16d466584e700aa 0x2774396857318b2 0x153c62788d719a2))) (q (q (w 0x149450685bb08e2 0x1d843a58cbe99a7 0x8fc11e82bf03b6 0x11a215fcb3d0f2e) (w 0x199c3d087e1198a 0x218438c85fb1896 0x2f1c36a8207104e 0x1d8637586110ba2)) (q (w 0x1dc415f8101026d 0x122c03988910ec2 0x264c5e3804108e6 0x161406f80f1116a) (w 0x30f462c84510a6e 0x1bac66688d70b5a 0x28344c889d11216 0x174430889a50a4a)))) (q (q (q (w 0x12c57942bf840e 0x76c0ea80e10276 0x17ec09b816b02da 0x20943b7877f047a) (w 0x1ee43dd86670f26 0xfa408287430f7a 0x161c61e88b511ae 0x81c15f89dd0b06)) (q (w 0x334c4e486110ba2 0x330c0668be907ca 0x2744485822d188a 0x27644d289bf1322) (w 0x19fa025c0370ab6 0x22443db82f50a32 0x67c45a897311ae 0x5f40ca81a10316))) (q (q (w 0x156c4d289d90096 0xdf40404037806e 0x69405f404b8dfa 0x129405385090b16) (w 0x3865718ad8819b 0x1d0a0edc6f90e2d 0x1f4459e840f0466 0xafe2ca88d88467)) (q (w 0x4821f2c66d0c11 0x19fe2a6854b00be 0x209a3b0c01518fd 0xe8459047bd967a) (w 0x2c86595840c95c7 0x1f962c9858f0fc9 0x1fa21eac2bd07a9 0x1822595c5930b1e))))) (q (q (q (q (w 0x1e325e3c66b08da 0x2d2c2f04a6394c6 0x2d2e0e081c718c6 0x1b545f4c6eb15c5) (w 0x16b42d783f6988b 0x81c65385fa997f 0x4da653c6110ba2 0x334e3dd8cc38ede)) (q (w 0x335617582e104e5 0x335e0e681c90655 0x336607b80f90035 0x3dc66c811b1129) (w 0x11ac2398c9899b7 0xcc414686589933 0x5860b080bb0d46 0x27bc20787a90e01))) (q (q (w 0x139c43788670fa2 0x152c2c685b51492 0x14dc25f85751932 0x234c2928a0d01ee) (w 0xf6437588951176 0x1c9428c88d90daa 0x2f6a66ec8cd0b76 0x6a446784710a4a)) (q (w 0x1f1c4f58aa913fe 0x186c16783d9081e 0x233466e8cdf91aa 0x1bac1ec8ae299bb) (w 0x2364671c6d519c3 0x230466e8cdf0e4a 0xd7446188cd10e6 0xcc461c816699bb)))) (q (q (q (w 0x59417180c299bf 0x35c0b08cdf076a 0x1cc41e8161861a 0x12442da84e709d2) (w 0x161464c854b0a9e 0x256447280f70aea 0x14642928a0d113e 0x13fc3f687a099cb)) (q (w 0xc1431f864109a2 0x5b43df87010b7e 0x1e044f7880b067a 0x21bc433886d167a) (w 0x33344f381c30402 0x4142ca86d50dd6 0x58440844ff87d2 0x16d427384e900e6))) (q (q (w 0x32642a5854f0922 0x15d427f891113ae 0x16ec07b853708a2 0x1494506867b045a) (w 0x334466341618a32 0x333410388ad184a 0x33444db486d916e 0x333464c82070a96)) (q (w 0x26ec4e084510aea 0x3dc0b0853711f6 0x8b42dd8ce510da 0x224a0b0c525141a) (w 0x584443887d09fe 0x33741ae87250cf6 0x542224161806e 0x15d42c285370032)))))) (q (q (q (q (q (w 0x2564472886d81ee 0x20aa668c525113e 0x33964e78019002a 0x244445b89d710d9) (w 0x2f6a436c525141a 0x19744f589ff184a 0xb3c2078a970f8e 0x228444f88b307ae)) (q (w 0x14942ca873d0b0e 0xd740b08bdb8b76 0xcf20b0c03719ba 0x3112673c7c713d6) (w 0x25244a9895f07be 0x5ac0a98136988b 0xfa408287810466 0x31dc25885dc82a7))) (q (q (w 0x2ec452484cf0d66 0x190c0a9881d10de 0x1e8c3f68829092a 0x13fc2ca838d193a) (w 0x8ce30882c7057a 0x16fc41684cf0cd2 0x275448789950f46 0xe741c6880709fe)) (q (w 0x1aac5d8840f057a 0x277c0a9886f1492 0xfa45a887690f8e 0x270224ac595020a) (w 0x1f1c4ef84950742 0xfa4082859516a2 0x25a427f8974892b 0x19ec3928c45092a)))) (q (q (q (w 0x12c60788446892b 0x4e403381d515e5 0x5ac572823b0276 0x153c30480fd03fe) (w 0x1df43c88471190a 0x198c3e387cb12aa 0x2a5c207865b0cba 0xf7c2ca861b059e)) (q (w 0x256c4a5895711c6 0x8ca09dc94912a6 0x292426786690d56 0x21bc2df882d1762) (w 0xe740a982bd0f46 0x201c4ef840f071a 0x16545a887c70ed2 0x26f44c689cd120e))) (q (q (w 0x2d420a9c3d7020a 0x103c3e383d70b2a 0x4141eb8153059e 0x7ec14080c282a7) (w 0x203418683311872 0x1244274853500e6 0x3264277854b0912 0x15cc38985bf07ee)) (q (w 0x21fc2ca83e91892 0x4140a988e912de 0x125439e85830276 0xd741168525141a) (w 0x16ec0a881b919ba 0x28320a9c03702c2 0x115424941618a4a 0xe7c31e80b88373))))) (q (q (q (q (w 0x75650f84108173 0x153c2b784511931 0x45406e853716ee 0x584292830d01e2) (w 0x8cc623883c8467 0x23944ac852502c2 0x190e1858330892b 0x3c23585050921)) (q (w 0x1252334c0790b12 0x1fb60a9803706ba 0x14dc22884ad0889 0x153c2d6811519b6) (w 0xce40b081690a96 0x3c466c48298a4a 0x111c2ba84ac905b 0x22c411949df8036))) (q (q (w 0x277a63bc0170f6e 0x20a4416853708a2 0x31dc292833902c2 0x20ac39288109053) (w 0x103c20682cf0742 0x20341ec8b510f8e 0x153c2c680fd022a 0x338c4084c778a96)) (q (w 0x162a66cc80d100a 0x8cc5bb856f0942 0xc34078811501ba 0x5842dd8cd9002e) (w 0x1494623882902a2 0x73458d84ac99b7 0x1c3266ec44b088e 0x5c18682330c5e)))) (q (q (q (w 0x31dc66d858319ba 0x58419c8c471052 0xf645a842338a4a 0x2d4603c84909053) (w 0xac41124c778a32 0x9ca66dc6070c06 0xbb401e83c50c86 0x2fc0638493014a)) (q (w 0x146403c80f30116 0x25bc43f88a1171e 0x15dc33443c5801a 0x190e4b7887f1142) (w 0x1fb2334c5190921 0x54e01b81530466 0x153c248805500fd 0x2f6c668846b0a06))) (q (q (w 0x1fb60b08525045a 0x1fb462287250275 0xdc1ae88c10a4a 0x147209dc1530166) (w 0x16d23f6c4911512 0x152c24885650a06 0x27142ba8018971f 0x33344664bdb915a)) (q (w 0xb345ed8207194e 0x11ac4ef886d150e 0x11445c7846308e2 0x16ec416807f0a6e) (w 0x149403680b3045a 0x1545c7486d82c2 0x21b44efc4730a9e 0x1b32436c5250b76))))))) (q (q (q (q (q (q (w 0x11c425585690bae 0x14dc2288b8f0b16 0x1fc66c830d01e2 0x5440b085250b76) (w 0x16ec392886d13be 0x21b629280b3045a 0x1fb44efc4db0921 0x18bc2eb47ed8a96)) (q (w 0x3374186870d0baf 0x1fc3f6847108d6 0x1c36292858302c2 0x11cc2a780550fd9) (w 0x1494436873d0e1a 0x1c36059822d0b76 0x1fb624880310911 0x54c01b870d0275))) (q (q (w 0x54e11984948277 0x4ea119c3d91975 0x4ee01b835d02a6 0x54e1ef8595152d) (w 0x14da24ac2071701 0x81c572470d81e2 0xdc09d86e490db 0x2a1e3c88aea8277)) (q (w 0x122a04fc09f0659 0xf5c5c04aeb80aa 0x2f6e1038bc2971f 0xd0255dc6eb1575) (w 0x4ec36f47bd8f7a 0x15a437e413b806e 0x3034117868c988b 0x1542653c8350bbe)))) (q (q (q (w 0x112265dc473023e 0xd9c3724cd18a5a 0x4ee01b813b19b3 0x338e63b8cb71019) (w 0x21fc67185870e79 0x190c39e487f8f6e 0x21fc2398447078a 0x230c3db88e90dbe)) (q (w 0x6840ca85bb16b6 0x4ec66c819f0316 0xed4196413b806e 0xf7c54b43c581ee) (w 0x21fe1ae86e48c87 0x23a609d8037129e 0x176c53882010471 0xb3c5ed45db8c7e))) (q (q (w 0x338e186833097b7 0x33441b81651872 0x11642ba8ca108de 0x2324248849308a2) (w 0x1b444184ff0a32 0x19ec11685bb00c6 0x1b5457188a701ee 0x269c37583d91336)) (q (w 0x4ec4b281a111d2 0x30e46718836819b 0x29c06280c300e6 0xc9c2c285751942) (w 0x13fc28c88c9034a 0x8b415d82cd1106 0x2b8c45380f70cf6 0xf6407083890dd6))))) (q (q (q (q (w 0x269c4cd86d511d2 0x13fe09d89650342 0x2b941028c850e8d 0x1f2c3c883d50f3a) (w 0x323438085db081e 0x27bc3c88b1305be 0x1f243e589eb13fe 0xe7c27f840f0f8e)) (q (w 0xf6463280cd01c2 0x267c4bb88f10dd6 0x1b544b288e90342 0x33609d899b134e) (w 0xf643808a1f081d 0x68416786350dd6 0x269c36a896511d2 0x268a1eac13b1336))) (q (q (w 0x33609d83d5019a 0x1b7a1eac4630921 0xdc06684ff8e4a 0x1e4441a8a588bb7) (w 0x1f2c3e689eb13fe 0xb3c1ec840f0f8e 0x23c42ed89a30c36 0x6844cd899f12ee)) (q (w 0x176e474813b12ca 0xdc2ed83670dcd 0x1d7e3af89e491d3 0xdc2ed873311d1) (w 0x296608288c891d3 0x176e01b8cd90bb5 0x19da61cc7290dc5 0xb0c6474c6589ba)))) (q (q (q (w 0x323614e840e8587 0x5b2647c05108d1 0xcfa671c10507ae 0x1d2c0ab8ce9841a) (w 0x17da675c7a10f3a 0x30a676c4cf0996 0xd3a015c0c50056 0xe6c3814cef8426)) (q (w 0x344007844699e3 0x17c29b85790ae2 0xe061c086fc99e7 0x1b9a67ac45703f5) (w 0x14042e64cf78e66 0x1bac5084cf98b56 0xacc0584cfb8cba 0x219a058c17502e6))) (q (q (w 0x1bac5be42b38fce 0x1c9c3714b7d8cba 0x13140b1809499fb 0x2fc06282850066) (w 0x58e270847e8067 0x131631a86eb1561 0xecc6118cd51599 0x20d43474ab197ba)) (q (w 0x33fe1c4870497bb 0x1aa25f3c05717cd 0xbc5b24d018c8e 0x27c64f885be9a07) (w 0x341649086191251 0x1bac683caf910cd 0x280e1d38a029a13 0x2a12558c72d1561)))))) (q (q (q (q (q (w 0x1c2a685c3df0b2a 0x116467a4d0d974a 0x180c300860499eb 0x34462ea85e69a1f) (w 0x2f605282a70179 0x1ffa689c5250a9d 0x2d5268ac0f901e2 0x17e260ec309183a)) (q (w 0x1741144d17973a 0x346e2ea8d0e9a33 0x135e2e886d509ad 0x1a2a68ec4710911) (w 0x19745cc83238646 0xd5415382289a3f 0x348e28a86a89a43 0x344a692cb9d0e39))) (q (q (w 0x18342ef4d27823e 0x2bac5044d298ba2 0x14d42bc80150a02 0x1732575c4730ae2) (w 0x71419d4d2b8a2a 0x17543664d2d8386 0x34c61ec833c9a5f 0x1f9a699c39b0f29)) (q (w 0x64c5b04d358dd6 0x1e041f4816a9a6f 0x34e64f6859510de 0xccc196830d18fd) (w 0x34f62ab897a9a77 0x21542058b310e39 0x1f9c41d87c910ce 0x110c22082ff0736)))) (q (q (q (w 0x346a598c3d90dd6 0x34d44234d3f8cb6 0x35062ad897a9a6b 0x350e36e8c690bb9) (w 0x110c21e86d10c32 0x11b43014d458c6a 0xe6c41d8a789a8f 0x29e6221844105fe)) (q (w 0x279269acd350db9 0x3c21d4d498b1a 0x35362838d4b8032 0x2d7636e8b5d108d) (w 0x26526a7c4570a6d 0x1b726a8c6cf0af6 0xa340fc4d53908e 0x110c21f8b949aab))) (q (q (w 0x14462888d4c9aaf 0xccc18681eb0875 0x14944bb4d4d865a 0x123a6acc5591a9e) (w 0x3d421d4d5b88e2 0x35765db8d588877 0x2b9a6afc55912ed 0x115c2f74d618baa)) (q (w 0x28fe07e8a3e9ac7 0x153a6b2c7571039 0x1e9c18e4d6788d6 0xbfc3624d699076) (w 0x12fe25f85369ad7 0x29e64b086eb14f1 0x103a6b6cce70819 0x261c2884d6f859a))))) (q (q (q (q (w 0x35c65ce85f68a23 0x110c21f865d13ee 0x35d62be88a29ae7 0x2ed440c885d0e01) (w 0x26544bf86d50c6a 0x35e60fb8b649aef 0x15326bdc3e91ad5 0x15426bec54b00be)) (q (w 0x1b926bfc11b08f2 0x14946be4d8186d2 0x35ce30a8d729b07 0x17da6c2c77f0f75) (w 0x258432e83d9183e 0x10fc3928729131a 0x14ac00a4d878886 0x2a242a7855109b6))) (q (q (w 0x362602b805d0922 0x153a6c5c7310dbd 0x194c0fc4d8d80ba 0x2cc636b8b308ca7) (w 0x1bac4bf861b1aed 0x2cf456e4d77932a 0x17fc35b8d8f904e 0x110c21f865d1ae6)) (q (w 0x179a6c8c3d9040e 0x1b5c18e4d9388ae 0x115c5c34d9585fe 0x366623a848e9b2f) (w 0x36160b58d850679 0x10326cdc0df1a9d 0xbfc18e4d9d8326 0x36860c4840c9b3f)))) (q (q (q (w 0x542884da387ae 0x2aa442286dc8a23 0x209c59e87429b4b 0x352a6d3cd57040e) (w 0x19140ed4d4b802a 0x141c4c3851083b7 0x4442a345118976 0x2f4c2d58977118a)) (q (w 0x4462c68441087e 0x17326a5c9871a95 0x4462888d4b0222 0x17746d4c6330d3d) (w 0x352c3fc84e7102a 0x3544221843d0222 0x15c428885cd0c3a 0x1cdc4a585790223))) (q (q (w 0x331c6d389828a23 0x6bc462855912ee 0x18744a585110b8a 0x1fe66a88da48a23) (w 0x369e2ac8cc712ed 0x17143fc8d571306 0x17164bf89190c3a 0x27bc38283a11ae9)) (q (w 0x1b744ca88470dd6 0x35442e281110e56 0x4464bf89190c3a 0x265445183a116b9) (w 0x2584088857f0b02 0x252c48c861d0a22 0x2bf2088c97f1aa2 0x1cdc42389610dd6)))))))) (q (q (q (q (q (q (q (w 0x228c6af8bd30dba 0x15f42bc89951a96 0x14466a8857b0ae2 0x19ac59385c31b4d) (w 0x14442bfc60f1306 0x15ec2b885791a96 0x14464bf89870a2a 0x15f44ca8ce11145)) (q (w 0x14d46a645c58af6 0x2d1c529848900ea 0x258433784e306ca 0x15e42e28b271a96) (w 0x261c476857b0ae2 0x172c2e4817d1aa2 0x4464a581110a22 0x115c24480591ab9))) (q (q (w 0x446088851511de 0x353a288c2930cad 0x17542f545c58a52 0x2edc5758d5e8b93) (w 0x26523fccd59130e 0x25fc4c6857b1a8a 0x34d2088c1110ff2 0xbfc3fcc4430882)) (q (w 0x2bf62bd89950da6 0x260c22b846d0911 0x35144bf8afd0c26 0x15c46a5857b132a) (w 0x11ac6af4afd8af2 0x115c2bf897e9a6b 0x15ec4c38d350912 0x1fe42bc85711a96)))) (q (q (q (w 0x15ec4ca8afd131a 0x352a2bfc6d305fe 0x15fc25d85710a02 0x4464a581111266) (w 0x26544c68b3112c1 0x15fe39387310e6a 0x34c23fcc39f165d 0x2cbe0868afd85fe)) (q (w 0x2642698c60d0f81 0xcfa69ac1110dbe 0x36444b04d45821a 0x354614886569a9b) (w 0x26346b98d811231 0x2bd26abc9950dd6 0x35dc4c385d508ae 0x263437283691232))) (q (q (w 0x24cc1ec8d571306 0x1cc439a89610afe 0x34d4393894b0af2 0x176a088c1111322) (w 0x44469e457f8aae 0x34f66a689829a6b 0xc6a6a6c2cf0d1d 0x186c5da4d578736)) (q (w 0x3bc21d4bb592fe 0x23146238bb51a9e 0x228c433852513da 0x20ec56387e71026) (w 0x24cc37582ff0dae 0x11041b583671232 0x4444bd894b0886 0x10ee69a89770dfe))))) (q (q (q (q (w 0x17545cf8d8919b5 0x261c1b489190276 0x25dc238811112f6 0x336c6c486068277) (w 0x3604499444188e2 0x1a0448c85dd0db2 0x1a0c221843d059e 0x25fc0ff81a115be)) (q (w 0x1c8432d8d1b0c12 0x20a459e881310de 0x11c407e858d067a 0x4444bd8a39198e) (w 0x34d44bb852505fe 0x1b7c394896107b2 0x3f419e45dd9296 0x209c2c68b3d0a9a))) (q (q (w 0x10fc30687c11b0e 0x1ca44b083d90a4a 0x11ac127848e8f83 0x15cc3888d4b0bde) (w 0x25fc372858308ae 0x260c6c889190f82 0x1b7c39489610bba 0x34d44bb894b05fe)) (q (w 0x19ec0888b0b0bbb 0x10ec37247c18dbe 0x17744ca87c112c2 0x17762ea84408877) (w 0xd9c09d8d3d1231 0x10ec49986e506d2 0x2eda21dc94b1a6a 0x23142928d4f188e)))) (q (q (q (w 0x26544748207199a 0x4ec39289191306 0x252c37286df06d2 0x10ec4c6811112f6) (w 0x1ccc53c413b8a72 0x1b7c39289950dae 0x26344a5813b1266 0x34d44bb413b8876)) (q (w 0x244063413b8276 0x137435040918a26 0x4446a0443b8d52 0x1222088c13b1322) (w 0x11ac281813b88ae 0x1f0623684908a27 0x1532474c4db0915 0x1b1c2f3494b8a56))) (q (q (w 0x17ac6aa85e692ff 0x145424949838d8e 0x29e606f8b1e932b 0x16d2585c1ff0bf5) (w 0x10fc5e44b1f893e 0xa2c0fc443f8886 0x2ed621f898c8517 0x25225dbc39b0819)) (q (w 0x11f46684bc9821a 0xcaa668c5510a9a 0x297a69ac1ed0616 0x16423f4a5f85b2) (w 0x34f6244849309c6 0x35061f083e714e1 0x30126a5c03d03f1 0x1ac419e4c058a0a)))))) (q (q (q (q (q (w 0x14a4078874e9aab 0x2dc60688b709ab3 0x526aec37f029d 0x22ca6afc5010a16) (w 0x35d60738d738b0e 0x33964e7800f19c9 0xc726bbc5850aea 0xe9c38248a5914a)) (q (w 0xe943824d878dd6 0x79c17382569b13 0xc343fa42e780ee 0x2b743d987769b23) (w 0x241c167861b0f67 0x369e0e281c30e62 0x17646d3857f11e9 0xd74471836711ce))) (q (q (w 0x1eca6d3c36911b6 0x355a3d9c907059e 0x2c8c6abc1c1038a 0x2c8e46f86d70736) (w 0x1fd26abc6d71aad 0x1fd26d5c32d01a2 0x207c2fc4dad81f2 0x33be1f98cee9b5f)) (q (w 0x29fa6d8c6350bbd 0x47c5394a7f81f2 0x36ae04f8daa94e7 0x1b726d9c2d10eed) (w 0x1fd26dac793109a 0x8640788db794fe 0x36e61ad830906a6 0x36ee0f5802d04b1)))) (q (q (q (w 0x47c6dec55911e1 0x242c1a68dbb0fea 0x36ee068835b10fe 0x36ec1a7805d1b6d) (w 0xd6c1848db901a2 0x36ee2ac890a9b73 0x7ac12a4dbf90fe 0xd3c08b82a90fea)) (q (w 0xd6c53982131816 0x45c6db4dc18612 0x23c4184835b14e6 0xc2453f4db79b7e) (w 0x2d3c1394dc386b6 0x1fd429680dd06fe 0x37046db89e31b86 0x6fc6df88f114e6))) (q (q (w 0x36e41ad83091202 0x45c0b087f486ff 0x242c2ac88f1023e 0x14642494db790fe) (w 0x2ef61108bbc9b73 0x2e7a6e0c0f10fe9 0x187447c8dc388e2 0x371e2ad890a9b8b)) (q (w 0x1fd25a1cb430bcd 0x11c41118bad0fda 0x14546df88f11b8a 0x185c47e861f120e) (w 0xdfc46d887f1216 0x37262ad88f49b7f 0x36fe43f890b1b7e 0x115c6e5c5e111f1))))) (q (q (q (q (w 0x7043578493089a 0x168c64c46af838e 0x11c460988fc9b9b 0x305c609c1c308c6) (w 0x7042498491089a 0x372260bc6d1038e 0x21fc4858c170a2e 0x207c6314dcf9b7e)) (q (w 0x1e43fa8bad1826 0x236c6e7806300e6 0x1fa609cdbf06fe 0xdfc0b085251956) (w 0x2ddc6e6848e9b9f 0x23d4226850b02c2 0x156c6db806d1696 0x304c43a8dcf182e))) (q (q (w 0x24040df88f90da2 0xdfc46d887f1216 0x1704249437f9b7e 0x36dc47a8b7708ae) (w 0xdfc43f890b0ab6 0x2eb4241870c86ff 0x1cc03c87f50a5a 0x242c6de837f1b9e)) (q (w 0x70c52e437f90fe 0x70c56e45c1838a 0x20942fc4a5d838a 0x643fa4c138f72) (w 0x331a60bc00f002a 0x85c12a4db78b1a 0x7b469a827314be 0x184c46d88fd06ca)))) (q (q (q (w 0x191432889070c3e 0x19461de8901037e 0x2b9a6dec55711e9 0x15ec6e44dbf8d8e) (w 0x1b7c6e7c90b1b9b 0x2fc60f68bf09ba3 0x345a6e9c5d518f1 0x71c0e189f70cba)) (q (w 0xd943288bf09a2f 0x187c30c88db11f2 0x1cb439489071216 0x371a328cdd1077a) (w 0x1b946e74bf186d2 0x2fc62bd88f517e2 0xf6416781a10b81 0x156c4858725120e))) (q (q (w 0x19444738bf111b6 0x15ec47a837f11c6 0x1ecc47345c19ba2 0x7140e187290e4a) (w 0x23d41bf88e31b8e 0x17062e08dd10af6 0x236a328cc1f0bf1 0x23e22e0c5c117e2)) (q (w 0x240436f8da70bba 0x345a3d9c36906fe 0x241c37583d90c2a 0x243c1bf88e30e62) (w 0x239c1b488db0b82 0x23f436f8bf186ce 0x17045bd47b38f66 0x18c231866896f7))))))) (q (q (q (q (q (q (w 0x209443a823d0bf6 0x2b7c3dc82cd0f26 0x1b7c5bd890715ba 0x71c0e081c50386) (w 0x239c3d988f50342 0x238c1b488db06ce 0xc9c3fa466986fe 0x310c0d285190f6e)) (q (w 0xe842c68875112e 0x22e457882bb059a 0x33341ec8adf15c2 0x19a430a89070dd6) (w 0xdfc47181c50386 0x1704487836911b6 0x239c3d988f50342 0x2bbc38e466986ce))) (q (q (w 0x1bac56e83d915e3 0xdfc47181c50386 0x196c5bdc5c1121e 0x33433488fd1a36) (w 0x236c47387b311ea 0x14e42e0836906ce 0x16bc60b40cd8dca 0x2e62334c9010b5a)) (q (w 0x2945ff47b38b1a 0x18443a82251652 0x180c031806d02fa 0x196c11c8adf0c0a) (w 0x2f145bd82cf1172 0x23e447e89070baa 0x7046d38bf10e62 0xda446d85c1121e)))) (q (q (q (w 0x1ee43c9836711ce 0x43419f8b3d10de 0x238c37280cd11e2 0x1b7c0e281c306fe) (w 0x71c0e18be48473 0x1bac2c8871a96f7 0x336458c88e697e3 0xdfc47181c50386)) (q (w 0x16442e0890f0dd6 0x8e447a80cd11e2 0x213c59e8a5c819b 0x29760668dba8473) (w 0x8e61bf823911c5 0x70c2c686eb1631 0x238c2e0890f038a 0x1d46e04b1986fe))) (q (q (w 0x241c47c88ef1a9e 0x185c309860f11b6 0x58458c8cc711fa 0x1b742ad88f50a4a) (w 0x170448786cf0472 0x297447880cd1216 0xaae155833e8473 0x2d1c1958be11b21)) (q (w 0x95412e821d042e 0x239c1b28901037e 0x85c1f24b198472 0x238c5788d2c87cb) (w 0x170448786eb06fe 0x22e40d78dc897c3 0x2f841e683e9085e 0x242c11c88e70cb6))))) (q (q (q (q (w 0x2f861bf88e3019a 0x1b243638dab1471 0xf945a38be10c06 0x24040df82f11566) (w 0x8e4473836508e2 0x1b746348c02837f 0x23e430c863507cb 0x242c2e0890f0d9e)) (q (w 0xb9432b4ab3819a 0x17a42f58b1908a6 0x241c55985d503da 0x8e447385c1037e) (w 0x6ac63280c4837f 0x36cc45c82bb10ea 0x2f9c02d8c930eee 0x336c59e87970562))) (q (q (w 0x175442786070c06 0x241c30f8ab30dba 0x243c36781c50386 0x242c11c88e70b82) (w 0x11c41bf88e3019a 0x321a02dc1bf11b6 0xdfc3038cdb00ba 0x2d2a0d5c1bf08e2)) (q (w 0x1224529844d00c6 0xdc30e88f50a2a 0x16c0d585d511f2 0x14e423881bf11b6) (w 0x243c066890b0d9e 0x297447840378b82 0x14a460a4037806e 0x23e431a8c0280b7)))) (q (q (q (w 0x21145548b7a8357 0x3c46d641bf8dba 0x156c57588f48473 0x297447882391202) (w 0x23c46cb80cd1216 0x1f54227423994ba 0x18fc26984690fba 0x300c2f085f90bf6)) (q (w 0x211c42288151552 0x1400181c30dba 0x243c36781c70382 0x23e43078a5d0b82) (w 0x242c01b88fd0472 0x355c46f4003819a 0x1b5c0d540058006 0x305a01bc00311be))) (q (q (w 0x33648085850aea 0x6ae47c8619006d 0x23e422b85d51685 0x1b5c30b861d11fa) (w 0x36ea11cc00311be 0x11346e5437f86c2 0x71c0e085371a9e 0x170600188df0dae)) (q (w 0x241c3eac7330dbd 0x242c6a788f90c36 0xdac37242398472 0x8e446d8dbb14bb) (w 0x239c18f80df0b82 0x7143f3851f000a 0x237c36b81c70382 0x27bc40a8a8d0006)))))) (q (q (q (w 0x17542c28af48473 0x186447e88f908ae 0x170648089070c26 0x972559ca8d0009) (w 0x1bac11c4aeb83ce 0x241c28c86ae8473 0xb34167806310ea 0x7040e18777047a)) (q (w 0x20ec3d688190f1e 0x1bac3d381c7038a 0xc46f86d71aae 0x1cc433e89068d5f) (w 0x14ec36f88f50e36 0x20ec38186af0aae 0x1b5c0e381c50dd6 0x21843d3839b10ce))) (q (w 0x15644858d570eae 0x236c00188df0472 0x239c2ac890b06c6 0x3514471437f86fe) (w 0x1ed40e281c306fe 0x187c36e42398472 0x1abe25e849286ff 0x58cc4bd0bcd)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1482787),(2,169333179818019),(3,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,7674638256168252850309),(25,7674566192526900969608),(27,13135108669923302113315),(35,17614360195764927671581866039235985412),(37,76171587928187214358814888),(45,828761848514101395),(64,8412562077158187901096),(72,72845344589573134576918664),(75,3189150858733221330172583010611119795462086660),(76,14020088513050473963580),(77,26125523834744210752942738446213621525698821931025),(79,846777897163571333),(81,38884340957047103400135936313234882695),(88,549707643026093256057979797638),(91,8633945523490613641361),(92,37783212016524757567905824),(94,52896666541324006669254792),(96,1396183508611162134),(102,13825712163),(112,4612208471722452025376),(136,1491011),(157,15369633990),(163,579423947990079194407487381654),(169,4058720581117305683999),(171,14647012062339642089476),(176,14429888645),(177,1035950524204638342),(204,12986944728737794727953),(212,108203030288100962368675881),(213,13135108669923839057955),(220,114362967720069),(223,4464634545523873603619),(234,1715907196182986784),(237,9445872508951535780027),(240,10773132750418941878276),(241,10773348923201055662084),(252,810742502202318980),(253,1026915284316102788),(254,1026919682631049348),(263,10846928735012546469894),(264,10847144912193109417990),(274,819750800968704134),(275,1035927981531660455),(276,1035923583082487942),(277,1035927981531652230),(280,15385147566807795408932),(281,3468280650072966037526),(284,101713214890019),(303,14794766160564486242338),(325,810740302977540228),(333,86441664311034065799340054),(334,13208337187768912715823),(341,93699684065950233237274662),(343,1396183508611162150),(345,14130755463394307489842),(351,1134993975838253151),(353,11806208966990563106833),(363,2271892338242268744948661323317264),(367,210013231210558),(371,779215655408902277),(394,837769598330101906),(396,1387141674136010772),(401,14130714927699797540944),(403,7674638256169058181253),(412,118211594543263),(417,309519165813135867924619509791),(447,1693419988130340905),(448,138555311210687),(449,124258908332187),(450,114852565098911132782338093),(451,9224227824150620070042),(469,117268165960611931365933084),(470,2515281252579394438835855339831324),(472,8633945525139679756445),(474,8633927506343123763357),(475,9335106447525834768546),(479,4612194981816908087334),(482,70728949664524332602507421),(490,13959757895),(498,8412260296945390387235),(504,8633945526239057166495),(507,981897982156210240),(510,549703412597448901392638066830),(541,1153054011597381808),(543,1612350795985772611),(544,8634116682269236576424),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(551,178125984538628),(564,1468220762757849094),(575,1035945575865442438),(586,255035295425001063863829135382),(588,15053020595190753755202),(590,923326993851793540),(593,932334193106534532),(596,986377388634980484),(598,119860593524899),(600,7342619381939397771396),(607,14094540948),(610,37783101322570960462135344),(619,107599010140684363347304516),(623,111225344864159682825683021),(639,16980582641),(648,1135039063399170189),(649,132506520838351),(657,1787978535861379090),(703,125356473065513),(736,9298239963379966746659),(738,15369142419),(740,127008962543780),(745,1837524729771876418),(747,15436906723),(749,1026920227353051177),(750,8634116683918504018088),(768,1121523314164293729),(801,4058707070318423572511),(807,1139536614974398660),(808,33249297426094277888819238),(809,71637304344289428509073540),(810,138003139313814),(811,1135039063399170220),(812,1135037413527748780),(820,1004420928095117347),(825,131957436235982),(826,131957436235950),(827,131957436039342),(828,131407076245678),(831,8191322758107861598354),(855,130305886814344),(863,15938536382617843548210),(866,1396149973036711967),(887,1711436585662644283),(894,138555311210682),(899,208915598770236),(902,115461875736723),(908,108202919607636520111366185),(928,14351864145614343290884),(929,170427993604127),(930,14352044302795457003554),(931,14647012050793696116740),(932,9445602263833815408807),(933,14942159955973048942596),(934,15089733908562725355524),(935,7748447747163028619411),(936,15385147571202888736788),(937,1711436585663037500),(938,3514653),(939,3547445),(940,1860016886029533206),(942,3318029),(943,194072191680574),(944,70730204155725630730969234),(945,3318031),(946,1720506457483100222),(947,11806425149670160670752),(950,3449113),(951,3514649),(952,3547417),(954,3318043),(955,1333122667527872547),(956,210014573412414),(957,3547421),(958,3383583),(959,3514655),(960,3547423),(962,3252517),(964,7932901679850289528979),(965,3252519),(968,3449129),(969,3481897),(970,4612194980714644938793),(971,3547433),(972,14499618255385133416482),(973,277330608654923736974124138512),(974,14610298719827390726178),(975,14499618272979467206722),(976,14905446625006743552034),(977,15089914065743839068194),(980,1085498366039531569),(981,138555311251631),(984,115154169283443240294711316),(985,1720497661390233703),(987,968373436358566035),(990,1616826354777767958),(991,208915598835819),(992,127007553347720),(994,129202415255684),(999,9150454357554480742416),(1000,3547457),(1001,3252549),(1002,16712081601),(1003,3252551),(1004,3318085),(1005,22972136520616394549673988),(1007,3252569),(1008,3318087),(1010,14942340134597927993410),(1011,15385134060406556999730),(1012,14610298737421724516418),(1013,15532708012996233412658),(1014,13960265861),(1015,127008492937426),(1017,3318105),(1018,80273342496803),(1019,2810177),(1020,114852565098911132782436397),(1022,80273342496875),(1023,756685010740740136),(1024,12950091770787864870978),(1026,1026900988382969956),(1029,3514721),(1030,864771401797632064),(1032,1134987379439861884),(1034,3416421),(1035,3449189),(1036,3481957),(1037,2924825),(1039,2941225),(1041,3449191),(1042,3481959),(1044,1860038327513047062),(1045,1080944183911415920),(1046,99515802632220),(1049,120410953367750),(1050,3481969),(1051,963850593599782998),(1053,15237560107816880586802),(1054,819735405523927094),(1055,1035908187637710950),(1056,1008886589873487968),(1057,810728206269186100),(1060,3121529),(1061,657604719426961424),(1064,7221300425027028199148616788811796),(1065,36574286156377732552196128),(1067,72845455256526777146785932),(1068,881448370804924729786653646889),(1071,1927609364018274324),(1073,1860038327513047078),(1074,126034354072493372836585513),(1078,2109625634075198725154377962881032),(1083,36574286156377731746758687),(1087,16711606453),(1088,1134992872366907445),(1106,3434472669205577010996348624683278762053255172),(1123,711649014467035166),(1140,1004416529646256264),(1141,3434472669205577010996348624683282611283591174),(1143,132506520920200),(1151,1117012568181407864),(1165,58337607596435821894566047),(1178,1950092727203282966),(1189,122060489285782),(1190,1945608371646890016),(1201,562997785868541983),(1212,1724947384947867756),(1214,4612194980716456894495),(1215,129757741736132),(1216,36574286156374983437623316),(1217,8449559153044570308740),(1218,828761848245551251),(1220,210014908588079),(1221,36574286156377732686512160),(1223,36574286156377732552065055),(1225,1116972980930379896),(1226,132506252247176),(1227,1080990366486618164),(1263,122609439654024),(1264,828761848849604741),(1265,855785096552554646),(1266,210015110283326),(1267,1720443783440949279),(1268,13171484235866900856880),(1269,3383607),(1270,1720443783642275871),(1271,3416445),(1272,1715924790650994720),(1273,3456759802112509794809503356636015011421011972),(1274,131401304367238),(1275,1720442135448969278),(1276,14094708639879789994006),(1277,1031448573240713380),(1278,1396149973036736534),(1279,3383679),(1280,3137917),(1281,4612208487665370570781),(1282,4612208483817281257503),(1283,6936791021115222950025),(1284,123709488226454),(1285,14094073989),(1286,14094344325),(1287,3121521),(1288,309521886338996907253506572368),(1289,11363716799950764785693),(1290,1387154319325175837),(1291,1157562001754161216),(1292,13208364209916567396422),(1293,3137913),(1294,9150310206077084893214),(1295,3121473),(1296,140754200043689),(1297,11806208974137992675345),(1298,176479804309566),(1299,3121461),(1300,105565935476894),(1301,111225640025578959729721392),(1302,2548021),(1303,1153022671891398710),(1304,227057339318366),(1305,1040455772025577641),(1306,1040455773166428329),(1307,2629941),(1308,127008023134358),(1309,210015110414430),(1310,93091567993669817525673989),(1311,1013428127752511511),(1312,210015110414398),(1313,1873533183140954144),(1314,6863004042621361627236),(1315,122060220317831),(1316,1720442134173589559),(1317,1720443783441031223),(1318,140754199945385),(1319,1396146124611698710),(1320,8412724170455587283040),(1321,132506252263560),(1322,4612077867332318527519),(1323,4501500985682430394400),(1324,963857187447693335),(1325,2629943),(1326,16711688361),(1327,8633945523490613698722),(1328,1441187618577842208),(1329,1337603177880895526),(1330,11363739315200122454036),(1331,210014103650355),(1332,279807698323500495343442247728),(1333,869299193969549462),(1334,7932969247590541836447),(1335,210014103388211),(1336,2150158270771006118241827568320546),(1337,7932928714643804070023),(1338,846777897163399315),(1339,103366442524819),(1340,11363937525265001259058),(1341,77380144655278989490192553),(1342,968383332164452484),(1343,828761849185247365),(1344,8855464075059792781364),(1345,37782510954689810491768863),(1346,1720437186975481918),(1347,15532901661179784798246),(1348,13758939272),(1349,1053947328648847525),(1350,3416373),(1351,118211594076295),(1352,9334881264245931221125),(1353,7010591510958125162646),(1354,3137857),(1355,4058707070319363227680),(1356,279804976653788186213557207060),(1357,4612208498113482891344),(1358,118210789007510),(1359,101166412488840),(1360,3449209),(1361,810733703222796349),(1362,107601666485343975495213154),(1363,1071983720075288745),(1364,3383655),(1365,2941285),(1366,1396149973036482579),(1367,210013029646387),(1368,626470506292979722898237571232),(1369,229256563531811),(1370,8892402623948336406704),(1371,9445818464105330647209),(1372,15237506058024618049606),(1373,37783101291024319976439840),(1374,36572293687334791498874900),(1375,101166009729078),(1376,8892199939422498898056),(1377,5071218963364539035397663084396678),(1378,1400655222401368096),(1379,563017027187785757),(1380,68723033915421),(1381,68723168157725),(1382,77378373727311667630825632),(1383,1391681012522451004),(1384,37783433390961692521037844),(1385,1441187618913443872),(1386,35061247115800046077214740),(1387,124259512500402),(1388,208915598835772),(1389,4611978782643293929510),(1390,1396151622304153638),(1391,2398324455052759318560),(1392,2398346975799809458208),(1393,37783433390964441904054301),(1394,257511175503540295367743766536),(1395,15369781412),(1396,1017933926403367090),(1397,6789194547778630516869),(1398,1441205211434975263),(1399,3137847),(1400,170982246301758),(1401,2150098843603384418178676142686212),(1402,76171182126845240645615812),(1403,76171182140342292813521032),(1404,1878069772278464572),(1405,34156139369260885760835601),(1406,1396151622304178198),(1407,11363716799950899028004),(1408,15385147574505182167100),(1409,1121496924677243028),(1410,1396170314471628838),(1411,1396149973036736550),(1412,579413973614125548226775007380),(1413,13208620915095327490118),(1414,114362363814021),(1415,210023566000190),(1416,89464348029142593159110694),(1417,170428463505427),(1418,208915598835820),(1419,1396151622304178214),(1420,1031448573509214404),(1421,1139534965237235890),(1422,4612122897831369687071),(1423,1008928925903593630),(1424,309521886338974364513270726688),(1425,6641390852227148832800),(1426,287221736446443471758726266900),(1427,633901471333153051283839123660),(1428,833265998501306502),(1429,14610298741271156064322),(1430,37783433354935644281241632),(1431,1396163717603188789),(1432,4612194962023282827317),(1433,67102393593621030745907350),(1434,117658348167263),(1435,137454121574547),(1436,14020088513050675093573),(1437,846777897297813668),(1438,3547447),(1439,1950092727203282982),(1440,70730683680981960566825122),(1442,107598936367221066481573956),(1443,8633945525140149616802),(1444,1117018059497611305),(1446,1121499673590669445),(1447,828761849185280148),(1448,114362498031749),(1449,1121499673590669476),(1450,1121500773102297238),(1451,1139536614974136484),(1452,1396149973036613663),(1453,105563586043937),(1454,563016481660272700),(1455,176480005816380),(1456,4612208471722317766688),(1457,9187442420738211446838),(1458,125909249327237),(1459,4611978785392207118368),(1460,1711436585662644275),(1461,869298094457921700),(1462,7748434239113395355795),(1463,4611978782642287149085),(1464,8191075032088595030158),(1465,287221736446443471758726299680),(1466,14020088513050675388517),(1467,14899929238),(1468,623979815286658158755778363540),(1469,1612350795985772579),(1470,37783101313563761341874224),(1471,11474397264393022095380),(1472,19647332212727234408218646),(1473,125909249663140),(1474,114362363977861),(1475,14430011540),(1476,1441220604597764125),(1477,1720442133703827487),(1478,139104864895004),(1479,19647073926779507122102294),(1480,1153054011731583152),(1481,999917328870596767),(1482,108202698242201285109932073),(1483,62870636662092569238446216),(1484,1720442135448969310),(1485,17613853160286055090968586459025743899),(1486,3137895),(1487,127008962560166),(1488,117658348609669),(1489,136904298733752),(1490,3121509),(1491,1013428127752904902),(1492,123709756727494),(1493,118210788769939),(1494,118210789040275),(1495,9150553435095270719608),(1496,1720435537305067551),(1497,869298644079460476),(1498,1612420614974136387),(1499,11806479192865823432736),(1500,131957435981998),(1501,274853821881965740856030101538),(1502,1071983720276615343),(1503,279807698323500495343442067494),(1504,170159960956100153600281341321967506366498),(1505,4612194981816907989030),(1506,1720443782971187231),(1507,132506654990502),(1508,864791189852258327),(1509,13577312604388730921008),(1510,13208422760010325221446),(1511,5192893616363044919269152202686623),(1512,15680200893645791477798),(1513,9445818456958974943392),(1514,136905372737720),(1515,936862535100989575),(1516,1711436585461653564),(1517,37783101291044111387123753),(1518,15680241429891131244592),(1519,8523251547150365376687),(1521,9445872513900143747260),(1522,13208377720715449483302),(1523,127008760733831),(1524,4612208471722451795997),(1525,37783212016548400826286128),(1526,1031448570488758405),(1527,1022420481855627428),(1528,1720443784515035223),(1529,3166850110876437549465608523531967169692860433),(1530,9445602261633180622909),(1531,5192893616363044901254205212475552),(1532,1080989263015518249),(1533,8523224525002509566087),(1534,1720442134173540383),(1536,67102393539577835217404049),(1538,8781650092015765151889),(1539,9298023808193663434908),(1540,8449437547608159715461),(1541,828762948898250902),(1542,13208364209916567396390),(1543,127007552766087),(1544,1080943079768596521),(1545,11474370266987869519910),(1547,1053962173398220835),(1548,6494006103054195196039),(1549,5192876282482411811793592086970527),(1550,9187334333803909259399),(1552,132506520928461),(1553,9335106449725394895010),(1554,968383331761438748),(1555,130857387729094),(1556,8855301925678172479529),(1557,1085494518889906311),(1558,1720443782971269151),(1559,9297978754048064987190),(1560,9298194926832661831741),(1561,77380144655275690485457056),(1562,1130533264211607716),(1563,1720443782971244575),(1564,139104932602040),(1565,16711606441),(1566,9150589481488032718968),(1567,9335169512214403211384),(1568,122406174359337265258348548),(1569,122060220391559),(1570,16913490106),(1571,118211594150023),(1572,1589822349669490710),(1573,1711436585662636061),(1574,208915598811237),(1575,9150553421901131186296),(1576,74960485212607560323203220),(1577,968389381894627487),(1578,2804215866271247515654),(1579,869298094457921684),(1580,1117025213370474616),(1581,13134604256868827963428),(1582,13208337187766832357414),(1583,9298127387684947132540),(1584,1396146124343336982),(1585,1333122667058061320),(1586,131957436063918),(1587,13208337187768711176199),(1589,1139516820879220884),(1590,178126320082948),(1591,107598678076773038438522948),(1592,1139516820879220900),(1593,25636462686),(1594,210013029646395),(1595,132504439890053),(1596,130857387704535),(1597,107602773289988398068310052),(1598,1441220604597854240),(1599,108312969494662),(1600,89464347758918367367462917),(1601,8634103167071704154212),(1602,10920940921525859852293),(1603,15503909014),(1604,7932955736241568268447),(1605,118207567093831),(1606,7261894951168312449307894763348000),(1607,1468220762757849127),(1608,210014103388219),(1609,1396146124410372127),(1610,9298167939327006572692),(1611,72845418376549429549342860),(1612,70730204196258027511496836),(1613,15053047628335000698926),(1614,122105418783587037975224354),(1615,1085494518957400239),(1616,981902380337037398),(1617,77378373745326066475860127),(1618,614081130122138649675026276472),(1619,4739395698190187053206497946864706519367958569),(1620,74961592138865116760277112),(1621,118211594346631),(1622,1950094376940568608),(1623,237502699651134),(1624,9150553435095270621214),(1625,74961333834901890245099640),(1626,114362498031751),(1627,132504439890055),(1628,115154464449364470646194244),(1629,122060220588167),(1630,37783433336941040001228877),(1631,8228216242957416915008),(1632,1400688210098970655),(1633,1932061833804546056),(1634,13208332683068297371689),(1635,15503966423),(1636,210022760923230),(1637,127008023117960),(1638,563003283426557983),(1639,123160269275294),(1640,8523395679379461947524),(1641,1400637077774827528),(1642,8892384591956164354210),(1643,103366442524835),(1644,16711688373),(1645,8523413684433464918150),(1646,626461136084909589234153734276),(1647,4624854909797813294788254985568404),(1648,4612208471721982033949),(1649,86441664383096057883779086),(1650,1080983771162443888),(1651,1445689568937787414),(1652,11437445226701466550279),(1653,3456759802610970293228846808983953707645419524),(1654,13208337187768711651407),(1655,7121271975400583848105),(1656,114852565098911132446892085),(1657,579423948211471653439678988439),(1658,108313439436965),(1659,136905372475576),(1660,1153045213557817503),(1661,37783212016548400826474576),(1662,139104932864184),(1663,1711471770639220852),(1664,9445818459157528420528),(1665,125909249106053),(1666,8855464068462723014696),(1667,1724947384947867708),(1668,210564866277436),(1669,14093821435703349223455),(1670,1607853794233516092),(1671,1121527164602957921),(1672,129757876101316),(1673,14430027926),(1674,815243901531111464),(1676,1035923583082487959),(1677,1121527164602982497),(1678,127008023118020),(1679,36876406948852789460844624),(1680,569509848836932696514374058118),(1681,1153054011597529264),(1682,197370525368382),(1683,118210789040263),(1684,107598678099293235598630948),(1685,1153054010859307168),(1687,1126026915805282482),(1688,1612350795918647366),(1689,4612194980714980483113),(1690,8449455565305607004329),(1691,4612208471722317766685),(1692,37782510779023035134590998),(1693,7268863942938726662278),(1694,1076486769141743812),(1695,1121523316177100897),(1696,2150158270771006118244576951369762),(1697,36574286174413574290292804),(1699,130857387704527),(1700,210021687205950),(1701,887308094182588581),(1702,111225344864159681416273961),(1703,15369650324),(1704,1135039063399170237),(1705,228706539700328),(1706,1396180210076278806),(1707,1387177409069359139),(1708,99516138307731),(1709,127008023019656),(1710,981889732597473426),(1711,1053966022494265479),(1712,15504023716),(1713,15839568036),(1714,2924853),(1715,118211594543254),(1716,302092432050332777926875299860),(1717,1396149973036736543),(1718,19647332235249081641074710),(1719,11806208975237504303121),(1720,14130701413602044952646),(1721,139104327958556),(1722,1139542654636695573),(1723,131955221045360),(1724,125909249466501),(1725,170427993727007),(1726,122060220809351),(1727,999917328669073543),(1728,16711590057),(1729,14899929223),(1730,232751467765222564116929134614),(1731,1711436585662586909),(1732,14020088513050674896941),(1733,16712081633),(1734,968389381894496391),(1735,1616828004045307942),(1737,15839568098),(1738,11363757332347545362452),(1739,15369691284),(1740,127006747459719),(1741,15369650197),(1742,1441187619047702557),(1743,11363716799950899027988),(1744,1441187619047702559),(1745,1441187618913443871),(1746,197370458308712),(1748,1153054011731607661),(1751,10957861432924002074662),(1752,881451091183207301929778298916),(1754,163285597847656),(1755,15503908959),(1756,132504305672328),(1758,15033098275),(1759,15369658532),(1761,127008962699430),(1762,69823398930360595590225955),(1763,16643792931),(1766,16979533859),(1769,130857387729111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b925a1cb7b11f9 0x8e62ac890b0472 0x8e45a5c57b121d 0x1d5c41342399b7a) (w 0x2f861b08c3896f7 0x2c8a5ffc3df0819 0x218456c4b238006 0x355c60ac7571807)) (q (w 0x1c9448786d70736 0x307e36f800311be 0x239a634c0df0a6d 0x33260fcc1f0faa) (w 0x22e456388970672 0x243c47a8b1d0dd6 0x238c36f87290e6a 0x14940e281c306c2))) (q (q (w 0xc46f823911e2 0x4743348b76963b 0x160c20783df1172 0x1b7c39388f50342) (w 0x23c43bb87930f9a 0x8b4001836d0472 0x243c60f8907059e 0x19a658e88e7000a)) (q (w 0x23f422b87111a21 0x186c30a86df11f2 0x239c002890f0cd2 0x1b9460f8907163a) (w 0x2c7639486de8cd3 0x307c48382cf11ce 0x123c2388b429a2f 0x345c487803708ae)))) (q (q (q (w 0x70c3bb823d00c6 0x23c460f89070382 0x1e4c3d38aa90472 0xde33487ad1032) (w 0x11c42ee834b173d 0x1b9447c88fd190e 0x8b401b861b0c2a 0x241c11c88f11202)) (q (w 0x161c44b4037983e 0x23d40d08ae10732 0x1ed4559890f0e4e 0x237c0e281c3162e) (w 0x30ec47186df0006 0x236c372836b11ce 0x240460b4037806e 0x23f42ea8a348cd3))) (q (q (w 0x237c36981be8eef 0xdc48586130006 0x1ee42318bd0837f 0x1aa426e86789203) (w 0x1b4c1f24a358d42 0xc46f80371216 0x2ace01b8dc687cb 0x2d0e559857b11e9)) (q (w 0x243a5e8cab311e9 0x1b4c56c4b439686 0x218400188df0736 0xdc48580050eae) (w 0x15c43344c179686 0x23c45e986698af2 0x2f4e55988f50472 0x1c6c381865b1b51))))) (q (q (q (q (w 0x27fc28a858d0dd6 0xc6c3ab88610f4e 0x2f4c0d98897074e 0x305c4738ab311ea) (w 0x242c36981c11686 0x71400188df006e 0x305e235854a97a7 0x23d42928bd30cd2)) (q (w 0x2f4e11c88f11566 0x6aa60fc6130db9 0x1d5c40a831f1b36 0x7040e2884f108e) (w 0x237c01b890b0da6 0x2f4c4838b430006 0x2d0e11c88f10a4a 0x1b4c47c86190db9))) (q (q (w 0x2f4c483800311be 0x12225e9c0371216 0x115c334850108d6 0x2acc47a8b4317a6) (w 0x2e62334c23911e2 0x6fc3bb4b43973a 0x206448789070356 0x23d43d6872f0e6e)) (q (w 0x7040e28ab3063e 0x19a4369823911e2 0xc46f80371216 0x23e431a83e48357) (w 0x353c2e0890f120e 0x156c47a872f0e6e 0x149401b890b0cd2 0x6fe44b823911e2)))) (q (q (q (w 0x237c0d580df01ce 0x37c0df41ab8006 0x2a3418d831f074e 0x1b4c0e081c50f6a) (w 0xc46f80371216 0xcfc51f88b8837f 0x1cbc48781bf1926 0x149433481c50386)) (q (w 0x238c5e8823911e2 0x138406641ab8356 0x23c4292854d0a9e 0x373448740cd8472) (w 0xdc48587a7000a 0x2c8c2c3890e800b 0x47445c83df0312 0x27ac0668add11c6))) (q (q (w 0x70c0738897000a 0x239c11c88f1038a 0x1600188df0356 0xf7c0c48b231695) (w 0x8e4478811d1172 0x3342e1854c819b 0x19a455988f50a4a 0x1e9c4f58add11c6)) (q (w 0x7140e086d3063e 0x242c00188df0386 0x1411c88f1006e 0x1e9a002c1ab11ce) (w 0x33411241ab8eb2 0x180c47380570cda 0x1cdc2ea8dc514a6 0x241c47c84711472)))))) (q (q (q (q (q (w 0x185c30f861d11fa 0xdc485823911e2 0x33600288db0cd2 0x1fd40d88517064d) (w 0x47c08b8875112e 0xcfc471806d01ce 0x2cf411c88f101fa 0x7143ab831f18c6)) (q (w 0x213c3cb823b0576 0x242c0e186d30dba 0x236c00188df006e 0x23f2002c1c1000a) (w 0x153c23185fb08e2 0x8e447881c70386 0x1b4c36e88451552 0xc46f80371216))) (q (q (w 0x23c429280cd000a 0x174a001cbd10472 0x131c28840058886 0x3361ae8c1c806f) (w 0x21620d4c6150351 0x5c02d41b18db2 0x6fe0c48ce280b7 0x361a0c6c18d0585)) (q (w 0xd645fb41c18dae 0x7160cd8ae28387 0x21420a9c18f02a5 0xb2c05c41c78db2) (w 0x16cc25285b68173 0xb0e30887188473 0x280a1f2c6d31301 0x18744db44438dae)))) (q (q (q (w 0x1f444845118c2e 0x1d44c945b39256 0x3445d545b79256 0x174e0f28c708b83) (w 0x17440ec86d90bc1 0xc0728c408cd3 0x1c6600c876081cb 0xdcc0658c6715e5)) (q (w 0x8ec18f831b0532 0x1e5c3ab8b07067e 0xc10382ff167a 0x8ec13b831a8eb3) (w 0xbfc3cb87570eb2 0x298c11d4759840e 0x81c308829d0546 0x32c3a5429d8586))) (q (q (w 0x178419f802718ce 0x2a3440a89eb063e 0xbfc36c878f0f1a 0x7642e883350222) (w 0x9e00182070c22 0xbfc3ab8a3d0eb1 0x113a3acc3350222 0x17842ef8023096e)) (q (w 0x9c11e8759103a 0x184436c87a10fb2 0xbfc14e85d1040e 0xc161862503b2) (w 0x1bd429086be8ec3 0x1fa43e9844e8d7f 0x1f6a37ac4b7089f 0x9e43b086f50d7e))))) (q (q (q (q (w 0x20742f085df096e 0xcd408886d90eb2 0x8ec1618625198a 0x18442fd823d0092) (w 0x1afe00185d1040e 0x8f237ac1df063d 0x1b82033c20900ce 0xbb4354475986c6)) (q (w 0x175c36647778c96 0x1f6e2ab89648fb3 0x1b6418f8d650bc1 0xdcc1ba833a8feb) (w 0x214658285f88677 0x320a42cc2ad18c9 0x3e425848759376 0x29fc3658a0c8963))) (q (q (w 0x22e66868d28912f 0x212a46dc2ff15b5 0x223400a800f0032 0x71e40a81c691bf) (w 0xf6417f8ce70815 0x239e05a85be91c7 0x23c602a80590aa1 0x2ea247aca1b0db9)) (q (w 0x165c38d48f988e2 0x166c53848fd8de2 0x102a483c0030b2e 0x25a485c8610fa2) (w 0xc5cd40978006 0x26060018bf2921f 0x2eea501c0031781 0xc4754a1b8006)))) (q (q (q (w 0x11e001804691d7 0x1a3a0c0030e81 0xc3a640078006 0x1d1e00187468e9b) (w 0x1e823a5c0030e95 0xc04d47a18006 0x1e8e00187a28137 0x1d123cec0030f39)) (q (w 0xc3cc47458006 0x97e001825e8f33 0x327251ec00314e1 0xc16b4a3f8006) (w 0xeb600183ac85af 0x55a531c00318a9 0xc67541578006 0x29fe0018d4094e3))) (q (q (w 0x3682001c0031149 0x155c48e48a587be 0x2b6e07787fe9567 0xe6449685871135) (w 0x1f244528ae38736 0x2c161cd8ad895e7 0x24842c386d9125a 0x37c0738d4f1136)) (q (w 0x24742928af313de 0x1de418e4b238aae 0x22943e389ff155e 0x16541ef8b2315c6) (w 0x123a3bccaf3151a 0x63c5924ae388b2 0x165438f86ab155e 0x2e344ee4af387be))))))) (q (q (q (q (q (q (w 0x16544f280e70ab6 0x333a591caf307be 0x26725a5c54f09c2 0x353a5c6c99b1ac2) (w 0x115c4cd4b9b9b7e 0x161c61d889e9757 0x2eec61d895e9777 0x1dcc12f81d30ef2)) (q (w 0x5ac0b6813f054a 0x38c073812b1ad6 0x18940c7859507be 0xa963a587a084bf) (w 0x1f1c3be89eb04bd 0x2794390818f081a 0x165438f86f305be 0x2dcc5918af307be))) (q (q (w 0x1c7c3558aaf031e 0x182212fc3df0b2a 0xb7e64384710696 0x1dce4cd81d91239) (w 0x21ba16fc2df0dc9 0xf7c12f8779995a 0xa04351425f831e 0x1834328477d851a)) (q (w 0x1d6a579c5d10cba 0x1e1a037c06f0e82 0x83a3a0c1e30e96 0x2102107c79d0f16) (w 0x26bc00c800f002a 0x1e1e35d85f88eb7 0x2c8e59e8aa9067e 0x199c1f38af1160d)))) (q (q (q (w 0x45c2a64bbb8416 0x76418f4bc18a5a 0xb425d848a97a3 0x9525e9c451097e) (w 0x2d025f9c25b005e 0x943a04b418396 0x1a2a012c31b063a 0x27fc330871b099a)) (q (w 0x1d064268835108a 0x181a5fbc35b1675 0x122a60ec21d08fa 0x1e444344c41805a) (w 0x1854103871d0476 0xcf262ac6eb0cba 0x1b82631c2ff021a 0x249a370c41f0832))) (q (q (w 0x1874641c9cf05e2 0x145434f4c938c32 0x1c5a64ec62b0c5a 0x364a656c62b0c62) (w 0x321a662c62f0c56 0x213c59e833d01fa 0x338e36982ff0dba 0x129c1fa85b5198d)) (q (w 0x338c4ac4ce78956 0xf342aa8ca119ce 0x129c3ad86e113a6 0x331a671c4ab0942) (w 0x1b7442289ff1a92 0x22c2673c6d3079a 0x15f44f78705074e 0x234c3758c3710ce))))) (q (q (q (q (w 0x33ae4d083cd07ea 0x1b744278b3d18c5 0x339c4d08ceb12b2 0x274c67186d3079a) (w 0x104c65689d70dc2 0x33144dd4ce3883e 0x274c6718c9319cf 0x18430146e18dc2)) (q (w 0x14dc63f8c938c0a 0xccc19686cb061a 0x324a671c62f0c5a 0x2682649c62f0c5a) (w 0x324c3e24ceb8ab2 0x104c67180f101f2 0x1b8637089410832 0x320a671c207160d))) (q (q (w 0x2d62641c6130c2e 0x1bac4fb4b59840e 0x1d6a68bc9ff1a1b 0x107c6564d2d8ab6) (w 0x197426244138826 0x273c6628875098b 0x320c2ad89af193a 0xf3415d841313ae)) (q (w 0x12ac37089c5083e 0x274a209c4a1094e 0x106420f84130dce 0x25041de87168827) (w 0x18c436786d313ae 0x36d412044198c56 0x81c1a78958883f 0x115c2f646e183fe)))) (q (q (q (w 0x28f243ac62f0c56 0x81c11f4c9d8c7a 0x12442318d309a83 0xbd428b89cf1a8b) (w 0x249c031806d111a 0xc243704d4999ce 0x1b846a089588dc3 0x90411f81d91282)) (q (w 0x36946a44d578c22 0x249c67386d10c22 0x35246da8d569a93 0x104c15d855b135e) (w 0x339c36889270c22 0x7641ac89409aaf 0x1e5c6a0824112b2 0xaec6a486dd109e))) (q (q (w 0x339c36889270c22 0x128425384ab1a5a 0xe4c3d04d499aae 0x177c013829d04fe) (w 0x2a3440a8aa90636 0x76411d878f0f1a 0x81c17f89d70db2 0xd9c4ac8cad1282)) (q (w 0xaec21583610842 0x339c30885d10c42 0x9fc3b04027924e 0xbfc671831b07c2) (w 0x1e3455489eb151a 0x7643c788150bbe 0x32b214ec6110ba2 0x33dc4e744218e52)))))) (q (q (q (q (q (w 0xe2421089d70c6a 0xd3c68c83508843 0x108418d82fd195b 0x20542ef829d12b2) (w 0x104c136878f151a 0x9c30885d10be2 0x249c0ec8d4913a6 0x16545be442199ce)) (q (w 0x1cd44eb875b0c6a 0xbd437189cf0e52 0x474469806d111a 0x7fc103895906aa) (w 0x76421082410476 0x339c30884130576 0x129c2558ca1124e 0x35244e980270942))) (q (q (w 0x81c37089588843 0x273c5e189d68dc3 0x1b8437187330e52 0x250436c84208dc3) (w 0x249c20982bb0dc2 0x35244e9802719ce 0x10866a489d28827 0x1d6c31a859116f9)) (q (w 0x12843998735139e 0x1b8c4eb84ab094e 0xaec6a489d31872 0x339c49384130c22) (w 0x1b8614e823a8827 0x9e20980270841 0x13bc6a28ae71375 0x213455488351456)))) (q (q (q (w 0x18bc32e86dd108a 0x25044e98c830da6 0x92c1b2825106d6 0x9c17889cf0576) (w 0x108607388b08827 0x1d5c4ff8a670639 0x39c36e884f108a 0x2ecc1e189411162)) (q (w 0x18c420c87170712 0x34664eb862b04da 0x3464397c72f1a59 0x197425084ab094e) (w 0xbc44e78c8313ae 0x129c3974d19804e 0x1d1a397c4a10956 0x17e42fb87e900a2))) (q (q (w 0x21c041856309ea 0x55451586bb0606 0x2aa441a831d02b2 0x211442687570ef6) (w 0x39c0c886dd109e 0x2ecc1e189411162 0x9b431887170712 0x275c4c3862b0c42)) (q (w 0xaec68c872f0832 0x12ac25382ef11be 0x320c4eb865d0942 0x106601382f1139e) (w 0x1b9a27ac57b135d 0x10644e987290826 0x18d4673441993ae 0x158e42688351796))))) (q (q (q (q (w 0x18bc31885250d99 0x158c36e472f8612 0x1fa63068ce68ac7 0x273c15d86cf0ac5) (w 0x237e37289d28ac7 0x104c20c87e90ac6 0x9e01382f1139e 0x1cd4209cd0f0eb5)) (q (w 0x12ac25384a10c5a 0x31e465044198c5e 0x10644e985638ab2 0x12ac25384a10c5a) (w 0x18b42b144198c5e 0x18bc25584a70942 0x129e36f89d28943 0x9c4e284190942))) (q (q (w 0x15ec58a89d6804f 0x275c2c388b08833 0x17a46a585e68957 0x18bc31582670ac7) (w 0x24d607e89348fd3 0x28ae4f286cf11e9 0x1b92250c4a113a5 0x18bc3168605048e)) (q (w 0x146c34f4bb38942 0xbe468789af0e62 0x99c2508bb305ee 0x18bc315826d0c5a) (w 0x43411944a1804e 0x21da119c5910342 0xaec2d488d30312 0x275a43bc02712de)))) (q (q (q (w 0x29142f44bb38736 0x18ac138826d1376 0x18b45534a458c5e 0x6242074aa78c5e) (w 0xe6c2554c8387be 0xf644ac44ab8732 0x9ec13f85de9a33 0x9c1ec896e84f7)) (q (w 0x67403e888c84ff 0x1f14186832a9a8b 0x214c03a807b0712 0xaec128824d1a8a) (w 0x12c26a2c02712de 0x1494247853708e6 0xe245fb8d189a93 0x25bc15d8853081e))) (q (q (w 0x1b7442787d1004e 0x22c62be88b09a33 0x17840e88d190326 0x211c40a8d49089a) (w 0x156c4d089af0dba 0x9c4b789050ab2 0x27143078d450ba2 0x291652286d10942)) (q (w 0x2e4a68cc60f19cd 0x6244d788d310ee 0x102c13f89590ab6 0x1b74429884f0fa2) (w 0xaec29284ab1a32 0x250436984a1138a 0x33ac013896f148a 0x21de51b840a84ff)))))))) (q (q (q (q (q (q (q (w 0x274a262c60d0989 0x2f7251bc27f1b02 0x103c54b87cd0b7a 0x1b7c39389af0342) (w 0x12844e2865d0576 0x18344eb802712de 0x12844e282bb098a 0xc722dec27f13a6)) (q (w 0xcf409584ff1766 0x2916013896f05fe 0x29145c9cc3b12b1 0x1f1c3e489eb151a) (w 0xbcc446819d081e 0x25bc15d85bd139e 0x1b64013827f13a6 0x2e4a179ca371282))) (q (q (w 0x92c37245bd87b2 0x16f417989bb0bd2 0x18bc315827f13a6 0x2682125c02712de) (w 0x26bc11982f38a4a 0xc9436f86cd0e62 0x18c42f487e90dca 0xbe415d862f0c56)) (q (w 0x9c4b7826d04ce 0x26bc11985da911b 0xaec1b686df0e62 0xcd4136826705f2) (w 0x8ce493802712de 0x81c0ec86d90dc1 0x223411946e18c22 0xc0c02342338dca)))) (q (q (q (w 0x321411d888d8602 0x190454687910636 0x104459687c90f96 0xe6c36b861103b2) (w 0x275c4dd81a10dd6 0x1cc439287e9135e 0x25bc15d89870c42 0xbe449384a1138a)) (q (w 0x2504136802704ce 0x1b941ae86df0c43 0x8ce125823312b2 0x2cf41038c5d15b9) (w 0x1e464228aa9109e 0x134c234874d0fc5 0x11401083070a8a 0x1e4411d83410e3a))) (q (q (w 0xf645258d4115ba 0x1e5c59e86eb040e 0x1b7442289ff109e 0x1112010c6170d9e) (w 0x122463b8bad196e 0x16a41ff8356808b 0x9b408b8bc10622 0x11643e2427184e2)) (q (w 0x9c43e28b0d08e6 0x2564482804508e6 0x1a7c39589d70042 0x18b431582f70a36) (w 0x26bc136826705f2 0x92c493823313a6 0x9c4b784a1138a 0x274c67589870576))))) (q (q (q (q (w 0x15544d040218466 0x116010823313a6 0xd5c1aa830906e1 0x9c63688ce684cf) (w 0xf644ac811d04cd 0x234c0d0840f079a 0x1b7442787d115da 0x185c15d804504e2)) (q (w 0x12844e2824b124e 0x9c4b7823313a6 0x1b4436e40218042 0x7843c2879c804f) (w 0x8a46558226808b 0x15644d0852504fe 0x8ce01084a104da 0x8a411380611a4d))) (q (q (w 0x9c60308d8c84cf 0x188213fc23311bd 0x8cc4e9827f06ba 0x84136824b044e) (w 0x8cc25340218942 0x207c60640218042 0x324c11242279622 0x2aac3b042338c0a)) (q (w 0x8ca125c1d91a52 0x8ce317826d0c5a 0x1e541d283930495 0x26ec125c6d70c6a) (w 0x249c11989c50fd2 0x25641b3836b1282 0x9fe5628c6284db 0x9b217bc557135d)))) (q (q (q (w 0x275c39989cf06c2 0x9b637286df0e52 0xbde36f872705ed 0xc9449388750bb5) (w 0x1b3439389af06d2 0x18c417b89a10a4a 0xc1e36f86e50c5e 0xf642c384211649)) (q (w 0xdc625582fd12b2 0x1f1454c845918d1 0xdc41b18b37124e 0x331462389bb0db2) (w 0x1b340d08725139e 0x18c417b89a10a4a 0x97c46986e50c5e 0x2504136896f0956))) (q (q (w 0x1b7c39389af060e 0xc1e10388da85ef 0xc7419e80cb0049 0x26410682ff19c6) (w 0x1b5c1cd8b170ff2 0x21bc3ab8b3d0dd6 0xf64686886713de 0x25640ff8b16804b)) (q (w 0x18bc3168aa70c0a 0xda42bf89268197 0x2d844ac420d8dca 0x1ebc40585be86e3) (w 0x2ddc0ec858d0636 0xdc41b1811d124e 0x268429286cd05fa 0xe6c12f88d30aae)))))) (q (q (q (q (q (w 0x176436a820d1282 0x6844eb86e50c62 0x1a8c277862f12de 0x1b7c17b85bb0e7a) (w 0x18ac316802104da 0x1b342ab82f2841b 0x18bc3728631064a 0xbce10689bb10ea)) (q (w 0x25642de82ff16e5 0x1fa436b839b06c6 0x21d40e882f31282 0x25bc0d0820d1376) (w 0x1b9417b89d704da 0x271416784c4841b 0x2564119892707b2 0x9b44b7835d06d2))) (q (q (w 0x273c37282f713ae 0x1b7c10689af0e62 0xdc601289c485e7 0xd8c59e89590196) (w 0x1e5404c892710c2 0x261c17989410736 0x1bac372826d12de 0x1cc44e782f713ae)) (q (w 0x32e36f820d135e 0xf644e282cf18a9 0xda44ac8233124e 0x275c136896f06ba) (w 0x1cc44e786e505ee 0x74436f820d135e 0x8ce06589bb10ea 0x9144ac860506e1)))) (q (q (q (w 0x8cc4a087e906c6 0x273c06589bb10ea 0x1b9410689af0e62 0x9b44b782f713ae) (w 0x261c317862d0dbe 0x2aa440b8ca68197 0x174442a885b10ba 0x1a3420289f6841b)) (q (w 0x27bc417886b0132 0x18d44108aa9104a 0x8c2119c6eb0cba 0xc6a136c1d90c6a) (w 0x21b2179c1d90db2 0x2bbc68642f787b2 0xffe485809886e3 0x10166868a950815))) (q (q (w 0x1b5c2e881d91b61 0x12862ad89ae8843 0x1e72253c0cb13a6 0x145425344ab82ae) (w 0x18ac31684a78d4a 0xc6a269c9cf0042 0x199438d45458602 0x1cdc25045558b26)) (q (w 0x32c4e9896f09a6 0x145439d44d3939e 0x84315862d0d46 0x16f606586ff0806) (w 0x14a4188811316d9 0x134c2de89ce8bb3 0x84315862d094e 0x1cac25044d3939e))))) (q (q (q (q (w 0x275c06589d3139e 0x18ac31684a709a6 0x3242250c9cf0042 0x198434744a787a6) (w 0x18d420c44cd899a 0x211c4f78cc51376 0x274c49386cf06fe 0x26bc2bd89d70196)) (q (w 0x32c4e9855b0942 0x102e167840a8833 0x2712269c6ed0e01 0x188630985bd954e) (w 0x18ae065855913a5 0x1284065862113a5 0x13d44eb46218832 0x1d8613b8a3c89eb))) (q (q (w 0x16f23c8c6eb1731 0x1b7442289ff1732 0x13d436784190dd6 0x188406589d30942) (w 0x188647a87908b7b 0x16a466389c50c26 0x1b3c4d783e911a6 0x18ac4d084a109ea)) (q (w 0x32c4e985bd12b2 0xcf417e86cc8b7b 0x18c42928b7701fa 0x31e44e246318c5e) (w 0x274c317862d0c26 0x26842de8a2b0196 0x32c4e984f50c56 0x9e434545bd8942)))) (q (q (q (w 0x156c4e9462b8d1e 0x156c2de462d8196 0x2eda2dec0cb13a6 0x1864673462f8342) (w 0x274c2ad84f48d17 0x18ec38044f58196 0x274a3e2c84713de 0x18c23f1c0cb19d6)) (q (w 0x1634397895907b2 0x26467347e98b7a 0x234c0d7842f0712 0x128401083cd07d2) (w 0x211c4f784f50dd6 0x2564318841906ca 0x2cf43f4896f0e5e 0x16f42c686dd109e))) (q (q (w 0x32c4e984f50d9e 0x1c12010c7e3135e 0x32c4e984f50d9e 0x10641d388b08833) (w 0x1bac36e884713de 0x32c4e984f50d9e 0x860108941135e 0x10661ee83d30f41)) (q (w 0x1284345862d0041 0x27da010c0cb13a6 0x7fc2fe40cb979a 0x13d60ff83408943) (w 0x2e642dec6b30bf1 0xa8c2fc462d8cba 0x13cc51e429f853e 0x1904381418d831a))))))) (q (q (q (q (q (q (w 0x90414b82108547 0x1b41204211847a 0x1a2e167823e8c63 0xc62397c3d90e39) (w 0xc623f1c1d90732 0xa8a3f4c39703ba 0x8bc60642a3873e 0x207e28a84888ff3)) (q (w 0x9ca436c2230c0d 0xd4c1f783f30396 0x320243ac02106a2 0x2c544ea48b1803e) (w 0xe5c18c48d38c46 0x1bcc5fe48db83a6 0x24161f08c7491bf 0x76417f81d313e5))) (q (q (w 0xb24160879c9217 0x250632285ee924f 0x1e722a2c3930a89 0x259a1e8c3d107b6) (w 0xa2a1edc72b0e5a 0x11c2fc4035806a 0x7340e5834e808f 0x74c1d183188517)) (q (w 0x256610385fc8e57 0x179a4b7c4e30d3d 0x43c55649878d82 0x9ce0108272821f) (w 0xfc2051c0210145 0x841da43f18042 0x26860108af4876b 0xec24d7c021168d)))) (q (q (q (w 0x840a343b18042 0x26ee0108b26828f 0x70a4e2c021179d 0x8454541c38042) (w 0x274e0108c1a939f 0xeda4ebc0211845 0x8458443b78042 0x3e010800e93e7)) (q (w 0x5205bc021016d 0x8400c40158042 0xf1601083c48033 0x33ca51bc02119a9) (w 0x845584a458042 0x2a9e0108c989517 0x297a220c0210881 0x842ee4a5f8042))) (q (q (w 0x2ab60108d5e8bbb 0x2d0238cc0210e31 0x17544d040218042 0x2b1639b81c29563) (w 0xd52576c00f1085 0x1d141d54af58232 0x3c00c883c8757 0x2c5e00c88109613)) (q (w 0x2bb600c801515d9 0x2c9e0f486490bd1 0x2d0600780190ffd 0x10e421983ef14bd) (w 0x275c52f8acc8867 0x177a219c4330766 0xe6c3854a5f8ba2 0x2b3635b831a8e17))))) (q (q (q (q (w 0x2c5e0078015162d 0x2d1e1c583970f41 0x1c125b6c3a11135 0x6744384acd959a) (w 0x7340e4832e90e3 0x2e4e2e885e096e7 0x9ca2f2c6350bc9 0x6bc4604bb3828a)) (q (w 0xfec1fc8272976f 0x6400a801a979f 0x14543534bdd801e 0xe5c0ee831a97fb) (w 0x2d0600a8b409837 0x9ca584c0151611 0x28cc41f4c2387de 0x2ede5db89509467))) (q (q (w 0x31561788d3d17f9 0x308a62ec3cd02f1 0x4644204c2387e6 0x112c5194c698226) (w 0x198e331871c9467 0x2cce5e78b3304e5 0x9524c3c645130d 0x273a63acbf303fa)) (q (w 0x28dc21a4c7787f2 0x4640898992886b 0x32165dc86049903 0x27ca00dc1130035) (w 0x324e1848b4f10ea 0x2de264cccef135d 0x3262653c32d076e 0x34fc49e4c998612)))) (q (q (q (w 0x2d5a662cb990e36 0x283c04c4cd583d2 0x339e3368604941f 0x1a92675c5ab11fd) (w 0x19745e64cef8cde 0x2fbc5ab8272979b 0x97415383b71a6a 0x2d145ba4b5784b2)) (q (w 0x17a42608656968b 0x33ce68b885497df 0x2d5a68bc0610455 0xcf254fc1ed153e) (w 0x9d43464b578f6a 0xc141598c909a33 0x82c2fc42b38de6 0x18ec64e46f38cbe))) (q (q (w 0x191c22985ee993b 0x9cc0108ce69a6b 0x124c26c847e8043 0x116c2f74ce7891e) (w 0x1b1c4d04d3f83de 0x35166928c0c9a83 0xf426a4c1d11a51 0x143435443d18e8e)) (q (w 0x68c169840e9a97 0x357e05380c49aaf 0x83a6b5c3df1509 0x361e1e983dd0596) (w 0x242a6c6caa90d7d 0x13ac1fe490b83ae 0x36326c8c67109ce 0x177c40e88130f2e)))))) (q (q (q (q (q (w 0x363617f85d103b2 0x844120878b124d 0xd3c3a48cac8423 0x1e2e39588ea8e93) (w 0x23ae1b38361125d 0x181a6cdc66b0d4d 0x10ec38c4da180ba 0x179c37b8a3708a6)) (q (w 0x18744d4443b8bd2 0x2fe46824719923e 0x76c360843a97f3 0x26a221dc64517c6) (w 0x1722682c9b10c32 0x18b26d2c45b03de 0x27fc3164da790de 0x21c4c0462d9552))) (q (q (w 0xab45de498182b2 0x36ae64286069b53 0x1ac43568c13067d 0x174e2e98c229827) (w 0x31d61af821318e9 0x193a0edc1db146d 0x140c6cd464f88a6 0xb8e1718b969b37)) (q (w 0x1a825cbc66b1a8d 0x184452f46a1854e 0x351e337869e94bf 0x2aba350c2b10d41) (w 0x2b842068dad952a 0x64c4544db187b2 0x36d600481f89b67 0x1b0437c8c9f04e5)))) (q (q (q (w 0x27a64f48d289b77 0x36f66718aef1509 0x2a626dfc1d30635 0x36b45924dc18326) (w 0xf6443b831c9b5b 0x1844334487785fe 0x2c563678b148cd3 0x367a695c7311a55)) (q (w 0x1b5c6c44d9f8da6 0xdfe367837e9b13 0x2f2a37ac6d90de9 0x18341194dc58c26) (w 0xe1636b83848467 0x306a210c60d0841 0xd9464c4c1b8db2 0x179636a85e49933))) (q (q (w 0x1c2a678c6d719e1 0x1b545ba470b8dae 0x10ce1af843296eb 0x27ca64ec6231939) (w 0x184411349f396e6 0x329e5b98ca6844f 0xaca6c6c6111b19 0x18344f442b387c2)) (q (w 0x1afe0ec86be93d3 0x26a106c6150419 0x1b6414e409b8302 0x363636c8d8c853b) (w 0x25626e3c7270dbd 0x1aec59f4dc9904a 0x1974542865110de 0x140c33786a68ca3))))) (q (q (q (q (w 0x372629e8dc8967f 0x372e55487930d7d 0x2cca2d2c5a519d5 0xc7a599cbcf1802) (w 0x36b42064c0183ae 0x81c3de81a899d7 0x36b62e889c88f7b 0x248a6e6c5bd13ed)) (q (w 0x144628889210c1e 0x373e48f86171355 0x374648f861f1361 0x375649d860f1279) (w 0x112a528ca511355 0x375e00a8019001e 0x37664a186131279 0x1fa418c81df0005))) (q (q (w 0x2a340e34ddb8db2 0x27646e389b0838f 0x1c7c33189069bbb 0x18dc35b8301080e) (w 0x27fc46d831f0632 0x1e3c3c68a8d038e 0x371c4d441c78482 0x15ec4d94637937e)) (q (w 0x22a26efc4ff11b7 0x378e1cc8de18b0e 0x4d40e34de59532 0x1c9c4d6897b1bca) (w 0xb3c36c81d90c36 0x377c6ee86370dbe 0x71e2ab88db0aae 0x18de4958dc7123d)))) (q (q (q (w 0x25146eecdc71271 0x71e2ab8637038e 0x115c36f87110bcd 0x71e0e386378baa) (w 0x71c6efc55711b5 0x15cc2c18b40838f 0x379e1b086e29bcb 0x155c6f4ca170dbd)) (q (w 0x71e6ef81c70dfe 0xd4a664c6b71991 0x5e26f5c1cd0396 0x71a6f6c5ab014e) (w 0x160c47f41c78ab2 0xaa41394def8ae6 0x155c61d89b28553 0x155c4a841c7838e))) (q (q (w 0x4da0e3c1c71be3 0x15ec0e34df38a7e 0x37d62ab89b2838f 0x2f726fbc36b1871) (w 0x37e62c385730b06 0x37ee1ee84071bb5 0xe361c6839d0f41 0xc720e3c559038d)) (q (w 0x145c249439d8602 0x37fe07788429bfb 0x32ba642cc85173d 0x15646ef4caf967a) (w 0x380e0c98de09c03 0x1bfc36f8a170e4e 0x38146f1827e9c0b 0x1b7c50b872707b2))))))))) (q (q (q (q (q (q (q (q (w 0x155c0e38e010dfe 0x371c2ab8938838f 0x15640e3894504ff 0x2f4636c8bd0838f) (w 0x12b400a80190889 0x251222ec46108ba 0x371c6f044618ab2 0x71c0738e010aae)) (q (w 0x10341e98a3e838f 0x71c13f4a3f8822 0x160c57641c79c02 0x11d4436427f8ae6) (w 0xf9c1008b069c03 0xb3c16988789c0b 0x21e4608892890f3 0x382605080be9c0f))) (q (q (w 0x12e625c84dd0029 0x353a64dc7a31935 0x25fe322845712fe 0xae2075c0eb0de9) (w 0xd9421846f58696 0x7941954e0b85e2 0x9942004e0d86ca 0xe6444f440184c2)) (q (w 0x22c45e84e0f9292 0x297c40e87970eae 0x1b6430881d91b1a 0x24aa458c20705fe) (w 0x139c3524d8d8ab2 0x275c51b8cee9c23 0x15c24843b38766 0x385628184909c27)))) (q (q (q (w 0x385e2b985830eb5 0xcaa6cfc0e71b3d 0x7240e683bd06ca 0x386e06880fa9c33) (w 0x11225bfcb7f18c5 0x20546a44c63895a 0xaf615e840e9a93 0xaf270ec63314bd)) (q (w 0x11443ad42bd87ba 0x254463483569c3f 0xbe2710c3cd07b2 0x88c1a742f98506) (w 0x18b6103862c9c47 0x123a66bccd711c1 0x14145a04e2588de 0x1b1c2f64e278a1e))) (q (q (w 0x23f632e88fc8bdb 0x357a3e0c5050f81 0x115c2464d5f8a0a 0x1ae42a185f69c53) (w 0x174c3968e0a8a87 0x3c22445d3877a 0x7240e78ae69c17 0x396072838c9c57)) (q (w 0xe3624980590911 0x3a716c11906ad 0x1d2a717c5030a1a 0x93c249474b81d2) (w 0x18c616886309c63 0x182c27584e702ed 0xcf40a781ff079a 0x1b24186830b067e))))) (q (q (q (q (w 0x1414245414f85fa 0xe1e1f7838689d7 0x25ca716c2231c59 0x1e92719c7250e5a) (w 0x245271ac2d50e8a 0x21945214e3787b2 0x290e1cd8b2090cb 0x3022424c8490db9)) (q (w 0x643fe4e3981f2 0x152a71dc015001e 0x2a5438e4e3d8a4a 0x267c2358e3c9c7f) (w 0x390e3358c269c83 0x24fa722c11d16ed 0x391e1c48b4d0736 0x149448184591489))) (q (q (w 0x2ddc71e8d7d0ffa 0x255c4cf8bc10a4a 0x90c2184e419c82 0x38ee2c18e3a8487) (w 0x290e0c483df1485 0xc2453a8a730ff9 0xe84723893f115e 0xd8c4528cf10712)) (q (w 0x219c49287d113de 0x2a5c39082cf10de 0x27344b6818907be 0x18a431187310e6a) (w 0x38ec4ea86df0c4a 0x219c4f788d294e7 0x29cc4e886cf1476 0x23443128e3b13aa)))) (q (q (q (w 0x16342d485a70b46 0x23464ab899f1c82 0x234e08b811f0ff9 0x26b443f855b13a1) (w 0x23442ad89ac94e7 0x38ee1b086e494eb 0x316a720c1a112da 0x18440ec8a191556)) (q (w 0x29a2555c6250db2 0x36e262dc2cf0c2a 0x2cb4166888b00f2 0x1b7c4e6872513aa) (w 0x2aac4dc845b18b6 0xd8c1b0892512da 0x189431486230dca 0x270c2318e410c4e))) (q (q (w 0x8d454b488b88e2 0xd841e6892512da 0x7fc1a9835706c6 0x21a441185ff0bee) (w 0xc445e0858d18e6 0x270c44588d30ffa 0x1894231847108e6 0x31ca11ace410c4e)) (q (w 0x188c2a5858d12f2 0x149436b82350c52 0x222e26d8c408c4f 0x11642b9800f0a6e) (w 0x32ac2a587fd0b06 0x2eb431389d50a4a 0x24fc53a89d1046a 0x267c46889ad14e6)))))) (q (q (q (q (q (w 0xd8467b423592ae 0x12a45e0847e8c4f 0x16401684a50aca 0x353c24484930b16) (w 0x17bc0e786c70d36 0x115c6b08ae71a6a 0x179c323858a8ffb 0x115c6a786c70a4e)) (q (w 0x143433c877c91a3 0x2c2469c2610936 0x19e43be8519037a 0x234c2c584a50aca) (w 0x344411483571452 0x34406982610c92 0x3ec0fc80110622 0x1b941b687fd0072))) (q (q (w 0x11fa058c8d108ae 0x15942b48b771a5e 0x34406a858b094a 0x1ec02c84470a52) (w 0x1a6c32384890926 0x38ac39888d108ae 0x11fc2b2854c8ffb 0x124c26c850d0032)) (q (w 0x93c00880d1091e 0x1b1c0f686e501f6 0x34fc68885e70bde 0x1cc446884570ffa) (w 0x1b9419480b08ffb 0x234422b87330bde 0x33c2058c7fd0e62 0x1cc44ed47fd8c66)))) (q (q (q (w 0x1a0467848d1936a 0x1d5c4ff88610e3a 0xbfc18e88770f4e 0x344243bc6eb0dae) (w 0x173c2f4497988ae 0x209411d85f903a2 0x186c34649b98f26 0x82c6a249c38c6a)) (q (w 0x1841124a2987ce 0x28da539c6050c06 0x30cc4e289d3075e 0x27161a58604875f) (w 0x274e0e681cf0d99 0x21ce0ce818910e5 0x275a53ac81518dd 0x2a4e1af84151526))) (q (q (w 0x305a555c4e30d49 0x1fb42244c178b4e 0x11ac60b8cbb1782 0x198a619c5a70a02) (w 0x2a9c40f466387d6 0x640078ce5088a 0x16a40904c41802a 0x25741b58a2e98b7)) (q (w 0x240904a2f922a 0x47c08b844498e7 0x33de1d38d9e9977 0x3842068a5b1aa9) (w 0xe3c4834a5b87b2 0x6d40624d45873e 0x208c3fc85de9b3f 0x2df44338869102a))))) (q (q (q (q (w 0x1b542e887910cba 0xe946df47f98c6a 0x36fe36584be9b73 0xf2a0a4c1490795) (w 0x3720aec15d06f6 0x3762968311022e 0xdee22384490a95 0xffe1ec86eb07fd)) (q (w 0x97a26fc4f709bd 0xe9c3ca4e418732 0x39261cd825e9c8f 0x1012725c30f146d) (w 0x3440914e4d859e 0x393e0ce8a228247 0x17ba728c58d1475 0xc740e886b70ffa))) (q (q (w 0x2dfa3fec39b0632 0x176c48e4b7f85fe 0x72c0e786069ca7 0x395e47984711cab) (w 0x1c7272cc559126d 0x396e36786eb11ea 0x168272ecaa315b1 0x11ac66e48019002)) (q (w 0x3376009800d002e 0x397e2d685af0959 0x1fe2730ca270381 0xef466b4e638c22) (w 0x7245c14e6591c2 0x2e0e2f48657039e 0xf7c41e8c891175 0x340e6801707b2)))) (q (q (q (w 0x22ee1e681cb0026 0x73c0e482631705 0x399e1f08c909707 0x274a734c9fd1085) (w 0x155c41b8525188a 0x9bc009800d002e 0x39b62ad89929cd7 0xb3c737c65d02a5)) (q (w 0x180c40687ff107e 0x4842738be11876 0x1bdc72f84ad118e 0x33744e9854f0a96) (w 0x155c41b85830a4a 0x73c009800d002e 0x3400b8e6d1cd6 0x323c2fb4cdd8026))) (q (q (w 0x27bc58a4c8f8bf2 0x372c3d64e5f908e 0x1b7a6e5c2ff0f4e 0x1cd45104e6b8e7a) (w 0x39c639a86de9443 0xa92739ccdd11ee 0x3ea152c0e901c6 0xfa46de4e758afa)) (q (w 0x72c33d8daa9b7b 0x38f20e5c269039e 0x3dc1e542698b4e 0x7341318cd7065e) (w 0x726470826f0392 0xd743ff8bdb1079 0x72c41f81c906d2 0x3400b8e73101a))))))) (q (q (q (q (q (q (w 0x72618b89110026 0x19743758a0f0d19 0x32420e6c6350c1a 0xa2c10789ff079a) (w 0xb2c028885506c6 0x286404c883d052e 0x1bac01283bf039a 0x240c47682330cba)) (q (w 0xe6c0e5883f0c1a 0x39cc4068d3311ba 0x210c009800d002e 0x3400b89110392) (w 0x2e0c47d41c98026 0x23dc2bd867b0392 0x15644c941c999ba 0x5c00681c90397))) (q (q (w 0x305c25641c98026 0x337447b85790ae2 0x4c0e488370a4a 0x2f620e4c00d002e) (w 0x674208426393de 0xfa4362428b85a6 0x274c2b886fc852f 0xd5a1e5c26f0a4a)) (q (w 0xf2a476c11d07ea 0x47459943cb8af6 0x240e305883e91f7 0x197472d4a0f83fe) (w 0x7241bd4b338c26 0x16a40c488c69707 0x6843ad4b839706 0x127425184a91706)))) (q (q (q (w 0x1d640904b838392 0x1f424747598a9e 0xbfc1cd8d6c97b7 0x28ce51987fe9923) (w 0x12a42dd85b506f5 0x240a66bc1c90946 0xb3c54b865b0cba 0x1c9c3ac834b0ffe)) (q (w 0xf7c5c1844b19fa 0x152c2c6854f118e 0x1d660e484470892 0x2a5c41f865b0c05) (w 0x111c22582cf1576 0x30ec3ff49038392 0x16343ac88111206 0xf7c66b875b0a96))) (q (q (w 0x128c22384a9118e 0x2e0c0e48449093a 0x724224844718a6 0x2a1432d8a0e8eb3) (w 0x111c2258a9710c6 0x103c3e389ff0392 0x16341bd486387b2 0x72416788631207)) (q (w 0x283e3ac883d1706 0x212a66bc1c91205 0x335c43182d317b6 0x1d6441e8a0f0ffe) (w 0x2e0c0e48447088a 0x153c62d875a8eb3 0x12a4431c55b0a96 0x112424e84a3088e))))) (q (q (q (q (w 0x283e3ac89930392 0x2e0e408857b0eb5 0xcd45074bdb8ab6 0x187c3098a32941f) (w 0x231c40883df1456 0x1d6c2c6811d0af6 0x20f42ad854b0a9e 0x12a43ac8993141e)) (q (w 0x112424e84a3088e 0x1b3c5c147598392 0x19da507c6dd0ab6 0x28ce30386030562) (w 0x112c0e484470946 0xd9c5d14b838cf6 0x152c4ff8e5098b7 0x283c2bd88451022))) (q (q (w 0x111c62d8993141f 0x128c3ac83f70892 0x19740e4849d0952 0x2e0c41f87ff0c2a) (w 0x11242238a0e99af 0x72424e84a90946 0x170c71e4a0f8cba 0x2fda66ec1c9088e)) (q (w 0xc2464c834f0486 0x264c66e886306ca 0x111c66b83651746 0x128c3ac83f70892) (w 0xf340e4849d0952 0x12a424e84a31a5a 0x336447f42438392 0x128c3ac83f70486)))) (q (q (q (w 0x90e0e484a9093a 0x283a431c7d7191d 0x34b45c1883f0c26 0x72424e84a30952) (w 0x18b630a862c941f 0x23fc3ac8a5d07ed 0x127425484a3141e 0x20946d34bf78392)) (q (w 0xaaa64cc7b9167a 0x163464c42ab85fe 0x185410382ab06f6 0x111c41e8bf70ffe) (w 0x210c5c1883f0892 0x16d2121c1c90486 0x1124223837b18a6 0x1d641fb83611746))) (q (q (w 0x724254849d0946 0x283c47f82430557 0x724254849d0946 0x182c5618c388487) (w 0x20fc32d88110dd2 0x2a1439089e50e3e 0x72422484470896 0x1b941b38e688c17)) (q (w 0x3f4305886f167a 0xfdc22484470a9e 0xaac41e82430eb2 0x724254849d0946) (w 0x20fa155c1c91206 0x112c33d86131466 0x264c0e484a3088e 0x28ac5ed460b8556)))))) (q (q (q (q (q (w 0x127425484a30b1a 0x90c15589930c16 0x1124223854b0392 0x156465042438392) (w 0x128c254849d0486 0x397c36e42ab8392 0x1d662ab875a8c17 0x127425182431942)) (q (w 0x1472481c1c90952 0x283e244848f00fa 0x111429b8e751205 0x240e0e483170892) (w 0x293424485c7141d 0x128c22384450cf6 0x240c42181c9093a 0x12a41218ca10396))) (q (q (w 0x72e0e4849d0946 0x2aa40d48cdb107d 0xcd43758b7510aa 0x20140e587ff088e) (w 0x111424e86ff1342 0x201633d844b0392 0xd74184804b0d99 0x23fc4d08805107a)) (q (w 0x1114225867b0556 0x127425184a90892 0x72c48188430392 0x15ec3ac404b8dfe) (w 0x90c650804b1022 0x72424e84a30952 0x72e2d38d7c8097 0x2682121c18914a9)))) (q (q (q (w 0x1d6624482ab9632 0x12f40fc802f0919 0x12364d085e7051a 0x198626686611475) (w 0x3232402c0e3000d 0x3822481c5d1053e 0x27bc3834ac380e6 0x287c3b34b198f92)) (q (w 0xe840c987071707 0x27bc5b482f297b7 0x68c5114b69951a 0x2a344f78acc8347) (w 0xa041468a349447 0x81c5274a3584c2 0x353c22b8982949f 0x2fde2d6894a959b))) (q (q (w 0x217418d86b70131 0x34a440e88190eae 0x2fda646c6d70c6a 0xe429b4cd7822a) (w 0x117201ec525007a 0x33442a7856509c2 0x139c2a54cd18a4a 0x139c2a84cdd8c06)) (q (w 0x368466d4da789c6 0x16142ba800e9b43 0x2e9e23b8ba69c13 0x15e4728c571001d) (w 0x39a62e887f49cbf 0x59e06880d702cd 0x39ce07383a70631 0x1042386c5290e19))))) (q (q (q (q (w 0x39a273ac3a1032e 0x168c4a54e6983b2 0x1d5c4f787fc9cef 0x207a3fec84f108e) (w 0x1a6c2494e7988e2 0x64c0738b249cf7 0x1b5c1ec8e7d85fe 0x19346a54e7f8742)) (q (w 0x126c252858a8c9b 0x3a0603e887a9a97 0x153c02e824900fd 0x1b9430486c7126e) (w 0x196c4cb8d0f038e 0x2ec408a88be9d07 0x24bc49b85291472 0x1d461d81c71086))) (q (q (w 0x186c3068913127a 0x156c4a28e830d1e 0x1f1c3e689ff106a 0xb4c27d80b30cf6) (w 0x24bc49883d91aae 0x186c4898c3b1bee 0x1fb4248813b1276 0x3a0e2ab89369bef)) (q (w 0x23842b98583154e 0x11c40e389369d0b 0x124c03d8e849d0f 0x1834489893b08ae) (w 0x37dc743893d0c2a 0x13642c1851c9bef 0x2ddc7414e858cf6 0x160c0688a0f09b6)))) (q (q (q (w 0x1ec03a88430b8a 0x244c49d8457091e 0x19ec49e86150c1a 0x136c28e4a0f8b76) (w 0x24dc2c18cc71d13 0x19ec7428a0f038e 0x3472507c0b30b76 0x39645408dd908ae)) (q (w 0x19ec5078df7128a 0x2a9c235800e941f 0x152c553c5731503 0x23846fbc5250b06) (w 0x283c74084929cb3 0x1834489893b08ae 0x11b426c893d0c2a 0x283c282887a9d03))) (q (q (w 0x24f4306893b0276 0x24dc0e3827f1d02 0x331c6ec4a0f9cb2 0x358449e4e598cf6) (w 0x3a0630d86151276 0x195c130822b05cd 0x19ec2dd8a0f0a3a 0x291449c42e78012)) (q (w 0x183449d8d3f05ce 0x4846638339127a 0xd8c4708b770a96 0x12ec004800b0dca) (w 0x149422c807b0926 0x123c2b28a8085cf 0x1ec24984bb05ce 0x2bb2173c8e108b2)))))))) (q (q (q (q (q (q (q (w 0x283e2b284db0976 0x130c3068d631275 0x11c4540824f127a 0x159450784890926) (w 0x2a5a522c6e511c2 0xb4c0ce865b07b2 0x1f4124887b0c12 0xd8c497836b1262)) (q (w 0x124269fc4710dca 0x11c469fcd3f141e 0x115c49d860d127a 0x24ea522c58d148a) (w 0x34449e8d970c1a 0x360c5bb837b198e 0xa346884e8591c2 0x24ec49e81f908ae))) (q (q (w 0x244c30d86151d02 0x2dd2522ce85148a 0xf642024e8193de 0x3a2e2b88aec9d0b) (w 0x2fd60e68bf50989 0xe241e68cf30e05 0x2fd415d8439086e 0x10de37586d50c6a)) (q (w 0x2fd65518d091495 0x81c30a878715b9 0x349416147878cba 0x33ce1ef80e095bb) (w 0x1bac4f38a0116e9 0x34962bc8aec9a13 0x24ba746c2331a61 0x1f1c30488290696)))) (q (q (q (w 0x16540a9840f0cb6 0x251a747c0fd07be 0x1bc45cc4e91963a 0x1f743eb879f1656) (w 0x118c54e83568f3f 0x1f5e2fc85f703fe 0x2b72431c8630f39 0x209c59e8207055e)) (q (w 0x47474142af8586 0x2b767418938953b 0x16b4595ca810a9d 0x3a4e292858316ee) (w 0x371c49c8a9d15ba 0x2a761b6894711c2 0x321a56ec11d1d25 0x3a1c49b89391d1e))) (q (q (w 0x6244a381c71b8e 0x24f46858ddc9d1f 0x103c3e389ff1d1e 0x2a7445f818907be) (w 0x251c27f8943059e 0x24e254ec9311226 0x2a72685c5570af6 0x81c3284a9d9d22)) (q (w 0x1b926eec61507b2 0x243c1d64a9d953a 0x5ac698830509aa 0x103426f86c5037e) (w 0x20bc59e87811046 0x21a416582c50f8e 0x54c2ca882910de 0x24fc49981051762))))) (q (q (q (q (w 0x183432e81a107b2 0x149419c827e837f 0x3a1c69f8cc684ff 0x13fc4a181bf127a) (w 0x24bc13f88bf0b2a 0x251c6e389391876 0x6fe7488931153a 0x115c2b98a81091d)) (q (w 0x21ec0df807d1276 0x165441487c71aae 0xf6413f88bf020a 0x371c4a189311272) (w 0x238427f85831d22 0x2a7461d892f128e 0x24dc6858946837f 0x2407d41bf837e))) (q (q (w 0x2cf4411885084ff 0x214608e836c875b 0x15e4487cc1715d9 0x342e47c8a9d8a4a) (w 0x2f3c1bd81f50bd1 0x51c57686c708f2 0x39dc0fac54d0aa2 0x320c45f811d0b02)) (q (w 0x2f043e88b89113a 0x24bc49d863310de 0x37743fc8b7d0f22 0x24f430a81bf11c2) (w 0x7d21bdc913059e 0x2f0408e85810abe 0x18cc31d893b1002 0x1a344e184cd125e)))) (q (q (q (w 0x21ac41188350f0e 0x24fc49988e110d2 0x265c29c81bf0b76 0xb3c49e86150cf6) (w 0x7d645f837b1226 0x4742a88581028d 0x51e1e683d9125e 0x34344378b3d03e9)) (q (w 0x22fc49e81bf028e 0x1f5c3568ad8828f 0xf3455489ef023a 0x10143e387c9125e) (w 0x22745518b891d0a 0x265c0df88bf028e 0xb3c49e86150cf6 0xf7c55d41479226))) (q (q (w 0x6fc16781470312 0x34a20a3c913127a 0x1b4431c8dc504ea 0x2dd4662893a83eb) (w 0x202440389ef13fe 0x201c4ff8b9886f7 0x11e623e8d26880b 0xdee0df86eb06f5)) (q (w 0x13364308b2310a9 0xeaa2c0ce4b0861 0x210a1d5c3e107ce 0x46c0b781150056) (w 0x25620b7c54f0a96 0x24ec411813b08c6 0x18543c887f910d2 0x24f40df8943132e)))))) (q (q (q (q (q (w 0x34240b788be8faf 0x21ec49d842d0856 0x13ec2ee86df08e2 0xd840df84ef0fae) (w 0x14941b5891311d6 0x155c49b87d51286 0x143c57647d7928a 0x11c421585ad02de)) (q (w 0x149419c86df198e 0x18f41d5870482df 0x347c6098651099a 0x24f44cb82070c2a) (w 0x67c45f887b02de 0x5f4097818b032a 0x250c1bd87d70b7e 0x1bac201893f0faa))) (q (q (w 0x23ac1b58913037e 0x5be4a28557126e 0xdee2ab89371b6e 0x1c7443783ad10d1) (w 0x304c07e8b768757 0x20d4164868c875b 0x1c0427b885d14fe 0xf9c64e83ad19f6)) (q (w 0x265c30a83ab07c2 0x24f410387d51286 0x16342c7859306f6 0x244c2ab893702de) (w 0x24fc499836b11d6 0x5be4a281bf0dd6 0x5be0b786e51289 0x323a1bdc44d170d)))) (q (q (q (w 0xeb655489ff0f3e 0x24e2266c65b1475 0x5be4a2816f1ce2 0x76a328c50d1a01) (w 0x2bb20edc2e113ae 0x2e9c73c88f908a2 0x15e4745479f8a4a 0x1e7c6ea85130faf)) (q (w 0x15b62b686cc8f3f 0x1fe606880d50a9a 0x15a466880d90d99 0x175429287f90a6e) (w 0x201e3238d108ff3 0x331c2388a0f0911 0x2e9c2d18d2490f7 0x1e7c4a18dd91cb2))) (q (q (w 0x1e7e292855b1272 0x12ec2b8850115d9 0x2a0e2ca8a829267 0x156c499c9331271) (w 0xf7c3af85be9647 0x15d4551475f8b2a 0x22fc08e892f14b6 0x13bc4a580fd0ebe)) (q (w 0x6844a281bf141e 0x2c8c0b789311266 0x3a0a3afc9331d06 0x1d7c57684d91c7a) (w 0x1d7e49984bb141e 0x24ce6a784571a81 0x32a507c4d91c79 0x32e32e8aa913fe))))) (q (q (q (q (w 0x662591c6cf16b9 0x23d4542419989f6 0x2d766338ce891eb 0x2df62ca83df0e41) (w 0x319e2d685af15d9 0x23845408e1515d9 0x76e39681da998b 0x160c22b8a810911)) (q (w 0x33a6540855099a3 0x152c67dc4630bed 0x181a35cc51f0d72 0x19dc23885d50562) (w 0x24e2339c6731a03 0x25142bd8d098ab6 0x1cba68fc6ff037e 0x116424540c18182))) (q (q (w 0x2c7e24d8b1e9a4b 0x23ea46fc8df1435 0x11f42a748fb834a 0xc4408b83529437) (w 0x1d42378e289a7f 0x2a3e2928a8e9aaf 0x2723cfc79f1455 0x4fc24b855d11ce)) (q (w 0x1e843b187750fe6 0x5ac1d0839f0536 0x103c63e8b1302da 0x1f1c59e8781081a) (w 0x292c4148c4910de 0x1e7c0b789310312 0x251c29c893f07d2 0x32ac49780411a3e)))) (q (q (q (w 0x2a3c08d88bf01fa 0x2762928d7d0b1a 0x20c209fc3e91455 0x11645c3416b94ea) (w 0x5bc685873c8537 0x6fc37f86df0db6 0x17dc1738a44892f 0x2cf4411833d0d76)) (q (w 0xf64397886f10d2 0x118c07e8c3b125e 0x14942a58b77028e 0x1cf44a189310dd6) (w 0x1bfc36f86db02de 0x125c49e8997037e 0x51c2d18a9c828f 0x1bfc36d816f0e7a))) (q (q (w 0x99a0a3c6df037e 0xf3461d83570f56 0x71449780d5166e 0xb444e8bf501f6) (w 0x122424985490b0a 0x149425f84510a1a 0x5bc49886eb0dfe 0x1b7c39889390db6)) (q (w 0x6fc49d86d50bae 0x37fa06ac1470b1a 0x139c35142e781ea 0x159463785b50c66) (w 0xb9c29b844d0ebe 0x1f4440a8c830576 0x279444e886f10ce 0x319c45f83df038a))))))) (q (q (q (q (w 0x14942c6809d01aa 0x1b6c0b789310dd6 0x1b7c0a387311272 0x6fc49d86d5127a) (w 0x12fc4708a8081ab 0x36442144978a4a 0x125c2b486cd08b2 0x38f42eb85250a6e)) (q (w 0x125e06a8b771b06 0xec016875f0925 0x2ddc24b82e71c36 0x196201dc0d51b06) (w 0x6ec35181670526 0x152c03e825109ce 0x33141c48d670672 0x210c5b08aed1502))) (q (q (w 0x14dc22c875f0aea 0x71444e82e7097e 0x27461d892f07b2 0xec30886e51226) (w 0x1494470893b0daa 0x6840df86eb0dfe 0x1b7c0a387311272 0x24f436d816f1262)) (q (w 0x386c2b2894a8077 0x124c261802d0b16 0x274173875f0162 0x6fc37f8d9708ae) (w 0x344223409d8e62 0x2c671e8d8316ee 0x1b7c0a3809d0075 0xec29a887a8077)))) (q (q (q (w 0xd2c666892e813b 0x1384335860903fe 0x159445f8aed1ace 0x27425f8cc718ce) (w 0x1cc449c803b0dca 0x14940df86df028e 0xec68489448077 0x2742b8890e813b)) (q (w 0x15e4684409d8a4a 0x27601d8945013a 0x1d4a06ac01104fd 0x1acc5df41478d9e) (w 0x59e1ec865d0756 0x1a320ddc2b50ced 0x5ae32e860d02d6 0x94622c8cbb190d))) (q (q (w 0x34c213fc5d519a9 0x1722173cd6b173a 0x92412786070906 0x3a440244978baa) (w 0xde414182a88ad3 0xde607388a68553 0x12846444753926e 0x15342a886cb08c6)) (w 0x4a1823a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,224307217989731),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,55314223014629288371585052),(16,72846304045459243500118178),(18,37783101291024869933637685),(19,206716307046501),(21,7674638256168252850309),(25,7674566192526900969608),(26,98967322140813),(27,138554573168781),(29,136903627538484),(30,14429757573),(34,262460819671553603842240454660),(35,3991983132392807325053001755931206494487461892),(37,80273342496881),(45,101167217836179),(51,10920940922624901677063),(55,19948751844240868136501252),(64,8412562077158187901096),(72,72845344589573134576918664),(75,389300641935207681905832873525591345864708),(76,14020088513050473963580),(77,389300641935232441916208542080267184160785),(78,14429880372),(79,846777897163571333),(81,4422080338314117699579800034803847),(88,999917325649092740),(91,869296994543485073),(92,4612208498110932295712),(94,52896666541324006669254792),(96,115463853249954483406299158),(101,15237519568823499931710),(102,1121500773102297223),(106,98966516703367),(110,968374535534575763),(112,4612208471722452025376),(114,262463238002875734110222065670),(117,11363649242107862032389),(135,1396163717401862163),(136,1491011),(145,963857191810539654),(157,15369633990),(159,4612231011163213062175),(163,1711436585998581820),(164,623979815212817127169307402387),(167,3456929962904943368284155977807455041161191446),(169,495449289687171103),(171,1787965339640979460),(174,1135012671898615963),(176,14429888645),(177,1035950524204638342),(179,279807093713012210945944322086),(181,35063018219430295808540720),(183,106114952658996),(198,3568263527607189246879915393821370851401130001),(204,12987016787982039621649),(209,11806353092076122742801),(212,13208377720165559099433),(213,1391642524783001622),(216,107598382910851808959569961),(220,114362967720069),(221,131957436039359),(223,136901278269492),(224,208915598319645),(225,77380144655275140729553056),(226,37783433390982034291671069),(227,139103724535895),(228,1335409),(229,1013428127752904839),(230,4612194981816908087344),(234,1715907196182986784),(237,9335137994714264248482),(240,10773132750418941878276),(241,10773348923201055662084),(250,111234310031324049505558573),(252,810742502202318980),(253,1026915284316102788),(254,1026919682631049348),(262,943345372953688209717109497897),(263,262460819745340580137078677510),(264,402913099930024543022337191212044221743110),(274,819750800968704134),(275,33249260523574189116170278),(276,1035923583082487942),(277,1035927981531652230),(280,15385147566807795408932),(281,13245325257006199382081),(282,7181353014),(284,123160269340830),(289,562997786539589663),(293,37783101291044110716018729),(296,1040449724644516002),(303,436884902009806879),(305,1878069771674361916),(307,1035946123473518759),(308,123709488226502),(310,126035128889807458126962729),(312,118211594215559),(313,102266259734690),(317,107598678058756990325727277),(319,1139537714687090857),(325,1441214007528095761),(331,170427993702431),(333,14429618309),(334,10957829906074121445417),(335,13208337187768711503919),(337,114852565098911131977130029),(338,262463237744585288282276012038),(340,105016045478050),(341,9298240002969432629444),(343,4058747622507218919465),(345,4280140074941199900727),(350,1441187618040913952),(351,1134993975838253151),(353,13208364209366676987945),(363,277330607695589446404865884176),(367,1121527164602867895),(369,72845455265533977341075592),(371,34155954888307702462160927),(377,11363649245956354228265),(379,257522660409538627833044402184),(380,8855301950424768430248),(387,4612149924926826389545),(394,837769598330101906),(396,1387141674136010772),(401,14130714927699797540944),(403,7674638256169058181253),(412,118211594543263),(413,1396149423549374502),(417,309519165813135867924619509791),(440,1400688211173105726),(444,963856087936049173),(445,14429618245),(447,1693422187489140777),(448,138555311210687),(449,124258908332187),(450,14020088513050473570349),(451,9224241334949502181530),(454,13960249479),(462,11363716799951167463444),(469,36876296250373396186456102),(470,4605257709405457077895853225329640073136275522),(471,5192893613642961807120188782674079),(472,869298643609600157),(473,5192923329041194462796328870584482),(474,851279847053607069),(475,1139514621721690274),(479,4612194981816908087334),(482,6789217068525882196125),(485,15101255843),(488,2150098845719631791801134055735300),(490,13959757895),(493,1157564208629153856),(498,4464580473187998277652),(504,869299742987010207),(507,981897982156210240),(510,549703412597448901392638066830),(511,37783101282017120587538480),(512,105015575683230),(514,1589837746255224926),(517,11806425149670295044137),(521,616566079173800146065191190732),(524,1819512527936544812),(527,36574286156368385428193288),(528,107599010140683813456879657),(537,77380587377132908953485472),(538,633898145016045481903791554720),(539,633883637574033570398586331237),(541,77380587593330981445533858),(543,1612350795985772611),(544,1040455773166420136),(545,563001634629001245),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(551,32039854985043497856811012),(558,125908712800453),(560,136351522152500),(564,1468220762757849094),(572,127008022913159),(575,1035945575865442438),(582,5111761500558419922445986312814757),(586,255035295425001063863829135382),(587,1040457420420489353),(588,15053020595190753755202),(590,923326993851793540),(592,7261652348471514111895649307656295),(593,932334193106534532),(595,210014103412795),(596,986377388634980484),(597,262463237744594295481530769412),(598,119860593524899),(600,896315842521899142),(604,1076480171736342663),(607,14094540948),(610,4612194981816908103728),(614,210022760947806),(617,1711436585663037531),(619,107599010140684363347304516),(623,111225344864159682825822285),(629,932353987671367816),(634,1396207697866973206),(639,16980582641),(648,1035953269896061033),(649,132506520838351),(657,1787978535861379090),(673,108202919607636519708975187),(674,11363757363134139375652),(682,1720442134777831503),(689,8707894651362471149736),(692,1769950940997263366),(694,1017936126030790834),(703,125356473065513),(704,5192893603971444587754762314080418),(722,9150598493085333971064),(729,1116968032187777040),(731,9150242661430939549736),(734,13208422760010325221414),(736,118210788761747),(738,15369142419),(740,127008962543780),(745,76473450290564168848580770),(747,15436906723),(748,100615985537171),(749,1026920227353051177),(750,1040457422433861800),(754,107599010140684363212816420),(758,1062975420302393508),(768,1121523314164293729),(773,563016481660305512),(784,37783396497502685583171678),(787,136905372475575),(789,13577312605488242360365),(790,15237519568273140015145),(791,11806479210458210877493),(792,10920981455571303825425),(795,139104932913381),(801,4058707070318423572511),(806,1153054009516753069),(807,139103590695117),(808,1153054011127603376),(809,71637304344289428509073540),(810,138003139313814),(811,1135039063399170220),(812,1135037413527748780),(816,115465993139847419222679600),(817,1720442135448510495),(820,13134545706772720951337),(825,1080995317578129614),(826,131957436235950),(827,131957436039342),(828,131407076245678),(831,8191322758107861598354),(837,89464680084053315413131272),(848,1153054011597119655),(855,130305886814344),(860,108207052178212438181470291),(863,7261835529744121302002566739337220),(866,1396149973036711967),(880,3800484172986658979881),(887,1711436585662644283),(889,108203030288100962167349295),(890,589316889502392268510893105294),(894,138555311210682),(899,208915598770236),(901,1711436585125814325),(902,13154820243),(908,8412724196295184293984),(917,11363433064927097757716),(919,1720442135247331383),(928,13909394532861196697679),(929,170427993604127),(930,1751958533056086060),(931,1787965337157812228),(932,5192866369290580309388714533339304),(933,14942159966418610831366),(934,1842008532686258180),(935,7748447747163028619411),(936,15385147571202888736788),(937,963869286773473301),(938,3514653),(939,3547445),(940,9298240002969432539332),(941,1008926177124515936),(942,3318029),(943,14027227188),(944,2150158270771006118243477641109550),(946,1720506457483100222),(947,11806425149670160670752),(950,3449113),(951,3514649),(952,3547417),(953,8412679160296561352741),(954,3318043),(955,9445872508950126370961),(956,1724914395572043808),(957,3547421),(958,1085498366040055973),(959,3514655),(960,3547423),(962,3252517),(963,108210298345798398162427945),(964,7932901679850289528979),(965,419247152002633912475140212972383449022470),(968,1720443784716410974),(969,3481897),(970,4612194980714644938793),(971,3547433),(972,1769972931565568044),(973,277330608654923736974124138512),(974,1783483730447679532),(976,1819512527466643500),(977,1842030525603495980),(980,1085498366039531569),(981,138555311251631),(984,115154169283443240294711316),(985,1720497661390233703),(987,968373436358566035),(990,34155954888290109269286934),(991,208915598835819),(992,127007485730952),(994,13909408048608418078797),(999,9150454357554480742416),(1000,3547457),(1001,3252549),(1002,16712081601),(1003,123708884025396),(1004,1126026365982359730),(1005,117660629868608),(1007,3252569),(1008,3318087),(1009,93091014645392451370721300),(1010,14942340134597927993410),(1011,15385134060406556999730),(1012,11363649248705133256724),(1013,15532708012996233412658),(1014,13960265861),(1015,127008492937426),(1017,3318105),(1018,257522057164172478927826354196),(1019,2810177),(1020,69823915677937120580886660),(1022,933476007856036355417794060308),(1023,756685010740740136),(1024,2150173131189928875084353894891550),(1027,1085494519158907076),(1029,3514721),(1030,864771401797632064),(1032,1134987379439861884),(1034,3416421),(1035,3449189),(1036,3481957),(1037,2924825),(1039,132506252263620),(1042,3481959),(1044,1860038327513047062),(1045,1080944183911415920),(1046,99515802632220),(1049,120410953367750),(1050,3481969),(1051,963850593599782998),(1053,15237560107816880586802),(1054,819735405523927094),(1055,1035908187637710950),(1056,1008886589873487968),(1060,209465086214248),(1061,657604719426961424),(1064,64986847187275520993910935),(1065,36574286156377732552196128),(1067,72845455256526777146785932),(1068,131957436063921),(1071,1927609364018274324),(1073,487302628465918862921509093492559708536876),(1074,2109620683221846651329439890481184),(1078,1040455772025577607),(1080,702640711069343772),(1081,86871082803233),(1082,7121271975400583823510),(1083,309519164374105167747145441300),(1084,756683909819277361),(1087,16711606453),(1088,1134992872366907445),(1093,8228180210862131421317),(1094,2150190453584401461496005454520324),(1099,101167217844357),(1106,175926223011871),(1112,3984960646211910934569),(1116,309520072839564499020589531172),(1117,118208439263295),(1123,711649014467035166),(1128,9482761497890326970464),(1129,1085493967792218277),(1133,139104864895072),(1135,7748155322416967704697188575969311),(1137,2398346975800010866710),(1140,1004416529646256264),(1141,1121502422502916148),(1142,7932969247040450379935),(1143,132506520920200),(1144,122060220211335),(1146,36574286196931572561330238),(1148,127008694296791),(1149,549710363957796167558068674705),(1150,1720437186975457367),(1151,1117012568181407864),(1152,11474771087354705494054),(1153,886461786031288140784654999584),(1154,210013029621815),(1155,262472003526792244406432153644),(1157,51509734935509093791522631834990166022),(1165,58337607596435821894566047),(1171,14610330271413866733609),(1177,1135039062862299284),(1178,1950141655940522034),(1184,1139543212245418148),(1189,122060489285782),(1190,1945608371646890016),(1196,108202919607636518030991401),(1201,562997785868541983),(1207,9445818463005819134151),(1212,15839584485),(1214,4612194980716456894495),(1215,139104396026004),(1216,386578382675321619935310031556661039235089),(1217,8449559153044570308740),(1218,828761848245551251),(1219,1139548710609133764),(1220,210014908588079),(1221,36574286156377732686512160),(1223,36574286156377732552065055),(1225,1116972980930379896),(1226,132506252247176),(1232,9298240002969432588484),(1239,869298644079460514),(1244,8620608458465564554732059853398054),(1245,77380550699847784177729740),(1249,111225787599531549271654441),(1250,8781690634856899731607),(1255,105015844151461),(1257,16778936483),(1259,1139516821281816738),(1263,122609439654024),(1264,828761848849604741),(1265,855785096552554646),(1266,210015110283326),(1267,1720443783440949279),(1268,287236245327382478658266857508),(1269,3383607),(1270,1720443783642275871),(1271,3416445),(1272,1715924790650994720),(1273,7084378487253365866644),(1274,131401304367238),(1275,1720442135448969278),(1276,14094708639879789994006),(1277,1031448573240713380),(1278,1396149973036736534),(1279,3383679),(1280,3137917),(1281,20771479608898944531284343423091736617),(1282,4612208483817281257503),(1283,6936791021115222950025),(1284,123709488226454),(1285,14094073989),(1286,14094344325),(1287,122060220801231),(1288,309521886338996907253506572368),(1289,11363716799950764785693),(1290,1387154319325175837),(1291,1157562001754161216),(1292,13208364209916567396422),(1293,1040449725516660871),(1294,9150310206077084893214),(1295,3121473),(1296,136904298733737),(1297,15385147571202888736804),(1298,176479804309566),(1299,3121461),(1300,36876296250373398803701807),(1301,563016480854884414),(1302,2548021),(1303,9445602260530984566824),(1304,227057339318366),(1305,1080990919330218182),(1306,1153054011194450085),(1307,1085473625552068770),(1308,127008023134358),(1309,210015110414430),(1310,262470492037476332793191841836),(1311,122113314174702019414401056),(1312,210015110414398),(1313,37783433390988081605550111),(1315,122060220317831),(1316,1720442134173589559),(1317,1720443783441031223),(1318,140754199945385),(1319,11437445226701668032534),(1320,8486529217774857560160),(1321,132506252263560),(1322,4612077867332318527519),(1323,4501500985682430394400),(1324,963857187447693335),(1325,4611978785392207069206),(1326,16711688361),(1327,107598678076772488547999780),(1328,1441187618577842208),(1329,342311506240749574),(1330,11363739315200122454036),(1331,210014103650355),(1332,279807698323500495343442247728),(1333,869299193969549462),(1334,7932969247590541836447),(1335,210014103388211),(1336,421967749342159459622661963987299036446724),(1337,8781690634856698331304),(1339,103366442524819),(1340,11363937525265001259058),(1341,77380144655278989490192553),(1342,968383332164452484),(1343,262470492037476332793527459884),(1344,981902929958592674),(1345,4612122911575399202847),(1346,1720437186975481918),(1347,15532901661179784798246),(1348,13758939272),(1349,76473450290564718738555040),(1350,3416373),(1352,9334881264245931221125),(1353,626455997522892336470261244054),(1354,3137857),(1355,4058707070319363227680),(1356,279804976653788186213557207060),(1357,4612208498113482891344),(1359,9335083926778918805640),(1360,3449209),(1361,810733703222796349),(1362,107601666485343975495213154),(1363,1139528916916560034),(1364,3383655),(1365,77380144848943670346965168),(1366,123709689569415),(1367,210013029646387),(1368,9298240004069145542852),(1369,117659019255848),(1370,8892402623948336406704),(1371,9445818464105330647209),(1372,15237506058024618049606),(1373,37783101291024319976439840),(1374,36572293687334791498874900),(1375,101166009729078),(1376,8892199939422498898056),(1377,7674566198024459092103),(1378,72846082535909922618753184),(1379,563017027187785757),(1380,68723033915421),(1381,68723168157725),(1382,1031423281989845124),(1383,1391681012522451004),(1384,37783433390961692521037844),(1385,1441187618913443872),(1386,35061247115800046077214740),(1387,124259512500402),(1388,208915598835772),(1389,6198813155830516449320),(1390,1139528915506970783),(1391,2398324455052759318560),(1392,2398346975799809458208),(1393,13288669317),(1394,257511175503540295367743766536),(1395,15369781412),(1396,1017933926403367090),(1397,6789194547778630516869),(1399,3137847),(1400,170982246301758),(1401,4169428086951623770150),(1402,7010591510957521100935),(1403,76171182140342292813521032),(1404,1878069772278464572),(1405,34156139369260885760835601),(1406,1396151622304178198),(1407,11363716799950899028004),(1408,15385147574505182167100),(1409,1121496924677243028),(1410,1711436585662685237),(1411,1396149973036736550),(1412,981897982156128310),(1413,13208620915095327490118),(1414,114362363814021),(1415,210023566000190),(1416,89464348029142593159110694),(1417,170428463505427),(1418,208915598876780),(1419,1135026966690889852),(1420,176480005750844),(1421,1139534965237235890),(1422,16980582593),(1423,123160269267102),(1424,309521886338974364513270726688),(1425,68727597760572),(1426,287221736446443471758726266900),(1427,1085493419445690537),(1428,833265998501306502),(1429,8043748805519661613206),(1430,37783433354935644281241632),(1431,1396163717603188789),(1432,4612194962023282827317),(1433,563016481458937918),(1434,117658348167263),(1435,137454121574547),(1436,14020088513050675093573),(1437,846777897297813668),(1438,3547447),(1439,1153054009650970799),(1440,981897982156013608),(1441,1616859344019447902),(1442,7708197100478817968404084491591748),(1443,14905446628856040955950),(1444,1117018059497611305),(1445,8265145765950376886422),(1446,1121499673590669445),(1447,828761849185280148),(1448,114362498031749),(1449,1121499673590669476),(1450,1121500773102297238),(1451,1873531533537984534),(1452,11437445230550092947487),(1453,105563586043937),(1454,886458763716739102561779728391),(1455,176480005816380),(1456,4612208471722317766688),(1457,9187442420738211446838),(1458,125909249327237),(1459,4611978785392207118368),(1460,126035128903316604990169129),(1461,869298094457921700),(1462,6198808639032118452264),(1463,4611978782642287149085),(1464,8191075032088595030158),(1465,101167217795220),(1466,1711436586065731685),(1467,14899929238),(1468,623979815286658158755778363540),(1469,2941237),(1470,1720435537305149471),(1471,35062058781549237465686036),(1472,19647332212727234408218646),(1473,14056927926662725967904),(1474,114362363977861),(1475,14430011540),(1476,1441220604597764125),(1477,1720442133703827487),(1478,963860487056687190),(1479,19647073926779507122102294),(1480,1153054011731583152),(1481,107598678058758090038738980),(1482,108202698242201285109932073),(1483,132506655146191),(1484,1720442135448969310),(1485,15369273492),(1486,3137895),(1487,127008962560166),(1488,117658348609669),(1489,136904298733752),(1490,3121509),(1491,1040455223410835663),(1492,123709756727494),(1493,117660965437526),(1494,118210789040275),(1495,9150553435095270719608),(1496,1720435537305067551),(1497,6420241645857945133211),(1498,1612420614974136387),(1499,7121262956101197283358),(1500,131957435981998),(1501,549495783079452719),(1502,1071983720276615343),(1504,122060220588179),(1505,4612194981816907989030),(1506,1720443782971187231),(1507,132506654990502),(1508,864791189852258327),(1509,13577312604388730921008),(1510,13208422761659592663110),(1511,860288145685758111),(1512,11363649242107862130708),(1513,115462479855749),(1514,136905372737720),(1515,936862535100989575),(1516,1711436585461653564),(1517,4612194984563271082013),(1518,981897982155915292),(1519,8523251547150365376687),(1520,139104932602039),(1521,9445872513900143747260),(1522,13208377720715449483302),(1523,127008760733831),(1524,4612208471722451795997),(1525,37783212016548400826286128),(1526,1031448570488758405),(1527,76171182104325591294902436),(1528,1720443784515035223),(1529,828759099802173573),(1531,120410952949910),(1532,1080989266169765993),(1533,8523224525002509566087),(1534,1153054011731746992),(1535,1441187618913255455),(1536,93091567993669817861308421),(1537,237502901157948),(1538,8781650092015765151889),(1539,9298023808193663434908),(1540,8449437547608159715461),(1541,828762948898250902),(1542,13208364209916567396390),(1543,127007552766087),(1544,1080943079768596521),(1545,35365138975855109248172054),(1546,169882936049724),(1547,123709488251087),(1548,6494006103054195196039),(1549,11363649248705133297709),(1550,1040455773166313607),(1551,1693419988130340967),(1552,132506520928461),(1553,869299743725289634),(1554,968383331761438748),(1555,130857387729094),(1556,8855301925678172479529),(1557,1085494518889906311),(1558,1720443782971269151),(1559,9297978754048064987190),(1560,9298194926832661831741),(1561,1013428127551381666),(1562,1130533264211607716),(1563,1720443782971244575),(1564,139104932602040),(1565,16711606441),(1566,9150589481488032718968),(1567,9335169512214403211384),(1568,68010121102126211715580016),(1569,122060220391559),(1570,16913490106),(1571,118211594150023),(1572,1589822349669490710),(1573,1711436585662636061),(1574,208915598811237),(1575,9150553421901131186296),(1576,74960485212607560323203220),(1577,968389381894627487),(1578,5192893615155299808382027172421801),(1579,869298094457921684),(1580,1117025213370474616),(1581,136904298733749),(1582,8191075032088662097983),(1583,9298127387684947132540),(1584,1396146124343336982),(1585,65894242622850078675615876),(1586,131957436063918),(1588,8264965591174996852832),(1589,1139516820879220884),(1590,178126320082948),(1591,107598678076773038438522948),(1592,1139516820879220900),(1593,819742003734659205),(1594,564558995337248886891071504553),(1595,860288146021327007),(1596,130857387704535),(1597,107602773289988398068310052),(1598,1441220604597854240),(1599,108312969494662),(1600,9150409306713055330424),(1601,175926222913567),(1602,8855477612803756769446),(1603,15503909014),(1605,118207567093831),(1606,37783101291044111051563044),(1607,886463599641382996314285588558),(1608,37781330218940160975044630),(1609,6789226077373598974100),(1610,9298167939327006572692),(1611,72845418376549429549342860),(1612,11474383777786751598630),(1613,277332120402588641210264829996),(1614,309519165997544756919495245870),(1615,1085494518957400239),(1616,981902380337037398),(1617,77378373745326066475860127),(1618,614081130122138649675026276472),(1619,475426708082689692630238068884),(1620,74961592138865116760277112),(1621,118211594346631),(1622,69520245219352135872135336),(1623,170982246170686),(1624,9150553435095270621214),(1625,74961333834901890245099640),(1626,114362498031751),(1627,132504439890055),(1628,115154464449364470646194244),(1629,7932987261437885997188),(1630,37783433336941040001228877),(1631,8228216242957416915008),(1632,1400688210098970655),(1633,1932061833804546056),(1635,15503966423),(1636,210022760693811),(1637,127008023117960),(1638,563003283426557983),(1639,123160269275294),(1640,9335083945472898498722),(1641,1400637077774827528),(1642,1139536614974136489),(1643,120410952949907),(1644,16711688373),(1645,8523413684433464918150),(1646,8523413693781193121990),(1647,4624854909797813294788254985568404),(1648,4612208471721982033949),(1649,11437445230550093045801),(1650,1080983771162443888),(1651,1035945575193837702),(1652,8191336271656999207062),(1653,287230501269325153310246961172),(1654,13208337187768711651407),(1655,77380144848943670346776751),(1656,14020088513050138124341),(1657,4612208471722317578271),(1658,108313439436965),(1659,11363757365882650009629),(1660,1153045213557817503),(1661,13208765033582005379170),(1662,139104932864184),(1663,1711471770639220852),(1664,8855513642700489023694),(1665,125909249106053),(1666,8855464099249048592480),(1667,1724947384947867708),(1670,1720443784716410942),(1671,1121527164602957921),(1672,129757876101316),(1673,14430027926),(1674,815243901531111464),(1675,1035937327917416615),(1676,111225344864161882049978405),(1677,1121527164602982497),(1678,127008023118020),(1679,16980017204),(1680,569509848836932696514374058118),(1681,1153054011597529264),(1682,114362497958021),(1683,118210789040263),(1684,107598678099293235598630948),(1685,1121528813467713696),(1686,1008926177124515961),(1687,1126026915805282482),(1688,1612350795918647366),(1689,4612194980714980483113),(1690,132506520756388),(1691,4612208471722317766685),(1692,37782510779023035134590998),(1693,7268863942938726662278),(1694,1076486769141743812),(1695,968375087236694163),(1696,9298240002968425955524),(1697,36574286174413574290292804),(1698,2535563672459985595237813312790574),(1699,9445818463005819134127),(1700,126036604642849102045700197),(1701,138553499181212),(1702,111225344864159681416273961),(1703,15369650324),(1704,1135039063399170237),(1705,228706539700328),(1706,1396180210076278806),(1707,1031438677770051719),(1708,99516138307731),(1709,127008023019656),(1710,981889732597473426),(1711,7637744768021773295752),(1712,15504023716),(1713,15839568036),(1714,2924853),(1715,118211594543254),(1716,302092432050332777926875299860),(1718,19647332235249081641074710),(1719,11806208975237504303121),(1720,14130701413602044952646),(1721,139104327958556),(1722,1139542654636695573),(1723,131955221045360),(1724,125909249466501),(1725,170427993727007),(1726,122060220809351),(1727,999917328669073543),(1728,16711590057),(1729,14899929223),(1730,232751467765222564116929134614),(1731,2292174748148336360236650099695622),(1732,1711436586065240109),(1733,16712081633),(1734,136350716846120),(1735,1616828004045307942),(1736,591805161882311353947127013526),(1737,15839568098),(1738,11363757332347545362452),(1739,15369691284),(1740,127006747459719),(1741,1153054011261837488),(1742,1441187619047702557),(1743,68009752068149049088393352),(1744,8523413684433464918167),(1745,1441187618913443871),(1746,127008962322565),(1747,131406069620886),(1748,1040457420286337199),(1749,1080990919329956006),(1750,1117019159478968419),(1751,10957861432924002074662),(1752,3468280652822214918176),(1753,1008892084880941089),(1754,810742502202318983),(1756,93091900318791571029205033),(1757,76473819441644813566705826),(1758,34155954856761063452778527),(1759,13758783636),(1760,279804976653788186213557182484),(1761,127008962699430),(1762,13577348635934797389872),(1763,16980582625),(1764,1052282282689999326292407148585),(1765,93393320049403090404974596),(1766,945894393044345653132953894950),(1767,8486511172590022500448),(1768,8855446054064213532768),(1769,130857387729111),(1771,124809201172684),(1773,51177428023221085793878941840464576518),(1775,139104864895063),(1776,139103254085660),(1777,9335061360394484817973),(1778,139102046715944),(1779,140754200043703),(1780,136897519943744),(1781,101167352012950),(1782,68009715161141307633746065),(1783,139104865599608),(1784,123157516836918),(1785,10330604571072852557832),(1786,136354475212887),(1787,139103120842914),(1788,16980230172),(1789,51177428023221085793892452638474272774),(1790,123708212650120),(1792,127008761110663),(1793,1139533857470029857),(1794,1396146124611772457),(1795,1080956279209861169),(1796,13825712261),(1797,65894242622850079749456006),(1798,7121289988699581685929),(1799,7084369465202650300469),(1800,77380144848951916751347888),(1801,114362498211975),(1802,132505044304008),(1803,139103254986848),(1804,1139516820744904867),(1805,810733704968315012),(1806,107603142224867123278454820),(1807,1008926177124458592),(1808,554650940923858391539615539263),(1809,8523251547150365376647),(1810,113812607926407),(1811,981899629007347752),(1813,1876131),(1814,8523251546600273862791),(1815,132505782591621),(1816,936856487049109669),(1817,1157564208629350464),(1818,277330607474187983474303238160),(1819,819747495520755752),(1820,1031425481885761669),(1821,16711688375),(1822,14899929286),(1823,176479804440638),(1824,436884901539864605),(1825,1085494519158923462),(1826,122060220588191),(1827,4612194980714175078429),(1828,563003284097769503),(1830,37783101291024319976538153),(1831,1441187618913329169),(1832,123708884222085),(1833,8412679167448890220630),(1834,15503769763),(1835,15503482966),(1837,563016481257619518),(1838,14020336229722482442305),(1839,15101182085),(1840,169882935533597),(1841,4612194981816908365865),(1842,1139516820946182196),(1843,210014103363639),(1844,257522661737762750684671057940),(1845,1135044011402985664),(1846,1116972980930379873),(1847,4169428084750654242847),(1848,16711950529),(1849,1387177408263913501),(1850,11806479192864883712017),(1851,123709756727446),(1853,1157557611291771016),(1854,35061247124809994245414941),(1855,562985691240636445),(1856,1878069772278440037),(1857,117659824562228),(1860,8855446084306689687696),(1862,4612194981816908169281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fe07f810307a1 0x2ba2081c52f15ad 0xd2c3a743d18a5e 0xd5a297c309065a) (w 0xad61108bbd056a 0x138c5dc8c210031 0x1b3437d86070c0a 0x9ac2ea83090a52)) (q (w 0x1d3c078852e8e9f 0x14a4366838306fa 0xcc21c1c3090baa 0x17a4148852f81e2) (w 0x1754110827303e6 0x1d3e1c180170612 0xca42f486490375 0xad41ab835304e6))) (q (q (w 0xe0c00b830901a2 0x1d3c302860709c6 0xa4419841bb8baa 0x623b1c1f30bd2) (w 0x1b34622864f0dee 0x1d8c13982b501b6 0x181c30284e30376 0x175400b83830e9e)) (q (w 0x2d9422240db8612 0x111c0fb81bb8bd6 0x175430286030446 0x20aa1c1ce2b01b6) (w 0x6ec0fb874f8096 0x17c15a8bb88377 0x17540dd82230c0e 0xe0c71580db0612)))) (q (q (q (w 0x179c34a8488856b 0x38046bc8457088e 0x17547158383056a 0x11f443640db81b6) (w 0x7260e48908856b 0x268a1c1c52b1635 0x2daa345c91d0d16 0x7ce61189af03e6)) (q (w 0x225234ac59d152d 0x47c5fd47638312 0x20166088c288f3f 0x208e48f8d4d1361) (w 0x352415c45d0bcd 0x210e29385370aea 0x117441586530b91 0x15e45a046538baa))) (q (q (w 0x1b1c29b48698ae2 0x1a5c03f802d1a1e 0x21b6244848f0a32 0x123a43dc2cd1ce9) (w 0x124a470c447088a 0x242622888e78a1a 0x243e2b8857911fd 0x385a0a2c14502ed)) (q (w 0x16a4722493d8af6 0x25161dc8e0c927f 0x174a4cbc1ad1bd9 0xfcc0f945d39c32) (w 0x96598802483e7 0x36e221dc72d0875 0x11dc66e4a458dae 0x283e26d8a0e94eb))))) (q (q (q (q (w 0x1afa547c6251935 0x2dcc64946bf85fe 0x2ba61308c74953b 0x32121d9c72d0765) (w 0x1cdc1d74aed8baa 0x12b62568c40875f 0x39a2511c6d71445 0x1b545b44b1b8c22)) (q (w 0x290e36b8a429663 0x53a0c0c1811301 0x114c403414f894a 0x2606007874e900f) (w 0xe940a3827d15fd 0x27bc42787570d9e 0x327458a4b69908e 0x2dce1308c06962b))) (q (q (w 0x22925dec6ed0e09 0x12225dfcc2d152a 0x343c236867118ca 0x178e31a85e297eb) (w 0x2fee1ac8c23069d 0x284e36b83a71425 0xdd61ba83730679 0x1cb43228c3517c5)) (q (w 0x268423d8e42980f 0x130c2938449002a 0x11ee2ea85370e1a 0x1fd23dec3d90f79) (w 0x8f46e58023003e 0xbfc103829d15fe 0x1cba00fc1d90ba2 0x8e0c983d90ef2)))) (q (q (q (w 0x254a0cbc1971add 0x1fd64af89491d1a 0x28961ef8a2517fd 0x1e4257fc11f06ad) (w 0xf7c34a4bff93fe 0x304612484908d2b 0x169c614c579162d 0x330c3d745a38b46)) (q (w 0x310635b872e986b 0x209459e886b0181 0x21ba060c3d9104e 0x147c397854f126a) (w 0x147e1ec86bd0d6a 0x22dc44081931ad9 0xbfc5bb80fd0afa 0xf641b489470b46))) (q (q (w 0xd8c4af836b12ea 0x29822d1c92d0dca 0x220235ec19d05a6 0x25d46b689358afa) (w 0xda44a382ff06d6 0x257c2d189a7021a 0x168e49686e506c6 0x64c633c57d116d)) (q (w 0xd8c4af83d90b46 0x24b4372836b12ea 0x59c31989b88b47 0x185432e8207059e) (w 0xcf432d8c4082cf 0x7fc4f589ff0c12 0x64c2078b810f8e 0x15f458b88b708da)))))) (q (q (q (q (q (w 0xb3c1ec85710af2 0x1ee219ec10d0b46 0x1ef41a089c102ce 0x43419e89cb040e) (w 0x30a219ec3d90b46 0x1e1c4e58ba70ae2 0x103c3e389eb1552 0x14942be88b70326)) (q (w 0x168c167833d134e 0x234436f433d87b2 0xcf62dd833d0f0f 0x5da3dec65d055d) (w 0x209435f49b981ae 0xcfc11e87b900d6 0x30a630881d9053a 0x2a345e880e90d7d))) (q (q (w 0x1ee441287930f6a 0x16ec19e8de88d7f 0x25d450b8de6867b 0x1e1e2dd87869883) (w 0x257c62089350ecd 0x168c3c385bb067a 0x1f243c78241026a 0x310416781d90c36)) (q (w 0x1e1c2dd833d12be 0x1f8c63349358b46 0x31042d18935151a 0x24d62dd833d12be) (w 0x272c31986151795 0xc640e88d610bde 0x1f243e68a8d106a 0x22dc44081930ece)))) (q (q (q (w 0x168c2be8457059e 0x257c2dd8c410f0e 0x168e49a89c1067a 0x257c2d1887f037d) (w 0x39c63345a3867a 0xcf44af887f128e 0x1ec575433d8b46 0x1e1e0f7825c8b47)) (q (w 0x12323e6c2cd15c9 0x12362ea8d6108ae 0x27e249ac30906a5 0x87c15c49f987d2) (w 0x183c2e88d42843f 0x74445c42b98da2 0x18d4196832f0712 0x190458c84109173))) (q (q (w 0x24da572c2c7073e 0x131c32c4aeb813a 0x9ec0a342938526 0x9ee4f788150c82) (w 0x64c1d0810d14b5 0x22762be889c898f 0xe45e5cb7101f5 0x17bc09d893309ca)) (q (w 0x18cc31a893b08ae 0x15e42e185cb17b6 0x22740a8875f0fae 0xb3c49b8243117e) (w 0x1b7c39889430076 0x5bc4988d1f128e 0x32d201dcc3b1226 0x80c2fc415188ea))))) (q (q (q (q (w 0xc146b6465f8cbe 0x131c44e475f871e 0x24bc36d816f1262 0x5be2ab8939037e) (w 0xee0b786db0075 0x27fc34f865b094d 0x103459087c70c66 0x5be1e9838f0dd6)) (q (w 0x124a01dc03b15d5 0x1f5e22d81bf80f6 0x3a0a0dcc07b0371 0xee01d8939013a) (w 0x2763638d031305 0xe7c16381d50545 0x23c42b41d58daa 0x2bac01d8460858f))) (q (q (w 0x179c26189a08077 0x215e2be8e5c88c3 0x1e1a21ac72d0869 0x2c9c010478780f6) (w 0x28da44ec5d50df6 0xbc41de81db0102 0x76e26c8ca08103 0xea45fc3b30e2d)) (q (w 0x19ac4ce4913935e 0x3152497c60f0d4e 0xef401d49318a2a 0x15c42838ca0926f) (w 0x52283c5790b9a 0x36520e5c5710396 0x35b43da8a8d0266 0xe6c17f83d915fa)))) (q (q (q (w 0x24ee2ab899a9273 0x2dc17483f10289 0x516128848e816f 0x2e624a1ca1b0e9d) (w 0x155c4d14947979a 0xef4040843895d7 0x2f3666c803a8873 0x379a5edc57b0679)) (q (w 0x1b416b4c418e6a 0x149419c8d7685af 0x2f442a282a498ab 0x271c2ee89bd03b2) (w 0x273410382050402 0xbfc52286d7131a 0x2352100c92912b6 0x804666820598aa))) (q (q (w 0x1bac17f8ac71166 0x8064ad85571346 0x1e9c4f58d7b0409 0x22cc2ab89a30402) (w 0xd844ad82ff158e 0x80639489db0dd6 0x81607a80ef0e9d 0x26c436f82010dc9)) (q (w 0xa6a100cbcd1ce2 0x3d4505429b81ea 0x80652e8200854b 0xb5a2a2c2071851) (w 0x188c13c8e050676 0xa7435f801f047a 0x76430888b10dc2 0x1c0200fc20705fe))))))) (q (q (q (q (q (q (w 0x1afc67142798f62 0x1f54100429d85fe 0x29145138d888403 0xcee0c3813685af) (w 0x35ea311ccc11af5 0x1afe17f8a13145a 0x253a370c55716c5 0x398473948b19b2a)) (q (w 0x151617f8544931b 0x33924e3c57d1165 0x14942b88579182e 0x156c4d189b1139b) (w 0x4545bb4a0b8ab2 0x28b4152874e945b 0x2762516c5251886 0x30a61008a0b9416))) (q (q (w 0x31566bd8aef13cd 0x1d62633c46f0911 0xc443a747598baa 0x5d4274817098eb) (w 0x5d61ac803a82e3 0x18603080570915 0x1d3a642c05f0915 0x268a644c11f022e)) (q (w 0x168c32c49cd939a 0xbc469187870372 0x145439b857b06be 0x16062c087488373) (w 0x19622d1c849028d 0xe9c2d147498986 0x11ac13447878da6 0x1932424ce5f04d3)))) (q (q (q (w 0x11b440f4c9385d6 0x10742148d20903f 0x17340d78ba10d4e 0x145439b816309c6) (w 0x394440f81b90012 0x6e628a87ed08b2 0x6e220ec5650b99 0x6e661488490af2)) (q (w 0x1442214c1c30075 0x144609d89bb0cd6 0x109433780ad043d 0x2cec41b8415135e) (w 0x7441ac8ac500b6 0x23cc3348b930076 0x2adc288405b923a 0x1c1442d8aa10dba))) (q (q (w 0x139c270803b074e 0x145439b85070386 0x1b3c2be88a711e6 0x2b62bd89a70dd6) (w 0x366c4978bab1a79 0x145439b82f117fa 0x185c236899c8387 0x1cdc0e1891d0a22)) (q (w 0x23bc4dd41c38a2a 0x145423784e300fe 0x2f1c02d899c843f 0x115c03f80571336) (w 0x87c2448491089a 0x16e28a87370af6 0xbc469186330c15 0x1b74423881500b6))))) (q (q (q (q (w 0x269c36787370386 0x328405681b50af6 0x6e461485590ae2 0x32ec223848880b7) (w 0x1222056c11f022e 0x2a0400a8019088a 0x145461980ad1cee 0x6e4614805b0796)) (q (w 0x2b617a8d9e80b7 0x29ea02dc57900b5 0x9f418c41b986be 0x28f20a3c3a5028e) (w 0x21020e1c3e307d6 0x15644cc811702c2 0x23dc1848bfb00ba 0xd64068832c843f))) (q (q (w 0x15644cc427d8612 0x27c420811f05eb 0xd6410f83b904fa 0x21d210fc03b0612) (w 0x9f61848359128a 0x16342ce8b771331 0x232c13e87191456 0x29ac1e683f503e6)) (q (w 0x156c4da821f11ee 0x1dda10fc03b00b6 0x57c0fd81b70a32 0x20404f843b1946) (w 0xef46388c6b0872 0x87c732872d0ba6 0x30a401d83590612 0x156c4cc421f80b6)))) (q (q (q (w 0x1aa428c81b684fb 0xfbc51b83f51516 0x1cb4611864b0b0e 0xd24595827c86b3) (w 0x28dc326855906b2 0x1c5c37b86c307de 0x16c3968c230c96 0x156c47b427d9852)) (q (w 0xd644eb827c86b3 0x1a9213ec05b07e6 0x139c37c870f146e 0x11ac1a3854b0d9a) (w 0x149449e85031ace 0x175c2c0855b0e5a 0x1cb413e81b90876 0x156c17a41b99852))) (q (q (w 0x6e602d81b9077b 0x161c56e80d70299 0xe1c1de856b190e 0x9cc325871681af) (w 0x34b206bc72d01ae 0x1bdc6dd8b971926 0x16c0dc80d70d82 0x359a06bcc290e5a)) (q (w 0x24f4054866f0dea 0x16c1de855b0a4a 0x10c461482e104fa 0x30a4396827d05c2) (w 0x2b742c381b6829b 0x10d402d814d077a 0x30a413e80d704d6 0x5362ad89a881af)))))) (q (q (q (q (q (w 0x15cc3ad85030765 0x160c40c8a5f0c66 0x76407383190f5a 0x156c48f89ab1152) (w 0xf0c1c486d3029a 0x182423883bc829b 0x275c0a6866d0442 0x87c61480d700b6)) (q (w 0x112c2b9800e829b 0xd5c1de8aff022e 0x2cfc2b186a10d92 0x16c0a686450ca2) (w 0x9f4396821f062e 0x35c4eb82e10782 0x386c4bf414d9852 0x2a4c1098ae917e6))) (q (q (w 0xb840a6835f0866 0xc5c06b83c313ae 0xd64614872d043e 0x12dc53140d780b6) (w 0x1e643e183ec829b 0x88639986768373 0x21f40d68517018d 0x92443087d10516)) (q (w 0x290c5768cf11182 0x98436f873d0dd6 0x18cc593803712b6 0xe6c0f485e9050e) (w 0xec2ea8cd512be 0x1b941b5894906d2 0x17545f785c883d3 0x1b7c2b8873c84fb)))) (q (q (q (w 0x2c22143c6e506d6 0x1b7c39e82870af2 0x18145cf84e306d6 0xa1e2ea86e5048a) (w 0x1fe458484c31055 0x71c4a78c1d0096 0x2e7c30284e3050e 0xda447285d5048a)) (q (w 0xa1e6d2895b0dca 0xa1c2f4871104f9 0x9f60f486df0baa 0x11f44ff8bf1129d) (w 0xc4c18d883d0f4e 0x149c5cf86cd05fa 0x36940e88245113a 0x1a4c33585e91056))) (q (q (w 0x1b5c1cd8d0f0cb6 0x1cc4010895f12a2 0x25240f4827d0e4a 0x17541b4836b0076) (w 0x7a637286df11ca 0xdb213ecdf1129d 0x1b9436f827d0e6a 0x11ec688427d83d2)) (q (w 0x358422b8d790652 0x2394143c6e50baa 0x368450d427d84fa 0x1c3432942e188fa) (w 0x20f43fc8b0908ba 0x14941708a7511ca 0x2d920f4c5d503d2 0x9f42ea81e9007a))))) (q (q (q (q (w 0x9f62b98b0883d3 0x175422b864f17ea 0x7a439389510e4a 0x2d1c51f41e98dbe) (w 0xf4400c42bd857a 0x1b7c3498d9285c3 0x39aa1acc5d51a1e 0xd661ac84030b76)) (q (w 0x2cb21c3c6570ac5 0x18dc1ac43c18dd6 0xc442968d2e86b3 0xf0e2ea82b518fe) (w 0x14ac1e5c34b0a9d 0x1f6c3728dc308e2 0x189c335880707ee 0xd642ea8d0f03d2))) (q (q (w 0x149453a8d0087a3 0x1754687855712ca 0x7a471d83d106b2 0xa3401e81f886b3) (w 0xf62e480db1a22 0xe0c5dc8261070d 0xd2c5cf8477001e 0x36c2ea86e5068e)) (q (w 0x117c37289c51912 0xd1e01e85d51912 0x11741c18e770e79 0x38ec36f86e5068a) (w 0x11dc3028347007a 0x19521a2c5d50c06 0x158c1e182611772 0xe0e06d85d50bd2)))) (q (q (q (w 0x163446581890c85 0xb3c3ad894b17ee 0xf0e48f89b112ce 0xe1c51982611771) (w 0xe0c26083c30e4e 0xd1432d86df1b4e 0x36c2ea803d068e 0xf60f483591c76)) (q (w 0x26821a2c6b719e1 0x7e401785d50d5e 0x172406d8d11051a 0x71c3938998868f) (w 0xe0c22b83468707 0x26d21a3c0db0dbe 0xf41a343c3867a 0x290a01ec1e906b2))) (q (q (w 0x159c69743478dd6 0x14c436643d18df6 0x17a40e8831b05fa 0x9943248c450bce) (w 0x1b5c56c88610eae 0x1d6a1f6c3c30736 0xc3c30183d108da 0x158c13986470d26)) (q (w 0x362c47b896707da 0xf464f84ff0dbe 0x36c01d85d51c76 0x7a461d835903d2) (w 0x39c2c3889e807b 0x124403e887c83d3 0x25321acc4ef09f6 0xd64663858d0ee2)))))))) (q (q (q (q (q (q (q (w 0x136c13e435988e2 0xd6409b80630922 0x160c66380fd03d2 0x71c4a78c8708e2) (w 0x25244a881a112b6 0x1b941b4803b14ba 0x297436f873d1876 0x15e42b88b0883d3)) (q (w 0x1f428b849108da 0x21843e8828b10fa 0x256c01e895317b2 0x25241b4803b0736) (w 0x7a46e3895f14ba 0x227a0f4c6e51876 0x2e2213eca130afa 0x30bc44f8099143e))) (q (q (w 0xf460ec823086b3 0x11b440b8c7b19b5 0x15d45ba8b0910b6 0x18d448a861b0b0a) (w 0xfb601e89530daa 0x1d5c18180e317a1 0x6c4493881d0e8e 0x13bc035844d0d22)) (q (w 0x1cc0a88211091e 0x20c41f6804108ea 0xf4443e889f0f1e 0x1e5457d83a70726) (w 0x255c08885f103b2 0x254c31a89150c36 0x23ac39e4041807a 0x256c37f81e90082)))) (q (q (q (w 0x270a020c5bb0dbe 0x1bac02042119062 0x1bac2be83588083 0x254439a8949059e) (w 0x254c37f86df0082 0x7a448a895b007a 0x1ca42bf836c8083 0x24546e386df12a2)) (q (w 0x1044af803d03d2 0x15443638da08083 0xd6623b85a7174e 0x1b921f6c11b1435) (w 0xd1418e40418082 0xfbe43f8040868b 0x124c23684511681 0x42c09b80630922))) (q (q (w 0x145c6ed891d0ae2 0xb1449f87710eae 0x2cb445e886110f2 0x64c3758a4317b2) (w 0xe9c3728361122e 0x248444d863501ce 0x2e2220ac9251232 0x31044b482cf16be)) (q (w 0xec36b83a70f2a 0x34cc62088a08867 0x10ce01d84331156 0x10d64558d331141) (w 0x10401e84330829 0xfbc01d857d03d2 0x170c66343ef97b6 0x1d5c73944158dbe))))) (q (q (q (q (w 0x15f456c88b310c2 0xcf462089710736 0xec36c81d91b8e 0xfbc43f8929137a) (w 0xfbe02081e9007a 0x250a219c3f317bd 0x139c672443b9912 0x331c16f8bd30aca)) (q (w 0x28e222ec52508e2 0x2bac292845d1912 0x11761f780411362 0x39aa22fc557134d) (w 0x7a448e847b838e 0x1041ae836107de 0x269c2c3875288fb 0xec1b08d3308f6))) (q (q (w 0x229a23dc93b06ba 0x12de4d383990b0e 0x155c4cd8d331532 0xfbc01e81a108f6) (w 0x1041ae803b08ba 0xdea23dc6e108fa 0x139c304437b81be 0x152c21d834b001e)) (q (w 0x147221dcbad0a9e 0x47403c84db163e 0x34745d6854b0896 0x11c46558a391ab6) (w 0x2b74466447d8d8e 0xec1cc8a991c82 0x11dc21d44c18342 0x13042b985831bf2)))) (q (q (q (w 0xd7422e81c9007a 0x10ee020847b0a4a 0x10ec06f8251170d 0x10ee23d80410392) (w 0x22f44288d671bc9 0x7a421d889b1c82 0x161c292835d0076 0x10ee020836108f6)) (q (w 0xfdc128847d17e9 0x72421d85730b06 0x1041b0847b07de 0x10ec1f78e6a8877) (w 0x10ee372804106c2 0x269a23dc5db0075 0x370223ec9651a66 0x2192260c39901ce))) (q (q (w 0xec30d8a9906f6 0x1b1c51c437b859e 0xd84701896689f7 0x71c1bd89988a0f) (w 0x378c01d8d33136a 0x259c69989b50a0e 0x1b941ae83610076 0x117421d89a9123e)) (q (w 0xf40f4804107de 0xb7c34b8d1c8083 0x23dc02086df04a2 0x288c3e441e992a2) (w 0x6741cd841105bf 0x19ec36f84ff11a2 0xdee28c8885059a 0x2e24678865b0f51)))))) (q (q (q (q (q (w 0x39c60a87e287df 0x2c3221dc39b0db2 0x11760a8884108b2 0x117444282df1c9d) (w 0x232c21d88a90bb2 0x13fc468839b177e 0x10433d837b0dbe 0xf44d481d912a2)) (q (w 0x259a0f4c1e91332 0x254402081e90c4e 0x247c61d895083d3 0x21fc01d41e983d2) (w 0x7a64a881e905bf 0x7a21bdc39b1829 0x2c220f4c0411b16 0xdb221dc5030a1a))) (q (q (w 0x2f1c12489150bb6 0x347466584511612 0x8040f4803d0876 0x253c02086e50cf6) (w 0x155c4a78cc70aca 0x18041e5443b83d2 0x34721e5c43b03d2 0xfdc34b880d08aa)) (q (w 0x14ac68782b5172e 0x1b7c39981e90d8e 0x10ec2388bad0082 0x1b941e5860888ab) (w 0x32ac40687ed0d2e 0x10ec2388bad08aa 0xf2e02086df0e66 0xa943638b971c11)))) (q (q (q (w 0x7a41e587da88ab 0xf2e02086df0e66 0x2792283c87f0875 0x9444364511952a) (w 0x14e423884791cae 0x1b941b186df03d2 0x393a23cc43b0082 0x1824441865b1c7e)) (q (w 0x38b41e68475196e 0x20dc1118e010d92 0x263445385d908aa 0x1bac724839b1192) (w 0xf44d3891d0ee6 0xf2c36f872503d2 0x1b941b185070076 0xf623c843b0082))) (q (q (w 0xf601e855703d1 0x106248869718c9 0x2e7c66d82b100ae 0x7a62ea803d066a) (w 0x1144111c4bb0911 0xa4614886588797 0x182434c82ad05f1 0x14ba156c4231652)) (q (w 0x27bc5a242f9861a 0x10ee31a86d5102a 0x12421e7c3cf0ebd 0x123c30484558972) (w 0x16343558a4888f3 0x141e1ec88768973 0x3f43908aef15f9 0xf642a5854f0b1a))))) (q (q (q (q (w 0x11c4304865b0a3b 0x2e94626452f807a 0x29cc5dc81e88acf 0x1b7c2ea803d066a) (w 0x11dc2d78e3c8aff 0x173c2b385de8b03 0x219c5f8865b1a1e 0x1b5c30d863507a2)) (q (w 0x159e4fd85c887a3 0x13d22d3cbe7181d 0x13d62a7860901fa 0xf419a84fb0881) (w 0x13ee28784928883 0x4820f4c1e9184d 0x15e42d481cb0032 0x110466388f906b2))) (q (q (w 0x72e01e83350a4a 0x2e021acc10d14b1 0x52287c3d91c0e 0x622e4c5790ae2) (w 0x362c2e4874f0ae2 0x172601d8a0d0af2 0x248445583a10815 0x219c3e889ef189a)) (q (w 0x2a4112440b90de 0x8a054c60909da 0x1cbc20588b30742 0x3132205c6eb07b2) (w 0x1b5431a861b1972 0x102c48b897112d2 0x170c2be80a90cb6 0xcd466d807f0b9e)))) (q (q (q (w 0xd9c36f8d81007a 0x371c143833d0dca 0x11342488d8b0392 0x2a623685010912) (w 0x25c44b2897d12d1 0x15f46c8840b1186 0x182432d83350b96 0x1244054805500ae)) (q (w 0x28342e4850108da 0xcf437283670dbe 0x362c0e48dc7050e 0xec6c081cb007a) (w 0x14045568e0a8153 0x11b400741cb8a16 0x169c2248cdb0af2 0x1b1c29385290396))) (q (q (w 0xcd46c581c90152 0x2a601d8d81007a 0x1cf20e5c45f0785 0x336c236800f0b06) (w 0x360401e83350892 0x1b1c37283670dbe 0x102e0e485290a4e 0x172623a8be7091d)) (q (w 0x104e28686970825 0x1f6a2e9c00f18c5 0xe241ac81cb14b6 0x6f44fa833107fa) (w 0xf419a8079005e 0x155c41b43fd96b6 0x343c33683fd0bd3 0x49601e8335024a))))))) (q (q (q (q (q (q (w 0x26644b384c71151 0x174c2c281250786 0x13fc2d884130926 0x172466d840b08da) (w 0x149429485330a62 0xcd436586c70a4e 0xd9c36f8d81007a 0x17a442041258dca)) (q (w 0x394a205c70d07fb 0x3382209cd810aae 0x16c645486d50326 0x17261e189671352) (w 0x642b985750826 0x102c228845707fa 0xf4236847108ea 0x49450686e506ce))) (q (q (w 0x15d42d883c28817 0x1782209c03d0ae6 0x1f244f588151aaa 0x186c0e88a610f8e) (w 0x26c417c83d9059e 0x22a427f87130326 0x173c22686df1a96 0xf419a801119b6)) (q (w 0x26a420980190816 0x259c6c0891f08ae 0x1c3422886e506ce 0xbe43be8cf48b63) (w 0xe24281866b0bd3 0x1b7c01e8a5b0e7a 0x3604372836712ce 0x325a300c70d0786)))) (q (q (q (w 0x337c39e82ad02ca 0x67446588850286 0x161c300817d0312 0x1b7c01e83350b62) (w 0x3c418680110816 0x115c4d484130032 0x1b941b389671b02 0x26620a1c70d08a2)) (q (w 0x50c07e810d0882 0x2a3a0a1cd81007a 0x2df448282770d0a 0x16fc5c08db1052a) (w 0x31240ff822510de 0x139c27a8609167a 0x22f400c83d70992 0x3f408a858d0aca))) (q (q (w 0x24740d08441198e 0xcd42f885db122e 0x1b941b38d81007a 0x1c3422b84510022) (w 0x9de5b6892c82cb 0x4940a1855702c9 0x11546ad41438816 0x9c402a85650c12)) (q (w 0x24743ff8441198e 0x1b7c6c081e90bb6 0x102c0928557141a 0x59601d80a90286) (w 0x161422e85050eb5 0x67445488850aea 0x43428741e98326 0x331c304899903fe))))) (q (q (q (q (w 0x136c282850309ba 0x9c601e84bb002a 0x161c46581bd1b21 0x266432d873d0d2a) (w 0xb342208609178e 0x221402a8057002a 0x12240a8849108a2 0x259c01e833504e2)) (q (w 0xa1c4d44151923e 0x7a40a885730826 0x50c0b289671082 0x494506840b1caa) (w 0x1b941b386df1b02 0x11e2054c0a90076 0x2e2202ec05500ba 0x9dc48b4125859e))) (q (q (w 0x25941d088a68287 0x2fc142809482a3 0x544c04095818a 0x6f6729899882cb) (w 0xf20f4c19316dd 0x640b242718b92 0x9de2ea856682cb 0x712142c0150ba5)) (q (w 0x259437586d507b2 0xa1e4cd89a7114e 0x89214ac3991cf9 0x19c45cf82451b6a) (w 0xc5c01e833509c6 0x16240b242458152 0x2c745ad42ad8aee 0x15cc2c1816487af)))) (q (q (q (w 0x229c1ec82948817 0x1a0c552441392ca 0x2b7c24785cf0d02 0x7fc1248c791026) (w 0xdb42c6865b1052 0x331c28e80fd0a5e 0x22cc6128c870dca 0xcd42f883d9052a)) (q (w 0x104c29283d705fe 0x13fc36c8587163a 0xf40548317038e 0x10c0cc806e8883) (w 0x4e4075813702da 0x3614546876f0efe 0x312446187b50f76 0x163465f822d13fa))) (q (q (w 0x321c663836d01fa 0xcd408886e50b06 0x25c401e82ff062e 0x115605480e709fe) (w 0xfa446185810815 0x104c22088a108aa 0x71c01e83d7163a 0x2a436c84ff062e)) (q (w 0x2cf46bd43d78b0e 0x3782220c86f0827 0x1c9c50b83d9052a 0xf436c83d70dbe) (w 0x102a1ebc6ff0152 0x26a429285d514ea 0xc5c36f87270706 0x22aa1c1c4ff0152)))))) (q (q (q (q (q (w 0x3f46b685870732 0x25a40d083d9190e 0xc5c0e382ff1336 0xf458e83830152) (w 0x15cc6ad8ca088ab 0x115c3278497048a 0x2a418b81c71ac2 0xdb413f86e50baa)) (q (w 0x2c7422a86e51a36 0xc5c01e83350706 0x102122c3d70152 0x374c6e18497042e) (w 0xf419a84710bba 0x7e2020c6df0dca 0x114c13b84bd170a 0x15fc13083870ac6))) (q (q (w 0x2a418b873d14ba 0x85e36f85d5048a 0x125c36f8e7b1a21 0xf419a87d506da) (w 0x9de37280a9062e 0x9fe2408697184d 0x5c010831305c1 0x9dc13f85a707fa)) (q (w 0x2e5c1b68da5164e 0x10410b87d5100e 0xcd42ea86e50dbe 0x8601e80a9062e) (w 0x9c4020c557050d 0x85e122803d0aea 0x9de01084710faa 0x181c12486970921)))) (q (q (q (w 0x1f541b682770c06 0x2a418b803d066a 0x28cc13bc6e50dbe 0x284c513870684ff) (w 0x229c55182878c6a 0x269c4d189651336 0x91439e42e1862e 0xe9c2ba88a88627)) (q (w 0xf0c48f89a90f2a 0x23221c1c2450152 0x2cd42ab89a718aa 0xadc2b5856502ee) (w 0x30a41c18d0f1772 0xc4c52e841b085a 0x2a413b827f08e2 0x1b940108245007a))) (q (q (w 0xa9213bc0190dbe 0x1e541d388a90a4e 0x2a41e1891f1352 0x2b5a13fc021048a) (w 0x88413583150a4e 0x11d4223827f1a1e 0x30a40e481651466 0xf419a87d514ba)) (q (w 0x9dc36f80a9062e 0x91434b873c8443 0x9fc687827084ff 0x11642498527054a) (w 0x11d41fe807b001e 0x1b7c010824508e2 0xcd4110836d04ee 0x1b940548317007a))))) (q (q (q (q (w 0x92457188e084e3 0x9c472a8607043a 0xcd413b822106da 0x1b940548317007a) (w 0x13742d38cda8443 0x11b439e860314ba 0xcd436f8221172e 0x482110c245007a)) (q (w 0x9c651c854b0b5a 0x8f213bcc551195 0x1e4c10081d90c36 0x9243dc836d125a) (w 0x12446bd81ff00c6 0x139c26d88d90c12 0x27044198b170672 0xf40548317066a))) (q (q (w 0x11c42a586e5048a 0x1ed4740820084ff 0x924466833f06da 0x12443758c5503fe) (w 0xce427384db0c12 0x2a417f8317066a 0x28e407e86e5007a 0xade238854b0b1a)) (q (w 0x9fc15b85651bad 0x9fe36384710a96 0xade4cd85e31345 0x22f4189c1d907a1) (w 0x22aa18ac8c9119a 0x2b1c44d88a70626 0x1bac01e80a905fe 0xe0e72388a88627)))) (q (q (q (w 0x2a418989a9123e 0x375c10b820114ba 0x15d4010822104fe 0x6c210bc2211bae) (w 0x18d4626861b174a 0xada0d8c9a9123e 0x216c2ab88170ee6 0x313449d42b78dae)) (q (w 0x2a452e81b1056e 0x19ec010827f0b9e 0x128c0778537089a 0x1b1c10b81cf054a) (w 0x1b7c122873d0442 0x258c46541b18cf6 0x315418a41cf9332 0x2a401e81cf166a))) (q (q (w 0x73e010822104fe 0x139c26d8e130c11 0x10b40e780ab02f2 0x17439e8a5d0836) (w 0x1b7c122867b0362 0x85c23684a50dca 0x2f1c2818c108363 0x2bac4d841cf88da)) (q (w 0xcd4100836d039e 0x1b940548317007a 0x85c010822104fe 0x73c0d88d4a839f) (w 0x9fc0e58245042e 0x6c601082450442 0xf2c2c284710081 0x114425d8d1c8083))))))))) (q (q (q (q (q (q (q (q (w 0x9141e1845f039f 0x10401e42178362 0x29740d88021048a 0x88603e84fa8083) (w 0x884442819d16c1 0x29744b3839b08a2 0x1b5c0d8803d0082 0x1b92020c0a9042e)) (q (w 0xf419a822186da 0x9fe02080a9062e 0x6c405485850705 0x247c01089a9042e) (w 0x9fe13f82010082 0x6c401085850625 0x85c13f82010082 0x10411081b1039e))) (q (q (w 0xf40548317066a 0x25a431989788043 0x1d5c43080990e06 0x15f44508a13074e) (w 0x362c36b82ff12e2 0xcf437580a9007a 0x22aa020c2450042 0x15e449987b504c6)) (q (w 0x21dc45380df165e 0xa541cd8d8b0afa 0x8419e86d707b2 0x271c01e80a9048a) (w 0x362c02083d9052a 0x8419e86d7007a 0x8201ec0a9048a 0x59201ec03d082a)))) (q (q (q (w 0x39c401e40418a16 0xe6c28340218042 0x1c0c5138d94807b 0x26607383a70dae) (w 0x2e62054c3690075 0x383c36b86eb1a0e 0x30ec01d895512b6 0xcf451080211b02)) (q (w 0x28045ec41b18b1a 0x22b2110c791042f 0x941ec8aa31cfa 0x91601d86d70042) (w 0x22843c883a71a0d 0xec36b824512d6 0xcf43758a210042 0x9142e18a4c848b))) (q (q (w 0x3672131c1b10b1a 0x292c1d0886f0fa2 0x98c4b888b307b2 0xcf42c68a210362) (w 0x6c66c5857b0afa 0x1a343f082750831 0x20d46478d0d1a52 0x217467689ff102e)) (q (w 0x3134508885510b6 0x18d432e82330ba2 0x2a02131c6eb0c1a 0x3c44c2427f8ae2) (w 0x944a942b786d2 0x26431a89688627 0x35ec1f48370862b 0xe0e1ec8c9086e3))))) (q (q (q (q (w 0x362c2bc81c904fd 0x1f5c5e5427f9c7a 0x25543fa88c11266 0xe1e61d802112b6) (w 0xf645978295114d 0x1f4459e88a5070e 0x9fc1cd885710c2 0x14042be8a210dfe)) (q (w 0x15c40b284e508c6 0xe1e01d86d70af2 0x2dfc31e863b14fd 0xe9c07380990b2e) (w 0x25244b888a1048a 0x1b5c1c3896d12ca 0x9fc61d81110076 0x288437586ff0362))) (q (q (w 0x15c40b284c90afa 0xbec12d42458af2 0x2dcc14480950456 0x14dc69d82b70906) (w 0xda444b84b10946 0x30ec5108021048a 0x14042be81c90dfe 0x15c40b284e508de)) (q (w 0xc5445042458af2 0x1b7a144c94912e2 0x21f2122c2450b96 0xb8215bc95b0516) (w 0x2cf415b82ff165e 0xe6c56c88610fa2 0x1bac37f86d70512 0xb860c988708513)))) (q (q (q (w 0x254c17dc6d51171 0x296a18ac95b12aa 0xbec4b4438785c2 0xc541c3896b12e2) (w 0xe240ae8d5901fa 0xda41868a77169e 0x14d425182890076 0x4ec3f6807d00ea)) (q (w 0x30ec01084910912 0x1d3a144c1c90dfe 0x9142948531037e 0x594280828908de) (w 0x28842be85790ae2 0x361a122c1b104fe 0x241c664428988ce 0x21f415d808717fa))) (q (q (w 0x6b45c4827502b2 0x1dec4ff8e7301ce 0x253c44f88c10fa2 0x9f4430885512ae) (w 0x1c145b083dd07be 0x2a8c070816f06f6 0x5f428a86eb0222 0x294a0b7c03b0dae)) (q (w 0x1c24031863312de 0x1d5c3b78861026e 0xe9c0738a130f5e 0x22845e483f705fe) (w 0x1b5c0b789651292 0x5f42be85710076 0x34ac28a8a4d0af2 0x288437582450e62)))))) (q (q (q (q (q (w 0x5be0d8827f1876 0x16ec0b7857b0785 0x45408d880c82df 0x114c7188d348363) (w 0x13dc1d642458a1a 0x18345ba8a1110aa 0x1bac2e8865d0c6a 0x27a213ac6eb0aaa)) (q (w 0x9f6165863903ba 0x28bc49183710075 0x841b083670402 0xeec01d427f8db6) (w 0xc561b3803a85f7 0x1bf21b3c5090765 0x33e4434436986fa 0x1b9a1bdc735035e))) (q (q (w 0xdec45e873504fe 0x135a13fc57b125a 0x188c48a437b8c1a 0x1b9466c83610076) (w 0x31321bec27f123e 0x9d636a82751402 0x226c15280ef0095 0xec48a82ff158e)) (q (w 0x365c3728cd906c2 0x311c37587d51252 0x2474292837d117a 0xdf613f891f0aae) (w 0x155c1be82751241 0x8449189251232 0x1f54494827f123e 0xdf62208bb084ff)))) (q (q (q (w 0x9fe13f8b1d1259 0xfa40cccc490331 0xeb626f8a7e870f 0x247204fc09f0075) (w 0x156c48f43b38ab2 0x9fc2ad892a8777 0x211c4f78c4c8797 0xf5e13f8d8c87a3)) (q (w 0x24742928c1710d1 0xf2e1e5891f07ae 0x15421ebc6350c15 0x34642ef43f7822a) (w 0x3d456d43fd8c72 0x2f4c2e087fe882b 0x389a216c525097e 0x2112220cb510aca))) (q (q (w 0x24845fc80271052 0xf2c48b867b1b2e 0x156c556891e88ab 0x2d0222ec0550916) (w 0x1ffc216802d11d2 0x152c5c385c108ba 0x2452216cd130a4a 0x116465d853508aa)) (q (w 0x163446e8565085a 0x344c07e85250a96 0x1f742648468885b 0xff449687991bca) (w 0x34521fec925189a 0x115c6cb848f00aa 0x17cc15983fd1242 0x355402885f50416))))) (q (q (q (q (w 0xec4378b3d0682 0x2a1442a8813105e 0xf64414851d0a3e 0x16342928539122e) (w 0xf2c68980fd1c7a 0x24ac01089230cba 0x2a5a159c463085a 0x11040c483df10f2)) (q (w 0x245c08e8c89117a 0xf2c71e858d1a26 0x84491865d0cf6 0x24521e5c42d1256) (w 0xace23183cb0566 0xe6c07bc0f70075 0xf2e48b86ff0286 0x1da435289ff0ec9))) (q (q (w 0x1b5c1cd8c0287fb 0x1f62216c27f122e 0x99c1358d350dfa 0xc740e882fd06ae) (w 0xf3421687570632 0x4745bb858d19d6 0x127c0108ad5122a 0x392445e86d70736)) (q (w 0x37c13f8917125a 0x245c0d08525097e 0x1c343ff426784fe 0x14942288161188e) (w 0x16140a1426b8076 0x279443787d1114a 0x24b445e83df0b2a 0x99c135827f122e)))) (q (q (q (w 0x2b1c4ff8a6684cf 0x28f438386ed10aa 0xddc16286890d0a 0x68405c862f0822) (w 0x1d42135c4f10dae 0x9ac2df442d8dae 0x22400e80b10b1a 0xddc16287a10eba)) (q (w 0x1f24317828b0822 0x202c0ac8155085a 0x217c05c889b0eaa 0x249448c86d70b0a) (w 0xf2c06f84af11ba 0x245c0d08525097e 0x33471b408984fe 0x9fc48b840d079a))) (q (q (w 0x9ac5ff87c684d7 0x3e468a80b10b1a 0xf2c0d080890076 0x99c4948525097e) (w 0x84491892d11ba 0x226559827f122e 0x22f445283df0a21 0x359c2c68b410b5a)) (q (w 0x149413f891716ee 0xf7c2ca851084cf 0xe0c01d426b914a 0x46c08e8d15122a) (w 0x99c07e826b117a 0x9fc1e589170342 0xea133c089125a 0x99c559426b96aa))))))) (q (q (q (q (q (q (w 0x9fc0d0891684cf 0x15942d78b4086ef 0x2a0406c81028797 0x2ddc6c18e3d0ffe) (w 0xe242f4444191ba 0x154070803b0ffe 0x139c24883df1c92 0x2a0445e8d67141e)) (q (w 0x11042b283cb1682 0x175c36a82631252 0x2e1c6cb84591242 0x249429c83770a4a) (w 0x84491892d11ba 0x99c044827f122e 0x99e186803a8113 0xc361cd86d716c1))) (q (q (w 0x2c921bbcb4d0075 0xe640e2819b0d6e 0x1874013419b8dae 0x7c60f8803a8797) (w 0xea0f2c1e50075 0xcbc01d432b8656 0x11064f0803a865f 0xea22ac9e30075)) (q (w 0xd7401d432d865a 0xee61dc803a86bb 0xea198c3310075 0xc5c07d43338666) (w 0x3ce079803a81f7 0xea076c0ed0075 0x3e401d40f181e2 0xca6194803a81f3)))) (q (q (q (w 0xea1b2c3650075 0x281c01d41eb83d6 0xd6e1ad803a88bb 0xea184c3090075) (w 0xc2c01d4325864a 0x7b60f6803a8617 0xdb20fbc1f70075 0xc5c0fc436d862e)) (q (w 0x7f618b81fc83f3 0xea1e4c3c90075 0x2cec01d43c7878e 0x11a65a9803a88bf) (w 0xea23cca910075 0x2c0c01d43b5876a 0x125e5a7803a8903 0xea257cb790075))) (q (q (w 0x27cc01d43b7876e 0x135e605803a897b 0xea278cc090075 0x29ac01d44f58f6e) (w 0x13ee5b5803a89ef 0xea283cc510075 0x283401d450b98ae 0x144648d803a8a1f)) (q (w 0xea28fcd150075 0x20b401d43c5878a 0x336066803a8a5f 0xea298cd3b0075) (w 0xc5c4c145639ab2 0x5860b0803a8acf 0xea258c4b10075 0x329c01d457f953a))))) (q (q (q (q (w 0x16c66bc803a8b03 0xea0e3c317038d 0x53c01d45c1953e 0xebe1d7803a829f) (w 0xea2e4c3171c35 0x1c3401d45d398b6 0x177653b803a8bb7 0xea01ac3170069)) (q (w 0x6ec01d41f383e6 0x178e18b88428377 0xea06ac31701a9 0x36c01d45e99c72) (w 0x17ce5fd803a81b7 0x12322fac9350075 0xc5c04e448d862e 0x10e621c803a813b))) (q (q (w 0xea17cc2f90075 0xc5c56640818102 0xee0de803a862f 0x6f62e8865d191d) (w 0x70e2cf85990385 0x20d442289ff0cc1 0x44c41b4601909a 0x284c45346038232)) (q (w 0x15d42c281648c0b 0x161430289a68c0f 0x17bc4cd46058b06 0x74438a82ff17a2) (w 0x266c22b83890632 0x2d8c17f837917a2 0xdac48e83150806 0xcfc70284aa8c4f)))) (q (q (q (w 0x2f445d544ab85fe 0x100c5b182ff06f2 0x18de1b5891d062a 0x19742fc85cf0bd5) (w 0x74460389a30c2a 0x24742018b63040e 0x2094010899d06d6 0x18545f246398f72)) (q (w 0x18e418f82010d5a 0x266c010899d040e 0x100c5b182ff17a2 0x20941b5891d062a) (w 0x36bc11e46398f72 0x7e2321c6150cba 0x190c4d18c07146a 0x75c035831f0d5a))) (q (q (w 0x844ce8207003a 0xbfc5e8899b0e52 0x247418a840316c6 0x261c5f1401d86d6) (w 0xe4431c84aa8c8f 0x26741038977133e 0x100c5b1872b0042 0x741b5891d062a)) (q (w 0x21ac73384aa8c73 0x17e44138825167a 0x197431c831d0d5a 0x7432389a30c2a) (w 0x2f444cd86270c6e 0x267c45383790e56 0x81c18a82ff12ee 0xdac48e840316c6)))))) (q (q (q (q (q (w 0x763948021133a 0x189e3da8587151a 0x8f200ec5870039 0x1e4c10086150262) (w 0x189c19f801d0f5a 0x2d8c103831505fe 0x26741b5891d0806 0xf84485401d8042)) (q (w 0x404084801d0c6f 0x267c3138b07067e 0x81c18a82ff12ee 0xdac48e840316c6) (w 0x29c200ec021133a 0xb04035862787c2 0x185411d823d0592 0x1e4c4bb899f0402))) (q (q (w 0xcfc0808b070f5a 0xc5417f87a713d6 0x26741b5891d040e 0x18dc2018b630042) (w 0x2c1c19f81010212 0x25dc4cf87a713d6 0x2d8c103831505fe 0x26741b5891d0806)) (q (w 0x3a4538423b8042 0x381431b83e1063e 0x40410382ff160e 0x173c2fc41098212) (w 0x115c302865d1342 0xbfc19f87b9104a 0x100c5b18207062a 0x185433d823b003a)))) (q (q (q (w 0x2474010899d0402 0x56c49942c986d6 0x106c303860502e2 0x3f4100867b0dbe) (w 0x229c1648359034e 0x744d3823b1426 0x100c5b1831505fe 0x2b9c53c8d4e82e3)) (q (w 0x18160748c0086b3 0x8f43c689eb0211 0x81c4bb899f0252 0x26741008615148a) (w 0xc7c1b5891d0042 0x8ec00e89a70dae 0x100c5b1831505fe 0x1514164899a803b))) (q (q (w 0xc54010899d003a 0xdac48e840316c6 0x740b88772803b 0x12aa00ec31506d6) (w 0x75c0e98b0707c2 0x4a600e86e68213 0xb1456f41718e6a 0x26243b0423b8416)) (q (w 0x1d0434684d306e6 0x20d442389ef0b46 0x21144ff8e5b109a 0x1bac36786dd0f8a) (w 0xf8c1f58b148593 0xdce2cc859f1002 0xf8e0398b511325 0x12ae3b3842d0f91))))) (q (q (q (q (w 0x10b2269cd651ce5 0x10231bc6ff0286 0x1b1c6a740418a02 0x124c02c84b10376) (w 0x17b20ddc5db0912 0xfc29b8037806e 0x176c4c981f701f2 0xe940ee8c8c807f)) (q (w 0x1c4c16e8b3e8a03 0x16dc133845d076e 0xb76495890d0922 0x276424881990b65) (w 0x4141f4847b05ba 0x10c04b806e8333 0xc7409b816d0746 0x1dfc5e8804381d6))) (q (q (w 0x1eec09c8a8d0ede 0x39c6bd8d850f6a 0x11640cc82ff0db2 0x162c54084db0a6e) (w 0x2c7c66783e9020a 0x24344c889d111ae 0x16ec2b2858d0a4a 0x365c4df88b5032a)) (q (w 0x12fc61e406f934a 0x1be4d2852500de 0x5844c984730911 0x12ec4ee8acb01e2) (w 0x25e29a89a50b06 0x27243b489eb16b1 0x16dc02a8c87026e 0x18c082890d0946)))) (q (q (q (w 0x3c46698d7a81d7 0x414031802d01d6 0x235c26d848b07d2 0x25c61e88ff1502) (w 0x269448680df0a6a 0x1bc04bc1950aca 0x12ec47f406f916a 0x27c40e040eb8aca)) (q (w 0xb761038b668333 0x1b5c54689ef0689 0x6fe22c81be868b 0x1176256867b02c9) (w 0xe9c36e842d108d 0x30a44b844ad81ce 0x15e4134845c8a6b 0xa402242698ae2))) (q (q (w 0x27bc118843b1896 0x200c2d040458c6a 0x20ec38f85610a46 0x9a44a7445d93fe) (w 0x168647b8adc8ac3 0x211459e89ff13f1 0xe646b645ed909e 0xe6c25b463985fe)) (q (w 0x266a323c965096f 0x7445388b9b1836 0x2b5418d80df01d2 0x19744fb84a70d56) (w 0x2b841058977133e 0x267417f8d6d0202 0x1f1c4ff89eb0042 0xf6420687c9151a)))))))) (q (q (q (q (q (q (w 0x146469e877c8203 0x1d9c72789a31106 0x7e418c8a8d0f92 0x17ea105c91d03a2) (w 0xc64231822f046e 0x1a6c20887570276 0x268c3e4882110c2 0x269c255842d0e16)) (q (w 0x17bc2e786330e22 0x115c010899d15ce 0xe4105422f896e 0x247401080df045e) (w 0x82e22b84b70dbe 0x2e6c004802f19cd 0x115c010820b062e 0xc6e237813a8417))) (q (q (w 0x130c00a89330a06 0x1b7c2f388370e22 0x2e6c363852703ee 0x7de22b85db1a9e) (w 0x269c0a88b1915a5 0x17bc36f86330e22 0x1b941ae8329129e 0x7dc07b88a70326)) (q (w 0x26620fbc4570806 0x64c0d088a70afa 0x8be36f822f0c93 0x24743ab8c3b1161) (w 0x12dc385822f10c2 0x1c444d3801d12ca 0x17bc36f86e50c66 0x12ec0ed422f88ae)))) (q (q (q (w 0x339c249848f0bc6 0x76e3728021049e 0x82a326c57d114d 0x25940edc1db0c92) (w 0x8bc22b86e5003a 0x76c5cd420b81be 0x1b9400e89650416 0x744b281f708ae)) (q (w 0xf643de41db8dca 0xec39889a303ef 0x2a416f891d129e 0x259436f8021133a) (w 0xee4cd86e5003a 0x1c9c398847d1345 0x161c1bc8a988417 0x26640d0847d096e))) (q (q (w 0x266c01d891d0416 0x744b286df03b6 0xa4c561422f8dca 0xc9c32d88370d46) (w 0x1f8428c81a5191e 0xaf42aa82bb1106 0x219c2ec84111c9e 0x2cc445387c91042)) (q (w 0x39241cd898d1192 0x268c39289a70dd6 0x267c1b681a1045e 0x18443b985d112ca) (w 0x82c4cc8021133a 0x76c4cd803b123a 0xee36f86e5003a 0x2a0a0f6c1ed0bdd))))) (q (q (q (q (w 0x38bc2494185830a 0x85e10b8d0c8417 0xeac35b8d8f0b79 0x20942de422f87b2) (w 0xeaa149c7b90756 0x338a15ec20707b2 0x532149c2070526 0x177c5328b9301c6)) (q (w 0x5362e8860f0da2 0xeae2ad85151331 0x162a1d7c1af075d 0xe9c216447d8976) (w 0x19262828bd6896f 0x162c6eb86451055 0x19462ab89a48c9f 0x25420edc1db1349))) (q (q (w 0xe9c0c8896716c2 0x22141008c3b0dae 0x155c4d989b51152 0x146428a867b03b6) (w 0x1fc2e48551077a 0x15942b98d4f005a 0x1464281864f0a4e 0x123c24484bb0a2a)) (q (w 0x15cc32744bb88ae 0xbd2289c5130b06 0x5ec46446538af6 0x267c20683cd01fe) (w 0x1cdc49840ff92ee 0x20c07f896502f7 0x64409b8159010a 0x220c2e280d301a2)))) (q (q (q (w 0x24740df807d088e 0x1f2442386dd0c2e 0x10b44ce876f0eaa 0x207c27084e510be) (w 0x229c4d38ca1074e 0x1b4c22b8e2b06f2 0x23bc03185710a2a 0x353c016807e8107)) (q (w 0x5ec2e6809d036a 0x23bc28a845702c6 0x2ec35340858e6e 0x156404140bb8b9a) (w 0xef42bc855b0ca6 0x2746a740838976 0x27622b807b005a 0x3fe2c684cd0d45))) (q (q (w 0xa040bdc24d03f1 0x39cc3d389ff01fe 0x162c69a84c303a2 0x2742e48b770aca) (w 0x144c4da8d97090a 0x20c13484bb1152 0x3445bb40ff8ab6 0xd2c12b41bf9b2e)) (q (w 0x2646e7895104ba 0x18cc34e86eb0f0e 0x12a401c85ef16ee 0x124c23e8565037e) (w 0x144c4da88a901fe 0x20c6cb826908e2 0x12ec22b8e2b0ab6 0x1654658895c8107)))))) (q (q (q (w 0x65437581990132 0x1b7c4ee89b3116a 0x13bc5bb86330d36 0xb401c84930bde) (w 0x2c41348d9708ae 0x263207fcd971c56 0x15942c58d3503a2 0x7e20dfc2690a26)) (q (w 0x34d437288d3048a 0x27740df88b4848b 0x34d4249802f048a 0x3fc2b2858b08fa) (w 0x115c13484710a26 0x1c2a07fc0830976 0x1d5c35188610c66 0x25cc0fc8e73049a))) (q (q (w 0x352c27180850efa 0x339c23f8485013a 0x22d407f84bb08ae 0x6fe04189dd03a2) (w 0x6fc236890f1be9 0x3fc04189a50976 0x1df40bd86a2837f 0x316401c84e319ce)) (q (w 0x25fc3228def038e 0x12ec22b81bf0ae6 0xe607f8083134a 0x5ee31982bb0781) (w 0x5cc4338b8b11ad 0x39c2e5842d0dd6 0x1bf874e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,224307217989731),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,55314223014629288371585052),(14,1121513967912951894),(15,287235942837641611328084156457),(16,2040039),(17,4501500985682296234013),(18,4612194981814492127285),(19,206716307046501),(21,7674638256168252850309),(25,7674566192526900969608),(26,92370050850869),(27,76171182104317344890519693),(28,74962293178165571682877493),(29,136903560331350),(30,4612194960923100094484),(31,5111781310923705163894869495578676),(32,131956496613585),(33,1038075614322567142851664483102538892321925097816324424594128961175570),(34,4649875534353193507883145869301121670392905757),(35,3991983132392807325053001755931206494487461892),(37,80273342496881),(45,1013416031312355440),(46,1040451373978804359),(48,114362363994247),(51,10920940922624901677063),(55,74961628766591402369531959),(64,76473450290564718335901748),(65,8892362053613572268085),(66,4888630236117429018748165324587061),(68,9298280527665604337704),(72,72845344589573134576918664),(74,515044717463179285298995593348),(75,614085662597662351179272085533),(76,4612235516959246426141),(77,389300641935232441916208542080267184160785),(78,125903276384309),(79,846777896961876020),(81,4422080338314117699579800034803847),(84,136901614182452),(86,72846082603469412171366536),(88,999917325649092740),(91,4503172830366779974592985813885070),(92,4612208498110932295712),(93,633898146676410093217783095433),(94,52896666541324006669254792),(96,1616852743728062486),(101,15237519568823499931710),(102,1121500773101920308),(106,85771907293237),(107,1139516820878729328),(109,127008962437172),(110,968374535534575763),(112,4612208471722452025376),(114,262463238002875734110222065670),(117,1117015317161820280),(118,86321663205428),(120,10000425012),(121,86321663090740),(123,10537312308),(124,10000310324),(125,702643465285042229),(127,8892362086050641788981),(128,5050849863801407615181439443050528),(129,124259512238227),(132,767554863326373502959562833957),(135,1396163717401862163),(136,1491011),(145,963857191810539654),(146,11806479219254303727645),(148,1153058408167383126),(157,15369633990),(159,4612231011163213062175),(161,9298023796647515365416),(162,8523364144837630902408),(163,114859316620755654112813076),(164,623979815212817127169307402387),(166,7221300426538000992690078512087046),(167,421988520639291050457201501006548221460502),(168,7896071240446439505981),(169,495449289687171103),(171,1787965339640979460),(174,1135012671898615963),(176,14429495348),(177,1035950524204638342),(178,131956026753228),(179,128456817451803495891394601),(181,35063018219430295808540720),(183,16711950505),(184,1121520016636256342),(186,106115288719412),(189,8744553896796211290144),(192,47189743978921096183509524786616369169),(194,4612122911575399194653),(198,3568263527607189246879915393821370851401130001),(203,11806208975237504278545),(204,37782510954689810357551133),(205,37782510824075525559132180),(209,11806353092076122742801),(212,13208377720165559099433),(213,1391642524783001622),(216,7932964730244871258176),(220,262462633466165444101101944862),(221,8855468594057616572468),(222,886463599752063460756744224846),(223,23478135648323265350506390482703013922462255980573),(224,208915598319645),(225,32040039443471537736613919),(226,37783433390982034291671069),(228,1966243),(229,138555176960124),(230,4612194981816908087344),(231,15503909069),(234,37783433323410446352719904),(237,125908443660374),(240,10773132750418941878276),(241,10773348923201055662084),(242,95119098552372),(244,562985691240513565),(245,92919806599220),(246,1062975419295539252),(248,95118829854772),(249,8449478085502699847732),(250,111234310031324049505558573),(251,4169428086949677555753),(252,774711505958502453),(253,1026915284316102788),(254,1026915284114505781),(256,16711688304),(258,131951932645510),(261,1085487370118168709),(262,943345372953688209717109497897),(263,262460819745340580137078677510),(264,125732897434907099368128553),(267,4612194981816908103740),(271,869295341517537332),(272,4612194981816908365884),(273,13758939332),(274,819750800968704134),(275,33249260523574189116170278),(276,1035923583082487942),(277,1035927981531652230),(279,4058752127206559244326),(280,15385147566807795408932),(281,13245325257006199382081),(282,7181353014),(284,123160269340830),(285,34155954726156674057756704),(289,562997786539589663),(293,37783101291044110716018729),(296,1040449724644516002),(303,436884902009806879),(305,309520072839555491821335003201),(307,12013690932),(308,1843415),(309,1121500773102043188),(310,126035128889807458126962729),(312,571994494771515404431431712902),(313,102266259734690),(314,309519165886922851918858076226),(315,67705675632549262289985589),(316,2535603292888878169754539267489812),(317,1032479776160504647003449081901),(318,287236245327359959558202499117),(319,136902151045160),(322,981900731069595794),(323,37783101282014371338666013),(324,153825244208511947824550666482823995916327),(325,1441214007528095761),(328,1135037413527748797),(329,33249297426074484062199849),(330,4279937393164946939933),(331,170427993702431),(333,14429692037),(334,3800484176835083935785),(335,13208337187768711503919),(337,114852565098911131977130029),(338,14094147717),(340,105016045478050),(341,9298240002969432629444),(342,139104328728733),(343,4058747622507218919465),(345,968366286445273128),(346,1040455773166428295),(347,96722920826060015942467638),(348,544994935452770372),(350,36876296250373396387782697),(351,1134993975838253151),(353,13208364209366676987945),(355,72845455256526777952116878),(356,309521583996848027255427629122),(363,4612235486722341052457),(366,37782732185003310696439840),(367,16711606324),(368,85771571175457),(369,72845455265533977341075592),(371,34155954888307702462160927),(377,11363649245956354228265),(378,123159664599136),(379,257522660409538627833044402184),(380,103365100068916),(381,106115556941876),(387,4612149924926826389545),(388,12282388532),(389,12550823988),(390,562985691240636448),(393,564555668651120852798290796597),(394,136902151184436),(395,1031416683577770037),(396,1387141674136010772),(397,125908041719943),(401,14130714927699797540944),(402,101716839407668),(403,7674638256169058181253),(404,101715899752500),(405,846777896962129972),(406,846777896961998900),(407,828760198978109492),(408,846774597487591476),(409,846777896022474804),(412,118211594543263),(413,10330316304961767612424),(414,138555177050236),(417,309519165813135867924619509791),(418,126035128867268016761905172),(419,563009331411722271),(428,93095737737041177718726706),(429,101717107875892),(430,136901614297140),(434,106115288604724),(435,626470506366829754536063942801),(436,138555311210685),(438,864792845495894069),(440,4612194981813821022239),(441,4237311749011144477127889428974987133825048607),(442,1396149423549374486),(443,1121499673590276148),(444,963856087936049173),(445,13134644792563942072388),(446,495449289016123423),(447,1693422187489140777),(448,138555311210687),(449,4611978782643293782038),(450,14020088513050473570349),(451,279803768797857197765966348305),(454,13960249479),(462,11363716799951167463444),(469,1085485171967205462),(470,33615797800456339924670013967238978609166273667116),(471,72846082535910471099473972),(472,869298643609600157),(473,117659019452456),(474,851275997957562420),(475,1139514621251829812),(476,106115557072948),(477,123156577591336),(479,4612194981816908087334),(481,138555176222816),(482,6789203555527171481652),(483,139100905906228),(484,139100905775156),(485,206716307021865),(487,4611978784842451255318),(488,207266331369573),(490,13959757895),(491,4612231017761558298725),(493,1157564208629153856),(497,74961075553434672305348728),(498,4464580473187998277652),(502,1040449725516734599),(503,63144820767606640187875270311375446045),(504,869299742987010207),(507,999917328065093779),(510,5699990996772721935659612351742014),(511,37783101282017120587538480),(512,105015575683230),(514,1589837746255224926),(517,16980508878),(521,238047958835231),(522,756691059061342248),(524,1819512527936544812),(526,1153045214363517088),(527,36574286156368385428193288),(528,107599010140683813456879657),(532,77380144655275139454468148),(534,1878069768117198868),(537,8523265057949247488175),(538,564558692109422070631152033820),(539,633883637574033570398586331237),(540,633901773564405265465680855092),(541,15385147569556574478404),(543,1612350795985772611),(544,828757449729155124),(545,563001634629001245),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(551,32039854985043497856811012),(554,855785096552300596),(558,562166743233328240897243200293349124980754),(559,846777897297674292),(560,1135039062862479556),(564,1121499673590530100),(572,9334881264244320411700),(573,1026874047126208553),(575,1035945575865442438),(576,1121496923536261172),(582,76171182113334439884161077),(586,255035295425001063863829135382),(587,828760199582089268),(588,15053020595190753755202),(590,923326993851793540),(592,7261652348471514111895649307656295),(593,932334193106534532),(595,210014103412795),(596,986377388634980484),(597,309519164374096156698660306964),(598,4612231017760953901085),(599,623979815286658157105034461236),(600,896305396288897076),(603,1878069767647240212),(604,1720497661054296119),(605,8892362076704792952885),(606,7084378487251285475380),(607,14094540948),(608,4169419059958408093725),(610,4612194981816908103728),(611,562997786539647005),(617,1607853790005067805),(619,828762948495392820),(623,111225344864159682825822285),(629,932353987671367816),(632,8449437545956878884916),(634,968361341596360756),(635,869299193969295412),(637,869298094457782324),(639,16980582641),(640,4612194981816908029997),(643,74960485212600413229056052),(645,869298094457651252),(647,14093951028),(648,58337607596433072041746484),(654,64987511328570479873548341),(655,756686660007526440),(657,1787978535861379090),(663,81922609283100),(664,7268863942936511954996),(666,16107044928),(673,108202919607636519708975187),(674,3800484172986658922518),(682,1720442134777831503),(688,123707272642614),(689,84672462872628),(691,8449559153043764707381),(692,1769950940997263366),(694,1017936126030790834),(703,828762946817654836),(704,475426708082676179631124676660),(720,9335061425823346319456),(721,4612231017761222754364),(722,9150598493085333971064),(723,127008761315463),(728,125909249073204),(729,1116968032187777040),(731,9150242661430939549736),(734,13208422760010325221414),(736,9335083926778113228852),(738,15369142419),(740,702644564997996597),(745,136904298733620),(747,15436906723),(748,100615985537171),(749,13154541620),(750,103366442246196),(753,120409677684789),(754,107599010140684363212816420),(756,1031425481684066356),(758,1697908740256423958),(761,58337423106472138188800052),(762,828762947891413044),(768,13909408043659810168880),(769,7896030709700805820502),(770,11363716796102272688133),(771,16107815069),(773,563016481660305512),(784,37783396497502685583171678),(785,563003283426680863),(787,421967749342159461133819238505585504829444),(789,13577312605488242360365),(790,15237519568273140015145),(791,11806479210458210877493),(792,10920981455571303825425),(795,1032500027402157290497568473108),(796,19647332212729982784610326),(801,34155954874767764374192136),(803,963875879145414709),(804,932352884737114247),(806,123709420126236),(807,72846230249493343875203228),(808,136353804124257),(810,138003139313814),(812,1135037413527748780),(815,108203030288100962167283753),(817,1720442135448510495),(820,13134545706772720951337),(825,1080995317578129614),(826,131957436235950),(828,131407076245678),(831,8191322758107861598354),(837,6004187518583481351833409825325064),(860,108207052178212438181470291),(862,1441214007528054801),(863,562980193548099613),(866,1396149973036711967),(887,1711436585662644283),(889,108203030288100962167349295),(894,138555311210682),(899,208915598770236),(901,1711436585125814325),(908,8412724196295184293984),(917,11363433064927097757716),(919,1720442135247331383),(929,170427993604127),(930,1751958533056086060),(932,138554371768492),(933,14942159966418610831366),(934,1842008532686258180),(935,131951194325124),(938,3514653),(939,3547445),(940,9298240004069145493700),(941,1008926177124515936),(945,711654507393851420),(947,11806425149670160670752),(950,3449113),(951,3514649),(952,3547417),(954,3318043),(956,1724914395572043808),(957,3547421),(959,3514655),(960,3547423),(962,3252517),(963,4612231013362907389981),(964,7932901679850289528979),(965,419247152002633912475140212972383449022470),(968,1720443784716410974),(970,4612194980714644938793),(971,3547433),(972,1769972931565568044),(973,277330608654923736974124138512),(974,1783483730447679532),(975,8523364137141049639047),(976,1819512527466643500),(977,1842030525603495980),(981,138555311251631),(984,115154169283443240294711316),(985,1720497661390233703),(991,208915598835819),(992,127007485730952),(994,13909408048608418078797),(998,257511175503508768520681955336),(999,9150454357554480742416),(1000,3547457),(1001,3252549),(1007,3252569),(1008,3318087),(1009,93091014645392451370721300),(1010,14942340134597927993410),(1011,15385134060406556999730),(1012,11363649248705133256724),(1013,15532708012996233412658),(1014,13960265861),(1015,127008492937426),(1017,3318105),(1018,623990695655919133978085867574),(1019,2810177),(1022,933476007856036355417794060308),(1024,2150173131189928875084353894891550),(1026,1080969473349263401),(1030,864771401797632064),(1032,1134987379439861884),(1034,3416421),(1035,3449189),(1036,3481957),(1037,2924825),(1041,7464521013068716198425680304275521),(1042,3481959),(1044,1860038327513047062),(1049,120410953367750),(1050,3481969),(1051,963850593599782998),(1053,15237560107816880586802),(1054,819735405523927094),(1055,1035908187637710950),(1056,1008886589873487968),(1061,657604719426961424),(1065,36574286156377732552196128),(1068,131957436063921),(1071,1927609364018274324),(1073,487302628465918862921509093492559708536876),(1081,86871082803233),(1084,756683909819277361),(1085,11806479192864413949969),(1088,1134992872366907445),(1093,8228180210862131421317),(1094,2150190453584401461496005454520324),(1117,118208439263295),(1119,5192923331761462150471321870934178),(1123,711649014467035166),(1133,139104864895072),(1135,7748155322416967704697188575969311),(1137,2398346975800010866710),(1139,132504910069896),(1140,1004416529646256264),(1142,7932969247040450379935),(1143,132506520920200),(1144,122060220211335),(1146,36574286196931572561330238),(1149,549710363957796167558068674705),(1150,1720437186975457367),(1151,1117012568181407864),(1152,11474771087354705494054),(1153,886461786031288140784654999584),(1155,262472003526792244406432153644),(1156,16174915720),(1159,136354543026296),(1161,869298643609600052),(1171,14610330271413866733609),(1177,1135039062862299284),(1179,139101174472756),(1180,562985691240636438),(1182,16980230240),(1183,123709488029855),(1184,1139543212245418148),(1187,115465624150917801633890374),(1196,108202919607636518030991401),(1214,4612194980716456894495),(1215,139104396026004),(1220,210014908588079),(1221,36574286156377732686512160),(1222,68723033800733),(1223,36574286156377732552065055),(1225,1116972980930379896),(1226,132506252247176),(1227,8301967182756440096913),(1232,9298240002969432588484),(1244,67102393472023290514137230),(1245,77380550699847784177729740),(1249,111225787599531549271654441),(1251,131956495745052),(1254,131956495745110),(1255,105015844151461),(1257,16778936483),(1259,1139516821281816738),(1263,122609439654024),(1267,1720443783440949279),(1268,287236245327382478658266857508),(1269,3383607),(1270,1720443783642275871),(1271,3416445),(1275,1720442135448969278),(1276,14094708639879320035350),(1278,1396149973036736534),(1279,3383679),(1280,3137917),(1281,20771479608898944531284343423091736617),(1282,4612208483817281257503),(1284,123709488226454),(1285,16644964464),(1287,14430118095),(1289,1387177408264028189),(1290,1387154319325175837),(1291,1157562001754161216),(1292,13208364209916567396422),(1293,1040449725516660871),(1294,9150310206077084893214),(1295,3121473),(1298,4501428928088258117663),(1300,36876296250373398803701807),(1301,563016480854884414),(1302,1080985970789310621),(1304,227057339318366),(1308,127008023134358),(1309,210015110414430),(1310,262470492037476332793191841836),(1312,210015110414398),(1315,122060220317831),(1317,1720443783441031223),(1319,11437445226701668032534),(1320,8486529217774857560160),(1322,4612077867332318527519),(1323,4501500985682430394400),(1328,1441187618577842208),(1330,11363739315200122454036),(1332,279807698323500495343442247728),(1334,7932969247590541836447),(1335,210014103388211),(1342,968383332164452484),(1343,262470492037476332793527459884),(1344,981902929958592674),(1345,4612122911575399202847),(1346,1720437186975481918),(1347,15532901661179784798246),(1348,13758939272),(1349,76473450290564718738555040),(1350,3416373),(1351,33854018585804027250196524),(1357,4612208498113482891344),(1363,1139528916916560034),(1364,3383655),(1365,77380144848943670346965168),(1367,210013029646387),(1368,9298240004069145542852),(1369,117659019255848),(1370,8892402623948336406704),(1372,15237506058024618049606),(1373,37783101291024319976439840),(1374,36572293687334791498874900),(1375,101166009729078),(1376,8892199939422498898056),(1380,68723033915421),(1383,1391681012522451004),(1384,37783433390961692521037844),(1386,35061247115800046077214740),(1388,208915598835772),(1390,1139528915506970783),(1394,4612140917726900461600),(1395,15369781412),(1400,170982246301758),(1401,4169428086951623770150),(1402,7010591510957521100935),(1403,76171182140342292813521032),(1404,1878069772278464572),(1408,15385147574505182167100),(1410,1711436585662685237),(1413,13208620915095327490118),(1414,114362363814021),(1415,210023566000190),(1416,89464348029142593159110694),(1417,170428463505427),(1421,31133566403653505653219348),(1423,123160269267102),(1424,309521886338974364513270726688),(1425,68727597760572),(1426,287221736446443471758726266900),(1430,37783433354935644281241632),(1431,1396163717603188789),(1432,15385147562956551528489),(1433,563016481458937918),(1435,137454121574547),(1436,14020088513050675093573),(1438,3547447),(1441,1616859344019447902),(1443,14905446628856040955950),(1444,1117018059497611305),(1445,8265145765950376886422),(1448,114362498031749),(1451,1873531533537984534),(1452,11437445230550092947487),(1454,886458763716739102561779728391),(1456,4612208471722317766688),(1458,125909249327237),(1460,13909408048054568132653),(1464,8191075032088595030158),(1465,1135012671898640540),(1466,1711436586065731685),(1467,14899929238),(1469,2941237),(1473,14056927926662725967904),(1475,14430011540),(1476,1441220604597764125),(1478,963860487056687190),(1479,19647073926779507122102294),(1480,1153054011731583152),(1482,108202698242201285109932073),(1484,1720442135448969310),(1485,15369273492),(1486,3137895),(1487,127008962560166),(1489,136904298733752),(1492,123709756727494),(1494,118210789040275),(1495,9150553435095270719608),(1497,6420241645857945133211),(1498,1612420614974136387),(1499,7121262956101197283358),(1501,549495783079452719),(1502,1711436585662898236),(1503,562997786539687967),(1504,122060220588179),(1505,4612194981816907989030),(1506,1720443782971187231),(1507,132506654990502),(1510,16711688244),(1511,860288145685758111),(1512,11363649242107862130708),(1513,115462479855749),(1514,136905372737720),(1516,1711436585461653564),(1517,16711950460),(1518,981897982155915292),(1519,8523251547150365376687),(1520,139104932602039),(1524,4612208471722451795997),(1525,37783212016548400826286128),(1526,1031448570488758405),(1531,120410952949910),(1538,8781650092015765151889),(1542,13208364209916567396390),(1545,35365138975855109248172054),(1546,169882936049724),(1548,6494006103054195196039),(1551,1693419988130340967),(1552,132506520928461),(1553,869299743725289634),(1557,1085494518889906311),(1558,1720443782971269151),(1559,9297978754048064987190),(1560,9298194926832661831741),(1562,1391629878520086536),(1563,1720443782971244575),(1564,139104932602040),(1565,16711606441),(1566,9150589481488032718968),(1567,9335169512214403211384),(1568,136904298733751),(1569,122060220391559),(1570,16913490106),(1571,118211594150023),(1572,1589822349669490710),(1574,208915598811237),(1575,9150553421901131186296),(1577,968389381894627487),(1578,563001634159239199),(1580,1117025213370474616),(1582,8191075032088662097983),(1583,9298127387684947132540),(1584,1396146124343336982),(1587,114363102429319),(1588,8264965591174996852832),(1590,178126320082948),(1591,107598678076773038438522948),(1593,819742003734659205),(1594,1080964527896445060),(1595,860288146021327007),(1598,1441220604597854240),(1599,108312969494662),(1600,9150409306713055330424),(1601,175926222913567),(1602,936856484767137927),(1603,15503909014),(1604,1080982120351064196),(1605,118207567093831),(1606,37783101291044111051563044),(1607,886463599641382996314285588558),(1610,9298167939327006572692),(1611,72845418376549429549342860),(1612,11474383777786751598630),(1614,309519165997544756919495245870),(1618,614081130122138649675026276472),(1620,74961592138865116760277112),(1621,118211594346631),(1622,69520245219352135872135336),(1623,170982246170686),(1624,9150553435095270621214),(1625,74961333834901890245099640),(1629,7932987261437885997188),(1630,37783433336941040001228877),(1631,8228216242957416915008),(1635,15503966423),(1637,127008023117960),(1639,123160269275294),(1640,9335083945472898498722),(1643,120410952949907),(1648,4612208471721982033949),(1651,1035945575193837702),(1652,8191336271656999207062),(1653,287230501269325153310246961172),(1655,77380144848943670346776751),(1657,4612208471722317578271),(1659,11363757365882650009629),(1661,13208765033582005379170),(1662,139104932864184),(1663,1711471770639220852),(1666,8855464099249048592480),(1670,1720443784716410942),(1673,14430027926),(1675,1035937327917416615),(1681,1153054011597529264),(1682,114362497958021),(1683,118210789040263),(1684,107598678099293235598630948),(1688,1612350795918647366),(1689,4612194980714980483113),(1691,4612208471722317766685),(1692,37782510779023035134590998),(1694,1076486769141743812),(1695,968375087236694163),(1696,9298240002968425955524),(1698,2535563672459985595237813312790574),(1699,9445818463005819134127),(1700,126036604642849102045700197),(1701,138553499181212),(1702,111225344864159681416273961),(1703,15369650324),(1704,1135039063399170237),(1705,228706539700328),(1706,1396180210076278806),(1707,1031438677770051719),(1710,981889732597473426),(1711,7637744768021773295752),(1712,15504023716),(1713,15839568036),(1715,118211594543254),(1716,302092432050332777926875299860),(1718,19647332235249081641074710),(1720,14130701413602044952646),(1721,139104327958556),(1722,1139542654636695573),(1725,170427993727007),(1726,122060220809351),(1727,999917328669073543),(1729,14899929223),(1730,232751467765222564116929134614),(1733,16712081633),(1738,11363757332347545362452),(1739,15369691284),(1740,127006747459719),(1741,1153054011261837488),(1742,1441187619047702557),(1743,68009752068149049088393352),(1745,1441187618913443871),(1747,131406069620886),(1748,1040457420286337199),(1749,1080990919329956006),(1750,1117019159478968419),(1753,1008892084880941089),(1758,34155954856761063452778527),(1759,13758783636),(1762,13577348635934797389872),(1764,1052282282689999326292407148585),(1766,945894393044345653132953894950),(1767,8486511172590022500448),(1768,8855446054064213532768),(1769,130857387729111),(1773,51177428023221085793878941840464576518),(1775,139104864895063),(1776,139103254085660),(1778,139102046715944),(1779,140754200043703),(1780,136897519943744),(1781,101167352012950),(1783,139104865599608),(1785,10330604571072852557832),(1786,136354475212887),(1787,139103120842914),(1789,51177428023221085793892452638474272774),(1790,123708212650120),(1792,127008761110663),(1796,13825712261),(1800,77380144848951916751347888),(1802,132505044304008),(1806,107603142224867123278454820),(1807,1008926177124458592),(1808,554650940923858391539615539263),(1809,8523251547150365376647),(1810,113812607926407),(1813,1876131),(1815,132505782591621),(1817,1157564208629350464),(1818,277330607474187983474303238160),(1821,16711688375),(1822,14899929286),(1824,436884901539864605),(1827,4612194980714175078429),(1828,563003284097769503),(1830,37783101291024319976538153),(1831,1441187618913329169),(1837,563016481257619518),(1841,4612194981816908365865),(1842,1139516820946182196),(1843,210014103363639),(1845,1135044011402985664),(1846,1116972980930379873),(1847,4169428084750654242847),(1848,16711950529),(1849,1387177408263913501),(1851,123709756727446),(1855,562985691240636445),(1860,8855446084306689687696),(1862,4612194981816908169281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c0df817b0d4d 0x2142e480d312e6 0x352c2718d4f088e 0x1b1c242809d09ca) (w 0x339c0b1847f13ba 0x35844a08ae70bde 0x38ac45a89a50072 0x3fc04184bb08ae)) (q (w 0x1914392869e8073 0x12142718d8b1a96 0xe40108ce708fe 0xe622b84bb01fe) (w 0x1d461088ef0b15 0x353c4bf83170d8e 0xe400480d50bc6 0x140c6ab403988ae))) (q (q (w 0x14a414285670892 0x319a041c4571c56 0x39b2042c0150a06 0x1a6c03f824f0dce) (w 0x122457385e70a32 0x111c2258841091e 0x38ac0418d4f01de 0x16142ba80850afa)) (q (w 0x82a041c4570072 0xe42ba8083013a 0x16c4251403988ae 0x15d43638285010a) (w 0x38ac07b85851a9e 0x20e22b80390bb6 0x128c24485150c9d 0x176c7158447093a)))) (q (q (q (w 0x20e04184570072 0x216042850d0719 0x2762d886c70a1d 0x27422b80850105) (w 0x37d40ed40838072 0x2142ac83aa810b 0x12a46be838d0ae2 0x15942ed8e2b013a)) (q (w 0x20c29384570072 0x1a6c19485ee81a7 0xe3406986df0dca 0x176c715809d0952) (w 0xe404185271a9e 0xaec5c4403988ae 0x1c4c6a383b68107 0x34e2be88b4813b))) (q (q (w 0x25cc0d081931366 0x3fe2be89b281ab 0xbbc6a78035006d 0xac01f8033017e) (w 0x5f422b800900f2 0x15c402080d511b6 0x26cc48780a70072 0x5fc46b81911122)) (q (w 0x1712019c0ff116a 0x254039874f16e2 0x243c2d280a70066 0x64446b88910af2) (w 0x10407f88b502fe 0x5f401c89b30ae2 0xd607785c48067 0x122a01bc0730c91))))) (q (q (q (q (w 0x329405b84e107c6 0xd43038505014e 0x5f401c84571c56 0x235c0cf889101aa) (w 0xcc0ca88b50316 0x2de6cb86508067 0x3562be80bf9366 0x2694655837112b9)) (q (w 0x11bc24685571392 0x3d42db8993045a 0xd406a853301ee 0x15f42c389b313ba) (w 0x35646b803913b2 0x56e26d815b02e5 0x3bc07a831b1325 0x264c055805502b6))) (q (q (w 0x35606a80ef01ea 0x353c0adc5871a81 0xe422b849b01aa 0x12aa06ac0390c0e) (w 0x16dc2c389dd0736 0xd46a782a501be 0xcc01c89d90d8e 0x161c4d0417b92e6)) (q (w 0x5ec01c84570b0a 0x353c2c2815a82f7 0xe422b817b01ee 0x3540d980be82b7) (w 0x2fe06a815f02b6 0x37bc06acac913b9 0xbfc04b855108d6 0x219c3c8415b934a)))) (q (q (q (w 0x16346f789dd096e 0x27244ae8ca91ace 0x176c0688a3902b6 0x22d401c89d908ae) (w 0xb406f8525017e 0x56e2ab89a51b2e 0x32ac478806f12b9 0x1494016815b0e9e)) (q (w 0xe42ab89a51b2e 0x14fc3c8415b817e 0x5d41aa415f826e 0x3ec0dd417b83e6) (w 0x2fc22b8e2b005a 0x26cc01c85710082 0x35046a7419f82b6 0x115c0cf85790af6))) (q (q (w 0x67e0ad89b30072 0x10b43b7886702bd 0x18c01989d910be 0x39c13489a50072) (w 0x22d42bd89dd074e 0x115c0cf85db017e 0x272205fc15b1366 0x15e42bd80bf1562)) (q (w 0xe422b815b1366 0x56e64484f6817f 0x104030857b007d 0x5ec2ab89b30ae2) (w 0x17a40ad89a508ae 0xe405f81f30612 0x321401f40619c56 0x115c2b880410af6)))))) (q (q (q (q (q (w 0x1846fa80bf0072 0x7cc2f4815b134a 0x18671580390612 0x2fc22b805f091d) (w 0x584078874e80bf 0x11820afc0391b2e 0x19420bdc9c90baa 0x291a02fc05f02be)) (q (w 0x365c0af80f700de 0x257402f8557134a 0x11bc01f405f80c2 0x104245857b121e) (w 0x2fc22b80390ae2 0x15c402081ba807f 0x38ac02f89b300c3 0x18202fc03908ae))) (q (q (w 0xe4030c4571c56 0x26cc292865080df 0x1bc6fa419f80de 0x3f45c788d68367) (w 0x25c10385511886 0x32ac45a89c912ba 0x57c07b84731b32 0xb3c0d989a51b2e)) (q (w 0x26cc05f803308ae 0x25cc01c89d900de 0x2bda019c19f00be 0x24ac0f685c10986) (w 0x2fc01c84570066 0x3e471289928067 0x1c546f7833105f2 0x123c239808480bf)))) (q (q (q (w 0xcc417c80f91326 0xe422b805f1aa2 0x17e261803f017e 0xcc02f8329016d) (w 0x2b9a01fc03f1366 0x353a02fc6c9064a 0x179c2f786c70652 0xcc22b805f007e)) (q (w 0x824101878a8067 0x208443085fd0eae 0x1974375842d0e0a 0x124a01fc3a70dae) (w 0x115c4d985710082 0x123a02fc0bf0072 0x155c4d2808588d6 0x181c02f80bf08ae))) (q (q (w 0x32c45bb40978072 0x1e444d2858d0b2a 0x36544ae817b0aae 0x218442a875713fe) (w 0x22d407383a70382 0xe44ec8457012e 0x25e4ee805f0066 0x2fc22b80851bdd)) (q (w 0x17c3288085812e 0xeec13483b280bf 0xce42b98164816f 0x149427f80bf8b06) (w 0x226a0bdc0b71256 0x245c20a851f1c82 0x67e05b892b04fe 0x67c1738d4f1241))))) (q (q (q (q (w 0x24a448f82b30b2a 0x8449184ff04d2 0x24ac292827f122e 0x67e0bd88bd016e) (w 0x21e422b80371bc9 0x197417381531242 0x9a4494891f0566 0x245c010892309fe)) (q (w 0x16340bd88bd04fe 0x2dc495819f1afa 0x9a448f40378a4a 0x2dc49580370112) (w 0xc740678140806f 0xf4c47e81550eea 0x219c3aa8419182a 0x18dc42f80b901c2))) (q (q (w 0x247413f8917124a 0x24ac0108923006e 0x39c36b889b016e 0x64c011891505be) (w 0x1bac13f89171136 0x24ac01089230cba 0x1b5c60a4023816e 0x5a42be80228113)) (q (w 0x2dc6c5892a8047 0x50a011c0231252 0x24ac13f80230afa 0x24ac5ed86ff016e) (w 0xf7c3bc4023816e 0x50c05cc183185a 0x15ec2be892d1136 0x9fc48b8023117a)))) (q (q (q (w 0xdc48e80b71256 0x247c01b8ab28047 0x14410740238046 0x1ad43d986b8806f) (w 0x2c63940518cba 0x2de5a18d308017 0x33e5ec8a011859 0x197455489ff1b99)) (q (w 0x50e0168b868283 0x54e26d84590916 0x17dc0bdc2c5006d 0x5043c641838bf2) (w 0x2be05784ec833f 0x2984345812d0181 0xaf43e3878d0b7a 0x1854167865d0282))) (q (q (w 0xf64010899d1346 0x1ca4094412d845a 0x506191871c8253 0x1b920d9c4df1479) (w 0x4020ddc03b0152 0x5bc4cc81a10c8e 0xec0dd812912ca 0x253a080c4ff1346)) (q (w 0xee01d81011876 0x8a080ce2f0915 0xbec199412984ba 0x56e0f9815a8377) (w 0x122a0dfc72d0871 0x71e2a48b1f1d12 0x1f2435886b71601 0xd0a0edc40d1ada))))))) (q (q (q (q (q (q (w 0x26fa0f6c615040e 0x2e744ac41f380be 0x80e32e86150f22 0x1c1a105c6d715f1) (w 0x964011420f874e 0x9365608022848b 0x39c2f086bb17a1 0x161c29b88a9089a)) (q (w 0x96636c81d90a4a 0x9762d785ad0eb5 0x26a42c1815f1886 0x9fe17a86d30da2) (w 0x27f2142c583154d 0x844ce42b3995e 0x27c5b98cac858b 0x64c3b142ef8612))) (q (q (w 0x6840c488ca862f 0x36ca191c11d0637 0x68444243258342 0x37ac26b83c48653) (w 0x15f418d8309023a 0xd0c0d082f48687 0x273c60c43438afa 0xed4047884108d2)) (q (w 0x2f3c1fc80f301da 0x9ac2bf835309ae 0x68418488f71366 0xca418d834302fa) (w 0x2f41a740ed833a 0x22c5e783b5005e 0x3cc24b832d065e 0x3b40d088f718d2)))) (q (q (q (w 0xc2418d819d0652 0x145c015408b82fa 0x2f543a740a5814a 0x46415380a51902) (w 0xc241fd834f0226 0x2f618483c4814b 0x2f40e48bd51219 0x62446b40a5814a)) (q (w 0x5f404580a50dca 0x2f5444740a58686 0xe241a781ff077e 0x27c443833d179e) (w 0x3cc27884790882 0x844258889001a 0x21cc44881190226 0xd0c18480a5033a))) (q (q (w 0x3dc2bf408b8116 0x64c45a408b8116 0x30c4e7845e814b 0x5cc2d58bdd0126) (w 0x2f3c08c80111aba 0x24e05083f90026 0x127c04a805706a5 0x46400483090126)) (q (w 0xa3c06140578142 0x28428b80570506 0xc940be819305c2 0x22c18b8013179e) (w 0x24e2ac88a680af 0xc5c08c805708a9 0x24fc04940578116 0x22c19283170326))))) (q (q (q (q (w 0x31c28d88b2817b 0xaa4726808d005a 0x2dcc1e68bcf0b02 0xc2404f82ef0712) (w 0x8c45688990806 0xd4c26b8228811b 0x23419e40c38612 0x84061801b0042)) (q (w 0x64c1708cfd02de 0xc9402b80bd014a 0x6e0be808b062e 0xae202bc93f0649) (w 0x22e367863f1672 0x2940c980570125 0x15f402bc01b06ba 0x5dc1a48172811b))) (q (q (w 0x2f62c389b48127 0x26ac06d89a90c6a 0x26d2061c9b10cba 0x31e1bf86dd04fe) (w 0x1c7412e80a718b9 0x4743748589055a 0x26cc1e482f50e2e 0x2ef4483880081db)) (q (w 0x28ec30083dd080e 0x26d4367863d1cb6 0x129c41184b301da 0x5a40be86330186) (w 0x25ec0ce832900ae 0xb3c201873f135a 0x21144ff884713de 0x3744063884d106a)))) (q (q (q (w 0x2341ae89b31362 0x6c1ad80230342 0x26a41e880bc8187 0x30c6e289ab01b6) (w 0xb3c063884d106a 0xd6c01189b11ba2 0xd7404689b300ae 0x2c8a061c1a10036)) (q (w 0xd744d98a2b080e 0x31e0d0808d0036 0x31c4da8add05e9 0x23dc00d835d1366) (w 0x1d6a063c1a1011a 0x1624540825d180a 0xbd2076c57711ee 0x1d6a079c9b50b42))) (q (q (w 0x23c1768c970b12 0x26cc17a857711f6 0x2eca047c8f706ba 0x18c163809305c6) (w 0x1d6c20f8509014e 0x141c2c2857503a2 0x2c8c07b83890812 0x163404789b50d9e)) (q (w 0x8c0be8403018e 0x674194805706b6 0xd7404689b311ee 0x15e06181a10036) (w 0x15c38c80db1b9d 0xd6c0d0808d1366 0xc6a00dc01b06ba 0x6e00d83170afa)))))) (q (q (q (q (q (w 0x210202bcc3b0045 0x9a4420408d8ab6 0x13fc4c9808f8ab6 0x156441b40938e9e) (w 0x15646c5890c8187 0x1d3c2228269106e 0x3112046c08d018f 0x111429289d304de)) (q (w 0x244206dc8370dfe 0x24343a780db09fe 0x21042ab8445011a 0x155c420408d818e) (w 0x24c41b857b018f 0x161c07d40939022 0x11ec42040db8a6e 0x10628a804082df))) (q (q (w 0x180a0bbc5af1afd 0x136c075426f823a 0x9762d4825c81d7 0x2b20cec19d0651) (w 0x399404040ad8a36 0x9fe01c89328103 0x17ca141c6d50545 0x185432f428f8612)) (q (w 0xaa63338a288547 0x9ea156ce2b19a1 0x10f4227427b8da2 0x9f636c827c8573) (w 0x22fa163c39b0689 0x146c05d42e18e5a 0x27638a809c8177 0x6f2171c6d70ff9)))) (q (q (q (w 0x1b5413c41bd8c1a 0xb96172802284f3 0x8a0f3c1e70045 0xb6401141e583ca) (w 0xbb6178802285b3 0x8a177c3630045 0xd7c01142f186d6 0xd0e1b280228653)) (q (w 0x8a16dc2db0045 0x1f40114247848e 0x1de03b802280fb 0x8a038c0710045) (w 0x7ac011407580ea 0xd161ad802283d7 0x8a109c2130045 0x8740114215842a))) (q (q (w 0x86e10d8022843b 0x8a0f7c1ef0045 0x924011407b80f6 0x93e12780228493) (w 0x8a10cc2190045 0x95401140a98152 0x94e129802284ab 0x8a12dc25b0045)) (q (w 0x8b4112402384ae 0x8a61168228844b 0x7e20fdc22d03f5 0x8b41b741f9845a) (w 0x1fe116807e84af 0x8e2116c22d06d9 0x1b5402241c7838e 0xfe30a803e808b))))) (q (q (q (q (w 0x7e211cc0390e9d 0x7e62f385eb051a 0x231c41e844718a5 0x3846798b611176) (w 0x6841cd83498126 0x156c4c98201101a 0x1b5c02582691082 0x2d82025c5250126)) (q (w 0x84c1d8434b8736 0xfd455f8355085e 0xd6e19a8329023a 0x1d3c2ac8d8b1325) (w 0x6e21afc04b106e 0xd7c0634147828e 0x2ea025c04b106e 0x34f4244807f02c6))) (q (q (w 0x2f5428a80a90926 0x1cc4010804b011a 0x14e42ab88410e9e 0x2a4372407f9326) (w 0x31e4c9804b0177 0x1d3c1ae8bd502dd 0x8e4063807f0096 0x7a429741639326)) (q (w 0x81c0468093170e 0x174c4068021107e 0x58c41e847b1082 0x1fc41b8239018e) (w 0x38d2025c04b1326 0x23c025407f9312 0x23e02580c3011b 0xbc1278d3f0119)))) (q (q (q (w 0x30e2c68b76811b 0x308a063c3290499 0xca4122834f03ce 0x80427f897482c7) (w 0x3874170416f8a6a 0x243464386551392 0x24a042c085137e 0x122c068802d00aa)) (q (w 0x214334844d170e 0x10c2042c1d913ba 0x199450c40938686 0x7a61cd8d948373) (w 0x8e6724858713b9 0x23a0ddc0f70375 0x94a07ac0f501de 0x3f406141e783ce))) (q (q (w 0xfa411a83728187 0x27bc59987910f8a 0x1b7442289ff108e 0x33ec2a842538dd6) (w 0x1c7407e858d0d66 0x2cf41f489fd11ea 0x21144ff8aa9109e 0xb8632e86d30dba)) (q (w 0x26ac5cc858d0a99 0x37da1afc525190e 0x19ec0e48b990b1a 0x222c49e436385ea) (w 0x25441288c890a6e 0x331c2c6871f07d2 0xd7c1b189ab08e2 0xbd433d81c90a4a)))))))) (q (q (q (q (q (q (q (w 0x34141eb89a88393 0x163451d865b1ba6 0x94a1afc67b198e 0x26d41af89ab0c26) (w 0x25ec36985390392 0x1fb404741c985ea 0x19cc26e85a706bf 0xd8e2388dd30baa)) (q (w 0xd965d6811f06bd 0xdae4f588450795 0x22a42c389e71369 0x152c09b858d01ce) (w 0x484442852d030e 0x1244031807500fa 0x2cf43b7886f06d6 0x3f44658d7b0f76))) (q (q (w 0x46c1af412192a2 0x26a41b28121022a 0x7c1ec829c8243 0xa760908d12830f) (w 0x9743ad852b0fdd 0x232c14e850d0a06 0x61c4d5836b1af6 0x11c44d486d10cf6)) (q (w 0x1b4433d81871356 0x9644da41879352 0x205453280df04da 0x1b7442788470eae) (w 0x187436881871362 0x7220c3c9a903b2 0x37c4658bd10d6e 0x9b44da825915ba)))) (q (q (q (w 0x213c3ab895111ee 0x21144ff8847102a 0x187436889b10dba 0x136c090425985ea) (w 0x24f45408d670a96 0x23dc2c185250ae6 0xc0c18f429d85ea 0x2f445440e381c6)) (q (w 0xd7e1cc839b05eb 0x1fbc0e4825d1195 0x197442289ab13fe 0x126c37582c90dba) (w 0x14944d6897b0da6 0x72433d86068393 0x156c2ac89990c6a 0x232c17089aa8393))) (q (q (w 0x349c0bb836312a2 0x26a401a8607011e 0x266414d867b0392 0x1d6201ac55b0ab2) (w 0x184c68289ab08ae 0x1bfc2ad867b006a 0x140c2b2875a806b 0x25420e4c4890a1a)) (q (w 0x114465d825d04ee 0x11c42c681c908b2 0x23dc5288c870fde 0xe42ac89990a4a) (w 0x4fc465429b8ab6 0x32ec12e895105c3 0x321c47b845908a2 0x72429287ef0b1a))))) (q (q (q (q (w 0x72629287ef08e2 0x20cc2928bd30eb5 0x156c2ac89990a4a 0x1594111875a86d7) (w 0x5842ed88408447 0xdb414d84ac86db 0x32ac01c89a90da2 0x156c4cc852512a2)) (q (w 0x15b4540436f8ab2 0x210468985d70622 0x114465d82510a9a 0x149465588f708b2) (w 0xdce281848884a3 0x160c2b98a810eb6 0xdbc4da437f91ee 0xe44a8825106fe))) (q (q (w 0xdbe2ad85591332 0x26b44bd862708b9 0x2c4c2908a7e86ff 0x35ec04581b906fe) (w 0x1bac5dd8b690fce 0x156c4d6897b0ab2 0x2d740a681df13de 0x2cf417f88451552)) (q (w 0x205442787570ba2 0x53636886dd108e 0x6e62c285750eb5 0x1b441cd8b311aa5) (w 0x8b4372437f8c3a 0x37c6cb43ab866a 0x11d410e86088763 0x17540f78b648767)))) (q (q (q (w 0xed42e48a38876b 0x184c68289ab1b2e 0x5121dac67b0a4a 0x154689414588e2) (w 0xb42e443b788e6 0x19741068c4c8777 0x153c2318202877b 0x14946c1811b0b1a)) (q (w 0x80e5e689668237 0x100425285030145 0xedc6238ccf036e 0x1774218808f1bee) (w 0x24dc0df80810b06 0x58429288f70b0e 0x311c2c682e08103 0xda436640a39afa))) (q (q (w 0x210413385dd0206 0x26d40b085250146 0x6fe67f832c8147 0x15644cc80810145) (w 0x25442f88a510bae 0xda64d88039043e 0xb862c6825d05c1 0x26641b483db0145)) (q (w 0x17c452885d70ab2 0xe44b3821f12a2 0x28e10189b31362 0x310c2a881151081) (w 0x16bc228822286d3 0x232c231836904ba 0x2cf45548743172a 0x2664013884f108a)))))) (q (q (q (q (q (w 0x17442f88a510ab2 0xd0c10380391352 0x26c410f89510146 0x15644cc816112ce) (w 0x1b12051c2031366 0x211459e89ff14de 0x3552111c3e9109e 0x88c36e86ab15e2)) (q (w 0x387a111c3e9020a 0x12c413387890ad6 0xda4420836d08d6 0xf060b088f71886) (w 0x160c4da86cf0c41 0x232c1e0858d04ba 0x19742ac89990446 0x9441b643c98c26))) (q (q (w 0x2544655815b0797 0x584051867b0792 0x26cc2ac89990a4a 0x28e4b388f70406) (w 0x56e10f867b1911 0x15466784eb038d 0x321c292836d07da 0x9a101ccc708e2)) (q (w 0x26a468288cb0bda 0x80c228845704ba 0x3f401089b30cf6 0x80e663858d190e) (w 0x366c02e82a70449 0x333c1a184a5178e 0x331c23883db0102 0x56c4a882031362)))) (q (q (q (w 0x26644b38161190e 0x26ac01089b30ab2 0x3c413840818146 0x96c0df875b00ea) (w 0x1b140ff82fd178e 0x27bc1a182ed0e86 0x21bc433861d167a 0x26d437589e7027e)) (q (w 0x97446583e90102 0x331c2c684710a4a 0x26c401c89a90da2 0x321c0ad89510406) (w 0x15644cc896702c2 0x28c4d580211366 0x114402e836c8103 0x321c2388081093e))) (q (q (w 0x844d985591332 0x333a02ec0a31356 0x484286850304ba 0xe46438471198e) (w 0x259c33d82011366 0xdbc454408180ba 0x237c51d40a39c12 0x2f045fb858d1196)) (q (w 0x157c0518841022e 0x32ac19a897b094a 0x27fc2e8827b0a4a 0x211c4f7808b108a) (w 0x1bac4d58a51004e 0x359a045c0391352 0x1d6c540850306ca 0x2c2c476412191ee))))) (q (q (q (q (w 0x2eb41888b1f08c6 0x126c05188411782 0x2114554808b0242 0x32ac06b89b5004e) (w 0x26cc5288525066a 0x26ac2e8867b0402 0x532051c0391352 0x14344da848908c6)) (q (w 0xe44d4858308a2 0x213c20988ca81af 0x56e170802706d2 0x3f4637881b026d) (w 0x369c31980e70322 0x161c35386a91152 0x22140ad89b507b6 0x1fb4226806300fa))) (q (q (w 0x2a0428184890922 0x26a436c88f70eb6 0x254406b818705da 0x26ac01c8a510146) (w 0x19ec10089b30102 0x56a0c3c05d12ce 0x26d40a6846306d6 0x35c0c384a50ae6)) (q (w 0x26ac52880a312a2 0x8044d489b30102 0x1744b3867b0072 0x1d5c67b88a88103) (w 0xb84465884f145a 0x25ec30982530dba 0x28e4d886d30a72 0x331c2c6825d04ed)))) (q (q (q (w 0x1e1a051c0a31356 0x22a44d48d050c6a 0x11c408b803506c6 0x2fda06bc9b1190e) (w 0x184c12988cb023a 0x28c4a880d71356 0x127c4d8853912f6 0x15cc4da40a38da6)) (q (w 0xbc437240a38146 0x27a41c9892681af 0x1b5c31a81d90f2a 0xfe231803e829b) (w 0x15943038e3d1152 0x35c0a689a90762 0x1f7c4d5865d1bd2 0x28c4d9855d0042))) (q (q (w 0x259c4d6897b094a 0x2044d8853900ba 0xb5c1f08798829b 0x254417f8bbb0526) (w 0x1fec30a86e506c2 0x26ac2ae80d70cba 0x14e44d680210db6 0x11ac303415b8dd6)) (q (w 0x187c1da4035806a 0x1b5c01a88a9095a 0x56c4d940359362 0x122a0adc9b1006a) (w 0x9641288c8900f6 0x2cf44ff89f912a2 0x341436e884f108a 0x61e07e86d31352))))))) (q (q (q (q (q (q (w 0x115c2c383bb0915 0x163426d81871b2e 0xce46b3854b1196 0x37a44d981878a4a) (w 0x26d42c1875b1502 0x23dc040814d02b6 0x3262040c05d12ce 0x81c19f87b91b92)) (q (w 0xd844a882ff021a 0x80430a865d0dca 0x15644d980211356 0x26642ac89b301ae) (w 0x17602e89670102 0x2aa44ff80511075 0x9cc187816280a3 0x91417282d903fa))) (q (q (w 0x239a040c21b04b6 0x2a0470a414d88a6 0x32a0adc8f70eb6 0x58e4ff8a851916) (w 0x22a419283a105b9 0xb3c24a41bf80ba 0x26c41ec80bb03fb 0x43402e80211356)) (q (w 0x1b9a10fc2df12a2 0x89605485870e7a 0x185410385bd0579 0x30410f8325044a) (w 0x26ac20189b10cba 0x2544086805d0042 0x65c454421f85be 0x140c28c81b9110a)))) (q (q (q (w 0x1f1c5ca84630922 0xd043dc89eb104a 0x1741ec82070c22 0x174416f8951021a) (w 0x266410f80391352 0x65e05d80211356 0x209428c83d51729 0xd0416687b9110a)) (q (w 0x2a41038611092a 0xb7c4a883d90dca 0x844d585d100ba 0x7f405486e2843f) (w 0x100c10f89b10e7a 0x25441ec80211356 0x124210fc05d05be 0x184428c83411202))) (q (q (w 0x1b7c054873d040e 0x174410f819d0dca 0xf6401089ab0806 0x87e02e82df12a2) (w 0x26a436f80390e79 0x174201821f044b 0x59c3dc8340843f 0xf6437280a9040e)) (q (w 0x26a40fb80ba82cf 0x87c27f89b102ce 0xb7c4a880211356 0x694048416780ba) (w 0xaec166888502b6 0x7dc30882f71362 0x24601089ab00ba 0xbda0a6c14d02b5))))) (q (q (q (q (w 0x5344d882cf0c2a 0x232c5fb80911352 0x3f4098812f020a 0x844d5805d02ce) (w 0x65c05d82df12a2 0x840df89aa8123 0x185409882f6829b 0x13fc4d881fd059e)) (q (w 0x244192814d136a 0xb7c4a883d90176 0x24602e80211356 0x4c64d8857302b5) (w 0x15644cc85830792 0xf2a0a6c0911366 0x59e2928cab02be 0x5344d582030261))) (q (q (w 0x26640b389510b06 0x4c604889b30ab2 0x4c44da86cf17d1 0x25441ec88a9064a) (w 0x26cc2ac899902ce 0x332a098c05d0122 0x266429287ef09b6 0x26cc09881b90ab2)) (q (w 0x56c4d8414d8122 0x16140a689ab0792 0x59c4a881310aea 0x2444d985591332) (w 0x2ddc25c8b248123 0x1f1c07e812b13fe 0x1741ec840d1ada 0x1572098c09105fe)))) (q (q (q (w 0x26c411d8b470fe6 0x4c41cd89b509fe 0xbfc02e8539135a 0x26cc01089ab0122) (w 0x8ac15880ec8263 0x19d4076414d866a 0x7440a6802305b6 0x1aac2c6831f1886)) (q (w 0x13fc4d889f7150a 0x2a3443781e9136a 0xeac4fe87b5167a 0x4cc18d819d064a) (w 0x844d58131025e 0x1741ec84031366 0x2f2076c09105fe 0x17409783251272))) (q (q (w 0x18e46f041318122 0xa142a880fd029b 0x24402e83d911ee 0x4140a641978262) (w 0x160c0cb825d1196 0x4c4048805d07b2 0xe6c14d898a832f 0x4c40cb89b5006a)) (q (w 0x2441ec80ed0da6 0x242409040ed80ba 0xd414d81c90116 0x3b44a880910a4a) (w 0x2b9420c80e08117 0xe44d486e505de 0x39ac098c05d135a 0x14e4201855d0fe6)))))) (q (q (q (q (q (w 0x1741cd80ed12a2 0x22c4d980910dae 0x15cc0904197936a 0x3b44a885250b06) (w 0x1d6c474854a8243 0x160c12885731502 0x3b44a888f70a4a 0x2fdc67441b9832e)) (q (w 0x114c22d8c8904ba 0x232c2c684a0837f 0x32c6418947079a 0x20bc3e88aa913fe) (w 0x118c2778d4d1072 0x3b44a8848f0926 0x197430a805d059e 0x320c0b187c68197))) (q (q (w 0x6fc64488cb07be 0xb3c30a80cb08b6 0x23dc01080571356 0x26c4076895100ba) (w 0x6e60cb81b90242 0x160c54081870eb5 0x4840dc89b30146 0x28e04888f7032e)) (q (w 0x3b44a8808b01e5 0x22e02e80a30636 0x1e345468dfb02c5 0x76410482410f1e) (w 0x1854167865d044e 0x26a40df80ca81e7 0x25ec4d8805701e6 0x4d404889ad11ee)))) (q (q (q (w 0x28c191831b0266 0x26ac076895100ba 0x22e04589b30042 0x2fdc045890902b5) (w 0x2544051831b0646 0x2232045c05d01da 0xc64179828301d2 0x207440c875710ba)) (q (w 0x113423186690bf6 0x221428c84930922 0x2cc43e488211c9e 0xe6c2e881d90c22) (w 0xe44da89a90dd6 0x2444d6897b09fe 0x15c01089ab00ba 0x22c4cc85591366))) (q (q (w 0x34cc26082f48147 0x28c4d8805d0122 0x26642ac89b300ae 0x1b1c0fc40cb8116) (w 0x339c008800901b6 0x26a436f84570e7a 0x100c02b80a30196 0x26cc010809100ba)) (q (w 0x2604589990ab2 0x28e1c1814d1369 0x244a8810d07b2 0x244045899900ba) (w 0xc940f480bc8197 0x1ed454680cb0266 0x26640048951165e 0x2602e80910116))))) (q (q (q (q (w 0x19ec02e84031cd5 0x22e292867b017e 0x4c2018c0310285 0x1b5c4a8855d0fe6) (w 0x21042ed83251cfe 0x2401886db0a72 0x26d402e88a90742 0x2a0427f84830b0a)) (q (w 0x26c408a8d1317ee 0xedc42088f70116 0x2d2a045c0090062 0x14945c380b101a2) (w 0x2c62418d128123 0x3f446583df0145 0x45c4a8805d0636 0x23dc04580910162))) (q (q (w 0x2401883b71082 0x16344378b0e8147 0x175c71e8b3d0d9a 0x2ec0af848316b2) (w 0x45c06c89510146 0x232c1ef80910162 0xc41db88410116 0x17447b80211356)) (q (w 0x93a045c5250012 0x28e298833104ae 0x26d4682809d1279 0x232c18d80e1131e) (w 0x1b4402e83d911ee 0xf0204ec3891352 0x99c051809d04ba 0x2104243845101e2)))) (q (q (q (w 0x100c0b0815f06da 0xcd44d9800900ba 0x2b540958d6c813b 0x172051c2ff07b2) (w 0x8dc03e40b186be 0x67455e88e307ca 0x2c4051812f0266 0x26cc004809d0da6)) (q (w 0x27602e83d90116 0x26a41bf829d1369 0x28e4a8816700ba 0x26d46448d670815) (w 0x2401c80350062 0xd5a01ac1670a4a 0x262c1e683510492 0x45c1888c8714a2))) (q (q (w 0x1ec03e8841033a 0x1b4c01a80a30162 0x17404e895102ce 0xd604589b30012) (w 0x185c442819d0f99 0xf6403a8073040e 0x1644d58d2712a2 0x26cc01a80551436)) (q (w 0x18c02e85250116 0x67c11f40358012 0x4da02cc2cf0c2a 0x1db42e785f70a82) (w 0x1f2c22b81f91552 0x130420889a90f8e 0x22a4192839901ce 0x174167800900c6))))))))) (q (q (q (q (q (q (q (q (w 0x844d586150cba 0xd44cc85591366 0x26d427f89b10b0e 0xd44cc85591366) (w 0x22a426089a88117 0xbc01685871736 0x17427f89b10116 0x26642ac89b30012)) (q (w 0x392045c9b5006a 0x199c6ce813708ce 0xabc4548325172a 0x26a42c385d10c22) (w 0x20943b787c70072 0x1ee43dd89eb1362 0x434103834100b2 0x22c16f895107b2))) (q (q (w 0x18c4d6897b136a 0x844d5805d0012 0xd44cc85591366 0x174430885fa8117) (w 0xe452589a90a7a 0x2cf44d8882510de 0x81c1a080590f72 0x2403183d9021a)) (q (w 0x26cc01089ab00ba 0x22c01a89990ab2 0x3884192840c80b3 0x1e442083110bb2) (w 0x8f444281ff00e6 0x2cc43e4878f1c9e 0x24031861103b2 0x2efc46580211356)))) (q (q (q (w 0x1644a882df0736 0xd44cc85591366 0x1bfc112805d0116 0x100c2ac89b30116) (w 0x16601a899900ba 0x22e02c807d0011 0x4344d983830175 0xd44cc819d0ab2)) (q (w 0x27602e808b00b2 0x2a42ee87130dcd 0x21042c388a90c72 0x674086807500f6) (w 0x2744da85591366 0x2664004805d07b2 0x260458059006a 0x26642ac80571365))) (q (q (w 0x244a88059006a 0x16610d825a8013 0xb044e182a11621 0x2761c9839c8117) (w 0x2840538e090095 0x2c626c8aaa8147 0x2c42848e110aa5 0x244c109828e8163)) (q (w 0x1ec24940bd8772 0x1d410c80c68197 0x54007808e818f 0x3ec6df400f8032) (w 0x16ac00740158622 0x15c402040198ae2 0x2cf45ac40d18b9a 0x6427385b881b3))))) (q (q (q (q (w 0x15e42e6841d1376 0x3b60f2845e81cb 0xd1410c811f0be9 0xd141e380ec81e7) (w 0x4561c986ee81db 0x3a08fc073011d 0x4c04741218ae6 0x4a2006c017001a)) (q (w 0xd2009c07b03de 0x132400740178ab6 0x4ae0f180e2806b 0x18a4312872f0469) (w 0x4c610989d6825f 0x4ce4e4860d03e5 0x26f44ad86d915a9 0x91c33c8b90826b))) (q (q (w 0x50e1ab83510426 0x2f3c139830f06a1 0x16b4007414d801a 0x58e134800882b7) (w 0x36a40f78bed0045 0x175415a8dab0096 0xbc437341678436 0x19740a041878e66)) (q (w 0x65e1788c388283 0x59e0b3821b1a7d 0x20469f807b0b6d 0xd6a0cec00d0436) (w 0x173c534419f834e 0xbc2f785eb0c66 0x116c3f6849308c6 0x20bc2318ab8805f)))) (q (q (q (w 0xaac3478ba90b9e 0x116c01784ef0082 0x69e2ca8dbc805f 0x359c2a6856f11fd) (w 0x59e0b3819c8373 0x6ca0cec95d0652 0x20d43798e670c56 0x1e9c3d68aa913fe)) (q (w 0x218a0d9c5d10cba 0xeb44fe41bf8de6 0x209c5548b3d105e 0xc741d18391037e) (w 0x197417f80e70366 0x16fa0d9c5d10db2 0x6cc2c786f1080a 0x116407e848b09de))) (q (q (w 0x32cc4df855100f6 0x235c2d7805f1502 0x274429c865d06fa 0x4cc4e481951322) (w 0x6ce00684c913b2 0x2ebc075807b1a49 0x25745408d670a96 0x15cc20585830366)) (q (w 0x26cc00688b50a4a 0x235c1c385b28367 0x163407580fd0922 0x14946638c870672) (w 0x2764205819d08ee 0x3ae45a89b30366 0x6ce02f8275137d 0x26444e885391392)))))) (q (q (q (q (q (w 0x83c31a81f28393 0x39c6ca875710c2 0x27740e4819d074e 0x27644d988b501d6) (w 0xb9416c814c81d7 0x536194819f023a 0x6ca075c58701d5 0x27644c889d10a72)) (q (w 0x73c61e419d9392 0x188c46b819f998e 0x26cc07589dd033a 0xca40b3819c8367) (w 0x3ac4ee81b312ba 0x1fb465940eb9366 0x15cc142816798b2 0x10a0cec00d0b06))) (q (q (w 0x2a343b7877f0272 0xfa43da87bb1b0a 0x39c0ca8d7b0b2a 0x235c08286d905fe) (w 0x26fc4c889d1033a 0xbfc06a80438072 0x4c421840d5916a 0x4741fa813186aa)) (q (w 0x4c209cc00d0652 0x37ba098c00d0652 0x4c4611864b0162 0x14942018e3305da) (w 0x1c541b340b1801a 0x79a098c00d1bde 0x4c42188c23069a 0xbb40588baf00ee)))) (q (q (q (w 0x342018e330652 0x100c7198139036e 0x341948a8b05da 0x29f422880ca80ef) (w 0x344c18888ff18b2 0x474536833917ee 0x2c600685250652 0x4f425a81810f35)) (q (w 0xfac0aa81590aaa 0x664221877b13fe 0x1bac2ca886110aa 0x2c446b83a70382) (w 0x3544ae807713ba 0x19ec4c889d11392 0x39c4d9819501d6 0x2c60cf8077916a))) (q (q (w 0x9540db80710119 0xca410d80591516 0x2572038c00d05da 0x26cc05880710086) (w 0x10e0758077116a 0x23419082fd0f3d 0x86c02c825503a2 0x1d5c6ca895d0652)) (q (w 0x1b5c1d381c110c2 0x39c03b804313ba 0x10e07582ed116a 0x2b3c6ca40598b0e) (w 0x15d400740718dae 0x2a040b340778b0a 0x23600685850aea 0x2c61c983a50f39))))) (q (q (q (q (w 0x236021808d01d5 0x26cc046862311ad 0x32a202cc05913ba 0x149424d8b1f1c12) (w 0x12942358100811b 0x32e704807b08b2 0x12c0dc80ef01b9 0x149404680cb175e)) (q (w 0x1644ae814d018e 0x2772021c0eb0086 0x26fc36c85870696 0x25cc0d0804b80be) (w 0x277202cc9b30086 0x25740cf8c3f0392 0x6847208ad511ae 0xe6402f89bf0db2))) (q (q (w 0x2722046c9d901ce 0xa2c2d9814504c6 0x18d438588610fa2 0x1644ee895d0736) (w 0x276404688b50b0e 0x10c4b989d10a72 0x26cc02f89bf0db2 0xbf40a14059801a)) (q (w 0x30f40cd8ac9079a 0x2ddc6b389dd0e76 0x257408e819f033a 0x6847208ad511ae) (w 0x17c4df86d90a4a 0x25cc1cc89b300b2 0xd22046c0e70086 0x257446b8cab0bb2)))) (q (q (q (w 0x27741cd8b6119e6 0x23445a80cb0b0e 0x10c4b981a100b2 0x17c4df86d90a4a) (w 0x30f466340439366 0x35ec0d488d71392 0x2f443d389eb1552 0x16602f89bf05fe)) (q (w 0x359c2a58153175d 0x25742b9840b1502 0x391c4ee858300b2 0x22d4073805f137e) (w 0x3429289d90086 0x235c0c585be80b3 0x16142c68c3d18da 0x205c0748cc70bca))) (q (q (w 0x9d442d87b11392 0x26444e88539189a 0x1f4c02f89bf0c6a 0x2024418808b0162) (w 0x277413687950f1e 0x26fc5a481d90b0e 0x26cc4e8805900be 0x272202cc9d90086)) (q (w 0x30f44ae8cc7003e 0x17c4df86d9187e 0x11ac042408b8b06 0xfac6f78085951e) (w 0x2abc27784f30e36 0x2f442df86b70602 0x20544ff880f0e56 0x1dac3b48771151a))))))) (q (q (q (q (q (q (w 0x17c4df86d90cf6 0x37ba046c5950dfe 0x2c629280fd1ace 0xfac6f784cf0109) (w 0x1adc1808aaf0e36 0x1cac5e885bf0a32 0x20544ff880f1122 0x1da43b8808d151a)) (q (w 0x26fc36c867b0ed6 0x2162ca86ff00be 0x2a046b38b51175d 0x15144ae85731bde) (w 0x224428c8ccb1392 0x21409b806300da 0x25cc04588d70162 0x654292867b0086))) (q (q (w 0x17c4df80e71366 0x3402c88b50b06 0x235c61f895c810b 0x2141cc8e4115aa) (w 0x1b6407389b3032a 0x21645a805f137e 0x764042898d13b9 0x10c45a805f137e)) (q (w 0xce4704808e810b 0x22e29285d91956 0x321c19c8e09189d 0x22c4ae801f1392) (w 0x17c4df86d90a4a 0x14945a58b76803f 0x22c025895c80bf 0x12c11c88d68097)))) (q (q (q (w 0x11ac1b9404b8342 0x17c5d78e0908b2 0x7c46b862312ba 0x19ec4d9858713ba) (w 0x10c4d980850096 0x30d46ca401f80b2 0x3a021c3a701ce 0x9ca025ca091cee)) (q (w 0x341f84059801a 0x216006891280bf 0x128a046c00d0851 0x341e240b1801a) (w 0x3560068a808197 0x32ea06ec00d179d 0x3456e40e9801a 0x3be00683ae81d7))) (q (q (w 0xa12080c00d14f9 0x340404131801a 0x24600680908103 0xcea006c00d0179) (w 0x414021406d80da 0x4a463f89948087 0x7a05ec08f00f6 0x2dec5e8401f84d2)) (q (w 0x4045448cb28253 0x1f1c27c818c8273 0x63c62488290b7e 0x2c20a1c59507b2) (w 0x2e0c56c40b182ee 0x51636b81a10736 0x1c4105812716ad 0xbfc375830d07b2))))) (q (q (q (q (w 0x15e400741278736 0x22cc72088d4829b 0x2fe29280be82a7 0x259c32e837d1186) (w 0x556010819712d6 0x35e36f80d70e79 0x1744626805110a9 0x2332028c6eb0c1a)) (q (w 0x1b5c17f80510c46 0x5560aa80d680a3 0x59e0cb80571291 0x8d4088827512a5) (w 0x5540b380d68303 0x59e1788ba282ab 0x38f20aac26902a9 0x102c15680d509b6))) (q (q (w 0x22b20c5c5830ae6 0x1b6414a818d8b0e 0x841ec818b136e 0x14720c7c01f02aa) (w 0x63c32e85250262 0x7c06b801f02aa 0x2bcc1c5817a8263 0xf7c12f8e6f05ce)) (q (w 0x254c460827d0b2a 0x14e411a818b017e 0x8402b89550cba 0x35c00f805712a2) (w 0x35e00f81550262 0x35a098c07d1bf9 0xe646b940d784d2 0xcd40c58d75026a)))) (q (q (q (w 0x14d40d0830d13b6 0x256a09ac0d71362 0x7c06b813500ae 0x4a416140d784d2) (w 0x1b7c394822c8253 0x55619a81358dca 0x323a094c2ff0251 0xd6441285930b9e)) (q (w 0x293c60987b91932 0x1854103865d05fe 0x1814356864282f7 0x5ec0ab81d700d6) (w 0x1cac3d0879d0fc2 0x81c19a811105fe 0x197414983e707c2 0x30c527406b8c2a))) (q (q (w 0x22da061c9eb0c5a 0x27046cb806b040a 0x19744ea85390252 0x69c46c8525188e) (w 0x844e580c30f4e 0x39c30388b680d7 0x2364292833900d6 0x55401089cb034e)) (q (w 0x1ae06b801f0a6a 0x7c03581350785 0x181a035c0d7066a 0x22b446781298672) (w 0x149417f8ac90c46 0x4243f28c98826b 0x1c0418f87a10c76 0x21543d383e10f7e)))))) (q (q (q (q (q (w 0x30c14982d71776 0x44417f865d0dd6 0x185410386d7066a 0x814507838c8213) (w 0x42409a41558c0e 0x142084c5350042 0x4d412588ab0252 0x39c01085251b2e)) (q (w 0x14d400f810901be 0x22a2028c06b01ae 0x365c08d8a13040a 0x30c4d488cb0f4e) (w 0x9a44d5824b06e2 0x8b2061c2ff0042 0x42637286df0e6a 0x1ac02880c30a69))) (q (q (w 0x2552028c0d7003e 0x1ae010896b1c76 0x62c4ba836112bd 0x2f844b440c38dca) (w 0x36a08dc9c112a6 0x204a048c5250122 0x2c6c33486b71462 0x359c0058091089a)) (q (w 0x23042ca8573001e 0x71a005c5250b76 0x136c018845916a2 0x3546b38e3d1912) (w 0x2fc00585730816 0x14d432e85bb0b06 0x38ec4af400b8a4a 0x30c08d800b12ea)))) (q (q (q (w 0x6f42b280348017 0x15a423187dd1c7a 0x2aa40338d31176a 0x19a440e88130f2e) (w 0x37c5c384bf089a 0x30c08d81d90016 0x14d430a85390a4a 0x5546cb400b80d6)) (q (w 0x2084023403188ae 0xc0418181d303ae 0x2b244c684b70d76 0xd840888031113e) (w 0x1b7c6cb873d01be 0x16ec29c82350dca 0x18d413c40318dfe 0x38ec4b4403583b2))) (q (q (w 0xd63758615006a 0x11e188810301a9 0x1164074874f1a26 0xd406f8b87097e) (w 0xc42eb81811956 0x185429c80210cba 0x2c292853500d6 0xc613489508017)) (q (w 0x379c035c26912cd 0xc60058a170062 0x24601082691355 0x2c32061c10912a1) (w 0x116c01788050a2e 0x35c43c8402f8c2a 0x153c2a684630b1a 0x7e42e786c70cba))))) (q (q (q (q (w 0xbc644804b08a6 0x1bfc372836112ce 0xbe29a865d0c2a 0xd412880df170d) (w 0x244061802f04d2 0x14400580310a6a 0xeaa005c0d7003e 0x2fc460402f8806)) (q (w 0x514167895f1cde 0xc6010895b12aa 0x16ec36f818b0e79 0x6344e540358806) (w 0x844db81450982 0x233405f89c08097 0x2fc2c3889480a3 0x236404588b68123))) (q (q (w 0x51402884c10122 0xd402582cf1cde 0x54a025c02f0062 0x22ca028c0eb0b0e) (w 0x39244c688d50116 0x26f40ec805113b6 0xbc018804b006a 0xbe005801f01ae)) (q (w 0xc636f87270011 0x1b7c01882690e79 0x7c005802f0806 0xbc431188c28017) (w 0x255409389ca805f 0xf0c09389508063 0x1b9427f8d8b05de 0x255449f88ce806b)))) (q (q (q (w 0x161465f404b9356 0x228470481b116ee 0xbfc0178ac90672 0x15c29286e51292) (w 0x2c33d820102de 0x1614023402f803e 0x2284152808f175a 0x8b40ec8cab131a)) (q (w 0x149437285d712d2 0x5bc10080210072 0x7c005802f0cf6 0x2c33d820100d6) (w 0x39c56a402f803e 0x1b6403b88b71102 0x68427f89c112be 0x1a8a023c03900ae))) (q (q (w 0x196c28682650e92 0x2fdc2ff80d50dfa 0x3f4027804d1a26 0xbf403286cd026e) (w 0x1d5c03f831d0006 0x21842e881df03ba 0x31f4097895315a2 0xaec09386eb15b2)) (q (w 0x219c31784110532 0x10b43e4876b1042 0x4440d0867b0a72 0x13fc01880390bae) (w 0xe6c36b802100ae 0xc62928339008e 0x1dc2c58cd7011d 0x37c5c384bf08b2)))))))) (q (q (q (q (q (w 0x13fc62383390062 0x224a018c5250b76 0x1244378807d0286 0x11ac1cb838b0566) (w 0x97c1ef81050a06 0xafc46c895f008e 0x15c08884ff13aa 0x392446040478062)) (q (w 0x15c0188047061a 0xd5a018c0350342 0x2cdc1c087ab0452 0x242401680fb002a) (w 0x2ddc5fb800f192a 0x13fc08e83390116 0x32ac01080390bae 0x19ec10086e5045a))) (q (q (w 0x40c2da40158a4a 0x23c5bb8d670622 0x390445b82a518be 0x149465585bb11b2) (w 0x19c071874a806b 0x10643cb875715a2 0x75443081d90c22 0x2b6446688c5119e)) (q (w 0x68472486eb01c2 0x5401a839b0dae 0x175c1168335046a 0x8429c80390dca) (w 0xc433d820109fe 0xc6c67940358b76 0x1b5c13480151196 0xd427f83c30736)))) (q (q (q (w 0x7c005802f0062 0x561d382868017 0x2c4d28ddf13b9 0xbe0058650803f) (w 0x1bac232859b016d 0x3f40c881368063 0x2041a980630b66 0x2184194821b0ee2)) (q (w 0x2645ec82fd12ba 0x1bac07383a7002a 0x31d200ac9bf0c6a 0xfcc16c8bdf0026) (w 0x86c2ea8e011b56 0x26942ab80fe8027 0x276400a88b50016 0x1e5400f86ff012e))) (q (q (w 0x1bfc04b89bf13b2 0x15f402e4015803e 0x541d388b50aae 0x25cc4e4800b134a) (w 0xa415c4015803e 0x2a6c1bd8d29197a 0x4cc4df86350ba2 0x1bac37f89d1012e)) (q (w 0x205c3c8859b0be2 0x269442a885b13fe 0x26fa01ac6d70016 0xd4023cc4d012e) (w 0x276400f80150dfe 0x219c4f78046806b 0x269400a803511fa 0x276400f86ff0016))))) (q (q (q (w 0x15e42d280d0802b 0x155c4d981ad006b 0xa2c448800b134a 0x281443088d70fa2) (w 0x100c1cd8ad90e72 0x7c37f86d7002a 0x564ec800b134a 0x1cdc28a803901c9)) (q (w 0x287439b8034803f 0x540b4802f1366 0x345c248403592e6 0x257402180630046) (w 0x1bf459b402382fe 0x31c05e8679094a 0x99414680230652 0x175c228865904c2))) (q (w 0x277401a88d71a7a 0x15f445a80390af6 0x145417686a71a46 0x25cc01789b30e6e) (w 0x11c00b002a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,224307217989731),(3,1769950938648330244),(4,1835104),(5,14429388853),(6,869298644212678696),(7,14631420108),(9,72544072604070234184671272),(10,136355548954677),(11,15034146937),(12,123710025072799),(13,100609676443681),(14,1121513967912951894),(15,9298244504369231306912),(16,2040039),(17,9150620954449225883688),(18,4612194981814492127285),(19,206716307046501),(21,7674638256168252850309),(23,136347495702581),(24,4612194981816908308559),(25,136354810757172),(26,1116980126815879221),(27,262464748901864310168371920935),(28,1974501),(29,139104932773974),(30,4612194960923100094484),(31,33067081976156728010327469730600034324),(32,15101280465),(34,567611759503734256304188012201544482357277),(37,8486470603907814309918),(43,16711606312),(44,12483674284),(45,1013416031312355440),(47,106115691282591),(48,131956765106228),(54,10330361345905977884689),(55,15369773108),(56,4612235490570967359508),(58,9195020328),(59,1687709),(61,9195003944),(62,9731907624),(64,571997214042835696264117919784),(65,1441249195926757405),(66,106115557081140),(68,169882935590965),(70,9445818439364641030196),(71,9798992004),(73,77378373754336014173110312),(74,515044717463179285298995593348),(77,389300641935232441916208542080267184160785),(78,11363757363134139375636),(79,846777896961876020),(81,5866771760855215366264),(82,1116978477548445729),(84,136901613223976),(86,8892344059556766269576),(87,71939277558301698171461791),(88,968387730009636996),(92,4612077867333123825693),(93,16710533160),(96,1616852743728062486),(99,1085473625350397992),(101,828760199649271860),(102,1121500773101920308),(103,37783101282029215551029279),(104,140752589668512),(105,136354542321692),(106,119861197504711),(108,15975344272682642645023),(110,105015642783903),(112,4612208471722452025376),(118,1139511322648936488),(119,8892344059559383654452),(120,10000425012),(121,968374534258720808),(122,10537312390),(123,10537312308),(124,10000310324),(125,702643465285042229),(127,136349978919008),(128,118210855846020),(135,1396163717401862163),(136,1491011),(138,1711436585662636085),(143,80274080735364),(144,16980230348),(145,963857191810539654),(146,11806479219254303727645),(149,6247705149970195509010254652399620),(150,616566683008890063503707414566),(152,123708212650024),(153,1117019159479066729),(156,74961333632211318167601272),(157,15369633990),(159,4612231011163213062175),(160,36876406948852789460729918),(163,34714098371530808207300683216718001442246722043924),(164,623979815212817127169307402387),(166,15101280462),(167,421988520639291050457201501006548221460502),(168,7896071240446439505981),(173,1004420928229703839),(174,1135012671898615963),(175,125908510883892),(176,14429495348),(177,1761376),(178,131956026753228),(179,136904298733608),(181,35063018219430295808540720),(184,1121520016636256342),(186,106115288719412),(187,118211392823431),(193,32702359277124525600797663008257470864362171629608),(194,4612122911575399194653),(195,136905372475432),(209,11806353092076122742801),(213,1391642524783001622),(221,869295894159401012),(223,3991987216445864941503620972782266136431878188),(225,32040039443471537736613919),(226,37783433390982034291671069),(229,138555176960124),(230,4612194981816908087344),(231,15503909069),(237,309517653216830649460676886550),(240,10773132750418941878276),(242,95118829191208),(245,90718635196456),(246,37783101291036414134525983),(248,95118829854772),(250,111234310031324049505558573),(253,1026915284114505769),(262,943345372953688209717109497897),(264,125732897434907099368128553),(265,100617059360808),(266,96218475716648),(267,4612194981816908103740),(268,100616522227752),(269,127005875298344),(270,127004801294376),(272,4612194981816908365884),(273,544996035031130143),(276,1035923583015108649),(279,4058752127206559244326),(280,15385147566807795408932),(281,13245325257006199382081),(289,562997786539589663),(290,828753601908244520),(294,8892199939422297325608),(295,101715899654184),(301,828759099600601128),(308,1843415),(309,1121500773102043188),(311,824246153117728854),(314,309519165886922851918858076226),(317,126035128925836255146295341),(319,138553834700948),(324,153825244208511947824550666482823995916327),(328,1135037413527748797),(331,170427993702431),(335,13208337187768711503919),(337,13208377720165357707305),(340,4501473984978004402223),(347,96722920826060015942467638),(354,136903559790678),(355,15385147566805177770004),(356,309521583996848027255427629122),(367,16711606324),(369,113949707990238809494560788),(371,34155954888307702462160927),(374,132504104607784),(380,103365100068916),(381,106115556941876),(387,4612149924926826389545),(388,12282388532),(389,12550823988),(390,562985691240636448),(393,564555668651120852798290796597),(394,136902151184436),(395,86871888109601),(403,7674638256169058181253),(404,106115288719400),(405,846777896962129972),(406,846777896961998900),(407,828760198978109492),(408,846774597487591476),(409,846777896022474804),(414,138555177050236),(417,106115287646248),(418,101717106917416),(419,563009331411722271),(430,136901614297140),(442,1396149423549374486),(443,1121499673590276148),(444,963856087936049173),(445,13134644792563942072388),(447,4612231009511999447081),(450,14020088513050473570349),(472,15369691157),(473,130857386958888),(475,14429528199),(476,106115557072948),(478,37783212016548400759349289),(479,4612194981816908087334),(481,138555176222816),(487,4611978784842451255318),(503,63144820767606640187875270311375446045),(507,999917328065093779),(510,5699990996772721935659612351742014),(511,37783101282017120587538480),(512,105015575683230),(528,107599010140683813456879657),(534,1878069768117198868),(537,8523265057949247488175),(538,564558692109422070631152033820),(539,633883637574033570398586331237),(541,15385147569556574478404),(543,1612350795985772611),(559,846777897297674292),(573,1026874047126208553),(576,1121496923536261172),(587,828760199582089268),(588,15053020595190753755202),(595,210014103412795),(597,309519164374096156698660306964),(598,4612231017760953901085),(599,623979815286658157105034461236),(606,7084378487251285475380),(610,4612194981816908103728),(611,562997786539647005),(617,1607853790005067805),(634,968361341596360756),(637,869298094457782324),(640,4612194981816908029997),(645,869298094457651252),(648,58337607596433072041746484),(657,1787978535861379090),(666,16107044928),(673,108202919607636519708975187),(688,123707272642614),(689,84672462872628),(721,4612231017761222754364),(722,9150598493085333971064),(729,1116968032187777040),(731,9150242661430939549736),(748,100615985537171),(750,103366442246196),(773,563016481660305512),(792,10920981455571303825425),(806,123709420126236),(817,1720442135448510495),(831,8191322758107861598354),(862,1441214007528054801),(863,562980193548099613),(919,1720442135247331383),(929,170427993604127),(930,1751958533056086060),(932,138554371768492),(934,1842008532686258180),(938,3514653),(939,3547445),(947,11806425149670160670752),(951,3514649),(960,3547423),(962,3252517),(963,4612231013362907389981),(968,1720443784716410974),(971,3547433),(973,277330608654923736974124138512),(974,1783483730447679532),(977,1842030525603495980),(992,127007485730952),(994,13909408048608418078797),(999,9150454357554480742416),(1000,3547457),(1009,93091014645392451370721300),(1011,15385134060406556999730),(1012,11363649248705133256724),(1013,15532708012996233412658),(1018,623990695655919133978085867574),(1019,2810177),(1034,3416421),(1044,1860038327513047062),(1050,3481969),(1065,36574286156377732552196128),(1068,131957436063921),(1071,1927609364018274324),(1085,11806479192864413949969),(1133,139104864895072),(1150,1720437186975457367),(1153,886461786031288140784654999584),(1155,262472003526792244406432153644),(1159,136354543026296),(1179,139101174472756),(1187,115465624150917801633890374),(1214,4612194980716456894495),(1221,36574286156377732686512160),(1222,68723033800733),(1223,36574286156377732552065055),(1225,1116972980930379896),(1226,132506252247176),(1227,8301967182756440096913),(1244,67102393472023290514137230),(1245,77380550699847784177729740),(1251,131956495745052),(1254,131956495745110),(1263,122609439654024),(1268,287236245327382478658266857508),(1269,3383607),(1270,1720443783642275871),(1271,3416445),(1279,3383679),(1281,20771479608898944531284343423091736617),(1285,16644964464),(1290,1387154319325175837),(1294,9150310206077084893214),(1295,3121473),(1298,4501428928088258117663),(1309,210015110414430),(1310,262470492037476332793191841836),(1312,210015110414398),(1322,4612077867332318527519),(1323,4501500985682430394400),(1328,1441187618577842208),(1330,11363739315200122454036),(1345,4612122911575399202847),(1346,1720437186975481918),(1347,15532901661179784798246),(1350,3416373),(1351,33854018585804027250196524),(1364,3383655),(1370,8892402623948336406704),(1373,37783101291024319976439840),(1384,37783433390961692521037844),(1386,35061247115800046077214740),(1388,208915598835772),(1402,7010591510957521100935),(1404,1878069772278464572),(1410,1711436585662685237),(1424,309521886338974364513270726688),(1425,68727597760572),(1430,37783433354935644281241632),(1432,15385147562956551528489),(1433,563016481458937918),(1436,14020088513050675093573),(1438,3547447),(1444,1117018059497611305),(1464,8191075032088595030158),(1465,1135012671898640540),(1466,1711436586065731685),(1476,1441220604597764125),(1478,963860487056687190),(1484,1720442135448969310),(1487,127008962560166),(1495,9150553435095270719608),(1498,1612420614974136387),(1499,7121262956101197283358),(1501,549495783079452719),(1503,562997786539687967),(1505,4612194981816907989030),(1506,1720443782971187231),(1507,132506654990502),(1510,16711688244),(1516,1711436585461653564),(1517,16711950460),(1525,37783212016548400826286128),(1542,13208364209916567396390),(1551,1693419988130340967),(1557,1085494518889906311),(1559,9297978754048064987190),(1560,9298194926832661831741),(1563,1720443782971244575),(1568,136904298733751),(1569,122060220391559),(1574,208915598811237),(1575,9150553421901131186296),(1578,563001634159239199),(1584,1396146124343336982),(1591,107598678076773038438522948),(1595,860288146021327007),(1600,9150409306713055330424),(1603,15503909014),(1606,37783101291044111051563044),(1610,9298167939327006572692),(1614,309519165997544756919495245870),(1630,37783433336941040001228877),(1635,15503966423),(1639,123160269275294),(1648,4612208471721982033949),(1653,287230501269325153310246961172),(1655,77380144848943670346776751),(1657,4612208471722317578271),(1662,139104932864184),(1670,1720443784716410942),(1691,4612208471722317766685),(1692,37782510779023035134590998),(1695,968375087236694163),(1698,2535563672459985595237813312790574),(1700,126036604642849102045700197),(1710,981889732597473426),(1711,7637744768021773295752),(1713,15839568036),(1716,302092432050332777926875299860),(1725,170427993727007),(1733,16712081633),(1738,11363757332347545362452),(1741,1153054011261837488),(1743,68009752068149049088393352),(1745,1441187618913443871),(1750,1117019159478968419),(1773,51177428023221085793878941840464576518),(1783,139104865599608),(1785,10330604571072852557832),(1802,132505044304008),(1809,8523251547150365376647),(1821,16711688375),(1828,563003284097769503),(1830,37783101291024319976538153),(1841,4612194981816908365865),(1843,210014103363639),(1848,16711950529),(1849,1387177408263913501),(1855,562985691240636445),(1862,4612194981816908169281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbb40118d9b121d 0xbc4d980150e6e 0x13a4487402392e6 0x224405681b501a2) (w 0x1dbc09b806d00c6 0x8c0ec8e730f5e 0x26fc45a80e702fe 0x1cdc4ee80390afa)) (q (w 0x41c01789b30af6 0x26944b9803511ae 0x2c12011c0150016 0xd63b586d713de) (w 0xe6c42f875502b1 0x243a021c499010e 0x22440d68095014e 0x165c3a68042808f))) (q (q (w 0x30ac6d640438b36 0x32418189931ad2 0x39c0118399002a 0x1940348042809b) (w 0x11c07380351be6 0x114422c89bf009a 0x235c29d899508ae 0x1bac36b85150b3a)) (q (w 0x277401a8df300c6 0x542c889b30af6 0x22d4073899113a2 0x2c4d28023014a) (w 0x26942c880fe806b 0x236a01ac00b006a 0x10b43b54043805e 0x28ea023c0e70732)))) (q (q (q (w 0x27fc3e4886107de 0x14543d38a8d0eae 0x1bac00a802f1366 0x22d4011804313ba) (w 0x1fdc5c4404d806a 0x19402482d50a8e 0x1d1408587a5026e 0x28543f487e31bb6)) (q (w 0xf741e98047009a 0x19ec4e8899119d6 0x8c1cc80a5006a 0x277436b88b501ce) (w 0x269401c89bf0086 0x26cc2be80150016 0x216412d4015805e 0x15ec4ee40238922))) (q (q (w 0x11b450189c8805f 0xd64e8899108c6 0x1b9436f801d0e79 0x155c00a800b0076) (w 0x2edc21b40438012 0x166c64e40478b3a 0x1e4447e8e670e06 0x1e9c3ab89ff10c2)) (q (w 0xbfc36b8bbb063a 0x251a024c6eb0cba 0x18ec55489ff120e 0x1d9c59687c70c7a) (w 0xf741e986eb059e 0x2f6c00a404d9c9a 0x39c024404f8086 0x844b58111074e))))) (q (q (q (q (w 0x2c0b389651292 0x2592024c535002a 0x14600a800b02e2 0x1760108e7112d5) (w 0x81c6ca810d0355 0x134c210406585fe 0x39c44a4406783b2 0xe9c073805d00ca)) (q (w 0x12600a804900a2 0x1222028c0570029 0x15c422b8041007e 0x25b4010896b12c2) (w 0x19c4b4403f81ce 0x3104010896b007e 0x14d40248051002a 0x253a01fc04f0086))) (q (q (w 0xf60058379007a 0xada024ce7f12a9 0x1dbc3e48137021a 0x124c42f842d00c6) (w 0x15c422b80410262 0x224233800280a3 0x240c01289570fea 0xb1c0ef87c91042)) (q (w 0x183431a8c8d0a02 0x64c02480510626 0xe9c36b86ff01ce 0x8401e81110806) (w 0xfc02780150086 0xc73f895a8007 0x5402b803f009e 0x39c0c984aa8007)))) (q (q (q (w 0xc027803f074e 0xb45b880fa807b 0x124c13f800f09ca 0x170c2e585790276) (w 0x15c422b86df0082 0x26f40ec8ad0805b 0x1bac05c88d5005a 0x39c1d386d70dfe)) (q (w 0xfc001803d1346 0x10c00a800b009e 0xf673880148007 0x22b402b8025113d) (w 0xf445080150042 0xc4598043009e 0xc5c231804c804b 0x115c01680410912))) (q (q (w 0x228c00588a70ae2 0x22841cd86ff115e 0x13c021803d086a 0x22b445980250c2a) (w 0xe00a80210006 0x22012c03b134d 0xee012802d8aae 0x2c4b2801d0dc9)) (q (w 0x1d4047401d802a 0x464047403d80f6 0xc2be8042807f 0x2c0c389648007) (w 0xc32020c0150006 0x15c4a740438342 0x10400a80250086 0x362c4cc40418016)))))) (q (q (q (q (q (w 0x5400180410087 0xe44cd40418016 0x312024c00b0006 0x28c0d28327023e) (w 0x104444182bb0a32 0x176459887c90346 0x1240ec898d114e 0xc1c724894f1192)) (q (w 0x104010899d0006 0x5401281a10736 0xc021801d0016 0x52005c00b002a) (w 0x1cc4016401d8dbe 0x540058003003a 0x254467e83c28007 0xc36984ac8017))) (q (q (w 0x17dc01b85f8802b 0xde2bd89a6803b 0x10600186d30229 0x2662021c5830241) (w 0x241348049806e 0x1932026c0030ab6 0x156c0b1404f84d2 0x20469f803c80a3)) (q (w 0x16b40e7800e80bb 0xa007ccc70b5e 0x156400140638ab6 0x26a2026c04d00cb) (w 0x15e400c40678762 0x3c453401981a2 0x56a007c895115a 0x2740a340698b5e)))) (q (q (q (w 0x62035c0030da6 0xe9c038407b835e 0x9a45c640718dd6 0x242be800e80ff) (w 0x1c4040c063001f 0x12c4ce4087809a 0x266c19480128097 0x1444b28013929e)) (q (w 0x22e30c860a8113 0x12c04480918c6a 0x134369867b010e 0x253a043c0630006) (w 0x226028896500b6 0x24043808100e2 0x1c60018063009a 0x18c03880e7001d))) (q (q (w 0x9a46b1899a801f 0x1d5c532807183a2 0xb2431a8633109e 0x2114554843f0cba) (w 0xc30986d30dba 0x1aec038831e8103 0x24040806b053e 0x10fc16486330c6a)) (q (w 0x213c3ab865d1666 0x2114554884713de 0xc36986130dba 0x23240d7801e80d7) (w 0x14d4004826912ca 0x1ae37f806b003f 0xde2033c26900cd 0x19c4cc80718afa))))) (q (q (q (q (w 0x197421f82c90c6a 0x2aa4026806300d6 0x1b4c30986dd108a 0x1bfc00f8003001e) (w 0x3e0328063009a 0x7e59c863f18dd 0x1564033c269133d 0x18c001800f135a)) (q (w 0x148c000812a801f 0x1e7400287850fce 0x198c02086190f46 0x211443783850dba) (w 0x2cf42cc8a8d13de 0x35ec62a87b513d6 0x1bac00186d305fe 0xca45cf805c8003))) (q (q (w 0x26644a884710436 0x1e1a002c9ab12ce 0x10600186350c32 0x9a44b280131339) (w 0x19ec00186d30122 0x18c0268001000a 0xbb455a4001801e 0x4c13489648027)) (q (w 0x2432d851500bb 0x35ec59e886f1482 0x224002406b87d2 0xc000853500d6) (w 0x60078063009a 0xe145da81c31731 0x1f144f78aa913fe 0x2ccc36e8847108a)))) (q (q (q (w 0xc369867b0c26 0x196c02e40058dd6 0x35ec59e886f1482 0x24044851507d2) (w 0xc00080050a6a 0x60078063009a 0x18c00080671359 0x1a1c52b400180ca)) (q (w 0xd1c1ef898f0cfa 0xc1cd86d30312 0x9a403840058dd6 0x3e031800900ca) (w 0xc1cd86d319e5 0x744568405d8326 0xe6c00186d300fe 0x3c032804d0002))) (q (q (w 0x2f1c2b8814c80cf 0x86c03380411346 0x2b542b086eb0096 0xe6c00186d30326) (w 0x18c027805d04d2 0x134000800f00ca 0xe6c3078b228083 0xb8c60f404b8006)) (q (w 0x266c01c84571346 0x1b4c13480410096 0x134000800f0006 0x6031800900ca) (w 0x214c464817d0031 0x1ce430f82cf000a 0xdfc4cd80391346 0x1b4c36d84030736))))))) (q (q (q (q (q (q (w 0x1613480030dfe 0x14d430f80150c99 0x23240d780190e6e 0x400289650006) (w 0x12b2007c269009a 0x1b4c35f80890c3e 0x13400080050006 0x6134864d001e)) (q (w 0x4002c55b0011 0x600185590006 0x16bc0bb83f7011d 0x15cc021845901aa) (w 0x23a001c5250a6e 0xf44ca8c2b08b2 0x91463b825a801f 0x160c001401586aa))) (q (q (w 0x156c03789988007 0x106000855900a2 0x123a025c0010175 0x115c0af8473076e) (w 0x104019404d8002 0x313c46b40338002 0xcc02681ca8083 0x15ec026803a80a3)) (q (w 0x18201dc0510066 0xd0c0dd40518002 0x1654512405d8002 0x13d4058807680c3) (w 0x12c01940638002 0x81c01c812c80cb 0x1344ce894f00ca 0xca033c0330042)))) (q (q (q (w 0x1344b28001179a 0x1444d8404d80ce 0xd0459e886f1a1a 0xec2ab810d040e) (w 0xec02889aa8077 0xf642ab80330042 0xee032804d0072 0x2542026c5570099)) (q (w 0xec01c804d00a2 0x19637280328077 0xcc5e6805112cd 0x401d804d0072) (w 0xee13788c88073 0xe4019835d00c9 0xec13540338002 0x267455d83cd07be))) (q (q (w 0xe6000801b0042 0x23a01dc2cf0485 0x7c2026c07300f2 0x419540518002) (w 0x19e000832e80cb 0xc52035c0010659 0x40ba406f8002 0x1de00083b880e3)) (q (w 0xcca03cc0010661 0x407b407f8002 0x21e00080f08103 0x782044c00101f1) (w 0x418440918002 0x25e000830a812b 0x117a04cc001126d 0x4135409d8002))))) (q (q (q (q (w 0x2b600084808147 0x212058c00106ed 0x404640858002 0x2de0008496811b) (w 0x13ea05cc001095d 0x428540bb8002 0x2fe0008510817b 0x32a061c00108f5)) (q (w 0x406640c58002 0x27e000809e8193 0x582065c0010ac5 0x40a740cd8002) (w 0x35600085dc81a3 0xb7a06bc0010979 0x417c40db8002 0x396000835c81c7))) (q (q (w 0x3ba073c00105f5 0x402240e98002 0x2a600080a8808b 0x7aa075c0010685) (w 0x400d40ef8002 0x3c600083448037 0x24a07bc00103c9 0x407640938002)) (q (w 0x3ce00080f281db 0x1e2000c0010019 0x3ac074400d83a2 0x3e6073806a80f3) (w 0x269207dc3c313b9 0x2dcc11440fd858a 0x40e2ad89dc81ff 0x1e9416a80b51505)))) (q (q (q (w 0x2984630816d0e8a 0xe7c3e38b3d0f02 0x1841e7882910de 0xf64082859513da) (w 0x5c4ae89d111ae 0x16da030c1a10dd6 0x11ac248824f01c6 0xe240668def0a06)) (q (w 0x165441487c71b46 0x25744ec88d7020a 0x2d60308103002e 0x37ba071c55b12e5) (w 0x33408085b71c2a 0x1f1c6d1838901aa 0x165403088290206 0x25744ec88d7020a))) (q (q (w 0xcc06180b5002e 0x1842ad89a480c3 0x23a030c00901c6 0x18a05ac0cd1886) (w 0x1a405a4063819a 0xe0018583010e 0x277437586d50389 0x26fc0318003116a)) (q (w 0x25741ec80638066 0x2692030c061002e 0x1860308069800a 0x1844b9801712c9) (w 0x27c04740178012 0x224047406181aa 0x3bc03340b5810e 0x21c06b41038112)))))) (q (q (q (q (q (w 0x3cc0818baf011e 0x25400280c301e2 0x5e0348033002e 0x23c043811701ad) (w 0x25407880f30206 0x5e00b800881af 0xdd40b684d5037d 0x3044378b3d0f02)) (q (w 0x19742e88a8505ce 0x26fc4e889c90266 0x333a060c03307b2 0x16cc0608cc70f82) (w 0xb2c35e88910186 0x1f1c6d181a114c2 0x257408285951052 0xf64031803311ae))) (q (q (w 0x1a400b800512ba 0x38c4b340178012 0x30c06b4017802e 0x1a400b80090066) (w 0x18e075824c802f 0x26406a85250cfd 0x10c4ef800301d6 0x35401e80cd0202)) (q (w 0x1fa001c0eb0132 0x10e047803d81de 0x1a603a821500c5 0x254079800100c1) (w 0x52c64a409981d6 0x23c044803c8183 0x10e06a8042807b 0xf2044c08101f1)))) (q (q (q (w 0x874031403d81aa 0x1a402c406380ea 0x22402180f7012e 0x3ac040805d01ce) (w 0x18fc04d879a8087 0x5b438084d10c82 0x219c09e878113de 0x27b40c28d3910de)) (q (w 0x1bac2ca810507d2 0x4e202cc1950daa 0x32a02ec0cd0b6e 0x313c02e80870182) (w 0x10c45a805911ae 0x26fc4e8899113b2 0x2574066852513ba 0x10e01989b30132))) (q (q (w 0x27fc64389ed0081 0x2dd413a88551392 0x264404c895d0086 0x277437589bf13a2) (w 0x26944d98017019a 0x26cc0618033000a 0xa020c033000a 0x26944d980c30132)) (q (w 0xcc00b8041000a 0xcc06140038096 0xa040fd40038006 0xe0018008800b) (w 0xd52004c207045d 0x5e078821307f6 0x106078821915e9 0x9a4001c02d0005))))) (q (q (q (q (w 0x10e019899b005b 0x3142ec803f002d 0x10a01fc0950206 0x362c00140438ab2) (w 0x26f402189bf00b3 0x1b4400f40438066 0x24a00fca3d0c1e 0x2a3a02ec0770802)) (q (w 0x1aec182827b003e 0x18942cf85990542 0x88c09f8743052e 0x213c59e83350222) (w 0x1b7442389ef102a 0x7e37580430da2 0xde01680370005 0x15f445381511a6d))) (q (q (w 0xdc02186d10006 0xf2034c02d12ca 0x19b40318089810a 0x1874009899d01d6) (w 0x1ec464801f0c1e 0x12439b80430a2a 0xb400185bb00d2 0x7e2bd80028027)) (q (w 0x2c8a024c04f0005 0xa024c0490742 0x12401b404f8afa 0x2e2024c02d12ca) (w 0xd3c007857d010e 0x18744ce80f10436 0x10c00180490c1e 0x1bfc009894f012a)))) (q (q (q (w 0x253c02d802d006e 0x3e001802d0026 0x3c009c9cd0005 0x27c0fd8064801f) (w 0x3c6c589a48093 0x3e009802d0006 0x29467040138ab2 0x15f402186d5116a)) (q (w 0xc2bd89dd0006 0x2574075897300b7 0x3ea031c01301e2 0x1a600185bb0af6) (w 0x22d2043c01300b5 0xe241d0806b0102 0x2dc0ae80ca8127 0x40c01e80b5011e))) (q (q (w 0x86403a80148133 0x26604a8099002b 0x23c05b81490195 0x26e081803d016a) (w 0x2efc46b8c810131 0x257404a81030126 0x1a420186ff010e 0x21e007801300c6)) (q (w 0xc28a87490d51 0xcd402e80998066 0xbb439b80690dfe 0xf202ec00300f2) (w 0x1cdc063809900ee 0x1744ae82ed0006 0x1a437f808712e6 0x1ea02ec01300c6)))))))) (q (q (q (q (q (q (q (w 0x1c407440638e6e 0x4c02d895c80ef 0x1e601989ba80b7 0x1c8c4e480d910dd) (w 0x243c03c865b0cd6 0x277437587370af2 0xfa4007859d0af6 0x235c28a805d12ba)) (q (w 0x4c02d89730006 0x4c02d897300c6 0xe845df405b8006 0x13c45a857b13ba) (w 0x18e4b988d70006 0x214212829119dd 0xff403640798066 0x7ec06f82eb051a))) (q (q (w 0x1e405d80bd013e 0x41c2ce8579121e 0x15ec4ee86eb00e2 0x1cdc04681b51122) (w 0x16c02e809500c6 0x3c28a801311ae 0x7ea036c0330006 0x2ec04f843105d6)) (q (w 0xf342bc890f00f2 0x15ec038851500da 0x2540318737011a 0x3c001805b00ba) (w 0x382031c0330026 0x1b61d080430daa 0x1bac43d8af90f91 0x20c01540798742)))) (q (q (q (w 0x265c4308c810fa2 0x6b44878ad9014e 0x1b41e680791122 0x15ec4ee86d50742) (w 0x10c28a857d116a 0x1dc4b9801b00ba 0x16c009800300c6 0x5404d401380b2)) (q (w 0x254081803f1902 0xae0098a0a802b 0xcf44e384c7001d 0x4c0158003003e) (w 0xfe040806a801f 0x4c00780db12b5 0x3fc030400f8056 0x25401080c9069e))) (q (q (w 0x3c29a402b81ca 0x1974004400f8026 0x254c4db8009801e 0x30c41ff40138066) (w 0x2600782cf0012 0x240c0fa84a70039 0x211c40a865d0ba2 0x20d442289ff1552)) (q (w 0x760078027109a 0x18d436a808b1349 0xb44cd800f006e 0x132c0df40278066) (w 0x85c0a082cb071e 0x17447468233098a 0x844ce865d0c1a 0xdc3758635004e))))) (q (q (q (q (w 0xb44cf899b001e 0xb44a7803307b2 0x48c02a825a804f 0x103c1c482bb00d6) (w 0xd4c1e680dd1316 0x744ce821b069e 0x186436e884f0fa2 0x269c4d280ed0da2)) (q (w 0x267c4cd800f004a 0x6c04a8335005a 0x76019802701e2 0x168c1c4803f02a1) (w 0x3c404a84030c32 0x7431a86d5004e 0xcc016899b001e 0xe3c1cf8182804b))) (q (q (w 0xd3c1e68b21098a 0x17441198c0d03fe 0x9407e865d0c1a 0x7437586d50c6a) (w 0x267c4cd800f01e2 0x6c04a8335005a 0x182a00ec033004e 0x266c36a86350c36)) (q (w 0xdc007801d005a 0xe2405840258066 0x269407e8039039a 0x741678037004a) (w 0x3c016899b004e 0x1e0c048401d8066 0x1b541de40258e8a 0xe600780278c6a)))) (q (q (q (w 0x266c31a86d50115 0xcc01b800f005a 0x3f401c8166807f 0x266c4b2803f134a) (w 0x740018037005a 0xa4012401d8066 0xb62ac801c804b 0x27c0328005017d)) (q (w 0x160198071012a 0xde00e897d001d 0x26dc00786150025 0xcc01689bf0042) (w 0xaec5c488aa8027 0x7fc03e825b0afa 0x43435e8341110e 0x343443787d1167a))) (q (q (w 0x4c0548cfd067a 0x254c01083d9136e 0x740078003137e 0xeca009c033005a) (w 0x19ec10e84750046 0x1a011c075001e 0xdec2ef87f10052 0x2cf440a84fd021e)) (q (w 0x21bc43382d3197a 0xf6439784c50282 0x1b5437580030b76 0x174432e80310c6a) (w 0x740078e8d08ce 0x2941d08b20800f 0x25741ec804f116a 0x3ec31a86d50dd6)))))) (q (q (q (q (q (w 0xc2dd802d003e 0x76a014c013001e 0xc64568c310326 0x434018860d000d) (w 0x3ec31a801d07b2 0x3c00185bb005a 0x3a341448216800f 0x255c4aa83bf039a)) (q (w 0x840278007185e 0x16ec00f80fb0052 0xb400e800f0006 0x22003c0130222) (w 0x3ec007861b0afa 0xc01085bb005a 0xa8c59c8d448013 0x5ac73181cd041a))) (q (q (w 0x255432e85d10466 0x444010800912ae 0x4c31a86d50dd6 0x16ec016801f01f6) (w 0x1c00e800f059e 0xe8406940098006 0x3ec004895d07fe 0x4c00382cf003e)) (q (w 0xb400780030b76 0xbc0548cfc800f 0xb400185bb01f6 0x5ac01289e88013) (w 0x219a009c00f0cba 0x10bc1e68d0d008a 0xea450e80130576 0x16ec1c48037072a)))) (q (q (q (w 0x25cc07589d10006 0x183415486350daa 0x24375800f137e 0xcc016895d000e) (w 0x2aa42a187ea8027 0xefc42a885b066e 0x4c5ec82170442 0x3c32e860d0ba2)) (q (w 0x1b544ae86eb003a 0xcc004802d137e 0xe24011803c8027 0x15f445a80131392) (w 0xc003897301d6 0x19c4057401f805a 0x16942e3890f08da 0x21401680030af2))) (q (q (w 0x235c00c8023007a 0x21544ff8bc5143a 0x4c4e4801f17b2 0xc2dd857d116a) (w 0x25744df8009001e 0xb44b980eb003a 0x260258033000e 0x367a009c02d00d1)) (q (w 0x7e28b80a100e6 0x265c05389b90099 0x15e42d281651abe 0xb4007867b0ae2) (w 0x2fac00740258006 0x10ec32d82108053 0x16940b280ab09da 0x26fc33d844d08a2))))) (q (q (q (q (w 0x15c40078b49005a 0x5e2018c0330006 0x122c02980550b86 0xb4400180190062) (w 0xfe007802d1122 0x3c31a86d50051 0xfe23a803e8053 0x1e5c068800d0c61)) (q (w 0xd46268861167a 0xfc05a857902ca 0xb4401484ef0ae2 0x10ac21180251122) (w 0x2d2433d80190836 0x235c00e810d001e 0x26fc001857d006e 0x23a006c033005a))) (q (q (w 0x17c03f80d500a2 0x7c01280b5082e 0xaec1688891003f 0xc00c802d001e) (w 0x5cc2bc85a4804b 0xc4245805300aa 0x4423a803f1aba 0x460018571005a)) (q (w 0x34431881d100cd 0x31344308b3d0f2e 0x2d42bc8165006a 0xa427785710022) (w 0x3c5a4867b1122 0xdc46b801d021a 0xcc001802d137e 0xc00f80188023)))) (q (q (q (w 0x109c04b8048803f 0x2cc00f82e90f9e 0x6400680250022 0x15f401b8a1d11ae) (w 0xe44e489730b76 0x4c4df80030012 0x36019802d000e 0x1c4b4803912d5)) (q (w 0x3401080130012 0x7b446640118066 0xcc00e800f136e 0xdc01c88ce8033) (w 0x4c004807b0032 0x3400887350042 0x11c731400d8006 0x1bc39a89550016))) (q (q (w 0x25744a489530042 0x16ec0038009001a 0xb400e800f0006 0xbc00140078066) (w 0x5446b4009805a 0x3c2018093019e 0x1bfc01689bf003a 0x1c07880950012)) (q (w 0x352404e400b8066 0x8845cc838910ce 0x18d436a86eb000e 0xb44df800f0012) (w 0x401e400d8066 0x600380f10046 0x320402080170111 0x342ce88d707ea))))))) (q (q (q (q (w 0x2c4b980011392 0x254081802d003a 0x22000c00701e2 0x401689bf004e) (w 0x3a005c033001e 0x4004801d0076 0x30dc1188866801b 0x1840e88e23079a)) (q (w 0x1c421980850176 0x18d404a800d12e6 0x40078b49137e 0x272400e8009000e) (w 0x36019802d0016 0xe840928a1f17b1 0x3c004802d137e 0x12004c0330002))) (q (q (w 0x28740388433010a 0x25400185bb12e6 0x2c4e48001000e 0x6016800d11ae) (w 0xb4000800901a5 0x1c02b80018006 0x1f2c54380ac8007 0xe245b9876701ea)) (q (w 0x2334089808f0162 0xd3c0ff82291786 0x2aec1e680a30192 0x39401080950c2a) (w 0x295420186ff0002 0x74001800f059e 0xcc003801b0026 0x30c41e68b20800b)))) (q (q (w 0x1bac37f804f0056 0x1c00d84030006 0x144db86350daa 0x4c00780010042) (w 0x38ec00040058066 0xef40014007800e 0x1c4b486350daa 0xcc009800f000a)) (q (w 0x84002800712d6 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h59 h63 h64 h76 h100 h106 h110 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,Z941,(R Z1605 u127 127),Z2636⟩,⟨⟨Z247,Z3905,Z247,Z247⟩,(R u85 Z1103 85),(R u100 Z1845 100),Z2863⟩,⟨⟨(R u12 Z515 12),Z4006,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u57 Z1242 57),(R u100 Z2042 100),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z779,Z4088,Z779,Z779⟩,(R u85 Z1488 85),(R u110 Z2370 110),Z3467⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,Z1643,Z2700⟩,⟨⟨Z331,Z3946,Z331,Z331⟩,(R u21 Z1142 21),(R u101 Z1892 101),(R Z2907 u116 116)⟩,⟨⟨(R Z559 u76 76),Z4026,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1313,(R u57 Z2083 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z796 12),Z4128,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1516,Z2404,Z3524⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,(R Z1015 u28 28),(R u37 (R u1 Z1677 1) 37),Z2771⟩,⟨⟨Z402,Z3965,Z402,Z402⟩,Z1189,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨(R Z644 u5 5),Z4045,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1366 u28 28) u59 59),(R u44 Z2179 44),Z3317⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4146,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1541,(R u110 Z2463 110),Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u106 Z1758 106),(R u63 Z2814 63)⟩,⟨⟨(R u12 Z460 12),Z3984,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1217,(R u101 Z1995 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u110 Z713 110),Z4065,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1427,(R u37 Z2287 37),Z3385⟩,⟨Z904,(R u63 Z1566 63),Z2565,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,Z1620,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z270 u5 5),Z3911,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2875⟩,⟨⟨(R u12 Z520 12),Z4010,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u121 Z1265 121),Z2047,(R Z3183 u46 46)⟩,⟨⟨(R u12 Z783 12),Z4093,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1500,(R u110 Z2375 110),Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,Z1649,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z336,Z3952,Z336,Z336⟩,(R u85 Z1157 85),(R u101 Z1898 101),(R Z2911 u116 116)⟩,⟨⟨(R u12 Z567 12),Z4030,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1328,(R u121 (R u106 Z2100 106) 121),Z3303⟩,⟨⟨Z807,Z4133,Z807,Z807⟩,Z1520,Z2415,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,(R u101 (R u65 Z1703 65) 101),Z2792⟩,⟨⟨Z406,Z3971,Z406,Z406⟩,Z1195,Z1958,(R u121 Z2943 121)⟩,⟨⟨Z656,Z4050,Z656,Z656⟩,Z1373,Z2214,Z3322⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4151,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1545,(R u110 Z2476 110),Z3615⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3883,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1065 85),(R Z1787 u36 36),Z2829⟩,⟨⟨(R u12 Z473 12),Z3988,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1222,(R u101 Z1999 101),Z3105⟩,⟨⟨Z724,Z4071,Z724,Z724⟩,Z1435,(R u110 (R u101 Z2310 101) 110),Z3432⟩,⟨Z922,(R u63 Z1572 63),(R (R Z2589 u116 116) u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R (R Z1632 u28 28) u64 64),Z2651⟩,⟨⟨Z288,Z3915,Z288,Z288⟩,(R u85 Z1111 85),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2885 u64 64)⟩,⟨⟨Z531,Z4014,Z531,Z531⟩,(R u121 Z1277 121),Z2051,(R u110 Z3198 110)⟩,⟨⟨(R u12 Z788 12),Z4097,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1506,(R u63 Z2388 63),Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,Z1654,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3956,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u37 Z1906 37),(R u57 Z2918 57)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4035,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1339 u122 122),(R u110 (R u106 Z2148 106) 110),Z3307⟩,⟨⟨Z818,Z4137,Z818,Z818⟩,Z1529,(R Z2429 u127 127),Z3570⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R u106 (R u100 Z1749 100) 106),Z2797⟩,⟨⟨(R u65 Z434 65),Z3975,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,(R u37 Z1962 37),(R u57 Z2948 57)⟩,⟨⟨Z671,Z4056,Z671,Z671⟩,(R Z1390 u123 123),(R (R Z2221 u108 108) u123 123),Z3331⟩,⟨⟨Z883,Z4156,Z883,Z883⟩,Z1556,(R u57 Z2490 57),Z3619⟩⟩,⟨⟨⟨Z173,Z3896,Z173,Z173⟩,(R u85 Z1073 85),(R u100 Z1799 100),Z2851⟩,⟨⟨(R u106 Z495 106),Z3997,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1226,Z2019,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z771,Z4075,Z771,Z771⟩,(R Z1446 u76 76),(R u110 (R u106 Z2356 106) 110),Z3439⟩,⟨Z926,Z1582,Z2594,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z1637,Z2658⟩,⟨⟨Z308,Z3942,Z308,Z308⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),Z2894⟩,⟨⟨Z555,Z4020,Z555,Z555⟩,(R Z1309 u28 28),(R u100 Z2056 100),(R u63 Z3231 63)⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,Z1512,(R u63 Z2398 63),Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),Z1658,Z2766⟩,⟨⟨Z379,Z3961,Z379,Z379⟩,Z1180,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z619,Z4041,Z619,Z619⟩,Z1358,Z2170,(R Z3312 u127 127)⟩,⟨⟨(R Z826 u76 76),Z4142,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1537,(R Z2434 u127 127),Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u116 116),(R u106 (R u100 Z1753 100) 106),Z2804⟩,⟨⟨(R u65 Z446 65),Z3979,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R u101 Z1985 101),(R u57 Z2955 57)⟩,⟨⟨(R Z697 u46 46),Z4060,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1421,(R u44 (R u12 Z2233 12) 44),Z3341⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,(R u63 Z1560 63),Z2541,Z3639⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3900,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1080 21),Z1809,(R Z2858 u127 127)⟩,⟨⟨(R u106 Z505 106),Z4001,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1230,Z2026,(R u121 Z3138 121)⟩,⟨⟨Z775,Z4084,Z775,Z775⟩,(R u85 Z1475 85),(R u110 (R u106 Z2366 106) 110),Z3456⟩,⟨Z930,Z1591,(R Z2616 u59 59),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,(R u1 Z6 1),(R u1 Z6 1)⟩,Z943,Z1606,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z258,Z3908,Z258,Z258⟩,(R u85 Z1104 85),(R u100 Z1848 100),Z2866⟩,⟨⟨(R u12 Z517 12),Z4007,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u57 Z1245 57),(R u100 Z2043 100),(R Z3180 u64 64)⟩,⟨⟨Z780,Z4089,Z780,Z780⟩,(R u85 Z1490 85),(R u110 (R u106 Z2372 106) 110),Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,Z1645,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z333,Z3947,Z333,Z333⟩,(R u21 Z1144 21),(R u101 Z1894 101),(R Z2908 u116 116)⟩,⟨⟨(R Z560 u76 76),Z4027,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1314 u28 28),(R Z2086 u42 42),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z797,Z4129,Z797,Z797⟩,Z1517,Z2409,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1016,(R u37 (R u1 Z1678 1) 37),Z2777⟩,⟨⟨Z403,Z3966,Z403,Z403⟩,Z1190,(R u110 (R u101 Z1939 101) 110),(R u121 Z2940 121)⟩,⟨⟨Z645,Z4046,Z645,Z645⟩,(R Z1367 u59 59),Z2181,Z3318⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4148,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1542,(R u110 Z2464 110),Z3608⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,(R u85 Z1061 85),Z1765,(R u63 Z2815 63)⟩,⟨⟨(R u12 Z462 12),Z3985,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1218,(R u101 Z1996 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u110 Z715 110),Z4066,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1429,(R u37 Z2291 37),Z3388⟩,⟨Z906,(R u63 Z1569 63),Z2566,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R (R Z1628 u28 28) u64 64),(R Z2646 u123 123)⟩,⟨⟨Z284,Z3912,Z284,Z284⟩,(R u85 Z1108 85),(R (R u100 Z1866 100) u108 108),(R Z2880 u64 64)⟩,⟨⟨(R u12 Z521 12),Z4011,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u121 Z1268 121),(R u100 Z2048 100),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u12 Z784 12),Z4094,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1501,(R u110 Z2379 110),Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,Z988,Z1650,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z344,Z3953,Z344,Z344⟩,(R u85 Z1158 85),(R u101 Z1901 101),(R u57 Z2915 57)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4031,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1336 u122 122),(R u121 Z2102 121),Z3304⟩,⟨⟨Z811,Z4134,Z811,Z811⟩,Z1521,Z2417,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1026,(R u101 (R u65 Z1704 65) 101),Z2794⟩,⟨⟨(R u1 Z408 1),Z3972,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨Z657,Z4051,Z657,Z657⟩,Z1375,(R (R Z2217 u108 108) u123 123),Z3325⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4152,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1550,(R u110 Z2477 110),Z3616⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3884,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1066 85),(R u100 Z1796 100),Z2838⟩,⟨⟨Z476,Z3990,Z476,Z476⟩,Z1223,(R u101 Z2000 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z747,Z4072,Z747,Z747⟩,Z1438,(R u110 (R u101 Z2311 101) 110),Z3433⟩,⟨Z923,(R u63 Z1573 63),(R (R Z2591 u116 116) u122 122),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,Z1634,Z2652⟩,⟨⟨Z289,Z3916,Z289,Z289⟩,(R u85 Z1112 85),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2887⟩,⟨⟨Z550,Z4017,Z550,Z550⟩,(R u121 Z1280 121),Z2053,(R u110 Z3200 110)⟩,⟨⟨(R u12 Z789 12),Z4098,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1507,(R u63 Z2390 63),Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,Z995,Z1655,Z2753⟩,⟨⟨Z353,Z3957,Z353,Z353⟩,(R u85 Z1169 85),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4036,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1340 u122 122),(R u110 (R u106 Z2150 106) 110),Z3308⟩,⟨⟨Z819,Z4138,Z819,Z819⟩,Z1530,(R Z2431 u127 127),Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,(R u100 Z1750 100),Z2798⟩,⟨⟨(R u65 Z437 65),Z3976,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1202,(R u37 Z1970 37),(R u57 Z2950 57)⟩,⟨⟨Z677,Z4057,Z677,Z677⟩,(R Z1391 u123 123),(R Z2222 u123 123),Z3333⟩,⟨⟨Z894,Z4157,Z894,Z894⟩,(R u63 Z1557 63),Z2511,Z3620⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3897,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1800 100),(R Z2853 u127 127)⟩,⟨⟨Z502,Z3998,Z502,Z502⟩,Z1227,Z2020,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z772,Z4076,Z772,Z772⟩,(R u21 Z1449 21),(R u110 (R u106 Z2361 106) 110),Z3446⟩,⟨Z927,Z1584,Z2604,Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,Z1639,Z2660⟩,⟨⟨Z309,Z3943,Z309,Z309⟩,(R u21 Z1132 21),(R u101 Z1889 101),Z2899⟩,⟨⟨Z556,Z4021,Z556,Z556⟩,(R Z1310 u28 28),Z2057,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z793,Z4125,Z793,Z793⟩,Z1513,(R u63 Z2399 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1011 u28 28),Z1659,Z2767⟩,⟨⟨Z396,Z3962,Z396,Z396⟩,Z1182,(R u110 (R u101 Z1933 101) 110),(R u57 Z2927 57)⟩,⟨⟨Z621,Z4042,Z621,Z621⟩,(R (R Z1363 u28 28) u59 59),(R u44 Z2171 44),(R Z3313 u127 127)⟩,⟨⟨(R Z828 u76 76),Z4143,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1538,Z2435,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u116 116),(R u100 Z1754 100),Z2806⟩,⟨⟨(R u65 Z447 65),Z3981,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R u101 Z1986 101),Z3052⟩,⟨⟨(R u110 Z704 110),Z4061,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1422,(R u44 (R u12 Z2242 12) 44),Z3351⟩,⟨⟨Z899,Z4163,Z899,Z899⟩,Z1561,Z2554,Z3641⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3901,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1081 21),Z1810,Z2859⟩,⟨⟨(R Z506 u76 76),Z4002,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1232,Z2031,(R u121 Z3150 121)⟩,⟨⟨Z776,Z4085,Z776,Z776⟩,(R u85 Z1481 85),(R u110 (R u106 Z2367 106) 110),Z3458⟩,⟨Z932,Z1596,(R Z2618 u59 59),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,Z944,Z1608,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z261,Z3909,Z261,Z261⟩,(R u85 Z1105 85),(R u100 Z1851 100),Z2869⟩,⟨⟨(R u12 Z518 12),Z4008,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u57 Z1248 57),(R u100 Z2044 100),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z781,Z4090,Z781,Z781⟩,(R u85 Z1493 85),(R u110 (R u106 Z2373 106) 110),Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,Z983,Z1646,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z334,Z3948,Z334,Z334⟩,(R u21 Z1145 21),(R u101 Z1895 101),Z2909⟩,⟨⟨(R Z562 u76 76),Z4028,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1316,(R u121 (R u106 Z2093 106) 121),Z3301⟩,⟨⟨Z805,Z4130,Z805,Z805⟩,Z1518,Z2412,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1017,(R u101 (R u65 Z1692 65) 101),Z2790⟩,⟨⟨Z404,Z3967,Z404,Z404⟩,Z1191,(R u110 (R u101 Z1940 101) 110),(R u121 Z2941 121)⟩,⟨⟨Z647,Z4047,Z647,Z647⟩,Z1369,Z2188,Z3319⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4149,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1543,(R u110 Z2465 110),Z3613⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3881,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1062 85),Z1782,(R u63 Z2823 63)⟩,⟨⟨(R u12 Z470 12),Z3986,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1219,(R u101 Z1997 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u110 Z717 110),Z4069,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1431,(R u110 (R u101 Z2304 101) 110),Z3390⟩,⟨Z920,Z1570,Z2567,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,Z956,(R (R Z1629 u28 28) u64 64),Z2648⟩,⟨⟨Z285,Z3913,Z285,Z285⟩,(R u85 Z1109 85),(R (R u100 Z1867 100) u116 116),(R Z2881 u64 64)⟩,⟨⟨(R u12 Z522 12),Z4012,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u121 Z1271 121),(R u100 Z2049 100),(R u110 Z3187 110)⟩,⟨⟨Z785,Z4095,Z785,Z785⟩,Z1503,Z2382,Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,Z1651,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z345,Z3954,Z345,Z345⟩,(R u85 Z1159 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2916 57)⟩,⟨⟨(R u12 Z570 12),Z4032,(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1337 u122 122),(R u121 Z2106 121),Z3305⟩,⟨⟨Z812,Z4135,Z812,Z812⟩,Z1525,Z2421,Z3568⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3862,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,Z1712,Z2795⟩,⟨⟨(R u1 Z411 1),Z3973,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z666 u69 69),Z4052,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1384,(R (R Z2219 u108 108) u123 123),Z3327⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4154,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1553,(R Z2486 u108 108),Z3617⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3885,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1068 85),(R u100 Z1797 100),Z2839⟩,⟨⟨Z491,Z3991,Z491,Z491⟩,Z1224,Z2009,(R u57 Z3111 57)⟩,⟨⟨Z749,Z4073,Z749,Z749⟩,(R Z1441 u76 76),(R u101 Z2316 101),Z3434⟩,⟨Z924,Z1574,(R Z2592 u122 122),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,Z1635,Z2654⟩,⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u37 Z1875 37),Z2888⟩,⟨⟨Z551,Z4018,Z551,Z551⟩,Z1282,(R u100 Z2054 100),(R u110 Z3204 110)⟩,⟨⟨(R u12 Z790 12),Z4099,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1510,(R u63 Z2392 63),Z3514⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,Z996,Z1656,Z2764⟩,⟨⟨Z363,Z3958,Z363,Z363⟩,(R u85 Z1170 85),(R u37 Z1909 37),(R u57 Z2924 57)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4037,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1341,(R u110 (R u106 Z2161 106) 110),Z3309⟩,⟨⟨Z823,Z4139,Z823,Z823⟩,Z1532,(R Z2432 u127 127),Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1037 u116 116),(R u100 Z1751 100),Z2802⟩,⟨⟨(R u65 Z440 65),Z3977,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1205,(R u37 Z1971 37),(R u57 Z2951 57)⟩,⟨⟨(R Z694 u46 46),Z4058,(R Z694 u46 46),(R Z694 u46 46)⟩,(R Z1392 u123 123),(R u44 Z2229 44),Z3337⟩,⟨⟨Z896,Z4158,Z896,Z896⟩,Z1558,(R u121 Z2516 121),Z3633⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3898,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1077 21),(R u100 Z1801 100),(R Z2854 u127 127)⟩,⟨⟨(R u106 Z503 106),Z3999,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1228,Z2021,(R u57 Z3124 57)⟩,⟨⟨Z773,Z4077,Z773,Z773⟩,(R u21 Z1452 21),(R u110 (R u106 Z2362 106) 110),Z3447⟩,⟨Z928,Z1585,Z2610,Z3701⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,Z972,Z1640,Z2662⟩,⟨⟨(R Z323 u5 5),Z3944,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1890 101),Z2901⟩,⟨⟨Z557,Z4024,Z557,Z557⟩,(R Z1311 u28 28),Z2061,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z794 12),Z4126,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1514,(R u63 Z2401 63),Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1013 u28 28),(R u37 (R u1 Z1666 1) 37),Z2768⟩,⟨⟨Z400,Z3963,Z400,Z400⟩,Z1187,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,(R (R Z1364 u28 28) u59 59),(R u44 Z2175 44),(R Z3314 u127 127)⟩,⟨⟨(R Z829 u76 76),Z4144,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1539,(R u44 Z2440 44),Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u116 116),(R u106 Z1755 106),(R u63 Z2811 63)⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,Z1215,(R u101 Z1987 101),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨(R u110 Z707 110),Z4062,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1424,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3378⟩,⟨⟨Z901,Z4165,Z901,Z901⟩,(R u63 Z1562 63),Z2562,Z3644⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3902,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1083 21),Z1811,Z2860⟩,⟨⟨Z512,Z4003,Z512,Z512⟩,Z1235,(R Z2033 u36 36),(R Z3155 u127 127)⟩,⟨⟨Z777,Z4086,Z777,Z777⟩,(R u85 Z1482 85),(R u110 (R u106 Z2368 106) 110),Z3460⟩,⟨Z934,(R Z1601 u127 127),(R Z2619 u59 59),Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,Z1609,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z262,Z3910,Z262,Z262⟩,(R u85 Z1106 85),(R u100 Z1857 100),Z2872⟩,⟨⟨(R u12 Z519 12),Z4009,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u57 Z1251 57),Z2045,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u12 Z782 12),Z4092,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1496,(R u110 (R u106 Z2374 106) 110),Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,Z984,Z1647,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z335,Z3951,Z335,Z335⟩,(R u85 Z1156 85),(R u101 Z1896 101),(R Z2910 u116 116)⟩,⟨⟨(R u12 Z566 12),Z4029,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1326,(R u121 (R u106 Z2096 106) 121),Z3302⟩,⟨⟨Z806,Z4131,Z806,Z806⟩,Z1519,Z2413,Z3563⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1020,(R u101 (R u65 Z1698 65) 101),Z2791⟩,⟨⟨Z405,Z3968,Z405,Z405⟩,Z1193,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z648,Z4048,Z648,Z648⟩,Z1370,(R Z2196 u59 59),Z3321⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4150,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1544,(R u110 Z2475 110),Z3614⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3882,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1064 85),Z1785,(R u63 Z2824 63)⟩,⟨⟨(R u12 Z471 12),Z3987,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1220,(R u101 Z1998 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z718,Z4070,Z718,Z718⟩,Z1433,(R u110 (R u101 Z2307 101) 110),Z3395⟩,⟨Z921,(R u63 Z1571 63),(R (R Z2588 u116 116) u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,Z957,(R (R Z1631 u28 28) u64 64),Z2649⟩,⟨⟨Z287,Z3914,Z287,Z287⟩,(R u85 Z1110 85),(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2884 u64 64)⟩,⟨⟨Z528,Z4013,Z528,Z528⟩,(R u121 Z1274 121),(R u100 Z2050 100),(R u110 Z3192 110)⟩,⟨⟨Z787,Z4096,Z787,Z787⟩,Z1504,(R u63 Z2385 63),Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,Z1653,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z346,Z3955,Z346,Z346⟩,(R u85 Z1166 85),Z1905,(R u57 Z2917 57)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4034,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1338 u122 122),(R u121 Z2109 121),Z3306⟩,⟨⟨Z813,Z4136,Z813,Z813⟩,Z1527,Z2426,Z3569⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1029,(R (R Z1734 u36 36) u42 42),Z2796⟩,⟨⟨(R u1 Z423 1),Z3974,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1200,(R u37 Z1961 37),(R u57 Z2947 57)⟩,⟨⟨(R Z669 u69 69),Z4055,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1389 u123 123),(R (R Z2220 u108 108) u123 123),Z3328⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4155,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1554,Z2488,Z3618⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1069 85),(R u100 Z1798 100),Z2842⟩,⟨⟨(R u106 Z492 106),Z3992,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1225,Z2011,(R u57 Z3112 57)⟩,⟨⟨Z768,Z4074,Z768,Z768⟩,(R Z1445 u76 76),(R u101 Z2317 101),Z3437⟩,⟨Z925,Z1580,(R (R Z2593 u116 116) u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,Z1636,Z2656⟩,⟨⟨Z305,Z3941,Z305,Z305⟩,(R u21 Z1130 21),(R u37 Z1879 37),Z2893⟩,⟨⟨Z554,Z4019,Z554,Z554⟩,Z1288,(R u100 Z2055 100),(R Z3206 u122 122)⟩,⟨⟨Z791,Z4100,Z791,Z791⟩,Z1511,(R u63 Z2394 63),Z3515⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1002,Z1657,Z2765⟩,⟨⟨Z378,Z3959,Z378,Z378⟩,(R u85 Z1171 85),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4040,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1352,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3310⟩,⟨⟨(R Z825 u76 76),Z4141,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1533,(R Z2433 u127 127),Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1038 u116 116),(R u106 (R u100 Z1752 100) 106),Z2803⟩,⟨⟨(R u65 Z443 65),Z3978,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1206,(R u37 Z1974 37),(R u57 Z2953 57)⟩,⟨⟨(R Z695 u46 46),Z4059,(R Z695 u46 46),(R Z695 u46 46)⟩,(R Z1393 u123 123),(R u44 (R u12 Z2230 12) 44),Z3339⟩,⟨⟨Z897,Z4159,Z897,Z897⟩,Z1559,Z2537,Z3635⟩⟩,⟨⟨⟨Z179,Z3899,Z179,Z179⟩,(R u21 Z1078 21),Z1808,(R Z2856 u127 127)⟩,⟨⟨(R u106 Z504 106),Z4000,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1229,Z2025,(R u121 Z3137 121)⟩,⟨⟨Z774,Z4083,Z774,Z774⟩,(R u21 Z1461 21),(R u110 Z2365 110),Z3452⟩,⟨Z929,Z1587,(R Z2615 u59 59),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,Z979,Z1641,Z2665⟩,⟨⟨(R Z326 u5 5),Z3945,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1140 21),(R u101 Z1891 101),(R Z2906 u116 116)⟩,⟨⟨Z558,Z4025,Z558,Z558⟩,(R Z1312 u28 28),Z2064,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z795 12),Z4127,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1515,(R u63 Z2402 63),Z3522⟩⟩,⟨⟨⟨Z87,Z3837,Z87,Z87⟩,(R Z1014 u28 28),(R u37 (R u1 Z1672 1) 37),Z2770⟩,⟨⟨Z401,Z3964,Z401,Z401⟩,Z1188,(R u110 (R u101 Z1936 101) 110),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z643 u5 5),Z4044,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1365 u28 28) u59 59),(R u44 Z2177 44),(R Z3315 u127 127)⟩,⟨⟨Z830,Z4145,Z830,Z830⟩,Z1540,(R (R Z2459 u46 46) u64 64),Z3598⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1757,Z2813⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,Z1216,(R u101 Z1988 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u110 Z710 110),Z4063,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1425,Z2276,Z3384⟩,⟨Z903,(R u63 Z1563 63),Z2563,Z3645⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3903,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1085 21),Z1817,Z2862⟩,⟨⟨(R u12 Z513 12),Z4004,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u57 Z1239 57),(R Z2034 u36 36),Z3158⟩,⟨⟨(R u12 Z778 12),Z4087,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u85 Z1487 85),(R u110 Z2369 110),Z3465⟩,⟨Z936,(R Z1603 u127 127),(R Z2620 u59 59),Z3730⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
