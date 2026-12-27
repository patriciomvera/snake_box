import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2607958 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218149) (lf 118211661586583) (lf 3408193)) (node (lf 10035389090457605750792) (lf 12416639145) (lf 14967070935) (lf 9664225296)) (node (lf 118209782145159) (lf 1859779) (lf 1925347) (lf 14228414548)) (node (lf 10773132750418740527108) (lf 5436448837) (lf 16040845503) (lf 138551887888456))) (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 16846119067) (lf 3260747)) (node (lf 14161240211) (lf 4094124061) (lf 123709890896033) (lf 116558433779736)) (node (lf 87421711769747) (lf 56630151028807) (lf 16040911023) (lf 109962437656616)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 3326211) (lf 15772467302))) (node (node (lf 22541666164743) (lf 12550856883) (lf 121510733455517) (lf 3490145)) (node (lf 14295670917) (lf 139100905971869) (lf 61029808136231) (lf 117658213859356)) (node (lf 88521357615255) (lf 8486466157489704943750) (lf 1024085) (lf 12080472116)) (node (lf 10920940892388331929608) (lf 6510223433) (lf 3424537) (lf 10920940892388331929608))) (node (node (lf 110512261111941) (lf 170428463505430) (lf 9298154428528259072156) (lf 3506545)) (node (lf 47832446984199) (lf 12819292319) (lf 7047274537) (lf 123155906297886)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 68726792364093) (lf 14228676692)) (node (lf 1417379) (lf 14698586323) (lf 3522857) (lf 1417379)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 118211594469526) (lf 3522881)) (node (lf 7674638247921714299016) (lf 12416524441) (lf 14967038111) (lf 123154966773776)) (node (lf 153933305790472) (lf 117111747322053) (lf 8389500973) (lf 15033720928)) (node (lf 12148121765) (lf 14027432133) (lf 140753462083774) (lf 14227955796))) (node (node (lf 13221798021) (lf 401453) (lf 53332555816989) (lf 3359063)) (node (lf 12147990675) (lf 8389107765) (lf 9445746397716005126304) (lf 15771828248)) (node (lf 981871590655615122) (lf 98531217785703672605851654) (lf 1657385143260479536) (lf 126455112319016)) (node (lf 127005875314855) (lf 14027448463) (lf 3482023) (lf 127005875314855))) (node (node (lf 22541666230281) (lf 4094074917) (lf 123709890928797) (lf 3457383)) (node (lf 954862087250788484) (lf 1135011022429847708) (lf 13208364209916567142438) (lf 15771861020)) (node (lf 8191075032088930599054) (lf 12101532530700077023300) (lf 2097384) (lf 13087719478)) (node (lf 101716705222823) (lf 123709085573321) (lf 3391773) (lf 101716705222823))) (node (node (lf 9887797121271134789636) (lf 101717107957911) (lf 53332690001999) (lf 3187075)) (node (lf 87421443301511) (lf 175926021685296) (lf 15638257865) (lf 11274616867)) (node (lf 1008894837821505688) (lf 647245) (lf 141304224653533) (lf 15033983072)) (node (lf 1532079) (lf 14698569875) (lf 3260715) (lf 1532079)))) (node (node (node (lf 1597575) (lf 12819243183) (lf 6376104027) (lf 3227975)) (node (lf 1812127763) (lf 12685107355) (lf 53332690051153) (lf 10200834072)) (node (lf 18790686728) (lf 117111478853765) (lf 15906480301) (lf 1335403)) (node (lf 1368103) (lf 14832738501) (lf 2105569) (lf 126458199326806))) (node (node (lf 11208302727) (lf 401425) (lf 53332555702301) (lf 3539287)) (node (lf 12147990681) (lf 33538661785629) (lf 15906709701) (lf 10940022812)) (node (lf 1279072875734867994) (lf 118210990497927) (lf 1657384043480219696) (lf 100067638165556)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 3211529) (lf 6715398561535624495238))) (node (node (lf 79790579942186610048679940) (lf 103916265447589) (lf 139103053717709) (lf 3342701)) (node (lf 47830433718291) (lf 4228309039) (lf 131407143297191) (lf 92369580261406)) (node (lf 8191210140077751713934) (lf 12101532530700077023240) (lf 17181769912) (lf 123157516910646)) (node (lf 8560118009301034123428) (lf 114912724066449) (lf 3178789) (lf 8560118009301034123428))) (node (node (lf 918828892453707908) (lf 855785096552530086) (lf 123710025195735) (lf 3506557)) (node (lf 118207768879239) (lf 21475344432) (lf 1908937) (lf 12214255651)) (node (lf 1351843) (lf 1679555) (lf 1153060609606779068) (lf 16912449603)) (node (lf 1053944579064430754) (lf 120960574963908) (lf 3473717) (lf 1053944579064430754)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 14832853147) (lf 3490121)) (node (lf 1728659) (lf 16845856923) (lf 193520556802128) (lf 100065759117336)) (node (lf 828750302635278472) (lf 14295801989) (lf 7449927759) (lf 98967321215016)) (node (lf 56627600613383) (lf 15906480269) (lf 3195139) (lf 126458870415456))) (node (node (lf 11208417415) (lf 97318457409680) (lf 123709890978005) (lf 3375457)) (node (lf 14295670937) (lf 139100906021045) (lf 127558517031076) (lf 10469531676)) (node (lf 14832378013) (lf 127007486173319) (lf 1859795) (lf 116560312827956)) (node (lf 22542605918217) (lf 6510223439) (lf 3244303) (lf 22542605918217))) (node (node (lf 110512261111943) (lf 1499191) (lf 9298167940976811344076) (lf 3408241)) (node (lf 47830433718279) (lf 12819325111) (lf 1071984270166769830) (lf 13087522846)) (node (lf 88521357598865) (lf 128107132035271) (lf 2056411) (lf 138550679928886)) (node (lf 8560118009301034107016) (lf 1008921229322190992) (lf 3375401) (lf 8560118009301034107016))) (node (node (lf 96217938927759) (lf 855784546461073558) (lf 15101321431) (lf 86871082516496)) (node (lf 118209782145171) (lf 581699) (lf 893035) (lf 1597603)) (node (lf 1351717) (lf 1925327) (lf 17249034463) (lf 123158724870216)) (node (lf 4094009381) (lf 188022327394326) (lf 3506487) (lf 4094009381))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906349229) (lf 122609976533143) (lf 3440961)) (node (lf 10035389090457605734408) (lf 12416639129) (lf 14967070879) (lf 109960827043856)) (node (lf 6715326495144419672198) (lf 1613893) (lf 2056427) (lf 14362001443)) (node (lf 11611218085) (lf 6241787981) (lf 140754267521246) (lf 117661971955796))) (node (node (lf 13221568645) (lf 1450033) (lf 9224371956933029675162) (lf 3293515)) (node (lf 10537345171) (lf 8389107771) (lf 141302345474209) (lf 117657945423896)) (node (lf 102815008792731) (lf 56630687899719) (lf 16040714415) (lf 116559507521576)) (node (lf 100617059377319) (lf 14027448519) (lf 3350935) (lf 138553901154406))) (node (node (lf 40133852209159) (lf 12282388627) (lf 139103053766813) (lf 3514795)) (node (lf 810733705035399300) (lf 139100905906333) (lf 1612349146718330950) (lf 123155772080156)) (node (lf 88521357582479) (lf 1646665) (lf 1024053) (lf 15772057652)) (node (lf 10920940892388331913224) (lf 53331750363153) (lf 3473689) (lf 10920940892388331913224))) (node (node (lf 92919001391241) (lf 170427993604118) (lf 9298167940976408625308) (lf 3539313)) (node (lf 87421443301523) (lf 12819226783) (lf 57731273269289) (lf 126454441230366)) (node (lf 123705863938193) (lf 1044945627757707400) (lf 1711436585126035516) (lf 14362001475)) (node (lf 1532077) (lf 14295916691) (lf 3162411) (lf 1532077)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 122060220711062) (lf 3547567)) (node (lf 7674638256168252850316) (lf 833265998702641304) (lf 14966972575) (lf 138548129792016)) (node (lf 18790686742) (lf 13758963909) (lf 13429788191944845393964) (lf 15435874339)) (node (lf 11611185285) (lf 14832771277) (lf 137454927200446) (lf 15772319828))) (node (node (lf 4765048839) (lf 3288670225) (lf 68725987057749) (lf 3424599)) (node (lf 14295474323) (lf 4094009373) (lf 1153045214564843680) (lf 138548666662936)) (node (lf 981886983818403986) (lf 118211393167559) (lf 13577299093589848621104) (lf 11275165736)) (node (lf 127004935774343) (lf 14966972615) (lf 3514795) (lf 127004935774343))) (node (node (lf 40133852274697) (lf 169328817643556) (lf 139103322218701) (lf 3506535)) (node (lf 954862087519273092) (lf 1135011022027194524) (lf 131407277777095) (lf 138548935098396)) (node (lf 8191210140627843104918) (lf 12101424440460528091144) (lf 17181769912) (lf 109963377180726)) (node (lf 101716168335497) (lf 114912858284177) (lf 3522845) (lf 101716168335497))) (node (node (lf 86321394720901) (lf 105015777091751) (lf 53332690001951) (lf 3219847)) (node (lf 100615985504407) (lf 175926021685296) (lf 15638257833) (lf 11275624488)) (node (lf 1335331) (lf 745549) (lf 141304224653501) (lf 15435874371)) (node (lf 1925295) (lf 8043744303020015894674) (lf 3309867) (lf 1925295)))) (node (node (node (lf 1335443) (lf 11879702671) (lf 14967087323) (lf 3375433)) (node (lf 1237139) (lf 12819325107) (lf 193520556818524) (lf 10939990040)) (node (lf 12416393367) (lf 13490495621) (lf 139104127393965) (lf 1925283)) (node (lf 30239724216359) (lf 15906480325) (lf 17249050849) (lf 14362173526))) (node (node (lf 13355786375) (lf 97318524493969) (lf 68725987057693) (lf 3277149)) (node (lf 14295474329) (lf 68723570810909) (lf 15906709669) (lf 92369446043676)) (node (lf 1279072875734867980) (lf 127007083520135) (lf 2056419) (lf 12080144436)) (node (lf 8486285992611741450374) (lf 16040714383) (lf 3178765) (lf 8486285992611741450374))) (node (node (lf 92918464454791) (lf 12685090997) (lf 121510330736797) (lf 3211631)) (node (lf 30238650343447) (lf 4228309023) (lf 1071984270166999238) (lf 98966650126366)) (node (lf 88521357631641) (lf 12101532530700077006856) (lf 2072827) (lf 126456051843126)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 3227941) (lf 8560081976655523119240))) (node (node (lf 9961593105864873598982) (lf 855785096552530070) (lf 15101321435) (lf 3539325)) (node (lf 118209782161559) (lf 21475328048) (lf 1908905) (lf 12215148598)) (node (lf 1368227) (lf 1794253) (lf 1139548160517701820) (lf 16913031292)) (node (lf 1417261) (lf 1761367) (lf 3522869) (lf 1417261)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 16846151899) (lf 3539273)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 123710025212113) (lf 10201096216)) (node (lf 1269787) (lf 7822338331541218279556) (lf 7449927727) (lf 100066832859176)) (node (lf 56628540203047) (lf 1695823) (lf 3227907) (lf 15772418144))) (node (node (lf 13355901063) (lf 12282405043) (lf 139103322218715) (lf 3408225)) (node (lf 12147990661) (lf 139100906021021) (lf 129757540286628) (lf 13087506460)) (node (lf 1302559) (lf 127008023044231) (lf 1859763) (lf 117659824472116)) (node (lf 57727112224777) (lf 53331750395977) (lf 3490065) (lf 57727112224777))) (node (node (lf 84122371432581) (lf 34638307581975) (lf 8265136760400524181660) (lf 3441009)) (node (lf 47832447000599) (lf 12819325087) (lf 1071983720075411622) (lf 109961766567966)) (node (lf 123705863954585) (lf 128106595147913) (lf 2056379) (lf 13422362691)) (node (lf 385069) (lf 1008921229322158224) (lf 3424553) (lf 385069))) (node (node (lf 113810124972175) (lf 101717107974313) (lf 15101321423) (lf 92368640737296)) (node (lf 100615985488007) (lf 1614019) (lf 909419) (lf 13422362659)) (node (lf 29140078370853) (lf 1794243) (lf 17248936159) (lf 126457259802696)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3522871) (lf 12685025453))))) (node (node (node (node (lf 1106053) (lf 15906218125) (lf 122060220809414) (lf 3473729)) (node (lf 6493974569610265067656) (lf 12416622761) (lf 14967038159) (lf 116557896908816)) (node (lf 7895918115861830975622) (lf 46734412161093) (lf 1941613) (lf 14362632278)) (node (lf 12148088997) (lf 5436448781) (lf 140754267521214) (lf 123159530176596))) (node (node (lf 1351813) (lf 401455) (lf 1810525) (lf 3342667)) (node (lf 12147957907) (lf 4094074925) (lf 1153045214564942032) (lf 123155503644696)) (node (lf 120407194837147) (lf 56630687948871) (lf 1076488969238724782) (lf 117659019165736)) (node (lf 127005338443943) (lf 14966989007) (lf 3416479) (lf 16912449643))) (node (node (lf 22541666164741) (lf 6863008549520194945170) (lf 123709890928845) (lf 3539297)) (node (lf 954848893111255172) (lf 851282596235411612) (lf 1612349146718330918) (lf 126454307012636)) (node (lf 105014166282391) (lf 44535120453701) (lf 696373) (lf 138550545711156)) (node (lf 101716168335525) (lf 5436416017) (lf 3490073) (lf 101716168335525))) (node (node (lf 110512261177481) (lf 1396149973036613654) (lf 1826911) (lf 3252619)) (node (lf 100615582834835) (lf 860289795624386718) (lf 7047028777) (lf 15771877406)) (node (lf 123705863905425) (lf 1044949476249747592) (lf 141304224768237) (lf 14362894422)) (node (lf 1925293) (lf 14698602707) (lf 3195179) (lf 1925293)))) (node (node (node (lf 1204359) (lf 4228243471) (lf 999917328870719638) (lf 3178821)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 8265145767599913156766) (lf 85772107743256)) (node (lf 153933305790472) (lf 112713432342661) (lf 16980484301) (lf 15436374118)) (node (lf 12148056197) (lf 15906513101) (lf 2105597) (lf 138552693194836))) (node (node (lf 9597689991) (lf 401449) (lf 53332555767837) (lf 3473751)) (node (lf 14295670931) (lf 8389107757) (lf 1153045214430625952) (lf 86871887822876)) (node (lf 981886983952621714) (lf 127007486189767) (lf 1657385143260282928) (lf 15771959336)) (node (lf 127005875364007) (lf 16040714439) (lf 3547567) (lf 127005875364007))) (node (node (lf 40134926016521) (lf 101716973740197) (lf 123709890863261) (lf 3539303)) (node (lf 1237015) (lf 1564735) (lf 128108608413863) (lf 10603487262)) (node (lf 8191210140627843104910) (lf 99135754491495030974873608) (lf 2097336) (lf 116560447045686)) (node (lf 101716168319113) (lf 123709085573265) (lf 3490079) (lf 101716168319113))) (node (node (lf 95118293082253) (lf 105015777091735) (lf 52232909938719) (lf 3391869)) (node (lf 118208171548823) (lf 21475344444) (lf 15638257865) (lf 12080021539)) (node (lf 303139) (lf 12175328519692063703106) (lf 1153060609606910172) (lf 15436636262)) (node (lf 1532067) (lf 1744981) (lf 3326251) (lf 1532067)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 14832853203) (lf 3424585)) (node (lf 1269907) (lf 12819325083) (lf 1585320401457348688) (lf 92369177608216)) (node (lf 101715631349911) (lf 14295867589) (lf 1135037413930401964) (lf 16912449571)) (node (lf 30239321546759) (lf 15906611405) (lf 3162371) (lf 15772336214))) (node (node (lf 11208351879) (lf 97318390276241) (lf 68725718556701) (lf 3211615)) (node (lf 12147957893) (lf 68723570745373) (lf 129757943185604) (lf 98966515908636)) (node (lf 12684861595) (lf 127008023109831) (lf 2056403) (lf 13087703092)) (node (lf 8486322024707295297670) (lf 1712209) (lf 3244301) (lf 8486322024707295297670))) (node (node (lf 110510650499207) (lf 12416622757) (lf 139103053717661) (lf 3285391)) (node (lf 47830836387863) (lf 11732412989545260630046) (lf 1071984270166999206) (lf 100066161770526)) (node (lf 88521357631633) (lf 114912455614661) (lf 16980599003) (lf 12214689846)) (node (lf 8560118005452542083208) (lf 1008921229322191048) (lf 3211559) (lf 8560118005452542083208))) (node (node (lf 87420906365063) (lf 828762948696850582) (lf 123710025195679) (lf 3383707)) (node (lf 100615985488019) (lf 1597507) (lf 15638012073) (lf 1597475)) (node (lf 1466531) (lf 1695939) (lf 1153060608667254972) (lf 116561655005256)) (node (lf 3288703013) (lf 188022797295686) (lf 3359031) (lf 3288703013)))) (node (node (node (lf 4630814725) (lf 16040583343) (lf 14967070875) (lf 3195211)) (node (lf 12013723795) (lf 1548349) (lf 123710025113761) (lf 13087473688)) (node (lf 32437673631771) (lf 1630279) (lf 13503516619794991923246) (lf 11274838056)) (node (lf 56628540137479) (lf 6376005711) (lf 3252619) (lf 138553498501216))) (node (node (lf 13356032135) (lf 12550840499) (lf 123709890977949) (lf 3440993)) (node (lf 14295474309) (lf 103915996946589) (lf 129757942939812) (lf 109961632350236)) (node (lf 52231030431771) (lf 7896134315035445444742) (lf 1728691) (lf 123157382692916)) (node (lf 10920940892388331929636) (lf 5436448841) (lf 3375385) (lf 10920940892388331929636))) (node (node (lf 110510650499205) (lf 1396149973036613654) (lf 9298167940976811344028) (lf 3457393)) (node (lf 47832446984211) (lf 105015642808479) (lf 1908841) (lf 116558836432926)) (node (lf 123705863954577) (lf 1044949476249747652) (lf 16846119099) (lf 13423370312)) (node (lf 10994736881380318609442) (lf 1008921229187940496) (lf 3457321) (lf 10994736881380318609442))) (node (node (lf 96217938911367) (lf 101717107974297) (lf 123710025097375) (lf 98965710602256)) (node (lf 118208171532423) (lf 1630403) (lf 1941739) (lf 13423108168)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 17248936127) (lf 13422649416)) (node (lf 15906250925) (lf 1540282755446259734) (lf 3277119) (lf 15906250925))))) (node (node (node (node (lf 1204357) (lf 4228259887) (lf 122060220809366) (lf 3506497)) (node (lf 7674566190327676371080) (lf 12416622745) (lf 122609976598687) (lf 117657408552976)) (node (lf 1253401) (lf 11953868503918561476612) (lf 8389501005) (lf 15033172003)) (node (lf 11342749829) (lf 6241755205) (lf 140754267390142) (lf 126458065109076))) (node (node (lf 1613957) (lf 3288703017) (lf 68725987057755) (lf 3391829)) (node (lf 14295441555) (lf 4094074909) (lf 1153045214564941984) (lf 126454038577176)) (node (lf 837756402579759250) (lf 56630687883271) (lf 1657385143260479568) (lf 123156577386536)) (node (lf 100616656707719) (lf 16040730831) (lf 3449251) (lf 16913358972))) (node (node (lf 40133852209157) (lf 1482805) (lf 139103322218709) (lf 3359079)) (node (lf 954862087519273106) (lf 1135011022429913244) (lf 1612345848116068390) (lf 10469859356)) (node (lf 7010483411371519295630) (lf 57729259970569) (lf 17248886969) (lf 12214362166)) (node (lf 128104447402149) (lf 6510223377) (lf 3522841) (lf 128104447402149))) (node (node (lf 7379454317793297612932) (lf 101717107957927) (lf 53332690034775) (lf 3449251)) (node (lf 118207768879251) (lf 4228358193) (lf 1908967) (lf 138549069316126)) (node (lf 725166411895472272) (lf 1044949476249731208) (lf 141304224768221) (lf 15033172035)) (node (lf 1433763) (lf 14430134419) (lf 3244331) (lf 1433763)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 1794139) (lf 3342661)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 1843297) (lf 86871619387416)) (node (lf 153933305790472) (lf 14295834821) (lf 16980484269) (lf 1925155)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 17249050849) (lf 123159664394326))) (node (node (lf 10134560903) (lf 3288670225) (lf 68725987057741) (lf 3490135)) (node (lf 10537345157) (lf 8389107741) (lf 1892579) (lf 10469269532)) (node (lf 1286173) (lf 127008023060679) (lf 1657385142991847472) (lf 138549740404776)) (node (lf 127005875298439) (lf 13893165199) (lf 3383707) (lf 127005875298439))) (node (node (lf 40134926082057) (lf 12416622771) (lf 139103322218653) (lf 3309933)) (node (lf 30238247673875) (lf 4228341815) (lf 127008828350631) (lf 10940039198)) (node (lf 8191210140627843072142) (lf 12101532526851584983048) (lf 1900728) (lf 117659958689846)) (node (lf 6789194545579406164104) (lf 123709085556937) (lf 3522847) (lf 6789194545579406164104))) (node (node (lf 112710479126669) (lf 101717107859607) (lf 12913148743045081579550) (lf 3416479)) (node (lf 100615582834823) (lf 175926021685296) (lf 15638257833) (lf 12080930868)) (node (lf 319523) (lf 1695949) (lf 1153060609606910140) (lf 1925187)) (node (lf 1925307) (lf 186923151433796) (lf 3391797) (lf 1925307)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 16846135515) (lf 3457353)) (node (lf 1466515) (lf 12550824091) (lf 193520556818512) (lf 98966247473176)) (node (lf 12416458905) (lf 13758931077) (lf 1957999) (lf 16912769148)) (node (lf 56628540153895) (lf 14832738445) (lf 3187075) (lf 138552827412566))) (node (node (lf 13355835527) (lf 97318457409704) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 14295441541) (lf 103916399665309) (lf 129757943185572) (lf 100066027552796)) (node (lf 12684894365) (lf 118211393151111) (lf 2056371) (lf 109963242962996)) (node (lf 1384489) (lf 53331750412361) (lf 3211535) (lf 1384489))) (node (node (lf 110511187370119) (lf 846777897163571364) (lf 139103053652125) (lf 3375473)) (node (lf 30238247673863) (lf 105015911309471) (lf 1044962122311188646) (lf 10603749406)) (node (lf 123705863954589) (lf 110514274869385) (lf 16980598971) (lf 15772074038)) (node (lf 8560118009301034123400) (lf 941365585509941392) (lf 3309863) (lf 8560118009301034123400))) (node (node (lf 113809185431687) (lf 855785096552431766) (lf 123710025162959) (lf 83572547584016)) (node (lf 118208171532435) (lf 565315) (lf 15638012073) (lf 1335363)) (node (lf 1859747) (lf 1794255) (lf 17249034479) (lf 117661166649416)) (node (lf 7315267629) (lf 188022797295638) (lf 3473719) (lf 7315267629)))) (node (node (node (lf 1122437) (lf 16040452239) (lf 14698569883) (lf 3244363)) (node (lf 12013756563) (lf 4094124085) (lf 141302345474257) (lf 109961363914776)) (node (lf 50029859676187) (lf 47834058006599) (lf 16040911055) (lf 13087604776)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 3293443) (lf 15435915366))) (node (node (lf 1122313) (lf 12148170899) (lf 139103053766869) (lf 3473761)) (node (lf 14295670941) (lf 139100905971885) (lf 1892455) (lf 116558702215196)) (node (lf 10551960982613777399830) (lf 8486430125394151096454) (lf 137454121795762) (lf 126455917625396)) (node (lf 10920940888539839889416) (lf 6510223437) (lf 3408153) (lf 10920940888539839889416))) (node (node (lf 110511187370117) (lf 170428463505446) (lf 9298167940976811278492) (lf 3482023)) (node (lf 47832447049751) (lf 12819292335) (lf 7047274569) (lf 117658348077086)) (node (lf 88521223381137) (lf 936859236700815496) (lf 2072701) (lf 14227767363)) (node (lf 1433773) (lf 14430150867) (lf 3506473) (lf 1433773))) (node (node (lf 113810124955783) (lf 12416639157) (lf 15101321375) (lf 100065222246416)) (node (lf 118209782210711) (lf 1728707) (lf 1958123) (lf 14227767331)) (node (lf 10773096719422698307588) (lf 1679437) (lf 17248805055) (lf 15772221512)) (node (lf 12684992677) (lf 122609976631495) (lf 3375425) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd23d4c2d305d9 0x199c31e47ab8646 0x124c3d7c5c10f5b 0x1ece11d82728f63) (w 0x16f42d7862907f5 0x11ac3dbc10f0f6b 0x1eee23583fa8f73 0x18a23dec4850809)) (q (w 0x1f0630987bf8cea 0x18b42d48649098d 0x1f1633a85f48f87 0x42c3e3c2610b7a) (w 0x1f2e337866c8f93 0x42a3e6c53b09a9 0x1dc04447cf81b6 0x160a038c37d00e2))) (q (q (w 0x1efc2de47d18a6a 0x5a3eac3f70fa7 0x1f5e1f880270156 0x15b23ecc0df04c1) (w 0x3b420347db8aa6 0x38c07480168fbb 0x1f7e06f83f881c7 0x1f8623b832b0815)) (q (w 0x6d23ddc0d50f75 0x1f6a3f1c21704d6 0x1f9e3a287e58b1a 0x17223f4c2850a9d) (w 0x19bc30045c98cde 0x1fb6335861c8fd7 0x18e23f7c5530ae1 0x16342a447f18cea)))) (q (q (q (w 0xf7c24484068fe7 0x1cec36987390feb 0x192432f862c8fef 0x1fee17082768ff3) (w 0x189a3fec2e104e5 0x1ffe31d86278cde 0x12d2400c4f10d3d 0x1fc4314480389ea)) (q (w 0x1902402c3f50fe3 0x202630388078c86 0x2036177880b892e 0xfc2407c32f0811) (w 0x76c03948118612 0xa1c144871883b7 0x20562a9856e9027 0x102a40bc23b0ff9))) (q (q (w 0x1fba40cc4890662 0x1f142ff481b8b1e 0x207e178825f103b 0x208635a80b90d7d) (w 0x208e39180b90e31 0x209632386750cad 0xbc2413c4f70a9d 0x18e424b4829903a)) (q (w 0x17ac31b86229057 0x9d2416c1dd06da 0x2b400b482f834e 0x7742d185ec9063) (w 0x20ce16085708bdb 0x1f7241ac2cd05e1 0x2cc39c47dd8912 0xdf2410c8210162))))) (q (q (q (q (w 0xbc241bc44108a6 0xe241b248399012 0x19bc2f7483b86c6 0x1ffe3ff8498907b) (w 0x7c241fc3310811 0x16342a542d985b2 0x5c40b981d49083 0x211633a86469087)) (q (w 0x772423c53d04e9 0x11fc25545eb8bd6 0xb840a7484982b6 0x1b3c36c80169097) (w 0x3b407880e70db3 0x1d9407186de909b 0x1bca071c84d0e0a 0x21360b9817504ea))) (q (q (w 0x12e2427c81d05d9 0x24c00b8027004a 0x21461ef8173080e 0x20c23ebc8370fad) (w 0xe4425a48318182 0x1dfc209837d072a 0x106c18a837c906f 0x9c00b80970a7e)) (q (w 0xf7c428883707e2 0xbf43bf833d0eea 0x133c266803d02e6 0xf8c05e8016906f) (w 0x29c00b48518fae 0xbca429c2fd016e 0x5640a74855845a 0x97640e825c90af)))) (q (q (q (w 0x216635082870e71 0x216e34b827f0d31 0x216c14182870e61 0x21762a186aa90b7) (w 0xfc22b3c5670a7d 0x28c00b485f862a 0x141425b40a3815e 0x218e2c6885c90c3)) (q (w 0x180a336c7eb0cd9 0x14523f5c5db0cce 0x5cc42948658726 0xc3c25c4853807a) (w 0x20c2434c02510cf 0x114442e483182e6 0x21a400b83e307e2 0xf40b982fd0612))) (q (q (w 0x155442e48698d2e 0xfc4209858a90d7 0x5c12283110526 0x21ac29f8267012e) (w 0x1a5c434837d07c2 0xbf4196854f1062 0x1344266803d02e6 0x1522434c6a9099e)) (q (w 0x17bc125486390c6 0x5a435c5a502f2 0xfc420380270126 0x21b61ef84170836) (w 0x218e34b84cd10c5 0x6f4298817910c1 0x21be1e0822d09ca 0xbf419e83df0fad)))))) (q (q (q (q (q (w 0x21ba3ebc03d02e6 0x169c2d485db0cba 0x12da2d4c6030c0a 0x139411681bd02f2) (w 0x14c412a886090df 0x21bc2ed85a70cb6 0xf04354836f0a2a 0xbca430c4e5045a)) (q (w 0x1f5c346886f855e 0x1aac11685a910c2 0x1a7c35481910b1a 0x6c40ef86950a92) (w 0x5cc2a7828504fe 0x199c31545a9807a 0x13342d488628c57 0x18522d4c869099e))) (q (q (w 0x218631e87d78cce 0x21a624b886386a2 0x19da438c5530b05 0x80428a4873809a) (w 0x7c243ac4b50972 0x199c2ed4877857e 0x21de15c887690f3 0x21ee2d785f504c5)) (q (w 0x20aa43ec5410d55 0x12d243fc6290b5e 0x143425b48818a1a 0x22161c684b49107) (w 0x7c2443c3d50712 0x168215dc2bb0586 0x7f443245a18b46 0x61425b81d90972)))) (q (q (q (w 0x156429f45a3850a 0x1c28a81e3048a 0xdf443a83e50636 0x2a400b48658b46) (w 0x222e120853e9113 0x16a4350858d10f9 0x2236321862e8b53 0x7c2444c0bb1111)) (q (w 0x150435042418482 0x22462668548911f 0xf0424b45a98b52 0x225640482ec9127) (w 0x201424948978926 0x22661e08498900b 0x1eee3dd87f10925 0xfe244dc5430e71))) (q (q (w 0x9942fc85ab0c5e 0x16ac2fc8262913b 0x8b4178462f8c5e 0x83c0e481b0913f) (w 0x156e2ad81f08393 0x16ac2ef822d0381 0x13941e083510c32 0x1ee2451c04f1143)) (q (w 0x190c30c47b981aa 0x7041a885df114b 0x22a62d685c6914f 0xf1c24b48ab8222) (w 0x16742cd8002915b 0x16761ca84b48b37 0x52a3d8c7b10221 0x33408548af8246))))) (q (q (q (q (w 0x22ce18184b89163 0x176a45ac23b04ad 0x16b42f045db8f5a 0x17ee2d685fa8bc3) (w 0x1eb61e084e506a1 0x16b42f948b7809e 0x22e643084988be7 0xd22459c1791165)) (q (w 0x179c0ee48bb8782 0x22f6027834e8bcf 0x7c230fc61f06d9 0x197215bc2bd056e) (w 0x197631f82bd8cbe 0x1eb245fc4990a62 0xd2245cc3c11172 0x49421148c190c2))) (q (q (w 0x2192461c5590906 0x72c25b84b90726 0x6a42a78173038a 0x1e043d388a30e5e) (w 0x13340c8831d05fa 0x163419a832f099e 0x19bc2df486587da 0x21942a4466f8bde)) (q (w 0x21962d48541099a 0x182429885ad0cc5 0x19e01080668b5b 0x170c30bc65f0c2d) (w 0x27e04f8244918b 0x153a463c8c50221 0x1ffc1f748c9899a 0x232e13f88b48fff)))) (q (q (q (w 0x19ea466c60305e1 0x1eb2467c04f0096 0x1262463c04f118e 0x9fc3d948d18f5e) (w 0x235628784b691a7 0xa46bc6270b7d 0x5422cbc5970b2a 0x15143a24151824a)) (q (w 0x16bc2de810e91b3 0x18bc1fc48db8c52 0x1d6446ec0db0c5f 0x153a46fc191063a) (w 0x237c26688e184fe 0x219643287970b52 0x170c2eec65f0bb9 0x1f3c3e983f891bf))) (q (q (w 0x5e425c48e381b6 0x219643288d891cb 0x156a3ddc46b0f75 0x1504432455b8a06) (w 0x239e33385c090cb 0x23ae08588e98c06 0xb4c13248ed85e2 0x21962c6886491df)) (q (w 0x722478c5530b09 0x21942a441c982e6 0x35436a4865899a 0x1e0c197877491e7) (w 0x163444848f59146 0x23e62de810a91ef 0x174247dc3df080d 0xc0bf85950cd2))))))) (q (q (q (q (q (q (w 0x6406780d70452 0x92c085811105e6 0x16ac2f785c10c0e 0x18f432085a50b4e) (w 0xf0445184970c76 0xbf4418417f854e 0x13343f44595807a 0x16ae18c84b88b4f)) (q (w 0x43a2e0c62907f1 0x13c179883191d2 0x1ff406683f891fb 0x16bc314827f0476) (w 0x18a615782f30bfe 0x18a43a680db0b81 0xabc17985ff0b5e 0x8b421987bb0dba))) (q (q (w 0x16a40c8831d11ea 0x23dc43285950f1a 0x18a43f487228c53 0x18a64328595099a) (w 0x18a435f81731111 0x21942ca803d05fa 0x23dc3c6889b0b2b 0x150c3c6462990ca)) (q (w 0x2226170858a8f77 0x214244dc5430eb1 0x214601e817305fa 0x101a47ac8f71135) (w 0x23e424b80cd08ca 0x98a47cc3df0c72 0x11942fa8407019a 0x1b2c47c817f0b5e)))) (q (q (q (w 0xf7c3c088510782 0x64418e832f066a 0x1c543d385a90c52 0x1e5a0bfc8f70ee2) (w 0xc742a1817f11ba 0x23d447b85a90322 0x16be43f83fa82ff 0x1b6a43fc8c5021d)) (q (w 0x228c3c048c581aa 0x16a40c8831d065a 0x23dc0bf81a90e5e 0x23e6187836691eb) (w 0xbcc300886b10cd 0xcf436582a7045a 0xf417e88f510a2 0x1e9c31484cf099a))) (q (q (w 0x23dc0bf81a90e5e 0x92c18a88e490d7 0x16fc1be85a50bde 0xa9c29f811110da) (w 0x153c02786cb04ce 0xcd41ef878110a2 0x1e9c397886b065e 0x133401e817305fa)) (q (w 0x6a431488f7099e 0x150c2d2c5a902fe 0xf8c121853e8bdf 0x1cdc451871887c7) (w 0x16a418e81910bde 0x162a435c32d0b2a 0x1b42ad81f105b6 0x1b4c35a8155010e))))) (q (q (q (q (w 0x16bc24c846b0866 0xfc025867d0782 0x19d42de8639021e 0x1cdc39880db0b82) (w 0x6940bf873b0e8a 0xc740b9886b0352 0x165447b85a909a2 0xebc1d183ab06f2)) (q (w 0x19120d2c32d066a 0x11943d843799156 0x9bc38c8407009e 0xbf419e83df0502) (w 0x22c43fb43af807a 0x182c30385c70f52 0x126432086450c86 0x10cc1f982af0782))) (q (q (w 0x10cc1d787310e8a 0x1d143a188510d6a 0xcf42a788370bde 0x165447b85a905fa) (w 0x133431481a510ca 0xed447c43af807a 0x18e40878499007e 0x1ad433a84330b7a)) (q (w 0x1d0c06d88510b82 0x5fc398873b0e8a 0x165447b85a9063a 0x13341d7832f034a) (w 0x16741f8417f8c52 0x14d42ac837d0612 0x16763a184650b16 0x1904321860710a9)))) (q (q (q (w 0x16742e3c4930b53 0x214435a8433055e 0x133c17e87430e32 0xa040d2859509a2) (w 0xebc2a7817f04d6 0x5fe2a18629099a 0x16540bf85a50e89 0x16343a2417f91ee)) (q (w 0x13342a78549050e 0xf042d741a582fe 0x13462a2878c875f 0x16560bf82831191) (w 0x228202dc05b010d 0xa0c2a7459d809a 0x2141c783d48b4b 0x19d42ec45ef811a))) (q (q (w 0x153a2fac5f50c53 0x15143a648378512 0x21962a2878290a3 0x207a435c22b0d15) (w 0xf4051481f85a6 0x28e0bf817305fa 0x13340bf81170a9d 0xfc2f7868a90db)) (q (w 0x1cbc10c88a10b3a 0x153c14481c90362 0x64419783350f02 0x123c01e831d02e6) (w 0x165447b84cd02fe 0x28429f41c990da 0x15e4241809f0256 0x37c373814f028e)))))) (q (q (q (q (q (w 0x17fc33a85c1019a 0x86410b822d05e6 0x5cc0d8872f03d2 0x1e5c3ac803d063a) (w 0xa9c43681c9106e 0x133c26680a30d96 0x23dc0d2824702fe 0x28626685490b2a)) (q (w 0x282051c2d304bd 0x15043a641a58a86 0xdb43f686348393 0x1ac02d433588de) (w 0x190c30382f280b7 0xbca237c4990c82 0x214c0bf45958456 0x1706143854e8b3b))) (q (q (w 0x17042a0859d0e71 0x694050817f099a 0x5fe2a087388143 0x69616381e30595) (w 0x1cf2163c8dd0f1d 0x97417842cb8a86 0x16762a2878484bb 0x1cf42f7c5430f39)) (q (w 0x190613f854a8c6b 0x19d625c8393096d 0x18d23f6c5410f09 0x2842c684cd0b82) (w 0x18d241bc8910b22 0x28444885910b1a 0xbca31ac4cd11c2 0x16342f7485391d6)))) (q (q (q (w 0xe6404445ef8b22 0xc74163406780ce 0x18d43a888370d4a 0x28444885910322) (w 0x12e403384b4858f 0xed41e2868910ea 0x18641a783510606 0x13940e085df0c86)) (q (w 0xb1c1978779009e 0x1e6c26784cd063a 0x83c41b86a5045a 0x163431a81b10432) (w 0xf40b981b70322 0x19e05088910b22 0x164403385a70e4d 0x1e7416580a11122))) (q (q (w 0x28444885910b1a 0xa0c075827280cf 0x70446f8110858f 0x702165c04f09ca) (w 0x133e27284cd809e 0x135a2d3c3c506a1 0x41230cc4e7095e 0x1012082c007000a)) (q (w 0x102231ac3e508e2 0x21b607c883787ce 0x1a0e02780490d05 0x153a448c47f0b0d) (w 0xf413a48a389e2 0x118425248c98076 0x14a441284c291bb 0x23d625784d491cb))))) (q (q (q (q (w 0x196a47bc4ed0a9d 0x85c0d946678cce 0x23e629e884704e6 0x4c2324c65f0c91) (w 0x10f4253413d827a 0x18a631486468cbf 0x1852323c4e70a9d 0xf141a985310cce)) (q (w 0x48c14d4615809a 0x199e2b787a68537 0x95a47fc03309ad 0xf141a949018a76) (w 0x16862d080029207 0x53a482c4790815 0xb7c16c490780f2 0x242610d827085b3))) (q (q (w 0x242e2a982df0b0a 0x8ec3d9821704e9 0x243623c84068f67 0x1822487c5170b15) (w 0xc8c26346098c16 0x8ec48588769223 0x244e01c82709217 0x15b22e7c60b0b9d)) (q (w 0xabc35e49158962 0x182417849178f02 0x8ec07587fc9233 0x1b9c06f87589237) (w 0x247e29984ba923b 0x156c0f882db0b0d 0x9160ba82449243 0x14921a0c2fd0681)))) (q (q (q (w 0xbf419f452589fe 0xcf617e833c867f 0xc6a1f5c2ff07d5 0x5cc0d8431b85f6) (w 0x6d60b981b48363 0x14520d9c1730365 0x5c40c7451589fa 0x1f8e0b987e2831f)) (q (w 0x246a04fc297013d 0x13e4285427d84fa 0x67e0b7819e8a17 0xc1a0d0c16f0341) (w 0xbe4194430785ee 0x147627d851c8653 0x20620c0c16d0301 0x57c02d481981fa))) (q (q (w 0x57e140882680b7 0x1852477c0df11dd 0x440384615845e 0x167e2cf800280e3) (w 0x772001c5990005 0x17940ee45998bc6 0x7762f481dc8bc7 0xdb22f2c61d06d9)) (q (w 0x188c1b645e98c42 0xdb6312836c8c3b 0x17122ddc6430b75 0x190c2e645c58c86) (w 0x172e30585ca8b9b 0xa2ccc6690b31 0x19ac2f140038cd6 0x179633585e48bc7)))))))) (q (q (q (q (q (q (q (w 0x18422e9c6650ba5 0x19540ee460b8cca 0x17a632a85e883bb 0x18722cfc6370b3d) (w 0xdd400b46118c6e 0xbfe17f801686eb 0x5a17dc2fb002d 0xbd400b461d8dea)) (q (w 0xbf617e801685eb 0x5a180c301002d 0xdec00b437186e2 0x188638f801686f7) (w 0x5a311c75d002d 0x1dcc00b46258ec2 0x190e3b280168c6f 0x5a32ac749002d))) (q (q (w 0x1a7400b46658eda 0x19ae3b480168cd3 0x5a34ec735002d 0x541be40178d76) (w 0x1aee37c837c802b 0xdf2005c00b06f9 0x1c4c35d40118022 0x27e0ba809e86fb)) (q (w 0xbd230ec16b0c39 0x5dc18042f58dee 0x188637586208603 0x1892311c6fd0c45) (w 0x1c5c31b46258e02 0x190e38286428c6f 0x199232ac6f30ca9 0x1a4c33446658e1a)))) (q (q (q (w 0x19ae384866a8cd3 0x5a34ec6ef0d39 0x139430a40178d62 0x168e27985a28c2b) (w 0xba2038c00500e1 0xba616987d9103a 0x1aee15382a90d95 0x98237ac2d30fb1)) (q (w 0x11ec00846f98bf6 0x2dc310471388e6 0xc8c39f471f814e 0x87417247358e6e) (w 0x1d262a988710b0e 0x1d7615482af0d69 0x1d8642381a705fd 0x1d9636d82d30e95))) (q (q (w 0x95a174c2a705d1 0xf041a94769804a 0x1dce46b83ee8edb 0x235e21688478222) (w 0x14a248dc5530b0d 0x249628289238a2e 0xdb2493c0cf0b35 0xa6a494c3b9077e)) (q (w 0x96c0e0429b847a 0x13ec294492b821e 0x5b40de492d89f2 0x22a4495492f82de) (w 0x193c285492b8bc2 0x33c130464f8c22 0x24ce0cb84c69263 0x24d605680c105e9))))) (q (q (q (q (w 0x1ef249bc3950ae1 0x114440849398656 0x24ee30482f29023 0x98a49ec0cd080d) (w 0x35c4934195832a 0x24fe027810e924f 0x12622e7c5cf027d 0x121c20549418856)) (q (w 0x2516170891a9287 0x251e0b7816d037d 0x1b9a4a4c0450221 0xb84373494b8912) (w 0x253e14e82ec929b 0xd424a8c5050ad9 0x13c0884953809e 0x255e1ef880e92ab))) (q (q (w 0x70a4acc0c10c6d 0x102a4adc11111be 0x2576066831d08ca 0xbf24afc0d304c5) (w 0x1ebc0874961802a 0x2c008864292c7 0xd4a4b2c795002a 0xb52430c49710c2)) (q (w 0x1fac0e042d58bfa 0x12624b3c2f10bfb 0xde424b486390c6 0x239c30182ec92d3) (w 0x25b6474811092d7 0x9824b7c8a9021d 0x50c04449718f8a 0xc742054089811e)))) (q (q (q (w 0x9fc2a64143819a 0x5e414e88ca92e7 0x25de24486dc92eb 0x124a4bcc4890db5) (w 0x122436b497b9012 0x25fe2c6881492fb 0x7044c0c8df021d 0x26162c6891a9307)) (q (w 0x261e304892b05e1 0x262611684970c8a 0x4224c5c3a307a9 0x10cc249410991ce) (w 0x5d40b88256931b 0x2fc0608016931f 0xcac19889609323 0x25c64b885fe92c3))) (q (q (w 0xd9a4c9c0ad05f9 0x26424cac3d1061a 0x86c0d84991815a 0x23320d8c4d709a6) (w 0x1744ca48cd91ce 0xd9441d83d8932b 0xc042bc853e932f 0x9722bcc86d080a)) (q (w 0x266e1698999832e 0x964200884d11f1 0x1b9c2a086dc91f3 0x267e10e8524933b) (w 0x25fa4d0c91b10e2 0xb4c12e4937926e 0xc341e8835e9347 0x20cc35b430d80ba)))))) (q (q (q (q (q (w 0xbfa419c425085a 0x1d404249a587ce 0x26a606986de934f 0xbca4d5c043021d) (w 0xc7420249ad855a 0x74e3f181d2935f 0x1f8e168819b04bd 0x167c493819d04c5)) (q (w 0x1d6a0cec5eb0bce 0x249e17c82f70692 0x13524d8c4810809 0xcfa033c4d300ce) (w 0x26d626589b3875a 0x1176231837308b9 0x118e23e83c90955 0x15324dbc5250b09))) (q (q (w 0x16442a649b98b26 0x26f615e85269377 0x23fa4dfc5050979 0x1fc41fb48ff8062) (w 0xc8c40247f18926 0xf42bf8276900b 0x101a4e0c409080e 0x1efc3d549c381e6)) (q (w 0x271e02b82fe938b 0x272611883c7117d 0x102420383ab067d 0x197424c49cb87ce) (w 0x209426449cd8a5e 0x134c05084d4939f 0x274e235849693a3 0x12d24eac2e30b0d)))) (q (q (q (w 0x24224ebc4e7095e 0xf7c2044909843a 0x304056862093b3 0x27760d7861893b7) (w 0x244e11d891311a5 0x154c2c6890b0ae1 0x278624486d093bf 0x278e27384af13a1)) (q (w 0x116a4f2c0db07ed 0xf7c1f849e786de 0x27ae18783f093d3 0x15d24f6c7bf07f1) (w 0x12c2d349ef888e 0x27c608089d88b4f 0x27ce21384670fe1 0xfe24fac16f04bd))) (q (q (w 0x12c34049f781b6 0x12bc29f49f9821e 0xfc24fec33f13f7 0x10642a2875f0622) (w 0x10841bb89fd083e 0x101417a8247013e 0x1dc2188c41f083a 0x15043af49ff8a86)) (q (w 0x1d7a501c7711403 0x26c1884a058a8a 0xc4620e841f080e 0x107420f809b080d) (w 0x282601383f0940f 0xddc18984af067d 0x131c41285309417 0xed428284e1045a))))) (q (q (q (q (w 0x65c2788367097a 0xcbc3b58255003e 0xbe429f8a0b13fa 0x27f6142871d06ee) (w 0x192426384dd0971 0xbe40cb82630bee 0x1dc42c984a69417 0x211c46b84350ece)) (q (w 0x282a21ac2f7009e 0x1d6c197876b0626 0x27f429d824d086a 0x49435c80c10ebe) (w 0x101406681030282 0x107c2108747080e 0x281c17a8419083a 0xa1c34d82850e3a))) (q (q (w 0x1dc2126c3110e66 0x1dcc08543118a82 0x16342a64435885a 0x1dce3af83110a77) (w 0x101c04d82f51412 0x93420c841d083e 0x27f62a28732849b 0x238a503c8a90f9d)) (q (w 0x28363b18a0b85f2 0xa14087804f0e39 0x28462c884a6941f 0xbd2509c2d305e1) (w 0x106420f8a09012a 0x285e2788548942b 0xbdc17c84dd1175 0x1bd436b4a198c2e)))) (q (q (q (w 0xa4414382c5024a 0x286c50c854a9437 0x80c318862d0bf6 0x285c3ad85710ada) (w 0x1b5a50dc4210832 0x286c1fc80df13aa 0x15c4101829103e2 0x1dbc37b82f90ada)) (q (w 0x108620c841d0842 0xa1c4eac5430e65 0x1a6c21087710a9a 0x1d1c1268763141a) (w 0x286e11582e88843 0x59436b86b90d02 0x1ccc38e815b02c2 0x1d9c1438289094e))) (q (q (w 0x106420e84210a9a 0x934506869b0ec6 0x16343b8424d8e8e 0x1d7c12685410843) (w 0x56c253424d942a 0x285617c89f6941b 0x18c2506c5931419 0x87c0a746f98df2)) (q (w 0x11ac3f84a1d8b12 0xbe43ef4a1f81be 0x147c19684d28fbf 0x173e2e786309443) (w 0x4a2511c3df0fb9 0xff2512c16102b6 0xfe21fec2f90b9e 0x2c17a45cf85f2))))))) (q (q (q (q (q (q (w 0x8040c74a27802a 0x28ae17c89329453 0x28b604a80bd05e9 0x248449b848b0015) (w 0x4a40f181e90522 0x16343b786f70256 0x28b617a8a2d0aa6 0x2c1c5850d0ae5)) (q (w 0x13c41b383630746 0xfc027875b0626 0xa1434d871d11ae 0x15143998769050e) (w 0x1ae409582910532 0x209a2b9c2f70ede 0x2ec4fe48278512 0x28b43af82f50ae6))) (q (q (w 0xe340054573849a 0x27f2517c4ad08fa 0x28c6148812b0582 0x4b40ab8a2f094d) (w 0x113c2ba85710aae 0x155e51885930ede 0x1da414286150e39 0xf3434085450e66)) (q (w 0xbdc23184ab0eb6 0x12c423446388fa 0x238c3b187e10eb6 0x5740a0869b0d02) (w 0x1414005846302b6 0x15c42b784250896 0x155c09581290532 0x15cc3b385931462)))) (q (q (q (w 0x1dbc17c8a2d0ebe 0xbd4126874705ee 0xa5c05d812a88c7 0xbd41268463013e) (w 0xa5e1e684aa849b 0x118e20383ab0811 0x15222abc22d0e39 0xa1c4fe457389da)) (q (w 0x4ee09d897c8ed3 0x1cca04ac0950499 0x1dc4126c543126a 0x153c50789d4908f) (w 0x18c4454862d1432 0x27f606d82f913ee 0x211a1fec2d307f9 0x138c5154847812a))) (q (q (w 0x25c64b882ec941f 0x2543b888471401 0x211e28b84c2812b 0x286614c82950b0d) (w 0x28b62a185c10e65 0x2752517c5910a91 0x1522518c71d050a 0x13742a74a3389ce)) (q (w 0x28de0ae84aa946b 0x28e6202803b080d 0x28ac51dc4e70ed5 0xd3c3098845147b) (w 0xbe4278875b009e 0x28fe26e874705ee 0x28fc520c4f30e39 0x2cc09d8128947f))))) (q (q (q (q (w 0x280c1ef8a39083a 0x2540068a3f0d36 0xbdc17c88ba8277 0x28fe19b840a9407) (w 0x4a40088a4381fa 0x2916006844f0896 0x291425283b5124d 0x164c51c83e50ede)) (q (w 0x13c43ad8a030ece 0x8b45094a4589ba 0x2294522897d1427 0x28ac326864b0c12) (w 0x1dac27984dd0e3a 0x2543a3813b09ce 0x29163f487328277 0xc42523c3df1471))) (q (q (w 0xc46523875f0fe6 0xb4c09f85cd0bf1 0x1a6c4be80d312be 0x4fe2328197145a) (w 0x1c742e6c5431489 0x4fe188811b027e 0x1d1c09f87f30ee1 0x135a09fc13b012a)) (q (w 0x15ec2a443118356 0xe941f2801092fb 0xd9441d84090816 0x1362522c0310072) (w 0x102451c80390af6 0x292629c833b0a92 0x134c01c897d0815 0x1dac19d8a4909ae)))) (q (q (q (w 0x4ee04a813b027e 0xff209fc5911465 0xc3c50043fd81be 0x27f43ad833306c6) (w 0x63a4bec4af11fe 0xc5425a84b90a22 0x14fc20f83eb0022 0x1a6c14485c1013e)) (q (w 0x278c28f857712fa 0x1d1c3b7854f095e 0x1d8c04a8005001a 0x1dc409f87670276) (w 0x27e51984e70b1a 0x13c1a787c113ed 0xa1c38e869b09ca 0xfae17b82f9050a))) (q (q (w 0x152a20fc157094d 0xfac2a6497d89e6 0x27ba1f5c7670b22 0x44095850d0522) (w 0x2834059847d083a 0x36c06f869b0dae 0x28ac32685fb04c6 0x1dbc279871d032e)) (q (w 0x1d9c2238591001a 0x16442a4876b09be 0xfac3998a050ece 0x2894074814e87d7) (w 0x5744fc49fd801a 0xed426f834893f3 0x185c4fc84ab140b 0x27dc318862d1152)))))) (q (q (q (q (q (w 0x36c23e82f705f2 0x1fc14a89fd0d36 0x44094812b08fa 0x15043af84450892) (w 0x1644006876f0832 0x281425641298ece 0x18b4454861713f2 0xbe406d89f70c62)) (q (w 0x11fc25349f985ee 0x27e434d815b13fb 0xa6414a89b693f3 0x10741d2812d03d2) (w 0x4b600684a7095a 0xdcc20e83d70949 0xa66512816506ee 0x1b5c08d846507f9))) (q (q (w 0x46c50284a48237 0x1a6c4fb862d0c2e 0x4a44fc812d0532 0xd0c2c883eb0ee2) (w 0x1d9c00682f705f2 0x161a08dc7630ed6 0x285a094c583133e 0x46c3ad812d8b22)) (q (w 0x1d1c09d80950ece 0x65c3174095813e 0x192c45288ba8237 0xbdc17c84e3141e) (w 0xdce144854c8533 0x280a1f5ca150d36 0xfac316861709be 0x285c3ad82990e3a)))) (q (q (q (w 0x1dac3a3813b0ec6 0x22ea14cc095013e 0x27dc316861709be 0x153a1f5c2f705f2) (w 0x107614483fd89e6 0x17321f5c3eb0d36 0x16343b885cd89ee 0x28b21f5c3eb0eb6)) (q (w 0x249a317c77109e2 0x1634317875b0782 0x22944468a150d36 0x1c742708a2b0c96) (w 0x1dac04a829907d6 0x1d1c09d8763013e 0x17e42e2810a812b 0x4ee1ef8810813f))) (q (q (w 0xa6619984af0621 0x1d8a188c5351471 0xfae06680f10b9e 0x1f7c34d815b0dad) (w 0x289a2e7c2f913ee 0x28fa408c76f0022 0x81428a48bb81e2 0x26de25784b8840b)) (q (w 0x27e623985590845 0x280e1d283a70b11 0xfc4502c5350ad9 0x1702506c389071a) (w 0xa1c2a64a2589e2 0x1daa51fc591144f 0x28f43a34a49941e 0x152452084dd108a))))) (q (q (q (q (w 0x28de23f8a36947b 0x1244af86810dae 0x8b432681c10bf6 0x1a6c38e81971456) (w 0x1b5a525c287050a 0x1d1c14580a31092 0x65c515864d0bf6 0x13744dd8a4b036e)) (q (w 0x1d1c51e85d90a92 0x1522326c5491482 0x193451d4a3d89e6 0x1d7a326c5910a92) (w 0x28e2126c541049a 0x1f041a54a3b87ca 0x93451d876313ee 0x1d1c17b82f9009e))) (q (q (w 0xf5a126c64d076a 0x1f7c36b814900ea 0x2543df85cf07d6 0x184c49343eb8e8e) (w 0x28ec3b183b507d6 0xbd21f5c3770c9a 0x10e41f08a09014e 0x127c3b4854c8b9f)) (q (w 0xfac2e78a008daf 0x1d6c126869b09ca 0x136c3b543eb825a 0x21140e08a0f0322) (w 0xd3430d86130bc2 0x1a04272822f009a 0xf341d383a30eb6 0xbe41f588110792)))) (q (q (q (w 0x19341da874705ee 0x64430c876a87d7 0x178442281c1141e 0x1341a6861b0c26) (w 0x1a0427285cf845e 0xf241e683a30eb6 0xed417b82f91022 0x934278875a8ed3)) (q (w 0x1d7c2a486d70d36 0x14e42118439093e 0x1da404a83eb0a66 0x1a02126c7470c9a) (w 0xf341d1875b0b9e 0x10ec1f5c8110792 0x13741da82f705f2 0xfaa2e7c5930a92))) (q (q (w 0xfae1da82f705f2 0x13c434d816507ad 0x108c1f287631416 0x129c1f583770aaa) (w 0x1d1c2a484dd0b9e 0x1dc42c9864d012a 0x11cc4084095849a 0x2563268095074a)) (q (w 0x25604a8a3d0e39 0x252126c4ef0a9d 0x164451e40958b22 0x192c452892687d7) (w 0x283c4eb876a8b9f 0x1341a68613108a 0x1b5e3eb8602869b 0x139417b82f90699))))))))) (q (q (q (q (q (q (q (q (w 0xed43a38a3d0e3a 0xf3c3ad838d0712 0x193404a83d30d02 0x173c50740958b22) (w 0x13743a384e70ed6 0x1d9c278875b0782 0xd362a48a41012a 0xbd22e7c22d0a5d)) (q (w 0xd9c012809911fe 0x21d41ca838d07e2 0x1d7c187886713ae 0x12bc3b8876f0a82) (w 0x1a6a04cc34d0b1a 0x192c4468a150c5e 0x173438e84e11456 0xd342c687710e8e))) (q (q (w 0x173404c876a8b9b 0x24ec30d409989e2 0x1c7415484e5124e 0x153c2e082890e66) (w 0x292438e45cd8eb6 0x184c42284f309ce 0x184e3ad84dd124e 0x153c14485570b99)) (q (w 0x184c3b88a150d36 0x2543b3875b0782 0x1d1c1a6858d0132 0x12bc2d189d48aaf) (w 0x139401f876b0e3a 0x185c1a4834b09be 0x1d6c1e085570c5a 0xbe42c687710132)))) (q (q (q (w 0x2543b382f70ede 0x24c17a4099869a 0x10942038a391412 0xf7c24b889908ca) (w 0x1f5c45b8a3085eb 0x1d7c2a782f50c7a 0x1d1c30982f90a82 0x1d9c04c87630eb6)) (q (w 0x28b434d42f5812a 0xbd63a3861305ea 0x28e41ca84811021 0xfc412a8935097a) (w 0x28041ef830f1272 0x1d8c2a789d505ef 0xbd427882f50132 0x13c417b854e85eb))) (q (q (w 0xf043ad80990ec6 0x25604a876705ea 0x275204cc845098d 0x291426b4095812a) (w 0xbd6276832f0362 0x25421042f7895e 0xc3c1ae4095869a 0xe562358492869b)) (q (w 0x27a2210c33f0809 0xf942034557861e 0x12e451484b48b47 0xa9c17645cd8a72) (w 0x18be11682ee8c27 0x27fa325c22d1275 0x153405c87330b1a 0x20d413c464d8ee6))))) (q (q (q (q (w 0x254141864c8d03 0x1d1e21289508c9b 0x1f6a3afc44707e1 0x1da622387678b1e) (w 0x14ea0d4c1a904e9 0x13c42d2476f8506 0x1f0628b88f08ee7 0x9e23edc4790b05)) (q (w 0xaa417647df85c2 0x2c00a86249023 0xa6a493c78b0022 0x2d4312429b85b6) (w 0xcec4d24935814a 0x63a4a8c40b080e 0x82c0cf40298052 0x232a0cfc4c3098e))) (q (q (w 0x154c485856f0966 0x5433449a58c82 0x2756354800b0022 0x42095c2950255) (w 0x23c214ac3c9079e 0x36c13049ff85b2 0x80c14781f09403 0x26c2101c5710ada)) (q (w 0x4ac0a449b187ca 0x87c1d985248257 0x1c0c2448588843f 0x1b3416680db0a2e) (w 0x257c4fa8263098a 0x24bc2ec87c5108a 0x1374276870b045a 0x18a44974a0b82de)))) (q (q (q (w 0x1c2c191822d098e 0x18a60b784dd09ce 0x37c2fc888d07ed 0x150437f47d98fb2) (w 0x28562a186ec941f 0x20e611888391159 0xbaa456c4f30dd1 0x8c44374a298bfe)) (q (w 0xbc43f5892e9457 0x8b449747eb845a 0x5ac2c689a4945b 0x283a4d2c27f0e1e) (w 0x28c64d28715017e 0x3344b5c96b0215 0x1c5451886af055e 0x9fc48982cd134a))) (q (q (w 0x18740608a0e9463 0x269438a80931462 0x2906273870a9463 0x29160278981128d) (w 0x1bea46fc8df128d 0x251e26e84f1148a 0x1ee602783230f71 0x283a522c3c110c5)) (q (w 0x26964d28715015a 0x187400f84f303b1 0x8ec13a81a7134a 0xa3c0f881ff03f6) (w 0x28c43d9816b11a6 0x44230ec70f04fe 0x13c437d804f11be 0x1874374854f09ba)))))) (q (q (q (q (q (w 0x13743f5461d84fe 0x9d42a781c70dd2 0xb3411d861d04ae 0x71e51888d304fe) (w 0x2114520816f1221 0xf0426e89d30c72 0x23243b088f88c3b 0x102c2038951014a)) (q (w 0x3cc469857f016a 0x1a4413f823b02d6 0x1bea0b5c973038e 0x5ac381861d0ee6) (w 0x9f4366827f0a9e 0x1c1a0b5c1c70d22 0x5ae13f816b1376 0x20ba0e3c0f30811))) (q (q (w 0x6b447a427d8202 0x18760248110835b 0x15223b0c2871371 0x15223d9c58f09ba) (w 0x163c50547eb8b1e 0x1bc43b086910fd6 0xb344fa482f82d6 0x257c366847f130a)) (q (w 0x13c0df85d90f8a 0x5bc3d9882f0df6 0x1bc43b0869102da 0x36c131476182d6) (w 0x20be142854c8f67 0x1d862c787610dd2 0x1bea46fc18911a9 0x17740df804f1416)))) (q (q (q (w 0x5bc06d82630bee 0x137441786e902da 0x6fe0b586f10a92 0x6fe0df8a270d21) (w 0x22844a3895d1311 0x13c437d804f0782 0x1c0c2a682870d22 0x1ba42a484dd037e)) (q (w 0x5ac378816f105e 0x219a0dfc7610e0e 0x27c13147618a72 0x6fe2c681be813f) (w 0x23d6178881d13e9 0x1a4247cc7e90dd1 0xc7448249118b82 0x211413184c7019a))) (q (q (w 0x28b24a3c16f0f8a 0x152426e89470bb2 0x1bc409f870b0b22 0x251e14286e902d6) (w 0x98c26384890285 0xb4c3e288450d9a 0x8b449788f50bb2 0x1ba40b586f102de)) (q (w 0xa1437484e1050a 0x24ac331852e8287 0x8b41e084e511ea 0xbdc28b86fb009e) (w 0x1c1c0a1870b13c6 0xa1c3748691128e 0x5ac378870f050a 0xf0417b86fa8287))))) (q (q (q (q (w 0x198c262852f0e16 0x24bc2ec85e1108a 0x6dc387816f045a 0x50c1fe469182d6) (w 0x1a4634886e911eb 0x28d24a3c3930635 0x1a46348895d8286 0x12242c58535080d)) (q (w 0xb3416980cd0d9a 0x17643e289f504c6 0x23d4374822d125e 0x1bc40b786910a2e) (w 0x26ec383895d02d6 0x18a437d41438286 0x50c381862989e2 0x5bc3d94691915a))) (q (q (w 0x1b3634887e882df 0x17643e2816f1221 0x1a440b586f1145a 0x50c38186cd0dd2) (w 0x12bc12a88668287 0xa1437484e10e16 0x283c0a186910a9e 0x23e20b5c1bf0e2a)) (q (w 0x50e348814309ca 0x50e0a1816b0df5 0x13540b5c3ad0679 0x6fe0a18a1482df) (w 0x12d4348c38d06cd 0x1bc6140854e8d9b 0x1aba383c2831371 0xa74153857108aa)))) (q (q (q (w 0x6fc3f987148d5f 0x1eca456c4f30f67 0x18a645686e90c52 0x1abe0a186af0dd9) (w 0x10da3d9c3a50959 0x154c35744378706 0x6fc38a816d0496 0x1c542c681430dda)) (q (w 0x1774516416d837e 0x18620b6c16d0be2 0x255c19782f704de 0x13842a786fb0e16) (w 0x6dc0b684dd09ca 0x5b631487030e1e 0x5b60b688ad0dd1 0x1bb40b685450dfd))) (q (q (w 0x193434d41438286 0x6fe1cc820482db 0x24d2102c27f1225 0xf7c231426f8172) (w 0x17c61c58a0c8733 0x24da314c00d1395 0x13e4327464d8aa6 0x1a6e13f89de8c9f)) (q (w 0xf6a357c4f30fd1 0x32a1edc3dd06de 0x1932063c0c7000e 0x24c41b40cb8b1a) (w 0x1a0c439869e87bb 0x1ba62c788708c9b 0x27da376c2810a95 0x13c191810d0fa6))))))) (q (q (q (q (q (q (w 0x3441fc46fb81b6 0x1f5408546ff8646 0x130e19184c28e07 0x14fa385c0db0219) (w 0xc8c1fc470f8aa6 0x1f4e06089928e2b 0x14723eac0dd04c5 0x15dc29f420b8416)) (q (w 0x1ece3d984a68fd3 0x102a41bc58d10e1 0x102a439c039007a 0xfda456c02f0066) (w 0x2512236c0d508da 0x143c2b648f58b1e 0x244606a810e91f3 0xa2cbc1430b2d))) (q (q (w 0x50c2d040038286 0x166e0a1859a8b43 0x17aa2cfc1430b3d 0x50c2f645eb8286) (w 0x179e0a185e68bdb 0x178a2ccc1430b31 0x50c0ee45e38286 0x20b60a1882c83bb)) (q (w 0x1bc20a1c1430339 0xf04406419d89e6 0x10dc2f486329227 0x17a627786f0886f) (w 0x1c0a319c3c10a5d 0x44335492f81b6 0x19ae3cd80150016 0x24d61f380f9080d)))) (q (q (q (w 0x7c49bc38b06bd 0xf5a4abc3091412 0x35438143d78746 0x77c0f482c492bb) (w 0x22d613d88b49327 0x6ae0d5833b09ad 0x269623484670c3d 0x9dc13981a30481)) (q (w 0x20743d441a38502 0x136a120c2d304c2 0x182c19449cb8322 0x37c44e43298c3e) (w 0x187e2fa81c08c17 0x12da4efc19704bd 0x133c0bc877f09e2 0x27d628084fd037a))) (q (q (w 0x1eaa505c5091059 0xc8c1a447f98ff2 0x283e06d887a941b 0x79425b80290969) (w 0x162a014c50109fa 0xb3416986e50912 0x1f6a0f2c4ff0a06 0xb223edc4ff0a06)) (q (w 0x259a12bc2570162 0xb3412f4a15809e 0xc9c07083f8945b 0x28c6141854c864f) (w 0x22422e9c5d30bcd 0xaa43334a4185c2 0x199e27e8503053a 0x20b2524c03d067d))))) (q (q (q (q (w 0x8b45144a4b8a36 0x213c5004a298f8a 0x29362a18742909f 0xbc4301887913e9) (w 0x11fc2c14a4f845a 0xa2528c4ff0a06 0xa62a78289050e 0x175a529c7bf0e29)) (q (w 0x27920cfc19f0b3e 0x162c3ca87bf08ca 0x27d416681e50bb2 0x8b42708197149e) (w 0x9fc14287570e5a 0x153c01486a90a06 0x140427f80670f42 0xa63f987a7149a))) (q (q (w 0x10cc3c580b30d91 0x209426141e58856 0xa4279872c8987 0x1e2e4bd82f28baf) (w 0x70a4bdc4f10051 0x191425d85e102f2 0x13f443084970606 0x130431945018a02)) (q (w 0x18143eb82bd12a6 0xb3450a82f10c06 0x1e8428084650b16 0x137427f850309ce) (w 0x13c1e0822d0052 0x14064bd877f0bae 0xb34232829d1019 0x16344788837102a)))) (q (q (q (w 0x175c11684fd09fe 0x13f64bd877f0782 0xabc3a180b10d91 0x175c11682f30552) (w 0x13f43d385010d52 0xf0424b86450c12 0x1262364c97b0efe 0xbc4303880703ca)) (q (w 0x1b24232858b059a 0x13fc28184fd0f4e 0x1dfc1e085d7045a 0x79628086a912f6) (w 0x1e6a27ec9c50cad 0x2442280c1e51376 0xbca2ebc2f111d2 0x164452846c992da))) (q (q (w 0x1e84529877e8f4f 0xbb427384f10bfe 0x35413f87430cce 0x1e9c3ca86e505ca) (w 0x7ac0f2879b0fb6 0x151c2c282cd03de 0x13fc28180290a02 0x277c27387a083cb)) (q (w 0x199c17585ff0f8a 0x1d5c3968743045a 0x1aa41418289050e 0x140c2c282cd03ca) (w 0xa4280854709fe 0x7961bc88988053 0x7ae2d0860f060d 0xeec1a983870931)))))) (q (q (q (q (q (w 0xd4e027835283df 0x24a21bcc22d0a61 0xe1e2498497084e 0x13fe06880d90b41) (w 0xbaa0d4c1a9067d 0xbb2280c2ad0452 0xd5c25e4503859a 0x182444f435b86b6)) (q (w 0x183e21284988b43 0xe761d0839d0a5d 0x246a1d0c47f11e9 0x1240e146678b1e) (w 0x1d141d0873c8d53 0x135a1d0c7310da6 0x83403946e5835e 0x5d40b9827080e7))) (q (q (w 0x5ec158824a841b 0x37606e83f884e3 0x63a158c1970991 0xa40f8472d8a1e) (w 0x1c6014807083e3 0xada15dc0290575 0xa443a42b78052 0xb6601482d88e87)) (q (w 0x24823abc02910ed 0xa4485477f8052 0x2e014800a8f2b 0x52008c0290021) (w 0xa438940158052 0x1a6e014869a8e27 0x80a3cdc02912c1 0xa417a42038052)))) (q (q (q (w 0x1e8601489fe85eb 0xa5217bc02905ed 0xa40d142958052 0x68e005869c8053) (w 0x18da3d3c2d10bd5 0xc741fc47db802a 0x5400881a287f3 0x203615e85288347)) (q (w 0x218600580150c41 0x53a43ac2e303e1 0x1fe074807f0256 0x1f6a074c4eb136d) (w 0x17aa095c00b0022 0x1aca3edc29f054a 0x87c0a74877855e 0x1dfc1718a1c913f))) (q (q (w 0x242e0c280e891eb 0x1fba042c0790109 0x35408549218576 0x22d60c288b492c3) (w 0xb5e16e82d703e1 0x2c00a8011002d 0x15d60ff857485bb 0x15c21d0c0d50741)) (q (w 0xe341b0496d8eae 0x26de28d852892f7 0x147410582d104bd 0x147600888608417) (w 0x68a0d0c2090341 0x7c2104c47508fa 0x135a430c2d7115e 0x1974297416f82de))))) (q (q (q (q (w 0x1407780c493cb 0x87c0a649f58126 0x1fbe2c687ee93ff 0xa6a50ec18311a9) (w 0x27da14dc1f10ab6 0xc8c471455b8f86 0x29361c985148f87 0x198a527c4f30b81)) (q (w 0xb341304a518c12 0x12dc013894694ab 0x15043d140278972 0x295e2a0879c928f) (w 0x11a41dc83250b5d 0x146c0cd84c4864b 0xee62838a0a8337 0x282e21e844d0029))) (q (q (w 0x1d1252cca5105e1 0x13cc4204a5b8a82 0x8c4466810e94bb 0x113c40d4a5f8096) (w 0x8941784a618582 0x2996291858a94c7 0x296a533c61706a1 0x1abc27985490b1a)) (q (w 0x294e52985bc8d5f 0x1c52534c23d03e1 0x1be64c282cd0df2 0x29ae21d844b0345) (w 0x13d40c383130979 0x29be46482fc94db 0x7640ea820f0369 0x3d407d8636836b)))) (q (q (q (w 0x11ac16987d883b3 0x1f661e38498841f 0x1b22457c2db115d 0x1bb2538c04b0462) (w 0x11fc20f4a7389e6 0xb1e17082c6883f 0x4a24aec46b12b9 0xf1c2974a75874e)) (q (w 0xa6627a829894ef 0x20523d3c2cf0f4d 0xa7444b4a798a1e 0x29f615d857094f7) (w 0x29fe293865d092d 0x1d2a295c2bd0a55 0x1343d64a8189e2 0x2a0e1d8891a8f5b))) (q (q (w 0x4a2542c5530b0a 0x2c422d83770826 0x139c2a980cb0ae2 0x11943fc82b0950f) (w 0x154c2c2891b0a2e 0x5ac0d847f98646 0x2a2615e863282d7 0x1862545c8db07ed)) (q (w 0x1c52546c31d0322 0x1bec39b48db91b6 0x1dfa547c73f0e62 0x246c171875714f2) (w 0x1f603e81f08eff 0x1cb625a872d0971 0x2a46189818d0971 0x3a201cc03909ad)))))))) (q (q (q (q (q (q (q (w 0x188a074c313030e 0x2a4e00a800b0022 0x2202337c66f0495 0xa2c42048818616) (w 0x2a5e002818e952b 0x21a43ac2db10e9 0x9ac26c4a998796 0x136629288f084d7)) (q (w 0x23c0438213046d 0x143422b856c8427 0x120c2458a929537 0x2a7e241851c953b) (w 0x1514550ca170e6d 0xb4c44886d29547 0x16345514aa5859a 0x25a602789689547))) (q (q (w 0x1362553c1610959 0xa3c16244d9950a 0x212453a88369553 0x14141bc4a7588fe) (w 0x1b2602786c89557 0x15d6287857511a9 0x13ec49684c30f3d 0x23562c68a328987)) (q (w 0x109415e8aab0fcd 0x13941fa88050c5a 0x1cfc1a187350782 0x195c42282b087eb) (w 0x145c17085cf0e62 0x11ac41b89850da6 0x1cfc39a83f508ca 0xf0427283430abe)))) (q (q (q (w 0x9641d043f591aa 0xd0c0278a8f11b6 0x29d436943a18e7e 0x2a940cb889d01be) (w 0xe8434b89bb10b6 0xd0c2af873f0e6a 0x28cc39e858d0aa6 0x15142c6871907ea)) (q (w 0x112c10443a19546 0x56c2c984ad0956 0x6b629081ac8413 0x22221fac5191495) (w 0x222617080eb113e 0x12ea405c80b05e5 0xadc14d44bb8636 0xade17c83288537))) (q (q (w 0xee203fc00d00fd 0x13ec1fa432989f2 0x1fe1bb807e8773 0x256a1fac27f0c8d) (w 0x164c2b944fb809e 0x246c3e28a54913f 0x1c2a525c4650b7a 0x139c2e0470b809e)) (q (w 0x29d6216849894ab 0x36c3858a4b1515 0x14ea385c58d009e 0x2a3e1d08a8b84fe) (w 0x10b424c80990c71 0x2a8e2c68a168133 0x292c0854aa58e96 0x292e06d858d125e))))) (q (q (q (q (w 0x1194555c77f0e91 0x2a965258aa4955b 0xb8c4ea87570195 0x1a7a557c48b0906) (w 0x2a962c68aa5142e 0x2ac6232877f0da1 0x14ea552ca8f1549 0x2a961d08aa5050e)) (q (w 0x1dfa559c323118d 0x2acc3a88ab588fe 0x13c46d80d50daa 0x201236ac6f30b1a) (w 0x20cc54382b9155a 0x216c4dd88410ea2 0x1d4c37986d50d32 0x16342a9824707da))) (q (q (w 0x29d236ac70b0573 0x1b141798607100e 0x8b41e0829d0582 0x26ec4208799150e) (w 0x16341f686a7050e 0x1a3c557877e8de7 0x11ba385c58d0d26 0x20ce14e822d0782)) (q (w 0x1ac435682e30ead 0x2a1c1608833085a 0x37c38582871082 0x123c3fc82cd113a) (w 0x138c191858d07da 0x182a358c6f3032e 0x2ad4347460b85a6 0xac2385c6930d4a)))) (q (q (q (w 0x23c431685170c92 0x1d5c23282e30f56 0x1c243708a870efe 0x1c2c14389bb1082) (w 0xc8c27186b10c16 0xae436a86f3032e 0x2ac2158c58d07da 0x1acc2168805143e)) (q (w 0x21043938a870582 0x238c34a82871376 0x1ca438d86eb0646 0x2a3c2c68aa50562) (w 0xac61d083ed11aa 0x285a15cc8250989 0x249426a43a18b26 0x170c0c884b7057a))) (q (q (w 0x13ec08882cb02f2 0x139402784e7095e 0x151435744c5845a 0x182e0af873089f7) (w 0xac2358c4ef0fe5 0x12c08842b189f6 0x1bce4008a2e8dab 0x218229bc53704f1)) (q (w 0x1a0216bc2d7120e 0x246430d46818322 0x1dfe41482608e17 0x22823fcc4e10379) (w 0x16345554805832e 0x122c1718a64904b 0x20ce03d8a989053 0x12bc273851f00cd)))))) (q (q (q (q (q (w 0x65c191855a90c3 0x228614782e4913b 0x129a46dc99309b2 0x2a12483c43b08ea) (w 0x249c28f832d04d6 0x154c06585710886 0x1ed4085426b8a96 0x15c422a86bc865b)) (q (w 0x227e44f87848f6b 0x1cb248cc7eb0ef1 0x24961878867004a 0xa74153826b0d7d) (w 0x120c4a2426b8b1a 0x9ac42980d50dba 0xac4430858d124e 0x8b425784e71102))) (q (q (w 0x12bc15889250e9a 0x2a34165426b89ce 0x1ed250fc22d118e 0x220a3dac29d054e) (w 0x25141258a9d02f2 0x35430086db107a 0x16343da885305e6 0x287c3a587750aa6)) (q (w 0x12bc158826b045a 0x249444f426b89ce 0x24623dac4e7095e 0xac413587b5098a) (w 0xf84445426b89ce 0x10fc228851c898b 0x7c4262851c8f6b 0x1ed42b685750a1a)))) (q (q (q (w 0x154c0d688610b1a 0x1bac391871b09ce 0x6b625782b104d6 0x1fac39b8a1f0e79) (w 0x1ce438c84e7124a 0x6b625782b1035a 0x9ae16684651309 0x182440382f1092e)) (q (w 0x145c29786630cc2 0x278c11684e50782 0x24943f5869f0d4a 0x6b434a86a109ce) (w 0x125a0d6c2b1095e 0x109444c44c593ca 0x15d63d7810a8a5f 0x220e23580d5092e))) (q (q (w 0x23e2445c0250b55 0x1ec0a7489f8aa6 0x219a492c47d11f3 0xb524f2c4af09d2) (w 0x8440f841dd83ba 0x6b635881ac8423 0x20216aca670b85 0x61c2d5407380e6)) (q (w 0x113c35f45ab895e 0xaac2f54a65888e 0x2ac34e45eb8542 0x92c0fa82f294cf) (w 0xac4fb41f5854a 0xa96169884e8057 0x29d63d985f10345 0x2a5253ec45514f9))))) (q (q (q (q (w 0x6b412c86b109ce 0x4400a82fa835b 0xc6618c831506fa 0x23ca358c4e506a5) (w 0x122c41b48f381b6 0x2a3622881a2950f 0xa441624a8f887e 0xf04116880a8523)) (q (w 0x8b4118867a9017 0x2a6602681c0952b 0x652552c075010d 0xbec3af40e181c2) (w 0x9320cac37d05fe 0xf841f84aab8512 0x1bd2557c43f155b 0xf8429f4ab18f8a))) (q (q (w 0x37c06d868e956f 0x77c0f182e49573 0xb6c17082449577 0x5400580c2957b) (w 0x25c1224abf8a1a 0xb8c1014ac18a7e 0xb540884ac38aa6 0x19be337811085ab)) (q (w 0x46a43fc87f06a1 0x65c2ad411b8646 0x2e40598290958b 0x111c40d83e113f2) (w 0x280c05c8aa88523 0x11ec3d984a502c2 0x2b2604980c2958f 0x1eaa565c5350ebd)))) (q (q (q (w 0x8b41744acd88ca 0x155448a8aae959f 0x15c42588aca922b 0x1d7a258c44713de) (w 0x111c18c8abf140a 0x28161be82fe93df 0x2f429a8a9b0022 0xc644f7875f0156)) (q (w 0x2b2e25887ea93df 0x2b4627284e10ef5 0x2b4439084df0e51 0x2b5623d84aa95a7) (w 0xeec56bc4310931 0x2b664a286b68777 0x1bba558cab10c71 0x1f3c34a498f931e))) (q (q (w 0xbb411487a695b7 0xefc56b4add85e6 0xaac11382f295af 0xaae2748366844f) (w 0x13a64a484ff0215 0x1c3a2cbc5970c19 0x10a4494460d8476 0x298a387c4970926)) (q (w 0x184456e85eb05a2 0x16c406e80028bd7 0xd241a8801b00a2 0xe0b68323064e) (w 0x219a028cad70bd5 0x6b435340dd89ea 0x16c600582fe864f 0x7aa433c3231179))))))) (q (q (q (q (q (q (w 0x70c1de8199003a 0x173200ec953099e 0xf8446141eb816e 0xd9c019835c877b) (w 0xc8c37f819e917b 0x2dc0088194833f 0x163c5638291014e 0x143c28684471036)) (q (w 0x8bc35441958ed2 0x1efc422819e845f 0xa4655889d2833f 0x17743038681099d) (w 0x1a0611685c30b8a 0x152a354c4790809 0x1da63e682770afa 0x161a3e6c5430f49))) (q (q (w 0x154623c855104da 0x25fa40dc57b0ae5 0x19043ca88cb0966 0x1e5645586628c83) (w 0x2922455c3df0809 0x2392050c0a10ee6 0x1b9a461c22d09c2 0x1cbc3658797159e)) (q (w 0x15ec4f148cb8eb2 0x1cec0cb88fb0e7e 0x1bd412f80cd0e72 0x164439e82610a82) (w 0xb4c3d485ff0f8a 0x226439b46f5855e 0x141439f89d7061e 0x201c12f8563032e)))) (q (q (q (w 0x180430387c50f96 0x150439c82ed0bfe 0x1cfc1fc861884bf 0x96e0c8819704b6) (w 0x5e439b84e50379 0x12bc4eb84b7061e 0x70400c81bc87f3 0x167c1fc873f09c2)) (q (w 0x14243d3825b0faa 0x21e407085630a0a 0x180c3e287bf0f96 0x8b417985ff0c02) (w 0x1ce412f8a230e76 0x1d042a3816d0a82 0x41c42d82890e32 0xabc21982870da6))) (q (q (w 0xa2438c885b0dea 0x1cf2070c287020e 0x1ad43a280e10b22 0x16443ce416d850e) (w 0x97e0b6825b8a86 0x18ca0f5c1eb07e1 0x145c3c083f989ca 0x277c3d189e305ee)) (q (w 0x17fc30287c5057a 0x232c11682d30f52 0x1aec2a1872f0dce 0xa24141816d1136) (w 0x2714415425f84be 0x175e16985d68deb 0x14b23eac58f1341 0x28cc094482b94a2))))) (q (q (q (q (w 0x15562aa83771197 0x14fa472ca5106f1 0x1cea4a9c17502ee 0x73a558c7390562) (w 0x10120e7c1d70966 0x249a0ebc4770656 0x1a72259c9650562 0x4419f4ac78a8a)) (q (w 0x11dc14b4acf8746 0x2b7e2388554852f 0xfba4b1c04f12c5 0x191445481110036) (w 0xef200dc63b0c4e 0x137c50643bd8882 0x40407c82fa941b 0x2b8e473810a95c3))) (q (q (w 0xcd2333c4790ccd 0x125c24c839d0822 0x12bc27384d2866b 0x1046213836c873b) (w 0x109e17e82ff0809 0x10cc31280bf002d 0xac43a640178856 0x194428544d38e9e)) (q (w 0x13c43ba450b8bda 0x2b9614189ba8ca3 0x1534137857f10e5 0x8ec079827511a6) (w 0x1942573c7830506 0xabc17785ff138a 0x1b743c6846b045a 0x1e1c39182c70b1a)))) (q (q (q (w 0x9d416681af034e 0x2c413789f5040a 0xa0c4b985c11042 0x2b943c2823b048e) (w 0x139c25c42ef95ce 0x27d615482ea8ca3 0xa0c573c53b0f19 0x13844e783f895d3)) (q (w 0x1ce42a18ae8939f 0x271431c42ef85de 0x2ba64e9846b138b 0x42a1d7c323075d) (w 0x12040d14a5394a6 0x1a72576c48515d7 0x150c38b4aef8a86 0x2bce27887f315e3))) (q (q (w 0x2400982870d3a 0x78412b4af5801e 0x95e0f6817102ea 0x2bde29d871715de) (w 0x3c004801315ea 0x6d4031823895eb 0x5c400781e103a2 0x2bda031c1e702e6)) (q (w 0x6d600780090026 0x1c342a188d50e2d 0x6d4143869d0473 0x2bde0098009001e) (w 0x20dc57cc9b50815 0x2bee3f9848901da 0x163457d82e509b1 0xa0c57a81ed03ce)))))) (q (q (q (q (q (w 0x2bdc25f800f036a 0xb4c51480a295f7 0x2be42c140a38552 0x38c3ee84890a6a) (w 0xfcc2a380a30d9e 0xa1c34e82890c42 0x3c00482830caa 0x293425b40a38026)) (q (w 0x2bec38b80a30972 0x188432a8af7032e 0x7840da82890506 0x24009817702e2) (w 0x9ba051caf5001e 0x3c14382570562 0x18a0dac0a30e0a 0x2932031c28909e6))) (q (q (w 0x78425c84b70fe6 0x20da12bc17702e2 0x145c4fa8717159a 0x2bcc31183230992) (w 0x1f14324888d0bfe 0x1c144ef85f70bf2 0x65c0da869d0146 0x24009822d09c2)) (q (w 0x163426c40a3801e 0x13261668af104df 0x1a7425f81e70146 0x240098693036a) (w 0x18c37540a3801e 0x1a4c25f82590146 0x28e116862080c7 0x18c32a876f15e1)))) (q (q (q (w 0x2400781b50d3a 0x1a7411c86930026 0x240098693036a 0xf7c4a94063801e) (w 0x5cc007816e836b 0x154c0da416f82ee 0x8e623c86e8836b 0xdf6240848506f9)) (q (w 0x263a2a3c465135d 0x19d2349c29d0552 0x173a33ac17702e2 0x13cc310804f0f2a) (w 0x145c00780090026 0x1ba61e0806309ba 0x8b42e789870cc5 0x13cc3754795809e))) (q (q (w 0x137403183c10f2a 0x296431947958a2e 0x12dc33a85148c67 0x78427988370ceb) (w 0x210a446c17702e2 0x33443f803f09e6 0x19540318281109a 0x210e009800f0012)) (q (w 0x1c2e116870b116d 0x1992426c0a30c65 0x1e5406d816f0df2 0x163441b89450caa) (w 0x4c1f9846b0d9e 0x18c1a1800f0012 0x1e5425c46f988ca 0x21323cac17702e2))))) (q (q (q (q (w 0x3c00480130dda 0x1e5432a86e90b1a 0x268428b836f0636 0xd0c2c68837036a) (w 0x137c37c864308ca 0x3c00480130cca 0xc7438586208dd3 0x4c26a84db09de)) (q (w 0x5dc0b9800f0012 0x13bc426417380c6 0x3c004801309ba 0x5cc28b87f309b7) (w 0x12ea374c6e90ddb 0x1494293836f0a0a 0x79c0bb81710a2e 0x4c33284df0686))) (q (q (w 0x32a25dc00f0012 0x12ec41b837d129e 0x19943d58643036a 0x18243df82bd0dda) (w 0x125c32286390c7e 0x3c00480130dd2 0x28c17841b58782 0x3c0048013050a)) (q (w 0x28c34982ec8147 0x191430488110dde 0x1baa051c1b50e2e 0x280419188c71086) (w 0x17fc3e284df0782 0x6d438b80631022 0x190c45888fa86fb 0x204430188e706fa)))) (q (q (q (w 0x18941e0849708ca 0x18c05188990856 0x4c00481b50e2e 0x2274310437d801e) (w 0x1a4e4c886ee8977 0x10ac312843306fa 0x6d438b80a31132 0xdf600780130012)) (q (w 0x5bc2a483df0fd1 0x1c340b9851709b6 0x2264215862506fa 0x4c0da87170146) (w 0x5dc007800902ea 0x287c31040a38686 0x24009820d0502 0x1c341668063001e))) (q (q (w 0x139c33a41738146 0xb4c3678489130a 0x4c0f081730caa 0x5dc0b8800f0012) (w 0x5ce051870d059a 0x1c340b984e702dd 0x12ec32a416f8686 0x24009827f050a)) (q (w 0x238c32a4173801e 0x4c3778173041a 0xc8c031800f0012 0x9bc38b84df0a86) (w 0x5bc25f80a3059a 0x1324051417383ce 0x5d60f3816f097e 0x4d40a6821f1119)))))))))) (q (q (w 0xa144c782c9026e 0xb3413781ed03c2 0x1bbc0f3816f097e 0x190c051848902ea) (w 0x3c009800902e6 0x198c0f78334826b 0x8b4495861b0c8a 0x1b3c09a8621009e)) (q (w 0xf0438886f705a6 0x5cc0b784df00c6 0x28c00780130012 0x195413f820c826b) (w 0xb340ba86ef026a 0x3c00480130146 0x147 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,465560778405296640293640415946263891214352),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,54709280390386419569008733),(13,1589821251701121029),(14,245465777906872094792579359218396359899705183972769800),(19,1044959372592611492),(20,7010587001310781128854),(21,12617964789824101752839),(28,8560329705973257265287),(40,7140200494150643926110192521371677),(45,7674552683927042113669),(49,1335320),(51,130857454854370),(56,4422080338314117699579800034803847),(57,45199228305374108293393177623478206470),(62,6862963503626974257287),(63,67103020661321796974485639),(66,53199193144132843315757192),(68,62870636590030026458628232),(74,1491011),(76,257522661590265374133409071133),(79,30239120105494),(80,7600954875310704369761),(81,10939539529),(99,116560313417880),(101,16980222140),(110,1017930627264356516),(112,77680309894666665983377437),(113,689133764974657566),(116,127007083274373),(130,963857191877664901),(132,231448875548680),(141,3800421132487614603286),(148,1153058958997176526),(149,1135026966690889852),(150,1843401),(157,1139528917520589001),(158,85837238488378480580091933),(159,1892577),(161,421967749342159459622661945971799740268548),(168,67103463518287554891923598),(175,13490380969),(181,4848070369274782622717381442863238),(182,9482761462708102701108),(191,116560313163828),(192,1315079681447600132),(199,810742502202318980),(202,139103322153113),(205,1612345848115945519),(206,1499305),(207,562163752206639158356131732204547947413508),(208,10847144917140509089798),(209,981897982156111924),(210,138551150149788),(212,4178671614518807011346619657535622),(213,8560329705974398263431),(214,1139537711398584407),(216,70126220951332925597876358),(217,1035923583082487942),(223,16913375373),(227,968389381894627481),(228,116560447381558),(231,8744585450038129639560),(233,4706088538198292787914485678538886),(235,1013428127752904905),(236,9297983259302731743356),(237,9961593105315117785094),(238,32038858770779428822024222),(242,436899746288967688),(245,70125815064415409186078873),(248,102266259734690),(250,175942530408493),(257,77380587633858430155210914),(258,104465887043719),(260,76472860062306153809518644),(261,13504412838869617721399),(263,53332152868895),(264,860289795288826018),(265,62870489056614781230874760),(271,16040902799),(275,175924880678941),(279,10920940888539705581585),(284,139104194666711),(288,32989040074774),(290,837769598330101906),(294,15503655081),(299,1900707),(301,141304156389429),(302,279253416688271382),(303,9482761462708236943513),(309,16979320895),(311,139103657509038),(312,1387137825308483613),(318,7932928714643804070023),(328,436896997979906079),(330,1013429776953188487),(331,9445746393866841620625),(332,127007083274375),(333,6678505075586893078685),(338,391846156621307929),(341,1040445876622360712),(344,16979255381),(347,262474119257666047147497807878),(348,1661888742619406374),(349,1139514621251829917),(350,3481969),(355,100617260621977),(357,328789163828887577),(362,3837283095438648614920),(363,4503148070054836992469201363058833),(364,105015642783906),(366,981897982155915292),(372,3209981195945246973981),(375,116560514719828),(378,8523413693780588937384),(379,1040449724912943272),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(387,1459212463857246212),(390,923348437818286213),(392,138003609215111),(396,119861063303365),(397,954875284611965060),(402,463924093772226582),(403,9334863232799689334808),(404,37782953658532082238308398),(406,423386198426460182),(414,963883583378350214),(415,1035941177416278150),(416,1035945575865442438),(422,1044952225498603718),(425,99135754491495030840434713),(429,1062960026334036105),(438,15053020595190753755202),(440,923326993851793540),(441,17181253785),(442,932334193106534532),(444,1657384043480219689),(445,986377388634980484),(451,123323420671528301392281666),(458,1585320401323089951),(460,118211795869846),(462,15973802182),(464,16980385993),(471,3800466180030908145686),(476,33551491928950896100589612),(477,1585320400316342301),(478,120410818732189),(491,941364485729869968),(493,123159329702032),(494,14430027923),(497,1126024165952250003),(501,1843369),(506,15503646901),(508,13577299087540454031401),(510,1507497),(520,1010196854899879905402200621122),(526,1384601),(527,1153045214430224541),(528,69521425950599287018160262),(531,8191322731717166416004),(538,3579051193653321211926),(539,20605184100368234344513846969725632540),(558,1135030266232471708),(561,118211594543254),(566,1540281106178498585),(567,436899746759016496),(600,9445872504553221038268),(601,9335034403677772824780),(609,8485984216246966100016),(610,4058752123909970722864),(614,89464347903039054343880729),(615,10920801280799883444249),(616,138552693194805),(617,1139528367697477686),(620,1153060608264356014),(628,15090697708023262289945),(637,1384533),(638,1661884893657489481),(639,15089828501747556081668),(640,175930249560109),(641,21476401212),(645,37480722275684918933962796),(650,138554371571884),(654,981897982156013608),(658,131407076245678),(661,15680227917992737505328),(663,193528878342217),(667,1130507972356915350),(669,2072760),(675,118211593625671),(680,77380476872331944994988183),(682,140754468716763),(683,120960709206217),(685,31435871731111196889497625),(691,9482765988852080984242),(697,17181761737),(698,23689633814),(700,636366167704014071917781762180),(714,175925887311889),(715,1463706163987136516),(716,1751958533056086060),(717,1787965337157812228),(718,123159530176565),(719,1823994134176776196),(720,29058646057),(721,122060489285782),(722,15570755737),(723,12101532526851584630801),(724,23689920553),(725,1044962121438535813),(726,1445714860993806384),(727,3579091736498750930966),(728,65894242622850079749456006),(733,3514641),(736,15570739353),(738,3514649),(739,436900847075950633),(740,3416349),(741,3547421),(742,8560239617486827618436),(743,1657385142991847465),(745,1319612968828518444),(747,3209981193195327004680),(749,2892073),(750,3481897),(752,3547433),(753,1769972931565568044),(754,14499618272979467206722),(755,1783483730447679532),(756,15503646889),(757,792313664997628419433094897693),(758,1842030525603495980),(759,17247764533),(760,1153060607123661005),(761,3547445),(762,2548009),(765,3547447),(766,11843278096073809510408),(772,3547457),(773,905322492489809972),(774,1139534964633034933),(775,193528878342224),(776,14942340130748496445506),(777,175926021627933),(778,486428896494166033),(779,3481929),(780,15503769766),(782,153934379556881),(783,11474343214599618478088),(784,756685010740740136),(785,900800198816596040),(786,954843394345042004),(787,3416405),(788,1035946125218201747),(789,3449175),(791,175926021685289),(793,4058752123908561289264),(794,123709756727494),(795,1134987379439861884),(800,9445872477612367323298),(801,963850593599782998),(803,1892536),(804,3481959),(805,29058629673),(806,900803498021822473),(807,37480722203628425615786028),(808,127008761217188),(810,819735405523927094),(814,3023201),(815,9445746397715937624221),(818,1035908187637710950),(819,139103322169534),(820,684627416702812184),(821,1008926177124515936),(822,3121473),(823,270245117116489736),(826,9298203972519521976483),(832,84933791137981879162314777),(833,900799093062967305),(840,8744801638765309755528),(841,959356339820593180),(845,1139531664286195874),(846,810728206269186100),(852,123709488251078),(855,11342094388),(856,12101424440460393652249),(861,138548934582325),(868,328795761368440857),(870,8560307176430450016392),(874,153936527040529),(875,2695489),(876,711649014467035166),(882,8560329705973257527431),(888,15570755753),(889,123705259261976),(890,3800466180030908203081),(893,3800421132487614603289),(895,12618036865012607426579),(897,51682885181462),(899,139103321907353),(901,3578997151559519117337),(903,123323420585954960468361245),(905,123710025072775),(906,1540287703248609302),(911,959359089875402792),(918,76473118397796776538341508),(922,8486403092793753395252),(929,1135034664614461636),(931,1153060609605869661),(932,9445872498503289585822),(939,1139514621721690274),(942,98966516506685),(943,1139534415078768836),(944,1044952225699930276),(946,900819991636017215),(947,139104060448988),(948,70126220762173494709764246),(950,12101532540045925842952),(951,16980041881),(953,13490380953),(959,34088551841814),(965,436900847075950640),(973,65894390187793823386845316),(976,9445872507299181199522),(979,1819512527802261548),(980,175925887426591),(981,1540287703718486089),(982,12101501001654193168401),(983,2892057),(984,436900847075663880),(985,1153045214430617760),(986,9335047913926496157736),(987,3468379737509561810952),(988,31133418915280303409061913),(989,138552692867125),(990,118211594543302),(991,3383639),(992,140754468454511),(993,463918595274367001),(994,3383607),(995,154485544902678),(996,34088551653398),(997,3416445),(998,16912310325),(999,153937466810393),(1000,140753462083795),(1001,959376134184910982),(1002,1139537164663242958),(1003,3449161),(1004,193520556802065),(1005,1819512527668027438),(1006,118211594150041),(1007,824256599485046934),(1008,1013428127551529110),(1009,170431214968879),(1010,16980476124),(1011,1062970470419103796),(1012,1157556511042060466),(1013,16980443361),(1014,123159530414176),(1015,16980345020),(1016,436900847076171798),(1017,2072808),(1018,118211795476630),(1019,6641503453764181721118),(1020,10920936388788704559140),(1021,828762947891486870),(1022,828762948696793238),(1023,436899747094724676),(1024,128103305773080),(1025,1062973770363863209),(1026,31133418852228260298039304),(1027,3514721),(1028,2892097),(1029,436900845800882217),(1030,1914090322020597808),(1031,1040449725517078678),(1033,101715093651496),(1034,140754468831420),(1035,828762948898119830),(1036,118210990170247),(1037,131407143493833),(1038,2629943),(1039,30239791300639),(1040,84118277095452),(1041,756688855675338792),(1042,9335052402681106047138),(1043,13490266265),(1044,137452846440607),(1045,1445715960773869616),(1046,262470492037476332793191841836),(1047,17181352105),(1048,176473294159880),(1049,62569327476838052316414088),(1050,21476401200),(1051,16980492510),(1052,53332622688273),(1053,1044947826982305928),(1054,3416373),(1055,968389382095683719),(1056,16980443320),(1058,3383655),(1059,1612420065218322502),(1060,1153045213624918169),(1061,8191178615430451478670),(1063,391847256468676633),(1064,116560446799925),(1065,32988570263574),(1066,21475328041),(1067,67102393467516392284758158),(1068,954864831465685016),(1069,101708449873944),(1070,138548666081304),(1071,120960574963917),(1072,1892559),(1073,31435650392705809278091272),(1074,117661971955765),(1075,812120101642940573180854870041),(1076,31435650401713008532832264),(1077,1134986279256465449),(1078,118210789040275),(1079,175930249445405),(1080,140754468847838),(1081,122060220457095),(1082,105014904504479),(1083,756690507694317608),(1084,3449129),(1085,227052842434582),(1086,138548666343448),(1087,31435023117833409453539336),(1088,1139538264241840329),(1089,436896997979709465),(1090,1044959372391325892),(1091,8560307186876347433160),(1092,75566350228087963141791897),(1093,127558517170309),(1095,116558434115608),(1096,1153058958661370015),(1097,193520556818505),(1098,23689936956),(1099,436900847075967036),(1100,193520556802121),(1101,138550679355445),(1102,31435871731112846156963865),(1103,140754468700333),(1104,860291444891828382),(1105,1646776),(1106,3514697),(1107,257515709381291302889053274120),(1108,3547417),(1109,122060220833990),(1110,122060220211335),(1111,8191196629828961018006),(1112,18791718937),(1113,127558515990565),(1114,103366375415977),(1115,12101501001654193168409),(1116,3579082721602243469320),(1117,999917328669024391),(1118,1044949476249731207),(1119,3984965147614998298672),(1120,13023869734385554604100),(1121,495455339551440937),(1122,7379409246058533036055),(1123,436889300727308313),(1124,896317493198864519),(1125,140754267390158),(1126,18858098736),(1127,756683907134595081),(1128,154487894016080),(1129,104465887043734),(1130,2072807),(1131,3579051193653321211912),(1132,138550545711189),(1133,633901773158558880347257553052),(1134,5192920848324896149781944565596316),(1135,1139538264241643693),(1136,15570755765),(1137,47833453879321),(1138,1445714860993806377),(1139,3449113),(1140,2629913),(1141,21542150166),(1142,34088081891350),(1143,1396163716931960863),(1144,140754468847806),(1145,819741999438700567),(1146,77379443584413201310408854),(1147,15503794360),(1148,67103020796430335752716433),(1149,122060220833942),(1150,2693494877130267500566),(1151,1044962122310688903),(1152,1022420481855627428),(1153,12101532526851450347528),(1154,123709488152726),(1155,9445872500154771439775),(1156,1076461478293684399),(1157,127006747828393),(1158,123709488251030),(1159,137453853196399),(1160,1261055726500126728),(1161,3579091728800961495088),(1162,9445872504552885543125),(1163,1135017067729715261),(1164,1139538262496116808),(1165,140754468716734),(1166,9297978755151536250903),(1167,138004548583588),(1168,9445872497402972487837),(1169,1657456061760471088),(1170,68009715161141307633746065),(1171,981901280825409620),(1172,15053020599039849799746),(1174,202317321011248),(1175,51682885427225),(1176,1396149973036507155),(1177,13208337187766832390185),(1178,122060220588179),(1179,8154384229017440518280),(1180,118211594543305),(1181,29058629680),(1182,122060220809239),(1183,1261048030589820950),(1184,1585335794821406800),(1185,968387732626989206),(1186,1153060607727427743),(1187,138553900974165),(1188,153934379556869),(1189,1135029716073283614),(1190,1135012121739755550),(1192,8523395679379461947524),(1194,153936527171609),(1195,7859258844035449143429),(1196,9298118379385845235836),(1197,3837138962656105013256),(1198,53332152672281),(1199,1396146123605008409),(1200,153937466613785),(1201,1589810803387867158),(1202,981902380337037398),(1203,3837202016899514548232),(1204,3579091732649990234137),(1205,34088887197718),(1206,77380587633858429484122274),(1207,238045945315336),(1208,34088887443478),(1209,17181368501),(1210,100617461145637),(1211,1004420928631373854),(1212,1004420927825969182),(1213,71637415024765417651994760),(1214,17181376681),(1215,16980476092),(1216,163279154626568),(1217,31433842382079911780335624),(1218,16980361406),(1220,257520848090832956003411238920),(1221,1008921229187940551),(1222,1585335794821480477),(1224,117110136160284),(1225,103915929854108),(1226,1044947826981871749),(1227,70125962606845551457730696),(1228,3800308532600855928854),(1229,3800277003554703794198),(1230,138552693473310),(1231,131407076245695),(1232,1153060608264618190),(1233,247724370334834710),(1234,119687567288493311217205314),(1235,53198639737299335484866695),(1236,7895918079571503816727),(1237,1261048029516054535),(1238,175930249445421),(1240,14698602694),(1241,1076486768202145926),(1242,1076488417469587590),(1243,13577290084191503253551),(1244,16980385976),(1245,1843384),(1246,1914090322020597840),(1247,127556503502957),(1248,77681416956048708681777287),(1249,999917328870596761),(1250,1589827299619561545),(1251,63778253305456582278062212),(1252,486445940870971409),(1253,1071983720075411495),(1254,4058752123909836505136),(1255,272377942061635888737635606566),(1256,1071984270166999137),(1257,1585320400987488287),(1258,981897982155882520),(1259,15839584452),(1260,118211795796118),(1261,959366237707616296),(1262,127006882062471),(1263,1396172513494884393),(1264,1004420925678223390),(1265,15973802081),(1266,127007888842916),(1267,8265136760400524206236),(1268,120960709206212),(1269,120960574963913),(1270,227054990180374),(1271,633901772974222061043531022488),(1272,968391031162069127),(1273,563003285842878486),(1275,1540278906014588953),(1276,1013430877135978650),(1277,137454457340082),(1278,1153045214430232735),(1279,72241804224151581202047130),(1280,1396163717401862169),(1281,140751515803838),(1282,65894242622850078675615876),(1283,238050106335257),(1284,120960574963845),(1285,1013431426018943123),(1286,12101528030949210136644),(1287,1860034478551121945),(1288,123709958095008),(1289,175925551767583),(1290,31434764813864688064708633),(1291,2097353),(1292,140752388055195),(1293,26296165957179614920155153),(1294,1139538264241578153),(1295,1040384845135814681),(1296,1044962122311262409),(1297,118211795476633),(1298,13490364569),(1299,17181352089),(1300,170978219360297),(1301,175930249289745),(1302,170437120548902),(1303,1900769),(1304,17181368473),(1305,2097383),(1306,1507433),(1307,1153045213624918161),(1308,122060220809351),(1309,122060489285767),(1310,2097321),(1311,15100977305),(1312,1153058958661312671),(1313,999917328669073543),(1314,3837359667077876072456),(1315,122060220833927),(1316,1035941177416278183),(1317,139094059835417),(1319,12148088985),(1320,3023169),(1321,463918595274121238),(1322,15503630489),(1323,138553498271829),(1325,138550545391668),(1326,16980050089),(1327,328796859336409105),(1328,139103321890973),(1329,21475344431),(1330,1139534415614607388),(1331,7859123709653852127284),(1332,815249950523097250),(1333,9335065932723052249140),(1334,129755862343813),(1335,60150848751903525773131908),(1336,40136201150481),(1337,17181368489),(1338,42540427871886548447778810661801558068),(1339,13577299091390355341329),(1340,140754468438189),(1341,851233662195957822),(1342,77380587633854580723564701),(1343,4058770142156972343376),(1344,128105319039030),(1345,1153060608868475070),(1346,140754468593854),(1347,139104194519199),(1348,15680227915793244430384),(1349,16980041909),(1350,76472712533407705503006772),(1351,9335047913926496256052),(1352,1044959371854258309),(1353,981897982156275784),(1354,11275468849),(1355,810742502202318983),(1356,89464347903039054343880721),(1357,1153060609606656157),(1358,1004414880512729160),(1359,8228175710559159967784),(1360,140749568540724),(1361,2072777),(1362,62870046294216368882516103),(1363,9445746396615687774361),(1364,860291444757594268),(1365,15503532185),(1366,120960977641668),(1367,139102919499972),(1368,1139528367697461300),(1369,3800466176181677662233),(1370,9445872500152221319327),(1371,1126024166355148978),(1372,711652309847171095),(1373,105015575683230),(1374,860286496888053906),(1375,76473302829214214172934296),(1376,9224389965831766196404),(1377,9445872497404113338527),(1378,31435871731111196889522201),(1379,810728206269186133),(1380,810733705035440260),(1381,1153060607929000124),(1383,8486484173537817460935),(1384,126457259827241),(1385,126457260343401),(1386,1153045213625311392),(1387,193520556679197),(1388,77380587507724103134396444),(1389,10330933369583469781032),(1390,1819630178432155703),(1391,1153060607929049303),(1392,7932987261437885997188),(1393,28253036566),(1394,15100993689),(1395,116560581591124),(1396,3800466176182147686431),(1397,8228216244057734021172),(1398,1004420928095289396),(1399,810728206269186173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2607958,get4 s2607958 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2607958 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc0b881e10ce9 0x95a0b7c4f1026b 0x28e05186fd09e2 0x1c220b8c47911f5) (w 0x4a20b9c0a3027e 0x150438b41758ab2 0xabc34941778e02 0x13320dac00f0552)) (q (w 0x1954301819710f2 0x4c061897305e6 0x79e083800f0012 0x16440f380bf15dd) (w 0x188c0b9866500c6 0x188411684dd02de 0x28c384813509e6 0x4c38b8177036a))) (q (q (w 0x1eca09ac00f0012 0x24544f782c5026e 0x164c13f87eb0962 0x94c5654137888e) (w 0x164c51e416f8b26 0x5ce0518709026a 0x5bc0b981370515 0x18c08381ed03c2)) (q (w 0x28c38481351372 0x4dc5638700826f 0x298400780130012 0x3140518709026a) (w 0x4c0318107026e 0x10e425340098012 0x4e0048426801f 0x1892051c479084d)))) (q (q (q (w 0x122420640c58a82 0x18da09ac6d901c6 0xab43d340c5818a 0x24051413795ba) (w 0x5be144853a8147 0x40a0b9c4dd0fe5 0x102413481130912 0x14fc2c6854d080a)) (q (w 0x2417f82fd0602 0xbf40e341778aa6 0x25c20dac00905fe 0x8ec2bc41c78552) (w 0x2c416e41e192e6 0x122444b8103055e 0x5c202840908ca 0xbf40f086370cd6))) (q (q (w 0xdd40bb80a305fe 0x2bbc004837106f6 0x109a00bc1770c6e 0x2416986d90912) (w 0x78432a40a3802e 0x2417f82fd0146 0x9a429d40a395de 0x4c24481030a7e)) (q (w 0x154c00482ff0602 0x102408380a30c6e 0x4e00482ff05fa 0x6d432a82d30269) (w 0x241f982ff05fa 0x4c3344017802e 0x13b40d84013802e 0x28e2788742802f))))) (q (q (q (q (w 0x1cb209ac5430c6d 0xc042a1863709e2 0x240db824705f6 0xdc41ba837b1526) (w 0x1941ec41778012 0xbec27a835d06c6 0xdd41bd8a9305fa 0x5dc310800906e2)) (q (w 0x4d63af813482ef 0x2417f82fb02ee 0x31625980c482ef 0xdc41bd801302ee) (w 0x26420bbc00906ea 0xc0405141b58866 0xdd41bd8a9305f6 0x7862af800906e2))) (q (q (w 0x79e11d856712e5 0x154c2c684ed0251 0x126423283b506ba 0x1f3c45486450926) (w 0x19a433581e70caa 0xfc405c875f084a 0xc040f086370966 0x259417f82fd05f6)) (q (w 0xdd41bd8a930026 0x5dc34e800906e2 0x1994485862082ef 0x2417d84df09ca) (w 0xa1412641e182ee 0xbec180874283cf 0x7b6279800906e2 0x4a20f7c4f30e85)))) (q (q (q (w 0xebc2a9858d08ca 0x36c0f689b90cd6 0x19a40f38665050a 0x91c35786250172) (w 0xdd4009896502ee 0x7b6004837b06e2 0x7b60f6819d0ca9 0x1954106c27f1375)) (q (w 0x6c212bc621113a 0x19941fa826989ce 0x78417e830104ae 0x5dc05c866903da) (w 0xdc41ba801312ca 0x9a212bc00906f6 0x240f682fd0602 0x18dc0da81e484d3))) (q (q (w 0x13c18082690c1a 0x2e433481ed0c42 0x95c335817705fe 0x241bd837106ea) (w 0x18dc0da889883cb 0x195430b8a8b0c7e 0x19941918ac506a2 0x95c33583c103ca)) (q (w 0x259405c8669009e 0xdec1b883750026 0x18840f081770012 0xdd400980c503da) (w 0x316004837b06e2 0x157c0f741b5958e 0xc0400482fb06e2 0x79655581ac83c3)))))) (q (q (q (q (q (w 0x9bc2a981e91581 0x18c42fd8a01059a 0x2974140865513ee 0xbfc180816f0cd2) (w 0x18dc0f286650646 0x25940bb80c503c2 0xdec1b883750026 0xbec09a41e18012)) (q (w 0x31434e800905fe 0x2bba09ac1b50c4a 0x231c33441b5818a 0x9bc0f482451462) (w 0x4a4191848d157a 0x1cb429f84e70cca 0x6d431b85530b1a 0x78431081350cd6))) (q (q (w 0xbfc17d8301018a 0xdc41ba801312ca 0x3160bb800906f6 0x4d623e815b00fd) (w 0x2ada0bbc4711471 0xf441b041b58ab2 0x796442874283c3 0x2d432141ed86ba)) (q (w 0x3bc32140a5814a 0x164420f40e581ca 0x7be02a8aa481df 0x95e2b1866d10a9) (w 0x10c0cf4269855e 0x26040e1419f808e 0xb7621784988593 0x2b5c23384690bd5)))) (q (q (q (w 0x22a430386450926 0x17344f542fb8b8a 0xbfe01284f1061e 0x92c41e860110a9) (w 0xcd611687f88603 0xd8611684e50c65 0x16ba1b8c46b075d 0x2b3a1bdc469076e)) (q (w 0x129c2558439088a 0xeb41d8840a86fb 0xe601c81b08763 0x158a15bc39f056d) (w 0xc1a15ac2b50a12 0x11c42d143078702 0xe7e25786508703 0x1402f82ab0681))) (q (q (w 0x14ec4dd879c8557 0x2412206c48f076f 0x161c2c1826d0996 0x9b42c4441f88f2) (w 0xc4448686a9136a 0x16442b9841f0a6a 0x26d220fc9bb08f2 0x1aa4136858909e2)) (q (w 0x164429a8311121a 0x1492246c9bb08f2 0x12ee16f826d0762 0x107c24685870b06) (w 0x28bc23c85911376 0xdbc1bb845e891b 0xd36278834c8993 0x132e3cd832b0015))))) (q (q (q (q (w 0x4ec1878405155e 0xe2c0d144db87be 0x125a2b3c413074a 0x10cc410457992c6) (w 0x1344b345af87da 0x280c1e682cd0cfa 0x1cdc22284390346 0x11fc4248a17094e)) (q (w 0x65c0ad822d09c2 0x157c0b68a330e7e 0x241c53a45eb9026 0x56c2c984470412) (w 0x1cec1588a5a8413 0x216c05985ea8c1b 0x8261048745020e 0x1f8c15185d30301))) (q (q (w 0x6f42b1801903f2 0x17ec2f087cb0382 0x8b41bc86630cb2 0x16620fcc4e1032e) (w 0x640c085d10336 0x178442281c1037a 0x65c11686630cae 0xf340d1419b89c2)) (q (w 0x16ec04145d387a6 0x60403481bd0bbe 0x277c16980728bd7 0x17642ef87c50b76) (w 0x1342f581c10002 0x285c39b85d30cfa 0x16642db85b30ba2 0x146428d840f0bc6)))) (q (q (q (w 0xa8c0cd85cf0772 0x65c11687410e66 0x1652000c3b509c2 0x1340e085dd0c0a) (w 0x11cc32f4073845a 0x1cdc039867d0ba6 0x141c2848001142e 0x4bc3a083b503f2)) (q (w 0x28cc39f84e1032e 0x10f423d81a28003 0x455384ab089a 0x60b08a310e62) (w 0x17442b089b70b31 0xa8c3ae81810002 0x6f417585010032 0x177415e85ff0382))) (q (q (w 0x65c3a085f70f8a 0x28cc39f8a310e62 0xdcc38c822d09ba 0x26d419b81288033) (w 0x101c20585350fa2 0x99439d80cd08f2 0x65c169801911de 0x28c439883730e32)) (q (w 0x662788a330e7e 0x1184039c37702e9 0x129c212838b0002 0x56c23f82091092) (w 0x28cc4dd80190da6 0x62af83730e32 0x43a281951561 0x68c28687e68033))))))) (q (q (q (q (q (q (w 0x8e20bac74514d6 0x13430f41818762 0xa5c169867d04ca 0x33407681150da6) (w 0x6456f81750302 0x43a2822d0a9a 0x65c26e84f10e6e 0x28c439883730e32)) (q (w 0x16442a48a330e7e 0x3c4073869c8003 0x10fc220816c8033 0x60627b854882eb) (w 0x120c2458a8d1585 0x145c369883711e2 0x8b41e089cf15d2 0x204c39b8735032e))) (q (q (w 0x1fcc2a6873d09e2 0x28cc39f86ef0002 0x1c620cac7450b1a 0x1cfc39b86fb147a) (w 0x28cc0ca8697142e 0xfc20cac7450b1a 0x120418c81a308a2 0x1d142c68985150a)) (q (w 0xc74385419b87be 0x1234136873d0812 0xb3438c86970516 0xbc428288e4837b) (w 0x1cf446d83c1102a 0x41418a230166 0x66c166822d037a 0x13cc27887190e6e)))) (q (q (q (w 0x152426e83df09ce 0x66e3a2858d0a9a 0x6560cd81950e75 0x1b4c4bf846b14f5) (w 0xb3416c82e10a1e 0x111c547873d150a 0x6f62c686ef084a 0x1b4c06a83af1541)) (q (w 0x68c23984830e7a 0xb644c28a8508ca 0x6f43f3889f0a1a 0x6543988a310d2e) (w 0x66c39d8a330e7e 0x6563a2858d0dde 0xb644c28a8515d5 0x1634377850d0a1e))) (q (q (w 0x275c4c984d88337 0x12040d1839108ae 0x25fc2c68985150a 0x244a0cdc7310336) (w 0x4a439b822d08ca 0xe444eb84bd09e2 0x8b44e641bd86de 0x1c6439b83c109ca)) (q (w 0x20da0fcc73114e6 0x7e422d85170902 0x29cc1668719037a 0x16342a987310336) (w 0x10942478ab11546 0x66e097897f053a 0x20dc47884891141 0x139c29241f98b1a))))) (q (q (q (q (w 0x6f422d83770a92 0x140e941bd891e 0xe4446b831b007e 0x12f434b84af0606) (w 0x13cc0b7897d143a 0x2aa40fd81bd0e32 0x1ce42c68553059a 0x264c0fc829d1546)) (q (w 0x1f9c0cd8259025e 0x1d140ca8ab112fe 0xe444eb84d882df 0x261454284810346) (w 0x2ac42c6899302de 0x1d144bf87e7032a 0x148c41b416f825e 0xaec22181a3090a))) (q (q (w 0x25fc0b786b51536 0x16342a986ef0fce 0x5be3a281951562 0x1cfc31f84df1379) (w 0x110c0d188610932 0x16343778921084a 0x27ec4cf419b8782 0x80c22d8377082a)) (q (w 0x8740f882930336 0x2bb44c288370a2e 0x1bbc282850d0a1e 0x123c39b858d0aa6) (w 0x1d140ca8ab11546 0xa3c10e81f08337 0x13620dec985106e 0x275c22b858d1552)))) (q (q (q (w 0x7fc0de8aed0722 0x2ac4377897f02de 0x66c3f38745032a 0x6f457684571326) (w 0x1f9c4bf816f03fe 0x65455886ef0336 0x13cc145416f8e8a 0x26e4517819b891a)) (q (w 0x2ac40b7873d0002 0x12aa0b7c745032a 0x29442944195828a 0x228c39b41bd90aa) (w 0xf0c46886d483a7 0x3f407b842683f3 0x1406141ff92a2 0xa4e1e085ce8413))) (q (q (w 0x22a438c89550d2d 0x66c2a442978cc6 0x26d4354419b8002 0x11e4175c5350622) (w 0xdce06a86d2866f 0x14fa1e1c9410e71 0x24c04b84070836 0x1262246c4af07be)) (q (w 0x6420445078aea 0x30e34e80c30676 0xcfa291caed080d 0x166a2ccc9b11476) (w 0x162a021c0470086 0x1f443de45b393fe 0x5bc21c817e8b6f 0x17ae24f8a168ba3)))))) (q (q (q (q (q (w 0x1cc22e8c5d10e79 0x35406d86d305c2 0x19f439b82cd14be 0x68c2e983c91406) (w 0x1a5c24f838b0ba2 0x16da2e8c73d0002 0x28ba2dbc3a70746 0x1cda2e9c343136a)) (q (w 0x26c42c185d30bd6 0x16dc0d184171476 0x1cf424f85d10e76 0x232a24fc38b0ace) (w 0x105e2b38377082e 0x168a2e8c44102fd 0x2cc22c45d381da 0x127c247841708be))) (q (q (w 0x1a5c0b7855f0716 0x255427987188bd7 0x191445483cb0e6e 0xed421281a30932) (w 0x127c20b85490bd6 0x123c1ed44178716 0x152420b84f1093e 0x18e40cf8862882f)) (q (w 0x11b4194419f8932 0xa8c28d851903ba 0x173c1bc82f1055a 0x1d04399822d10aa) (w 0x57c38c863f057a 0x191430486390f7e 0x5bc1da84250932 0x1c64270849f0e62)))) (q (q (q (w 0x1fa20eec73102be 0xd5420a84d704ce 0x12bc43080a30346 0x127c1c5864713c6) (w 0x1cfc20b816f0abe 0x77639884f103ba 0xea426481551095 0x1b4c1c583d507b6)) (q (w 0x13c49f8911019a 0x22a4247855f0ace 0xed421284990c8a 0x99e39b816f093e) (w 0x137439f8735033d 0x1c6414086f1049a 0x1ccc0ee873704ce 0x1cc424f8425076a))) (q (q (w 0x116405984c8833f 0xe2c24f848f06ee 0x67c34b816f0abe 0xe2c3b983d483bb) (w 0x1a5c0ee849f091e 0x68a0cfc731033e 0x7761c5816f0ba2 0x1f3a0bac1751145)) (q (w 0x11740ba869705f6 0x68c1ea81dd0d6a 0xe2c21287410e66 0x5bc24f848f0abe) (w 0x1a5a0bac19f082e 0x191445487cf0166 0x67c21283b50932 0x5d41bb84590992))))) (q (q (q (q (w 0x157c1c5849f091e 0x22ac22c417582de 0xf544c58377033f 0xe8c0cf41dd8716) (w 0x1cea0cfc38b06ee 0x157c2b3817503ba 0x77624f848f02de 0x33421283b50a0d)) (q (w 0x68c2d185d30d2e 0x123c0ba873b033e 0x159c0b7855f093e 0x4f417642678716) (w 0x109422086b50eba 0x201c24a83c302de 0x19cc33886090b96 0x5ba09ec16f084a))) (q (q (w 0x26fc2b142fb8a82 0x1d740b68ac9004a 0xbec39c84410a9e 0xd5413386d3027a) (w 0x77420285a306b2 0x1cec0cf81a3082a 0x127c247841702ea 0x159c1c5816f0abe)) (q (w 0x1a7209ec3b5084a 0x11e43ea416d81ee 0x17e02f89c682eb 0x776255813d094d) (w 0x99e12180f904e9 0xfc21aac3df107d 0x2bb4184835f027a 0xcc41aa802f1472)))) (q (q (q (w 0x1d721aac3df0e6e 0x1194434435f88a6 0xea62048407063a 0x1c6200cc0b70031) (w 0xee42e783c3883a 0x4c415a811f023a 0x18fc2e587cb057a 0xf0424a86450c76)) (q (w 0xabc39f835509be 0x2cc05380c305fa 0x148c1bf80b71042 0xfcc37787330fee) (w 0x23ec232840907da 0x1cf41ef85af0032 0x299a00cc16f0002 0x24c17e40c3817a))) (q (q (w 0xad64558a4711f6 0x82207ec0fd02d9 0x217c576416d801a 0x21c2104c3df084a) (w 0x154c2c38203043a 0xf7c50482b485fb 0x1bbc212820907b7 0x2b2400f83668413)) (q (w 0x7e00c84f1061e 0x66e4dd85910335 0x6434b85751131 0x66c39e80cd0412) (w 0xf5a20bc73711f6 0x15f425284a702c6 0xa2435543d78b02 0xd5c1cf44598e5e)))))))) (q (q (q (q (q (q (q (w 0x13c40e581cd09ae 0x7ec10841cb895e 0xf440f741fb851e 0x70428b89ca83df) (w 0x1e5a0e0c22d0b9e 0xccc372421185d2 0x11b611686c886af 0x13c24fc83110a9)) (q (w 0x160634081108acf 0x6d628f81b50021 0x3122d7c0c10189 0x1602054c0a90176) (w 0xac43514581809e 0xac439245d38d42 0xa4c3ce45eb8e46 0x12d2149c72f0f02))) (q (q (w 0x150c3cb46238632 0x18ce2a187808c4b 0xa0c27387691191 0x18fe062803b035e) (w 0x32631f83f50191 0x14f41f8845302d9 0xb6428889d68c87 0x32418c864304f2)) (q (w 0x440d7800907ea 0x32631f80c50076 0xf841f8844102d9 0xc2c4bd89d682db) (w 0x12bc27388ff0666 0x29c05b8374835f 0x10e4222851c84f3 0xaae155818e86eb)))) (q (q (q (w 0x68613081a104c5 0x9f407c81a910d9 0x18fe2c782fc8353 0x16aa0a6c1230299) (w 0x3cc07244eb89d6 0x30e05f80c281cb 0x2b2a2d5c15d1249 0xf940bb46438b26)) (q (w 0x16de24285b682ef 0x1902328c43f1229 0x13e428546418b1a 0x142e271886689f3) (w 0x23d20cfc3a5033d 0x55416b43a58012 0xc7e18f837a85af 0x6921bdc383086d))) (q (q (w 0x3a406241a591b6 0x2c06240e98532 0x10de09281210533 0x12e231fc4790c7d) (w 0x1bc0f746558626 0x3be22480ee83df 0x2e432cc5410ee9 0x153439b85930f02)) (q (w 0xfda32fc737050e 0xade06d89f7056e 0x10822f3c0430bcd 0xf3c19f44218622) (w 0xdbc2528311080a 0x258c44c46658a6a 0x78c0f482368cd3 0xd44183834e846f))))) (q (q (q (q (w 0xd3e1d388ca860f 0x3a335ca2702dd 0x4d413c400f88ea 0x3c4fe838b0256) (w 0x84209ac71702b6 0xf341d1886b1156 0x10e4224812b0d96 0x84213cc49b0716)) (q (w 0x2cc1f886cb07be 0x8461e9838910d6 0x2cc48e86bb0481 0x1ecc09584710f2e) (w 0x10341438745094e 0x9063738a310eb2 0x23ec3458a1b0f2d 0x4540b2849d0d96))) (q (q (w 0x9e4108824102c2 0x116451887590dce 0x10341438745020e 0x26ec1f5828a8423) (w 0x906083824704b2 0x153408a82110955 0x11e42c888fb1446 0x12aa13cc6ab09a2)) (q (w 0x291c3e943898b6e 0x5bc23c87171156 0x232c29a8420881b 0x108623c85911466) (w 0x1182224c591142e 0x1034224836f06ee 0x2aec1ac855088eb 0x87409381f107ae)))) (q (q (q (w 0x161c0a08a190136 0xf942ac89f90b06 0x1c5c09585a30c6a 0x164423c84a50b6e) (w 0x11e45198664824f 0x14d446541418b22 0xd6623c85910d52 0x19aa1ebc36f0841)) (q (w 0x9e62c886ab04f2 0x16441eb832f0251 0xf5e1b7835908f2 0x282c13c824108e9) (w 0x1d640a281030282 0xcfc4da841f0b12 0xc44517890d025a 0xdbc1ac83d70a6a))) (q (q (w 0x9e408384790b22 0x16dc09c84aa8283 0x11e42c8843d0256 0x23ec1c084608273) (w 0xcdc265840486b3 0x161c2c485350ab2 0x164451789bb04da 0x904206433788f2)) (q (w 0xcdc3ac827908c2 0x1c5c23c813906b2 0x4e41bb84488273 0x4e409384a68273) (w 0x12aa093c4790b22 0x50409cc4a70716 0x49e2c88479024e 0x1e8a0a0c3fd0e5d)))))) (q (q (q (q (q (w 0x15243c084ef14a6 0x116406d85910302 0xa043ac81270f2e 0xba20a0c72f0282) (w 0x596365816510d6 0x1aac37d813f0f45 0x4d2120ca3f0282 0x4aa09ac84901de)) (q (w 0x12b423d8473088a 0x84609a82110956 0x1b9c108816102c9 0x50451881350eb2) (w 0x134409387970cd6 0xa744b841358cd6 0x4d62c8813482cb 0xedc3cb82410515))) (q (q (w 0x5040db848f024e 0x1e02108c259026a 0x992108c211025a 0x1e5a120c4cf0bea) (w 0x8343ac4265824e 0x1aec36442798422 0x14dc0c882ca866f 0x7642c88a4105c2)) (q (w 0x5041088759045a 0xd6609a86ab0f02 0x8b41ac80bd066d 0x1e0413c87450282) (w 0xc1a1acc1350d56 0xc8c37f81990b2e 0x13342c88a330f46 0x5f43df85dd0c2e)))) (q (q (q (w 0x244416485bd0b86 0x1dc41ac86e701aa 0x139409a86ab009e 0xfb40a0822d0f02) (w 0x66613282790e8a 0x1b240b7897512b5 0x2362132c04f066e 0x1e040a085810476)) (q (w 0x1d640cc878d0d56 0x1e8a13cc1350422 0x1efc2c88a330e2a 0x50402789110b7a) (w 0x1e5c09a86ab0f02 0x49e13c80cd024e 0x76446c80bb04c9 0x1e3413c81270dce))) (q (q (w 0x504272822d0332 0x1d643c081350d56 0x18da093c12d0422 0x10e44f541358242) (w 0x15fc139414187c2 0x274c16386e68333 0x846093879d0782 0x52a132c7fd0dcd)) (q (w 0x2be0a980af026a 0x4d635585c111b1 0x15f4057427993ee 0x33406d86ab0ae6) (w 0x153c08980ae858f 0x42c35585730afa 0x18e402886cb058e 0x18c43df86091152))))) (q (q (q (q (w 0x1e9400b831d04f2 0x119c23484af0ee2 0x1d64093879d13c6 0x265c2be8856802f) (w 0xb340a840af8ae6 0x36c21a825d0d96 0x64401a80af0d56 0x4ac01c84d70606)) (q (w 0x23fc0d783330146 0x2184397822d002e 0x49c3ce89e3095e 0x24bc09a40178eb2) (w 0x236200bc759002e 0x1e0400b80af87ea 0x1e744f187811036 0x2bc3ac4017824e))) (q (q (w 0x1b9c093879d041e 0x1cbc2728017802e 0x13843d140af89ba 0x6c2057c72f015e) (w 0x10b44e64113867a 0x1cbc11680b10d96 0xf044f18517015e 0x1e8c14388f70f02)) (q (w 0x4d6093879d11b2 0x1e8c2738343002d 0xa4c4b78662802f 0x36c00b8781009e) (w 0x278c28b81350d56 0x1cbc093879d0f46 0x281c3314017815e 0x4d639780af0b9e)))) (q (q (q (w 0x4ac09a8559121d 0xd9434583b50796 0x260c01f80491076 0x24bc12e8465059a) (w 0x1bec3c080db045a 0x5c0cb855b063a 0x782095c72f015e 0x4942d941358616)) (q (w 0x13c409541258ab2 0x5c39786fb0f02 0x4ac51286aa8257 0x264365415191b2) (w 0xc8c05783c10162 0x4ac35581510f02 0x1cbc46c8017032e 0x161a04cc1270f3a))) (q (q (w 0x1aaa057c5590906 0x185c31c88b70422 0x1d64397862d0f7e 0xc8c093879d0132) (w 0x33423582648257 0x1e7409587150f56 0x4ae04c8759024e 0x9fc09584f10f01)) (q (w 0x1d642a2816f0476 0xfd43d1412b8132 0x4ac0b780990eb2 0x23840b7412b8a8a) (w 0x151409580990eb2 0x2694387409989f6 0xa8418284f88257 0x189c42a822707de))))))) (q (q (q (q (q (q (w 0x146c322863b0c12 0xf0445f89cd0932 0x137432387a3045a 0x49c3ce842d0f02) (w 0x293c39780b10d96 0x2e43c685c1050e 0x13c3d84151944a 0x30c3ae85c6835f)) (q (w 0x23ec23281af06aa 0x6c606687390412 0xb720f0c5410131 0x11a4233836d1252) (w 0x82439c420f870e 0xa2c32342098856 0x89e15189708423 0x89606d822511d9))) (q (q (w 0x83a12ec0db11d5 0x89c28085ed0aea 0x5bc398822501b6 0x1cc412e87410e66) (w 0x9e617d873884cb 0x21fa149c75d0d91 0x1b4c33e80d5078a 0x1eda150c15702c6)) (q (w 0xb1e232847f06e6 0xb1c0ee82a10525 0x285c39b8735009e 0x8b439f84e10b22) (w 0x1c64000869702de 0x1cea000c13f07d6 0x31a000c0010336 0x108c04d8103086e)))) (q (q (q (w 0x26e1f2882707b6 0x5bc2af801f08b9 0xd9a00fc13d0002 0x7a063c31300c2) (w 0x168c2ac809b0ba2 0x1bbc198832b0996 0x7e0b78aed04b2 0x2bb400f88ab02fd)) (q (w 0x14e40f6401f82de 0x24c009409b880a 0xe3425e40938662 0xc2c41d835d039a) (w 0x24c00381028337 0x66c198882704b2 0x24e27b88a3003e 0x31e536838d018d))) (q (q (w 0x7c06380fd0125 0x20e433e409389ee 0x439e83d101fb 0xd9c03280fc839b) (w 0x122436982d3039a 0xf9c049840708ca 0x66c19880c70026 0x1cf4451801f0616)) (q (w 0x9e200fc4f70002 0x7c2448065882e 0x148c1af87a88127 0x641ef8a090206) (w 0x191430482fb0e72 0x24c36983c10932 0x9640b780010e7a 0x14003801f0e6e))))) (q (q (q (q (w 0x1cf4104816e800f 0x67439840938002 0x182a003c093000e 0xeac0d4401f803e) (w 0x9f434e886d126a 0x31408089c0818f 0x31c29e824314e6 0x1e00f80070502)) (q (w 0x192063c41702fd 0x34c085401f803e 0x191445484890da6 0x1a5c00f84650926) (w 0x1cf404983fd0512 0x1e00387310002 0x24c24985a10c89 0x439e80070e32))) (q (q (w 0x1224369801f85a6 0x6c4085406588ca 0x1c38c869705f6 0x1cf424986451152) (w 0x5bc04984650002 0x14f40cc8a3081fb 0x3f407982830812 0x9da032c0650e62)) (q (w 0xa0c518857f0142 0x2861d580010e7a 0x1194050801f0e61 0x122436980650806) (w 0x180c01f8108803f 0x4f4278886f06ce 0x8b406183f10d6a 0x6bc39b83550612)))) (q (q (q (w 0x1a5c17d87390362 0x439e8aed003e 0x1c38c809302de 0x7e03283ff08ca) (w 0x1a7200cc01904f1 0x228c189828b126a 0x6400f80070662 0xa2c1898ae080cb)) (q (w 0x1bbc032840b0a9e 0x19600c801f000e 0x77c28a80250979 0x168c136858b0a4a) (w 0x1bbc05184cb0a66 0x24d4198869d0656 0xcbc00c88a30516 0x7c03280070136))) (q (q (w 0x8ba050c16f0abe 0x1ce40bc89410bb6 0x4f41c68557097a 0x439e83c702de) (w 0xd6c28289c88147 0x19f405183670042 0x1cfc27080a1132a 0xcc419789350d3a)) (q (w 0x157c451809b0516 0x24c000873d02de 0x6434b801f0e32 0x31c2788065000e) (w 0x1cf2003c16f003e 0x6602780011172 0x126432288a912a9 0x439e8019068a)))))) (q (q (q (q (q (w 0x4463873c8033 0x1cd41a281c0803f 0xd0c26e801f063a 0xaf42ee83f10a72) (w 0x6421281110b86 0x13c30687390606 0x2f42e680070e76 0x109421983f10d6a)) (q (w 0x1ce40db83030032 0x1cf40b780070c1a 0x2ab40d140198002 0x19f409e83a307a2) (w 0xfc024836706c6 0x13c4003860d0e72 0xfc417f8760803f 0x1714303886e8043))) (q (q (w 0xcc06181110d6a 0x8409e834d06ce 0x183439c81b7045a 0x7c278816f000e) (w 0xc0c00c8737003f 0x1c3e7873a8033 0x17b411489ac80cb 0x181c322820f0127)) (q (w 0xb4403285c51152 0x57c3988265059e 0x1cec0b787330e82 0x1c64000873d000e) (w 0xb9c45f409b8032 0x1f2c0878563068e 0x2264322863b1152 0xab442940a18782)))) (q (q (q (w 0x284217882d0452 0x99416782d10652 0x1cc406d831f13e6 0x1cf40b787330e82) (w 0x1cdc003873b0002 0x6438c819d0136 0x186c2b0893a8033 0x8b4272835306f2)) (q (w 0x5bc0ce8719052e 0x1cf41e08019020e 0x17a438c409b8002 0x1f5c506873f0d62) (w 0x1cec04d88990c7a 0x1cf41e08019000e 0x36c57140198002 0x226421786108137))) (q (q (w 0x26c301863d026e 0x99406d831f13e6 0x1ccc3a080190e62 0x1cec000873d02de) (w 0x1943984019800e 0xc3c39c406591ce 0x1cdc003860d003e 0x57c032401f8032)) (q (w 0x7c38c80190e6e 0xb3c16880928033 0x83c0ce873104ca 0x1c6400c86030c7a) (w 0x5bc3998741003e 0x439e80070e76 0x4f441381ea8033 0x1a5c278830f06ce))))) (q (q (q (q (w 0x7e13c803f0032 0x19600c83c30d2d 0xabc21985a90931 0xbec0b780939042) (w 0x1cdc000873d0782 0x6434b8065003e 0xabc219846e803f 0x1cfc39a880480cb)) (q (w 0x1c39d80010e7a 0x216c34b8813003e 0x1db204dc3430032 0x17843eb81c31166) (w 0x145c1fc86630cb6 0x26c27384af13c6 0x7c000873d09ca 0x6434b8813045a))) (q (q (w 0x8041c682aa8137 0xe7c4eb874303da 0x1a5c17d88208143 0x28d443140a38032) (w 0x5bc0518433003e 0x191c39a80010e7a 0x439e83430782 0x1e0e980070e76)) (q (w 0x28c00380e1142d 0x6434b80010e7a 0x26c39b400182de 0x1fd2000c0070002) (w 0x35c4d5400781fe 0x10ec22589648033 0x11cc23d8964803f 0x28e05689588137)))) (q (q (q (w 0x2262061c46b0af1 0x2643c640c7912a 0x120403940e18f2e 0x2f405580c481fb) (w 0x40624085a281ff 0xc6018802f04ed 0x2084c1510d55 0x150c00041379136)) (q (w 0x12bc50e889a827b 0x191c142800109ce 0x12dc18a851482a3 0x57e27384af073e) (w 0x1d6432382850279 0x2ac55f862282df 0x1d3c0d580c5091a 0x13541d6816f035a))) (q (q (w 0x139c25781c50c32 0x13ac32382850512 0x31404b853e82df 0x6b43a781ab07be) (w 0x5bc25b815f0aca 0x28cc27384af09d6 0x54432382850512 0x191c142800110a2)) (q (w 0x57e0c7815e82a3 0x27920b7c1c90eb1 0x1d420bfc64704aa 0x216c5198a1f0b22) (w 0x54438d8647048e 0x4dc0b7817f0e96 0xbca09bc4e70fe6 0xfd409e41519056))))))))) (q (q (q (q (q (q (q (q (w 0x66e17786a08333 0x68e27384af1115 0x27743c0831d118d 0x1cbc27384af06ae) (w 0xf8c0d180c48353 0xc4c0f641ab895e 0x38449a8013065e 0x6a450f87810356)) (q (w 0x15ec0ce81990e5e 0x139c25789d10aee 0x6ac44741999466 0x28cc25789d10aee) (w 0x139c2d281990d56 0xc0c3eb83488353 0x13941fc816d0cb6 0x223c18e80c90782))) (q (q (w 0x141ab89dd0d3e 0x1a5411681a9001a 0x169443081990d56 0x274428b83f5033a) (w 0x27ea064c4e7095e 0xf520b6c55907d2 0x183c2b84199874e 0x19844038151053a)) (q (w 0x235406441518a5a 0xc5c00540c9826e 0x6a62a28722833b 0x427387f304b5) (w 0x1e720d5ca3307ea 0x185434441af824e 0x4dc06481aa8363 0x157420a89fa8193)))) (q (q (q (w 0x6ae2a181ae826f 0x1e0a0e0c543024d 0x22a445841c38a82 0x6661c78198838b) (w 0xa2a0e4c3d30959 0xac40f041cd848e 0x77615685ec83a7 0x1b020f0c5410e45)) (q (w 0x83a0f6c6bf0562 0x14144bf420989d2 0x15e42a3887e8453 0x8be02783a9019a) (w 0x8ba12dc5450f75 0xf7c11742658782 0x30e06a80c2845f 0x1c8c13cc5410e5d))) (q (q (w 0x192149c5eb04fb 0x9a214bc22d0782 0x14e440742a18866 0x110c22b89268557) (w 0xb262a28774858f 0x216ec5430dcd 0x1e9c53142e794aa 0xbee2cf8add0fb6)) (q (w 0xc6217fc46707ed 0xabc2b3430788e2 0x175401581a0865f 0x6dc25f87a50bc6) (w 0x1efc0838247035a 0x280416782d104c6 0x36c08585bd0f8a 0x181c0fa85430192))))) (q (q (q (q (w 0x42c2df85c5107a 0x892015c0c901b6 0x25410785ed05a2 0x7dc17941a184b2) (w 0x17143e586070ac6 0x89a0d6c2ad0b7e 0x12240ff41f7859e 0x1fcc2a1845883ff)) (q (w 0x6dc142800109de 0x3c4062420f849a 0x4fe09f86a481e3 0x1e141588541035d) (w 0xb9a113c78f044b 0x4fe09f8a330bde 0x4400a80130965 0x93622584470016))) (q (q (w 0x4f2078c0f112a1 0x28209ec591144e 0xc3c25784ed0b82 0x78c12240a190c2) (w 0x17042888a9683c7 0x275c1cf87430226 0x96425784e710c2 0x39c4a841138192)) (q (w 0x3b44a140f181e2 0x9641238210848b 0x2752108c20f0192 0x12dc288831b077a) (w 0x148414d8189073e 0xa44346868f0a3e 0x5ac1e0800500ca 0x32412c80630d3e)))) (q (q (q (w 0x83c34a822d0d46 0x4fc4f184e7095e 0x223a002c2110002 0x844000800502fe) (w 0x8462a182e6800b 0x78c0da4005800a 0x148453487e883c7 0x9640b5806684c7)) (q (w 0xf04148416b8192 0x223c0d181fe8523 0x844347800500c6 0x1a54116877e83ff) (w 0x324169820f0422 0xaac17a429b83fe 0xd82155c0c904b2 0x1a5434f89e30a2e))) (q (q (w 0xa6c06682ab0422 0x3241698005041e 0x1342002c13f03fe 0x15ec00080f10346) (w 0x278c51985c10fe6 0x14031813f09ce 0xc5400681e281e3 0x68c089816b02be)) (q (w 0x17043f980e10142 0x1410780c904b2 0x4fc4f184e7095e 0x4dc4ea40a181e2) (w 0x25b40f880cb047a 0x148414588df0eae 0x21842a9858d1082 0x1aac25784e713c6)))))) (q (q (q (q (q (w 0x83c06482590142 0x160028063027e 0xbf2031c5450db9 0x115436040a18b1a) (w 0x32412c82f681e3 0x13b43f9411383ce 0x10bc3df82b6826f 0x142442a82570bfe)) (q (w 0x27cc0fb81a1055a 0x36c2ba804101b6 0xab432281a08083 0x104087849f1152) (w 0x1504391878903ee 0x1406484bf01b6 0x70c000834303ce 0x1fb2020c13701c2))) (q (q (w 0x15cc07080410b22 0x1060008113026e 0x16c2089c0db1351 0x4de1e783c9052a) (w 0x1cba09fc00b1409 0x1541ec415f90ee 0x1561ae83630716 0x106000817f0081)) (q (w 0x1fa20b5c0ad0b5d 0x12bc2a78549049e 0x68612a839e82ff 0x14f40d083150369) (w 0x153c257839d02fe 0x6820dac16b09ce 0xce41f086470632 0x13520d0c16b036a)))) (q (q (q (w 0x68425784e702fe 0xf60b581b5007a 0x20b5c22d10dd 0x4414c403d807a) (w 0x5e2a0801682ff 0x1134505843d02fd 0x5600a817e8343 0x1c920bfc1630391)) (q (w 0x12fc0648723002e 0x150407040178bd6 0x287c3c241b5807a 0xf400b8005036a) (w 0x38432c800103ce 0x1200bc041007a 0x1fcc00b41b5943e 0x5e2738a2f09ce))) (q (q (w 0xe7a01cc0390815 0x4044a8818d033a 0x72632c8780833b 0xd2a0cec8610339) (w 0x43c2e186170782 0x78c0d8872683c7 0xc0c0118089119e 0x40c28281bf03fa)) (q (w 0x8fc25b839f084e 0x100413187e90312 0x67418e833b019a 0x19c443857b0072) (w 0x24083859110c2 0x32412c81e7000a 0x5c25781c90a92 0x4020803d09ce))))) (q (q (q (q (w 0x43a00bc4e70fe6 0x4409f402381a6 0x96404a80508023 0x19142e286070e56) (w 0x10a43f840399152 0x1824281403d88ce 0x15c420980148083 0x19e2a9858d0196)) (q (w 0x1f9417e850d0135 0x52044c5930e0a 0x5204dc44308ae 0x5b2087c43f08a2) (w 0x12bc5108015012e 0x96414580e909da 0x191c00b82470192 0x275a04bc005020e))) (q (q (w 0x72c04b830b0d22 0x41c06482590516 0x13b400b8247000a 0x150c00b40978c8e) (w 0x3a61e780148193 0x4fe00b88d50355 0x291c47d809d0025 0x278c51987e90af6)) (q (w 0x4e1ef84af0346 0x4c00b88d509a1 0x1f62009c0170a86 0x4fa0b6c61d0f5e) (w 0xb4c0e340138026 0x5c0098624827f 0x11cc00a401391aa 0x5fe0bf84a70f66)))) (q (q (q (w 0x6bc04b81b50f01 0x1cba04bc8d50192 0x4c00b80970056 0x1646a80c9000a) (w 0x16442c382eb0b11 0x6541d8401388f2 0x11e40ba82390b6e 0xdbc1d388dc802f)) (q (w 0xae03981290b06 0xee204bc2850001 0x32629485310706 0x1552094c5410f0d) (w 0x3dc20341958b26 0x65c19a40f787ce 0x68e5178726833b 0x22aa0d8c5431045))) (q (q (w 0x1ca0dac00506fa 0x20dfc00508e6 0xc644f441c7944e 0xeb443841c9821e) (w 0x2b6a0e5c4850f7a 0x122c54f41e39046 0x7f624588f883cf 0x20ffc32b0489)) (q (w 0xc3c0f5420f817e 0x255c1ee862083d7 0xbc49b421187be 0x2764184821107e2) (w 0x26c41ef89390a3a 0x8f60d886948423 0x157c0af82a9041d 0xb4c069896a82bf))))))) (q (q (q (q (q (q (w 0x1504391815f047f 0x278211ec541047a 0xb34102871b0f52 0xcc4108424585da) (w 0x181c40388990e42 0xad43598433048a 0x406080bf13b6 0x1bac13e815f0a86)) (q (w 0x9fc40b42118e5e 0x42c368871b019a 0x180c47389610f9e 0x11a44c642458e4a) (w 0x22a40d6882d0c8a 0x36c16781e3007a 0xb3410382050e36 0x10cc12282ed05e6))) (q (q (w 0x2fc4ed86950d66 0x1cac38e815f1046 0xf600083ed0e4a 0x150c108837f0e5e) (w 0x1c920d6c27d0e5e 0x2c400041d383a6 0x1cbc13c81b08163 0x93e4ae87248363)) (q (w 0x234c38d803903c5 0xda401cc2ed059a 0x1c94000803d048a 0xef4359840f02be) (w 0x74c391824f0da2 0x91401c41e38a86 0xf405f836b0d66 0x14741cd85430002)))) (q (q (q (w 0x1c8c0af872503c6 0xe1401e403983a6 0x10cc2a181330932 0x17240e9872302be) (w 0x1acc45486450b7e 0x1c8c2a18001017e 0x33401c403d83a6 0x1a54108803d0216)) (q (w 0xe60d6872f0362 0xf61bb84810b31 0x19205fc3c11181 0xa1c000410b878e) (w 0x57e13f80008267 0x205cc0b90001 0x2b400040bb8176 0x2d605a8000815b))) (q (q (w 0x20d6c2530001 0x95400040c18182 0x78e13d80008363 0xb12108c23b0001) (w 0x614000423b848e 0x6260c48000830b 0x63a0c6c18d0001 0x944000418f848e)) (q (w 0x93e1608000848b 0x2128c2bf0001 0x240400042538eae 0x816102800084ab) (w 0x1732131c69b0001 0x1f4c000427b848e 0x9fe123899284fb 0x2142c8b50001))))) (q (q (q (q (w 0x2ad40004287905e 0xa5641280008517 0x69214cca910001 0x91c55441a5848e) (w 0xaae12383268537 0x215bc24713dd 0x25cc00042bf8c82 0x83610680008583)) (q (w 0x2054c0a90001 0x91c01042c587ea 0xb9e47080008043 0x2084c1090001) (w 0x28c00040a5814a 0x7ae12381ea8147 0x1e1a000ca3f0001 0x37c09f4247800a))) (q (q (w 0x46402b80a4827f 0x11042298014814b 0x6e00d81428233 0x199c0ba826d0fc1) (w 0xbae11689988287 0xbd612382b10f21 0x257a074c3c901d1 0xcc13e42f7903a)) (q (w 0x772019c35d06ce 0xbc4ec41dd8546 0x9f61ef8938805f 0x10e41ef81d70029) (w 0x2620ebc557088a 0x11e41c440998562 0xc5615389708547 0xaa415380f10f2d)))) (q (q (q (w 0x1c940bc830081e3 0x12f42b486248603 0xc043c1830f09e2 0xc3c01080f10a92) (w 0x863bb878309e2 0x224180c44710c9 0x26ec09986250633 0x26c41482ba8637)) (q (w 0xaee2a9856d0ade 0xc9e1168197103d 0x143c405829d12fd 0x163441b87a108ca) (w 0x27343a381508657 0x1d3c19581518a2e 0x154c38283c1064e 0x143c884e10b1a))) (q (q (w 0x1c94116831b0f1e 0x285c3bb4333883a 0x1e5c2c68333066b 0x70a19cc543066f) (w 0xcdc19c81c38172 0x1b04115810a866f 0x1c940ac868702a6 0x1e3c19b86df083a)) (q (w 0x2a643bb410b8636 0x16343f98a1709ba 0x8ac2ca860310f2 0x143c88197054e) (w 0x1b0414181330e9e 0x1c940ac868702a6 0x1e5c19b86df083a 0x42c3cb853b0216)))))) (q (q (q (q (q (w 0x54e382832a8217 0x1e3c19a82b907f1 0x143c881970636 0x8b42c6876f0e9e) (w 0x14c2115c41d0e4a 0x18bc1e0829d0452 0x1f1415e85ff066a 0x23c416689df0bee)) (q (w 0x1e44116822b0a2e 0x1c9418d878f000a 0x16343b7874f083a 0x143c884e10c4a) (w 0x1d3a114c41d0e4a 0x33407280e31336 0x1e443bb80a5016a 0x8a4099810b000a))) (q (q (w 0x29620e8725045a 0x94a05ac2290385 0x1b7c478897f05c6 0xccc28b85050b1a) (w 0x8a438289cd117e 0x8b4002879109c2 0x1e5c1e0841d0e4a 0x29418d878f016a)) (q (w 0x29618d878f085a 0x1e0a058c2290161 0x2c436080a50172 0x13c41b340a58452) (w 0x2402f830f0163 0xe2c22f40b5814e 0x38c27881ea81c7 0x29c1f080b5026e)))) (q (q (q (w 0xe3428a40e38012 0xc3c06e88030306 0x38a06ec0b50a72 0x2a06ec0dd0166) (w 0xe8c008400b8746 0x13d44018363071a 0x17c1f08539061e 0x4605a80a70012)) (q (w 0xd8c13d88810015 0xc3c06e84f10a72 0xf8400480b500be 0x2e05c8011014e) (w 0x45c0a4825f142d 0x5420984191146 0xe8c01d8037021e 0x2cc05b80a7018a))) (q (q (w 0x2e00589eb0716 0x15c00584f106c5 0xc3c05b80a7018a 0x29c06280570162) (w 0x1d3a005c0b7061e 0x312008c8f30226 0xa5201bc0c1015a 0xb3416d82ed054e)) (q (w 0xafa01dc6eb130a 0xb34309805782be 0x1c82058c6eb130a 0x2c438d82911546) (w 0x8ec13140b18da2 0x77c0f484510196 0x17ac4c2826f03ce 0x2d600282e10dd6))))) (q (q (q (q (w 0xf406ec1cb0391 0x38e1ef80050b1a 0x8f436840e59546 0x6d413681450e36) (w 0x26ec2c881710026 0x75c39781a308f2 0x42e07280390e4e 0xc8c02586d706a1)) (q (w 0x1a5433d87211456 0x56c0ae83b501d2 0x1ca425384a500e6 0x16440858725000a) (w 0x1acc24781a309ba 0xc8c2d3411381de 0x180c3eb84f10e42 0x1c9400287291456))) (q (q (w 0x4de33d84dd0216 0x68c0ad815d0d2a 0x51607786b3091e 0xf3409b813d0d29) (w 0x44c1ba81450956 0x68c2c880ef0d66 0xe9c41b4113891e 0x65425285f10a3a)) (q (w 0x44c0938593088e 0x1ca452987208227 0x42c39280d5000a 0x1cc07484a4826f) (w 0x1b4400281370b22 0x37c18a40738226 0x2b9438d40df85a6 0x2e40b086b301be)))) (q (q (q (w 0x42c39280730d2a 0x1ce50881130da2 0x4141813f0e35 0x4f64dd810b0e4a) (w 0x123c0d184f1026d 0x111c397813d0d2a 0x1ce08986d100e6 0x2d438d825d0075)) (q (w 0x42c3928039025e 0xe5201dc0730e4e 0xec36880b11012 0xbf4212810b0e4a) (w 0x1c9c01c858d0dd6 0x1fc38f403b80e6 0x163437582fd0f6a 0x1fe03987270072))) (q (q (w 0x56433d8a9514ed 0x1b4430282bd00fe 0x1c6c15380df05da 0xec34a82831026) (w 0x1c9429d87f309ba 0x2614166812f0216 0x1c9c01c88370a2e 0x1154050403b80e6)) (q (w 0x1c9c01c803b0d66 0x1b4201dc6eb00e6 0x114435981e701be 0xec085872508aa) (w 0x1fe06a832c80e7 0xc8c01d84650da2 0x2a8c39080050e52 0x79a058c10b0e4a)))))))) (q (q (q (q (q (q (w 0x163405880b51536 0x2d6085803b0aa6 0x2d605a876f0d29 0x190c23f80b30349) (w 0x79a089c58d000a 0x1cc36887e50a1a 0x71c08987270522 0x2a8c390803b0b1a)) (q (w 0x2d438d810b0e4a 0x11fc1d7872680e7 0x1cc34a80db0162 0x2a8c39080b50e36) (w 0x42c39280050e52 0x1a52039c03b08ca 0x8f438d8a3100fe 0x285c36887210646))) (q (q (w 0x1c94002872908fe 0x1cbc01d84650216 0x164403980390e4e 0xee03980390e4e) (w 0xec149407383c2 0x1204286851c80ff 0x2842f587e5090a 0x2c601d86eb0072)) (q (w 0xec375863f0bd5 0x1c9c01d872304f2 0xec0d440b18162 0x18d40bb833e816b) (w 0x12943328ace8217 0x1cba089c535080a 0xa8c28e413780e6 0x142c880fd0272)))) (q (q (q (w 0x141bb810a8273 0x1c8c09c81d28217 0x93413c41398076 0x1c8c209807f08ee) (w 0x1c203fc0b10076 0x59c55d8237115a 0x45413682e50206 0x5c1d8821d07ce)) (q (w 0x93400982390396 0x1524039872f0896 0x1284251810b0a9a 0xec39181d3000a) (w 0x5e058807f0272 0x5c058844f026d 0x149c32e8898802f 0x20dc56985050a2e))) (q (q (w 0x12141e0800512fe 0x110c22b824f0a3a 0x1c9c39080b1084a 0x264392872f002e) (w 0x1c601d872300e6 0xfc24481690425 0x32c08889a104a2 0x22a41b783970716)) (q (w 0x226407e864508b6 0xec0fc867b000a 0x16340e38695084a 0x5c39080b10e4e) (w 0x1cc04c87250e5e 0x2d4038803b0e46 0x5c5518038802f 0x1cc1d0872e8073))))) (q (q (q (q (w 0x5e00b80390e4e 0x3f44d089e70141 0x93201cc0050b1a 0x1bec3ba403b8876) (w 0x136413f857080e3 0xb6454140738aa6 0xa1400b407f8f42 0x9b43e884068163)) (q (w 0x12ec2c889bb08f2 0x91a05ac0051376 0x11433740fd8a8a 0x119421280a0808b) (w 0xf0428b84c5139a 0x210427887770656 0x143c884e10e0a 0x54a081c017045a))) (q (q (w 0x138401083c102a2 0x5c11680050f22 0x40c0af858d0aa6 0x130454485c28043) (w 0x13c46382cb0222 0x8209bc22d09c2 0x86081815f0a8a 0x843c784470111)) (q (w 0xb02081c5450f06 0x40c010878f0b26 0x4412083348043 0x163454282cd045a) (w 0x7c0028791032e 0x1a8c010874f0112 0x15141458017014a 0x1c1404484470f06)))) (q (q (q (w 0x9ac4c4401f8b1a 0x2261e0804f142a 0x7342a584f10eee 0x8b427080a50d46) (w 0x143c881970b1a 0x1e3c010874f002e 0x8b40444103803e 0xc2c12284bc8113)) (q (w 0x2bc00a80670a1a 0x13c42a58a85130a 0x94c53c41398b1a 0x163409c82e310ea) (w 0x1b7c00889a28273 0x40c04487770272 0x1d3c0cb801f0f1e 0x5c270822d0042))) (q (q (w 0x1a8c00287910e0a 0x2a6c11d401f814a 0x77c0f48067002a 0x9bc5428985015e) (w 0x862c68553000a 0x2262c68181003d 0x8ec53f85050575 0x1c14448878f0782)) (q (w 0x1e44044877709be 0x161428b81e903be 0x1194002826f0aa6 0x1634542898500ce) (w 0x31401881ce8207 0xa044848105013a 0x26c3a787e50052 0x40c36f823b05a6)))))) (q (q (q (q (w 0x7a410a821b00ce 0x2a142c2898503be 0x1438282cd04de 0x16342a9801f014a) (w 0xa40b280668053 0x1d3c05286a30022 0x11ec449878e80cf 0x2243bb846500ce)) (q (w 0x4413085f9100e 0x1d3c05286a30052 0x2264180878e80cf 0x201c03380a1084a) (w 0x1d3c00882610bf2 0xa404487770e0a 0x7c53980a50d46 0x1f8c00d40678b1a))) (q (q (w 0x3c42fd87831262 0x22640638645053e 0x7cc21283190f1e 0xb8c43a874f0406) (w 0x1e4c033810305c2 0x143c887050ec6 0x16342a980a50d46 0xa1c01480890eee)) (q (w 0x5a00dc01f0b1a 0xff400b401f830a 0x19e0cb88a68053 0x22600280e70c51) (w 0x5204ec1d5002d 0xb1a063c481090a 0x16440df40e788aa 0x40e2438a4281e3)))) (q (q (q (w 0xa2a082c15503dd 0x58c0bf41398b1e 0x4fe02b8294827b 0xaea092c4830249) (w 0xa2400b41458012 0x54611a80168293 0x5a0a9c4f3002d 0xa0400b415b89ee)) (q (w 0x596119801682c3 0x5a029c053002d 0x78c00b405980b2 0x5de0c3801682cf) (w 0x5a030c061002d 0x25c00b417f834e 0x5e0e88016812f 0x63a0c0c1b70365))) (q (q (w 0x6dc0e64183836e 0x12e41008182830b 0x5242a74183896a 0x63e04b854e830f) (w 0x1e7a0cac17f0189 0x1bfc00e41a3800a 0x13c191862b10f2 0x22a00ec7d70a16)) (q (w 0x1a7a016c08f005a 0xaa43c0408b918a 0x9dc2bf854c811f 0x270c14184091492) (w 0x118c0d3c00501e6 0x353 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100747828),(1,465560778405296640293640415946263891214352),(2,231),(3,118211795673247),(4,163),(5,14295834777),(7,9445746396066267529375),(8,963870386418819095),(9,1049462422665494718),(10,14631420108),(11,8560118009300832780328),(12,1261048031529345031),(13,16980295766),(14,69952732903821922914033695318264324121),(15,11073388584),(16,139100972900405),(17,1261038134314082312),(19,1044959372592611492),(20,1507368),(21,633901471665158410865387143324),(22,7674638256168252833927),(23,968391031161692295),(24,855785096552194183),(25,70125556787483128968265780),(27,14295285812),(28,76472823231887646183932060),(29,139103322218702),(30,126458535796936),(32,29059702844),(33,14647043593583743614985),(34,2213848002167801323525),(40,7140200494150643926110192521371677),(41,79723788034088),(42,574471886228703599404045074567),(43,139100503162932),(44,110510113611816),(45,7674552683927042113669),(47,7785431311701242953865),(48,110510113595432),(49,116558836178974),(50,563003285104361501),(51,2109625638609076444636702149255176),(56,524947026748403106550892535833),(57,77380587543786437540544565),(62,6862963503626974257287),(63,9445872490256750968994),(66,53199193144132843315757192),(68,118210923012243),(69,7379409281793667956759),(71,1135017062092480565),(73,46246024723173342032855081),(74,1491011),(75,12415565864),(76,8322211925),(77,139103053660317),(78,8560118003803140194344),(79,30239120105494),(80,139103120883874),(81,1135024213079326772),(82,14362550358),(84,10537189428),(86,14295392308),(87,140752186753183),(88,103366374359080),(90,123709488095415),(92,14295441460),(93,10537181236),(95,13023869743731403440196),(96,14295277620),(97,29319661219451688064376857),(98,9798992004),(99,14967038156),(100,61146678563865985976694842920517632044),(101,16980222140),(110,9445872496306212741330),(111,391843407708020765),(112,138552828133500),(113,139102651064520),(114,16980304085),(115,1139532215585316948),(116,123709689569481),(119,123709353615517),(120,1843419),(123,122060220391571),(126,14227914805),(127,14295474310),(128,14698602646),(129,118211392823431),(130,7564070381167729320071),(132,138546787024920),(133,123709756727496),(135,139103053717710),(137,5192918373956085552022920720212168),(140,121510330744989),(141,3800421132487614603286),(146,8486488666689131241629),(147,16913277052),(148,126458065297510),(149,8276203673190378826876190141726749),(150,1843401),(153,12416393268),(154,8560212598639050236040),(155,463924092832391193),(156,1139534411655798836),(157,1139528917520589001),(158,1153045214430208145),(159,1139532763998994484),(160,123709756711113),(161,76473044606327328842653879),(162,1153060608666755229),(164,12416393256),(166,67102393593621030745907342),(168,97318390079528),(169,1908776),(173,15638011944),(175,12416639028),(176,12416639016),(178,97318524297256),(179,101717106917416),(181,175930249388061),(182,436899744141484049),(183,138552693669942),(184,123709488275606),(185,2072681),(186,1139537164663185614),(187,11074052136),(191,100616522227752),(192,1035923583015108649),(193,8560307171478016008233),(194,833265996822650921),(195,15570509864),(196,11611185204),(198,11074052148),(199,15569682472),(202,824250550828695592),(204,1076483470271250573),(205,116560514154520),(206,1333122118241820708),(207,9298167940976609992911),(208,123709890871453),(209,876646),(210,77379738808890569310568501),(211,7933045820879975932057),(212,7933045817580299952278),(213,16912220213),(214,12685090868),(215,16912449632),(216,12416491572),(222,4058770142154488938537),(224,16913276981),(226,29059375129),(236,9297983259302731743356),(237,9961593105315117785094),(238,1842040974185308206),(242,1135034664614502596),(246,1139528367697264668),(248,102266259734690),(250,175942530408493),(251,68723436609558),(253,105016045478050),(254,7637807818416556523665),(255,968387732828315801),(258,104465886666804),(260,7140101464690230811781161137020953),(261,13504412838869617721399),(262,15100993588),(263,14295474228),(264,12282388532),(271,16040902799),(274,123159530176599),(275,123159665344608),(279,532378596029967657690982588441),(284,139104194666711),(287,32989040074777),(291,14227914836),(295,139100905775156),(298,1022420481855488052),(299,563009333223718953),(301,16913170485),(306,64987510905224968611897369),(307,968375087236694163),(308,563009333223563293),(312,1387137825308483613),(318,118211795869897),(328,436896997510144031),(331,563003284634542109),(332,1044959371853865012),(333,860291444220592181),(336,563009333559107613),(337,1153045214095073440),(338,391846156621307929),(341,9334737104521325355032),(344,16979255381),(346,999917329071751300),(347,633901772974222061043530793013),(350,3481969),(354,15503646772),(356,116561654906933),(357,328789163828887577),(362,3837283095438648614920),(363,549700692145365843257385468049),(366,138549068734494),(371,15570755636),(372,3209981195945246973981),(373,463904850170945558),(375,116560514719828),(378,1139537163924963430),(379,1445685719506083865),(381,6490633536406168440485859173646340),(382,1153060607727730850),(383,1540284404982276118),(387,8302039254097997709509),(390,923348437818286213),(392,138003609215111),(394,279253417023741974),(399,436896997912944662),(402,463924093772226582),(403,56628540153887),(404,37782953658532082238308398),(407,4612014803742120681494),(416,1035945575865442438),(423,1153058959601156305),(432,495449290224156713),(440,3800466176181677580310),(445,2515281262251981731508037960089628),(460,118211795869846),(464,16980385993),(466,9445732859425305387158),(471,3800466180030908145686),(472,131406069620886),(475,12349046880),(476,33551491928950896100589612),(477,1585320400316342301),(478,120410818732189),(493,999920077985456290),(508,13577299087540454031401),(520,1010196854899879905402200621122),(556,1135008819244761112),(566,40136201281561),(600,9445872504553221038268),(609,8485984216246966100016),(612,1135030266232430748),(614,89464347903039054343880729),(616,138552693194805),(617,1139528367697477686),(621,9335052418626105188514),(638,1661884893657489481),(639,15089828501747556081668),(643,436899746758729750),(650,138554371571884),(658,131407076245678),(661,15680227917992737505328),(663,193528878342217),(667,1130507972356915350),(669,2072760),(683,120960709206217),(685,31435871731111196889497625),(700,29319919473868719998050326),(717,1787965337157812228),(718,123159530176565),(722,15570755737),(723,12101532526851584630801),(725,8301967182756440096913),(726,1445714860993806384),(731,140751918473423),(733,3514641),(738,3514649),(740,3416349),(741,3547421),(743,1657385142991847465),(745,1139528367697231896),(747,3209981193195327004680),(750,3481897),(754,14499618272979467206722),(755,2150116177182228783602249391816713),(760,1153060607123661005),(761,3547445),(766,11843278096073809510408),(772,3547457),(783,11474343214599618478088),(786,138552827101237),(793,138551887462453),(801,139103322153148),(804,3481959),(805,29058629673),(806,900803498021822473),(807,37480722203628425615786028),(808,1153060608465920213),(810,1044959371854119045),(815,1013419877589385268),(820,3579082721600297181206),(833,900799093062967305),(861,138548934582325),(870,8560307176430450016392),(889,123705259261976),(890,3800466180030908203081),(893,3800421132487614603289),(897,51682885181462),(899,139103321907353),(903,123323420585954960468361245),(905,123710025072775),(932,9445872498503289585822),(946,900819991636017215),(947,139104060448988),(953,13490380953),(965,436900847075950640),(976,9445872507299181199522),(982,12101501001654193168401),(985,1153045214430617760),(988,31133418915280303409061913),(991,3383639),(992,140754468454511),(993,463918595274367001),(994,3383607),(995,154485544902678),(996,34088551653398),(998,16912310325),(999,153937466810393),(1003,3449161),(1006,118211594150041),(1007,824256599485046934),(1010,16980476124),(1013,16980443361),(1015,16980345020),(1017,2072808),(1021,828762947891486870),(1022,828762948696793238),(1023,436899747094724676),(1024,128103305773080),(1027,3514721),(1028,2892097),(1029,436900845800882217),(1030,1914090322020597808),(1034,140754468831420),(1036,118210990170247),(1049,62569327476838052316414088),(1050,21476401200),(1051,16980492510),(1054,3416373),(1056,16980443320),(1058,3383655),(1059,1612420065218322502),(1060,1153045213624918169),(1063,391847256468676633),(1064,116560446799925),(1065,32988570263574),(1066,21475328041),(1068,954864831465685016),(1070,138548666081304),(1081,122060220457095),(1082,105014904504479),(1084,3449129),(1085,227052842434582),(1086,138548666343448),(1087,31435023117833409453539336),(1089,436896997979709465),(1092,75566350228087963141791897),(1100,193520556802121),(1101,138550679355445),(1103,140754468700333),(1105,1646776),(1106,3514697),(1108,3547417),(1111,8191196629828961018006),(1117,999917328669024391),(1118,1044949476249731207),(1119,3984965147614998298672),(1121,495455339551440937),(1125,140754267390158),(1126,18858098736),(1137,47833453879321),(1139,3449113),(1140,2629913),(1143,1396163716931960863),(1144,140754468847806),(1149,122060220833942),(1150,2693494877130267500566),(1153,12101532526851450347528),(1163,1135017067729715261),(1164,1139538262496116808),(1165,140754468716734),(1167,138004548583588),(1169,1657456061760471088),(1172,15053020599039849799746),(1174,202317321011248),(1175,51682885427225),(1177,13208337187766832390185),(1182,122060220809239),(1186,1153060607727427743),(1187,138553900974165),(1188,153934379556869),(1189,1135029716073283614),(1190,1135012121739755550),(1199,1396146123605008409),(1203,3837202016899514548232),(1204,3579091732649990234137),(1208,34088887443478),(1211,1004420928631373854),(1212,1004420927825969182),(1215,16980476092),(1217,31433842382079911780335624),(1218,16980361406),(1220,257520848090832956003411238920),(1230,138552693473310),(1234,119687567288493311217205314),(1235,53198639737299335484866695),(1241,1076486768202145926),(1244,16980385976),(1245,1843384),(1250,1589827299619561545),(1254,4058752123909836505136),(1255,272377942061635888737635606566),(1260,118211795796118),(1263,1396172513494884393),(1268,120960709206212),(1270,227054990180374),(1272,968391031162069127),(1273,563003285842878486),(1287,1860034478551121945),(1289,175925551767583),(1291,2097353),(1297,118211795476633),(1300,170978219360297),(1301,175930249289745),(1302,170437120548902),(1303,1900769),(1304,17181368473),(1307,1153045213624918161),(1314,3837359667077876072456),(1315,122060220833927),(1317,139094059835417),(1321,463918595274121238),(1323,138553498271829),(1330,1139534415614607388),(1335,60150848751903525773131908),(1336,40136201150481),(1342,77380587633854580723564701),(1343,4058770142156972343376),(1344,128105319039030),(1346,140754468593854),(1347,139104194519199),(1357,1153060609606656157),(1358,1004414880512729160),(1361,2072777),(1369,3800466176181677662233),(1372,711652309847171095),(1378,31435871731111196889522201),(1384,126457259827241),(1386,1153045213625311392),(1387,193520556679197),(1388,77380587507724103134396444),(1395,116560581591124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2607958 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb7c2bf88730301 0x169413a827302a6 0x1407982831462 0x6d60a981868367) (w 0x3b446583b10b05 0x25c01441b78912 0xb4c51488ee837f 0x28a44ef41c3832e)) (q (w 0xba43708021059a 0x1e64153822d0f1e 0xf7c06e41c7800a 0x726422893281bb) (w 0x1e72017c331005d 0x63a0e5c5431546 0x54c2d2418f82b6 0x29bc4f880c4839b))) (q (q (w 0x7460ad854e839f 0x14e40c141d382c2 0x9cc10b81808307 0x3e612180f904ce) (w 0x1ff43fd82430329 0x48c03e80c4832b 0x1f60a5814f0242 0x1b0a091c543076d)) (q (w 0x150c3ce80b3038e 0x8940da83f30172 0x89409180b88297 0x48e0a587510506) (w 0x269a0a5c1531081 0x14e0a8806d00a6 0x55405582d7018a 0x5460b0814a8157)))) (q (q (q (w 0x13c4187818307e1 0x71e0ef85248307 0x247a01dc03b05f9 0x62e288818b062e) (w 0x7563d186fb0eb1 0x3e007847d0029 0x1e3a0ebc47b0029 0x26cc20241238246)) (q (w 0x161c2c485350622 0x1bc03b801483bf 0x52016c02d011a 0x52037c3d3079a) (w 0x1de0ff80ed0202 0x1b2a080c1230d49 0x163c01d41238a86 0x1e40c0403b88f2))) (q (q (w 0x102c18e81c880f3 0x6020f0c0cd0393 0xa8c0ba41818432 0x14343b341758b1e) (w 0x9e12a802683c7 0xee11c83b10075 0x4843ef8079028d 0xd0418680c50486)) (q (w 0x4940fe8015020a 0x541a0830c80f3 0x31402e806b1066 0x49403c80fb01ea) (w 0x14dc01a818080bb 0xd6075814f1112 0x136a03cc94d0eb1 0x3ae004813b018e))))) (q (q (q (q (w 0x153205bc0b70189 0x21d403e40fb8292 0x1ae004806b00da 0x7d2036c15b030d) (w 0x23c203ec6090be6 0x125c28b86450082 0x16343ba83c114fe 0x1040ad85488083)) (q (w 0x16342828465053a 0x243f280a10fde 0x31a020c4250a8a 0xe4c3f241059536) (w 0x241ed89e9018e 0xf0405f84968243 0x19140e289d8817f 0xf0405f8497063a))) (q (q (w 0x10940908040817f 0x1a9c26f869e8083 0x1060b980408243 0x31c03985130535) (w 0x1f9405087ef0b1a 0x31a092c009000a 0x6d4355413b8612 0x1e043d184df017e)) (q (w 0x1194181813b0a86 0x1421283db13d2 0x54c2a540bf8012 0x150c05f84d08277) (w 0x74c3ac40418082 0x1b1405986a6817f 0x173c28c864e828f 0x20f415e82710a62)))) (q (q (q (w 0xf0442a86010c0a 0x53e27182a7045a 0x25a435380b30249 0xf0400283db08ca) (w 0x163408241738012 0x41600485530142 0x10943bd817301f9 0x142a187a30082)) (q (w 0x5cc2ab80fc82e7 0x155c3c040fd884a 0x1e3405986ab026e 0x1e020b9c425020a) (w 0x10c4214814f061e 0x1dc43c686cb13d2 0x5cc0928173084a 0x3f42a18041084a))) (q (q (w 0x6cc29e81a88083 0x10207ec77301e6 0x54c3f540418a8a 0x4162128104829f) (w 0x3a42db81131195 0x16440788479094a 0x10408281aa8227 0x1400680f8820b)) (q (w 0x54c0bb8654801b 0x44e002811281f3 0x10942a18125035d 0xc1a020c1050082) (w 0x212082c9e908ee 0x1434063408582ca 0x49600487e50142 0x64067804705f5)))))) (q (q (q (q (q (w 0xf04283807d0222 0x226432288a90c12 0xa3404885e68033 0xbcc2838111040e) (w 0xa9c17681f50262 0x24600481f080fb 0x4e20b9c0090f41 0x2409f41398012)) (q (w 0x5de0048a7c827f 0xad202bc00900ad 0x2443a41818012 0x17e004805e830f) (w 0xca0d4c00903f5 0x2405040338012 0xe600480388143 0x2aa03fc00900fd))) (q (q (w 0x240e740ab8012 0x26004803a8367 0xee2f985cb00f9 0x61a03ec1370f0d) (w 0x151403e41c58a1e 0x20d4478407d800a 0x273432285170c12 0x150c3d141cf8932)) (q (w 0x15220f4c00503cf 0x7be2c681eb82a6 0x1f3404a80191135 0x7bc020802902c2) (w 0x640f7885c8033 0x7c61ef82648033 0x1f206ec58d01b9 0x1456883c1045e)))) (q (q (q (w 0x1f4071885c80fb 0x163411681ce83e7 0x21f41e0800515a2 0x6403e81f30d42) (w 0x58401440198082 0xf406e82c88053 0x643198019000a 0x54c3f5859c8033)) (q (w 0x640d5801901c6 0x414222801480fb 0x15143c340e388ee 0xf406e859c820b) (w 0x6600c81ab000a 0x77c2a680b50309 0x6400284790b22 0xe640d3401980fa))) (q (q (w 0x1d3203ec3df01e6 0x6d400c40b585de 0x69e2a280b481e7 0x1422d81a50195) (w 0x14ac2fb40cb8b1a 0x1e6434489df078a 0x16c4bf850506c2 0x31428b821f051e)) (q (w 0x22ec41b8749059a 0x26c0638a850b6e 0x49406e80cb1536 0x2242a9858d036e) (w 0x8b4002803d15a2 0xc9c16e403d84b2 0x1e8a02dc1e91446 0x9240ce409b8252))))) (q (q (q (q (w 0x7242ff85d910aa 0x267456880ed0912 0xf402d809b064e 0xf040e7403d800a) (w 0x14ec2c682830ea2 0x69c03e889a80b7 0x2b44116803d00b6 0x454004403d800a)) (q (w 0x16442a681c102ea 0x640208005007a 0x1634047400981e6 0x14d42ff81b710aa) (w 0x25e407687dd0392 0x1dec56883270db6 0x2407e874b000a 0x1452004c01901e6))) (q (q (w 0xb341c6858b038e 0xc5425e83670a66 0x334012806101f2 0x8fc4a588fb0302) (w 0x1aec18780050d96 0x1fcc13e85570232 0x1fcc42e854302b6 0x1fcc12d401982b6)) (q (w 0x66004801902b6 0x150c0ad87f3017d 0x22f200cc0090032 0x13c408c80ff033e) (w 0xee2012c557061e 0x14142988529077e 0x13840bc817b097a 0x16e0c2853a807b)))) (q (q (q (w 0x92c08e811f0079 0x172441e82bd0262 0x215411686010c0a 0x1e8c3b886cb0dce) (w 0x1c2a186bb000a 0x13c4247830f004a 0x163412d8a170b1a 0x1e4518a17030a)) (q (w 0x1672012c05b0355 0x14075853b0286 0x1c0d58007004a 0x1e00480410032) (w 0xf9c02f830b0d99 0x663ee80770a72 0x64005832700c5 0x1dcc278810510a2))) (q (q (w 0x1c002806d0016 0x271438740078012 0x11c02184ff134a 0x294c21880d105aa) (w 0xbca004c3230782 0x29c05b40198b5a 0x5ec0ce820a804b 0xeec2f2864f0ca6)) (q (w 0x21e415e880707f2 0x181c03280190f8a 0x13942ff86030c0a 0xa9c1e08855045a) (w 0x202a01ec46708d2 0xc8c033404188ca 0x187c4ef404389c6 0x1824454803a808f))))))) (q (q (q (q (q (q (w 0x2600484990c8a 0x11b40a8403b89be 0x84371405b854e 0x36c3e480df059a) (w 0x18600282ab00bf 0x8c43df87d70005 0x273431c863d045a 0x145c21288e30932)) (q (w 0xc8c1e088370142 0x119437a400389be 0xe1e080610006 0x1d5434c803b0ea5) (w 0x25400283c10006 0x43a001c0070036 0xee1708073150a 0xbd415588830dc6))) (q (q (w 0x1634003801b000a 0xfc046867880c3 0x273452282230462 0xecc2128169074e) (w 0x2844a288cb0a2e 0x1634232846b106e 0x137c37a83c10aa6 0x6c1e080610646)) (q (w 0x1ca001c003000e 0x282030c48b021e 0x27b423286390a5e 0x182031c323075e) (w 0x1adc3568ad905c2 0x163403180db01aa 0x14362868d03da 0xe00180070036)))) (q (q (q (w 0x119423589450db5 0x1c0c01d808a80c3 0x1dd4525874b00c2 0x163400280030d3e) (w 0xe003801b0562 0xb3428b836101f5 0xee2c68985106e 0xec232880b01f5)) (q (w 0xee001858d054e 0x227c28b8a87021d 0x8b40cb8187139e 0xa440a486ad0042) (w 0x1b1435b854d0646 0xc518803b03da 0x14003801b0b1a 0x843e28a2c8077))) (q (q (w 0x215436d81970bfe 0x14ec15380df0292 0xec3a5877b0d7a 0x163400280031462) (w 0x1e62001c0070036 0x1d4201dc0050f86 0x1de4361803b00b6 0x1c00d80030202)) (q (w 0xee00386248007 0x140f387c310b9 0x202c261803c80b7 0x137c15381b5045a) (w 0x254002805b03d2 0xc44d80030076 0x1dc43d28008807b 0x21742a184df0782))))) (q (q (q (q (w 0x26001803b03d2 0x19142d2864b02a5 0x1e8c15984330932 0x1a2a02dc3c1000a) (w 0x1f5c01a87ad02b2 0x11ac30180790dce 0x734405885508ca 0x16c1538323000a)) (q (w 0x96400480030076 0xc0918543007a 0x2400186328013 0x2400181aa8013) (w 0x1c00d86248007 0xd60be80448013 0x19144c287cd00a1 0x171445482cd0c0e))) (q (q (w 0x119415387cf109e 0x56a01dc46908ce 0x16342a4853b030a 0x24ba022c759007b) (w 0x41c04a80450076 0x1fcc22c81d08077 0x2c355404582b6 0x1c55180e100a3)) (q (w 0xee00480030076 0x34427f859b0255 0x1daa02dcad701b2 0x24b402d82f9098e) (w 0x92c08881b90376 0x20f447382bd100e 0x180c3028607108a 0x215442985ff0c02)))) (q (q (q (w 0x141538035045a 0x28c4400403583a6 0x66c028858d0fe6 0xec04c80350686) (w 0x262a180090006 0xd6083803d0245 0x82201dcaa30d95 0x180c30388e7100e)) (q (w 0xaa40e9803d90aa 0x1b1c35c80350076 0x26400586be806b 0x150c34680070d82) (w 0x1c3608003006a 0xe00181cb0012 0x1a8a004c06f146d 0x6c0d54035814a))) (q (q (w 0x8201dc48f000e 0x17c3a94051859a 0x17c4007405b800a 0x57422384a7095a) (w 0x36c008867f09a6 0x1c1538a5314e2 0xb34039400f8b26 0x1dd406d8315088e)) (q (w 0x164c02d800f0e96 0xec24781af0132 0x3e2a180050006 0x1fa02dc1611371) (w 0x17e32882b7113e 0x11b448c8775088e 0x6bc04c859300b6 0xec08382a7091e)))))) (q (q (q (q (q (w 0x3e001800f0a86 0x106c2b685050031 0x1ecc1da85f1002a 0x61408b84ad094e) (w 0x164c15384471372 0xd3c41b403b845a 0x1b742a9847f1092 0xec26985d301be)) (q (w 0x2642c9814f15a2 0xd42478005035e 0x3c0018543000e 0x111c02f85488077) (w 0x2642c987070336 0x1c01a848f035e 0x3c001803b0a86 0x123c1d081ae801f))) (q (q (w 0x3e2a1800f0006 0xee24781ef035d 0xa7400e860310a9 0x164c35c87eb0962) (w 0x1b1435e84e1045a 0x17c4389405b800a 0x45c01284ad094e 0x16a012c9b90b26)) (q (w 0xec012868d142e 0x2640f6859314ca 0x1c360848f035e 0xe2a1800f0006) (w 0x1d4a007c01b0f2d 0x840b086e3054a 0x145c53f84dd1082 0x182417682cd11e2)))) (q (q (q (w 0x119428284970c8a 0x1fbc05087e5053a 0x6e00283c10b1a 0x1dec012c15b0fe5) (w 0x14ea00dc0050036 0x6c353803b8292 0x143cc87a308aa 0xb8c3e08a7e8037)) (q (w 0x5dc23285050022 0x163405087e500c6 0x6c26f83c10aa6 0x1c007800308aa) (w 0x25c402886da8023 0x1fbc06d829d047e 0xc22a80110e96 0x460a88007001e))) (q (q (w 0x61c324884711e1 0xa941fd86e10c5a 0x1d4414e846501b6 0x16343f780a1113e) (w 0x1de40a8832309be 0xc00d84550022 0x882008c007001e 0x594042802d0332)) (q (w 0x5540c3814d0122 0x3fc0aa805300ea 0xfc02583bd0d16 0x21fc373819108ca) (w 0x36c148855b075e 0xf0426f83230eb2 0x1c007801b0f02 0xb600881af0006))))) (q (q (q (q (w 0x1a2c05e81d90155 0x21fc37384650096 0x137c1918371075e 0xc003800f0036) (w 0x440d787810782 0x2f40ca404b805a 0x12c06680d50dce 0x1c007802d02c2)) (q (w 0x792008c0110006 0xc3c1b383f10a72 0xb60ad80ff00b2 0x3fc28383b51179) (w 0xb4212804b861e 0x940d7875901b6 0x3c008815b03a6 0x282008c003000e))) (q (q (w 0xec34f402588aa 0x1194012402d8022 0x941e086f4804b 0x94022802c804b) (w 0x404001800f0036 0x1aaa00dc0070022 0x4400d80258166 0xa7402040118006)) (q (w 0x60a00dc7ef0142 0x6c3bd802d817a 0xbfa00dc455000a 0x642ff837b0f7e) (w 0x119428288550f16 0x1fbc05087e5053a 0x8b404c877d0eb6 0x11540978325005a)))) (q (q (q (w 0xee00d8ab309c2 0xa7428285170379 0x1fbc3f282e111e2 0x8b4045874b0b1a) (w 0x2acc01d80db005a 0xc22a801b09c2 0x41c0088007001e 0x2acc01687808037)) (q (w 0x12a01dc0050f46 0x55402e404189e2 0x1400386e700f2 0x102022c7590006) (w 0x1e04001803b084a 0x3c00287a31566 0x10940b6403b800e 0x354022868b005a))) (q (q (w 0x2acc3c0803b01b6 0xc002801b0f46 0x6e0088007001e 0x14140b986571245) (w 0x16343f2889f13da 0x138419186fb0ea2 0x1de201dc0050f32 0x8b401d8041805a)) (q (w 0x6bc22a8007001e 0x23c428b88c28077 0x16343f282e10a0a 0x115400287990646) (w 0x1d443708041035e 0x115401d80db01aa 0x3c001801b035e 0x51a00dc011000e)))))))) (q (q (q (q (q (q (q (w 0xee001812f000a 0x115401680b30d3d 0xb6008801b0006 0x119428284fd0a61) (w 0xb41e080a10fca 0xc22a803b09c2 0x404008822d001e 0x6c01280070036)) (q (w 0x14436e40118006 0x1fbc14e823f109e 0x2a1416687c88037 0xc2c6801b01ce) (w 0x1c00780990f1a 0x1403182f48037 0x940e98774804b 0x2643c6801b09a6))) (q (q (w 0x134a00dc007001e 0x1e3400d80db0052 0x3c04c80110f0a 0x13c4420401b800e) (w 0x960838259030a 0x5cc30285171019 0xa74161850510aa 0x163411687ef0fca)) (q (w 0xb0c287897e8053 0x134c01480e700fe 0x1384001858d004a 0x1e1400d8ab30eea) (w 0x443c6800505ea 0x6e003800f0132 0x1c007809915cd 0x2643c685d30292)))) (q (q (q (w 0x82012c007001e 0x1b742c68145038a 0x174c05a8025064e 0x443c682f50036) (w 0x3c04c8003000a 0x78c0eb4007800e 0xc22780f10142 0x1252001c007024e)) (q (w 0x2b540d040079012 0x460b1813d00de 0x5ba001c5430005 0x10bc208401b89a6) (w 0x9600180b88043 0x762014c1330a75 0xc10887fd0182 0xee00180ac805b))) (q (q (w 0x6fa020c003041d 0xbc1b140458006 0xc3c01b833109e2 0x7c4355402f8006) (w 0x1e0427181af004a 0x11400287a3005e 0x3600681b2806f 0x12e48d81c51029)) (q (w 0x15201bc0e5006d 0xc7410780a30992 0x1d6429c8ac507e2 0x13c401982e703ca) (w 0x1aac0938781061e 0x138401b800f004a 0xc02280050f46 0x57c01686e680a3))))) (q (q (q (q (w 0x3c02881d50f72 0x6bc01286ab006e 0xc02280050f46 0x14604b814a805b) (w 0xc4dc81ad0c85 0x16640087f280a7 0x10942c2889f030d 0x273c34781cf0a2e)) (q (w 0x16419183c10522 0x1a640cb84e1045a 0x4042c6855300ae 0x1401286a703de) (w 0xb40298037001e 0x14343f240598006 0x26145428a9d021e 0x96417582cd0eca))) (q (q (w 0x7bc06d8aa30b1a 0x2a8c02b874a80b7 0x2a8c3bd405d8006 0x16e002805d00b6) (w 0x16402d813703dd 0x17601b800f005a 0x1d4437d80970275 0x14c02e858d00ae)) (q (w 0x3c016805900b6 0x4fa02ec003006e 0x1b8c232898505b6 0x36c0f580c30af2) (w 0x163402b83c10ea6 0x16402d805d0f32 0x14007802d00a6 0x17f2016c003006e)))) (q (q (q (w 0x8b42728a2b009a 0x14e00180c0806f 0x5c04e81a90061 0x5e001817f02ce) (w 0xbc018c0b90d3d 0x1c42a40598006 0x604157843308ca 0x1a941e080410d1a)) (q (w 0x114029802d004a 0xb4c175400780b2 0x3dc34c86a70d1e 0x33452380c50112) (w 0x1c085817101c6 0xd4029802f008a 0x34c1754007800a 0x60202cc7650db6))) (q (q (w 0xb2a02dc0590912 0x65c02d805d845a 0x1dec132879880b7 0x9943a8405f95a2) (w 0xf7c02f805b0e96 0x60202dc00515a2 0x14c02d810b01c6 0x9a2017c02f008a)) (q (w 0x1b04029c4bd0a0a 0xfc410781b1084a 0x228c01981e50a72 0xb42af830f09e2) (w 0x4dc3bb405b8006 0x16e002879100b6 0x5ac36f80ef0d81 0x17743e2860512be)))))) (q (q (q (q (q (w 0x4b43bb84cd0bb2 0x8b4270805b0f1e 0x1d3c0168045032e 0x14003802f0f22) (w 0xcc0a080e8800f 0xbe001830f09e2 0x6c421280530d19 0x79429c83f1041e)) (q (w 0xc3c27888a30066 0xc016855f0016 0xc600180308017 0x94029c2970d19) (w 0xb400580310082 0x197c379400b808a 0xc00040318006 0x193416989668003))) (q (q (w 0x2b4407780110d1e 0x16441168005005e 0x24347405b81e2 0xabc01b81c30cee) (w 0x1644078805b0d1a 0x40401780310002 0xfcc01681970016 0x1a9a004c045000e)) (q (w 0xc00280090172 0xfc421285068013 0xcc1da81e50a72 0xb42af830f09e2) (w 0xab4064400b8006 0x18e432b88550926 0x8b40cb8a0f0bfe 0xc9417582d10652)))) (q (q (q (w 0x77400c403781b6 0x24a200cc4910042 0x6412b88bf03ba 0xb44010c329006e) (w 0x1df4116832505d6 0x27cc0fb800b15a2 0x36c0028095005a 0x1c02280090df6)) (q (w 0x132418e8054806f 0xfc4562820f018a 0x79429c84e10182 0x13c4019802f015a) (w 0xc016855f061e 0x16e077805880ab 0x1af40b5887b0bfd 0xdc02a877900b6))) (q (q (w 0x2437d80db005a 0xde0228197000e 0x26242b081930031 0xf0447e831f1306) (w 0x2b443bd804f0cd2 0x2406d80950016 0x11411681a3000e 0x2e0168005006e)) (q (w 0x175c36280ef0dc5 0xbc3bd804f065e 0x2406d800b0f32 0xdc022822d000e) (w 0x1a62004c02d000a 0x2e00180090172 0x19400cc20f0d6d 0x2a041878033076a))))) (q (q (q (q (w 0x24116802d0e96 0x11409b8003008a 0x2400580050ea6 0x180c0b580188067) (w 0x1d44017874b003a 0x2c11684e10066 0xfb402280090ea6 0x1c04a8005005a)) (q (w 0x5c06240078006 0x30400f80b10076 0x1dda004c1530006 0xc0af8211001a) (w 0x5e10280c48017 0xc0af82110019 0x3414b86c0801b 0x228c005802d0082))) (q (q (w 0x1c0af80c10012 0x245c01e400b8006 0x157c34f875b0efa 0x1ff407a80168033) (w 0xc0af821105c2 0x30c03286ac802f 0x14c00b822d0782 0x2406080410032)) (q (w 0x940af88a30016 0x2e001802d000e 0x34005820d0f1d 0xc00380c10012) (w 0x10419786c28033 0x4043bc86e101aa 0x2c016820d002e 0x304004800d1146)))) (q (q (q (w 0xc00c800702be 0x216429d8108800f 0x1a82004c003000e 0xf040498007036a) (w 0x216435088a30eea 0x260018009000e 0x2e0018007004d 0x1a34181842d0ffd)) (q (w 0x2c2b5824f097a 0x6d40f5869f0782 0x42400f809702a6 0x10940e7400b8006) (w 0xf04006c58d024a 0x8b40148aa30d3e 0xd4551800b15a2 0x2400281090132))) (q (q (w 0x2600485410006 0x2e00188190151 0x122408183111195 0xa8405d86be802f) (w 0x63418984bd0a0a 0x206407b878d018a 0xc9c36e89770b1a 0x285c2788007048e)) (q (w 0x6600188a3012e 0xa6429c893d013d 0x252c40c80f7018a 0x285c278858d0dce) (w 0x228c04b8327032e 0x7600c85410006 0x6400e858d128d 0x63a00cc005142e))))))) (q (q (q (q (q (q (w 0x2a1400a401d8006 0x8200ac58d015e 0x4d400a878d13e6 0xfc02486dd0d0a) (w 0xb3416882d3059e 0x156c1758983063a 0x1e243c180db064a 0x8b400c84f1000e)) (q (w 0x3a00ac4e1032e 0x7e2a0800f8132 0x2400c801d002a 0x7c3c34015812a) (w 0x140038019002a 0x4dc3ba40158012 0x93c244804a8033 0x3c3c080590b1a))) (q (q (w 0x5400380450032 0xe200ec0030012 0x3c00e87810912 0x6409b80590a82) (w 0x2400a848f008a 0x1443d14009800e 0x1400387870a82 0x8b400640198006)) (q (w 0x1e8c007801915a2 0x1e1c3bd83c10a82 0x1400380150012 0x13c43f987588013) (w 0x243a685410012 0x340074015800e 0xf04003874d0eb2 0x1d4c00a874b09be)))) (q (q (q (w 0x24022822d000a 0x1c004874d0a82 0x3600181888013 0x4fa007c0030271) (w 0xc02b40158006 0x7600182c48033 0x57a00fc0030211 0xc09940218006)) (q (w 0x150403887828007 0x9e067810c804b 0x10a00fc541003d 0x284a014c04d078a) (w 0x23a4011402d85ee 0xbe02780239426 0xeda019c1970059 0x1c3c280030a82))) (q (q (w 0xcc3cc40038012 0xc3528045000a 0x2c37040338012 0x1a2005c0090066) (w 0xc142da85b903b6 0x240c2cd80830642 0x25241e285a70102 0x13c11684e10d12)) (q (w 0x5452b40378d4a 0x35c01b8155115e 0x16ec0978095019a 0xcc3708489114a) (w 0x13342ef85c5004e 0x143cc819709c2 0x2c3bc804f045a 0xc35280070f0a))))) (q (q (q (q (w 0x176443d80450012 0x65c0058779099a 0x1a94002879909c2 0x114004822d0006) (w 0xc01c8a568007 0x1b8424480070f0a 0x17fa001c0090066 0x8b417882eb03c2)) (q (w 0x77c16686a70017 0x28bc26e8479000a 0x40228591025a 0x62c06240158006) (w 0x3dc0c3802b08c2 0x1b8a00bc00f002e 0xa8c0ab800b0046 0x1400881a10d06))) (q (q (w 0x11e408980f10b22 0x14005877a8023 0x137400982cd08f2 0x114001812d145e) (w 0x44406987c68017 0x13c02e81970dc6 0x4c16680050016 0xc00a812d145e)) (q (w 0x1c0088017008a 0x164400a8005008a 0x137423c811301e2 0x4b45178013059a) (w 0xfc02340038006 0x1ec2d58087059a 0x11fc0cb81a100d6 0x247c465400b82ba)))) (q (q (q (w 0x11841b785110722 0xe94254800d0016 0xa433b815d00de 0x33455c847f045a) (w 0x174c01881210236 0x3c40008a170d4e 0x1c08080350b22 0xc00280450012)) (q (w 0x2400382268017 0x1bec36d400d8006 0x460cb802d0dbe 0x443bd802f0dc5) (w 0x3c01281ae8023 0x2c2c88a170022 0x1c02280050006 0x6bc0948009001a))) (q (q (w 0x240038011001e 0x164450b800b0006 0xe0028045001a 0xc3a880010d31) (w 0x4b43a840018012 0x442005c0090006 0x77c11682cd119a 0x243a884790b22)) (q (w 0xc005874b009e 0x625f8001008a 0xc00080050ea5 0x600180070036) (w 0x1dd409b89bb0f09 0x1e1c010819b1146 0x4022801d000e 0x7c00c80008007)))))) (q (w 0x4dc3c040058006 0x11400e81af0f46 0x150400080211146 0x400180050032) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h16 h28 h32 h44 h56 h58 h64 h74 h108 h114 h123 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2607958 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1109 85),Z2211,Z3615⟩,⟨(R Z378 u16 16),(R u124 Z1429 124),(R u127 Z2420 127),Z3904⟩,⟨Z558,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3996⟩,⟨(R Z908 u50 50),(R u37 Z1906 37),(R u127 Z3257 127),Z4112⟩⟩,⟨⟨(R u65 Z64 65),Z1180,(R u101 Z2322 101),Z3666⟩,⟨(R u65 Z450 65),(R u32 Z1503 32),Z2476,Z3929⟩,⟨Z645,Z1771,(R u127 Z2850 127),Z4022⟩,⟨Z959,(R u37 Z1972 37),Z3327,Z4149⟩⟩,⟨⟨Z149,(R u121 Z1274 121),Z2362,Z3762⟩,⟨(R u74 Z505 74),Z1545,Z2613,Z3951⟩,⟨Z751,Z1817,(R u58 (R u57 Z2952 57) 58),Z4044⟩,⟨(R Z1014 u28 28),(R u56 Z2028 56),Z3434,(R Z1014 u28 28)⟩⟩,⟨⟨Z183,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2380,Z3831⟩,⟨Z532,(R u127 Z1598 127),(R u56 Z2654 56),Z3972⟩,⟨Z816,Z1867,Z3178,Z4082⟩,⟨(R u85 Z1061 85),(R u121 Z2096 121),Z3515,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1140 21),(R (R Z2220 u108 108) u123 123),Z3619⟩,⟨Z402,(R u124 Z1440 124),(R u127 Z2427 127),Z3909⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z1749,(R u56 Z2768 56),Z4000⟩,⟨(R u114 Z927 114),(R u101 Z1932 101),(R u127 (R Z3262 u123 123) 127),Z4118⟩⟩,⟨⟨(R u65 Z71 65),(R u56 (R u32 Z1197 32) 56),Z2333,Z3716⟩,⟨(R u74 Z491 74),(R u32 Z1513 32),Z2485,Z3935⟩,⟨(R Z666 u69 69),Z1788,(R (R u56 Z2881 56) u64 64),Z4027⟩,⟨Z971,(R u101 Z1988 101),Z3335,Z971⟩⟩,⟨⟨Z158,(R u58 Z1306 58),Z2368,Z3789⟩,⟨(R u74 Z509 74),(R Z1550 u96 96),(R Z2619 u59 59),Z3956⟩,⟨Z772,(R Z1839 u44 44),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z4052⟩,⟨Z1020,Z2042,Z3452,Z1020⟩⟩,⟨⟨(R Z272 u5 5),Z1370,Z2387,Z3866⟩,⟨Z543,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u114 Z2676 114),Z3981⟩,⟨(R Z826 u96 96),(R u37 Z1873 37),Z3198,Z4086⟩,⟨(R u85 Z1066 85),(R u121 Z2109 121),Z3522,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1157 85),(R u37 Z2278 37),Z3645⟩,⟨(R u1 Z417 1),(R u85 Z1481 85),Z2437,Z3920⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z1753,(R u114 Z2798 114),Z4007⟩,⟨Z936,(R u101 Z1936 101),(R u127 (R u124 Z3296 124) 127),Z4126⟩⟩,⟨⟨(R u65 Z117 65),(R u56 (R u32 Z1202 32) 56),Z2344,Z3724⟩,⟨(R u74 Z497 74),Z1517,(R u114 Z2579 114),Z3942⟩,⟨(R (R Z694 u10 10) u16 16),Z1800,(R (R u56 Z2885 56) u64 64),Z4034⟩,⟨Z983,(R u101 Z1998 101),Z3352,Z983⟩⟩,⟨⟨Z162,Z1325,Z2372,Z3817⟩,⟨Z516,(R u32 Z1558 32),Z2639,Z3963⟩,⟨Z776,(R Z1843 u44 44),(R u124 (R (R Z3104 u108 108) u122 122) 124),Z4056⟩,⟨Z1037,Z2050,Z3488,Z1037⟩⟩,⟨⟨(R Z298 u69 69),(R Z1389 u123 123),Z2409,Z3878⟩,⟨Z547,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u124 (R u114 Z2687 114) 124),Z3985⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R Z3207 u122 122),Z4099⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2164 u108 108) u122 122),Z3568,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),(R u101 Z2311 101),Z3658⟩,⟨(R u74 (R u65 Z441 65) 74),(R u85 Z1493 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3924⟩,⟨(R Z616 u108 108),(R u114 Z1758 114),(R u56 Z2812 56),Z4017⟩,⟨Z946,(R u101 Z1941 101),Z3319,Z4134⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1232 u96 96) u120 120),Z2356,Z3758⟩,⟨(R u74 Z501 74),Z1533,(R (R u114 Z2591 114) u122 122),Z3947⟩,⟨(R u74 Z710 74),Z1810,(R u121 Z2942 121),Z4039⟩,⟨Z992,(R u56 Z2019 56),Z3385,Z992⟩⟩,⟨⟨Z177,Z1341,Z2376,Z3827⟩,⟨Z521,(R u127 Z1592 127),(R Z2645 u123 123),Z3968⟩,⟨Z808,Z1850,(R u127 (R u121 Z3143 121) 127),Z4063⟩,⟨Z1041,(R Z2061 u120 120),Z3508,Z1041⟩⟩,⟨⟨Z334,(R Z1393 u123 123),(R u127 Z2414 127),Z3897⟩,⟨Z554,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨Z883,(R u101 Z1896 101),(R u127 Z3240 127),Z4105⟩,⟨(R u21 Z1081 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3578,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1111 85),Z2214,Z3616⟩,⟨(R Z379 u16 16),(R u124 Z1430 124),(R u127 Z2424 127),Z3906⟩,⟨Z559,Z1712,(R u101 (R u85 Z2746 85) 101),Z3997⟩,⟨(R u114 Z922 114),(R u37 Z1907 37),(R u127 (R Z3258 u123 123) 127),Z4114⟩⟩,⟨⟨(R u65 Z65 65),Z1182,Z2325,Z3668⟩,⟨(R u74 Z486 74),(R u32 Z1504 32),Z2477,Z3930⟩,⟨Z647,Z1773,(R u127 Z2852 127),Z4023⟩,⟨Z967,(R u101 Z1985 101),Z3328,Z4152⟩⟩,⟨⟨Z150,(R u121 Z1277 121),Z2365,Z3763⟩,⟨(R u74 Z506 74),Z1546,(R (R Z2615 u49 49) u59 59),Z3952⟩,⟨Z755,Z1818,(R u58 (R u57 Z2953 57) 58),Z4045⟩,⟨(R Z1015 u28 28),Z2029,Z3436,(R Z1015 u28 28)⟩⟩,⟨⟨Z184,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2381,Z3832⟩,⟨Z539,(R u127 Z1599 127),Z2657,Z3974⟩,⟨Z818,(R Z1868 u108 108),(R (R Z3182 u61 61) u64 64),Z4083⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),Z3517,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),(R (R Z2221 u108 108) u123 123),Z3620⟩,⟨Z403,(R Z1441 u96 96),(R u127 Z2428 127),Z3916⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R u114 Z1750 114),(R Z2778 u50 50),Z4003⟩,⟨(R u114 Z928 114),(R u101 Z1933 101),(R u127 (R Z3263 u123 123) 127),Z4119⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1199 32),Z2341,Z3719⟩,⟨(R u74 Z492 74),(R u32 Z1514 32),(R Z2486 u108 108),Z3938⟩,⟨(R Z669 u69 69),Z1796,(R u56 Z2882 56),Z4028⟩,⟨Z972,(R u101 Z1995 101),Z3337,Z972⟩⟩,⟨⟨Z159,(R (R (R Z1309 u10 10) u25 25) u28 28),Z2369,Z3791⟩,⟨(R u74 Z511 74),(R Z1552 u96 96),Z2626,Z3959⟩,⟨Z773,(R Z1840 u44 44),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4053⟩,⟨Z1023,Z2044,Z3458,Z1023⟩⟩,⟨⟨Z284,Z1372,Z2389,Z3868⟩,⟨Z544,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u114 Z2677 114),Z3982⟩,⟨Z830,(R u37 Z1875 37),Z3199,Z4089⟩,⟨(R u85 Z1068 85),Z2112,Z3524,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1158 85),(R u101 Z2304 101),Z3652⟩,⟨(R u74 (R u65 Z434 65) 74),(R u85 Z1484 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3921⟩,⟨(R u74 Z594 74),(R u114 Z1754 114),Z2799,Z4008⟩,⟨Z941,(R u101 Z1937 101),(R u124 Z3302 124),Z4127⟩⟩,⟨⟨(R u65 Z118 65),Z1214,Z2345,Z3746⟩,⟨(R u74 Z498 74),Z1519,(R u114 Z2580 114),Z3943⟩,⟨(R (R Z697 u10 10) u16 16),Z1801,(R u121 Z2939 121),Z4036⟩,⟨Z985,(R u101 Z2000 101),Z3372,Z985⟩⟩,⟨⟨Z173,(R u74 Z1326 74),Z2373,Z3820⟩,⟨Z518,(R u32 Z1559 32),(R Z2641 u123 123),Z3964⟩,⟨Z804,(R Z1844 u44 44),(R u127 (R u121 Z3132 121) 127),Z4058⟩,⟨Z1038,Z2052,Z3491,Z1038⟩⟩,⟨⟨(R Z326 u5 5),(R Z1390 u123 123),(R u127 Z2411 127),Z3879⟩,⟨Z548,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u124 (R u114 Z2688 114) 124),Z3986⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R Z3209 u122 122),Z4100⟩,⟨Z1076,Z2170,Z3570,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R u101 Z2316 101),Z3660⟩,⟨(R u65 Z443 65),Z1496,Z2463,Z3926⟩,⟨Z618,Z1760,(R u56 Z2813 56),Z4018⟩,⟨Z954,Z1958,Z3321,Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1265 121),Z2358,Z3759⟩,⟨(R u74 Z502 74),Z1536,(R (R u114 Z2592 114) u122 122),Z3948⟩,⟨Z724,Z1811,(R u121 Z2943 121),Z4040⟩,⟨Z1005,Z2022,Z3397,Z1005⟩⟩,⟨⟨Z178,Z1358,Z2377,Z3828⟩,⟨Z522,(R u127 Z1595 127),(R Z2646 u123 123),Z3969⟩,⟨Z810,Z1854,(R u127 (R u121 Z3144 121) 127),Z4079⟩,⟨(R u21 Z1044 21),(R Z2062 u120 120),Z3510,(R u21 Z1044 21)⟩⟩,⟨⟨Z335,Z1422,(R u127 Z2416 127),Z3900⟩,⟨Z555,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3993⟩,⟨Z894,(R u101 Z1898 101),(R u127 Z3245 127),Z4107⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3579,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),(R (R Z2217 u108 108) u123 123),Z3617⟩,⟨Z400,(R u124 Z1435 124),(R u127 Z2425 127),Z3907⟩,⟨Z560,Z1723,Z2753,Z3998⟩,⟨(R u114 Z924 114),(R u37 Z1909 37),(R u127 (R Z3259 u123 123) 127),Z4115⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u56 (R u32 Z1191 32) 56),Z2329,Z3670⟩,⟨(R u74 Z488 74),(R u32 Z1511 32),(R Z2482 u108 108),Z3931⟩,⟨Z648,Z1782,(R Z2855 u120 120),Z4024⟩,⟨Z969,(R u101 Z1986 101),Z3331,Z4158⟩⟩,⟨⟨Z155,Z1282,Z2366,Z3764⟩,⟨(R u74 Z507 74),(R Z1547 u96 96),(R (R Z2616 u49 49) u59 59),Z3954⟩,⟨Z756,Z1819,(R u58 (R u57 Z2956 57) 58),Z4048⟩,⟨Z1017,(R u56 Z2030 56),Z3437,Z1017⟩⟩,⟨⟨Z186,(R (R Z1366 u28 28) u59 59),Z2382,Z3854⟩,⟨Z541,(R Z1600 u96 96),(R u56 Z2666 56),Z3976⟩,⟨Z821,(R Z1869 u108 108),Z3186,Z4084⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3519,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1143 21),(R Z2222 u123 123),Z3632⟩,⟨Z404,(R u21 Z1461 21),Z2430,Z3918⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1751,(R u114 Z2796 114),Z4004⟩,⟨(R u114 Z929 114),(R u101 Z1934 101),(R u127 (R u124 Z3291 124) 127),Z4122⟩⟩,⟨⟨(R u65 Z115 65),(R u56 (R u32 Z1200 32) 56),Z2342,Z3721⟩,⟨(R u74 Z495 74),(R u32 Z1515 32),(R Z2487 u108 108),Z3940⟩,⟨(R Z670 u69 69),Z1797,(R (R u56 Z2883 56) u64 64),Z4029⟩,⟨Z980,(R u101 Z1996 101),Z3339,Z980⟩⟩,⟨⟨Z160,Z1316,Z2370,Z3792⟩,⟨Z512,Z1553,Z2630,Z3961⟩,⟨Z774,Z1841,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z4054⟩,⟨Z1029,Z2046,Z3465,Z1029⟩⟩,⟨⟨Z287,Z1373,Z2395,Z3874⟩,⟨Z545,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u124 Z2681 124),Z3983⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R Z3205 u122 122),Z4090⟩,⟨(R u85 Z1069 85),Z2117,Z3525,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1159 85),(R u101 Z2307 101),Z3654⟩,⟨(R u74 (R u65 Z437 65) 74),(R u85 Z1487 85),(R (R Z2459 u16 16) u64 64),Z3922⟩,⟨Z597,(R u114 Z1755 114),(R Z2803 u120 120),Z4013⟩,⟨Z944,(R u101 Z1939 101),Z3317,Z4128⟩⟩,⟨⟨(R u65 Z126 65),Z1220,Z2348,Z3752⟩,⟨(R u74 Z499 74),Z1520,(R (R u114 Z2588 114) u122 122),Z3944⟩,⟨(R u74 Z703 74),Z1808,(R u121 Z2940 121),Z4037⟩,⟨Z988,Z2011,Z3375,Z988⟩⟩,⟨⟨Z174,(R u74 Z1328 74),Z2374,Z3823⟩,⟨Z519,(R Z1579 u63 63),(R Z2642 u123 123),Z3965⟩,⟨Z805,Z1845,(R u121 Z3137 121),Z4059⟩,⟨Z1039,(R Z2058 u120 120),Z3500,Z1039⟩⟩,⟨⟨Z331,(R Z1391 u123 123),Z2412,Z3881⟩,⟨Z550,Z1659,(R u114 Z2689 114),Z3990⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),(R Z3210 u122 122),Z4103⟩,⟨(R u21 Z1077 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3572,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1170 85),(R u101 Z2317 101),Z3663⟩,⟨(R u65 Z446 65),Z1500,Z2470,Z3927⟩,⟨Z621,Z1765,(R Z2832 u63 63),Z4020⟩,⟨Z956,(R u37 Z1960 37),Z3322,Z4139⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),Z2359,Z3760⟩,⟨(R u74 Z503 74),Z1543,(R (R u114 Z2593 114) u122 122),Z3949⟩,⟨Z740,Z1813,(R u121 Z2944 121),Z4041⟩,⟨(R Z1011 u28 28),(R u56 Z2023 56),Z3432,(R Z1011 u28 28)⟩⟩,⟨⟨Z180,(R (R Z1362 u25 25) u28 28),Z2378,Z3829⟩,⟨Z528,Z1596,Z2647,Z3970⟩,⟨Z812,(R Z1865 u108 108),(R u121 Z3150 121),Z4080⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2063 u120 120),Z3512,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z343,Z1423,Z2417,Z3901⟩,⟨Z556,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3994⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R u127 Z3246 127),Z4108⟩,⟨(R u85 Z1106 85),(R (R Z2196 u41 41) u59 59),Z3610,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1131 21),(R (R Z2219 u108 108) u123 123),Z3618⟩,⟨Z401,(R u124 Z1436 124),Z2426,Z3908⟩,⟨Z565,(R Z1737 u50 50),(R u56 Z2767 56),Z3999⟩,⟨(R u114 Z925 114),(R u37 Z1910 37),(R u127 (R Z3260 u123 123) 127),Z4117⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u32 Z1193 32),Z2332,Z3708⟩,⟨(R u74 Z489 74),(R u32 Z1512 32),(R Z2484 u108 108),Z3933⟩,⟨(R Z665 u69 69),Z1785,(R (R u56 Z2880 56) u64 64),Z4025⟩,⟨Z970,(R u101 Z1987 101),Z3333,Z4159⟩⟩,⟨⟨Z156,Z1288,Z2367,Z3784⟩,⟨(R u74 Z508 74),(R Z1549 u96 96),(R (R Z2618 u49 49) u59 59),Z3955⟩,⟨Z771,Z1834,(R u124 Z3096 124),Z4051⟩,⟨Z1019,(R u56 Z2031 56),Z3439,Z1019⟩⟩,⟨⟨Z191,Z1369,Z2383,Z3861⟩,⟨Z542,(R u32 Z1608 32),(R u124 (R u114 Z2675 114) 124),Z3979⟩,⟨(R Z824 u96 96),(R Z1870 u108 108),Z3187,Z4085⟩,⟨(R u85 Z1065 85),(R u121 Z2106 121),Z3521,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1156 85),Z2276,Z3641⟩,⟨Z405,(R u85 Z1475 85),Z2435,Z3919⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u114 Z1752 114),(R u114 Z2797 114),Z4006⟩,⟨Z930,(R u101 Z1935 101),(R u127 Z3293 127),Z4124⟩⟩,⟨⟨(R u65 Z116 65),(R u56 Z1201 56),Z2343,Z3722⟩,⟨(R u74 Z496 74),(R u32 Z1516 32),(R u121 (R u114 Z2516 114) 121),Z3941⟩,⟨Z671,Z1799,(R (R u56 Z2884 56) u64 64),Z4032⟩,⟨Z982,(R u101 Z1997 101),Z3341,Z982⟩⟩,⟨⟨Z161,(R u74 Z1317 74),Z2371,Z3816⟩,⟨Z515,(R u32 Z1554 32),Z2636,Z3962⟩,⟨Z775,(R Z1842 u44 44),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z4055⟩,⟨Z1036,Z2048,Z3467,Z1036⟩⟩,⟨⟨Z288,Z1375,(R Z2408 u63 63),Z3875⟩,⟨Z546,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u124 Z2682 124),Z3984⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R Z3206 u122 122),Z4092⟩,⟨(R u85 Z1073 85),(R (R (R Z2139 u10 10) u41 41) u44 44),Z3564,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1166 85),(R u101 Z2310 101),Z3656⟩,⟨(R u74 (R u65 Z440 65) 74),(R u85 Z1490 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3923⟩,⟨(R u74 Z603 74),(R u114 Z1757 114),Z2806,Z4014⟩,⟨Z945,(R u101 Z1940 101),Z3318,Z4131⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1230 u96 96) u120 120),Z2354,Z3756⟩,⟨(R u74 Z500 74),Z1532,(R (R u114 Z2589 114) u122 122),Z3945⟩,⟨(R u74 Z709 74),Z1809,(R u121 Z2941 121),Z4038⟩,⟨Z989,Z2016,Z3384,Z989⟩⟩,⟨⟨Z176,(R Z1336 u122 122),Z2375,Z3826⟩,⟨Z520,Z1591,(R Z2644 u123 123),Z3967⟩,⟨Z807,Z1848,(R u121 Z3138 121),Z4060⟩,⟨Z1040,(R Z2060 u120 120),Z3505,Z1040⟩⟩,⟨⟨Z333,(R Z1392 u123 123),Z2413,Z3895⟩,⟨Z551,(R u37 (R u1 Z1666 1) 37),(R u124 Z2693 124),Z3991⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),(R u127 Z3239 127),Z4104⟩,⟨(R u21 Z1080 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3577,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u85 Z1171 85),(R u101 Z2320 101),Z3665⟩,⟨(R u65 Z449 65),(R u32 Z1501 32),Z2475,Z3928⟩,⟨Z622,Z1770,(R u127 Z2849 127),Z4021⟩,⟨Z957,(R u37 Z1969 37),Z3325,Z4148⟩⟩,⟨⟨Z141,(R u121 Z1271 121),Z2361,Z3761⟩,⟨(R u74 Z504 74),Z1544,Z2594,Z3950⟩,⟨(R Z747 u16 16),Z1814,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4043⟩,⟨(R Z1013 u28 28),(R u56 Z2025 56),Z3433,(R Z1013 u28 28)⟩⟩,⟨⟨Z182,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2379,Z3830⟩,⟨Z531,(R u127 Z1597 127),(R u56 Z2653 56),Z3971⟩,⟨Z814,(R Z1866 u108 108),Z3158,Z4081⟩,⟨(R u85 Z1060 85),(R u121 Z2093 121),Z3514,(R u85 Z1060 85)⟩⟩,⟨⟨Z344,(R u124 Z1424 124),(R u127 Z2418 127),Z3902⟩,⟨Z557,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3995⟩,⟨(R Z906 u50 50),Z1905,(R u127 Z3247 127),Z4109⟩,⟨(R u85 Z1107 85),Z2207,Z3614,(R u85 Z1107 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
