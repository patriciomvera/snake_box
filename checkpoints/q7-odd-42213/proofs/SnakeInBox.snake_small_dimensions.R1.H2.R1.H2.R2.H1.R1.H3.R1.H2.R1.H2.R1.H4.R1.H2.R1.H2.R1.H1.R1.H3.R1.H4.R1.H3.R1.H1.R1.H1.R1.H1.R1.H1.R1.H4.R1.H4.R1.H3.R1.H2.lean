import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (lf 57349) (lf 103916265447589) (lf 17114587343) (lf 3162395)) (node (lf 46732801122323) (lf 4161241120) (lf 13282196222757368004648) (lf 3244397)) (node (lf 55528894341157) (lf 14027432133) (lf 17248690353) (lf 11274838056)) (node (lf 7315267629) (lf 1098999269653250196) (lf 9372081034554964132026) (lf 15301640278))) (node (node (lf 11074084997) (lf 16711622825) (lf 1859683) (lf 3244331)) (node (lf 1515657) (lf 14295867589) (lf 15638241449) (lf 3342715)) (node (lf 8412526037914533249156) (lf 7449862223) (lf 2007267) (lf 12080300084)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 9445872513900345131196) (lf 15772450916))) (node (node (lf 11342520453) (lf 8389107771) (lf 486445941139210276) (lf 3227975)) (node (lf 1564833) (lf 126457663250626) (lf 68726792429613) (lf 11275567144)) (node (lf 26940786663461) (lf 14027448465) (lf 16712114389) (lf 1925174)) (node (lf 3288719377) (lf 121510733455517) (lf 9445881518900173848766) (lf 139654620758136))) (node (node (lf 11745239183) (lf 1564735) (lf 495453140528185382) (lf 3293533)) (node (lf 15100813469) (lf 1679555) (lf 13503516619794991923246) (lf 442403)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 1153058410315284664) (lf 16643981379)) (node (lf 3557187603) (lf 53332690034775) (lf 3252619) (lf 3557187603)))) (node (node (node (lf 1335429) (lf 9002857885867424759956) (lf 53332689952801) (lf 3178789)) (node (lf 10182981059645083369476) (lf 581699) (lf 15638257893) (lf 3211631)) (node (lf 88255274414894044026257412) (lf 15906480325) (lf 1153052362329948336) (lf 123156577386536)) (node (lf 7315365933) (lf 6308945990) (lf 68727731888189) (lf 16643981398))) (node (node (lf 11074183301) (lf 8254890043) (lf 1876069) (lf 3227955)) (node (lf 155037179535378) (lf 14295801989) (lf 16712016041) (lf 98965710602256)) (node (lf 56628003282983) (lf 14966972615) (lf 2023651) (lf 12080472116)) (node (lf 7449600047) (lf 68725718605909) (lf 9445872510601273245884) (lf 15435915366))) (node (node (lf 11342585993) (lf 8389107757) (lf 9003056068993060733092) (lf 3162443)) (node (lf 1564815) (lf 114362498449544) (lf 15906676941) (lf 14228357204)) (node (lf 468396903785332744) (lf 1712333) (lf 16980549813) (lf 14227767363)) (node (lf 3288670225) (lf 123709890928797) (lf 141304359002337) (lf 3288670225))) (node (node (lf 1187857) (lf 8523341879) (lf 131407143297191) (lf 3293535)) (node (lf 417827) (lf 1794255) (lf 16040911023) (lf 14228414548)) (node (lf 10994736881380318609442) (lf 1744981) (lf 2056315) (lf 17046683715)) (node (lf 92484965266054652776169490) (lf 69825498701903) (lf 3350935) (lf 92484965266054652776169490)))) (node (node (node (lf 1409359877) (lf 34638307680295) (lf 53332488618016) (lf 3309861)) (node (lf 12147925125) (lf 1630403) (lf 15638257833) (lf 3309935)) (node (lf 125906229469349) (lf 15906480269) (lf 1007699) (lf 15771959336)) (node (lf 12684992677) (lf 6376087635) (lf 68727664771132) (lf 126458870415456))) (node (node (lf 2617319431) (lf 12819341499) (lf 55531981545509) (lf 3350935)) (node (lf 14698373275) (lf 125908377182341) (lf 876643) (lf 9664380944)) (node (lf 56628540203047) (lf 16040714383) (lf 2056403) (lf 139650057355316)) (node (lf 16040468655) (lf 68725718556749) (lf 69827176546366) (lf 139653412798566))) (node (node (lf 95118293082253) (lf 139100906021045) (lf 61029942616135) (lf 3293515)) (node (lf 6509830161) (lf 127557309071496) (lf 15906480301) (lf 15436316774)) (node (lf 101716705222823) (lf 1843409) (lf 17114800375) (lf 15033172035)) (node (lf 97318390276241) (lf 139103053717709) (lf 141304224751841) (lf 97318390276241))) (node (node (lf 7674566190327676371080) (lf 11732696719070832541742) (lf 9076843046387410583718) (lf 3195235)) (node (lf 1466531) (lf 1053962173398220994) (lf 140203773452495) (lf 15436374118)) (node (lf 1532079) (lf 46734747664404) (lf 8523833435) (lf 125358553464916)) (node (lf 33538661834773) (lf 12913288357932669026382) (lf 3293449) (lf 33538661834773)))) (node (node (node (lf 4630683653) (lf 4161200166) (lf 1153045214564941984) (lf 3309863)) (node (lf 117108525670533) (lf 55531042086981) (lf 1908965) (lf 3195259)) (node (lf 125905692565637) (lf 6376005711) (lf 679987) (lf 12080037940)) (node (lf 15906349229) (lf 14967070931) (lf 141304224653533) (lf 138553498501216))) (node (node (lf 1188959098322862084) (lf 16845856923) (lf 486445941139456068) (lf 3293509)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 1925347) (lf 136349106503696)) (node (lf 127005338443943) (lf 53331750395921) (lf 1728691) (lf 15033172022)) (node (lf 8781505959783715618958) (lf 123709890978005) (lf 9445881521099734106334) (lf 16913358972))) (node (node (lf 918828891648401540) (lf 139100905971869) (lf 61029808136231) (lf 3277139)) (node (lf 15100813469) (lf 745551) (lf 9298226494919463764140) (lf 16912711804)) (node (lf 128104984289445) (lf 5839167571) (lf 141303956283577) (lf 876611)) (node (lf 797232803100295312) (lf 9298167940976811344076) (lf 3162371) (lf 797232803100295312))) (node (node (lf 3422724115) (lf 4228358177) (lf 66527500755045) (lf 3178857)) (node (lf 55528357437477) (lf 7315529805) (lf 17248936173) (lf 16912769148)) (node (lf 1053944579064430754) (lf 990909030104334484) (lf 16980599003) (lf 136353669906516)) (node (lf 32988906012692) (lf 140202833862863) (lf 3227925) (lf 32988906012692))))) (node (node (node (node (lf 155653) (lf 103915996881045) (lf 1144037465621479630) (lf 3293467)) (node (lf 46732801122309) (lf 4161142816) (lf 1621353597059760168) (lf 3260781)) (node (lf 55528894275589) (lf 14832771277) (lf 1153052362330144976) (lf 13087604776)) (node (lf 4094009381) (lf 51682885648454) (lf 2072701) (lf 15435874390))) (node (node (lf 13221568645) (lf 136351858458792) (lf 6913040483) (lf 3260715)) (node (lf 12416458889) (lf 15369609413) (lf 2040041) (lf 10470162448)) (node (lf 8412526040113556504708) (lf 14027448519) (lf 2007251) (lf 123157382692916)) (node (lf 7449485359) (lf 1810525) (lf 9445872513900345000124) (lf 136354743648356))) (node (node (lf 1122437) (lf 68723570860085) (lf 9003074085041039229124) (lf 3260743)) (node (lf 1826977) (lf 14027382981) (lf 13429720636300764741676) (lf 12080873524)) (node (lf 57727649128485) (lf 15101206735) (lf 16712114357) (lf 16643981366)) (node (lf 3288703017) (lf 139103053766813) (lf 9408965512754617893054) (lf 139654889193596))) (node (node (lf 13892722831) (lf 4228341815) (lf 128108608413863) (lf 3342685)) (node (lf 15100813457) (lf 1794253) (lf 13503584176538449985582) (lf 1335350)) (node (lf 8560118005452542083208) (lf 102157552558725185994768402) (lf 1121531563521933496) (lf 16644595832)) (node (lf 3959873587) (lf 69825498701915) (lf 3260675) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 9002839869819446395028) (lf 53332622934096) (lf 3195173)) (node (lf 10537312389) (lf 680003) (lf 128108608659625) (lf 3244399)) (node (lf 99517413531813) (lf 13758931085) (lf 1153052362061512880) (lf 125355600674856)) (node (lf 11879686309) (lf 1794139) (lf 68726792364093) (lf 16912449622))) (node (node (lf 13221666949) (lf 4228341787) (lf 57731139264549) (lf 3277107)) (node (lf 155037179789339) (lf 15369543813) (lf 1925227) (lf 9664118800)) (node (lf 30239321546759) (lf 16040714439) (lf 2023635) (lf 15772057652)) (node (lf 11879702695) (lf 53332555767885) (lf 2089087) (lf 15772467302))) (node (node (lf 1384585) (lf 68723570810925) (lf 9003074083391570215076) (lf 3195211)) (node (lf 1827007) (lf 1044949476048404616) (lf 15906676909) (lf 1278038)) (node (lf 468400752277372936) (lf 14027432081) (lf 16443547861) (lf 14228676692)) (node (lf 97318524493969) (lf 139103322218701) (lf 17249067257) (lf 97318524493969))) (node (node (lf 2951695233922430500872) (lf 8523341871) (lf 9076870068535266394310) (lf 3318163)) (node (lf 811043) (lf 1925327) (lf 17114718415) (lf 1335382)) (node (lf 1433773) (lf 51132995510293) (lf 8523849851) (lf 17047249022)) (node (lf 12550840499) (lf 69825364451415) (lf 3178761) (lf 12550840499)))) (node (node (node (lf 2483101701) (lf 34088551858214) (lf 141302345490653) (lf 3326245)) (node (lf 14295408773) (lf 1728707) (lf 16712016103) (lf 3342703)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 1007667) (lf 136350717116456)) (node (lf 11611185293) (lf 8255168603) (lf 563017030879117372) (lf 15033262176))) (node (node (lf 4764803079) (lf 12685107355) (lf 59930430971973) (lf 3178821)) (node (lf 119859250954395) (lf 8412670172895966150788) (lf 1007723) (lf 125353990062096)) (node (lf 56628540137479) (lf 8781650092566125265038) (lf 2056371) (lf 1597494)) (node (lf 12819226791) (lf 12839366271999406669900) (lf 69827176415294) (lf 16643981419))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 57731273252903) (lf 3342667)) (node (lf 158336117121040) (lf 647245) (lf 139104127590605) (lf 1278059)) (node (lf 128104984289447) (lf 1712273) (lf 16712130791) (lf 15033983072)) (node (lf 11879686313) (lf 121510330736797) (lf 17249050849) (lf 11879686313))) (node (node (lf 7674638256168252850316) (lf 17114325179) (lf 9076870068535266164902) (lf 3228003)) (node (lf 1859747) (lf 1679437) (lf 140203773452463) (lf 1335403)) (node (lf 1925295) (lf 50583239688212) (lf 8523833403) (lf 126458065109076)) (node (lf 29140480991253) (lf 12913288357382577635406) (lf 3326217) (lf 29140480991253)))) (node (node (node (lf 4630814725) (lf 12416622761) (lf 9445746397716005126304) (lf 3326247)) (node (lf 117110136348821) (lf 55531042021381) (lf 15638241449) (lf 3219847)) (node (lf 125906229436549) (lf 7449747535) (lf 67076786634802) (lf 12080144436)) (node (lf 15906218125) (lf 16846151899) (lf 141304224653501) (lf 139653010145376))) (node (node (lf 1188972292462395396) (lf 9224227824150620029082) (lf 486445941139456036) (lf 3342661)) (node (lf 8117414157133615939732) (lf 12027664488512300269574) (lf 2056427) (lf 138548129792016)) (node (lf 95668787273890) (lf 1513254010252525584) (lf 9224480056518695862450) (lf 15301640246)) (node (lf 1450033) (lf 139103322218715) (lf 9445881521099734106302) (lf 17046683755))) (node (node (lf 918828892453732493) (lf 139100905906333) (lf 495453140528414790) (lf 3178845)) (node (lf 1319057) (lf 876635) (lf 1957999) (lf 17046929534)) (node (lf 101716705222793) (lf 6107603027) (lf 141303956185273) (lf 1925187)) (node (lf 1466419) (lf 8265136760400524181660) (lf 3187075) (lf 1466419))) (node (node (lf 5570207763) (lf 4228259873) (lf 57731273498665) (lf 3211625)) (node (lf 29139809902597) (lf 6241755205) (lf 16040960209) (lf 17046986878)) (node (lf 1417261) (lf 1098999269653364884) (lf 16980598971) (lf 138552693194836)) (node (lf 29140413874196) (lf 15101321423) (lf 3277077) (lf 29140413874196))))) (node (node (node (node (lf 155655) (lf 6936804533563976614036) (lf 1843297) (lf 3326235)) (node (lf 1243022085866012676) (lf 4026925088) (lf 15638257893) (lf 3309933)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 1153052362330144944) (lf 116559507521576)) (node (lf 3020201997) (lf 6308946002) (lf 68727732019293) (lf 876630))) (node (node (lf 11074117765) (lf 4228358203) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 101165808386184) (lf 13758931077) (lf 16712016041) (lf 10939924496)) (node (lf 1368103) (lf 14966989007) (lf 2007219) (lf 125356405981236)) (node (lf 4228243495) (lf 53332555817045) (lf 9445872513899808129212) (lf 138553766936676))) (node (node (lf 11342585993) (lf 4094074925) (lf 9003074085041039229092) (lf 3293511)) (node (lf 12819062927) (lf 13356277897) (lf 13429788191944845393964) (lf 1278006)) (node (lf 216195324652584968) (lf 14027448465) (lf 16980549861) (lf 16912449590)) (node (lf 26941055115281) (lf 123709890928845) (lf 141304359002361) (lf 26941055115281))) (node (node (lf 13892968591) (lf 8523341883) (lf 131407143526599) (lf 3211615)) (node (lf 303139) (lf 1925325) (lf 17114718439) (lf 1335363)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 1153058410315186360) (lf 16912449603)) (node (lf 3691405331) (lf 53332690001999) (lf 3293443) (lf 3691405331)))) (node (node (node (lf 13020446852) (lf 9002857884217955877012) (lf 53332622934048) (lf 3227941)) (node (lf 12147990677) (lf 811075) (lf 16712016103) (lf 3260783)) (node (lf 125905692598437) (lf 15906611405) (lf 1153051262549885104) (lf 126455112319016)) (node (lf 12685025453) (lf 6376104027) (lf 68727664902236) (lf 17046683734))) (node (node (lf 13221798021) (lf 8254906427) (lf 59930162520133) (lf 3277117)) (node (lf 12550643867) (lf 125908377247941) (lf 893035) (lf 13087408144)) (node (lf 56628540153895) (lf 13893165199) (lf 2023603) (lf 136351522422836)) (node (lf 12819243183) (lf 68725987057749) (lf 69827243532351) (lf 136354877866086))) (node (node (lf 86321394720901) (lf 11658900734477227950124) (lf 9003074085041038983332) (lf 3244363)) (node (lf 999903581619568782) (lf 127556637982856) (lf 16980484301) (lf 15033663584)) (node (lf 468400752277356552) (lf 15101206733) (lf 16443547829) (lf 704579)) (node (lf 11879702697) (lf 123709890863261) (lf 17249067233) (lf 11879702697))) (node (node (lf 114910844559501) (lf 69823216705591) (lf 9076870068535266394278) (lf 3342687)) (node (lf 1351843) (lf 1794243) (lf 17114718383) (lf 15033720928)) (node (lf 1417379) (lf 50583239802948) (lf 8389615707) (lf 14227783764)) (node (lf 102266662445218) (lf 69825364418639) (lf 3211529) (lf 102266662445218)))) (node (node (node (lf 4630585349) (lf 4161200178) (lf 1153045214564942032) (lf 3211559)) (node (lf 14295670933) (lf 1859779) (lf 136904835915945) (lf 3252619)) (node (lf 99517413499013) (lf 1695823) (lf 811091) (lf 138549740404776)) (node (lf 15906218149) (lf 4501428942933745877018) (lf 68726725247036) (lf 15772418144))) (node (node (lf 4765048839) (lf 12819325083) (lf 57731139018789) (lf 3227973)) (node (lf 103914386186381) (lf 1630279) (lf 1941739) (lf 126453501706256)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 1859795) (lf 14227767350)) (node (lf 11745419407) (lf 12839492374438441861196) (lf 69826371108926) (lf 16644923512))) (node (node (lf 95118293049477) (lf 103915996946589) (lf 61029808365639) (lf 3178833)) (node (lf 1319069) (lf 745549) (lf 139104127590573) (lf 1925276)) (node (lf 101716168335497) (lf 15101206673) (lf 17114783975) (lf 15302418532)) (node (lf 11879686289) (lf 139103053717661) (lf 17249018081) (lf 11879686289))) (node (node (lf 7674638256168252850312) (lf 17114325167) (lf 9076870067985174806694) (lf 3309923)) (node (lf 1351717) (lf 5436448837) (lf 140203773255855) (lf 1925283)) (node (lf 1532067) (lf 121510330671253) (lf 114248139091603012690067514) (lf 14227955796)) (node (lf 33538661720085) (lf 140202833862875) (lf 3244303) (lf 33538661720085)))) (node (node (node (lf 9463472261) (lf 136901614280873) (lf 1153045214564843680) (lf 3162411)) (node (lf 117110136283269) (lf 11953868503918561476612) (lf 16712016101) (lf 3277179)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 2023669) (lf 13087703092)) (node (lf 1433647) (lf 14698569883) (lf 139104127525053) (lf 126459138850916))) (node (node (lf 9731907717) (lf 1548349) (lf 468429893160960036) (lf 3162439)) (node (lf 8117414157133615939724) (lf 12027736546106338197510) (lf 1941613) (lf 139647641436176)) (node (lf 126455515504802) (lf 15101206735) (lf 16980582645) (lf 15435874358)) (node (lf 3288719401) (lf 123709890977949) (lf 9445881521099733975230) (lf 17047576702))) (node (node (lf 918828892453707908) (lf 1135011022429913260) (lf 495453140528414758) (lf 3244381)) (node (lf 1843361) (lf 12175328519692063703106) (lf 69826438291535) (lf 11275624488)) (node (lf 128105521225897) (lf 5704933395) (lf 1153058410315284712) (lf 1597547)) (node (lf 3691421747) (lf 9298167940976811278492) (lf 3195139) (lf 3691421747))) (node (node (lf 369322658980069395) (lf 4094042145) (lf 66527500754985) (lf 3178861)) (node (lf 55528894308389) (lf 7315497029) (lf 17248936113) (lf 98967321215016)) (node (lf 3288703013) (lf 1098995421161226388) (lf 17114816731) (lf 139652204838996)) (node (lf 32988905898004) (lf 17114603743) (lf 3293461) (lf 32988905898004))))) (node (node (node (node (lf 9518817198302440767492) (lf 9002857885867424759972) (lf 53332690051105) (lf 3178785)) (node (lf 1243039678052057092) (lf 565315) (lf 136904835916005) (lf 3342701)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 1071986469257216176) (lf 11274993704)) (node (lf 7315234853) (lf 5839142982) (lf 68727732019261) (lf 1925206))) (node (node (lf 13221601413) (lf 4094124083) (lf 15504023779) (lf 3326251)) (node (lf 155035032051730) (lf 15369674949) (lf 1908905) (lf 92368640737296)) (node (lf 30239724216359) (lf 16040730831) (lf 2056439) (lf 126455917625396)) (node (lf 7449468967) (lf 68725987057755) (lf 9335178535360133824700) (lf 139653278580836))) (node (node (lf 1187977) (lf 8389107765) (lf 8707908163813707907236) (lf 3342663)) (node (lf 14966546575) (lf 127557309087940) (lf 16980484325) (lf 1597596)) (node (lf 468400752277372964) (lf 15101206733) (lf 16980549845) (lf 17046683702)) (node (lf 3288702993) (lf 139103322218709) (lf 17249067261) (lf 3288702993))) (node (node (lf 113261375783055) (lf 4228309039) (lf 127008828350631) (lf 3277151)) (node (lf 319523) (lf 1695939) (lf 16040911055) (lf 1597603)) (node (lf 8560118009301034107016) (lf 119860996235458) (lf 1153058410180968632) (lf 16913031292)) (node (lf 3959840787) (lf 69825498701911) (lf 3326211) (lf 3959840787)))) (node (node (node (lf 1089541) (lf 9002857885867424645268) (lf 53332622835744) (lf 3260709)) (node (lf 14295474325) (lf 1614019) (lf 1908967) (lf 3285391)) (node (lf 99517145063557) (lf 14832738445) (lf 1007715) (lf 11275165736)) (node (lf 15906250925) (lf 8255152219) (lf 68727664902204) (lf 125359358771296))) (node (node (lf 7231862348606289805445) (lf 4501284810151336230938) (lf 59930162520101) (lf 3277119)) (node (lf 14698127515) (lf 117111747289221) (lf 909419) (lf 116557896908816)) (node (lf 56627600613383) (lf 16040845519) (lf 2056419) (lf 138550545711156)) (node (lf 11879702671) (lf 68725987057741) (lf 69827176546398) (lf 138553901154406))) (node (node (lf 112709673787525) (lf 103916399665309) (lf 1892455) (lf 3260747)) (node (lf 1318945) (lf 127557309087880) (lf 16980484269) (lf 15302099044)) (node (lf 97318121824421) (lf 14027432081) (lf 16443416757) (lf 1597526)) (node (lf 11879702673) (lf 139103322218653) (lf 17249050873) (lf 11879702673))) (node (node (lf 6493974569610265067656) (lf 69823216672815) (lf 8781695141208057757862) (lf 3162467)) (node (lf 1368227) (lf 1925339) (lf 16040714415) (lf 15302156388)) (node (lf 1925293) (lf 50583239802900) (lf 8389615675) (lf 123159530176596)) (node (lf 1482805) (lf 12913153249393756520526) (lf 3227913) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 3691397158) (lf 1013431976714698912) (lf 3227943)) (node (lf 99516339626117) (lf 1613893) (lf 16712016101) (lf 3187075)) (node (lf 125906229502117) (lf 5436465223) (lf 811059) (lf 139649252048936)) (node (lf 12684992653) (lf 14967087323) (lf 139105067180253) (lf 136354475212896))) (node (node (lf 1122313) (lf 12550824091) (lf 59930162274341) (lf 3260741)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 1958123) (lf 15771762704)) (node (lf 88859811120685952352403462) (lf 53331750412305) (lf 1859763) (lf 704566)) (node (lf 16040452263) (lf 12839492372788973043788) (lf 141304358985951) (lf 16912449643))) (node (node (lf 112711552966797) (lf 139100905971885) (lf 56631493189671) (lf 3293521)) (node (lf 10805813393) (lf 876621) (lf 139104127393965) (lf 16644276344)) (node (lf 97318121808009) (lf 1728595) (lf 2039929) (lf 15436636262)) (node (lf 11879653521) (lf 139103053652125) (lf 1157564759124410592) (lf 11879653521))) (node (node (lf 7674638256168252833928) (lf 4228358193) (lf 1908841) (lf 3342691)) (node (lf 29140078370853) (lf 6241787981) (lf 9372022478413690945710) (lf 16644333688)) (node (lf 1925307) (lf 1098999269653364932) (lf 17114833147) (lf 15772319828)) (node (lf 32988906012708) (lf 15101321435) (lf 3178773) (lf 32988906012708)))) (node (node (node (lf 10000343173) (lf 16711622837) (lf 1153045214430625952) (lf 3195179)) (node (lf 1515681) (lf 11953940561512599404548) (lf 136904835899561) (lf 3309947)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 2056437) (lf 116560312827956)) (node (lf 3288719399) (lf 16846119067) (lf 9445872513900345131228) (lf 15301697636))) (node (node (lf 9731907717) (lf 4094124085) (lf 486444291670442020) (lf 3211591)) (node (lf 8117414157133615890572) (lf 15503843527) (lf 68726792429645) (lf 1335452)) (node (lf 1384489) (lf 1712335) (lf 16712114405) (lf 876598)) (node (lf 26941189333009) (lf 139103053766869) (lf 9445881521099197104318) (lf 138555109113976))) (node (node (lf 1216014783430647814) (lf 1135011022429847708) (lf 468430992672604198) (lf 3277149)) (node (lf 10805813393) (lf 1695949) (lf 69826438291503) (lf 12080930868)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 9445854497302812360888) (lf 1925315)) (node (lf 3959857203) (lf 1826911) (lf 3227907) (lf 3959857203))) (node (node (lf 1220629) (lf 4161241136) (lf 66527500738601) (lf 3195245)) (node (lf 55528088969221) (lf 7315628109) (lf 17248919729) (lf 11274731560)) (node (lf 4094042157) (lf 9003002017000365523092) (lf 17114816699) (lf 15033172054)) (node (lf 103915996995749) (lf 17114587355) (lf 3326229) (lf 103915996995749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0a2bac4b30ae9 0x83a3e2c2b707ca 0x43c102c2050a4a 0x15ac2d94097812e) (w 0x1f1e1ac8384841f 0x1f260c88193016d 0x1f2e2c6851106d9 0x323e6c5110b65)) (q (w 0xc2c02c47cf8086 0x16a428f85a48617 0x111c290844c8b4b 0x9bc0938212888f) (w 0x1824310810702d2 0x17642ef85db0bc2 0x144c10a444d800e 0xbc23e8c5b30b53))) (q (q (w 0xe123e9c3fb07ee 0x148c1bc47d58a32 0x14c41bd43798702 0x1f5e0ee82148703) (w 0x1f662a385770b3d 0xdf23edc35906dd 0x1c923eec09d0552 0x158a3efc72f098e)) (q (w 0x15243df47e1843a 0x108c22d47e38a86 0x1f9e04a837a8fcb 0x159a3f4c3590705) (w 0x13b40dc47eb8946 0x159c28e85648fdb 0x1fbe34d864a8acf 0x1572341c68f0d05)))) (q (q (q (w 0x87c38947f18a82 0x9d40bc47f38436 0x1fde25485668feb 0x16ba3fcc4a10885) (w 0xa841bb47fb8a22 0x1bf4110872c8ffb 0x15dc2d047f38fe6 0x1f9e2a787e68fff)) (q (w 0x42c08887a102f1 0x9a42d9480181da 0x201623c878e9007 0x1b02403c4a30acd) (w 0x1b22404c6d70442 0x822405c6c3012a 0xa841bc480d8a5a 0x20461a8841e901f))) (q (q (w 0x1e32409c1dd03f5 0x14f439748158aa2 0x25439a48178a86 0x131c2d248198e32) (w 0x14f42a387789037 0x1cc404a877c903b 0x18943358650903f 0x5e2410c16905ba)) (q (w 0x12a42b1482389da 0x5a42f48626904b 0x209e3e683828c4f 0x168a414c5170879) (w 0xa0a415c2590a92 0x86c390482d84c2 0x23c38f482f8e0e 0x1bfa405c80b011a))))) (q (q (q (q (w 0xb3a418c7190436 0x32180c2cd0602 0x1d0a3b1c6f70ec6 0x13342d248338442) (w 0x157a41bc3d7106b 0x3bc0b14839843a 0x12f42d2483b81da 0x20fe1ac8370907b)) (q (w 0x20ea420c5710b65 0x14641b84843894e 0x18963128168908b 0x211e06e83fd0839) (w 0x140a424c32b09ed 0xc1c178484b8612 0x107420f8329072e 0x21363e68384860f))) (q (q (w 0x1d3e375874f0019 0x1d2e3a586e90019 0x203a427c1dd03f1 0xc0c1bc485187a6) (w 0xbc43e782a105a2 0x136428347cf86ca 0xa9c16182f1077e 0x1f3c1be837b0542)) (q (w 0x24c00647cf8522 0x16423e7c2910f9e 0x87c38f48538ad6 0x215e10f871890ab) (w 0x3242cc2690425 0x22c052485b8116 0x3bc15f87ce90bb 0x11223e7c46908c6)))) (q (q (q (w 0xd24168485f854e 0x144c2c848618542 0xb743f7868890c7 0x200a433c4e110cb) (w 0xf9c434c8590a26 0x21b62bb85b890d7 0x1884437c6950bbd 0x95c0bc4871800e)) (q (w 0x21d61d1837e90e7 0x1932439c25110e5 0x21be16e800710de 0x7da43bc01b0291) (w 0x1a54326487983ba 0x21f6287843a90f7 0x104243fc3e70705 0x134c221488181a2))) (q (q (w 0x221628b82129107 0x5e2443c1dd0425 0x179a444c25304b6 0x13fc0b345e78bd2) (w 0x13fe10e8111088a 0x17a61b685150871 0x222e1b682970885 0x14ea446c0fd028d)) (q (w 0x15ac2c6488f873a 0x224e13488869123 0x15ac2c684bd0a05 0x225e12381f8912b) (w 0x141419184d105e1 0x140a268c2910a16 0x13640c7c50b031e 0x54409d48998a06)))))) (q (q (q (q (q (w 0x15fc0bc489b8356 0x227e1238284913b 0x20e2450c3350821 0x91c2c848398a86) (w 0x177c00348a38ad6 0x14fc22145df8bc2 0x142c18284d88bc3 0xd6443f48a58a0a)) (q (w 0x22a63138692914f 0x5e2455c2fd0b19 0x21c40b448ad8272 0x1886310816890e3) (w 0x10e2457c5130b19 0x193416e48b18a1e 0x95412781788c9b 0x22d628885909167))) (q (q (w 0x173c3e148b786da 0x2bc1d048b98b96 0x82245dc57d07fe 0x13405f48bd8322) (w 0x23060ed820c917f 0x1112461c0ad0475 0x144c2d948c589aa 0x1a464c859118f)) (q (w 0x1e922ecc5db0bb2 0x176e29f881701fa 0x21ac465c5cb0e61 0x227625d889c919b) (w 0x233e2be83ff0b85 0x16ea468c29706d9 0x3bc44d48d38aee 0x23561ac83869137)))) (q (q (q (w 0x6a427082651151 0x85a454c5af0b66 0x146410b48d783ba 0x103246dc38711b3) (w 0x91c2c748dd87ce 0x2386092889291bf 0x1802471c86303f1 0xe6c20146018d2e)) (q (w 0x1c5a1cdc3290b6e 0x170a2dbc70707ce 0x21ac39048e584e6 0x87c39785c50e62) (w 0x154c2b1812510ae 0x154c2ae881708c6 0x1c2473c81708c6 0xd9c29d48e9807a))) (q (q (w 0x23b62a0856291d7 0x1b62477c8a71171 0x23bc3c548f181aa 0x23ce022807491df) (w 0x157247ac3d506f5 0x23de23185530b9e 0x158a470c8e10e89 0x238445c48f98442)) (q (w 0x154c2ae88f711ce 0x8842b348e188c6 0x16ec0d9813b11cf 0x3bc3c588a70f86) (w 0x11a423182b50aa6 0x14f42a0877b0a3e 0x15043bd88ef11c2 0x238615a88e10a7a))))) (q (q (q (q (w 0xd64477c2b5070d 0x294021874e91ef 0x23dc365885b01aa 0x15662ac829101de) (w 0x1db43be812510d5 0x1df22acc5590a82 0x229c39b485b9126 0xad42ac87350e8e)) (q (w 0xeb42c845598a82 0x2cc1cf888e91f7 0xe7e11088ec8167 0x226c09d816b0f9d) (w 0x154c07788ed0442 0x23aa3e7c55908c6 0x7b405980af0b02 0x5c40da81b3019a))) (q (q (w 0x3bc110809f0276 0x14ea04fc1ef0b06 0x158a059c239046e 0xa442a987cf013e) (w 0x1564470846708c6 0x8840b8813a813f 0xe6429d856303da 0x3bc194839b0806)) (q (w 0x5cc47c813a8473 0x154c0778239013e 0x7bc202846708c6 0x35436d409f8ab2) (w 0xb743f786648473 0x23a21cdc3f30733 0x8cc12e43f3809a 0x15662bf88e488cf)))) (q (q (q (w 0x292033c1b500cd 0x1fbe11087cf8096 0x27a447c1c90509 0x150c2b1409f8b96) (w 0x233439048e5843e 0x27c0928857043e 0xad445388ca919b 0x118c46688ed0e3e)) (q (w 0x27e04f87210aa6 0x27a466c1d711e5 0x27e231855311ca 0x159609d82210ac9) (w 0x27c231855301de 0x23ae2b5880291d3 0x14fc45248f387ce 0x147c2ae48f98aba))) (q (q (w 0x160c47c48fd8b76 0x23a40b581730356 0x118c2a988e1013e 0x5ac452409f88d2) (w 0x226c29e853f0276 0x1ef42b3855d0442 0x6cc2b248a581de 0x154c07788a511fa)) (q (w 0x1e6a231c46908c6 0x11a6231809f0baa 0x11a22b2c29706f1 0x1fba231c4630b96) (w 0x145c21d446981aa 0x1412470c1fb114b 0x116a474c50b060a 0x33247cc3870a2a))))))) (q (q (q (q (q (q (w 0x18403a48fd80ca 0x240602880be91ff 0x822481c4f302f1 0x12742b1490580fe) (w 0x137426f8820920f 0x242e28a845e9213 0x82a486c4930ac5 0x243e04880a50042)) (q (w 0xf2c488c347083d 0x245625e85a09227 0x1f4e38e872b0fa5 0x107a48bc3430839) (w 0x10c42e4919879a 0x246e15a847490bb 0x154c243853f0ac5 0x17542468566923b))) (q (q (w 0x242e4858386923f 0x812490c2970879 0x2ea491c01f0042 0x6cc09d4925815a) (w 0x24a626385a0924f 0x81a495c09506f9 0x82a496c5210a6e 0x1a497c5210a6e)) (q (w 0x155423645e78bce 0x24ce211845c9263 0x117a45ec8bd0415 0x123c16749358846) (w 0x8c1be493786a2 0x24ee2b585b09273 0x17042de84ed1139 0xb7443d8634927b)))) (q (q (q (w 0x1fd449e4635853e 0x1fd62aa84e50ab2 0x21ee2cf852f0895 0x22740bc82730b79) (w 0x16fc29385c0927f 0x9e013830a8b7f 0x1602185c0ef124d 0x12dc27b45818976)) (q (w 0xb0614882c089ef 0xaca1b3c29306cd 0x3bc09d42b3851e 0x4f6077813c8277) (w 0x47a26cc4b509b1 0x3b408e411f81da 0x4860768120823b 0x2122091c0ed0245))) (q (q (w 0x14f42ed45c1896e 0x7b611b81ec8bb7 0x131211bc5d5100d 0x12b426144c5895a) (w 0x4de07381368987 0x7a209ac0e70269 0xa2c1b141e981d2 0xa7e143829e86c7)) (q (w 0xaf215dc2890575 0x39408242bd8512 0x138e25784e2820b 0x138214ec2870539) (w 0x12c421244e1895e 0x41e0728106884b 0x217a084c0e50211 0x151446248498a96))))) (q (q (q (q (w 0xfce06f83f290bf 0x21ea462c54f1255 0xa3c183487b8a8a 0x13460b784d0860f) (w 0x13fa484c4af1211 0x39422644ff8a86 0x11362f2800681cb 0x1a2eec5dd000d)) (q (w 0x18740b440078bc6 0x179630f81688bc7 0x7a20b4c62302d1 0x18ac0f4461d8c52) (w 0x187e32482dc83d3 0xb72311c64b05b9 0x194416e46298c9e 0xb7632982dc8c57))) (q (q (w 0x10921b1c65906c5 0x19dc21246498ce6 0x193e33884248c97 0x1092328c6750849) (w 0x1a742ba44258cde 0x196635085748ca7 0x15d2337c6990ae9 0x1a5c31e45758d3e)) (q (w 0x178e34b85e28c7b 0x109230fc6970c3d 0x1a6c30544258d2e 0x19c634d867e8c17) (w 0x17922eec69b0bb9 0x1a6c31145e58d36 0x193e34d864e8c47 0x17ba337c69b0cdd)))) (q (q (q (w 0x1a542fc45ef8d2a 0x183634a860c8bf3 0x190230bc6950c2d 0x1a5430e46418d2a) (w 0x192634a86488c3b 0x1a32307c68f0c1d 0x1a3c31b46738d1e 0x190e34786428c6f)) (q (w 0x5a2003c68f000d 0x1a3c31441698d1e 0x17c633585f08c53 0x180a2fec66b0bf9) (w 0x19ac31c46038cd6 0x191633586448c73 0x198232bc66b0cad 0x19ac33446618cd6))) (q (q (w 0x1136335844c8cd3 0x184a315c66b0c55 0x18c430246138c62 0x186e318861a8c0b) (w 0x17fa2f9c6310be5 0x1d7c00645ff8c62 0xb9e173800c8c63 0x32149c2930019)) (q (w 0x1d74006428f851e 0xa46148800c8cd7 0x3214ac2950019 0xbb400642e185c2) (w 0x19d6381800c85db 0x3233bc7550019 0x1dac006467f8ece 0x1a3e399800c8d1b)))))) (q (q (q (q (q (w 0x3234ac7570019 0x1c7400646978ea6 0x1a6e356800c8d33 0xbc2006c6c70019) (w 0x2c178469d8dce 0xbc637a869c8017 0x7b2318c6f50c61 0x1bcc33541ed81e2)) (q (w 0xa5607982948cd7 0x1942325c0eb0c95 0x3ac212465181d6 0x193e075864e884b) (w 0x19d2075c0eb0c91 0x1bbc33b46498dba 0x19de37c867e8ceb 0x1a3a33fc6fb0d19))) (q (q (w 0x1bc434a468d8dc6 0x1a5637686968d1f 0x1a6a34bc6df0d31 0x1afc00646998d4a) (w 0x13fe24f84fe801b 0x112a34dc0fd11c1 0x14d434ec595097a 0x152c1bc837d0746)) (q (w 0x1a8607e84408d3f 0x1a9607e882903ed 0x21c2356c2470db1 0xb42363c1e103be) (w 0x1d8a373c499054e 0xb42381c7b50016 0x1c7624c83510556 0x822399c1990b45)))) (q (q (q (w 0x14cc2bf88bd04be 0xd4425382ce8aff 0x1d5627285048ea7 0x43c10547578922) (w 0x15fe28f857e8ebb 0x10523afc2470d85 0xde23b3c3f90686 0xa5c1bf476b851e)) (q (w 0x23862b988029053 0x21be1ae835b10dd 0x145410280f50879 0x249e1b9836d00fe) (w 0x21c2422c84503f1 0x16f2495c129025e 0xf8c42049418aee 0x2106096893287c7))) (q (q (w 0x852461c1eb1185 0xe941b6494383ca 0x251e1d1883c928b 0x18b24a4c42d0a35) (w 0xdea126c24d02d2 0x18b62a483d50136 0x1ff24a5c30d0b45 0x144c10947fd87a2)) (q (w 0x253e0958216929b 0x25463de800b0cfd 0x254e026803f00ed 0x21d24aac3a306dd) (w 0x163c3db487580fe 0x16324abc4ad0966 0x78c28d49598966 0x25762b7859092b7))))) (q (q (q (q (w 0x254a3eec54f0fb9 0x68c2d8495f86a6 0xa1c1b649618342 0x12bc2d849638516) (w 0x19f426249658966 0x6044b3c4ad0c3e 0x67c4a6896092d3 0x64220494d8342)) (q (w 0xcec30f865492d7 0x25b60c084c48cab 0x6414e85e70c75 0x171c436496f850e) (w 0x23024b9c4e512e3 0x12c421d48c181ea 0x6840cf821892eb 0x2566256895892ef))) (q (q (w 0x17a24bcc17f0b29 0x25724bdc4bf0532 0x123c283497d8482 0xbd4458858c92ff) (w 0x67c49948b1897e 0x108c21d49818346 0xdcc14c886e9307 0x116a437c96306de)) (q (w 0x142a4c2c31d0642 0x108c21c498789ca 0x25ae07f896a9313 0x262e17d82ff0881) (w 0x263625984af0b5d 0x9944c7c5730b65 0x264e17f84389323 0x265624783530a0d)))) (q (q (q (w 0xa024cbc3530595 0xc6c2d74999847a 0x25d24cdc3e9081e 0x5fc2c74975895a) (w 0x994140499d8982 0x10be217851a933f 0xb414749a18b0a 0x269600b81489347)) (q (w 0xb724d3c00b0ce9 0x6044bc49a985fa 0x26ae27285c292f3 0x26b62bb85c70b45) (w 0x3b44d149af8a92 0xbd417c85e89347 0x26ce0ea85089363 0x26d625684b10871))) (q (q (w 0x21b24dbc5730b61 0x133c3ff49b989d6 0x26ca12bc54904ae 0xd1403949b389b6) (w 0xf5435d49bb80c6 0xbe43e549bd8d46 0x1a4c27049bf85ea 0xd4c4a986749383)) (q (w 0x21c612488709387 0x267a4e1c0d71385 0x70c312499f8482 0x9ac14149c5837a) (w 0x272612c89ae938f 0x1d3a12bc5c704ad 0x16424e5c7870016 0x12fc2ca49cd8ada)))))))) (q (q (q (q (q (q (q (w 0x9c63178270939f 0xa02317c2670505 0x170a4e8c24104c6 0xd6c1b649d38a5e) (w 0xf5c1e1870293ab 0x2766211843c93af 0x117a4edc33f0665 0x108c23d8841063e)) (q (w 0x6dc0bc49dd825a 0x14bc2bd847108d6 0x277e2d285a3099e 0x278619f83490e05) (w 0xd141ee80d700e1 0x16824f1c2e900c6 0x13a423949e58af6 0x21cc26785a093cf))) (q (q (w 0x14bc23649e982f2 0x12342e584e50b72 0x16e4297846a93d7 0x27ac272809f13db) (w 0x25124f5c5cb091a 0xeb4206435b86b6 0xce619c8410928b 0x27be07880ed040d)) (q (w 0x1d124f8c5330415 0x15b42c649f3875a 0xc0415982cc93eb 0x1f4613487d08603) (w 0x11c423581b70275 0xb3c01182c693ef 0x27ee15982c693f3 0x51a4fec4a30ac5)))) (q (q (q (w 0xb224ffc0f5025a 0xa9601f82a50696 0x157248ac23d1229 0x15ac2d74a018946) (w 0x5e413985ba9407 0x28160ea81cf113a 0x1f62503c4eb1131 0x1ca504c4cd07a2)) (q (w 0x16ea505c1cf00c2 0x142a506c4ed04ea 0x172c2ae4a05940a 0xdd41064a0f8aa2) (w 0x284e12482849423 0xa0a50ac43306d9 0x26142074a179302 0xaee01a82ba930b))) (q (q (w 0x130c14f86390d09 0xdbc0c480190c73 0x286e21989d49433 0x1f2e25f82990f95) (w 0x287613381310425 0x116a50fc133042d 0x2614510c31b062e 0x288e0e38284930b)) (q (w 0x11aa512c4bd0b29 0x11b2513c4e5091e 0x16ac235846388c6 0x19f42614a298aa2) (w 0xa9c08f4a2b8bc6 0x1d400e805c945b 0x234104405d80e6 0x245e1fd8916945f))))) (q (q (q (q (w 0xdf2196c32d0581 0x2440524a318a82 0x174c2cf4a338086 0x28de1ef8382946b) (w 0x159a51cc4c70b3d 0x15341044a3b8b96 0x28b61548a2c947b 0xb2a51fc92f0891)) (q (w 0x18cc14f4a41866a 0x22f408f4a438bb2 0x14403b48bd8416 0x132c08b8444948b) (w 0x11ac04f846c948f 0x292e21384449493 0x2922516ca2d06f1 0x29362a98487084e))) (q (q (w 0x1692527c2a706ed 0xd442864a51878e 0xe9c1f0840c94a7 0x9244bc828494ab) (w 0x29661a8841c94af 0x296e1c6839106dd 0x106252ec12d042d 0x13b42df4a5f81ba)) (q (w 0x298e154837894c3 0x5a43294a658132 0x29a61aa841a94cf 0xe1a4d5c5551355) (w 0x11aa535c28b0512 0x15542788a6d857e 0x86c088820494df 0x155427285b894e3)))) (q (q (q (w 0xa2c144887e94e7 0x256e114895a94eb 0x1d3253bc1dd0a35 0x53c2364a7994d6) (w 0x29f62e6884694f7 0x47253fc2a706f9 0xa9c34f4a81832a 0x2a161fe85be9507)) (q (w 0x2a1e27584010b7d 0x2a262a383d50b4d 0x105a4fdc9f913f5 0xf545314a8b86a2) (w 0x8844124a638126 0x2a3e2bb8a0c951b 0x245a548c26904fd 0x128c5074a9381ba))) (q (q (w 0x2a5e2a9855c952b 0x9a41404a998926 0x2a7612382809537 0x159a54fc1c90505) (w 0x12742ae4aa18baa 0x9a42d84aa38a7e 0x2a5e2438a96954b 0x27aa553c4c70889)) (q (w 0x9a410a49eb8aa6 0x110a555c1dd1553 0x4b44354aad854e 0x2abe03f81f890d7) (w 0x1ff253fc54b14fd 0x23c47a47fd8a8e 0xcfc16848f58a8e 0x28e2559c2b31563)))))) (q (q (q (q (q (w 0x173420c4a398a8a 0x2ade088820a956b 0xde255cc1b10a05 0x2af604a8abb854e) (w 0x2afe253804b05a1 0x14224f2c4c713c9 0x10c38e4ac1835a 0x2b0e1fd84168e3b)) (q (w 0x158a494c5451251 0x91c2ca4ac5892a 0x2b2612381f6958f 0x2b2e1a7805300ed) (w 0x24a2566c2591035 0x142a567c57704b2 0xc9c2824ad1867e 0x171c5474ad38a1a))) (q (q (w 0x2b5607a8446951f 0xb3a56bc4ef0a09 0xeb41b64ad9857e 0x2b7629a844295b7) (w 0x14d42248a810885 0xd441684adf8a46 0x2b8e130827e95c3 0x15dc26385c70b3d)) (q (w 0x69c2714ae58a8a 0x14f42e2856095cf 0x14f42e7855e8ac3 0x2542a7820a95d3) (w 0x2bb61d185a695d7 0x9fa4dcc3f91371 0x64c08e4aef845a 0xfe01f82c895e3)))) (q (q (q (w 0xb1c4fc83090565 0xb7c1a18a068613 0x1f5410b49f98b9a 0x1ddc005874a8fab) (w 0x230e13988c2940f 0x73c0bc889d1166 0x2443a54af383aa 0x4440f5820695eb)) (q (w 0x4e40e6816495ef 0x2ba62a98ae895f3 0xb7257dc55508d5 0x11ca57ec2ff071a) (w 0x208257fc4e50aaa 0x472580c26d04de 0x6ac0b14b03805a 0x20c2f34b0582ce))) (q (q (w 0xeb445b4b078102 0x66411881789613 0x2bf2585c5a30b3e 0x7e42c780170bce) (w 0x57a586c1f70b22 0x7e200ec025003a 0x61c51546c78d8e 0x16442c782ff1342)) (q (w 0x18344a781069457 0x2c3e3128621089a 0x2c1c588c3930cb1 0x115c28d81f90f8e) (w 0x61c2ca4b1386b2 0xb7431283b1162b 0x20c0408b07089a 0xc7458981f903ee))))) (q (q (q (q (w 0x235422b851b0726 0x299a589c7c706b2 0xe4c5898245048e 0x23541ac84570a36) (w 0x2c540fb4a678f8e 0xd41c34b138496 0xf9c4264b15842e 0x18ac2ba4b1784d2)) (q (w 0x2c6e1f387c69633 0x1d7258ec2b50711 0x59a04ec54f013a 0xf7c1c2475d8096) (w 0x141a590c5c3163f 0x2bb41b64b2386a2 0x82a592c35915db 0x87c2b34b278a72))) (q (q (w 0x2cae08b885e9653 0x234a596c4a31651 0x1b82597c4e50aaa 0x39e07480e7042e) (w 0x2baa074c62906c5 0x16ba1b1c8ed0a5a 0x1f6a370c56b07ce 0x130c2c74b31875a)) (q (w 0x279e09c89e69667 0x2a52568c4eb15a1 0x13945144b358a82 0x2ce61d6836e966f) (w 0x20f2468c3a311a1 0x18fc15e483d847a 0x2cf61e785a29677 0x10622b2c07f0ac9)))) (q (q (q (w 0x72c47f4b3f87fa 0x2d0e192841e9683 0x21fa5a2c2f7076d 0x266e4cd83170a22) (w 0x28a25a3c335081d 0x1234272855f0a42 0x123459b4a298b96 0x2d2615a82cc966f)) (q (w 0x13da4a3c23d128d 0xc9e282850d064e 0x2d2e266834d0a19 0x14ea5a6c2611281) (w 0x2cc0f680af0b02 0x7b614686508167 0x192a075c28d01d5 0xa342124581851a))) (q (q (w 0xa36146864e884b 0x2bd2325c5c7165d 0x15442b0464f812a 0x19462aa8a288ac3) (w 0x24d23b3c5cd0ecd 0x154c524493588f2 0x24362a9890c9453 0x2792524c54b149d)) (q (w 0x171c56749e58a8a 0x2bd62488af8959f 0x2bf2574c49315d1 0x153457b4af9895a) (w 0xd8e10f836295ef 0x15fa4f3c49113cd 0x11e44c1457f8aee 0x1f2e1d887ca95fb))))))) (q (q (q (q (q (q (w 0x27a24fcc2eb13f1 0x11ec42049e98a92 0x278e16f89e29083 0x11be237852908e5) (w 0x26c2239c3b112f5 0xbdc458497b85ee 0x26c61d889be9163 0x26fe166802b0601)) (q (w 0x2cbe23e847f0f39 0x2d3e35984790d69 0xb725a8c0fd1025 0x2b325a9c3a50756) (w 0xe044154acd879e 0x2d562a383d50136 0x7ea5abc12d11ad 0x39c5214b598206))) (q (q (w 0x29a62e68a689487 0x2d6e2bc83c31055 0x2d7611282270425 0x269a442c88508b9) (w 0x86c51749a78f42 0x2d7e23f8716945f 0x2d86311866507e1 0xdb25b1c7690f76)) (q (w 0x179c52182dd0752 0x79410b4b6581ce 0xec4455836c96cf 0x164400c887096d3) (w 0x21c6073836f06da 0x39c2ec85f70109 0x2db60be810896d7 0x170a5b7c6090211)))) (q (q (q (w 0x12dc4814b7189e6 0x1062481c55508ea 0xf3c2d34b439686 0xd341e6841a96e7) (w 0x2dde124859096eb 0xfa47ec27511f9 0xfac2d7403f8552 0x16a42d84b798ae2)) (q (w 0x2df632382bc96f7 0x20825bfc955082d 0x2e0607383eb07da 0xbde20782f70819) (w 0x22a22f4c4790bd1 0x39c48448a981ce 0x24ae073892a9213 0x1a2ecc0e70bb1))) (q (q (w 0x39c2ee400781ce 0x179e07385e68bbb 0x11322efc0e70bbd 0x39c312444d81ce) (w 0x189e07386268c4b 0x178a310c0e70c41 0x39c2f245e381ce 0x5a607381688bcb)) (q (w 0x2082437c0e710dd 0x39c4e2482181ce 0x936073824c938b 0x299a4b7c0e712dd) (w 0x39c5804a6781ce 0x1b1e07386c69603 0x28aa586c0e71619 0x39c5834a2b81ce))))) (q (q (q (q (w 0x39e0738b0e960f 0x4d2587c5cf0ef5 0x1cf25c1c44d0c32 0x197a5c2c73b08f2) (w 0x2d165a28b878c52 0x1a2a5c4c44d0c49 0x2e2e270868b8bbe 0x13123aec4a90eb9)) (q (w 0x62c2834b8d85fa 0x17642f54b8f832a 0x41c22686109723 0x2e561f685b49727) (w 0x146c437838f1631 0x15442a987b0871f 0x1e5400586949633 0x13341a48502972f))) (q (q (w 0x2e6e2f382dc9733 0xa0414282631389 0x2e7e263850c973b 0x20825d0c0fd03f5) (w 0x16542b7856d097e 0x3bc4564ba38b22 0x187c32d83b2915b 0x7e400b8b928767)) (q (w 0x5a41384b9383ee 0xf941f0864c84e3 0x2e9e0d184e0974b 0x2ea6154809306f1) (w 0x12d42a584891559 0x12142364aad8972 0x12dc0ac8a7a9757 0x190415e41598972)))) (q (q (q (w 0x23436a4a7b8c9a 0x12ec2a485a0975b 0x4b44434baf896a 0xa9c2a584429763) (w 0x159a5d9c4b9096a 0x4b40a54bb5893a 0x290615a8a40976f 0x2df25dcc5550b75)) (q (w 0x2a2436a4b7d8bce 0x2c0c2214bbb8f72 0x2043bb4b03888a 0x2efe1b0851a977b) (w 0x1dda5e0cbad0f9d 0xd5c1ac853b0a9e 0x11b25e1c4b90976 0x23543bb4bc58276))) (q (q (w 0x33c20b86d50792 0x9a4475828307be 0x6ec15a87410f0e 0x17343de85d30f72) (w 0x12dc25a83550a06 0x2f1e0b9816f03b2 0x5cc25b813b08dd 0xe225e3cbc71793)) (q (w 0x2f1c3ca8bcb87ce 0x1e1c3de8bc9056a 0x2f1c2aa8bc4978f 0x123c0b984b9096e) (w 0x2f261f38786978f 0x98409282190e81 0x12ec2aa85c308da 0x1ef25e6c4b9096e)))))) (q (q (q (q (q (w 0x1e542478bcd1792 0x1e8440084449793 0x12e425a817702e6 0xad45e587869003) (w 0x12dc24787bd08de 0x4944644bcb8f2a 0x2f243de82691796 0x2eb41024bc98e82)) (q (w 0x221c11e872b1797 0x984092815104fe 0x15542e1815908da 0x12ec24787411792) (w 0x2f1c0dd84b9096e 0x9fc11e8bca82b3 0x12ec2aa85c304c2 0x53c0a881bb096e))) (q (q (w 0x9a410c4bc9978e 0x4945e487bd1797 0x33c10d8bc09793 0x1ef413482831783) (w 0x12dc5e4846d0aaa 0x2f265e381bb0972 0x1b54236851d16e5 0x8f412381250f72)) (q (w 0x12dc25d827f110e 0x2f360dd84b9096a 0x9a43de85550b85 0x2f3e25b84bb04c2) (w 0x5645e48bcd0e55 0x5663a0848f179e 0x15543de8269104d 0x11bc2488bc6904f)))) (q (q (q (w 0x21a43de4bc9896e 0x2f24092815315f6 0x2f1c25c84b70e82 0x18c20a9c15907be) (w 0xf7c3ea48698126 0x1d040ac81250f0e 0x2f1c413846c978f 0xad424787870e82)) (q (w 0x12dc0ac83df02a6 0x75c35b41538972 0x209e3ca815981a2 0x28bc3dc82470e55) (w 0x8f441386d516e6 0x12ec1348a910506 0x14b428e81bb096a 0x28bc36a48278e82))) (q (q (w 0x14041654bc7847a 0x58c07a843d052e 0xad41ef804b0b7e 0x11e425b8387070a) (w 0x14060a987ab0846 0x3d4490c92106fd 0x1ddc1d18aeb012a 0x14ac2808359116a)) (q (w 0x14b45e3821b0846 0x1e1c400847904c2 0x1eac28e88270f7a 0x274318450182a6) (w 0x171c2df4bc98436 0x14043dc87c707be 0x9845e48777096e 0x209c3de87870a5a))))) (q (q (q (q (w 0x14045e3827e8a03 0x140628e852d0376 0x12ec11e82471775 0x101c5d14bbb896a) (w 0xadc1c9865307e2 0xd841c383850a36 0x1d6c10b81330bbe 0x19940b486210846)) (q (w 0x40408184ab0bca 0x9fc14281f704c6 0x1eac0ee8a1d0376 0x2042ef4bc982a6) (w 0x2c543ed836d0032 0x1ddc2d383590746 0x8fc5dd86210f72 0x2f2411e8245048e))) (q (q (w 0x1d6c25a84ab0976 0x54c3d581dd143a 0x1ee45928776979b 0x7dc11e82471776) (w 0x111422180f5052e 0x1cac0ee8bcd0f42 0x209c3c387410a02 0x12e425a84bb0a3a)) (q (w 0x110c46885a68a03 0x1ee43bb854506b2 0x12ec11e82471776 0x1d02413c4b9096a) (w 0x234607a81f703ba 0x1b402282c1059d 0xe8c36a80bf004e 0x97441f88b700fe)))) (q (q (q (w 0x151414b87770f72 0x234422284470a96 0x5bc4138285019e 0x12e425a82eb02ee) (w 0x1e1c0a981ef0376 0xf3c2e985a480db 0x209e134874085d7 0x1ef4468c3fd0b85)) (q (w 0x12dc25d8261104e 0x1b5417587b8964b 0x2c9413f823d048e 0x2c82175c1bb096a) (w 0x2c861ac84b70976 0x1e540dd81590505 0x2c843bb415985d6 0x98441387bd1776))) (q (q (w 0xbae280878702b2 0x209c1758bc90e81 0x1b43d0878702b2 0x43c318406d8a02) (w 0x1adc022816302b3 0x6ec10d828501a2 0x12ec2e183fd0f2a 0x1b43958501096e)) (q (w 0x1d02175c1bb15c6 0x6ec17587bd1522 0x1e842a6880085d7 0x24ec26f8b809003) (w 0x15ac3a082691006 0x54c3d5875b0956 0xeb41d483f0904f 0x7941c38871056e))))))))) (q (q (q (q (q (q (q (q (w 0x4c43ad84ab0a36 0x2b8e0a987ab0266 0x17a421d829b0209 0x199457185870b12) (w 0x4c431085e50c1a 0x11e421184ab0432 0x90412481530f56 0x1e52082c13f070a)) (q (w 0x170c1ef83fd128a 0x12ec082826104f2 0x209c3a087bd096e 0x1ddc124824108e6) (w 0x15242a78bc30f72 0x1eac23c872b0a4a 0x86c0b1410582a6 0x1e52292c72b01ea))) (q (q (w 0x170c1ef83fd081e 0x98413482790f7a 0x8522c3c4b70976 0x4143a08bc703b6) (w 0x1cac3c3880105d6 0xe0a2c4c50100da 0x18ac1ef82b506be 0xcd451085c30596)) (q (w 0x9a42c386250f7a 0x6242c4826104c6 0x10f421d829705fa 0x12ac25b84bb0a4a) (w 0x76c50e84230eb6 0xbac0828741178e 0x54c3d5880108f2 0x1e1c280806d0e56)))) (q (q (q (w 0x56c4918630820b 0x1cac175823d020a 0x62421d406d80da 0x2ecc3d041058306) (w 0x8842af415b88f2 0x60e2a8853d0b8a 0x984175c24704fd 0x12ec41c85bb0e56)) (q (w 0x1ee42a881bb096e 0x1b43da85cb0306 0x8fc12286268307 0x14962ea87948a03) (w 0x1ed411085cf0acd 0x91c548455f80da 0x150c3dc872b0b13 0x1ee22e2c1bb0a7a))) (q (q (w 0x1ef40dd855f0b12 0x97a2afc1830e82 0x17a6103820b011a 0x97a400c17702de) (w 0x2eb4052820901aa 0x5dc0b7880102ae 0x14b42af872b0b9e 0x159c3a085c50ac6)) (q (w 0x1ef403687b50442 0xd4c281406d8306 0x60e0968bca82af 0x1d0212fc2491041) (w 0x1eac03687110306 0x2e4401c455f82a6 0x200615c890a8b8b 0x1d6c3c38b670b8a))))) (q (q (q (q (w 0x4c0a987ab00d2 0x51c0a5874100d3 0x1eac388847d0376 0x5bc03681d902a6) (w 0x4b43a0482782e6 0x1c440a987ab104e 0x172c0ab482780da 0x157c3de88270f6a)) (q (w 0x12dc0b7806d03b2 0x51a036c4b502e6 0x1d040968bb700d2 0x5cc0b781d90376) (w 0x11dc09f81530f56 0x129c036406980da 0x1632034c0690e22 0x2342036c56d0752))) (q (q (w 0x12643d0415784c2 0x209e31386928abf 0x54c0b9813d00d1 0x54e1d180be80d3) (w 0x141241cc56b0b1d 0x234625a84b700d2 0x172c468490b8b9e 0x1ee447587409247)) (q (w 0x1ef43c383e71216 0xeb4429490b9246 0x234448585249247 0x23461d389088a4b) (w 0x7f2485c0fd03ed 0x128c2924ae381ea 0x2c861f3840a8a4b 0xf72592c35906d9)))) (q (q (q (w 0x28c61bb8a31011e 0x84a5c8c0f50895 0x13742d74bb383c6 0x178c33e4bc387d2) (w 0x3e40e1814c978f 0x3fc14d843c9793 0x4bc15c89349797 0x2f362538504825f)) (q (w 0x2dca5e8c1a70c4d 0x12d425d854904b2 0x2f4e1d8858c96e7 0x2f56310812b0bbd) (w 0x16325ebc12d0f55 0x2d825ecc56d071a 0x2aa5edc75b0956 0xc8447c422b8456))) (q (q (w 0x2f3c5ed87ab063a 0x99431248f987be 0x2dcc36a4bdb84d6 0xd645b44b738f72) (w 0x4ac0078b8a97bb 0x86431881e5024e 0xc843ad8183042a 0x9a4475856b0b62)) (q (w 0x57a5b9cb730e82 0x18c40928041021e 0x2dcc388821b0432 0x2dce3a0826900d2) (w 0x1d025c5c059017d 0x1e545b9872b1556 0x17241a8884696e7 0x2f865db87aa97bf)))))) (q (q (q (q (q (w 0xc2c10c847517ad 0x12dc25d85c304c2 0x23e2185c7110972 0x144c4388bdd0752) (w 0x86410b826304ce 0x1eac09682b916ce 0xf7c15a830b0aaa 0x12ac1ac87c711aa)) (q (w 0x1c445b987bd0eb6 0x11d6247846c8617 0x862438c4b9096e 0x21c43d5812d02ae) (w 0x1b520abc4b70976 0x55c295837b0792 0xc2c3bb854f0276 0x1ee45d681730e22))) (q (q (w 0x2dcc3de874117be 0x86c3e741578f2a 0x2eb406e81570617 0xd5428441578f2a) (w 0x12dc0e486b70b9a 0x2cfa438c069096a 0x172436a80e1079e 0xdc5e78be091f3)) (q (w 0x88c43880a504fe 0x1d04427807f0e22 0x2f3201bc5250e56 0x1a425a84b70b9a) (w 0x91c06e83fd006e 0x55c39588f90f72 0x1e1c3ca8b730f7a 0x12d425b8b22806f)))) (q (q (q (w 0xdc23b879500d2 0x2e4c0be81f6806f 0x103c06886b682af 0x1e5601b833506a6) (w 0x1ef41f387d10e81 0x1e542834871806e 0x1a425a84b7094e 0x39c5568bbc91f3)) (q (w 0x5c07e80f70f42 0x1d6c255884f03ee 0x4b45b347a183ba 0x2c8e3d580e7155b) (w 0x1e8400b80fd01ee 0x1d6c255884f03ee 0x27fc3d547a183ba 0x27fe2968555041a))) (q (q (w 0x171c5d782590da9 0x27fa59fc72b10e2 0x27fe3a088710a3a 0x12d425b879512fd) (w 0x2c74481497f80d2 0x5dc37a816f024a 0x1d0443887d50972 0x51c00985c482df)) (q (w 0x4b44008bb716ce 0x34413d816f0f56 0x5be01b87410eb6 0xe9c31583170711) (w 0x2e74206840f05ee 0x1d043ad84ab02de 0x61c5c4416f806e 0x2edc0a385950026))))) (q (q (q (q (w 0x1d6c255827b080e 0x4b41338263006e 0x5de1ef8bcf0f56 0xebc20882f90b29) (w 0x2d9c0bb8b9d0c56 0x2f3c3d5812d1002 0x5bc1ef83e507c2 0xdc3a0875b0956)) (q (w 0x5de096821882df 0x5bc37ac97f0f56 0x1642481c7110e82 0x2cfc3dc84070b52) (w 0x240c01b87410502 0x1c4459f87b902de 0x1adc023807482df 0x208405d8337018e))) (q (q (w 0x103417b83a3074e 0x161c2e1833507be 0x99c13b827913fe 0x12ac25b84bb04c2) (w 0x1d0443880690eb6 0x90411e8037175a 0x31e36a80d50492 0x1c4406386f50e81)) (q (w 0xd4c06280748b0f 0x153c1ec80bb008e 0x101403482ef05ca 0x2652062c0d5006e) (w 0xb9603484b5096e 0x4b410988c1028d 0x170c06282e50f56 0x34413e86b713fe)))) (q (q (q (w 0x1d0443884b70976 0x1b5411e8037175a 0x161c1ef8711018e 0x157c28340c58f72) (w 0xebc20883351162 0x31414181bd1042 0x31c2c383e507c2 0x12dc0b782410492)) (q (w 0x1a43ad84b50956 0x2cfc3dc80370e56 0x171c5e640c58e22 0x31e03484b5096e) (w 0x59c0af84910279 0x5cc0228631021e 0xce20b7c21b00d2 0x98c4104173875e))) (q (q (w 0xa1414081a1038e 0x71e3a0875b0956 0x92431381c10c5d 0x5cc16e81c70482) (w 0x1adc47c83e507c2 0x31c3dc8bc102de 0xdc3ad84ab018a 0x316395874110e2)) (q (w 0x9fc13182670f41 0x1882063c0c50e82 0x5043ea416f84c6 0x1d040ee81f7018e) (w 0x1f1c3bb40c7818a 0x31438880c71776 0x99c5e78b22818f 0x71e3ad84ab04c6))))))) (q (q (q (q (q (q (w 0x71c13f8141110d 0x7dc07d80fd01ee 0x14742d041c783ba 0x91c3dc85c70b72) (w 0xf7c0e382ef847a 0x12dc25d8711018e 0x3143a08871096a 0x20020e3c8f9018f)) (q (w 0x2e8c08343398266 0x208431083af0c1a 0xf6601b875b0956 0x5f458984070509) (w 0x16fc2e387b907b2 0x12dc130826304ce 0x85401b83df03ba 0x21c40fc81f7002e))) (q (q (w 0x4fc062874103ba 0x71c1f083e5018e 0x12dc25d82ef006e 0xf7c0628871096a) (w 0x6a422e40c5838e 0x5040fb40c7834a 0x71e0ee827f110e 0x221a177c0d1153d)) (q (w 0x1e1a1ecc261024a 0x2f3c3a040c5818a 0x724141879507be 0x141c17286b701a2) (w 0x12dc388847d0f56 0x31423b8069096a 0x12ee01b85250f6a 0x59a2afc0830bbd)))) (q (q (q (w 0x11dc034821b02b2 0x1eaa0acc4bb018a 0x85c131826714ce 0x7743eb8afb162a) (w 0xe141f387410f7a 0x12ac25b88d5056a 0x31423b875b0972 0x562255c03706b2)) (q (w 0x12ec255872b0096 0x21a41bc41598f0e 0x104457d83a30586 0x1adc1f380d10f7a) (w 0x141c172897f066a 0x1a425c84b5096e 0x5643bb815b0f56 0x1ed401b80c508ee))) (q (q (w 0x52a01bc7870a4a 0x1a615e8033006a 0x1a446a40c5870e 0x56653c864d0c82) (w 0x56e00880ff0299 0x532172ca7b070d 0xc741c344ab8036 0x12de521836c896b)) (q (w 0x275225cc2b9070d 0x18ec16e829f071a 0x149615c88d48977 0x161e2e982591679) (w 0x18be14c899306d9 0x280a318c4e308b9 0xfb41c186b7863e 0x18a432f83b48dab))))) (q (q (q (q (w 0xb2c19680748deb 0x13942aa886c8e23 0x1d0616c83b48e57 0x2f6c1f68ba7136d) (w 0x18bc28785b08eb7 0x1dde34982dd174e 0x1a2428b862f0c45 0x26dc2b984e1045e)) (q (w 0x1ddc30286270152 0x8be1d489cc8153 0x1042054c0a916c1 0x13042c7477792f6) (w 0xb7414c836c8f0f 0x2e6a3cac5e716a6 0x4b44208b67095e 0x5340cf81368f43))) (q (q (w 0xd40a441378292 0x196e32d83b48f57 0x1ed62d385690b5d 0x1e9c3cd85d31599) (w 0x1b1456787468f73 0x15bc59947bd8e76 0x187c410867d10d3 0x15bc2c748718752)) (q (w 0xa1e1438a429163 0x196e30f88710cb5 0x2df2434c24110d1 0x9a40c182190256) (w 0xd641c3831d14d6 0x1f0c3dc86da9183 0x5245b6814a8f73 0x240e17d8a4291f3)))) (q (q (q (w 0x8624bdc0151485 0xfc41348b7b08b2 0xc742ee8b7d0cca 0x12b425988de92ff) (w 0x15ac5ee82dc9327 0x7f24cac3eb07da 0x1e1a4e6c2450202 0x174c40847878492)) (q (w 0x234a533c0dd13ff 0x234e2aa84f304ea 0x138c57e81411265 0xff4436496992d2) (w 0x2a2a535c55509ca 0x2a7e3e180dd07fa 0x1432566c0e10da1 0x28e2591c4c70932))) (q (q (w 0x1c94599c5c90aee 0x2cfe391872f0e62 0xea441082410cb5 0x22c612088b08cb7) (w 0x185433888690bc9 0x70c32d82b7026e 0x6c0a68149033e 0x290a338c2fb002a)) (q (w 0x21a64bd812d10ee 0x21de15b81291041 0x18ac53d869112d1 0x8a45774969837a) (w 0x5425542298aea 0x25ee00889a48957 0x269600880170299 0x2bbe25984b10a35)))))) (q (q (q (q (q (w 0x188257fc48f15fd 0x9140fe41bf837e 0x12641634b7381ee 0x6242624ba386a2) (w 0x2eb607e869b03fa 0xdb435089470d49 0x77407b80e4928f 0x8942d940e581fa)) (q (w 0x109c57d42258ae6 0xa7a2b9c48509ca 0xbec1da865f0c6e 0x18de31581ec876b) (w 0x2ebe4ab82470f6d 0x19325ddc0e11021 0x6fa5dec3b10752 0xf3c36741bf838a))) (q (q (w 0x126422341c58f1e 0x17140a44bc1898e 0x177c31081bf033e 0xb4c3a041bf94f2) (w 0x24ac0df81468b8b 0x49c31041bf94f2 0x240c1b84741828e 0x171425b490386de)) (q (w 0x167422544b785a6 0x3ec409492b8a8a 0x27143a04bcd8106 0x7740fb8245047e) (w 0x179c33184b68e83 0x1e741fe87f4896f 0x2f3e01b87a70dde 0x146a5ebc4e31081)))) (q (q (q (w 0x1cba5efc213045a 0x2f86398872515ca 0xe8c5f1cae50e75 0x8f4571887a97cb) (w 0x208a571c4c71036 0x14a449e886d0462 0x2f0422180ed0322 0x24a426385450932)) (q (w 0x208e2e380370aee 0xdb439d829707be 0x1f1c3a2835917ca 0x19842e2493d8e8e) (w 0x13144b3868507ca 0x1a6c52d8b731316 0x131607e835906de 0x29624b3c3cf1775))) (q (q (w 0x2f9e39c8be581ba 0x2f9a3d5c0330f55 0x1cf25f3c5c707be 0x2e942ef812f0e56) (w 0xd642e389470532 0x2f9c07e897507be 0x1d14040808314f2 0x1cae53c87c7098a)) (q (w 0xe1a4a3c5d312cd 0xf843ca87ab8f56 0x1b6c4a3879b07ca 0x20c040872b0f86) (w 0x24f407e8975098a 0x13163e38a7906b2 0x9fc14081c901a5 0x34e07b81f517b6))))) (q (q (q (q (w 0x1cae06e85d314b1 0xf9c3cac3df0e72 0x2a2a262c4c50f8e 0x13143a2493d8746) (w 0x2a2e0128af0898b 0x179a578c3cf0831 0x7ec14d8af903c2 0x3f41b783710d36)) (q (w 0x2fa653c8359096a 0x18d20dfc1df037d 0x296c17d83b507ca 0x2bbc5e6836f06e2) (w 0xfc21dac35903ba 0x34c1c9866d096e 0x1d0452e85810a36 0x177c2268b0715de))) (q (q (w 0xed404085d90c0e 0x29e41ac81dd162a 0x34e26287c7179a 0x297425bc2bd070d) (w 0xed458383e50c8e 0xed61ac81dd162a 0x34a303c4e51771 0x13143e38a79076a)) (q (w 0x11342ef874081a7 0x34c07e88130102 0x7745e68aef162a 0x34e53c8359098a) (w 0x3ec1dac4b50c69 0x160c12381fd12ae 0xdbc1b88a5b0762 0x290a262c35914f2)))) (q (q (q (w 0x144c1b5859305fa 0xd640f987ab03e2 0x164e53c80810106 0x1eac2ef84b51779) (w 0x29e4040808306b2 0x164c1b689570c8f 0xd642c181f303e2 0xbf426141f1898a)) (q (w 0x91c58985938b2a 0xe4c28d47418d0e 0x109c2728baa9773 0x2c1c3a04bab8aaa) (w 0x13141b581f114f2 0x165417e83b48e83 0x1eac0fa8359045e 0x7c4577836b0e82))) (q (q (w 0x34c262808306b2 0xb723a0ca790f8e 0x29e41ac8b07096a 0xec40de887097d7) (w 0x9fc5ed83f090e3 0x18ac311866510e2 0x188e1d8838d075a 0x146c26180eb0d01)) (q (w 0x29e425a86228d03 0x3dc0fa835915de 0x2bbc3a0836d0c8e 0x34c3e384c503e2) (w 0x13040df41f186b2 0x2df42118afd0a36 0x2fac16c8393070e 0x1eac5f480830102)))))))) (q (q (q (q (q (q (q (w 0x7c407e847312ea 0x34c3e38a7906b2 0x6fe096846081a7 0x140a0f8c0010769) (w 0x29e431a43b58656 0x110a262c01908c3 0x1e543a246238a5e 0xf9c3de46478f8e)) (q (w 0x1f1c32387450e32 0xfb437a464781a6 0x296c39483a3167e 0xd641b7837105f6) (w 0x1d062d6851a8deb 0x2f3a37aca790de9 0x168c2cf81991472 0x1e3a3cac5490aee))) (q (q (w 0x15dc2e387951472 0x1ef624284428f2b 0x1e9c3d88427098e 0xc840df85490f2a) (w 0x2ccc3c941bf863a 0x6fc5b18b610f3e 0x70c3ad89c4837f 0x179c00d8015029a)) (q (w 0x7c431582dd0d22 0x250c4b2875b87da 0xa5c0df82690306 0x7943a08942837f) (w 0xfb41ac84b68e83 0x6c00a814890e3 0x1bd24b2cb670bce 0xbec1d18a5b037e)))) (q (q (q (w 0x29e41ac836f06e2 0x1bd654f8798837f 0x4b40f687410eb5 0xfb431582dd12ca) (w 0x6fc3db81f10dea 0xdc452d83a305f6 0x6fe53c835906de 0x4ac3adc03311f1)) (q (w 0x4ac3ad8386953f 0x1b0a3adc60b0bba 0x2cce3918b3f079e 0x10c26ac4d50239) (w 0x122405284430892 0x2ccc0c18727084e 0x88c0df807f052e 0x37439285450aae))) (q (q (w 0x34c39187c70c8e 0x136c242846e9667 0xad410c8b7b024a 0x60c393838704d2) (w 0x2ccc1b683a3167e 0x34c32383590e4a 0x2cfe09682bc9667 0x18cc54f89650c7a)) (q (w 0xb6c25d829f0c26 0xe1c00c8a7905aa 0x2a7e06987c706b2 0x145b38b3f070d) (w 0x1994333875b0c86 0x29e41ac8a9f07e2 0x12d400c80d30f8e 0x191c54fc1bf06b2))))) (q (q (q (q (w 0x18c259fc7c701a6 0x85c10c851704ce 0x1e543dc4631825a 0xfc433386730c62) (w 0xe1c1c683a3063a 0x191c59f835906da 0x2302318cb330f8e 0x64339c2691286)) (q (w 0x26940e185e48f2b 0x12bc2708b6b0d12 0x2dec0f1812b024e 0x9a453c82150432) (w 0x9a44a181830f73 0x2a7c0dfc1bf07da 0x23063e380d30c8e 0xdb437ac3a30de9))) (q (q (w 0xd640df86311182 0x6fe3e380d30c8e 0x5e2318c4270f79 0xdc1834179806e) (w 0x1ef601b8888860f 0x2262444c0371165 0xdc3fa4899806e 0x21ce01b88728feb)) (q (w 0x2a459c037127d 0xdc4ef400b806e 0x24fe01b89e89183 0x2c2a4efc0371409) (w 0xdc57949e9806e 0xde01b88ac940b 0x22b609f8583037d 0x21254fc1e317bd)))) (q (q (q (w 0x2daa579cb6712f6 0x2cce00c8b0b94f2 0xbd4208827b00d1 0x4ac0f883870432) (w 0xd643ad863f1666 0x160c3238a7901a6 0x22b43e383e107ca 0x146a3adc01906d6)) (q (w 0x98c59d828d0cde 0x1403c8943070e 0x160c32383590eb6 0x22b41f083e707ca) (w 0x15544b9466f8f8e 0x146a3adc7bb0f52 0x27142ba82830422 0x2e74579895b92b6))) (q (q (w 0x2d4c31585ff03da 0x19bc1b684070756 0xf9453c80d306b2 0x22b41f3875b07c2) (w 0x1f1c1ef85830c8e 0x2e744ad89648cdf 0x2d4c31581f103da 0xdbc1b884070756)) (q (w 0x29e41ac875b0cde 0xf942c1864707be 0x22b43e383e107ce 0x29e44bd8b6a8cdf) (w 0xdc41d5886892b7 0x2d9c400895b06de 0x191c456866f025a 0x29e406983590b06)))))) (q (q (q (q (q (w 0x20064ac87b68cdf 0x21a62fd860f0211 0x7a2456c1870211 0x183c212851b044e) (w 0x2f6411788ad0c12 0x191c4ac84c50726 0x1eac002801906d6 0xd643e380d3096a)) (q (w 0x18cc212851a83d3 0xe4c5b2829f00f2 0x29e43e38359098a 0x12d40f480190c8e) (w 0x7a61ac873f0f8e 0x12dc3d58b6d0189 0x1994333860b0c86 0xb5417e889107e2))) (q (q (w 0x1f1c1ac81e905a6 0x641b5864701a6 0x17dc25a861e83d3 0x4042873f053f) (w 0x29ea212ca79000a 0x29e41c3860f863a 0x2e9c2d84633884a 0x146c5b58211134a)) (q (w 0x3ac09586910e82 0x2ef42ff8af30c56 0xd644ca856b0762 0x1f1c1c68a7901a6) (w 0x34c2928b6a8423 0x4b4438464394f2 0x1a5a3a0c9650c82 0x7c43a048718016)))) (q (q (q (w 0x29e41ac8995177a 0xec43e383ed07d6 0x256e09480688e83 0x17b42f585e50c7a) (w 0x51c0a68039070e 0x256c0a545ed8f56 0x2140028039070e 0x18f42f185f10bfa)) (q (w 0x17b408486090c22 0x1654068824904fa 0x131417a82fd0822 0x1f1c1f083e501a6) (w 0xeb44be866f1002 0x17b61ac8adb0032 0x51a2f8caad0c85 0x9242f281090252))) (q (q (w 0xbf430589c50b2a 0xfc45b086650cd2 0x29e406987c703d2 0xdb400c897d0bda) (w 0x21a4042410986b2 0x51a305c0050f56 0x184c31388ad037a 0xe1c28d84bb08ae)) (q (w 0xe4c5ec807916ee 0x7a4084864305aa 0x17b453c80d30f8e 0xd641b6801912fa) (w 0x4263e38359096a 0x7a61c3831d16c1 0x17b453c84bb86b2 0x18f61d887c7071a))))) (q (q (q (q (w 0xfc2084c73f0212 0x188433380eb1772 0x1e45b3812702d2 0xe1c18e860b16d6) (w 0xbf45b0460b94f2 0x182c124822f0b2a 0xc742f8897d0bda 0x34c1b68019070e)) (q (w 0x1f1c1ac810914f2 0x29a45c541098c7a 0x45c08d80e116ea 0x8f410685cd0da6) (w 0x255c0ed854d0746 0x1e7c3c987bb12b2 0xd64084872915de 0x19bc3e383df01a6))) (q (q (w 0x51a084c5ed00fe 0x2f6c0e482491456 0x24ec01c826b04ca 0x146c22b845511f2) (w 0x10943218079070e 0x2f7431983ed0c56 0xd6406983eb0ad6 0x4244ca85f30c26)) (q (w 0x196a212c7c714f2 0x10944d281bd0386 0x29e41ac84c506da 0x1f1c1f683eb0bda) (w 0x1cfc084856b17ba 0xdb42578210884b 0x9a43ca81830b62 0x4241f6856b084a)))) (q (q (q (w 0x7a2084c7c706b2 0x1f1c52d821194f2 0x4241b783b11662 0x19c41c3442586b2) (w 0xec41b881f11662 0x1f1c0848a5b06de 0x18d222ac35914f2 0x29e422a842507da)) (q (w 0xec43e38a5b06e2 0x1cfc1ac810906de 0x11561338624884b 0x296c1b8874103d1) (w 0xd641b783b11662 0x29e43e38109084a 0x83408d866a8213 0x76c2a6823d011a))) (q (q (w 0x2bbc3cf89570da6 0x34c1ac81090e52 0xad42b941098cde 0x642f883870f5e) (w 0x191c1ac836f06da 0x6fc1f387c30f4a 0x424337813f0f8e 0x4b45d587ae884b)) (q (w 0x17b63e187a5024a 0x2bcc1b881f112c9 0xeac5a985ff0bda 0xf941f383e1084a) (w 0x42432387b7037e 0x34c3e383590cde 0x51a084c13f14f2 0x20840dfc8771302))))))) (q (q (q (q (q (q (w 0x1eac1c3831d14f6 0x16542b784370982 0x29e43e3822f0b22 0x4241ac836d08e6) (w 0x146c03c8b6a83e3 0x2f6421b842d0f56 0x4da212ca790726 0x4400b8bcb0846)) (q (w 0x1892000c0850002 0x130428d81e7037e 0x46211843b0b0a 0x52c0d482ef0071) (w 0x189c00281291266 0x2714124808502b2 0xa6c0f885ef0bf2 0x2e9416e862b12fa))) (q (q (w 0xf841d68adb1662 0x34c3e3835907ca 0x4a6084847314f2 0x4de53c829f0109) (w 0x8442b589491121 0xa6c212813700f2 0x1f1c1ac87db06da 0x4a4084847301a6)) (q (w 0x56653c8b608297 0x1f1c1ac84b5071a 0x4240a5812908e6 0x444d084388253) (w 0xe340f441bf8846 0x17e430b800083e3 0x7c61ac81f08003 0x14315801114f5)))) (q (q (q (w 0x24241724011870e 0x2f6c28d85b103ce 0xd6400880f90862 0x11cc1f6862b0ad6) (w 0x29e43e3838d0212 0x6fc53d4011800a 0x441b88079070e 0xfb43158359000a)) (q (w 0x52c1c6810908e6 0x463e38a790252 0x146c2c782410c39 0x177c3d58431086e) (w 0x4400083710536 0x4a41f6856b0c9a 0x1f1c1ac814b071a 0x4242398a7901a6))) (q (q (w 0x2c045b040018e7e 0xe1c096860e8023 0x29e41ac800516ce 0xe34084800108e6) (w 0x4405441298f8e 0x11cc53c87c706b2 0x7a2054c1090002 0x29e41ac829b0ce6)) (q (w 0xeb4084800108e6 0x60a587c7071a 0x56c0de84b50151 0x10f43d5842316d6) (w 0xe341d68a7901a6 0x41b881290f8e 0x162c08484c106b2 0x5c09b40a98296))))) (q (q (q (q (w 0xe3423980d30152 0xdc40a581290f8e 0x2a608483590002 0xdc4054896b026d) (w 0x52c1c681290002 0x11cc06987c706b2 0x3845bf40018212 0xeb43c986d306a2)) (q (w 0x44da895906d6 0x4243e383df06b2 0x143d084b68003 0x1a40d086248153) (w 0xe1c0f1821901f2 0x2c5409587ab025e 0x18ac32080a90bbe 0x1a61f283e1174a))) (q (q (w 0x4bc3178bcb0f41 0x29e41ac842313ba 0x272436240a98212 0x8a428d41298e8e) (w 0x1e44b48a7b0846 0x29e43158b33070e 0x4dc0028084826f 0xa6c14c8ba50bf2)) (q (w 0x34c1ac836f06da 0xf94000810914f2 0x4de3e383e107ce 0x4dc1d181290e31) (w 0xf9c00080d30e8a 0xa6c03441298f8e 0x42453c87c706b2 0x52e09b83ab0252)))) (q (q (q (w 0x1a40ad896d12d5 0x18ac342814b06e2 0xf8409481370756 0x29e43e3835907ca) (w 0x297a034c0010212 0x2c34641298b92 0x1b141e789fe826f 0x1ce4000874501ba)) (q (w 0x1a40ac414b80d2 0x4241ac836d0532 0x19da0acc7c7063a 0xd1c19e815b8016) (w 0x1f0c0ac838b14fa 0xe1c03480010f32 0x1a400086f506b2 0x171c12b87f482b3))) (q (q (w 0xf7c0548791037f 0x1bb40ac814b0f8e 0x1a43cd80d30e46 0x4bc5b38b6a83cf) (w 0x25c2108ca79025a 0x1e442aa822989e2 0x27241eb8b970422 0x79c1c587230d9a)) (q (w 0x1f1c1ef80d30f36 0xdbc0ac814b00d2 0x4241ac836d0536 0x8462e48be483cf) (w 0x1a3a14fc0dd15e1 0xf7c39542e58016 0x564212c7c7068f 0x172420c41e783ce)))))) (q (q (q (q (q (w 0x1bb41ef81be8863 0x299c39187910f36 0xe3405480d300d2 0x52c0ac81e70746) (w 0xa6c33940698f8e 0x52c03487c70212 0x2a43dc83708153 0xfb413481831286)) (q (w 0x1f1c1ac814b00d2 0x210439f406981a6 0x4243e383df0eb6 0x403487b7095e) (w 0x12cc552873e8003 0x60348001095e 0x2c1c034c1dd1629 0x12c2538ae08153))) (q (q (w 0x12c477875281a7 0x126c2a68a3e8213 0x132c223414b8222 0x1a72086c49b021a) (w 0x1534102892f047a 0xb541f841598222 0x2c32441bf85a6 0x12de087867e83cf)) (q (w 0x2834459456f840a 0x17b613a8a608b17 0x14b410485ef90e6 0x15242bb82570b16) (w 0x17ce13a81788be3 0x14b40858a8f1165 0x182e2a48209040a 0x2a2307c51d1019)))) (q (q (q (w 0x25dc14140a986b2 0x295c312461384ce 0x18ce309861d92fa 0xb2a31ec7150dfe) (w 0x12c253864191de 0x18ac31e829706b2 0x419a82f50812 0xdb44b183e107ca)) (q (w 0x257c324464386b2 0x1b7436086a7140a 0x11425389968c8f 0x199614b86ab0cb7) (w 0x146c2ba84c10b29 0x4d422b8625098a 0x2d9c133826304f2 0x21400281e51286))) (q (q (w 0x2e9431585f90c2e 0x199e00c83e107ca 0xa5c14c865b0d65 0x19ae026802e8cb7) (w 0xad432d86670cc9 0x344323814b070e 0x7bc3218411019e 0xa5c4b1807f0002)) (q (w 0x190e3ed835906da 0x2c4c3068437020d 0xbf42898ba503ee 0x1bf412385950b22) (w 0x68414046478e2a 0x1d14123861d050a 0x187439746658e32 0x258c33280a90c26))))) (q (q (q (q (w 0xb74315861d8fb6 0xf841f282f50812 0x10261ac836d12c6 0x1b140eb895f0d19) (w 0x199c1c346658d56 0x1994337c0a90ccf 0x258c1f083e505ba 0x344067835906da)) (q (w 0x1c6456387448ccb 0x165413c85a88ce3 0x1cbc34ecbdd0ce7 0x1bd61ac836d05fa) (w 0xb2c0eb89530521 0x126c02583531086 0x2b1c3d286d90d76 0xa6417e86710dea))) (q (q (w 0x6432382970cca 0x33c1ac836d12c6 0x190c204841101a2 0x18f2204c7db0002) (w 0xf841f2862b0cce 0x2f7433984108c7b 0x1c5431e82f505fa 0x258c0f7821b1062)) (q (w 0x130a31ec35906da 0x144c58981f7086e 0x1d1433882470b22 0x1a1430e866f1062) (w 0xf841f282dd0c56 0xdb44b187db0c7a 0xda30ec00106b2 0x15542728bab0ab2)))) (q (q (q (w 0x12c1a981d70e22 0x1e9435d849b021a 0x33c06886f5158e 0xbd417e84110ce2) (w 0x18f4323861d0532 0x258c1ef80010812 0xd641b68019052e 0x199c31944098fb6)) (q (w 0x1d140ac873a8c3b 0xdb417e869c8c87 0x52c3d2464786b2 0x199e28981f68ccb) (w 0x19be28584e50e21 0xf841f2862b0c39 0xa640ac87a68c3b 0x1fc0f7863d0c3a))) (w 0xd641b6829712c6 0xacc7c30e2e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(3,1805979735667294212),(5,119860593524869),(6,1278084),(8,17614218290707897049534109230584750124),(14,6789194545579405975685),(19,108313439240333),(27,1040433780048076967),(31,959381083127947397),(46,515044718053547161499015979150),(51,113260906021007),(52,391858251249393671),(54,68726725238869),(75,6936804533563372576901),(78,7859141737249454235781),(79,1121523314164293729),(84,123615875171906914477318165),(89,5152356035465265054677792078405787),(98,807168341448905568882312740905),(99,468430992672546863),(105,15101100201),(114,172881056005563541084963187352185109266436),(115,144296340263207871467024384530026814652420),(116,2150158273189152981948456065581074),(117,218259904036963),(130,468429893160902701),(131,10773348923201055662084),(132,123706400235602),(134,125907236135081),(142,810742502202318980),(143,1026915284316102788),(144,1026919682362613892),(145,1026919682631049348),(148,1148557008301703388),(151,4464575992130506661895),(154,10847144907794660253702),(155,119860593524790),(157,11678318759),(158,15436464295),(165,8449491592453157101716),(169,6936696433976766726237),(171,2028404386586195586889184733970438),(172,23204148632908469826867997262436034701032323088405),(173,1135026966690889852),(180,1806001728584532012),(183,14610298722576773791788),(185,563003284902903825),(187,56629010030633),(188,102266259734690),(193,69825901027369),(199,1153052362061512877),(223,1576329145255452749),(226,1139536064882180192),(227,279256165937225769),(243,981897982156013608),(244,2555846082366163931532538006831170),(246,222108194734179),(248,2555846082366163945043337090269250),(258,846777897163456660),(263,69827377741886),(264,140204712927454),(274,69825297096763),(276,9408979023553030242511),(277,155037179830299),(279,68725584339004),(283,16711950520),(284,17046970494),(294,37480611392548597437677612),(299,140204712566957),(303,2535563670948496279326199804018734),(312,38085074311363111413989420),(323,3689691126247949647876),(326,216060880781411),(327,13221773444),(328,13355991172),(329,14161297540),(330,1859716),(334,1459212463857246212),(335,1153060607929073821),(338,112713230590085),(345,1026937276964839556),(349,1468220762757849127),(350,1468229558850871302),(352,15436726471),(366,15053020595190753755202),(368,13758644356),(370,1035947774888738918),(371,13892862084),(373,68723637919792),(374,14698168452),(375,53330475032593),(376,119860593524899),(379,53332622811168),(384,8560316187477793636484),(387,9445746390018014355616),(388,8744801651410431770822),(389,99517145022612),(403,77380624464302782478155950),(406,15436669071),(412,468430991934283783),(419,16980385887),(429,53332421550148),(433,1121523864859746468),(435,14631469267),(444,120960574849172),(448,1130537661654278292),(455,772470550095933517331647990608296416822087462681416089604),(460,12950091770787864870978),(461,311992929939422362203222278210),(463,1121531562716471465),(473,262472305979671137239970709570),(474,9445795942808659026119),(492,105014568083509),(497,69825498669118),(505,936835043887792261),(516,347129887497107681172627684403083205075029),(530,139103321120853),(535,4501496501875354517541),(536,9408979012007554154656),(547,1062977070777794724),(550,1823994134176776196),(554,14905446627756328017964),(560,32040223973969267557703684),(561,616568497283720817802066059390),(563,1135011022027194523),(564,136900540342420),(567,1071984270166769830),(569,563007134804648013),(570,1108016365720846502),(597,468412297619251205),(602,52232641462351),(603,1144013822497169534),(604,56630687973383),(605,2555846082366163931532538208157762),(609,1639370194458083372),(610,32040223973969267557703701),(616,77380034150470326601253037),(618,76473302878739515617616004),(620,1135037413527748780),(624,1648378493358686254),(625,1648386740299874350),(635,1144045712428351662),(639,77682671420237203461447816),(640,1842030525804879918),(658,56630687997959),(684,1148553160883421371),(687,119989023840511190087385094),(688,140204713124024),(690,120960573808661),(691,140754200363192),(695,76773726350062515966345342),(697,140203236565190),(698,14905536733288342437946),(703,9408969982265559056532),(704,224307217989731),(707,9335178535359395307677),(708,572025875844210736),(709,77380661420849020724936866),(713,110016861721360227189096492),(722,1153060608667254972),(724,8254898231),(731,1144006670839177256),(735,1153061708313116862),(736,1144045712428294318),(738,1567320846489067599),(748,1751936540138848260),(749,1121531005711491109),(750,1769950938648330244),(751,1787965337157812228),(752,9187541525778134745284),(753,1751958533056086060),(754,1769972931565568044),(755,1842008532686258180),(756,623995531137845708197954158756),(758,140754602934447),(759,77380661434346623252996258),(760,633902378470167534939766276244),(761,1148522920823586978),(764,3252501),(766,3318037),(767,3350805),(768,3186971),(769,3318043),(770,3350811),(771,1153061709118496958),(773,42540468506031001307075497059574628500),(774,3252517),(775,1112492474403037332),(777,3691372576),(779,3252519),(781,3350823),(783,14352044320389790793794),(784,1783483730447679532),(785,9261364533069216522436),(786,1819512527466643500),(787,1842030525603495980),(788,14794766178158820032578),(789,14942340130748496445506),(790,1139527817807437981),(791,3837377684775725842509),(792,1099008066954502340),(793,14905532219791029755936),(794,262473514794756239832709087236),(795,262474119626695511910847709250),(796,4021840609817492029444),(800,8560226106684992053330),(801,5111652548232887000719800272650294),(802,3318087),(803,37782326455726626260312097),(804,11275370536),(805,140204712976574),(806,14610298737421724516418),(807,12147925076),(808,140204444541112),(809,14757962780698666025018),(810,32039854998555396720312336),(811,3318097),(812,15053110685878018850874),(813,68916077389842123378434064),(816,3318109),(818,623981023954209838955053940836),(819,67623992074276),(820,3318111),(821,59243416400319521383055493),(823,5192928278080235438456144915472520),(824,1135006069392375862),(826,15301902436),(827,16912515196),(831,17046732926),(832,302090316577803481804960055340),(833,3285357),(837,1652857348336697348),(838,1081398),(839,15436120166),(842,15033466976),(843,12080676916),(844,9664757776),(845,3984965149811403989012),(847,69218862368708617372147772),(848,3984965149812410720297),(850,3837377668281373466665),(854,138548934582325),(859,572025878461669447),(867,2150098844208105591415719610859524),(874,572025877991931983),(880,572025879535558743),(883,125908377272456),(897,1117012568181407864),(904,574473699137772625688639185032),(910,15369773189),(921,77380587633871627382128813),(933,14228160596),(935,1081430),(937,123708347064456),(938,9445881513402213130416),(939,9445881513402145570985),(942,1121497474097553572),(943,98966516506685),(945,16644079736),(947,140202833838287),(949,990909026882715780),(955,31435797989182994966487072),(963,68727664844845),(981,3837314625581896466439),(986,626471413061253009550160543838),(990,1139514621251829917),(994,463924093772251215),(995,6308946005),(996,6383316631413488566420),(997,68726255427661),(998,69825297276990),(999,101166412464276),(1000,8523595831),(1001,1013432525396541492),(1002,51682885427238),(1003,4161200181),(1004,9445881522748330311893),(1005,50583374045204),(1006,117112082702469),(1007,1067452076055625780),(1008,9187586568371679174825),(1009,134702322122872),(1010,495453140528439366),(1011,120960574963893),(1012,51682885673030),(1013,140754200461496),(1014,9408695258289840373902),(1015,136900540366996),(1016,1153058410315186389),(1017,101712879058984),(1018,9445881510652762488994),(1019,140754199969961),(1020,9003074083391570215081),(1021,69826371108947),(1022,139102516822221),(1023,9445881522748867313852),(1024,16912310364),(1025,69827176415287),(1026,8412724170455587283040),(1027,17181909176),(1028,101715295535144),(1029,9999908916),(1031,120960574922900),(1032,140752589652128),(1033,30240126828564),(1034,136905774579798),(1035,136905640345652),(1036,81919253856308),(1037,1153060608197492924),(1038,139104663568468),(1039,1143996227424780340),(1040,262470492037476332793191841836),(1041,1148557008570138820),(1042,1121531563521540265),(1043,1652879341253935148),(1044,9003002017000365129797),(1045,9445872513898734067869),(1046,12818186272),(1047,101710597357608),(1048,101708449873960),(1049,101716167950390),(1050,1153060607593390268),(1051,1153060606586618013),(1052,69827377856572),(1053,1044936279962443912),(1054,1153060607592603709),(1055,47834460618772),(1056,495452590638030889),(1057,101166412488840),(1058,382843355748802580),(1059,140754602959056),(1060,1044961022799683748),(1061,9445804950007913750725),(1062,69825297309758),(1063,32989040254996),(1064,117111746961556),(1065,69827377725500),(1066,1121512867863625780),(1067,136901613240372),(1068,69822679760934),(1069,9371900798748634554406),(1070,101165808459909),(1071,9335097462319832473764),(1072,127557644689544),(1073,68725651243059),(1074,13540387581146570522690),(1075,274854729019115366590001463342),(1077,4685936918815998140457),(1078,9445881522749001547998),(1079,262473817100029646078455365636),(1080,981897982156111924),(1081,1139514621721690274),(1082,9002970490152766119957),(1084,32989040255012),(1085,77380587570812985120686244),(1086,554002134774620196),(1087,572010484829143110),(1088,53332488618001),(1089,76473561146694288360972484),(1090,4058752127206357917734),(1091,34088551882790),(1092,851279847053607069),(1093,604186074354943536038968729682),(1094,3837377660034230853670),(1095,32988100558865),(1096,69827377856604),(1097,69822679785510),(1098,77380034150464824210858076),(1099,68723033915412),(1100,77380550686333686760734924),(1101,12416589991),(1102,1148555905367113890),(1103,68723033899040),(1104,114905475416096),(1105,69827377725493),(1106,486445941139071012),(1107,572010484829167686),(1108,38387896255756103330676780),(1109,563017029805252677),(1111,68726725247027),(1112,8389492795),(1114,68725651431484),(1115,563000536661000252),(1116,141303955308668),(1117,1148538865957093533),(1118,604183654732200676539210301572),(1119,66497856775238581375606917),(1120,42540427923887284169272374888295268514),(1121,9408965480865357799581),(1122,117112082825397),(1123,69825297104947),(1124,572008833883758630),(1125,1157562005512503348),(1126,936841641964216462),(1127,1148553160883396798),(1128,21104030009139818081447655068085469228),(1129,1153061709319823535),(1130,5839167558),(1131,3691421734),(1132,5570486310),(1133,47833453879334),(1134,572010485164728352),(1135,68727664902197),(1136,69825297080375),(1137,563000534983155732),(1138,136905708339381),(1139,140754200363177),(1140,1153052362061488304),(1141,69827377741879),(1142,1121531562716471480),(1144,16912752764),(1145,572025878663061559),(1146,139102516822173),(1147,13355376725),(1149,563017030140862524),(1150,9408839390520346411162),(1151,7674638264415596716168),(1152,66497856833787026402869393),(1153,247613700556306142509884555268),(1154,9002857885867424759829),(1155,1121531563521908920),(1156,314470321470415540720478142508),(1157,454896551270432809),(1158,136905574113464),(1159,9002839869819446362245),(1160,1153045214430601376),(1161,1153060607928934560),(1162,9445872513900344090685),(1163,140752589545632),(1164,9445746390018416705693),(1165,9076870067985174544455),(1166,136904701681848),(1167,136904701649080),(1168,4949452701291341344343972727504932),(1169,572025878663045180),(1170,8117414171977224265876),(1171,465521072037195040879723323460),(1172,1153060609606852796),(1173,76473007717346079250292900),(1174,1022420481855627428),(1175,1022418282630906004),(1176,9408911461862038323366),(1177,495453140528439334),(1178,544992186539229222),(1179,127008694124680),(1180,9002970490149545255045),(1181,69827377872958),(1182,123709957603421),(1183,77380587633839737786450082),(1184,9445881522749001416894),(1185,4161200147),(1186,563003286044188704),(1187,16980385949),(1189,77380587633871627382005948),(1190,69822679752751),(1191,30239925542919),(1192,1144034165945630846),(1193,7674638256169058181253),(1194,121501739794452),(1195,16912310332),(1196,8389484636),(1198,68725651243067),(1200,69827176046639),(1201,6174711875),(1203,140754468741277),(1207,3099395315889445421062),(1210,58830852235300),(1212,68725651152941),(1213,468396903785209861),(1214,8389361723),(1215,1947346557761475259206603328503812),(1217,486445941273698340),(1218,3837386691975785865248),(1219,9445881511203122577584),(1220,486445941273698372),(1221,468429892825489444),(1222,8523702366),(1223,69825297104955),(1224,8523595835),(1225,8389484597),(1228,12684083232),(1229,4685909891720273322016),(1230,563017030409003053),(1231,69827377455136),(1233,1613989),(1234,468400752277233669),(1235,1026940575633997924),(1236,123314455468331288261861442),(1237,1148555359436914878),(1238,1148557009576755388),(1239,1148557007965880501),(1240,68725181653069),(1241,9445795929612170174575),(1242,58830852235332),(1243,69826370846779),(1244,9445881522749001441487),(1245,932341890627543180),(1246,995412625301930000),(1247,8560316187477793742984),(1248,1837529677708247086),(1249,1026917482600996964),(1250,1819512527466668073),(1251,69822209974304),(1252,1148557007965823133),(1253,119860593524822),(1254,55528894341140),(1255,563005484933161020),(1256,68723436609568),(1257,9408947493957323702462),(1258,50583642480708),(1259,9335169515514481582200),(1260,468430992873914404),(1261,1071978770998018190),(1262,463926292258414633),(1263,633902378211985201891961487505),(1264,136354073288824),(1265,76170591772475986719899784),(1266,1153060608197230779),(1267,1108012515215138985),(1268,633901773896676362166604251298),(1269,1148554809681100897),(1270,633902378211985201893505482950),(1271,1098981675520925859),(1272,9261364504478491115668),(1273,1134960438653132854),(1274,68726725247067),(1275,9076843046387410583720),(1276,9408974512256620175567),(1277,8560316187478465282246),(1278,136905708437688),(1280,140754200477940),(1281,69827377872990),(1282,9408654726442077364369),(1283,981901280825409620),(1284,1153061709319676109),(1285,936844940499099788),(1286,1153061709118619823),(1287,140204444647656),(1288,604181540181999570305777287332),(1289,68722698330144),(1290,4021863141561068068946),(1291,3837386693622704234528),(1292,269901155104287026273338302525),(1293,4021863141561068118101),(1294,56628540227631),(1295,56628540227591),(1296,468430992672694351),(1297,32988368994321),(1298,130300517253180),(1299,1148553160413692102),(1300,9187550532977523703905),(1302,8117526753722108256404),(1303,9002857884217955917981),(1304,5111783788012525185950839473799364),(1305,101167217770629),(1306,9335178535360133865692),(1307,122601385640006),(1308,1153060609606852828),(1309,140204444549304),(1310,8449455563656138211476),(1312,1044942874816946247),(1313,30225949706249592599789572),(1314,62870636653085369849487496),(1315,9003056068993060610221),(1316,125908847075538),(1317,9003074085041173471396),(1318,1121527164602982497),(1319,1099004217925476562),(1320,9445872506202488479932),(1321,1153051262550024368),(1322,563003285842878496),(1323,68725651120160),(1324,140752589668512),(1325,52232909922324),(1326,56628540227625),(1327,140752589668572),(1329,139102516387973),(1330,120960574529669),(1331,16980386012),(1333,1153061709319823585),(1334,9076870068535266394319),(1335,1148545463832297679),(1336,1031427680908943508),(1337,1153061709118496990),(1338,69825498636355),(1339,549493036112338997),(1340,67),(1342,17114603728),(1343,125908377288852),(1344,1067452079008948356),(1345,8449568142649491169340),(1346,1153061708313141438),(1347,140754602811582),(1348,9335178530960543547549),(1349,98967322140813),(1350,136905708437673),(1351,140204713099439),(1352,69823015346224),(1353,17181712591),(1354,17114800372),(1355,1153058410180960485),(1356,140754200461543),(1357,69823015346208),(1358,68723637919776),(1359,441397847418920998),(1360,136904768757944),(1361,140754200477925),(1362,69827176546359),(1363,9335151507164830122148),(1364,8523276338),(1365,8523276341),(1367,81917643235378),(1368,127557241962632),(1369,70126110207823037835837572),(1370,1148541614937571488),(1371,73752924434039987816964244),(1372,9445795942808658780335),(1373,125908847075476),(1374,125908847075509),(1375,13960249513),(1376,9445804952206936891567),(1377,1013430876397756576),(1378,9187586568371612090537),(1379,68726725247029),(1380,68723033915428),(1381,7563957791726800871560),(1382,126458938007654),(1383,1148557008569802909),(1384,1153061707910340784),(1385,1153051262549876912),(1386,1062977070777794597),(1387,9445795942808591663279),(1388,1044962121103302792),(1390,9003074085041039106244),(1391,70126147096801536703266948),(1392,127558449922184),(1393,77380587539282838314983444),(1394,140204712960220),(1395,1648386740299874343),(1396,139104932913336),(1397,959367887847833764),(1398,626473226745202394264494555204),(1399,7181320242),(1402,1040432680737775752),(1403,8449455565305607004329),(1404,15053034108739421585474),(1405,9408911461862038323398),(1406,544994935452770340),(1407,140203236311206),(1408,2576128490155799620174094440783916),(1409,604186074354943536044875022504),(1410,8560118008751278293128),(1411,15089819494550180372486),(1412,563003285440069692),(1413,234198726703366148),(1414,170161456337575601869779096912309474443270),(1415,1157562007659970644),(1416,15053110685878018891834),(1417,563000534513369133),(1418,391858251249369095),(1419,69825498636343),(1420,136905774579814),(1421,69825498636373),(1422,13355434071),(1423,14965989458),(1424,572010485164728400),(1425,1153060608197394608),(1426,50583374045252),(1427,9002961468658854166676),(1428,140754200363189),(1429,9335097462319832539309),(1430,17181909173),(1431,1035953266741813289),(1432,563003285574426644),(1434,17114800341),(1435,140204444541154),(1436,563003285440184340),(1438,77380587633871626576560285),(1440,7674633757517434462344),(1441,1153045214430617760),(1442,2515281262251981731508037960171586),(1443,114905475432480),(1444,127556503273543),(1445,9445872504003465158832),(1446,9445881522749001416767),(1447,8486529173794392449040),(1448,454893802491289620),(1449,123314344747336099095494722),(1450,1153060607123431581),(1451,56628540252201),(1452,454892702778163205),(1453,1153060607526084765),(1454,33539064520742),(1455,9371702663459204046949),(1456,311992929976338370547801489474),(1459,3691298835),(1460,563017029335531597),(1461,2435204416456364179460),(1463,14315123789751604518916),(1464,77078245480481981489201327),(1465,29140078370836),(1466,9445746397714998100125),(1467,68727664771117),(1468,69826371084375),(1469,69826370846775),(1470,30830486412040401280090116),(1472,2576128491667288936085707345477676),(1473,252559716987521837668862312452),(1474,1035953266741813302),(1475,12876304794493026664514),(1476,262463237744553761983627837444),(1478,1639378441399214124),(1479,1071984268623061157),(1480,9003074083391570214949),(1481,2028404386586195586886435954900998),(1482,572017631654699070),(1483,1008926177124515936),(1484,1153060608801571021),(1485,262470492037476332790507159556),(1487,9445872504003733618864),(1488,454892702778335252),(1489,125909182496964),(1490,119687567288493311217205314),(1491,1648378493358686257),(1492,14765695109),(1493,140203236565158),(1494,901257829137542566309928443924),(1495,16912310325),(1496,463904850171043881),(1497,34088820334630),(1498,140754200338616),(1499,3837386668332997222408),(1501,140752589652125),(1503,549493036447842323),(1504,139103590449316),(1505,572024229798355023),(1506,74357719601440902301991080),(1507,1643872141999194156),(1508,468429889603969032),(1510,382836208453361669),(1512,15089936610131060293671),(1513,563017030879060045),(1514,17613609726801645310645872814238875652),(1515,906210193720700407676339077161),(1516,68726725271643),(1517,1819524075560099884),(1518,563017029469773901),(1520,8117378109642684268596),(1521,1148557007965159478),(1522,17181712606),(1523,1148556999643619382),(1525,2150170653798582344836374688079878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc405489a9158d 0x10243e1874702b2 0xd641b687db0002 0x5661f283e112c6) (w 0x437f81090e71 0xd6425a410986b2 0x178c13382188813 0x2145b585f7006a)) (q (w 0x160631385808c3b 0x146c133842d08ae 0x187403c894316ce 0xe4c5ec8b77070e) (w 0x42430ec40916c2 0x7bc53c815912fa 0x1f6c1ac836d0032 0x18f606e87ce8213))) (q (q (w 0x408487150f32 0x19ce3ed807f02b2 0xfc432386690c65 0x1994319c2d505a6) (w 0xa6414b807f0c86 0x1bfa321c35906da 0x19cc32187150c66 0x190e3ed81590002)) (q (w 0x8f410685370891 0x1bfc088854d0942 0xbf4319873b0b2a 0x56400081090532) (w 0xdb414b87db00fe 0x86c38a410986b2 0x42600086430212 0x111c22d848b0e79)))) (q (q (q (w 0x2d8439d831d0642 0x143c0fb80f5086e 0x12f42c8822f0a26 0x1bfc38c8671048e) (w 0xa5c53c81590002 0x122e1ac810906da 0x2c4c0fb84371725 0x1a40ee8ac7048e)) (q (w 0xd641b6836f0102 0x564000848b0c3a 0xdbc1b6801914f2 0x19c2245c97d06b2) (w 0x56424582fd0c66 0x122e1ac810906da 0x7dc5c9817d04fd 0x19b40df84ba8c3b))) (q (q (w 0x99c22b81348977 0x1892319c215042e 0xe1a321c23f048a 0xe4e1c9851b0c66) (w 0x77422686190976 0x1cbc04080a900d2 0x564000848b0e8a 0xdbc1b6801914f2)) (q (w 0x1642084c3590212 0x122e21b81598cce 0x24d225dc04b0ea5 0x111a323c7e515ce) (w 0x146a332c49b098e 0xe1c31982630aea 0x21400280791286 0x160c00086ff00f3))))) (q (q (q (q (w 0x1f6c00c81ef0212 0x17e41f083e50c56 0xdb414c8ba50c2e 0x1a322baca7906b2) (w 0x86c3628259012e 0x17c62e385f08ce3 0x7bc2c1800100f1 0x18ac3ed80190212)) (q (w 0x185c2fc83e107ca 0xd641b68299174a 0x4242ba867114f2 0x42456786c08aeb) (w 0x15d4000870b0e2e 0x3440a5865a8ce3 0x1fc31a82f50822 0xe1c15a821b052e))) (q (q (w 0x1f6c1b6801914f2 0xf842ba867106b2 0x245c0f3414b87ca 0x4a41dd83cb01ba) (w 0x1c5c2bac7090b92 0x52c08483df0002 0x3c4076820a8cb7 0x19ce31e879a8ce3)) (q (w 0x86c03f86710be1 0xf7c03f86730a92 0x196c10d814b0212 0x9d44a0414b8fb6) (w 0x29c410588730a5a 0x17c608885490ce2 0x112a32dc2750b7d 0x29c42f8892f0b36)))) (q (q (q (w 0x166e10d85490222 0xe1a20dc0d90835 0x9d45b845f19692 0x2434646738aaa) (w 0x5e402a868c8d0b 0x1a1405f80bb015a 0xf0c114813680ab 0x1a143de805507ae)) (q (w 0x149439e85550ce6 0x1fc1ef829917d6 0x1b1406a83e10aee 0x3b4294858a80ab) (w 0x199424d810d0886 0x1cec2a285c7098e 0x437f871900aa 0xdb414b836f07be))) (q (q (w 0x1e202ac57706b2 0xb742fc86170152 0xf941ac8ba50c56 0x129c337410d87c2) (w 0x1acc1a981d70b8e 0x104406a80d10096 0x43414c82f50e16 0xa5c53c85830002)) (q (w 0xd641b7836d0032 0x8a6084814b00aa 0x160c00082990219 0xdb400c8a790212) (w 0x8a4367835906de 0x208c084814b00aa 0xdb414b810907be 0x2f9c084405586b2)))))) (q (q (q (q (q (w 0x172414f422980aa 0xe4c5b045f98e46 0x19b40df8001096a 0x1a422686190152) (w 0x20453c836d0032 0x8a40ee835906de 0x52c1ef85f900aa 0x1b320a5c0550212)) (q (w 0x4241ef814b0422 0x12842f8405580aa 0x374366414b8096 0x1194221421181aa) (w 0x131c16587110a0e 0x128435e835303ae 0x10442a280d10096 0x43414c82f50f4e))) (q (q (w 0xa5c53c81090b06 0x438b836d0032 0xdbc36d874701aa 0x1e6a114c05506b2) (w 0x42402a8229068e 0x35406d86a280ab 0x19dc00780788213 0x35436042298e8a)) (q (w 0x1e4007800c868f 0xd6411489c90d8a 0x18ac1d683a30002 0x17fc30d83ab071a) (w 0xf9402a8a7916a6 0x6bc033801c80f3 0x13413a88fd019a 0x25c0178889016a)))) (q (q (q (w 0x19dc0048041021e 0x1b6410d808d01aa 0x98c1c7401d8e2a 0xa0458a863300cf) (w 0x814105823d03b6 0xa6c1c3800d021e 0x186c1d5859b0d9e 0x1b0410d86c50a92)) (q (w 0xdc414b801d1392 0x2d4c1ef83ad06b2 0xe8c20383e514f2 0x26ba05ac00100aa) (w 0x320d7c5c70bde 0x744e480b50122 0xd6403c8371052e 0xeb41d183df0002))) (q (q (w 0xc2c38a401d80aa 0x86c31e86cc80f3 0x1fc03c85751392 0x2d841d882fb06e2) (w 0xe8c1ef800106b2 0x84453c8055071a 0x2ad200ec409003a 0xeb439186c301c2)) (q (w 0x7402a83a307be 0x794033894280f3 0xae449984570bbe 0x138c2e38a730e4e) (w 0x43430983710c6a 0xd641c38697001e 0x1934203857707be 0xeac1f2862b0d22))))) (q (q (q (q (w 0x1cbc000871b071a 0x15400e872300f2 0x1b0c045869680cf 0x436030806e816b) (w 0x19a114c38d16c1 0xf7c03c872f0252 0x1c6400e80550746 0xec4114401d803a)) (q (w 0x19e02a83ad0ea2 0x1e60e681d302f1 0x1f2033c40900cd 0x6c2ef89430456) (w 0x77405481fb06e2 0x4a6302835900d2 0x14942e38a730e79 0x2c1c114c7450aee))) (q (q (w 0x1934094806707be 0x29e41f28b530756 0x8ae02a838d003a 0x7e4211823f071d) (w 0x177c53981e10e7a 0x29e45f1829b0b8e 0xe3e3a2857706e2 0x2ec02880ad02f1)) (q (w 0xe3a1c9c7bd017e 0x8ac1d183df06b2 0xeac326812900ce 0xe3453c83e516a6) (w 0xf7c114801d00aa 0xeac326812900ce 0x7453c83e516a6 0x1ce4114c055071a)))) (q (q (q (w 0x19b458383708457 0xe345b083f105f6 0x198c094865c871f 0x1a41c6838f0b8a) (w 0x8ac53c838f86b2 0x7402a80670452 0x8a6304810680cf 0x7c2115c4050421)) (q (w 0xec40338a79080a 0x10c43a241f180aa 0x8ac1d183df03e2 0x7a21f8c05500ce) (w 0x7c41c741e98762 0x29e4033840500aa 0x1d1c00ec01d07e2 0xd641d681e880cf))) (q (q (w 0x743b48055071a 0x964046856e83d3 0x2e9409487310436 0xf941d58b530db6) (w 0x438b8055071a 0x740f487c30ed2 0x14cc2c3412980ce 0x1b6c2a48259145e)) (q (w 0x7a43e181290f36 0x7c600e80010e2e 0x4a40f8838f0e61 0x743b481e900ce) (w 0x136c3f2401d80aa 0x19e0d8887280ab 0xd245cc85a10a1a 0x1422094c549099a))))))) (q (q (q (q (q (q (w 0x944439807909da 0x13342cf85a10606 0x320f4c5490aee 0xffc200800d8016) (w 0x1afc2e381e9035e 0x2fc0e587bc83d3 0x7c61a5805300ee 0xe3e57f83d90c95)) (q (w 0xf664a982b30e21 0x10ea00ec01d0f8d 0x6ec41643f181ea 0x10c614b80d28813) (w 0x1196122810103ed 0x12d65c9823f0c49 0x4d2292c91303cd 0x126c282456f834a))) (q (q (w 0xaf22bac7250fbe 0x4d430c85878c8a 0x86422c81a7006a 0xfb41ac838716f6) (w 0x4d6000801d04d2 0x48a2cdc4230c5d 0x5844a980770326 0x17165ed893a8327)) (q (w 0x17be2d88ba704fd 0xdb439c83df1279 0xf9c1ac873901ba 0x258413f45f9803a) (w 0x17e421887388bff 0x437f801d07ce 0x10c64f389e8803b 0x1f1c09a801d0f8d)))) (q (q (q (w 0x12bc2598aa4803b 0x4d600e873f003a 0x28f22fcc73f0039 0x26d41b8879f00fe) (w 0xa6c0a5879e8c0b 0x7943ac82db12fe 0xe1c25884b30a36 0x8f4302829706b2)) (q (w 0x12b42c6858f075a 0x17e439480010e1e 0xd64259851b03b6 0x2ada0a5c01d0962) (w 0x26d41b8879f00fe 0x82c1f88a428537 0x6ba1f8c07f0032 0xe8c1ef87bb0de6))) (q (q (w 0xa6c1f887db0c0b 0x12b40a587b70a92 0x4387875905ae 0x7940ed81350e52) (w 0x7425884b30a36 0x1e4a0a5c3590bf2 0x12b42c683ad0976 0x400e870f0966)) (q (w 0xdbc43989048537 0x15dc2a486050ce6 0xae43d4829b0f6e 0x1bcc0a58387056a) (w 0x76c1ef81350f76 0xd6425884b30a36 0x1ca410d801d0e52 0x1f1c00e80010e1e))))) (q (q (q (q (w 0x146c0ee873e8003 0x425883590966 0x7745774001803a 0x4d62e88b3c803b) (w 0x1c0a0a5c4e908d9 0x2274461429b877a 0x129c58242d782f2 0x1d8c08780971112)) (q (w 0x1b5c00086f70096 0x13bc28440978002 0xfc6439859d039a 0x16fa2cec3ff0e05) (w 0x128422245f987fe 0x217c0bc4605898e 0x6ac4398af7125a 0x2a8230bc16302ce))) (q (q (w 0x1294582461b894a 0xb5e44482d68c5f 0x18ce04688890409 0xc0416082df1565) (w 0x6ac09e4301821e 0x1d7431ec1630c6b 0x2a342a9804b0952 0x159c27f83010a86)) (q (w 0x2a3402585290aa6 0x25c2a183690952 0x44441d8616812f 0x197601a8b7c8c2f) (w 0x83a331c5531589 0x42c0bc466d84d6 0x826104820503d6 0xadc1c4466f9112)))) (q (q (q (w 0x1a762608b808d23 0x2d606e80b50fdd 0x1cb425488cb0acd 0x2d43918b1b0002) (w 0x25e04b80010e5a 0x1c0a05ac1a70b61 0x1fcc04b46bb9176 0xa5204bc13f0002)) (q (w 0x126c30b86050082 0xf3414d46178222 0x132415184468537 0x1676200859c8deb) (w 0x13b40b281b30b7d 0x182c128887300f2 0x9cc03c460b8436 0x1e427685748e57))) (q (q (w 0x160c36f82530f7a 0xeec1e588708aeb 0x29401587628e83 0x402580dd01a6) (w 0x17fe13585fe8057 0x25c0008aab1065 0xac00085cd0f82 0xb4419182c08057)) (q (w 0x136c2374759859a 0xae2ea802a8eb7 0x11223cac01b1089 0x2b1a3d0c51d0a52) (w 0x91c58481f7086e 0x1d0c3dcc1dd075a 0x1f7e068833a8fb7 0x1f1c10b831d0cb9)))))) (q (q (q (q (q (w 0x1e8a32ec359070e 0x1e5c04b87bf0fb6 0x17c23f9c0010056 0x1d8c020880d8556) (w 0x43f9849b06b2 0x1ce4555879a8fe7 0x1e9c3dc8746905b 0x172c41682471246)) (q (w 0x1ee63f9802b012e 0x19da419c3ad1145 0x1ee436c84690116 0x14fc54644698fe6) (w 0x25c555879b0aa2 0xac39c84690fe6 0x21162a88a8c8f73 0x18bc27e8a4d0279))) (q (q (w 0x104089816702c6 0x4f6110849f0cfe 0x4f224fc63d02cd 0x1fcc234853f108a) (w 0x25c3dc82471246 0x13f60928216827b 0x14fc58d88450f85 0xac3cc87f308d2)) (q (w 0x2f1c261402b827a 0x12ec18380d2827b 0x1b5c070802b06a2 0x1f6a234c0010f2e) (w 0x1e8a31ec0970002 0x12c253863d101a 0x1efc00083590ec6 0x186a234c4690002)))) (q (q (q (w 0x8843fb461b8442 0xae234802b0c7b 0xade15c82b71735 0x1d6a099c1331711) (w 0x2aac3a142b9856a 0x1e5a234c0970002 0x6c1b8475b9636 0x7e23dcc1fb1206)) (q (w 0x194c11f84b9160e 0x166c28d82dd0c52 0x774015858306b2 0x18222cdc423012e) (w 0x41c1d280ab0c02 0xc03e8245047e 0x1ee40fc81fb06de 0x1f02001c35903ba))) (q (q (w 0x401584690b8e 0x7440e58178874b 0x74658d87c08397 0xa7c36b44698b8e) (w 0x1e5c1ef83a50056 0x29cc3d646018002 0x98c1338b888c13 0x1d842cd86088c53)) (q (w 0x1d0c2bb83e107ca 0xe9401583e70f82 0x1f1c300800107be 0x180648987968b37) (w 0xa7c48b83f70e05 0x1b5c3cb80dd0c02 0x41d2802b053f 0x7c61eb81f08c03))))) (q (q (q (q (w 0x1394304cb990b39 0x11523dcc57714e6 0xf3c36b445584c6 0x14ac27a86ba8fb7) (w 0x1ef413a85bd0b7e 0x1bdc2cf85a309a6 0x2ac227ac5770a8a 0x1d8c02084a10556)) (q (w 0x13d41eb83c30e06 0x1f0436b859b0f46 0xf7c1d2802b07ce 0x2b5a1d2c0010c02) (w 0x94e12987bd00f2 0x94c4f2807915a5 0xf0c381849b098e 0xe943e3425387ae))) (q (q (w 0xe942e7802a874b 0xac31e83a48057 0xffc20081368057 0x166e3de85a289eb) (w 0x392300c0ed0c09 0x9a45d840e581f6 0x108c07e843a8d77 0x1fce1dd81e68877)) (q (w 0x1a6e0fe883d0d35 0x2d023fbc4e708dd 0x8dc391480d8092 0x2116273850a907b) (w 0x1c0c4f084e70a05 0x110c26a844890bf 0x46c22444d58a8a 0x11fc3c748698556)))) (q (q (q (w 0x151455348778e12 0x1b7423f86ef1147 0x22b623b80ed01e6 0x20ea459cb5f0f4d) (w 0x13cc236483b8096 0x1c9423f86fc89e7 0xe8c297888a9187 0x1514263881b1252)) (q (w 0x232e1a88b229117 0x10d64098435107d 0x29dc39448ef8002 0x1fde15f87f68e53) (w 0x15540bc803709e5 0x13ce1518882806f 0x1772422c33f1089 0xafc46045dd801e))) (q (q (w 0x1bdc2bc85970e06 0x16941e1885e8b2f 0x15ec1e185a290bf 0x13a427381790e06) (w 0x165a441c8370dee 0x18c1f945978a4e 0x76402382cb0566 0x142c3fb82bf0356)) (q (w 0x168c1e189e10e06 0xda426788830b2e 0x1b5c41b885f106e 0x139c4a841d99532) (w 0x133c0bc42b389ca 0x165e13981788597 0x23fa0ecc48f03b1 0x21e43a1485f839e)))))))) (q (q (q (q (q (q (q (w 0x8f454c872d01fa 0x220c54c87a29107 0x15c38141d983b2 0x275c05d80bf015e) (w 0x174c234879680af 0x7660ec85cf0177 0x29b2234c5c70f71 0x2c6c14f47b989ce)) (q (w 0x1412441c53d0f82 0x174c3ad48c18356 0x14f423487c11106 0x10ea0ecc48f03b2) (w 0x157429385a1097a 0x14f43d387b108f6 0x128c2e7853d141e 0x2a54398446983b2))) (q (q (w 0x260a234c53d08d2 0x4d4368475b88f6 0x10ea09ac53d0f22 0x12f409a843b88f6) (w 0x7142e7853d0b42 0x2c6c2ae85270b46 0x173c29e81d90946 0xcfc438413588d2)) (q (w 0x23e643587189107 0xa5c52c80a315c1 0xe8c3a0836d0652 0x149c2d085a30612) (w 0x1c8c41e855d06a2 0x4d439384a311f2 0x7641ac836908d2 0x140a051c5cf0a7a)))) (q (q (q (w 0xca619f813589de 0x1d1a0dbc1b71181 0x3f429e8a0f10f2 0x283c3d34469847a) (w 0x11a6251853d08d2 0x13be07e88790e79 0xf5c1e18329026d 0x1ef43ad84bd0b3e)) (q (w 0x1aec07e86e30d8a 0x14f42ae852709de 0xca6251823d0b9e 0xca43ce86bb0e75) (w 0x28e05181d908d2 0x128c194c53d141d 0x204448b874088d3 0x1cc458d872301ba))) (q (q (w 0x28e2e780a308d2 0xe2234c9670dad 0x2d5c3a1403981a2 0x764051872d0f5a) (w 0x7660c5850c8147 0x24a458181910889 0x131c2a285270a52 0x1ef2277c4970b9e)) (q (w 0x15142bb87ff141a 0x13bc2ae4741898e 0x28c24b85450b9e 0x2c0c0ec844489df) (w 0x16841e1852f13c2 0x126426385450b4a 0x2c0c0c5844483b3 0x278409a87028b43))))) (q (q (q (q (w 0x14bc51c83d70786 0x76412d87bd1606 0x126437b84c70a8a 0x28e27780a30dae) (w 0x4d62bc83c30b4d 0x1e5a0ecc1250571 0x2ec051425b83a2 0x2c6c38b40a389de)) (q (w 0x2ee251853d141e 0x204448b89130fe5 0x1fce2e784ef81ba 0x1c4c3f980bb0e11) (w 0x9cc2f940a38146 0x1d1c3a086c48177 0x121452545f38dc6 0x23060cd80b68fe7))) (q (q (w 0x107a47cc34100e1 0xfdc0f348fd81b2 0x240e19b840e91ff 0x167a482c44d0c85) (w 0x79a491c4d307ae 0x3940fb492d87fe 0x24f61308bb0925f 0x16924a4c3ff05c9)) (q (w 0x135e3de817909ae 0x107c20e83cb0fa5 0xc4a4a9c0dd0ba2 0xa8c1eb834b00a6) (w 0x3dc0fb44d389a6 0x22e04588be92b7 0xd9a45fc3f7082d 0x126437a4367873a)))) (q (q (q (w 0x1bd624787f6873b 0x26e23fbc53f152d 0x174c5a545c98b92 0x1d76110875c92bf) (w 0x1802302c5450c09 0x175452c460181e6 0x21a62a6886892c3 0x1ee2465c5d31195)) (q (w 0x151449147b9891e 0x258e23e8bb69247 0x19ba03ec1e500f9 0x86c30b466f8ce2) (w 0x8264f782088c2f 0xada4b2c47f028d 0x171c3a042898512 0x7c602481f0856f))) (q (q (w 0x22a22bac5c70ae9 0x2842f84741931a 0x197653c865c8be3 0x1f2300c5450c01) (w 0x151430b407d86c2 0x15d612c85748c2f 0x174629e85d11531 0x183a3f5c8b90fd5)) (q (w 0x24fa454c259011a 0x87c2b0496784e6 0x1bbc13a89668ac3 0xf7c4b049698aee) (w 0xfdc1dd841492c3 0x28c2e78b2c92d7 0x16942bd82ca92db 0x18f2165c7bd0b46)))))) (q (q (q (q (q (w 0x25ce4b689718b9e 0x14924bbc1110c09 0x1cb2292c0dd122e 0x28c1d28743086a) (w 0x16fa21ac9730f66 0x1cae2758ad10e56 0x1bdc57285c704a5 0x1e8c0518b1b0f82)) (q (w 0x25cc3cb86d7086a 0x10d63ed8a6684a7 0x169a129c97304a6 0x188e1d182970c46) (w 0xa7a0e8c97303a1 0x25cc0e887970ba6 0x1bdc4aa81ae83a3 0x7441ac87c707be))) (q (q (w 0x192a0e8c97304a6 0x171c2bb88d312ce 0xa7e4a587fe84a7 0x4ea033c0670a05) (w 0x123c37a88450356 0x131c1da82c08fb7 0xed6250875306a2 0x210212dc96d04b5)) (q (w 0x1584051475389b6 0x167432d456184b6 0x275c27586f705ae 0x171c12b8837135e) (w 0x158412d80a304b2 0x16fa051c5610dae 0x14141ed81ad072e 0x28e426384990252)))) (q (q (q (w 0x24a443984ed159e 0x23e2094c5c70aee 0x11a4051425b80c6 0x28e05185d312da) (w 0xf621edc3531019 0xd4c06b804903e2 0x7c62e78a988093 0x20dc4eb859d0e55)) (q (w 0x171c37b87bd0596 0x9d430485be8597 0x162a234c5c709da 0x14742ce872b00ae) (w 0x11a43de82cb106e 0x35437b85770b8e 0x28c1d2847700fe 0x25cc0e886d70f66))) (q (q (w 0x28e1f3838480af 0x1e5c1ac80570f82 0x21cc104405792e6 0x25cc21a805683a3) (w 0x1c2c23c870c80af 0x188c1b74209965e 0x423b8359107e 0x11f43c842cb80ae)) (q (w 0x11f43d843a58e12 0x22b412944698e2e 0x155c11180010412 0x7642da450580ae) (w 0x7661f3887f1192 0x374489896b134d 0x21dc2e983510fb6 0xd6439d826903b2))))) (q (q (q (q (w 0x15c000820908ee 0x1c242e984ee8ac3 0x11fc418826903b2 0x7bc28288b30ac2) (w 0x155c1ac82090446 0x13be02b800108ee 0x13cc4a881350db5 0x11dc58181910f72)) (q (w 0x1fcc21380570002 0x1d02282c545098e 0xf9c43f87b5063e 0xc7e2d3856906b2) (w 0x15143dc84f3172d 0x1ee44a8458b884e 0x2bb22d3c5270af2 0x141a304c4c70a8a))) (q (q (w 0x52c235889b0586 0x149c2bd817909d2 0x88c59582010c12 0x109c3f98443052e) (w 0x22b423b855706b2 0x131c2a280570002 0x251c368420189de 0x21cc27685028587)) (q (w 0x171c094892906a2 0x222a094c4c70aee 0x174c1a888cb00ce 0x4a42348b1b074a) (w 0x13bc26382010446 0x11dc2ab835906d2 0x19e02b8001115a 0x1f1a100c33d1585)))) (q (q (q (w 0x15dc2e38a7307be 0x13a602b80010412 0x13be37f847f0e75 0x13bc2bdc26903b1) (w 0x82423b835910ee 0x1492277c0570002 0xd442b0896b08fe 0x13a445984ef0ba6)) (q (w 0x1412274c0570002 0x423b85a10eaa 0x109c263854500ae 0x13be28285c709d2) (w 0x13bc0c885270c11 0xa5c3f983591606 0x131c2a284270886 0x15c000847709d2))) (q (q (w 0x28e4293814a89df 0xdb443983a3036e 0x109c22182971116 0x169a0a5c4c70a8a) (w 0x1b6c12c860909e6 0xa5c277814b0b8e 0x11dc1ac84270886 0x151402b8001115a)) (q (w 0x208a0a5c4e9098e 0xe8c1b68297163e 0xd640a5846915ca 0x52e27480570002) (w 0xc7c29385790b15 0x113c0bd81910c12 0xa5c1b683a30fe6 0x131c2a284270886))))))) (q (q (q (q (q (q (w 0xd64000847709d2 0x162a0dbc0570296 0x1b3412c81350c1e 0x20fc03f80671636) (w 0x2c0c0a58443052e 0x131c2a28427036e 0x15c000847709d2 0x19c05183a480cf)) (q (w 0x15c1ac814b0002 0x1fcc0c88b0280cf 0x8cc06640a3884e 0x5e41978261019e) (w 0x13dc198827f050a 0x140c0dd818d0362 0x11dc05183511196 0x174c2638545115a))) (q (q (w 0x232a0dbc23d0b56 0x6dc43983511572 0x19c2e9814b1116 0x11dc1ac84e9098e) (w 0x19e02b8001115a 0x1af40eb83530325 0x2e0c0cf828301a2 0x12c22a8887024a)) (q (w 0x20c232844d01aa 0x1a40ee86db0102 0x1eec398874711de 0x423b83590f4e) (w 0xda0a5ca79027e 0x2bec1ff807909a2 0x192c2728a7304e6 0x1e6a01bc5770b8e)))) (q (q (q (w 0x3bc236414b8296 0x52c2728555006e 0x19c02b800108ee 0x133c3ab4037889e) (w 0x2a3c139807902f2 0x15c0a585c70c96 0x3cc294844f00ce 0x251c36d4037806e)) (q (w 0xdc2e98a6b006e 0x1e9c23c87b0806f 0x1c9423c87268297 0x2d3c0eb80488327) (w 0x67c14180d10093 0x113422a88871706 0x1b44040808308ca 0x23bc03481dd00fe))) (q (q (w 0x1bc43d4873d0f22 0x11dc1ac836908f2 0x64c53c8067027e 0x1220cfc0570002) (w 0x5f40c282f500d6 0x17c0fb803b050e 0x12d432185eb06da 0x11342ec8b530bea)) (q (w 0x2040418b070bbe 0x7740018a1d00fe 0x1cec36787c500d2 0x1e743cf86ef0f1e) (w 0x11dc1ac8369033e 0x64c53c8067027e 0xe02b8001006e 0xb0a01dc8050f21))))) (q (q (q (q (w 0x12602b800108f2 0xd440e2841b0d9d 0x52c2e383fd0092 0x401b8003080a) (w 0x2be421f400380ae 0xb74287829906da 0x16d45ca85b103ea 0x25340d38a9116f2)) (q (w 0x250c0418b071706 0x9a444988ef00d2 0xd6458d87930e72 0x1c8a01bca79089e) (w 0x1cea024c7190af6 0x12401b878f0af6 0x4fc000847706b2 0x109402b800300ce))) (q (q (w 0x2c6c3c74037833e 0xde2128003006e 0x109c3f989a30885 0x151402b800108ee) (w 0x2d4a024c037098e 0x1ec43a387c50152 0xdb41d18ae50f76 0x12401b8359107e)) (q (w 0x20c482405f94f2 0x1a450e81f70102 0x1ec43a381dd1026 0x1ae53c83590f76) (w 0x1ffc11e88790be5 0x3d4294806b0b8e 0x17c14b86650886 0x1514033800108ee)))) (q (q (q (w 0x15c0248037098e 0x181407a81f680bf 0x14a415b86cc80d7 0x1ffc0ee823d00d6) (w 0x17c3cd87390b8e 0xdc30084c70a8a 0x2284286405f80ce 0x1b0a035c2850376)) (q (w 0x1cc42e387ff0aea 0x131c2a2842900be 0x199202fc067006e 0x8f414b81fd01ea) (w 0x19c1ac82cb06e2 0xe0a054c4c70a8a 0x241430e418588a2 0x224c0ee80690262))) (q (q (w 0x1e443c9873904d2 0x2a404080831636 0x19c09f835914f2 0x17c02480370852) (w 0x2324229887e8153 0x1c8c1f3871904d2 0xd6402f80a90e4e 0x17e02480570002)) (q (w 0xdc033804b0769 0xde02f85d30092 0x2bd4024c08d0cdd 0x86c02586db00bf) (w 0xe8c15a84308153 0x19c1ac836f0706 0x155432580370a92 0x15dc2e38a7307be)))))) (q (q (q (q (q (w 0x3bc079846c833f 0x13942aa819f036f 0xdc2a484770152 0x2a602b800100ce) (w 0x86c0258af503a1 0x19c01b85490df6 0x742054c0a900fe 0x94c01b419f8a92)) (q (w 0x2a42728555036e 0x2a602b800108ee 0x15dc1d1882b03d1 0x11430541b78b8e) (w 0x102c06883df169e 0x13b428583350822 0x86c338819f039a 0xec0db836f00fe))) (q (q (w 0xd64054814b0b8e 0x19c02b800108ee 0x17a054c0370a92 0xd642bd86c50096) (w 0x17e10d800108ee 0x2bd40cf80910d29 0x17c376821b0096 0x2a401b854900ce)) (q (w 0x12c57a405f80ae 0x2c6c01d419f833e 0x15c00080a900be 0xde01b80670c2e) (w 0x17e37784790de1 0x3cc37d84e51261 0x109401b406781de 0x2a60058294806f)))) (q (q (q (w 0x6de29785210b45 0x1bdc3a585cf0fe1 0x1a6a0e2c48f0012 0x40c36341d181fa) (w 0x28b2081c9cd03fa 0x13540ca85990052 0xa9c424855d0bc2 0xefc1e881e683d3)) (q (w 0xade0148378850f 0x151c2bb87330fb1 0x1afc1ea874a8587 0x6f44e342cb8012) (w 0x109c2448848863f 0x6b60d68178865f 0xcc61df83d10019 0xf3c364437187aa))) (q (q (w 0x9e408143a5878e 0x15c41ca410384d6 0x28d21cac3eb06be 0xed626687fd0a62) (w 0x76220dc1df03f1 0xe220ecc3e70f9a 0x166a212c217006a 0xa3a218c54707aa)) (q (w 0xab615882ad05e2 0x39e07e80f701cd 0x39a0f8c53d03e1 0x10c2073ca7903ba) (w 0x21c221fc57711a6 0x27a41ff840107a2 0x171c3258a73141a 0x11462aa85770dbe))))) (q (q (q (q (w 0x21a1afc35f0709 0x12d653c85d90bee 0xe4a274c3610709 0x9a40ec44ef81ae) (w 0x13de27484b489e7 0x16d409282b910fd 0x9a41f388590f9a 0x174c1e388108573)) (q (w 0x2294485450581ba 0x1e3c25e80fd0a4b 0x20a22aeca390b3e 0x151c0e886a500fe) (w 0x1a942b281fc8ac3 0xf54366456581fa 0x15d631389c08ae3 0x213c0fb80170969))) (q (q (w 0x162e282882c8af7 0x162e2c585050e45 0x20422ccc2210cc5 0x1dbc2e98037074a) (w 0x1fca1d2c0370b16 0x3741d245458a8a 0xe9601b858b0ede 0x29fa2c5c1dd1215)) (q (w 0x131c153849915ba 0x7844b7459b8a8e 0xd941bb45a183fa 0x1fb22d3c547077e) (w 0x123c03345f380c2 0x131c24280a28beb 0xd5c28a89208147 0x1816508844a890b)))) (q (q (q (w 0x14ea304c273150d 0x3c407982f106ca 0x15dc13a89e88a77 0x10ec48a890a8c2f) (w 0x13f4238461d83ba 0x3cc59b86f088e3 0x1584298855c8c47 0xa5c350455d8a8e)) (q (w 0x169429884bd06fe 0x157411e85618b46 0x15762a381d100fe 0x2b8a32dc53106ed) (w 0x19962a3837f00fe 0x17b2338c3f514e5 0x8f4557469b8802 0x1a862a385a306f6))) (q (q (w 0x592178c2f10525 0x9b431246c783ae 0x2a1c34d85968e4b 0x10041ff89a68b2f) (w 0x168c1ea86d08e67 0x151c386890b047a 0x100419886168eab 0x29cc32585f5087e)) (q (w 0x15dc2d585470eaa 0x1e743998a72887f 0x28242bb81dd087e 0x27143d5844c887f) (w 0x14640ef81e10032 0x25d448586a503fa 0x2522399c47f01fa 0x182417247558802))))))))) (q (q (q (q (q (q (q (q (w 0x6bc2f683bf127e 0x15dc37887270eaa 0xffc0d746099412 0x2a1c4d383bf0eaf) (w 0xf542b047b592d2 0x242c03f823d0db6 0x151c38b88b316a2 0x73c02e456183ba)) (q (w 0x12f429247db82d6 0x151c2d187d9047a 0xe12292c57701fa 0xe8c0e8807f090a) (w 0x3f423f8547081a 0x1dae5d4876a890b 0x1a84543836503cd 0x28242bb85470c2e))) (q (q (w 0xf5436047ed8dba 0x10fc5ab87ed0fe7 0x1daa21fc1dd0ac2 0x14940e886fb00fe) (w 0x14961ea86c483a3 0x10fc37f847f03a2 0x2a1c34d896683a3 0xa1c3ab443f8aee)) (q (w 0x1bf4504843f03ce 0x138a143c6dd0e2e 0x1586344884113ba 0x210443884db0bf1) (w 0x114430b8727150e 0x151c39886df1412 0x17e604a876a88a3 0xa1c2288b550d7e)))) (q (q (q (w 0x10fe21f8330850f 0x1b0c36d83d50d7e 0x1b12143c28707aa 0x744143871916aa) (w 0xa1e58b86fe83a3 0x13da228c27d0e65 0x40c4634617934a 0x53401886171742)) (q (w 0x3f42428451111a 0x29d401b828708fe 0x2d12081c3e7131a 0x103417b899b06be) (w 0xa1e01b8583081e 0x2d5436f880b0ed5 0x2c5c08185250d8a 0x1daa081c03703a2))) (q (q (w 0x1b3c0e8c08f07aa 0x40e08182f78dde 0x1bb42ae85f90e45 0x1c243c788770ae2) (w 0x9b449741038206 0x11460ee894f09d2 0x7dc4a7898f01c9 0x26340ee84e908a2)) (q (w 0x1cc0cb805c81cb 0x5e44d985ae80bb 0x1ce49489e50ad2 0x28e429882a70cc9) (w 0x21ec101837e832f 0x1b0a101c2a70a8e 0x28e4298837f91ea 0x206c2988203032e))))) (q (q (q (q (w 0x2a1a228c4c71472 0xcc43688525127a 0x28c3f983d50db6 0x28e22881ef0a8e) (w 0x151c05187ff0db5 0x28e22883d5098e 0x1cc11e80e50d89 0xcc44de80630fb6)) (q (w 0x33c06886c10596 0x29d4205840d066a 0xdc2c180a307ce 0xf441ea83a3098e) (w 0xb2c21f407388a2 0x28e1ea86db0d86 0x3960398451006e 0x1941a281cf00b9))) (q (q (w 0xb2c19889bd10e6 0x237406780d10d86 0xf541d180370b06 0x1f6c0bc405d87a2) (w 0x18141a28063022e 0x1b0c1658331137a 0x14cc46e80cf01a2 0x17449489e50a5e)) (q (w 0xf541e8807301ca 0xdc2c184510746 0x17608184c70a8e 0x40a039c1cf02f1) (w 0x80c39140e5832e 0x131c51c853101ca 0x1742b8805d0206 0x3942b8881a81cb)))) (q (q (q (w 0x24aa02ec10300ba 0xefc00582ad052a 0x11c16840e587a2 0x65e1ab83848207) (w 0x73e2a3865b0b45 0x1c5c3878701050d 0x101402e85c70b6e 0x1c5c54886fe8407)) (q (w 0x22e0458648850f 0x8f4143827b1099 0x33c06886a70116 0x171c2db871707aa) (w 0x80c360840500ba 0x80e5c383b68117 0x1a920cbc19706f5 0xa1e07e890b0b42))) (q (q (w 0x22340a680310c2d 0x1952156c0fd175a 0x80c206840b01a2 0x80e53c80370b06) (w 0x23c1ea86fb0ed5 0x1b7c3b543d18db6 0x80e1af8202887f 0xf42228c98d0f75)) (q (w 0x108c3a044858b8e 0x10e4287c0f90a1e 0x149617f898b05f6 0xbd421c850f0881) (w 0x1214292840b05f2 0x1144045847f0406 0x80e202805d0b8e 0x2714156880b032d)))))) (q (q (q (q (q (w 0xedc32f86610d06 0xdc2c1840b0746 0x1144045847f0a8e 0xf444c882d905a6) (w 0x80c202805d0b8e 0xc6c3fd887e8117 0x80c1e8808b062e 0x22e202805d0b8e)) (q (w 0x17404583e70909 0x1f7c205405d880a 0x17417b408b881a 0x16bc0d484e080bb) (w 0x80e0478378832f 0xab61a5834103cd 0x1b6c15383d50405 0x110c04982948407))) (q (q (w 0x131c15384990b36 0xb3a02ec05d0a8e 0xcd402584a7163a 0x15ea169c05d081e) (w 0x151c01b85a3047a 0x233216cc57703ba 0xcc44de833f00c6 0x1742c182d907aa)) (q (w 0xf6c1c942d9819e 0x1b6c35e83d5011e 0x34416c86fb05eb 0xb4c06784e900ba) (w 0xbd218dc1dd084a 0x33c2e386fb01a2 0x202c185843e85eb 0x33c02e80370146)))) (q (q (q (w 0x17416982f50636 0x74436240a3962e 0x28e05182d38dc6 0xa9c02584a105a1) (w 0x17420783350617 0x169c1a0800c8637 0x1a8c153830b0696 0xe8c11e806a801b)) (q (w 0x2b942e3806b9252 0x17921a0c4c70aee 0x10c4368434b84c6 0xad423843938de2) (w 0x29cc2f68392876f 0x2d321c9c5770b8e 0x8f435082810a56 0x15dc2a385c7135a))) (q (q (w 0x129c39543db83ba 0xf5419882cb0863 0x17401b85c707b6 0xbda165c0a307be) (w 0x146c329816908ca 0x741c3826308ae 0xb641b08b671286 0x3441f083e70b06)) (q (w 0x171c1c98a1d0672 0x77405183df0596 0x2b941ea800c803b 0xb2c068805d003a) (w 0xad43f28be0803b 0x13ec29582cf0fce 0x9842df894109b6 0x26b43ec823d0502))))) (q (q (q (q (w 0x5a62e385470b06 0x171c305872b10e1 0x210a165c4a70096 0xdd416586df0436) (w 0xefc208833505a2 0x12c25381690746 0x171c5398a090c12 0x74436141698aee)) (q (w 0xb2e3e7821b0dbe 0xf9c1ef816900b9 0xb2a0b4c01d0146 0x740b480cf1016) (w 0xf9c1e8805d006e 0xb0c0bc401d8146 0xefc1b283a10162 0x17b4371872b026e))) (q (q (w 0x15dc2e38a09094e 0x17405183df003a 0x7605183e707a2 0x1862051c5c70861) (w 0x55c14241698c8a 0x8f40ee84e9084a 0xe8c57289ad170a 0x11e42278a79081a)) (q (w 0xefc1b286a082af 0x17c05189a70587 0x282423c844f0aee 0x1ac57240a38b8e) (w 0x28a035c577098e 0xf7c1a08b8503ba 0x17409f854702ae 0x28e227801d08ee)))) (q (q (q (w 0x2f841df88830615 0x1742c180a30326 0x7423c844f0b56 0xb92051c5c71412) (w 0x7743aa872b0586 0x17439e87270de2 0x28242bb801d08ee 0x2d1c28541578b8e)) (q (w 0x9841ef82830376 0x55c272864b14e6 0x15dc00e84770b8e 0x2c5c5c240a38146) (w 0x80a0a5c44f0296 0x740a5831b07ce 0x2c5c3d841578146 0xae41e841938e7a))) (q (q (w 0xae600e847703ba 0xb0e1d18ba90d19 0xae43a383e7081a 0xae60ab80a30326) (w 0x1c6439884f30e4d 0x28c00e84770572 0xa9c5e040a382ae 0x1bbc3da41578222)) (q (w 0x21b215cc5c71412 0x14a41f884eb064a 0x1804572892901ca 0x171c2bb811112ee) (w 0x7423c805d0572 0x1740ab814a81cb 0x39605180e5003a 0x52e04a883b033d))))))) (q (q (q (q (q (q (w 0x52a0abc5c70c11 0x19c129414b8436 0x7423b85ab02ae 0x52c02e415783de) (w 0x55c0c9801d08ee 0xb3a051c0e50146 0x12c1a988cd065a 0x80a072c477169e)) (q (w 0x341ea8ae5162e 0x33c06880e500ba 0xb4c02e801d0146 0x13941a989de801b) (w 0x74436d86a30aaa 0x17458b82f500ce 0xb4c068801d08ee 0xed2006c00d0146))) (q (q (w 0x2b7a00ec3c70a8e 0xd9445d405d8126 0x1bb40e886cc8147 0x287c226400d801a) (w 0x141400640e588aa 0xcfc1a4800a801b 0x55e06c82008297 0x223a0c9c1bb1521)) (q (w 0x11f422e419f81a2 0x472101c4b1095e 0x49c5ea42b98996 0xb662ea87988597) (w 0xbd61fb83b9082d 0x1761bc805d06ed 0x288418c85150705 0xc2e2528a3a85ef)))) (q (q (q (w 0x297a098c1311265 0xdc390431b8776 0x15c40e43258e3e 0xdc3a540578f12) (w 0xdc503432d801a 0xf0405143319396 0x9241208b808147 0xd4c0ea80768683)) (q (w 0x109c243846a86eb 0x10c34c43778aa6 0xed60528393808e 0xb721dfc24b12b5) (w 0x16c433f43db874e 0x1cd21f8c4db09ca 0xc6a218c737006e 0x343b7431b87ee))) (q (q (w 0x2e440fe4439806e 0x2aec527807f0a6a 0x16442c783a3097a 0x1f0a21fc2a70a96) (w 0x34192444193d6 0x175454c44518e42 0x112454085e088af 0x242a238c4970a7e)) (q (w 0x13860ee8485848e 0x51a27dca9f0bc9 0x3e607c875b0302 0x1a2410b81e30bc9) (w 0x150c2f4450589c6 0x5d407680f102da 0x14fc24e8a0e8a1f 0x14ce2e588068a4b))))) (q (q (q (q (w 0x15ac004826907e1 0x138437c43f18de2 0x201c41d85cf0c92 0x19222aec4a30012) (w 0x242ae82211762 0xdc327456984d2 0x150c10f820b0a1e 0x143e37580ed01e2)) (q (w 0x1a5c37d85690d09 0x21e22b4c0090a1e 0x15ee37c8571848e 0x1a5c07e84290006) (w 0x150450040038012 0x1a34001874b0b37 0x172c29982210c92 0x1bac2b485ab0aa2))) (q (q (w 0x1be2001c0090a1e 0x188c37d81c507e2 0x1bdc2a9848d08da 0x71637880ef01e6) (w 0x3f40e280370af5 0x1a142ae82210c92 0x143c34b86eb0006 0x2a62001c0090dee)) (q (w 0x3bc2a9846d09f2 0x14fc0768497088a 0x1aec37d41c581e6 0x2a34507868d0c92) (w 0xfc629f84970012 0xfc42a888390df5 0x1be412381c50d1e 0x125c22284bd098e)))) (q (q (q (w 0x3b400186ef0a7e 0x1bdc287869701e6 0x131c2a240038012 0x202c2a7820c838b) (w 0x3c411e82470dbe 0xfc6004874b01da 0xeca287c2690d19 0xe641f7454585fe)) (q (w 0x163c17f869c8733 0x214c501826504d6 0x19d4033893b0ad6 0x43a583f1065e) (w 0x3b4004848f0dd6 0x24ea135c6f30dca 0x11dc00480670a1e 0x143e004850e87df))) (q (q (w 0x9ae37883ef04d5 0x9ac37c832d0dd5 0x21921f7c00909b6 0x9fc2c78ba7097e) (w 0xfb41f5832f0cea 0x4107874b07e2 0x9ac37986e501da 0x1be42b586f10a1e)) (q (w 0x1a5a135c009065a 0x58410d81bb0b12 0x3bc076804b1076 0x143e004832d0df2) (w 0x1bbc19788d50dd1 0x9ac287864908fe 0x2437580ed091e 0x9aa287c2b50de2)))))) (q (q (q (q (q (w 0x143c237426b88ee 0x3bc004826b0d1a 0x11d2135c6f10dd6 0xfbc135867f0aaa) (w 0x2407980ef0de2 0xfbe25386dc84d7 0x144c21f867501fa 0x25434b81f903fa)) (q (w 0x1bb221fc00900fe 0x2d9c3b38289074e 0x14c4096853b08be 0x153c3f3868d0a56) (w 0x192407f80fd0dbe 0xa84211843d094e 0x2aec1bc8675052e 0x163c2c882ff0746))) (q (q (w 0xa2623b86f30012 0x86c3248a5d0d19 0x9ac07680f115d6 0x242c1f7445f8012) (w 0x117c34b8a830cea 0xfc421f82890a26 0x3b423b80010e96 0x2419686f904d6)) (q (w 0x117c48586968513 0xe8c32485910a26 0xfc43ac83790096 0x3b4424867506d2) (w 0x1be4135844f01e6 0x2fa1f7c009065a 0x34435f86ed0792 0xa1434c8027019e)))) (q (q (q (w 0x12c0b081bb03ae 0x1a5c12e890b0dba 0x5d4077816d08be 0x1be41f7836907e2) (w 0x3b44248675065a 0x1a3221fc00901e6 0x1bb222fc00903ba 0x7943b385e707b6)) (q (w 0x14ec09780ff13ba 0x14ac29886490d1a 0x2bac2a787e70436 0x16441d1845f0dbe) (w 0x10f425f843f0a26 0xfbc14b82a11312 0xfc433a805f0846 0x3b407883691092))) (q (q (w 0x113c37986e501e6 0x2419686f904d6 0x54c58940f18512 0x20400b80e5019e) (w 0x21e413f82850d7e 0x164123884f03ba 0x75c34b825d0d1a 0x20ec0b0821b0376)) (q (w 0x17c36e839d0096 0x3c4374800108fa 0x5d407780ed02da 0x9ac22786f30dca) (w 0xa24004832d0df2 0x1b74025875880b3 0x441f847d052e 0x7e202fc07f089e))))) (q (q (q (q (w 0xfc4327869708be 0xa2402c807f00be 0x2419686f904d6 0x19240c1868c80b3) (w 0x3c600484a700bf 0x1a3202fc00900bd 0x12c0b081bb1522 0x3b41b483f100be)) (q (w 0x2419686f901de 0x1624346405f81e2 0x58410d81bb0d2e 0x11f436e804b1076) (w 0x3c402f86e90002 0x3bc07680590df6 0x2419686f904d6 0x126442440038006))) (q (q (w 0x15dc2e3892880b3 0x3be040855e80bf 0xe00480030e9d 0x162078c35d06dd) (w 0x244202cc0f301da 0x22d41b740ed878a 0x54e13689b681e7 0x5b622e82bb08b5)) (q (w 0xde20bac3a713e9 0xee420c426b8792 0xaee24989f68513 0xebc1d383e51041) (w 0xaee2a982ba865b 0xe1a1bcc5411461 0x115414143ef8a22 0x10fe049837c87e3)))) (q (q (q (w 0x1d3a22dc0910e9d 0x1043a7445f807a 0x108c0638a168a1f 0x124c15f89fa818f) (w 0x14ee431890a8a63 0x103c0d082630659 0xcb614282810822 0x157601b83ad0f85)) (q (w 0x87c2a0860f13f9 0xdf429589fc8abf 0x150445e8569805a 0x7fe2af81ff043e) (w 0x29fc2a0852b120d 0x207c25b821f03fe 0x7fe3e087310efa 0x5ac0c58195064d))) (q (q (w 0xade01682b6864f 0x15a2193c497064d 0x48225bc5410126 0x157e0f784b7092e) (w 0x23b429482a70bc1 0x48408e81950abe 0xc9a25bc1ef096e 0x7bc08e81210fee)) (q (w 0x4842b888b88243 0xb42090c74701ea 0xdf41b2855b0296 0x14ac2cd80930a82) (w 0xb4049854106fa 0x1f0425b81210042 0xdf4016867e8243 0x12de04786da864f)))))))) (q (q (q (q (q (q (w 0x1504476852b064e 0x4843e084a90442 0x2a090c77d03fe 0xa120ffc3d30782) (w 0x138a193c1890302 0x684138455b8d16 0x103418c833a8abf 0x8433f433b8822)) (q (w 0xa044ce855e8ad3 0x15c4142851303be 0x1cc43d382471592 0x3d43dd810f0226) (w 0x4843c6800d0f86 0x1af20efc67f0efa 0x67c0bc81bb021a 0x8cc11e8191050a))) (q (q (w 0x43637d80b9017e 0x208403881730d79 0x1da43dd819d00ca 0x1e9c123853a80cb) (w 0x1c608a81190e62 0x8f412781590e61 0x1c40bc80ad016e 0xf841f2833500ca)) (q (w 0x295c4be841112a2 0xe8c1e983c1081a 0x1f0c07a86fb021a 0xada032c025001a) (w 0x19fc032879b0792 0x15a40ef871701aa 0x1df43c686db011e 0x278c35e40658242)))) (q (q (q (w 0xf043cd895101a2 0x9415b83c907a6 0x1e3433f800d0042 0x1b6c03281210efa) (w 0x2e423380be8043 0x19625b877c804b 0xdea038c2a9087d 0xac4335410d8782)) (q (w 0x466047826a822b 0xdda090c3c9082d 0x77e2138b1908c6 0x4640528023051d) (w 0x17344c3423381c2 0xeb44d8841084d7 0xb7c17483dc8563 0x20f44758856856f))) (q (q (w 0x211c39783df0e62 0x10141a88953083a 0xdfa1bbc5d501ba 0x205c2e78a010a56) (w 0x2802192c72f064a 0x148459b437f8b9e 0x78c165443f9532 0x2ce1b380b288c7)) (q (w 0x1aa21b3c4c90c61 0x119e19a83531102 0x14861a883a30e46 0x157e39888f30e31) (w 0x160c19284510e59 0x15ee02182928ad3 0x16ca2c4c2691331 0x1ec0744197832e))))) (q (q (q (q (w 0x24c49c40e98722 0x6a4112825e8723 0x97e2b585b31406 0x28222d0c17f0505) (w 0x9a417745a78b8e 0x16fe11087148b5f 0x6b217bc31705ed 0x209a0c6c231031a)) (q (w 0x83c0cb82250352 0x65e2b583eb16f2 0x6a602282210d8d 0xc4a0d6c0150539) (w 0x832027c2af009e 0x153408b84450332 0xa762a68a46844b 0xabe38280370e0d))) (q (q (w 0x1c7c39680010e41 0x1de401b8788862f 0xc4e54583128bd3 0x187c49d83210b65) (w 0x219a2fcc4c30cfa 0x16c40d18321071a 0x160c4ab827f0b66 0x214c2b588df05fe)) (q (w 0xf140f34601848e 0x37417a46058772 0xa3c24782cc85eb 0xbe441046098522) (w 0xa1414085950342 0x236a0d0ca5712fa 0x15ba018c0330062 0x100a019c2bd02d2)))) (q (q (q (w 0x21620b4c2df05c6 0xbfc43242bd8a26 0x15ac429858f0bde 0xc842b58591071a) (w 0x77a2f7c93b041e 0x15bc10b41df890e 0x6042c7456f842a 0x4ea0c0c24904fe)) (q (w 0x11bc199858f836a 0x15e29e805688df 0x10fa0efc44f03bd 0x14f41bf443f8b96) (w 0x6a625281a886ff 0x4521ebc3d709ad 0xd401941158132 0xd625785748067))) (q (q (w 0x3e2094c4990251 0xb7c29840f988f6 0x1762a5805c89af 0x97a0f4c53f03d1) (w 0x25640d0425f931a 0x1e3454887368343 0x1ebc23c87a48a63 0x182e1a8826a8aeb)) (q (w 0x12cc25887290e7d 0x56425e8ad48963 0x91c14b836b158e 0x96013802486d7) (w 0x12ea013c2970be1 0xc4c1ce461791ee 0x256426243138992 0x105a1b7c36d06de)))))) (q (q (q (q (q (w 0x13161d1822b8456 0xe1430cc3df0455 0xd641b683a306a2 0x1e8415c86308c47) (w 0x5fc0a242b98a3a 0x89c0ce81250c4e 0x13e441c8bc508da 0x136c2e24145897a)) (q (w 0x111c08e817b171e 0x120c28d82b9028a 0x3c00d801514be 0x11841d1867901d6) (w 0x187c16e864d0c56 0x1f1c1ef83eb06de 0x423b8623052e 0x109c227842906a2))) (q (q (w 0x15ac5ee8a790c2e 0x561ac86d50962 0xdc00a871d0ced 0x3ae01b8676802b) (w 0x139c1fd82bf08dd 0xa8c1b3414586a2 0x109c43480ea82ff 0x5600a800108ee)) (q (w 0xdbc1c283a30c31 0x1b542b58bdd06a2 0x6240cb40eb86b2 0x3ac16d822f00da) (w 0x10a41ac80150daa 0x28644ea4015889e 0xb541d4822f00da 0xa442b940eb86b2)))) (q (q (q (w 0x11dc0a289510016 0x542fa86170002 0x11b40d58bc4828b 0x139436d41898a0e) (w 0x153418983cd0312 0xa8c264817f0a3a 0xd440008477028a 0x51600a8617084e)) (q (w 0x6262e6857d0ce1 0x5600a81450db6 0xef41a880e1117d 0x560a28015032f) (w 0x12ea0a2c1970db5 0x1b541b741978582 0xfdc115422797ba 0x2f7436a836f0746))) (q (q (w 0xe2c1a883590ad6 0x1c5423e87ae8573 0xdc00081970572 0x51417480150852) (w 0xfd42e68be4828b 0x11f45668a58832f 0x5160cb81448573 0x1c520c2c1851405)) (q (w 0xdc000847d0c2e 0x65e01b80150f5e 0xdb40f383a30ecd 0x2e8c23482970546) (w 0xe0c0c282b50976 0x65c0a2801506b2 0x13120a2c00108fa 0x11a216ac3df06a2))))) (q (q (q (q (w 0xdbc5b4856b14fa 0x34c5d182c1062a 0x51416a836d052e 0x10a41a8835901d6) (w 0x34e0008197002a 0x1734234856b044d 0x41ef82d50572 0x34c30b870d06b2)) (q (w 0x65c21480eb002a 0x3aa00ac359070a 0x41d4806d1436 0x5430b820881a7) (w 0x285444840eb8002 0x37420b83a306de 0x1b545ee838507be 0xd6400080d30ad6))) (q (q (w 0x11fc38a414586a2 0x28dc20a41978f4a 0x140c184830d056a 0x22cc27285cd1132) (w 0xda430b8197028a 0x423b8359006e 0x56075801506a2 0x11b2075c84b1131)) (q (w 0x1554297889d0356 0x8261a18332828b 0x146a053c0a70729 0x21e215ccaef0c6e) (w 0xb561258839030e 0xb6e10e85431049 0xc262b6838d0b21 0x1e04189c0370ee1)))) (q (q (q (w 0x1224155844886cf 0xe362e98a508717 0x198a1cac4530cb9 0x343b94417843a) (w 0xc7435b4469806e 0x1c54006870488df 0x15f40bf815a8907 0xfdc14444898a3e)) (q (w 0x1de18780768513 0xfec0ad83cd0db1 0xd4420f841d07ee 0xb6620282d901ba) (w 0xe82183c30715c1 0x2c42187c0af077a 0x1441ba43a1845a 0xb6400a87be86eb))) (q (w 0x1ebc22987e88963 0x1d1413484f31192 0x1f0c1f3800108ee 0x12ee25887990f7e) (w 0x262c12516cd 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,163),(3,1805979735667294212),(5,119860593524869),(6,139102516093015),(8,17614218290707897049534109230584750124),(10,123703179010133),(14,139103322153165),(16,139649050722388),(18,5111711973283744732749792606847120),(19,1044936824214667333),(21,761166618121920597),(24,47832446869511),(25,3763487110844574400551),(26,4095636594410358423596),(27,16979255381),(28,9740317738225044078596),(29,8486529217774857560160),(31,959381083127947397),(36,9002839869819178000541),(39,71334740884036637108084869),(42,1076417492459233350),(43,16980549752),(44,15369674915),(46,70126147137343280272277672),(47,140204712960188),(50,139647976980564),(51,127558852305022),(52,391858251249393671),(53,77380661434352123494801440),(54,68726725238869),(56,134154714497157),(57,837766849014022289),(59,66800826302577616448790664),(60,102266461036706),(62,391843405895991315),(69,12396648918379894784076),(75,761165517469425716),(78,7859141737249454235781),(79,1121523314164293729),(81,140202431127709),(83,85233956170207278378991634),(84,124809201172684),(89,5152356035465265054678891590033563),(90,572024227046481959),(93,140200551743650),(98,807168341448905568882312740905),(99,468430992873742368),(105,563016479982411861),(114,2150190453584770414395176891072516),(115,2150079035656319750811386629996548),(116,2150170652589545835751205056823317),(117,77380550686333686760734917),(118,1153045213960839328),(119,14647097636781151133702),(120,50583239294995),(121,563000536660934676),(124,463926289976598566),(129,127557309071505),(130,468429893160902701),(131,10773348923201055662084),(132,1318928),(134,9002997513400737833108),(138,69218862224589580804358277),(140,123709353918621),(142,810742502202318980),(143,1026915284316102788),(144,8302034749398522790045),(145,1026919682631049348),(148,9408979014205906002082),(151,4464575992130506661895),(152,4058752127208975163439),(153,17614360195764928077432756408097587204),(154,9335151509363181977757),(155,119860593524790),(157,11678318759),(158,32947139744644019507281964),(162,631425288912419899384035377314),(165,14631444613),(169,69826370822199),(171,123709823770781),(172,563000534983155748),(173,1135026966690889852),(180,139653010940109),(182,98531513050719486512644174),(183,14610298722576773791788),(185,563003284902903825),(186,68726725288027),(187,56629010030633),(188,102266259734690),(191,134155922612429),(192,68727664525357),(193,69825901027369),(194,38388006931717495716503634),(196,140203236532443),(198,105016045478050),(199,1153052362061512877),(201,97315302375479),(203,9298185926231953711209),(207,53330340814865),(208,309512818435974972918718758944),(212,136900540416145),(214,1459212463857246217),(215,9408979010358152175778),(219,1153060608063275196),(223,1576329145255452749),(226,139103724937380),(227,279256165937225769),(229,837766848812695697),(231,9445872497405590012092),(232,139102516428957),(236,70126220505421030774784055),(239,1121527164602982526),(243,981897982156013608),(244,5132066198220934963634023593050280),(246,222108194734179),(248,16980582631),(255,995412629462950021),(256,123709823770784),(257,544994385696464934),(258,846777897163456660),(260,8781663611061588770958),(263,69827377741886),(264,1319008),(274,70126147164347284642439316),(275,2576175541549510750351607013744722),(276,14315123785353289572356),(277,123709958095056),(279,68725584339004),(281,8301994201055870820500),(283,16711950520),(284,17046970494),(294,37480611392548597437677612),(297,1148557008704020642),(299,140204712566957),(301,932333093527847048),(303,314474552378742799696000467005),(309,9408884439714115485872),(312,38085074311363111413989420),(323,257522056647699677509469937670),(324,1153045214363558048),(326,216060880781411),(327,13221773444),(328,13355991172),(329,14161297540),(330,1859716),(333,9150598491985956544632),(334,1044961022799421613),(335,77380661434362020106969276),(338,112713230590085),(342,981899629007347752),(343,139102449369128),(344,563003285440143392),(345,1076487319165960318),(347,1135030266232430748),(348,2474706541639984282934696663859250),(349,1121523315976487080),(350,69827243204646),(352,15436726471),(353,14294949942),(357,2150098843603716459575852614696964),(361,16980287542),(362,572025875844210733),(363,9408654724793481052317),(364,138555177050236),(365,136905707921577),(366,15053020595190753755202),(368,13758644356),(370,1035947774888738918),(371,13892862084),(373,68723637919792),(374,14698168452),(375,53330475032593),(376,981900731069595780),(378,123709756711120),(379,468430991934496847),(384,574473699875714448980442390664),(387,77379812758010747136770184),(388,68725852823612),(389,140204444156073),(391,9224385468831423414429),(393,1139536064278200407),(395,1117009267900874804),(397,140754468741339),(399,69822142816288),(402,136901278269492),(403,7315234848),(404,140204713124072),(406,20771337609743962300903637598471553056),(407,127008962683044),(408,1139530566720929996),(412,468430991934283783),(413,12396648917279309037584),(416,2576175536713622981926657091674158),(419,11275608104),(421,14499618258134516482092),(429,53332421550148),(431,6308978775),(433,1121523864859746468),(435,139103523471460),(437,70126146709430938404036629),(439,309515236361441714717917298764),(440,139103053717710),(442,779210707002597512),(443,136904298627124),(444,623997043697225916068012851396),(447,16980582646),(448,1130537661654278292),(453,9003051565393433100421),(454,1139540463198052540),(455,9408979015304477073461),(456,1098995421160743045),(457,1122320),(458,2129868435642554402877100464947204),(460,262472306053458114634320543810),(461,311992929939422362203222278210),(462,15369609380),(463,1121531562716471465),(464,15053110685878018891839),(466,1144053405653401687),(473,262472305979671137239970709570),(474,101165808386064),(475,74357498236005658978082866),(479,562979093835259945),(488,139654957015166),(491,77380587431177754084917405),(492,315820256432424049506265162310490948509832),(493,1010196854899879905402200621122),(497,69825498669118),(503,8255103046),(504,14905446623357610328096),(505,936835043887792261),(516,12819243040),(523,1121530463137472681),(525,32989308690452),(530,423386197420032007),(535,4501496501875354517541),(536,16980279350),(538,139104865755256),(540,1139533859148005463),(541,486445391383273513),(543,17114800359),(544,76171514154723913533194337),(547,1062977070777794724),(550,1823994134176776196),(552,139100301500468),(554,1819512527802261548),(555,136905574113505),(557,12147925078),(559,9731907670),(560,32040223973969267557703684),(561,2150098842696874520912291057254404),(562,55528894382125),(563,941351284677247028),(564,1139537157682937943),(567,69827377619015),(568,75264081897717705106325636),(569,563007134804648013),(570,1108016365720846502),(577,6198664521646495924264),(578,563005482315694121),(580,77078319289976274934153340),(581,37782953708079374922121269),(591,8560325179281939660936),(597,468412297619251205),(600,1135030809477701717),(602,378313914779222020),(603,139652272136318),(604,56630687973383),(605,9372081032898313642069),(609,1639370194458083372),(610,11207630867),(616,77380034150470326601253037),(617,1139536613564719249),(618,626467786025566774630070681732),(619,9187519005579833639119),(620,1135037413527748780),(624,563005482449936425),(625,1648386740299874350),(628,6308945939),(631,76472675441733133644497041),(634,140202699489334),(635,3468379745205874638852),(637,973052911028459847600014983206),(638,11207630898),(639,77682671420237203461447816),(640,1842030525804879918),(642,311994441502471189871194374182),(647,11342520406),(656,121510062096436),(658,17114800357),(664,139643748581424),(665,17114800312),(669,4612140932571314167849),(674,269902968640626434002379194434),(684,1148553160883421371),(685,311994440469399473598249353220),(686,9371513496330056687701),(687,9371756706103365918772),(688,118479379365666524575940649),(690,66498778860209895488528425),(691,140754200363192),(692,16980017204),(695,10847144912743133675526),(696,68723168157732),(697,140203236565190),(698,9298194966416557285481),(701,14161297545),(703,9408969982265559056532),(704,32040297805993102333558828),(707,1824013929413140486),(708,103912372101152),(709,454896551404675113),(711,11275657359),(713,110016861721360227189096492),(715,1153061706232332450),(716,136905574113449),(717,140754200477909),(718,1148554259388268664),(720,34088954470432),(722,1153060608667254972),(723,140204712829133),(724,8254898231),(727,572010482681323537),(731,1144006670839177256),(735,1135044007711178792),(736,1144045712428294318),(740,1148557009711014095),(744,139104932913377),(748,1751936540138848260),(749,1121531005711491109),(750,1769987775509184518),(751,1787965337157812228),(752,9187541525778134745284),(753,1751958533056086060),(754,1769972931565568044),(755,1842008532686258180),(756,139104865648760),(758,140754602934447),(759,38388006936220543708807228),(760,1044942878105329746),(761,9408695258289840373905),(764,172884214057994753364200401150315172708396),(766,3318037),(767,69827176136751),(768,4686036000755170132021),(769,3318043),(770,8302030245798761267240),(771,1153061709118496958),(772,127004465758340),(773,1148545463832289456),(774,3252517),(775,1112492474403037332),(777,3691372576),(781,16711950505),(782,5192923331761572231898179614187561),(784,1783483730447679532),(786,1819512527466643500),(787,1842030525603495980),(788,262463237929061735117369688068),(789,14942340130748496445506),(790,1139527817807437981),(791,9187307307257403048072),(792,1099008066954502340),(793,6789217066326187851933),(794,15436488871),(796,4021840609817492029444),(798,17181909161),(800,8560226106684992053330),(801,1819512527668027438),(802,3318087),(803,906210194384796718875747663942),(804,11275370536),(805,140204712976574),(808,140204444541112),(811,3318097),(812,15053110685878018850874),(817,1121530463137497257),(819,67623992074276),(820,3318111),(822,69827377741871),(823,73751264213558706180432020),(825,1148555359436914863),(826,15301902436),(827,16912515196),(831,17046732926),(832,302090316577803481804960055340),(838,1081398),(839,15436120166),(840,56631157776463),(842,15033466976),(843,12080676916),(847,69218862368708617372147772),(854,138548934582325),(861,572013781216305193),(874,572025877991931983),(880,572025879535558743),(883,125908377272456),(890,15503843494),(897,1117012568181407864),(904,574473699137772625688639185032),(910,15369773189),(914,122106193731488467680346156),(928,4686022489958167199788),(933,14228160596),(935,1081430),(937,1076416942568824873),(940,127558785466504),(942,136901010202788),(943,98966516506685),(945,16644079736),(949,120960574570644),(955,31435797989182994966487072),(963,68727664844845),(970,3136216737647807332357),(981,3837314625581896466439),(988,135255434215631),(990,1139514621251829917),(994,463924093772251215),(995,6308946005),(996,6383316631413488566420),(997,68726255427661),(998,69825297276990),(1000,8523595831),(1001,1013432525396541492),(1002,51682885427238),(1003,4161200181),(1006,117112082702469),(1008,9187586568371679174825),(1009,134702322122872),(1010,495453140528439366),(1011,120960574963893),(1013,1121530459982905468),(1015,136900540366996),(1016,1153058410315186389),(1018,9445881510652762488994),(1019,140754200355045),(1020,9003074083391570215081),(1024,16912310364),(1025,69827176415287),(1027,17181909176),(1028,101715295535144),(1029,9999908916),(1031,120960574922900),(1032,140752589652128),(1033,30240126828564),(1034,136905774579798),(1035,136905640345652),(1036,81919253856308),(1038,139104663568468),(1040,262470492037476332793191841836),(1047,101710597357608),(1049,572025878663045173),(1050,1153060607593390268),(1051,1153060606586618013),(1052,69827377856572),(1055,47834460618772),(1056,495452590638030889),(1060,1044961022799683748),(1063,32989040254996),(1064,117111746961556),(1065,69827377725500),(1066,1121512867863625780),(1067,136901613240372),(1068,69822679760934),(1069,9371900798748634554406),(1070,101165808459909),(1071,936844940499099784),(1072,127557644689544),(1075,274854729019115366590001463342),(1076,1044961022799421573),(1077,4685936918815998140457),(1078,9445881522749001547998),(1079,262473817100029646078455365636),(1080,981897982156111924),(1081,1139514621721690274),(1082,9002970490152766119957),(1084,32989040255012),(1086,554002134774620196),(1087,572010484829143110),(1090,4058752127206357917734),(1091,34088551882790),(1092,851279847053607069),(1094,3837377660034230853670),(1096,69827377856604),(1097,69822679785510),(1098,77380034150464824210858076),(1099,68723033915412),(1100,77380550686333686760734924),(1101,12416589991),(1103,68723033899040),(1105,1139538264443338916),(1107,572010484829167686),(1108,1139546507760279709),(1109,563017029805252677),(1111,68726725247027),(1112,8389492795),(1114,68725651431484),(1115,563000536661000252),(1116,141303955308668),(1117,1148538865957093533),(1120,71635791567149200395419796),(1121,8412526037911579992116),(1122,117112082825397),(1123,69825297104947),(1124,572008833883758630),(1127,1148553160883396798),(1128,21104030009139818081447655068085469228),(1129,1153061709319823535),(1130,5839167558),(1131,3691421734),(1132,5570486310),(1134,572010485164728352),(1135,68727664902197),(1136,69825297080375),(1137,563000534983155732),(1138,136905708339381),(1139,140754200363177),(1140,1153052362061488304),(1141,69827377741879),(1142,1121531562716471480),(1144,16912752764),(1145,572025878663061559),(1147,13355376725),(1149,563017030140862524),(1150,1153045214430625949),(1151,8302039249149591093288),(1152,66497856833787026402869393),(1153,436900846203306001),(1156,314470321470415540720478142508),(1157,454896551270432809),(1158,136905574113464),(1159,9002839869819446362245),(1163,140752589545632),(1164,9445746390018416705693),(1165,9076870067985174544455),(1166,136904701681848),(1167,136904701649080),(1169,9445872513899338244253),(1170,8117414171977224265876),(1171,465521072037195040879723323460),(1172,1153060609606852796),(1174,9408843893572164190248),(1178,544992186539229222),(1179,127008694124680),(1181,69827377872958),(1183,77380587633839737786450082),(1185,4161200147),(1186,563003286044188704),(1187,16980385949),(1191,30239925542919),(1198,68725651243067),(1199,1139538264174731440),(1200,136904298463327),(1201,4464575966839121977352),(1202,4464566955791106752548),(1208,16980582569),(1212,68725651152941),(1213,468396903785209861),(1214,8389361723),(1218,3837386691975785865248),(1220,486445941273698372),(1224,8523595835),(1225,8389484597),(1231,69827377455136),(1234,468400752277233669),(1235,1026940575633997924),(1237,1148555359436914878),(1245,932341890627543180),(1247,8560316187477793742984),(1249,1026917482600996964),(1250,1819512527466668073),(1253,119860593524822),(1255,563005484933161020),(1256,68723436609568),(1257,9408947493957323702462),(1260,468430992873914404),(1261,1071978770998018190),(1262,463926292258414633),(1264,136354073288824),(1269,1148554809681100897),(1270,633902378211985201893505482950),(1272,9261364504478491115668),(1273,1134960438653132854),(1276,9408974512256620175567),(1277,8560316187478465282246),(1281,69827377872990),(1282,9408654726442077364369),(1283,981901280825409620),(1285,936844940499099788),(1287,140204444647656),(1289,68722698330144),(1294,56628540227631),(1297,32988368994321),(1298,130300517253180),(1299,1148553160413692102),(1300,9187550532977523703905),(1305,101167217770629),(1312,1044942874816946247),(1314,62870636653085369849487496),(1316,125908847075538),(1318,1121527164602982497),(1321,1153051262550024368),(1322,563003285842878496),(1323,68725651120160),(1324,140752589668512),(1325,52232909922324),(1326,56628540227625),(1327,140752589668572),(1329,139102516387973),(1330,120960574529669),(1331,16980386012),(1335,1148545463832297679),(1337,1153061709118496990),(1339,549493036112338997),(1340,67),(1342,17114603728),(1343,125908377288852),(1346,1153061708313141438),(1347,140754602811582),(1348,9335178530960543547549),(1351,140204713099439),(1353,17181712591),(1354,17114800372),(1357,69823015346208),(1358,68723637919776),(1360,136904768757944),(1361,140754200477925),(1362,69827176546359),(1364,8523276338),(1365,8523276341),(1374,125908847075509),(1375,13960249513),(1376,9445804952206936891567),(1379,68726725247029),(1380,68723033915428),(1381,7563957791726800871560),(1383,1148557008569802909),(1388,1044962121103302792),(1392,127558449922184),(1394,140204712960220),(1396,139104932913336),(1402,1040432680737775752),(1406,544994935452770340),(1407,140203236311206),(1408,2576128490155799620174094440783916),(1409,604186074354943536044875022504),(1411,15089819494550180372486),(1412,563003285440069692),(1413,234198726703366148),(1414,170161456337575601869779096912309474443270),(1415,1157562007659970644),(1417,563000534513369133),(1418,391858251249369095),(1421,69825498636373),(1424,572010485164728400),(1426,50583374045252),(1427,9002961468658854166676),(1428,140754200363189),(1431,1035953266741813289),(1432,563003285574426644),(1434,17114800341),(1435,140204444541154),(1436,563003285440184340),(1441,1153045214430617760),(1448,454893802491289620),(1449,123314344747336099095494722),(1451,56628540252201),(1452,454892702778163205),(1453,1153060607526084765),(1454,33539064520742),(1459,3691298835),(1460,563017029335531597),(1463,14315123789751604518916),(1465,29140078370836),(1466,9445746397714998100125),(1467,68727664771117),(1474,1035953266741813302),(1478,1639378441399214124),(1483,1008926177124515936),(1484,1153060608801571021),(1487,9445872504003733618864),(1490,119687567288493311217205314),(1492,14765695109),(1493,140203236565158),(1495,16912310325),(1496,463904850171043881),(1497,34088820334630),(1498,140754200338616),(1501,140752589652125),(1503,549493036447842323),(1505,572024229798355023),(1506,74357719601440902301991080),(1508,468429889603969032),(1510,382836208453361669),(1512,15089936610131060293671),(1513,563017030879060045),(1515,906210193720700407676339077161),(1517,1819524075560099884),(1518,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b2279c08d0db1 0xdb414c8a77143a 0x2d4c16e86590c42 0x8fc12285df089a) (w 0x21e40408083160e 0x7743b287b71026 0x2d4c013836c83db 0x11dc3b287b70bce)) (q (w 0x1a43e383e50002 0x1efc3a2821b0e5e 0x9e1ac84b10f32 0x6e041801b107d) (w 0x250c46a84530065 0x9c019c00116ce 0xf941f081ed0036 0x86c39780690f8e))) (q (q (w 0x12c43cc83590e8a 0x4fc25d85ab0f7e 0x1cbc03481ec8037 0x1e40b380f50216) (w 0xf7c1f0855902f2 0x16ac23b83590df2 0x13942aa84b10f32 0x6c2ba8af50976)) (q (w 0x9e3df80010096 0x1040898573093d 0x9c46a82b50cee 0x423b87c707ca) (w 0x1e643df801b0976 0x2f1200dc7450962 0xe0c1ef84890ce6 0x109c2b98a6f056a)))) (q (q (q (w 0x11f43d7855509ca 0x12ec00d8715032e 0xd643df800108ee 0xf9c50787c28037) (w 0x12c43cc8359070a 0x3f43d284970036 0x1cbc38a801b0bb6 0x1edc1228454804f)) (q (w 0x1d94041844d10f2 0x12e438a8bb103f6 0x9c1ac872f03ba 0x9e38a812d16ce) (w 0x1e641ef83e70881 0x1ebc3e3801b0962 0x154c4728027804e 0x1e63d7801b091a))) (q (q (w 0x1f520cbc21f1219 0x1e603c8715025a 0x87c2ab87e30fd5 0x1e6403c83e7004e) (w 0x16f203cc01b0962 0x1d120f6c57d07fe 0x2aac3a2407980f2 0x16fc403801b1172)) (q (w 0x7ee00d8079027e 0xc9214cc04b00f1 0xe0e00d81fb09e6 0x18bc57a81110601) (w 0x1b62220c477043a 0xa641c184410cde 0xc9440b8097043a 0xda400d807903f6))))) (q (q (q (q (w 0x1e624782c08037 0x19dc1c88539121d 0xee43f34097814a 0x25404b41fb86ca) (w 0x52c16440978a9e 0xd5c1b28387056a 0x19dc15487dd0f16 0x25e47880970142)) (q (w 0x2c9a050c51f13e1 0x6c3c5421d8a46 0x25e04b82998ef6 0x1cb2164c4791311) (w 0x284a1c1c71f166a 0x2ea434b43918386 0x2afa220c71f0746 0x28c34b82a90296))) (q (q (w 0x52e37e871f0d86 0x682229c35114f9 0x104452a875f0632 0xe8c06780d5081a) (w 0x24c0218ba9014a 0x52c09f82230d2e 0x15a439785570e36 0x1c841c184530e46)) (q (w 0x23c052414b8e3e 0x66c18884d88913 0x130408288388337 0xc461f3866c820b) (w 0x297a24bcbd10d25 0x754039449f8b9a 0x75606c891880e7 0x2c92258c51f0b71)))) (q (q (q (w 0x13ce38f84bb875a 0xddc39183830abd 0xc941b487210aae 0x62c01481228707) (w 0x26fc04f816502c6 0x148c54a409f8952 0x229c43887311176 0xad429083230692)) (q (w 0xe0c16682d10e3e 0x128c39083770e46 0x48c02186968247 0xa5c1c184f28247) (w 0xc941bb87230246 0x1b2091c6c30e42 0x1b634382dd0986 0x15615a805501d5))) (q (q (w 0x1cc2075c1a10821 0xbe42c6418b8296 0x15ca0d0c3af0816 0x23cc393873111ee) (w 0xc5c013847d1186 0x1c6438f872108a2 0x9e09186fd0e5a 0x1c8a17cc2670bc5)) (q (w 0xda40c54027804e 0x23cc3904027804e 0x1c8c38c80270317 0x1cba013c5690e5e) (w 0x1c6439185690316 0xc5e26485068317 0x1cbc39183ad0881 0xc96091872d08a2)))))) (q (q (q (q (q (w 0xdb414b84670c81 0x62c398814b06b2 0x129c02583250e46 0x374013c721004e) (w 0x48442887d28297 0x54405871f06a2 0x9c091872d0e42 0x2252013c14b0d86)) (q (w 0x192c3c1412189b6 0xeec1e589ca8247 0x62e17d88aa8297 0xbee1fa83f91395) (w 0x9a409682bd0b61 0x16b431383a0857b 0x99c0b7422d845a 0x18342fe80871286))) (q (q (w 0x41e00b81070c22 0xc4a0b7c42509ed 0x15041bd4313801a 0xdde2bf8026864b) (w 0x11c21bdc1e508c5 0xa9c53f88490052 0xfdc18740298946 0x83c0d08b00861f)) (q (w 0x25721c1c56b05aa 0xbf431c43bb8486 0x5642ca843707ef 0x1444041836d1626) (w 0x7741d688fb11c6 0x85c0d2813287f3 0x203a099c1dd0fae 0xf1604a81a5878a)))) (q (q (q (w 0x13620f0c1e1177d 0xe5c20f430d861a 0x543be4397883a 0x54364440b8f1a) (w 0x54503441d8d96 0x5ac26c441f9396 0x1e0c00a8772884b 0x114649f80268883)) (q (w 0x1e0a231c3ad0d91 0x10e43bf446788d2 0xc4e18987808873 0x2302238c3af11a1) (w 0x11163e484450332 0x136c2e586e10e8d 0x121c21387391452 0x17543a287370fee))) (q (q (w 0x80409b44c38fee 0x1fdc2e784c289e7 0x148618a81368987 0x1e62291c51311bd) (w 0xf3c2d242d985b2 0x157e1248626879f 0x1b2a291c52303f1 0x14ea2b4c6c9006e)) (q (w 0xc1a2b2c5650746 0xf3409b430786a2 0x135c36288fd077a 0x17543f884c306a2) (w 0x15d639c8553091a 0x15f619f8349026d 0x229c09b82a10e69 0xb4416782b5057e))))) (q (q (q (q (w 0xccc0aa858e8aff 0xa8409b84e70dea 0xa5c25d873511da 0x15f42bf8553058e) (w 0x15d439b89eb0e8e 0x15ec1be4137891a 0x7c14842a18dc6 0x229c39a85410542)) (q (w 0x15fc09b82b5058a 0x27ac3a386e3091a 0x7e2be85750e6e 0xad44fd83351641) (w 0x4de39a83ad114e 0xd941e0808f0649 0xb8c09b82a18d8a 0x12344f58747003e))) (q (q (w 0x7e39b85750986 0x4ec162c4250a0d 0x15fc0aa83259136 0x100c2be84e70dea) (w 0x172c3a381690542 0x130c2a988ed0b36 0x160c2ba8405091a 0x100a0aac01f0e6e)) (q (w 0x1014261843f09ae 0x55400f857d0aea 0x10fc09b8746803f 0x1cdc0aa801f05c6) (w 0x7e2ba848d0986 0x7e00f81f10e89 0x4de24a85d511cd 0x247404f82390fdd)))) (q (q (q (w 0x4dc3cd82210096 0x150c3f0409f86d2 0x27e2a98495013e 0xaea0aac5431219) (w 0x87c0aa4169884e 0x8e60ee889682ab 0x2cc400d42a1803e 0xa8400d42bb806e)) (q (w 0x554013878d006e 0x2cc2228b028543 0x77c55184f901aa 0x124c2a9853f084e) (w 0x774242801a8167 0x1b6c05987a7003e 0x1e3401b82a100fe 0x9c04f871706d2))) (q (q (w 0x150c20b409f82aa 0x154c249839e8167 0x2ea40ff86da83bf 0x1bec16682bf0c12) (w 0x7fc154860883ff 0x27c3be84930df6 0x27c021867e813f 0x7fe179862a813f)) (q (w 0x1db2150c3e106bd 0xcce24a8553073e 0xccc2ea88f30edd 0x12542a9839f003e) (w 0xcce24a82210ace 0xccc19ac651013d 0x2ba43bd43338442 0x77e110833303be))))))) (q (q (q (q (q (q (w 0xcce2b5835914ed 0x91c199842b10f1 0x19ec1468a768667 0x155c01583330902) (w 0x7c3c9813f089e 0x194404f856b06b2 0xb6c013402b8442 0x154c09b877f0056)) (q (w 0x14f42cc402b83be 0xcd2015c02b05b2 0x2cc013824710a6 0x198c29e8299075a) (w 0xac0ef83690442 0x8541bd82188057 0x9a404f40b394f2 0x9a09bc43f003e))) (q (q (w 0x71c013415582aa 0x1c2409b855311ca 0x77e246801f0056 0x91c146c8e5004d) (w 0x77e2a9848d03be 0x77e0ef81f105b1 0xb6416dc247038d 0x77c00f81370ba2)) (q (w 0x10641a688fe826f 0x202407088fd1686 0x10fc04f88530746 0x91c09b891f0baa) (w 0x77c2e882d90aae 0x150c22b41378056 0x4de0ef8137004e 0x139c19f83250de9)))) (q (q (q (w 0x4361b2810c83bf 0xb6a192c18f0175 0x10fc04f433384d2 0xcd609b801f11e6) (w 0x29e40e3894f0c51 0x14fc0cb41c783ba 0x27a0cbc3350f02 0x9c00f8b370666)) (q (w 0x1c1c3c08427032e 0x1c1c485802b066a 0x91c00f81dd0056 0x23c360401f82aa) (w 0x55643e88de813f 0x2c2200fc335003d 0x65e1d68927047a 0x5fc0ad81e90661))) (q (q (w 0x109c52681690656 0x4dc01585530a7e 0x1e9209bc493003e 0x239409b816983e2) (w 0x4de00f85530926 0xa20b4c01f02d1 0x7c414c402986ca 0x109c24388e50052)) (q (w 0xac00f8553026e 0x77c0ad402982d2 0x1b64047810d10a2 0x124c47685410852) (w 0xac0f880290aa6 0x7c14c4029803e 0x33200fc1f10052 0xb5a014c06104ea))))) (q (q (q (q (w 0xae01480b700a2 0xe6209bc00b05e1 0x1364529415b8642 0x22642e081b102d6) (w 0x1d720b4c35113f6 0x12c254801f0602 0x5fe13182f882d7 0x21420efc2a90eb1)) (q (w 0x10cc1b741e9811e 0x7c61ac8bdd0b1a 0x7c42898395042d 0xaec01988d50032) (w 0xce1d680010976 0x19220f8c4011259 0x438342f19752 0x199c46f42f98e0a))) (q (q (w 0x18141784301848e 0x176153805c85e3 0x9a195c48f0c15 0x26ec0f3409b8136) (w 0x13b456085ba866b 0xdee0f486c086bf 0x7c16082a50c91 0xa9606886a705be)) (q (w 0x2374160ca950e2d 0xdec3828715075a 0x9c2a182a50e0e 0x2e9425c80ee85bf) (w 0x238c077c359128a 0x1c3c38082df048e 0xeb400f870d05e6 0x1c1c1bd87050e2a)))) (q (q (q (w 0x23401342a5854a 0xb7e12388e2811b 0x1c1215dc07f0575 0x27e38382bb013e) (w 0x10320f6c5cb03d9 0x23cc37f42bb81a2 0xa9438a81f10e2e 0x299432441f18e0e)) (q (w 0x1c141bdc6c10746 0xfca1cac715075a 0xab61748649055a 0x34435380630d82) (w 0xab603182ac85d3 0x1be066818d00dd 0x23cc38b855103d9 0x1b740bc86ff0462))) (q (q (w 0xbc14b84ba819b 0x1bc03080cd0322 0x1b7401e804d016e 0x1c1c36080af0d4e) (w 0x34406787050c92 0x1504086406f83ce 0xba40f3806f016f 0x27c15287150d82)) (q (w 0x23cc160406f83e2 0x3ba066c7070dfe 0x1c2c12382df139e 0x3342a1853f004e) (w 0x1c3c38080b70e0a 0x79c383801f0e1a 0x128c1928a86816f 0x1b7427585cb067e)))))) (q (q (q (q (q (w 0x3342db840c819b 0x27c1ca806f016e 0x1be3608715054a 0x9740cc804f0c91) (w 0x2e405f84ef015a 0x1922027c0530dba 0x14c505804f0132 0x1edc0068774809f)) (q (w 0x237c0be866680a7 0x2661228327050a 0x9a04fc255004d 0x87c01340ad8216) (w 0x2e61038026816f 0x9a05fc20b004d 0x8340134095812a 0x3be1028026819b))) (q (q (w 0x9a048c091004d 0x1524013410b8a86 0x6662a78026831b 0x9a0f6c54d004d) (w 0x43c01341f18436 0x7ae0f58026821f 0x9a102c24f004d 0x444013420784a2)) (q (w 0x45e08b80268223 0x88a08dc11b004d 0x7bc08e420b83de 0x83612c8026823b) (w 0x9a10dc4ff004d 0x2314013421f9112 0x93e43980268447 0x9a128c62d004d)))) (q (q (q (w 0x1f74013425584ae 0x966519802684af 0x9a12ecabd004d 0x27401342a5959e) (w 0xb065028026813b 0x9a174cb5b004d 0x6bc013432586c6 0xb5e16b8026835f)) (q (w 0x9a193c60f004d 0x7bc26a43638c66 0xe664548026872b 0x9a1e0cb29004d) (w 0x21a4013425384a6 0x4a6094802687e7 0x921d2c1ef0749 0x894013402583de))) (q (q (w 0xa7614e8026844b 0x9a0fdc1fb004d 0x2840134097812e 0x87610e80268143) (w 0x9a201c45b004d 0xf1401340498092 0x65e0cb8026878b 0x9a015c02b004d)) (q (w 0x7bc02e402782d6 0x13e0f7804e80bb 0x5ae3bc801f0ee5 0x83a0f7c4270715) (w 0x56e2b585b102b6 0xe2e041879503f9 0x2a623688e90151 0x5ae0b580370f05))))) (q (q (q (q (w 0x105e10f890105ad 0x8160f582050199 0x87a20cc2410abd 0xa3a014c02b0052) (w 0xa3e154802b8006 0x1512212c6ad109d 0x10ae42988390612 0x216a11bc0b7046d)) (q (w 0x186c382812d152a 0x1de411b8779103a 0x10fe4ec87708867 0x2fa00dc0370035) (w 0x1b5a222c51d0a5a 0x12642214457883a 0x1d3a151c2a30992 0x1ac41a981030552))) (q (q (w 0x1e342518a9b01a2 0x116e3b68541152a 0x1cda236c2470ac9 0x1e2a240c7070666) (w 0x8f412386cb079e 0xf3e21d84bd0b16 0x1cda21dc8151545 0x1e0c38385d5079e)) (q (w 0x1e2430d8781003e 0x10ea11bc789046e 0x2ed405b81dd10b2 0x7c3c18737025a) (w 0x1e2411b85d50e0e 0x86e287821a846f 0x8de3c4861b046d 0x49406881a90d61)))) (q (q (q (w 0x8dc3bf8893153a 0x1e2410d878904d2 0x6a429485628353 0x1e2425282210a7e) (w 0x1db4419828c8353 0x129411b877f073e 0x124365421b8f12 0xda4013439f839a)) (q (w 0x6a410d851d073e 0x1d3a013c7890442 0x884013876d013a 0x9e3c4821b0a5a) (w 0x9c123883308b5 0x18f43c482370efe 0x5fc11440278f12 0x27604187d710f2))) (q (q (w 0x884013830b0f19 0x25c43c440278f12 0x9e39b80270f16 0x1b2a0d4ca950f11) (w 0x6a43c6421b81aa 0x4b444980570353 0x1e2400f87830e6e 0x1cda114c0270e0e)) (q (w 0x91c38387810b16 0x8de01382290f16 0xb7c123836b1611 0x12040d4430b875a) (w 0x8dc29f82290f16 0x1cda013c789004e 0x6a638381db14ba 0x2dc10d82590e9d)))))))) (q (q (q (q (q (q (q (w 0x1d3a013c789004e 0x100c077811b8236 0x126c0b3421b847a 0x8a6088850f0376) (w 0x72e0e584fd02bd 0x1241fe81b10b85 0x494365877f02be 0x14c410b80d104c2)) (q (w 0x1ac439b828504fe 0x143c10d86eb0396 0x76c39b84450142 0x7b420180bf03d6) (w 0x1e0a024c2290222 0x2fc3a781a903de 0x46c0f680490806 0x9a40bb80348093))) (q (q (w 0x2fe0478a7e8143 0x46e02c857b0dcd 0x4da02ec49900b9 0xd940afc303067e) (w 0x4da02ec05d0236 0x1fe416683050646 0x14d4153854b0942 0x46c02c857b06ca)) (q (w 0x57c12e405d80ba 0x1761b2811b00ba 0xe5208dc291058d 0xa5416683dd0096) (w 0xc0c1a8829105da 0x292403884990236 0x16402e8223017e 0x4da02cc2a70a96)))) (q (q (q (w 0x45c223405d86ca 0x14a44e940718996 0x111a08dc401017f 0x116443f4137944a) (w 0x5de123852282bf 0x55a0d4c01b0905 0x55e17886c10792 0xcd20d8c1170199)) (q (w 0xb0420b805107a6 0x14636e82d70146 0x34420683a30ed5 0x55c38480950dba) (w 0x6e409287d48397 0x14413a84ed00c2 0x1daa030c6dd0582 0x1a9a0dcc6dd07a6))) (q (q (w 0x1c5c04a81cb00c2 0xd1c36081a911e6 0x1860ab87090dfe 0x26ea0dcc0950371) (w 0x288a0e5c2c1009a 0x274416e86270832 0x72c35380d102e6 0x6740dc81e70c92)) (q (w 0x28c38086dd0e1e 0x10620dcc3e107ca 0x115414082830382 0x3440b9862b05ba) (w 0xb5c028817b0d4e 0x1841f283e10372 0x23cc38b86c1068e 0x1b7438780950dfe))))) (q (q (q (q (w 0x55c38481a90e02 0xcdc150862a80a3 0xa040b9832d08aa 0x26437f824701a2) (w 0x1c24380870f01a2 0x1860d4805102ae 0x13e1e9834f009d 0x1a9c02782ad03cd)) (q (w 0x28c06a805100c2 0xdec429404f8d82 0x6a40278717048e 0x742027c70700a2) (w 0x1c22028c6c10dba 0x1c4c028806f02ae 0x1f1c383404f809e 0x1b2028c04f0e0a))) (q (q (w 0x168414040618632 0x11c1a9871080db 0x3440b886a700e6 0x1c415882d7019e) (w 0x10a436e844f06de 0x11dc18583ad06b2 0x1c2425d829705f2 0x13c382801b002a)) (q (w 0xedc46a40718e0e 0x110c37f84bd115e 0x1c438684270aaa 0x12ec185829703da) (w 0xf941f083ad0d82 0x5423b87090b6e 0x1c1c00d805105f2 0x2582038c04f0e0a)))) (q (q (q (w 0x1c4c037870901b2 0x14402782af00e2 0x2c4c04e40518d82 0x1c612382df03ba) (w 0x2c2204ec8f30035 0xeb41238ac70916 0x5b6271816c82af 0x5a20d4c63f0d12)) (q (w 0x7c2ea84a313f2 0x5a41fa84148373 0x5a61a882e3077a 0x14402781b903cd) (w 0xd44251816903aa 0x175400f82af00a2 0x13c38280150e26 0xf9401940518e0e))) (q (q (w 0x1bfc019c01b0f8e 0x1c24037871301a6 0x1c1c157801b00a2 0x13e360804f0e0a) (w 0xb92028c3cb1069 0xd2a037c703003e 0x15bc3eb861504ce 0x221a0b4c1dd000a)) (q (w 0x180205ac26f016a 0xb5439241b984d2 0x27cc39a41c184de 0x79e23186d883ab) (w 0x86e3be80370f19 0x1cda114c30b0ef9 0x97639a8237802a 0xdc358426f8e72)))))) (q (q (q (q (q (w 0x155c01342758d5e 0x169c17d849e854f 0x1ee423342ad878e 0x15e414b89cb0592) (w 0x168c0e784bd0a4e 0x33c2c4838d036e 0xf1c3c08811003a 0xab43c685d30a8e)) (q (w 0x2a4a00ec0590e6e 0x52c53341b78ba6 0x59c027414b836e 0x446088804e82cf) (w 0xb5a0dbc4bb0035 0x73e42f82c1148a 0x1d2c156c47f0001 0x1643b742af8cea))) (q (q (w 0xb8e02c873a858f 0x13a119c08f0465 0x1024474416382c6 0x3f40aa42e58b76) (w 0xbc6190803482ab 0x144c46382f9954a 0x1ae400a86ae860b 0x62c16443238d62)) (q (w 0xd04215418b897e 0x16c410784df09ba 0x174c02842c98ad6 0xa7e2bb829e80a3) (w 0xcb639b800d0861 0x154409688930cfd 0x25c4027837f0d1a 0x1d3c006870300de)))) (q (q (q (w 0xc17082ed05ce 0xa4c01582230cee 0xb8417683310006 0x1be33b800305ce) (w 0x14a198c4a7009d 0x16b41d040538036 0x5ae233816a866b 0x6a116c4b30459)) (q (w 0x2f7400d4337928a 0x4a602c81288683 0x4c209ec4ad0279 0x34c00d413189be) (w 0x3a614580e881a7 0x191a145c4af10cd 0x15ac2ff434788f2 0xa606b80288697))) (q (q (w 0x39a004c0090395 0x88402740e781f6 0x13a110c5670397 0x74c027434f894a) (w 0x2b6056804e83a7 0x13a1b2c49b009d 0x75c027436f8922 0x53e0a7804e83af)) (q (w 0x13a0e6c1cd009d 0x544027415d82ba 0x116022804e82a3 0x13a025c04b009d) (w 0x43c02740418082 0x4e609c804e821f 0x13a089c113009d 0x59402741f183e2))))) (q (q (q (q (w 0x13e0b0804e82cb 0x47a09dc13f0275 0x4fc08e411f827e 0x4fe09f820a823b) (w 0x2820b0c4ad0bf1 0x65408e40a183c6 0x47629f85e10892 0xac198804b0599)) (q (w 0x155451341958522 0x1ee03d84b48417 0xb360ac887503f9 0x19d20cac0030329) (w 0x1ba1bdc47f00b2 0x21d40bb438d8aca 0x3d422584bd158e 0xe3433a854b059a))) (q (q (w 0xac00182470526 0x6541bd806f052a 0xdee0d9813a859b 0x254001829306f9) (w 0x25601582cd0332 0xabe21482af0e9d 0x19fa166c195012a 0x1a3c25e85731122)) (q (w 0xeb423b847d0886 0x107c3a786950002 0x654166867503da 0xa4417082ed05ce) (w 0xa54015806f0006 0x1ba166c0950e96 0xb3404a874b0616 0x1d3a166c67508ee)))) (q (q (q (w 0x2543a582cd0002 0x1a5400a874e859b 0xabc04a874b059a 0x2a8204ac195012a) (w 0x19d2157c1cb069e 0x1a3408e82470b16 0xa54015806f016e 0x4760ca80950ec6)) (q (w 0x1d2c346809d0e9d 0x172c34a83790cfe 0xac08e85670baa 0xb84149806f0b06) (w 0x2543b1800305da 0xae04a87630946 0x1394033829108d5 0x19e1b7867f052a))) (q (q (w 0x7dc14385190f55 0x19e2aa806680df 0x8640f181a70609 0xc240754095842a) (w 0xe6a075c4110632 0x19fa08ec1751122 0x1e1c04a406780ce 0x2562b58269154a)) (q (w 0x13a0bac04b02c9 0x664066404f8096 0x74c0e68178832b 0xa1e1d68ac6834f) (w 0xa460258331059d 0x882149c47f08d9 0x3044d542958b96 0xd3c14a40c18186))))))) (q (q (q (q (q (q (w 0x14243a983308187 0xd3c11042958a1a 0x3ba166c5cf0443 0x1b32048c091021e) (w 0x18d40b142e1811a 0x1a5408982e782ce 0xbb60e981668227 0xb63ac802d05cd)) (q (w 0xd3c02581cb003e 0x1aec39c43058d2a 0x1e4414685330f36 0x1ce21bcc305003e) (w 0xde42a8879b0306 0x128c182801f0f22 0x4b444980b686f3 0x1e4418283790e72))) (q (q (w 0x14943cd437d803e 0x15c54a438d86fa 0xe343c784e10f32 0x2dc39c837d0f36) (w 0x15e182855706f2 0xb1c3c7818b0591 0x1e4c3a8873904d2 0x10e43cc80010ad6)) (q (w 0x17c2164c0570f2e 0x11dc08986950556 0x1dbc1ac847d0096 0x1e5c164803b00b2) (w 0x2c32089c44f00ae 0x238413682431286 0x2492136c1dd0ad6 0x8f41d186cd0422)))) (q (q (q (w 0x6741a5858d02f2 0x78c313822502c2 0xfac15c82dd03b6 0x9a4401818105c2) (w 0x10a43c986ed0ea2 0xd040898791084e 0x1b5400084770ad6 0x1e6439c82c706b2)) (q (w 0x58602b87970872 0x1a453b826d0b01 0x1b540b082d5016a 0x1d4421482c706b2) (w 0x1ce4089856b0f26 0x15c3cb84390f32 0x2d404a878e816b 0x10e43cc81130e72))) (q (q (w 0x1e3a05ac0570f2e 0x6540f6876f055a 0x49c10981db019a 0x15c3cb80ef03e2) (w 0x49c4b2878e81df 0x3d40568117037a 0x1bb413380ef05ae 0x1e5c0ce80b50f36)) (q (w 0x3be39c86cd00ae 0xb84077821f0d99 0x1f5a077c19d0dda 0x4163411384ce) (w 0x3bc0898738822f 0x44e121841a81df 0x5861c3831d0709 0x7c42b880f5009d))))) (q (q (q (q (w 0x1e5c21c87990e72 0x5d2027c33100ae 0x1a52027c04f0662 0x59c07a8571021e) (w 0x15c3cb84390f32 0x235c0f841758096 0x13c092833102ea 0x235c1b1404f8e72)) (q (w 0x1ce409286ed0d9a 0x1a520a7c151029e 0x3d419881630082 0x1ce436682d70ae2) (w 0x10e43cc80b50f36 0x7340a780570f2e 0x10602781d30dda 0xc240df81610021))) (q (q (w 0x2d43a884e906c2 0x15c3cb84390f32 0x463c984550cd2 0x21c226835900d1) (w 0x40422a85fd0022 0x5c12387930ea2 0x1e5c21c87990ae2 0x942f8401180ae)) (q (w 0xd641b588b70746 0x1fc36680cf02ba 0x7e413f80110f1e 0x6ec44f824703ba) (w 0x1e5c21c87990e72 0x75c02081f100ae 0x1e3c163804f03a6 0x7740fc827f0022)))) (q (q (q (w 0x1040f882470e72 0x10e43cc804f0376 0x1e62008c0570f2e 0x15c3cb84390526) (w 0x1643c740258ede 0x1dbc00880250083 0x3dc0f98680804b 0x13c2b88738809f)) (q (w 0x9c413f404f8b0a 0x22c407b814301ce 0x22dc1d8804f0602 0x11fc23e878f06d6) (w 0x41ac808108ee 0x2d43c98247004a 0x10e43cc801101de 0x233a012c0570f2e))) (q (q (w 0x4ec3dc8b970366 0x13945d584270546 0x1e3c3c881ed0aaa 0x2d43cd847f08fa) (w 0x13e02b87970022 0x1e04480070bf5 0x15c3cb804f022d 0x25ec2ad40e7804a)) (q (w 0x4b442089dd16ce 0x2d43a8812f0e72 0x15c3cb801101de 0x39c3c78025009e) (w 0x8645e48454822f 0x17dc2fe85d90062 0x246a018cb670112 0xf7c1c38261017e)))))) (q (q (q (q (q (w 0x1c27483611286 0x155401881250256 0x10f42108474800f 0x3fc4bd8019024a) (w 0xc400387388063 0x45c3c8855509ca 0x13c00080e70f1e 0x1e6c3c98751004a)) (q (w 0x15c3cb8011016a 0x10f414b8222800f 0x1e1c13182cb01fe 0x14541b08217042a) (w 0x1d4428c851106ae 0x1dbc21c87990f26 0x9602b87970002 0x2d43cd852f0415))) (q (q (w 0x8640928afe8063 0xf7c01889ab04c2 0x941c38385056a 0x13c00880b50f36) (w 0x11545d940258e72 0x1e42018c1c3138a 0x17743444025804a 0x27745b384e30d2a)) (q (w 0x94097812d1082 0x4407780b50ea2 0x10439c80570f2e 0x1e5c02780010ede) (w 0xbfc09e402580ae 0x5dc471811301fa 0x9412381fd16e6 0x1e640778011000e)))) (q (q (q (w 0x1e02b87970872 0x167c127830306bd 0x6342bb84cd053e 0x9609688848023) (w 0x1432005c00b0055 0x1061b284cb03a6 0xd1a027c51d0961 0x15e49a87e5092e)) (q (w 0x9ac044c18f0289 0xfec00540e789ca 0x1c3bf40ef8512 0x1cd400087368227) (w 0x55c1d68070822f 0x50e056836280e3 0x1aa0a2cacb0015 0x2a035c5c706ca))) (q (q (w 0x2b9413083c3150e 0x53e2e387810fae 0x59a008c0110015 0xd941b181cd0096) (w 0x1220a8c11103e2 0x18c005404983e2 0x7c40a182d680c7 0x55c185873a8287)) (q (w 0x20453c813282bb 0x53a099c7d704c6 0x15dc2e387811246 0x1c4099829908ca) (w 0xe2c08b81dd109e 0x1c600086cb0f0a 0x1404322869302d9 0x108c06389850c86))))) (q (q (q (q (w 0xd4c0eb83d882c7 0x58c06780d104ea 0x171c02f88370f02 0x1c411e82470532) (w 0x1e0c19885ab0096 0x43bf86cb0f0a 0xcdc1d680ea80e3 0x1e1409940eb8036)) (q (w 0x1cdc427887902fa 0xe2c53c828501d6 0x1f1417e846081d7 0x34c0db82871326) (w 0xa62099c01b06b2 0xc2c0eb8acb029e 0x1e0436587370d62 0x3ac06780d10266))) (q (q (w 0x17c3c040eb8716 0x8f4123801b0532 0xcc402580ea8267 0x1e72075c4790266) (w 0x5ac3d781570616 0xcc4038811301d6 0xc1c070841c80e3 0xcc41a8804b0522)) (q (w 0x1ef2038c0710b9a 0x1abc364835310be 0x24a403580cf01a2 0x12c00187710b8e) (w 0x782035c77b0aee 0x1f5c27b84b5045a 0x3ae4278879002e 0x113403e82a10155)))) (q (q (q (w 0x1f630181dd16b2 0x7d421f8b8d15f9 0x190c280868700fa 0x1d243ba80eb047e) (w 0xce450e84230852 0x1ac39a81dd08ca 0x2c4a035c76f0ee6 0x2b1a03ec099080e)) (q (w 0x41c1d78099897e 0xa840b0807d1042 0x1f5c03d84f704c6 0x8e450e8339002e) (w 0x1ac39a81dd0ae2 0x1db43b987490eea 0x1ae22980710ede 0x14a454787bd0d91))) (q (q (w 0x1cd443c80f51146 0x2ae001805f047a 0x774083807d02dd 0x1f611c8571002e) (w 0x1dbc055877b0e6a 0x114c3b8876d0eea 0x1dcc035847708f2 0x2b4176406b80e2)) (q (w 0x50c1cc8a8e80e3 0x437586cb03e2 0x2b61a981ce8157 0x33c06886b10d96) (w 0x290402b40eb8dd6 0x25f42088a57052e 0x2ac14c83ad032e 0x1e0421180eb130a))))))))) (q (q (q (q (q (q (q (q (w 0x16ac02581f10092 0x1dfc3c2878300d6 0xb3a02bc0010662 0x17340a58ae100aa) (w 0x1243c0833106a2 0x15c3c180010096 0x2ce202ac06b0002 0xb9a02bc3ad116a)) (q (w 0x4da055c04b03e2 0x1e02083c8b7052e 0xc0a8413788f2 0xce0698032829f) (w 0x2e1401981370f05 0x1ac0a7803b8076 0x4a409b415180aa 0xde001803708ce))) (q (q (w 0x7ac05c823d020d 0x7c40b381e7034e 0xa64001804b0226 0xec23b81ed0222) (w 0x1540358151006e 0x17b416b8456806f 0x444020839d05f6 0x11e43c083510b9a)) (q (w 0xc01b80150882 0xde035855700aa 0xcc4055810f0e95 0x2a01bc03700d6) (w 0x1cdc1c782bf07fe 0xa642e3886d1732 0xdbc27285550036 0xdbc0ae403b806e)))) (q (q (q (w 0xec123811307f2 0x2ec2dd403b806e 0x15541a880e7031e 0xdbc01d85cd09ca) (w 0x29201dc003006e 0x15544f640418096 0x73409c816480ab 0x94c14c406b86de)) (q (w 0x2ae01b803b0006 0x4440f681ef00cd 0x50c36240678b56 0xc0f8804b00d6) (w 0x156205cc03b006e 0x1554075840d07be 0x1ac0bc83ad09ca 0xcc0f8804b00e2))) (q (q (w 0xdbc01d80030172 0x2ae08980ab006e 0x462e685c90021 0xb9406780bd0839) (w 0x66c11a82310b9a 0x140c0d3830d0c0e 0xd34474818f01ce 0x4403389f90016)) (q (w 0x13941b781890b9a 0xec01b85550006 0x5fc2fb40118156 0xee00b80870fae) (w 0x19e03e810102d2 0x221c0e981250151 0x98405d840107fe 0x15542e3864b10da))))) (q (q (q (q (w 0x8e2043c36f09ca 0x1dec033c57100ce 0xdc2278003010e 0x1cd43b6876f0eea) (w 0x69c26840878022 0xff42ac87f500aa 0x6241b784e50aaa 0xc01b80870b9a)) (q (w 0x12c035814280ab 0xdc02a86c903e2 0x3c2008c0110006 0xeec31040558102) (w 0x15653c80550bbe 0x21e0f6809f0361 0x27e0f2835d0a35 0xa61ff80af0051))) (q (q (w 0x1cda054c1230531 0x3dc1fb40ab8036 0xdb40ac8157050e 0xeb44718083116a) (w 0xfdc14340af848e 0x2bc00840b99626 0x2a055c1130156 0x7b446782bf0546)) (q (w 0x15542728573084e 0x11f423f873d0e76 0x984057c011022e 0x20416540ab8156) (w 0x29e45a8888d08ca 0x4f2040c1dd179a 0xa1c58483bf05fa 0x2f612381dd02ae)))) (q (q (q (w 0x2c22073c17f16dd 0x1042075c3ad0b26 0x9e4158840d00c2 0x5fc313867d01d6) (w 0x2004133826314f2 0x1412030c583075a 0x4b442089dd01f2 0x534002803881e3)) (q (w 0x16544d28437010a 0xeb407982851612 0x212002c5f70bd6 0x296c21684ab013e) (w 0x208408e835b0ada 0x9e420684110632 0x98c0bf85f7000a 0x160c1d6880104ce))) (q (q (w 0x39a002c47314f2 0x99c13185e50ac2 0x21615286ca8073 0x2d5c01c80f90f02) (w 0x258c09681470026 0x2a414c878508fa 0x4413085ab0036 0x1403040138156)) (q (w 0x41318267017a 0xb5c09285f2800b 0x61c36582c1028e 0x9240cf85950d62) (w 0xc000800502f6 0x4c05e83ad04c2 0x44055826304ce 0x1e0c5d58780800b)))))) (q (q (q (q (q (w 0x118410b8161024a 0x144c288801905fa 0x15c584822f0b2a 0x11fc030824916ee) (w 0xeb4400800508fa 0x2ac00880130b06 0x12ac4d28372800b 0x15c00c8b088027)) (q (w 0x1c002877e8033 0x43bf4005800a 0x15e11b80048073 0x181c195848f0111) (w 0x1861a885cd09ca 0x4b422e8517042d 0x2a1426d84e50882 0x15c00885cd04c2))) (q (q (w 0x1842204057800a 0x186008800308fa 0x16130800500ae 0x20202bc37b1755) (w 0x165c0054081847e 0x1e04040825505d2 0xc2e3805f106e 0x4413f823d0f0a)) (q (w 0x2ca040c001000a 0x20414c83ad0026 0x1dfc3c286cb0e6e 0x4e00080050022) (w 0x25c39b80810d95 0x1413f8249048a 0xefa009c0130002 0x974009408183ba)))) (q (q (q (w 0x139401284408113 0x332012c01109b6 0x51c0ed80f5011a 0x1ee204fc12d0426) (w 0x624539841f0a5e 0x13c04f84410aaa 0xbac06785cd16ea 0x8f40a582990d96)) (q (w 0x94000827f0506 0x1400980890022 0x1cf2009c01307fa 0x4cc13f402588fa) (w 0x44009847f000a 0x1cec02b80ae809f 0x4c23f8025009e 0x11c05640258022))) (q (q (w 0xc35a86d10266 0x226008847f08fa 0x14644578b690279 0x4ec109819d0a26) (w 0x270a04fcbab024a 0xc36786b30582 0x27a055c01108fe 0xa645ae83ad0492)) (q (w 0x2ac5d5805f024a 0x33c11e8089009e 0x14141827f05de 0x44009811308fe) (w 0x11f42204005804a 0x9600280130022 0x94027c0570f01 0x11fc002801500c2))))) (q (q (q (q (w 0xcea002c0110026 0x19f4075827d0562 0x25f431285e30cae 0x171c5cf4013875a) (w 0x9400987ae804b 0x6f40e186b506a6 0x2cbc3c887a90392 0x45c23b847d08fe)) (q (w 0x9600281bb0022 0x40088b570109 0x1a2446c84fa80bf 0x2774420842309c6) (w 0xa64096805f0f02 0x6f40e187830f0a 0x4401280050b56 0x3c43c1405f8002))) (q (q (w 0x40e481bd0026 0xeb44bc85831002 0x1dfc2d58011000a 0x96012800100be) (w 0x4a02fc01b0f05 0xeb44bc81c9037a 0x44c3d4805f0027 0x44012847d08fe)) (q (w 0x9dc3eb4025800a 0x15c1b382530b16 0x1400180a90532 0x45c0008025089e) (w 0x64059405f8022 0x195c19d827b04fa 0x4c4be86250f96 0x160c40081c9037a)))) (q (q (q (w 0x4408b83ad12f2 0x6601c805f000a 0x6c227804f0151 0x4400c847f004a) (w 0xeb44008012804b 0x6423f80250b06 0x4e0898011000a 0x2964023807705f5)) (q (w 0x540dd80e31022 0x155c19183550b9a 0x4c00280110392 0x4e0cf86ae800b) (w 0x4200cc0050e69 0x2c4005402596ae 0x165c0f5823b053e 0x634228824f0176))) (q (q (w 0x171c2f6802504aa 0x643b980030aee 0xec11c4039800a 0x1d2a01dc5710102) (w 0xc41f8404f801e 0xc4027844c8063 0x2d9c3a487750722 0x140088339025a)) (q (w 0x2401e8144809f 0x234014874b0013 0x33c06886af0582 0x1dec364803b009e) (w 0x2d9c3ba80030072 0x1dbc00c8773025a 0xe6002876d0022 0x8f410380730025))))))) (q (q (q (q (q (q (w 0x6343b8829f052a 0x171c26680250252 0x143b780110006 0xbdc31540138692) (w 0x10342078031074e 0x73a012c12d0722 0x9406886af008e 0x1dec36480d50076)) (q (w 0x2c17983490026 0xe41ef83ff0802 0x1db400c812d16ce 0x1d243ba80030ee6) (w 0x4e002876f0022 0x1b22012c0fd00dd 0xffc200800b07ae 0x192c43688d304e6))) (q (q (w 0x13942aa80030b8e 0x71c2628baa8063 0x20407e80fb0ee2 0xc43bd8571048e) (w 0x6400980050eea 0x143b640318022 0x18ac1f289028073 0xbbc0b984550542)) (q (w 0x24015403b8722 0xc01482c10013 0xea014c0d5011a 0xa4357403b81a2) (w 0x94c3bd86c90076 0x1dd400180310072 0x143b780110e92 0x4e22980190026)))) (q (q (q (w 0x233c0058349062d 0x11dc02b813b0356 0xafc5d584e50aaa 0x1dcc23f87710ae6) (w 0x14008801308fa 0x46049802a800b 0x4e198804b10c1 0x35c565806300e9)) (q (w 0x641a2800a8033 0x6606b81d71596 0x1b3a014c1a30069 0xc1274031811e) (w 0xf600182c08073 0xb5a027c003035d 0xc1b140578006 0x18600181d080bf))) (q (q (w 0x2ea031c0030ed5 0xc039406f8006 0x1d6001823280e7 0x165a03bc003039d) (w 0xc0a140858006 0x226187800a8007 0xe02049c3330f5d 0x18436b409f8a3e)) (q (w 0x1f0447987bf0bd2 0xb42054c7430f12 0x2174154813f0662 0x28c4f087630086) (w 0x10e05486d701aa 0x91c45b81570171 0x20e1d682df0106 0x6c3a180a983ba))))) (q (q (q (q (w 0x10e3c480430ef2 0xfc15b80790205 0xfe1a98ba90552 0x7742298aa90f81) (w 0x10e02187970e86 0x10203cc0590f49 0x154425b80ab81aa 0x2962056c1cb11da)) (q (w 0x1e9a057c0ed01de 0x23c05540b180b2 0x1b6a059c6c50157 0x10c1a783e7015a) (w 0xb3402140ad804e 0x16fc05586d88173 0xb9a055c0430172 0x23ac01080b98096))) (q (q (w 0x10c1a7801f0396 0x2ca055c0ad0156 0x2ae02180ab0396 0x9a4110820f161d) (w 0x2ac3be873507ce 0x10c06180270086 0x1ebc03086d08157 0x2c2056c043003e)) (q (w 0x2ce055802710d6 0x2cc1bf85270c39 0x10c2a080ad0b9e 0x2aac3e140ad8156) (w 0x1d1416980ad815a 0x24c3d840ad815a 0x2c2049c043003e 0x91c04986bb0b16)))) (q (q (q (w 0x11ec2b240938b06 0x2ce00f873c8163 0x91c05980b105c5 0x2ac02180ad0126) (w 0x24e0218541152a 0x1dcc39a812d10b5 0xa62056c043003e 0x1494194877109c2)) (q (w 0x24c2518735015a 0x2ba049c0430156 0x44c02185d501ba 0x114c3be40ab8126) (w 0xabc21982d90666 0x44c05587730e6a 0x24e021801f0126 0x1d1a055c1570035))) (q (q (w 0x6c1d6824710a6 0x6c0548093004e 0x1cea056c093004e 0x10c05680a90a4a) (w 0x24c013801b000e 0x2a405580068153 0xaba054c0270126 0x6c05480430666)) (q (w 0x2a049c0270126 0x2eec1cb83cd122e 0x24c36280ab81c2 0x10c05485d506a2) (w 0xd4405586da8127 0x24c02180a90baa 0x1eba021c0a908a6 0x34365409388ce)))))) (q (q (q (q (q (w 0x130441c40a98db2 0x1b843c940ab8496 0xcb43a240ad895e 0x2c621781f6815f) (w 0x46a00cc0450031 0x1e92022ca6f09e2 0x21e42c580f5065e 0x14e02987848167)) (q (w 0x1df205dc0050435 0x28c00540bd800a 0xebc1ed40c3808a 0x27c02e8088819b) (w 0x3641e481a50402 0x2c1dc849e80bb 0x17436d89f907fa 0x2260d2833100b2))) (q (q (w 0x55429d82ff0049 0x96123804308fe 0xcc4025828f15c1 0x41ac8184819f) (w 0x52c3c540d98036 0x6e2071c11301c3 0xcf416740e794f2 0x4c00540eb857e)) (q (w 0x6e43c680050312 0x10c02580eb0e6e 0x38c3c1836f14f2 0x8f40c940e38226) (w 0x2a028c05112be 0x24dc00982bf05ea 0x38c003804b06a2 0x3b6021826f01d7)))) (q (q (q (w 0x38c07383a50531 0x39e07680eb0b56 0x10c00a80cf0179 0x33e071800701ce) (w 0x1fe03f808f0849 0x110419881df0055 0x38c0038043019e 0x34435540078096)) (q (w 0x28c13080190502 0x1b14009836f0186 0x1c3a380af048e 0x214a00cc043089e) (w 0x6405782470586 0x19c00340198086 0x33e555801880cf 0x32406582bf13b5))) (q (q (w 0x139406180a31396 0xdbc3c680130d96 0x30c13087d68193 0x19c3e186d903d2) (w 0x113c064800d175e 0xdbc00c804306d2 0x5c0b74019819e 0x5e0ee81f903ee)) (q (w 0x77400280830ef9 0x29e40dc80838086 0x326555821a8187 0x113c00380c30532) (w 0x30e0218019000a 0x6406188330e69 0x1d1a003c44f000e 0x10c00c80c3000a))))) (q (q (q (q (w 0x6400382988197 0x6406184310196 0x6658d8734800f 0x189c31580cd0131) (w 0x98c22a83e507c2 0x119412387d7002e 0x77453c8a1d00fa 0x10c0068baf00ce)) (q (w 0x1ea4033407d86d2 0x222033c0070f5e 0x44c021800d00fe 0xcd40f0407d80fa) (w 0x98c072862709d2 0x29e401587d7001e 0x119421181dd143a 0x14e029807903ba))) (q (q (w 0x341b4806700fa 0x77c3a7407d8086 0x1c03e804b0662 0x1e2c03080a880fb) (w 0xcc40ef868c8113 0x1f6025807d000e 0xbfc1f683eb0765 0x20e4429820f095a)) (q (w 0x266134824714f2 0x11c412f8603014d 0x5c47081c11786 0x29e403382d509d2) (w 0xf9c2b585b30dc2 0x2ac238885280cf 0x1cf417182471322 0x2ebc37081a100ce)))) (q (q (q (w 0xda40038a7907ce 0x29e021856b001a 0x1f405383690131 0x37417a84f28153) (w 0x214c00983510746 0x29c08980a9048e 0x14c05740a780fa 0x29c0498043001a)) (q (w 0x3a2029c043000e 0x24ec25f80b10642 0x1e0441c884f041e 0xda40ee826900b2) (w 0x1cdc123856b0f0a 0x14c044805300fa 0x20c08940538086 0x1df420587470036))) (q (q (w 0x10c0038053006e 0x29e40dc873c80fb 0x36403387348107 0xf9c4c981a10106) (w 0x160c0218053000e 0x262033c07d0ad6 0x19c089826f002a 0x19e021807d00a6)) (q (w 0x23242da87cd02bd 0x15a2041c26907ce 0x10c0418439128e 0x19c14c8093015e) (w 0x1f40298043000e 0xec41d4815a80cf 0x20cc2b58a790b22 0x1e343c28269048e)))))))) (q (q (q (q (q (q (w 0x1db40218007006e 0x19c39b806700a6 0x226555878c80fb 0x1c029803700ce) (w 0x10c03e80af0086 0x1c5ab8092800f 0x18436540378086 0x217433b40538f16)) (q (w 0x3405986ad01aa 0x10c003803700a6 0x2bc0038557027e 0x4543a740378086) (w 0x1e0407a86cb08be 0x67c2c588790d62 0x312029c007048e 0x2d5c46b807b0282))) (q (q (w 0x5c07d864507ca 0x91c11c8ac908aa 0x7744a7808105b6 0x264c1b48053000e) (w 0x941714017806e 0x5c39b8369000e 0x1a7c3674017806e 0x29401580230232)) (q (w 0xa4c43c80f50422 0x10c003824700fe 0x155c09f81130b06 0x8e0218037000e) (w 0x1d43624025802e 0x4fc00b8113004a 0x5e02180070aae 0xa841c4846f0705)))) (q (q (q (w 0x101453c83e7015a 0x10c00280c8804b 0x2aac08b40378532 0x10c002821b00a7) (w 0x222030c0170532 0x10c00b8117000a 0x4012877c80cf 0x14089806100ce)) (q (w 0x960218017022e 0x1401280530815 0xc4a00bc043002e 0x23c02e402580b2) (w 0x5c23f802480a7 0xed2012c0070086 0x4fc0cf80310212 0x9403c8557048e))) (q (q (w 0x10c00b847f00b2 0x11fc1718023000e 0x8e0038043002e 0x9602180af006e) (w 0x5c23b830b0ed9 0xccc00c40318046 0x940188023000e 0x1400b84770452)) (q (w 0x6601280430046 0x44c13783330815 0x1400380250032 0x15200cc0430046) (w 0x1a40898311075a 0x545e6829905aa 0x1e043d3873b06b2 0x643b8879f0626))))) (q (q (q (q (w 0x14003801708fe 0x2a22003c0430046 0x65200bc007041a 0x26c10682510a72) (w 0x27c00b4019800e 0x5e003809b07aa 0x652011c0070091 0x21640a381db01ea)) (q (w 0x9040148035024e 0x60c2f78181047a 0x15ac53c893b095e 0x22012c00704d2) (w 0x1c05180d5007a 0x1ec401d86b50013 0xa653c87a90da2 0xc7c4cf82f911d5))) (q (q (w 0x1c0f840318ad6 0xeb4090893a806b 0x1c20280970bae 0x96c026874e806f) (w 0x7b426981351396 0xd4c42f8039098e 0x15a400380db008e 0x9a424c8353006e)) (q (w 0x1e3439b85af0d62 0x1643b68023000a 0x71405c40238f12 0xde003811106ca) (w 0x1b6c01cc8f30d89 0xd40a78037012e 0x1c0118059000a 0x60c0ec8468806f)))) (q (q (q (w 0xa6424c803d84d2 0x89a021c05911e6 0x7541ac856b01a6 0x10c39a80af065a) (w 0x1152021c0590852 0x2c542d481610b0e 0x165445783ef0492 0x1ec431884bd0b1a)) (q (w 0x41b6847d052e 0x1eec2ae809706b2 0x10c05d877d0e8e 0x16400281ed006e) (w 0x21a01bc0070046 0x10e003829d0a6e 0x1bc05f83f30ec5 0xaec35c4049800e))) (q (q (w 0x2784264850700e6 0x1241ef83ff0b3a 0x10c02b817109da 0xeb424c86d7011a) (w 0x1c02c87790036 0x1de43a1809d0f82 0x8e01b802300b2 0xde00380d700ed)) (q (w 0x10e0038b0f0781 0xa3429483f30055 0x8e0038023093a 0x142a024c01b054d) (w 0x6d40d582090826 0xd0c15f86f50276 0x1c74015404d89ce 0x15e003809a80ab)))))) (q (q (q (q (q (w 0x66202cc0070215 0x1c1064061800e 0x1a6003881880cf 0x2152037c007105d) (w 0x1c42b4075800e 0x1e6003837680ef 0x93203dc00704a9 0x1c12b407d800e)) (q (w 0x206003825880ff 0xc92043c0071615 0x1c0274089800e 0x2360038326809f) (w 0x87202fc00700bd 0x1c04b408f800e 0x26600383c4812f 0x2da04dc00703f5))) (q (q (w 0x1c102409f800e 0x29e003810e8147 0xa048c0070121 0x1c0384003800e) (w 0x1e003819480e3 0x282011c0230225 0x137c26e88590302 0x102c2b58269057a)) (q (w 0x8a054c12d000a 0x204015402380aa 0xbc2040c0dd00ab 0x83c49d82410492) (w 0x2f43bc40ab8bde 0x1e24002878c815b 0x1400a879a8163 0xd4c14782d08167)))) (q (q (q (w 0x16bc3588047091e 0x1bc05bc1830f06 0x29c154802e80df 0x35406d802b00b6) (w 0xcc4009805500e2 0x2dc009c0110096 0x1dfc39b876d00de 0x16e1458152805f)) (q (w 0x1e1405581270431 0x1dda037c18304d2 0x2443a740718756 0x19e01a80670123) (w 0x15ac47d823d0121 0xd41b480670532 0x16a033c77f0d96 0x1b4038807d0306))) (q (q (w 0x1e143a68281063e 0x1e0423f826907c6 0x21c437405b8046 0x86400781e50256) (w 0x101c134802b1552 0x1e043e883e900b6 0x1e24017877f00ce 0x19c03780230f0a)) (q (w 0xa9c39b802f0e9a 0xbe01a8012801f 0x76202dc083001d 0x3c3b9826906de) (w 0x3c00d805b005e 0x1d0a033c00f11e6 0x22a036c067015e 0x6845ed84710cae))))) (q (q (q (q (w 0x99425784dd020a 0x11e4211820f1406 0x1cec037c56b07ce 0x1a32038c02314f2) (w 0x12c035805f014e 0x1c401c80350e7a 0x19c007806d0e86 0x15606a80548073)) (q (w 0x19c0e5805f8d8a 0x133c08f40398072 0x8c53180170032 0x25c007800d0dae) (w 0x123c049400d8072 0xa64196805b007a 0x6c00687790072 0x14843a0400d801e))) (q (q (w 0x1bc3c3810d03d2 0x1842b583e70e76 0x8c02b88f314f2 0x5e00788f30d8a) (w 0x3c00b88f30e85 0x11fc08b4017801a 0x8c00788f30e76 0x1de404e87428033)) (q (w 0x3400b800f0032 0x234476400d8072 0x1fc08f4017813e 0x22400b852b0322) (w 0x8c008809f11da 0x3401c80178946 0x12425180428033 0x23cc03b805e8073)))) (q (q (w 0x3c00680190072 0x3405a800e801b 0x3e0118780801b 0x3401a80dd0081) (w 0x1344d340198022 0x44247809900c6 0x60c3ce80230136 0x3400a87710032)) (q (w 0x8c39d8023001e 0x175404f8806801f 0x3c3d1800d002b 0x28442c400f8046) (w 0x24ec190812d0262 0x11fc3c38269041e 0xcc00f0ad6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,140199410769960),(2,17114497145),(3,959370086669648020),(4,140202028015761),(5,14631420108),(6,1835135),(7,1040484),(8,1745045),(9,14295695400),(10,2040033),(11,16711852073),(12,4686036011203013566505),(13,8322211925),(14,1139534415078039638),(15,2040039),(16,139649050722388),(17,229),(18,527407191676933740241978056745),(19,983126),(20,4665481609382395232804715358511145),(21,132),(22,8560325179279724814376),(23,1744936),(24,38388006918180305199505440),(25,4464548962836026941480),(26,1515560),(27,1148532264726044808),(29,309517049934625056152720056337),(31,9298167936574603534469),(34,1148545463832142014),(37,1122344),(38,8560329705425045413929),(39,140204712902876),(40,9335097460119399555127),(41,15101239453),(42,1507485),(43,14295474325),(44,2040053),(46,123709353599124),(48,2007253),(49,14765695124),(50,139647976980564),(52,9999908918),(53,1040432680737505320),(57,12483698833),(58,136903426252884),(60,1148555906038071444),(61,17114833069),(63,14295908485),(64,1843384),(66,140754602811564),(71,116010826104980),(73,126452159684710),(74,572025878998720567),(75,2064508),(79,2039993),(81,1098981124422738068),(83,11074052136),(84,68009899335826624714563625),(85,38388006936220543708807214),(86,136353669955668),(87,8322490422),(88,136353669955670),(89,7821987007332795211861),(92,1044961569736523816),(95,1148548762098712766),(96,140204511649953),(99,468430992873742368),(112,15100510294),(124,463926289976598566),(134,1098998719897116820),(137,1835104),(151,4464575992130506661895),(157,11678310441),(185,563003284902903825),(193,69825901027369),(197,4612235524109293625421),(207,53330340814865),(212,970583075800442688314964295726),(214,1459212463857246217),(229,16711622696),(244,14295867549),(255,14942785995908504469570),(257,544994385696464934),(277,123709958095056),(311,116556353503286),(312,38085074311363111413989420),(333,9150598491985956544632),(345,1076487319165960318),(354,623993719446414914264226988207),(375,53330475032593),(397,140754468741339),(408,1908776),(411,436900846740611104),(423,16712015912),(440,139103053717710),(442,779210707002597512),(456,68722496970784),(457,1122320),(488,139654957015166),(524,1842040974185308206),(538,139104865755256),(550,1823994134176776196),(553,2089185),(554,1819512527802261548),(580,959367886438375560),(620,1135037413527748780),(634,140202699489334),(665,17114800312),(723,140204712829133),(754,1769972931565568044),(759,38388006936220543708807228),(777,3691372576),(786,1819512527466643500),(787,1842030525603495980),(789,14942340130748496445506),(840,56631157776463),(890,15503843494),(935,1081430),(945,16644079736),(963,68727664844845),(988,135255434215631),(1024,16912310364),(1056,495452590638030889),(1064,117111746961556),(1068,69822679760934),(1100,77380550686333686760734924),(1127,1148553160883396798),(1141,69827377741879),(1156,314470321470415540720478142508),(1181,69827377872958),(1214,8389361723),(1256,68723436609568),(1260,468430992873914404),(1323,68725651120160),(1340,67),(1353,17181712591),(1354,17114800372),(1362,69827176546359),(1388,1044962121103302792),(1459,3691298835),(1513,563017030879060045),(1515,906210193720700407676339077161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751536 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3d402b81db000d 0x49c0a386cb10b2 0x17bc055827d047a 0x12bc3c380190062) (w 0x15ac017847f1276 0x34134801d012e 0x1e39b800f14f2 0x3200cc0510015)) (q (w 0x204006401d81c2 0x2a404a4031806a 0x3c018801d001a 0x34202826f000e) (w 0x2f4a003c027000e 0xc6c00c401d897e 0x60c049848f1526 0x2bc00680970ba6))) (q (q (w 0x23ac1f680248033 0x96003800f08fe 0x34008805d0d89 0xc400c8011004a) (w 0x3c0c18094804b 0x34202802504de 0x276200cc0310032 0x113407f8149035a)) (q (w 0x9631386250c76 0x1b5a013c4350019 0xe600c800d00a6 0x242201ec48f0099) (w 0x15ac00e878712fa 0xe8c14d803d0f5a 0x2a941ef83eb0456 0x15ac3b0800f0b66)))) (q (q (q (w 0x1de41348027012e 0x1c01887430072 0x3400c83510dae 0x12003c00d002a) (w 0xd43d187a70026 0x1222006c0070046 0x3e06a80350096 0x1d3c053808f00fd)) (q (w 0x13a009c0350022 0x2141b8800b07fe 0x562d385c700f6 0x2c200cc0070351) (w 0x62009c0070026 0x136428440198bca 0x401780ac803b 0x1c009800d08f2))) (q (q (w 0x29c19880b8801b 0x3422780350ec6 0x4e1f28690801b 0xaa013c0070f19) (w 0x84032808f00fe 0xbe0038035015a 0x1c1b480330165 0x1c3a38027005e)) (q (w 0x3e0078004804f 0x12c03c80c10149 0xd400786d10022 0x3e0138005001a) (w 0x12c03580030dad 0x1f0400687ad006a 0xaa001c007001e 0x72c1a7804b005a))))) (q (q (q (q (w 0xf42001c003003e 0xec3c6400d800e 0x3e00180070f76 0x11c03983750039) (w 0x136c00786bd01be 0x1e9c36d81e91082 0x3e00180070046 0x1ec424782b31131)) (q (w 0x434005833f001e 0x175c36d81e90146 0x5c3a3800d012e 0x1df4010806500c2) (w 0x1c0118a790f36 0x5404b400d8006 0x1d4299400f801a 0x18aa00ac007015a))) (q (q (w 0x103452b845507c2 0xc5417780d102e6 0x18c00586b30746 0x1b3c428810d0012) (w 0x29e43cf80110f02 0x46011800300c2 0x86413382630031 0x1e14211812d01f2)) (q (w 0xb1200bc00308fe 0x123c37a813b0356 0xcfc27580170f06 0x4340f4800b062a) (w 0x15c2c180610f12 0x9200bc0030046 0x99c13185130316 0x3e41018219042e)))) (q (q (q (w 0x11ec097812d16ce 0x1a245eb40198006 0x274413383910bca 0xc0e487b30506) (w 0x1ae200ec0d1000e 0x2c18a801d0012 0x29e400c810d03d2 0x4400b805700c2)) (q (w 0xe8c0314019802a 0x15c2c1803b1002 0x123c56c401d8006 0x2c19f80290726) (w 0x7a402b8061021a 0x6400e80070006 0x540088a79002e 0x1a8c01f802a8023))) (q (q (w 0xc2c186d30076 0x3400a811314f2 0x5400780110d96 0x1ee2008c113001a) (w 0x31c05f873d0aaa 0x904130827109ea 0x3440cf82ef0722 0x13ac39d847f0e7e)) (q (w 0x5e0118003000e 0x2c00b80090d55 0x1a4362810d03d2 0x18408980110e86) (w 0x2a540068015001e 0x26006801500c2 0x24032805d0db5 0x114c004400d800e)))))) (q (q (q (w 0x543be4009801a 0xda4004c0070012 0x11fc00080b0801b 0x3400487c10f4e) (w 0x60118003000e 0x3400080050f11 0xc0098bd6801f 0x184c20c8693000e)) (q (w 0xc00d80d1033e 0xd4c01b40118012 0xcdc0044013808e 0x1140ff800a802b) (w 0x15541308455119e 0x541f083e50506 0x443d684e5091e 0x1ae40e480d10722))) (q (q (w 0x1d843d187b30026 0x2400180050036 0x1436b8023001a 0x1d0c3cb800f001a) (w 0x114c0068001000a 0x27c02a40018002 0xe00380010db6 0x400180591529)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h14 h28 h32 h44 h58 h59 h64 h75 h76 h79 h100 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1325,(R u79 Z2428 79),Z3441⟩,⟨Z469,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2669 u56 56),Z3813⟩,⟨Z901,(R u101 Z1932 101),(R u120 Z2905 120),Z4020⟩,⟨(R u21 Z1080 21),(R Z2169 u108 108),Z3155,(R Z4125 u107 107)⟩⟩,⟨⟨(R u65 Z64 65),(R u76 Z1440 76),Z2488,Z3521⟩,⟨(R u76 (R u75 Z599 75) 76),(R u100 Z1749 100),(R u100 Z2689 100),Z3872⟩,⟨Z933,(R u37 Z1972 37),(R u121 Z2932 121),(R Z4040 u107 107)⟩,⟨(R u21 Z1131 21),Z2325,Z3206,Z4143⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1504 32),(R (R Z2567 u58 58) u178 178),Z3645⟩,⟨(R u79 (R u75 Z756 75) 79),(R (R Z1817 u67 67) u107 107),Z2771,(R Z3943 u14 14)⟩,⟨Z990,(R u100 Z2044 100),(R u121 Z2975 121),(R Z4060 u91 91)⟩,⟨(R u32 Z1190 32),Z2362,Z3262,Z4166⟩⟩,⟨⟨(R u79 Z334 79),Z1553,(R (R Z2619 u59 59) u179 179),Z3747⟩,⟨(R u76 Z816 76),(R u101 Z1890 101),(R Z2829 u56 56),(R Z3985 u91 91)⟩,⟨Z1038,(R u57 Z2080 57),(R Z3101 u108 108),Z4097⟩,⟨(R u57 Z1245 57),Z2383,Z3322,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1337,Z2444,Z3488⟩,⟨(R Z483 u12 12),(R u37 (R u1 Z1672 1) 37),(R u100 Z2676 100),Z3820⟩,⟨Z908,(R u101 Z1937 101),(R u120 Z2909 120),Z4025⟩,⟨(R u21 Z1085 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3168,(R Z4130 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),Z2541,Z3557⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1753 100),(R u100 Z2693 100),Z3901⟩,⟨Z943,(R u101 Z1995 101),(R u121 Z2936 121),Z4044⟩,⟨(R u21 Z1144 21),Z2335,Z3210,Z4148⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1515 32),Z2591,Z3661⟩,⟨(R u79 (R u75 Z767 75) 79),(R (R u100 Z1866 100) u108 108),(R u120 Z2791 120),(R Z3950 u14 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 (R u100 Z2049 100) 120),(R u121 Z2979 121),Z4081⟩,⟨(R u32 Z1199 32),Z2368,Z3293,(R u32 Z1199 32)⟩⟩,⟨⟨Z353,(R u32 Z1560 32),Z2639,Z3755⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),(R u120 Z2839 120),Z3996⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,Z3105,Z4101⟩,⟨Z1256,Z2390,Z3328,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1352,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120),Z3824⟩,⟨Z924,(R u101 Z1941 101),(R u57 Z2924 57),Z4029⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4134⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),Z2551,Z3613⟩,⟨(R u79 Z660 79),Z1758,(R u37 (R u21 Z2719 21) 37),(R Z3908 u107 107)⟩,⟨Z954,(R u101 Z2000 101),(R u121 Z2940 121),Z4049⟩,⟨(R u85 Z1159 85),Z2346,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4153⟩⟩,⟨⟨Z287,Z1533,Z2600,Z3668⟩,⟨(R u32 Z797 32),(R (R u100 Z1870 100) u108 108),(R u120 Z2795 120),(R Z3954 u14 14)⟩,⟨Z1020,(R u120 (R u100 Z2054 100) 120),(R u121 Z3026 121),Z4085⟩,⟨Z1220,Z2372,Z3302,Z1220⟩⟩,⟨⟨Z401,(R Z1579 u15 15),Z2644,Z3767⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),Z2849,Z4004⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57),Z4116⟩,⟨Z1294,(R Z2406 u15 15),Z3357,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R Z2484 u108 108),Z3505⟩,⟨Z503,Z1729,(R u120 (R u100 Z2685 100) 120),Z3867⟩,⟨Z928,(R u37 Z1960 37),(R u57 Z2928 57),(R Z4034 u91 91)⟩,⟨(R u85 Z1111 85),(R u101 Z2313 101),Z3198,Z4139⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u85 Z1493 85),(R (R Z2562 u58 58) u178 178),Z3639⟩,⟨Z719,Z1785,(R u101 (R u85 Z2745 85) 101),Z3915⟩,⟨Z969,Z2026,(R u121 Z2944 121),(R Z4056 u91 91)⟩,⟨Z1180,Z2356,Z3258,Z4159⟩⟩,⟨⟨(R Z296 u69 69),Z1545,Z2613,Z3703⟩,⟨(R u79 Z807 79),(R u37 Z1879 37),Z2804,(R Z3959 u14 14)⟩,⟨Z1028,(R u57 Z2067 57),Z3091,Z4091⟩,⟨(R Z1229 u96 96),Z2376,Z3317,(R Z1229 u96 96)⟩⟩,⟨⟨(R u1 Z414 1),(R u32 Z1609 32),Z2649,Z3793⟩,⟨Z896,(R u37 Z1908 37),(R u120 Z2887 120),Z4014⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2165 u108 108),(R u121 Z3137 121),Z4121⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2416,Z3415,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1331,(R Z2429 u107 107),Z3447⟩,⟨Z479,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2670 u36 36) u56 56),Z3814⟩,⟨Z903,(R u101 Z1933 101),(R u120 Z2906 120),Z4021⟩,⟨(R u21 Z1081 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158,(R Z4126 u107 107)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1442 u91 91) u96 96),(R u57 Z2490 57),Z3522⟩,⟨(R u76 Z608 76),(R u100 Z1750 100),(R u120 (R u100 Z2690 100) 120),(R Z3896 u14 14)⟩,⟨Z934,(R u101 Z1985 101),(R u121 Z2933 121),Z4041⟩,⟨(R u21 Z1133 21),Z2329,Z3207,Z4145⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1507,Z2588,Z3647⟩,⟨(R u79 (R u75 Z757 75) 79),(R u100 Z1845 100),(R Z2776 u56 56),(R Z3944 u14 14)⟩,⟨Z1002,(R u120 Z2045 120),(R u121 Z2976 121),(R Z4062 u91 91)⟩,⟨(R u32 Z1193 32),Z2365,Z3263,Z4167⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1554 32),Z2630,Z3749⟩,⟨(R u76 Z821 76),(R u101 Z1891 101),(R Z2830 u56 56),(R Z3986 u91 91)⟩,⟨Z1039,Z2086,(R Z3102 u108 108),Z4098⟩,⟨(R u57 Z1248 57),Z2385,Z3323,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1338,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u76 Z496 76),(R u37 (R u1 Z1677 1) 37),Z2677,Z3821⟩,⟨Z920,(R u101 Z1938 101),(R u120 Z2910 120),Z4026⟩,⟨(R u85 Z1103 85),Z2276,Z3178,(R Z4131 u107 107)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1461 21),Z2545,Z3559⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1754 100),Z2700,(R Z3902 u91 91)⟩,⟨Z944,(R u101 Z1996 101),(R u121 Z2937 121),Z4045⟩,⟨(R u85 Z1156 85),Z2340,Z3211,Z4149⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1518,Z2592,Z3663⟩,⟨(R u79 (R u75 Z769 75) 79),(R u100 Z1867 100),(R u120 Z2792 120),(R (R Z3951 u14 14) u107 107)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z2050 100),(R u121 Z2980 121),Z4082⟩,⟨Z1214,Z2369,(R u120 Z3295 120),Z1214⟩⟩,⟨⟨(R Z376 u136 136),(R u32 Z1562 32),Z2641,Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),(R u120 Z2840 120),(R Z3998 u107 107)⟩,⟨(R u85 Z1060 85),Z2135,(R u57 Z3106 57),Z4102⟩,⟨(R u121 Z1268 121),Z2394,Z3351,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2464,Z3496⟩,⟨(R u76 Z500 76),(R u101 (R u65 Z1703 65) 101),(R u100 Z2681 100),Z3825⟩,⟨Z925,Z1957,(R u57 Z2925 57),Z4031⟩,⟨(R u85 Z1108 85),(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190),Z4135⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1481 85),Z2553,Z3632⟩,⟨(R (R Z669 u69 69) u73 73),Z1763,(R u37 (R u21 Z2720 21) 37),Z3910⟩,⟨Z956,Z2009,(R u121 Z2941 121),(R Z4052 u91 91)⟩,⟨(R u85 Z1166 85),(R Z2351 u14 14),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4156⟩⟩,⟨⟨Z288,Z1536,Z2604,Z3670⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u37 Z1873 37),Z2796,(R Z3955 u14 14)⟩,⟨Z1022,(R u120 (R u100 Z2056 100) 120),(R u121 Z3027 121),Z4086⟩,⟨(R u120 Z1221 120),Z2373,(R u120 Z3304 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z403,(R u79 Z1595 79),Z2645,Z3769⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,Z2850,Z4007⟩,⟨(R u85 Z1068 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57),Z4117⟩,⟨Z1296,(R Z2408 u15 15),Z3359,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u76 Z1434 76),Z2485,Z3506⟩,⟨Z504,Z1732,(R u120 Z2686 120),Z3868⟩,⟨Z929,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4036⟩,⟨(R u85 Z1112 85),(R u101 Z2316 101),Z3199,Z4140⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1496,(R (R Z2563 u58 58) u178 178),Z3641⟩,⟨Z720,(R Z1787 u36 36),(R u101 (R u85 Z2746 85) 101),Z3916⟩,⟨(R (R Z983 u67 67) u91 91),(R (R Z2034 u36 36) u56 56),(R u121 Z2945 121),(R Z4057 u91 91)⟩,⟨Z1182,Z2358,Z3259,Z4160⟩⟩,⟨⟨(R Z297 u69 69),Z1546,(R (R Z2615 u59 59) u179 179),Z3742⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1885 37),Z2806,(R Z3960 u14 14)⟩,⟨Z1032,(R u57 Z2070 57),Z3096,Z4092⟩,⟨Z1235,Z2377,Z3318,Z1235⟩⟩,⟨⟨(R u1 Z415 1),(R u32 Z1614 32),Z2651,Z3794⟩,⟨Z897,(R u37 Z1910 37),(R u120 Z2888 120),Z4016⟩,⟨Z1076,(R Z2166 u108 108),(R u121 Z3138 121),Z4122⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3417,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1335,Z2435,Z3449⟩,⟨(R (R Z480 u12 12) u14 14),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2674 120),Z3816⟩,⟨Z904,(R u101 Z1934 101),(R u120 Z2907 120),Z4023⟩,⟨(R u21 Z1082 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3166,(R Z4127 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1449 21),Z2511,Z3524⟩,⟨(R (R u76 Z617 76) u108 108),(R u100 Z1751 100),(R u120 Z2691 120),Z3899⟩,⟨Z936,(R u101 Z1986 101),(R u121 Z2934 121),Z4042⟩,⟨(R u21 Z1140 21),Z2330,Z3208,Z4146⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1511 32),Z2589,Z3649⟩,⟨(R u79 Z764 79),(R u100 Z1848 100),(R Z2777 u56 56),(R (R Z3945 u14 14) u91 91)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u120 Z2047 120),(R u121 Z2977 121),(R Z4063 u91 91)⟩,⟨Z1194,Z2366,Z3291,Z1194⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1557 32),Z2632,Z3752⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),(R u120 Z2837 120),Z3991⟩,⟨Z1040,(R u121 Z2096 121),(R Z3103 u108 108),Z4099⟩,⟨(R u57 Z1251 57),Z2387,Z3325,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1339,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u76 Z497 76),(R u37 (R u1 Z1678 1) 37),(R u120 Z2678 120),Z3822⟩,⟨Z922,(R u101 Z1939 101),(R u120 Z2911 120),Z4027⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4132 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1462 21),Z2547,Z3602⟩,⟨(R u79 Z647 79),Z1755,(R u37 (R u21 Z2710 21) 37),Z3905⟩,⟨Z945,(R u101 Z1997 101),(R u121 Z2938 121),Z4047⟩,⟨(R u85 Z1157 85),Z2341,Z3227,Z4151⟩⟩,⟨⟨Z284,(R Z1525 u14 14),Z2593,Z3665⟩,⟨(R u79 Z774 79),(R (R u100 Z1868 100) u108 108),(R u120 Z2793 120),(R Z3952 u14 14)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2051 120),(R u121 Z2981 121),(R Z4083 u107 107)⟩,⟨(R u120 Z1215 120),Z2370,(R u120 Z3298 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z395,Z1566,Z2642,Z3757⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),(R u120 Z2841 120),Z4000⟩,⟨(R u85 Z1061 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3111 57),(R Z4114 u107 107)⟩,⟨(R (R Z1282 u73 73) u91 91),Z2399,Z3352,(R (R Z1282 u73 73) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R Z2482 u108 108),Z3500⟩,⟨(R u76 Z501 76),(R u101 (R u65 Z1704 65) 101),Z2682,Z3854⟩,⟨Z926,Z1958,(R u57 Z2926 57),Z4032⟩,⟨(R u85 Z1109 85),(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4136⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1487 85),Z2557,Z3635⟩,⟨Z705,Z1765,(R u101 (R u85 Z2736 85) 101),Z3911⟩,⟨Z959,Z2011,(R u121 Z2942 121),(R Z4054 u91 91)⟩,⟨(R u85 Z1167 85),(R Z2353 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4157⟩⟩,⟨⟨Z290,Z1543,Z2606,Z3689⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 Z1875 37),Z2797,(R Z3956 u14 14)⟩,⟨Z1023,(R u120 Z2057 120),(R u121 Z3036 121),Z4088⟩,⟨(R u120 Z1224 120),Z2374,(R u120 Z3307 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z404,(R u79 Z1599 79),Z2646,Z3773⟩,⟨Z883,(R u37 Z1906 37),Z2852,Z4008⟩,⟨(R u85 Z1069 85),Z2161,Z3129,Z4118⟩,⟨Z1305,Z2411,Z3385,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1435,(R Z2486 u108 108),Z3517⟩,⟨Z505,(R Z1734 u36 36),(R u100 Z2687 100),Z3870⟩,⟨Z930,(R u37 Z1969 37),(R u121 Z2930 121),Z4037⟩,⟨Z1129,(R u101 Z2320 101),Z3204,Z4141⟩⟩,⟨⟨(R u76 Z178 76),Z1500,(R (R Z2565 u58 58) u178 178),Z3642⟩,⟨Z721,(R Z1788 u36 36),Z2753,Z3917⟩,⟨(R (R Z988 u67 67) u91 91),(R u100 Z2042 100),(R u121 Z2973 121),(R Z4058 u91 91)⟩,⟨(R u32 Z1187 32),Z2359,Z3260,Z4161⟩⟩,⟨⟨(R Z298 u69 69),(R Z1548 u96 96),(R (R Z2616 u59 59) u179 179),Z3745⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 (R Z1888 u5 5) 37),Z2823,Z3982⟩,⟨Z1033,(R u57 Z2074 57),(R Z3099 u108 108),Z4093⟩,⟨(R u57 Z1239 57),Z2379,Z3319,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u32 Z1620 32),Z2656,Z3810⟩,⟨Z898,(R u37 Z1911 37),(R u120 Z2894 120),Z4017⟩,⟨(R u21 Z1077 21),(R Z2167 u108 108),(R u121 Z3143 121),Z4123⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3418,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1336,Z2439,Z3469⟩,⟨(R (R Z481 u12 12) u14 14),(R u37 (R u1 Z1666 1) 37),Z2675,Z3817⟩,⟨Z906,(R u101 Z1936 101),(R u120 Z2908 120),(R Z4024 u107 107)⟩,⟨(R u21 Z1083 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3167,(R Z4128 u107 107)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1452 21),(R u121 Z2516 121),Z3525⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1752 100),(R u120 (R u100 Z2692 100) 120),Z3900⟩,⟨Z941,(R u101 Z1987 101),(R u121 Z2935 121),Z4043⟩,⟨(R u21 Z1142 21),Z2332,Z3209,Z4147⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u32 Z1513 32),Z2590,Z3651⟩,⟨(R u79 Z765 79),(R (R u100 Z1865 100) u108 108),(R u120 Z2790 120),(R Z3948 u14 14)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2048 100),(R u121 Z2978 121),(R Z4064 u91 91)⟩,⟨(R u32 Z1196 32),Z2367,(R u120 Z3292 120),(R u32 Z1196 32)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u32 Z1558 32),Z2636,Z3754⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R u120 Z2838 120),Z3992⟩,⟨Z1041,(R (R Z2112 u73 73) u107 107),(R Z3104 u108 108),Z4100⟩,⟨(R u57 Z1254 57),Z2388,Z3327,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨Z35,Z1340,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3493⟩,⟨(R u76 Z498 76),(R u101 (R u65 Z1692 65) 101),(R u120 (R u100 Z2679 100) 120),Z3823⟩,⟨Z923,(R u101 Z1940 101),(R u57 Z2923 57),Z4028⟩,⟨(R u85 Z1106 85),(R u37 Z2284 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4133⟩⟩,⟨⟨Z87,(R Z1470 u157 157),Z2548,Z3610⟩,⟨(R u79 Z648 79),Z1756,(R u37 (R u21 Z2716 21) 37),Z3907⟩,⟨Z946,(R u101 Z1998 101),(R u121 Z2939 121),Z4048⟩,⟨(R u85 Z1158 85),Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4152⟩⟩,⟨⟨Z286,Z1532,Z2594,Z3666⟩,⟨Z777,(R (R u100 Z1869 100) u108 108),(R u120 Z2794 120),(R Z3953 u14 14)⟩,⟨Z1016,(R u120 Z2053 120),(R u121 Z2982 121),(R Z4084 u107 107)⟩,⟨(R u120 Z1218 120),Z2371,(R u120 Z3301 120),(R u120 Z1218 120)⟩⟩,⟨⟨Z400,Z1571,Z2643,Z3765⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),(R u120 Z2842 120),Z4002⟩,⟨(R u85 Z1064 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4115⟩,⟨Z1288,(R Z2404 u15 15),Z3353,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R Z2483 u108 108),Z3501⟩,⟨Z502,Z1712,(R u120 Z2684 120),Z3866⟩,⟨Z927,(R u37 Z1959 37),(R u57 Z2927 57),Z4033⟩,⟨(R u85 Z1110 85),(R u101 Z2304 101),Z3192,Z4138⟩⟩,⟨⟨Z141,(R u85 Z1490 85),Z2560,Z3637⟩,⟨Z718,Z1782,(R u101 (R u85 Z2742 85) 101),Z3913⟩,⟨Z962,Z2020,(R u121 Z2943 121),(R (R Z4055 u91 91) u107 107)⟩,⟨(R u85 Z1168 85),(R Z2354 u14 14),Z3240,Z4158⟩⟩,⟨⟨Z293,Z1544,Z2610,Z3694⟩,⟨(R u79 Z805 79),(R u37 Z1876 37),Z2799,(R Z3958 u14 14)⟩,⟨Z1027,Z2064,Z3052,Z4090⟩,⟨(R u120 Z1227 120),Z2375,(R Z3313 u96 96),(R u120 Z1227 120)⟩⟩,⟨⟨Z405,(R u32 Z1608 32),Z2647,Z3774⟩,⟨Z894,(R u37 Z1907 37),Z2858,Z4012⟩,⟨(R u85 Z1073 85),(R Z2164 u108 108),(R u121 Z3132 121),Z4119⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3412,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u76 Z1436 76),(R Z2487 u108 108),Z3519⟩,⟨(R u76 (R u75 Z597 75) 76),(R Z1735 u36 36),Z2688,Z3871⟩,⟨Z932,(R u37 Z1970 37),(R u121 Z2931 121),Z4039⟩,⟨(R u21 Z1130 21),(R u101 Z2322 101),Z3205,Z4142⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1501 32),(R (R Z2566 u58 58) u178 178),Z3644⟩,⟨Z723,(R u100 Z1797 100),Z2770,(R Z3942 u14 14)⟩,⟨Z989,(R u120 (R u100 Z2043 100) 120),(R u121 Z2974 121),(R Z4059 u91 91)⟩,⟨Z1188,Z2361,Z3261,Z4165⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1550 u96 96),(R (R Z2618 u59 59) u179 179),Z3746⟩,⟨(R u76 Z814 76),(R u101 Z1889 101),Z2824,Z3984⟩,⟨Z1036,(R u57 Z2076 57),Z3100,Z4094⟩,⟨(R u57 Z1242 57),Z2382,Z3321,(R u57 Z1242 57)⟩⟩,⟨⟨Z459,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2662,Z3811⟩,⟨Z899,(R u37 Z1913 37),(R u120 Z2900 120),(R Z4018 u91 91)⟩,⟨(R u21 Z1078 21),Z2168,(R u121 Z3144 121),(R Z4124 u107 107)⟩,⟨Z1319,(R u79 Z2424 79),Z3420,Z1319⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
