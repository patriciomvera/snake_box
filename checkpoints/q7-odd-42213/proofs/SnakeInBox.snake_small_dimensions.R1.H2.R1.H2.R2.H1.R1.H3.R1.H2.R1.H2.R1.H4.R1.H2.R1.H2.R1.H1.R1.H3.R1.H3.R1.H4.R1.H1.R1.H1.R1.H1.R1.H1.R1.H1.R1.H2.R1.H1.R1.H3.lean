import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2742937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956428636256) (lf 57349) (lf 57349)) (lf 101716705222821) (lf 16040714383) (lf 132507057660081)) (node (lf 7379454317793767399558) (lf 97318390276241) (lf 2039961) (lf 1153060609606910140)) (node (lf 47830433718291) (lf 4228358203) (lf 53332690051153) (lf 3244331)) (node (lf 2214797329) (lf 56630687948871) (lf 128108474212521) (lf 109960827043856))) (node (node (lf 9463472261) (lf 1417261) (lf 101553901350691461298487312) (lf 2023651)) (node (lf 2951623176328392572936) (lf 12550856883) (lf 9224371956933029675162) (lf 140204578693311)) (node (lf 118209782145171) (lf 33538661785629) (lf 194620404039779) (lf 3277119)) (node (lf 55528894308389) (lf 40136872591368) (lf 13429788193594314162220) (lf 109961632350236))) (node (node (lf 13355786375) (lf 1433647) (lf 1522266157846519826) (lf 16577781975)) (node (lf 10134659219) (lf 846776247694688404) (lf 16980386013) (lf 1157564759124410592)) (node (lf 6107144219) (lf 1135011022429847708) (lf 1062977070777794724) (lf 3293515)) (node (lf 1026915284316102788) (lf 5436448837) (lf 62129856897103) (lf 1490998))) (node (node (lf 40134925950981) (lf 16040452263) (lf 51682885550102) (lf 16980598971)) (node (lf 99516339626131) (lf 9076653869361651826838) (lf 6510338127) (lf 3162383)) (node (lf 8117414157133615939732) (lf 55530236715013) (lf 9076843046387410583718) (lf 3309933)) (node (lf 127005875314855) (lf 5436465167) (lf 140203773452463) (lf 117661166649416)))) (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 62127843434569) (lf 8892402629997261095088)) (node (lf 86321394720901) (lf 1080961229026328744) (lf 1117015867253129368) (lf 2089087)) (node (lf 30238247673863) (lf 12819341499) (lf 53332622934096) (lf 3178801)) (node (lf 53328528777241) (lf 127007486189767) (lf 9150634525732254580904) (lf 1245208))) (node (node (lf 11074183301) (lf 4094009381) (lf 132505178595473) (lf 2056403)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 68725718605853) (lf 9445881521099733975230)) (node (lf 18143619768341) (lf 11658617006051033448476) (lf 59930162520101) (lf 3227973)) (node (lf 10773132750418941878276) (lf 13490512009) (lf 132507057823917) (lf 131951865233436))) (node (node (lf 13355901063) (lf 7449485359) (lf 1810643) (lf 17249018089)) (node (lf 7748434236364146507923) (lf 34638307581975) (lf 16980353229) (lf 3162371)) (node (lf 119857237680274) (lf 8523341883) (lf 61029808136231) (lf 3162451)) (node (lf 56628003282983) (lf 7315497029) (lf 69826438291535) (lf 131953610063926))) (node (node (lf 40134926082057) (lf 8781505959783715618958) (lf 118211661586583) (lf 1144052860663316666)) (node (lf 99516339658901) (lf 136901614297269) (lf 8523604059) (lf 3227925)) (node (lf 6375612439) (lf 15369576645) (lf 136904835916005) (lf 3244399)) (node (lf 127005875298439) (lf 7449862223) (lf 62129856946257) (lf 131954818023496)))) (node (node (node (node (lf 1409359877) (lf 139653412798566) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 62127843418185) (lf 1007715)) (node (lf 112711552966797) (lf 3959857203) (lf 8255152219) (lf 69827176546398)) (node (lf 47832446984211) (lf 16845889723) (lf 15101305041) (lf 3326257)) (node (lf 123705863938201) (lf 963883583378350214) (lf 68727060930661) (lf 131951596797976))) (node (node (lf 4764803079) (lf 12685025453) (lf 132506252353737) (lf 1728691)) (node (lf 1204243) (lf 32988905898004) (lf 68725718491165) (lf 141304359002361)) (node (lf 17593863946260) (lf 139100906021045) (lf 59380406452260) (lf 3211591)) (node (lf 95119098552453) (lf 745549) (lf 139104127590605) (lf 109962437656616))) (node (node (lf 13745036271623) (lf 4228243471) (lf 1810581) (lf 8523849851)) (node (lf 29139004465171) (lf 34088551759894) (lf 1826911) (lf 3252619)) (node (lf 18143888236565) (lf 8523341871) (lf 60480052314150) (lf 3342685)) (node (lf 56628540137479) (lf 13758931085) (lf 13503584176538181550126) (lf 1753174))) (node (node (lf 92918464454791) (lf 62125695688721) (lf 1761481) (lf 68727664902236)) (node (lf 99516339626117) (lf 101716973658265) (lf 8523604047) (lf 3227941)) (node (lf 279240770828025870) (lf 15369543813) (lf 132506789404873) (lf 3252619)) (node (lf 26940786663461) (lf 14966989007) (lf 62129789829168) (lf 125358687682646)))) (node (node (node (lf 2483200005) (lf 1433773) (lf 53331750363153) (lf 811059)) (node (lf 113809185431687) (lf 11289668611578937106450) (lf 16846135515) (lf 141304358985951)) (node (lf 47832446984199) (lf 1548349) (lf 17248821409) (lf 3195197)) (node (lf 1351717) (lf 40136939708425) (lf 62129722466349) (lf 92369446043676))) (node (node (lf 4765048839) (lf 15906218149) (lf 8855446076609772716176) (lf 16712130743)) (node (lf 5570207763) (lf 103915996881045) (lf 123709890977949) (lf 141304358969569)) (node (lf 10805780631) (lf 139100905971869) (lf 1062977070778040516) (lf 3162443)) (node (lf 125905424130181) (lf 1794253) (lf 1135039063399170220) (lf 1474612))) (node (node (lf 40134925950983) (lf 12819243183) (lf 47834326425623) (lf 8523833403)) (node (lf 29139004465157) (lf 7010591510958326464662) (lf 53332690001999) (lf 3326211)) (node (lf 51131384602653) (lf 105015844192430) (lf 131407143297191) (lf 3342691)) (node (lf 100617059377319) (lf 1695823) (lf 140203907735759) (lf 1966192))) (node (node (lf 92919001325701) (lf 11216124826914795126800) (lf 2040033) (lf 139105067180253)) (node (lf 6641530511650192507012) (lf 1116994424628740248) (lf 140202699612375) (lf 3309863)) (node (lf 423372451980951566) (lf 56630151028807) (lf 136905372803301) (lf 85771570872336)) (node (lf 26391030841380) (lf 16040714439) (lf 132507192107241) (lf 138552827412566))))) (node (node (node (node (node (lf 155655) (lf 136354475212896) (lf 155655) (lf 155655)) (lf 128105521160357) (lf 8781650092566125265038) (lf 141303419314353)) (node (lf 7379454317793767399556) (lf 132503030833321) (lf 16711950537) (lf 1153060609606779068)) (node (lf 1677910023) (lf 4094124083) (lf 53332690051105) (lf 3260715)) (node (lf 6509830169) (lf 56630687883271) (lf 136905372803273) (lf 126453501706256))) (node (node (lf 11074084997) (lf 3288703013) (lf 132505178595529) (lf 2023635)) (node (lf 114909770817679) (lf 12282388627) (lf 1810525) (lf 140203773386943)) (node (lf 118209782145159) (lf 68723570810925) (lf 15504023779) (lf 3350935)) (node (lf 55528088969221) (lf 43985364631560) (lf 13429788191944442740780) (lf 117658213859356))) (node (node (lf 10134610055) (lf 3288719399) (lf 1761491) (lf 16577781943)) (node (lf 14161191059) (lf 846777897163456660) (lf 15101304989) (lf 1157564759124345056)) (node (lf 10404369013426366930962) (lf 1564735) (lf 1892455) (lf 3342667)) (node (lf 1026919682631049348) (lf 6241787981) (lf 62129856897071) (lf 109963377180726))) (node (node (lf 22541666230281) (lf 12819226767) (lf 14967038151) (lf 17114816731)) (node (lf 10537312403) (lf 9076653868811560468630) (lf 8523620447) (lf 3244303)) (node (lf 8117414157133615939724) (lf 1459208065542299652) (lf 9076870068535266164902) (lf 3342701)) (node (lf 127004935774343) (lf 6375989319) (lf 131407143362735) (lf 123158724870216)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 62128917192783) (lf 9445818464107209818288)) (node (lf 95118293082253) (lf 1080961229026328720) (lf 1794139) (lf 69827243663455)) (node (lf 47830433718279) (lf 12685107379) (lf 53332622934048) (lf 3211569)) (node (lf 53328528777233) (lf 127007083520135) (lf 9150666052579047833768) (lf 109961363914776))) (node (node (lf 13221798021) (lf 7315234853) (lf 132506252353741) (lf 2056371)) (node (lf 7674638256168252850316) (lf 32988906012708) (lf 68725987057741) (lf 9445881521099197104318)) (node (lf 13745439023113) (lf 11658900734477227950108) (lf 59380406698052) (lf 3260741)) (node (lf 10773348923201055662084) (lf 14027399365) (lf 139104396091597) (lf 138548935098396))) (node (node (lf 13356032135) (lf 4228243495) (lf 14832787605) (lf 16712016057)) (node (lf 1220629) (lf 34088551858214) (lf 14832738461) (lf 3187075)) (node (lf 119859250954395) (lf 4228309039) (lf 60480052543558) (lf 3277139)) (node (lf 30239321546759) (lf 7315628109) (lf 69826438291503) (lf 138550679928886))) (node (node (lf 79790579942186610048679940) (lf 1450033) (lf 122609976533143) (lf 2072701)) (node (lf 10537345173) (lf 101717107875993) (lf 69825364418639) (lf 3277077)) (node (lf 6375858209) (lf 125907571875973) (lf 128108608659657) (lf 3285391)) (node (lf 819750800968704134) (lf 7449731087) (lf 62129856716849) (lf 138551887888456)))) (node (node (node (node (lf 2483101701) (lf 138554572243056) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 62128917192781) (lf 1007699)) (node (lf 918828892453707908) (lf 3557187603) (lf 6376087635) (lf 69827176546366)) (node (lf 3691175943) (lf 12550824091) (lf 15101304993) (lf 3162419)) (node (lf 123705863938193) (lf 1035945575462789254) (lf 62129722662989) (lf 136349643374616))) (node (node (lf 1543626759) (lf 15906250925) (lf 132506252353681) (lf 1126035161941164210)) (node (lf 1543675923) (lf 103916265447589) (lf 12839366271999406604316) (lf 141304359002353)) (node (lf 13745371906056) (lf 139100906021021) (lf 130307766132901) (lf 3227975)) (node (lf 125905692598437) (lf 745551) (lf 139104127590573) (lf 117659019165736))) (node (node (lf 40133315338247) (lf 7449600047) (lf 120960373522580) (lf 8389615707)) (node (lf 15944596496389) (lf 105015777091751) (lf 53332690034775) (lf 3260675)) (node (lf 33537319477275) (lf 11732696719070832541742) (lf 131407277777095) (lf 3318163)) (node (lf 10846928735012546469894) (lf 15906611405) (lf 140203907735783) (lf 1835104))) (node (node (lf 92919001325703) (lf 62125695672361) (lf 2040023) (lf 68727664902204)) (node (lf 10537312389) (lf 136901614280873) (lf 140202833862875) (lf 3309861)) (node (lf 423355958903881742) (lf 1026932878649892996) (lf 132506789404841) (lf 3187075)) (node (lf 22542605918217) (lf 16040730831) (lf 508967238280806448) (lf 126458199326806)))) (node (node (node (lf 4630683653) (lf 1532077) (lf 62127843385361) (lf 679987)) (node (lf 113261375783055) (lf 12282405043) (lf 14967070931) (lf 141304358887615)) (node (lf 100615582834835) (lf 33539064504349) (lf 9445746397716005126304) (lf 3244349)) (node (lf 29140078370853) (lf 44535120453641) (lf 68726792429645) (lf 98966515908636))) (node (node (lf 9597689991) (lf 12684992653) (lf 1728595) (lf 17114783975)) (node (lf 3422740499) (lf 846777897163571364) (lf 16980353243) (lf 141304358904033)) (node (lf 10268893321) (lf 139100905906333) (lf 1062977070778040484) (lf 3195211)) (node (lf 125906229502117) (lf 1794255) (lf 1135037413527748780) (lf 109963242962996))) (node (node (lf 40133315338245) (lf 11879702671) (lf 51682885648454) (lf 8255135803)) (node (lf 10182728842672787832836) (lf 9076653869361651925158) (lf 69825498701911) (lf 3350935)) (node (lf 2213753419977885646860) (lf 139650796044462) (lf 9076870068535266394310) (lf 3178861)) (node (lf 96218610196615) (lf 5436465223) (lf 140203907735727) (lf 2031736))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 1843353) (lf 139105067180221)) (node (lf 1237015) (lf 1116994424628641944) (lf 140202699579599) (lf 3326247)) (node (lf 1318945) (lf 56630687899719) (lf 132506789388489) (lf 92368640737296)) (node (lf 22542538801160) (lf 13893165199) (lf 132507192107217) (lf 139652339056726))))) (node (node (node (node (node (lf 141838207991812) (lf 138553498501216) (lf 141838207991812) (lf 141838207991812)) (lf 6789194545579406164104) (lf 1712209) (lf 9445818464107210014928)) (node (lf 24740957888517) (lf 132503030833297) (lf 16711950489) (lf 1139548160517701820)) (node (lf 3691192343) (lf 4228341811) (lf 53332689952801) (lf 3309867)) (node (lf 6509830161) (lf 12027736546106405347334) (lf 136905372803241) (lf 98966247473176))) (node (node (lf 11074117765) (lf 4094042157) (lf 132506252353743) (lf 2023603)) (node (lf 6493974569610265067656) (lf 1482805) (lf 68725987057755) (lf 9445881521099734106334)) (node (lf 963853893275631750) (lf 68723570810909) (lf 15436906723) (lf 3178821)) (node (lf 55528894341157) (lf 43985364615176) (lf 139104396091621) (lf 123155772080156))) (node (node (lf 13355835527) (lf 4228259887) (lf 1794259) (lf 16577650871)) (node (lf 10403111059) (lf 1499191) (lf 123709890863261) (lf 1157564758855909600)) (node (lf 102814874558611) (lf 4228341815) (lf 61029808365639) (lf 3178833)) (node (lf 1368103) (lf 7315529805) (lf 69826572574799) (lf 117659958689846))) (node (node (lf 40133852274697) (lf 16040583343) (lf 14430036119) (lf 17114816699)) (node (lf 12147925139) (lf 101717107974313) (lf 69825364451415) (lf 3260687)) (node (lf 8117414157133615890572) (lf 1459221259950268420) (lf 9076870067985174806694) (lf 3162479)) (node (lf 127005875364007) (lf 7449731143) (lf 1144046262788145326) (lf 125357748158536)))) (node (node (node (node (lf 9798992004) (lf 131956831289446) (lf 9798992004) (lf 9798992004)) (lf 8560118009301034123400) (lf 53331750412305) (lf 9445818464106941382832)) (node (lf 112710479126669) (lf 1466419) (lf 6376104027) (lf 69827243532351)) (node (lf 47832447000599) (lf 12685107355) (lf 53332622835744) (lf 3244337)) (node (lf 53328528744465) (lf 127008023109831) (lf 9150666052578913616040) (lf 117657945423896))) (node (node (lf 1543577607) (lf 7315365933) (lf 123709085556881) (lf 1859795)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 53332555702301) (lf 9445881518900173848766)) (node (lf 18143619768329) (lf 11658900734477227884572) (lf 59380406698020) (lf 3293509)) (node (lf 10773348927599370608644) (lf 15638012101) (lf 139104396091565) (lf 139648446742556))) (node (node (lf 7305658333200028598407) (lf 3154436111) (lf 14161584277) (lf 1153058410315186360)) (node (lf 15944596496403) (lf 34088551858198) (lf 16980353181) (lf 3195139)) (node (lf 119859250946194) (lf 69823216672815) (lf 60480052543526) (lf 3178845)) (node (lf 56628540153895) (lf 15906513101) (lf 13503521126143398363182) (lf 139650191573046))) (node (node (lf 79791760605864921497911300) (lf 26941189333009) (lf 9076798001593970114710) (lf 68727732019293)) (node (lf 99516071190661) (lf 136901614297257) (lf 6376054863) (lf 3277083)) (node (lf 4228079639) (lf 15369609413) (lf 128108608659625) (lf 3309935)) (node (lf 1035927981531652230) (lf 4058707078566841466894) (lf 62129722499121) (lf 139651399532616)))) (node (node (node (node (lf 4630585349) (lf 139654083887216) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 53331750395921) (lf 1007667)) (node (lf 5301739535) (lf 3959873587) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 5838659591) (lf 16845856923) (lf 123709890896033) (lf 3227955)) (node (lf 88521156264080) (lf 1646665) (lf 68727060930637) (lf 138548666662936))) (node (node (lf 2617434119) (lf 12684992677) (lf 8855446076609906966728) (lf 17114800375)) (node (lf 1812111379) (lf 103916265447573) (lf 12839492372788972978204) (lf 141304359002337)) (node (lf 17593863946248) (lf 103915996946589) (lf 128108474179749) (lf 3293511)) (node (lf 99517145063557) (lf 181425459019852) (lf 130307497500845) (lf 123156577386536))) (node (node (lf 22541666164743) (lf 4058562945784431820814) (lf 1761367) (lf 8389615675)) (node (lf 29139004497941) (lf 101717107859607) (lf 69825498701915) (lf 3285391)) (node (lf 51129505521685) (lf 140200551866551) (lf 131407277777063) (lf 3162467)) (node (lf 10847144907794660253702) (lf 15906480269) (lf 132507192058063) (lf 1867876))) (node (node (lf 84122371432581) (lf 62125695639569) (lf 1761433) (lf 68727664771132)) (node (lf 12147990677) (lf 136901614182553) (lf 140202833862871) (lf 3211559)) (node (lf 423372451980984342) (lf 1630279) (lf 136904835915945) (lf 3219847)) (node (lf 26940786663433) (lf 14027448463) (lf 62129789599792) (lf 131955757547606)))) (node (node (node (lf 4630814725) (lf 1532079) (lf 62128917192721) (lf 67076786634802)) (node (lf 113261375774854) (lf 12550840499) (lf 14967070875) (lf 140204578824415)) (node (lf 100615582834823) (lf 68723570860085) (lf 1859683) (lf 3277117)) (node (lf 55528357437477) (lf 44535120437257) (lf 68726792429613) (lf 100066027552796))) (node (node (lf 10134560903) (lf 15906349229) (lf 6107619411) (lf 17114783959)) (node (lf 5570224147) (lf 846777897163571348) (lf 14832853149) (lf 141304224751857)) (node (lf 6789122479188201341064) (lf 851282596235411612) (lf 1044961022799544484) (lf 3244363)) (node (lf 125906229436549) (lf 14631420108) (lf 1957999) (lf 123157382692916))) (node (node (lf 22541666164741) (lf 16040468655) (lf 51682885648406) (lf 17114833147)) (node (lf 10182836931262867980292) (lf 9076653869361651925142) (lf 6510338135) (lf 3211529)) (node (lf 103914654638235) (lf 1613893) (lf 9076870068535266394278) (lf 3195245)) (node (lf 127005338443943) (lf 6376005711) (lf 132507191861423) (lf 2064508))) (node (node (lf 7379382255801213173892) (lf 132503030849705) (lf 2040009) (lf 139104127525053)) (node (lf 1677910035) (lf 1116994424494424216) (lf 1008928926708973774) (lf 3162411)) (node (lf 2214830105) (lf 47833655336967) (lf 132506789388457) (lf 98965710602256)) (node (lf 26391030841352) (lf 16040845519) (lf 141303419363537) (lf 125359358771296))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 53331750412361) (lf 9445818464107210014896)) (node (lf 9887797121271134789636) (lf 132503030800529) (lf 16711753881) (lf 1153060608667254972)) (node (lf 5838675991) (lf 8254906427) (lf 53332555735073) (lf 3326251)) (node (lf 18143888220177) (lf 12027736550504854511622) (lf 132506789159081) (lf 100065759117336))) (node (node (lf 13221601413) (lf 7315267629) (lf 123709085573265) (lf 2056419)) (node (lf 7674566190327676371080) (lf 29140480991253) (lf 53332555816989) (lf 9445881521099734106302)) (node (lf 1253401) (lf 68723570745373) (lf 1876069) (lf 3195205)) (node (lf 55528894275589) (lf 13490512069) (lf 132507057823949) (lf 126454307012636))) (node (node (lf 11208417415) (lf 3288719375) (lf 1728659) (lf 2039929)) (node (lf 14161207443) (lf 34638307680279) (lf 139103322218653) (lf 1157563659344281824)) (node (lf 102265051635858) (lf 69823216705591) (lf 56631493189671) (lf 3211601)) (node (lf 30239724216359) (lf 6241755205) (lf 69826572574767) (lf 123157516910646))) (node (node (lf 40134926016521) (lf 16040452239) (lf 122609976631447) (lf 16846119099)) (node (lf 86321931657349) (lf 101717107974297) (lf 6376087639) (lf 3178773)) (node (lf 4228128791) (lf 125907840344261) (lf 132506789404901) (lf 3211631)) (node (lf 127005338427527) (lf 5302181903) (lf 1974385) (lf 126457259802696)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 53331750395977) (lf 9445818463007429755056)) (node (lf 112710479093893) (lf 3691421747) (lf 6241869907) (lf 69826438225983)) (node (lf 5838659603) (lf 16845873339) (lf 53332488618016) (lf 3260721)) (node (lf 88521223381137) (lf 127008023044231) (lf 1941613) (lf 126454038577176))) (node (node (lf 2617319431) (lf 11879686309) (lf 132505178579089) (lf 1859763)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 68725987057693) (lf 9408965512754617893054)) (node (lf 18143619751945) (lf 103916399665309) (lf 55531914428452) (lf 3342661)) (node (lf 99517413531813) (lf 13490495625) (lf 132507057627309) (lf 1376296))) (node (node (lf 1122313) (lf 7449468967) (lf 1810629) (lf 2056315)) (node (lf 29138736029715) (lf 30239925518358) (lf 139103053652125) (lf 3227907)) (node (lf 1286173) (lf 8523341879) (lf 56631426072614) (lf 3277149)) (node (lf 56627600613383) (lf 15906480325) (lf 13503584177088541343790) (lf 1638472))) (node (node (lf 84122371432583) (lf 62125695688745) (lf 1843415) (lf 68726792364093)) (node (lf 12147957909) (lf 136901614297241) (lf 8523604055) (lf 3178789)) (node (lf 6375858199) (lf 13758931077) (lf 136905372803303) (lf 3342703)) (node (lf 1384489) (lf 14027448519) (lf 62129789829200) (lf 123159664394326)))) (node (node (node (lf 1409392645) (lf 163831125229612) (lf 62128917192777) (lf 811091)) (node (lf 9961593105863934074886) (lf 3691405331) (lf 14967087323) (lf 69826371108926)) (node (lf 5838921751) (lf 9224227824150620029082) (lf 15101206689) (lf 3178813)) (node (lf 123156108116120) (lf 44535120453701) (lf 68727060930605) (lf 139648178307096))) (node (node (lf 4764917767) (lf 11611185293) (lf 8855446076609906933904) (lf 16712130791)) (node (lf 3422724115) (lf 101716973625493) (lf 15101305051) (lf 141304358969585)) (node (lf 17593863929864) (lf 139100905971885) (lf 130307497435301) (lf 3342663)) (node (lf 125906229469349) (lf 1695949) (lf 1080994217999302828) (lf 139649252048936))) (node (node (lf 40133852209159) (lf 11879702695) (lf 52232641470487) (lf 8523833435)) (node (lf 29138736029701) (lf 105015642742935) (lf 6510338139) (lf 3293443)) (node (lf 51129505521677) (lf 140200551833775) (lf 128108608413863) (lf 3309923)) (node (lf 10847144912193109417990) (lf 8707854109071898083468) (lf 132507192058031) (lf 1884262))) (node (node (lf 92918464454789) (lf 11215841098488869093392) (lf 1843401) (lf 68726725247036)) (node (lf 12147925125) (lf 833265998702641304) (lf 140202833862863) (lf 3227943)) (node (lf 423372451980984334) (lf 47834058006599) (lf 128108608430249) (lf 83572547584016)) (node (lf 26940786647049) (lf 14966972615) (lf 62129655382064) (lf 136353804124246)))) (node (node (node (lf 2508919334607006007301) (lf 12483674284) (lf 101553901283135817486237712) (lf 2056439)) (node (lf 1187857) (lf 12148170899) (lf 16846119067) (lf 140204578824383)) (node (lf 118209782161559) (lf 68723570860061) (lf 6913040483) (lf 3244351)) (node (lf 29139809902597) (lf 43985364631620) (lf 13429734148748914294828) (lf 1277980))) (node (node (lf 11208302727) (lf 15906218125) (lf 5839151123) (lf 17114783927)) (node (lf 3025491222364862709779) (lf 828761849185206420) (lf 15101305037) (lf 141304224686305)) (node (lf 1946378259) (lf 1135011022429913260) (lf 1062975421309026468) (lf 3260747)) (node (lf 810742502202318980) (lf 1679437) (lf 69826572574823) (lf 126455917625396))) (node (node (lf 40133852209157) (lf 12819226791) (lf 47834259308566) (lf 16980599003)) (node (lf 99516071190675) (lf 9076626847213796245654) (lf 69825498701903) (lf 3260685)) (node (lf 8117288054694580748428) (lf 55530505183301) (lf 8781695141208057757862) (lf 3244397)) (node (lf 100616656707719) (lf 7449747535) (lf 140203773452495) (lf 2080894))) (node (node (lf 7379454317793297612932) (lf 132503030849681) (lf 1646745) (lf 1153060609606910172)) (node (lf 30238247673875) (lf 1531963) (lf 1843297) (lf 3195179)) (node (lf 6509830173) (lf 56629748359175) (lf 136904835899561) (lf 1179664)) (node (lf 26391030824968) (lf 14966972559) (lf 141303419347177) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb8240bc37b08b5 0x13f216cc2d90c4a 0x18c424d82e308ce 0x119e14d82dc85c3) (w 0xd3c24dc6510d29 0x206e30986949033 0xb3a40ec4dd08c1 0x118240fc54f0c32)) (q (w 0x138c40c482186f6 0xd340e382ca9047 0x1bbc38081ab042e 0x1b2436786cb0da2) (w 0x18bc2ae4825800a 0x16fc34948278c4a 0x6dc0d785b69053 0x18c422683cf0582))) (q (q (w 0x24c04c80a89057 0xc340a6482d877a 0x4d2417c15f02ca 0x1854166483180ca) (w 0x117241ac6951067 0x38c00648378c36 0x20ee14782cc9073 0x197433f483d822e)) (q (w 0x21063288674907f 0x19fa40ec1071039 0xbc43d748438c3e 0x211628f854a85e3) (w 0x1f6c423c47d0f9d 0x1f542d2883e9093 0x1f743ef884b8fb2 0x213e3ba873a909b)))) (q (q (q (w 0x1a0a428c65d0d05 0x214e35a865d066e 0x1ebc3e785810fa9 0x215e23f87ce90ab) (w 0x21663d782eb0f81 0x184c348485b8f12 0x1e2242fc45b10bb 0x1974340486185e2)) (q (w 0x1b5636a86e490c7 0x87a372c6b510a1 0x3bc3cd4865835e 0x94412682ca8f37) (w 0x94614782ae849b 0x1ee2433c5a50d0d 0x1d4c3a042f185e2 0x21a610b83b50e0a))) (q (q (w 0xaf2435c5db043d 0x21be072886d853e 0x217a438c0e50019 0x1c1a1f3c3e707d6) (w 0xb721f5c2170db6 0x186429747078c7e 0x21d619c868290e7 0xd5c43bc5ad043d)) (q (w 0x3ac3cd487986aa 0x12f426583bc8f37 0x133432e8874897b 0x784321856290f7) (w 0x21fe19c82bc90fb 0x1932440c355043d 0x1932441c6350d62 0x6443e9488585e6))))) (q (q (q (q (w 0x221e2c786868323 0xb7a444c6570d29 0x85a445c6230c62 0x16fc34b47058e0a) (w 0x223e40d845c911b 0x21fa448c64505bd 0xc9433a487f8536 0xa3c1564893895e)) (q (w 0x21c607b8870912b 0xaaa44bc3d30779 0xda429e48998342 0x227630a86749137) (w 0x143244fc4db08b5 0x213c3b348a1882e 0xb2a427c5cd076a 0x197435248a3851e))) (q (q (w 0x1dde0338776914b 0x1c04453c7710d9d 0xcdc10f48a9800a 0x22b625184529157) (w 0x1cf2455c3311155 0x229e1da8005114e 0xaaa457c417073d 0x184429648b1851e)) (q (w 0x22d614d82be9167 0x87a45bc5b10a71 0x1b6245cc3330676 0xa7c06446d98db6) (w 0x1b6e15086328193 0x87a070c0e110d9 0x664157486d8542 0x22f620b850e9177)))) (q (q (q (w 0x181c1f785af0779 0x8cc30248bf8c1a 0x118c35648c18c1a 0x230e332821e88c7) (w 0x1a4462c4170745 0x232603483a2918f 0xb3a465c10d08c1 0x136c46548cd851e)) (q (w 0x4d2468c7c9119f 0x23560c188d3820e 0x23663d788d780d2 0x234a46dc47d0721) (w 0x3ec09a48d380d2 0x1b44367800491bb 0x18341e685ba8d9f 0x18c09a45bb8c0e))) (q (q (w 0x237e03483a08da3 0xb72470c3c90ce1 0xaea16ec1e510da 0x77410f48e38536) (w 0x22a6454821691cb 0x14aa380c701042d 0x1cf41da48e78c22 0xcd4197821e8e7b)) (q (w 0xaf2475c79f11d3 0x8d415e48ed8052 0x23c617488e291df 0x1dee03480650ef5) (w 0x14ea479c2e908cd 0x6243cf48f58b66 0x23e630a869491ef 0x1b2636586c90009)))))) (q (q (q (q (q (w 0x1182365c10d08bd 0x42409a48fb81f6 0x23fe065813091fb 0x4da480c65d0d4d) (w 0x17c09b490381ae 0x241e23987d0920b 0x1324484c4bb0779 0x1f6445087ce9217)) (q (w 0x243e223800c921b 0x43422f861b059d 0xdd440e87d09223 0xdc429e49138f12) (w 0x245e30d845e922b 0x32489c4731225 0x1a409a49198056 0x8f418783409237))) (q (q (w 0x247e0d081fa923b 0xab2490c08b0155 0xdd44884923913a 0xab2492c789038a) (w 0x241a493c0d5064a 0x4c2492c7c1124a 0xa140554929819e 0x24b603481369257)) (q (w 0x1eda497c069123d 0x18ca3d9c7b309b6 0x1eba498c4470546 0x24d63e0893383c2) (w 0x244a46dc47311b5 0x23421a49138902 0x24de0c780a5015a 0x183203ac075014d)))) (q (q (q (w 0x5fc28549398d7a 0x24f62c886709277 0x18ca243c4870721 0x19ca189c3150626) (w 0x1d218ac5970646 0xc3419f493f8112 0x250e192879e9283 0x13744a2c11708c1)) (q (w 0x2526309845a928f 0x121a4a5c2350681 0x121e23186ad07ee 0x7aa242c485100d) (w 0x97c32682ef05ea 0xbd60258485090e 0xfdc1c884830fa5 0x249416984630d5a))) (q (q (w 0x244c2ac804b0c6e 0xb4e2ab86370c9a 0xbd41698479100d 0x18dc2ab85591226) (w 0xbd6174864c85a7 0x1f4a231c06903f9 0x244c16987df0d72 0x120e30c852c85a7)) (q (w 0x13bc2304485855e 0x185c2a5448786f6 0xe8a4a6c45f124b 0x16fc348494f8836) (w 0x86410d835a92a3 0x15a4291856092a7 0x1c09249558c6e 0x178410f49578012))))) (q (q (q (q (w 0x256e184834092b3 0x23b614d88ed11e1 0x1e024aec1210019 0x15323c0c06900c6) (w 0x1dd4393495f8a3e 0xa740e082ba8e4f 0x12c16f49618436 0x66416149638092)) (q (w 0x259e1fc85e492cb 0x25a62e485cb10d1 0x15724b5c6170a9d 0x7342a8496d8a46) (w 0x2066277881892df 0x1a424b8c0ef057d 0x164433949738ca2 0x25de1ba856492eb))) (q (q (w 0xb7a4bcc3430935 0x252a4bdc1c501f6 0x252e15f82bd0612 0xe924bec0ef0579) (w 0x79416d497f8836 0x260e4b5845e9303 0x14ba4c2c4c10d0d 0x11c0f5498786ba)) (q (w 0x1a024c4c25f05ae 0xdec3f4498b8b4a 0x1042b0498d8fea 0x26462df8972931f) (w 0xafa4c9c35d0749 0x1b6400249958c5e 0x265e32886708db3 0x148c2b386410ac1)))) (q (q (q (w 0x266e03383a49333 0x117a4cec1e905bd 0x45c3e4499f86f6 0x268e1bd85509343) (w 0x22021adc30906b5 0x6f415f488186ae 0x269e13082da934b 0x18fc32e83570d4e)) (q (w 0x119c12f82de9353 0x190c4c049ab8536 0x26b632184669303 0xd6e23389ab06b5) (w 0xb62477c8ef057d 0x26be0e289ab8686 0x25924d8c5bf0be1 0x106c2fb49658632))) (q (q (w 0x26d644084669367 0x5924dbc433015d 0x147c2a749b9804a 0xaf24dec37b1377) (w 0x26d21adc29b06b6 0x26a445549b58c7e 0x11c16d49bf8536 0x169c1b38538808f)) (q (w 0x270e31586a69383 0x1aa24e2c6510d25 0x185432782cd0686 0x19fc313853e938f) (w 0x1aac30f86ac9393 0x9411b81c08d57 0x23ce31c88f28d5b 0x247217ac63905e9))))))) (q (q (q (q (q (q (w 0xba4476467b8cf6 0x24760c7893e91db 0xb8249fc107090d 0x190c16e42e18c46) (w 0xf9e27583e685bb 0x1249dc4af1275 0x1b3400246d78dae 0x1636980048d9b)) (q (w 0x85a369c6fd042d 0x1c0c10b46fd8dfe 0x1bfe38a8298842f 0xed214cc7130531) (w 0x1cec1da47038e72 0x1c5639f83b48e27 0xed239cc7410769 0x1d2c22043b58e86))) (q (q (w 0x11063a484408e77 0x148239fc7590a41 0x1d5429047418eae 0x1b863b986e08a43) (w 0x1b4a3a1c7730ec9 0x1dcc14c46d38ee6 0x1c0e3b987028533 0x1482220c7730881)) (q (w 0x1dd438c45218ee6 0x1d263ba875c8e33 0x1bf2366c7750d99 0x1dd438946fd8eea) (w 0x1ba63b886e88e27 0x1bda378c7710de1 0x1dc439446f78ee2 0x1cce3b887328e53)))) (q (q (q (w 0x1caa37fc7710dfd 0x1dac36f472b8ed6 0x1c3e3b5870e8dbf 0x85a002c76b0009) (w 0x1dac38a42178ed6 0x1cb63a9872c8e2b 0x1b5a39ac7530e69 0x1d4c39c46d78ea6)) (q (w 0x1bee39186fa8e73 0xb62388c7230e21 0x1c41642dd85ba 0x12160d084848e47) (w 0x1d2e08e811b0019 0xaaa3a9c1a10a61 0x22a23aac1a110e6 0xab40cf82930522))) (q (q (w 0x120c15547578562 0x1d7632185608eb3 0x10ac302476583c2 0x8f4341476b8b4e) (w 0xa2a3b9c5b70ee3 0xd3c41e428b84b2 0x23bc1a082bc8eeb 0x1c1a416c62b0cca)) (q (w 0xf2443447079102 0x272e296852f044e 0x1efe3dd837b0f7d 0x2294354826506b1) (w 0xdf436743598cba 0x1174230843f139b 0x274608e800c939f 0x19fa4e9c1b5057d))))) (q (q (q (q (w 0x18c0ff47738ee6 0xd74229427584ea 0x25d430a889893ab 0x276620280ae93af) (w 0x258414e80290575 0x276e356816492c3 0x277629686110ce1 0x143a4efc4170749)) (q (w 0x73c45449e18826 0x197435449e38392 0xa744b082bc93cb 0x279e07f86ce92c3) (w 0xed2444c4d51111 0x17ba4f4c40b0826 0x34c09b49eb8b26 0x27be0e6895e93db))) (q (q (w 0x229a4f8c4d70a15 0x134435249f381fe 0x1d842d149f58b7a 0x15436c45a38e72) (w 0x27e614b82cc93ef 0x135428549fb81fe 0x27fe30d82cc93fb 0x1baa500c6610d05)) (q (w 0x129c4fe4a03800a 0x2816082813493fb 0x14ac29681a306c5 0x282623887ce940f) (w 0x282e1e7802b06e5 0x1b5a506c3d30d05 0x16fc2a54a0f819a 0x18541654a118a3e)))) (q (q (q (w 0x28560e582ce9427 0x1a5250bc58f0bdd 0x40c09a4a198692 0x4244f34a1b80aa) (w 0x4ca50ec2cf13cf 0x2874163829701ba 0xb1e37481fb0346 0x143c1ae80cb1159)) (q (w 0x1a420b83a5026e 0x60c3e884431412 0x287608282cc915b 0x25d250fc5910a55) (w 0x1c5c1944a218ca2 0x9c1b947178da6 0x3d40b2845307a2 0xf4632a8674804f))) (q (q (w 0x48c4ae4a23863e 0x914124869292bb 0x9141248696944b 0x28a608188a6944f) (w 0xb0c160829b05f5 0x4d401a81fa9457 0x1d243854a2d80aa 0xf14517c2790b42)) (q (w 0x1d6c2d04a31844e 0x1740fd4a338e06 0x28de1138a32946b 0x9141218a131449) (w 0x28e62e686909427 0x272c51dc6110a3e 0x1d9c13c82130446 0x1c224e5c7130e16)))))) (q (q (q (q (q (w 0x14c251ec2790da6 0x1c0c3a24a3f8036 0xb2a521c41f1483 0x14ac298861903e2) (w 0x291e11385a0948b 0xd8c524c6d90e5d 0x1acc4524a4b8036 0x293e26b8a42949b)) (q (w 0x294609a81f5059d 0x14c4529c01b026d 0x42436681a300ba 0x281c30c8a5101fe) (w 0x1d1c3938749148e 0x10643e74747883e 0x18cc2e985248e93 0x18f435988a50536))) (q (q (w 0x1f043ef84430cba 0x1bfc3804a558fb2 0x98445546ff860a 0x13444568a5494af) (w 0xd0c5224a5989c6 0x18f41e083c50d52 0x1fb43a386b30cba 0x27bc3eb47478fd2)) (q (w 0x18f445285bd0ba6 0x27be3ec87df0d66 0x29643a380691409 0x22b4238874909c6) (w 0x143c28583dd09a2 0x173434947478306 0x1d1e3a387dc948b 0x2966122824305a1)))) (q (q (q (w 0x187252dc2450595 0x19da52ec5cd0a3e 0x1c4a52fc59d044a 0x1954338859b09ae) (w 0x297c13c8a3d0e16 0x1b3a52fc50f07ba 0x7ec07e81030346 0x1d1420f8069026a)) (q (w 0xf7426b87030e7a 0x239c338441f8a1e 0x107a3a2c59b0782 0x143c3a28a5f0486) (w 0x14a430e441f8306 0x280e50180dc94bf 0x107c530c4710e91 0x1d1c45681830a1e))) (q (q (w 0x1d1e0c1850a883f 0xdc2a7441f883e 0x299628f852c94c7 0x294a533c3e90a95) (w 0x2cc36c4a5380ba 0x7dc0d18137026a 0x295652a87dc94d3 0x1f7a531c03514c5)) (q (w 0x21ee3ee88f710f6 0x7dc30c8a310a59 0x29ae09a8a5114b2 0x291a536c3c106c5) (w 0x174c3064a47878a 0x29c628f852a94df 0x7ea0a1c14302ed 0x28fa0bbc1d700d2))))) (q (q (q (q (w 0x29a451a4a3f8346 0x1d8e3ad87630d92 0xa6c3ee88ab0581 0x29ce203873c946b) (w 0xd4c0bc83e1012d 0x1b8c38682790426 0x84c1a941798e3e 0x1b54384872104f2)) (q (w 0x5cc1f080970dc2 0x5e436780b502ea 0x286c09a813100ba 0x176c1ab8900812f) (w 0x28d43ee87d90fbe 0x1f7c43c886282e7 0xb7c15987dd0fb2 0x14c20bac29b05c6))) (q (q (w 0x12d20bcc3c70796 0x1c54367874f019a 0x2e422043538e7a 0x89c51743e1891e) (w 0x1bfc1ef8a5c8dab 0x1d0c1f086950d22 0x4dc38486590166 0x7dc13c8a3d026a)) (q (w 0x1b8651382a50446 0x1c9c37d817714d9 0xf7c2e687670ede 0x14c43088a530d22) (w 0x1b845168a650a5a 0x29842868a271462 0x107c27181830a1a 0x3fc3664177915a)))) (q (q (q (w 0x4d438586e18212 0x88c0fb81a304f2 0x294c4f98a508dc7 0x28dc29685310c32) (w 0xb4237fca2d02f2 0x1c340f881f7058e 0x1c2c370822304f2 0xb1e11181a304f2)) (q (w 0x1cd41b183870745 0x17343b3876d0e4e 0x1d3c39583628dc3 0xecc1f284b50746) (w 0x72c0998a3f0dc2 0x7ea0fac2cf03ea 0x1a440fa812d0592 0x14c430c86110d2a))) (q (q (w 0x5e436a8a650a5a 0x6240c68507058e 0xf7c2e6412d9426 0x294c36786910ed2) (w 0x14c451680ff0c22 0x1b8c5358a650a5a 0x281a0faca131462 0x1cbc3b78a471476)) (q (w 0xf0c0f88a690ec6 0x1bfc1648888858f 0x42407f82c703f6 0x18c20c840d026a) (w 0x138c096850d03ea 0x22b415281771426 0x18ac341412d883e 0x196434a41778582)))))))) (q (q (q (q (q (q (q (w 0xb1e35987d883eb 0x1b563ee83b38fbe 0x1b86456812d10f6 0x197434182b5137d) (w 0x19140b987dd0fbe 0x14aa0b9c6d50f82 0x128c0b946e38796 0x1bfe0cc81f7140a)) (q (w 0x4d438fc0691411 0x71438f81fa8e43 0x1914251817302ea 0x1c8436a87c101f6) (w 0x292c29741738dfe 0x4c430c829700d2 0x5e45168a51026a 0x1bfc0b98175820a))) (q (q (w 0x22b420f812d0dc2 0x5ce28f8a62825b 0x4ca370c44308a5 0x187422083e1017a) (w 0xc1418086730a52 0x9e424d8709147a 0x2894252818d0a06 0x28e205ec2230ca2)) (q (w 0x9e40508501081a 0x1d0c36f870f010e 0xcc0b986e70dd6 0x4dc0598a0301ba) (w 0x7dc0d180bd026a 0x289425784ab0446 0x232450440bd8ca2 0x140c34889cb07ca)))) (q (q (q (w 0x1294255818d0a0e 0x126a182c651144a 0x1c4c37e84df0692 0x89c28f81d70dea) (w 0x280c5298a3f0a5e 0x7ec09a81370166 0xf865168651144a 0x9e41b1859d0a61)) (q (w 0x1a42281c7090e4a 0x141e26f850d07be 0x14a62ce82250ce5 0xf840e682c91489) (w 0x9e403181fb026a 0x1c0c38987090ece 0xa9405e83050a0e 0x289425784a50956))) (q (q (w 0x28205ec6510a52 0x19b452f430594c2 0x19b6473867287c3 0xe8a1b1c36307c2) (w 0xa641948363080e 0xc1413c82150e06 0x1b7c387871b010e 0xdc01984410e56)) (q (w 0x1b9c37586e90212 0x4dc05980dd1406 0x12ac1528183026a 0x7dc11184af094a) (w 0x2cc50140338346 0x9141238142810f 0xed428184e1042a 0x1436c86c90dda))))) (q (q (q (q (w 0x21c09b806901fa 0x1bdc38640dd854a 0x147c11381d704f2 0x7ec29785310486) (w 0x37606e805d14a6 0x1c4c20680950141 0x14bc28f81d70dea 0x2cc501801714a6)) (q (w 0x18c13681fb026e 0x143200bc2a501ba 0x140c38184e1012e 0x4d4031805d00d2) (w 0x9141238170812b 0x17450180b5012a 0x28b400b81350262 0x14a200bc2a50306))) (q (q (w 0x5d204ac59d1166 0x2f401980170306 0x4b425584a5095e 0x23f200bc8ad083e) (w 0x5c3ea403380aa 0x25e00c81fa802f 0x1aa435785d30d8d 0x68c02e81fe8143)) (q (w 0x2f60f982ce816b 0x4d409b8035010d 0x12bc05a871f03fa 0x6640ff40dd854a) (w 0x1e7c19c80f51456 0x282403481ef0fba 0x101c4c9412d824e 0xd406583530dc2)))) (q (q (q (w 0x7f42518135026e 0x3745048069016a 0x37409684a7095a 0x41409840dd802e) (w 0x110c07a8452825b 0x3760c180dc8287 0x1a520b8c9db1455 0x3d40b841758686)) (q (w 0x7ce0cc853082e3 0x293a0fbc7690b99 0x142c1ee88ad00c6 0x85606e850f0e8a) (w 0x4dc05984d71451 0x142c1ee80b5026a 0x852123c50f0e8a 0x37400b824700d2))) (q (q (w 0x1f744f78a54802f 0x142c26888ad09c6 0x1a4a00bc01701ba 0x41416740dd8cb2) (w 0x91e2ec88a4842b 0xa6619b85ad10c5 0x214200bc183002d 0x71417143058d66)) (q (w 0x5c3ea436381f6 0x1ce43b0859e802f 0x107e3b785cc881b 0x1106357898908d9) (w 0x1572281c6530ce9 0xa62294c5d703ca 0x5c3e846df8d66 0x1ba6203850c802f)))))) (q (q (q (q (q (w 0xd74375c0690749 0x1bfe31386ae8ddb 0xa64386c8810d51 0x11b214cc65d0d66) (w 0xd741d0470f8886 0x1c8633086848e3f 0x14ba393c3610741 0x16f4348472b8a3e)) (q (w 0x156c130821e8e6b 0x16b431386610ac2 0x7023a1c6870d06 0x1d8e17488e311da) (w 0x5a43cc5d70ac5 0x12bc285401788e6 0x137c26a873c90f7 0x22b6358886289ab))) (q (q (w 0x1aba473c16f0269 0x106428648ed87f2 0x264e31582be9313 0x272e07d837508d9) (w 0x19c24edc6b70fbd 0x283445649ef8ca6 0x281624c866893e7 0x14b44af81f10be1)) (q (w 0x16ac264883e940f 0xba44df8762941b 0x3d447482bc9427 0x1a0411c88f09437) (w 0x1ac432e89bf1426 0x18c41604a1385d2 0x5c3e846ad8d5a 0x147c2df8a06802f)))) (q (q (q (w 0x289e1f985e4940f 0x101c1cf83e30a19 0x28b61bc8a669453 0x28be1af859b0a55) (w 0x1b5c4f381d1059d 0x152a518c7050e02 0x173a51ac3df07b6 0xc643364a378ece)) (q (w 0x1386270850c9473 0x6a251dc1d905b5 0x184c33a41a98456 0x156c169855c948b) (w 0xef2169c6350d12 0xe4225bc4bf096e 0x11ae02483f708d6 0x142a523c0c50299))) (q (q (w 0x62443d4a4f89ba 0x26260c6898890f7 0x24a528c53708a5 0x8605580ad0042) (w 0x17c2529c0fb05b1 0x18fc4804a558b22 0x297e35f867e94bb 0x19fa530c4d108b5)) (q (w 0x190c4ce4a678b4a 0x263e01f898e933b 0x1cf2534c58f0a55 0xde42a54a6b86ee) (w 0x23bc0e04a758b82 0x1a1253cc2bf14ef 0x11142294a7b8b66 0x29fe26e850894fb))))) (q (q (q (q (w 0x7144b5c96b102d 0x20841a180fb05b2 0x2a0e1bd849b1503 0x2a162d481bb0a75) (w 0x1932543c591132d 0x156a544c6370ade 0x137428649139226 0x2a36291853a9517)) (q (w 0x14e2547c5790c99 0x269a548c5690a46 0x11c47949a784ca 0x2a3a023c29b0c72) (w 0x148c4894a938d7a 0x1b6254ac6370ad2 0x273c54bc1010216 0xfb254cc73d076a))) (q (q (w 0x17141bb83e787ce 0x16944218a9287db 0x1aa44d388c29087 0x25fa549c8810d56) (w 0x1944a7497f80ca 0x1294269850a929f 0x2a760c4850e9537 0xb0c15e829f1231)) (q (w 0x2a7e06a81309233 0x24642294aa18312 0x2a8e219851a9233 0x1a921c4c3890ab5) (w 0x20ba352c63b0ba6 0x13dc355408f811e 0x1caa553c5d9154b 0x8e40df4aa98342)))) (q (q (q (w 0x2ab61b485409557 0x152a557c28f1439 0xd3c5574ab18b7a 0x2ad6143860c9567) (w 0x146a55bc08d105d 0x148c29e4ab98986 0x13cc33184a09577 0xfc41f986aa957b)) (q (w 0x2b062228abc957f 0x2ba561c23d0b71 0x181a217c42f011a 0x7bc2c44ac58bba) (w 0x2afe55f860a958f 0x82a564c34305c5 0x7142a74acb83c2 0x2b3e35f8866959b))) (q (q (w 0x19fa568c64505c5 0x2b4e32e85a50d66 0x187256ac24f0b9d 0x1af43264ad7854e) (w 0x130435a883e95b3 0x2b760f082de95b7 0x91a56cc56f15b1 0x1bdc0eb424789ee)) (q (w 0x2b8611b81be95bf 0x22d2571c2e50579 0xb3a572c2e5036e 0x9742f24ae7906e) (w 0x175c13e860695d3 0xb6a575c6871172 0x18ec2ad4aed8c86 0x1b6e32186da95df))))))) (q (q (q (q (q (q (w 0x2bc62e9863b0ac5 0x8d4579c02b037d 0xce43cf4af58a72 0x153c12781d295ef) (w 0x148c3b24af98a96 0x19c41e3839e95f7 0x212257ec5950822 0x3d415f4aff872a)) (q (w 0x1c82580c29b05d2 0x322390c21f1172 0x2972581c44701ca 0x20dc1664a5d9102) (w 0x87a583c10d160b 0x1a0c33f823d0612 0x2c2e0be8a9e9613 0x1432586c3230ce9))) (q (q (w 0x14fa587c419030a 0x15b457d4b118b6a 0x46450a81aa95f7 0x1c1438086d70de2) (w 0xaac11586769627 0x87419f4b158646 0xe422f433f8432 0xe1258bc119059e)) (q (w 0x3dc4e94b1987b6 0x26d647789b493a7 0x274a4c3c98708a5 0x11724e9c2e50536) (w 0x7944b64b1b89a2 0x2c762c7852c92db 0x4da42ec85d08b9 0x18ec4804b1f80c6)))) (q (q (q (w 0xf241cf4b218ba6 0x2c9638a873a9647 0x1932593c6b70c99 0x1a4235cc6350d72) (w 0x143a594c65109b6 0x77443c4b2b895e 0x2cb60c3813690f3 0x2cbe2ae83f90721)) (q (w 0x114a598c5bd0bdd 0x2cbc3b24b3386d2 0x2cde0c18a4e966b 0xb4a59cc10d15cd) (w 0xc6444342d38ba6 0x136c1bd88ca910f 0x2cee31484529197 0x12d259ec4db0a15))) (q (q (w 0x184c44f4b3f8786 0x25b2283c50707b6 0x15bc169496d8c86 0x16ac215860e85a7) (w 0x11e17480468c1f 0x244a590c6b31641 0x1af442149138c6e 0x21e62b988789087)) (q (w 0x27ca416c65d1059 0x1b5442649f38cba 0xa6631f8298909b 0x110204ac2230129) (w 0x13ac1f644418c7a 0x2a4e31f8a9287db 0x2baa050c63b0141 0x1c0414aeb8ae6))))) (q (q (q (q (w 0xedc21b40818102 0x18842b140838872 0x1ac44f944378abe 0x157e1e187448873) (w 0x9421f6c40907d9 0x34c50745638342 0x5dc3148a508e8b 0x13344f9c6830d0e)) (q (w 0xef2507c0f50672 0x8041d5860d0bba 0x7042db83730406 0xaf410f802b079e) (w 0x198432f823908a6 0x5dc34386290c56 0x133407a833910ea 0x1e043bb878a8403))) (q (q (w 0x2cc53188a88407 0xabc15582450602 0xa3c45182cf03f2 0x8941554245839a) (w 0x734147824503f2 0x91400882ae848b 0x147c0e681fb051e 0x1cfc30e42458342)) (q (w 0x1e060d382ae8eef 0x21d60e7805503f5 0x2a8a5a0c6b51149 0xbb43264aa38d76) (w 0x9fc3bf4b438c72 0x1af44338200968b 0x26f25a3c4cd0672 0x23543e94b49839a)))) (q (q (q (w 0x2d2e034890708f2 0x16143d785830f9e 0x246a2c1c4810f12 0x11e43e98b4711ee) (w 0x1f0423987d1021a 0x2d1e35e858305ea 0x21225a6c1cd15cd 0x1e2432387af168e)) (q (w 0x1f3c41087d6968f 0x2d1c442847d0c6e 0x1f4c3e884dd021a 0xbd43e0847908e6) (w 0x12043c486bd0b06 0x10fc080845e8b07 0xc0c165488586f6 0xdec2a54b478602))) (q (q (w 0x27525a8c51f169f 0x2d4e22d839f0876 0x18ca5aac10d0265 0x2d6632e8b578c7e) (w 0x2d6e2d683370d0d 0x82a5aec10108b9 0x14aa5afc07303be 0x164e30b835f0b26)) (q (w 0xe9e43883a708a5 0x2d860888297059d 0x25c20d6c2230359 0xe7a53bc0ef14ee) (w 0x62c2874b6386f6 0x114a5b2c4af0832 0x13743fd4b6786e6 0x12bc33b4b6989c6)))))) (q (q (q (q (q (w 0x2db630b845c96d7 0x223a5b7c5e1086d 0x45c277888f869e 0x1644459897496e3) (w 0x18ec4ac85649167 0x2dce35888a492b3 0x2dd6121824f0be9 0x17bc2fa82270b45)) (q (w 0x1cee249873a96ef 0x1a42571c29b15c5 0x21725bcc65709ca 0x11725bdc10709de) (w 0x1a4a5bec10709ce 0x1cdc1c24b7f9066 0x10b421383bc8e6f 0x2e063168452884f))) (q (q (w 0x2e0e28683c30a15 0x21a224bc49709f9 0x11d43fb4b85880e 0x12043c647938f26) (w 0x14aa3c6c79308e6 0x7523c9c86906be 0x1d3a3fbc6d70df2 0x1d3e59f87158e2a)) (q (w 0x298c36b86f903a5 0x209c16f4b3f8166 0x7842b6855c970f 0x8bc3044b898a46) (w 0x1b5c3794b8b8472 0x18d43e64b8d8356 0x74a5c7cb430c9a 0x2dca5c8c7010dee)))) (q (q (q (w 0x105c2fa4b738c6a 0x18d431b88109727 0x101c1bb839e972b 0x2e660d082ae972f) (w 0x8e1068023040d 0x5925cdc62b0cfd 0x10da11fc23f047a 0x1d342594b9d91ca)) (q (w 0x645c64b9f8e06 0x17ba5c6c2ab055a 0x2e862e2869107ba 0x2e8e275837708b5) (w 0x2e9610c821d0679 0x1cf25d3c2e511c5 0x21b25d4c4d909a6 0x21b616c870703b2))) (q (q (w 0x2eae07682e71349 0x2b725d6c8810d5d 0x3dc2294add8c86 0x20a63288828975f) (w 0xb325d8c1c512ed 0x11725d9c28f021a 0x7fa5dac4ef020e 0x190c5c44bb78342)) (q (w 0x2eee5b4849a9773 0x15725dec0410721 0x1a45aa4bbf8ace 0x1cf439983849783) (w 0xa3c0e682ca9787 0x2f1e0c08134978b 0x23325e4c59710d1 0x18ec3534bcb839a))))) (q (q (q (q (w 0x2f3e1ba8436979b 0x23ea39bc6d90e6d 0x159447dc2e306ea 0x186c3654bd18c86) (w 0x2bcc29c4bd3859e 0x10fc30e4af38a76 0x2f5e1b8853e97ab 0x25c25ecc11108b9)) (q (w 0x29da5edc29b05ce 0xb2a53bc29b05ce 0x27fc36542cb91f2 0x8b42964bdd821a) (w 0x206c40b4bdf8452 0xa4414989e297c3 0x25ae1bd896a97c7 0x260e1c181191305))) (q (q (w 0x20825f2c1cd12d5 0x26ac40d4be7822e 0x189415d49ab81f6 0x2fae03481fe97d3) (w 0x1dba529c34314a5 0x6845324bed87d6 0x2fc6328867297df 0xdec2df810d1299)) (q (w 0x2be436b86f897e7 0x2fde0cc82b097eb 0x28425fcc189026d 0x185c5a74a1186f6) (w 0xd842974bfb902e 0x17da5fec6cf0346 0x1941d14bff8822 0x300e1a18bb29803)))) (q (q (q (w 0x6fa518c0cf1461 0x129428440298052 0x301e07f8130980b 0x14aa541c4db1505) (w 0x229a0d4c52f0352 0xa441554c09819e 0x303607d845c9817 0x303e26f85c90d21)) (q (w 0x116a608c0951151 0x304e1bd843d09ca 0x10823adc6d30eb5 0xe0c4dd44219482) (w 0xf1c2874a41839e 0x143a60ac40f074a 0x1b8e207835f0dc6 0x257e4af81f114c9))) (q (q (w 0x305e38081cb0d9d 0x3066329848d0ce1 0x142c28684a513d1 0x195418e86729837) (w 0x307e2e38700983b 0x30862fa82270bdd 0x17ba611c6c70d4d 0xbc5e94c258796)) (q (w 0x1bd2613c10d0062 0xf0c2f74c298dfa 0x752615c5950ce2 0x7141684c299852) (w 0x30be308854c985b 0x17d2618c5bf12a2 0x4643674c3384a6 0x1b2437380da986b))))))))) (q (q (q (q (q (q (q (q (w 0x1b9e0e8898281b7 0x260e12582530a99 0x142261bc22d0bed 0xe40fe4c39882e) (w 0x4c261dc3850062 0x46436c4c3d820e 0x1b641c1845e987f 0xf944b94c41952e)) (q (w 0x2c6658c845a9887 0x75a622c48d06a5 0x311e0fd81ff0486 0x312625c84c50779) (w 0x1a42625c03903f5 0x1582626c6850c9e 0x1bec6234c4f8c3e 0x151c30e4c51876a))) (q (q (w 0x7ec0d681fc98a7 0xcb410b871c835b 0x1c12196c225042f 0x151430e471d852a) (w 0x315627983bc8a8b 0x21fe07482e710fd 0x3a4173829b1369 0x1ee43ef879f0f82)) (q (w 0x1e7c43f87c0936b 0x2b7c380487f8fba 0x30c44d7888c95bf 0x315e43f8788935f) (w 0x7ca62cc1e90ac1 0x5de34381770b1e 0x7fa04bc011012d 0x311a0f9c0110032)))) (q (q (q (w 0xf942f74c5b8dea 0x196450c4c5d87b6 0x317e11381fe9433 0x1214158822d0b41) (w 0x66c4124c618342 0x1ee2412c1a1051e 0xc0434a4c5798ae 0x93c2f94c638cb2)) (q (w 0x2bba2f9c26f03fa 0x31962b385d30a46 0x1872633c7390e81 0x18fc17147418e82) (w 0x9cc137870098d3 0x302e18e8c0a98d7 0xdec1da86fb03ad 0xc1c30e4c6d86ee))) (q (q (w 0x212e42587dc860f 0x219c18c8bf71391 0xc46254bf78b4a 0xd401681fa9897) (w 0x1f4a016cc4b08be 0x945704c4b8d7e 0x1f7c35a87d295c3 0x66c19082b098df)) (q (w 0x31ce14986d898e3 0x1dda63ac11108bd 0xb3c16681cd0d1a 0x1dde2e98bcc8d1b) (w 0x18ec29185d3177d 0xdf402c83a0977f 0x4fc08780be98ef 0x1a2c2df8740817f))))) (q (q (q (q (w 0x1a2e3138538827f 0x22ac31d85e11681 0x2d062b385388e83 0x1f5a4fcc11113f1) (w 0x7ea3a0c6e50e82 0x2d8436c801d002a 0x31ee2d981be98f3 0x17da5a0c5231681)) (q (w 0x31f62f785d104de 0x25964ee89650ced 0x16da63fc34510d1 0x8fe34283d5047e) (w 0x592640c165060a 0x1974640423f847e 0x16444b24c818672 0x320e1478b1692cb))) (q (q (w 0xe8a642c2710e09 0x18fc386405380a6 0xa7443586ae8e1b 0x298c57c486b8c56) (w 0x322630a82aa990f 0x19d255dc56d1575 0xdf422f4c8b9912 0x22c04685b6991b)) (q (w 0x1aaa647c1650d0a 0x4646464c918b7a 0x324e0db8aba991b 0x214251dc8811475) (w 0x87a428c6b51172 0x2c2a64ac27d0506 0x5f40984c97820e 0x2bec3eb4c99820e)))) (q (q (q (w 0x327655e83bc9937 0x2be25d3c1b7174d 0x13f257cc6f50a3e 0x327e4f2890107fa) (w 0x1dfa436c88110d9 0x5ec0c7850d083a 0x328e11a86869943 0x1e22652c8c11101)) (q (w 0x16c41de4ca7820e 0x32ae32984949953 0x10c621885870c19 0x181a656c2a315b9) (w 0x32be2b985d30506 0x32c656e862f0ec9 0x92c0ea4cb38aee 0x32de5b089f9196b))) (q (q (w 0x1b6265ccc950419 0x171c3494cbb801e 0x32fe1e183a4997b 0x190c57d89671711) (w 0x33062fd84369713 0x2b741d482a11971 0xea62c381e11966 0x146a659c22b0555)) (q (w 0x330e35f8cb9884a 0x17c2662c6bf0fb9 0x15cc6584cc78b8e 0x15f42d2868a9963) (w 0x8e410f468b94ce 0x1f6465887d69993 0x332e1e1839e9963 0x2cbe2ba8b2f0ac1)))))) (q (q (q (q (q (w 0x94c666c22d0e2d 0xea45de820c999f 0x259c1fc821f0506 0x15d4413876504ca) (w 0xb7c150862f05b2 0x6cc47a43a98c72 0x334e2eb855c99a3 0x335613e81db0419)) (q (w 0x299a66bc10d0261 0x16cc10f4cd98d7e 0x3a447482c299b7 0xb0c198835881d3) (w 0x331a66ec2bf0c4a 0x171c3fb4cc7944a 0x219266fc69300be 0x219615e82c3053a))) (q (q (w 0x70a5e4c5951791 0x16f450b4ce1800e 0x33965ba87f699c7 0x1df2673c02f0fed) (w 0x146c55184051802 0x33a61ba845a9803 0xe42675c5bd086d 0x7845974ced8bbe)) (q (w 0x33be310853c965f 0x2b7416c869b104d 0x258c0064cf183c2 0x33d62ba8cf099e7) (w 0x167a0f6c25703d9 0x2c64284475b8eb6 0x2cbe31c8b2e9633 0x2ea267bc11b05bd)))) (q (q (q (w 0x229a67ccc870dee 0x22a267dc3830702 0xdd46754cfd83a2 0x2146263885099d7) (w 0x33fe1808229042d 0x1d0a680c4190745 0x1b923a1c8791172 0x22e43414d038632)) (q (w 0x341e39a89129a0b 0x1d4a412c19f1049 0x26ba684c6870b1e 0x266a4d7c45d01f6) (w 0xff44f2499b8832 0x33ea353c65d0d4e 0x1dfa685c89f16f2 0x6343684d0d961e))) (q (q (w 0x2c7e0c68b1e8da3 0x311c0ff86f718d5 0x31c663887569a1f 0xef2688c9510fad) (w 0x221c2424d138cbe 0x102c1a944858562 0x345611a81be910f 0x14f22c1c5830f71)) (q (w 0x14f263dc53918f6 0x15721b5c36b037a 0x16dc3424d178bc2 0x32be2d68cae9a33) (w 0x18ec10f88e51a2d 0xd9e1b388b69a2f 0x87c47285e30ab9 0x187c32f8661077a))))) (q (q (q (q (w 0x37c0f4800c916f 0xb9c3a582bd05be 0x181a68dc6430536 0x2e1a68ec5ad0462) (w 0x95c3034b878c86 0x34862ed8a5c9a3f 0x347a691c8b90676 0x17e452e426184c2)) (q (w 0x2bcc117853a8bf3 0x33ae0e28cea95e7 0x2a322fcc5ad0bf1 0x193c6834a8d8ace) (w 0x178452e4d078c4e 0x29c12d82889a3f 0x198466d4289815e 0x16c4267867e99b7))) (q (q (w 0x349641282aa899f 0x1a1a693c0550269 0x336e45c868319b6 0x23d263bc35d18ed) (w 0x14fa47ac5b31946 0x63c09e4ca3846a 0x131e2638cda9a53 0xaaa695c5e112d9)) (q (w 0x1640fe4d2d8336 0x2eae14d8baa9a5f 0x91a5afc2eb16bd 0x1afc30742478d6a) (w 0x14a632185288c1f 0x2eb25bec43d16f9 0x10fc05f4bad8c7e 0x33d61768cf4817f)))) (q (q (q (w 0x17e2691c6b31a45 0x189443545f98bfe 0xe0018cb68bff 0x31b2435c627116d) (w 0x32840c848b786fa 0x1d0e2b987428323 0x16da070c33901c1 0xdcc1d783ad19aa)) (q (w 0x70414e821f079e 0x14dc48c80070472 0x18ac342863108a6 0x3d416184cd057a) (w 0x283c10043ad8672 0xebe31b8ad88403 0x24662088061114d 0x1a0c343866110ed))) (q (q (w 0x177430648779172 0xd0c5e244238846 0x187c31582e2941f 0x31b6024886c95b3) (w 0x24661cf89190741 0xaec43189611991 0x26a617389a9137e 0xaba5f6cbed0ba1)) (q (w 0xa6c4d44ca1833e 0x258619889609353 0x32de58482590c19 0x1a02664c8ab10c9) (w 0x174c44085ad1a3a 0x1a0632e86b31642 0x227c1658ceb0d2d 0x33a42b042cb89b6))))))) (q (q (q (q (q (q (w 0x148c57a8a8c99ab 0x2c84657888095eb 0x22fc68b4caf8d66 0xbac43648bf992a) (w 0xb8c1a1869690db 0x158421b862f0b7a 0x227c22e837501f6 0x87a674c4db0c86)) (q (w 0x1a0a500c8ab1402 0xe6c2864d1d8c4e 0x12160d084849a63 0x75a699c293055d) (w 0x11e43e941d7805e 0x34de2eb860c9a6b 0x1dc632e8771107d 0xe6c54c843d113d))) (q (q (w 0x143269cc05f080e 0xa441574d3b8a0e 0x10f44f44d3d9a1e 0x30f258cc5091632) (w 0x79410f4d3f8306 0x350e69f87889a83 0x1f3a6a2c19f188d 0x35263e98d4788ee)) (q (w 0x352e04480f302c9 0x4cc0348d431a91 0x226a6a1c7af020e 0x2b26a6c5230ad6) (w 0xdb429f4d4f87e2 0x350c3c44d518b62 0x354e2ba8b429a87 0x7841768cf50751)))) (q (q (q (w 0x2cbc02487648753 0x8e40e14b2f8aea 0x87a6aac2070046 0x190c59a425984b2) (w 0x6e448a4b3583c2 0x209c47d4d578a46 0x1a441a185bd086e 0x136c67486131036)) (q (w 0x34fc3e948fb8c86 0x21443b88d1e99d3 0x118269fc4c10d6a 0x2dec27785bd179e) (w 0x325c3cf8d3f0fbe 0x350c0f087b9020e 0x164c54c4d5999d2 0x4cc22e805f1ab7))) (q (q (w 0xfb40838b7d09de 0x1f643cf8d3f0fbe 0x1f542bb87cf0ae6 0x195c24a4d5d8ada) (w 0x1c126afc4e5087a 0x21ca190c31b0642 0x1e060d3878106c2 0x1cf2439cc971ab9)) (q (w 0x11744e7843d0b26 0x1ee44398ce88b27 0x2282439cd431ab2 0x542974ce98306) (w 0x21ce43987c09a87 0x356644082a105c5 0x1e226aec2910559 0x18bc576487390e6))))) (q (q (q (q (w 0xdd42de83430aca 0x1174230885d1036 0x358e2778d618c86 0x206c2de897708b5) (w 0x337c5aa4d658d2e 0x2f741be82d113f2 0x2f7266fc10d1066 0x4345bf85bd179e)) (q (w 0x1fda5bfc10d185a 0xc046144bcf887e 0x22541258c270452 0x9445d982cf16aa) (w 0x2172613c10d051e 0x30b64678ae719d6 0xa3c12880bd184d 0x150c5aa87b9021a))) (q (q (w 0xd345e740bd90e6 0x4345838ae708ba 0x136c0868c2c90e7 0x2f605e8788960f) (w 0xb2e26d881b0595 0x464167803908c1 0x2f3e6128b7696ab 0x1e72616c4cd1a09)) (q (w 0x33ae0f081dd10ee 0x17ec1048bbd086d 0x15cc28d8cc30c02 0xef464a860e8bf7) (w 0x198432f855d0baa 0x18062b9861f0c4e 0x330c2fd8ce10721 0x17ee2b9851b1982)))) (q (q (q (w 0x33063ce8ba51711 0x15842ae83f90779 0x197c22988e506da 0x148c30f86290cc2) (w 0x1cd45e84ce18ada 0x5d4313862b0c9e 0x24d42b241758c9e 0x2dec23085bd06ea)) (q (w 0x41c0f7861f0c4e 0x114c21d845c8e6b 0x1cd433f8773079e 0x32c29381070982) (w 0x330467086828e6b 0x15b4260852311ea 0xdd42de885e9983 0x338242fcafb1772))) (q (q (w 0x11145284ce18982 0x9744c783bd0412 0x2ee45c48b3507f2 0x15b4291864315f6) (w 0xccc47284770f82 0x3384341867f099e 0x148c2b688f51982 0x32c22a87350faa)) (q (w 0x130405e80d50d12 0x16f41ba8b9c899f 0xccc0838b7b08c2 0x130430086830676) (w 0x133c675879f0ae6 0x133e05e80d50982 0x2e042bb843b19a9 0x1dcc1e7848908a6)))))) (q (q (q (q (q (w 0x15de266867f08aa 0x133e27784cf0fa5 0x1e7a300c1a10eb1 0x17146ad473581aa) (w 0x11743ec87cf0faa 0x35c0838b7d16f6 0xdb41de45c588ee 0x35840f284c68eb3)) (q (w 0x1cd42e281070f82 0x17160f28876898f 0x1cd608387c11ac2 0x13bc263879f0982) (w 0x1f4c05e80d505fa 0x15b42bb44c7899e 0x190c0f0817511f6 0x1e7c3e084db09fe))) (q (q (w 0x15de0f088fa899f 0x33ac2d2827d1aa9 0xbe42668aeb10ee 0x15cc2bb85730f3a) (w 0x2f406a80cb099e 0xc45e142f9898e 0x4d45c188a107ca 0x60c40e8b7d16f6)) (q (w 0x136c2a187d9020e 0x1e7c2668734899f 0xbe417e84cf09b6 0xbe626380bd01aa) (w 0x2cea263c5730aed 0xf940fb44cf86e6 0x7de230885d139e 0xfb442f85930fa9)))) (q (q (q (w 0x35c3ec87cf020e 0x1b143e084ef08ee 0x1cd605e82f90d12 0x273c0e28c6b08c5) (w 0x1f3c0838a191ac2 0x35c27787af0fb2 0x2f434486c508ee 0x1cd417c87c105fa)) (q (w 0x1cda17cc2f91896 0x118442e83e50062 0x136c06780d70256 0x13fc22a848888c7) (w 0xe5423188d48e6b 0x2f417c85430e6a 0x114c20886ec85f3 0x273c21d843d0e7a))) (q (q (w 0x1b3462d446388ba 0x1cd62518b368ddb 0xd92097c12f0749 0xf041d048d58e4a) (w 0x29460858d2691eb 0x21741f2843d1485 0x136c23086d108ba 0xbe617c87b88da3)) (q (w 0x206a59dc1e502e9 0x7dc42e845d04a6 0xbe43ba87b89713 0x6840cd8b1285f3) (w 0x21cc01c88ce9627 0x21ce26d810d15ce 0x15d469a85770f81 0x15d41d48b428aef))))) (q (q (q (q (w 0x15de2bb82f88753 0xfbc1b9800711b5 0x16ac2d289391702 0xbe246dc27d19a6) (w 0x133423149399a6a 0x1ebc3cf87d90f9e 0xf9406b80d50196 0x11f426d846110ba)) (q (w 0x4a426d890c973b 0x1f0a486c47d173a 0x243405e47c388fa 0x243649c857705f2) (w 0x341c0f28c2d0f3d 0xbdc26d80d511f6 0x24341d786bd0ade 0x15dc05e82f91272))) (q (q (w 0x150c0f788728aef 0x4345ce487381ae 0x2f417c893910e6 0x77446d48738aee) (w 0x15bc31b8aeb0e86 0x133443b85d708fa 0x1e9417bc2f70d7a 0x15bc5838479075e)) (q (w 0x35417c80cb10e6 0xbe62bb82c5017a 0x1ee22b7c35d11bd 0x23426742f985f2) (w 0x13340b28d4b191e 0x1e7c69f87de899f 0x35417c87c10fa6 0xa3c5894577817a)))) (q (q (q (w 0x21ce1a1883c8e87 0x197442885e1179a 0x1e7c3e987df0d6a 0x15dc05e80d505f2) (w 0x1dc468f8c2c8aef 0x1cda35ac65d099a 0xe5424448518816 0x236e2bb84ff08aa)) (q (w 0x4d4286803110a1 0x35c0c184dd103a 0x150c3ec8107019e 0x214605e857711b6) (w 0x14345c18031110d 0x20745be8b37026a 0x221e083818309ba 0x2e0c01883db06a5))) (q (q (w 0x2df459b81350a1a 0x2da40838183103a 0x1cd458448db88aa 0x19743598b2106ae) (w 0x2f406b866b11b6 0x1f0239ac8510aee 0x236c59083431766 0x2f406b866b0e6a)) (q (w 0xeba2bbc8510aee 0x236c40342f785ee 0x11e406b82f90cd6 0x1e9217cc0bd0aee) (w 0x235c3d043af8d6a 0xebc06a86b50f32 0x11f423c80d51aa6 0x22843d443af8d62)))))))) (q (q (q (q (q (q (q (w 0x1ad626e81830f42 0x1e7435a88731641 0xee427e46b58f4a 0x17846164735876e) (w 0x1e6632e86b1152a 0x1cd43cc82f70ee5 0x1a0c19983590fa6 0x11f41d786b5099a)) (q (w 0x11e417c865d0d62 0x2f406a80cb08aa 0x1ee405ec5770c6e 0x14e20d805285ef) (w 0x19fa17cc43d08b9 0x307a1acc5bd142e 0x10442fb85f50b32 0x273a1d7c73d18d6))) (q (q (w 0x1e2208ac6cf022a 0x6415542f785ee 0x2f622ccc0db0aef 0x27f453946b5887e) (w 0x228a39acb830a1a 0x32b23ccc34d038e 0xbda3cec2eb0236 0xa2a428c7d308f6)) (q (w 0x2dc43ef428b92a6 0x1a3412583ea91b7 0x4445b089f90d6a 0xa3c2b18825087e) (w 0x1a3612888950452 0x1a3408cc1191429 0x1b5c09f468d851e 0xb344fc81cb08ae)))) (q (q (q (w 0xd1c5a380dd18c6 0x9442b1819f0d1a 0x10ac1de413f851e 0x120e241889888af) (w 0x19fc3fe858f0c01 0x32c4ea490d94ce 0x27e624287551273 0x1b5a20fc3eb083d)) (q (w 0x285619080d101b2 0x182a50bc28f1131 0xd2c6144a7387e2 0x2afc27e4aeb96aa) (w 0x2afe35584bb0cfa 0x229433e823114e5 0x327c2ec8b091102 0x19f631f865d077a))) (q (q (w 0x159c57a4a738976 0x41c54f4af58b4a 0x188c31882da953f 0x2cde08b8b4c9627) (w 0x1ec25a3c61708b5 0x45c2308b3706f6 0x24e649c875296c3 0xaac1568019167d)) (q (w 0x118430d8617022e 0x2cfe1bd896b102e 0x261e21d8617130d 0x22645d28a731095) (w 0x205c3e0861b1a46 0x13fc22a866b16c2 0x13743ec8a0d054a 0x1682425c7af0632))))) (q (q (q (q (w 0x14b408a82210ebe 0xa4c1af83611102 0x6843aa87c10c32 0xd0c3ea883d1132) (w 0x212c3eb8b2115ea 0x1f64335847f10ae 0xa943d7831909ba 0x133459987d48b43)) (q (w 0x1e7c21d80cb1132 0x2a7c22e8131106e 0x1e2424481070306 0x13fc22a87af0b42) (w 0x2d622d0c31909ba 0x1dc4292833d0616 0x19f425d844515a6 0x25143e08d23174a))) (q (q (w 0xa9422a87d706f6 0x20f43e0430b941a 0xc2c5908caf0686 0xef41d58a7c8617) (w 0x9f42ed84230c1a 0x1e7c06584cd10ee 0x41c0c18a9f0262 0x215c3e787890b0e)) (q (w 0x283427f85a10616 0x1f5a185c4dd0fb2 0x25141a1837b1642 0x325c3c44423907a) (w 0x29743e0842310ae 0x12ec3cf83bd0bb2 0x218c34185ad099a 0x283432e84dd0616)))) (q (q (q (w 0x52418b430b8fb2 0x16860cc8a648293 0xeac3c488ff08a5 0x161c30687cf10ae) (w 0x2afc5f386230f9e 0x176c08b84551202 0x22ac59b87af04fa 0x19f61a18b048757)) (q (w 0x5fc26e84ff0756 0x1ee408b82010f3e 0x19f459043ab8fb2 0x1f641d5875f8fae) (w 0x21821d5c11709ba 0xb045f480cb0262 0x212e3128a650332 0x2cdc425867d1201))) (q (q (w 0x1f54431858f022e 0xef42ec865d1316 0x28343dc83050976 0x1f6408b83ab0ebe) (w 0x8043cf817f09ba 0x10439143058f72 0x19f622286328757 0xfc42d682310c15)) (q (w 0xb6c0e289bc87e3 0x1d7e1218a3c8e47 0x1694421844f0a71 0x1a2c32f87589087) (w 0x197c533468b94ce 0x2a442ea844f0eb2 0x1ffa227c5a5152a 0x1ef43da87fd17de)))))) (q (q (q (q (q (w 0x27e4314890c8f7b 0x114c1ae87529097 0x1a1c47fc6290b1e 0x32c42583190d06) (w 0x46450a484b890a 0x2436147879904a2 0x18a430c8b1d14bd 0x68426089f91132)) (q (w 0x261447f868294e7 0x12140658a730632 0x32c5fb48ff8982 0xa4229498588a6) (w 0xfc445240298a7e 0xfc62ec863f14ba 0x32da539c4f30d49 0x11dc31d86ab0b12))) (q (q (w 0x130412384f70bb2 0x45c4474a95884a 0x5de4ea8176911f 0x33724eacd211401) (w 0x111427984531416 0x130454a8477077a 0x282e56d8a0d0cba 0x2a540a38ac10779)) (q (w 0x283432e84c10402 0xbec4b08a0b01ca 0x2d6c4ea4961824e 0x25863ef89610982) (w 0x189c28e8a6914bd 0x7942eb86430aca 0x237c1bd83750fae 0x114c23b835d0f9e)))) (q (q (q (w 0x10ec5da49d58982 0x11844bd89bc9417 0x10f440b497b86f6 0x3254562821e94d3) (w 0x1694313866119a2 0x61c4184a958afa 0x2afe23d8788953f 0x87c2ed8c030d55)) (q (w 0x11142798abd061a 0x5746004ac1877a 0x1a9418687bf067a 0xef422284f3157a) (w 0x1b943b88ac10f76 0x1efe260865d141a 0xc3419e8d230f81 0x1dc43728445157a))) (q (q (w 0x1f7c50683bd0982 0x240728b669583 0xef42228abd028e 0x280410e8201141a) (w 0x51e3ef84c116b6 0x51c21885db0fbd 0x13045ad8a0104fa 0x21dc3218878828f)) (q (w 0x11843cf87d706ea 0x41c64b893f0863 0x24fc3eb487789a2 0xcf40ec815d0bf6) (w 0x21dc250830d043e 0x1a0c2d68b710f82 0x115432f844514be 0x5763e787b90982))))) (q (q (q (q (w 0x15cc2de8b510fad 0x3254250c60f0c16 0x16ac2158a5f0cc2 0x11ec3c4815d077a) (w 0x11dc3ea84c10f9e 0xf42438cb082bb 0xae400682050082 0x7641b9845301ca)) (q (w 0x2dc43e089d305ca 0x111434187cf020e 0x9f42f383b90cbe 0xdce2608b5b1402) (w 0xef42d5842b0941 0x11ec3e7878906e6 0x2d6c500827d0faa 0x1e1a1b9c4c102ba))) (q (q (w 0xfc427b86ab10e6 0x1e143cb86e50bb2 0xd0c1bd8bdc890f 0x18ec35587c10fae) (w 0x91c2ec83f109ee 0x13043ef87cf0dca 0x91e260847b090e 0x98c20183ab0725)) (q (w 0x13dc3558cc3032a 0x177421283bb076e 0x273a0cacb5b1402 0x1c4c54b8c410926) (w 0x173c3b3876f0ed2 0x2214422836106be 0x204428f837b0a56 0x65440587ed0f2e)))) (q (q (q (w 0x182c306858f0ae6 0x2804120827d0bba 0x10941ec85e708aa 0x91c100847b16b6) (w 0x1f020cac4770982 0x24fc64b81070862 0x11ec3c484ef16e2 0x1f3c0ca84c10f72)) (q (w 0x98e54a868a848f 0xe4e0e6837b1221 0x221453a843d114d 0x2c6c4f243ab933e) (w 0x32c22986230876 0x4345d988950686 0x267c26887408807 0x11dc21d87cf08ba))) (q (q (w 0x13043b983cf08a6 0x3262218cadb0cba 0x8043cf84310196 0x32c15687b88863) (w 0x117441b843b08a6 0x1f04386810709a2 0x3242243c7710cba 0x4345ee894d0686)) (q (w 0x12862b68d168927 0x32a22eec4810f11 0x28ca2fdcadb09ee 0x2264532835f17be) (w 0x183e28f81a11552 0x1182345cb5b1401 0x124e086849309a2 0x1f4a3a0c35d0351))))))) (q (q (q (q (q (q (w 0x1e162f386470616 0x1d9c0e48a2d0b9d 0x1b344de8b51102e 0x186c05b801b1496) (w 0x218c18c88990562 0x2aa453283c90b1e 0x147c34481a11482 0x16b452e87c0816f)) (q (w 0xc122d6c31910c6 0x26a424447978bce 0x11543dc87970f82 0x1e1632387850fa6) (w 0x208440b82c91035 0x1ec43db87b312d6 0x1ec612287b508aa 0x1eb23d9cb710f6d))) (q (q (w 0x117450a8987099a 0x2dc441e81170696 0x158c44c87b78196 0x2da45aa87b30342) (w 0x7ca3d9c28f08aa 0x318c35a80db065a 0x46426d8799121a 0x21443ff480b851e)) (q (w 0x1ec615287b10f66 0x186c21e85c90c1d 0x1f3c3d9c81716a2 0x2da43d787df0cd6) (w 0x452439c5e708aa 0x121443bc0d101b2 0x5fc28587350946 0x43c51f80da90f3)))) (q (q (q (w 0x19fc016845d0b1e 0x3ac2428175130e 0x1e7c09384cd0b8a 0x1f5c3e0887905ee) (w 0x1f7c0d0845516d2 0x21cc3d787cf054a 0xed4639860e8b8b 0x1ecc1e4836109ca)) (q (w 0x1ffc3de8aa91482 0x242c403885107b2 0x17143da87e31096 0x1e142f3866b0f62) (w 0x7a2e2c7d5054a 0x1b3c0d1836100c2 0x129c1bb837d0e7a 0x2d4c256815702aa))) (q (q (w 0x6243c7401f8a12 0x1e1446d41578f4e 0x2cc05d80be8c1f 0x1cd40078115139e) (w 0x315c3e0817f14ee 0x2fe26d866b024e 0x1e7c3c4817f11a5 0x1ebc3dc80bf0402)) (q (w 0x1e142e287df0c1e 0x143a05fc7d30f9e 0x183e20785c5895a 0x34223c2c0d3152d) (w 0x2e0c2858a4b0946 0x133417b81568f63 0x1edc32e868308fe 0x6841ca86b50f62))))) (q (q (q (q (w 0x46426e83190ac6 0x55e14782451132 0x20fc18c858f0905 0x91632e81a10d06) (w 0x2c842e98ca50f81 0x142420287d70ae2 0x179c05b82450946 0x1ee40ab84dd0fbe)) (q (w 0xa943cb40b78f5e 0x176c24b868a82af 0xa644408a5d0d4e 0x1b7c0ab87c10c7e) (w 0x2fc22a80b70fbe 0x60c23f8788816f 0x120e3c28b1e8533 0x11fc3c481070da1))) (q (q (w 0xe542f38b830a1a 0x2dc14c87af09b6 0x2de3e987d5017e 0x149c2f3866b1099) (w 0x125e2518a4e817f 0x191c1854571817e 0x5fc3d6430b8bce 0x15c405f84cd0616)) (q (w 0xfc43e0430b8f72 0x1f7c0ab8863077a 0x12ec264830b0b4a 0xd1c69240bf817e) (w 0x55e14781190d6a 0x1f3c4b583631041 0xda40ab87c10fae 0x2e6c152898515ea)))) (q (q (q (w 0xc64314861f0b4a 0x193c34a834310ce 0xc2e05f84db14ce 0x114c30584290eb1) (w 0x1e243bf80ef04fe 0x1dfa0c5c8f70316 0x181413f857b0e92 0x62c28684050c16)) (q (w 0x1ee4100868b15ee 0x197c34885bd0616 0x299c43386290c9e 0x62e05f84db0b4a) (w 0xaac08c81f51049 0x55e14786b502ae 0x13340fac17f0f3d 0xd8e0fa850a8617))) (q (q (w 0x62c1f8c4a3099a 0x2dc3d780bf09b6 0x2fe13580ac816f 0x62e4e482b908a5) (w 0x1f4a15cc27f043d 0x18043ea40b7816e 0x1ebc3dc858f0632 0x7fc0eb81f88977)) (q (w 0xfac0ce827314ca 0x1f520ebc88f1432 0x1ebc3dc831913f2 0x12ee25d867f0c52) (w 0xcc09880d306a5 0x257c3eb4033821a 0x15c62de85e10be2 0x102c42b80330f11)))))) (q (q (q (q (q (w 0x142c28688a1094e 0x215c20b801e8af7 0x15ec47b878901de 0x29743e084dd0d6a) (w 0x1dcc2c783bf0ae2 0x19ac3ef865d107e 0x1f5450087d90402 0x27a437d81d6803f)) (q (w 0x136c12089fd0a1a 0x1f642c7817f03af 0x1ebc00f87d51402 0x75a2b8caf7066e) (w 0x5fc26d850d0bd2 0x15c433f864f0d22 0x1f64500801f09b6 0x2bdc19b87d50f5e))) (q (q (w 0xd8a00fc0b70976 0x75e25184cd09ba 0x24e4242401f803e 0x19740eb868286c7) (w 0x68c53641d78fbe 0x227c30b852d0a56 0x1cf439487331876 0x2e0c45089fd0bd6)) (q (w 0x68e50384db0a1a 0x23dc3c480ef02ed 0x1ee4100879f0346 0x193c1b186911742) (w 0x1a1c341858f0c52 0x1f641f887d509b6 0x7c3d781d709b6 0x2dc3ec401f816e)))) (q (q (q (w 0x46406c86d882ef 0x68e35a828f112a 0x16f452e89e90f82 0x1dc428683190be2) (w 0x142c253883f0b1e 0x68e0d189e883af 0x1dc419e82ff10d1 0x75c1378273029e)) (q (w 0x129c286840b1706 0x36a0ebc7b90a16 0x1ad444a810d03e6 0x10f43e0845d1906) (w 0x17c42de874f14ba 0x36a17fc3190cd6 0x4640cf81f11672 0x1ad414788950556))) (q (q (w 0x18fc44086a683e3 0xc640f882fe867b 0xef419e87c10f72 0x19ac0eb874f0916) (w 0x14342058b830a16 0x20fc2d8858f0ee2 0x295c1708b3283af 0x26fc52e833d056a)) (q (w 0xcc3e0870d1102 0x1f3c253847f0f12 0x19743b881d715ee 0x22845c1850b0cd6) (w 0xce3ef850d0816 0xca0ebcaf70f71 0x7c3d7817709ba 0x260c3824033892e))))) (q (q (q (q (w 0x2c64308865b178a 0x105c0d1843d092a 0x22540a881550a12 0x1cc436c86d70336) (w 0xaac0cf86b50d9a 0x1aaa0a8c28f0232 0x16f412485d1141e 0x14143b685ef0bee)) (q (w 0x54436b84d109b2 0x67c08c889501a2 0x36a0a8c28f0556 0x13740c181a38d6a) (w 0xaac08c819f02a2 0x163c18c828f112a 0x105c3e74151907e 0x29742de85ef0532))) (q (q (w 0x163c3b881510f82 0x5fc0eb4151907e 0xc2c3ef815103e3 0xce3d781770066) (w 0xcc32e84970d05 0x197434184cd03ea 0x26ba019c7df0066 0x1f5c0a8c9510c26)) (q (w 0x55c3e082f705fa 0x221a0bbc647054a 0x5dc0eb8c3d01a6 0x19ac45088570f12) (w 0x1592170c31909b6 0x190c0f2817506b2 0xdd41bd87d70a46 0x336c075841716a6)))) (q (q (q (w 0xa643cf87cf099a 0x5dc3e084db02fe 0xb8418c84db02ae 0x7c01987af0fb2) (w 0x188c2b24177816e 0xd7463c8453038a 0x1b3c2918061074a 0xdec1be85bd0fae)) (q (w 0x2ddc39e83b506ea 0x11fc3e783ed16a6 0x142425184ad094e 0x136c35a80ef0a4e) (w 0xb840bb81f08533 0xcc05b87af0fb2 0x2544309881682ef 0x4fc154880a83e3))) (q (q (w 0x202a09fc4db02ae 0x1ad4631868d104a 0x136c0ab828f16aa 0x16f42b5838882af) (w 0x254434883bd0fae 0x16c430f864f0cbe 0x128c34386831a3a 0xb86450850b0f9e)) (q (w 0x1e7c42b84170531 0x1f0409f87b90402 0x254410f87d71676 0x1a0c2d9864f0cc2) (w 0x49c26d866b0d0e 0x4fe26d82e10616 0x1a0c17b864f1a21 0x1e2447b84cd0402)))))))))) (q (q (q (q (w 0x1f6426d82e1027e 0x2dc01981770f5e 0x2dea00fc7d3003e 0x27b454c40338b7e) (w 0x104c2e2413f9a72 0x133407a8c8082ef 0x1cf443b8c608533 0x143428387390ec2)) (q (w 0xb864fe84db1706 0x4564e7810f0229 0x223c3e08a77001e 0x1cf43d782e10f72) (w 0x136c5c1850d0a0e 0x179c36a87d513fa 0x215c27f801f0cd6 0x1ab40b242e182fe))) (q (q (w 0x63c0eb87b9004e 0x10641cb877f0eaa 0x3ac26687d5072a 0x311a17fc8570f3e) (w 0x1bec19581a502ae 0x1d9c3b787190dfa 0xdc40b839b0b9a 0x136c631845d113e)) (q (w 0x227c12982ff10ae 0x1d3c21e888916f2 0x2e0c285850d0a0e 0x19ac2f386d509b6) (w 0xb8409387d50f5e 0x315a17fc4ff003e 0xc2e093866b16e2 0x2222195c7150969)))) (q (q (q (w 0x5e4195435982ce 0x103c1cd8c5086c7 0x2e8c1ac83630a12 0x117423f87cf102e) (w 0x55c4c3802d113e 0x3ac17f830b0342 0x49c170879f099a 0x19ac2f386d509b6)) (q (w 0x13fc00f87d50f5e 0x1b442418a4282af 0x1434283813f076a 0x136c0c489fd1706) (w 0x141c5be832a827f 0x136c5c1850b0a1a 0x1b540ab8789027e 0x7c3d785e70cd6))) (w 0x2e189fe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,220453289377796),(11,8412530502476195242009),(15,9445872499601592754263),(16,515044718053547161499015979150),(17,8560118009301034123397),(19,564567156582745544208336289949),(20,4787215711312213245700121644335272),(22,391858250309730311),(25,572019281995948057),(35,1121500773102297223),(41,508946894765039623),(58,62870046267194771252543621),(64,900812294652559497),(65,1080987069898621072),(67,1918587497101152796676),(71,544759511306622050728527675525),(74,68726255132717),(75,22542538678277),(80,631425591586668718407550746814),(90,454889953395154949),(91,77380587593328230988193879),(94,76473081297118850762317849),(95,7674566190327676338225),(100,7748447747163028619411),(109,1033125766064871882756),(110,69826370846779),(112,1139511872942481555),(116,6789217066326187810969),(138,1787980734951661572),(140,391843407506776071),(150,30238717452308),(151,2951807851951936446485),(159,38387527280333982598930457),(161,990910128676315293),(163,5192923329040899391451792621772926),(164,619035913110468662295442718866),(168,55617339782623201728381015),(171,626470506071506186976447176791),(174,42540427911503047814773084607808004183),(184,5030602148861385268364493989322904),(185,56631627014151),(186,75868618400830034323161175),(187,508960089374457885),(188,55531578957860),(197,5192923327529778987905855465693365),(200,725165861938012254),(202,5192923329040899391452341571928151),(209,232759023551496071958751133700),(212,88255311515560969450618884),(214,88255274414892394825711620),(235,139100904914972),(246,1035927981732978822),(248,4685981958111276752969),(249,26391030702085),(250,10469777441),(251,2576143349063638848935082510696452),(256,140754468380829),(257,900803498021822473),(266,30239925518361),(267,4575067281746162974748),(287,5132068672287477190466749028606100),(290,77380661434345517834739753),(291,42540427911503047814777599203290194007),(294,30239925592079),(296,30240126828564),(300,105015844151468),(304,9445818463007429484711),(305,77380587638373577205186729),(314,508929300297359377),(324,594274089346039146732810502280),(325,1144046259566682256),(332,9408979013654069641373),(348,1085469776657350801),(355,141304359002224),(357,70126220505421030774784055),(361,1148554810352263394),(364,855785096552431766),(366,8523251547150365327510),(368,626470506071506169382650437664),(376,101715093651496),(378,1153058409375260853),(379,1139537711398584407),(380,51683154124822),(386,633902378469672091145690603572),(387,441397847687389234),(393,1108009767241474203),(394,563017031214342189),(400,1819487788119474205),(405,4575211414528572620828),(406,4575067281746364317724),(414,9445881522746383851692),(415,138551150149807),(425,2515249074903823188992562502352900),(429,76775866172376166591283348),(433,37480427069240642348810268),(435,9335097462319832735945),(437,8560320698774204096645),(441,42540427911503047814773095602924281943),(457,3800421132487614603289),(467,8117513258868225253510),(468,9187518997881305768086),(469,18777434771313657467564969080142217220),(470,139100570427549),(471,980486898678163469707078221865),(473,141304223744112),(474,224306412503116),(488,68725651243067),(496,37782953708079925550268453),(499,38387453479846891496267846),(501,224854020571180),(502,572019280922140745),(513,42540468506030397138876679232380379161),(518,33853944789827131569438764),(527,33854018585804027250196524),(528,33853465129440271045066768),(529,631425893485388595220485431349),(531,123709689569425),(535,72845344589573134576918664),(536,42540468506036442949187936366843076630),(539,1071984270166769830),(540,1148557009912176828),(544,5172633490890096238072543470485671),(551,77380587629366378084737121),(555,1085491219885859022),(561,299473075900492913028457381847289347358724),(563,9076653869361651949718),(565,122608969900183),(579,42540468506030397139295528841468362777),(585,77380660758732454125559833),(589,69827377741886),(592,77077544427643235665805481),(603,15101305038),(606,14832746653),(611,72846303851795110653861975),(615,5132043909858880862218654347067537),(618,1783495277937418316),(624,53331683303456),(641,68725651497020),(656,213861857525859),(660,8892375605650314944687),(674,4501505510174121058354),(687,68726255394893),(689,454893802491289620),(695,887249263464357913),(699,270245118055981061),(705,139104932995124),(713,279804977723820953424692953092),(716,148568824826156048180530266118),(720,90716957892709),(721,37480722248671019093557292),(726,77380661434357071900811318),(733,633901471333153050184327233708),(738,436893149487693853),(750,2039832),(761,4169450593401734242312),(764,9408979020804653916343),(765,9408979014206778761434),(767,77077913330979720920457388),(775,436891499951816733),(822,563009333827764284),(829,138004615635100),(830,1126035161941237938),(832,9408979020804318355639),(837,9445872508950931742894),(850,9445881521099398504670),(853,1153061708313116862),(858,51682885427219),(860,1148554809748234424),(868,213856219611140),(869,391858252256043033),(870,216055242866692),(871,218254266122244),(873,213858904293420),(874,141295700902000),(875,222652312633348),(876,224851335888900),(877,9224412492627606724791),(880,120960709066900),(881,3726683708984293662752),(882,1148557008301686972),(883,56630687752199),(884,436900846203641888),(885,360328106927792153),(886,252556090025577527100190015492),(888,3252517),(891,3252519),(893,3350823),(895,9408947493957323702462),(896,217707194990636),(897,213861052039244),(898,222105241501740),(899,9408668240540568223894),(902,9445881521098123042988),(903,1108007568553853078),(904,3350833),(905,216060075294796),(907,2250764014361342476316),(910,1819484489450373164),(911,108306794856456),(912,9335115471767049961629),(913,4989943235330579381096770515427401),(915,454903699236519941),(916,3252549),(917,56631627382820),(918,3318085),(921,3252551),(922,119688342051743856322674717),(923,30830486416546749686530052),(924,222657145061452),(925,1801492083522560018),(926,217709342736460),(927,224307217989731),(928,88258853303950413241057284),(929,1764713253186938012756388855562244),(930,1823973793681547270),(931,53332622934041),(933,100615582834820),(935,37480131907819716311875612),(937,486444289657053225),(938,454900949786730537),(939,18135842856281025699545094),(940,125908712800453),(941,33853944789819433645621292),(942,8560329705973257527462),(943,4132331908230315040784),(945,75264044833085625088704680),(946,8560329705973257527465),(949,77380144857964065217847501),(952,1153061709319733421),(953,77380587633869427754893516),(954,69824827285557),(955,9445881521099398504638),(957,756683907134595081),(960,454903698095767557),(966,8053768216),(969,2190750330704319398414422263578668),(972,571987392802971689),(973,84122639171612),(974,1040432130579177619),(991,348491518001453015612430890111479809761305),(993,136901412061238),(1019,30829305680793252013326340),(1035,463922444504809545),(1036,69827377684535),(1037,69825297276990),(1038,53332152991769),(1039,463909248217432086),(1040,463922444504735766),(1041,69827377766455),(1042,314454301432251563378183651334),(1043,1071984270166614182),(1044,572025879736934462),(1045,72544293883936524698296489),(1046,9408969982265559056532),(1047,66498963579883003948712076),(1048,328780366661992465),(1049,67624126308374),(1050,572008833883758614),(1051,51682885394454),(1052,86321663099012),(1053,34088551882774),(1054,47832917008437),(1056,69827377725500),(1057,76473745654669071571763384),(1058,60480052568134),(1059,2039880),(1060,983112),(1062,990861195576475748),(1063,33854018585810625662386222),(1064,1139537711398125655),(1065,9408979012007419617453),(1066,128099816112168),(1067,1253448),(1068,101715093667880),(1069,101708449775640),(1070,572017632124526614),(1071,69823915515782242878865495),(1072,101716972601368),(1074,6936804533563708219540),(1076,3320765255823988736044),(1077,76473819401112418329657513),(1078,9408663730893022765206),(1079,103366442524819),(1080,12147925126),(1082,463893304023654407),(1085,563003286043729945),(1086,8781695141206178586793),(1087,815235653515526172),(1088,140200551833772),(1089,1148557009912398008),(1090,463918595274121235),(1092,69825498669118),(1093,950360688727212182),(1094,572019281996005438),(1095,69825297309751),(1096,7932928714643804045462),(1097,563017030140600349),(1098,32989040254996),(1099,130306960736462),(1100,454896551270432809),(1101,1044961022799585444),(1102,68725651243059),(1103,572010484829143110),(1104,508960090515644448),(1105,34088551882790),(1106,9445881522749001547998),(1107,3320765255821304053764),(1108,2140029502323630850052),(1109,139100905971886),(1110,1148557009912430780),(1111,508960089106333764),(1112,32989040255012),(1113,563012082606768164),(1114,828762948898160788),(1115,222855504012178968679329153063),(1116,139100905914525),(1117,90713266470932),(1118,508960090381426720),(1119,348491517758056674844917771386238482727081),(1120,9445818464106941382829),(1121,140204578291884),(1122,508960089106333704),(1123,4169401049959085973529),(1124,360328107062009881),(1125,38387195238940657974698009),(1126,30240126844950),(1127,4685909891719534927897),(1128,594266229667752448791673356313),(1130,1747451636101980164),(1131,436896997510029337),(1132,756658069551259673),(1134,83015275585544),(1135,328801260268757017),(1136,563017029805252677),(1137,846777897297813668),(1138,1040433780048076967),(1139,427876601364160520),(1140,103915996954781),(1141,103915996954652),(1142,77078245480477032680317118),(1143,828761849185280148),(1144,1121499673590669476),(1145,1121500773102297238),(1146,364833905914200072),(1147,85768416796697),(1148,69825297104947),(1149,70126220757660545743331415),(1150,247715573369208839),(1151,77380587593328776247156777),(1152,9445881522749001547966),(1153,238708374114467845),(1154,328780366661976069),(1155,2039894),(1156,139103053660364),(1157,16980353230),(1159,14161068164),(1160,391851654179504153),(1161,9187550532977523703905),(1162,1044961022799282309),(1163,47833453846550),(1164,2292135137996457148764911801876486),(1165,328785314934104086),(1166,7674552683927042113669),(1167,454892702174330888),(1168,62870636653085369849487502),(1169,563000534983155732),(1170,60480052420678),(1171,562979093835128857),(1172,238708374114582547),(1173,72845455256526777146785932),(1174,328785314934104084),(1175,3726571094801937383449),(1176,1126035161940942995),(1177,127005875298344),(1178,127004800630824),(1179,39881383643390443131807643919503704200),(1181,68725987065885),(1182,563017031214735452),(1183,572013783363952665),(1184,1135011022027194523),(1185,85770296074293),(1186,51682885550135),(1187,53332152991799),(1188,67626274054214),(1189,76169374120719644240347284),(1190,495452589698629654),(1191,508946894765105169),(1192,572024230469492830),(1193,17047216301),(1194,1121523316177813670),(1195,117657945956485),(1196,77077544414117043620905126),(1197,1135012122142802076),(1198,118209782145156),(1200,42540427928838137484448189386079584281),(1201,9076694401758298259591),(1202,55617266090229096805867612),(1203,1144046262788087982),(1204,38387490413869084560539692),(1205,463922444504735782),(1206,8781695141208258961583),(1207,495452588557656105),(1208,828761849185206425),(1209,69827377872990),(1210,563017031214735420),(1211,9076870067985174544455),(1212,105011884302430),(1213,4989928379747691696418005302566985),(1214,846777897163571353),(1215,508946894630887441),(1216,8523251547150365376687),(1217,56631426015279),(1218,633901773564567414846697013301),(1220,436900845800595473),(1221,9445872513900143747260),(1222,8855401035659521876039),(1223,9076843046387410083975),(1224,572025879736934494),(1225,1130504673687797908),(1226,1022418282630906004),(1227,69827377856604),(1228,8892371100950437871782),(1229,436889300593090577),(1230,8523224525002509566087),(1231,463918595878494230),(1232,1080963973643952151),(1233,495452589698654246),(1234,8449437547608159715461),(1235,9076874545743393079471),(1237,55617339958271283173154839),(1238,8523251547150365401238),(1240,572019282331623472),(1241,508966136420106257),(1242,5645379295772085223452),(1243,72846082459336082153635976),(1244,66497856797758229383905413),(1245,56631627399206),(1246,463926292795432998),(1247,77380661434328480975610037),(1248,8892375604550803497161),(1249,9445881518900173586611),(1250,69827377872958),(1251,77380661402821421431185430),(1253,9076798001593969074199),(1254,14647106647829904506884),(1255,14647138180724011745284),(1256,824242854582960260),(1258,344405802881424896568545309395588659617817),(1259,4612194980714644938793),(1260,6493974569610130817105),(1261,141303956250750),(1262,563009333827960868),(1263,508960089106317320),(1264,508960090381459488),(1265,31131979875570177766735876),(1267,1787959290313760772),(1268,1837530776884428881),(1269,508967237811044429),(1270,144131132672245765),(1271,68726725247067),(1272,53332488708128),(1273,77380587539282837779161236),(1274,9445881521099733065823),(1275,15089621313624238792708),(1277,34088551653395),(1278,572010485097168925),(1279,45633893752854),(1281,1918587496001439842308),(1282,1144052860663341242),(1284,1761352),(1285,116007000268825),(1286,1153061709319905485),(1288,4685981958111746515017),(1289,77078356174455570743861416),(1291,454896551404675113),(1292,8523595835),(1293,828761849185288349),(1294,34088551858201),(1295,563012082607079492),(1296,572025879736918076),(1297,68725651234845),(1298,69827176046639),(1299,1144046262788169902),(1300,436892599463739424),(1301,74960337607122626161082516),(1302,463924644064911433),(1303,563005485335814217),(1304,17114986961677228093904426061900455940),(1306,56631426162767),(1307,14462814868921438027822),(1308,851249056298344516),(1309,631423775762676315618001911977),(1310,4132331908230449299472),(1311,486444287844851717),(1313,33853243727977340482420752),(1314,68725651431484),(1315,119859250946199),(1316,178671847522308),(1318,9408979023553701462238),(1320,391835709717291015),(1321,828762947890700311),(1322,563012083211083824),(1324,30239858483222),(1325,247725470584791078),(1326,9445881522748464226476),(1328,122601385640006),(1329,56631425687559),(1330,59380540940324),(1332,463922444773285961),(1333,14610226678178284904519),(1334,1459210814321369092),(1335,77380661380308928101482672),(1336,59380540940356),(1337,77380661420846272550281435),(1338,508963389319012425),(1340,68915560935102388437680260),(1341,9335178527112722612397),(1342,120960977502356),(1343,53332488675408),(1344,455617246613719975830416310335),(1345,455617247499303311754627047497),(1346,8892375604550803300525),(1347,572025879736918108),(1348,1153058409979633848),(1349,53332153073696),(1350,1085497268072390820),(1351,9445854497302611009720),(1352,1121526065091354820),(1353,77380661294714143680905388),(1355,1842020078028251140),(1356,232759931426677612220204130308),(1357,563003285842878496),(1358,436899746758762521),(1359,328778717394550801),(1360,436878302859436054),(1361,77077913344508114605703313),(1362,9445881514501254799550),(1363,9445881516150522241214),(1364,463926291520200745),(1365,1067452079008948356),(1366,1062977070777835684),(1367,34088551882777),(1368,131398552535110),(1369,69822679785497),(1370,77380144857964063808102545),(1371,544759511306622050728527675537),(1372,9445746397715199426717),(1373,1040457421158686884),(1375,1843224),(1376,633901773564549392749592297526),(1377,1135039063399170237),(1379,9150634525732254580777),(1380,9076622340864584368191),(1381,70126220762173494038659208),(1382,91816133935174),(1383,9335137994716412084412),(1384,7932955736241568268438),(1385,1148557009375502556),(1386,13503584177088541343783),(1387,4501446951832146714645),(1388,1130507972356915350),(1389,140204713017569),(1390,8523224525002509721750),(1391,30829748465705265861550086),(1392,98967322140813),(1393,846777347407683732),(1394,1031424932129874068),(1395,423386197419933718),(1396,1144046262788145329),(1397,16949563708181030193928527322701692967),(1398,8523251547150365376678),(1399,9408911461862038323398),(1400,9408924972660920205478),(1401,71335183677961894102442152),(1402,76473450461726243993059496),(1403,139100905971740),(1404,118478530806414892184436742),(1405,1040457421293019305),(1406,4612235519709502054470),(1407,1646712),(1408,1121496924677243037),(1409,99516138307731),(1410,423386197889835030),(1411,70126220505421030774726681),(1412,9445872513898734149806),(1413,29139004497942),(1414,563017029805056045),(1415,53332622778385),(1416,8449626711987856973988),(1417,950363987329343654),(1418,563000534513369133),(1419,391858251249369095),(1425,490936345016475718),(1426,3320801288470640820242),(1427,9408961009155191931064),(1428,572025879535558743),(1429,563003285104230429),(1430,130618134431408136),(1431,616563963369094323335022846103),(1432,131399223705680),(1433,1031445275041407124),(1434,574474002033391393988452622470),(1436,423386197419933721),(1438,572010485164728352),(1439,255044061059611545001991192616),(1440,1085497268072390852),(1441,1153058409375260841),(1442,132503030849552),(1443,54432134520902),(1444,3800484190580187258921),(1445,136894096941081),(1446,3800452665381587591190),(1447,495452590436966473),(1448,495452590638293065),(1449,66496380738436621734060102),(1450,423386197420032007),(1451,9408965501757622247602),(1452,9408979012556504359090),(1454,423386199231766547),(1455,8560113501852780404871),(1457,463918595744276548),(1458,563003284634443793),(1461,563009333559263261),(1462,54432134520854),(1463,9408884439712303276198),(1464,8523538487),(1465,1148557009912447198),(1466,62127776063527),(1467,307043285955912527111399260236),(1468,69826371084375),(1469,69826371051545),(1470,6107619353),(1471,70126220505415531538866201),(1472,124809335308436),(1473,53332622811168),(1474,240187571441019956135555612716),(1475,71939646596753318401589398),(1476,314470623664994976676645617668),(1477,8892402627796626940069),(1478,247606143699950350403966746630),(1479,77380439978821254500040758),(1480,17531416839961858464342022),(1481,508967237542551600),(1482,136905774579814),(1483,436896997912944708),(1484,454892702778335252),(1487,3542193746400837730332),(1488,572024230469533775),(1489,572004986935435337),(1491,1031427681043259561),(1492,1783478785128718412),(1493,1031424932129742981),(1494,9408965508355497320620),(1495,990907379897245829),(1496,9076870067985173766183),(1497,391847256133115929),(1498,69824827506713),(1499,454892702644117512),(1501,9371909829592087273534),(1502,963883583378350217),(1503,1148550411634647206),(1504,3210062261837581459476),(1505,30830929165428868883472390),(1507,13745371881480),(1508,37783101318059662709833774),(1509,463901001746030614),(1511,307043285955912528761337806926),(1512,4827785482278566801817606686490711),(1513,3210048751038498021398),(1514,549493036447842323),(1515,1062975421308764293),(1517,100617461989529),(1518,391851654649405465),(1519,55531914371117),(1520,4685936917166730846270),(1521,31131795439656287464644612),(1522,3800452665382795665449),(1523,463922444504735799),(1525,328789163828871193),(1526,38085258954455229361668140),(1528,69827377856572),(1529,38387564200843729929953305),(1530,255045269358156281734655688708),(1532,436865108451426312),(1533,495452590168531017),(1534,119989614280447733327347718),(1535,508966136688746544),(1538,563003286044237904),(1539,247715573369307155),(1540,222852783928994738480156295172),(1541,68723436593188),(1542,83019436843090),(1543,572024229798355023),(1544,309515537338333352333466976260),(1545,572013783632502857),(1546,436891499951816712),(1547,143617668984422448746939432964),(1548,68726725271643),(1549,15053106176229332729888),(1550,68726724976693),(1552,62129789599789),(1553,5172638446277990208757447295500478),(1554,508967237274173517),(1555,30830818381368988665061396),(1557,563017031214809165),(1559,67627347927078),(1560,572019281996005414),(1561,508950742586228783),(1562,14647106637931078631428),(1563,508950742452011053),(1564,508960090515800137),(1565,98531217785703672605704233),(1567,15089828495700107870212),(1568,123616465476733266517180420),(1569,572025878461669447),(1570,2515254027570674695224633979879428),(1571,88859811120683203371794438),(1572,123709890871453),(1573,141304224686176),(1574,76473265944723366846775390),(1575,9261310487124506099878),(1577,4501469469831491633191),(1578,1148541615004565708),(1580,74357498236005667501957255),(1582,62129655373895),(1583,490917101146767368),(1585,69825297096763),(1586,1148550411634647238),(1587,3763586205431351590988),(1588,9408695262138332397718),(1590,77076363633336894583283847),(1591,141304223744096),(1592,18135842856279375626797062),(1594,391858252256043027),(1595,887256960247078919),(1597,626467786025566774630070681732),(1598,906210194089666827543739220009),(1599,27203708975712865108738092),(1602,14905478150204336472081),(1603,88859848212345678522023959),(1604,67623992074276),(1605,563000534983155748),(1606,391858252457369607),(1609,1040457421158785193),(1611,47832312815641),(1612,47830702170132),(1613,1031433178601300070),(1614,77077323026173159754268826),(1616,238718270792957957),(1617,8707894651363545030829),(1618,633902378027517761154866208951),(1619,10201260055),(1621,4612109407376003186714),(1623,9408979020804250853545),(1625,490925348289396781),(1626,10847144917140509089798),(1628,77380144799411771899764896),(1629,224859053506566),(1630,572024230469156911),(1631,418877101442629640),(1634,141303419248764),(1635,572024230469533743),(1636,9334881263145949929620),(1637,418877101442646084),(1638,4021664959535279095836),(1639,33551713168274343802077212),(1640,9335097462319832473769),(1643,391843406298685460),(1644,9335178533710396661980),(1647,21103786597936816965403925563062820884),(1649,131407545245776),(1650,279805279438555332391464910852),(1651,30829305680793252013350916),(1652,508960090515644441),(1654,77077839584549018143350918),(1655,1112516666678870180),(1656,636378257774015576790543966358),(1657,74356280539203979342659716),(1658,77682892871240829436764310),(1659,74355727132375418844422291),(1660,17115798362061032546993464388738154519),(1661,31133160660864922755940356),(1662,255033179546521786635035754500),(1663,4575076290594685100060),(1664,436889300727111688),(1665,1148557008301686845),(1669,2576138397605823842787032280743940),(1670,79171347529801),(1671,279805278626961644643747430406),(1673,139105066926284),(1674,851279296895164548),(1675,77077581330138582339649705),(1676,626473226597592430477972045996),(1677,8523242539401220399236),(1684,55616380669045303128760456),(1685,9408884439714383716527),(1686,270245118056177705),(1687,328789163828887559),(1688,3579091728801565245449),(1689,29139474219027),(1690,2039904),(1691,77380144830941916288123055),(1693,4685909895568966672416),(1694,2292164841303107079818803161399302),(1696,1040433780786299047),(1697,454917440850173957),(1698,727939572700690847966047551493),(1699,1843272),(1700,786504),(1701,8117414157133615865989),(1702,127008962584740),(1703,67405252188283597323616392),(1704,1139536614974398628),(1705,1153058409308151977),(1707,1044962122512277637),(1708,77078097640790622163222678),(1710,32989308690452),(1711,572007736318550042),(1712,571983915489803958286568579094),(1713,69822255308813959751720982),(1714,609136323133165828765366542398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742937,get4 s2742937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13340eb81710f71 0x60c17041718f3e 0x215a0abc1570f12 0x55c170c7d91142) (w 0x5640aa82b085ff 0x13740bf82fe8617 0x1841b089de85ff 0xe260d1856286b3)) (q (w 0x8fa1cbc1e516dd 0xe243e083971172 0xdf41bd87d706b2 0x1ee420b8b5306ea) (w 0x11fc14c87cf0b1a 0x197426680eb0322 0x191c3ec86c50f3e 0x55c3d784ff003e))) (q (q (w 0x1f5426e82ff024e 0x1b5409f87908323 0xbfe02e8a96847f 0x2d521acc6b5187d) (w 0x1ad436c8359106e 0x104c256850886b3 0x4d402a83528713 0x27b202aca970262)) (q (w 0x15602a83f180ba 0x1434253840b13d2 0xe243c481890a16 0x240a241c66b047e) (w 0x3344fb405d80ba 0xfc454b8131026a 0x1e240c48177076a 0x134c242c66b0daa)))) (q (q (q (w 0x120c24ac4db09b2 0x17041c088448907 0x29b42f680b4892f 0x6843eb8aa914ca) (w 0x105c14c817105ee 0x142c284872502f6 0x1f64335832b0e06 0x120c3cf86470d8a)) (q (w 0x13fc00f87af02ae 0xbda05ac1910f12 0x14343eb817b0532 0x2d214cc40b092e) (w 0x1e7c14c878916fa 0x191c36287af0906 0x6443ec84ff003e 0x6840b840b582ae))) (q (q (w 0x2e0c284817b06c6 0xa6405a83b10826 0x19ac3ec86c50f3e 0x1ebc0c884830c8e) (w 0x1f540ab84ff003e 0x15dc63840b589ba 0x186c21f83210d9e 0x205c41081c9006a)) (q (w 0x16f4304415792d6 0x2bd45798c4d0323 0xa662d285670a46 0xa643eb815710ad) (w 0x1b5426d80b50f72 0x13fc00f866b0bce 0x3ec17382d886c7 0x206c23087c10686))))) (q (q (q (q (w 0x205c1bd81c5039a 0xec636a84db12d6 0x17340fd82c910b9 0xb2c1ac834d00c2) (w 0x14a4455434d89b6 0x6f41a687c11a36 0x159c2918a8d0332 0x11fc3e783b10fae)) (q (w 0xed439c876706c6 0x1ebc4fe87130e7a 0x128c69d80b50b4a 0x136c28684050a16) (w 0x7c33585e70daa 0x9fc390434d89fe 0x159c54686091716 0x106440b877f0fae))) (q (q (w 0x10f45bc85bd10ae 0x16941a6879f0e9e 0x142c2518d3b016a 0x1b5426d850d080a) (w 0x13fc00f866b0bce 0x4fc5be874e84ff 0x142c286827f0f12 0x179c36a84db1a76)) (q (w 0x1ebc27f801f0cd6 0x1a4412985cc827f 0xd36309881b04ff 0x26c40f9822d02b5) (w 0x342c3828273010a 0x184c32c810f02da 0x22344a8885d0392 0x102c39c85bf1862)))) (q (q (q (w 0x21628584a70a1a 0x116c22e80371785 0xe7c0308364821f 0x168a0adc417118a) (w 0xdec63e85d10422 0x1c4c392876702b6 0x5b620b8b770e06 0x12120f9c4dd05c1)) (q (w 0xed2108c50b094e 0xb243c3405580aa 0xadc0cc89ad03f2 0x1e3c5998d4d05ee) (w 0x118407d80550f16 0x1a441a185eb1876 0x1cc4309843b1036 0x8440428713021e))) (q (q (w 0x128c25384170816 0x19ac285850d047e 0x1560f9849503e6 0x10f422e8857194d) (w 0x1b54450840b0e9e 0x1a2436240858cd6 0x191c285850d010a 0x2d43d7813f00aa)) (q (w 0x15626e84ff003e 0x154042c4dd1705 0x1844e7876880ab 0xd741e589df18fa) (w 0x10f422c845302da 0x2d4c1bd83770876 0x43e20b85090946 0xddc39c876d0699)))))) (q (q (q (q (q (w 0x1ee407783b116a6 0x5640aa84ad055a 0x186c36a85090946 0x55c3dc413f887a) (w 0x1cf43b6834d0762 0x4fc20784070e72 0x4f209fc6d5087a 0xd6407787c105ce)) (q (w 0x13c03083b50f72 0xe9425384ad0616 0xb2a0abc17b0a12 0x71447d87c10592) (w 0xd740ab839b03f6 0x148c54685390332 0x11743eb80fb0ace 0x4fc5d1845b102e))) (q (q (w 0x7da09fc7d90daa 0x2d4c030837b08b2 0x184c3488253074a 0x10ec229835d1036) (w 0xd340b3882082af 0x55c20787390eda 0x206c229835d172e 0x156a0abc43b087a)) (q (w 0x21fc32182990bfa 0x159c33586d50f82 0x1f5c44785230fb2 0x55c22d881706ea) (w 0x4fc3cf84cd01d6 0x19ac36a87d90b4a 0x15405a84ff003e 0x164524413f8f5e)))) (q (q (q (w 0x23140ad843f00c2 0x129c0b6837708b6 0x55e20b85090712 0x1b2429080bb0c39) (w 0x34f20adc3650e4a 0x26d40ad801b003a 0xf1c1958491022e 0x2d4c1be837713be)) (q (w 0x205c20b85090946 0x3ac087845d01f6 0x19ac34481570f3e 0x5b608a876882b7) (w 0xccc45c81e512b1 0x31f42c786850676 0x18408b87c102da 0xddc3eb852302b6))) (q (q (w 0x2d4c40b845d06ea 0x55c3cf80eb021e 0x1424344865d0946 0x4fc2f384170d8a) (w 0x13fc00f86470cd6 0x13743d780b50a4e 0x191c22a83950912 0x1e2205ac85709fe)) (q (w 0x15405a810f8306 0x185c643846080ab 0x27a205ac81706f6 0x4fe286850b094e) (w 0x1a5a0abc0d90f01 0x108c3ef415b86a2 0x7ce2cc889482db 0x179c0b683050fbd))))) (q (q (q (q (w 0x179c1d9416d90ae 0x2cfa0b6c88f02da 0x16f412787b90b5a 0x25ac4bd8b510536) (w 0x1f0431f8caf0fae 0x21643ea87df0daa 0x179c02a81ef0cd6 0x7144d541f782da)) (q (w 0x1f5c4b588171042 0x7bc42c87c1098e 0x5b402a81f70423 0x22843ec416d90ae) (w 0x8fe42b816d03ef 0x225414785770b25 0x3c2c94299822e 0x1f0409e80fb0e96))) (q (q (w 0x75c1bb829910b2 0x133c03d8b530632 0x1dfc20b84cd01d6 0x6143ea87d90f3e) (w 0x5b402a81ef02fe 0x5b61ca823f02f6 0x215a0ebc3770b25 0x223c426416d82da)) (q (w 0x142c25188a10cd6 0x8fe0bf816d0a4e 0x223c3cf84cd1099 0x5b429385e70cd6) (w 0x2f3c284423f847e 0x1dbc2e887d9082e 0xdec1bb81d50df6 0xb3401c824b087a)))) (q (q (q (w 0x2b9c22e883708c2 0x7bc335888f022e 0x5b402a823f0a4e 0x213442f87d683ab) (w 0x1bec05a85270f82 0x101c25184a7076a 0x19ac286850b1706 0x1540bf85e703de)) (q (w 0x205211fc1d502da 0x2bec59a8cd118da 0x2034291856d10be 0xbac1da86fb016a) (w 0x228420384a70f92 0x1154286850b1706 0x8fc0bf839503de 0x2d60ea816d00aa))) (q (q (w 0x13342f382111099 0x2d4293866b0f3e 0x1f6402a816d03aa 0xdec64d87c082ff) (w 0x1e7c0758b5306ea 0x5fc20b85090946 0x1540ea80b502da 0xeb43cf40b590ae)) (q (w 0x4460888c3482db 0x26f4389824f146d 0x541b2417f96a2 0x2d20eac3a3073e) (w 0x1ca45d440b589ba 0x10fc63a421183aa 0x5403586dd0d9a 0xdec373839f0746))))))) (q (q (q (q (q (q (w 0x8fe1bd849280d7 0xa6606b80cf0db1 0x2ea4286839b08c1 0x129c1a942cb8c1e) (w 0x142c5c1846107b6 0x10542e242e18a1a 0xb2c03682e11752 0x33436786cd0dba)) (q (w 0xa3c0f9406d8022 0xb2e05a878883e7 0xb9419b8a3b1155 0x1d3a170c63f0536) (w 0x325c5be881d0702 0x19ac286850b1706 0xbdc3eb87b90596 0x10fc50140b5816a))) (q (q (w 0x1184008803100da 0x1b609a813108ba 0x69e48181a71a85 0x2d6205ac4dd0169) (w 0x2e9c341844b0a4a 0xb9414d82e1057a 0xb1e32e82c70f82 0x2d4152810700d9)) (q (w 0xb2c335805503de 0x54298405589ba 0x60c02a40158026 0x20ac31940558596) (w 0x18ec68b8331053a 0x9f469b406d8cba 0x23fc3ea40b58d16 0x2da165c7b90f5e)))) (q (q (q (w 0xc1602a8c4b157e 0x15462582cb016d 0x1f5c1c987ce8597 0xc143d787c10617) (w 0x312c23b80b6860b 0x7a05bc30500aa 0x237a182c0551896 0x1c7c4c2433386f6)) (q (w 0x1f3c3dc837b00d2 0x1ebc1658cd90c52 0x1afc260847b0f12 0x61c5a242cb860a) (w 0x10142de892d0c1a 0x1a41d18b510196 0x1e7c50589d506f6 0x1f543d787cf12c2))) (q (q (w 0x80432385890f12 0x11ec26086bf0d16 0x2de18280b70596 0x1e240c5837b0add) (w 0x33643d786290f9e 0x11ec05b85a5159e 0xc1435f84c10596 0x328c01440b78fae)) (q (w 0xc1423b80b68053 0x61e27781f0816f 0x1543f1801f18de 0x2dc02a87ff1002) (w 0x284412287de803f 0x13043ec87d50f72 0x7c05b87d70f9e 0x32ec63d418b8f5e))))) (q (q (q (q (w 0x154428e81cf076a 0xd741e083ed169e 0xdec19988851192 0x121a122c5bf16f2) (w 0x9141ae87df1a06 0x11ec3c483930666 0x1f5c26087d90f9e 0x191c05b858b0316)) (q (w 0x1f3a0c5c7af003e 0x31bc3eb87d9030e 0x62e05b80550316 0x1f042de885314b9) (w 0x28445a48b510fbe 0x1c3427985fa848b 0xb2e260865d10a6 0xb2c182c93f0fbd))) (q (q (w 0x11ec3c483930f82 0x1f643e782450faa 0x130405b87af0fae 0x114a122c18b003e) (w 0xccc1ae853d056e 0xb8c17386230f12 0x714349834305b2 0x3ec3ea86110a3a)) (q (w 0x25345088b4f0aa2 0xdec4b787c10536 0x1f5c3ec87cf0b7e 0x62c1228c6f0f5e) (w 0x191c05b858b00aa 0x1f4a00fc01f0982 0xcc63740b780aa 0x91623b80b68317)))) (q (q (q (w 0xcc3ec401f803e 0xd3655f80b68597 0x1f7a1acc47b016d 0x91c0ae8ac10f7e) (w 0x1f7a0aec0551896 0x2f7424988210d1e 0xc12123c37b021a 0x2d440ae8247058e)) (q (w 0x312c2f3801f0f9e 0x1f541a680b700aa 0x121a0aec0b708ee 0x1b9418c82a50806) (w 0x91e02a87d30982 0xb843e0810d0861 0x1dcc1e782470f72 0x130432e8adb0dca))) (q (q (w 0x1f7a163c0550fa6 0x62c3ec82c70066 0x1541a6815d0fb2 0x27fc4cf4033803e) (w 0x1afc0ca814682bb 0x62e02f8726828f 0x11820cac01b0741 0x2d72182c10b0706)) (q (w 0x22145fa4363887e 0x98c66c438986f6 0xb242a842638982 0x61c40042c9929a) (w 0x98e35f82628763 0x1f7a170c2e1174d 0x315438643b38926 0x1dc42d887c1067a)))))) (q (q (q (q (q (w 0x31bc260865d15b6 0x31bc1d987df00aa 0xdec49f80b700aa 0x91c1b487ce867b) (w 0xb2c02a8c6f0fbe 0x91e05b8263067a 0x1f043e7837b0765 0x1ee43ef82e108ee)) (q (w 0x91c05b805518de 0x91e00f8033069a 0x2f744a6868f08c1 0x61c3ec42cb821a) (w 0x91c6a380b704c6 0x7e00f8033016e 0x5f409a40338fae 0x1182123c107030f))) (q (q (w 0x15442841d783ae 0x91c3cf42e18066 0xece0348201067b 0xecc28c824702e1) (w 0x1e243d787cf00d2 0xd6417082a50c8e 0x1a41234171816e 0x1b5a1d9c79f06b3)) (q (w 0x5c2201c745120a 0x2d20b8c0b708ee 0xb842608373084a 0x1afc01981710ae6) (w 0x51c0b840b5816e 0x2d605a80b705c2 0xd340b882c70fbd 0x2d602a8c6f016a)))) (q (q (q (w 0x41c6b1414796e2 0x7bc3e0893505ca 0x5c41708033028e 0x2dc23b80b5069a) (w 0x51e05980da816b 0x1e220b8c17d1259 0x2dc23d87af06b2 0xb1c17d816c858f)) (q (w 0x2dc170847b0c8e 0xd643d7416d858a 0x1e2426089f315ee 0x2dc17080b508f6) (w 0xd361238af6858f 0x286423180011a1d 0x1a41f6810709de 0xa6c1a682c10332))) (q (q (w 0x1ebc3e087d900d2 0x1e2416386bf18de 0x11ec260854300aa 0x5b401980b705c2) (w 0x1ebc1d9878880ab 0xb8423d805501ea 0x2f5a02ac7cf016e 0x974104416d837a)) (q (w 0x239410f898f104e 0x189414f829d001a 0x2b945b887c084bb 0x1f041a78cde858f) (w 0x32c22686330c86 0x1b43ef825d058e 0x150c3ec886b0f12 0x33446ab826303de))))) (q (q (q (q (w 0x6dc29d8d511926 0xb8423d856d0a46 0xcc05a80b700aa 0xce12280b71a8e) (w 0xcc02ac4810fb5 0x1b446b878880db 0x7c2036c7d30f5e 0x1b43e740b589b6)) (q (w 0x2de01987da80db 0x146a036c06d08f2 0x33d45c742458326 0x4c212ec57505da) (w 0x3dc4d242638306 0x8e42fc85b6858f 0x23c445684390a66 0x4c211cc2f5137e))) (q (q (w 0x113a170c16b02de 0x71c60b434d8d7a 0x1cf425480da86e7 0xf745a343b38d9e) (w 0xcc3e84415946a 0x4d44e583a28847 0x3f408186d88863 0x6043bf4439876a)) (q (w 0x247c12181fe8897 0x832227c1a100d2 0x1592231c02300fa 0x32f2241c5231a82) (w 0x18c5e3448586a2 0x177c1c68aee80c7 0x4d40088130890f 0x7441c189108923)))) (q (q (q (w 0x1f3c0fb87d28707 0x1a1432e86c48927 0x12c5df44958d0e 0xc8c696404b98ca) (w 0xbc018854e895b 0x27aa017c173026a 0x15a429e41738826 0xb741328b868827)) (q (w 0x2f2216ec21903ca 0x12bc51186750ca6 0x25344fa84608977 0x133e06081248983) (w 0x141e17685751595 0x82c5af80790019 0xbae3ce82eb03c2 0x116a28dc5a51519))) (q (q (w 0x332a290c43d091a 0x1acc4c54533878e 0xf8c434456f8cba 0x15de20b8b2a8ae3) (w 0x15ee284816b0a1d 0x16fc4148a531299 0x162e0c1850c8b13 0x13022c9c4a513dd)) (q (w 0x31dc5014599821a 0x168e21d843f08a6 0x32222d6c4e319d1 0x16de18a8323034a) (w 0x1716251887108a5 0xeaa2e6c29b16ad 0xd841af810d0706 0xe0e2c8851f0a56)))))))) (q (q (q (q (q (q (q (w 0xeae19280d51245 0xc7c1938cc710d1 0x4ca295c4b10952 0x7842c645d1820e) (w 0x116a2f5c5650ab6 0x14222f6c43d1832 0x2bba2fcc41709a6 0x189c3318665117e)) (q (w 0x1aec35285d30ae6 0x17f6309845e8bf7 0xe34319849f0779 0x159c56146018a46) (w 0x6f40b68a2b0a7a 0x18162918ae506e2 0xace159867b0a7d 0x183658184470625))) (q (q (w 0x19ca30fc6630cf9 0x196e1f58bc9064e 0x265c5d0852b12e9 0x1b32295c5910ca2) (w 0xe4c3e6467b819e 0x19fe44e88988cfb 0xe2602f80570711 0x143a341c3770e71)) (q (w 0x1a2e20786878956 0x1a3606a83250561 0x292347c0d517f1 0x1a3a1fac0af07ea) (w 0x169c29c468f80d2 0x1a9e1928c8a8d2f 0x1ab602b80350269 0x134435fc0690861)))) (q (q (q (w 0x1b4602b88fc8d9b 0x118236ac5230eb9 0xc741b946dd82d6 0xc9c2cb86768dbf) (w 0x57c4a081648dcb 0x1cf41d9850282bf 0x140e1e083648767 0xac2209c5230825)) (q (w 0x29ba111c2250446 0x131404746fb8d76 0x99c04e408f8772 0xb744b38b8684cf) (w 0x1c07c42dd88ca 0x115e212845681f3 0x25ca262c2730bed 0x1e6a0b7c9c502de))) (q (q (w 0x138c41a46fd829e 0x99a1a7c105069e 0x15c36742678802 0xe4238ac05f0e1b) (w 0x32d238ccc650096 0x1c7e16782cd0dea 0x752390cab10d5d 0x138c2c547278e52)) (q (w 0x13ec31e8a4c8b17 0x9fc34a47498bb2 0x1a441f2839e84ff 0x283226fc4df080e) (w 0x333c4b946958d66 0x126c42083010ce2 0x135c453476d8ca2 0x1dce36787348ee3))))) (q (q (q (q (w 0x1914151812105bd 0x135e26b88688f0b 0x14c23c3c0f31071 0x6243b645318452) (w 0x1d1e27187468f17 0x12bc3c5c78b0a15 0x3e600580f88f23 0x20c2386c70d0e79)) (q (w 0x135439a4797831a 0x1e6e1b886e08e6b 0x22923d8c08307ad 0x19743548b0904ca) (w 0x1ece20384e08d53 0x1aa23dac6cf0e7a 0x1c5439e47b78d66 0x1efe13285e48f7b))) (q (q (w 0x1f26291856d19a1 0x105233dc0d70cf5 0x8c412c441587b6 0x10fc48c42598612) (w 0x2a7c3be480b887a 0x23b23bec0d50f76 0x1b3a3ddc39107ee 0x316240dc0fd0206)) (q (w 0x322414c6430716 0x32614d82bd05aa 0x25b4415c26505c5 0xe42418c64303ca) (w 0x259c09083bd1382 0x1d742ae82e307f2 0x230c18886670016 0x148c14d84470c66)))) (q (q (q (w 0x199e10d821d0c86 0xc3c33380e50191 0x190c22386330626 0xb02064c29b0a46) (w 0x14ec11e831381ca 0x148c0f2821f0376 0x1efa333c0c90536 0xadc34f853b0b52)) (q (w 0xb8c16f8633043e 0xa6c06080c31062 0x15743ae83f90192 0x30e32185230cce) (w 0x6ec29d823d0581 0xd9e1b38d12847b 0x18cc1b38a05074d 0x20c409080c70722))) (q (q (w 0x30c11e821f1a56 0x199c3ae855d07f2 0x148c321800b0192 0x1a5c1de40c38536) (w 0xc4431984450eb2 0x15641c8804905c6 0x14a4542821f0536 0x31e2ea86430a46)) (q (w 0x3260f481bd0019 0x324188c9150019 0x31c2b080c983d2 0x31e32185230186) (w 0xc4600681bd0621 0x30c29180c90ab9 0x113429e40c98c86 0x220431981bb047a)))))) (q (q (q (q (q (w 0x20c417189670d3e 0xc440f4875d0092 0x190c061829b0a46 0xdac006423d8192) (w 0x32411e80c71052 0xc42063c0c30a46 0x3162061c5230186 0x31c0618643071e)) (q (w 0x1dec3e740c38a46 0x33dc67940c7826a 0x32614d8bab05ce 0x8f606185670fb1) (w 0x311a049c0930511 0x1c941b28001003a 0x2df438987030dea 0x237c46484110812))) (q (q (w 0x1ebc3e787d100d2 0x149c162823d0f12 0xdd42b6856b0a86 0x190c06185570192) (w 0x5b424c88968193 0x132c0a5423d8f36 0x127c144c36d08a6 0x484581860d0c02)) (q (w 0x21c4319823d001a 0x3241c7838d0886 0x32614d85230c86 0x8f624f84430511) (w 0xcec2d984cd0929 0x13ec24186690296 0x11bc11e83bd07fa 0x2c0c306846d093e)))) (q (q (q (w 0x30c2b485670242 0xa6c22186330192 0x2b0a11ec6430a46 0x5b4160867907a6) (w 0x1efa144c79b037a 0x159456883fd0d3a 0x190c09181e908da 0xa2607b82888677)) (q (w 0xa2400680e50479 0x190c22186330676 0x30c2b3829b0a46 0xcdc160423d8192) (w 0x79441542898376 0xa6c321821f0906 0xcd40a543378192 0x127c19b81bb0582))) (q (q (w 0x39414d8b030c1a 0x52e29186431262 0x31e3c4844b018d 0xc3c10f89a70905) (w 0xa6c43788ef0677 0x190c49880e50192 0x2dec3ef43678a46 0x25641b5c7890fa2)) (q (w 0x32416a85650b7a 0xc3c11e814b0236 0xd9c29186431262 0x65c28a8c9c874f) (w 0x2941b68a2707e6 0x8c411d82b30152 0x111c1d38219066a 0x2403f80c51262))))) (q (q (q (q (w 0xd9c16a856504ce 0x2c06485230c86 0x52c07d811b018e 0x30c2b585670ada) (w 0x130c2888092814b 0x114c2448513097e 0x29416085350376 0x15a42b3829b018e)) (q (w 0x1fc07d8447047a 0x2c2b6814b0236 0x39400480c30ad6 0x29633289588127) (w 0x6ec160824711d5 0x8f43e8829b0432 0x1ebc2b587cf00d2 0x292063c0c30ada))) (q (q (w 0x199406384830aaa 0x32406185230c86 0x66418782c0814b 0x7142aa81fb0906) (w 0x324061829b0c86 0x52e2778174818f 0x86c1b88a05175d 0x52c0f480c7001a)) (q (w 0x1f3c03480a50fbe 0x15ac3e887af0f12 0x24c11e80c30ada 0x190c291829b0c66) (w 0x132422940a585ce 0x87c2f18759077a 0x197c33082890906 0xa6c31980c9014a)))) (q (q (q (w 0xaf2052c6430a46 0x18cc05288ef0676 0x32414d85230c86 0x31e2648684814b) (w 0x17844d382e706d5 0x190c241821f0b7a 0x52e11e80c90536 0x1f4c3cf8c49156d)) (q (w 0x5ec0c1844b02fa 0x1f3c0838069026a 0x15ac3e887af0f12 0x24c11e80c30ada) (w 0x2961db80a5088a 0x2920bac1bb1621 0x17944408c69023a 0xa6c32181e90aca))) (q (q (w 0xedc06480c30ace 0xdb40ba814b043a 0x2eac05242198a46 0x2960498219001a) (w 0x220416d82b50291 0x190c10e85e50cca 0x4c20a4c1e90536 0x2a43c482198896)) (q (w 0xadc29f83cd07aa 0x3ec01e8043134e 0x256419b821f15d2 0x340f485650292) (w 0x32c07b80ef01ea 0x159c14d8643014a 0xedc04980c90186 0x148c1b681750772))))))) (q (q (q (q (q (q (w 0x15942de836a814b 0x7a411e80c90a46 0x187c1de40a98c86 0x7a42b280a90bbe) (w 0x148c14d80a50192 0x4744ce40a98c86 0x2a614d80a905ce 0xb042d983310295)) (q (w 0x2eac0de816d0c0a 0x294054800d01ee 0x30c2b4829b0a46 0x1c1c1ad40938126) (w 0x31a052c29b11de 0x22043e48d511a2a 0x24c291864305c6 0x2a62d8865d03d2))) (q (q (w 0x31a061c5231aa1 0x8d425040c78cba 0x148c06180c71a2a 0x2a415085b10126) (w 0x2b6c24440a9877a 0x48c2b089550ad6 0x16c40548049023a 0xef40f485230c86)) (q (w 0x4d43bd87a08153 0x58c22582190efa 0x10b428b8a47157e 0x2b840df83d70436) (w 0x1d6425f853f1a2a 0x3ec08e81230912 0x255457d83bd0126 0x148c32185610ad6)))) (q (q (q (w 0x26c02640c383d2 0x12fc1eb842d0102 0x1a8c17e82d88103 0x204244844308da) (w 0x17842b0856b12aa 0x2b840f486430aca 0x2bec04985230a7e 0xaac4a187dc8103)) (q (w 0xb8a04dc28d0f72 0x132c04d86330d3e 0x190c2b283bd0892 0x137449d409b83d2) (w 0x1f443e9879f018f 0x28c0b180c98fba 0x20c037804d029a 0x11d423d809b07ae))) (q (q (w 0x2b840df821b0102 0x1d6429f81991a2a 0x15ac57d83bd0126 0x7a429186430ac2) (w 0x13600680a90186 0xb8c16d811d05f9 0x16d410f88810542 0x25542b285e1009a)) (q (w 0x24c291864315f6 0x13600683bd03d2 0x34ac0d98d59043d 0x1be321856d1576) (w 0x2440b1851707ad 0x5342da80f90052 0x222c150888108a6 0x1bc17e896305b2))))) (q (q (q (q (w 0x148c3218759097e 0x7a41de80490126 0xa6006804d08f2 0x1d642098aab1521) (w 0x24c01484890752 0x134024838b071e 0x11ec0644029801a 0x132c49b87b080df)) (q (w 0x6fc11785b500de 0x2a41de809315c2 0x114020838b071e 0x11ec3ac800d009a) (w 0x2b6461140418052 0x14f42da85531102 0x120423d80410a7e 0x7a429186430eb2))) (q (q (w 0x13402480a9077a 0x2d7a020c029001a 0x1042b6886d0366 0x3402680490052) (w 0x1061808ccc8053 0x3232026c0d51659 0x17ec3d7406f8c36 0x2112040c7d30fb2)) (q (w 0x912041c9bb15aa 0x64c55140918866 0x14342528b848137 0xb3a051cb830a16) (w 0x1c82054c2cd196a 0x25da061c64f0c22 0xf1459140c98a3a 0x25ca07cc533132e)))) (q (q (q (w 0x7a0a4c49b04a6 0x1ac411c401f8a86 0x23e004808e8297 0x1d3a0a6c0cf1a65) (w 0x190c2f541638786 0x5d60328bc682db 0x2720dec0690711 0x86605780a704b6)) (q (w 0x86e35d866314e5 0x189c46182570ab9 0x319c30e421d8c76 0x196c25989968473) (w 0x1d341da86511792 0x123433a423b8e06 0x296c0fc423d8ca6 0x17a41ef841e848b))) (q (q (w 0x25cc284896904a6 0xc0416642578936 0xf8c621425b8606 0xf7c1ee897284cf) (w 0x10740c28a8a8513 0x7e00f87aa830b 0xace12582530aa1 0xad61d185030741)) (q (w 0xa5405c830713f5 0x6a437786d30d92 0x1cac53880190456 0x136c5a641a98a3e) (w 0x1141344295821a 0x1162b381e7086e 0x2f8209fcba9027d 0x79e1bd84db1502)))))) (q (q (q (q (q (w 0x301a134c29b1121 0x13340a142b78e8a 0x16442d082be85ab 0x4c417f813685fb) (w 0xed44f4868685ff 0xc0660d84d909a6 0xc0e2ce8bdf17e1 0x142c42081530ed9)) (q (w 0x54e26d84a51abe 0xe8a183c4db0291 0x1da4389871511ea 0xe92198c5cf0ece) (w 0xb3219bc35f0abe 0xa1415c433b922e 0x9742328afa8573 0x19d212ec689058a))) (q (q (w 0x10632889970082 0x2db21b3c08b1255 0x1aba1b5c10709de 0xdb6314843b14c2) (w 0x105c1b8c4af1539 0x87c46186da8713 0xe9e20a83b48717 0x19c21e1c49119f5)) (q (w 0xf162558509078a 0x207408383630785 0x11821e1c4dd0306 0x165c26243cd820e) (w 0x102c26c850887a7 0xf5e14b80a887ab 0x28c2122c1c70489 0x13dc65c43dd868a)))) (q (q (q (w 0xfce1e388e087bf 0x9fa1fccc150e69 0x159c542427f8cae 0x1bc08c44138a46) (w 0x34c4f3891a80df 0x1a40c483f9125a 0xc3e187821e87f3 0x1ee220ec34b19cd)) (q (w 0x1524467442d905a 0x94409581fa888f 0xd1c07f8109104a 0x3fe0e688a31796) (w 0x98a084c31d07a1 0x92c67e41cd820a 0xd1e147883b059e 0x249c19284af1139))) (q (q (w 0xc41e1873687a3 0x20742868b8307b6 0x124409a84dd1536 0xcc40940318306) (w 0x11261498bd48787 0x113601f803d05b1 0x2fc4115c22b0561 0xf1412b44838646)) (q (w 0xc9c18f8153132e 0x54e25786511082 0x302212bc0330fdd 0x2cbc1d4431f81ae) (w 0xc9c12e82dc864f 0x148c17681e115f6 0x2ca43e8425d8ad2 0x15a448985bd08e6))))) (q (q (q (q (w 0xb4c3ef834d0fba 0x97446c42d38a46 0x241c2ee847d0f9e 0x1b0a12ec2d30f82) (w 0x34d2169c7ef05ee 0x1194193425d84ba 0xb6c16ec62f0eca 0xbb431b8cf10d36)) (q (w 0xc9e2ba8b4303c2 0x18dc16d82dd05b1 0xb762ba81e105da 0xbdc3fa8b930fc1) (w 0x3462169c6c305a6 0x332415d8451045e 0x11e413586c305a6 0x16f45a182ed04b2))) (q (q (w 0x18bc31387bf076e 0xb7413289670eca 0x15d412e847d064e 0xc2443242d388e6) (w 0x3044a9821f0386 0x81c106803d001a 0x2b740f082d30046 0x9944b387650c5e)) (q (w 0x97423e832705ba 0x1d2169c2ed0aea 0x834006828b004a 0x1e7409c813b023a) (w 0x18bc56e82d305d6 0x259c51384010eca 0xbb419382650f7e 0x11f416e857503c2)))) (q (q (q (w 0x94053828a80eb 0x4e409d8cf3041a 0x960f082eb0f3a 0xbdc053c4790d85) (w 0x4940608ae30fa2 0xb7412c85751686 0xfbc1fd802508fa 0xb7402484650722)) (q (w 0x18dc2ba82ed08fa 0x8407080a68183 0x384361402185da 0x70c0108519032e) (w 0x81c231800d12a6 0x18dc01280c10046 0xb745a181e105da 0xe441fd83ef076e))) (q (q (w 0x12423e857508ca 0x81c140807c8043 0x78417685750a0e 0x1f3c46287d28047) (w 0x8bc106804f0fb2 0xbb4006879d0046 0x11f41ba857503c2 0x255c0d882ea8047)) (q (w 0x845d686b90046 0x11ac02484650c4e 0x21f42ae8b87104e 0xbb40f0847d00ea) (w 0x1f042ba825d0c6e 0x8e17787888043 0x1d8a012c2750efd 0x1d6023895312b6))))))))) (q (q (q (q (q (q (q (q (w 0x244a03ec3571301 0x14b4325851d1662 0x105c05e87dd0b22 0x1f543e787d10342) (w 0xba43dc82ef0fb2 0x1f04011825d0f82 0x19ca053c0210f5e 0xc02060c2ad0c2a)) (q (w 0xe5442340e18db2 0x1ee2053c473014e 0xe456f411d802e 0xe8c49781ff0486) (w 0x4e60d0841700d2 0x11cc3f888d70fc9 0xc8c09c413b84ba 0x1f642a189d7063a))) (q (q (w 0xa9405e87dc8273 0x4ec09c87d1024e 0x11f42ee87cf08e6 0x3205ec0210f5e) (w 0x29e407a80e500ea 0x49405240758536 0x1d4004800701ee 0x11f431b806d0902)) (q (w 0x191c00b878c80db 0x5e3dc87af00da 0x1e243e783890f3d 0x1f423e8a1b0902) (w 0x5c50987dd0536 0x29c23980bd0f72 0x1f643e0802104ba 0x23a40b240179a6a)))) (q (q (q (w 0x1b66a987c08043 0x2a2203ac6ad0dd9 0x8e00b87c10046 0x2122036c06d0f5d) (w 0x241c011806d11ae 0x10da011cd350c8e 0x1f42036c5d5071a 0x1ebc69a8473098e)) (q (w 0x29e3e080171696 0x211a05ec3e5083d 0x8a053c5dd014e 0x5e053801713b6) (w 0xbe2011c29f0625 0xc945b540a789a6 0x1adc2e98ab4824b 0x15d420284170fb2))) (q (q (w 0x1f7c3bf84dd0a1a 0x1f3c3cb81830f9e 0x191c57f8017021a 0x4ee2ef8aa48273) (w 0x1b7a0cbcbdf0f25 0x45c0eb41b18646 0x2c0c3dc41c389ba 0x3be07787b883c3)) (q (w 0x8be286848d0655 0x2cf212ec8f70261 0x1eba132c189095e 0x5c086813500d2) (w 0x134c60242758bba 0x34d40c182748517 0x3d43dc42758bba 0x11cc13a87d085a7))))) (q (q (q (q (w 0x11cc58387d084eb 0x15d469a85dd002e 0x241a00bc7df04ea 0x9d400b86890272) (w 0x5e4238d350bba 0x4e609a80cf0e29 0x1c7a13ac1c515e1 0x4d409880570cf6)) (q (w 0x235216ec10d051e 0x32cc33942eb8e06 0xbcc3dc42ed8646 0xbce55987c085df) (w 0x1b3c5c6859b0e79 0x194c06880d9162e 0x19d444a86770c26 0xbde1478325162a))) (q (q (w 0xbdc33a83db1291 0x17143dc42f9864a 0x15ec0b4883a8603 0x30ca184c5090a1e) (w 0x206c494431394b2 0xd8c0838030864f 0x17c06b81328063 0xd8e0828174869b)) (q (w 0xc21c4c8610f71 0xbf43dc403189ba 0xe4638a890285fb 0x248a1d4c4d90dd1) (w 0x23cc3dc43b7895e 0xa7e14f87b887cb 0x82200c61b05d9 0x28942fa402181ea)))) (q (q (q (w 0xdec16540f58b8e 0x8ec20b83d28597 0x10441d2423b90d2 0x2ec22f43a587e6) (w 0x1b3c159880b0472 0x30ac52a839b073a 0x289465e80f5075e 0x1641f686510b8e)) (q (w 0x1cfc22440bb80c2 0x131438b83eb0ea6 0x30ac20884b10b7e 0xebc11d86cf07e6) (w 0x2ec5e48bf1132e 0x18402c83ed0ca2 0xf4c08a870080b3 0x139422d81490736))) (q (q (w 0x1660308059087a 0x1ee205dc24d04a9 0x6bc3dc40f5866a 0x8e615d87b8835f) (w 0x1ee211dc2bf0f71 0xaf43dc424d88ce 0xaee17487b884ab 0x1ee215ec2c10f71)) (q (w 0x3c43dc42bf8586 0x37e06f87b881e3 0x1ee2072c0e50f71 0x3dc3dc40ed81da) (w 0x6d60da87b881ef 0x1ee2160c2e50f71 0xa6c3dc42c385ce 0xa7614e87b88537)))))) (q (q (q (q (q (w 0x1ee2172c32f0f71 0x6ec3dc41b7836e 0x6fe15281be8377 0x1ee2173c3390f71) (w 0x23ac3dc42e991c6 0xcd647487b8865f 0x1ee217ac2f50f71 0x252c3dc433991de)) (q (w 0xebe45587b8873b 0x1ee21adc35b0f71 0x50c3dc43ed932a 0x9e01387b88287) (w 0x1ee2224c8710f71 0x11c3dc44519436 0x118e4b887b8808f 0x1ee219fc2a5067d))) (q (q (w 0x2c043dc4465916a 0x80610087b888cf 0x1ee2235cbaf0f71 0x25943dc44959756) (w 0x127e2ff87b88933 0x1ee2250cba70f71 0xeb43dc40e981d2 0x52e0a587b8875b)) (q (w 0x57a25fc97d0f71 0x17343dc415f854a 0x131643787b8854b 0x1ee2049c0930f71) (w 0xc443dc40a5814a 0x131e54287b88623 0x1ee2163c2c70f71 0x264c3dc426984d2)))) (q (q (q (w 0xb5616a87b88993 0x1ee2272cbdb0f71 0x104c3dc40238046 0x8601087b88827) (w 0x3282283c0650099 0x110421b451181ae 0x177c43e86270c5a 0x11061c684fb090e)) (q (w 0x142217bc4af05ed 0x12bc17b84d905f2 0x199414e863285ef 0x121e18c88b285f3) (w 0xb9614e82e50579 0x26a289c63d0e1d 0x2fc204dc4f30972 0x66c19181f9044e))) (q (q (w 0x1b3c5c1873c83f3 0x8ea113c0d70252 0x66c62f44b98c4a 0x14561e5859e89e7) (w 0xeec1dc84350431 0x1c0738089105e 0x181a003c18f0012 0x228a004c90104b2)) (q (w 0x17d4073c24f04a6 0xa7c12a43b984de 0x30740d085148777 0xeda21ac2131816) (w 0x4143e243b7864a 0x11dc3e94515820e 0x1f741ca80308a2f 0xcc28b847f0f12))))) (q (q (q (q (w 0x146631086fe8a2f 0x145e23885170fa1 0x1f7a294c0310f11 0x14d61a188811776) (w 0x145e23e85170fb5 0xbfe17f8a510531 0x17041c0892508b5 0x1244070445b89b2)) (q (w 0x14fe26d885c81c3 0x154626d85bf10b9 0x54a0a5c2bb0295 0xb1442c415389b6) (w 0x155635d8aa68aa7 0x28622abc1bb0579 0x1344218455989c6 0x13c41da455f9312))) (q (q (w 0x90c617456989d2 0xd441d4243944a 0x185458a456b9146 0x14c611685308aeb) (w 0x1c9a2bdc3451079 0xf9a2cbc73d0842 0xf9e14485c909d6 0x135a250c4a10f5d)) (q (w 0x31a226bc0a30f66 0x33b42b0446988d2 0x133c1f244eb8aba 0x83c3d74047808e) (w 0x6de0db87ae841f 0xf9606f829f0475 0x9521ddc0df0775 0xf5425d44cf8c56)))) (q (q (q (w 0x1eba25dc4af0cee 0x82c3d7407380e6 0x140c22c89188417 0xee439288cd0812) (w 0x6843a186c90362 0x10fc1478119033e 0xe820d8c31d087a 0x18400d83a50d06)) (q (w 0x94412280db0e0a 0x10f40f9831d0362 0x12b408c8613087e 0x45c57341b1851e) (w 0xdd40e28bd283e7 0x916086855b0aba 0xb4413ac37504e9 0x91428c834317ba))) (q (q (w 0xee631d85d3021a 0xd6a0a3c019028d 0xfcc538443f8586 0x124454c44598b36) (w 0x60c08384dd16fa 0x156e3228ac88a07 0x1f5a2b0c5870f5d 0x1aec1ef4587802e)) (q (w 0x1162eb804487bf 0x5b2050c0170141 0x924121416d802e 0x13ae31d84ea8487) (w 0xdb21e8c3d10f21 0x60c042436d8c46 0x263598008810b 0x1d0a1c0c38107cd))))))) (q (q (q (q (q (q (w 0x147c01743e7833e 0xce418784ce805f 0x16143d7430f8c56 0xa0614087ae899f) (w 0x1eba141c2830f5d 0x15fc3d741af835e 0x15f62be87ae8aff 0x1eba2b6c56d0f5d)) (q (w 0x15cc3d745818b02 0xa1e14387ae8ae7 0x1eba13ec27d0f5d 0x1ec3d7427b84f6) (w 0x1e603c87ae80f7 0x1eba03bc0770f5d 0x6d43d7407180e2 0xb0616087ae836b))) (q (q (w 0x1eba0ecc1d90f5d 0x7743d741db83b6 0x78e0f187ae83bb 0x1eba0d9c1b30f5d) (w 0x77c3d741b98372 0xbbe17787ae83bf 0x1eba103c2070f5d 0x8343d74205840a)) (q (w 0x82610487ae841b 0x7020f5c1ef03d5 0x7bc0df41c183de 0xbee0f782fa837f) (w 0x1fa2c2c1ef0b19 0x32c2d1407f83de 0xc8c2798bf083df 0x166e25289f08b1b)))) (q (q (q (w 0x30543d9881b0e7a 0x14f22cfc05d026a 0x3f438a45a1836e 0x18fc4e182da8b47) (w 0x7ae12f81ea8b63 0x12fe14d82c3097d 0x2edc60580351821 0x1a40d0892f089e)) (q (w 0x7ec04a875e8b6b 0x60c3d9409583fe 0x12ac0ffc0310a06 0x171e31a8b268b8b) (w 0x20c21e8c410edd 0x1736442837b02fe 0x2241438193136d 0xdec1a687f68113))) (q (q (w 0x4c15740398072 0x8222eac0d70266 0x8222ebc9330ae6 0x16a454645e38366) (w 0x17a62be86088bcb 0x17ae141827d043d 0xad203fc07f0431 0x10240ea42198e5e)) (q (w 0x1c5436c873d0e5e 0x2aa2fac05f00ae 0x233201dc0af0076 0x185c08686cb0a8e) (w 0x9dc2ca8bfe8157 0x1b4c3a887090966 0x51400640af87d6 0x5160f281e9043e))))) (q (q (q (q (w 0x16600080591a89 0x20dc2ea81150f9d 0xc540a48701020e 0x1e242778a190ca2) (w 0x9de01987dc83d3 0x18bc6b241e983d2 0x3ec16c82df0686 0xb6632189331ac2)) (q (w 0x452259c55309de 0xc5438086f700b2 0x108c3ee86510292 0x16622a84ef1432) (w 0x45400080611a89 0x16425945d58dee 0x1dd43e04059858a 0x1f5c3e781e900b2))) (q (q (w 0x7c401987ea80b3 0x16427785bf12e6 0x2f8c01a86ec80b3 0x2e643c081330526) (w 0x7a649780690342 0x15b429181b91229 0x3b40da82be8373 0x83c0f6820a81db)) (q (w 0x12ce141820e83db 0x1ffa2fdc3c10841 0x6dc23243b18762 0x24cc2b9820c88cb) (w 0x7400d82508bff 0x225418e83e68c03 0xc746ae460584a2 0xf4c5f685ee8c0f)))) (q (q (q (w 0x187e57e8c7e8c1b 0x188e499856d0da9 0x81a267c4cf0b8d 0x1c522e3c2db04b2) (w 0x260c2b84625910a 0x25a4349884512e6 0x14b22b8c6510a3e 0xc120d2c59d034a)) (q (w 0x1d64370430589b6 0x18a628b87ce8a5b 0xfc10f81af041d 0x13740f9403f83b6) (w 0x18de0d782068c5b 0x16c62ed81d90b61 0xbc407683bb0019 0x15f40db854081db))) (q (q (w 0xe8c20a85cc8777 0xdec0de8a2f0316 0x169c1dd418b8a3e 0x159c3b543bb8eb2) (w 0x1bec460821c8a83 0x5d43c145a78ba6 0x81a2e6c7e70f1e 0x16bc305403f807e)) (q (w 0x144454c442b8856 0x16be40b861b087a 0x14ea2edc1b30bc9 0x322d9c5b30366) (w 0x1ce039807980f2 0x37e08d80df0149 0x8122f2c1b50475 0x14ca305c1df00e2)))))) (q (q (q (q (q (w 0x48c134464b86ea 0xfd2091c2c103be 0x89461b465b8116 0xfc03c820e8cbf) (w 0x1bf407482e504fa 0x6dc17883e50afa 0x23404c83bc807f 0x1e6213803b015a)) (q (w 0x65a074c1c51345 0x147c2c885c30bda 0x65e1bd8b51092e 0x207a172c24f1721) (w 0x44e1bf811303a2 0x277c009801104a1 0x33c3b840118c02 0x44c45087b30d16))) (q (q (w 0x4e0088183039a 0x13820e8c5bd1841 0x6bc25943e58816 0xb5c12c82048817) (w 0x109e0c1879485af 0xa3c50e83dd0399 0xe2c318846887bb 0x34ac29185b31102)) (q (w 0x11a6499856d0daa 0xd5403985eb0bfd 0x154c5c38aed0236 0x174c2b98933104e) (w 0x4420b8ce480e7 0x9f40ee820c8237 0x9143e344b38ae6 0x322122c5230126)))) (q (q (q (w 0x5cc29986e30b7a 0x5ce140865a8193 0x1b3a029c37d00a5 0x1072001c6f70006) (w 0x8542488135019e 0x60c0e68aaf020a 0x9ac4ec4215851e 0x2b0a1bec5f10bde)) (q (w 0x17ac31b441d879e 0x24cc57683551102 0xd562b9829b0582 0x2ea270c1cf1a5d) (w 0x71c073826f0696 0xbe410f40bb851e 0x3c44dc82bc81cf 0x3d607a855681e3))) (q (q (w 0x278217cc68b09ad 0x17cc30644d78956 0xc243378c5c8aaf 0x1ccc4f488b1070a) (w 0x1c041f583e70362 0x2f2c4a286b508ba 0x2ec2bd80c7014e 0x12b408c811709ba)) (q (w 0x36c30240bb851e 0x7fa08cc28f0232 0x2cc1674085810a 0x12c0f541b1852e) (w 0x8b433841eb977e 0x15041de41ff8cea 0x8b62e986bb0436 0x246c3d9868b0871))))) (q (q (q (q (w 0x167a184c1830b36 0x1aba1c2c18300d2 0xc4c1a183dd03a2 0x197431e8105155e) (w 0x105c00887890fae 0x1f043e987cf0fb2 0x43c249401188ea 0x11d43e9801109a2)) (q (w 0xd4c2de8c248023 0x19ac1a182e10d5e 0x746268848d0cba 0x206c236864b0e79) (w 0x237428942e181f6 0x280a1eec3750736 0x7441a989fb0c1e 0x19ac08287b30262))) (q (q (w 0x74645e848d082e 0x1344218805700be 0x44221863d1142 0x105c32386c70f82) (w 0x1e243e987d90f9e 0x1f4c3c4818308ea 0x1dc006443988ea 0x4c3ee407180e2)) (q (w 0x1f643e087d70022 0x11d43c487cf0fa6 0x2e414b8c528023 0x4b44e387150362) (w 0x28a41cf82e10e7a 0x12bc3cf814306ba 0x4435487dd0d16 0x1234251843100be)))) (q (q (q (w 0x18f445088bd09a2 0x1f043eb84390886 0x1f4c3e787d9082e 0x1e240c184750f12) (w 0x4623884750fa6 0x2a4a009c79b12b9 0x4c3ea40778672 0xf2c1ba8a7108da)) (q (w 0x32c1a983c70a66 0x110c1f282e10262 0x1e243ec88bd0946 0x123402b805f08ea) (w 0x18f424988bd0862 0x1f643e784170886 0x11d43c487d70fa6 0x1e243e9866b0306))) (q (q (w 0x1da009c01108ea 0x32c067829b0582 0x17c38a82e10262 0xf942cd873d0862) (w 0x1f740c188bd0d16 0x11d43c480130d8e 0x44221863d0c8e 0x1f4c3ec87cf082e)) (q (w 0x4e23a87888023 0x134400981830925 0x4623887d30022 0x1a543a489090f6d) (w 0x15f410440778c7a 0xf740ca40b9836e 0x4d409b8431010e 0x1792043c4430c7a)))))))) (q (q (q (q (q (q (q (w 0x4b64ae829b0582 0x1c32008c46f0021 0xf9409a84d7019e 0xd340c182630b36) (w 0x1ecc34588a6832b 0x60c1a680cf0b36 0x98e0828113039a 0x22f4218805f05c1)) (q (w 0x18f40c181950b36 0x1f021a9c4170886 0x1e240088543042a 0x46a1e3c7d308ea) (w 0xf2e4fd88a30ad6 0x10e65cf8b1510d1 0x1b821e3c46f078d 0x22bc006835d01c6))) (q (q (w 0x25742368375071e 0x32419540e38886 0xf9425382e0871f 0x55c170c8bd1616) (w 0x18f4071879f11ee 0x38e23887cf0886 0x60c1f2838f1179 0x1b841b783bd0916)) (q (w 0x242c31e814f01e6 0x1e7c47b82e081e7 0x1f54071800f01e6 0x11c4221863d0f9e) (w 0xf1c23480131266 0xe82007c90b0022 0x3c3e940e38e2a 0xd4a007c7d90fba)))) (q (q (q (w 0x11c43e7818307ca 0x3ce3e987d90026 0x1f620abc22f0a1d 0x2c2c3718157082e) (w 0x1f4c3e787d50306 0x11b42b6851d01f6 0x177c1c684410aca 0x4c079800f07b2)) (q (w 0x24cc23884430c7a 0x3e23783c70022 0x4d4450805703a1 0x1f4c08281830922) (w 0x18f43e087cf0fb2 0x3ce009800f08e2 0x1cf437b83d70e29 0x41426b84310da2))) (q (q (w 0x18f40c183e50b36 0x1f4c3ee84170886 0x3cc3e087cf0fb2 0x4c00884710a86) (w 0x3407b812c81e7 0xb04091878504d2 0x11bc079412d9266 0x3e008800f025a)) (q (w 0x1f3c3eb82630fb9 0x3c03b80130f82 0x1c52008c4710fa6 0x11b421880fb1252) (w 0x1e22079c37507ba 0x150c3e08475042a 0x1f72008c0110fa6 0x746007812d80ee))))) (q (q (q (q (w 0x1f540d483991089 0xd2c0e285cf0172 0x1b3c3b389fb0362 0xa1c027873d0e26) (w 0x4d42cd868b0f66 0x60c0e6877f0922 0x1f3c0898363020a 0x1a2400987c10fae)) (q (w 0x744008800f0bce 0x2a205cc4710fa6 0x280c39e82970dee 0x1f3c36887b30d16) (w 0x414248859b039a 0x1b443da41138306 0x44c3e7860f019a 0x4140e6859b0922))) (q (q (w 0x1f0400981138306 0x11c403b87dd0a86 0x1f4c00780110172 0x2e615b84028023) (w 0x148c20981dd01cd 0x14742a540e7977e 0x84c2068c1c8353 0x73630c82ec8363)) (q (w 0x732061c0c30a96 0xdfc0e9854d185e 0x173c11088810186 0x1bdc162868905f2) (w 0x1ecc38987670e7a 0x3ca061c59b0d16 0x6a2079c4430c7a 0x2eb431981a98b7a)))) (q (q (q (w 0x73610f88c30542 0x6cc30481a90a75 0x10140e682830b52 0x30c12080f303aa) (w 0x166c39e87290362 0x179c221863d0f66 0x1a2c007857d0a4e 0x3cc04187d48187)) (q (w 0x3c2f386890186 0x1ecc38987670e7a 0x1f3c0c1859b0d16 0x11d40e887890fae) (w 0x20e23887d30022 0x1cf440d81390261 0x60c2cd81a70f66 0x1f4c3e787d5145e))) (q (q (w 0x157428e87dd0f12 0x15cc2388933177e 0x1dc31e80830ba6 0x3e0088475001e) (w 0x29411d81b512b9 0x48c160829b0892 0x11bc31e8011001e 0x105c0c186be801f)) (q (w 0x18f400987cf0023 0x1f4c3ec800f0886 0x3a03bc12d08e2 0x1dc00987cf070a) (w 0x1f6203bc7d308e2 0x110c31e87890022 0x1f3c096800f08ea 0xfc4043401188e2)))))) (q (q (q (q (q (w 0x1a40c183090002 0x1dc0088013001e 0x3e3e984710f9e 0x61a008c6d10171) (w 0x11bc0074077820a 0x20e08788a0801f 0x1f62043c6950fb9 0x1a5423a87d30106)) (q (w 0x13e41de84f509a2 0x20e3ee800f09f6 0x7da05cc93b0f3d 0x3c00984d10306) (w 0x33c08182268187 0x3ce0c18137026a 0x3cc02f83270e29 0x60c3d9859b0e7a))) (q (q (w 0x134400983bd077e 0x20c00784fb09f2 0x43e00784f50fa6 0x147c24886f10e81) (w 0x44c082873d0286 0x128c3e0879f0faa 0x21ec3d9859b0a16 0x20c1ca83bf09a2)) (q (w 0xef408780c30776 0x60c00784fb09f2 0x3dc00640838026 0x9342d88121061e) (w 0x149415286a10d32 0x20c160812306aa 0x110c31e80c30776 0x3c27d84f9077a)))) (q (q (q (w 0x3c27a87d3021e 0x13e404383bc8107 0xc24061800f09f6 0x21e041801300ba) (w 0x32c251852d0239 0x60c496850b010e 0x13ec26884550026 0x1f4c041800f09f2)) (q (w 0x11c43e7800f09ea 0xa342ad88f8801f 0x25a40ad8868810f 0xab467f82ae8187) (w 0x1cb41b284de820b 0x22643b0819f081a 0x307418e84351816 0x12ac32882130522))) (q (q (w 0x19ec398410f894a 0x16942f44113870e 0x4e62b6853a825b 0xc7a0a1c57f0c99) (w 0xd920adc37906fe 0x11cc3ed4187803a 0x69e1ff8d4e833f 0x1c020d4c00b105d)) (q (w 0x7f20d9c31d0646 0x90c0fe41cd947a 0x230c5d641d18392 0x16fc074858883a7) (w 0x61c07140e986f6 0x1ca4493868d0526 0x2ba0fbc4b10e7a 0x5d42f785f70492))))) (q (q (q (q (w 0x4e62918138815f 0x148c499856d0ab9 0x84e2a982d882eb 0x50627381411955) (w 0x22c490803b0139 0x57c19f82310077 0x2d43d0409d82ca 0x2d63d487a70f5a)) (q (w 0x57e3ff8bf30f8d 0x166210ac1510fd1 0xdec32e86b10c6a 0x67e0cf87d08443) (w 0x40454b86cf027d 0x1f6a080c1770216 0x1a42e8413f88f2 0x8be42b878882ef))) (q (q (w 0x19da121c5dd0fb5 0x2b9a126c9dd0552 0x1f7c26d853f088e 0x9a61bd881c84c7) (w 0x67c00b87d30fae 0x1f6c423819f8fb6 0x2422141c7db08f2 0x18d45b986a90bb2)) (q (w 0x2a5c10c428d8d2a 0xa5e127854e8433 0xa962aa85d91949 0xade54786211085) (w 0xa0e3ed82830bb9 0x5fa108c5010421 0xa0a170c4d309b2 0x16b43ec42ed84ee)))) (q (q (q (w 0x15c1d142f98fbe 0x1ef218fc37f061f 0x2a844fe813701fa 0x1f4a193c0d50312) (w 0x228217cc78905f2 0xcaa19fc4170d9a 0x305406a848d07c6 0x1a449688a1117a)) (q (w 0x101c13f432b918e 0x1354285850d096a 0xa644f387510ede 0x24b448d86d1182a) (w 0xa3c28883f900d2 0x44e01b811284ff 0x44a1a9c3851025 0xd7446f86eb07b6))) (q (q (w 0x3543d284cd0dc2 0x1a449681350196 0x44e14182570066 0xd56141800f0845) (w 0xc4c08d8039061d 0x309c08680cf059e 0x1f2c3fc828f0796 0xa0c20b800f06aa)) (q (w 0x4dc02f81008237 0x2022080c0d51542 0x14cc06483750c46 0x22f41d4810102ae) (w 0x1fe42138933082e 0x46c31f8355101e 0x32614182f9001e 0x46e141800f0fa1))))))) (q (q (q (q (w 0x32606482f9010a 0x1fd434583a90a05 0xa0c40982f9001e 0x3243fa80330306) (w 0x32614182f9001e 0xbe41958355084d 0xb3e06483850192 0xb3c3fa803306a5)) (q (w 0xa0c17c800f0192 0x40429981568193 0x22f420b837b08b6 0x60c06482f90236) (w 0x4041e187f48203 0x40614182f9001e 0xed439e83910db1 0x1a2c0ca83e501fa))) (q (q (w 0x105c18f88bd094a 0xcc207ec7f50306 0x9a407e411b89b2 0x32417c800f0202) (w 0xe436e40c98506 0x2ecc06788cd0496 0x1f4a01ccc27021a 0x102446440c98192)) (q (w 0xc5430f40fd86ee 0x17f44c18a75087a 0x4345d980ab0d96 0x12a40fb410186f6) (w 0x3243c441578756 0x65625285f88193 0x14e20fbc46f0191 0x148c2b6817519c6)))) (q (q (w 0x7dc3e8424b8c86 0x4c42d1870083ef 0x1f42134c607026e 0x76416d42cf88de) (w 0x1fe0d4807e83b3 0xa0c1ca80590fbd 0x27341d0405983ee 0xe940d4c2eb0e7a)) (w 0x5f3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,119989651124386389173518340),(2,220453289377796),(3,4868332968512300235693847414374533),(4,631425893670518148126872502461),(7,17114521721),(8,14942191492716252340249),(9,1761304),(10,59380405968901),(11,2040039),(15,5755942663878540451868),(16,8117351106738832638004),(17,103365100068916),(18,648580471500079129),(19,564567156582745544206926979124),(20,5172608729973948614067075218030724),(22,391858250309730311),(23,463926289104052231),(24,563003285574320153),(25,16979533911),(28,252566064844266556144813875225),(29,515045322516465983159952187537),(31,8892362054164602585128),(32,38388006873148707509223452),(34,72846304058972241673969799),(35,75263528333258758529654836),(37,1148550411634647175),(38,238706724847099912),(41,508954591547760647),(42,1253496),(44,9372026936925488750645),(46,238713322386694149),(49,22541666271249),(53,255041945181172799619350069264),(54,8892375605649576943782),(55,391853303446970375),(56,80274080735272),(57,9408924972107942797352),(58,138847336004556071919163742092154506379268),(59,30238516125704),(60,557138910629564697202163515527),(61,84122371432488),(62,9408879910273146044591),(63,20098078577675715919213466027247859769196223168553),(64,9408879931159101571112),(65,1148536110600233000),(66,68725987008537),(67,64986515060297305875529779),(68,72846082373759442292351016),(71,8301958159064376705157),(72,77380144799411771899355281),(73,127008962437172),(74,309518863470797812551794163720),(75,22542538678277),(77,9408924968811823866001),(78,41875144512382975290056788656792895541),(80,77078319285472674971369662),(81,309514329740787404001386004512),(82,9076626847211917049908),(83,53332421566486),(84,88859811125191751070040070),(85,3800475183379724541977),(87,93546427848862360870547998787318889313287543787298838),(90,628946083992553136999522557980),(91,16980574295),(92,85770296369246),(93,309519165554809375706327621656),(94,33854018585800178959499308),(95,7674566190327676338225),(96,563009331076177940),(97,314467903286734919235539517484),(99,68725987008541),(100,1080987066072375349),(109,1033125766064871882756),(110,69826370846779),(111,9076626847212118368308),(112,2535581004224998302188050009178118),(113,14647043595785652609042),(114,10000425012),(115,631423777865821340842898915368),(116,455617247499303317252587839561),(118,846760851578191912),(119,10268876852),(120,66497856856305024539598900),(121,29319919518907465856131080),(122,8449410521610939695156),(123,10000310324),(124,572025877320769606),(126,4169356017261548478489),(127,4685936895723972141081),(128,309519165776170314486581207065),(130,37479024936525062947962900),(132,68725651234869),(135,2576175538527085525344843718893609),(136,1787976884513071108),(137,5132004257692622971448918179840025),(138,1787980734951661572),(140,20770952139964252495235710563985276932),(141,1405099412452815908831455296798273523318726674),(142,8412152194057900466201),(145,968374534258720808),(146,563009333559205917),(150,76473450493251442659688488),(151,2951807851951936446485),(156,1062976521021718568),(157,9445881510652964102334),(159,1843320),(160,4612100399626724196381),(161,9445854497301805334568),(162,69822218365786768201179268),(163,1365185175439756402694),(164,69827377741871),(165,1148557009911996468),(166,29139474259987),(168,55617339782623201728381015),(169,4686035998007800266781),(171,309515235844856311212100788249),(173,255042851727963566798520131605),(174,3800421132488084480022),(175,4665508860988294822290912568746009),(177,4575211414528773963804),(182,594283158466672309414565298359),(183,69827377872919),(184,328785314732777492),(185,62568294459168825069862952),(186,9076870067985376010280),(187,391853302507315220),(188,55531578957860),(191,2555860939762476901350322098241609),(194,62128917241873),(195,1459221259950268453),(197,2555893128923655251886275522117657),(200,8892393620597372223599),(202,4612194978517702336585),(203,309519165776233372579153813562),(207,123153355972633),(209,232759023551496071958751133700),(210,563005485335617581),(211,8228180198765087563912),(212,2028463815869253021851595273469956),(214,88255274414892394825711620),(215,95118829191208),(216,309518863434048459936100737077),(217,1783494176009527342),(218,90718635196456),(219,125905154768936),(220,127008962027560),(221,125905692565556),(222,31133455808768451700531209),(223,774709854475821097),(224,1026915284114505769),(225,34155881083313161025019908),(230,277316099921608229407858753544),(232,572013780679335944),(233,9408911456361258533036),(234,11953940563712092479558),(235,34155881069802362142638084),(236,74355948497810652570968104),(237,96218475716648),(238,127005338427432),(239,100616522227752),(240,84672462872628),(241,127004801294376),(243,55617339782617703767531593),(244,250085952824341857444951171092),(245,77077913371533558714646569),(246,574473698252265853157117050920),(247,4462345539458107365284267191083012),(248,4685981958111276752969),(249,51682885427238),(250,10469777441),(251,1080947479224590389),(252,4686035973815725793318),(255,68727664771117),(256,140754468184116),(257,900803498021822473),(258,6789194543930004275240),(259,8560118009300832780328),(260,8560081975006121230376),(261,8560118003803140194344),(262,8560118009300832550952),(263,8560118009300698333224),(264,247617327813501966341328412742),(265,69822218280196380820168744),(266,4868273536509454836475003524538440),(267,4575067281746162974748),(268,247614304687192573645324091396),(269,1148550411634614491),(270,77078282337941882249027756),(272,631425893780577032796484591641),(273,29140346839060),(275,16118796218247631296296920847959080966),(277,490925348289355796),(278,9408924972111030395086),(279,589848),(284,846777896962129972),(285,828760198978109492),(286,68725852823612),(287,77380660758732454326886425),(289,983064),(290,40878588658345834333469803795362250777),(291,47830702170120),(293,69823915574336733676437544),(294,4612172462718655569941),(296,30240126828564),(298,846777896961998900),(299,1139533865389334624),(300,12819341489),(301,33539064520726),(302,702614869861646356),(304,9445818463007429484711),(305,76770590011705133063413782),(306,4686035998007800078361),(307,69827377619015),(308,309507074673115097294694457364),(314,9408924972660919164967),(315,8322490455),(317,97318524297256),(318,132503030849576),(319,172884047701653850331570212659582558535705),(320,97318390079528),(321,120),(323,132503030603816),(324,69827377635407),(325,563003285842878544),(326,9445881522749202899166),(330,38387195238940656766623769),(331,499956190064197679),(332,1842001386330562566),(333,12282388532),(334,12550823988),(335,12013690932),(338,633902378027490735708811419831),(345,56629546967087),(346,11953940559863398596612),(347,77380587629366378151846072),(348,132503634845841),(349,136901614297140),(350,846774597487591476),(351,846777896022474804),(352,101717106917416),(353,101717107744820),(355,1031425481684066356),(356,4058747614811174461495),(357,4685936913317500477465),(359,1843286),(361,10537312308),(362,1139528916379344948),(363,472950223541218124266982146088),(364,69822255308792517060386856),(366,252566064844266556144813867033),(368,2555860939762476932879918140325961),(370,33549831559837081724575750),(371,139100905775156),(372,846777897297674292),(373,3689754181594427990020),(374,1015895),(375,136901613223976),(376,101715093651496),(377,100064081387545),(378,1153058409375260724),(379,37782510923150869070675997),(380,170161456479564852123285946853458811355140),(381,1116994424628510761),(382,455615737116792050061920739380),(383,15089828494601804316697),(384,945863682880675892),(385,572025878931587117),(386,4685936918815997894663),(387,572025878663061551),(388,4612122907726168924164),(389,8486403041664314974233),(392,8560320698770512724020),(394,563017031214342189),(400,1819487788119474205),(403,314466089307646633787965808665),(406,4575067281746364317724),(407,103915526193180),(408,20937612838337926415639070233078210578),(409,3800421132488487018521),(410,103915527053364),(411,563005483926495240),(412,828760199582089268),(413,391851654649405462),(414,85767745642504),(415,4990005140187978568627219251593241),(419,255033179546553311831286497284),(422,328791911534084101),(423,69825498374169),(428,391853302507347993),(429,76775866172376164510892084),(435,72845455256526777952116878),(437,69825632854041),(438,9408911450314413629510),(440,563003285104205849),(441,17531453724441157293981700),(446,48362382970945264964976748),(448,572025879065714767),(449,309519165776233372579153764377),(452,101708315557912),(453,77077544414123640489361580),(457,3800421132487614603289),(459,9408884439712303341743),(462,76169374120717993496444980),(466,4612235519709502054408),(467,15053007084392475664460),(470,139100570230836),(471,139100905914420),(472,72544035688027798838632521),(473,65799321285695410100350830511153790980),(474,224306412503116),(475,563003283292266516),(476,631422266376505425373113540633),(482,563017030140936269),(486,51682885550105),(488,4686035998008269840409),(489,563012081197359145),(490,508960090381541455),(495,9408924968811891384480),(496,37782953708079925550268453),(498,62128917176352),(499,215419098289421144135301373970),(501,224854020571180),(502,1022418281489924148),(504,184665178854596613),(505,68727664648261),(506,7637744768020833730696),(512,563017029201076269),(517,72846340749789057327202344),(521,1085494519158644788),(522,56630687965263),(526,1135039063399112893),(527,33854018585804027250196524),(528,33853465129440271045066768),(529,16980295801),(533,77380144857960215316136109),(534,9408969982263881269300),(535,72845344589573134576918664),(539,1071984270166769830),(540,20771134768314045003499956126406262812),(543,76775866167856072209104948),(548,10000318516),(549,9663946777),(550,855785096552194183),(551,3726571094802340061209),(552,828760199649271860),(555,132506252427473),(556,563017030543646797),(557,508963389251969103),(561,828760198978150452),(562,8449437548705657290792),(563,1121496923536334900),(565,990907379896852532),(577,572025875709927444),(578,69827176570927),(579,851249056633888804),(584,17593863946245),(586,1031424930250530868),(587,508963389520404559),(588,55616048501530842670792756),(589,69827377741886),(591,77077913330979720786182196),(592,1031427681042202664),(598,562979093835259945),(601,8892371076208741384232),(603,15101305038),(604,1112490274037334068),(605,37783101264014816705888285),(606,14832746653),(607,103366375186484),(608,633902378359595112352035946518),(610,103366442246196),(611,8892375604550803234868),(612,1130504672546816052),(615,1148554810351878184),(619,563012082338471968),(624,463910897015136263),(626,100616321048628),(629,631419546256495281921452195974),(633,490921499461754888),(643,328791911802544145),(650,117659958190103),(651,201),(652,1148548762098712766),(653,1139543212379906212),(656,51133398310982),(660,684615869347323976),(661,572025879736918045),(664,55529901105197),(665,51132458672198),(666,7896066751693373546593),(674,4501505510174121058354),(680,4685981958111478079510),(682,1148550411231813822),(683,20937876514619975096159613612529623048),(684,8523620411),(687,40878122108415084103726418137956098056),(688,132506789158952),(689,454893802491289620),(692,224308895670348),(694,128108608659496),(695,1148557009375502524),(696,314474552710833739215743172652),(697,132506789404712),(698,563017579560869933),(699,4612194978516493926429),(701,47832715681845),(702,132506789388328),(703,136904835899432),(704,128108474212392),(705,139104932995124),(706,9150666052578913615913),(707,2039910),(709,69825498578969),(710,4686035973815725793288),(713,68726725288027),(715,2271877492634384599543997157392400),(717,68725987041312),(720,8560320698773867495464),(723,633902378396466153429483135184),(727,2089320948200522316165638569402393),(730,2535551286409246197309061845893124),(731,563012082606710829),(733,633901471333153050184327233708),(738,563003285977096217),(739,4990047223805073543605530114949160),(742,8486403077404416065558),(746,982955222269371850474635305001),(747,72846303851798961427906600),(749,1085494519158644776),(750,2039832),(753,70126146939162904421793832),(757,132503634845736),(758,563009333156831302),(762,2292159900424131009190636885786633),(765,33853465129440271045009424),(766,67625804152854),(768,37936842579973),(771,68723436593172),(773,55617340003327623834951720),(775,436891499951816733),(785,1040457421293019176),(786,14647178713120658104329),(788,72),(790,53332152868902),(813,62568405198181712555810952),(815,62127776178221),(822,563009333827764284),(829,1769943792292634630),(830,628928550730809070446285496345),(831,4612140932571314167849),(832,9408979020804318355639),(837,563003284903239712),(839,3578997142212260896793),(850,9445881521099398504670),(851,563000534513254429),(853,1153061708313116862),(858,51682885427219),(868,213856219611140),(869,391858252256043033),(871,218254266122244),(872,328793011515498503),(875,222652312633348),(880,120960709066900),(882,563012082002665501),(883,56630687752199),(888,3252517),(896,217707194990636),(898,222105241501740),(899,9408668240540568223894),(904,3350833),(906,1787969185918369801),(908,77077913371533560258347208),(910,1819484489450373164),(913,4989943235330579381096770515427401),(917,56631627382820),(918,3318085),(924,222657145061452),(925,1801492083522560018),(926,217709342736460),(927,224307217989731),(930,1823973793681547270),(931,69825498677273),(933,100615582834820),(938,454900949786730537),(939,18135842856281025699545094),(941,33853944789819433645621292),(953,2576106208443833637324310746021892),(955,9445881521099398504638),(960,454903698095767557),(963,10537312390),(965,38388006895683750760710169),(972,571987392802971689),(985,53331616145440),(989,631424986976031819071848169606),(993,136901412061238),(1035,463922444504809545),(1036,69827377684535),(1038,53332152991769),(1040,463922444504735766),(1041,69827377766455),(1049,67624126308374),(1054,47832917008437),(1059,2039880),(1063,33854018585810625662386222),(1066,128099816112168),(1067,1253448),(1069,101708449775640),(1076,3320765255823988736044),(1082,463893304023654407),(1085,563003286043729945),(1088,140200551833772),(1089,1148557009912398008),(1090,463918595274121235),(1092,69825498669118),(1097,563017030140600349),(1098,32989040254996),(1100,454896551270432809),(1101,1044961022799585444),(1103,572010484829143110),(1104,508960090515644448),(1108,2140029502323630850052),(1113,563012082606768164),(1115,222855504012178968679329153063),(1117,90713266470932),(1118,508960090381426720),(1121,140204578291884),(1122,508960089106333704),(1123,4169401049959085973529),(1124,360328107062009881),(1125,38387195238940657974698009),(1128,594266229667752448791673356313),(1131,436896997510029337),(1135,328801260268757017),(1139,427876601364160520),(1147,85768416796697),(1149,70126220757660545743331415),(1155,2039894),(1157,16980353230),(1159,14161068164),(1160,391851654179504153),(1165,328785314934104086),(1166,7674552683927042113669),(1167,454892702174330888),(1169,563000534983155732),(1171,562979093835128857),(1174,328785314934104084),(1175,3726571094801937383449),(1176,1126035161940942995),(1177,127005875298344),(1178,127004800630824),(1182,563017031214735452),(1185,85770296074293),(1187,53332152991799),(1190,495452589698629654),(1191,508946894765105169),(1195,117657945956485),(1204,38387490413869084560539692),(1205,463922444504735782),(1209,69827377872990),(1210,563017031214735420),(1212,105011884302430),(1215,508946894630887441),(1216,8523251547150365376687),(1220,436900845800595473),(1222,8855401035659521876039),(1224,572025879736934494),(1227,69827377856604),(1228,8892371100950437871782),(1229,436889300593090577),(1231,463918595878494230),(1232,1080963973643952151),(1241,508966136420106257),(1246,463926292795432998),(1250,69827377872958),(1256,824242854582960260),(1259,4612194980714644938793),(1262,563009333827960868),(1263,508960089106317320),(1265,31131979875570177766735876),(1281,1918587496001439842308),(1284,1761352),(1291,454896551404675113),(1292,8523595835),(1295,563012082607079492),(1296,572025879736918076),(1297,68725651234845),(1302,463924644064911433),(1303,563005485335814217),(1308,851249056298344516),(1310,4132331908230449299472),(1311,486444287844851717),(1313,33853243727977340482420752),(1314,68725651431484),(1329,56631425687559),(1330,59380540940324),(1332,463922444773285961),(1333,14610226678178284904519),(1338,508963389319012425),(1341,9335178527112722612397),(1342,120960977502356),(1343,53332488675408),(1345,455617247499303311754627047497),(1347,572025879736918108),(1350,1085497268072390820),(1355,1842020078028251140),(1356,232759931426677612220204130308),(1366,1062977070777835684),(1369,69822679785497),(1372,9445746397715199426717),(1375,1843224),(1379,9150634525732254580777),(1382,91816133935174),(1385,1148557009375502556),(1387,4501446951832146714645),(1388,1130507972356915350),(1395,423386197419933718),(1397,16949563708181030193928527322701692967),(1398,8523251547150365376678),(1404,118478530806414892184436742),(1406,4612235519709502054470),(1410,423386197889835030),(1414,563017029805056045),(1415,53332622778385),(1417,950363987329343654),(1418,563000534513369133),(1426,3320801288470640820242),(1428,572025879535558743),(1436,423386197419933721),(1440,1085497268072390852),(1447,495452590436966473),(1449,66496380738436621734060102),(1450,423386197420032007),(1457,463918595744276548),(1458,563003284634443793),(1464,8523538487),(1466,62127776063527),(1469,69826371051545),(1470,6107619353),(1471,70126220505415531538866201),(1472,124809335308436),(1473,53332622811168),(1476,314470623664994976676645617668),(1482,136905774579814),(1487,3542193746400837730332),(1488,572024230469533775),(1496,9076870067985173766183),(1497,391847256133115929),(1498,69824827506713),(1499,454892702644117512),(1502,963883583378350217),(1503,1148550411634647206),(1504,3210062261837581459476),(1509,463901001746030614),(1512,4827785482278566801817606686490711),(1522,3800452665382795665449),(1523,463922444504735799),(1525,328789163828871193),(1526,38085258954455229361668140),(1528,69827377856572),(1533,495452590168531017),(1534,119989614280447733327347718),(1541,68723436593188),(1542,83019436843090),(1543,572024229798355023),(1545,572013783632502857),(1550,68726724976693),(1555,30830818381368988665061396),(1564,508960090515800137),(1568,123616465476733266517180420),(1570,2515254027570674695224633979879428),(1574,76473265944723366846775390),(1575,9261310487124506099878),(1585,69825297096763),(1586,1148550411634647238),(1588,9408695262138332397718),(1599,27203708975712865108738092),(1602,14905478150204336472081),(1611,47832312815641),(1612,47830702170132),(1631,418877101442629640),(1634,141303419248764),(1643,391843406298685460),(1655,1112516666678870180),(1660,17115798362061032546993464388738154519),(1664,436889300727111688),(1670,79171347529801),(1684,55616380669045303128760456),(1685,9408884439714383716527),(1687,328789163828887559),(1688,3579091728801565245449),(1690,2039904),(1699,1843272),(1700,786504),(1701,8117414157133615865989),(1702,127008962584740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742937 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a01cc03905b9 0xcdc5cf83770812 0x10442ca855685bb 0x1a417c81a90caa) (w 0x12340eb430f81fa 0xc744ee88690627 0xbe218fc5b5066e 0x17f42768617037a)) (q (w 0xdec08383cd133e 0x9342f68b9e837b 0x147c2c88497145e 0x9dc0fb42f986f6) (w 0x4e43ea432b8506 0x25d4339858f0fae 0xab415886150332 0xd7412543379286))) (q (q (w 0x1dfc3ea841b12fe 0xddc1388bec8497 0x106c4a789b30bde 0x92c2c885b70efe) (w 0x309c30387d70f82 0xe2c14085e284e3 0x2ef40058029088a 0x188c2758d2b0bbe)) (q (w 0x148c0dc856d02ea 0x31a2005c9330c76 0x340b082a3018a 0x22c1be40298f0e) (w 0xa842de85e1043e 0x18ec56c82e30d5e 0x17c420280be818b 0x14640b640bf8bde)))) (q (q (q (w 0x12402180bf0b7a 0xa66a58029018a 0x10145f682490bed 0x22c0b9803b06fa) (w 0xa444083570502 0x75c02784d109da 0x30418c81070266 0x1f542c885b70f02)) (q (w 0x1f5c3e089330016 0xcdc26182710326 0x3241ca8607184e 0x16434481f708aa) (w 0x32144d940298656 0x16442db86d7183a 0x1f5c3bf824b00a6 0x1f0201dc0390f82))) (q (q (w 0x104405740398072 0x75c38a84ed0e7a 0x9345be810705ba 0x1f542c885b7183a) (w 0x33c06a80d709fe 0x1f5c1ca84550016 0x35c067803b0072 0x7dc02c80c90052)) (q (w 0x23c03f400b8656 0x2a5c39f4029811a 0x10f411e845d0c3a 0xaa4153830f0ca6) (w 0x35c0348beb176e 0x2df41874039819e 0xee0bb80cf01ae 0x275c0d08591063d))))) (q (q (q (q (w 0xe4139826f0076 0x3f40bb80d7019e 0x164344800b00d2 0x2e7a005c32b03ee) (w 0x2bf45cf403994ea 0x17f411e8a450b82 0xdec410899f129a 0x10e09582188077)) (q (w 0x18642c88a7502ad 0xdec06a89270182 0xe2024c9430f3e 0x248c30c85210a66) (w 0x6f201cc37b055a 0x2df4083834d032e 0x40444286070072 0x10e201cc14f09fe))) (q (q (w 0x17042e18afd063a 0x17f401d861b087a 0xee1bd899f129a 0xe406b82f90085) (w 0x53c1bd84ff0076 0xcac0fb80c90092 0x126a005c7d90016 0x4cc01cc16702d2)) (q (w 0xacc4e2403b826e 0x3e4241896910d2 0x181c1bd83811826 0x42458a85708093) (w 0x31045cf81a90c36 0xed406b80d50c4a 0x304c07c80490e7a 0x14e442837b0702)))) (q (q (q (w 0x157a005c00b0f11 0x110c320818d0832 0x16603287d30fa2 0x1fe40880830fe5) (w 0x1f44041c00f0fbd 0xbcc057c283011f 0x175c04388ba817f 0x4dc098804f01f6)) (q (w 0x16ac0c840c59266 0x122c32b83bd0d22 0xa1c06280d502c6 0x138c3a3877f080a) (w 0x1640c1858b0f66 0x15cc499806d0fa6 0x2fc00587dd0fae 0x1663e8846f0fa2))) (q (q (w 0x1fea036c0830505 0x15cc03687f90d02 0x2fc02c828300fe 0x16614182770016) (w 0x237c0e283751331 0x2d040cc835d03f6 0x1b603485a50a36 0x2edc094825b0659)) (q (w 0x9fc3ea8563142e 0x1e6434780690bce 0x894454407f8f82 0x53406b812904b6) (w 0x113c50b8bb70396 0x1f1c49781a10ac6 0x2c03f81130ffa 0x1d203fc05900d2)))))) (q (q (q (q (q (w 0x534497806900ba 0x1f5402ec1830342 0x1f4c162800b00da 0x164005806d00fe) (w 0xdd462740758fae 0x237c0e2823514f6 0xd740fd81bf099a 0x159c5a081990056)) (q (w 0x1a429185a50a36 0x1fc4559805c80ff 0x95c34787a300fe 0x164005828300ea) (w 0x20c3ee82cf0fae 0x2e2202cc7d10506 0x9dc02c405d869a 0x94c42740598506))) (q (q (w 0x25cc24d84a50512 0x138c3a3858b078a 0x2c941f040758ca2 0xc8c2ce8bf080ff) (w 0x1f4c2f380748107 0x42205fc0590016 0xb3c05f40c5821e 0x41c277805c817f)) (q (w 0x24d42b988fa80bb 0x32616287d70fa6 0x2c2f3805d017d 0x2fe141808f00bb) (w 0x3563f7800f100d 0x13740c18d310269 0x2a62080c107103a 0x11841de8377077e)))) (q (q (q (w 0x86c04084d109ee 0x1f7c08087d30fae 0x179c5be8107069a 0x20605f805d0016) (w 0x4541e683bf14d5 0x2441ef84d1077a 0x173435d84c30136 0xe5440887ff0f4e)) (q (w 0x272048c10716fa 0x10cc1ef83bd011a 0x5ec3cf844b0986 0x2443ef87d30436) (w 0x4d4099817b0196 0x325c0838101069a 0x17402c866b0016 0x16605f808100d2))) (q (q (w 0x138c5c187b3064d 0x2b34043405d8306 0x41407d839b0c32 0x1caa040c131026e) (w 0x4b43ea851f15ae 0x20406586e106ba 0x123c34883510b7a 0x1740b186571112)) (q (w 0x1f743e0877f050e 0x262425184050fa2 0x138c3a3858b0f66 0x164559800b0306) (w 0xa0c04782cf0fa6 0x166c34580c280bb 0x1944607818309c6 0x1a2c1f9812e8103))))) (q (q (q (q (w 0x1fc0d84087881e 0x302c60e8109094a 0xbac071407f8522 0x2c34252815b0e7a) (w 0x33c06b8c0f0106 0x1fc0408651010e 0x194404380cf181e 0x172c1a889c480ff)) (q (w 0x120c30380808107 0xef424585708103 0x6ac04c851f145e 0x53421780ad001a) (w 0xa1c21980890162 0x112c37887150f3e 0x13c02f817b02fa 0x20c01d82690e02))) (q (q (w 0x181c24180810fa6 0x20e23787d28103 0x179c3e8808100fe 0x23c02e80590016) (w 0xbc15a405d8506 0x1cb436b871506fe 0xdfc15a402f8e02 0x1c1203fc72d0dae)) (q (w 0xcc402402f805e 0xa0c02482768103 0x20842e482268093 0x221426d830517f6) (w 0x14c17640879826 0x1f72024c049010e 0x22614180878846 0x1b2439680570569)))) (q (q (q (w 0xb92046c6ef0de6 0x2d3c2a7899f006a 0x6ac15786190c36 0x8a41a3403586f6) (w 0x4341288895069a 0x153a048c607110a 0xc8c30c8b4f05ca 0xe8400e82b1055e)) (q (w 0x181c1bd800100be 0xc8c11580c08003 0x62c000808d006a 0x22141bd86070122) (w 0x602485e705da 0xacc21e8a2d0661 0x2ac3658821129a 0x22141bd810d1766))) (q (q (w 0xfa414b8330803b 0x267c4a68617087a 0xd6442837b1042 0x42c021867b15f1) (w 0x406b801d006a 0x1741bd85e70092 0x2faa000c0590016 0x318a00ec19b0446)) (q (w 0x5c4021c21702d2 0xdfc3ab8133125a 0x12603481d1003a 0x1d5c156861914c5) (w 0x1cb40c38bea80bb 0x141c18d8321147a 0x1a4099801d00ba 0x10c46f88c90782))))))) (q (q (q (q (q (q (w 0x74402e81e9125a 0x1a4099801d01fe 0x23c034803b0092 0x16400582830bce) (w 0x1564017401d8002 0x73201dc06903a2 0x1cec30e404393c6 0x7f42a485470d22)) (q (w 0x19ec002870b04f2 0x10c32c829106fe 0x1a406b80cf03a2 0x1c4413c84e08093) (w 0xad4392872f0d92 0x23242828c631132 0x63402182910092 0x74406780d70076))) (q (q (w 0x1cec2a2403b80d2 0x141a48a1901ba 0x1632c829106fe 0x40c50c82990ad1) (w 0x1446488df0782 0x33c06b8135005e 0x1fa002c06903a2 0x1a44f18705125e)) (q (w 0x237a017c0cf01ae 0x13a427888c90bf6 0x140c08a190092 0x74401785e70076) (w 0x5ac473400580d2 0xad42a486930d22 0xa64155872f0c2a 0x21d40fd8a65044a)))) (q (q (q (w 0x140cd84f317d6 0xa0c047806901ae 0x402c800b003a 0x331455c801e800b) (w 0xbfc040804d02f6 0x136c1da80530842 0x101403485e71826 0xccc1e085af09a2)) (q (w 0xa0c1bd88c9082a 0x740838034803b 0x16400080050bce 0x692000c7890016) (w 0xf2433b40058a3e 0x2e20784ab073e 0x763288401113d 0x107c133803908c1))) (q (q (w 0x136c59480c50146 0xa940f5401f860e 0x1c642b384250276 0x314382402f8d76) (w 0x7444344035860e 0x3e42cb81b100ce 0x68460585708073 0x3e439c80350072)) (q (w 0xd61bd8c130702 0x1d6c0ea85ed074d 0xe61f5872f06f6 0xe420784ab14fd) (w 0x51c0e7896a8073 0x302c25584af0422 0xee1bd86070212 0x163400e80670b2d))))) (q (q (q (q (w 0xe0407c8035000a 0x1f42002c37b1826 0x10e00080359412 0x1263fa800f1029) (w 0x10e14182770085 0xc5426b859b10d1 0x60c2ac83e5090a 0x136021865100ea)) (q (w 0x14e3d6800f0f45 0x136141804d011d 0x13402180010061 0x1662c08aac809b) (w 0x290c24180510531 0x264406180f3076a 0x162c2ac859b0956 0x303c0c1874709c6))) (q (q (w 0x4021804d0ca2 0x2c32026c283011e 0xc402640518aea 0x3522021c0010086) (w 0x1f4a000c0430002 0x43c440318062 0x7cc575883c8003 0x1a92021c28f09ba)) (q (w 0x13621284f70b4e 0x402ec47b0fa5 0x1aec026822c80eb 0x49c5aa81a2809b) (w 0xab415580190002 0x1d417b84dd051e 0xc8c02180748033 0xcc3ee8019063a)))) (q (q (q (w 0x662a18283015e 0x128c09e80070e95 0x7d403d850901d6 0x614450877f02f6) (w 0x1cc3ec841709ba 0x13fc3ef87cf0f82 0x4093801910b6 0x23c000847f00ea)) (q (w 0x665b880078506 0x1c26d82d90f81 0x49c00c885b00ea 0x11d43e840078002) (w 0x1e00380198002 0x34043bf40438fae 0x1ce000804f00f6 0x137408b88210f9d))) (q (q (w 0x10e3e880750086 0x10c000839510ad 0x3ec694877e8087 0x3ac26e8821161e) (w 0x1fe00387d70002 0x205c4cf861119f1 0x12bc0058a450cea 0x1cc03f879f1286)) (q (w 0xdec000812710b6 0x1f3c02e80070fae 0xcc3ee80430002 0x1f44000847f0506) (w 0x10e23a8000800f 0x2f2c3e04007800e 0x222039c0070fae 0x206411807f8086)))))) (q (q (q (q (q (w 0x185c3ea86010a5d 0x1f64632811907ce 0x1cc1ba86b508ba 0x137406380bb0696) (w 0x20f408b89470af6 0x643ef8001024e 0x1ce040807f000e 0xa4c1b0802d01b5)) (q (w 0x22643aa82b10c36 0x1c00081270342 0x1d403987c0805b 0x1d619284ba80e7) (w 0x409386cf0765 0x2c3425288b68103 0x1400f801d03f2 0x161838651000e))) (q (q (w 0xec30d84ad0071 0x1cf200ec96b049e 0x2d4c1bd83770baa 0x7e61c84a30956) (w 0xfdc1fd836703a5 0x2efc632842903ca 0x201dc5d30e32 0x1374686408990ae)) (q (w 0x12048c019011b 0xb1432884db078a 0x222002c01900e6 0x1f7a048c7d30122) (w 0x745fd4099800a 0x40938821102e 0x1f5a00ec019000e 0x1cc02180990076)))) (q (q (q (w 0x149c00e8001031e 0x24404484dd0fb2 0x11fc3e9801900fe 0x137400f401d8002) (w 0x1c1458073058a 0x105c03f801f8032 0x3ac3e9801d0112 0x9b445b401d8002)) (q (w 0xa2c5db891f1a02 0x266c20c806706be 0x1cc162877f0faa 0x2243ee80070032) (w 0xee14180190066 0x196a033c1c91379 0x198c46184fd0572 0x174c3bb86ab0cca))) (q (q (w 0x5941fa84bc80ff 0x10da048c08b050a 0x69c48e8603028a 0x13f421483ff07ee) (w 0xa8418b80a1093a 0x174c10f88c300fe 0x6cc12080670fae 0xc640c784dd022a)) (q (w 0x1c00c8535005a 0x1cc00087d30fba 0x13c03080910086 0x1f7c6058319012a) (w 0x1f5400281a1005a 0x3ac01987dd0fb2 0x27c00382830032 0x7401d8089031e))))) (q (q (q (q (w 0x1f72002c0010fa6 0x140448417003e 0x43e9803301d6 0x11ec3cf82830032) (w 0x7242a740058002 0x2a343eb837b0072 0x42402880890fb2 0x224c30881250b1e)) (q (w 0x19fc3ea86a70332 0x53c4a187d3095e 0xcc3ee8007000a 0x20200ec2830032) (w 0x16545ba826f1a5e 0x7420b807507aa 0xedc09280d901a2 0x1c3ee8943095e))) (q (q (w 0x1f4c002814f0066 0x11ec04482830032 0x47c21f40018002 0x15423a8086800b) (w 0x6e448780e6800f 0x66000804b0c76 0x119200ec0070f11 0x7e16081230892)) (q (w 0x23c237834f0fa5 0xb600e87dd0066 0x1f0400fc001003d 0xb63ee8423005a) (w 0xda42c08cef0b8d 0x1284160829b036e 0x152404b40398002 0x53c1738a03189a)))) (q (q (q (w 0xfc43b9403b8002 0xd7446f803b0f3e 0x32c05981030dc2 0x1d1c496891b0946) (w 0x16943eb818309c6 0x2824016801d00da 0x1f74019808f0fba 0x191447b833e8077)) (q (w 0x1b143ec87c10402 0x13fc00784430c8e 0x3112021c34f0002 0x228445e803707c6) (w 0xfc4307892d1236 0xd7416a80530312 0x10c02488c713be 0x1a43ee80330076))) (q (q (w 0x40168a09003a 0xb63ed80870106 0x77c224403788e6 0xa6c25084650b8e) (w 0x15fc17781b70c72 0x13c105403b8002 0x10e48883a3038a 0x15fc17786bd056d)) (q (w 0xff448540498002 0x15bc569828d0012 0x1ac431a85a50af2 0xebc12f85c68013) (w 0xa6c2508465008e 0x15fc17781b70c72 0xdec46840478002 0x2032028c4db03e2)))))))) (q (q (q (q (q (q (q (w 0x2d40c480511142 0x2002028c68909b6 0x11c3e7805102be 0xbbc02483ad08fa) (w 0x1f4400e8017000e 0x1f740168479006e 0x42c140518002 0xaec23e821480a7)) (q (w 0x414a84db0f86 0x15423e87e680ab 0x11f43f14055802e 0xec202ac47900aa) (w 0x144029805511ae 0xdc3e8801d002e 0x1463ee802d08f2 0x1fb417a867d1021))) (q (q (w 0x1af42bc80490012 0x2600080170a2e 0x2054021c4170085 0x6dc177857f1106) (w 0x41bd80090726 0x220c02387cc8013 0x235c00082ef0afe 0x14442380070012)) (q (w 0xdc3e887dd003a 0xbbc0a14007805a 0x52c3e383930013 0x1c40386350d62) (w 0x74028884708f2 0xb401b87d10fba 0x400440078002 0x2e543ff86b111ae)))) (q (q (q (w 0x14442380071022 0x1f443ee8479003a 0x1e01b802d002e 0xd02004c0130fa1) (w 0x42be803f098e 0x765b880088027 0x14f2016c00102a5 0x19ac2b68139083a)) (q (w 0xde00081b7000e 0x20344c689a10981 0xdc26484b9102a 0x19ac231829d0026) (w 0x3bc0db83ed057e 0x11d43e8847f05e2 0xbaa01fc001000e 0x1ac00583a300b6))) (q (q (w 0x105c1bd845b16c6 0x215c01f81950fae 0xc643e882c50a4e 0xdc23a847b0fa6) (w 0x19ac231829d0026 0x6dc1f682bf000e 0x1b1c00082f101de 0xfb415f829d0026)) (q (w 0x6dc23d82f108c6 0x3bc00e80070cd6 0x13745f2400b8002 0xc0429b82bc8027) (w 0x163c33986710632 0x127c327821d0c12 0xfdc1f787bb06da 0x7ac31d85d306ea))))) (q (q (q (q (w 0x159c38c8c650096 0x1f7c00987d70826 0x115423f80ef058a 0x4e0008007011e) (w 0x71c255837718fd 0x2b9c61c8461160a 0xf4c0ca811709ba 0x215c00987d9082e)) (q (w 0x74005808f000e 0xcec5d882d08017 0x1f6c005805c8027 0x71c38e400b8f12) (w 0xfaa00ec2d1059a 0x1ce400e83450696 0x12a40a0401d876a 0xd3c005403f887a))) (q (q (w 0xa7c072823a808f 0x23c02387d28093 0xb24159811a808f 0xdec442815d1042) (w 0x1f7c3ec80190fae 0x18a45b8810d014e 0x663e9800b008e 0x3d45c084cb0b71)) (q (w 0x18bc003866b05a6 0x334070404b8002 0x12c47b879f04ba 0x353444d87d70dce) (w 0x1f3c42a836900b2 0x179c08681b70a4e 0x2a025c001000e 0x2c023804b0202)))) (q (q (q (w 0xb3c00cc7d30032 0x17ac022821e808f 0x335c0ac879e808b 0xa7415e80cb05a6) (w 0xc64011800d008a 0x163c1a1899717e2 0x4e40dc85db16fe 0x6dc00382cb0fae)) (q (w 0x1f5a022c0010afa 0x1f7c02686bb047e 0x1f64314857d008a 0x11600c800b008e) (w 0x170463f8b9f03fd 0x17f457e82b3087a 0xdec0ae899f0592 0x824038877e808f))) (q (q (w 0xc444bf823303c6 0xf3c011835d0b72 0x15b409c80370b42 0x6dc003866b0a46) (w 0x1f5a011c0010bce 0x17d403b4037808e 0x267c2fe8afd087a 0x1f5c086837b110a)) (q (w 0x4343e78023006e 0x13fc0228477059e 0x2c00385270032 0x8e00080488033) (w 0x91200cc0190fb5 0x159c403863b0ba6 0x20c3e840378002 0x116005808f069e)))))) (q (q (q (q (q (w 0x1265cf83f3197d 0x18a2025cb710089 0x13600580450202 0x115401b802f0fbd) (w 0xe4c3eb83950fb2 0x11400c804d0c52 0x3522017c04b0016 0x13fc2444037809a)) (q (w 0x12e1ca8455024e 0xe9402481ff0039 0x20cc0b5845c803b 0x2df400e80498c26) (w 0x1c034813501fa 0xbc01b804b021a 0x760058019008a 0x288c37983730359))) (q (q (w 0x34c0aa87450dca 0x2f0409a801d019a 0xbc01b806900de 0x1c2938045021a) (w 0x1f6c00080190016 0x191407780048017 0x1f043c480058002 0x6600587d1001e)) (q (w 0x1f5a005c00b0f81 0x7600082c303ce 0x18fc38380df13a1 0xb0c0dd801d0fbe) (w 0xa6c04984e5092a 0x1f4c11787890002 0x6655f80190016 0x25c00d854911bd)))) (q (q (q (w 0x246c496816f0612 0x1f8464c87a08037 0x82c12c844c803b 0x40ef82c1040e) (w 0xde00f87d0805f 0xb6a022cc990f51 0x1de431f860b04b2 0xdec074894f0f5a)) (q (w 0x77c160829b0f4e 0xdc0228c990002 0x119416980cb003a 0x24c00f81df0072) (w 0x34017857d000e 0xa6c16082c70046 0x7600081b70942 0x11bc3e981830035))) (q (q (w 0x24c00387d10fae 0x23c0008035003a 0xc200dc0190016 0x6c00c87cf08ee) (w 0x6c0808007800e 0x41c4cf401f8032 0x130c1ae84530876 0xb4c3eb87d30666)) (q (w 0x1a419e80010126 0x2c00e8007003e 0x1e3ed80190036 0x1774003400b920e) (w 0x133c13187d68033 0x64086801705de 0x6e00080070016 0x6a00ec3930fad))))) (q (q (q (q (w 0x1c00b85170616 0x1a00dc00b0032 0x10c3ec401f908e 0x2c00c801f06f6) (w 0x6dc2bf82ef0036 0x1c2c38001000e 0x641c9801e8037 0x5c3eb801b0016)) (q (w 0x34d4003401b800e 0x6e3e0801b005f 0x62003c03b000d 0x1c005801f11ae) (w 0x8e2003c02f0036 0x411d400b8002 0x6e00082548033 0xafa00fc0010579))) (q (q (w 0x4169402f8002 0xd600080e48063 0xa7a01bc00101ed 0x419440398002) (w 0x10e000829a8077 0xe22022c0010539 0x4174404b8002 0x146000832e809b)) (q (w 0xce202ac0010669 0x41ce40598002 0x176000842c80b7 0x472013c001004d) (w 0x422840618002 0x1b600081e080cf 0x11aa039c00108cd 0x424c40758002)))) (q (q (q (w 0x206000835a80ff 0x1312041c00103dd 0x405240878002 0x246000878a8113) (w 0x102049c00105f9 0x427240418002 0x25e00080ee812b 0xb0a010c0010041)) (q (w 0x415d40998002 0x27600082ee8137 0xb0204fc0010369 0x40d740a18002) (w 0x29600084be8147 0x3b2055c0010815 0x409140ad8002 0x600080f0815f))) (q (q (w 0x200a058c045043d 0x23c3ed40b381aa 0x241a787c0816b 0xdc00640098fa6) (w 0x27c00c40bb806a 0x4840444019806e 0x2bc00c800d006a 0xd632280430142)) (q (w 0x1401a80610f11 0x1a2400487d30fa2 0x27c0174005800e 0x1cf2004c00d006e) (w 0x21c0044035945e 0xde00387d48013 0x21e3ee80b70009 0x12cc05580b100cd))))))) (q (q (q (q (q (q (w 0x206400240898ae6 0x9dc3ed40af810e 0x2de54188568163 0x1f0405b82130fad) (w 0x21c26d804b0f12 0x16ea05bc0af000a 0xc4033805904fa 0x25cc2b0879f0b7a)) (q (w 0x136c54187cf07a2 0x1c05080430cd6 0x1f043ec80050192 0x19ac36080b7015e) (w 0x1f6205bc689010e 0x2dc029c7dd00a6 0x3062ee80b6817f 0x1f5c23e88cb0f9d))) (q (q (w 0x2dc00b80050182 0x1f3c4bc87228183 0x1f5c021863908fa 0x1426d87d50f82) (w 0x2dc003809d002e 0x2c4a05bc0c1017e 0x1d4563858f04c2 0x26045f8802b08fe)) (q (w 0x16403383190382 0x10c04c80a5012a 0x10425180af0f82 0x25cc1a182530f3e) (w 0x1e2404b849b005a 0x1405b84db0fb2 0x1a24043866b0d82 0x1714048402b800e)))) (q (q (q (w 0x21c00284db0056 0x1644ab81c08057 0x14c015402d8102 0xc401680728083) (w 0x1e7c02186390136 0x1f3c1c982650f82 0x1f5c240878908fa 0x1422a86890082)) (q (w 0x1c0158017016e 0x1e2420b88568057 0x318c1e288690cbe 0x25cc1298a210b26) (w 0x194426d8ba10936 0xdac181402d8b22 0x164c63183c510d2 0x126c4b982531442))) (q (q (w 0x164432884db1742 0xb401b4041806e 0x21c01580050082 0x1f5a020c5dd005b) (w 0x14020810d0aa2 0x10601680170056 0x136c3e0809b02a1 0x1402080170fae)) (q (w 0x832002c02d0056 0x143e9402b84f6 0x6740bc81fe800b 0x12016c7010e7a) (w 0x64c0144041859e 0x1e2423d80048053 0x2df450c80c280a7 0xe04181804109de))))) (q (q (q (q (w 0xdc328851f08b2 0x52405e40598082 0x13bc5bd83cd1432 0x185c18140738082) (w 0x10402c8bb500e6 0x14c02080b1006e 0x166318802680a7 0x1ce02088190f81)) (q (w 0x400f82370381 0x6003803102ca 0x1c02a805900cd 0x9c318800080ab) (w 0x1423c805280b3 0x10613b804080a7 0xc43cf407380e6 0x14ac05080430036))) (q (q (w 0xdc2c88bf10632 0x6e039804100a6 0x9203ac0a50f11 0x400f81930332) (w 0x10c02980050062 0x1cc29580750f3e 0x2a1c2518a210632 0x14c020801b006e)) (q (w 0x409f80048003 0x5fc1708a688003 0x3402e8930800b 0x10c1ab81d88037) (w 0x6a00fc63f0142 0x13200dc63f0176 0xf444080a305ae 0x6c0ef82df05b6)))) (q (q (q (w 0x284021801900ce 0x118200dc01f0c7e 0xee42688b3904ea 0x28e200fc10d0ae6) (w 0x111453e802706ba 0xb5a012c0070062 0x8c005800d007a 0xaa005c0a10086)) (q (w 0x27c10f800d03b6 0x8e02280390146 0x83c0ed8231043d 0x8c01781ed0416) (w 0x27400b8093008a 0xae00087de804f 0x1f4405888570a51 0xbe3ed802b001e))) (q (q (w 0x23201ec1010095 0x2f9a020c08900f6 0x1f5c28f8a2f05c2 0x3c3e887890082) (w 0x1c00087d50fb2 0x2c43e0803d0202 0xf6015800f0fa2 0x21ec3eb840f05c1)) (q (w 0x12c020c01f06e2 0x1c00087d50fb2 0x28bc2038004808b 0x16000851f00d6) (w 0x291403684d11819 0x16c18c830d0d5e 0x27c01180ad001a 0x834107821f03c6)))))) (q (q (q (q (q (w 0x15cc31d85d30156 0x17400287d70966 0xcc3c4809700f6 0x12bc3ea800f0fa2) (w 0x1f643bf82870f3e 0x2d940228041000e 0x1f54058803d0f3e 0x3c3e887d90f82)) (q (w 0x1f6c00380010056 0xd8400a89de800b 0x1f043ea85910386 0x2c4003800f0fa2) (w 0x3c01780050fa2 0x3524002c7db0056 0x8fc00f87d6801b 0x1aec23d87c10f12))) (q (q (w 0x3c3e887d30fb2 0x1f6c002800d0056 0x7e05887d0802b 0x19b4298825b0075) (w 0x13b438d873d06be 0x17c02b81d70006 0x12c5be810d0b22 0xb74024893c8007)) (q (w 0x11c5be8003026a 0x12c08687d5029e 0xe003800f0fa2 0x2a427686190069) (w 0x33438a86f903ae 0x1dc36880110922 0x4340be8c99007e 0xc008c79f0706)))) (q (q (q (w 0x1f5400787d10096 0xc4c16e4003800e 0x25fc03283610047 0x6642438008805f) (w 0xb74027820500f2 0x9413d81dd16fa 0xbc3bf819300aa 0x53c01884c300fe)) (q (w 0x1f4423d87890b22 0xe543e987d5001e 0xe0c3eb8011000e 0xc23d8789021a) (w 0x1f443e087d50162 0xac00780050fa6 0x1f6c0038015001a 0x2204051800a8007))) (q (q (w 0x18fc4998aed05be 0x1605080430032 0xc00285250035 0x11f4001c0070056) (w 0x1f441108788800b 0x1f5c3ee84730902 0x1f3c00187df002e 0x11cc00140098002)) (q (w 0x3624080028017 0x1302008c0651189 0x1dfc03880270c92 0x24c31580390022) (w 0x1cf4088800d0f12 0xa2c50f835f06c2 0x2c3e8837b092e 0x1f5c28f86350062))))) (q (q (q (q (w 0x1f543e78417002e 0x1f4c3e080050012 0x2743ef84cf0fb2 0x2e00380010006) (w 0x343c488f70aed 0x1f04004800b0f3e 0x133c3ec80050f9e 0x1f4c001809d0fbe)) (q (w 0x5c292801b0002 0x1c00080030fbe 0x2d2001c00308f2 0x1c03040058002) (w 0x1c02c40098006 0x2ff4016400b8006 0xd141bb86130c2e 0x2c14230845d0d6a))) (q (q (w 0x45c26e81c7014e 0x1f74001806f0c5a 0x1f4c3e8800d8066 0x1c3ea87c1001e) (w 0x4601586290486 0x3c3e881010fa5 0xc00e87c0802b 0x1f4c0808008802f)) (q (w 0x1f5a004c6290022 0x2641ab807d0e46 0x53c03a878900a2 0x1c3ea863f0086) (w 0xcc3ee84dd0172 0xac00787d30fa2 0x2612186290012 0xac0048015033d)))) (q (q (q (w 0x80c0fe40098c52 0x87c215826b0572 0x13445e881c503ca 0x1aac1de86270cca) (w 0x10c2e9821b0eee 0x4600185550d76 0x1aac31383430025 0x13442e9863b0d4a)) (q (w 0x2afc0044013960a 0x12dc01483bc802b 0x49c2aa844b0f3e 0x66001821b08ae) (w 0x641a180130f81 0x91c23785150d76 0x145409a81330196 0x5c1ca846f00d2))) (q (q (w 0xac23787d10006 0x4e00a80090c52 0x1f54058818b0fad 0x8200bc0070002) (w 0x1dfc0bd84c30116 0x91c03181350f3e 0x444408357020e 0xe5400787d1002e)) (q (w 0x11e41628069024e 0xac23c87db0006 0x2431480150026 0x18405940118fb2) (w 0xc00380010027 0x1f4c00687d4802b 0xac3ed800f0fa2 0x252006c007045e))))))))) (q (q (q (w 0xc643c488b30332 0x1c3ea801100ea 0xcc3ee800d0f82 0x1f6c015800f0fa2) (w 0x2c400a400d957e 0x4c006400f801a 0x4e00180070002 0x3c3e980850019)) (q (w 0x2c4047400f8026 0x351c00740018002 0x28fc011807e8027 0x1e7c0868bc10062) (w 0x13fc09387c105f6 0x340098069000a 0x4400780370b22 0x1a412380030002))) (q (q (w 0xc00680050026 0x14083800c8003 0x1f5c1ba8396802b 0x2c4cf845f00a2) (w 0x4cc0bd8a3f0106 0x1e7c2618015026a 0x1a401b802b0b22 0x4c2f383950b0a)) (q (w 0x115400f8011001a 0xc002800f0002 0xd640094001800e 0xc0028001001a) (w 0x484790fb6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4137,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1026,(R u101 Z2000 101),Z2901⟩,⟨Z192,Z1220,(R u108 (R u106 Z2265 106) 108),(R Z3206 u122 122)⟩,⟨Z516,(R u21 Z1449 21),Z2437,Z3521⟩,⟨(R u15 Z782 15),Z1782,Z2689,Z3906⟩⟩,⟨⟨(R u65 Z62 65),Z1076,Z2035,(R u121 Z2936 121)⟩,⟨(R Z375 u136 136),(R u121 Z1274 121),Z2325,Z3253⟩,⟨Z554,Z1517,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3610⟩,⟨Z898,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2777 u53 53),Z3949⟩⟩,⟨⟨(R u65 Z118 65),Z1129,(R (R Z2086 u33 33) u42 42),(R u121 Z3039 121)⟩,⟨(R u65 Z434 65),(R Z1339 u122 122),(R u106 Z2367 106),(R Z3313 u96 96)⟩,⟨(R u15 Z622 15),(R Z1550 u96 96),(R Z2593 u122 122),Z3668⟩,⟨(R Z932 u81 81),(R u37 Z1906 37),Z2812,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z157,(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z491,Z1392,(R u15 Z2391 15),Z3382⟩,⟨Z720,Z1728,Z2644,Z3816⟩,⟨Z971,(R u37 Z1962 37),Z2850,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,Z2017,Z2908⟩,⟨Z284,(R Z1230 u96 96),(R u108 Z2274 108),Z3211⟩,⟨Z520,(R u85 Z1475 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3545⟩,⟨Z790,Z1797,Z2697,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1081 21),Z2047,(R u121 Z2940 121)⟩,⟨Z402,Z1305,Z2339,Z3260⟩,⟨Z566,(R Z1521 u32 32),Z2548,Z3635⟩,⟨(R Z904 u17 17),(R u108 Z1853 108),Z2792,Z3957⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1133 21),(R u108 (R u106 Z2144 106) 108),(R u108 Z3095 108)⟩,⟨Z455,Z1358,(R u106 Z2372 106),Z3317⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1569 15),Z2613,Z3697⟩,⟨Z943,(R u37 Z1911 37),Z2823,Z4061⟩⟩,⟨⟨Z161,Z1180,Z2211,(R Z3155 u117 117)⟩,⟨Z497,Z1424,(R u15 Z2398 15),Z3415⟩,⟨(R u15 Z731 15),(R u106 Z1752 106),Z2675,Z3821⟩,⟨Z982,(R u37 Z1972 37),Z2862,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),Z2023,(R u57 Z2923 57)⟩,⟨Z293,(R u57 Z1242 57),(R u37 Z2284 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z528,(R u85 Z1488 85),(R u108 Z2472 108),Z3551⟩,⟨Z816,(R Z1813 u97 97),Z2764,Z3936⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1104 85),Z2054,(R u121 Z2944 121)⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2349,Z3291⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1533,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩,⟨Z921,(R u37 Z1875 37),Z2796,Z4022⟩⟩,⟨⟨Z146,(R u21 Z1143 21),(R u108 (R u106 Z2156 106) 108),(R u57 Z3106 57)⟩,⟨Z465,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2382,Z3322⟩,⟨Z672,(R u15 Z1573 15),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3749⟩,⟨Z956,(R u101 Z1938 101),(R Z2832 u53 53),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z173,Z1192,(R u108 (R u106 Z2251 106) 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z502,Z1434,(R u15 Z2402 15),Z3491⟩,⟨(R (R u15 Z745 15) u143 143),(R u106 Z1758 106),Z2679,Z3854⟩,⟨Z990,(R u101 Z1986 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1060 85),Z2029,(R u57 Z2927 57)⟩,⟨Z333,(R Z1256 u17 17),(R u101 Z2310 101),Z3240⟩,⟨Z532,Z1500,(R u108 Z2480 108),Z3599⟩,⟨Z883,Z1822,Z2769,Z3943⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1109 85),Z2063,(R u121 Z3029 121)⟩,⟨(R u1 Z415 1),Z1331,Z2359,Z3296⟩,⟨(R u108 Z598 108),Z1545,(R Z2588 u122 122),Z3661⟩,⟨Z925,(R u101 Z1891 101),(R Z2803 u117 117),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z151,(R u85 Z1157 85),Z2185,(R u57 Z3118 57)⟩,⟨Z476,Z1388,Z2387,Z3327⟩,⟨Z687,(R (R Z1600 u79 79) u96 96),Z2639,Z3774⟩,⟨Z967,Z1958,Z2840,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z181,(R Z1206 u32 32),(R u108 (R u106 Z2261 106) 108),Z3192⟩,⟨Z506,(R Z1443 u96 96),Z2420,Z3505⟩,⟨(R (R u15 Z749 15) u143 143),Z1771,Z2684,Z3896⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1996 101),Z2886,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1030,Z2009,Z2903⟩,⟨Z193,Z1221,(R u108 Z2266 108),(R Z3207 u122 122)⟩,⟨(R u15 Z517 15),(R u21 Z1452 21),Z2439,Z3522⟩,⟨(R u15 Z784 15),Z1785,Z2690,Z3911⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),Z2043,(R u121 Z2937 121)⟩,⟨Z388,(R u121 Z1277 121),Z2329,Z3257⟩,⟨Z558,Z1518,(R u121 Z2516 121),Z3613⟩,⟨Z899,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2778 u53 53),Z3951⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1130 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z3040 121)⟩,⟨(R u65 Z441 65),(R Z1340 u122 122),(R u106 Z2368 106),(R Z3314 u96 96)⟩,⟨(R Z643 u5 5),Z1553,Z2594,Z3670⟩,⟨(R Z934 u81 81),(R u37 Z1907 37),Z2813,Z4053⟩⟩,⟨⟨Z158,(R u85 Z1169 85),(R u108 Z2201 108),(R u121 Z3143 121)⟩,⟨(R u106 Z492 106),Z1393,(R u15 Z2392 15),Z3385⟩,⟨Z721,(R (R Z1734 u33 33) u42 42),Z2645,Z3817⟩,⟨Z972,(R u37 Z1969 37),Z2851,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z2019,Z2909⟩,⟨Z287,(R Z1232 u96 96),Z2276,Z3225⟩,⟨Z521,(R u85 Z1478 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3546⟩,⟨Z792,Z1801,Z2698,Z3928⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1083 21),Z2051,(R u121 Z2941 121)⟩,⟨Z403,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2343,Z3261⟩,⟨Z567,(R Z1523 u32 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3637⟩,⟨(R Z906 u17 17),(R u108 Z1855 108),Z2793,Z3959⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1140 21),(R u106 Z2150 106),(R u108 Z3098 108)⟩,⟨Z459,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2373 106),Z3318⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1570 15),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3703⟩,⟨Z944,(R u37 Z1913 37),Z2824,Z4063⟩⟩,⟨⟨Z162,Z1182,Z2214,Z3158⟩,⟨(R u106 Z498 106),Z1428,Z2399,Z3417⟩,⟨(R u15 Z734 15),Z1754,Z2676,Z3823⟩,⟨(R Z983 u81 81),(R u37 Z1974 37),Z2869,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4163,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),Z2025,(R u57 Z2924 57)⟩,⟨(R Z298 u69 69),(R u57 Z1245 57),(R u37 Z2287 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z529 15),(R u85 Z1490 85),(R u108 Z2474 108),Z3553⟩,⟨Z818,(R Z1815 u97 97),Z2765,Z3937⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1106 85),Z2057,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z408 1),Z1325,(R Z2351 u42 42),Z3292⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1536,Z2580,Z3645⟩,⟨Z922,(R u37 Z1879 37),Z2797,Z4024⟩⟩,⟨⟨Z148,(R u21 Z1144 21),(R (R u106 Z2168 106) u122 122),(R u57 Z3111 57)⟩,⟨Z470,Z1372,Z2383,Z3323⟩,⟨Z674,(R Z1575 u32 32),Z2626,Z3756⟩,⟨(R Z957 u17 17),(R u101 Z1939 101),Z2837,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z175,Z1195,(R u108 (R u106 Z2252 106) 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z503 106),Z1435,Z2411,Z3495⟩,⟨(R (R u15 Z746 15) u143 143),(R Z1761 u97 97),Z2680,Z3866⟩,⟨Z992,(R u101 Z1987 101),(R (R Z2882 u52 52) u184 184),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1062 85),Z2030,(R u57 Z2928 57)⟩,⟨(R (R Z350 u69 69) u79 79),(R u121 Z1265 121),(R u101 Z2313 101),Z3246⟩,⟨Z541,Z1506,Z2485,Z3601⟩,⟨Z894,Z1825,Z2770,Z3944⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1110 85),Z2064,(R u121 Z3036 121)⟩,⟨(R u1 Z420 1),(R Z1336 u122 122),(R u106 Z2361 106),Z3298⟩,⟨(R u108 Z600 108),Z1546,(R Z2589 u122 122),Z3663⟩,⟨Z927,(R u101 Z1895 101),(R Z2804 u117 117),Z4038⟩⟩,⟨⟨Z154,(R u85 Z1158 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R Z481 u42 42),Z1389,Z2388,Z3328⟩,⟨(R Z692 u142 142),(R (R Z1603 u79 79) u96 96),Z2641,Z3810⟩,⟨Z968,(R u37 Z1959 37),Z2841,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z184,Z1214,(R u108 (R u106 Z2262 106) 108),Z3193⟩,⟨Z512,(R Z1445 u96 96),Z2425,Z3506⟩,⟨Z777,Z1773,Z2685,Z3900⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z2888,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4139,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1036,Z2011,Z2906⟩,⟨Z264,Z1224,(R u108 Z2268 108),(R Z3209 u122 122)⟩,⟨(R u15 Z518 15),(R u21 Z1458 21),Z2444,Z3524⟩,⟨(R u15 Z786 15),(R Z1788 u33 33),Z2691,Z3923⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1078 21),Z2045,(R u121 Z2938 121)⟩,⟨Z400,Z1288,Z2332,Z3258⟩,⟨(R Z560 u79 79),Z1519,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3632⟩,⟨Z901,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2790,Z3952⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1131 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z3041 121)⟩,⟨(R u65 Z443 65),Z1341,Z2370,(R Z3315 u96 96)⟩,⟨Z650,(R u15 Z1565 15),Z2606,Z3689⟩,⟨Z936,(R u37 Z1908 37),Z2814,Z4055⟩⟩,⟨⟨Z159,(R u85 Z1170 85),(R u108 Z2205 108),(R u121 Z3144 121)⟩,⟨(R u106 Z495 106),Z1422,Z2394,Z3386⟩,⟨Z723,(R (R Z1737 u33 33) u42 42),Z2646,Z3818⟩,⟨Z980,(R u37 Z1970 37),(R Z2856 u117 117),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4150,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1040,Z2020,Z2910⟩,⟨Z288,Z1235,(R u37 Z2278 37),Z3227⟩,⟨Z522,(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩,⟨Z795,Z1808,Z2699,Z3930⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1085 21),Z2052,(R u121 Z2942 121)⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2344,Z3262⟩,⟨Z570,(R Z1524 u32 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3639⟩,⟨(R Z908 u17 17),(R u108 Z1858 108),Z2794,Z3960⟩⟩,⟨⟨Z139,(R u21 Z1141 21),(R u106 Z2152 106),(R Z3100 u122 122)⟩,⟨Z460,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2374 106),Z3319⟩,⟨(R (R Z670 u69 69) u79 79),Z1571,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3742⟩,⟨Z945,(R u101 Z1934 101),(R Z2829 u53 53),Z4064⟩⟩,⟨⟨Z164,Z1188,Z2222,Z3166⟩,⟨Z499,Z1429,(R u15 Z2400 15),Z3446⟩,⟨(R u15 Z736 15),(R u106 Z1755 106),Z2677,Z3824⟩,⟨(R Z988 u81 81),(R Z1983 u167 167),Z2875,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4164,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),Z2026,(R u57 Z2925 57)⟩,⟨(R u15 Z309 15),(R u57 Z1248 57),(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z530 15),(R u85 Z1493 85),Z2476,Z3557⟩,⟨(R (R Z824 u79 79) u96 96),Z1818,Z2767,Z3938⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1107 85),Z2058,(R u121 Z3026 121)⟩,⟨(R u1 Z411 1),Z1326,(R Z2354 u42 42),Z3293⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1543,Z2583,Z3649⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2798,Z4025⟩⟩,⟨⟨Z149,(R Z1154 u151 151),Z2170,(R u57 Z3112 57)⟩,⟨Z471,Z1375,Z2385,Z3324⟩,⟨Z684,Z1592,Z2627,Z3765⟩,⟨(R Z959 u17 17),(R u101 Z1941 101),Z2838,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨Z178,Z1201,(R u108 (R u106 Z2253 106) 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z504 106),Z1440,Z2414,Z3500⟩,⟨(R (R u15 Z747 15) u143 143),Z1765,Z2682,Z3868⟩,⟨Z995,(R u101 Z1988 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1066 85),Z2031,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1268 121),(R u101 Z2317 101),Z3251⟩,⟨Z546,Z1507,Z2488,Z3602⟩,⟨Z896,Z1831,Z2771,Z3945⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨(R u1 Z421 1),(R Z1337 u122 122),(R u106 Z2362 106),Z3301⟩,⟨Z612,(R Z1547 u96 96),(R Z2591 u122 122),Z3665⟩,⟨Z929,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z4041⟩⟩,⟨⟨Z155,(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R Z484 u42 42),Z1390,(R u15 Z2389 15),Z3352⟩,⟨Z700,Z1712,Z2642,Z3811⟩,⟨Z969,(R u37 Z1960 37),Z2842,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z189,Z1215,(R u108 (R u106 Z2263 106) 108),Z3204⟩,⟨(R u15 Z513 15),(R Z1446 u96 96),(R Z2430 u79 79),Z3517⟩,⟨(R u15 Z778 15),Z1774,Z2686,Z3901⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z2893,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1037,Z2016,Z2907⟩,⟨(R Z272 u5 5),Z1227,(R u108 Z2269 108),(R Z3210 u122 122)⟩,⟨(R u15 Z519 15),(R u21 Z1462 21),Z2450,Z3525⟩,⟨Z788,(R Z1791 u33 33),Z2692,Z3924⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1080 21),Z2046,(R u121 Z2939 121)⟩,⟨Z401,Z1296,Z2333,Z3259⟩,⟨Z565,Z1520,Z2541,Z3633⟩,⟨Z903,(R u108 Z1846 108),Z2791,Z3954⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1132 21),(R u121 (R u106 Z2100 106) 121),Z3052⟩,⟨(R u65 Z447 65),Z1353,Z2371,(R Z3316 u96 96)⟩,⟨(R (R Z665 u69 69) u79 79),Z1566,Z2610,Z3690⟩,⟨Z941,(R u37 Z1910 37),Z2815,Z4056⟩⟩,⟨⟨Z160,(R u85 Z1171 85),Z2209,(R u121 Z3150 121)⟩,⟨Z496,Z1423,(R u15 Z2395 15),Z3412⟩,⟨(R u15 Z730 15),Z1750,Z2674,Z3820⟩,⟨Z981,(R u37 Z1971 37),Z2859,Z4107⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z1041,Z2022,Z2911⟩,⟨Z291,(R u57 Z1239 57),(R u37 Z2281 37),Z3231⟩,⟨(R u15 Z525 15),(R u85 Z1482 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩,⟨Z814,Z1811,Z2753,Z3933⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1103 85),Z2053,(R u121 Z2943 121)⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2345,Z3263⟩,⟨Z576,Z1532,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3641⟩,⟨Z920,(R u108 Z1859 108),Z2795,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z141,(R u21 Z1142 21),(R u108 (R u106 Z2154 106) 108),Z3105⟩,⟨Z462,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2375,Z3321⟩,⟨Z671,(R u15 Z1572 15),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3746⟩,⟨Z946,(R u101 Z1937 101),(R Z2830 u53 53),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨Z172,Z1189,(R u108 (R u106 Z2250 106) 108),Z3178⟩,⟨(R u106 Z501 106),Z1430,(R u15 Z2401 15),Z3488⟩,⟨(R u15 Z743 15),(R u106 Z1756 106),Z2678,Z3825⟩,⟨Z989,(R u101 Z1985 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2028,(R u57 Z2926 57)⟩,⟨(R Z323 u5 5),(R u57 Z1251 57),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z531 15),Z1496,(R u108 Z2479 108),Z3598⟩,⟨(R (R Z826 u79 79) u96 96),Z1819,Z2768,Z3939⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1108 85),Z2062,(R u121 Z3027 121)⟩,⟨(R u1 Z414 1),Z1328,(R u106 Z2356 106),Z3295⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1544,Z2586,Z3651⟩,⟨Z924,(R u101 Z1889 101),(R Z2802 u117 117),Z4033⟩⟩,⟨⟨Z150,(R u85 Z1156 85),Z2183,(R u57 Z3117 57)⟩,⟨Z473,Z1384,(R u15 Z2386 15),Z3325⟩,⟨Z686,Z1597,Z2630,Z3773⟩,⟨(R Z962 u17 17),Z1957,Z2839,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨Z179,(R Z1203 u32 32),(R u108 (R u106 Z2260 106) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z505 106),(R Z1441 u96 96),Z2416,Z3501⟩,⟨(R (R u15 Z748 15) u143 143),Z1770,Z2683,Z3895⟩,⟨Z1001,(R u101 Z1995 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4130⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2034,(R u121 Z2935 121)⟩,⟨Z353,(R u121 Z1271 121),(R u101 Z2322 101),Z3252⟩,⟨Z548,Z1510,(R u57 Z2490 57),Z3609⟩,⟨Z897,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2776 u53 53),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨(R Z429 u137 137),(R Z1338 u122 122),(R u106 Z2366 106),Z3304⟩,⟨(R u15 Z619 15),(R Z1548 u96 96),(R Z2592 u122 122),Z3666⟩,⟨(R Z930 u81 81),Z1905,Z2811,Z4043⟩⟩,⟨⟨Z156,(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z488,Z1391,Z2390,Z3376⟩,⟨Z719,Z1724,Z2643,Z3813⟩,⟨Z970,(R u37 Z1961 37),Z2849,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z191,Z1218,(R u108 (R u106 Z2264 106) 108),(R Z3205 u122 122)⟩,⟨Z515,Z1447,Z2435,Z3519⟩,⟨(R u15 Z781 15),Z1775,Z2688,(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1999 101),Z2896,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
