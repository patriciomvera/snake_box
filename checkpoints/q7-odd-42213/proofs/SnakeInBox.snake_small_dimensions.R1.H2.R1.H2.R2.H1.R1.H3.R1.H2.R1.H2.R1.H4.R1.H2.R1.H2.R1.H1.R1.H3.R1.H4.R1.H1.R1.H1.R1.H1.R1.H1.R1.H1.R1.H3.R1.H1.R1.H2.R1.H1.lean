import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2755816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 57349) (lf 57349)) (lf 106113677893777) (lf 292768064666468384) (lf 9298167940976811278492)) (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 1646665) (lf 129757741859012)) (node (node (lf 29139004497941) (lf 136353669906516) (lf 29139004497941) (lf 29139004497941)) (lf 12953460911) (lf 8781650092566125265038) (lf 16040960177)) (node (lf 7969714099905612644488) (lf 12819341499) (lf 135804653068487) (lf 139105000063196))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 869298094524989600) (lf 6376054863)) (node (node (lf 9887797121271134789636) (lf 123156577386536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4094009381) (lf 119311039013061) (lf 1108016365720846534)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 102266662445202) (lf 114912724066449) (lf 2023651)) (node (lf 33537319477269) (lf 35738221977645) (lf 119311441666201) (lf 1148553160883421374))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (lf 1026919682631049348) (lf 117111478853765) (lf 6510329936)) (node (node (lf 44533509398541) (lf 139650057355316) (lf 44533509398541) (lf 44533509398541)) (lf 1433647) (lf 1679437) (lf 1941613)) (node (lf 1237015) (lf 103916265447573) (lf 14430150867) (lf 1144050661371723990)) (node (lf 6375858209) (lf 139100906021045) (lf 9150593986187843141784) (lf 3227925))) (node (node (node (lf 22541129293829) (lf 139647641436176) (lf 22541129293829) (lf 22541129293829)) (lf 26940786647049) (lf 12027664488512367419398) (lf 1013430876934635680)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 7449747535) (lf 69826438291535)) (node (lf 17593863946260) (lf 136902151184537) (lf 121510330671253) (lf 17114833147)) (node (lf 6509830161) (lf 1564735) (lf 139103322218715) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 35738289045536) (lf 69825498701915)) (node (node (lf 110511187370117) (lf 116558702215196) (lf 110511187370117) (lf 110511187370117)) (lf 385069) (lf 57729796874311) (lf 129757741613220)) (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 53331750395977) (lf 130857723101360)) (node (lf 7969822190145161560200) (lf 12819325107) (lf 9076798002144061571222) (lf 139104060407996))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (lf 10773348927599370608644) (lf 55531042054213) (lf 140202833862875)) (node (node (lf 112710479126669) (lf 138549740404776) (lf 112710479126669) (lf 112710479126669)) (lf 3984766962290204639244) (lf 936859236700815496) (lf 1108016365720617126)) (node (node (lf 99516071190661) (lf 139654889193596) (lf 99516071190661) (lf 99516071190661)) (lf 33538661720085) (lf 15101206729) (lf 2056403)) (node (lf 121508719763613) (lf 68723839311917) (lf 123709622493337) (lf 3195139))) (node (node (node (lf 13355835527) (lf 3342715) (lf 13355835527) (lf 13355835527)) (lf 56627600613383) (lf 125908377182341) (lf 53332622835744)) (node (node (lf 2951695242168969052172) (lf 1753174) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 7449485359) (lf 5167947789) (lf 1639378441399271468)) (node (lf 5838675991) (lf 846777897163571348) (lf 14430134419) (lf 16712122552)) (node (lf 6375858199) (lf 139101174472885) (lf 8255168603) (lf 3293467))) (node (node (node (lf 22541666230281) (lf 1245208) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277356552) (lf 113812943986823) (lf 15504023779)) (node (node (lf 10403111059) (lf 116561655005256) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 5302181903) (lf 17114718439)) (node (lf 101715631349911) (lf 1116994424494424216) (lf 990909030104334484) (lf 17114816699)) (node (lf 53328528777241) (lf 69823350956079) (lf 139103053766813) (lf 3309867)))) (node (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (lf 1008894837687255184) (lf 106115691389089) (lf 6510338135)) (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 1433773) (lf 468414498119122952) (lf 56631493189671)) (node (node (lf 83417800140907063963435012) (lf 125359358771296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879653521) (lf 12396644407632502292496) (lf 1007715)) (node (lf 102814874558611) (lf 16845856923) (lf 123709622509781) (lf 69827176546366))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (lf 99517145063557) (lf 55531042021381) (lf 140202699612375)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 647245) (lf 57731273498665)) (node (lf 117108525670533) (lf 270245118056103956) (lf 8265082710607389065360) (lf 1728691)) (node (lf 8117414157133615939724) (lf 68723570810909) (lf 136904298930377) (lf 3293443))) (node (node (node (lf 7305658333200028598407) (lf 1179664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338443943) (lf 1630279) (lf 123709890961617)) (node (node (lf 7674638247921714299016) (lf 2031736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 14832738501) (lf 16980484301)) (node (lf 118207768879251) (lf 106115288703145) (lf 5704925252) (lf 2056315)) (node (lf 2214830105) (lf 103915996946589) (lf 14967087323) (lf 3227941))) (node (node (node (lf 79791760533807327459983364) (lf 117657945423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716705222823) (lf 127008023109831) (lf 55531981545509)) (node (node (lf 7748434236364146507923) (lf 126457259802696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055115281) (lf 14027448519) (lf 17114718383)) (node (lf 119309428007063) (lf 4094124083) (lf 51682885648454) (lf 68727732019261)) (node (lf 35736342700049) (lf 11732696719620923932718) (lf 139103322218701) (lf 3244337)))) (node (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 869299194305118384) (lf 69825364451415)) (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 119310502125765) (lf 468430992672604198)) (node (node (lf 99516071190675) (lf 126459138850916) (lf 99516071190675) (lf 99516071190675)) (lf 1378133375302656018) (lf 123709085573265) (lf 811059)) (node (lf 119859250954395) (lf 68723839311931) (lf 123709622509769) (lf 1148555360443678942))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 125906229502117) (lf 117111747322053) (lf 1144037465621479630)) (node (node (lf 96216999387271) (lf 125356405981236) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 1695949) (lf 66527500738633)) (node (lf 7822122132367603810436) (lf 101716973740181) (lf 5704933395) (lf 16712130775)) (node (lf 4228128795) (lf 106115557187765) (lf 9150593986187843240136) (lf 3227913))) (node (node (node (lf 22541666164743) (lf 123154966773776) (lf 22541666164743) (lf 22541666164743)) (lf 126455515504774) (lf 47833655336967) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 15906480269) (lf 139104127590573)) (node (lf 1253401) (lf 136901614280873) (lf 117112149942421) (lf 8523833435)) (node (lf 2214797329) (lf 7084401006900703232156) (lf 14967070875) (lf 3211559))) (node (node (node (lf 110510650499207) (lf 136349643374616) (lf 110510650499207) (lf 110510650499207)) (lf 101716168319113) (lf 963883583378350214) (lf 486445941139456036)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 11215908654132681342992) (lf 14966972615) (lf 131407143362735)) (node (lf 119309428007061) (lf 8254906427) (lf 119311441748167) (lf 68727664902204)) (node (lf 87046201075363972785569808) (lf 139650796044462) (lf 121510330736797) (lf 3178813))))) (node (node (node (node (node (lf 155655) (lf 3277119) (lf 155655) (lf 155655)) (lf 123705863938193) (lf 35738289143856) (lf 9298154428528259072156)) (node (node (lf 92918464454789) (lf 1277980) (lf 92918464454789) (lf 92918464454789)) (lf 828755251310133384) (lf 44535120453701) (lf 129757741858980)) (node (node (lf 46731190542357) (lf 139652204838996) (lf 46731190542357) (lf 46731190542357)) (lf 11879702673) (lf 1712209) (lf 15906513073)) (node (lf 7969822190145161576596) (lf 12685107379) (lf 135804653068439) (lf 139105000063164))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (lf 55528894275589) (lf 1613893) (lf 8523604055)) (node (node (lf 86321394720901) (lf 125355600674856) (lf 86321394720901) (lf 86321394720901)) (lf 3020201997) (lf 119311039013001) (lf 1108016365720846502)) (node (node (lf 86321931657349) (lf 139653412798566) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 15101206733) (lf 2023635)) (node (lf 270233571774644236) (lf 35738221977629) (lf 136903762043033) (lf 9408965512754617893054))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 125907571875973) (lf 53332622835744)) (node (node (lf 26940249612297) (lf 1572928) (lf 26940249612297) (lf 26940249612297)) (lf 3288719399) (lf 5436448837) (lf 68726792429645)) (node (lf 1677910035) (lf 101716973625493) (lf 14698586323) (lf 2039929)) (node (lf 1812127759) (lf 139100906021021) (lf 9150593986187708924056) (lf 3277077))) (node (node (node (lf 22541666164741) (lf 85772107743256) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277372964) (lf 12027736546106405347334) (lf 1859683)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 5436465167) (lf 69826438291503)) (node (lf 13745371906056) (lf 136901614182553) (lf 990910679573217476) (lf 16980599003)) (node (lf 6510092321) (lf 4362592315) (lf 123709890977949) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 35738154827808) (lf 6510338139)) (node (node (lf 110512261111941) (lf 117658213859356) (lf 110512261111941) (lf 110512261111941)) (lf 483373) (lf 44535120453641) (lf 1892455)) (node (node (lf 46731190509573) (lf 136353804124246) (lf 46731190509573) (lf 46731190509573)) (lf 12953460909) (lf 53331750395921) (lf 130857723101360)) (node (lf 3959660571) (lf 12819325083) (lf 9076770979996205891734) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 46734143692805) (lf 123710025162959)) (node (node (lf 112711552868493) (lf 139649252048936) (lf 112711552868493) (lf 112711552868493)) (lf 11879686309) (lf 972888033719779464) (lf 9076870067985174806694)) (node (lf 117108257235077) (lf 32988906012708) (lf 123709085524113) (lf 2056371)) (node (lf 103914386137229) (lf 68723839311901) (lf 136903762026697) (lf 3227907))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 1324083581899038726) (lf 954875284611965060) (lf 6510215200)) (node (node (lf 2951695242168969035784) (lf 1835104) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228243495) (lf 14027432133) (lf 16980484325)) (node (lf 47830433718279) (lf 828761849185206420) (lf 14698569875) (lf 136905708208312)) (node (lf 279240770828025870) (lf 106115557073053) (lf 6376087579) (lf 3244321))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824421) (lf 127008023060679) (lf 15436906723)) (node (node (lf 14161207443) (lf 117661166649416) (lf 14161207443) (lf 14161207443)) (lf 26941189333009) (lf 7449862223) (lf 16040911055)) (node (lf 119307817394327) (lf 1116998273120665752) (lf 990910679573102740) (lf 16846119099)) (node (lf 35736342732817) (lf 8523358271) (lf 123709890928845) (lf 3326251)))) (node (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (lf 1008911880453062800) (lf 106115557171361) (lf 69825498701903)) (node (node (lf 110512261243017) (lf 136349911810076) (lf 110512261243017) (lf 110512261243017)) (lf 1532077) (lf 468418346611163144) (lf 61029808136231)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953460881) (lf 123709085573321) (lf 1007699)) (node (lf 120407060603027) (lf 1548349) (lf 119311441764553) (lf 69827176415294))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (lf 125906229469349) (lf 11953868503918762827780) (lf 140202699579599)) (node (node (lf 3154255887) (lf 116560312827956) (lf 3154255887) (lf 3154255887)) (lf 12684992677) (lf 745549) (lf 66527500755017)) (node (lf 117110136348821) (lf 32988905898004) (lf 1728595) (lf 1126035161941164210)) (node (lf 8117414155484147122316) (lf 68723570745373) (lf 123709622395033) (lf 3326211))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (lf 127004935774343) (lf 47834058006599) (lf 123709890896033)) (node (node (lf 7674638256168252850316) (lf 2064508) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468943) (lf 15906480325) (lf 16980484269)) (node (lf 118207768879239) (lf 106115288703129) (lf 5704925204) (lf 8523849851)) (node (lf 2214830097) (lf 139100905971885) (lf 16846135515) (lf 3260709))) (node (node (node (lf 79791760605864921497911300) (lf 123155503644696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716168335497) (lf 118211393151111) (lf 59930430971973)) (node (node (lf 1220629) (lf 136352864600136) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 14966989007) (lf 16040714415)) (node (lf 88520954912905) (lf 4094124059) (lf 51682885648406) (lf 8389607532)) (node (lf 53328528744465) (lf 140200686117051) (lf 123709890863261) (lf 3326257)))) (node (node (node (node (lf 2508919334607006007301) (lf 3195211) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 29139809902597) (lf 869299194305118368) (lf 6376087639)) (node (node (lf 7379454317793297612932) (lf 1376296) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288703013) (lf 110514274869385) (lf 495453140528185382)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 14027448465) (lf 679987)) (node (lf 119859250946194) (lf 33539064504349) (lf 136904298930391) (lf 1148555360443678910))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (lf 125906229436549) (lf 125907840344261) (lf 1144036915530088654)) (node (node (lf 113809185431687) (lf 126455917625396) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 1794253) (lf 66527500738601)) (node (lf 7822230220957885309074) (lf 103915996995749) (lf 6107619411) (lf 17114783975)) (node (lf 2214780943) (lf 106115557187741) (lf 8265118743802991411352) (lf 3244301))) (node (node (node (lf 40133852209159) (lf 125353990062096) (lf 40133852209159) (lf 40133852209159)) (lf 1384489) (lf 56629748359175) (lf 1013431976714764448)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 1695823) (lf 139104127393965)) (node (lf 18143619768341) (lf 136901614280857) (lf 121510599237829) (lf 8523833403)) (node (lf 4362346521) (lf 9298023808194401697964) (lf 16846119067) (lf 3227943))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 101716705222793) (lf 1035941177416278150) (lf 468429893160960036)) (node (node (lf 46731190509587) (lf 123159530176596) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 16040714439) (lf 140203773255855)) (node (lf 119307817394313) (lf 3959840795) (lf 122610110881991) (lf 8389492796)) (node (lf 88521223381137) (lf 1581121) (lf 139103053717661) (lf 3244349))))) (node (node (node (node (node (lf 141838207991812) (lf 3350935) (lf 141838207991812) (lf 141838207991812)) (lf 123708011454621) (lf 35738289143840) (lf 1826911)) (node (node (lf 110510650499205) (lf 105563585773596) (lf 110510650499205) (lf 110510650499205)) (lf 828759099802173576) (lf 57729259987013) (lf 125909249589412)) (node (node (lf 29138736029701) (lf 123159664394326) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 53331750412361) (lf 15973843152)) (node (lf 7969822186296669536392) (lf 12685107355) (lf 9076798002144061571270) (lf 139104999932092))) (node (node (node (lf 10000375941) (lf 3211601) (lf 10000375941) (lf 10000375941)) (lf 10773132750418941878276) (lf 46734412161093) (lf 8523604047)) (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 7315234853) (lf 972891882211819716) (lf 1071983720075411622)) (node (node (lf 99516339658901) (lf 138555109113976) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 123709085556881) (lf 2023603)) (node (lf 103914654638235) (lf 68723839311925) (lf 123709622493385) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (lf 25841275035655) (lf 125908377247941) (lf 6510329888)) (node (node (lf 2951623176328392572936) (lf 1638472) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228259887) (lf 7315529805) (lf 68726792429613)) (node (lf 47830433718291) (lf 103915996881045) (lf 14295916691) (lf 136905775325369)) (node (lf 4228079639) (lf 106115557138605) (lf 1794139) (lf 3293461))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 468396903785332744) (lf 118211393167559) (lf 6913040483)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 6375989319) (lf 1648378493358686254)) (node (lf 17593863946248) (lf 864792845361676440) (lf 990910679573217428) (lf 16980598971)) (node (lf 18143888220177) (lf 69823350956091) (lf 139103053766869) (lf 3244331)))) (node (node (node (node (lf 9798992004) (lf 3293509) (lf 9798992004) (lf 9798992004)) (lf 123708011454609) (lf 106115691421881) (lf 53332690001999)) (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 483375) (lf 44535120437257) (lf 61029942616135)) (node (node (lf 46732801187861) (lf 138552827412566) (lf 46732801187861) (lf 46732801187861)) (lf 11879686289) (lf 53331750363153) (lf 15973613744)) (node (lf 6107144219) (lf 16845889723) (lf 9076798002144061472918) (lf 69826438225983))) (node (node (node (lf 13221666949) (lf 3277139) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 55530236715013) (lf 140202833862871)) (node (node (lf 112711552966797) (lf 1474612) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 972891882211819656) (lf 66527500755045)) (node (lf 117110136316053) (lf 32988906012692) (lf 14027399313) (lf 1859795)) (node (lf 8117288054694580748428) (lf 33538661785629) (lf 119311307448473) (lf 3252619))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 1324114368627269638) (lf 1026932878649892996) (lf 123710025212065)) (node (node (lf 6493974569610265067656) (lf 1867876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154436111) (lf 14832771277) (lf 15906676941)) (node (lf 5838659603) (lf 846776247694688404) (lf 1744981) (lf 136905708208312)) (node (lf 423372451980984334) (lf 139101174472877) (lf 8255135771) (lf 3178789))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 101716168335525) (lf 118210990497927) (lf 1876069)) (node (node (lf 12013756563) (lf 123158724870216) (lf 12013756563) (lf 12013756563)) (lf 35737416622097) (lf 7449731087) (lf 16040911023)) (node (lf 101715094462601) (lf 1531963) (lf 1761367) (lf 1144052860663316666)) (node (lf 53328528777233) (lf 8523341883) (lf 139103322218709) (lf 3178801)))) (node (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 106115557105825) (lf 6510338127)) (node (node (lf 6198790635083801870468) (lf 138548935098396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532079) (lf 468418346611146760) (lf 495453140528414790)) (node (node (lf 83418980840616371454885892) (lf 138553498501216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959857203) (lf 14027448521) (lf 1007667)) (node (lf 120409073885339) (lf 35738222026805) (lf 136903762043093) (lf 69826371108926))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 125905424130181) (lf 11953940561512800755716) (lf 9371954918371161194702)) (node (node (lf 3154239495) (lf 117659824472116) (lf 3154239495) (lf 3154239495)) (lf 11611185293) (lf 745551) (lf 66527500754985)) (node (lf 117110136283269) (lf 103916265447603) (lf 5839167571) (lf 17114800375)) (node (lf 8117414157133615890572) (lf 95507501207548606221221916) (lf 136904298930329) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 116557896908816) (lf 13745036271623) (lf 13745036271623)) (lf 127005338427527) (lf 56630151028807) (lf 123709622460577)) (node (node (lf 7674638256168252850312) (lf 2080894) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4058562945784431820814) (lf 13758931085) (lf 15906480301)) (node (lf 83573018345606) (lf 136902151184565) (lf 46734747664404) (lf 8389615707)) (node (lf 4362346525) (lf 139100905971869) (lf 14832853147) (lf 3309861))) (node (node (node (lf 84122371432583) (lf 125354526933016) (lf 84122371432583) (lf 84122371432583)) (lf 101716705222821) (lf 127007486173319) (lf 59930162274341)) (node (node (lf 15944596496403) (lf 138551887888456) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 16040730831) (lf 140203773452495)) (node (lf 101715631349909) (lf 8254890043) (lf 47834259308566) (lf 68727664902204)) (node (lf 53330676293657) (lf 140200686117039) (lf 139103322218653) (lf 3162419)))) (node (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (lf 55528894308389) (lf 869299194305052832) (lf 8523604059)) (node (node (lf 24740957921293) (lf 105564391079976) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 119311039013063) (lf 127008828350631)) (node (node (lf 99516339626131) (lf 139653278580836) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 123709085556937) (lf 67076786634802)) (node (lf 1286173) (lf 68723570860085) (lf 123709622509721) (lf 1148555360443547838))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (lf 810742502202318980) (lf 112713432342661) (lf 1843297)) (node (node (lf 113261375774854) (lf 136351522422836) (lf 113261375774854) (lf 113261375774854)) (lf 15906218125) (lf 1794255) (lf 57731139051561)) (node (lf 7822230218758660702340) (lf 103915996995733) (lf 5839151123) (lf 17114783959)) (node (lf 4228128791) (lf 139101174472891) (lf 9150593986187843240088) (lf 3244303))) (node (node (node (lf 40134925950983) (lf 126453501706256) (lf 40134925950983) (lf 40134925950983)) (lf 26940786663461) (lf 56630687948871) (lf 1013431976714698912)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 5436465223) (lf 1135037413527748780)) (node (lf 13745439023113) (lf 106115288604825) (lf 121510599237781) (lf 8255135803)) (node (lf 6509830169) (lf 9298023808194401632412) (lf 9224371956933029675162) (lf 3309863))) (node (node (node (lf 110511187370119) (lf 139648178307096) (lf 110511187370119) (lf 110511187370119)) (lf 6789194545579406164104) (lf 1035945575462789254) (lf 486445941139210276)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 13893165199) (lf 1144045712428351662)) (node (lf 119309428072601) (lf 8254873627) (lf 122610110881943) (lf 139105067180221)) (node (lf 106113677893785) (lf 35738356260913) (lf 139103053652125) (lf 3277117))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (lf 106113677861009) (lf 292768064666468384) (lf 53332690034775)) (node (node (lf 92919001325701) (lf 109961632350236) (lf 92919001325701) (lf 92919001325701)) (lf 828759099802157192) (lf 40136939708425) (lf 1062975421309026468)) (node (node (lf 46730922074117) (lf 125358687682646) (lf 46730922074117) (lf 46730922074117)) (lf 11879686313) (lf 53331750412305) (lf 15973843120)) (node (lf 7969822190145161576584) (lf 16845873339) (lf 8191327264458147414166) (lf 1139548160517701820))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (lf 10773348923201055662084) (lf 55530505183301) (lf 123710025195735)) (node (node (lf 95118293082253) (lf 136350717116456) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 7969930299079227113608) (lf 1108012517094375590)) (node (node (lf 117108525703317) (lf 139654620758136) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 14027432081) (lf 2056419)) (node (lf 103914654638229) (lf 35738221912093) (lf 136904298930389) (lf 3187075))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 117111747289221) (lf 53332622835744)) (node (node (lf 2951695233922430500872) (lf 1736788) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3288719375) (lf 7315497029) (lf 1639370194458083372)) (node (lf 1677910023) (lf 846777897163571364) (lf 14698602707) (lf 16712122584)) (node (lf 4228046863) (lf 106115557138589) (lf 6376087635) (lf 3244315))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277372936) (lf 127007486189767) (lf 194620404039779)) (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 7449731143) (lf 1648386740299874350)) (node (lf 17593863929864) (lf 1116998273120764072) (lf 972894631594852500) (lf 17114816731)) (node (lf 35736342732825) (lf 4362592303) (lf 121510733455517) (lf 3260715)))) (node (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (lf 864779649611399312) (lf 106115691421857) (lf 69825498701911)) (node (node (lf 110511187435657) (lf 125354795368476) (lf 110511187435657) (lf 110511187435657)) (lf 163831125229612) (lf 468418346611163204) (lf 61029808365639)) (node (node (lf 46732801122309) (lf 139652339056726) (lf 46732801122309) (lf 46732801122309)) (lf 12953460905) (lf 12396576851988690042896) (lf 15839396016)) (node (lf 10404369013426366930962) (lf 12550824091) (lf 9076798001593970114710) (lf 69827176546398))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 55531042086981) (lf 140202833862863)) (node (node (lf 918828891648401540) (lf 105565196386356) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 972891882211803272) (lf 57731273498697)) (node (lf 99516339626117) (lf 29140413874196) (lf 15101206673) (lf 1859763)) (node (lf 8117414157133615939732) (lf 68723570810925) (lf 136903762026649) (lf 3260675))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (lf 96218610196615) (lf 1026937276964839556) (lf 123710025179297)) (node (node (lf 7674566190327676371080) (lf 1884262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 15906513101) (lf 15906676909)) (node (lf 5838659591) (lf 846777897163456660) (lf 46734814781461) (lf 16711876792)) (node (lf 1318945) (lf 139101174472861) (lf 549490837693284378) (lf 3195173))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 127007083520135) (lf 59930162520133)) (node (node (lf 14161240211) (lf 125357748158536) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 4058707078566841466894) (lf 17114718415)) (node (lf 119307280507017) (lf 4228358203) (lf 52232641372183) (lf 2072701)) (node (lf 53330676293661) (lf 8523341871) (lf 123709890928797) (lf 3211569)))) (node (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (lf 29140078370853) (lf 7121298999747529801888) (lf 8523620447)) (node (node (lf 7379382255801213173892) (lf 139648446742556) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12483674284) (lf 114912455614661) (lf 495453140528414758)) (node (node (lf 86321931657363) (lf 139653010145376) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 15101206735) (lf 811091)) (node (lf 102265051635858) (lf 35738222026781) (lf 119311441764505) (lf 140203773386943))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 99517413499013) (lf 11953940565911115702276) (lf 1008928926708973774)) (node (node (lf 9961593105863934074886) (lf 123157382692916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 181425459019852) (lf 57731273269289)) (node (lf 6641530511650192507012) (lf 101716973740197) (lf 6107603027) (lf 16712130791)) (node (lf 2214813719) (lf 95509714830349899919622172) (lf 136903761928345) (lf 3178761))) (node (node (node (lf 22541129293831) (lf 117657408552976) (lf 22541129293831) (lf 22541129293831)) (lf 95668787273862) (lf 56630687899719) (lf 1013431976714764496)) (node (node (lf 7674638256168252833928) (lf 109964048269376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 15906611405) (lf 139104127590605)) (node (lf 117657878806662) (lf 101716973658265) (lf 5704810516) (lf 8389615675)) (node (lf 6509830173) (lf 139100905906333) (lf 14967070931) (lf 3326245))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 97318121808009) (lf 127008023044231) (lf 486445941139456068)) (node (node (lf 29138736029715) (lf 139651399532616) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 14027448463) (lf 140203773452463)) (node (lf 119307280490633) (lf 4228341811) (lf 51682885550102) (lf 8389607484)) (node (lf 53330676293649) (lf 105565935583406) (lf 139103053717709) (lf 3309875)))) (node (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (lf 55528088969221) (lf 869299194036617376) (lf 69825364418639)) (node (node (lf 9887797121270329483268) (lf 109962437656616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315267629) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 14027432137) (lf 2056439)) (node (lf 33537051025429) (lf 68723570860061) (lf 136903762043081) (lf 1148555359906676926))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (lf 1026915284316102788) (lf 125908377215173) (lf 53332689952801)) (node (node (lf 26939175854089) (lf 138550545711156) (lf 26939175854089) (lf 26939175854089)) (lf 8707709976289488437388) (lf 14631420108) (lf 66527500509225)) (node (lf 7822230220957885309060) (lf 103916265447589) (lf 12470404365078758055954) (lf 16577781975)) (node (lf 6375612439) (lf 103916399665309) (lf 9150562459341049888920) (lf 3178773))) (node (node (node (lf 13745036271621) (lf 138548129792016) (lf 13745036271621) (lf 13745036271621)) (lf 22542605918217) (lf 56630687883271) (lf 1013431976446263456)) (node (node (lf 5570207763) (lf 125357211287616) (lf 5570207763) (lf 5570207763)) (lf 11745419407) (lf 6376005711) (lf 1957999)) (node (lf 18143619751945) (lf 136902151184553) (lf 119311307415701) (lf 13946306041455445753914)) (node (lf 4362346513) (lf 9298010295745849426076) (lf 123709890978005) (lf 3326247))) (node (node (node (lf 110512261111943) (lf 92369446043676) (lf 110512261111943) (lf 110512261111943)) (lf 828759099802173604) (lf 1035945575865442438) (lf 130307497435301)) (node (node (lf 15944596496389) (lf 126458065109076) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783057) (lf 16040845519) (lf 16040960209)) (node (lf 6789122479188201341064) (lf 4501284810151336230938) (lf 119311441649815) (lf 139104127525053)) (node (lf 123705863938201) (lf 35738221944865) (lf 8265136760400524181660) (lf 3326269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15c2495c4570ae1 0x1e4a496c45d0c1a 0x14d42b9492f8ea6 0x1dcc38985509263) (w 0xfcc1fa82969267 0x24de3898792926b 0x15da49cc4d5015d 0x424196493b8c22)) (q (w 0x24fe1a98348927b 0x18cc2c24941878e 0x1cbc35149438e7a 0x1ca43cc49458e4a) (w 0xb422649478e46 0x1e042b185650d96 0x66a4a4c5430ec6 0x252e0d681b5070a))) (q (q (w 0x324a6c71b0ae5 0x1ca42b2494f823e 0x1d843c049518f02 0x255629a855292a7) (w 0x324abc73d0b11 0x1dda4acc1190252 0x1c8c2c6495b8ea6 0x18ac23285878b0e)) (q (w 0x257622085668b1b 0x404196495f826a 0x24ee0a4893a92c3 0x22724b1c2dd04b1) (w 0x22e24b2c8e306c6 0x1e024b3c8bf0d96 0xd4c44e49698e3e 0x199434a496b86ae)))) (q (q (q (w 0x16bc2db88e892db 0x23cc2d6890092df 0x16ac437496f92de 0x25be4b7887910da) (w 0x15924b8c7610f09 0xd844b24973825a 0x25de365895292eb 0x25e647288e711be)) (q (w 0x25944ba835d114d 0x25962948656914f 0x23ea4bac3c912e1 0x23a24bdc8ed0b5a) (w 0x25ee4bd85b30b52 0x19ea4bec46d00a1 0x1b2c340497f8e2e 0xd7444d4981887e))) (q (q (w 0x21a44c2c8c31307 0x2626235858a930f 0x2194435835f10f1 0x1c4c3c748a7914e) (w 0x21aa4c6c5711317 0x263e4b5886506a2 0x23724c8c4390ac5 0x245a4c9c8d70b66)) (q (w 0x1e0a4cac8f70b66 0x8ac14b49978ec2 0x266e23685869333 0x267646285ad118d) (w 0x24424cfc3590e9d 0x4b444449a18d5a 0x1c941a449a39102 0x269e1828296934b))))) (q (q (q (q (w 0x10824d4c4390ad5 0x14a433049ab861e 0x22b409688c6935b 0x26c63658788935f) (w 0x22624d9c30f0e0d 0x26d64b588af06ba 0x26de460812d1205 0x12dc3f4882f103d)) (q (w 0x1bc414b49b9851e 0x48418e83489377 0x26fe090800c937b 0x13a627484ed1319) (w 0x32276c30f0831 0x1bc4383498d88da 0x270e1e487849383 0x1fae14787b50fd5))) (q (q (w 0xa0a4e2c5410ac9 0x1c6433d49c7809e 0x272e1ea87849393 0x10224e6c765052d) (w 0x49c45949cf87c2 0x15924d1c9a3024a 0x17e425f49d18bf6 0xd5c44d49d38bce)) (q (w 0x132c25649d5915a 0xaac14b49d78956 0x276e368878893b3 0x47c2b549dd8bfa) (w 0x272a4efc4390bf2 0x1cd43a449e18ec2 0x27961ac874893c7 0x279e45b820b115d)))) (q (q (q (w 0x23724f4c30f050d 0x1e224f5c1ff03fa 0x14d42aa49ed8d82 0x266e313899a93df) (w 0x1c124f8c7590f25 0x1d8c2ee49f38d96 0x27de2f8865693eb 0x12fa4fcc6cb0e0d)) (q (w 0x1c6c2aa49fb8bd2 0x1fa63f4828e93fb 0xfe24ffc7350e95 0xa12500c38105ba) (w 0x17d44e54a0384a6 0x281e27d86fc940b 0x12fa504c4d30e09 0x13e42e88a0b89a2))) (q (q (w 0x1772506c65f0cc2 0x1c3a0c9c54b0326 0x15ca507c6d3060e 0x5440064a11926e) (w 0x4940c44a1382a6 0xc3c1424a1583fa 0x7f41e78420942f 0x26fe09a89be9433)) (q (w 0x26a250dc5d30e65 0x46c0064a1d8bf2 0x602510c12b143f 0x14c2574a23811e) (w 0x11242b34a258a06 0x21bc1ad88b2944f 0x28a61ad88ac9167 0x48c0c44a2b90d2)))))) (q (q (q (q (q (w 0x28be21f8684945b 0x12ba3b5c76b0e65 0x28ce21c8a318a3e 0x3251ac71b0659) (w 0x78c3224a3781c6 0x28ee1f584089473 0x28f612b82710e19 0x1c3251fc7610f31)) (q (w 0x210c3d54a4185ae 0x291600287e51487 0x291e1e083d3052d 0x12dc0028a431039) (w 0x2926421881c9487 0x15c2525c7110cf1 0xf5c14b4a4d8c1e 0x17f44fd4a4f8786))) (q (q (w 0x294610e867a93f7 0x3c23d9c7b50f65 0x1c5c33b47b5863a 0x95a52ac55114a7) (w 0x1d443c94a57809e 0x8741314a5987c2 0x29763b1873294b7 0xa5a52fc10d0aa5)) (q (w 0x1d8c3b284bf0db6 0x27ec52787890f0a 0x298636087068db7 0x12fa531c5030e19) (w 0x12743864a658da2 0x11e2533c5bb093b 0x7d43224a69893a 0xd641af88af14d7)))) (q (q (q (w 0x95c39b86050e92 0x235a536c04f05ba 0x155a537c8df0852 0x23344628a718852) (w 0x154c29a88c894e7 0x15ec3a34a758212 0x1cdc5368a7514ef 0x29d61c9841c94db)) (q (w 0x1d9c3a3857b0c6d 0x1cdc27c8a6d0f36 0x29b6434869f0c7a 0x1c1c27886d5097d) (w 0xa5c1388a798e1a 0x1da416e874904ae 0x29b43cc87a10ece 0x29b634f804f0e6e))) (q (q (w 0x29ee38682b10e09 0x95c53ec35f07ed 0x1e643d0876905ba 0x1d242d5847909f2) (w 0x29fe02788f90e8e 0x1e62540ca770f41 0xd7c1fb838d14ee 0x1d2454082dd04ae)) (q (w 0x1d1a1c6c04f14fe 0xe243994a778b2a 0xe2616e835f07ee 0x29fe3828a7b0db9) (w 0x18dc2eb83890e91 0xb7412b879909f2 0x29f43a44389809e 0xb7412b83890ed2))))) (q (q (q (q (w 0xe262b6863d009e 0x29f616b827104ad 0x11e43a38749093a 0x13c1c487a109f2) (w 0x1a7434f87370ada 0x2a0e3b482968713 0x1cdc53683890719 0xe9420543898d3e)) (q (w 0x13c45208a3c871b 0x13c43864a3d88f2 0x29b624e84791483 0x2a16027825705ae) (w 0x774543c14902c9 0x2a2e173840a9513 0x2a143a34a8d8e1a 0x29b2542c69f0e6e))) (q (q (w 0x1a7c0278a8504e2 0x231a542c7370e8e 0x1cdc5428a8f94ee 0x2a460a08164950b) (w 0x2a14549c7370e91 0x2a5623588c4950b 0x220254bc4290aa1 0x140c3254a998206)) (q (w 0x2a763a987729537 0xd6413888c114c2 0x2a7e34f87370e92 0x1a0c550c6c10ee5) (w 0x2a961d287769547 0x1eac0024aa78ea6 0x26cc46147ab8f5a 0x1d4c55387730d82)))) (q (q (q (w 0x1eb654f88d50d3e 0x85410e8aa31239 0x2a7e38d85529367 0x26cc1974aa98212) (w 0x154a4d9c1091552 0x22ac4d98aa98e26 0x4241c487ad0d3a 0x1c1a4d9ca8510d2)) (q (w 0x13c12b82d71542 0xb5c20c4aab8d3e 0x1d4c5554aad85ba 0x26ce1c487ad1366) (w 0x3c2555ca9f065d 0x1ccc006876d0bb6 0xa5419b83430476 0x1dbc12b88ad066f))) (q (q (w 0x133c36e4aaf8e92 0xb5c558c7070e1a 0x1242559c2570522 0x1dbc5594ab58d7a) (w 0x1b0455786829567 0x24ca557c7530ee6 0x1a0c34286c10846 0x230412b8337156f)) (q (w 0x191219bc76f155e 0x15fc19b4aaf8c2e 0x15343a385bb0af2 0x26cc2408ab30c7a) (w 0x1a741c48a850f5a 0x1d2439b804f0d3e 0x14d452643378e6e 0x2ace1c987769367))))))) (q (q (q (q (q (q (w 0x2a542a6863d14cd 0xcdc3a3825705ae 0x1cdc1c48a850f5a 0x112a19bc69f009e) (w 0x151c3b543898996 0x299e0378ab48f5b 0x2a1645884291171 0x58254ac7eb1081)) (q (w 0x10a44624ab58282 0xd644564ab9919a 0x2af626387729577 0x155a55fc1091159) (w 0x94414b4ac181e6 0x2b161e883bf1587 0x112a522ca45051d 0x1c541964ac789a6))) (q (q (w 0x2a9655283a50212 0x1dca3f2c7e5051d 0x19da564c5530e26 0x1bc2484acb8e22) (w 0x207640e84b6959b 0xa5a567c3b9052d 0x2182568c3d1077e 0x1c4c3bb4ad38a1a)) (q (w 0xfda56bc55115ab 0x1b2c3414ad98526 0x2b76159823c95b7 0xd2256fc9fd065d) (w 0x4241974ae18566 0x155c3658ab895c7 0x4243a482710e0e 0x1cdc34f886908d6)))) (q (q (q (w 0x1b2c542855695cb 0x9c444087070206 0x1cdc57287490db6 0x21a4238846b0d3e) (w 0x1b6e39b89e504a2 0xc82542c1091531 0x29c15f40ed81da 0x2b9636c86829533)) (q (w 0x29ca2bcc5790e8d 0x3b42ee89fb150a 0x13c12b829506aa 0x40c2ab40ed8ec6) (w 0x2ba655c888315cf 0x2bae0fa81e91109 0xcd43c289fb15d1 0x1d8c39980ed06ca))) (q (q (w 0x1c1c36886cb097e 0x11ac34f87370af6 0x13c12b82d708e2 0x1a7443486db1526) (w 0xcd638a879281db 0x15e439b80ed0e8d 0x1e9400240ed8e6e 0x3b446945798f4e)) (q (w 0x5240b040ed866e 0x2324228893a866f 0x1e6a076c86901da 0x73c19b469d8ec2) (w 0x1e962d584788db7 0x13c5208a8f11f2 0x1cdc3a380ed0d3e 0x1e9c2b68a6c8f4f))))) (q (q (q (q (w 0x1d1c34f804f05ae 0x2a3c53647a78e6e 0x3b434f804f04e2 0x95c39b87490e8e) (w 0x1d32076c04f0f4e 0x151400647a78b56 0x2a3e224868494db 0x59a574c06f02c9)) (q (w 0x1af41324aed820a 0x1c543bb4aef843a 0x255a579c32d15e3 0xc340694af58c0a) (w 0x2be6224856a95ef 0x1e92577c06f15dd 0x28f23d2c74714ee 0x1d1c3a485a30b6e))) (q (q (w 0x3b434f804f0e6e 0x28f6086895481db 0x1d3257dc081019d 0x4341964afd8b5e) (w 0x2c06079855295ff 0x1b92581c1d70c89 0x13841688b05952a 0x2c262a08588960f)) (q (w 0xe3e1c8838f0e65 0x2bea585c6111471 0xe141ed4afb8146 0x2c36049818887b7) (w 0x1d32587c1410ae9 0xf145674b1186b6 0x2c4e2d78746959f 0x1e8427c8a690e8d)))) (q (q (q (w 0x29f412b82dd1502 0x29e45414a69809e 0x16c43a34a818ece 0x1e6427c8479162b) (w 0x29f453482511502 0x232c027869f0e6e 0x18b44654b1781da 0x2c6454087989633)) (q (w 0x29f45348251162e 0x3b434f804f0e6e 0x29a62d888ca8d3f 0x235439b869f0e91) (w 0x2a062a085668d3f 0x2c5e1d581e70815 0x2c6e31183eb0f25 0x2c7619787190cf1))) (q (q (w 0x1c1a58fc36115f9 0x1d32590c70d099e 0xb7c05e4b238b2a 0x115c3118576964b) (w 0x15d438b8694964f 0x106c17f8ace9653 0x40c4414b2b883e 0x2cbe0818954965b)) (q (w 0x106c21083091269 0x1cac15583469663 0x2142599c2b10f06 0xc0420f4b3583b2) (w 0x2ce605381b4966f 0x161259dc62b0b09 0xd3a59ec5470c4e 0xa5a59fc4210556)))))) (q (q (q (q (q (w 0x10825a0c3bb0796 0x211c4044b438616 0x8fc1a34809904a 0x10825a2c2930636) (w 0x1b8c4dc4b47840a 0x1c5c34c4b498dc2 0x2d3629484ae9697 0x2d0a5a7c5b10e9d)) (q (w 0x14743304b43878a 0x197a5a9c5f116a3 0x18ac32f4b558a2e 0x178c32d4b578a2e) (w 0x11443554b598c4e 0x2d762da874e96b7 0x2c225afc4570aed 0x841a74b098b22))) (q (q (w 0x1ad44784b61803e 0x12c12b4b638d7e 0x1b2c3c14b6585ba 0x2da6311892e96cf) (w 0x27625b5c4570ae9 0xd3c18d89d985b2 0x159a5b6c4210692 0x1c9c3cd4b6f825a)) (q (w 0x2cde49a8b3696e3 0x1e625b9c72f068d 0x1cbc1a54b758dd2 0x2dbe2a08b6e96ef) (w 0x19825bcc2db0f35 0x14a43864b7b899e 0x1ece3d9800496fb 0x1c2a5bfc6270b0d)))) (q (q (q (w 0x2e06180841f05ca 0x2e0e334873f0d4d 0xf8449a8b6911a9 0x2e1e14a83dc970b) (w 0x1a5a5c4c5170e19 0x2b841a54b8b8cca 0x255e316895695c3 0x2e36004800702ad)) (q (w 0x6d25c7c52f01ad 0x199434c4b91804e 0x1e1a5cac4571727 0x1d4c58d4b978ea2) (w 0x2e6e541879a9733 0x159c5cec43f047d 0x14a42564b9f8696 0x2c00381389743))) (q (q (w 0x2e8e2f685648273 0x2e961e683bd052d 0x2e9e148829507bd 0x159a5d4c6690d41) (w 0x1d4c3c84bab8046 0x2ebe2378ba0975b 0x2ec646983ab1105 0x1e843ce86f11505)) (q (w 0x23d41d588869767 0x12dc524880a976b 0x1c9c3434a49886a 0x106a5dcc781176f) (w 0x1e825b6c3c916da 0x246a3cfc79f0e3e 0x55a3d0c8f50852 0xad411f4bbb863a))))) (q (q (q (q (w 0xa449c4027804e 0x2c960238b249273 0x29da2c6c5990b19 0x1ce45914a778e72) (w 0x2dbe2cb8b6e9647 0x28524a0c1251281 0x1fc5014a1586a6 0x2bee0fd8afa9407)) (q (w 0x2c9a5cac6af1729 0xf4c5994bbd8292 0x13a630f84e89667 0x123d8c7b10009) (w 0x1ebc00247a98f52 0x1ebe3f0828e800b 0xa3a3f0c7e3051d 0x1fdc18c428f8fce))) (q (q (w 0xc663fa83188fc7 0x12da3f3c819096d 0x207c25b47f59036 0x12de41084b68fef) (w 0x199a29fc82d0a7d 0x21243af46679062 0x1ebe42287ae8ebf 0x1f9a18cc8450631)) (q (w 0x211c3e747e7908a 0x1ea642387a88f9f 0x1fd23f0c8470fc1 0x210c3dc47f5908e) (w 0x1f0642187c08f73 0x1f6a3e8c8430fa1 0x210c40547db9086 0x204e42188129017)))) (q (q (q (w 0x123e9c83f0fa5 0x20fc1474005907e 0x1f1641787c4851f 0x20323e4c82f0f91) (w 0x20bc40a480d905e 0x20664178828902b 0x1fda3d8c82f0f61 0x20143eb47f7905e)) (q (w 0x1f7e40287de8faf 0x1fca3ffc8050ffd 0x12ec4a447f3900a 0x206e10e8b1c900b) (w 0x207e4a386ef097d 0x20863bd86c10d0d 0xcaa414c21d0cf9 0x12fa416c21d1392))) (q (q (w 0x1b4440f882f8c5e 0x17b42b289510a86 0x20c603e8bae903f 0x151441fc4410019) (w 0x210e2f685650ad6 0x211635f86bb11dd 0x211e18b83151489 0x2126199832d0436)) (q (w 0x14a44a4c43f095d 0x2b84010823e963b 0x110c2574bbf8696 0xc1c1ec4bc18a52) (w 0x1e243c0870f0eca 0x1b3c1ee4bc38d96 0xd3c1a586830636 0x1c125e2c23316ee)))))))) (q (q (q (q (q (q (q (w 0x20ba5e3c6cd0a46 0xaec3c24bc98c52 0x2b841ee83489797 0xd2a5e6c72b0ed2) (w 0x10125e7c233063a 0x4ac0064bd187d6 0x2f561d18bd097a7 0x19ec14f84c71371)) (q (w 0x115c45d4bd78cf2 0x1ba43834bd99162 0x1e7417283f697b7 0x1eaa5eec761147e) (w 0x15dc29e8bdf88b2 0x186c3fb4be18ae6 0x10a447b4be38c42 0xfac46a4be5923a))) (q (q (w 0x2fa6118834a97cf 0x2fae47b86b91239 0x2fb646686b91189 0x2fbe1d283ab1101) (w 0x18bc5f8c5170cad 0x2fd6536897297e7 0x15a25fbc3f5083d 0xac1a34bf98846)) (q (w 0x2d165a2831b17f7 0x106c59982d9052e 0x1dca5fecb6d0842 0x290a5ffc6790e22) (w 0x59a600c5390a6e 0x85433d4c038206 0x15440798717069e 0x1646004c058aae)))) (q (q (q (w 0x3026302858e980f 0x2732605c9fd0659 0xac63c487850562 0x273612382491489) (w 0x2ff2606c7610f39 0xadc11f4bfd8792 0x1cac1a383490056 0xd22607c7890f0a)) (q (w 0xa5a5a2c31b168a 0x105a17fc30905fe 0x18244f84c1187c2 0x304e394858a93e3) (w 0x191260ac0ff02cd 0x18143cc4c178c16 0x18c6034c198dbe 0x301e08181670aa6))) (q (q (w 0x191255ac1cf1569 0x1cf46064c1b8c12 0x3e40a18160983b 0x308631884be983f) (w 0x1ff2611c7650f09 0x143e14c25851e 0x309e017844c8f87 0x4cc2b24c2989a6)) (q (w 0x30b623289429857 0x2642617c5e5097d 0x4d42b24c318bee 0x3d607a87b09867) (w 0x1bc61ac4290929 0x28c04280d6986f 0x30e61f68792810b 0x18c08384310035))))) (q (q (q (q (w 0x51c0b2401b843e 0xc743994c3b80b2 0x248c0aa87610cd6 0x16142c4846b08da) (w 0xed261ec5410b26 0x19941264c3f8ff2 0x1354014844c9883 0x310e09981b50ad2)) (q (w 0x1dda622c5930ac9 0x31261cf8c478eae 0x312e16282c90f21 0x59413280390af1) (w 0x1a408380f90cea 0x14dc28785530aa2 0x20cc41b87e71032 0x191426284df0d92))) (q (q (w 0xa7c0ee8c4d8c96 0x1b7c3854c4f8902 0x208c60b87e698a3 0x51c5214c538a1e) (w 0x307262bcc1718ab 0x31664cb86d3126a 0x59462bc0f918ad 0x10bc629806902ce)) (q (w 0x209262dc4df0862 0xdac1a748258fea 0x29542408c5a98bb 0x7743258645189e) (w 0x1f9c41986c8989f 0x318614f84c518bf 0x192c52a842918b5 0x2f942a84c5b8c8a)))) (q (q (q (w 0x31844cb85371836 0x192c32284df0d82 0x2a5a62dc3c918b6 0x31846268c638a6e) (w 0x192c32284df053e 0x29bc17a8c52989b 0x191426f842f18b6 0x313452a84290c96)) (q (w 0x7746268a550f42 0xa7c62f4c4d989e 0xbe43d787ec989f 0x316e412850e98a7) (w 0x318639f846b0b09 0x316a364c29f0d91 0x319624084df0c16 0xd343928c3d118d))) (q (q (w 0x854130816701e6 0x131433b867d0cca 0x56430b8c650986 0x12fa61ec3c90c0a) (w 0x161c2f28c6788ca 0x15042c98c310aca 0x1ecc4074c69918e 0x31a2635c0170866)) (q (w 0x59c0b280f30282 0x19143028c3d00d2 0x164c2c44c3d8c96 0x1ba451f4c698a82) (w 0x199446788d50e7e 0x319426184c50cee 0x1cf46344c658c0a 0x59446c88e70282)))))) (q (q (q (q (q (w 0x185c632806905ea 0x18143258c4d187a 0x235261ec1dd0c8a 0xf243028c4d98b2) (w 0x317a62cc6450c2e 0x290a632c29f0c16 0x317410a867d085a 0x7240a384050726)) (q (w 0x3194461860b02b2 0x59c0b280f301b6 0x96c462806f0a12 0x191461e8c5909be) (w 0x30f646981dd0c96 0x1b1462cc29d0ef5 0x1b0c2178a5498cb 0x10a41da8ad698db))) (q (q (w 0x208c17c850f051a 0x305c3f387ed0ff2 0x192c26f8c65180e 0xe6462347ed98da) (w 0x137c60b89b8980f 0x1fb41748c070c96 0x315a3f6cc6d18ca 0x3040b381650036)) (q (w 0x137c63687ed00d2 0x182c3fa401b8c96 0x1fbc3ab87730d86 0x137c63282f918a6) (w 0x87c3d540c18c96 0x5941328143028e 0x2074411850f00de 0x192c26f860b0fce)))) (q (q (q (w 0x130c56587728fdb 0xb0c3f648238d86 0x77432588230182 0x1fb630589b88183) (w 0x301c325882309be 0x2026404850e9597 0x319406082e91595 0x1f0c08a40c183ba)) (q (w 0x994620867a822b 0x1fdc62a87dd043e 0x36c305814718d6 0x1434175816702ca) (w 0x6c41180c100d2 0xc8c0ee864b09be 0x85462e401b987a 0x1f0e0ee86448183))) (q (q (w 0xec34c401b8036 0xb241618b8a9597 0x18c0838166987b 0x315e33286789883) (w 0x154c2ab842f1801 0x31be275869498cb 0x1fc2565c0391595 0x130c2194c718f56)) (q (w 0x31d6374870c98e7 0xd3263bc6650ced 0x18cc25f4c79948e 0x265c62685d109ae) (w 0x230c46a83c912e2 0x15046224c4d91a6 0xd343958784988b 0x31f63f5883898f7))))) (q (q (q (q (w 0x1d6c3c94c7f8d92 0x1ba43cf4c8187ca 0x321623586a09907 0x19945654c878dd2) (w 0x322e2a085689913 0x1e3a646c06f0925 0x323e309864909c2 0x3246362829d0ee9)) (q (w 0x1012649c7e70f7d 0x36c08a4c9587ca 0x138e2718648822b 0x1c7264bc02f0019) (w 0x1bc0b34c998cca 0x231c62288c49937 0xe641f18404988b 0x327e2868494993b))) (q (q (w 0x292e3628a4b1921 0x8fa00dc01b1199 0x3842a94c918da6 0xa7c62c40e181f2) (w 0x328637487a298b3 0x328e10f806304d1 0x32962a085931311 0x452653c3e70811)) (q (w 0x99c0b281670072 0x231c0998c449953 0x185c4974c459106 0x32b607981609957) (w 0x1aa2657c6170f25 0x302658c73d0dd2 0x3060b3826901e6 0x6ce0d980090335)))) (q (q (q (w 0x302013c027047e 0x68a060c25b02b2 0x12dc3dd85cb013e 0x141428687ab0f66) (w 0xe406d82190a12 0x9a4133864b0c8a 0x1bc0b281671946 0x172e10a867c813f)) (q (w 0x143c07c87ab104d 0x32ce02c806918ca 0x36c3bb875518a9 0x3040b381650726) (w 0x137c6208c6d1966 0x130c2628a54996b 0x22141ea88e494ab 0x32cc06083930816))) (q (q (w 0x209c2874cb79882 0x14e402c80690f56 0x32dc081855302ce 0x191426f8cb514aa) (w 0x1dca413cc410c96 0x20742a885c90cea 0x38401c87ab1802 0x32cc0b2826904ce)) (q (w 0x3002070c4df1882 0x59413385510072 0x41c24a8a550a0a 0x32ce037842902ce) (w 0x1b9265ac31310a1 0x130c4044cb7907a 0x1f6c126480998e6 0xb2c3f2866518e7))))))) (q (q (q (q (q (q (w 0xa9c20482630cf6 0x202462e82150cfa 0x3040b0806901e6 0x10241f183930392) (w 0x328c12d81590816 0x6c4618c3b09be 0x27a404c6450c96 0x1bc0608ca90726)) (q (w 0x6c65183231012 0x3060348c5a813f 0x594404c14318a9 0x328c411860b0182) (w 0x306325864509be 0x3132411c75b0f21 0xfec32280c10c2e 0x1ecc30584b68183))) (q (q (w 0x59c133803901b6 0x304037850902ca 0x192c32284df013e 0x180204fc01b1946) (w 0x28fa060c56709a2 0x32cc4134c558dde 0xf4c3698996904f 0x27c00d882698bb)) (q (w 0x185c1fd8c4c904f 0x192c3228a5501c2 0x209c04f801b1966 0x1314499401b83ba) (w 0x20dc363409f8986 0x209e15380e18fee 0x2332651c4c501c1 0x307c522401b8036)))) (q (q (q (w 0x3274522cc411876 0x163a654c2ef05d2 0x31d25b2c7a316ca 0x1b043874cb385ce) (w 0x32ee30286449973 0x1a84393872d16ca 0x1cfc12d8cb10dd2 0x32f451d891c997b)) (q (w 0x32fe557891c997b 0xbd442d852d1966 0x211435d86b51232 0x246423588df197a) (w 0x6c42286bb0d6a 0x14546108b649967 0x1c3459087270e5a 0x1cfc65886e90d42))) (q (q (w 0x24d43cd4b6588d6 0x2d94350830b0e4e 0x32fc235873f0dd2 0x1ad448c8cb304b6) (w 0x77400d88450d76 0x28fc3788a468037 0x3252658c97116cb 0xbbc3f44c958732)) (q (w 0x6c4644cb385d2 0xe4c4ad401b91a2 0x330639387a2997b 0xc740908ae1173d) (w 0x15042c74b9f92be 0x33160cf85ce9987 0x2eca663c5370aa1 0x24d45cd4cc9926a))))) (q (q (q (q (w 0x12425cdc30b0602 0x1b046284ccb885a 0x33363748b2098a3 0x3182667c6e91736) (w 0x161a668c5930a82 0xb8414b4cd388a2 0x1c9c3b286a70d42 0x33563c487850da6)) (q (w 0x12b266bc00b0179 0x147c25f4cd988d6 0x13442264cdb8a2a 0x48466ec5650ace) (w 0x1d943c14cdf8012 0x13466f815499c3 0x15042ca85890b0a 0x1bc4624ce38e72))) (q (q (w 0x339e339877299cb 0x1aa2674c4df0c89 0x1b4c3c14ceb8dda 0x552676c297148e) (w 0x33be2c48585009a 0x182c30a85090fed 0xa6432287e9092a 0x2f9c1f183e71766)) (q (w 0x32a42044cf187c2 0x32c437789fa9953 0x220c65488d3147e 0x233435e8cf11806) (w 0x1eaa601c01b0e72 0x30ee61d8c1f1882 0x141428489f1103a 0x300c46a86170c92)))) (q (q (q (w 0x338c4638ab919e2 0x233435e873902b2 0x300e00d8ce5118a 0x230a654c4230921) (w 0x282c2b34c039806 0x32ec6014a0b8aca 0x1e6439386a29807 0x1c9c3504cb18dd2)) (q (w 0x1ba4076879919c7 0xeac3bb4cb19962 0x184c30487f699cb 0x33ce0e4816499e3) (w 0xa5a285c50b0c95 0x192267ac30b0602 0x1ce43a44cf78a1a 0x317449a4cf986aa))) (q (q (w 0x33ee395834a98bb 0x300e00d8cf91805 0x33e60a084510b1d 0x33f6602839315ad) (w 0x300a67fc3130841 0x15044af4c0383ba 0x275c22784aa9a03 0x1a84170825693af)) (q (w 0x14b42564d038d4e 0x8c252407980f2 0x113c2524d05895a 0x342609085669a0f) (w 0x1d1a5fdcbfb0691 0x34362cf8d0b8e72 0x3200dc01b1806 0x1d4c3c74c038a92)))))) (q (q (q (q (q (w 0x34463778a7e9a1f 0x1e6a689c0a90369 0x17dc4a94d158de2 0x6c4644d178da2) (w 0x4cc56883488037 0x346e39a87469a33 0x1e0c5fd8c91068d 0x2aca648c71f0e4a)) (q (w 0xbb46534d1d8ea2 0x329e081855285db 0x102268fc6730aa1 0x11546374d21987a) (w 0x109c36186769a47 0x349e269844c9a4b 0x34a628286150c91 0x1b1c21a880d106d))) (q (q (w 0x154c15380171a57 0x1b0c21789329a5b 0x33a6674864a9267 0x1a52697c2590501) (w 0x1b9a698c4e109ba 0x1ba43844d339076 0x34de35688ce9a6b 0x161269cc6c10ef5)) (q (w 0xa941124d3b8c62 0x321e39e8c869a7b 0x34fe21881070aad 0x1c443d186df0d2d) (w 0x1a8a6a0c7770ea2 0x1cd43c586a10d3e 0x350e1d287748d3f 0x1d2a6a2c4fb08f5)))) (q (q (q (w 0x1d3a6a3c7390b46 0x740584d498b56 0x191200ec0d301aa 0x144c32f4d4b83de) (w 0x353627c847e8a27 0x2cfa6a7c07d0019 0x1e0259fc935078a 0x1b2c11f4d518d96)) (q (w 0x15c26a9c783056e 0x17b42b54d558c0a 0x35663b18d509aaf 0x356e39d86e91735) (w 0x1c3a6aec523097d 0x1b0433b4d5f8d9a 0x106438089969ac3 0x358e34e86f1174a))) (q (q (w 0x1e226b2c6171605 0x2040c44d678da6 0x20726b5c1231ad3 0x24d420d4d6d88a6) (w 0x22926b8cb431adf 0x6226b9c89f0d66 0x2e726bac1830082 0x201c21a4b9d8882)) (q (w 0x2d2c4954d778af2 0x1b3c11c86829697 0x1a8407686a29af3 0x78c308864881db) (w 0x35f633486829af7 0x1a02649c5051925 0x15042c54d7f8cd2 0x2e765ce856a9b03))))) (q (q (q (q (w 0x1c2a6b1cc5d1ac5 0x10a45734d838a06 0xf3c2fd897095cf 0x1cdc33480ec9b0b) (w 0x317e1528c5e9b0f 0x36260a2814b0f65 0x362e40e84b717c2 0x1d22274c4e909dd)) (q (w 0x2072277c6cb12d2 0x11ac25249698fa2 0x10a433d4d8d8b3e 0x364618084189b1f) (w 0x364e2d2843f0ac5 0x27125cec5a51739 0x2e741a54d958b22 0x365e2f68788973b))) (q (q (w 0x102a6ccc5290e1d 0x197a6cdc3a918b2 0x367e2cc8d9d8a52 0x1cca4d5c3511355) (w 0xb42b24da18cd2 0x3a40aa4da38ac6 0x369e0f4864a9b4b 0xd3c1a4831d192d)) (q (w 0x36ae08081609b53 0x25ca6d6c60f1a95 0x166432b4daf8b52 0x11042b54db18a52) (w 0x14bc32e4db38262 0x2f060448bc09b6b 0x1a82650c73b1941 0x1cec37a8db788ce)))) (q (q (q (w 0xd5c119834e9b73 0x2dd639d8b749b77 0x1bbc6dec62f0f3d 0x370639f858a9b7f) (w 0x1e226e1c2b70479 0xc3c50c4dc5879e 0x372604981849b8f 0x1e124c4c73f1311)) (q (w 0xd441a74dcb879e 0x19fc2b44dcd8466 0x374621f85669b9f 0x374e23585291a09) (w 0x1b44683cd051a0d 0x37566cc85290b32 0x1b643b083cd0f05 0x376636b87869baf))) (q (q (w 0x197a6edc3630e99 0x13e42c54ddd8a32 0x16542c44ddf8b12 0xd6c1a44de18e72) (w 0x37961aa83489bc7 0x1d1a6f3c3611a8d 0x169c5d14de98e6e 0x159426885669bd7)) (q (w 0x30606085649bdb 0x10226f7c4711285 0x1b7c34a4df185ea 0xe441c5879c9be7) (w 0x37d61b0874e8723 0x81432e4df78b6a 0x37ee2f5856a9bf3 0x16226fec1db02c9))))))))) (q (q (q (q (q (q (q (q (w 0x161a6ffc585009a 0x78c204447388e6 0x15042ca8dfe9c03 0x166c3a34e038e72) (w 0x12c2c54e058e72 0x382629186609c0f 0x1a7a658c7371961 0xcfc341469f8dd2)) (q (w 0x1b2c368844c9c17 0x383e03581649c1b 0x376a708c3110e19 0xd741424ddb8b6e) (w 0x164c6184e1380f6 0x49c4e84e158a82 0x38662a085971c2f 0x113c70dc515095d))) (q (q (w 0x387e39487849c3b 0x37fa710c1cf0c89 0x1e22711c71f0e52 0x82c32d4b7b96f6) (w 0x147421d84a69c4b 0x389e3168d9e8a3b 0x1012714c3c71b99 0xf244d54e2b83b6)) (q (w 0x38be02180969c5b 0x3c2718c43f0ad5 0x54408c831d0a92 0x16344cd84be9c67) (w 0x38d631686569337 0x107a71bc5450ac9 0x38e617e827f05ba 0x1c2a670c6cb19c1)))) (q (q (q (w 0x54c2394e3b85b2 0x266a71ec62b08e7 0x1f40a9846d0a3a 0x266e07981808a3b) (w 0x1a1271fc5451ba1 0x189c4fa4e418cd2 0x18a43b385dc9c87 0x13cc27a879e9c8b)) (q (w 0x39262a18e449c8f 0x392e39f846b0d51 0x37fa726c20b0cbd 0x167c3a54e4f8a8e) (w 0x15244c44e518e72 0x394e05480d69313 0xd543a44e558a4e 0x39661ea89b09caf))) (q (q (w 0x396e3b083d516cd 0x129272ec5150e19 0x119428a8e5f887e 0x398e10a86889cc3) (w 0x12b2732c6f30e0d 0x7bc2024e6788ce 0x1f427984a69cd3 0x1c32735c1530b0e)) (q (w 0x4ac5134e6d8dde 0x39be3088644944f 0x11ec2c24e7183ae 0x180425e85d11ce7) (w 0x391c3854e759bda 0x4b42cb89c49cef 0x39e62a38588938b 0x1a0273dc72d0d01))))) (q (q (q (q (w 0x1cb46e1c6851b86 0x39fe08d8e3e9cfb 0x1b9a740c6cf0d11 0x17b42b14e83859e) (w 0x3a1e2f689529d0b 0x612744c12d0695 0x18e2745c023005a 0x7545ea4e8d8976)) (q (w 0x8cc08c834a97ab 0x31563178c549d1f 0x1012748c55f0d09 0x134c2274e93874a) (w 0x344274ac4a51a0a 0x300a688c4b90a2e 0x1cfc2c3858908ee 0x8cc18d83469807))) (q (q (w 0x269e17d89a69d2f 0x293c37682fd0e0d 0xbf41424e998f12 0x16dc3a54e9b84a2) (w 0x14d42ba4e9d8e6e 0x13ec022847e9d3f 0x113a750c4a5095e 0x1a82751c02d0ac2)) (q (w 0x1cfc6524ea58e76 0x1ba439d86a8994b 0x3aa62d387469d4f 0xacc755c02f0479) (w 0x3abe3418ead8d02 0x1b2c4d887810e4e 0x3ace1ea88849d63 0x3ad614382d70505)))) (q (q (q (w 0x1a5434c82cf0495 0x3f408787b29d6f 0x151409087b49d73 0x17842a38e428f6b) (w 0xaec1c082969c87 0xc8275dc7850f02 0x36aa19cc0e70672 0x211c1964ebd83a2)) (q (w 0x1cf42a38d3a908f 0x3afe1d887769a77 0xebc3bb4ec18ea6 0x3b160f086489d87) (w 0x17ac4c84ec78a1a 0xcac152877a9323 0x13742314ec9875e 0x188c1f58a109d97))) (q (q (w 0x3b3e29a8b6a9d9b 0x2fa2544c06f1511 0x7542024be9826a 0x3402769c3ab1da3) (w 0xe4c5e84d018b26 0x79c1d584049dab 0x3b660a48ecc9daf 0x19e276dc5ad12bd)) (q (w 0x11ac5c14edd8d82 0x262e4c585729dbf 0x59a770c669190d 0x1b444cb4ee380d2) (w 0x3b9e2f689c49dcb 0x3742774c7310695 0x1a72775c5410b26 0x3bbe3748eed8e76)))))) (q (q (q (q (q (w 0x123a642c6691909 0x1c2264ef1898e 0x351e1ad8d469de7 0x107a77ac59b13fd) (w 0xd6c57e4ef78416 0x1d4c307878e9df3 0x10a435c8cfc9df7 0x3bfe286864a9dfb)) (q (w 0x2e7a675c25119d5 0x1ba45584b9f8a8a 0xd441dc8e969e03 0x3c160f281669e07) (w 0x2b3a783c4830c81 0x2cde6b88b43166e 0x16942f782050cc1 0x7747374d718a52))) (q (q (w 0x39763778e5c9e13 0x2c3a785c5ab1a35 0x1cdc57e4b0f88a2 0x26b62d989ac95fb) (w 0x2c32786c39313d9 0x24c2dc4b0d8b66 0x1e12787c18302fe 0x1ca42b44f118bea)) (q (w 0x3c563788ba49e27 0x2e8a78bc0930301 0x3c662d485ed1c3e 0x29aa78dc4f30cc1) (w 0x16943304f1d8c1e 0x5444c44f1f8a52 0x3c86017844a9313 0x3c8e36885230e1d)))) (q (q (q (w 0x197a5bdc5f116f5 0x2e8a792c2090a5e 0x2772793c5410b22 0x13447514f29879e) (w 0x37862a08de09d47 0x395a73fc5ad1cfd 0x1cec3a44f2b8e6a 0x26262d089889e5b)) (q (w 0x20c258ec5a51639 0x1ab45c948318b66 0x3cbe3568b8a9727 0x3b2798c6ad1911) (w 0x16cc5e040ed8e6e 0x39862c98e609783 0x2012747c3571d1d 0x169442148058bca))) (q (q (w 0x2f363b08bcc9087 0xbb2799c6ad18ad 0x168428e42ed83be 0x30de35e8c368a3b) (w 0x3572667c73b199d 0x7c46f84f358a2e 0x292e14d8a4a9e6f 0x4fa5cecae11739)) (q (w 0x1aa209dc13b0012 0x3a3a09fc6a50e42 0x151466f46a5863a 0x12ac01689d68d53) (w 0x1ad435d891899bf 0x134426a81b09d1f 0x29463328a509e73 0x396207ac0ff01e9))))) (q (q (q (q (w 0x1ca46e740ff8bea 0x39663c2878918f6 0x3cee09983d50bf6 0x128438686f3097d) (w 0x134c11f844d04ea 0x15a41a48297005e 0x1d943b182b70aca 0x31ec3c487290e56)) (q (w 0x17ec09983d51396 0x35ce5b18d729e7b 0x1b9a79fc6ad14a1 0x88c1974f41907a) (w 0x92402c82649e87 0x3d1e2fa88849e8b 0x3d263b185e91395 0x2a5a7a5c66b0e65))) (q (q (w 0x134c3c44f4d8a6a 0x298e36f8a629e9f 0x3c827a8c52b0cc1 0x1a043418f5389a2) (w 0x15d27aac6cb09de 0x3d5e22b853d028a 0x196c32e85290b7d 0x31c663882f68b7f)) (q (w 0x1a527acc07b0019 0x3d763328f5b88ae 0x15c4247853317f1 0x1b4c1e987889ebf) (w 0x3d8e2f884be9ec3 0x169432b4f658bc2 0x16747924f678a52 0xd41254f698c5a)))) (q (q (q (w 0x59406d8c6a9ed7 0x1aec4554f6d82ce 0x51422e8a429edf 0x15927b8c9310ae2) (w 0x3dce4df85690932 0x3dd639e85470b1d 0x15427bbcd770aa1 0x1efc0884f79957a)) (q (w 0xa6c1144f7b8af2 0x35a60948d689efb 0x3dfe0a881190305 0x3e062d4820b0311) (w 0x9f456782511ce9 0x368c0c28415171a 0x1c9404380070312 0x8c41a783c70792))) (q (q (w 0x2fa43988edb025a 0x10541434be986a6 0x4b4118834f010e 0x7b43254e7586a6) (w 0x2e340bf4f838a1a 0x21c5f485971cea 0x9f25f4c353025a 0xc74006804b061e)) (q (w 0x11342b44e758696 0x1db425d85d31f0b 0x174e1dc83c9166e 0x3e1e30b8611121d) (w 0x2cdc74d87411e95 0x5ac2cb85d3159e 0x16bc0b78e750676 0x4b41a98be90b5a))))))) (q (q (q (q (q (q (w 0x12c1878e1282d7 0x2fa40b58545001a 0x12c4d3827c82d7 0x5ac3528233001a) (w 0xee45f4835302de 0x9f41278ace82d7 0x3403d817f082a 0xd4c09686a50466)) (q (w 0x384a0b7c16b17d2 0x269c567800d049e 0x3e1219dc3b917d2 0x1ed40cc84bb0baa) (w 0x2fa4096833b0a8a 0x5ac1e383b90b5a 0x3e1c322416b82de 0x10640e7893502df))) (q (q (w 0xd3c115830f1356 0x165c1a9812d02d6 0x93c13e416b9196 0x2fa4709800c8677) (w 0x105413b81888ba7 0x174c04986a8882b 0x5ac20a8233050a 0x2ac220ac12d06a6)) (q (w 0xa5a2e9c29705c2 0x3403d89a70676 0xd2c1e283b9063a 0x2fa41a9812d069e) (w 0xf241dc85d28677 0xcec135822b0466 0x36a45b78bba84d7 0x614025826b0692)))) (q (q (q (w 0x5ac1a9812d04de 0x1ec50b416b8676 0x4b41a4831d001a 0x10540b58be906a6) (w 0x21320b5c33b02d6 0x196a135c1d703c2 0x17cc32e426f9e36 0x1644742433b8a46)) (q (w 0x14fe2e3853e882b 0x161a2e3c3a90eed 0x161a2e9c04b009e 0x2cf23dac041008a) (w 0x1e3a5f4c73f08d6 0x262a73ac7590c32 0x15ca78dc1490c46 0x118a7a5c1490c36))) (q (q (w 0x1ae42474f89902e 0x24f618a893c9f17 0x3e362928519097d 0x37f27c7c72d0ad1) (w 0xfac7154dfd8292 0x21e42cb890a9c57 0x16542d788709f23 0x1cdc4674f919f22)) (q (w 0x3e5669b88cc9f27 0x1a627cbc5d10c71 0x2dc0e64f9988b6 0x3e760f184049f37) (w 0x24c1434f9f87d6 0xadc15587089f43 0x3e962bc87b69f47 0x1ec43ea407380e6))))) (q (q (q (q (w 0x1cd446a4fa7844e 0x92a7d5c7491f53 0x28fa7d6c7e50fb6 0x23544698faf8e6a) (w 0x3ece30786449f63 0x248a7dac6651b1d 0x1c127dbc7350e6e 0x290a7dcc6d10a3e)) (q (w 0x2d045a34fbb89ba 0x3ef6100841c968f 0x14a47dfc6cb0e1d 0x3d3e2688f4e9f83) (w 0x1e0c3c487630bfd 0x3f1610e832e9f87 0x9fa78acf150d39 0x19827e3c2850042))) (q (q (w 0x4fa7e4c20b0b3a 0x1ed40c04fcb9586 0x1ed44be4fcd82a6 0x3322e9c1530ba6) (w 0x25f604082ff014a 0x3f3e30f84530ae1 0x115c22c8eb90ccd 0x3f4e0ed83369fa3)) (q (w 0x3f56148829507b1 0x288a7ebc1470f55 0x36c7bd4fd98b42 0x1834303881c9fb7) (w 0x3f7e0868af29fbb 0x290a57fc3a315fd 0x16b42b54fe1884a 0x2d6a7f1c4410256)))) (q (q (q (w 0x5242b94b5b8486 0x11423c4fe58c46 0x3fa610e82689fcf 0x3fae351804f0d41) (w 0x3fb640e881308c5 0x2d227f7c1d902cd 0x3fc63c8892f0c3a 0x58a7f9c1d902c9)) (q (w 0x8741994ff58212 0x3fe61ce87e89fef 0x19827fdc12b1f01 0x1cec3cd4ffd841a) (w 0x3e263d98f889fff 0x40063418eab0d01 0x400e0a8811b0309 0x401601680e50019))) (q (q (w 0x37f2803c1db1475 0x17bc32e500980de 0x10562a08414a017 0x40362f685411b45) (w 0x19e2026c04d08fd 0x3f4a807c2a1054e 0xc5c4e650118212 0x10a45285013862a)) (q (w 0x2d2e22b8b4aa02b 0x102a7d2cfa500e1 0x1d543b950178542 0x406e0a48930a033) (w 0x5044cd501d8c0a 0x266e29a89310aa6 0x9a280fc725068d 0x13c703502180de)))))) (q (q (q (q (q (w 0x2e82811c2591c0f 0x13c12c50258b4a 0x40a6027847aa04f 0x3e7a815c7530ee9) (w 0x1ec43ee502d874a 0x854199502f9d6e 0x24ac38b8f5aa063 0x40d63078640a067)) (q (w 0x302a81bc5350aa1 0x49c0c150398212 0x40f603a8186a077 0x11ea81fc21d0655) (w 0x10a42aa40498092 0x410e015823ca083 0x34f633d8d3d0ced 0x1e3a822c3150655))) (q (q (w 0x302a823c6130dc2 0x38aa824c1090852 0x18642b8504b874a 0x1442826c4570a76) (w 0x10c433d4825904a 0x117c5c9504f843e 0xe4c71550518492 0x41561f28822a0a7)) (q (w 0x415e0b380630f61 0x1dd282cc06f0929 0x1e2282dc757073a 0x108c4f7505d8726) (w 0x3a4e0fa8e92a0bf 0x41861f483e50fd1 0x3712831c5351ef1 0x4c457c50658bea)))) (q (q (q (w 0x419e01481b495f3 0x1a5a834c0931741 0xb4434b506b8e22 0x9247cc506d8596) (w 0x37262d08dc89f33 0x40ea837c503094d 0x10a44bf503b83fa 0x2bfc38d8a5e92ff)) (q (w 0x41c608787aa95ff 0x41ce02c814b02c5 0xdc83ac03d04cd 0x36242ba907788c6) (w 0x41e63fa84b71022 0x41ee20583a720c1 0x24c42b8803b1fb5 0x684201507d8a6a))) (q (q (w 0xa843f4507f8812 0x1ec4165836f2103 0x1024205826704d2 0x420e0ad815d0296) (w 0x98c0af90170451 0x117c2ba501784ce 0x3a7a842cd890f66 0x92422f82670066)) (q (w 0xddc1b88402a10f 0x10bc2a843778fc6 0x13942e4881d2113 0x14d484189310aea) (w 0xddc38e80f9020e 0x41c29a87b10f56 0x421e332908701f2 0x1b9a1bdc37b0b9d))))) (q (q (q (q (w 0x9745c58b9309ce 0x20e442086c91e66 0x1864640508b987a 0x2e2c37087e9096e) (w 0x422c3648f3304ba 0xbbc84287b11072 0x41c846d05105d2 0x423e29a908901f2)) (q (w 0xba41778c070fd1 0x424607c81070f62 0x1a5a847d051211e 0x117463750938dce) (w 0x139c6874c6f9ee2 0x425630f85711ee3 0x14d43d58c6f1039 0x12a429485bc98df))) (q (q (w 0x1cec51f50978956 0x3b2c2b850998dd2 0xc8c8438fd2a137 0x41d2847cfd3211e) (w 0x36243d9857500b2 0x15d42728462a0eb 0x15d42729076a13b 0x205c84185351262)) (q (w 0x3e4083853520ea 0x4272841c535152e 0x1ecc40b901b0292 0x427607c81070a6a) (w 0x427684e80591bf9 0x144284fc7550eed 0x116422987b31056 0x30dc2148a5514ce)))) (q (q (q (w 0xbd407c8107213a 0x14467e9908f2106 0x421c84490912119 0x3e4083853520a2) (w 0x421e52a864aa107 0x52c3d586451fba 0x1bc7c44fdd83ea 0x15d40b2860d00b2)) (q (w 0x7d429a8fdd1262 0x41c19185112106 0x12da288cfd301f2 0x5242ba845d1e96) (w 0x420e29a90852112 0x205c25b8c6308c5 0x25c476c88aaa11b 0x4232847c3d50bea))) (q (q (w 0x1b143ba508d8f66 0x423401b8dfca123 0x139484788a918da 0x420c0a489310aea) (w 0x3e408385351142 0x14447e9810310fe 0x1ecc84484b68a23 0x15d401b860d0c0e)) (q (w 0x7d47ee81651262 0x3f4c08380f90a22 0x3d347c445118a6a 0x3f7607c810709ca) (w 0x1f8a759c3c91d65 0x9321bdc71506f6 0x420e13282690586 0x178c846c5f3097d)))))))) (q (q (q (q (q (q (q (w 0x3e47a58c6ea11f 0x4144827908912aa 0x2eb2637c5350cca 0xf4132504f87c2) (w 0x52c02c85752113 0x1f640ae9082a13b 0x42747ee87a90aea 0x3f7607c81070a6a)) (q (w 0x1c741b88319187d 0x154433a86710ef2 0x144446143198b92 0x281430888ca8ce3) (w 0x3acc441834d0e56 0x3418e834ca143 0x231429583c7010a 0x73c42888831196))) (q (q (w 0x984018816503b2 0x41e46c487b305ce 0x2a5c3108215096e 0x234c18c8c6d020e) (w 0x86407982152142 0x255408180f91fba 0xed2042c5350646 0x1ffc3bd87730eae)) (q (w 0x18342a884b70cea 0x234c6368319010a 0x85410c86712142 0x3cc08180f91fba) (w 0x14d480d8c6f12aa 0x303a042c5110646 0x21444d43198792 0x247407f8916810b)))) (q (q (q (w 0x220c72d88d48a23 0xa241264671919a 0x420c7be822904ce 0x1f7e3ef90828513) (w 0x2392295c52b0951 0x3df484e4c6f8bea 0x3f763eb90750f66 0x221447289e111cd)) (q (w 0x10141b981ca93c3 0xba465980b707c6 0x1f643ea8288a0eb 0x9a283cc7a90f62) (w 0x1d5c1da82a1053a 0x41da850cf790ef6 0x1f4c22f909d1efa 0x205c3fc87fd0af2))) (q (q (w 0x31bc4f047d39fba 0x42823fcc8dd110a 0x1ff629a8551098e 0x14c034852b10a5) (w 0x235c3e987f90ffa 0x114446e84b7084a 0x108c1918fdd0aea 0x14ae29a8f4b0aa2)) (q (w 0x14464948511112d 0x273438e8d9b0ebd 0x405c1bb836f0d22 0x3d2c83a840b0812) (w 0x76c61d87bd00d2 0x3e243d887d51fba 0x41c29a857500b2 0x37f4037832301f2))))) (q (q (q (q (w 0x21430886230a56 0x255407c81070206 0x14d40a4857509ca 0x3df41334377a036) (w 0x397425f452b84ca 0x5940ec8cb50fa7 0x16fc84b85e300a6 0x232c46288d5040a)) (q (w 0x15b42a687431106 0x108c2ba845102b2 0x10d426085350aa2 0x15441918fdd101e) (w 0x109425b47f98a6a 0x188c7a585510ff2 0x15d427281030c0a 0xc8c08380f91fba))) (q (q (w 0x5241bb86110a6a 0x216042901b12aa 0xdde00984871aed 0x1022042c0851135) (w 0x1fe66408cb320f6 0x1ff610e83a30665 0x1e524f0cc25076d 0x1ec43f14c258d26)) (q (w 0x171e2e386c698df 0x2164aa8085157d 0x406a7eec1f50c95 0x88419950178c22) (w 0x14c84b50758742 0x42461d49090a0f7 0x129284bc08510d1 0x42862d9909d8a52)))) (q (q (q (w 0x18a425f50a39572 0x429e347871ca14b 0x22fc46089771171 0x1a443ef8666917f) (w 0x114c521466784ca 0xf2421047df8856 0x117412389b8a153 0x31ce63987e4a157)) (q (w 0x172a856c7611b95 0x172e3c48c7b0d82 0x42be007801504d1 0x3092858c9b11199) (w 0x1f943ed908307d6 0x42bc13282e905de 0x309601d800f002a 0x1d844658a051105))) (q (q (w 0x42d63ec9082a167 0x230c3fcc1d50ff1 0x42de2b8803b0f62 0x14c24389931335) (w 0x264e29a85710aa2 0x5c7ed80db216d 0x14d42b8803b0aa2 0x21419189551262)) (q (w 0x42de16887e49337 0x343c4978c490766 0x82c5b650b992b6 0x42ee43488cb06a6) (w 0x42a2175c2eb0fc9 0x42ea854c3530416 0x266c4aa80f3010a 0x42fe85c887aa17b)))))) (q (q (q (q (q (w 0x115c3498d0f11e9 0x1e82860c25d2106 0x14ac3368675153a 0x16cc02990c104ca) (w 0x504105818302fe 0x14d42b8803b0aa2 0x316485b47a19262 0x2454687892f1892)) (q (w 0x256c46947a18f42 0x9a410a834f0726 0x504105817f00a6 0x42e448a50b786a6) (w 0x1f6419187a1216e 0xd4c3d887d50f52 0x15c401d87ab217e 0x266c85e89310a6a))) (q (q (w 0x15c400b803b1fb6 0x14d449880db0aa2 0xc8c4aa80f3010a 0x85c1d083328f43) (w 0x98c16787e49337 0x100c3ca83290742 0x1eac3d88cb307d6 0x154c85bc10f01fa)) (q (w 0x24c429a85710076 0x2144358c8110ce 0x1ec43fc50b98f42 0x36c01d8c251fb6) (w 0x2144aa88af1902 0x24c429a85710f42 0x30963ad8c388ff3 0x1e4c2738759096d)))) (q (q (q (w 0xa7c1344c398f2a 0x42fe52789b0a17b 0x85c46f87e50582 0x235a860c5f5043a) (w 0x43048418457135a 0x27ac2fa8993184a 0x14d42b8803b110a 0x42da4c9c10d1262)) (q (w 0x1eac4c990b79902 0xec07e87a90fb2 0x43c49885350ae2 0x1d6438e499392aa) (w 0x10a421287df1fa2 0x2372860c0fd0a6a 0x1fe44aa8993216e 0x14d42b8803b2172))) (q (q (w 0x10a483c47f99262 0x1e844564993802e 0x21b483d90828f43 0x1d0c10e8a971e66) (w 0x87433e84230a9a 0x17d41e789b110ea 0x3f408787a90fb2 0x43443190650d82)) (q (w 0x1144042856d12aa 0x24c429a85710076 0x6042d98ab8a0cb 0x1b2479950798416) (w 0x41e4029908304d2 0x15443368839085e 0x1b263b78535043a 0x42c283dd0a1110d))))) (q (q (q (q (w 0x41ee83d83cf0bea 0x43422884232182 0x1f6436483270aa2 0x3ae407e810f0f52) (w 0x14d42b8803b01e6 0x420a858c9310282 0x41ec85bc48708ae 0x1b2408684510846)) (q (w 0x3f408787a90fb2 0x15c401d80f31d72 0x154449881410a6a 0x1b264aa85352162) (w 0x419283dc0c91f49 0x232c3d087f90d92 0x139c2e7881c8d93 0x24bc6878f79038a))) (q (q (w 0x3f43d588d30ea6 0x15c401d8955021e 0x1b243d089310a6a 0x1e8600b85508d93) (w 0x14d458187f9a0fa 0x4196364808512aa 0x42c63ad836f0f25 0x19040de84c31871)) (q (w 0x255475c85510c8a 0x24c429a85710076 0x2ae2364c6c920ca 0x3a92832c8d512ee) (w 0x9a285cc6e90cd2 0x32cc17690b71f4a 0x1ea43d887e50fb2 0x1002861c03b0f56)))) (q (q (q (w 0x99c1f38fa503be 0x1ec43d58cb30fca 0x7fc4d650c5939a 0x220c1e788c2a18f) (w 0xbae17882eaa193 0x4312178c6cb0d11 0xc541928cb30552 0x3d1c46e50cb8f62)) (q (w 0x232c83c88c29e8f 0x3e94132507990d2 0x1eac3f282eb0586 0x41161ce9044a19b) (w 0xa341ba8c990499 0xf8c1f387e49933 0xb347d28266a19f 0x67c3f281cd0166))) (q (q (w 0x433c0ea8401072e 0x428446244018f56 0x115c2438992a1a3 0xecc1cf87e49327) (w 0x74c06481c30346 0x9a41318fa5048e 0x428c465439f8f56 0x932851c8690846)) (q (w 0x32cc131840307ce 0xdfa126c315064a 0x102a869c6e720d6 0x1a440ef871d064a) (w 0x435613482631f4a 0x433c3ae8cb30805 0xc9c194871d0fbe 0x3f4421290b7042e))))))) (q (q (q (q (q (q (w 0x1f643d887ab0a6a 0x434a86bc10f0f52 0x1014146825d036e 0xca486790c50806) (w 0x36c3d58217064e 0xe841ca90c2a18b 0x4314865832b2187 0x12c426384c91f12)) (q (w 0x36c08790d71aee 0x431601d8eb91082 0xc541268cb321a9 0x2a5c861832b0e2a) (w 0x14d42a890c5043a 0x43c3d487d90f62 0x732126c0db0076 0x732861c2cb059a))) (q (q (w 0x430c13182c7058a 0x43141f88f9aa18b 0xb140fc81cc9f37 0x322163c2eb058e) (w 0x3e9405982d5037a 0x1c7434782c704ce 0x1d7c4e687e5031e 0xec3d587cb0f8e)) (q (w 0x6dc83d82668167 0x1c741bf86910386 0x6ec06342d58076 0x32c05b40c783f2) (w 0x1a5c12f80c7039a 0x1ef416a871106fa 0xec7c487ab0f96 0x1a4413340b7851a)))) (q (q (q (w 0xde4064871d1f4a 0x1b9c05b81bd038e 0x2de146803b1f12 0xdfa065c28d2125) (w 0xdfa0dbc1bd036e 0x6dc06281c70386 0x984065871105f2 0x2cc14680b704ba)) (q (w 0x273486682628167 0xbac0fc8f9a816f 0xc940c780b70552 0x1f1c3de8801062a) (w 0x98a062c7ab0f96 0x1d7c14e871d0d22 0x2fc0e640cb876e 0x3e9413180c38186))) (q (q (w 0xdcc38e86670d22 0x430a0dbc37506de 0x1f941638267018e 0x28438e85cd0eba) (w 0x42dc3ef8217064e 0x121c2418fd1084a 0x1f2c3dd810d0a6a 0x43c3d487d90f56)) (q (w 0x2ca050c0db0076 0x85c19383290ef6 0x3e243d587f11082 0x32a059c0db0076) (w 0x1eac3fd80b7075e 0x2cc062832b036e 0x130c26384c91f12 0x2846bb84b10966))))) (q (q (q (q (w 0xec0878eb90aa2 0x14d42b8824d01b6 0x41e2050c10d1262 0x19b484180b380a6) (w 0x15440798141043a 0x43c3d487d9049a 0x15c401d86c90142 0x2144aa893101b6)) (q (w 0x2cc13440c58a6a 0x19b479980b7053e 0x15440798141043a 0x284087824d1e9a) (w 0x36c2b8803b0d92 0x14d404289551262 0x30c7d240b3818a 0xdbc1b98a5b04ca))) (q (q (w 0x2cc18a832b1932 0x1f64050821d1e9a 0x1b24042810f0f52 0x15c401d895501b6) (w 0x1542050c9310a6a 0x1012059c5351326 0x10048678cb3072e 0x30e0ea87b10f56)) (q (w 0x31617783a70815 0x36c83e81d50186 0x24c429a85710076 0x36c04280b30f42) (w 0x14d42b8803b12aa 0x68a061c0a11262 0x3e940e980c90386 0x1d7c38e869104ce)))) (q (q (q (w 0x130c3f1877b1f12 0xa9415184b10966 0x8a46bb828b0542 0xec3d887d50f66) (w 0xb4c0e981cc818f 0x99c5c58fa505a2 0x12d40c68f89139a 0x428a065c7ab0fca)) (q (w 0x14d4063866d08a2 0xe4c4b38996818f 0x70c46981a32176 0x13247c480c9073e) (w 0x74c6bb84b10986 0x230c01d82691f4a 0x19b483c41b791aa 0x31c1348053036e))) (q (q (w 0x19b485140c78282 0x1f542288f7d036f 0x199c38e41bb8f62 0xbac62c8fa50ebe) (w 0x1eac3d987e3219a 0x1fc417c41c38f62 0x2fc33341c78f56 0xdc41ba81cd0e3a)) (q (w 0x71c0e981a306de 0x70c145828d0316 0x6dc6bb84b30992 0x2cc2a880c70376) (w 0x114406d80f320fa 0x24c429a85710076 0x255436480850f42 0x28606180a10a6a)))))) (q (q (q (q (q (w 0x3312059c4c70ef5 0x2fe29a909f0eaa 0x14d42b88f070aa1 0x35dc26186408187) (w 0x154c2a880db021e 0x24c429a85710076 0x190a061c0a10186 0x264c6bb81d70986)) (q (w 0x41f401d801701b6 0x24c42a88571002e 0x255405080850a6a 0x14d43fc40c38186) (w 0x62e1e48b66818f 0x6de134908b2105 0x234c3b090c90f05 0x3b2c79986c111aa))) (q (q (w 0x6dc7d281e10c86 0x1ea43ec8817043a 0x3ae452f86c90076 0x154c08780fd1472) (w 0x2a5c2b889310076 0x2140508551085e 0x427a0dbc0c30a6a 0x3b2c05b84b7073a)) (q (w 0x2a5c32086c509ba 0x205c0db893317fe 0x154c0878eb901fa 0x87449885710076) (w 0x30c05080850a6a 0x27480781a2836f 0x63438e875d0196 0x143c332908b06f6)))) (q (q (q (w 0x190c26e8ecb096e 0x20ac40b87b103ae 0x239204ec03b0f66 0xd3a065c8af18f2) (w 0x1b2404e418d86a6 0x41f421780a1152e 0x15c406185510862 0x24c406d80850a6a)) (q (w 0x3eea04ec1b712aa 0x31c3208431017e 0xec04e89330aa2 0x14d449880db0ae2) (w 0x255406180a1010a 0x25dc466409d836e 0xe4c8188bb88143 0x1f7a05fc6cb1362))) (q (q (w 0x26ea061c42508b2 0x1c845d98a3f0702 0x1b2c17886810566 0x18140d1c76116ce) (w 0x14d42a888cd0846 0x15d40a78eb8836f 0x14d421280c3096e 0x16cc6ce41bb81fa)) (q (w 0x188430d81ba8387 0x70c47a85510377 0x2254302853503fe 0x184448a41c7821a) (w 0x25540db887b038e 0x12fa0dbc085013a 0x1e0428b81c78ec6 0x17d40ff833b0cba))))) (q (q (q (q (w 0x7e47c3891683f3 0x24a448e88970d96 0x255408681b710fa 0x27430280850ada) (w 0x7e62fa90c6836f 0x53c2ba80372111 0x186c25b8eb90453 0x10bc126c5350c42)) (q (w 0x255429a8551043a 0x2720dbc1b7013a 0x15d20dbc1b70c46 0xeb41994261829e) (w 0x1ba47ff428d842e 0x1de4263824c8547 0x154419383250e2a 0x1b1a154c9550a6a))) (q (q (w 0xb4e3bd82c7898e 0x1cec33486e90d45 0xbae194877a85ab 0x15d416681bf0191) (w 0x420c231826300e2 0xebc3f480b7219a 0x1ec4175832b073a 0x1ea43ec85790f6e)) (q (w 0x12c426184c70992 0x203c40b81bb086a 0xaa407e810f1d72 0x292205bc9550a6a) (w 0x1dea064c10f0376 0x10d440688370d8e 0x137c2ba80330926 0x85c08780c909ca)))) (q (q (q (w 0x2cc29a82290652 0x2dc1148329213e 0x2740db89550a6a 0x2ce29a8551010a) (w 0x874636824d12a9 0x2ce0db809d0166 0x15d45b584870511 0x3262df8872816f)) (q (w 0x1f520dbc45904c1 0x124c2958435101a 0x137c2ba80330072 0x15d2126c00109ca) (w 0x116402e852b0072 0x9343fb8a490faa 0x284288424d8002 0x17c462a84be84c3))) (q (q (w 0x93452142898bc2 0x2592154c61b0c42 0x21f448b88f7132a 0x3ec15484250142) (w 0x234c00b853504c2 0x1f7405b40a18c0a 0x93452480db0faa 0x188400b82a917c6)) (q (w 0x68c46640b78c36 0x12fc27d87048347 0x178436585292142 0x21f448e891711ee) (w 0x2dc26084250346 0x234c30285350142 0x14d42a888ad0846 0x68e39386808143)))))))))) (q (q (q (q (q (w 0x282126c1c31189 0x2cc04e80850c46 0x28604e861112aa 0x98639d86f7147d) (w 0xd4c1058b3f0835 0x96c308809c8553 0x67c0d081ca859b 0x72e1a98868833f)) (q (w 0x2b3a175c2a70d8d 0x82c154841f05b6 0x82c126432786a6 0x109446188691196) (w 0x181404280b3016e 0x1544166825b013a 0x82c446424d8a6a 0xc9c3cf437183fa))) (q (q (w 0x9344aa4327967e 0x1dec26380b6849b 0x27429a83ab0aa2 0x936126825b0166) (w 0x232a1b9c14f1fb5 0x1144211886921a2 0x2dc21283730aea 0xb3404280b3013a)) (q (w 0x96c2a88017049a 0x28429a85530a6a 0xcc2ba40a184b6 0xb1483b40b784ce) (w 0x41440a7819f0aea 0x26e440987ab016a 0x31bc38e40b5903a 0x406433a866f0452)))) (q (q (q (w 0x2d43bd419f8b92 0x1eac11482190cea 0x67c3108c49103a 0x3ec12d809d0166) (w 0x28454b8c6d0216 0x2d662485350aa2 0x98a0cfd00f0769 0x3fb485589b9187a)) (q (w 0x8a47ed857509ca 0x1dec3ab86750d8a 0x2cc04e909f0eee 0x2a5c636825b010a) (w 0x28429a85510862 0x1c743ab819e8433 0xc06e8fed0cca 0x1f043ff85750222))) (q (q (w 0x67e40e84b706e6 0x8a438e80dd1ef5 0x172480c86750cde 0x934310819e849b) (w 0x27405980850432 0x2a5c63680b504b6 0x28429a85510862 0x30fa05ac5350aa6)) (q (w 0x1c4133419f8f5e 0x26e43dc8cb305da 0x3fb4855881d0fee 0xc06d857509ca) (w 0x139412280b680e3 0x1f143f387af1966 0x1c40888f7b0f7e 0x86421883a9049a))))) (q (q (q (w 0x255454b8551180e 0x2cc04e80850a6a 0x2d412d80a118da 0x98c16587e480e3) (w 0x8a486687ab20fe 0x3ec08586750d8a 0x255454b85510ef6 0x14d403883ab1892)) (q (w 0x96c05a80a1010a 0x21638a877480e3 0x233a038c07111a5 0x3ec3d590512132) (w 0x154c16686052166 0x10bc310881d0862 0x186c05085350aa2 0x1c446a825b013a))) (w 0x188c12d80b3115a 0x38c25b013a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(13,8412530502476195242009),(14,515044718053547161499015979150),(19,37887460549781589250162963966414004372),(36,1035941177416278159),(38,1035945575865442455),(56,544992735355641897),(57,21762140573662811898560516),(60,972888033719361671),(66,68726724984883),(79,68725181653069),(95,9335083946571133788180),(96,623989487689483388551901184148),(97,27204041057644087159070738),(98,292758717542432797),(99,28412966877247168575635477),(100,5030587293581873214100217961119768),(101,475422778704764485921533329460),(112,4021840617514677665836),(118,1121527164602957921),(122,1823973793681547270),(127,1139536614907093149),(138,25389360799404313821626372),(156,954848893111279751),(157,954862087519273109),(159,130857387475110),(181,8265100717857529208985),(183,139652338819104),(197,1139548160047718581),(198,7121289988698641997972),(201,9224371956933029240979),(207,19345063877848428137775132),(209,138004548853956),(217,544759510679549845812714504325),(219,47834259333127),(221,28715198332162373493104661),(225,1013431975439237273),(227,139105066926284),(229,106115288703000),(252,1139534414273028249),(276,3837314625581896466439),(304,1148557008704356527),(309,85771571437601),(311,1013430876934627488),(324,1148557009711014109),(326,238715522013962260),(327,220455974060076),(337,140204511649982),(340,77077322904563873509220500),(344,1139531664621707438),(355,1639370194458026028),(361,13429792690594187280428),(362,140203236565158),(373,1639370194458083389),(374,4362461201),(376,139103590449316),(383,106115355779217),(396,76472970796820940098805928),(403,5172571589051358639816472744108180),(410,69825297104947),(411,47830903496724),(412,102266997989525),(413,1013431975707672733),(440,869283249036984348),(441,26296055164115835592810500),(443,30225949715258441121996806),(452,954878033391034500),(454,562985691106377760),(455,1108009767241474203),(456,1148553159809392795),(493,9298023808193998979227),(522,1139534415213011140),(569,8191327264457945718919),(590,1071976021816303792),(603,224306412503116),(625,436900846203305999),(628,38387453479846891496267846),(630,869299194305118377),(631,1139547610292125880),(645,53331481591825),(649,8302034751047723458720),(654,8449622213886123122823),(661,722988418703555085364703068164),(671,14757823148216879308818),(700,213856219611140),(707,999917878962077846),(710,1013428127551529110),(739,110016861820448766920589377),(741,626464157735272228321751769156),(745,67103352950436192794558599),(824,1139510219983585308),(846,1148557009711120574),(847,140204444541154),(850,1031423831812808851),(852,8412688192242479177875),(877,88516524711956),(949,9076816018191502762162),(975,140203706269886),(978,9187586551327504261254),(979,1121531561441304760),(980,216055242866692),(981,218254266122244),(982,9076816018191838306482),(983,213858904293420),(984,222652312633348),(985,224851335888900),(986,999917878961578119),(993,6510329881),(996,3318043),(999,3219749),(1000,3252517),(1001,1148537765438759088),(1003,3350821),(1005,3252519),(1008,216057927548972),(1010,217707194990636),(1011,213861052039244),(1012,222105241501740),(1013,224854020571180),(1014,29319956358351318570876972),(1017,3350833),(1018,216060075294796),(1019,222657145061452),(1022,3726535066004918345748),(1026,1139531116745236680),(1028,3320765255821773955076),(1029,3252549),(1030,3318085),(1034,3318087),(1036,3318097),(1037,3984965149811403989012),(1038,217709342736460),(1039,9408979012007151444116),(1040,8449626707037906772028),(1041,69826370846779),(1042,3542180230654153293840),(1043,4021840617514677665853),(1044,3984965149812410720297),(1046,3837377668281373466665),(1047,1148541615004664012),(1048,1040455222470844551),(1055,959377234770149510),(1057,9335065928324669931654),(1058,1026930674324283433),(1059,18135842856281024290144260),(1060,18135842856281025699545094),(1107,833231906056503320),(1113,9187433413538822389784),(1119,8117378109642684268596),(1173,463922444504809545),(1174,463924093772251215),(1175,69827377741886),(1176,51682885672982),(1177,68726255427661),(1178,140200686117036),(1179,69825297276990),(1180,108313439240333),(1181,53332152991769),(1182,382838957635182617),(1183,7121289988699581522068),(1184,869294245831483545),(1185,9408812373322977894598),(1186,130857387319462),(1187,140203706269907),(1188,8449581680390435315848),(1189,66498963579883003948712076),(1190,51682885394454),(1191,959353042293014660),(1192,9335115471769868869780),(1193,140204713017564),(1194,5839167508),(1195,9408852906269715611798),(1196,99516071190662),(1197,8523849788),(1198,7969952822025367224453),(1199,7969952822025367494789),(1200,270245118056046617),(1201,126456656355462),(1202,1013431976714764489),(1203,1067452076055625780),(1204,161084493905996),(1205,833265447134036008),(1206,495453140528439366),(1207,977347095474798616),(1208,140204712886460),(1209,8117540287063797440665),(1210,1148557007965921461),(1211,140204712960220),(1212,8117432152838212714560),(1213,977365238222061640),(1214,477901076598062975933941399685),(1215,3837377677628765970468),(1216,1139536614974464201),(1217,106115288473640),(1218,101715093749800),(1219,101709120864280),(1220,1040449724912705683),(1221,572017632124526614),(1222,968384434159108228),(1223,833265441161150488),(1224,8302007727800893153481),(1227,140204713017532),(1228,837769048171552933),(1229,292763115857453076),(1230,119307279958088),(1231,136903694655657),(1232,8412724170455587283040),(1233,689132662241525788),(1234,1112492474403037332),(1235,106115355779241),(1236,8117540287063462060180),(1237,869298094323605664),(1238,1013430875927609497),(1239,84122639433780),(1240,139103590645948),(1241,572010484829167686),(1242,833250047998459944),(1243,9371635122109512581172),(1244,3320765255823988736044),(1246,959370087072440467),(1247,117110136283270),(1248,140203571675311),(1249,1139548159443738805),(1250,990910129817165977),(1251,7342632896587577229447),(1252,468429891147554852),(1253,1139548159443640477),(1254,31131979875570177766735876),(1255,105007722922016),(1256,9335025395928627650708),(1257,121510330744989),(1258,101715093651496),(1259,68916741666347340694356100),(1260,105015844151461),(1261,139102986543292),(1262,139101979771037),(1263,7969952819276588228755),(1264,37479061866046405432672284),(1265,17114800312),(1266,136905707921577),(1267,6641553030194527731764),(1268,869295894495002760),(1269,725165861937872960),(1270,139102986403949),(1271,47834460618772),(1272,69825498669118),(1273,139104194699472),(1274,9335052421375286984858),(1275,9335065933273479381197),(1276,139104194699440),(1277,139103053660317),(1278,46733808001044),(1279,140204444418232),(1280,139650796069031),(1281,8523301086745796616327),(1282,1139548159779184797),(1283,1144045712428294318),(1284,130855844028613),(1285,8043753310768959438996),(1286,8302007725051375820960),(1287,139102180974761),(1288,572008835561537558),(1289,118207768879236),(1290,7969862734086948462728),(1291,869295894495019144),(1292,9334921797191997825177),(1293,9076816019291618558130),(1294,7969952819276588228756),(1295,959350843269759108),(1296,117108257235078),(1297,65289410570967669760229521),(1298,972888033584619529),(1299,8449581680390569140357),(1300,136901614051380),(1301,136901613223960),(1302,65288783381671362859958405),(1303,1031448573777617060),(1304,972890232944361608),(1305,972894631259349128),(1306,45633759518740),(1307,83023128215684),(1308,6510329921),(1309,69823350833184),(1310,47834460495901),(1311,1148557009711120606),(1312,130855776870576),(1314,25691813696313195137073177),(1315,139100905971886),(1316,30226466255621554296102916),(1317,563007134804353069),(1318,572010484829143110),(1319,139100905914525),(1320,3837386693623106936873),(1321,486445941139333188),(1322,468429892288651341),(1323,109413085282471),(1324,138001528119390),(1325,3837377660034230853670),(1326,9335160511064878760114),(1327,46734747541533),(1328,15973351533),(1329,11812069457),(1330,139104127500494),(1331,3726571104149598183449),(1332,136903761928288),(1333,53332622712857),(1334,117112149426308),(1335,8412616123095850721344),(1336,55531042054164),(1337,125357748035604),(1338,869299193499615293),(1339,16711868629),(1340,1071976571437711533),(1341,15973613741),(1342,101716705206406),(1343,1135037963283595468),(1344,972895731307806868),(1345,140204578291884),(1346,810733700538114069),(1347,47830903496712),(1348,436896997510029337),(1349,97311141625888),(1350,1071971064886034464),(1351,1031448573777313925),(1352,83015275585544),(1353,16711999672),(1354,201764276387884),(1355,55531042127945),(1356,71333560125763489279221905),(1357,14026547232),(1358,8523849836),(1359,5704671252),(1360,15905824890),(1361,1031448570488660090),(1362,562996687028002841),(1363,69827377504309),(1364,8255086612),(1365,46732801245204),(1366,869298094524981415),(1367,8523620384),(1368,1135037963283333292),(1369,12684599418),(1370,88520819679252),(1371,1031448570488660053),(1372,125357748035653),(1373,136901614182452),(1374,68727664648261),(1375,98961750958101),(1376,9999917124),(1377,1040433780048076967),(1378,8523247041900530950301),(1379,1067469673342738564),(1380,68726725189652),(1381,468430992672219143),(1382,3837251568591855493145),(1383,106115557138606),(1384,103915996954781),(1385,9371594577066536345673),(1386,8389287996),(1387,68725181546556),(1388,105565935485101),(1389,139103590695076),(1390,851279296895164548),(1391,382843355278901268),(1392,828761849185280148),(1393,382835108740366361),(1394,1139536614974136484),(1395,454910296507785241),(1396,328785314934104086),(1397,864776896871931929),(1398,238708374114467845),(1399,3726571094801937383449),(1400,8389099571),(1401,68723503702036),(1402,9408812373322977427551),(1403,7674624745369370738828),(1404,8449599696438547423365),(1405,7674552683927042113669),(1406,1121523315103957145),(1407,46733606690845),(1408,9999917138),(1409,6510329885),(1410,4095636594410358423596),(1411,4095636596059961507884),(1412,9076811516241478590614),(1413,6510272577),(1414,68009493773195773224362132),(1415,109411541114962),(1416,1121531561642467481),(1417,136905708183705),(1418,136905708282057),(1419,562985690770677785),(1420,140202699579488),(1421,69827176357953),(1422,1031448024021803144),(1423,1121531561441239193),(1424,15973589168),(1425,136903627808952),(1426,13825794191),(1427,572013783363952662),(1428,4058752127208035762198),(1429,7121298997548305088657),(1430,85767611424789),(1431,47834460299289),(1432,9408708775686396182673),(1433,1139511872942645421),(1434,9663946777),(1435,1148524020201070752),(1436,66497856833787026402869393),(1437,74357239914028594649227462),(1438,9076811514592278274246),(1439,77076142303933757819977876),(1440,106115557081245),(1441,869295895300382880),(1442,8412562077158187901096),(1443,8301904129064263073949),(1444,38387490413869084560539692),(1445,3837386689776091471910),(1446,1013428676904648840),(1447,136904298799288),(1448,8302025743848334500000),(1449,9335065929974206242976),(1450,1013431976446255264),(1451,1013428677844263072),(1452,8302021240249377882269),(1453,9076870067985173766183),(1454,136904298659993),(1455,463922444504735766),(1456,846777897163235461),(1457,1035937873579024425),(1458,9408979023552425992373),(1459,139105000005820),(1460,69827377684542),(1461,463918595878494230),(1462,9334921797192333394068),(1463,968391031027835033),(1464,1148553160883462334),(1465,1022420481855627428),(1466,140204511650014),(1467,1022418282630906004),(1468,9408965512751396298927),(1469,9335065929974206136480),(1470,130856984846512),(1471,8302021240249378193558),(1472,8707800057628622971040),(1473,1040457422433992870),(1474,869299742986707031),(1475,9298023808193663434908),(1476,130856984895664),(1477,495453140528439334),(1478,14362534021),(1479,8301827554674377588872),(1480,66497856797758229383905413),(1481,544992186539229222),(1482,463926292795432998),(1483,1139540462862303355),(1484,69827377684545),(1485,1148553160883183793),(1486,4564086918821627727067571132104852),(1487,65289853477490068022427795),(1488,1013428676904665224),(1489,9335065929974743187604),(1490,139101174472878),(1491,1135011022027219100),(1492,1108016365720871110),(1493,7969952822021810364549),(1494,69827377872958),(1495,8523409190730717003911),(1496,138548934615101),(1497,1148553159809417388),(1498,9298059818841827450941),(1499,1130533264211607716),(1500,9335115476717939490980),(1501,963869838073323654),(1502,572013783363952665),(1503,68915560935102388437680265),(1504,1031448023216103557),(1505,626466878999079603339101806748),(1506,623990997887383082222459519124),(1507,130857253478605),(1508,140202833862860),(1509,1139548160584810669),(1510,77078282130749907755303060),(1511,8449437547607555735699),(1512,69823350931488),(1513,959350843269857414),(1514,69823350874141),(1515,2109620692289712716710386317246500),(1516,8486403092793753395252),(1517,140203572125872),(1518,9408979023552426016954),(1519,14647106647829904506884),(1520,14647138180724011745284),(1521,222657480679500),(1522,9371972920119111884869),(1523,17046183999),(1524,8523409192380991725769),(1525,9371972920119112179817),(1526,125357748330601),(1527,810733703222796349),(1528,1013431976714764495),(1529,1148541614803321039),(1530,66498890031610683836121220),(1531,9408708773486836179104),(1532,990909030103941189),(1533,846777897163571333),(1534,76472970675218802156044448),(1535,563009334029361188),(1536,3136320334185749331972),(1537,8523395679932774531204),(1538,56826302738915410263580740),(1539,8389140539),(1540,9076766473646993752159),(1541,382843355748802580),(1542,1148557009710989502),(1543,76472970796818191319736488),(1544,7121289990348714803263),(1545,9261373529272213880982),(1546,144131132672245765),(1547,6510305312),(1548,1148555360442638431),(1549,69825498669088),(1550,1148557008100319422),(1551,46731391868947),(1552,1148540514956067020),(1553,139102986404027),(1554,8523595835),(1555,1026932878649893029),(1556,1067478469435760805),(1557,8117540287063797440669),(1558,9408812373322977894601),(1559,1139532216055480524),(1560,9335025395928628043977),(1561,8117540287063797440645),(1562,3837377677628564643848),(1563,3726625152843020312601),(1564,15053115172981817532478),(1565,1787975784061992985),(1566,468430992873758767),(1568,382828510462550021),(1569,4624934147632914851794182187778205),(1570,8117535765863527415836),(1571,8389099579),(1573,69827176046639),(1574,968373434143703104),(1575,4575283472122610548785),(1576,114361021358189),(1577,2361444477154332344336),(1578,1148557009711014095),(1579,486445941273698340),(1580,8389009453),(1581,3320778767723590647824),(1582,1148557006153965749),(1583,4575283472122610548773),(1584,8523395679932775022793),(1585,55531444805705),(1586,3726625151739951628292),(1587,981902929958609095),(1588,9076798001594171465878),(1589,25390246441303524251942918),(1590,563007134804648013),(1592,121332028120386467543837097988),(1593,3763397025106856566790),(1594,140203236393136),(1595,486445941273698372),(1597,9335043396581295685780),(1598,200664764760108),(1599,37480722140567033904218156),(1600,69825297129531),(1601,140203236507838),(1602,9076870067985376272585),(1603,1148544913740849353),(1604,468430992873545735),(1605,990910129817288852),(1606,3837283095438648746009),(1607,572024229395554336),(1608,76473671809121789301661864),(1609,10219933115482406223945),(1610,572025876515348512),(1611,108312969494662),(1613,328785314934104084),(1614,68723839295520),(1615,3837359656632179630088),(1616,1148555359436914878),(1617,4021840617514879008812),(1618,1040449725718405270),(1619,46734747344921),(1620,887266306096152584),(1621,69827377766462),(1622,81915763957782),(1623,69827176439870),(1624,1148554809681100897),(1625,1819489987478298665),(1626,12953460752),(1627,1783486482179801134),(1628,13960085613),(1629,14966071328),(1630,12684615805),(1631,1144039656389353504),(1632,9408947493957323702462),(1633,9076798001594171441302),(1635,6107603012),(1636,1148553159809441964),(1637,3837377671030823256069),(1638,140203236368560),(1639,140203236368577),(1640,1040453574143418569),(1641,999917878961684551),(1642,9335160513813724840124),(1643,113261375807631),(1644,8523368657784785150088),(1645,14631444681),(1646,68916741670855888258367620),(1647,68916741666347340694462600),(1648,139103590383803),(1649,1130538762374013126),(1650,68727664549917),(1651,563017030677864517),(1652,6510207008),(1653,1108012515215138985),(1654,1139548157161939118),(1655,74357129233564152391467154),(1656,1824027674583752780),(1657,427876601364160520),(1658,12953534641),(1659,436900845800652817),(1660,9076798001593969074199),(1661,1130504673687797908),(1662,55617265986634759698817092),(1663,869298094524858513),(1664,968391031363379333),(1665,9076838540037124849798),(1666,972891882211819653),(1667,68916741666351189388239046),(1668,7969952822025031950483),(1669,16711876823),(1670,16711868617),(1671,69827377872990),(1672,1148556458747240655),(1673,66498484090639526938181777),(1674,1148555360443285679),(1675,140204712829133),(1676,7859141737249454276765),(1677,17114800344),(1678,16845873277),(1679,490950090522533970),(1680,31435871794158843363450912),(1681,3837386691975651647561),(1682,4612154448320548937801),(1683,1067478469435760772),(1684,53331616145440),(1685,32946918275626545650696196),(1686,269901154846019095143719149629),(1687,69519728665474378209755270),(1688,468430992672694351),(1689,1765480330611507246),(1690,1148547662855405744),(1691,126451958227045),(1692,15905824828),(1693,1148538315999994054),(1694,722988418740655753939327975428),(1695,55531041660933),(1696,5172623582532897679568863211520038),(1697,563017030878896181),(1698,1076486768202145926),(1699,136903627546777),(1700,136903493492920),(1701,53332622712861),(1702,1035950524204638342),(1703,905307647540011140),(1704,139105000005852),(1705,9335178504569244393604),(1706,122601385640006),(1707,9335065929974743072916),(1708,139103590645979),(1709,140203236270257),(1710,123709689569486),(1711,125908041703600),(1712,1067410293070250052),(1713,9408979023550479794357),(1714,8523620381),(1715,139102986404013),(1716,65288783476248604302254213),(1717,65288783381671362860032133),(1718,14610226678178284904519),(1719,9408708775686396280992),(1720,1013427027637182621),(1721,1035937876733272169),(1722,7969822190145161560199),(1724,125909249466541),(1725,53332153073729),(1726,129757876101284),(1727,129757876101316),(1728,9076770979996407218326),(1729,130857722839121),(1730,1148557007496159389),(1731,1121527164602982497),(1732,1842020078028251140),(1733,232759931426677612220204130308),(1734,9187518998432739565764),(1735,3837377684775725768740),(1736,869299194305118383),(1737,8449622216635707965641),(1738,1013430876867567764),(1739,1139540463198052540),(1740,129757473218736),(1741,68723839180832),(1742,1013431976446206112),(1743,1013431976379097248),(1744,9224480049372071608498),(1745,990910679573217413),(1746,85222352937094),(1747,53331682893849),(1748,7268863942938726662278),(1749,238708374383042582),(1750,572010484829003805),(1751,8302025742199402438809),(1752,1013431976714756297),(1753,8117540287063193264261),(1754,1013431976714305681),(1755,9076870067985174880457),(1756,1148544913740783817),(1757,8449455562006065258644),(1758,1148548761964372158),(1759,140202833731774),(1760,8523368657784919343254),(1761,8449626707038980866180),(1762,1139540462862344349),(1763,9334921797191528063129),(1764,64987179224159199817810068),(1765,1139548159443738781),(1766,8449478083853298245780),(1767,71637304411861567680061588),(1768,8449581680390569533588),(1769,8523409190731657060485),(1770,626466576952123676612821041328),(1771,1148557008569901229),(1772,9335178527112722751676),(1773,1121531560635736217),(1774,8302034751047723122833),(1775,9076770979996205965462),(1776,1121518367436087446),(1777,9187325324955051303060),(1778,9187347846801680384148),(1779,136903627645081),(1780,16711999704),(1781,9335174021313602404500),(1782,972894631594926228),(1783,9408879927867479834831),(1784,292768063391268881),(1785,1076417492459208774),(1786,136903694753945),(1787,136904298733721),(1788,8302034753246813757597),(1789,8302007727800557535380),(1790,47833118089224),(1791,9076798002144061571207),(1792,53330676531248),(1793,1121518367436087431),(1794,16711950551),(1795,9076770979996205637767),(1796,1013430876934611104),(1797,8707894651363075236021),(1798,1139541011276013700),(1799,328780366661992465),(1800,130855843733649),(1801,7121235938906178003079),(1802,1139528917520589001),(1803,9335025395928627650713),(1804,1139528917520195737),(1805,972891332455989384),(1806,564565947730744439868826386564),(1807,139102986592444),(1808,10805321822),(1809,1130525566757953671),(1810,8302034753247350628505),(1811,1148541614467653792),(1812,8449478080004202143892),(1813,69823350931481),(1814,1139516820744904864),(1815,7379449814194140029060),(1816,8449599696438547783828),(1817,968373436022988947),(1818,9408852908468806017232),(1819,990910679572709523),(1820,7121271971001933267104),(1821,1071986467646464175),(1822,8302007728900203028615),(1823,8449581680389965119635),(1824,127008962543780),(1825,1139534415481462938),(1826,9408852908469007302810),(1827,140201759989950),(1828,9408852908469007327386),(1829,1071983719337238694),(1830,8302034751047790502041),(1831,9076798003793396162695),(1832,136903627710648),(1833,62871706577752443885592712),(1834,7563957791726800871560),(1835,136905708019893),(1836,76473007690320082902622356),(1837,1148557008569802909),(1838,140201625723056),(1839,8449581680390435315910),(1840,1031442526463713481),(1841,129757741613093),(1842,129756265054383),(1843,8523368653936427344008),(1844,436884902144081949),(1845,534855084371945943980223701127),(1846,140201692881072),(1847,6510272544),(1848,6510272541),(1849,4990042282019735149658621567631494),(1850,69826371084375),(1851,9408911464059450671280),(1852,9076798003793396162710),(1853,129757741736132),(1854,8449559153044570308740),(1855,1031441426146336915),(1856,125907236135076),(1857,1648386740299874343),(1858,9335065929974743187652),(1859,1148557009039925461),(1860,7859141737249454194841),(1861,7969880750134456926341),(1862,1144037465621381325),(1863,1035953266741813289),(1864,8449626718586067517589),(1865,4612122903329531928601),(1866,71637267500358471861739718),(1867,8449455565305607004329),(1868,9335115477817450897565),(1869,1040432680737775752),(1870,1121523314298650777),(1871,47834460635158),(1872,72241804197143180798927044),(1873,125359158239381),(1874,1148548762367180998),(1875,140203236311206),(1876,136905708282069),(1877,887308094182588581),(1878,71335072983966311997833381),(1879,8707894651363075195048),(1880,1139536614571540648),(1881,1139514621720789020),(1882,828758550046343304),(1883,88859885128367218314510342),(1884,1842018980395655174),(1885,1139548159443722414),(1886,29139004497942),(1887,68727664451613),(1888,69827377405981),(1889,68727664451629),(1890,53332622835729),(1891,53332622778385),(1892,68723033915437),(1894,69824827367446),(1895,463918596079820822),(1896,35738289143837),(1897,68723839320093),(1898,103912372183072),(1899,562985691710201881),(1900,69824827367449),(1901,7859258841835083341957),(1902,1067410293070250020),(1903,1040457422434017446),(1904,1148544913942175945),(1905,184665178586120209),(1906,140204712763580),(1907,9335065929424987136153),(1908,950360688592978068),(1909,1031442526463664276),(1910,1148557009174192318),(1911,140204712976574),(1912,4021858626415561875526),(1913,1026932878649892999),(1914,1148554809278390456),(1915,8301904132363334844569),(1916,1121531561441140889),(1917,572025879535558743),(1918,55617265986644105547653193),(1919,53331213156369),(1920,9408974511706863960236),(1921,1031430430090764457),(1922,130618134431408136),(1924,6510272537),(1925,140204444393673),(1926,139102985756733),(1927,41210611658986026705938331489403060372),(1928,1139548159779242141),(1929,1130524467044843668),(1930,9408979023550479843517),(1931,65289410611503914898604180),(1932,9335065928323797557396),(1933,69826371051545),(1934,572010484829003801),(1935,1013430876733251744),(1936,954875284611965093),(1937,139103322087600),(1938,1013431976445812881),(1939,1139534415213011092),(1940,139101979811997),(1941,140204444229813),(1942,140204444541112),(1943,544996034964398118),(1944,544992186538844167),(1945,544994935452770340),(1946,15101280465),(1947,292768063391211537),(1948,7564052382712339865754),(1949,1139536614101786781),(1950,1139536064345972893),(1951,4464575992129231691817),(1952,1783494729120989230),(1953,454892702778163205),(1954,3837386660635610390535),(1955,9335047902374241239068),(1956,139102919237789),(1957,50033618206745),(1958,55531176370249),(1959,139101979844796),(1960,8302025743848065728657),(1961,995412079304810661),(1962,76473745600622576367370424),(1963,463918595274121235),(1964,761192459464155268),(1965,4058752127208774099017),(1966,4058752127208975425609),(1967,4462657519994195737160312458649670),(1968,139102986346669),(1969,1139534415615705294),(1970,139103322218702),(1971,1013431976714739913),(1972,1148541614467260561),(1973,1324083581899038729),(1974,207996898847158476719700115462),(1975,9371702663459204046949),(1976,572025878461669447),(1977,66498779337646440900370566),(1978,9408839397120100843670),(1979,247613700556351207093460582404),(1980,563017029335531597),(1981,15717068780756244143063044),(1983,65289927187903518518485139),(1984,68009936535594184767340680),(1985,53331213131793),(1986,564567156693471053444235296900),(1987,139652338819167),(1988,30830486416546749686530052),(1989,4464566973385440542788),(1990,123709689569425),(1991,1022438075987951764),(1992,977398225181523992),(1993,16712130662),(1994,126459139006569),(1995,1144037465621504206),(1996,3837386691974174941191),(1998,53330676531260),(1999,69825498456124),(2000,7416419876731041906841),(2001,130855843766437),(2003,30224768984008543076139012),(2004,16712130686),(2005,16711614590),(2006,2140029502325107515398),(2007,1148557009912447198),(2008,1121527163998158972),(2009,69825498636320),(2010,3837386693624247951396),(2011,136905774579814),(2012,139104194502857),(2014,7121298999746992775313),(2015,139103590547632),(2016,1139536614907257008),(2017,76473265962750964663812252),(2018,454892702778335252),(2019,828759099802173573),(2020,8302025743298779947161),(2021,8781690619463803961513),(2022,67103352950413652806238343),(2023,572004986935435337),(2025,47833118089236),(2026,864795044384989340),(2027,1787942797505085444),(2028,64987179116064012466552977),(2030,53331683188761),(2031,562996686692458525),(2032,222854899623056136557652131844),(2033,990909029500002437),(2034,69824827506713),(2035,963883583378350217),(2036,3837377660034230853640),(2037,1108016365720846471),(2038,30830929165428868883472390),(2039,13745237663752),(2040,314474553411819013518439956524),(2041,13745371881480),(2042,382835107062530056),(2043,454896551270359060),(2044,14905532195049400811564),(2045,68009936535594184767242373),(2046,8302025743848535761041),(2047,1148555359906750654),(2048,8707894651362471149736),(2049,65289927318509556509859976),(2050,108312298430598),(2051,69823350833177),(2052,391853304118059033),(2053,8302034749398522790045),(2054,9335065929974877429893),(2055,468429893160902701),(2056,391859901187923993),(2057,31131795439656287464644612),(2058,31435871794169839217975337),(2059,53332153114649),(2060,8389492827),(2061,51682885672985),(2062,122601385664537),(2063,1112492474403037348),(2064,3837251556495415607321),(2065,74357424381469331744473255),(2066,1013427027637223560),(2067,126457193283751),(2068,1035941177416278183),(2069,69827377856572),(2070,572025878662881333),(2071,257522661627091286292695138308),(2073,4058752127208505663561),(2074,69825498636368),(2075,5839167556),(2076,382843355748802585),(2077,65289853441461269392728214),(2078,65288783381669163635449991),(2079,454896551270432809),(2080,454910297112125460),(2081,810742502202318997),(2082,68723436593188),(2083,572024229798355023),(2084,3726625148993857298457),(2085,572025876515299353),(2086,572013783632502857),(2087,105011884302446),(2088,4464575992130506661895),(2089,103912372183065),(2090,69826370871355),(2091,122405252013124181435760646),(2092,3837283095438514528281),(2093,68726724976693),(2094,139104060407869),(2095,108307734503444),(2096,1819524072808636460),(2097,563017029469773901),(2098,9335043403174673817669),(2099,66498188942734347585355909),(2100,8302007721203017785497),(2101,554003234286264358),(2102,468430992672546863),(2103,7969898772232433369169),(2104,14647097629632178044934),(2105,391835709247488007),(2106,454899300049461268),(2112,1819487788455018533),(2113,88859885123832280323784710),(2114,123616465476733266517180420),(2115,3837377684225969987616),(2118,1013431426824650909),(2119,123709890871453),(2120,563017030409134125),(2122,572025877991931983),(2123,6198790622437203173461),(2125,807167736690847856388574085126),(2126,1013428676904665284),(2127,8389353532),(2128,1013420430366113945),(2130,1148541615004565708),(2131,4501505510174121058354),(2132,9335065917328211706009),(2134,1148557007965921437),(2135,468400752277233669),(2136,69825297096763),(2137,1148557005347880988),(2138,118478567704390695104086022),(2140,140203236565190),(2142,4021858607171692167176),(2143,1139536614571491485),(2144,21103259213192929372145870189560504326),(2148,139100905013276),(2151,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755816,get4 s2755816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26aa04ecdb510a1 0x220a050c3c7040a 0x14d446580a1194e 0x1844461909710d2) (w 0x2d62f184be8167 0x21cc064833b0dde 0x3260848552816f 0x154a07dc8c110fa)) (q (w 0x2cc10cc869157e 0xc9c45040b38a6a 0x9360e1889e848b 0x3cc5868a9711ed) (w 0x1c4455835d0a6a 0x2c0412242cd8aa6 0x1c429a88a10416 0x2cdc10588ca848b))) (q (q (w 0x24d2193c07112d6 0x107c2108375878a 0xc145678d6e86f3 0x226a1bcc37905f6) (w 0x297c1b8437b80e2 0xdf6308853513ce 0x107c21083cb1269 0x434446837f861e)) (q (w 0xe7e29a88b70aa6 0x22b40868a97110d 0xfd41878535168e 0x2c341cf830f083e) (w 0xdf42a9839f01e6 0xc9c1bd86110a6a 0xdec1ae80b30c22 0x82c16643278166)))) (q (q (q (w 0x2cc29a8327122e 0x24c5a640b38c22 0x2e845878184859b 0x230a193c5b30126) (w 0x38a444640b38166 0x3cc43981031222 0xf143928cc886fb 0xe7e1198dcd0696)) (q (w 0x223a1dac35110ea 0x2841da8103073e 0xdf407983510c0a 0xf1c44b40a1a12e) (w 0x21f448e81031b9a 0x425c05980a101e6 0x28629a85530c22 0x1c1c1bec6cf1269))) (q (q (w 0x81405b830f0f3e 0x219c086886310e6 0x1d0c2b6854d10ea 0x3ec30890970c0a) (w 0x2de05980a10a6a 0x106c21083051269 0x28455f80b681f7 0x912050c5350aa6)) (q (w 0x1c4302896b0c22 0x6ec12688a0816f 0x21fc0fe86050c22 0x154405b8899021a) (w 0x1c429a88ab0aa6 0xe7c48840b78142 0x18441ae8b370416 0xdc20ddc0f30c0a))))) (q (q (q (q (w 0x962122c9e7021a 0xa1c13f8bdb00f6 0x24d4126c22f0d9e 0xfd4187835d1172) (w 0x24d4126888e86e3 0xfd4187835d1682 0x108420f8371021a 0xd741878611048a)) (q (w 0x2cc05080b70376 0x2ce1178e808143 0x2de5bb83931041 0x14d42a980a111a9) (w 0x2de05b834e8143 0x2da050c0a11185 0x317427640b78466 0x269c20f41bb8792))) (q (q (w 0x3ec1e683bd126a 0x1c9418d8bdc848b 0xdc60848868849b 0x366c3f4439f915a) (w 0x2b2c75b43b5980e 0x102c1628404876f 0xe943bd43b5876a 0x10d645688d30803)) (q (w 0x11663d980370ae9 0x7d407c8d8902ca 0x2dc46644638a6a 0x1c5419540b791a6) (w 0x118c26184b6890f 0x14d42a880171fba 0x11646fe446392aa 0x21a429a80f90292)))) (q (q (q (w 0x1ba453f4459896e 0x5c31084588963 0x255429a80a10aa2 0xc9c55c44598c36) (w 0x226c46580b70cda 0x108c4aa80f300e2 0x116430885350aa2 0x108c07980b6864f)) (q (w 0x226c29a8551085e 0x2de4aa8071064e 0xc8c03889d508b1 0x1cbc34240b7816e) (w 0x226c1198393069a 0x10bc26388cd0ef6 0x25540798071016e 0x234c29a85510846))) (q (q (w 0x19d434488cc816f 0x1ddc38a832b042a 0x22b421a83a50d82 0x28405b85510846) (w 0x16cc78b40b78a6a 0xe541d087e8864f 0x2de05b88d2886b 0x41a222cc4870eed)) (q (w 0x3a0c5c944b58b66 0x181c23144c992da 0x42cc05b44638c1a 0x118c29a85530206) (w 0x118e46a80a110d2 0x2c344b28653095d 0x232c55c85b30126 0x181407983570846)))))) (q (q (q (q (q (w 0x118c336837b0c22 0xb362d982cc89db 0x13b629a84ed0aa5 0x1542288c6650cf5) (w 0xd2a276c53509da 0xa0a2bac233049a 0x1ec5b38a47049e 0x1a942ba8129001a)) (q (w 0x275446687610466 0xfec03888d51136 0x28430284ed0646 0x219a050c463016e) (w 0x118e5428863021a 0x86629a80a10431 0x17d432d85b320c9 0x232c086888303fe))) (q (q (w 0x154c2a88605115a 0x2dc10c85350142 0x7440b040a18c22 0x8661198e40816f) (w 0x3f4a276c2150a21 0x16cc0c2457581e6 0x1540b245bf8126 0xbf4183829680ab)) (q (w 0x17360a48ebc8b93 0x230a303c149016d 0x27ac44d888306fe 0xdfe4c2863d1106) (w 0x183610581ff1109 0x220a1bfc07106fd 0x82c461461b83fe 0x199e3328eb68ca7)))) (q (q (q (w 0x284337d01b10d1 0x1924029906e8d1f 0x7bc06346c982ce 0x1d5e29a85530c8a) (w 0x3c3a3aec7d90ccd 0x25540798645039e 0x18f43a1856d0a9a 0x1a7427f86368ebf)) (q (w 0x1d7c1bd4779981a 0x1c44c389310282 0x1e86050868f02b2 0x1d7e49881410ebd) (w 0x1e0c38782db148d 0x1ede368851f1f72 0x291c2e486f10e15 0x1e043c184cd0782))) (q (q (w 0x143a3dcc7610da2 0x130c26e84831056 0x15443ab81f71d72 0xec32289550c82) (w 0x120e49885350ae2 0x1a3c0ac80a10f42 0x1e8659688688eaf 0x230c456820b06f1)) (q (w 0x1c44da837b1196 0x101a1bcc7570d1e 0x1d542e74407987a 0x1ec40ea83b48f77) (w 0x154c1d580db0216 0x5642a980c70a6a 0x24c429a85710076 0x42e17389ce818f))))) (q (q (q (q (w 0x1cec5ba8c552149 0x1d8422b87b9119e 0x114425a88d3118a 0x232c1bd85350ae2) (w 0x2843ab8379018e 0x232a063c8ad0d1e 0x297c1bf43798eae 0x1a3c1bc80c70a6a)) (q (w 0x14d4061855086ff 0x101417990ce8187 0x288a179c1df0816 0x227c42781ff0b66) (w 0x82442643b590fe 0xc9c462475783fe 0x50417983b50eae 0x43c3d580c301e6))) (q (q (w 0xe9484f895501fa 0xec038853514be 0xbb421a82f28187 0x3bbc6758eba85e7) (w 0x17d422b88cf0e76 0x234c44188c50ec2 0x186c193810d08a2 0x30c0a080711136)) (q (w 0x14d42b8810d01e6 0x1a3c1bf80a11262 0x14d42a980c706f2 0x30e31180a191aa) (w 0x31e307815b0c89 0x56e1878ea116f9 0xa1a1bcc0c30cdd 0xdfe1198f03134e)))) (q (q (q (w 0xdec105875f1195 0x30c1bc8071136a 0xd3c13b8416876b 0xf840a0817f197a) (w 0xed4050892f1262 0xde403889b50186 0x38b4469437986f6 0xde61bd83b506f2)) (q (w 0xed6127807b04f9 0xde430dc0f312a9 0x1c1a1bcc8ad1186 0x10ac7f0466f92ce) (w 0x3e408387b28d1f 0x1f0616886e48f7b 0x2c6c3ac868f0aa1 0x24c406d85710076))) (q (q (w 0x30c05085351f9e 0x23123acc95506f2 0xdec1ab88cb0b7e 0x30c49887590282) (w 0x5641bc80c30906 0x3b64434437b8c36 0x22b41bd83790142 0xdee152832a86f3)) (q (w 0x100a241c5170cb9 0x1b2c0d147599896 0x371c44341a39aa2 0x234a3e2c8d711ea) (w 0x173a3e3c8c31b8e 0x1a3c61c8715038a 0x15442128fcf2182 0x15c401d8eb901fa))))))) (q (q (q (q (q (q (w 0xbca0e2c5350aa6 0xec42c87ab0f62 0x22342b881fb13d6 0x3f4086810f1e1e) (w 0x25543af814101e6 0x1d0c2b6854d1262 0xc9a179c53506f2 0x28e44c2432783fe)) (q (w 0x231419388cb05e6 0x3cc0868883038a 0x1c449889550282 0x32443480c30142) (w 0x1c444d853506f2 0xcb4150822680e3 0x30e06389308143 0x31e16882a7033d))) (q (q (w 0x1a8a0cfc22f15c9 0x7dc77f41c58dda 0xde6297866085e7 0xbf42e7c6f30e15) (w 0xa5a3afca470efe 0x1c446847cb95ca 0x24c4e384b48fbf 0x1fc61058e2c8fc7)) (q (w 0x113c27c84bb0c75 0xb3425a85290cae 0x1fe42f8844e8ff3 0x1ee422747f9859a) (w 0x2dcc3e547b9859a 0xa1c16b8a471d2e 0x8cc04987cb8506 0x234c55c8cfc8ff7)))) (q (q (q (w 0x21c7ac47ff8cda 0xd2c39287489003 0x2c04410c2331027 0x1a0a415c535119a) (w 0x20ac3ef484f958e 0x2b441a747ff8ffe 0x12e470e482b824a 0xb5c8138cde92d7)) (q (w 0x24c7d082830696 0x376c39b87250b6e 0x26562db874e9327 0xd3a3ffc7df0ffe) (w 0x26ee1a5872516ca 0x1d3c0bb8eb5148d 0x5de4098749203e 0x233a409c7490fbd))) (q (q (w 0x271e39b82151f6a 0x5dc40988c50fbe 0x5de46687df0ffe 0x1a9440082330f95) (w 0x26543ff81770d4b 0x27943ef41778fbe 0x231429a90408f97 0x1f2c392834b01e6)) (q (w 0x271c46247ff919a 0x23343ef87cb0ffe 0x1ffe2dd874e8f97 0x1a14341802d158d) (w 0x200439087489003 0x1534409c2331042 0x1c94400834a9043 0x20843e549c78e42))))) (q (q (q (q (w 0x1f2e3ef8b4f0fbe 0x20861ea89a50e91 0x21a24f5c73513c9 0xf1c4d24a2382ee) (w 0x395c2a980f30f42 0x14d44658f1d1186 0xd3c18d89989487 0x2afe56889998692)) (q (w 0x1f2c3ef81771485 0x5de3ef8fab1446 0x1f2e07988210f41 0x220a410c1cf1f65) (w 0x22b208ec00d023a 0xd64468417782ee 0x36d20bbc07102ee 0x5dc4564a238406))) (q (q (w 0x1d7e28b875e82ef 0x2df2521cb8d1d15 0x1a22563c6f105fa 0x2b6a572c6cd0876) (w 0x18444984b018cd2 0x2cb62e885fe961f 0x1a7a409c3591025 0x2b0c0e24b658cd2)) (q (w 0x2f6e3938765052e 0x293c2e486f10cdd 0x1a02337c76f0786 0x1d62250c70f0942) (w 0x11442b8475987d2 0x12bc278847e9873 0x646054c3d8956 0x31263908684987f)))) (q (q (q (w 0x24aa637c95b11a9 0xb5c12c4c798a6a 0x331681688d49933 0x1b1a608c3931821) (w 0x148c2254c7d98fa 0x12d450682cc99bf 0x1eac8674d778a52 0x373684d86409b8f)) (q (w 0x2d726edc51f0e1d 0x2e644614e1d86c6 0x3672716c8d51c53 0x38744344d9d8b62) (w 0x3a0e74a8d989d03 0x2652745c109066d 0xd8c4f14e9786c6 0x3b2e1728ab09d7b))) (q (q (w 0x235207dcb4101f5 0x108277fc8cf1e5a 0x3ea783c1fd1682 0x3a5c46240fb83fa) (w 0xfd417d841e9e1f 0x3c3c43440fb81f6 0x23145a788ca9e2f 0x3a0674088ca9e5b)) (q (w 0x3d6629a892b119d 0x582064c5350191 0x7f407d4f7d83ba 0xcbc1d0822681f7) (w 0x11443644f9b865a 0x3e86281848e8d93 0x2b6a7d2c6d3052d 0x3cd27dacd510e4e)))))) (q (q (q (q (q (w 0x2f0e6a88bc30ec6 0x27827dcc0110665 0x16d44894fbb8542 0x3f461b18a930e9e) (w 0x33566758a4f19a9 0x1f7c1b18a931eb1 0x5dc08488690c46 0x3d6478787de9eb3)) (q (w 0x3d660bb810910d2 0x9ec56d8f23089d 0x2e8468284a504f2 0x3d644aa4fdb8a52) (w 0x3f867b28eba9eb3 0x1d8460686f504c2 0x23544658fb1119e 0x3a02130cfb70ede))) (q (q (w 0x3a063ef81772022 0x21a27d8c5bb0e8d 0x235275ec8d51d7a 0x5642dd8fb79a36) (w 0x1204740863d1d7a 0x3d643ef856d0a9a 0x3a0478b87de9d03 0x225a740c1772022)) (q (w 0x1f1c4414ebd821a 0x229c434876f147a 0x1f1e0bb874304b6 0x3eac453c60f2035) (w 0x40461af88c29eb3 0x188c63c4f599eb2 0x1f1c7ac8f2d203f 0x3d6654988ce8f8f)))) (q (q (q (w 0x40447ac87c71f55 0x106c16c82b08f8f 0x13c432e50118842 0x1c9c5b3502789f2) (w 0x1cdc2db8746a063 0x21a41b08f58a0cb 0x41be2db88c4a0d3 0x24ac83bc3610e9e)) (q (w 0x41a4434860f0a6a 0x220c8648f10a0d3 0x2312788c71f1196 0x37dc4655079969e) (w 0x41a6461886920d2 0x24d283dc9350ef1 0xd843a44dd79bae 0x41a44348fa920fb))) (q (q (w 0x1e6c27f8c0ca0d3 0x41a4461507f8ec2 0x422e5b38c90a113 0x3df2849c3c91159) (w 0x425e0848f7d8292 0x422284cc52d0e1d 0x395c456509ba12e 0x2312855d09b2147)) (q (w 0x14d4859c8cd2082 0x17c479050b78212 0x1b2c7588d7f0d06 0x16ec85b90bb8cd2) (w 0x5642b6854d14d2 0x232a534c7470646 0x31e446250b7962a 0x187c30c868e98f3))))) (q (q (q (q (w 0x52c0a2849118f2 0x231422b806f16d6 0x29a429a90b7119e 0x1f1c85590a31136) (w 0xf347554a69a112 0x1b2c5b386810d06 0xf248454c79919a 0x1f1c38f88ad06aa)) (q (w 0x32423e3d09b14d2 0x3c42845c3550792 0x1f1c5349089165e 0x3b942e884be8f8f) (w 0x2122534c7610f0a 0x5245b54f11851a 0x42260649088a137 0x428a855c3551159))) (q (q (w 0x1f1e3e38fa92112 0x3c361998f0d1035 0x4fa3e3c7c71185 0x113c2544fa98dd6) (w 0x430600380432113 0x425c3a4836110d1 0x1b4c49a50c3a146 0x430e86188c2a18b)) (q (w 0x431e46585b11189 0x42ea865c89b0d7a 0x232c46788cd0b62 0x395c3a390cb0a9a) (w 0x1f1c861874906be 0x226c35b90c6a177 0x1d241af87472176 0x42ee46187c72186)))) (q (q (q (w 0x1286365830f0941 0x226a861cf932175 0x229c46a50cb86be 0x431c85d90690e6a) (w 0x1abc35890cb0e9e 0x31e23e3c7c72186 0xd7c1aa87210e3e 0x96c1918c78914f)) (q (w 0x22b40c588cc98f3 0x62e390871f18f2 0x23343a784a11ea9 0x229c390854d1136) (w 0x230c85d87c70316 0x128637587048317 0x3aac22583cd1e9d 0x1b2c3408683005e))) (q (q (w 0x62c3ef47c78cd2 0x7f40928b6c8fbf 0x1a0421d8fc2914f 0x62c4684c798d96) (w 0x3bbc86287068317 0x31e2755cd5b0dd2 0x8ec3424c798cd2 0x12c35350698886)) (q (w 0x430e7a7844aa177 0x3ae440b50cd8476 0xec29a85531b9a 0x183c5268dcd9262) (w 0x145438750d18a6a 0x1d8c67a843b097e 0x1b2c25050d38d02 0x17c42f088cd097e)))))))) (q (q (q (q (q (q (q (w 0x1aec10589ad0a52 0x2112250c9871196 0x128286ac89f0f8e 0xc8c86a886921a2) (w 0x12862a687df0316 0x2e9444786ed13f1 0x27e61e7887f0d76 0x435e45086bb1221)) (q (w 0x27e286cc6ed1749 0x1aec44d49f994be 0x33d467090db919a 0x82c63c90d6a1bb) (w 0x437463cc4211432 0xc8c86a886921a2 0x1f7c0c584a10a9a 0xef467a89f88943))) (q (q (w 0x62c3ef85350942 0x27e652f88828943 0x82c868d0d11195 0x435e1ae830f0842) (w 0x3f1c38386cb0481 0x2e9456186ed04fe 0xc3c86b83cd077a 0xa1286bc35d0646)) (q (w 0x435c25050dd934e 0x1c9c86944a190d2 0x434e3658b6719c2 0x2472250c4a1119d) (w 0x434c7558f6f9ede 0x1b2c48e50d5a1aa 0x22ac37686bb0e0e 0xef467a8eab174a)))) (q (q (q (w 0x3bb637b8eeca1af 0x235286ad0d721a9 0x1bdc35150d79d56 0x2e9467a89c08def) (w 0x3a3c3658b67077a 0x435c46749c18ec2 0x21d2250c4a121bf 0x219486990e18d76)) (q (w 0x1aec45c50e390da 0x2262872c353136a 0x23b2873c8b90d76 0x33d47d9820b18f2) (w 0x439c5fe8b45039e 0x22c25fec54d21ca 0x434c3418681219a 0x438c5fe86690d96))) (q (q (w 0x12840c587df0a9a 0x33d4376870697fb 0xf248738ba50d96 0x62c3ef8bfd077a) (w 0x17844e14bfd8942 0x1bb414b84bf0eca 0x3c8c5be8a0f0dd6 0x21b47d988730a52)) (q (w 0x31e618789ab039e 0xc6c00681190691 0x3a6c14383f90462 0x208447680931406) (w 0x26ac20c8c792152 0x1e2c25088ad131e 0x280e5fe830f04b6 0x22c41ae809321b9))))) (q (q (q (q (w 0xef41e48ac310ce 0x12845fe8a03079a 0x2ff68698e8e9407 0x1fc448981d71f65) (w 0xf244488bfd114a 0x23c445d8353114e 0x62c3ef8a0310ee 0x1aec48e48a78942)) (q (w 0x3aac47b88ab21a6 0x248c4e088a49407 0x43541e48a029383 0x6ec45d49c19382) (w 0x270486b835d1246 0x153425088a710d2 0x4332250c18b0fbe 0x1f1c34186810792))) (q (q (w 0x228c3e3c6690d96 0x430c34048a79ae6 0x19a456d86cb046a 0xd7450c89f89383) (w 0x153418789c110ea 0x208448849f98a6a 0x22e443a87f11356 0x1fc64fc854d1382)) (q (w 0x1fc475589c117d5 0x13d429847f18a9a 0x1c1c1058207099a 0x1b2c4d884210e1e) (w 0x21dc48c830f06ba 0x1afc35c88a70fe2 0x11e23f8c54d0902 0x1b2c27888751c26)))) (q (q (q (w 0x1bb438687071f96 0xf34561830f174a 0x1fc4467856d077a 0x120435f86b9114e) (w 0x62c3ef854d0942 0x21b486988748943 0x227c86988a28fbf 0x3f0c266870e8fe3)) (q (w 0x82c46686cb1362 0x15341878a190842 0x1ab43ef87f106ba 0x12840c580710d6a) (w 0x437417087068fbf 0x24c5d286cb0fe3 0x21fc3e2888f134e 0x28f41e783bd0ede))) (q (q (w 0x1ad43ef898710d2 0x12840c580710d5a 0x2e944d387f08f8b 0x22644da89670126) (w 0x1dbc3e288b110ce 0x1ad43ef83c9077a 0x12840c580710d5a 0x62c35980708f8b)) (q (w 0xda2250c4a10f8a 0x340a3e2c32304b6 0x24d477647df8016 0x6ea3f8cba5079a) (w 0x434c46641bb86a2 0x145c25f4821918a 0x1c435690de90ff 0x269e311901a92cf)))))) (q (q (q (q (q (w 0x2084250818b12ce 0x233c3768b7c9043 0x25524b3cbed1196 0x20841e483cf150a) (w 0xb0478844a18942 0x26ae86c87069043 0x233446786cb1382 0x229c359854d061e)) (q (w 0x120403886b90d7e 0x62e250818b0a9a 0x3ea2250cce119e9 0x2b0c37b48a788ce) (w 0x230a37bc73b052e 0xd94549418b8316 0x1e124e0d065136b 0x270446849f98bd2))) (q (q (w 0xa5a4e0c18b07f6 0x1c9c3b280ed0dda 0x27044624a038da6 0x2a167e9818a9383) (w 0x2ff636982ad0e0d 0x31e61c98f9f0315 0x1c1a6dbc6eb1b6d 0x41bc1b24e1385ae)) (q (w 0x23544f18d1b1ddb 0x315a7d4c18b07f6 0x8744678c578d62 0x1e0c36088cd20cb) (w 0x1d1c2db8364a153 0xfec854871f0e92 0x7e446550a98316 0x42408688691106)))) (q (q (q (w 0x270485488c4a187 0x1bcc38249c1915a 0x384e1708e12a153 0x31e446690c31fed) (w 0x27041c98fa9118a 0x1c3a4e0c8d1115a 0x3abc5b34c798556 0x3abe365871f0e42)) (q (w 0x3bb27d4c1e71119 0x1d1c3a4818b07f6 0x1a0a4e0c9c11d5e 0x1a0a63cd00118f2) (w 0x2342155d0010556 0x23324e0c89b1382 0x2a5c4664eeda082 0x90c09f4ff78a6a))) (q (q (w 0x35866b08706a187 0x2ff41c0829705b2 0x1a7c3748eef0cc6 0x43367fb89c097fb) (w 0x1a043418f4f1e41 0x3d3e3658b670e4e 0x1bc425f84f30e09 0xf0c2fe85e917ba)) (q (w 0x1b2c46a8883149e 0x4340c583fb21ab 0xe4c0c589551f3e 0x435e2a684811e9e) (w 0x435c1b285b51195 0x1d1c758818b07f6 0x43344568eaf0e92 0x2c6a4e0c8d11382))))) (q (q (q (q (w 0x1cdc58a4eaf8ea2 0x1b5c2fe8780a19b 0x1e0439390008bfb 0x435e02c8164a003) (w 0x42fa86cc38107b1 0x85c19550bf8bea 0x66e2ec819aa1bb 0x2fa286fc05d04cd)) (q (w 0x18c47ba4be98b32 0x321639f8c849eeb 0x2942806c5912019 0x16842e94a518d62) (w 0x400e2cb90028ba7 0x3d2a63fc29f18fd 0x1af480a4f4b8a76 0xdfe1a8837ea02b))) (q (q (w 0x1fea1b9c14906e5 0xd7407d47fb86ae 0x1a961ab86a481f7 0x37526bbc5b31aed) (w 0x16cc3fc4dd59f82 0x3dde6008f768ff3 0x3cf2871c5a70e9d 0x1abc7ae4f3b9e76)) (q (w 0xdde01b83769e7b 0x3f7a4bec20712f9 0xf543374f5d8762 0x3a761ad8e9c8cdf) (w 0x397445390c114f9 0x16ec31b851508ce 0x3b943b08d1b16ea 0x1d845ba87850ba2)))) (q (q (q (w 0xb6424e8ea6a183 0x16ec8608a4705ba 0xd6c68d86e91dde 0x231224ec56d0a9a) (w 0x2354549849d219a 0x19a434f88d4893b 0x2a4a24ec49d0b77 0x15347d850c186b6)) (q (w 0x29a27d8c7370ada 0x98435e8c5517fa 0x1cdc34588cd1572 0x12047d8863d0902) (w 0x127446a8b652182 0x2692130c9c11136 0x3d5224ec3d5024a 0x346a534c7490e42))) (q (q (w 0x2a144344bfd8b62 0xd6c83789fe9eab 0x27fe4e088d51eaa 0x278a7aac5352135) (w 0xc8c4678f551456 0x270413089ff11aa 0x27fe78e818a84c3 0x36b4441849d0e91)) (q (w 0x27fc4348a2b0316 0x28ac5a74fb18646 0x23147d888cb150a 0xb6c14b4fb18646) (w 0x426e1ad8994a0df 0x3ec64e08fb104c1 0x232c860c1f502cd 0xcfc6be50e58316))))))) (q (q (q (q (q (q (w 0x2a4c77686cb1e9e 0x1242776c4810a9a 0x59a874c4811572 0x3fc44190eb83ce) (w 0x233c22b86b721d2 0x62c29a90e51dda 0x183c4954eed80de 0x2a4c46588cf21cb)) (q (w 0x3bb41918a2b0a6a 0x43a45ae8868a1d3 0x226c77683231456 0x9864e082611f62) (w 0x62c1b18fd310d1 0x3ec61308fab1ddb 0x1e143c487651f49 0x1c32874ca4f1f4b))) (q (q (w 0x43be28a90ed8de6 0x43c63c289dd038d 0x3bb483c89ff1195 0x27fe7d882611e2e) (w 0x3bb662a8f6512ed 0xd8c4344f17919a 0x41e603581669f63 0x2332879c6af1eb1)) (q (w 0x12042a690f594d2 0x3a045428fb121e6 0x98613089ff0316 0x62c74086af1dfd) (w 0x98446849ff923a 0x2a1603e84ac84c3 0xb32840c7b12101 0xcba3dcc7b91486)))) (q (q (q (w 0x290c3fc50f38436 0x1fec3dc47f9859a 0x7d443147b986ae 0x183c0614a4383de) (w 0x232c43488d50187 0x426c4e050f784c2 0x3fdc462509ba1ee 0x27042a6835b14d2)) (q (w 0x3fde46890f72136 0x28ac0a486110ae5 0x1cd419185350e92 0x2d127fbcff71382) (w 0x3fdc468509b8782 0x43de16e82d49fef 0x17fc16c85d10f3d 0x354436587b70e0e))) (q (q (w 0x2d9c52386f11cb6 0x2040c047b78ec2 0x3fde7fb88ca9cb7 0x31ec3b282b7004d) (w 0x28141ea8f490f12 0x3fdc4e087a10bea 0x8fa013c26101e6 0xd2c5708185171a)) (q (w 0x16d43a58725177e 0x3cc2b6802706b6 0x9e4e08ff704c2 0x3fdc13080ff0f41) (w 0x29a23a5c0271382 0x9c3a5835b132a 0x1c32013c9c10a9a 0x1e823a5cebb05b2))))) (q (q (q (q (w 0x43444149c1940a 0x22c25dfc8ad171b 0x230263dc887021a 0xe041fb4ebd9d7a) (w 0x9e01388d09e93 0x3a5c7fbc39f04c1 0x1abc87a4e97804e 0x62c2a68f591d02)) (q (w 0x3fdc01383631e1e 0xd643e543639d2e 0x1f2e013836304c2 0x8c44b5804d13ad) (w 0x24c3fd81851326 0x23141ac85b71d3a 0x3cc013854d0ada 0x1363e5836304c2))) (q (q (w 0x223c0bbc6af02ed 0x1fee3078d4b1122 0x1fec7e881771221 0xc8c5498749093a) (w 0x1534240881306b2 0x15344f5881313fe 0x62c013836306b2 0x13602684810f96)) (q (w 0x38744f2871f1381 0x9c1b1804d04c2 0x291c4cc402791a2 0x5de3dc87f8809b) (w 0x2292130c845113d 0xd8e74788a30d5a 0x183c52681f50d91 0x1b268708864893b)))) (q (q (q (w 0x211413086b91145 0x22ac35a892284c3 0x1f2e6db84be8f73 0x1e521c4c4970711) (w 0x183c526868d07d6 0x1c1224bc0710a6a 0x2d9c2948a470de2 0x1ede36587610f6e)) (q (w 0x1fe63028c391d49 0x1fee01390db00e1 0x19a43408423206d 0x1fee3fd88138d96) (w 0x1542452c71f0389 0x1afc44d496b8846 0x1a346e688ba9327 0x1ad444d499980e2))) (q (q (w 0x9c03887fb119e 0x19a47568d7c8ff7 0x1ae46e685709383 0x15b448e88c11f0e) (w 0x27ae48b80710a6a 0x27fe2e48a790ded 0x1d8437487f916e9 0x9c345853513d6)) (q (w 0x5c26d8f888ff3 0x154431b80db090a 0x33ac75d85d10aa6 0x15cc2b884510076) (w 0x27ac7778b750c0a 0x15b43fc87210e4e 0x1a2c3fd80710a6a 0x7e443e4485804e)))))) (q (q (q (q (q (w 0x1fe64608ebd0212 0x3f4c21182cd10f9 0x1c45f587f913de 0x1fe601387fb0316) (w 0x15c42288ceb1fc1 0x2dd439d8c550c0a 0x12143fc87611dde 0x22ea242c7fb0a6a)) (q (w 0x244a3fcc8b90d5a 0x27ae03886ad1616 0x1c24d0c9a11225 0x121446680271a6e) (w 0x1ae434590d0890b 0x121445688cd00e2 0x25ac1664a79804e 0x2fb429a80c910d2))) (q (q (w 0x1fec4568c3980e2 0x244253cca79004e 0x29e44f58919092e 0x1216013818b090a) (w 0x12140138c390ff5 0x9c0388a790ff2 0x265a24bc813090b 0x1c8446a897721aa)) (q (w 0x28f481b84230d02 0x62c24286cb07f6 0x27ae23189549027 0x102c1738a9b0e1d) (w 0xe4c44081ef147b 0x230445b89970cde 0x1b2c336818b1026 0x2662337c7fb090a)))) (q (q (q (w 0xfac6bd87950912 0x1c429a860f149a 0x15c2244c0270316 0x188c3ca868d8d1a) (w 0x14d4244891307d6 0x125c013818b00e2 0x7e446244898cde 0x233c44188690d66)) (q (w 0x1c44aa810d0212 0x7e62448497004e 0x3d9427d84b513d5 0x1c1417e90bf1786) (w 0x1acc45885291f82 0x125c24481f91176 0xfec03884850d96 0x7e63fd80270316))) (q (q (w 0x121674d8125157d 0x21a4244cf091195 0x24c27c8fe6892f 0xd5c0268e9b19d6) (w 0x7e43fd856d092e 0x1cec3b08b7501e6 0x21da24bc95511aa 0x3e52337c8750d5a)) (q (w 0x125e0138071092e 0x108c55c849d10d1 0x15342b685bd13de 0x121224ec7430a6a) (w 0x27bc55c88830126 0x232c24e83571b5a 0x62c24b81f90ff6 0x30c434418b804e))))) (q (q (q (q (w 0x3a6c0498bec8187 0x1c40618357009a 0x3cc01381f90ff6 0x3e5424b818b1196) (w 0xbc2061c02700e2 0x14d4061823312d6 0xa5a061c1f90ff6 0x23c20c5ca471846)) (q (w 0x2462242c6b90d5a 0x121624288ef0d66 0x62c34582fd12cd 0x12762fa87a0892f) (w 0x18f424e8f61092d 0x255401380710ff6 0x83a24bc1f90186 0x125c7ca40918122))) (q (q (w 0x3f2a24bc02700e2 0xa543768e9b1fce 0xd5c2d98176893b 0x1bb45c4849c82ef) (w 0x3cc026829105fa 0xd5c0bb848512aa 0x1c42a6856d092e 0x30c0fc87fb004e)) (q (w 0x2d9c3af84be804f 0x2b6c2f085f10e4e 0x30c01382331f6a 0x1e12013c7fb03f2) (w 0x16ac3a3404d8e4e 0x5de1d18f9e8187 0x43020fcc48b0c91 0x874786449780de)))) (q (q (q (w 0x1d7e0a281608b7b 0x41d41998223108d 0x204e2288ca88ff7 0x220636589c11361) (w 0x259e2f285f7097d 0x266608f854513a1 0x1cdc01380c3118d 0x77464d88c493d7)) (q (w 0x3aa446549eb93d6 0x27ac53cc737118e 0x37124f5c89b004e 0x1fc44b84abf8bf6) (w 0x27ae4f588688fe3 0x15aa5c4c6ed0e19 0x11245478bc38056 0x27ae4f588d09847))) (q (q (w 0x2f2e3b08bcb12a5 0xe4c86488211749 0x30e62738f889043 0x32a61b780112101) (w 0x21a2675c1d710c5 0x86c8414d379efa 0x9c7e988d89af7 0x36de2d28f509b5b)) (q (w 0x237446b88531e8e 0x36b40e78fd303a2 0x1a403783371a6e 0x22726d6c14902c6) (w 0x28ba6d6cdad1fa6 0xfec4104dcd8cd2 0x208436d90109043 0xda446590730bda))))))))) (q (q (q (q (q (q (q (q (w 0x36b444d88ad118e 0x34dc4f58743004e 0xadc12046db90d2 0xa5a410c27f1f8e) (w 0x1b7c4c542d985b2 0x280e501878493d7 0x19e269bc35f1525 0x17d44444dad98fe)) (q (w 0xacc14b4e818bda 0xc442978b889d2f 0xe9c3f44e9ba1d2 0xeb43f44397872e) (w 0x88442343a78736 0x10b44e44e9d8666 0x1132111c2231e86 0x1ca43c049c98996))) (q (q (w 0x230a618c6d11862 0x36dc59a4ead9fa6 0x1c3259ac1cf0bda 0x36d4297860513d6) (w 0x23140358851061e 0x5840b181cf166a 0x231c2f687f111aa 0x32a23f8c149004e)) (q (w 0xdc196832f05a2 0x25344c5853d126e 0x235430785730aee 0x58c0f488831b0a) (w 0x52401388c702c2 0x22b475687f11196 0xc5419646db8db6 0x1b6e36d88688fe3)))) (q (q (q (w 0xe84199829b0815 0x2cd639b80c293d7 0x32a612890e91105 0x12fc6dac5c91e45) (w 0x1d943b186a30dd6 0x38c2756c71f0e4e 0x150c31d4e318b4a 0x16947b388a713a2)) (q (w 0x111425f4ebd8bda 0x3c3e76c88c29e1b 0x262c5f084e7196d 0x16c0b24cb78aee) (w 0x3d4610290109e8f 0x232c86483690bf6 0x32a47564f7d9106 0x232c86485fb0f0a))) (q (q (w 0x42d27c4c3fb1106 0x3e247be4fc78f52 0x3c3c1fd86db0202 0x1b7c24c86a09efb) (w 0x15a44e8878f0b82 0x1e1438f87290ea2 0x220c1e785fb009a 0x15b47be863d0c1e)) (q (w 0x3c3c36d810101e6 0x15ca026c027118e 0x201c21b49d18a66 0x3e2626184909efb) (w 0x262c03780591871 0x435a61cc1650aee 0x52c7a34fd18296 0x15cc16889369e8f))))) (q (q (q (q (w 0x22b24c5ccb71316 0xf3c7a8404d809a 0x1e141288eac996f 0x3ab62f683cf21d2) (w 0x1e927a8c5fb1105 0x3e3c278844d000e 0x71436886cb0e1a 0x335437687a585fa)) (q (w 0x32a444190e91d32 0x3cc7a88de90b56 0x13436d81010e6e 0x132654c027118e) (w 0x420a4dacca9136a 0x3712654c21d0d7a 0x220c86485fb1406 0x9c4da83fb14f2))) (q (q (w 0x13636d8101009a 0x231a4dac3931519 0x1e92026c027009a 0x1cdc74c8cd504a2) (w 0x43a43768de90b56 0x280c55f47a58bf6 0x383a501c5fb079e 0x169c6f44a7983e2)) (q (w 0x280c3d28364951b 0x10141f28cb28f4b 0x1344564a038816 0xda61b48cb6809b) (w 0x2dd462a86d12149 0x33563b0873b1d0e 0x218274cc897111a 0x1bc03588ab1d36)))) (q (q (q (w 0x3a6c6fe88e69d37 0x3ab41b44f518bf6 0x40474c85fb1ea2 0xda666a804d0db6) (w 0x210c87482551d79 0xda466a85fb11ee 0x3cc2b68e991196 0x231c02686db0202)) (q (w 0x2a4a026cf09004e 0x12ec31b43698f4a 0xda446547a58972 0x4040798a8d1106) (w 0x9c463804d0db6 0xf6236dc8ad009b 0x1efc0894cd5870a 0x53c5f041138af2))) (q (q (w 0x1b6c434414f8f56 0x1efe5ea88828db7 0x2f441c98eaf0f09 0x9bc4028d5c9d33) (w 0x16a42f689ad0cc2 0x7fc3df86529d5b 0x1b6c329c8d51d5a 0x20b40798bf89d7b)) (q (w 0x3af44654f518b7a 0x11347424ebd915a 0x9c75e88c6889b 0x10fc73d8dd09d0b) (w 0x150c2b14e7b8d96 0x431420c4fe18bca 0x17344414ff7932e 0x41ce6c2901190d2)))))) (q (q (q (q (q (w 0x360e3bf8d830c85 0x4206360842318ed 0x25dc4a98563119a 0x39dc31b4d839b06) (w 0x39de3cf85e50efe 0x159412081731d69 0x1c8c73b89771b46 0xf345d28f150de2)) (q (w 0xd741228ff7081e 0x1c8c6c14eb5861e 0x24d467a86f11e2a 0x360e1e683bd174a) (w 0x2334360821d1e65 0x1ad46c18b67132e 0x18440eb8eb51136 0x18f42b690731106))) (q (q (w 0x233c6c287610646 0x24c50b4d839186 0x1b2c4e04eb586ba 0x420e0a48daa9383) (w 0x420a85ac7170ae1 0x3cfc466508383ae 0x15a421188cf130a 0x14c4103841f02f2)) (q (w 0x1c8c4bb870d1c8e 0x33d43788f151cee 0xf341de8ba5126a 0x16b41fd863d0ada) (w 0x5f420e49859a2e 0x265c36989351fee 0x2144286899c82fb 0x9ac3cf86050c86)))) (q (q (q (w 0x24d40be83130e02 0x9c4c289970da6 0x5f675590731b0a 0x23341a682151e65) (w 0x190e39288ad119e 0x1b0436989350ef2 0x265c5b385e50aba 0x1d8431e909312e2)) (q (w 0x42022aec56d1d56 0x22fc4a985630ff2 0x3c5473b872312ee 0x33d414b89350de2) (w 0xf241e683bd1176 0x72a3fcceab0ede 0x324407981d7066e 0x22b432188830376))) (q (q (w 0x1b043b08b671d56 0x1794369907b132e 0x15743fc8971132e 0xcde6c2863d0ada) (w 0x1576148829307f1 0x190e1e689351e29 0x1d223fcc7351625 0x22fe3fc873506ca)) (q (w 0x19ac1ec83830e65 0x17942a189771796 0x3d243b08eef0ef2 0x2469343839faa) (w 0xce619c83210ad2 0x3f9c0d581a70199 0x1ccc3358fcb06d2 0xb8c29885430672))))) (q (q (q (q (w 0x2f7434e870d0c6e 0x25dc4a986f105fa 0x17ec87483d70786 0x22fc4f180c30706) (w 0x345c3fc863d0ada 0x1e121b4c7610e6a 0xda63b0836912ce 0xe0e46183a31105)) (q (w 0xf0e43490831105 0x2b621ebc35f0e91 0x349c2b146378522 0x315a3bcc7811b46) (w 0x37d245fc7830d82 0x36ac86449858b5e 0x5240ee821d117e 0x21a446688cf1136))) (q (q (w 0x22fe1fd871f0e6e 0x30c56cca891189 0x22fe45f889b10d2 0x22fc75885fb0785) (w 0xb0c62943c3930a 0x32461c98782917f 0x361643e8a8911ed 0x1a026d5c5fb1b95)) (q (w 0x372e36584ef0ab6 0x1c7c39187450ef1 0x68c3b18f0c8e8b 0x356478641a39aa2) (w 0x361c6bf86eb0ab6 0x21a22adcde90d96 0x1d3a3bcc7351df2 0x21f21adc5af06b6)))) (q (q (q (w 0x226a3bcc35b0ef2 0x1de439a80c315b2 0x2b661aa874e8ef3 0x372a6acd08b1cad) (w 0x2b646ac87490e42 0x3ab256cc8c306aa 0x108c4144d598416 0x20a639486c10ad2)) (q (w 0x1ca438c8edd0f01 0x8742f68f51207e 0x365c41487849b0f 0x16f40798d870726) (w 0x298c64648298bda 0x226445d8bd91e7a 0x22c445e90e71172 0x233435d88289173))) (q (q (w 0x2fa45dc89b11a2 0x15a245ec56901e6 0x173a343c6872086 0xef61de8ba519ea) (w 0x1e7a2e7c62916e9 0x17b431786ef0e96 0x4b449f474b8a2e 0x17b40e58318927f)) (q (w 0x2e8c0e78cac8397 0xc662f685a51e3e 0x1ca41e48bf90b95 0x181c44145cb9386) (w 0x1aec0e585cb01e6 0x72e2f6889b1e76 0x4b42d4881f11a9 0x26ea303c8690b97))))))) (q (q (q (q (q (q (w 0x150c31485691852 0x1d2c40f85a5097e 0x3a1c68b87610bda 0x65c72484be9377) (w 0x1d842f68f3b0e96 0x426c4dd81211a2e 0x23da3a5c15906d6 0x26ee5d185a52012)) (q (w 0x1bc3028f6711ed 0x14cc0a481650ae6 0x15d44dd4a638bda 0x22ac44b81e714c6) (w 0x1d2e79d874b11ce 0x1b445ce8c270695 0x2e8c4a88d570e62 0x2e947d248ab8bda))) (q (q (w 0x298e28a84ac9377 0x67c2e48e65052d 0x2e7636587270eca 0xce25ecc3f51b79) (w 0x208400580e71086 0x150c3c087330642 0x383a073c5ed0ec6 0x1d0407341e583ca)) (q (w 0x220c86490f081cf 0x35641fd88690b9a 0x29944a843218bda 0x345c25f4339900a) (w 0x18ec29186569043 0x16a44028821097e 0x2f2446a48218bda 0x20847b382cd0872)))) (q (q (q (w 0x20862f6856d10d2 0x2745fcc06b1bf9 0x6740d290c9118a 0x18a4722838507b2) (w 0x17b45e589710a86 0x248a04ecd17097e 0x225c2bb8e9b08ae 0x18142e681491bfa)) (q (w 0x288c5fc8860984f 0x309c2ee838507b2 0x150c3c087850da6 0x230447385ed0ec6) (w 0x1e043b28db487b3 0x23dc1ec84bf0da2 0x27641085ed013a 0x3e121eccd172149))) (q (q (w 0x39140cb80090242 0x3cec68b84bf0a86 0x17b47b0818b052a 0x16a409683388013) (w 0x2446a43398bda 0x15942ba887c8013 0x12fc47385431b5e 0x16945be8f230de2)) (q (w 0x3d840c582fd0012 0x1f8c00640098bda 0x150c2b2811b02ea 0x16947f1863b0482) (w 0x16a45f988d48aeb 0x3bcc2b447e38bda 0x436428081a708fa 0x1e7c2418ebb05c6))))) (q (q (q (q (w 0x2f2c31787230e76 0x1d844b88c550dde 0x11f628b84b90bda 0x225c0358a2310c1) (w 0x230461385cd1bfa 0x15b4461847d11ee 0x11f63f188690bda 0x145c0c582fd21d9)) (q (w 0x11f62f6847d1ec2 0xc441588a4f041d 0x13e45be84b505fa 0x11f478f8f6709fe) (w 0x368c22642b18bda 0x2e740d1444d8bda 0x16a410586608347 0x36bc70b8cd488fb))) (q (q (w 0x17b44b885431c8a 0x1bec5ec47e38b52 0x251c6d790d88df7 0x195c0ff84f51c8e) (w 0x230631785a904de 0x1be412a84750d55 0x14605c805084ab 0x382a05cc0e3026d)) (q (w 0x13bc4d88eb10e4e 0x226a23ac6cb1aa2 0x1c7c75444ef9052 0x62a37cc5ed1aa2) (w 0x131c2194b9d9ec2 0x2f661058d769797 0x3d025fcc17d1b05 0x2e5449582cf1a46)))) (q (q (q (w 0x5c63587ab1e7a 0x40fc199871b01ba 0x131c36089970726 0x8748288a510cf2) (w 0x309e3c580270cca 0x220c20e8a591b55 0x32d442882072192 0x19147848cea94b3)) (q (w 0x32b60e881649853 0x102266ac5090c95 0xe5c2054ceb85d2 0x35de75588c29a47) (w 0x309c6bb8bf911c1 0x22ba5fcc8d50d76 0x2fe4613c8d5066e 0xcdc4614bf99136))) (q (q (w 0x2fe419bc32311aa 0x29660eb8a5897f3 0x16f43c080f31e25 0x21a40f08a588b7b) (w 0x230c3078fb303ba 0x2c2c46588cd17f2 0x2a162d68a8494b3 0x232a5fcc25d1e5d)) (q (w 0x1d7c82b4a5994b2 0x32cc691475f81ea 0x41440a58c389a47 0x348c3af80030002) (w 0x2fe45eb40039902 0x102c20283e50f1a 0x97c5c9475f8cca 0x5840b38f330ade)))))) (q (q (q (q (q (w 0xe5c3c480f50d82 0x187c828875f0726 0x33aa001c0030c32 0x115c7d0456f87d2) (w 0xf24800475f877a 0x1e3636589b1079a 0x10fc786875f11ed 0x1a1c49187b90846)) (q (w 0x1d8c1e683c91382 0x35444d887270e52 0x19b43b7897912ee 0x5f446146878d96) (w 0x1b2c4cb89c11b06 0x1d7e0eb889682fb 0x39bc34385fb02fa 0x19220bec337184e))) (q (q (w 0xef4281851b04d6 0x22f478688c3157e 0x26c43b187290d96 0xcde0be860f1aa2) (w 0x15a4385851b1e19 0x21ac429812d0606 0x1c12343caeb03da 0x3acc34386490a06)) (q (w 0x1e344578f3b173a 0x1d8c3c786df066e 0x35444d887290ea2 0xcde0be860f0d96) (w 0x17dc2f283bd097d 0x1b7c250870a877b 0xef45b387510f1e 0xae400e43bd8d96)))) (q (q (q (w 0x75c442401d81a6 0x190428183bd0573 0x183c19b85fb0c8a 0x15a20beca5902fa) (w 0x5f219bcbb9068a 0xa5a0bec8cb1616 0x75476a43038606 0x218c0f6884a868b)) (q (w 0xef62d68dd083db 0x53a147c28f1005 0x36220a6cbe1029a 0x18c60a414f80c6) (w 0x1e360318aec8d0f 0x3fb23dcc7c10f1d 0x1f062b885730076 0x5f2401c6bf1189))) (q (q (w 0x9143af49798c7a 0x286432281cf06ba 0x9164bc835d061e 0x5401d81d70225) (w 0xcb4195857101b6 0xf8419a89371422 0x73c210841f0726 0x56401382450c8a)) (q (w 0x22b44bc830f06ba 0x36e4bc863d02d6 0x220a122c3ef0f29 0x36c461433583ae) (w 0xb3c69940db9472 0x25e679e8b950fea 0x124c2478013086d 0x36e30880da932f))))) (q (q (q (q (w 0x1eca4e0c3a30809 0x21a2508c10501ee 0x10fc25440db81b6 0x6ee0dd88c294b3) (w 0x12fa06dcf0901b5 0x3c7446a4b959fc2 0x238435988d69773 0x2e7417e8b8897c3)) (q (w 0x21dc359886c97f3 0xc5c0a58fa6982b 0xcb40b089eb0666 0x59a613c3a30202) (w 0x4046138c399f72 0x20a446f4c278746 0x3ab46ac89e7113a 0x21d4414886693cf))) (q (q (w 0x230a4f3c9e710ca 0x72c43a4ceb9ab2 0x5f44f38ceb10d6 0x22ec45c4d2381b6) (w 0x5f42f689bb0602 0x22e61b18d230e86 0x227446f8829115d 0x22be1b1817d1172)) (q (w 0x195438686f3038d 0xc047918729089a 0xb9443f870c838f 0x1d8c79181c7083a) (w 0x17b41e489c30602 0x17b44578b9d1186 0x20a446641c782fa 0x232c45688299136)))) (q (q (q (w 0x22e61b188af81b6 0x26d245dc0db1195 0x145c3798f19039e 0xce619c812d1d5a) (w 0x220c0f380031199 0x21a43a5889b119e 0x17b41fd87430672 0x22e41b188bb1e76)) (q (w 0x22ec2f68b9d0582 0xc62001c1c71172 0x17b47b3860513a2 0x5f44f381c78292) (w 0x43bc31d431981b6 0x270c4ba83010ec6 0xc645ce88c30673 0x15b40be85ed1ece))) (q (q (w 0x18ea0bec00306c6 0x207c2a18a8508d2 0x16940968daf1086 0xc662f68f670a52) (w 0x3a843a085590e65 0x3664386877d0de2 0xcf454585290b4a 0xdac60788ab0726)) (q (w 0x3c7c5ce81cf0632 0x22e445d85ed0b4a 0x15b4001817d07f6 0x230a001c66b0e86) (w 0x172a0bec8cd0396 0x4b478c839317a2 0x108c56641cb839e 0x115c32988bd10d2)))))))) (q (q (q (q (q (q (q (w 0x226c46788c5115a 0x1ca46c98d731d0e 0x17b400186cb0f02 0x115c566433d9176) (w 0x233c462886906c7 0x36bc19b84231136 0x1ca46c98d73067a 0x22ec2f68d970f02)) (q (w 0x24aa001c0030d96 0xcde58d86230e26 0xcf62d285ed1861 0x12922accd89101d) (w 0x21f22e5c4af008a 0x33ac4344653936e 0x1bec19046f39176 0xc8646a85ed1376))) (q (q (w 0xc8437dcbbd1189 0x6ee0dd88ac8643 0x23523a0cb271189 0x1bcc19081bb0df6) (w 0x18ea0ddc8bb0006 0xf6414a82e101ce 0x19ac3a1856d1376 0x13fc001830f0bda)) (q (w 0x39c19c8b9c81cf 0xc3c0dd8f6716fa 0x22ec2f680030ada 0xe8c76840e79186) (w 0xc8615888208377 0x12d2004c2b10011 0x3a621eccf671a9a 0x39c75681cf0bda)))) (q (q (q (w 0x11a418c85748de7 0x3d9c25a83d9141e 0xc6675685ed0a52 0x1e0422890810949) (w 0x1d442b885a50a52 0xcdc58d893710da 0x21d42f683eb0c46 0xfec00183210de6)) (q (w 0xc6219bc8bb01ce 0x19bc19e8f671792 0x22ec2f68337090a 0x270218cc0030ada) (w 0x71c04e433783ce 0x22ec1fd82b10012 0x2600180e70632 0x124204ec0651995))) (q (q (w 0x3b6400441c7802e 0x40ba004c0e70632 0x309a073c4571eae 0x68c6a842b183ce) (w 0xc6646581a38bda 0x25c446087e3097d 0x3a1c36c86d70bda 0xc06d8318867b)) (q (w 0x9e425740038012 0x9e600188ce8013 0x11e218cc1491959 0x3e3c35086a3009e) (w 0x15d61f4840287b3 0x22ec13c8ceb0db5 0x5643c583208cdf 0x36c190ce851176))))) (q (q (q (q (w 0xfec45782790db6 0x564691466f8cde 0x1bee12a84be8de7 0x22ec33781cb1d59) (w 0x5f445d41cb8de6 0x1d2c303417d8cde 0x3b42303c8bb0e86 0x1e141c9886307d6)) (q (w 0x17b479d81cb1d5e 0x181c76c866f1176 0x5f6337817d07f6 0x22aa0e5c1e71935) (w 0x2e72303c5a506d6 0x14a45fc4295852a 0x3f9c19f82808de7 0x1bb428b813f093a))) (q (q (w 0x1e145ce8bf90b92 0x17b47b082951586 0x1c9c0e2818a867f 0xa54561833f0e3e) (w 0x15b419fc5ed1ec2 0x5f433788bb04f2 0x17262f686f2893b 0x9e4337817d093a)) (q (w 0x3564190417d9176 0x22ec13c80db0db6 0x15b419f817d04c2 0x5f413088bb04f2) (w 0x20c450f884282fb 0x1b6c190c5ed1fc6 0xcfe13c88bb02fa 0xb5c09f846f137d)))) (q (q (q (w 0xce437686070e1a 0xc847b38529173a 0xcfc2e485ed0e86 0x9e445d817d0ada) (w 0x1cc46e7878682fb 0xd4c49f834f0e56 0x220413c43218792 0x1e1a19cc5ed02fa)) (q (w 0x95452380cb0cfe 0x1114224800d097e 0x1ca439885450a86 0x36bc1908d570e46) (w 0x19a43b785a9025a 0xc62065c3230bda 0x2274435832180de 0x32c2f68e590792))) (q (q (w 0x9e40be88bb0672 0xcfc7598e58867f 0x5f445d83390bda 0xa5c37d800c867f) (w 0x1d943b186d70db2 0xf244e187890e3e 0xc84442449d8cd2 0x4cc44d849d10d6)) (q (w 0x17b419f8121026a 0x5f445d83390196 0x9540c540cb84f2 0x1b5c36c800d097e) (w 0x1c7c3b18121026a 0xf244e18e590f12 0x19a419c80cb11ae 0x22ec2f6827902fa)))))) (q (q (q (q (q (w 0x1b6c19e8ebc8197 0x36e0be827901b6 0x35443658e131149 0x5f413c8a470cd2) (w 0x32c1fd80db0bda 0x22ec2f689b11176 0x5f445d81a302fa 0x32c33489808197)) (q (w 0x230a065c17d04f2 0x36e06588d1130a 0x23420bec6b10b79 0xfa45eb418b8196) (w 0x101429d840b07ca 0x12fc87281ef09b6 0x17ec2fb83831106 0x201421186c102fa))) (q (q (w 0x199410e867b18ae 0x231446688d50d6e 0x232c46788ad1136 0xfec0c585af0ff2) (w 0x14ec62740db81b6 0x7bc87284db0816 0x9e6544886a8347 0xce60658a8910f1)) (q (w 0x36c19c83c304f1 0x9e646288cb1136 0x22dc4588a891131 0x36c13c833990ce) (w 0x1bbc65d8a3e84f3 0x62c39a836903c6 0xcf6465827907f6 0x218c25f83a30345)))) (q (q (q (w 0x5f42fd85e50bee 0x19ec3608423084e 0x21f4332821d18ae 0x2a2435b876f10ea) (w 0x1ec43ee8ca882fb 0x3dc082898b0296 0x21dc24b860f00de 0x226c0be89191246)) (q (w 0x2284804887282fb 0x36c13c833d02fa 0x36e06d8339118a 0x5f645186af09dd) (w 0x36c0be86b71051 0x1ac4277417d919e 0x5f447888ef113e 0x21a206dc8ad01b6))) (q (q (w 0x5f606d818b06b6 0x3c740ac87791b09 0x5f444d88cb01b6 0x36e06d818b15b2) (w 0x3aa20bec78b0ef1 0x17b40c590e30e8a 0x3c7451540db81b6 0x2c4c36d83231526)) (q (w 0x62c46580db0e6e 0x232c0be88d48347 0x1cdc58986db0346 0x1b6a0bec0db0316) (w 0x5f439b8ad91626 0x36a0bec0db0316 0x32c468817d151a 0x18b42cc858481b7))))) (q (q (q (q (w 0x62e23586a682fb 0x68e10e86bd1b1d 0x336a13cc59b1a35 0x77464d43399a76) (w 0x15042c88584867b 0xda63758ba8867f 0x154a1e1cd050019 0x4240b043e5946a)) (q (w 0x147c37e8fa2884f 0x350a24bc2910972 0x137c85a449d8d82 0x7dc32444ef9a62) (w 0x1a8c52b86a083ef 0xe140d281968b7b 0x14a440245c981d2 0x181e2f089648bef))) (q (q (w 0x19be21486af18ed 0x342c4758909120e 0x1e043608de91aa2 0x23e2353c7630bc2) (w 0x14a43538d0b100a 0x161c005847a8d4f 0x1e141c285c9032e 0x2f441c188ac870b)) (q (w 0x235c537848e8707 0xa545f688d50706 0x16140748451032e 0xe1439f8b751cf2) (w 0x140c0e785471c86 0x196c6a881ff1c4a 0x17843b184bd0cae 0xe8c60540e98c0e)))) (q (q (q (w 0x31dc4844197821a 0x1b046a8890716ea 0x2f4448743838f02 0x10a43c283930706) (w 0x236c47589070d72 0x1d8c7128d5101d2 0x9c2f0865b039e 0x4240b340e98c0e)) (q (w 0x21c447588b500d6 0x6943c2438390ae 0x17843b1865b1c86 0x6940138382834b) (w 0x196c0e7820f1396 0x14bc3b180e90c0e 0x36921c1c5e10cae 0xe1439f8e791bfe))) (q (q (w 0x21c42e4c5471c86 0x1d8c3038027097a 0x178432d8383040a 0x12f42e446af81d2) (w 0x178432d82050ec6 0x1ac35c8c348b93 0x172442b890711d6 0x354429783830d5e)) (q (w 0x178432b85030ec6 0x3a630380e9004e 0x196c29785c9041d 0x6960d285e10cae) (w 0x195c0d286a71215 0x14a407480270bc2 0x23420d2c5e10cae 0x1cfc73c81690e9e))))))) (q (q (q (q (q (w 0x181c4648e43070a 0x9c07481a503fe 0x178432d8763097a 0x195c2fb88c681d3) (w 0x124a074c0e90bc2 0x20220d2c16519f2 0x3c121c1c16515da 0x764429438580d2)) (q (w 0xf346b345c983b6 0x17de2328584879b 0x1c2a303d06b0f21 0x16642fb46a789f6) (w 0x9405745f78c56 0x144a012c1b1035e 0x3fca289c5990c56 0x1cb435546af80d2))) (q (q (w 0x28fa355c73f0b0a 0x2d5c25f46d78e7a 0x17c42ce820b0db3 0x13c425f46f38bc2) (w 0x9bc6ae8fc88df7 0x35723a5c65b0c4e 0x1de632d826f0c4e 0x167410586f30e95)) (q (w 0x1d2e3158ddc8de7 0x3f223becb7f097d 0x189c07447878a46 0x5f639e817c81d3) (w 0x16323f1c71f1825 0x231a402c513156a 0x175c31c48218bda 0x3a922ebc5870b16)))) (q (q (q (w 0x102a414c6f508e2 0x1f92421c2ef0752 0x303242bcd9b180e 0x319244cc73d0c5a) (w 0x34fc0b081670066 0x228e39b8ba8913f 0x229685c804f05a9 0x2a3a455c3af21b9)) (q (w 0x3002457c23b16ee 0x155c2a980330026 0x1a62458c16102ce 0x3cc40b28035006e) (w 0x22de0998d94916b 0x232445cc027118d 0x22f603888da9177 0x23065948c190aed))) (q (q (w 0x24de1028b410835 0x85438a849d0d11 0x12761d28333065a 0x259601380cb11f5) (w 0x41024b8c3a50655 0x30820d1c1a30e2e 0x381c1e149758c66 0x11ac39f89890b42)) (q (w 0x18b44a3817c8787 0x26062ce865e82fb 0x123a4dac62d0dad 0x26e422acd3108aa) (w 0x27063b08b66936f 0x41c24e1c4e51371 0x14e42a949cb81fa 0x192a07ec0fd13a3))))) (q (q (q (w 0x11ea4f3c6410382 0x17ac5a84a0f89e2 0xd861b08994943f 0x190251acad50aa5) (w 0x18b44c04a578c2a 0x68e08481a29303 0x15aa537c35f169d 0x18b45844a858bde)) (q (w 0x2a360f88ee29517 0x22da0c5c73f0315 0x409c23c48b78bde 0x2b3601a8162956b) (w 0x1ec233bc9ed0ced 0x159a4f6c0f9020e 0x27642104ad98b22 0x16a45424b098836))) (q (q (w 0x2c4e3158dfe950b 0x3a9258dc6271bfd 0x1c9c3b3876913fe 0x3ff24ffcb750dd2) (w 0x4ac2b34b278a5e 0x544513800c96a3 0x1c842cb85891bfe 0x4b41a44a278e5a)) (w 0x2ea603a800c96ff 0x101a5e8c0f70f51 0x203c66520da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9335088446317437706327),(2,220453289377796),(4,65289669010055928265121957),(13,8412530502476195242009),(14,515044718533180521813973803150),(18,544755279439118145865691381904),(19,16979255381),(36,1035941177416278159),(38,76473081297118850762317849),(40,59848285179029953738506375),(42,144128933447737351),(56,66527433515093),(57,21762140573662811898560516),(60,972888033719361671),(66,68726724984883),(72,60755606746556278678683785),(78,3837377671030823395333),(79,68725181653069),(80,722987208043732520057752944644),(89,125907236135081),(90,1013431426019328157),(91,15944596504596),(92,6641530511650326749316),(95,9335083946571133788180),(96,623989487689483388551901184148),(97,136905708183753),(98,292758717542432797),(99,274855634311405921422960656412),(100,47834460495897),(101,139102516093015),(109,9335079439123485098071),(112,4021840617514677665836),(115,2109625644049759155239148303990788),(116,1139534415481471191),(118,1121527164602957921),(122,1823973793681547270),(125,1148524019194241177),(126,5704687635),(127,1139536614907093149),(133,105015239254048),(137,25388475337673277540712452),(138,25389360799404313821626372),(142,815233455163998236),(156,954848893111279751),(157,954862087519273109),(159,130857387475110),(166,1787980734951661572),(167,15089828488003660734473),(173,4665511347147453021144332090482857),(181,8265100717857529208985),(183,139652338819104),(187,572010483352510493),(190,9408911458012673679558),(197,1040455773166575782),(198,7121289988698641997972),(201,9224371956933029240979),(203,382843356084346909),(205,122608030015634),(207,1139536614974136489),(209,3726625148993387438105),(210,40878264097695863098152565067800059912),(217,544759510679549845812714504325),(219,47834259333127),(221,35738289086493),(225,1013431975439237273),(226,1108012517094187174),(227,3837251568588701106181),(229,2693517391279308349460),(242,328778717394550801),(246,5756068777312087449624),(251,436900846270685201),(252,3579091728801565245449),(268,1040457421158785193),(273,3837377671029682503685),(276,3837314625581896466439),(290,69826371108911),(294,9408979010356273127603),(298,9076838540037728886919),(304,1026930677478531177),(309,85771571437601),(311,1013430876934627488),(316,140204444491991),(324,1148557009711014109),(326,238715522013962260),(327,175375997321260),(330,139102986395829),(337,140204511649982),(340,77077322904563873509220500),(341,8707894651362471190696),(344,30226355516597670351446041),(348,864776896872185889),(355,1639370194458026028),(358,1013420430231675033),(361,13429792690594187280428),(362,140203236565158),(364,105015844151468),(373,1639370194458083389),(374,4362461201),(376,139103590449316),(377,53331213426705),(383,106115355779217),(385,102266461061265),(396,47830702170120),(400,391853302507347993),(403,68009493705635181274251412),(410,10469777441),(411,292768064196550681),(412,9408812373322910736582),(413,1013431975707672733),(414,436889298781020180),(415,9076811516241478590662),(418,103912372183069),(429,136903493329049),(432,136902688120985),(433,31435871731112847029379097),(436,1108012517295775942),(440,83568588398613),(441,3209967671400791711748),(442,1148524020670898357),(443,3689691127350883926025),(444,1013430876934242449),(445,490925348289396781),(446,1148548212476879039),(447,1031430429688012936),(449,27203708975707366006923272),(450,184663529318678545),(452,954878033323925636),(454,562985691106377760),(455,1108009767241474203),(456,1148553159809392795),(459,1819489987679600669),(463,98966247743509),(467,1819487788119474205),(474,55617081744409742328144007),(475,88859885128367218314510359),(478,8449568167941815607444),(481,69823399128566814393819289),(486,139102986444973),(491,136905708019881),(492,40878588655866629155443301688869945492),(493,9298023808193998979227),(498,46733271146516),(512,68726725025845),(515,31435871794158843229233184),(522,1139534415213011140),(531,382835107532316694),(538,1819489987679658030),(550,626466576952128180762808254664),(554,3837386691974577856580),(556,68723503702052),(561,810733705034899477),(569,8191327264457945718919),(570,1139547610292125864),(574,8302025742199268319385),(577,1013431976714690720),(578,1035953272043544681),(579,67623992074276),(580,15033098265),(587,9371981930072179581093),(590,8449491560009778503700),(592,1139536612759666865),(600,9408974511706864222412),(602,1013420430365892761),(603,224306412503116),(612,906210194384796718875747663942),(625,436900846203305999),(628,38387453479846891496267846),(630,743151120033816644),(631,3837386685927398170694),(645,53331481591825),(648,468430992873914404),(649,1013428127551529120),(654,8449622213886123122823),(661,722988418703555085364703068164),(671,14757823148216879308818),(684,1463717709329129476),(685,9335174024613211054177),(686,17047216301),(695,571992889958408224),(698,571992890830880815),(700,213856219611140),(707,999917878962077846),(710,1013428127551529110),(733,136904701681790),(734,9076870067985174610088),(735,68009493773195772754575508),(739,110016861820448766920589377),(740,105562780213273),(741,972891882211803271),(742,47832312815641),(743,1148555359436939483),(745,8191322753158112985223),(747,628947897159993720095716720790),(763,9076811512392852299977),(766,1139548160047816861),(771,4685968447862754230310),(774,1013398437112578076),(781,9999933525),(795,12886466733),(801,1148557009710751933),(809,9371617095063800545304),(819,88859885128368867581952006),(823,486445391383535689),(824,1139510219983585308),(827,76472675504751638831972420),(835,184665178854596613),(838,4095650118955552137298),(839,27203967239142594794635270),(846,1148557009711120574),(847,140204444541154),(850,1139536611954204825),(851,1062963875161890992),(852,8412688192242479177875),(853,71939609662750368669941926),(855,22541666271249),(868,8412471985919958523928),(875,1148557009174118615),(876,8302016736649750872224),(877,1139537711398584407),(889,1139534415212847257),(891,9408879933363091505321),(892,1139547610292166869),(893,119860794851527),(928,900789751375388694),(930,626472924624391943853216170169),(933,8302007728900203085969),(939,1013398437112283152),(940,572024227247915055),(942,118478567708927282362253318),(943,1144000075715584033),(949,9076816018191502762162),(956,8302025743849005654176),(958,68010047315149916877668502),(963,8302025743298578620569),(966,238713322386694149),(975,140203706269886),(976,85772108210197),(978,123160269340877),(979,1121531561441304760),(980,216055242866692),(981,218254266122244),(982,9076816018191838306482),(983,213858904293420),(984,222652312633348),(985,224851335888900),(986,999917878961578119),(987,9408979014205906165941),(988,110621398517228527652814911),(989,563001636575395866),(990,1842018978516606982),(991,85770430324789),(992,252568181091784311385539313736),(993,6510329881),(994,1116994422614433833),(995,76473081517828225436754088),(996,3318043),(997,9076838540038467322057),(999,3219749),(1000,3252517),(1001,1148537765438759088),(1003,3350821),(1005,3252519),(1007,9076838540037124849811),(1008,216057927548972),(1009,1130522268155822230),(1010,217707194990636),(1011,213861052039244),(1012,222105241501740),(1013,224854020571180),(1014,29319956358351318570876972),(1016,32989308690452),(1017,3350833),(1018,216060075294796),(1019,222657145061452),(1020,140204444393625),(1021,30527775292244086690578438),(1022,3726535066004918345748),(1023,75263897376242569917694104),(1024,8449626715836416032917),(1025,109959283810345),(1026,8302003220902125445140),(1028,3320765255821773955076),(1029,3252549),(1030,3318085),(1033,896324634721984520),(1034,3318087),(1036,3318097),(1037,3984965149811403989012),(1038,217709342736460),(1039,9408979012007151444116),(1040,139103322218580),(1041,69826370846779),(1042,3542180230654153293840),(1043,4021840617514677665853),(1044,1148544913740849359),(1045,6789217066326187810969),(1046,3837377668281373466665),(1047,1148541615004664012),(1048,1040455222470844551),(1055,959377234770149510),(1057,562985690569449504),(1058,1026930674324283433),(1059,18135842856281024290144260),(1060,18135842856281025699545094),(1063,69219342056131922356371588),(1067,1783494176277905440),(1087,123709689569484),(1088,9335092958719802507432),(1100,1148557008301646014),(1103,3726625151740757090324),(1105,1121527164602982598),(1106,140203236565127),(1107,127007486189734),(1109,562979093835259945),(1111,8449568153646822228101),(1112,3136297815085148217364),(1113,9187433413538822389784),(1114,299612925378856203508879925255),(1115,1013428127954018461),(1116,16980279383),(1117,16980295892),(1118,7896071221203576725568),(1119,2361444477154198085648),(1120,631424986975536369779006291990),(1173,463922444504809545),(1174,463924093772251215),(1175,69827377741886),(1176,51682885672982),(1177,68726255427661),(1178,140200686117036),(1179,8301904132363334828189),(1180,108313439240333),(1181,53332152991769),(1182,382838957635182617),(1183,7859182273494592667801),(1184,869294245831483545),(1185,9408812373322977894598),(1186,130857387319462),(1187,140203706269907),(1188,8449581680390435315848),(1189,66498963579883003948712076),(1190,51682885394454),(1191,959353042293014660),(1192,9335115471769868869780),(1193,140204713017564),(1194,5839167508),(1195,9408852906269715611798),(1196,99516071190662),(1197,8523849788),(1198,7969952822025367224453),(1199,7969952822025367494789),(1200,270245118056046617),(1201,126456656355462),(1202,1139533859148005463),(1203,139103053717710),(1204,161084493905996),(1205,13221142610),(1206,495453140528439366),(1207,977347095474798616),(1208,562985691106394148),(1209,8117540287063797440665),(1210,140202699579596),(1211,140204712960220),(1212,311992023466418580665611681865),(1213,977365238222061640),(1214,58337533764408135539343493),(1215,3837377677628765970468),(1216,9408852905719489626265),(1217,106115288473640),(1218,136903493427353),(1219,101709120864280),(1220,1040449724912705683),(1221,38387158331941711673212932),(1222,968384434159108228),(1223,833265441161150488),(1224,8302007727800893153481),(1225,92367097765961),(1226,136902688047257),(1227,802216581217963559589350285382),(1228,1139529467276009619),(1229,292763115857453076),(1230,119307279958088),(1231,136903694655657),(1232,8486529217774857560160),(1233,689132662241525788),(1234,1112492474403037332),(1235,69824827531289),(1236,8117540287063462060180),(1237,9335115477815639122096),(1238,1013430875927609497),(1239,84122639433780),(1240,139103590645948),(1241,572010484829167686),(1242,1148557009174143191),(1243,17282053276056533804912920751124103212),(1244,3320765255823988736044),(1245,139102986444974),(1246,959370087072440467),(1247,117110136283270),(1248,140204712960188),(1249,28715308972093318854197292),(1250,990910129817165977),(1251,74659618924862195027583140),(1252,1026935627428962436),(1253,1787975784867209222),(1254,31131979875570177766735876),(1255,105007722922016),(1256,5704417299),(1257,121510330744989),(1258,101715093651496),(1259,68916741666347340694356100),(1260,105015844151461),(1261,139102986543292),(1262,139101979771037),(1263,7969952819276588228755),(1264,37479061866046405432672284),(1265,17114800312),(1266,136905707921577),(1267,6510215231),(1268,869295894495002760),(1269,292763115857379348),(1270,1824004580007124998),(1271,47834460618772),(1272,69825498669118),(1273,139104194699472),(1274,9335052421375286984858),(1275,9335065933273479381197),(1276,1139548159376588957),(1277,139103053660317),(1278,46733808001044),(1279,140203236507817),(1280,139650796069031),(1281,14905541204448148529184),(1282,1139548159779184797),(1283,1144045712428294318),(1284,130855844028613),(1285,8043753310768959438996),(1286,8302007725051375820960),(1287,1035942826683719814),(1288,1842001386330562566),(1289,118207768879236),(1290,7969862734086948462728),(1291,869295894495019144),(1292,9334921797191997825177),(1293,9076816019291618558130),(1294,7969952819276588228756),(1295,8302007727800557576352),(1296,117108257235078),(1297,1013431976714281105),(1298,972888033584619529),(1299,8449631224934608576665),(1300,136901614051380),(1301,136901613223960),(1302,65288783381671362859958405),(1303,1031448573777617060),(1304,972890232944361608),(1305,972894631259349128),(1306,68725181480980),(1307,83023128215684),(1308,6510329921),(1309,69823350833184),(1310,1062902842735951904),(1311,1148557009711120606),(1312,130855776870576),(1313,702645111263600673),(1314,25691813696313195137073177),(1315,139100905971886),(1316,30226466255621554296102916),(1317,563007134804353069),(1318,572010484829143110),(1319,139100905914525),(1320,463926291520200745),(1321,486445941139333188),(1322,468429892288651341),(1323,6510215247),(1324,8449568166842304348296),(1325,3837377660034230853670),(1326,9335160511064878760114),(1327,46734747541533),(1328,15973351533),(1329,972891332456005768),(1330,139104127500494),(1331,3726571104149598183449),(1332,9335174023512558469304),(1333,53332622712857),(1334,117112149426308),(1335,1121520015763841193),(1336,55531042054164),(1337,125357748035604),(1338,869299193499615293),(1339,16711868629),(1340,328798508603850769),(1341,15973613741),(1342,101716705206406),(1343,1135037963283595468),(1344,972895731307806868),(1345,140204578291884),(1346,8301994207652605010068),(1347,47830903496712),(1348,436896997510029337),(1349,9408947486809692741782),(1350,292756517445337105),(1351,1031448573777313925),(1352,83015275585544),(1353,16711999672),(1354,201764276387884),(1355,55531042127945),(1356,71333560125763489279221905),(1357,14026547232),(1358,8523849836),(1359,5704671252),(1360,15905824890),(1361,1031448570488660090),(1362,562996687028002841),(1363,69827377504309),(1364,8255086612),(1365,46732801245204),(1366,869298094524981415),(1367,8523620384),(1368,1135037963283333292),(1369,12684599418),(1370,68010194884595608055971974),(1371,1031448570488660053),(1372,125357748035653),(1373,136901614182452),(1374,68727664648261),(1375,1139540462392582301),(1376,9999917124),(1377,1040433780048076967),(1378,8523247041900530950301),(1379,1148541613527916713),(1380,68726725189652),(1381,468430992672219143),(1382,175654130839355399),(1383,106115557138606),(1384,103915996954781),(1385,9371594577066536345673),(1386,8389287996),(1387,68725181546556),(1388,8302003224201265709204),(1389,139103590695076),(1390,851279296895164548),(1391,382843355278901268),(1392,828761849185280148),(1393,382835108740366361),(1394,125907840344228),(1395,454910296507785241),(1396,328785314934104086),(1397,864776896871931929),(1398,238708374114467845),(1399,3726571094801937383449),(1400,8389099571),(1401,68723503702036),(1402,9408812373322977427551),(1403,7674624745369370738828),(1404,8449599696438547423365),(1405,7674552683927042113669),(1406,1121523315103957145),(1407,46733606690845),(1408,139103724937380),(1409,6510329885),(1410,4095636594410358423596),(1411,4095636596059961507884),(1412,7121289991448763343008),(1413,6510272577),(1414,68009493773195773224362132),(1415,53332153114646),(1416,1121531561642467481),(1417,74357239914028594649227399),(1418,136905708282057),(1419,562985690770677785),(1420,140202699579488),(1421,74357239927539943622721671),(1422,1031448024021803144),(1423,1121531561441239193),(1424,15973589168),(1425,136903627808952),(1426,13825794191),(1427,1013430876934512785),(1428,4058752127208035762198),(1429,7121298997548305088657),(1430,8265145769249046364316),(1431,47834460299289),(1432,9408708775686396182673),(1433,1139511872942645421),(1434,136904701550793),(1435,1148524020201070752),(1436,66497856833787026402869393),(1437,74357239914028594649227462),(1438,9076811514592278274246),(1439,77076142303933757819977876),(1440,106115557081245),(1441,869295895300382880),(1442,8412562077158187901096),(1443,8301904129064263073949),(1444,38387490413869084560539692),(1445,3837386689776091471910),(1446,1013428676904648840),(1447,136904298799288),(1448,7969952822025031721093),(1449,9335065929974206242976),(1450,1013431976446255264),(1451,1013428677844263072),(1452,8302021240249377882269),(1453,9076870067985173766183),(1454,136904298659993),(1455,463922444504735766),(1456,846777897163235461),(1457,1035937873579024425),(1458,140204444541157),(1459,139105000005820),(1460,69827377684542),(1461,463918595878494230),(1462,9334921797192333394068),(1463,968391031027835033),(1464,1148553160883462334),(1465,1022420481855627428),(1466,140204511650014),(1467,1022418282630906004),(1468,9408965512751396298927),(1469,9335065929974206136480),(1470,130856984846512),(1471,7859159753297432559769),(1472,8707800057628622971040),(1473,1040457422433992870),(1474,869299742986707031),(1475,9298023808193663434908),(1476,127007553093807),(1477,495453140528439334),(1478,85767611654165),(1479,8301827554674377588872),(1480,66497856797758229383905413),(1481,544992186539229222),(1482,9335025395928359600324),(1483,1139540462862303355),(1484,69827377684545),(1485,1148553160883183793),(1486,139102986346670),(1487,65289853477490068022427795),(1488,1013428676904665224),(1489,9335065929974743187604),(1490,139101174472878),(1491,1135011022027219100),(1492,689131017068421252),(1493,7969952822021810364549),(1494,69827377872958),(1495,8523409190730717003911),(1496,138548934615101),(1497,1148553159809417388),(1498,9298059818841827450941),(1499,1130533264211607716),(1500,1143967637505056793),(1501,963869838073323654),(1502,572013783363952665),(1503,98966516178965),(1504,1031448023216103557),(1505,8117540287062857785477),(1506,623990997887383082222459519124),(1507,130857253478605),(1508,140202833862860),(1509,11953981098307493601284),(1510,77078282130749907755303060),(1511,8449437547607555735699),(1512,14499379546461262888964),(1513,959350843269857414),(1514,69823350874141),(1516,1013420430030348441),(1517,9335183040058936885417),(1518,9408979023552426016954),(1519,14647106647829904506884),(1520,8486403099393105141824),(1521,222657480679500),(1522,9371972920119111884869),(1523,17046183999),(1524,1040455223679312073),(1525,9371972920119112179817),(1526,125357748330601),(1527,810733703222796349),(1528,1013431976714764495),(1529,1148541614803321039),(1530,66498890031610683836121220),(1531,9408708773486836179104),(1533,846777897163571333),(1534,140204444491977),(1535,563009334029361188),(1537,8523395679932774531204),(1538,56826302738915410263580740),(1539,8389140539),(1540,9076766473646993752159),(1541,382843355748802580),(1543,76472970796818191319736488),(1544,7121271971551084273725),(1546,8486403077402872586264),(1547,6510305312),(1549,69825498669088),(1550,1148557008100319422),(1551,46731391868947),(1552,1148540514956067020),(1553,8449626720235536687237),(1554,8523595835),(1556,702645111263838295),(1557,8117540287063797440669),(1558,9408812373322977894601),(1559,1139532216055480524),(1561,8117540287063797440645),(1563,3726625152843020312601),(1564,2213847997219260760069),(1565,1787975784061992985),(1566,69521204585161854402232454),(1567,3136216737647807332357),(1568,382828510462550021),(1569,4624934147632914851794182187778205),(1570,8117535765863527415836),(1571,8389099579),(1572,135805055565988),(1573,69827176046639),(1574,968373434143703104),(1576,114361021358189),(1577,2361444477154332344336),(1578,1148557009711014095),(1579,486445391383175204),(1580,8389009453),(1581,3320778767723590647824),(1582,1148557006153965749),(1583,4575283472122610548773),(1584,8523395679932775022793),(1585,55531444805705),(1587,981902929958609095),(1588,9076798001594171465878),(1589,25390246441303524251942918),(1590,563007134804648013),(1591,17046675516),(1592,121332028120386467543837097988),(1593,3763397025106856566790),(1594,140203236393136),(1595,486445941273698372),(1596,8707894651364350263464),(1597,7379508363184359145493),(1598,4021840609816753848364),(1599,4575283464424686755886),(1600,69825297129531),(1601,140203236507838),(1602,1071983720276877513),(1603,1148544913740849353),(1604,468430992873545735),(1605,990910129817288852),(1606,3837283095438648746009),(1607,572024229395554336),(1608,139105000063037),(1609,10219933115482406223945),(1610,572025876515348512),(1611,108312969494662),(1612,126455716831366),(1613,328785314934104084),(1614,68723839295520),(1615,3837359656632179630088),(1616,1148555359436914878),(1617,4021840617514879008812),(1618,1040449725718405270),(1619,46734747344921),(1621,69827377766462),(1623,69827176439870),(1624,1148554809681100897),(1625,1819489987478298665),(1626,12953460752),(1627,9335065932172424052893),(1628,13960085613),(1629,14966071328),(1630,12684615805),(1631,1144039656389353504),(1632,9408947493957323702462),(1633,9076798001594171441302),(1634,1143983031338934325),(1635,6107603012),(1636,1148553159809441964),(1638,140203236368560),(1639,140203236368577),(1640,1040453574143418569),(1641,999917878961684551),(1642,53331481927712),(1643,113261375807631),(1644,8523368657784785150088),(1645,14631444681),(1646,68916741670855888258367620),(1647,8301989711202689261700),(1648,139103590383803),(1649,1130538762374013126),(1650,68727664549917),(1651,563017030677864517),(1652,6510207008),(1654,1139548157161939118),(1655,74357129233564152391467154),(1656,1824027674583752780),(1657,427876601364160520),(1658,12953534641),(1659,436900845800652817),(1661,1130504673687797908),(1662,55617265986634759698817092),(1663,869298094524858513),(1664,968391031363379333),(1665,9076838540037124849798),(1667,68916741666351189388239046),(1668,7969952822025031950483),(1669,16711876823),(1670,16711868617),(1671,69827377872990),(1672,1148556458747240655),(1673,66498484090639526938181777),(1674,1148555360443285679),(1675,140204712829133),(1676,7859141737249454276765),(1677,17114800344),(1678,16845873277),(1679,490950090522533970),(1680,31435871794158843363450912),(1682,4612154448320548937801),(1683,1067478469435760772),(1684,53331616145440),(1685,32946918275626545650696196),(1686,269901154846019095143719149629),(1687,69519728665474378209755270),(1690,1148547662855405744),(1691,136904701386921),(1692,15905824828),(1693,1148538315999994054),(1694,722988418740655753939327975428),(1695,55531041660933),(1696,5172623582532897679568863211520038),(1697,563017030878896181),(1698,1076486768202145926),(1699,136903627546777),(1700,136903493492920),(1701,53332622712861),(1702,1035950524204638342),(1703,905307647540011140),(1704,139105000005852),(1705,9335178504569244393604),(1706,122601385640006),(1707,9335065929974743072916),(1709,140203236270257),(1710,123709689569486),(1711,125908041703600),(1712,8781442869801547219012),(1713,9408979023550479794357),(1714,8523620381),(1716,65288783476248604302254213),(1717,65288783381671362860032133),(1718,14610226678178284904519),(1719,9408708775686396280992),(1720,1013427027637182621),(1721,1035937876733272169),(1722,7969822190145161560199),(1724,125909249466541),(1725,727940178934488086356751859717),(1726,129757876101284),(1727,129757876101316),(1728,9076770979996407218326),(1733,232759931426677612220204130308),(1734,9187518998432739565764),(1736,869299194305118383),(1737,8449622216635707965641),(1739,1139540463198052540),(1740,129757473218736),(1741,68723839180832),(1742,1121520017173192864),(1743,1013431976379097248),(1744,9224480049372071608498),(1745,990910679573217413),(1747,53331682893849),(1748,7268863942938726662278),(1749,1139548158973976733),(1750,2515276312909971341079932716826660),(1751,8302025742199402438809),(1752,1013431976714756297),(1753,8117540287063193264261),(1755,8302025742198798286993),(1756,1148544913740783817),(1757,8449455562006065258644),(1758,1148548761964372158),(1759,140202833731774),(1760,8523368657784919343254),(1761,8449626707038980866180),(1762,1139540462862344349),(1763,2398360480549229871108),(1764,64987179224159199817810068),(1765,76473745600622576703021240),(1766,1040457422299799716),(1768,8449581680390569533588),(1769,8523409190731657060485),(1770,76472860093848946206097584),(1771,1148557008569901247),(1772,9335178527112722751676),(1773,129756131041456),(1775,9076770979996205965462),(1776,1121518367436087446),(1777,9187325324955051303060),(1778,9187347846801680384148),(1779,136903627645081),(1780,16711999704),(1781,9335174021313602404500),(1782,972894631594926228),(1783,9408879927867479834831),(1784,292768063391268881),(1785,1076417492459208774),(1787,136904298733721),(1788,8302034753246813757597),(1789,8302007727800557535380),(1790,47833118089224),(1791,9076798002144061571207),(1792,53330676531248),(1793,1121518367436087431),(1794,16711950551),(1796,1013430876934611104),(1798,1139541011276013700),(1800,130855843733649),(1802,1139528917520589001),(1803,9335025395928627650713),(1804,1139528917520195737),(1805,972891332455989384),(1806,136904298537113),(1807,139102986592444),(1808,10805321822),(1809,1130525566757953671),(1810,8302034753247350628505),(1811,1148541614467653792),(1812,105561640116311),(1813,69823350931481),(1814,139650862653527),(1815,7379449814194140029060),(1816,8449622216635707891860),(1817,968373436022988947),(1818,9408852908468806017232),(1819,990910679572709523),(1820,7121271971001933267104),(1821,1071986467646464175),(1822,8302007728900203028615),(1823,8449581680389965119635),(1824,127008962543780),(1825,1139534415481462938),(1826,9408852908469007302810),(1829,1071983719337238694),(1830,8302034751047790502041),(1831,9076798003793396162695),(1832,136903627710648),(1833,62871706577752443885592712),(1834,7563957791726800871560),(1835,136905708019893),(1837,65287897906426778783719557),(1838,140201625723056),(1839,8449581680390435315910),(1840,1031442526463713481),(1841,129757741613093),(1843,8523368653936427344008),(1844,436884902144081949),(1845,534855084371945943980223701127),(1846,140201692881072),(1847,6510272544),(1848,6510272541),(1849,4990042282019735149658621567631494),(1850,69826371084375),(1852,9076798003793396162710),(1853,9335083944373252595860),(1854,8449559153044570308740),(1855,1031441426146336915),(1856,1139534415614607388),(1857,564568667961435045571306504368),(1860,7859141737249454194841),(1861,391859900382445593),(1862,1144037465621381325),(1863,1035953266741813289),(1864,8449626718586067517589),(1865,4612122903329531928601),(1866,71637267500358471861739718),(1867,103916332499109),(1870,30527590793274302167826436),(1871,47834460635158),(1873,125359158239381),(1875,140203236311206),(1876,136905708282069),(1877,140204712976577),(1878,1139534415078359193),(1882,905329639316308121),(1883,88859885128367218314510342),(1884,1842018980395655174),(1885,1139548159443722414),(1887,68727664451613),(1888,69827377405981),(1889,68727664451629),(1890,53332622835729),(1891,53332622778385),(1892,68723033915437),(1893,9298185938879827533996),(1894,69824827367446),(1895,463918596079820822),(1897,68723839320093),(1899,562985691710201881),(1900,69824827367449),(1901,7859258841835083341957),(1903,1040457422434017446),(1904,1148544913942175945),(1905,184665178586120209),(1906,140204712763580),(1907,9335065929424987136153),(1908,950360688592978068),(1909,1031442526463664276),(1910,1148557009711046881),(1912,4021858626415561875526),(1914,1148554809278390456),(1915,8301904132363334844569),(1917,572025879535558743),(1918,55617265986644105547653193),(1919,136901546721382),(1920,9408974511706863960236),(1921,1031430430090764457),(1922,130618134431408136),(1923,7121271971552024567961),(1924,6510272537),(1925,140204444393673),(1926,1031444175731146949),(1927,105561639804953),(1928,18135842856279375626797062),(1929,1130524467044843668),(1931,1148557009711013988),(1933,69826371051545),(1935,1013430876733251744),(1936,954875284611965093),(1937,139103322087600),(1938,1013431976445812881),(1939,1139534415213011092),(1940,139101979811997),(1941,140204444229813),(1942,136901546475592),(1943,544996034964398118),(1944,544992186538844167),(1945,544994935452770340),(1946,15101280465),(1947,292768063391211537),(1948,7564052382712339865754),(1949,139102516584605),(1951,4464575992129231691817),(1953,454892702778163205),(1954,3837386660635610390535),(1955,391853301903335431),(1957,6107619353),(1958,55531176370249),(1959,1139536614034833596),(1961,995412079304810661),(1962,463918596079820825),(1963,463918595274121235),(1964,16711614566),(1965,4058752127208774099017),(1966,68725181423645),(1967,4462657519994195737160312458649670),(1969,1139534415615705294),(1970,139103322218702),(1971,1013431976714739913),(1972,1148541614467260561),(1973,1324083581899038729),(1974,207996898847158476719700115462),(1975,9371972902526926135401),(1976,572025878461669447),(1977,66498779337646440900370566),(1978,1148538315932745878),(1979,247613700408777254503784169476),(1980,563017029335531597),(1981,15717068780756244143063044),(1982,14315123807345938309124),(1983,65289927187903518518485139),(1984,68009936535594184767340680),(1985,53331213131793),(1987,139652338819167),(1988,3837287601237500936200),(1989,4464566973385440542788),(1990,123709689569425),(1992,977398225181523992),(1993,16712130662),(1994,126459139006569),(1995,1144037465621504206),(1996,3837386691974174941191),(1997,722987208486467894123423760388),(1998,53330676531260),(1999,69825498456124),(2001,130855843766437),(2004,8264843959344669401113),(2005,16711614590),(2006,2140029502325107515398),(2007,1148557009912447198),(2008,136901614182424),(2009,69825498636320),(2010,139103590645924),(2011,16711876734),(2013,37479061866046405432614940),(2014,7121298999746992775313),(2015,139103590547632),(2016,1139536614907257008),(2017,76473265962750964663812252),(2018,454892702778335252),(2019,257522357292554423749882986500),(2022,67103352950413652806238343),(2023,572004986935435337),(2024,391835709717291015),(2025,47833118089236),(2027,1787942797505085444),(2028,64987179116064012466552977),(2029,5132009246631676910779277793239209),(2030,53331683188761),(2031,562996686692458525),(2032,1139531116745236676),(2033,990909029500002437),(2034,69824827506713),(2035,963883583378350217),(2036,3837377660034230853640),(2037,1108016365720846471),(2039,13745237663752),(2040,314474553411819013518439956524),(2041,13745371881480),(2042,382835107062530056),(2044,14905532195049400811564),(2045,68009936535594184767242373),(2047,1148555359906750654),(2049,7933059319581075726472),(2050,108312298430598),(2051,69823350833177),(2052,391853304118059033),(2053,8302034749398522790045),(2054,1139534415213011077),(2055,468429893160902701),(2056,85772108226613),(2057,31131795439656287464644612),(2058,3800484189480675614761),(2059,53332153114649),(2060,8389492827),(2061,51682885672985),(2062,122601385664537),(2063,572013783364051017),(2064,3837251556495415607321),(2065,74357424381469331744473255),(2066,1013427027637223560),(2068,1035941177416278183),(2069,69827377856572),(2070,572025878662881333),(2072,139103590703292),(2073,4058752127208505663561),(2074,69825498636368),(2075,5839167556),(2076,382843355748802585),(2077,65289853441461269392728214),(2078,65288783381669163635449991),(2079,454896551270432809),(2080,454910297112125460),(2082,68723436593188),(2083,572024229798355023),(2084,3726625148993857298457),(2085,572025876515299353),(2086,572013783632502857),(2087,105011884302446),(2089,103912372183065),(2090,69826370871355),(2092,3837283095438514528281),(2093,68726724976693),(2094,139104060407869),(2095,108307734503444),(2096,1819524072808636460),(2097,563017029469773901),(2098,1035887294701543465),(2099,66498188942734347585355909),(2100,1031448572972146821),(2101,554003234286264358),(2102,468430992672546863),(2103,131404123218092),(2106,454899300049461268),(2107,136902150922312),(2108,328780366661976081),(2110,136905708019865),(2111,1148557009710866622),(2114,123616465476733266517180420),(2115,3837377684225969987616),(2116,564564738657337360201624387716),(2118,1013431426824650909),(2119,123709890871453),(2120,563017030409134125),(2121,139101174472756),(2122,572025877991931983),(2123,436896998315434009),(2124,129755862401169),(2125,9335079424828760301736),(2126,1013428676904665284),(2127,8389353532),(2128,1013420430366113945),(2129,136905708019764),(2131,4501505510174121058354),(2132,129756332417199),(2133,136902151184436),(2134,1148557007965921437),(2135,468400752277233669),(2136,69825297096763),(2137,1026930671908175892),(2139,136905708085344),(2140,140203236565190),(2141,9076838540037124710535),(2142,4021858607171692167176),(2143,1139536614907035805),(2145,130857387474983),(2147,136903761068104),(2148,139100905013276),(2149,136902151184424),(2150,136904701649097),(2151,217707664891948),(2153,1139536613296578748),(2156,7084410015749225414812),(2159,3837251556495415623687),(2161,136904298897592),(2165,292749920375570440),(2169,238718270792957957),(2171,1148544913941979311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5e332906d1a41 0xcc25fcc4671a0d 0x2bc481f433195e2 0xbd40ef840a9803) (w 0x25fe4bf8550981b 0x39e032805b01cd 0x2f0a609c47106d1 0x10fc73e4bc3805e)) (q (w 0x35c27b80cc9833 0x30646e840cd8402 0x309e66d84ae9833 0x592618c1d11935) (w 0x340a61ac05b0072 0x33425f4c4fa176 0x2cea066c5f90bce 0x12fa59dc73f08e2))) (q (q (w 0x32a62f58c658bbe 0x32b62a085df0ac9 0x102a665c5eb1c11 0xcca675c2a7053e) (w 0x342267cc1010762 0x15417b4d058a8a 0x1f843d887ef0296 0x102c20282c50fd2)) (q (w 0x34262f78e3080ab 0x143a690c6bf2041 0x348e325864509be 0x6b60d683db0369) (w 0x10da1edcb4519e9 0x7ac2054b458986 0x1c5c33b41eb8756 0x19de81c85550726)))) (q (q (q (w 0x9fa698c6271cf1 0x4272699c351061e 0x11045a84d5988d6 0x359e2f3856496a3) (w 0x1592542c1271509 0xcca6bbc5450242 0x29b26c1c29d0536 0x35d40c485650046)) (q (w 0x29b60ff85ef150a 0x1dca6c2c1df1be1 0x207463187550b8e 0x192c41a85090a0a) (w 0x192a2e3c1f51876 0x1b546ed4755813e 0x361e0a8858a906b 0x362625c84bd0c01))) (q (q (w 0xfe26c7c4451bf5 0x13f457d4d958702 0x1d242d1836495f7 0xb9414b4da58e8e) (w 0x373e00381369b6b 0x12fa67fc20119fd 0x3a45ab8f651c12 0xcec05a865a9bb7)) (q (w 0x19843138f34816b 0xaec6da4ddd8cb6 0xaee1c0870f0e1a 0x37745ab8ccb18c9) (w 0x6fc4974c658b22 0x1c1418086fc9b6b 0x1cd45b880ec9bbb 0x37c65a0841c96e3))))) (q (q (q (q (w 0x3c1a6fac59f1a35 0x1c3a5fbc1fd17ee 0x1b7c6874ddd9bba 0x1a8c0278ab49bf7) (w 0x1cdc58a86691146 0x1a8c0278a7c9147 0x176c3b64a7d8d42 0x343a1c7c38f0e66)) (q (w 0x357a2edcbad0392 0x2e94250476d8a3e 0xc7c07843018602 0x128639f8c1281e3) (w 0x3c3455ac6cd1afd 0x34ec727847a974b 0x19402d87aa9827 0x15042cb85849abf))) (q (q (w 0x38260eb864a9c0f 0x382e85c88a508f1 0x13d427889471285 0x250e30b864689eb) (w 0x41fa707c0171491 0x353a709c73d1bae 0x12e47464e318112 0x38462968e109c8f)) (q (w 0x1b5a724c3131f79 0x154236bc6ef0c66 0x1ee43c94e59884a 0x39960fa840a8f73) (w 0x39de30985050c81 0xdbc3b980c71a1d 0x31e3a9892f12b6 0x3702742c73d1991)))) (q (q (q (w 0x11a452c4dc188ee 0x4ac5d54a5980fe 0x81c18980d69757 0x3a3639f85889d0f) (w 0x28de7018a371bc1 0x19f26f0c5eb097d 0x7a406342a18542 0x19f630b87c2818f)) (q (w 0x31a701d06d0f21 0x373a063c64503ea 0x40142ee4dcf8016 0x18ac25f45dd8ac6) (w 0x3a6e14e84089d33 0x1e7475d82e5147d 0x80c32c4a3f8ec2 0x67e334819e9d43))) (q (q (w 0x3a9601484d50895 0x13ba5e8c10517a1 0xab416c44dd89ba 0x40444542ad8702) (w 0xb4454a42d990e2 0x39d449787b92162 0x10ca277c7530c32 0x1c5c1db44338026)) (q (w 0x371a1dbc5770ae2 0x5941778143028e 0x2a560ed84050816 0x36da6e3c1431fad) (w 0x286a6dbc2030bde 0x152c3b54a1b8a96 0x1dae76c88e48a97 0x39d603786bf0921)))))) (q (q (q (q (q (w 0xd3252ec54714b9 0x242a1e9c23907a6 0x373a757c901004e 0x150c2b385630bce) (w 0x1eee29b87ba9d63 0x26e20f5c2f503d5 0x10143bd82c5098a 0x3ace6cd8c070816)) (q (w 0x2c0275dc1011e09 0x3af63658d7f1ea6 0x36ec5e28ac50d45 0x19a41198801138e) (w 0x1da437b4ac586ae 0x27fc44e46f78e4e 0x2a2e39e8a8a978b 0x15e44f685392081))) (q (q (w 0x16c03287cd0faa 0x3b462fa8a3e9b77 0x1d443888df30f45 0x100c14f87748f47) (w 0x13147784df38752 0xb446874ed5953a 0x95a777c92f1dbb 0x1a2c00142df85be)) (q (w 0x25f6149897c8007 0x2642457c135115d 0x82c4c049918b4a 0x3bc61af89e89303) (w 0x397a58dc5471635 0x15246c34e5f8b56 0x35662cc8d589b0f 0x32b256cc54115b1)))) (q (q (q (w 0x18cc27a4cad8b22 0x32de2fa8cb689eb 0xd8a5edc71f17b5 0xab415d43638d6e) (w 0x2fe625c8bf88577 0x30a24bfc42912fd 0x1bc0734c298c22 0x250e0f1894281cf)) (q (w 0x22d254ac06f1529 0x42433b48b58d5a 0x3bce08f89a88cef 0x3be647a86b31241) (w 0x3c5649086ad1235 0x233a78cc52918e9 0x234a78ec8c50d66 0x417c24e4f3d804e))) (q (q (w 0x11643608e629e83 0x3d261d284230802 0x8cc7818ac31a65 0x70a561c6691af2) (w 0x383c2a94d338416 0x188c3e04e0f8aa2 0x2ad621d8ab48f83 0x418c34584810f81)) (q (w 0x3d4629a90950ea6 0x427c80c82a709dd 0x14d479e90951ea2 0x34b466344ef8d16) (w 0x14d4259909f2032 0x12fc6dc88d49a5b 0x16f27a8c4ef0cd2 0x3d4e38486a305ae))))) (q (q (q (q (w 0x173a7a8cab51ea1 0x17444d645cf8ece 0x23524d6c20b1a66 0x13be2778f510b9e) (w 0x3d4683190951c1d 0x1ad444d8bd91c51 0x1c443488d3119e 0x23544d384ef004e)) (q (w 0x3d862f18df897b3 0x297c14b8f0310cd 0x2b1c187870f0d9e 0x21dc43186b510ca) (w 0x18a42948d331ec2 0x14c4b584a890cb 0x37e451185c902ca 0x14d459788830bc6))) (q (q (w 0x18a474f84510a52 0x2b5a254c14917b2 0xb340ff84231762 0x219443488c30386) (w 0x233c35a889b0952 0x1c45ec862911a6 0x70e2778535004e 0x12a647086b51139)) (q (w 0x230a346c68d1a1d 0xc3c1cf88ad1e82 0x2352432cae50466 0x1db63b681c30fa6) (w 0x18bc0f889cf0f3d 0x230c25f88510dde 0x10223e9c1c311aa 0x18bc3cf83e103be)))) (q (q (q (w 0x12fc435884b0dde 0xc4443287d310fa 0x70c3b682e7061e 0x2df20e1c89b1e7a) (w 0x3c3c18786231bf6 0x70c4348f3d1136 0x1db635a88ce8387 0x70e27780710386)) (q (w 0x154422884232141 0x14d469986050ae2 0x1dec1d583728ae3 0x11fc26d8e0f098e) (w 0x114403e8f491d3e 0xb348508b4d0952 0x154c2a88423002e 0x14d42b68d2d0ae2))) (q (q (w 0x3cf4277866d0902 0x70e03881c30b66 0xdce0e18f9500e1 0x40646968673198d) (w 0xd5c5df44a980e2 0x50407983270b7e 0x11442118e9f13de 0x3ffa166c4b5059a)) (q (w 0x1bdc43581df139e 0x29ec1738d5b1096 0x14a43748c751c22 0x12a434587c083bf) (w 0x42540e188751266 0x21ec1b981df10fa 0x12041668535004e 0x383c68f8a9c83bf))))))) (q (q (q (q (q (q (w 0x425483187c0859b 0xd5e25483278ea6 0xdcc34584810a6a 0x246c35d88a8896b) (w 0x11446aa865689df 0x29fc3828e9509ae 0x13bc25a8f6f0dd2 0x15340ef86c90b66)) (q (w 0x14a40388535004e 0x29fa0efc3730386 0x356c63a44b59412 0x2df436f8f1a8ae3) (w 0x13ba2dfc1df061e 0x9c03885bf06ae 0x1a2c0e184810a6a 0x418c166435786e6))) (q (q (w 0x14d425490950ea6 0x24cc3e042cd80e2 0x120429a84a9212a 0x9c3b583730d16) (w 0x246a1abc35703be 0x12040138357059a 0xb5c35141c38386 0xb3639d87271506)) (q (w 0x31d4166901d16e9 0xdcc0ef85290dd2 0x70e0e188d483bf 0x1ba453d41df83be) (w 0x14a41b981df0386 0x173c79a8a7a8387 0x8c69741df8dd2 0x1c3c291844b000e)))) (q (q (q (w 0xc1c36780b3045e 0xa440ef8d73090a 0x77e78e80708167 0x382c5f642d78386) (w 0x70c2b6862f05ae 0x43dc54142d780e2 0x27fc5ba879f04c2 0x1acc44842618dd2)) (q (w 0x98478e4357910e 0x1c42a680b305ae 0x8cc42740b38386 0x2312130c6690432) (w 0x3b0c36342d79326 0x1d4c75c8839153a 0x12dc30c87b886e7 0x2fb403844ef9082))) (q (q (w 0x14d40db45bf8386 0x23dc6968326836f 0x2cc29a81b7064f 0x16fc336868b0386) (w 0x25543de84ee836f 0x418c29a90950d16 0x2cc46a81b70ea6 0x8c380828689df)) (q (w 0x8cc1308ac50d06 0x235210cc6690432 0x275410c42618166 0xdcc16b8869115a) (w 0x19b4013854d12aa 0x1d4c83180710d7e 0xb5c56188ac8433 0x1c4336895506e6))))) (q (q (q (q (w 0x98410c875320c6 0x70c2df84ef036e 0x70c0598535064e 0x234c2df866d0d16) (w 0x70c0388f1d004e 0x2fa421d84be8167 0x2e1a0dbcd590942 0x9c47e41c38522)) (q (w 0x98614d86788433 0x238c46c80b311b5 0x19045a48b0685af 0x2582193c92f1a1e) (w 0x110c34243738762 0x16fe094818c89df 0x18663658bb716cd 0x19ce39e862d1bfd))) (q (q (w 0x3d4a364c11f1c6d 0x1a8411d82330712 0x35fc6be86690e7e 0x9c06588fe8477) (w 0x1a8610183788713 0x12fc37bc62b17e1 0x13962728f708ed7 0x138627084df1a1d)) (q (w 0xe44480031129 0xb4616582d10d35 0x1f062498b450921 0x13fc36e82910df9) (w 0x397c13d8a7f1b32 0x14a42d38de9204a 0x1f4e75487231322 0x213e32d84cd0cbd)))) (q (q (q (w 0x341a35ec6bd1fd1 0x2d32432c4a509a2 0x17bc6d94867941a 0x150c2ef8d92913b) (w 0x1e963d28a7e9153 0x36ba4b0c6e916e1 0x36124b5c5430bbe 0x84774499387d6)) (q (w 0x1fda4e7c12d1756 0x14e434749ef8c2a 0x27fe2ab85530a6e 0x2072504c353166d) (w 0x15244ab4ac38c2a 0x59a4abc59d02a2 0x6220a7c161029e 0x136436e4ac5824e))) (q (q (w 0x403c81542bd857a 0x183c7774ac78d8a 0x357c7c48492960f 0x1b9c41d883d0fea) (w 0xb1e41982c68dcf 0x3db40a7880f0865 0x30ea219cfd118d6 0x2cbe40e882503b2)) (q (w 0x15aa5a2c1490aed 0x9ec6cc4b67888e 0xc0e186830296e3 0x1622186c4fb14fd) (w 0x2d325c3c1410a66 0x2dc626884d716e2 0x2aba5d5c6151371 0x15bc5224bbf83c6)))))) (q (q (q (q (q (w 0x39f40108a2e948b 0x7bc3254bd98e5a 0x2fc6282864897d3 0x20e425b86c72031) (w 0x323635f8c8c98d7 0x34f257bc0a715ed 0x41040328dbb0e2e 0x2eac51c4d1f82ce)) (q (w 0x78c60b8c9d0eaa 0x18541768c5a9757 0x305c51c8bab1fba 0x1ef25d5cd9b0eaa) (w 0x357c0b38165028e 0x1ef660f84b7103a 0xb0c164906b0ee5 0xf9c5eb84090d8e))) (q (q (w 0x20dc64e8d9b1372 0x34a43de4c5b8fee 0x1c723decc1719aa 0x48c72d40dd81ba) (w 0x34be26e84b69a5b 0x259a69eceb30c95 0x356651f8d558dae 0x1a6e16182c90d35)) (q (w 0x1dca6b9c2d10812 0x1ef26c9c641098a 0xb9c69047bd83ba 0x4c00c82689b77) (w 0x376e2ce8dda9bf3 0x96268fc1e71a3d 0x7640d24dfb8086 0x384636f904e9c1f)))) (q (q (q (w 0x12271bc06b1fe5 0xc041ed404989fa 0x303a1edc30f0792 0x133c37d44fd9362) (w 0x1bee3178b54899f 0x22b25aac3011f81 0x18bc2414a099412 0x303e3148e248907)) (q (w 0x2b3c4564e5b8bbe 0x3a567898daa959f 0x56a2b8c5290ae1 0x177c43f415b8a52) (w 0x3ace06588d29d3f 0x19ec33c84c70865 0x2c6c58984be8867 0x3ae63348d789627))) (q (q (w 0x3c0e1e283090839 0x3a465b98e91069d 0x370210cc0cb0431 0x2f344564dc182a6) (w 0xf241ed8420979b 0x232c78488c88793 0x1d3c2d8859f10d2 0x3d064568355118a)) (q (w 0xd7c7284f53a0ee 0x3bc416e8e969ca3 0xe0415d84a3142e 0xc3c3a7841f0842) (w 0x22ec46944a386be 0x232484b88c6942f 0x10741be870e9d2f 0x370a1bec3130a5a))))) (q (q (q (q (w 0x10fc6e88a2f0056 0x1c8c4668a2f8b56 0x370e19180c30e42 0x3cc2b3842314a1) (w 0x3bc6307894d1f8a 0x7cc4288cb52131 0x1ac462b84330d82 0x3bc40a2821d0cca)) (q (w 0x370c39185ab0a9a 0x3a5c78580c311aa 0x30c7c98f530946 0x128c44d8f531d2e) (w 0xaaa0a2cd0d1192 0x51446244338e02 0x37720a2d07710d2 0x1145a644a389ae))) (q (q (w 0x1ac62948a0d1a9a 0x231446a8735216d 0x128c25f4701828a 0x17442948513219a) (w 0x406c46344a39b3a 0x29fa506c6610bd6 0x3a2c46388211cbe 0x13e43868cb503b2)) (q (w 0x232450684bf09fe 0x198430285d10946 0x232c86385291b3a 0x41dc43487010f16) (w 0x5164628f53028a 0x370a251c54d1175 0x1b0444d8b3520ca 0x30c209871f0f06)))) (q (q (q (w 0x104e68688bb1a92 0x30c380c0c9118d 0x20863a3859f1192 0x109a506c7391191) (w 0x28344638149039e 0x20843908723145e 0x109e0a288c50646 0x220a380c7011191)) (q (w 0x208610e820519f2 0x1c064628d0d0e01 0x208446581491de1 0x16ac46688cf1192) (w 0x30c78588d50e46 0x234c44d8a77166a 0x51420984270e02 0x2c3c7964145918a))) (q (q (w 0x2324463814906be 0x5141af8d491ca2 0x51683b8869118a 0x3d02209c6df1561) (w 0x26320a2d077028a 0x64e3b386310326 0x196a213c39d188d 0x34aa380c2050bde)) (q (w 0x18c473c4821898e 0x17ac4d44a0d8e7a 0x28be2d9812d1353 0x227a587c4690949) (w 0x36a4540489f99d2 0x4640a88dc8988f 0xdcc1d88af099d3 0x1d5430a88b086e7)))))))) (q (q (q (q (q (q (q (w 0x2bc60ee81090c8a 0x20d2695c4d70db9 0x119c84e4d498616 0x197c2e886609b3b) (w 0x37260848aaa9b87 0x1b04728c4231cc5 0x222c05988889cbf 0x26a62d289a89cc7)) (q (w 0x3a5e48480b311fd 0x1eea778c3b11469 0x19146c983270372 0x1d4c30b892f2162) (w 0x22b20dcca9d054e 0xa40d9432799da 0x1d943b186cb1a4e 0xa9419940299d2a))) (q (q (w 0xa961d7902b0367 0x256a11bc2370b7d 0x323ddc92f1822 0xe244844c11803e) (w 0x24164b289048713 0xcca10cc219120d 0x22b41af88c3074a 0x8541a1802b047a)) (q (w 0x157c6bf8e41056e 0x2a94461455f81e6 0x5e4434835f19db 0x3a56456855f118e) (w 0x340c27d849908f1 0xadc00585bd0d02 0xac11e813d0522 0x4f223cc6690e6e)))) (q (q (q (w 0x200401684990fbe 0x1cdc74a84791c82 0xb62af81790cd2 0xd0c72084230aa9) (w 0x3cc2b68535005a 0x3ce2016c55f118e 0x1a042258167039e 0x8f456e806f056e)) (q (w 0x394461835f1136 0x22b409d813d154a 0x231440083430056 0x231c01688c90b3e) (w 0x3cc0bc88690abe 0x3af4440402d8cd2 0x156c39b83d71cae 0x2f6c75e8d5081cb))) (q (q (w 0x39439b8da5033e 0x11d2072c55b1176 0x156c07289e51d7a 0x167c45d40e58e6e) (w 0x166c45d413b8b56 0x4ec07288cb0b4e 0x1a7c71640e59bd2 0x232407288d30cd2)) (q (w 0x37a4465859b027b 0x67e53e870c82f3 0x297c25f85e31105 0x31e40cf84d70dd6) (w 0x6ba23ac6690ca2 0x220c1dd8195040a 0x1b3452f8297097e 0xbc66f43bb8d9e))))) (q (q (q (q (w 0xeec34086830e1e 0x16c437586ed0866 0x395c8558475005a 0x232429a8a930cd2) (w 0x234c2d388c70b36 0xb639b8de901ca 0xb44518655033d 0x5e472b90ab08ea)) (q (w 0x14d433487371526 0x169c463859b1192 0x38b2016cde91196 0x2324016869f07ae) (w 0x19a439b88cb0b36 0xb607288d31bd2 0xf5c7d88ced1159 0x234c39b8a9313ca))) (q (q (w 0x2a94434417981ca 0x5e60bc88c6833f 0x16544648efb0b75 0x3944698de902f2) (w 0x19a401680ed0dbe 0x3b436f8efa82f3 0x2d9446a802d0cd2 0x1c3a076c0e511a6)) (q (w 0xaac017844b0996 0x16545518aa10d02 0x1d4c07688c90b3e 0x234c6f48b6511aa) (w 0x3b60bc866901ca 0xaae07687371cad 0x231c15585c71185 0x167c2ca8869118a)))) (q (q (q (w 0x3944698de90b46 0x4f40bc889b005a 0xb607687371cae 0x280a072c3951279) (w 0x12fa076c56f086a 0x1c546a1413d8a96 0xaae5a3888282f3 0x294c1cfc39f2165)) (q (w 0x1faa1ddc8cd1572 0x5e419644338752 0x23640d188d68897 0x40c875447591be) (w 0x126600d88ac88f3 0x51223ac47510d5 0x96c43483650346 0x14a4433454b915a))) (q (q (w 0xd542a5889a8ab7 0x14d41cf435586be 0xe7e2da8de886bf 0x152e6e1908d0cc1) (w 0x23222afd0cd1195 0x56470288c706be 0x157c39b88cb1d52 0x2b440da435f805a)) (q (w 0x16ee80488c88b57 0x279470288c31136 0x157c462835f1cae 0x21a21afc7371196) (w 0xd7e465835f073e 0x12621cfcf4d118d 0x23242d188690346 0x37a41cf855f919a)))))) (q (q (q (q (q (w 0xd7c463802d119a 0x351c00d88688b7b 0x430c577401b9192 0x2a24434465188a2) (w 0x235468d85af0cab 0x1944526469f86be 0x16f434f802d119a 0xd7c77d86df06be)) (q (w 0x3002328c5bd0d3e 0x2c7c46187df874a 0x233439b865110d2 0x2322328c5bd005a) (w 0x16f4328886794ee 0x220600d88ac8ca3 0x16f4440835b0ca9 0xd7c32888ad005a))) (q (q (w 0x21a45158afc86b7 0xb41af88811512 0x183c3e146518b7a 0x219c2de835f0d3e) (w 0xe9481f46558b7a 0x19544348b1f1186 0x16f41ad871b0ca2 0xd6e01688cd0e6e)) (q (w 0xd6c44d8fb11525 0x10a408485568b7b 0xd6c69b889a8ca3 0x10141f487fa8cab) (w 0x4184749469f874a 0x1a7c08280f70f62 0x1a7e84881f51e8e 0x2a944638b231192)))) (q (q (q (w 0x279445647fb8ea6 0x230c39b8eff0ff6 0xd6c44d85bd0caa 0x1a2c1af802d119a) (w 0x25841f08e928ff7 0x233434f886791aa 0x22b41af85bd005a 0xd6c44d87fb06b2)) (q (w 0x219a34fc6551186 0xd7c2de869f0ea6 0x226c3fd8359115a 0x1a7e32a88c306b6) (w 0x47c433cd4b1105 0x165468d8cc49103 0x2a94463869f1192 0x230c3fd8359115a))) (q (q (w 0xd6c44d85bd0caa 0x6c1b2435b86be 0x12fc45382731136 0x363466c843902da) (w 0x5141af802d19b6 0x329439b87a70b3e 0x22b200dc8c9118a 0x17448168ce5188a)) (q (w 0xd7c2a68cd10036 0x23543a981451186 0x2314464859f1a36 0x140c4a1401b86b6) (w 0x5b623584bb1a0e 0x5b466d8bf90c71 0x230c1af863d005a 0x167c68d88d5028a))))) (q (q (q (q (w 0x6c1ad88c51192 0x336c1398cd88037 0x1cb42a38c4f0316 0x6c2c385850e9a) (w 0x1cdc464859f08d6 0x231a00dc35b118a 0x119c4d984bf0872 0x5b625784ad08a2)) (q (w 0x1404139804305bd 0x10e425f86eb114e 0x108c81b88c70f4e 0x336c0b68737094a) (w 0x231400d8cb111aa 0x19120c5c35f06b6 0x28742a28e311486 0x32139c60f0ace))) (q (q (w 0x231c139801f1102 0x119c24d89b3097e 0x5b40c58451008a 0x235430781451186) (w 0x336c1af801b1962 0x21a20b6c35b118a 0x230c46285b714d6 0x40d20c5c60f028a)) (q (w 0x26cc2288d070a06 0x2312139c8c5118e 0x12ec13982df966a 0x32c446a818b02da) (w 0x6c1af835b005a 0xb7e1ad82de82db 0xb468d8bf90c69 0x1e92233c35f0c7a)))) (q (q (q (w 0x119c0c588d50dd2 0x1dbc016863d19b6 0x15b41af835b118a 0x5b616f816d0036) (w 0x226c2968f3710a1 0x22b44f28a7f07c2 0x235455286e912c2 0x1cdc2db818b10d2)) (q (w 0x230c462876f005a 0x6c1af835b028a 0x5b425d82df118e 0x346c13988d48317) (w 0xb7c0b684bb0316 0xd7c016835b0036 0x16bc1ac86da8037 0xb42b688bb01b6))) (q (q (w 0x37a409d87370e92 0x235206dc01b11a6 0x62e0fa816d955e 0x18c465842739186) (w 0x23341aa886904e6 0x1cdc3a4802d06be 0x23242ca88c70b46 0x2c82139cde901b6)) (q (w 0x15ec09f84bf04e2 0x1d2465886e90c66 0x1654463855f1136 0x4ec46280db1192) (w 0xd7c00d88d31bd2 0x6e1398737005a 0x62a09dd07910a1 0x23341aa88c30036))))))) (q (q (q (q (q (q (w 0x231c2d18869005a 0x37a406d88c90b2a 0x6e1af87370e92 0x2c12016c9d31b45) (w 0x2a9424c40db89ce 0xc74090834c8317 0x6046968ba884e7 0x12fc4e98b6685bf)) (q (w 0xd6637a8dbc86ab 0x2d6442860d0169 0x2caa1adcc471159 0x359a1afcb3106ea) (w 0x378c45643758a86 0x4d45e18ee888cf 0xeac445449b9866 0xabc05844bb91b6))) (q (q (w 0x3a82058c0d5019e 0x9c46d40cf8a4a 0x128c46942af91b2 0x23742cd88da8947) (w 0x14063188a6489cf 0x235a09ec31f0279 0x1f9c7be431f828a 0xebc1bd87748a4b)) (q (w 0x18f48638d1a86f7 0x353404890248abf 0x1e1478f81a71b9e 0x113a048c5ed0aca) (w 0x1e046a88b4d0da2 0x11fc326800700fe 0x2447ed84f90d62 0x1d1c38f87210e46)))) (q (q (q (w 0x2d3c70e801b1a16 0x230a048c5b1133e 0x19fc14082e7071a 0x267c456809111a6) (w 0x1fc5d0804f169a 0x1a0a2cfc1450b62 0x113c2cf870f04ea 0x1d1c3908529169e)) (q (w 0x16c403f8b4d000e 0x1c3c16d8a068b3f 0x167c21d84d3096a 0x6c03f8b4d1742) (w 0x51404885290b62 0x157c46a459f8abe 0x234c3028d0f0b6f 0x2df436f81450122))) (q (q (w 0x167c6a68ba104f6 0x16c47028b4f0036 0x2e8413d8b7c8b3f 0x12fa2dec4f909fe) (w 0x73c3308dc316e2 0x2d3c2de85290b3e 0x1b746cc459f8b62 0x281c2dec2db0522)) (q (w 0x18d62948d0714fe 0x1c3425a827b1699 0x16f437e427b8a52 0x264403f8b1d04f6) (w 0x1f4c3918d4d09f2 0x2442cf80c314ee 0x157c00d85b1169e 0x180a048c8c5028a))))) (q (q (q (q (w 0x12e432b865f03fe 0x3ec43a7427b897a 0x22b22cfc8c50b62 0x17bc36445bd933e) (w 0x18d45b886568cab 0x16c400d874f0a52 0x1c8410a8aa28cff 0xe9433f8b150666)) (q (w 0x2442af88d30ea6 0x167c08485b7118a 0x1d1c39c88ba8abf 0x230c46285b10abe) (w 0x16c42de88c514de 0x256a2afc8c7118a 0x267c2f788c317de 0x16c42db8a6f1ece))) (q (q (w 0x167e04888c50abe 0x167c46985ed1ecd 0x24646280910abe 0x147c21d800915c9) (w 0x157e39c8b3c8013 0x158a1e3c3c71159 0x15042fb459f9e1a 0x1d4455045b78e72)) (q (w 0x28722dec7990e16 0xc4c72945f7824e 0x164c77942018402 0x2fec456467f8bf2) (w 0x19408281628d3f 0x19843178ca88d63 0x3d43f446eb8cbe 0x6e60dc895a81eb)))) (q (q (q (w 0x12fa37ac98f1159 0x1194735473781d2 0x1ddc4138a9c8eeb 0x184c30487531daa) (w 0x28fc68b8c208f4b 0x11823d3c73d0dae 0x22dc45647d389b6 0x1fee09988ac8fcf)) (q (w 0x12fc413c52313ed 0x1bc471d879a9103 0x229e14c8bb29147 0x304a092c1251159) (w 0x22b245bc4bd0c62 0x1c6c1bd431d863a 0x4ce09985aa86f7 0x27aa1a9c3531159))) (q (q (w 0x121a2d5c1e70202 0x33ac2058d430536 0x13d44c0429b8742 0x237e0a98ca4890f) (w 0xd0e14083430509 0x22b21e8c3d11159 0xd1c456422b8456 0xd2e1a588ac868f)) (q (w 0x22b21a4c3491159 0xf1445643b98772 0x4b609688ac878b 0x22b21a6c34d1159) (w 0xc8c09b434f869e 0x4be09788ac826f 0x22b208cc1191159 0x4a445641218242)))))) (q (q (q (q (q (w 0xd061a088ac8253 0x22b209ac1351159 0x8c4456435186a2 0xf7e19183de8463) (w 0x22b218dc31b1159 0xf0445643bf877e 0x8ce11988ac8783 0xd9211cc2391159)) (q (w 0xc8c1b343658646 0x8f6191823c86cf 0x22b2120c3230481 0x25cc45643d587aa) (w 0x250e50a88ac927b 0x22b24b0cad11159 0x2d8445649739686 0x267e5b788ac931f))) (q (q (w 0x22b24d9cb331159 0x291c45649e595c2 0x280e59588ac93ef 0x22b2503cb731159) (w 0xc8c5d34a1596ee 0x294e5b688ac948f 0x22b252fcc051159 0x2eec4564a6597ea)) (q (w 0x29be5e788ac94d7 0x22b253ecc4d1159 0x1aa44564a7f9886 0x2a4e5cf88ac8d53) (w 0x22b24afc95f1159 0x346445649bf937e 0x2b7659f88ac95a3 0x22b2570cd631159)))) (q (q (q (w 0x31744564afd966e 0x2c7e6f288ac962b 0x22b2591cda91159 0x38cc4564b2b9b5e) (w 0x2cce6a388ac9663 0x22b259acee71159 0x3a24456495992b2 0x2cf61918e7c966f)) (q (w 0x22b259fcd011159 0x27144564b439db6 0x2d1e7b988ac938b 0x22b207fc0ff1159) (w 0x3dfc456416b82d6 0x2d966b488ac96c3 0x22b25b3cefd1159 0x3cac4564b6d9e76))) (q (q (w 0x19c633888ac96df 0x22b2502ca051159 0x93445642a98552 0x25064a088ac849b) (w 0x118a1bfc37f1159 0x269445644638646 0x20ae41588ac934b 0x22b24e3c9c71159)) (q (w 0x1a94456411d823a 0x2dc684d88ac8d4b 0x22b25b9c32318f5 0x24fc4564b77a0d2) (w 0x136191804c927f 0x43623dbc7b71159 0xa544564b9f8646 0x2e765ce88ac852b))))) (q (q (q (q (w 0x1b6a457c8af1159 0xc8c05c46db8646 0x6360c688ac8173 0x22b25bfcb7f1159) (w 0xc8c0d64ba79aee 0x2ea668288ac835b 0x22b24dec9bd1159 0xf4c4564bbb9af2)) (q (w 0x2f0e1918eb087a7 0x22b25e7c3231b9d 0x8ec456496b92d6 0x2f6e67d88ac8477) (w 0x22b25ecc32317b1 0x273c45645bf8b7e 0xf261e488ac939f 0x22b25f7cf031159))) (q (q (w 0x9cc4564bf59d22 0x8de11b88ac84e7 0x22b21edc3db1159 0xc8c60c44fd89fa) (w 0x2fee67488ac97f3 0x22b2517ca2f1159 0xc8c1dd4c059d72 0xeee58888ac8647)) (q (w 0x22b21afc35f1159 0x126c4564b1199fa 0x304e61588ac8937 0x22b2099c1331159) (w 0x27f47a143438686 0x1c6c57144318862 0x4e00980110aaa 0x1556480801b11fd)))) (q (q (q (w 0x13ba456c59d116d 0x24d420e44ef8cd2 0x1384272849293fb 0x43c61f83329833) (w 0x99c5ad84929857 0x30ce10b833296b7 0x3aea05bc103016d 0x132c3444c3f80d6)) (q (w 0x43ca265c6cd0e1e 0x1d143a74c43820a 0x9c48447458e8e 0xc6c39945558aaa) (w 0x166466c47478ed2 0xc6c1df834c988b 0x17562ea8198988f 0x167e2c885410b3d))) (q (q (w 0x330a536c5a914d9 0xe642194c4d8e7a 0x18a42f18a228867 0x15042c98c2c989f) (w 0x39a40629060985b 0x112a062c1ef0fee 0x264262ec3a30202 0x177425f49918a82)) (q (w 0x1c7c6d180b90b1a 0x2e64c885410b32 0x5546988c670b15 0x1df22c5c5991626) (w 0x177623685990b1a 0x160e2ee85831ecd 0x16642c58da3001a 0x39e23bec9910a82))))))))) (q (q (q (q (q (q (q (q (w 0x163425f86270172 0x16640058ba701c6 0x177205cc77d1322 0x3f8c08d800d02a6) (w 0x26442c145dd9322 0x47c2cc8db3001a 0x47c2c585dd0172 0x26442a085dd0172)) (q (w 0x2e62a085990aca 0x234a08fc3b115e5 0x160e441886906e6 0x23422c5c7531fe1) (w 0x17ac2ef84bf0b6e 0x13b413945b78172 0x234c3a98ab30846 0x16dc46a88cd1f2a))) (q (q (w 0x30b42f785ed0b06 0x159c77581511676 0x12fc2c680e30b32 0x150405c85eb0bbe) (w 0x12fc2cc8b3b119e 0x150405c85eb0bbe 0x129c3da8c1081c7 0x1045d044ed8ac2)) (q (w 0x11942c680e302aa 0x257400641558b32 0x11cc232854109da 0x2e42cc862b02aa) (w 0x2e4654852901c6 0x17842f88c668173 0x55614f826081c7 0x1e62130c2071411)))) (q (q (q (w 0xa7e39e87670c62 0x365c8068e0d0829 0x8245b244658172 0x13b6392834a88e7) (w 0x15866338a63097d 0x9ba2c6c2172179 0x9be25c84bd0c06 0x18b44c084cd1c49)) (q (w 0x2d5c7b286608b6f 0x10ec36686808bbb 0x16840a981808bc3 0x404c639477d80fa) (w 0x15c52d8fc5062a 0x87435d826900c2 0xac15b823c80c3 0x1c8c62486810ace))) (q (q (w 0x8cc344495d8e42 0xcc610a83309303 0xab634e82ad0e0d 0x1a761d28f4915ad) (w 0x26461ea81250691 0xd22531c9c1120d 0x4940c44ab3863a 0xef609383bc9627)) (q (w 0x2cee44183b111a5 0x39fc71885ad1291 0x2d9626686009293 0x10fc34084cf0955) (w 0x38c42a1872d0b5a 0x12ba267c9491cfe 0x9ac32549499a9e 0x140c1de88cb1823))))) (q (q (q (q (w 0x2d444a4852d0a52 0x10fc2d684cf1cfe 0x21340f9864a877b 0x3aec43d44cf90c6) (w 0x3aec439494990be 0x192a639c88d10b2 0xef41b981ed83da 0x133c02983bd1292)) (q (w 0x145425f85e518e6 0x140c26685290a5a 0x10fc25584a500a6 0x47c44144cf877a) (w 0x150c6e880f311a6 0x362423f8ab50c02 0x18f4267856d0196 0xef433e88629293))) (q (q (w 0x192c512816698e7 0x7cc1be884c944b 0x31cc44b8a25039e 0x127457988850726) (w 0x10fc4318967112a 0x3bac0798e61077a 0x47e079811e86fb 0x398421f8e151729)) (q (w 0x28960f48a24909b 0xdf408f884d10f6 0xef421f8eeb01e6 0x222c5128870823f) (w 0x10fc4a4811f05b2 0x17b4482411f877a 0xdf610a8cf885b3 0x21cc6c4847f1b9a)))) (q (q (q (w 0x133c1de8915111a 0x1c324a4c11f05b2 0x8f425f827709f6 0x31243408021056e) (w 0x22a4294843f0e42 0x252512cb1d0bd6 0x2f641068dd1003e 0x10fc6a6815b0cbe)) (q (w 0x25658e8529077a 0x230a0adc6690f95 0x14c0b3888303ce 0x2540068e3f01e6) (w 0x22a42f58a2502b6 0x56e2678949163a 0x22c00f8bd91ba1 0x127443547cb887e))) (q (q (w 0x21ec0798d9d012a 0x340ad8e3f097e 0x2c7445485eb0f96 0xef421f82d91292) (w 0x232a0adc11f099e 0x9dc11e49498172 0x47c4a4815a944b 0x224c7608926823f)) (q (w 0x1bfc53b829f124a 0xac61384af0d12 0x56e775843f003e 0x3bac0ad8a3711a1) (w 0x18041be8ae482b7 0xdf605c884d0ba2 0x1d3424b80090479 0x224a004cae51a36)))))) (q (q (q (q (q (w 0x2443c892506fa 0x2d9457284af0042 0x56c2e885810c02 0x10fc05c846b109a) (w 0x2608f84cf077a 0x224c1de8cf910f1 0x56e08f8925042a 0x1c2211ec73b1b41)) (q (w 0x13ec61e8fa3144a 0x259c0268cdb0056 0x56c7f08e7b0d96 0xef443c84cf087e) (w 0xae004811f1216 0x362404a8c5d11c5 0x1a2423f89250d82 0x224c0158dcd05e2))) (q (q (w 0x133c1de843f10f2 0x30a015c009023e 0x10fc240809112ba 0x1344f98d88809b) (w 0x30f423f849f09f6 0x133c004802b0036 0x2c743004009887e 0x2fe4396807f0bc2)) (q (w 0x2f3c5e18dd11cf6 0xef421f8009000e 0x151461181368013 0x242b1856b0e5a) (w 0x12fa004c3bd087e 0x342f0807f1c36 0x1b243968543167a 0x2421f856315f2)))) (q (q (q (w 0x3428a8a588057 0x10fc2a284bf167a 0x12fc28a8b0e809b 0x1344a78dd08123) (w 0xac2fc85e70122 0x309a026c43f0012 0xac2f3804d0f96 0x32004c43f0012)) (q (w 0xdd4396809116ee 0x2ea43fd8a1d1ba2 0x32015c43f0012 0x13621f80091752) (w 0x246048851f0b95 0x2565bb872d12bd 0x25421f80910099 0x7b4439404d8012))) (q (q (w 0x21641c288a0823f 0x140c08f8c11111a 0x56e0a488c8826f 0x22a401583bd026d) (w 0x172c2968dd101e6 0x245d48095001a 0x4de0268543087e 0x4dc4c087030685)) (q (w 0x342e58045009e 0x150c6e88ba9012a 0x4de21f8009009a 0x59c0ec826b10b1) (w 0x12ac0298503023e 0x22a401583bd026e 0x14b42a18dd101e6 0x254026800d0b96))))) (q (q (q (q (w 0x2621f80091752 0x232a015c543097d 0x12fa026c0090b4a 0x25639387670bc2) (w 0x1a2208fc7211981 0x3c2443441379a72 0x1342c983bd1192 0x3c2443540098012)) (q (w 0x7b685489f6809b 0x53e0a78fd11421 0x97e12f9013065d 0x7da11cc2390699) (w 0x3b744f841f78a1a 0x20dc07087af19e2 0xbc63638e771066 0x344a1a1c6171849))) (q (q (w 0x35543d3437d8bf2 0x10fe39a8a3e870b 0x5d675681751bd5 0x1fc201ec03d1f59) (w 0x414c4d84497872a 0xdbc15382f0893f 0x24bc3bb8a9d1b26 0x2fcc25f42f18ea6)) (q (w 0x173c5e384be899f 0x2c6c23d44fb8dd2 0x150e39c859b0abe 0x3dea2afce9b0809) (w 0x3c0af87b11ff2 0x335424a85390342 0x38421285091ef2 0x2a7422d82a713fe)))) (q (q (q (w 0x182430987770f4a 0x41520afc7530d66 0x6860708c7d09d6 0x15ae30e8625096d) (w 0x160662582c320d5 0x150a363c1e318b5 0x25a22a1c01b097a 0x641138537084a)) (q (w 0x4246e485530aae 0x182c30a86c68d93 0x130c0838a488e07 0x22c23a6c5510aa6) (w 0xd323d2c5570986 0x19d422c47a79582 0x19d61d2840115ae 0x1b444ee88a3149d))) (q (q (w 0x1b5c3b084bf0a3e 0x6545ee451f8e7a 0x17a42a3863113ea 0x43c21841958a3e) (w 0xa8615382a08863 0x1e2228fc1ff1bb5 0x1eb47b147cb87aa 0x1ba45ee8a3f0cd6)) (q (w 0x1cf462a89b5049a 0x40c68f48378c5a 0x224e35f90de909b 0x1cda2f8c5f113b5) (w 0xb941fc47378b32 0x16140b8858e9143 0x1e343d880ec82e3 0x2094405899681db))))))) (q (q (q (q (q (q (w 0x187c27448a9903a 0x2a02274c4e10dc2 0x1ae443648b1803e 0x34a43f6492590ea) (w 0xdc7bd47ed8c8a 0x3e24a848f001e 0x243a1aec35d13d1 0x235224ac903004e)) (q (w 0x23224a7c8d3153a 0x257e463895d8166 0x167405a49699196 0x1d2e2ce874a9303) (w 0x12f625c84bd0bfd 0x17fe38586df0f21 0xf1c1dc85d51661 0x267c4e28b23001a))) (q (q (w 0x18022eac12d06a6 0x36042e889a52126 0x40ec10580450f6a 0xd4c0a98d75030a) (w 0x267c2688597025a 0xa1c44d49db938a 0x18b456e879c850f 0x263c1c98c6e93bb)) (q (w 0x845ed84ed13ba 0x294c2ce818911a6 0xd4c09488cb0416 0x2d84006498f9192) (w 0x27762ce83530416 0xd224f4c3c7069d 0x277446549f1a126 0x226a4c7c8c9131e)))) (q (q (q (w 0x8cc44d49dd861e 0x198426b8b8093eb 0x2352512cacf1e6a 0x289420d83e1125e) (w 0x189c316862b097e 0x54c0c387b50c0a 0x82c379859d11a6 0x23244c788cb06a6)) (q (w 0x4941e3818c931f 0x28de4c4800c944b 0x296608c831d0695 0x23544ad83930691) (w 0x341308119063a 0x220a560c3530132 0x20451288511f06 0x2b064628ac10042))) (q (q (w 0x19044d287311811 0x3e0c44181251282 0x220a4d2c50d06a6 0x21444d28f83078e) (w 0x54c03a8045118a 0x2bd446a40459582 0x2d840e781b90c8a 0x3446381510a92)) (q (w 0x2242ea85a106a6 0x263c464804500fa 0x11b465d8586808b 0x6140948119001a) (w 0xf1411b49a58b42 0x19143028cc9046f 0x231c0dc88d50e7a 0x5440a9800d167e))))) (q (q (q (q (w 0x250c44181d7134a 0x232402283530b42 0xb1c3b949a5931e 0x10ac38985390af2) (w 0xecc2ab855314e2 0x3cc0188883146a 0xb1e4ac88c5024a 0x5645048d650ca5)) (q (w 0x23a47c18855040e 0x263c163812d1346 0x276c46342c7934a 0x10ae65589028767) (w 0x13b45ed879d02d9 0xd6c2ea802f081e 0x165c4cf83530766 0x62406085d1039e))) (q (q (w 0x27142cb85411286 0x1dbc31e8353118e 0xd3c15b870e805f 0x140c74283c50616) (w 0x73c322864b0c0a 0x23520b6c3531412 0xbc0b683b38372 0x263c4648045058e)) (q (w 0x1162148a5e805f 0x5b648e8d65111d 0x114163caaf11ed 0x424c1a9826b02da) (w 0x1164c7802f11a6 0x103e09281fd14a5 0xbc4698353008a 0x103e1a9840e808b)))) (q (q (q (w 0x106426688a10e19 0x1b2c67084fd1f86 0xd4c022840f07b6 0x234c849898f0c7a) (w 0x221a022c54d005e 0xc744f8440f9aca 0xf222eac3530232 0x234c1a98045040e)) (q (w 0x276c1ad4045805e 0x194e1a9812d0b2e 0xf22450d093118e 0x2284464494386a6) (w 0x248a450c02f11a6 0x1b04557891d1e66 0x1a7c10a872b0f06 0x174c725800d0b7e))) (q (q (w 0x3e5c55682e305ca 0x10645b884bd07f2 0x17541ed90d309fa 0x18f4849865303fa) (w 0x12f61a98943039e 0x11442287c716c5 0x226c4c788a1097a 0xbc46990930ca6)) (q (w 0x1cf457040459192 0xd4c01788d3008a 0x9ac322402f9192 0x26344eb40458c0a) (w 0x24c1ae837f0462 0xdfe1a98bfb0b42 0x98407d80451d09 0x23241ae822b008b)))))) (q (q (q (q (q (w 0xa8a130c98f005e 0x66423d83f30ed2 0x5ec6c38a0d1bbe 0x15245988a0901f6) (w 0x98403d800d02a2 0x18f40b5837f0e7a 0x3ee464802f131e 0x232407d82370089)) (q (w 0xd72022c98f005e 0xd7401740fb8462 0x66620788f682f7 0x6644638b6702d9) (w 0x5ec119816d86a6 0x232431e816b06fe 0x5ee4c7802f008a 0x4940fe8a1302fd))) (q (q (w 0xbc1a980fb02f6 0x25fc42a40fb9192 0xb1c35c864b0a1a 0x5ac352837f197e) (w 0xf2410381cf0c7a 0x5ee10a835311a6 0xb74395831b064d 0x10640bd827d068e)) (q (w 0xd4c07d88d32126 0xc3c022898f1192 0x327c43040fb805e 0x240c47b8beb17ca) (w 0x29bc006417b955e 0xd4c0e7817302f6 0x14c31e816b06fe 0x5ce046808700f6)))) (q (q (q (w 0x18f40b5837f02d9 0x5b61a9811914de 0x34ac36e84d90369 0xb9432585030e12) (w 0x64420b822b052e 0x29bc0b683c7144a 0xd4c00681191662 0x5cc043807b061e)) (q (w 0x114464802f01f6 0x10aa0b6c8d3131e 0xf1c20b83e10766 0xd4c469816d04d6) (w 0x23431e816b061e 0xbc02280fb02e6 0x5cc1e488c9131e 0xbc4c788c906a6))) (q (q (w 0xbe46880fb008a 0x108420d831b13b1 0x3ee08c8ab2808b 0xbe4648b33005d) (w 0xed20b5c2072079 0x183c497416d85f6 0x5ee395834882e7 0x24d414b8b790831)) (q (w 0x73c73788ca8333 0x8de01782a91412 0x25a2130c61111f5 0xaa6468863d0ada) (w 0x119c5bf82c7805e 0x5cc46542e586a6 0xc6c67a841707c2 0xc3e2dc893f11aa))))) (q (q (q (q (w 0xf2446982370ada 0x32193c02f06a6 0xd4c1938d7501f6 0x2c7a010c18d0042) (w 0xf840b94045808a 0xc3c0c44327882e 0xf2446980450042 0x6341a9802f0ada)) (q (w 0x5bc4654021846e 0x8dc01081cf0ada 0x25041354021805e 0x11667a83130636) (w 0x11420b83e10f25 0xd4c0178e211f66 0x8dc4658f870ea6 0x8dc46a802f0ada))) (q (q (w 0x354c5a188ba808b 0xc6c1fc8aad1d6a 0xf6c4f884190e62 0x15b4010804511a6) (w 0x6341a9817b005e 0xc6c1724021846e 0x634010820b1612 0x9bc31d402186a6)) (q (w 0xd4c0ab8a931412 0xf1c849802f0ada 0x26b469985b30416 0x2c346ba80210306) (w 0x1162d983530416 0x37b478685190039 0x25ac59b823f0ace 0x2cc468401d88e6)))) (q (q (q (w 0xb8c00e82a882f7 0x3ac56782ff1406 0xbc2b6815714d6 0x841dc83c5078e) (w 0xd4c0c18d751bee 0x5ec017401d8416 0x742d482c681d7 0x35d404c401d9bee)) (q (w 0xd4c7c085a9139e 0x37dc15440998416 0x11400e8099005e 0x2b3c765841e803b) (w 0xf14849823304ee 0x11471c8ace808b 0x7410583530312 0x16a4463401d8042))) (q (q (w 0x766fb80eb003a 0x2b3c3788d390e0d 0x33d484988d30726 0x2162022c0210772) (w 0x266135888d03a6 0x3e1c497875f0c89 0xd4c50188cb07c2 0x234c1e3802f0ada)) (q (w 0x11400e80212126 0x3ecc01740eb840e 0x26402288cb11aa 0x841e3801d01d6) (w 0x187c2708f5e803b 0x1164d7801c8043 0xbc022861b0039 0xbe03d889a803b)))))))) (q (q (q (q (q (q (q (w 0x41f2022c01b119d 0x387444d407b8e6a 0x6c80f88ce81d7 0xd8403d88c511aa) (w 0x35c27b80bc80f7 0x81c148830912fa 0x17cc3c341578102 0x1ec6f388c8831b)) (q (w 0x1ec4c288c680f7 0x23341de88c480f7 0x8ce6b2888283a7 0x234a11bc12714d9) (w 0x3e0c462426f9a2e 0x2634465888310a2 0x340a9873d1b02 0xaa676388c484ef))) (q (q (w 0xa342638c7f00c1 0x5b444d8a511036 0x7414882c10482 0x1794751809080c3) (w 0x309446980611376 0x233c0c280f31d82 0x12040e9903b1106 0x185c15483bd1f2a)) (q (w 0x232c0b58851003a 0x1ec46881870416 0x2354801800d02a6 0x61c0b5820b04ee) (w 0x400c00681532076 0x186801800d1b82 0x2902048c2831135 0x42e43748e0b1ab6)))) (q (q (q (w 0x20a43938b7482d7 0x2c820b6c4bf0c66 0x208a085c79b0216 0x1c64807427786de) (w 0xa0e7dd89e1065e 0x121a163c30b057d 0x13ac58242e38b3a 0x16ac162884685cb)) (q (w 0x5842058033080a 0xbfe08083a302ce 0x2272184c4d7097d 0x76c439430f8b4a) (w 0x3ea4439435383c6 0x114c010435d9486 0xd8629489f28043 0xdfe46480cb1175))) (q (q (w 0x177c2d48c0f0ab9 0xed67ee88688767 0x226a1dccbbf1185 0x7443443d787ae) (w 0xfce1c4855487b7 0xd52001cf3d0005 0x12e45d241318262 0xfe62d28a1e86ab)) (q (w 0x22da207c5a10ee9 0x17cc06744178e7a 0xeee2da83ba819f 0x2d42100c5270401) (w 0x16742db441b8b5a 0x119e1fa8d908857 0x3452239c5f50f95 0x243db448787ea))))) (q (q (q (q (w 0x135e39e88ac897b 0x37520abc00702ad 0x12a479e44d98172 0x13de16485808953) (w 0x1322225c3a50895 0x1d4c3ac44c98d5a 0xb7e0fd82de89fb 0x13a20f6c77f03d9)) (q (w 0x41c009445d88ba 0x13a633288b48027 0x226a182c3051135 0x8b444d4307860e) (w 0x8ae115889a845b 0x226a17dc2fb1135 0xc4444d435186a2 0xbf617e889a8623))) (q (q (w 0x226a138c2711135 0x24c44d408d811a 0x21e043889a8127 0x226a041c0831135) (w 0x1fc44d407780ee 0x8c6118889a80ff 0x226a127c24f1135 0x94c44d425184a2)) (q (w 0x8be117889a84a7 0x226a11ac2351135 0x9d444d408b8116 0x9b6136889a84eb) (w 0x226a28ccabb1135 0x9f444d427f84fe 0xa16142889a84fb 0x95a140c2811135)))) (q (q (q (w 0x96c11f425784b6 0xdae12d836a847f 0xd9204dc25b0135 0x96c1b3436584b6) (w 0xebc2c6902a84b7 0x15264fa868486cf 0x12aa2aac1431abd 0x8922b3c5a10126)) (q (w 0x29c43eb81090932 0x12dc4bf82a11a7e 0x19b46638c6d15ae 0x1b8c70142258d72) (w 0x5e60bc89708543 0x27742c0c98317ed 0x16de1c083de8b57 0x19e216ec2dd04ad))) (q (q (w 0x324c00745b98e2e 0x87c06f83ab0222 0x318c5388a9715ae 0x37e499842912fe) (w 0x25fc56b832914e1 0x292c45f41118852 0x34f210fc26904ca 0x16fe32584df213e)) (q (w 0x13a45eb87ab10ad 0x14ec84288408ba7 0x3d5c22b89790992 0x17960f48c9a8bab) (w 0x28c1888203171d 0x58c008832e8c37 0x14a46224011820a 0x3cc401a8ff48c3f)))))) (q (q (q (q (q (w 0x194e0818f048c77 0x4041d18c3905fd 0x338a342c1e705ff 0x1ec2352cb750dd2) (w 0x3236ec9ed13a2 0xf3c4fc47598082 0xd4420c475f8ec6 0x16e62dc85528ec7)) (q (w 0x87479f854f1555 0x1dd618382868a9f 0x1dfe18382fd052d 0x12fa3c3c0930959) (w 0x213c5ab8d9f0a86 0x111434445438b36 0xfc06944458d9a 0x1fec4f4403f81ae))) (q (q (w 0x1e6e00f809a81af 0xfca3dbc0871ff5 0x1b6e2b686db0196 0x53400080671af5) (w 0x32c47440678fb6 0xcb400a82268f8f 0x1f841ce8315208a 0xbc03040158f9e)) (q (w 0x404c01c8fc680c3 0x3f141118163062e 0x88e577806f043a 0x1f2e07b8317065d) (w 0xde01b803b02c5 0x36ca01dc515094d 0x179c0c947cf93a6 0x64e61687cf1a76)))) (q (q (q (w 0x23ea078c19101e1 0x64607981091dd6 0x4fa1d1c3a31fbd 0x342237c46f04a6) (w 0xa142578b2509aa 0x135629084b90622 0xc4414345e78426 0x19a411a8a8e9037)) (q (w 0x21162248a80846b 0x18242bcf970ac9 0x18600385411306 0x28c23fec10d0ff9) (w 0x11244cf443b8876 0x226e514874e911b 0x4a60948231069d 0xd2a011c0231161))) (q (q (w 0x2754354831d13ea 0x228600488ec913b 0x2461438c990121 0x296a456c4c31049) (w 0x2940ab48b18d76 0x55e1ce87f0814b 0x24ac0e481bf0809 0x20c40d41c996d6)) (q (w 0xfa43718bac8107 0xfa67ab8d5e873b 0x25b4687906d1385 0x1d4c3328b490f22) (w 0x1b1411086788fe3 0x268435988a08443 0x1a4329481b9226 0x13c627886a68ca7))))) (q (q (q (q (w 0x1a9e4ee89831431 0x228a321c73d0c85 0x3b943c089f7099a 0x19aa368c7610da2) (w 0x1bc414f48a19382 0x1cf436889f7097e 0x190c46148a38dae 0xe441fb48b59382)) (q (w 0x43455543918de2 0x8b4140410d843a 0x8b60458e8513ba 0x19bc288845518bd) (w 0x8ac49a42818cca 0x104367908887ef 0x12fc3188f751d0a 0x1bfc0058007131a))) (q (q (w 0x106374846e8017 0x10c14b822b050d 0xacc1204455849e 0xace14f84be8483) (w 0x11be37784f50e19 0x13d678a80091df1 0xd443b183f7069d 0x26c48698ebc8dff)) (q (w 0x25fa45bc6cb1356 0xc0445b48bf843a 0x2afc2fd8028916f 0x40444b8dab079e) (w 0x9440e2402981e6 0x21a455c8676927f 0x3c8c7904677919a 0x1c9c3bf868115b6)))) (q (q (q (w 0x1b2c4d88d51070e 0xbf43318d60870f 0x2b2a331c6ed127e 0x108c81c46818e2e) (w 0x4244d880bf0726 0x1b0482e9048817f 0x21a405f8323119a 0x40c456d40bf918a)) (q (w 0x154c34089fe8647 0x1a06359806f02c6 0xf9457383ad0d91 0x2506365823a875b) (w 0x135c71a8bf31ab9 0xc1c38749438b3a 0x145c13d43078d9e 0x25664fa868884f7))) (q (q (w 0x1cf431686731ce5 0x136c34086c892e3 0xebc3288885211e 0x1a0608483e50762) (w 0x14765e0851d0019 0x180c73c81690121 0x26345a68c97087a 0x18b43c3809308da)) (q (w 0x255c29485990e7a 0x1bbc0be416983fe 0x17cc2f184bf18ce 0x17520bec62d1b62) (w 0x349404e849309ba 0x1994359845701ce 0x3c343668958813b 0xb3653d82cc887b))))))) (q (q (q (q (q (q (w 0x25a249c6e918ea 0x8341af45d5803e 0x180e1068bee86bf 0x1b264c1820b0841) (w 0x3bda4acc25304fd 0x1944466497d9306 0x81419d497f918e 0xb8c26b84be930b)) (q (w 0x302c1c982c685c7 0x1b3c34484231d4a 0x231c1b8897f045e 0x268621582e2931f) (w 0x1e744d1c767097d 0x269639e862d1b7e 0x151c42885031c1d 0x1cf43168c4f1ec2))) (q (q (w 0x26b628b8e6c9357 0xf7c1d986fb097d 0x1b244be8ccb0702 0x744c1820b17ee) (w 0x37c21d9c9dd0b52 0x38dc42e43df840a 0x25a42ec8f110ee 0x115413f49bb849e)) (q (w 0x332c72d84be88ab 0x19724e1c5a90416 0x21fa2efc5df0c52 0x173c4ee8c751642) (w 0x1cec352487f8dd2 0x1b5438546a58c5a 0x11c425f8523139f 0x1f141a046a58d4a)))) (q (q (q (w 0x158c327841f083a 0x11f438584d30ad2 0x12fc67a85eb0a46 0xa8c1ac87290ed2) (w 0x21fc37485cf1906 0x11f62d48e4c883f 0x21bc43184631de1 0x3a7c32d446390f6)) (q (w 0x16a4105847d1996 0x14ec6218d8a88fb 0x12fa2b4c92b0e36 0x82c5ab8b59031a) (w 0x9fc500897c831b 0x17ae4ee89830d92 0x193e11786cf1af9 0x14a42ef882f0cbd))) (q (q (w 0x19821fcc5a507f2 0x16642898dc30612 0x964208827e8613 0x352415b800b134a) (w 0x36642b8862d1d0a 0x277438686f11cba 0x3b8c428400b8a52 0xade43488c70f42)) (q (w 0xbc208c0870019 0x23fc3de88768bbf 0x1ef447c465b91e2 0x22f446c466191d6) (w 0x231c03888c88e17 0x388c6a28584905f 0x1cf43ce879f0e52 0x1ccc1e088a090f7))))) (q (q (q (q (w 0x18c42a3824d17ba 0x1d8436b86d1097e 0x23414347338e7a 0x233442889f50622) (w 0xa0666382809143 0x27ec4bb88cd1572 0x22f63b788cf1106 0xdfc36b88c519aa)) (q (w 0x16fc32249d395fe 0x274c46983a513b7 0x1cce399837e93a7 0x2c42450c9d51141) (w 0x275417988a10852 0x228438188f09143 0x1ccc46987550c8a 0x1cce78e81e313a6))) (q (q (w 0x1b2c4e083931479 0xa0621482809143 0x231426086d71179 0x22f636b8417097e) (w 0x1c445e866110e1 0x1ccc3a185c315fe 0x22f636884be8cc3 0x274e39e86d7082e)) (q (w 0x228466a82810431 0x21c448488eb03ea 0x170c3b7866113a6 0xa0639980710e86) (w 0x19143aa87030cb5 0x196e0fa88688b87 0x20822e1c8d30b86 0x406407c81070ba6)))) (q (q (q (w 0xa042e145d3998e 0xa064638f1d0e66 0xbf422a8411050d 0x2964092882b188e) (w 0x230a2e1c9f513aa 0x141452b42818502 0x2b2472f85568cc3 0xa0446547039b92)) (q (w 0x3b442fe8bc88503 0x220c2fa86770ec2 0x21a444c83e1066e 0xfc219bc73d11a6) (w 0x51c4f6428f851e 0x307c6af816702ca 0x76c1f390cf0fd2 0x167426b888087e3))) (q (q (w 0x18b4469833718aa 0xa2451f43378e7a 0xcde19b82808bfb 0x121477c8289070d) (w 0x232419b873d0502 0x1e22144c2810166 0xcde36b86d31eca 0x12fc14b838b1c85)) (q (w 0x1b5c2f883370de2 0x423219bc899136a 0x167426b894304f6 0xcdc46946778c5a) (w 0x108c24e46d38726 0x21a41b8903912fe 0x1dbc14088830cee 0x23141448f5d074a)))))) (q (q (q (q (w 0xa26140863d12d2 0x1cf44698eed106d 0xfc61f183f0893b 0x1cce144849d0501) (w 0x223a3c4cbb11469 0x10141d58bb516ce 0x38d40e784d10a92 0x12fc3968523109e)) (q (w 0x21ec13d83e112e2 0x167426b89d50cee 0x1dbc140862d0512 0x229c1f844d78e66) (w 0x18b40ed840507c2 0x2b415f46778e7a 0x8ac3b384bf0daa 0x18b46df8bb30f3a))) (q (q (w 0xe4472240ad8e7a 0x18b42a385e3053e 0x26b425f42bf8e7a 0x26da1c8c9f50996) (w 0x24cc631866517ae 0xafc1c888cd1572 0xfc420482e7015a 0x1dbc5d8839303b6)) (q (w 0x21a433b83990752 0xa043998289119e 0x2b678e88c509ae 0x257a144c6ef0b79) (w 0x2b64638281015a 0xa0639e862d0bf9 0x1b9a1f8c2cf1f59 0x3d2c5948d730c42)))) (q (q (q (w 0x1acc0a481db168a 0x230a265cf5708ae 0x172483c40ad815a 0x1a044428a2310a6) (w 0x35ba26bcf5d0212 0x29c446645fd860a 0x10644698b8d1bae 0x234a310cbf7003a)) (q (w 0x27744c186210c86 0x220a310c8c5015a 0x260c5fb801d1eba 0x188631080ad13ba) (w 0x231433bc7bd10d1 0x1cce57888688d03 0x188646586210d01 0x8141e385fd0841))) (q (q (w 0x190c19b45fd86a2 0x3a144c788688c87 0x2b431089a10c5a 0x258c2ea827c8d03) (w 0xd7c20c86ff0272 0xd442fe83c50456 0x4e605689dd003a 0x3a1409c86811189)) (w 0x231c05686210c5a 0x273 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,5755942663878540451868),(2,220453289377796),(4,15369674953),(5,631417430045952088419612237864),(7,2109568691251464584298080327868434),(8,238718269719232517),(9,382835107062423557),(10,118781573913544846685339688),(13,2040039),(14,12953264180),(16,4462657519995044427008637865156681),(17,972895731307323525),(18,544755279439118145865691381904),(19,16979255381),(20,5152358501370082151474189029285909),(21,117112150016204),(22,7969952822025702842501),(23,84121834545192),(27,39034340671495),(29,7969925795479599743112),(30,2619698892536864374823),(31,7674638256168252833927),(32,1148544912062472232),(34,2039910),(36,126457260597391),(38,864774697849118784),(40,59848285179029953738506375),(42,14456672959355533238530143528209760260),(48,65289927318514504312086568),(51,982955827027461095863823540265),(56,66527433515093),(57,21762140573662811898560516),(59,79723788034088),(60,972888033719361671),(61,16711688345),(63,110510113611816),(65,828752501121523752),(66,68726724984883),(67,84121834528808),(69,110510113595432),(70,84122371432488),(72,8486331026406911295528),(73,110511187370024),(74,1148555909058379977),(76,123155772473377),(77,7379382251952721133609),(78,311998673296354778566795796505),(79,68725181653069),(80,722987208043732520057752944644),(82,869289846107152517),(86,77077507457579601332477992),(88,515044717463179285298995593348),(89,123703179010133),(90,557140121031331022552951160860),(91,46731190542358),(92,123709488275657),(95,76472675558821222840705077),(96,623989487689483388551901184148),(97,136905708183753),(98,2576106207235092483328596299292701),(99,4686035998008270028825),(100,47834460495897),(101,139102516093015),(102,547233879785268492816664854664),(103,8302034751047588880529),(107,7859182271294428389428),(109,4095636590562067726380),(110,549493036112060435),(111,20771297054831297810893837159163568152),(112,4021840617514677665836),(113,9335065932723656401095),(114,382841706414252057),(115,31435871780660139847262217),(116,1139534415481471191),(117,136904298405928),(118,314456416978594864540265103366),(120,7748474770410060284051),(122,17531121683041232512786438),(125,846777895284269108),(126,5704687635),(127,1139536614906896436),(133,77078245480485828638023712),(134,454910295165706269),(136,4612154448319676489781),(137,25388475337673277540712452),(138,25389360799404313821626372),(140,84122639949876),(142,671110020616060956),(143,1148548762098712766),(144,117107988783156),(146,86321931657268),(148,6936804518167793008680),(150,117108257234996),(151,86321663090740),(152,8043753310768690602117),(153,66498779175494311507755060),(154,117107988668468),(155,1031432077814243388),(156,77077507471096997821227048),(157,648558480663453716),(158,9076816011044274528403),(159,130857387475110),(162,16711688264),(166,1787980734951661572),(167,15089828494601804316697),(170,468429893160804397),(171,68723436593172),(173,14361501719),(175,21104030033898618977853749853470400558),(180,347129889606735806241285776667964544852008),(181,9408879935014238224577),(182,1148544913203978444),(183,139652338819104),(184,74357129229057803179991193),(185,572025878663061566),(186,76473745582601030897967257),(187,572010483352510493),(188,563009331411722276),(189,136354542051413),(190,1148541614467653789),(197,564538440425052069116923682841),(198,8302007728899263537305),(200,567044245771607813137906212885),(201,77077101647232625978974365),(202,77078356160937626244219037),(203,382843356084346909),(204,631424986975937236881731158188),(205,122608030015634),(207,684615868541837365),(208,2576135920818977133846715372519468),(209,3726625148993387438105),(210,40878264097695863098152565067800059912),(214,5111711971772292256281481385705525),(217,490925348289355796),(219,1040457423105220809),(220,69827377766485),(221,35738289086493),(225,1135012671898640540),(226,1108012517094187174),(227,3837251568588701106181),(228,3800421137436625084476),(229,2693517391279308349460),(233,117108256833608),(239,1035937873578877013),(242,328778717394550801),(245,562985690300915729),(246,9335047911177784369204),(251,436900845800923153),(252,3579091728801565245449),(256,923344037020311688),(268,1139536064412590180),(271,2535558722512368551832727704436744),(272,4612154448320548741165),(273,257522056241767716299531821076),(274,20771641855794559926238582753618067481),(276,3837314625581896466439),(277,95118829191208),(278,631416523351537833451971452968),(279,125905692565544),(280,90718635196456),(281,10470023265),(282,1040457422299242536),(283,1013427026496037017),(284,8449455560357066211380),(285,71939794170730649237487668),(286,9408965504507676606642),(287,1026915284114505769),(288,1026924629963341877),(290,69826371108911),(294,9408979010356273111092),(295,96218475716648),(296,127005338427432),(297,127004801294376),(298,9076838540037728886919),(299,95668719894569),(301,1116998273119723561),(303,255031667983396377978766172164),(304,1008922871139590228),(309,85771571437601),(310,101716034101288),(311,140202028408956),(312,101716705206312),(313,959370085729984564),(314,101716705189928),(315,69826370838587),(316,140204444491991),(317,76170628670472686065541273),(318,6789194543930004275240),(319,828759099600830504),(320,140204712927447),(321,20605143555348208803257764455995637780),(322,828759099600601128),(323,828759099466383400),(324,77078097798430355365429373),(326,238715522013962260),(327,4648867771589467684908),(330,139102986395700),(333,562985691106353184),(335,140203706245335),(336,4686022491058282971183),(337,140204511649982),(338,572025875709927444),(340,109957673107473),(341,8301904129064263073820),(342,9408979023553500119229),(343,1139528367697559616),(344,30226355516597670351446041),(345,1148548761293275340),(347,7822122132367267405856),(348,864776896872185889),(349,13960208573),(350,138554371768461),(351,77077323021672307966337181),(355,8707732500884695056524),(358,9408970011955728875697),(360,468430990793498671),(361,13429792690594187280428),(362,140203236565158),(363,9150598488138068787264),(364,9335047914476721348704),(366,105014568730665),(367,65287787225962336526418065),(369,631418941572175000628891230361),(370,4095636603756207259692),(373,1639370194458083389),(374,4362461201),(376,4686035999657739141193),(377,53331213426705),(381,106114751782952),(382,11879702568),(383,292763114984939545),(384,139103590424753),(385,12483698833),(386,106114751766568),(387,125908041441320),(388,8744770119065946103968),(390,9298185948227756982471),(391,1013427027636887685),(392,11879456808),(396,47830702170120),(397,12550823988),(398,12013690932),(399,136902620020800),(400,391853302507347993),(401,139103590383780),(403,3914970574576625371637837124608087),(408,743162662019833876),(410,10469777441),(411,1148557008301646012),(412,9408812373322910736582),(413,1013431975707672733),(414,436889298781020180),(415,9076811516241478590662),(416,103916265185332),(417,8523620411),(418,103912372183069),(419,846777896962129972),(420,846777896961998900),(421,828760198978109492),(422,846774597487591476),(423,846777896022474804),(424,106115287646248),(425,123155503390753),(426,1040457422635442381),(427,8486403079601895841820),(428,1148544913673674942),(429,534855084593248318369779728436),(430,1008892088639037473),(431,9408852893623250985012),(432,1139541562978214089),(433,3800421132488487018521),(434,864792843481686057),(435,38388006927186405009727496),(436,1108012517295775942),(437,1116998273120534569),(440,83568588398613),(441,68723033743385),(442,986407079945412756),(443,3689691127350883926025),(444,1013430876934242449),(445,563017029201076269),(446,64382863906313925882445969),(447,16980295801),(449,27203708975707366006923272),(450,140204712845525),(451,76473007712841930940940328),(452,1139537163924217958),(454,562985691106377760),(455,76776087812551869449257115),(456,77077470622648143599534120),(459,1819489987679600669),(462,572025879065534511),(463,116555011252297),(465,562996687028002845),(467,1819487788119474205),(470,210473383425460479535781978132),(473,77078319172872786601517096),(474,83569393926209),(475,88859885128365020432351272),(476,12885942369),(477,1121531562246217780),(478,125908377215129),(479,103916399468596),(480,139100906020916),(481,69823399128566814393819289),(482,106115557072948),(483,106115556941876),(484,1139516820946157620),(486,139102986444973),(488,103915459944500),(489,9335083923479846879284),(490,139100905775156),(491,136905708019752),(492,40878588655866629155443301688869945492),(493,12952436760),(495,8301904132362797957277),(498,46733271146516),(500,14647178713120658104329),(504,4095438417333848432646),(505,1139537163924963430),(507,9408708777334387671080),(508,1148541614333436064),(512,68726725025845),(515,31435871794158843229233184),(519,7933032307332046069895),(520,689131016531525672),(521,1135032462235500655),(522,1139534415213011140),(523,9408875425917187055816),(525,959382182840967301),(527,77078171625948393101598910),(531,8389091381),(533,9408852905719288570009),(536,55531041890309),(537,1842040971433844782),(538,1819489987679658030),(541,1031443075682607240),(542,69219046912733641701752872),(543,1148557009912316124),(546,125908377247908),(549,563009331411722260),(550,626466576952128180762808254664),(554,56221839806623085169639464),(556,68723503702052),(558,572025879065714767),(561,9298113862042724507672),(562,1139534415213011132),(563,1148524020469530799),(567,1148536666665377968),(569,1139540463197593652),(570,564564738362135384879714967593),(572,382841704400756744),(574,1013431976244813977),(577,1148541614803247264),(578,1035953272043544681),(579,1148555360443310255),(580,15033098265),(585,140204578758864),(586,1144053407936053374),(587,35738087759892),(588,8412152194057900466201),(589,8117540287062052216884),(590,9408852905718415589428),(591,9335083946566503374873),(592,127008962699471),(593,14362312789),(596,544985588530061384),(600,9408974511706864222412),(602,1135037963283595461),(603,224306412503116),(605,7896071240446439505981),(606,1148557008569966644),(612,110621361619237330831917126),(613,38085627893845251989184537),(615,9408852908468940243148),(618,65289558329584886253420584),(619,306291020200259814017258749268932696645657),(620,9335065929424181969072),(622,468430991934496847),(624,69827377635407),(625,436900846203305999),(626,69827377619015),(627,9187455935386055524416),(628,4464575992126815543303),(630,1112490274037334068),(631,1040457421494190213),(632,129756265242800),(634,9298194958170220077161),(635,572014334193311791),(637,1148544913942257870),(638,572025876515356719),(640,9408979018604690989262),(645,53331481591825),(648,468430992873914404),(649,1013428127551529120),(652,136901613223976),(654,8449622213886123122834),(655,1139534415212552345),(658,30226466282644251840389124),(661,722988418703555085364703068164),(671,14757823148216879308818),(673,1121520017173307552),(676,1031448572635545640),(677,8302007725051845279901),(679,36573806527532013881565225),(682,1787969185918410761),(684,1463717709329129476),(685,8302007721203084820616),(686,17047216301),(687,35738289020960),(688,8043753311868068372616),(691,7933005284085014405160),(692,2089320948200522316165638569402393),(693,224308895670348),(695,571992889958408224),(696,1148544913673625793),(698,571992890830880815),(700,213856219611140),(704,9408708769087514419240),(705,138548935327797),(707,999917878962077846),(709,38388006922695450907066412),(710,4021858611570007154696),(719,69219305198682468769243342),(725,1148524018388901928),(731,9298019304593834606645),(732,3984965149813551431700),(733,963810456794112025),(734,77078097870495646051860605),(735,4612122919822407729184),(737,1031410636598706216),(739,37782510914153566225899545),(740,105562780213273),(741,972891882211803271),(742,47832312815641),(743,140203236532443),(745,1393961288855806939286160615383603603426189333),(747,628947897159993720095716720790),(749,69827377872919),(750,9335065929974877388960),(751,84122438541352),(752,125909249663177),(754,3578997135614385790996),(755,37222765390068204915938193275857469480),(757,9371959405474489770024),(760,139103322087612),(763,7969952819276588228761),(767,8707800048278948495422),(769,8301904132362596393012),(771,4685968447862754230310),(774,1013398437112578076),(780,1139536612960993444),(781,8301741978034516303912),(783,1040455223410761864),(794,5152356030628971475908617729310921),(795,12886466733),(797,299612623073542241224168251399),(801,1148557008301646017),(807,127008962355240),(808,454910296507981849),(809,382828510261223441),(810,1013428677709635731),(813,83569393803297),(816,6510207049),(817,74357461090248864230309928),(819,88859885128368867581952006),(823,486445391383535689),(824,1139479981668597788),(825,9408852906269715611783),(826,563005484463300661),(827,83569393967177),(830,8523620377),(831,7933059331129169125523),(834,35737684910105),(835,184665178854596613),(838,38388006931717495716503634),(839,27203967239142594794635270),(845,468430990793383983),(846,1031393039849365557),(847,846777896961876020),(848,1013430876934217873),(850,631421359645220202465616855213),(851,1139516819134160936),(852,8412688192242478899252),(853,71939609662750368669941926),(855,22541666271249),(856,328791911534084101),(862,3726571094802407170056),(867,309516445693121226914604351553),(868,8301904131263286157352),(872,1148557009710850100),(873,1148541614467022909),(875,140204712845519),(876,8302016736649750872224),(877,9334737114967692730421),(878,1824004580007002116),(883,20937592538597162213973322437239185426),(885,9408852906269581377696),(889,1139534415212847257),(890,833201118925619224),(891,1013430876934693071),(892,1139547610292166869),(893,1148541614534811808),(895,77076142290418558675877928),(896,8302034751048126046365),(897,8449171782445197107220),(901,7896161332229927927872),(921,684615869347307573),(923,9335065929424517562569),(928,900789751375388694),(930,76473745596115678473658568),(931,9408947487359112798260),(933,8302003220899375030417),(934,247615211824333216371779895321),(938,563003285440143392),(939,1013398437112283152),(940,83022926913668),(942,118478567708927282362253318),(943,139102919336093),(945,7121298999746991915048),(949,8302025744948584440012),(950,126451958226985),(954,828757450198941736),(956,8302025743849005654176),(958,7933005263191407755399),(959,12483698728),(963,7969930299079226761256),(964,9297861643416665333780),(966,238713322386694149),(973,7379382258549992243241),(975,140203706269886),(976,85772108210197),(977,631423777164660360175984369734),(978,3136311326983541956628),(979,6936777502614121644084),(980,216055242866692),(981,218254266122244),(982,9076816018191838306482),(983,213858904293420),(984,222652312633348),(985,224851335888900),(986,999917878961578119),(987,68009936535594184767217704),(988,13503588686185123004494),(989,58337459990946486665846878),(990,53332018798617),(991,85770430324789),(992,802216581217963555740656402436),(993,6510329881),(994,1116994422614433833),(995,9334953287748799856712),(996,3318043),(997,29139474259987),(999,7969952819826344042629),(1000,3252517),(1001,12028209428465325760518),(1003,3350821),(1005,3252519),(1007,563005483121025065),(1008,216057927548972),(1009,1130522268155822230),(1010,217707194990636),(1011,1013428127953821748),(1012,222105241501740),(1013,224854020571180),(1014,29319255359548623061090336),(1016,2576175536109455283082613892792364),(1017,3350833),(1018,216060075294796),(1019,222657145061452),(1020,140204444393625),(1021,117108525670452),(1022,3726625144595340927005),(1023,75263897376242569917694104),(1024,8449626715836416032917),(1025,109959283810345),(1026,8302003220902125445140),(1028,3320765255821773955076),(1029,3252549),(1030,3318085),(1033,896324634721984520),(1034,3318087),(1036,3318097),(1037,8486511197329034125408),(1038,217709342736460),(1039,9408979012007151444116),(1040,4021840607618468773892),(1041,69826370846779),(1042,3542180230654153293840),(1043,1139534415682797773),(1044,1148544913740849359),(1046,3837377668281373466665),(1047,117661972242536),(1048,1040455222470844551),(1050,112713432170669),(1055,959377234770149510),(1057,562985690569449504),(1058,8449581681490282053765),(1059,18135842856281024290144260),(1060,18135842856281025699545094),(1062,17282012679045747250234880761578889241),(1067,628941248031092350388593606804),(1070,8486403077404416065558),(1074,68916926151808524284928198),(1075,85768417296449),(1085,77077507502624395243356350),(1087,1148544913673560104),(1094,8449577176787116400692),(1097,4464440855001540378631),(1100,1148557008301646014),(1101,136903694426164),(1102,534854479650565519360508985384),(1103,3726679198784576233492),(1105,1148557007630344244),(1106,140203236565127),(1108,17281992423875962987930555386316767248),(1109,562979093835259945),(1110,3542180230654153236496),(1111,1031441425005322292),(1112,4464566958540355608614),(1113,9187433413538822389784),(1114,1148557008570081344),(1115,1139537714687410369),(1116,16980279383),(1117,16980295892),(1118,9408979023552157696052),(1119,3837377677628094717993),(1120,631424986975536369779006291990),(1135,8523364153085175996551),(1154,1139533865389334624),(1170,8412616101108034379800),(1173,463922444504809545),(1174,463924093772251215),(1175,69827377741886),(1176,51682885672982),(1177,68726255427661),(1178,140200686117036),(1179,8301904132363334828189),(1180,108313439240333),(1181,53332152991769),(1182,8117540287063797211188),(1183,1108012517094187048),(1184,76473339781261803480842292),(1185,77077507516137393148723353),(1186,130857387319462),(1187,140203706269907),(1188,118211795820640),(1189,66498963579883003948712076),(1190,51682885394454),(1191,17047715948),(1192,9335115471769868869780),(1193,140204713017564),(1194,5839167508),(1195,1148541614467260563),(1196,8523224521153279221800),(1197,8523849788),(1198,123709420413013),(1199,123709421158521),(1200,103915527053364),(1202,1139533859148005463),(1203,139103053717710),(1204,117661972242528),(1205,1013430326977044532),(1206,495453140528439366),(1207,977347095474798616),(1208,631418941572179510276503748808),(1209,869295894763405364),(1210,140202699579596),(1211,140204712960220),(1212,311992023466418580665611681865),(1213,977365238222061640),(1214,8301904132362797785128),(1215,1026937268172398617),(1216,557140120994437534405532057628),(1217,106115288473640),(1218,1013431975707943069),(1219,101709120864280),(1220,1040449724912705683),(1221,38387158331941711673212932),(1222,968384434159108228),(1224,9334881261495541506100),(1225,69823350775825),(1226,136902688047257),(1227,802216581217963559589350285382),(1228,1139529467276009619),(1229,292763115857453076),(1230,119307279958088),(1231,968391031027605556),(1233,140204578554060),(1234,1148541614467678398),(1235,69824827531289),(1236,1013427027905683604),(1237,42373706450087739165605419674820091912),(1238,140202833731760),(1239,84122639433780),(1240,139103590645948),(1241,1139511872674177076),(1242,1148557009174143191),(1244,3320765255823988736044),(1245,495228912380657396922425835560),(1246,959370087072161844),(1247,117107988676660),(1248,140204712960188),(1249,9408852904619844051097),(1250,990910129816936500),(1251,74659618924862195027443764),(1252,1026935627428962436),(1253,1787975784867209222),(1254,31131979875570177766735876),(1255,1071971074282225837),(1256,5704417299),(1258,101715093651496),(1259,68916741666347340694356100),(1260,105015844151461),(1261,563003284097826848),(1262,12953460776),(1263,7969952819276588228755),(1264,37479061866046405432672284),(1265,17114800312),(1266,828760199582089268),(1267,6510215231),(1269,292763115857379348),(1271,1824011181775077452),(1274,125905154768936),(1275,139100905914420),(1277,139103053660317),(1278,9408708775685859410080),(1282,1139548159778988084),(1283,1022420481855488052),(1285,8043753310768959438996),(1286,1148538315999994006),(1287,1035942826683719814),(1288,1842001386330562566),(1289,118207768879236),(1290,1022418281489924148),(1291,14363033724),(1293,9076816019291618295955),(1294,7969952819276588228756),(1296,117108257235078),(1297,1013431976714281105),(1299,8449631224934608576665),(1300,136901614051380),(1301,136901613223960),(1302,65288783381671362859958405),(1303,8301994212603360124980),(1305,972894631259349128),(1307,8523364146484884848772),(1308,6510329921),(1309,69823350833184),(1311,1148557009710989532),(1312,130855776870576),(1314,314462462050491363246976794649),(1315,1135011021691519029),(1316,30226466255621554296102916),(1317,563007134804353069),(1318,572010484829143110),(1319,139100905914525),(1320,463926291520200745),(1322,468429892288651341),(1324,828752501658509364),(1326,9335160511064878801074),(1328,15973351533),(1329,9408979005957957517398),(1330,66498890031595289398247476),(1331,3726571104149598183449),(1332,9335174023512558469304),(1337,125357748035604),(1338,869299193499615293),(1339,16711868629),(1340,328798508603850769),(1341,15973613741),(1342,968343197439230004),(1343,4624934147632914851794180778467380),(1344,972895731307806868),(1345,140204578291884),(1346,1013427027301343385),(1347,47830903496712),(1348,436896997510029337),(1349,1148541614467752086),(1350,292756517445337105),(1352,83015275585544),(1354,2693517401725474119684),(1356,71333560125763489279221905),(1357,14026547232),(1358,8523849836),(1359,5704671252),(1360,15905824890),(1361,1031448570488660090),(1362,562996687028002841),(1363,69827377504309),(1364,8255086612),(1365,46732801245204),(1368,1135037963283333292),(1370,127008962617545),(1371,1031448570488660053),(1372,125357748035653),(1374,68727664648261),(1377,1783478785128742988),(1378,65289853400915678606860424),(1379,4686036001857030864941),(1380,68726725189652),(1381,468430992672219143),(1382,175654130839355399),(1383,106115557081140),(1384,7859141735599918260276),(1385,9371594577066536345673),(1386,8389287996),(1387,68725181546556),(1388,1013428127954141332),(1389,139103590695076),(1391,382843355278901268),(1393,382835108740366361),(1395,454910296507785241),(1396,328785314934104086),(1397,864776896871931929),(1398,238708374114467845),(1399,3726571094801937383449),(1403,7674624745370176069774),(1405,62871780468309880617443461),(1406,1148524020200898612),(1407,46733606690845),(1408,139103724937380),(1409,6510329885),(1410,4095636594410358423596),(1411,572025878663061551),(1413,6510272577),(1417,65288783381671362859958324),(1418,1148557006153965620),(1419,562985690770677785),(1420,140202699579488),(1422,1031448024021803144),(1424,15973589168),(1425,7268863942936511954996),(1427,1013430876934512785),(1428,4058752127208035762198),(1429,8302025742199402209332),(1430,8265145769249046364316),(1431,237711691510045668923557617689),(1434,9335065929424986906676),(1435,7859141735599247138868),(1436,66497856833787026402869393),(1437,138548934582325),(1439,968391031362986036),(1440,106115557081245),(1442,51682885550105),(1443,66498779337646440899985460),(1444,38387490413869084560539692),(1445,3837386689776091471910),(1446,1013428676904648840),(1447,136904298799288),(1449,9335065929974206242976),(1450,1139536614907257025),(1451,1013428677844263072),(1453,40878588655868438485289975538365308936),(1454,136904298659993),(1455,463922444504735766),(1456,65289927187891973176582196),(1457,1035937873579024425),(1459,55615199933282455378272308),(1460,69827377684542),(1461,463918595878494230),(1462,139102516387892),(1463,140204444229684),(1465,7379400237759766896661),(1466,140204511650014),(1469,9335065929974206136480),(1470,130856984846512),(1471,7859159753297231028276),(1473,1040457422433992870),(1474,869299742986707031),(1475,9076798002144060530711),(1476,127007553093807),(1477,495453140528439334),(1478,85767611654165),(1480,66497856797758229383905413),(1481,544992186539229222),(1483,1139540462862303355),(1484,69827377684545),(1485,1148553160883183793),(1486,139102986289204),(1487,7084410015748688412725),(1488,1013428676904665224),(1489,9335065929974743187604),(1491,990910679572701236),(1492,972894630654926900),(1493,37782510914153016470011929),(1494,69827377872958),(1495,8523409190730717003911),(1496,138548934615101),(1497,1148553159809417388),(1499,1130533264211607716),(1500,1143967637505056793),(1501,125909249400884),(1502,572013783363952665),(1503,8523620417),(1506,9408879931164470018088),(1508,140202833862860),(1509,11953981098307493601284),(1510,77078282130749906077515828),(1512,1769943792292634630),(1513,959350843269857414),(1514,69823350874141),(1515,3837386693622905561120),(1519,14647106647829904506884),(1520,8486403099393105141824),(1521,222657480679500),(1523,17046183999),(1524,53331683188765),(1525,9371972920119112179817),(1526,125357748330601),(1528,436900846203641888),(1529,1148541614803321039),(1530,69219010019235597269631028),(1531,9408708773486836031641),(1534,140204444491977),(1535,563009334029361188),(1536,563005482785480745),(1537,8523395679932774531204),(1538,127008962355252),(1539,8389140539),(1542,35738154770449),(1545,8117540287063797243956),(1546,8486403077402872586264),(1547,6510305312),(1548,4686036001855554265096),(1549,69825498669088),(1550,1148557008100319422),(1551,46731391868947),(1552,1148540514956067020),(1554,8523595835),(1556,85772108308567),(1557,46733271146501),(1558,1148536116775346377),(1559,1139532216055480524),(1560,328785314732777492),(1561,270245117720600596),(1562,328784215422476295),(1563,3726625152843020312601),(1565,1787975784061992985),(1567,328791911802544145),(1568,382828510462550021),(1571,842263300809064500),(1573,69827176046639),(1574,9408839394920943370390),(1575,1148541614735728785),(1576,114361021358189),(1577,2361444477154332344336),(1578,1148557009711014095),(1579,486445391383175204),(1580,8389009453),(1581,309516445693089695120008683552),(1584,8523395679932775022793),(1585,55531444805705),(1586,123709488275616),(1587,981902929958609095),(1588,9076798001594171465878),(1589,15053106169081231933484),(1590,563007134804648013),(1592,121332028120386467543837097988),(1594,140203236393136),(1595,486445941273698372),(1598,4021840609816753848364),(1599,4575283464424686755886),(1600,69825297129531),(1601,140203236507838),(1602,1071983720276877513),(1603,1148544913740849353),(1604,468430992873545735),(1605,990910129817288852),(1606,4464472393944773500953),(1607,572024229395554336),(1608,139105000063037),(1610,572025876515348512),(1611,108312969494662),(1613,328785314934104084),(1614,68723839295520),(1616,1148555359436914878),(1617,4021840617514879008812),(1619,46734747344921),(1620,123709890928846),(1621,69827377766462),(1622,1013430327111753876),(1623,69827176439870),(1625,1819489987478298665),(1626,12953460752),(1627,1139534413736378525),(1628,13960085613),(1629,14966071328),(1630,12684615805),(1636,1148553159809441964),(1637,1013428677710028960),(1638,140203236368560),(1639,140203236368577),(1640,1040453574143418569),(1641,999917878961684551),(1642,53331481927712),(1643,113261375807631),(1644,8523368657784785150088),(1645,14631444681),(1646,68916741670855888258367620),(1648,139103590383803),(1651,563017030677864517),(1655,74357129233564152391467154),(1656,1824027674583752780),(1657,427876601364160520),(1659,436900845800652817),(1660,562979092895604761),(1663,869298094524833937),(1667,68916741666351189388239046),(1668,8449622212786611527828),(1669,16711876823),(1670,16711868617),(1671,69827377872990),(1672,1148556458747240655),(1675,140204712829133),(1677,17114800344),(1678,16845873277),(1680,4464440855001540362265),(1681,12396648908482947579920),(1682,4612154448320548937801),(1683,1067478469435760772),(1684,53331616145440),(1685,1135037413527888044),(1687,123314270987379752888311884),(1689,1013431975439507609),(1690,1148547662855405744),(1696,5172623582532897679568863211520038),(1701,53332622712861),(1707,9335065929974743072916),(1708,9408979023552426205397),(1709,140203236270257),(1710,123709689569486),(1711,1787969185918369801),(1714,8523620381),(1717,65288783381671362860032133),(1718,14610226678178284904519),(1720,1013427027637182621),(1721,3837386676580475330592),(1722,7969822190145161560199),(1726,129757876101284),(1727,129757876101316),(1728,9076770979996407218326),(1729,29140346839060),(1730,35738288988177),(1733,232759931426677612220204130308),(1735,8449622214436684669076),(1737,563017030140936269),(1738,139650796069038),(1740,129757473218736),(1741,68723839180832),(1744,9224480049372071608498),(1747,53331682893849),(1749,1139548158973976733),(1750,2515276312909971341079932716826660),(1752,1013431976714756297),(1754,572025876313808919),(1755,1013427027636887697),(1756,1148544913740783817),(1757,6530692377783019274265),(1759,140202833731774),(1760,8523368657784918974599),(1762,1139540462862344349),(1763,218254736023556),(1764,46732801245209),(1765,76473745600622576703021240),(1769,8523409190731657060485),(1772,9335178527112722751676),(1774,9372008965414309183681),(1775,9076770979996205965462),(1776,1013431426824708302),(1781,9335174021313602404500),(1782,972894631594926228),(1783,9408879927867479834831),(1785,563017027993190445),(1786,140204444410057),(1788,468412297619251205),(1789,126455515504777),(1790,47833118089224),(1791,9076798002144061571207),(1792,53330676531248),(1794,16711950551),(1795,9076798001594171441305),(1796,6510215197),(1797,9408879935014238273736),(1800,131404458352765),(1801,9408979014206107541697),(1803,9335025395928627650713),(1804,1139528917520195737),(1807,139102986592444),(1808,10805321822),(1811,1148541614467653792),(1812,105561640116311),(1813,69823350931481),(1814,139650862653527),(1815,7379449814194140029060),(1818,9408852908468806017232),(1819,40133852315665),(1822,8302007728900203028615),(1824,127008962543780),(1827,139653010940109),(1828,869299194304897169),(1829,1071983719337238694),(1831,9076798003793396162695),(1832,129757740572709),(1834,7563957791726800871560),(1836,46734747738185),(1838,140201625723056),(1841,8301998720048258031644),(1842,436884902009765913),(1843,8523368653936427344008),(1844,436884902144081949),(1847,6510272544),(1848,6510272541),(1850,4464440867097980248089),(1856,1139534415614607388),(1857,564568667961435045571306504368),(1858,1148539965200146604),(1859,7674714813513627435144),(1861,391859900382445593),(1862,8523395679932775022742),(1863,1035953266741813289),(1867,8486515701484524347494),(1868,1013432526336352460),(1870,30527590793274302167826436),(1874,116561655931021),(1875,140203236311206),(1876,136905708282069),(1877,140204712976577),(1879,1139547059529613432),(1881,117106310848599),(1883,88859885128367218314510342),(1885,238706724847099912),(1886,9335092958719869878472),(1887,68727664451613),(1888,69827377405981),(1889,68727664451629),(1890,53332622835729),(1891,53332622778385),(1892,68723033915437),(1894,69824827367446),(1895,463918596079820822),(1897,68723839320093),(1898,4686036001855420047430),(1899,562985691710201881),(1900,69824827367449),(1903,1040457422434017446),(1904,1148544913942175945),(1911,69827377741871),(1914,1148554809278390456),(1917,572025879535558743),(1920,9408974511706863960236),(1923,7121271971552024567961),(1924,6510272537),(1925,140204444393673),(1926,1031444175731146949),(1927,105561639804953),(1928,18135842856279375626797062),(1929,1130524467044843668),(1930,9298194966416557285481),(1931,1148557009711013988),(1932,1148544913673625776),(1933,69826371051545),(1934,126457259958377),(1937,139103322087600),(1938,1013431976445812881),(1939,1139534415213011092),(1940,139101979811997),(1942,136901546475592),(1943,544996034964398118),(1946,15101280465),(1950,8322211925),(1951,4464575992129231691817),(1954,3837386660635610390535),(1957,6107619353),(1958,55531176370249),(1959,1139536614034833596),(1960,2576175541549510741342758357319752),(1962,463918596079820825),(1963,463918595274121235),(1964,16711614566),(1965,4058752127208774099017),(1966,68725181423645),(1970,139103322218702),(1971,1013431976714739913),(1972,1148541614467260561),(1973,1324083581899038729),(1978,1148538315932745878),(1979,247613700408777254503784169476),(1980,563017029335531597),(1985,53331213131793),(1989,4464566973385440542788),(1990,123709689569425),(1992,977398225181523992),(1994,126459139006569),(1995,1144037465621504206),(1996,3837386691974174941191),(1997,722987208486467894123423760388),(1998,53330676531260),(1999,69825498456124),(2005,16711614590),(2007,1148557009912447198),(2009,69825498636320),(2010,139103590645924),(2011,16711876734),(2015,139103590547632),(2016,1139536614907257008),(2018,454892702778335252),(2022,67103352950413652806238343),(2023,572004986935435337),(2024,391835709717291015),(2025,47833118089236),(2028,64987179116064012466552977),(2030,53331683188761),(2033,990909029500002437),(2034,69824827506713),(2035,963883583378350217),(2037,1108016365720846471),(2039,13745237663752),(2049,7933059319581075726472),(2051,69823350833177),(2052,391853304118059033),(2053,8302034749398522790045),(2054,1139534415213011077),(2055,468429893160902701),(2056,85772108226613),(2058,3800484189480675614761),(2059,53332153114649),(2060,8389492827),(2064,3837251556495415607321),(2065,74357424381469331744473255),(2068,1035941177416278183),(2069,69827377856572),(2070,572025878662881333),(2073,4058752127208505663561),(2075,5839167556),(2079,454896551270432809),(2082,68723436593188),(2083,572024229798355023),(2085,572025876515299353),(2086,572013783632502857),(2089,103912372183065),(2092,3837283095438514528281),(2093,68726724976693),(2099,66498188942734347585355909),(2101,554003234286264358),(2102,468430992672546863),(2103,131404123218092),(2106,454899300049461268),(2114,123616465476733266517180420),(2115,3837377684225969987616),(2119,123709890871453),(2120,563017030409134125),(2121,139101174472756),(2123,436896998315434009),(2127,8389353532),(2129,136905708019764),(2131,4501505510174121058354),(2133,136902151184436),(2134,1148557007965921437),(2135,468400752277233669),(2136,69825297096763),(2140,140203236565190),(2143,1139536614907035805),(2147,136903761068104),(2148,139100905013276),(2149,136902151184424),(2151,217707664891948),(2153,1139536613296578748),(2161,136904298897592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23222eac1fd1459 0x2c0a0efc13903be 0x23ec2c0888904c2 0x98449d886e84c3) (w 0x23e447d845713ba 0x2b40ef88e911fe 0x24d449b40ad8272 0x260c5fb830505f6)) (q (w 0x4e44af80ac83bf 0x19d434e88cc815b 0x4e40ca88d28273 0x2b44618aff1106) (w 0x1cf40ca42618e7a 0x1cc17687e4832b 0x4c60f81471b8e 0x1ce08489eb01ca))) (q (q (w 0x197c3c380e302d1 0x166431685291b62 0xbb636b8f6482d3 0x112a17dc3a31105) (w 0x5e21d1c15718fa 0x433c63e87d1044e 0xe8c082829b193a 0x543f782f70a16)) (q (w 0xa6c7328405058a 0x231a00ac3a503ea 0x276c79e417984c2 0x234a130c1e31192) (w 0xe4c1d28f3d14c6 0x2462130c6ad04c2 0xfcc49086750d3a 0x5e441788cb04c2)))) (q (q (q (w 0x1902130c17912ba 0x292404f83a38c22 0x40dc4aa892d002e 0x234c29a84810952) (w 0xabc46d88dd0d5a 0x98447082d70e16 0x231c0bc80ad0e86 0x13a42308eb6802f)) (q (w 0x93452e41798cca 0x19ac25f863104c3 0x1cf436b84bd0da2 0x5c05688d3055f) (w 0x244118800c87e7 0x112e4ea815302a2 0x61407981250f11 0x24c2d089d50896))) (q (q (w 0x174c363450b8ede 0x137c04f8d9b0f4a 0x21a41da81f50c8a 0x142e24088cb0a16) (w 0xfca2e9c22b0ee9 0x233c00b80ad0a16 0x112c0c343f39186 0x142e04985a113aa)) (q (w 0x283409285e70ac1 0x1684285844b030a 0x158643586f50126 0xfce03883f31191) (w 0x1a0c211872f0f4d 0x1e843c445e78d12 0x5c15780ac8bfb 0x2b40b488688c43))))) (q (q (q (q (w 0x230c2fe849c82d3 0x5a40ac817d0bfb 0x5a600b80ad0c42 0x12ec3bd43f387e6) (w 0x18860ff8b128977 0x6121f9c3f3105d 0x16844ea81250896 0x5c05688690126)) (q (w 0x13546338786830b 0x112c50682130a5a 0x24c2d089d50a16 0xeac2df8d4a8897) (w 0x21cc1ae886309ab 0xabc46981850896 0x2b42b08017015a 0x137c3d24185802e))) (q (q (w 0x232c0fa8baa8897 0xabc46980ad0902 0x230c0c280ad002e 0x108c09b416982d2) (w 0x1ab4483413795ae 0x191426f874c830b 0x7d47ee85350952 0xa1a157c8cb1192)) (q (w 0x12f40c244df85fa 0x4da0c2c0270712 0x1dfc18d83470726 0x234c04989d5050e) (w 0xabc434438993ea 0x3e54240866d0712 0xfcc00b80ad030a 0x5a44af88c302d2)))) (q (q (q (w 0x1c0c4694017918e 0x384c4fd90ac82d3 0x5a61b8886902d2 0x8bc25f86311991) (w 0x1cf44ee8e5d0876 0x140c65c85b8830b 0x6147ca88cd0c96 0x2e34441821503ae)) (q (w 0x24c2c085a1050e 0xfec43488cb130e 0x61600b89dd015a 0xa1c5c68b3b0661) (w 0x21a44c380930b02 0x232479e802707f6 0x5c4ee80ad030a 0x23340ee889e804f))) (q (q (w 0x5a6084815902d2 0x7a4325844b0c89 0x42446581691106 0x9fc03f825882d3) (w 0x6164ee8467050e 0x5a60138169002d 0x5a4464909712d1 0x2c7134027804e)) (q (w 0x5c056802712ba 0x82c2ad8ba08017 0x231a013c0930b66 0xfdc0c2400b8016) (w 0x5a61a889dd0ec6 0x1c345be852d0421 0x7457e8acf0de2 0xd440b48185878e)))))) (q (q (q (q (q (w 0x2b400b800b13ba 0x159c2218a368017 0x5e76f825308d6 0x234a056cebd12ed) (w 0x5a600580ad0d3a 0x1b5c14f810b097d 0x232c46981e30ec2 0x94e00586e90e76)) (q (w 0x94c1d28ab915ad 0xf0a0b4c8c302d2 0x1ba472585a10672 0x966643872d08d6) (w 0x5a412c819f04a5 0x128a0b4c8c30016 0x4e646181690272 0x1c9c24988291ab9))) (q (q (w 0x5a62e7862d16ea 0x4e6005813912ba 0x5b6374829f02d9 0x19043a8860516e9) (w 0x140c36088d30ee6 0x232c63a87071d56 0x4e400589dd0dd2 0x21440358fee84a7)) (q (w 0x4e443f8252855f 0x27d455b41398016 0x1b4415942538cd2 0xc6c1a542b38dae) (w 0x27d449f8801052e 0x2332198c669180a 0x964462833116ce 0x1ba415988d313aa)))) (q (q (q (w 0x96600581390e76 0x23341da85050449 0x21a446282531572 0x472112c8c31196) (w 0x472129c3490d3e 0x94c136834d025e 0xf8476b888312c2 0x1cbc32286051942)) (q (w 0x392c64382510e4e 0x21a411281f50082 0x234c12c88c31196 0x2c39d86e90566) (w 0x3208ec56d0272 0xa12045c07f0116 0x234a112c2fd04a2 0x4f4006425386fe))) (q (q (w 0x13bc49f8db9052e 0x19a460289f5156a 0x2322020c0410e76 0x230c08e82599616) (w 0x2c840b6411d9196 0x2a6a142c9dd0dd2 0x232c57e8c75039e 0x2c08e835113ba)) (q (w 0x315445e411d8272 0x10413883308673 0x173c39d82d50722 0x73c0d884ba8083) (w 0x2cc3a182d70216 0xe0429187050d82 0x34ac15182bd0716 0x29ec24987050efe))))) (q (q (q (q (w 0x344425f85231642 0x5a419c88d30082 0x2c39d86e90b9e 0x47443f811d0272) (w 0x224a020c8c70016 0x39442ab411d8492 0x1ccc4694139865e 0xaf64e5884684e3)) (q (w 0x3f43d584270fc9 0x220c6b5885085af 0x1d1c14b433184b6 0x4bc5c8834c8673) (w 0xc6c18e819a825f 0x8e61e882388337 0x24d410a8dbb0839 0xe061e38239069a))) (q (q (w 0x231444187a11861 0xe2e18d87ac8713 0x2b7a1c8ccd50fd9 0x43e10d810f1bf2) (w 0x232a10dcc1d06fd 0x234c10d86051472 0x3ca4441421b87c2 0x18c458184bf1186)) (q (w 0x307436b837f8c0a 0x232c4698f3d1192 0x86e1f0821b076b 0x1e2c79e8a7d1191) (w 0xfce77088cc8787 0x1d5451c8c1713dd 0x78c20583a90fd2 0x23141f988ce87ef)))) (q (q (q (w 0x1ad435f86bb07e7 0xf8c1f383f68877 0xa3a1fbc8cb0436 0x1164388821720da) (w 0x22c47bb444b8eee 0x99c286850700ae 0xebc72489cd10a2 0x279c04f844b0726)) (q (w 0xf84467810f084e 0x3f47ae88831186 0xa8c68e841c80af 0x7f402b844b9ab6) (w 0x1dbc1f0878b04e2 0x230c0208f5d1106 0x38202bc0410876 0x131c10b88210cc2))) (q (q (w 0x2b5c84f877b08b2 0x305c56144bb9856 0x77461d86450eaa 0x13be1ed88c2897b) (w 0x142e02084bd897a 0x15e10d83f700ae 0x184449881bd0c89 0x15e46580571192)) (q (w 0x307436b86d11841 0x131c63e421b8e7a 0xb4e1698ad687ef 0x156e6fc90af0aad) (w 0x158656488210aad 0x15c1f0889911a5 0x16ce02b80b31192 0xf8c1f38c7d0ee5))))))) (q (q (q (q (q (q (w 0x12fc3a885b30982 0x18b439e879d0ece 0x16e602b83e11b7e 0x273429c80dd13a1) (w 0x233c2ad86651e5e 0x1ba42dc87770732 0x1e743cf87510dbe 0x15c020873d0c5a)) (q (w 0x2cc46485b307c2 0xb3478c40dd80ae 0xb3629486e90546 0x17845db8ea5058d) (w 0x1b5439388cd1186 0xf6c4c284628ab7 0x8542ad446390d6 0xdbc14782cb04c6))) (q (q (w 0x1d443c587770726 0x36fc3ce8767097e 0x1cf43168bb311a6 0x2cc46483e11132) (w 0x156e020805701ba 0xa3c1658f2f119d 0x1e2c2ad877706de 0x234c3ce87510dbe)) (q (w 0x1cf4316879f0dd2 0x2cc46483e11132 0x2d8a06ec05701ba 0x5a43ce8e8f012a) (w 0x36fc020873d0c5a 0x3a5c16688ea812b 0x10435a86bf012a 0x1cf43168bb2812b)))) (q (q (q (w 0x37414c88c9051f 0xf8402b80b3012a 0x37670088ca80af 0xddc34c429980ae) (w 0x155c3898717157a 0x99c6a083290aa6 0x109c4e688b104c6 0x10446780fd021e)) (q (w 0x1cf4465850b1906 0x1582165c299076a 0x12ec1948557091a 0x2734458826304ce) (w 0xb3607e810f084e 0x233a1b7c2991185 0x1043028641059a 0x181432281cf0896))) (q (q (w 0xb2c1b788cb0a16 0xf32165c299076a 0x434742888313f6 0x1b5c45a88cd1186) (w 0x1b5c1bf83c30082 0xdfe465836f91a6 0x29c16343b58532 0x233410a88510d9e)) (q (w 0x192c458826303c2 0x43c21382cd139a 0x220c1e580fd119e 0x174347410f9eba) (w 0x1854305848f16b6 0x321c3208451118a 0x251c393850302e2 0x43c3748b750b7a))))) (q (q (q (q (w 0x220c18582711e0e 0x3f44618e8507ea 0x1dbc39e80411eba 0x273a02ec041097a) (w 0x140c46189351736 0x1e5c302873d0c82 0x1743188633097e 0x15c1da80dd1196)) (q (w 0x229416e405d8596 0xacc46940dd85aa 0x1c402e88c8821f 0x1c41b788c880bb) (w 0x98c1d7845884c7 0x98c2858041042e 0x17602e82991196 0x98e3bb82a70ee5))) (q (q (w 0x17402b86d30805 0x100a153c0711192 0x27641a342c7874a 0x1cac3b485bd06d6) (w 0x1bbc5ab87990b3a 0x269415f84bf0a2e 0x73c1c98bb10676 0x1043a184090806)) (q (w 0x18b439e876f07f6 0x15c02e82a7058e 0x15e02e863d12d2 0x36c44a184751145) (w 0xbb419b8b7512ee 0xa9e31687610c86 0x260215fc04111a6 0x235a163c62d0856)))) (q (q (q (w 0xb2e442817d09ae 0x18b43cf86e911c2 0xb344c28882859b 0xa9c7ae82c708c6) (w 0x26946df82bf0082 0x56427742cd8c5a 0xcde02b88c285bb 0x180c20e81cf056d)) (q (w 0xcdc1858985078a 0xa3c02082cd05ba 0x15c464862d134a 0xb8a147c05d00e2) (w 0xb1c30680b51c4e 0x2d6316859d04f6 0x18b447082cb10d5 0xc2c3e282aa84f7))) (q (q (w 0x2d413d893507ea 0xafc02082a70e86 0x2d615f8f5d02d2 0x26b403789ab097d) (w 0x18b40be8985118a 0x16645c3427b8616 0x220c1c48ca7016e 0xcdc49a83db04f6)) (q (w 0x2d416e862d0e7a 0x1c4464828f0082 0x232a02bc05d00ae 0x10ec020405d84b2) (w 0xa9e3b68040851f 0x42e415184f91345 0x230c4668c83199e 0xb1e06e88cc8557)))))) (q (q (q (q (q (w 0xa9c02086bb0556 0xa6602b82990557 0x15a0b6c6cd02d9 0x10435d82c7054e) (w 0xa6402b80b3012a 0x1b5c4fd897680af 0x10041fb8ad6812b 0x25446983a5084e)) (q (w 0x2563368aff1106 0x1ddc15e87111f31 0xbbc1748c070fca 0x25214cc3a51856) (w 0x10402b82ef05d2 0x185427181cc812b 0x25410d88d2839b 0x19c41c98e68857b))) (q (q (w 0x19b43c588d31382 0x25446582bd07c2 0x348c2828c6a812b 0xb4c1ff87550c96) (w 0x1ebc3f588191066 0x232c15ecc070fd2 0xbd417482ef012a 0x25633680570082)) (q (w 0x9c425d81fd14e9 0x15c17388831186 0x992138c0410ede 0x3de42a8832906ee) (w 0x41ac34d87170aa6 0xb2416180fd0d2e 0x305c28387f68587 0x314c0f087550c96)))) (q (q (q (w 0x233c25d82c30fd2 0x104213805718b2 0xdfc336850b0587 0x231204ac8cb012a) (w 0x234c4419015032a 0x36b20cac8cf119a 0x20b438c8315085e 0x1fda164c21d207e)) (q (w 0x305c0c781cd210e 0x6520c7c0fd0f92 0x73602083fb15fe 0xacc25f879704c1) (w 0x234c36b821b0da2 0x254335873d039a 0x78c69141cd87f6 0x24cc06f8cb31032))) (q (q (w 0x62c15e8c070cea 0xbbc17482f500e2 0x1040e688cb01bf 0x1c720c5c09500ae) (w 0xc9446786650a9e 0x2ffc22c8aab0ee2 0x73602082c3043a 0x734130c49909dd)) (q (w 0xdfc46580710082 0xa9c41780950316 0x3b8405688d2812b 0x12fa056c82f012a) (w 0xb9c36b829f199a 0x63a0c5c6e900ae 0x10d41ca83ff07fa 0x2bfc0c5891b0592))))) (q (q (q (q (w 0x10417480ad012a 0x1ba439d810f00ae 0x2322056c82f012a 0x232a087c07106fe) (w 0x37a056c10f015a 0xba417782bd0cda 0x19b413840df85ea 0x2b406f8f5d01ba)) (q (w 0x43e04a804100ae 0x1ba4087816d0475 0x43e03888c9012a 0x233410e8a6117fd) (w 0x2b404a86e905ce 0x984087804100ae 0x15c02080df021e 0x25646580ad00e2))) (q (q (w 0x1aec35f868b07e5 0x252056c8c90082 0x254155805d051e 0x1cf478b88d2812b) (w 0x25405988c9012a 0x12743fe819481bf 0x37c020866d07f6 0x26d446940df812a)) (q (w 0x20bc04a80df0dd2 0x2cc15f88c881bf 0xbb44bb410f812a 0x2b44908e971232) (w 0x43c06f86b50d76 0x2b604a80b30082 0x37e37485cf0d49 0xbec14c817d1189)))) (q (q (q (w 0x2540568057119e 0x1b3c6cc410f8082 0x17cc14484be82db 0x14bc2fe8a23189e) (w 0x1cf43b788511ed2 0xb9c087818b8c5a 0x15c17a83fb015a 0x21a2087c0950082)) (q (w 0x62a0c7c8511ed2 0xb1c3cf418b8fbe 0x2b40c5862d0dd2 0xb9c02082f507f6) (w 0x2b6087809500ae 0x2b435a8169119d 0x2544af80950082 0x2d605a82cc815b))) (q (q (w 0x230c742827b0711 0x2d424084ef05ba 0x2cc464862d0082 0xada087c0ad012a) (w 0x5f471381cf041a 0x232402088c3118a 0x43c04a80b3015a 0x2b446480b505ba)) (q (w 0x3a1205ac0950166 0xb9c461862d01be 0x2cc05688c900ae 0x5b474240df812a) (w 0x1ad47478b6311c2 0x232431680df016a 0xb9c04a80b3015a 0x106463804100ae)))))))) (q (q (q (q (q (q (q (w 0x202202bc3e30fd9 0x305c5748d2919aa 0x1bc576809583ba 0x2a4462640ad83ba) (w 0x211a05ac4510916 0x50c03287b1086a 0x27ac0b08167028e 0x43e39e8d5881bf)) (q (w 0x23141628cd500ad 0xe941c6829b080a 0x43c46981e300af 0x8c0c441438082) (w 0x18041ad800d0352 0x105c6ff889d09a2 0x267c4e2812d13aa 0x8e2a0873d0b2e))) (q (q (w 0x104087814310d2 0x234a0a1c8c31196 0x43c46581f500ae 0x10202bc1430082) (w 0x163a0b6c8d3021e 0x1fb20bed0290096 0x327466a8bd71496 0x34a460b8c5a8317)) (q (w 0x233c78e88c519aa 0x2d40e3419583ea 0x5940b381a5022a 0x1042a0873d0a9a) (w 0x50c0ca816c822b 0x18423d41439196 0x220a0e3c5971c0e 0x25b448d41cd86e6)))) (q (q (q (w 0xbfc461423b9242 0x7bc26a42619106 0x9ee2238f1284e3 0x98644181e704c1) (w 0x230a144c29b0721 0x277c63341438286 0x164c3e78193131a 0x1e8c4674193985a)) (q (w 0x78c20283e10eee 0x232c44188c30762 0x1614228819311a6 0x150439e81430b26) (w 0xc1a147c041021e 0x132446689970a06 0xa66020854d0f16 0x5046af80f702c1))) (q (q (w 0x114405a858f034a 0x1fd4405883b0532 0x34a460b8cd5103a 0x233c462886903ba) (w 0x2d602085410e7a 0x1cf466489dd0b02 0x81c05280b0834b 0x12450784b9011a)) (q (w 0x381c03081c710a2 0x220c05a8f830b2e 0x69439e8cc9118a 0x73443440498082) (w 0x263436f81510476 0x11440c9822d053e 0x20d42c2902318ce 0x1242c9800918d2))))) (q (q (q (q (w 0x277466488cb0522 0x43c2a0873d051e 0xf9c14440498082 0x2c60f18f9d07c6) (w 0x2d646288c3074a 0x3344142810f11a6 0x12602488cb0082 0x2d1c18e8a1b0181)) (q (w 0x19ac4c689bf0326 0x2459f8dff0b0a 0x150439e85930183 0x1240a181a5821e) (w 0x5f413e41438082 0x343cc80770dde 0xd1c10881350e56 0x25cc4de86ff01ae))) (q (q (w 0x33241a883c50456 0x150439e814313ba 0x12408781a50046 0x84c0c441438082) (w 0x325c1ba80870106 0x37b444e84bf001a 0x267c09689d51bde 0xa142a085971b82)) (q (w 0x47c49f8a828107 0x337208fc6e91942 0x11dc00680f10afe 0xd24118826d1d4e) (w 0xa5c18d8c471b42 0xe4c21982c11506 0x1cf408f83e1080a 0x3c63fd8cd10a82)))) (q (q (q (w 0xf441a6872b1941 0x12dc078822b0c6e 0x34a460b8cd50ff6 0x230c32d82711106) (w 0x43c14288d3118a 0x50c66880490106 0x2f82024c8cb0082 0x3e5202bc04900ae)) (q (w 0x12402b80838012 0x2d0454c40578082 0x14c460a837306ae 0x1a0c22286ef144e) (w 0x1b3c11783070e0e 0x10408784f5090a 0x1cf4664829113ba 0x12402080570106))) (q (q (w 0xf145038bba80af 0x6545f08cc906a2 0x8c2428c1513ea 0x13d439e8057034a) (w 0x104024881b021e 0x3411a8bec8047 0x165c6e0858902a2 0x10466885410e7a)) (q (w 0x231435c801480af 0x1040118cd10092 0x8c0b6805710d2 0x8c14288c30092) (w 0x94419c40159196 0x2fb416a8669180a 0x1240118cd1002a 0x5602085410e7a)))))) (q (q (q (q (q (w 0x8e14580e120b5 0x1e643b4877f08dd 0x16440b489710dde 0x150439e80150172) (w 0x2d40b640158082 0x15e237847a8093 0x1ba46f7829f1415 0x124664830b00ae)) (q (w 0x37fc0a8800d0256 0x1cf42cb8e070b12 0x12643480410a82 0x12446280ad0029) (w 0x10408785828093 0x54420d800c80af 0x37fc2c2819300ae 0x1cf4024859318d2))) (q (q (w 0x12646580410a82 0x2144016850315f5 0x220c0a8800d091e 0x37fc228842305e6) (w 0x381c4cf82710b12 0x150443484ef0b2e 0x5b402480410e7a 0x452016c0150d7e)) (q (w 0x77404a80010d0e 0xb400a86bf00de 0x302016c8c50092 0x150439e859319a2) (w 0x10241f3843280af 0x12dc3fb8cb30816 0x335460b8c9d1a52 0x1dbc02b802c8107)))) (q (q (q (w 0x232c024804102da 0xe9438088c2805b 0x21144668c011676 0x21a44ab800d0256) (w 0x1dbc2c885410ce6 0x540b68041005a 0x73c281865e8093 0x1240378165191a)) (q (w 0x2a2c0a08591002a 0x1cf4016833f08a2 0x7ac0c740498082 0x234c3f3888309de) (w 0x3c9c54084231cea 0x19cc00a8049137e 0xcfc22885910a82 0x2314020873d005a))) (q (q (w 0x56020802d0172 0x18c425f826f0081 0x622016c0150c66 0x232a024d00317a6) (w 0x120400a862d016a 0x2340244057805a 0x19142cb81cf04d6 0x261c2cb80610b02)) (q (w 0xfec302804110d2 0x12600a862d1196 0x34a460b80530705 0x1240e681dd0402) (w 0x181446582a910a2 0x18c425f84c10c5a 0xb424080150c66 0x52024c05713ba))))) (q (q (q (q (w 0xd5449240579632 0x4b46f64061982a 0x102a04ac5410b2e 0x21dc0c58bd70866) (w 0x322c18884d31a6a 0x17e442584b70a06 0x34a460b86490ff6 0x78c13888631d8e)) (q (w 0x1814435806110ea 0x25401684810982 0x18c425f8049087a 0xb602080150c66) (w 0x54030c6050f85 0x18b4465802d016b 0x388457e402d802a 0xb41a880150c0a))) (q (q (w 0x12602b802d8092 0x218c3fd83c706f9 0x49c6f640579096 0x1e6c13d84868183) (w 0x34c01f80bd0136 0x26e65d8014807f 0x252c1488cd715ed 0x2a42fc8127035a)) (q (w 0x78c42988850a4e 0x73c25f8ec703ae 0xd4c43540bd8c0a 0x30419a40bd817a) (w 0x12fc02085410b2e 0x30600a86330c62 0x80405485f9007d 0x212c43185270626)))) (q (q (q (w 0x2f40608ec703ae 0x181439e809b039e 0x345c02484810c5a 0x543198631097e) (w 0x15c435403f8082 0x73c1a981e103ae 0x10401f80950136 0x18cc31884bf0c5a)) (q (w 0x5430287c3002a 0xfe00a862d1196 0xae2024c0931465 0x1d64253405783c6) (w 0x64c33f81311b02 0x10e442588630a42 0x21b40f081d70b26 0x1cf4020809b0182))) (q (q (w 0x543198631097e 0x18b446580b5007e 0x3b0c0704015802a 0x5446a403f953a) (w 0x1082054c6170137 0x28c509817f0356 0x1a9c42f808d1d0e 0x28e4c189dd03fa)) (q (w 0x23da054c0a90c89 0xfa05ac0150c2e 0x182430987530222 0x2f60f180a8807f) (w 0x230c4ee87bb0145 0x185c32085030a1a 0x2a404d81cf130e 0x23d2051c869017a))))))) (q (q (q (q (q (q (w 0x2d44ee86a70f76 0x21b40f188d71306 0x73c00a80a311ee 0xcd405481dd0152) (w 0x22dc46940a38152 0x2ae479f40a99186 0x278205ac8cf119a 0x13cc0b840c184ee)) (q (w 0x1d441f084f10bfe 0x10744fd871f0e52 0x1b2c4d887830842 0x7f446983cf0602) (w 0x1c5c15040d39186 0xbc401f815f1cb2 0x2d480a80d30ea6 0x233201fcbbf119e))) (q (q (w 0xfc0dc80a9117e 0x19dc04d80a3177e 0x2d2412289b8807f 0xfe01f88c48153) (w 0x108c10a83930c31 0x2aac1f288d3016b 0x2e344668f5d0aae 0x28c01f88bf1106)) (q (w 0x23bc05a88f481a7 0x3d742ab8aab07ca 0x34c4438b73021a 0x10fa01fc0a3007e) (w 0x2d636b89530a02 0x3b2069c1fb1fb1 0x168c68540ed986a 0x31940d3846481e3)))) (q (q (q (w 0x3814465410f9e4e 0x4561b289e28223 0x1daa08fc7790bb9 0x105a098c82701d2) (w 0x14a429184bf0b9e 0x1d3a0a1ce3517e6 0xebc619415fa196 0x5b600c843682d3)) (q (w 0x5c6313862b0b3d 0x230a0bec59d0319 0x2a7c7e2417f80f6 0x63662982668317) (w 0x1dcc29b842501c1 0x4c20c7c5530aae 0x64e2c885ed02e2 0x3a47918c6709b1))) (q (q (w 0x38c43241958b32 0x696188820e81c7 0x211208dc11b0bbd 0x45c2ef412b8256) (w 0x17520d3c1870306 0x69c0a88a130bbe 0x6ae2ce8e3c834f 0x12e41b485151a0d)) (q (w 0x91c27b8266835b 0x240c55288e6838f 0x18ac6f08170839b 0x340a98dde82e3) (w 0x9fc6fd828683af 0x80632888c683f7 0xf5a109c97f10d1 0x8b646888c30e72))))) (q (q (q (q (w 0x8be434867d11a9 0x21a446383710679 0x68c466423b828a 0x8bc08841a3918e) (w 0x29dc468422f91a2 0x444468822d0476 0x7740b3411191a2 0x165427388d90212)) (q (w 0x21ac037856d1a36 0x8b4117811111ae 0x40b4469411191a2 0x8be5df8928845b) (w 0x3d3c1c98f9f11a9 0x40b40e6423b94ee 0x29dc1fd823b045e 0x7364348e051196))) (q (q (w 0x73453b82131189 0x231c0cf88d2839b 0x23440e68110833f 0x84e31b8b9e839b) (w 0x13447df82750d11 0x84c60e8b2d099a 0x1b2c15686f1149e 0xfec39c80b51e9e)) (q (w 0x67c4f18a770c7a 0x42453940b594ee 0x2d653b80b5118e 0x73405a83fb0229) (w 0x232a05ac8d10222 0x23440e680b504f2 0x51446140b590d2 0x2d208ac4810223)))) (q (q (q (w 0x235205ac8d11a1a 0x3c405a419f977e 0x2e241ef40b591a2 0x84e3118930839b) (w 0x2ce2117c5ad1589 0x2d2a11dc935081a 0x17b475742458d6e 0x332c5e48f2484d7)) (q (w 0x21a2136c2090b52 0x74c434407b80f6 0x9d605a88c884df 0x232a13bd0cb1f55) (w 0x9dc46842798cfa 0x231a13bc2791186 0x230c468815f0b4e 0x32413a415f84ee))) (q (q (w 0x2e6446940c982be 0x28fc3778c2e82bf 0x9de68b87351f5e 0x9ee0fa8fb304e9) (w 0x7d4322861104e9 0x1e12144c0c91196 0x1c7c06485ed20a6 0x169c68d88d51d52)) (q (w 0x346c46a815f11a2 0x9d414488c70b4e 0x9d474580c911a2 0x2342064c0c903b6) (w 0x2a240644045808a 0x2344088828984ea 0x2d40ad8ae88517 0x17bc1bc428f8192)))))) (q (q (q (q (q (w 0x7440ec888310a2 0x231a148c1cf0b4e 0x232c1478291134e 0xa3e14588d104ea) (w 0x235c1b28b4f11b9 0x2344145828f028a 0x9d2145c0c902b2 0xa3e064828b2012)) (q (w 0xa3c796827b0515 0x32414583fb06ca 0x59213dc8d102b2 0x232c145c29102b6) (w 0xa3c7aa88c6851f 0x234405a8289008a 0x116064806f04ea 0x278c47b80091239))) (q (q (w 0xd9413d8faa84eb 0x3244688045028a 0x149c25f404582b2 0x9ee27e88488193) (w 0x1d3a144c2cf0d31 0xa3e3a487211b96 0x5fc14cc04510d1 0x387c70b417f91a2)) (q (w 0x3e7c44183930bf6 0x8b446885af02ee 0x23540bf88c70532 0x23443fc829882ef) (w 0x21a20bbc8c702ee 0x1be43a240eb81d6 0x23442d388d30bda 0x38b2116c8cb0902)))) (q (q (q (w 0x2344464822d00f6 0x346c05a804502ee 0x23440bb88cb0b4e 0x234c5cc8fb680f7) (w 0x2d3c061872302ea 0x1ec0888869118a 0x5dc46588c90b4e 0x231c46880b5008a)) (q (w 0x2324585817e808b 0x2e640bf407b816a 0x2d446480451e7a 0xa642da8d1b11aa) (w 0x11603d88cb11a2 0x1ee25285cb08fd 0x233a05ac1010bc9 0x11446c041118e7e))) (q (q (w 0x108c0b18e750282 0x1644793841501e6 0x1f920bac73f00de 0x55c0b381610aaa) (w 0x1a5401e869682ef 0x39e38b80e6807b 0x149440e8bdf0921 0x8b62ac87c082ff)) (q (w 0x39e6fe80e716d5 0xa664418c3f10a1 0xa7e4678d7d1199 0x230a150c0850659) (w 0x574116426184c2 0x6f60de8db482bb 0x37a116c16702c6 0xb445d640df89ee))))) (q (q (q (q (w 0x3b541528b491372 0x115c359845d209a 0x1fc2153c04502ae 0x5fc38d84271d92) (w 0x12dc08283e9210a 0x413476a82a7103a 0x3d5c22b86b308ba 0x2aa43c8417f808a)) (q (w 0x232c05188c8854f 0x982154c0450902 0x43c2f68299164e 0x3af453942618b22) (w 0x9844638109017e 0xaa446488d3119e 0x26c46442a98902 0x248c00a89088557))) (q (q (w 0x1c3c3b2877e856f 0x64c69389c90f02 0x232420a85ed201a 0xaf646982b98902) (w 0x2fb415fcebd070d 0xaf446980450902 0xaf615488cf04f2 0x2dd470584f92171)) (q (w 0x235400a8761120e 0x24a4016890c8587 0x1ae424082c3122a 0x54486402d808a) (w 0xafc5f542c39252 0xb0c46482b9002a 0x120402282b7005a 0x234a016c2a9057a)))) (q (q (q (w 0x11401682a98db6 0x3b60fa80ec805b 0x39d412184511705 0x35fc10a842304ca) (w 0x1bc35f86cb1602 0x1d441f08cae83eb 0x230c8648dab0832 0x1f2c17380ed1106)) (q (w 0x2334577821d0d7a 0x232c0d180b500de 0xb402287430f8a 0x233c022802d03ea) (w 0x7d40d140b59192 0x2d4464804502ea 0x26c469802d119e 0x262a016c8c9008a))) (q (q (w 0xaa4016409b8d62 0x1b14815402d808a 0xfc46340b5875e 0x8141068298807f) (w 0x1c3470881cc81db 0x5d429782ae82eb 0x231c0848f5d1106 0x5d64ee80ed18ca)) (q (w 0x5d40d1caa71185 0x9e401688c9119e 0x42463288c682eb 0x8b446180ed81da) (w 0x1bc13c802d1192 0x5d6016904b02ea 0x5d40a486230135 0x239c00a88da8137))))))))) (q (q (q (q (q (q (q (q (w 0x736155804482eb 0x7e40b241f58136 0x52449d861103ba 0x114c2608d8a83f3) (w 0x18143178577097e 0x233c2e7887f178a 0x1ac446a81f91196 0x7d404d8f4b0292)) (q (w 0x3dc1f38c708533 0x16c202840b0536 0x76c7e986b114f2 0xa641d281491bfa) (w 0x87a14cc1f5005a 0x13046b6421f843a 0x181425f814d168a 0x17bc6278a230906))) (q (q (w 0x244c47f889110ba 0x5247a584811246 0x107c1e58b84829b 0x230c808885119fe) (w 0x11402087430f8a 0x73c0a688d51196 0x7e471b86b102ca 0x26c01685cd0292)) (q (w 0xa6435f807100de 0xa6480481f5008a 0x136c1d6402d83ea 0x2fc2fa8f651106) (w 0x120413088c70212 0x234c022802d0d66 0x4c204dc2791192 0xaaa05fc5910bda)))) (q (q (q (w 0x2a204dc0450136 0x77430b8c1719aa 0x55c0a6c753208e 0x1d4c76141dd854a) (w 0x26c0a6c427029a 0xfbc5d641f5805a 0x7d446542618dc6 0x3194100822683eb)) (q (w 0x5dc6af81cf0f96 0x1f943e8822d00ca 0x3b4152815704c2 0x26c01681f51192) (w 0x12fc2e287f081db 0x89c05d86651a4a 0x1f2c72a80d5001a 0xc44297861b01b2))) (q (q (w 0x17243e88d5f110a 0x14c03281cf03a2 0x98411681770fca 0x55c15281dd11ba) (w 0x159205dc0450d66 0x23742c885410bde 0x4040a688d9110a 0x236c05d80f30212)) (q (w 0x26e04d802d01da 0x73205dc20518c9 0x37c803409b8136 0x26c02286b303b6) (w 0x13a43e040d5805a 0x20343d88d5f08b6 0x116c3e040d98fca 0x1fa206fc80d0f62))))) (q (q (q (q (w 0x102206cc6b301b2 0x1acc06c84f707de 0x76c7158395008a 0x3b607b81050212) (w 0x35407683a11c55 0x26e0e6802d0136 0x231a06ac9651229 0x1f02076c0451d66)) (q (w 0x1f542bc880d00b6 0xe41f8405b8f9a 0x1c6c7ad869916d6 0x1acc113832f0e32) (w 0x3b201cc04508ae 0x3b602286b300e2 0x1c647ad83f10d31 0x64199832f075e))) (q (q (w 0x1acc00080650922 0x6022815708ae 0x661d781b30541 0x274000805b0072) (w 0x1acc038845702ae 0x2ef407680451eae 0x13ac14486e68003 0x2dac59487170a76)) (q (w 0x3d5c22b86b316be 0x2f443ae4039808a 0x41401c814b02ba 0x1c422b8bbd0002) (w 0xb404d80450d66 0x85c6c190208003 0x27840df90b080b7 0x58c64d8c3100cb)))) (q (q (q (w 0x71c02d845b1092 0x76c02286b300de 0x1c64565409b9936 0x5b2076c849065a) (w 0x348408e8df90dba 0xe6c1d38c53101a 0x58c02d80ed187e 0x323426186b300de)) (q (w 0x326c03280451cea 0x16c0e380ed0446 0x26c359806f02c6 0x3f43e04065808a) (w 0x203408e8df90f56 0x125c21a83ff0fca 0x326c04d8e7500ca 0x16c0e380ed0446))) (q (q (w 0x114359806f02c6 0x114155806f045a 0x36202dc001005a 0x1acc03781c70686) (w 0x27340c64065808a 0x1e3c29f871c8137 0xbe413386930d22 0x116c5e880050fde)) (q (w 0x26c3ad83150212 0x1bc08280f7038e 0x472076c0450d66 0x203c2bc87f305f2) (w 0x42c481f87c1100e 0xc540768c8d0c7e 0x42403281f30136 0x1bc0e380f7020a)))))) (q (q (q (q (q (w 0x429a032c0450d66 0xfb461288230a7e 0x1d6c18a845b000a 0x3094508856a800b) (w 0x323473a84c3028e 0x4240b280d9000a 0x1bc0e380f7020a 0x37a002c0450d66)) (q (w 0x1acc4e687e915de 0x414084806f008a 0x22b473a409b81ee 0x3b430e8625191a) (w 0x19400281d9184a 0x1acc03781c70136 0x7046794005808a 0x1f0434987910f1e))) (q (q (w 0x2844195880f0e2a 0x3d141328c57053a 0x1410b858d2042 0x1acc03781050212) (w 0xe547154005808a 0x85c177902080cb 0x71c00280650136 0x1603780450d66)) (q (w 0x240c0ba80290585 0x42402288c9002a 0x2ec05689168053 0x5d400a88971206) (w 0x1408081091192 0xba41334065808a 0x114359809b139a 0x26e07b810500de)))) (q (q (q (w 0x19404d83951529 0x2141954065820a 0x4084177829d0052 0x1403282170b1a) (w 0xb4359848100b6 0x16000806f008a 0x73c463900b0005 0x20940a780d51d76)) (q (w 0x413430784b702fe 0x1814281807100de 0x13741b184c30ad2 0x11422b86b3191a) (w 0xc0a480388007 0x60168001000a 0x306c6788bf10fed 0x4434400399aa))) (q (q (w 0xe0f780028003 0x2daa002c6650441 0xdec526402995aa 0x3594431402d8ea6) (w 0x13940de85768073 0x3bec2138645160a 0xd6202dcb070c1e 0x1fa2032ce0b01ba)) (q (w 0x26e2042cb07084e 0x22a4011806d038e 0x8e02286bf1daa 0x8c10e90450fe1) (w 0x117476a87f7010a 0x11435f8071209a 0x4064697402388ae 0x1140388c7d132e))))) (q (q (q (q (w 0x2163f5880f08ae 0x1afc04285090745 0x1b44544085808a 0x8c0028367005a) (w 0x1c4826845d1daa 0x1622b80450d7e 0x220c39b82050a25 0x231446988cb1192)) (q (w 0xc541cd832c8047 0x5840198166805b 0x6dc4ee8e8280db 0x166405c85291186) (w 0x233c462846b1196 0x26e000867d1192 0x59a056c0450556 0x4240ed816100e6))) (q (q (w 0x23b4443810f11d2 0x654465407391ea 0x1cc469900705ce 0x45df88c90d0a) (w 0x3342039c1cd015a 0x694791406180c2 0x1504226810f18ca 0x2ee2b68252815b)) (q (w 0x2312039c04500e6 0x18446540d58002 0x108c72040618172 0x37242ab88cd042a) (w 0x18446381090316 0x18646780d500e6 0x21542cc8e810d41 0x2912039c88911f6)))) (q (q (q (w 0x6ec03940d583b6 0x352039c3eb1b0a 0x94a06cc0e51336 0xaaa030c04500c2) (w 0x4e206ec0450cfa 0x1b2c54f80df8212 0x40608480ed919a 0x3cf4087c0cb118d)) (q (w 0x23a208ec04501ba 0x125209cc8eb1e7a 0x252446241478082 0x2a7c0508ae28297) (w 0xfbc12540a18212 0x1b843128b8b0f2a 0x1f7440880a102f2 0x307c3d887a90faa))) (q (q (w 0x4240b3806d0026 0x15b40e8814d808a 0x3b20a7c14b118e 0x3b602281090d5a) (w 0x28605086dd0fa9 0x42401b863b1725 0x14b442c415d808a 0xdb43bf81950e1a)) (q (w 0x403c06082830dbe 0x30633288c51d3a 0x30437183ef054d 0x764080843102ba) (w 0x15b4076814f029a 0x3060a588c70212 0x241446480b3021d 0x30602280c101db))))))) (q (q (q (q (q (q (w 0x1c5c3f486e30d2d 0x97c07e85530f62 0xa340b3806d0f1a 0x11435a8109005a) (w 0x3b40a588c703a2 0xf92016c0450182 0x181a036c10913c2 0x1ad4371824707de)) (q (w 0x233436580de81fb 0x372410b806d062a 0x52c463802d01fa 0x1b6060804501da) (w 0x3f1419983150505 0x424016806d043a 0x3f4076814b118e 0xaac02280c10d6a))) (q (q (w 0xb602280ed0ada 0x59c02f82f7200d 0x3adc370846080bf 0x76c02f403d807a) (w 0x17e24b87e10fde 0xdc5658acd0d31 0x3e6c38c83170f62 0x1fa43d787cd00be)) (q (w 0x360c803405f892e 0x205401e405f80be 0xf63f087d90fd2 0x2442036c05f0059) (w 0x23f2060c8ed0322 0x3047408f27093e 0xb45ea806d01e6 0x58c01a8b9280db)))) (q (q (q (w 0x41d401e8c89006e 0x114016856d092e 0x2f2c33c40358cca 0x10d4194880d0a22) (w 0xd40828e2b0cca 0x18408e802d00da 0x13dc80340358002 0xf683a803c806f)) (q (w 0x39402f866502ba 0xdc01a810900bf 0x408e802d0ada 0x125c01e403580c2) (w 0x1f4c333403d8cca 0x28743ec88110056 0xf40798bd11746 0x340188b1d120e))) (q (q (w 0x16944cc830f0116 0x23ac5ea88f91116 0x3b640168045120a 0xf60168037005a) (w 0x2cc084803700bd 0x11401a8905007a 0x4030811d005a 0x2e40c980ac806b)) (q (w 0x474342802c806f 0x23ea01ec0610002 0x164401b405f9036 0x1b617e90be806f) (w 0x23a444488fd032a 0x1a2c02f803d006e 0x408e802d07f6 0x18402280350d5a))))) (q (q (q (q (w 0x4c01980a0806f 0xce084816102ce 0x474016803703b6 0x11401a86ad0002) (w 0x1b47e0403780c2 0x32c15881391cc6 0xdc48282191192 0xb402280350d5a)) (q (w 0xd60008061023a 0x232c46280b900e5 0x42406c4037805a 0x23aa01bc02d006e) (w 0x3b64464403d8f8e 0x47401a802d006e 0x240a01ac00100c2 0x5447b89170172))) (q (q (w 0x195c68b8bc8806f 0xb642d2890f0a52 0x51c482803d0196 0x1fa201bc045006e) (w 0x10c40ae8bd70dba 0x76c01989eb0d5a 0xdc0848045092e 0x16643504033805a)) (q (w 0x23dc48b85f510c2 0x10424a8897151a 0x153408486850066 0x4740168035006e) (w 0xb602280610002 0x1b8c123906b0f1d 0xb601688d28067 0x37201ac0411205)))) (q (q (q (w 0x253400840379e12 0x2af43618c768023 0x17e4ee870c807b 0x18646480b9118d) (w 0x220c38782050611 0x89a036c52913ba 0x108c2288adf1726 0x4c7b58b4d095a)) (q (w 0x114084852900a6 0x1f943e887db045a 0x2324130859902ae 0x231403081090032) (w 0xb4000809b1196 0x11ac7414013806e 0x11400982aa80e7 0x1ec422f87b88027))) (q (q (w 0x1fac3f484e51082 0x2866b888828137 0x15b446589691186 0x4c2e68045118a) (w 0x152009c0370002 0xe940ed8c9d0536 0xb400980f7020a 0x4a01bc0131fa6)) (q (w 0x32a2009c02d2096 0x247b380559a22 0xdc00981cc815b 0xde7ae80608027) (w 0x3364470826105ad 0x8b4029806300b2 0x14a408480190b32 0x2014102854a8033)))))) (q (q (q (q (q (w 0x166429480191106 0xdc46480610212 0x231401680132096 0x9ea00cc2790002) (w 0x22ac04d4037874a 0x14f41f683ef168a 0x2da43118011129a 0xb43a981491fca)) (q (w 0x734008c0190026 0x214c6db88848033 0x33e40a486af0142 0x2cc01a821d0fbe) (w 0x36dc42d4059808a 0x17343578009111e 0x11405980350292 0x4400c88c500b2))) (q (q (w 0x1224000802d0026 0x152a000c8690032 0x12fa008c2050a26 0x17d452786f70be2) (w 0x2ebc41f401381d2 0x662d2808b169a 0xfe418889df041d 0x169400c8d11097e)) (q (w 0x242e785711e32 0x1c429a868c8033 0xb6c37e402d9e7a 0x232430f88ca80b3) (w 0x1145f680010126 0x5c4644063919e 0x16dc364409b8002 0x260c4ee823712fa)))) (q (q (q (w 0x124c5ba40a18002 0x346c7813c8183 0x150414b8dc11442 0x12842ce82350c9e) (w 0x36639f8669127e 0x27744be8d950d91 0xaac55388c301bb 0x24fc02280150002)) (q (w 0x18c465873f0cd2 0xafc46940df9192 0x232c06cc00101b2 0x18c04d88c901be) (w 0x26e1058c6480c7 0x17aa031c063119d 0x27743db86c90482 0x396049861e81bf))) (q (q (w 0x37045108f2711a5 0x3de000859d0a82 0x65c33180131105 0x233446988c70852) (w 0x39439f859d118a 0xaac55380f70002 0x1b22009c04500c6 0x5f44ee80dd148e)) (q (w 0x230c0008045002a 0x230a06ec76f00c7 0x4072c8d30de6 0x233c464801301ba) (w 0x13942708f8a8027 0x4e00988ca81bb 0x30207bc983034d 0x18a060c5170c5e))))) (q (q (q (q (w 0x5c06c876f154e 0xaac46480130002 0x2009c045119e 0x4c465406381ee) (w 0x32c4698b990027 0x15b44b480450026 0x230a06cc0450026 0x261c3c588cb01be)) (q (w 0x3644b4800102b2 0x37e02280130ada 0x332c24981cf0215 0x1ba468884bf0a46) (w 0x16a446a85cf0e76 0x32c0228001006a 0x232c05980df006a 0x235207bc0450026))) (q (q (w 0xd400088c30766 0x37c01a80cb008a 0x4c46580450166 0x82c1fc40b381ee) (w 0x193c05088c281bf 0x232c05980450196 0x13ea050c0d90026 0x2cc46a80c18182)) (q (w 0x61a050c0a11196 0x2ce00081830236 0x15b405089690089 0xaaa009c8cf0026) (w 0x4c02280a1977e 0x2c2c00940d98d16 0x3a3206cc0d90d16 0x8ba07bc5970a82)))) (q (q (q (w 0x36446140fd83fa 0x42d588d48203 0x140c70441058202 0x4c4ee88d518ea) (w 0x40408288830d16 0x1a2c0098327020b 0x27740ac80d9130e 0x426080800103fa)) (q (w 0x94409f8a411fcd 0x4245a082250dda 0x3644c3856d1106 0x4044ee800102b2) (w 0x1a2c00981051aca 0x24c07e82328213 0x1a2c00981050212 0x40ac80d9130e))) (q (q (w 0x11406588d30202 0x18e0fe80628203 0x220a080c1011191 0x4042cb8d6500c6) (w 0x230c082868b0026 0x234a06cc00101b2 0x22ec46381018372 0x36434580130213)) (q (w 0x2e342ab4105820a 0x108c1dc89830baa 0x275c46382ab0ace 0x168400b809308d6) (w 0x364082856d0146 0x4022868b0026 0x9e01388ca802f 0x5c00980b111e1)))))))) (q (q (q (q (q (w 0x2b540e440b1874a 0x2c446280d9874a 0x2c602282531186 0x2c2c4658bc90159) (w 0x11406588d50092 0x230c00080b10b5a 0x16ac73888828163 0x50401441058002)) (q (w 0x16a40ef80b31676 0x231408288cb0416 0x32c00b88cf11aa 0x40588983008a) (w 0x232a014c04504a6 0x220c06f81059ce2 0x24c07e800111aa 0x405889830052))) (q (q (w 0x234c0d180299192 0x1fd2058c0450196 0x3b541db87d9209a 0x231468784570dc2) (w 0x11430788cf1e3a 0x5043a040df802e 0x232c10585a90166 0x260c01480df0026)) (q (w 0x32c46980010162 0x38a40144013808a 0x3f411980268163 0x24c01480b11306) (w 0x11412980010026 0x2c46a40139192 0x2e02280170026 0x183c467802d118d)))) (q (q (q (w 0x2c0228013002e 0x2324022801312d2 0x230c02280bd0017 0x7fc08f88ca8027) (w 0x16745ea88830bea 0x234c000800b1196 0x11415588c30026 0xaac0d1800b0ada)) (q (w 0x4e022800b0ada 0x5e00580630001 0x400985a10466 0x114005801511aa) (w 0x9e022800b0146 0x1d4c014cebf1105 0x232c2ce80e5002e 0x4c1fd88d5004e))) (q (q (w 0x11400580150002 0x129c2798f968017 0x11ac66884411fc6 0x15b41dc82aa8027) (w 0x15d200bc8cb008a 0x266c424800b05d2 0x264c19840278016 0x11400587430002)) (q (w 0x35d40a8800d0556 0x2c3a1825b0306 0x6742ce80450ada 0xb6000801703fe) (w 0x189c25f8b7b11a5 0x1d0c12d81870f6a 0x54c0d581ff0b3a 0xc401b80270726))))) (q (q (q (q (w 0x114005899b001a 0x3cc00081170246 0x15b41558017005a 0x2a9c44a4017808a) (w 0x5c3df402797aa 0x230c022801511aa 0xb60448a36802f 0x1a0a01bcdd3146d)) (q (w 0x6c401286c1056a 0x5a44248393153a 0xf3c86940258016 0x1df4079802511a6) (w 0x1e4018801703fa 0x161c302800b0066 0x42d0846d02a6 0x18e04c8646804b))) (q (q (w 0x22600a8ec510c1 0x18c0448025119d 0x140c03c86051c8e 0x17642eb87211f2e) (w 0x1f425684f30c72 0x54c2c38045002a 0x232c00085a108da 0x1df409389d6804b)) (q (w 0x1f4003801703fa 0x9400085a108da 0x108c52888cc80c7 0x42d0800b1502) (w 0x1b0464888d280f3 0x87462b8ec11e22 0x3cc00588cd1106 0x943f1803100f2)))) (q (q (q (w 0x161c302800b0066 0x42d0846d02a6 0x1f4003806313ae 0x9400085a108da) (w 0x233c022856d0556 0x234c86490d2804b 0x5c1fd88c70372 0x8cc0ce8001077a)) (q (w 0x18e5108a808063 0xea03cc0010b42 0x17a44fd805318ce 0x31fc7948dc504d2) (w 0x1e446381b911a6 0xd0c00085a1002e 0x231a01dc6c10016 0xec441810d00c6))) (q (q (w 0x315c0198423098e 0x233430b821d14a2 0x2c00085a10062 0x233c022856d0556) (w 0x113a012c8cb004a 0x391c27f840f190a 0x54c46f8c030bae 0x11ac39f85a1000e)) (q (w 0x12ac4fd9066800f 0x43240fe8123035a 0x6e458188d31106 0xfec46588c70c2e) (w 0x4c235873f002e 0x1c0168989001a 0x11400a85a1004a 0x138002))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,14942434710188626288669),(2,38388006922701498959175721),(3,76775312950215533927800967),(4,15369674953),(5,434216),(7,2109568691251464584298080327868434),(8,68010047315151016187928733),(9,8265109729451206049845),(10,17114521721),(11,14429978677),(12,631425590885588850918009536552),(13,2040039),(14,12953264180),(16,4462657519995044427008637865156681),(17,61662337802057675920965660),(18,8486511198433914454069),(19,1134992876527689781),(20,85770296574005),(21,117112150016204),(22,8523364146484884873350),(23,84121834545192),(26,116556689252436),(27,69823768090473734639657094),(28,702645113277128728),(30,4612235514763444789325),(31,64987585124560023898038325),(32,17114497145),(34,983093),(36,7969952819276588195880),(38,864774697849118784),(40,59848285179029953738506375),(42,9408974510057395560661),(43,105563586043937),(44,1144045712428351665),(45,38388006918203397829468204),(46,15034138689),(47,130855843930152),(48,123708547711060),(50,77077544427642687789269033),(51,982955827027461095863823540265),(54,8302003217603053813788),(56,66527433515093),(57,4685801187111497316490384728727728),(59,79723788034088),(61,69521204585165703364550852),(63,110510113611816),(65,4612122907727779668000),(66,170158299299396109553169408890705451253801),(67,84121834528808),(68,64985076034099626503815248),(69,110510717607976),(70,84122371432488),(72,8486331026406911295528),(73,110511187370024),(74,968391031631585332),(77,1013428127954116761),(78,311998673296354778566795796505),(79,68725181653069),(80,66526963744833),(82,869289846107152517),(84,314467903286734919235539517484),(86,9408974508407926726857),(90,572025878931218477),(91,46731190542358),(92,123709488275657),(93,8322490455),(95,1139534415682789589),(96,140203236565217),(97,136905708183753),(98,2576106207235092483328596299292701),(99,4686035998008270028825),(100,119860794867857),(101,139102516093015),(102,547233879785268492816664854664),(103,8302034751047588880529),(105,64987179102553213584441489),(106,38386531012022871490109465),(107,7859182271294428389428),(108,4612149937022662352949),(109,4095636590562067726380),(110,38388007003773989236056132),(112,4021840617514677665836),(113,5132014198392018537763210515841225),(114,1013428123927019584),(115,31435871731112846827921430),(116,1139534415481471191),(117,136904297480216),(118,139102583201888),(120,16711868569),(122,17531121683041232512786438),(123,8523395679382884524182),(125,846777895284269108),(127,1139536614906896436),(128,138546988720213),(130,15033098269),(132,117661972291681),(136,16577650790),(137,25388475337673277540712452),(138,16711753792),(140,84122639949876),(144,117107988783156),(146,86321931657268),(148,6936804518167793008680),(149,8449581681490282094725),(150,117108257234996),(151,66497856856305024539598900),(152,9335065933273747882199),(153,66498779175494311507755060),(154,117107988668468),(155,1031414483010625596),(157,648558480663453716),(161,1148541614803321047),(162,16711688264),(170,468429893160804397),(173,14361501719),(175,138546988638273),(181,9408879935014238224577),(183,139652338819104),(184,8449622218285310992597),(185,572025878663061566),(189,136354542051413),(190,1013428126611644569),(194,77076437460848885408071732),(199,309521885748574978510699200532),(201,1139536614907371733),(202,1139534415212912816),(204,631424986975937236881731158188),(205,122607560253492),(207,17046446145),(208,2576135920818977133846715372519468),(213,1013428127551135879),(219,1040457423105220809),(225,1135012671898640540),(226,1108012517094187174),(229,2693517391279308349460),(233,117108256833608),(235,609131789255712106652380577924),(242,328778717394550801),(245,562985690300915729),(246,9335047911177784369204),(251,436900845800923153),(252,53332153016345),(253,8486331033006531444776),(265,69824827531286),(269,1148557007630352436),(271,2535558722512368551839325109747720),(274,1040432680737505320),(276,3837314625581896466439),(277,95118829191208),(278,572025873830674440),(279,64382716314346937696592008),(280,90718635196456),(281,10470023265),(282,1040457422299242536),(283,1013427026496037017),(284,8449410521610939695156),(285,5172559200886179811323421951950993),(286,9408965504507676606642),(287,1026915284114505769),(290,3800452665382795550758),(294,9408979010356273111092),(295,96218475716648),(296,127005338427432),(297,14362312825),(298,9076838540037728886919),(299,95668719894569),(300,14362091585),(301,1116998273119723561),(304,69827377815599),(305,8389607469),(309,9335169517714511937656),(310,1148541614333042833),(311,117104699834392),(312,68725986828317),(313,959370085729984564),(314,9187437916591512911944),(315,1148557009912316117),(318,6789194543930004275240),(319,828759099600830504),(320,140204712927447),(322,1148544913002471464),(323,828759099466383400),(325,9187491976285553631240),(327,1139547610292068536),(328,1121520016567836697),(330,139102986395700),(335,129753378766948),(337,140204511649982),(341,8456708182),(342,9408979023553500119229),(345,9408979023553499947060),(349,13960208573),(367,65287787225962336526418065),(370,4095636603756207259692),(373,1639370194458083389),(382,11879702568),(385,12483698833),(386,106114751766568),(388,8744770119065946103968),(390,9298185948227756982471),(391,1013427027636887685),(392,11879456808),(396,47830702170120),(397,12550823988),(398,12013690932),(399,136902620020800),(400,391853302507347993),(401,139103590383780),(416,103916265185332),(417,8523620411),(418,103912372183069),(420,846777896961998900),(421,828760198978109492),(422,846774597487591476),(423,846777896022474804),(424,106115287646248),(425,123155503390753),(430,1008892088639037473),(431,9408852893623250985012),(432,1139541562978214089),(433,3800421132488487018521),(435,38388006927186405009727496),(437,1116998273120534569),(442,986407079945412756),(448,2843656743531990093587150332565665203116908569),(450,140204712845525),(452,7379400274594278744089),(453,9076816018191838306356),(455,76776087812551869449257115),(459,1819489987679600669),(462,572025879065534511),(463,116555011252297),(475,88859885128365020432351272),(476,12885942369),(477,1121531562246217780),(478,125908377215129),(479,103916399468596),(480,139100906020916),(482,106115557072948),(483,106115556941876),(484,1139516820946157620),(489,9335083923479846879284),(490,139100905775156),(492,40878588655866629155443301688869945492),(508,1148541614333436064),(515,31435871794158843229233184),(520,689131016531525672),(521,1135032462235500655),(531,8389091381),(537,1842040971433844782),(554,56221839806623085169639464),(558,572025879065714767),(562,1139534415213011132),(563,1148524020469530799),(569,1139540463197593652),(572,382841704400756744),(574,1013431976244813977),(579,1148555360443310255),(580,15033098265),(588,8412152194057900466201),(589,8117540287062052216884),(592,127008962699471),(593,14362312789),(596,544985588530061384),(600,9408974511706864222412),(602,1135037963283595461),(613,38085627893845251989184537),(615,9408852908468940243148),(623,828758549710569512),(624,69827377635407),(628,4464575992126815543303),(630,1112490274037334068),(631,4295393304),(649,1013428127551529120),(652,136901613223976),(654,8449622213886123122834),(655,1139534415212552345),(661,722988418703555085364703068164),(673,1121520017173307552),(676,1031448572635545640),(686,17047216301),(687,35738289020960),(695,571992889958408224),(707,999917878962077846),(709,38388006922695450907066412),(733,963810456794112025),(737,1031410636598706216),(739,37782510914153566225899545),(743,140203236532443),(745,828757448319205416),(749,69827377872919),(755,8707894630470675767348),(760,139103322087612),(763,7969952819276588228761),(784,68010047175511386971242548),(794,5152356030628971475908617729310921),(807,127008962355240),(809,382828510261223441),(810,1013428677709635731),(817,74357461090248864230309928),(823,486445391383535689),(830,8523620377),(852,8412688192242478899252),(853,71939609662750368669941926),(872,1148557009710850100),(875,140204712845519),(876,8302016736649750872224),(885,9408852906269581377696),(889,1139534415212847257),(892,1139547610292166869),(893,1148541614534811808),(923,9335065929424517562569),(931,9408947487359112798260),(933,8302003220899375030417),(939,1013398437112283152),(943,139102919336093),(945,7121298999746991915048),(950,126451958226985),(959,12483698728),(963,7969930299079226761256),(976,85772108210197),(985,224851335888900),(990,53332018798617),(1003,3350821),(1007,563005483121025065),(1008,216057927548972),(1010,217707194990636),(1011,1013428127953821748),(1012,222105241501740),(1020,140204444393625),(1021,117108525670452),(1023,75263897376242569917694104),(1025,109959283810345),(1026,8302003220902125445140),(1033,896324634721984520),(1036,3318097),(1038,217709342736460),(1039,9408979012007151444116),(1041,69826370846779),(1046,3837377668281373466665),(1047,117661972242536),(1048,1040455222470844551),(1057,562985690569449504),(1062,17282012679045747250234880761578889241),(1067,628941248031092350388593606804),(1075,85768417296449),(1085,77077507502624395243356350),(1087,1148544913673560104),(1094,8449577176787116400692),(1101,136903694426164),(1102,534854479650565519360508985384),(1108,17281992423875962987930555386316767248),(1109,562979093835259945),(1111,1031441425005322292),(1113,9187433413538822389784),(1116,16980279383),(1117,16980295892),(1120,631424986975536369779006291990),(1173,463922444504809545),(1175,69827377741886),(1178,140200686117036),(1180,108313439240333),(1181,53332152991769),(1182,8117540287063797211188),(1183,1108012517094187048),(1184,76473339781261803480842292),(1186,130857387319462),(1189,66498963579883003948712076),(1191,17047715948),(1192,9335115471769868869780),(1196,8523224521153279221800),(1197,8523849788),(1200,103915527053364),(1203,139103053717710),(1204,117661972242528),(1205,1013430326977044532),(1207,977347095474798616),(1210,140202699579596),(1211,140204712960220),(1212,311992023466418580665611681865),(1213,977365238222061640),(1220,1040449724912705683),(1224,9334881261495541506100),(1225,69823350775825),(1226,136902688047257),(1230,119307279958088),(1236,1013427027905683604),(1239,84122639433780),(1241,1139511872674177076),(1244,3320765255823988736044),(1245,495228912380657396922425835560),(1246,959370087072161844),(1247,117107988676660),(1248,140204712960188),(1249,9408852904619844051097),(1250,990910129816936500),(1251,74659618924862195027443764),(1258,101715093651496),(1262,12953460776),(1265,17114800312),(1266,828760199582089268),(1267,6510215231),(1274,125905154768936),(1275,139100905914420),(1278,9408708775685859410080),(1282,1139548159778988084),(1283,1022420481855488052),(1289,118207768879236),(1290,1022418281489924148),(1291,14363033724),(1296,117108257235078),(1300,136901614051380),(1301,136901613223960),(1303,8301994212603360124980),(1305,972894631259349128),(1309,69823350833184),(1322,468429892288651341),(1324,828752501658509364),(1326,9335160511064878801074),(1330,66498890031595289398247476),(1331,3726571104149598183449),(1332,9335174023512558469304),(1339,16711868629),(1343,4624934147632914851794180778467380),(1344,972895731307806868),(1346,1013427027301343385),(1347,47830903496712),(1348,436896997510029337),(1358,8523849836),(1360,15905824890),(1361,1031448570488660090),(1368,1135037963283333292),(1372,125357748035653),(1374,68727664648261),(1379,4686036001857030864941),(1383,106115557081140),(1384,7859141735599918260276),(1385,9371594577066536345673),(1388,1013428127954141332),(1389,139103590695076),(1395,454910296507785241),(1397,864776896871931929),(1406,1148524020200898612),(1408,139103724937380),(1411,572025878663061551),(1413,6510272577),(1418,1148557006153965620),(1419,562985690770677785),(1424,15973589168),(1425,7268863942936511954996),(1429,8302025742199402209332),(1431,237711691510045668923557617689),(1434,9335065929424986906676),(1435,7859141735599247138868),(1437,138548934582325),(1442,51682885550105),(1447,136904298799288),(1449,9335065929974206242976),(1450,1139536614907257025),(1454,136904298659993),(1456,65289927187891973176582196),(1459,55615199933282455378272308),(1462,139102516387892),(1463,140204444229684),(1471,7859159753297231028276),(1473,1040457422433992870),(1481,544992186539229222),(1483,1139540462862303355),(1484,69827377684545),(1486,139102986289204),(1491,990910679572701236),(1492,972894630654926900),(1494,69827377872958),(1496,138548934615101),(1500,1143967637505056793),(1501,125909249400884),(1503,8523620417),(1510,77078282130749906077515828),(1515,3837386693622905561120),(1521,222657480679500),(1523,17046183999),(1524,53331683188765),(1526,125357748330601),(1530,69219010019235597269631028),(1531,9408708773486836031641),(1534,140204444491977),(1536,563005482785480745),(1538,127008962355252),(1539,8389140539),(1542,35738154770449),(1545,8117540287063797243956),(1547,6510305312),(1548,4686036001855554265096),(1549,69825498669088),(1551,46731391868947),(1554,8523595835),(1556,85772108308567),(1560,328785314732777492),(1563,3726625152843020312601),(1565,1787975784061992985),(1568,382828510462550021),(1571,842263300809064500),(1573,69827176046639),(1574,9408839394920943370390),(1576,114361021358189),(1584,8523395679932775022793),(1585,55531444805705),(1586,123709488275616),(1589,15053106169081231933484),(1590,563007134804648013),(1598,4021840609816753848364),(1600,69825297129531),(1605,990910129817288852),(1607,572024229395554336),(1610,572025876515348512),(1613,328785314934104084),(1614,68723839295520),(1617,4021840617514879008812),(1621,69827377766462),(1622,1013430327111753876),(1626,12953460752),(1627,1139534413736378525),(1630,12684615805),(1641,999917878961684551),(1644,8523368657784785150088),(1645,14631444681),(1646,68916741670855888258367620),(1648,139103590383803),(1651,563017030677864517),(1655,74357129233564152391467154),(1659,436900845800652817),(1668,8449622212786611527828),(1670,16711868617),(1671,69827377872990),(1672,1148556458747240655),(1677,17114800344),(1682,4612154448320548937801),(1683,1067478469435760772),(1684,53331616145440),(1685,1135037413527888044),(1689,1013431975439507609),(1701,53332622712861),(1707,9335065929974743072916),(1714,8523620381),(1720,1013427027637182621),(1721,3837386676580475330592),(1730,35738288988177),(1735,8449622214436684669076),(1737,563017030140936269),(1740,129757473218736),(1747,53331682893849),(1752,1013431976714756297),(1760,8523368657784918974599),(1772,9335178527112722751676),(1774,9372008965414309183681),(1775,9076770979996205965462),(1781,9335174021313602404500),(1785,563017027993190445),(1786,140204444410057),(1794,16711950551),(1804,1139528917520195737),(1813,69823350931481),(1815,7379449814194140029060),(1819,40133852315665),(1828,869299194304897169),(1831,9076798003793396162695),(1843,8523368653936427344008),(1847,6510272544),(1858,1148539965200146604),(1859,7674714813513627435144),(1868,1013432526336352460),(1886,9335092958719869878472),(1888,69827377405981),(1889,68727664451629),(1891,53332622778385),(1894,69824827367446),(1895,463918596079820822),(1897,68723839320093),(1898,4686036001855420047430),(1911,69827377741871),(1914,1148554809278390456),(1920,9408974511706863960236),(1924,6510272537),(1925,140204444393673),(1926,1031444175731146949),(1927,105561639804953),(1930,9298194966416557285481),(1933,69826371051545),(1934,126457259958377),(1938,1013431976445812881),(1946,15101280465),(1950,8322211925),(1957,6107619353),(1958,55531176370249),(1959,1139536614034833596),(1960,2576175541549510741342758357319752),(1964,16711614566),(1966,68725181423645),(1970,139103322218702),(1978,1148538315932745878),(1980,563017029335531597),(1985,53331213131793),(1990,123709689569425),(1992,977398225181523992),(2010,139103590645924),(2016,1139536614907257008),(2022,67103352950413652806238343),(2023,572004986935435337),(2024,391835709717291015),(2025,47833118089236),(2033,990909029500002437),(2034,69824827506713),(2037,1108016365720846471),(2051,69823350833177),(2052,391853304118059033),(2059,53332153114649),(2069,69827377856572),(2073,4058752127208505663561),(2079,454896551270432809),(2082,68723436593188),(2086,572013783632502857),(2092,3837283095438514528281),(2103,131404123218092),(2119,123709890871453),(2120,563017030409134125),(2121,139101174472756),(2127,8389353532),(2129,136905708019764),(2133,136902151184436),(2147,136903761068104),(2153,1139536613296578748),(2161,136904298897592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755816 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2242a3860518c1 0x3364281852d19b6 0x1c0168013122e 0x5400085a1004a) (w 0x5f40144013808a 0x1d4c00080170026 0x400986f311a6 0x1142b682ab002e)) (q (w 0x114005876d0027 0x12ac22188cc804b 0x11ac003800d005a 0x168400a80251312) (w 0x2c00986bb0002 0x20c401b4007808a 0x14a431583091bba 0x1c2d0820b1a66))) (q (q (w 0x5c02280150002 0x470c8232800f 0x4e022801511aa 0x96003803f0089) (w 0x39446988cb0026 0x4e00b83fb0002 0xd9c10f8c7d129d 0xd0c3b7801707f6)) (q (w 0x364c76388cf04c2 0x4c3a9800b0c2e 0x2314022801511aa 0x2945584029800e) (w 0x14c0c08a130256 0x1b7c4288cb50052 0x343c76381fd024e 0x476086171106)))) (q (q (q (w 0x1dbc00388c5002e 0x11400a88d50026 0xa404d88ca8053 0x220a014c0170002) (w 0x947ae88cb02fa 0xb600b8001118e 0x4c01685970051 0x215c07b40298002)) (q (w 0x3704510873f1bbe 0x3922018c5970a82 0x4ac4668c010726 0xf8442880311426) (w 0x185c76385971106 0x18f40128ec11956 0xa400580170002 0x2314022801511aa))) (q (q (w 0xb2012c013000e 0x5c105801318ca 0x200c01288cb0002 0x1e022800b000e) (w 0x962009c04504a6 0x8a40894017800e 0xccc38d8317085a 0x56410e903f105a)) (q (w 0x230a012c00b0002 0x1944674017802e 0x2c01380d911aa 0x233400388c90ede) (w 0x23340e983bd046e 0x5c46588c30fbe 0x2c3a1800104b6 0x270a00bc013008a))))) (q (q (q (q (w 0x3b0c02d40278df6 0xa63a9800b000a 0x206427081e10a1d 0x41143f489e702de) (w 0xa40e9821d016a 0x2c1c0b9860f1b26 0x232400580011196 0x4c3a9878b000e)) (q (w 0x22ac38d8fce8053 0x19c41e87e50dca 0xfb46878eef000a 0x3002002c00b125e) (w 0x23140e98d711676 0xa423e8605000a 0x4c3b7800b0002 0x1600388c9002e))) (q (q (w 0x109c38d88ab0109 0x40cc4958245059e 0x232c46480130016 0x1c0b588cf03a6) (w 0x23341de800511aa 0x232430880170002 0x3a1a014c0071196 0x32d404789fd014e)) (q (w 0x191428181e110a2 0x2cec0fe86110c82 0x2c4628c010726 0x232400b80130ede) (w 0x4465800511aa 0x332016c029000e 0x10744fe823b014e 0x940938bf70726)))) (q (q (q (w 0x2354464854d1106 0x81c65a802d000a 0x87c029800110a2 0xfec014821d208a) (w 0x4c0058007002e 0x23243088ec7020a 0x4e01680071196 0x4c10585a9004d)) (q (w 0x5c000800511aa 0x160228007105e 0x1aec35f81d30001 0x60058045000a) (w 0x10446a80070212 0x1c4b480450002 0x2b6a000c0450002 0x44fa89d5142a))) (q (q (w 0xc1cb80c4800b 0x192c284856f1836 0x386444181ef03a6 0x234c4e2896709b6) (w 0xe00a88d50002 0xc4738d651109 0x74096866d000a 0x400a88d31c32)) (q (w 0x227427681d68007 0xef409689f513aa 0x444685410b2e 0x2cd400188ca800b) (w 0x2342001c00111a6 0x94c001800781e2 0x42d7889a8007 0xe2a001c00311a2)))))) (q (q (q (q (q (w 0x152478682970002 0x19a460284a1127e 0x232a005c0010e7e 0x2446240138772) (w 0x21f45b68038802f 0xc4698001002a 0x940c98872804b 0x235433e88d30006)) (q (w 0x64c4654025802a 0x234412988d3004a 0x3ed2013ca77004b 0x259a014c00113ea) (w 0x25dc13b82ad09fe 0xb639a86cb1382 0xc600083c119c1 0x214428183030e1d))) (q (q (w 0x232c3078cf70c92 0x230c1ae88c50062 0x241478b6d2156 0xc00086f90d96) (w 0x234c01280271192 0x9e01688d48007 0xb600085190e91 0x944698003004d)) (q (w 0x342e88e4e8007 0x22342768a59097e 0x27540028597138a 0x25400089f5025a) (w 0x8344dd40058002 0x22bc13f81fb050e 0x27d400589dd18ca 0x41a880050012)))) (q (q (q (w 0x170c5dd83dc800b 0x28541a7831b0002 0x4841a5400b966e 0xd4406b4025863a) (w 0x204c56c40278002 0x59c0a080f30b0e 0xce2c8806b03ca 0x328a012c0010049)) (q (w 0x369c60d8a9d04c6 0x416201bc753191e 0x98c07084c5157a 0xe635f8753153a) (w 0x2a01dc00106bd 0x1dbc096801d13aa 0x21a400089f50006 0xfe5d8895a8017))) (q (q (w 0x43b784ef0556 0xaac5df88ca808b 0x11202dc00109de 0x2324001805b0fce) (w 0x78c041405b8002 0x2c27788cb00c7 0x4001866d04de 0x115c12a88ce80cf)) (q (w 0x14c49c84910266 0x108c096818105be 0x1ae000872d0e46 0x18140578f8d0cb1) (w 0x1ac0a085731296 0x299439885330472 0x17bc32a84491656 0x363c25f81ff150a))))) (q (q (q (q (w 0x44b585a9025a 0x115c11e88ce80d7 0x108c46a87510922 0xc745d4895b0eee) (w 0x1d4040800d0a8a 0x14e000800300a6 0x2144766826d11a9 0x14c0c0814103d6)) (q (w 0x2ec40f588510412 0x19c2d4806b1106 0x9bc277812d0d7e 0xc3b7866d10d2) (w 0x2e000805b0016 0x14e00087fb1a11 0x413476a8c951371 0x16e22b8d7308ba))) (q (q (w 0x27d446580270771 0xda033c0010556 0xaac033888303d2 0x232c00580030cda) (w 0x19e0fc88c4806f 0x2c01b806b8012 0x182401c40379196 0x1afc0378c19018e)) (q (w 0xc155866d0002 0x232c01b8009118a 0x2c465806b0016 0x1401f88c2806f) (w 0xc46487e70ede 0x1601b80010556 0x16e02d83a912b5 0x1bb41c989450699)))) (q (q (q (w 0x1b0414b902b04a2 0x19b4467829f0c9e 0x27d43fd8c470006 0x7c4454406b8002) (w 0x413422b805b1daa 0xc2a6866d00d6 0x44fa80271186 0x1fec001863d0042)) (q (w 0x402988c50bde 0x30426588ce80b7 0x9c4618053118a 0x1d600088d513ea) (w 0x1e62b6815b01cd 0xfa02dc05b00e9 0x10c00640758ede 0x94143827f115e))) (q (q (w 0x230c1a8807d93ba 0x44fa800300ea 0x30403c88ce8103 0x231402d808111aa) (w 0x22bc71740798012 0x277401d828704fe 0x56403c88c306a2 0x16c04088d513ea)) (q (w 0x256201dc0010012 0x230c006835113ba 0x1ac1c98bb104e6 0x30436088d52056) (w 0x1acc78e829f046a 0x1400488c50076 0xc3b7866d13ea 0x1600080370016))))))) (q (q (q (q (q (q (w 0x3cc0198cad02e1 0x73c1068c3110a2 0xc03a88c318ca 0x23243f388830556) (w 0x153403088c50d7e 0x1401b800b0002 0xee80488c48067 0x3d2c01c405b80a6)) (q (w 0x1fec001866d0042 0x402988c50bde 0x1cac22b88c08043 0xe04467815b0e4a) (w 0x81401088d500ca 0x1fec2b6805b1186 0xdc0008053118a 0x86019800b000a))) (q (q (w 0x844418321002d 0x2e019800b000a 0x1400586bf002d 0x3f4c64e80f4800b) (w 0x1f200bc2e90017 0x2342010c00113ea 0x115c49d4005800a 0x1428c874e8067)) (q (w 0x29dc00240378002 0xbf422a40539192 0x16e0008961077e 0x7ec1888ad317d1) (w 0x245c02d88970386 0x1dbc33689e304ea 0x169c5fa801b0006 0x9400683fb006e)))) (q (q (q (w 0x1428c88af13ea 0x16c44140038002 0x232c001860f1a96 0x2fd445785a7001a) (w 0x27d428c8037004a 0xe000800500a6 0x9600085ef1825 0x21a42d78a2b0e9d)) (q (w 0xea01bc001000a 0xdc00180530012 0x84544831e8007 0x1446190ab0012) (w 0x400184ef00a6 0x2487188ca8013 0x1400188c32156 0x275443440038002))) (q (q (w 0x21c04840058002 0xeac09b4009801a 0x2844684021912e 0x14e02088d0806f) (w 0xdc02dc00109dd 0xbc26f89f6806f 0x2c0456d8009140e 0x2600089f514b2)) (q (w 0x240a017c60f10cd 0x24469802f0042 0x1044fa80050b86 0x1600080370006) (w 0x1d4c35f84a91ea1 0x231c129882f0a6a 0x23542b680030cda 0xdc0018041000a))))) (q (q (q (q (w 0x427788d110d2 0x2840208bb8800b 0x2352010c003000a 0xc46380410202) (w 0x434c3de88c4805f 0x231c461802f2126 0x40108003000a 0x455085e6800b)) (q (w 0x1dcc17587768043 0x1600288d0805f 0x28a44f1819f09dd 0xde4348001000a) (w 0xc4698d0d1175 0x2bac64d4065800a 0xf5484985190f42 0x23144698f4f14d2))) (q (q (w 0x5640018065118e 0x1960008005006e 0x5144618df5033d 0x2322035c0050902) (w 0xc463806b202e 0x1ce43ff406b806e 0x1d600090ab2146 0x230c28c89e3033d)) (q (w 0xc31e800500ea 0x231446185c70002 0x1940358075118e 0x564002863d0006) (w 0x27540044005806e 0x41a540098002 0x1960008348806f 0xd32035c0010789)))) (q (q (q (w 0x41a740758002 0x1f600087fa80f3 0xd02040c0010231 0x409a40838002) (w 0x21e000831c810b 0x424a044c0010635 0x41ea408f8002 0x256000893c8123)) (q (w 0x22ca04cc001135d 0x4515409b8002 0x28e00089608143 0x26ca052c001159d) (w 0x44f240a78002 0x2c600089f6815f 0x2f32059c0011429 0x453f40b58002))) (q (q (w 0x30600086a8817b 0x2b42062c0010931 0x457e40c78002 0x35e0008b14819b) (w 0x3fa06cc0011645 0x45b040df8002 0x3960008b6681c3 0x14aa073c00116dd)) (q (w 0x450240f58002 0x3f6000824c81ef 0xa5207fc001138d 0x45ce41018002) (w 0x42600087e6820b 0x2e9a085c00116fd 0x44de410d8002 0x44e00083d2821f)))))) (q (q (q (q (q (w 0xf2208bc001137d 0x451741198002 0x4760008c048237 0x25aa08fc0011669) (w 0x41dd41218002 0x49e0008a288247 0x4b2092c0010249 0x424d412b8002)) (q (w 0x4ce00083c6825b 0x264209ac0010e8d 0x40f641378002 0x4f600085188273) (w 0x7209fc00113e9 0x44ea401d8002 0x51e0008350828b 0x3ea007c001001d))) (q (q (w 0x423940fb8002 0x53600082308297 0x21320a7c0010455 0x444d41538002) (w 0x57600085c282af 0x25020b0c0010da1 0x409441638002 0x59e00087628253)) (q (w 0x6120b4c0010c41 0x42e9416b8002 0x5be000845482db 0xaca0b8c0010435) (w 0x409741738002 0x6000819a825f 0x21c0408113052d 0xd8428e803105b6)))) (q (q (q (w 0x1cd409140879f82 0x48e0938b5c8227 0x10cc815909f0341 0x2c45cb412798d6) (w 0x3af436f86ed0f22 0x2c600186cb02c6 0x2eb41cc83a905c9 0x95a0b1c95b125e)) (q (w 0x1a8c7f581630582 0xe3a0bacbad0dbe 0x4bc0d7800d01de 0x11dc14b80a30112) (w 0x4743348b83038a 0x1d446ec40a38e7e 0x18143138793097e 0x98c0c740ef9eca))) (q (q (w 0x3d9428b8138823b 0xa609f80290646 0x863a98cbd0041 0xd847e080a720dd) (w 0x4f45a740318062 0x4f407f802c814f 0x9fa016c13f0006 0x277402f81fb05c2)) (q (w 0x29c01640ff828e 0xfe01f88d2805b 0x26434800902ba 0x204069899310a1) (w 0x24434851d02a2 0x232a040c0051196 0x20401f8005010e 0x14e4007408190d2))))) (q (q (q (q (w 0x3de455e809f031e 0x24bc6f986e1024e 0xe745f38753175a 0x19b40ce80df11a6) (w 0x20446286bf0f16 0x38144688003118e 0x3e00480051196 0x8243a580ef1e49)) (q (w 0x361420288510726 0x21a42ce83eb03aa 0x220c00480051196 0x3e007803f001e) (w 0xfac0ba80b111a5 0x3c46781110cd2 0x234a004c0090102 0x231c09f80290042))) (q (q (w 0x3e00288cb0006 0x220c3d081cb1189 0xc46380df0062 0x860ac80051196) (w 0x76c6f98c9d01a9 0xe2018c75307d6 0xc446940398966 0x564007836b0042)) (q (w 0x232c70283fb0012 0x2600188c7000a 0x7c294852f012d 0x2a8c33480b301fe) (w 0xa1c13f87530086 0xa40a389dd11a6 0x16c0ac88c3027e 0x3e00288cb0012)))) (q (q (q (w 0x234c06f8b550711 0x16c0ac8003118e 0x7e00288cb1186 0x14a428983091bb9) (w 0x2144034822c8043 0x84102820d0f42 0x231c0ac88c3036e 0x3c00f805b0006)) (q (w 0x14465878b0012 0x1ecc12480f48043 0x20e401740298fae 0x41c07c8028805f) (w 0x128484780a28053 0xa407a88cf0486 0x81411680f3020e 0xbc3eb876f1186))) (q (q (w 0x1afc0378c190072 0x7c3a98021118a 0x2402d800f0f16 0x144658e0511a2) (w 0xa63368003118e 0x306401487a10239 0x84462806f0d7e 0x564007801f0ea6)) (q (w 0x3814468800900b6 0x232c00188c70cda 0x4cc0324009800a 0x21a40ad8212801f) (w 0x23244b488d10246 0x232c00188c70012 0x16ec4614009800a 0x346c0738869218e)))))))) (q (q (q (q (q (q (q (w 0x23447028123005a 0x232c00488d50082 0xa5a001c0050006 0xd448040058112) (w 0x8145a980228013 0x232c4698481033a 0x34428d80c8803f 0x8e1f688228043)) (q (w 0xa6042814d006d 0xb61f5855f01a9 0x11845c9402f9902 0x30dc3d9825d102e) (w 0x295433284e90cf6 0x207401186e5085e 0xb4312861d107a 0x31048038c1f1876))) (q (q (w 0xfec02d40238ade 0xc140a7827c805b 0x27740b34031828e 0x53403c4035811e) (w 0xe60878117001a 0x4e009867d0059 0x232a007c07d001d 0x339c2ab40138026)) (q (w 0xac234800c805b 0x3f8c3c38095021a 0x12fa015c5ad0092 0x14063403f861a) (w 0x2342002c22502da 0xc46640438176 0x196057823e8093 0x234203cc56d142d)))) (q (q (q (w 0x1cc466e408184a6 0x1f4007814d010b 0x21e0018147004e 0x166429480e31b61) (w 0x402044c003017e 0x2243bf862b1eca 0x4f43a74089832a 0xf6356803c812b)) (q (w 0x21a204bc145046d 0x27e46988c9023e 0x27c46481090089 0x40d740458026) (w 0x4dc09281ff0262 0x16740a285f50122 0x12fc0d5800c8003 0x5142f8812901f6))) (q (q (w 0x1b62006c59d01d2 0xd14441409181d2 0x21a40098001001a 0x8242f880908003) (w 0x75420288510726 0x220c2ce83eb1b0a 0x443480130a3e 0x1042000c8d31192)) (q (w 0x7fc0b48fcd01c2 0x220c2ce8145024a 0xfac769892f0c0a 0x26e2006c0010026) (w 0x13ac30e8163007a 0x28ec5d6892f1896 0x1d4c8488c9507d6 0x344b440918092))))) (q (q (q (q (w 0x3602280130c7a 0xb0423882570d55 0x1b0c2c589b9119e 0x178c54e8c07097e) (w 0x14bc0678fcd0cb2 0x13ac30e8851024a 0x1d5c44186df0c0a 0x36147698bad125e)) (q (w 0x1243a9909107d6 0x3400080130b3a 0x114009863d12d2 0x1c434400190d2) (w 0x17a000c0011192 0x15740b340078a52 0x304677400d80d6 0x16a022c0030a82))) (q (q (w 0xb9c80340018002 0x27e0ca88d280bf 0xba02fc01300be 0x233a011c1db0046) (w 0x1c7c36086630cde 0x17d407b814b020a 0x2ae446281531106 0xe4c4698465118e)) (q (w 0xc02480131c56 0x231a017c00100be 0xe4c46984650046 0x12400080131c56) (w 0x2245f64023805e 0x4c01186bb11a6 0x242011c0030092 0x8e011800103b6)))) (q (q (q (w 0x230c78a89dd00e5 0x23142cc85290112 0x23c232402f8006 0x4c46388c311a6) (w 0x38dc20985da80bf 0x3194106800d10a2 0x2774009876f0f16 0x17c46188c70006)) (q (w 0x19346698a6680bf 0x50454085650846 0x73c64d816501e6 0x1bc2a0859118ca) (w 0x184462805f118e 0x12401180010026 0x2244ee88e480bf 0x83409d4073813e))) (q (q (w 0x32dc08c87a1039e 0x230c0a3815911a6 0x1cda039c073118a 0x23c3d085f1100a) (w 0x18f42cc88d3003e 0x17c461801302b2 0x197200fc0010046 0x8142fa875f1d32)) (q (w 0x234c441808f0be2 0x231461b850315ce 0x4c03988c3003e 0x402f80490046) (w 0x1ce01188c2803f 0x318c61b80dd165d 0x2dc36f85da8113 0x4009806d000e)))))) (q (q (q (q (q (w 0x1e02f8073003e 0x51c00380e51189 0x17c0398049003e 0x462cc8010800f) (w 0x2a7465a8c510bb5 0x444418653016e 0x222008c0130a52 0x1c00888c50852)) (q (w 0x17c00f8c6d00e6 0x12400080130c7a 0x40c3a9802c800f 0x184461806d005e) (w 0x1ae435d88c50172 0x40098023000e 0x381446888c90092 0x94a000c8c90026))) (q (q (w 0x16c000856d1732 0x349c294802a800f 0x9ac6ab8951025a 0xc09585a9028a) (w 0x238c2b6801302be 0x4a008c879003a 0x44480800102f6 0x2008c0070002)) (q (w 0x3b4469401f9e1e 0x3c6a011c56d0c7a 0x34000876f0826 0xc3c5801f13ba) (w 0x3d2c61280a8801b 0x117456380010c46 0x1243a98665007a 0x3bbc06d401f8002)))) (q (q (q (w 0x188c78d8b45184a 0x1c5c563402d8002 0x400f8fe5005a 0x34011401f8092) (w 0x234400880010026 0x4605d8000801b 0x4bc03a82b5047d 0x12435d801e8047)) (q (w 0x1f401181b4803f 0x7c00340238006 0x1e468800d0022 0x17bc05e87310045) (w 0xc10281331ae2 0xc0328036801b 0x1c07580128023 0x231c76788c4803f))) (q (q (w 0x29c09e81491eb2 0x1c00f80950b4e 0x2d3a00fc0130002 0x8e00980070142) (w 0x1c2d3815710d1 0xe7c462402d8026 0x4024802d0046 0x17b404187848047)) (q (w 0x1c7c391815f1bd6 0x1c0008b4f0186 0x7c000803b0026 0x1e4000402d8046) (w 0x1646cc402f805a 0x12e403d84d3096a 0xbc3b780378c6a 0x15b43c585b10a52))))) (q (q (q (q (w 0x4c003801b0002 0xd8a017c003005a 0x231c46288cf1572 0x6c000802d005e) (w 0xc011801f000e 0xbe0038115005b 0xc7c0378291150d 0x4c0038001005e)) (q (w 0x7e0168023003e 0x1e2c2d88529006d 0x4e00180130036 0x231c467815b1d9d) (w 0x7c45c8013063e 0x42b68023005a 0x1e1a000c0070036 0x14a4090811b007e))) (q (q (w 0x21e2003c0030b4a 0x8ba009c8e3003a 0x249a00fc1450126 0xaac00088c9070a) (w 0x8e46980430002 0x51408581290109 0x3cf4155402d8006 0xbe00080230012)) (q (w 0x1e5c25f80fd14b9 0x5cc0b886d702c2 0x1a2c33583fb0e7a 0xbc0008003124e) (w 0x234c01180090946 0x415540238002 0x36201bc8d1005f 0x1e1c25781a908d2)))) (q (q (q (w 0xdd425f85150056 0x16b42fb801f0126 0x25e200fc07d028a 0x40f18d29182e) (w 0x232c00f88c51a4a 0x240118665046e 0x124356803700e2 0xae0008869028a)) (q (w 0x34943ec8be3076d 0x5543f087e908ae 0x2f5c2058c9d118a 0x9c446581d5000e) (w 0x21a401588831762 0x24011876f0cca 0xdc02486ad00e2 0xdd426740078002))) (q (q (w 0x27446285a51352 0x42f7807d11aa 0x2a015cb0b1196 0x2c5c20384e902aa) (w 0xac4418bb103ce 0x1ab40388009000e 0x124011876f0cca 0x1e4688001006e)) (q (w 0x39ba005c00111a9 0x26740498189039e 0x5142a680990902 0x12fc2948e668047) (w 0x8c465811b0242 0x233c434899d0126 0xbc2a680070902 0x12011c00b0082))))))) (q (q (q (q (q (q (w 0x18440fb8851011a 0x220c04b88cb028a 0x1c4678869118a 0x8c0058041005e) (w 0x1ba41888708800b 0x1dec42885030d82 0xeac0f78f830c96 0x3cd415d82a28057)) (q (w 0x232c2d48121005a 0x51404c80b50056 0x6744678869118a 0x32c4698023000a) (w 0x153400383fb005e 0x1222002c00b0082 0x10406581590032 0x2c0178007119e))) (q (q (w 0x12d41ec4019800a 0x173c79a8d110bde 0x5437480671196 0x10403e873b0196) (w 0x1401788830006 0x640058007119e 0x3cd459084b08047 0xb9c00186e90b9e)) (q (w 0x8c0158b171196 0x644678081118a 0x54002802f0196 0x2344003800b0082) (w 0x4f44f1800a800b 0x39ba002c005000f 0x1446b801f00ae 0x40048005009a)))) (q (q (q (w 0x1fc0b689348033 0x7e0b5803902ce 0x27740a3801d10da 0x27740a3801e8047) (w 0x647848022803f 0x2400580151192 0x7c47940198002 0x2c002801911c6)) (q (w 0x230a00cc0010012 0x30a44644023800a 0x1704043801d002a 0x2c00a8023003a) (w 0x66200ec4810c7a 0x4cc013872b029e 0x25d2007c147001e 0x3dd462680210156))) (q (q (w 0xc4027804b008e 0xe42338077052e 0x19ac09a89dd028e 0x1cf400288e3050a) (w 0x8600185410016 0x15f403b824f00a1 0x322c2b181170af6 0x149c3828d271a56)) (q (w 0x3a1439589750052 0x29403586f1090e 0x4d400782110042 0xe14142873d0cd6) (w 0x33400981590a82 0x1447181470016 0x35c01a400f8006 0x53c0b780388043))))) (q (q (q (q (w 0x247c780829300d6 0x3c48580210066 0x4c471814713ba 0x18f40058005003a) (w 0x2400c80030902 0x22c519400f8002 0x18a432684bf021a 0x169405683f90c5e)) (q (w 0x4e00288dd11ae 0x3c009801f1189 0x2c00a88c90196 0x233a009c0010012) (w 0x21fc02d8049013a 0x1400a88c91196 0x8c46980010016 0x5446480cb0026))) (q (q (w 0x400780090016 0x1534029400591a2 0x16003800b000a 0x21bc474809b1329) (w 0xaaa003c0010012 0x232c468805b1616 0x25bc68d400f8002 0x3e005800f0e86)) (q (w 0x48408d8d11097d 0x2314095881f0006 0x2c007863d12f6 0xdac3988010801f) (w 0x35c403e8025061e 0x21a2008c0050b4a 0x312003c007001e 0x1c00180051e12)))) (q (q (q (w 0xc062400f9196 0x5c58b4013800a 0x3f4446988431106 0xfe40e780610196) (w 0x1478581590022 0x2c0038f0b11a2 0x8344614011801e 0x56c0b2806910a2)) (q (w 0x1405c83f9039e 0x3c00580070022 0x234a003c8c7118a 0x232c01780cb00c6) (w 0x2342007c007000a 0x2c00788690ff2 0x1bc54380c4801f 0x232c0028003000e))) (q (q (w 0x16c007815906a6 0x232c0fc8012801f 0x3e4638007001e 0x3e4414080550285) (w 0x46001802f1192 0x4004811310dd 0x2ec460688508013 0x9b479a86eb03fe)) (q (w 0x1406581210b52 0x2342008c01110d2 0x2400888690226 0x2602d800f0016) (w 0x4600280150b75 0x1644316873d0089 0x4c14588d08027 0x1bc0ac84810022)))))) (q (q (q (w 0x2400388c7000a 0x220a008c00f0016 0x1bc461800d0632 0x120400988c9000a) (w 0x1c00588c702b2 0x1e0088009001e 0x1c415540098a9a 0x1c000891d0d76)) (q (w 0x44938003000a 0x232a004c00900a6 0x15b40788869018a 0xe0048003000a) (w 0x220c1018d8510a1 0x284462806f08f2 0x21ec1f085431dea 0x166c316801b1bea))) (q (q (w 0x2c0018005000e 0x174001c8c30012 0xc46440059186 0x1c7a688c48007) (w 0x145fe8008800f 0x124003800111aa 0x2c00480e70006 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h46 h58 h59 h64 h91 h116 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2755816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R u1 Z3 1),(R u1 Z3 1)⟩,Z817,(R (R Z1627 u28 28) u160 160),Z2379⟩,⟨⟨Z178,Z3944,Z178,Z178⟩,(R Z1038 u116 116),Z1818,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z471,Z4121,Z471,Z471⟩,(R u120 Z1217 120),Z2009,(R u120 Z2889 120)⟩,⟨Z613,(R u85 Z1475 85),Z2213,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,(R Z1658 u128 128),(R u15 Z2400 15)⟩,⟨⟨(R Z272 u5 5),Z4025,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1081 21),Z1855,(R Z2641 u116 116)⟩,⟨⟨Z495,Z4152,Z495,Z495⟩,(R (R Z1282 u81 81) u91 91),Z2050,(R u121 Z2936 121)⟩,⟨Z683,Z1511,Z2258,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z934 u81 81),Z1753,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z369,Z4049,Z369,Z369⟩,Z1129,Z1905,Z2753⟩,⟨Z512,Z1326,(R u121 Z2093 121),(R Z3050 u91 91)⟩,⟨(R u15 Z734 15),Z1533,Z2274,Z3415⟩⟩,⟨⟨⟨Z153,Z3917,Z153,Z153⟩,Z1001,(R Z1787 u33 33),(R Z2487 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4072,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1168 85),(R u37 Z1961 37),Z2823⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1439,Z2161,(R u121 Z3132 121)⟩,⟨(R u15 Z786 15),Z1553,Z2358,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,Z821,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2385⟩,⟨⟨Z182,Z3950,Z182,Z182⟩,(R u21 Z1044 21),Z1824,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z475,Z4126,Z475,Z475⟩,Z1222,Z2022,(R u120 (R Z2908 u116 116) 120)⟩,⟨Z617,(R u85 Z1484 85),Z2219,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z908 u17 17),Z1726,Z2411⟩,⟨⟨Z288,Z4032,Z288,Z288⟩,(R Z1102 u150 150),(R Z1867 u116 116),(R Z2645 u116 116)⟩,⟨⟨Z499,Z4167,Z499,Z499⟩,Z1305,(R u120 Z2054 120),(R u121 Z2940 121)⟩,⟨Z713,Z1515,Z2262,Z3319⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3872,(R u65 Z127 65),(R u65 Z127 65)⟩,Z946,Z1758,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z377 u136 136),(R (R Z4055 u27 27) u91 91),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1133 21),(R u37 Z1912 37),(R (R Z2777 u53 53) u56 56)⟩,⟨(R u15 Z519 15),(R Z1337 u122 122),(R u121 Z2106 121),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨(R u15 Z743 15),Z1539,(R u37 Z2290 37),Z3447⟩⟩,⟨⟨⟨Z158,(R (R Z3924 u27 27) u91 91),Z158,Z158⟩,(R (R Z1015 u28 28) u148 148),Z1798,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1187,(R u37 Z1971 37),(R u120 Z2837 120)⟩,⟨Z597,(R Z1444 u91 91),(R Z2168 u122 122),(R u121 Z3144 121)⟩,⟨Z790,Z1562,Z2365,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z825 u79 79),Z1638,(R u15 Z2389 15)⟩,⟨⟨Z186,Z3954,Z186,Z186⟩,(R u85 Z1060 85),(R (R Z1842 u44 44) u164 164),Z2610⟩,⟨⟨Z480,Z4133,Z480,Z480⟩,(R u120 Z1227 120),(R Z2035 u56 56),(R u57 Z2923 57)⟩,⟨Z650,(R u85 Z1493 85),Z2250,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,Z923,Z1732,Z2420⟩,⟨⟨(R Z298 u69 69),Z4038,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1873 37),Z2651⟩,⟨Z503,(R (R Z1313 u58 58) u154 154),Z2059,(R u121 Z2944 121)⟩,⟨Z721,Z1519,Z2266,Z3325⟩⟩,⟨⟨⟨Z139,(R (R Z3902 u27 27) u91 91),Z139,Z139⟩,Z969,Z1765,Z2472⟩,⟨⟨Z402,(R (R Z4062 u27 27) u91 91),Z402,Z402⟩,(R u21 Z1144 21),(R u101 Z1936 101),(R u120 Z2793 120)⟩,⟨Z542,Z1431,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3105⟩,⟨(R u15 Z778 15),Z1543,(R u101 Z2304 101),Z3491⟩⟩,⟨⟨⟨Z163,Z3930,Z163,Z163⟩,Z1020,Z1808,Z2551⟩,⟨⟨Z455,Z4107,Z455,Z455⟩,Z1194,(R u101 Z1985 101),(R u120 Z2841 120)⟩,⟨Z601,(R u21 Z1452 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3167⟩,⟨Z794,(R Z1575 u27 27),Z2369,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,Z896,(R Z1654 u128 128),Z2394⟩,⟨⟨Z190,Z4017,Z190,Z190⟩,Z1076,Z1846,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z488,Z4141,Z488,Z488⟩,(R (R Z1256 u17 17) u27 27),Z2046,(R u57 Z2927 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1504,Z2254,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z927,Z1749,(R Z2432 u79 79)⟩,⟨⟨Z332,Z4042,Z332,Z332⟩,(R u85 Z1110 85),(R u101 Z1889 101),Z2661⟩,⟨Z507,Z1317,(R u57 Z2074 57),(R u121 Z3028 121)⟩,⟨(R u15 Z727 15),Z1527,Z2270,Z3353⟩⟩,⟨⟨⟨Z149,Z3909,Z149,Z149⟩,(R (R Z988 u81 81) u91 91),Z1774,Z2483⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z2797⟩,⟨Z565,Z1435,Z2152,(R u57 Z3117 57)⟩,⟨(R u15 Z782 15),Z1547,(R u101 Z2317 101),Z3500⟩⟩,⟨⟨⟨Z174,Z3937,Z174,Z174⟩,Z1029,(R Z1813 u97 97),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z463,Z4114,Z463,Z463⟩,(R Z1206 u56 56),(R u101 Z1995 101),Z2851⟩,⟨Z607,(R u21 Z1462 21),Z2198,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z803,(R (R Z1605 u79 79) u91 91),Z2373,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3610,(R u1 Z9 1),(R u1 Z9 1)⟩,Z818,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2380⟩,⟨⟨Z179,(R (R Z3945 u27 27) u91 91),Z179,Z179⟩,(R Z1039 u116 116),Z1819,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z472,Z4123,Z472,Z472⟩,(R u120 Z1218 120),Z2011,(R u120 Z2901 120)⟩,⟨Z614,(R u85 Z1478 85),Z2215,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,Z1712,(R u15 Z2401 15)⟩,⟨⟨Z284,Z4026,Z284,Z284⟩,(R u21 Z1082 21),Z1862,(R Z2642 u116 116)⟩,⟨⟨Z496,Z4153,Z496,Z496⟩,Z1288,(R u120 Z2051 120),(R u121 Z2937 121)⟩,⟨(R (R Z695 u46 46) u142 142),Z1512,Z2259,Z3263⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,Z1754,(R (R (R Z2457 u44 44) u46 46) u176 176)⟩,⟨⟨Z370,(R (R Z4050 u27 27) u91 91),Z370,Z370⟩,(R u21 Z1130 21),(R u37 Z1906 37),Z2770⟩,⟨(R u15 Z513 15),Z1328,(R u121 Z2096 121),Z3052⟩,⟨(R u15 Z735 15),Z1536,Z2275,Z3417⟩⟩,⟨⟨⟨Z155,Z3918,Z155,Z155⟩,(R (R Z1011 u28 28) u148 148),(R Z1788 u33 33),Z2488⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R u37 Z1962 37),Z2824⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1440,(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨(R u15 Z787 15),(R u15 Z1556 15),Z2359,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,Z822,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2386 15)⟩,⟨⟨Z183,Z3951,Z183,Z183⟩,(R u21 Z1046 21),Z1825,Z2594⟩,⟨⟨Z477,Z4130,Z477,Z477⟩,(R u120 Z1223 120),Z2026,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u15 Z621 15),(R u85 Z1487 85),Z2220,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,Z920,Z1727,Z2413⟩,⟨⟨Z289,Z4033,Z289,Z289⟩,(R u85 Z1103 85),(R Z1868 u116 116),Z2646⟩,⟨Z500,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2055,(R u121 Z2941 121)⟩,⟨Z714,Z1516,Z2263,Z3321⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z957 u17 17) u27 27),(R Z1760 u97 97),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R Z379 u136 136),(R (R Z4056 u27 27) u91 91),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u21 Z1140 21),(R u101 Z1932 101),(R u120 Z2790 120)⟩,⟨Z521,(R Z1338 u122 122),(R u121 Z2109 121),(R (R Z3101 u122 122) u128 128)⟩,⟨(R (R u15 Z745 15) u143 143),Z1540,(R u37 Z2291 37),Z3471⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,Z1016,Z1799,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1188,(R u37 Z1972 37),(R u120 Z2838 120)⟩,⟨Z598,(R Z1445 u91 91),(R Z2169 u122 122),(R u121 Z3150 121)⟩,⟨Z791,(R u15 Z1563 15),Z2366,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z827 u79 79),Z1644,Z2390⟩,⟨⟨Z187,Z3958,Z187,Z187⟩,(R u85 Z1062 85),(R (R Z1843 u44 44) u164 164),Z2613⟩,⟨⟨Z481,Z4134,Z481,Z481⟩,(R u120 Z1228 120),Z2042,(R u57 Z2924 57)⟩,⟨Z651,Z1500,Z2251,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,Z924,(R Z1734 u33 33),Z2425⟩,⟨⟨(R u15 Z308 15),Z4039,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1107 85),(R u37 Z1875 37),Z2655⟩,⟨Z504,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2064,(R (R u121 Z2945 121) u122 122)⟩,⟨Z722,Z1520,Z2267,Z3327⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,Z972,Z1770,Z2476⟩,⟨⟨Z403,(R (R Z4063 u27 27) u91 91),Z403,Z403⟩,(R u21 Z1145 21),(R u101 Z1937 101),(R u120 Z2794 120)⟩,⟨Z547,Z1432,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u15 Z779 15),Z1544,(R u101 Z2310 101),Z3493⟩⟩,⟨⟨⟨Z164,Z3931,Z164,Z164⟩,Z1023,Z1809,Z2553⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,Z1196,(R u101 Z1986 101),(R u120 Z2842 120)⟩,⟨Z602,(R u21 Z1455 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z795,Z1583,Z2370,Z3551⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3663,(R Z61 u130 130),(R Z61 u130 130)⟩,Z897,(R Z1655 u128 128),(R u15 Z2395 15)⟩,⟨⟨Z191,(R (R Z4018 u27 27) u91 91),Z191,Z191⟩,(R u21 Z1077 21),Z1848,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z489,Z4146,Z489,Z489⟩,(R u121 Z1268 121),(R u120 Z2047 120),(R u57 Z2928 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1506,Z2255,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,Z929,Z1750,(R Z2434 u79 79)⟩,⟨⟨Z333,Z4043,Z333,Z333⟩,(R u85 Z1111 85),(R u101 Z1891 101),Z2662⟩,⟨Z508,Z1319,(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨(R u15 Z729 15),Z1529,Z2271,Z3375⟩⟩,⟨⟨⟨Z150,Z3910,Z150,Z150⟩,Z989,Z1775,(R Z2484 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4069,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1159 85),Z1958,Z2799⟩,⟨Z566,Z1436,Z2154,(R u57 Z3118 57)⟩,⟨(R u15 Z783 15),Z1548,(R u101 Z2322 101),Z3501⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,Z1032,(R Z1814 u97 97),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z466,Z4115,Z466,Z466⟩,Z1213,(R u101 Z1996 101),Z2852⟩,⟨Z609,(R u21 Z1464 21),Z2201,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z814,Z1606,Z2374,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3613,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z819,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2382⟩,⟨⟨Z180,Z3946,Z180,Z180⟩,(R Z1040 u116 116),Z1821,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z473,Z4124,Z473,Z473⟩,Z1219,Z2016,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z615,(R u85 Z1481 85),Z2217,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z904 u17 17),Z1723,(R u15 Z2402 15)⟩,⟨⟨Z285,Z4027,Z285,Z285⟩,(R u21 Z1083 21),(R Z1865 u116 116),(R Z2643 u116 116)⟩,⟨⟨Z497,Z4165,Z497,Z497⟩,Z1294,Z2052,(R u121 Z2938 121)⟩,⟨Z700,Z1513,Z2260,Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,Z942,Z1755,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R Z375 u136 136),(R (R Z4053 u27 27) u91 91),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1131 21),(R u37 Z1908 37),Z2771⟩,⟨Z516,Z1331,(R u121 Z2100 121),Z3088⟩,⟨(R u15 Z736 15),Z1537,Z2276,Z3418⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,(R (R Z1013 u28 28) u148 148),Z1796,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u37 Z1969 37),(R (R Z2829 u53 53) u56 56)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1441 u91 91),(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨Z788,Z1557,Z2361,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3639,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z823,Z1633,Z2387⟩,⟨⟨Z184,Z3952,Z184,Z184⟩,(R u21 Z1050 21),Z1831,Z2600⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,(R u120 Z1224 120),Z2029,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R u15 Z622 15),(R u85 Z1488 85),Z2221,Z3231⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,Z1728,Z2414⟩,⟨⟨Z293,(R (R Z4034 u27 27) u91 91),Z293,Z293⟩,(R u85 Z1104 85),(R Z1869 u116 116),Z2649⟩,⟨Z501,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2056 120),(R u121 Z2942 121)⟩,⟨Z719,Z1517,Z2264,Z3322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z962 u17 17) u27 27),(R Z1761 u97 97),Z2465⟩,⟨⟨Z400,(R (R Z4057 u27 27) u91 91),Z400,Z400⟩,(R u21 Z1141 21),(R u101 Z1933 101),(R u120 Z2791 120)⟩,⟨(R u15 Z525 15),(R Z1339 u122 122),Z2117,(R (R Z3102 u116 116) u122 122)⟩,⟨(R (R u15 Z748 15) u143 143),Z1541,(R u37 Z2296 37),Z3488⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,Z1017,Z1800,Z2541⟩,⟨⟨(R u65 Z449 65),Z4105,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1190,(R u37 Z1974 37),(R u120 Z2839 120)⟩,⟨Z599,Z1447,Z2170,(R Z3155 u117 117)⟩,⟨Z792,(R u15 Z1569 15),Z2367,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1646,(R u15 Z2391 15)⟩,⟨⟨Z188,Z3959,Z188,Z188⟩,(R u85 Z1066 85),(R (R Z1844 u44 44) u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z484,Z4139,Z484,Z484⟩,(R u57 Z1242 57),(R u120 Z2043 120),(R u57 Z2925 57)⟩,⟨Z654,Z1501,Z2252,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,Z925,(R Z1735 u33 33),Z2429⟩,⟨⟨(R u15 Z317 15),Z4040,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u85 Z1108 85),(R u37 Z1879 37),Z2656⟩,⟨Z505,Z1315,(R u57 Z2067 57),(R u121 Z3026 121)⟩,⟨Z723,Z1521,Z2268,Z3328⟩⟩,⟨⟨⟨Z146,Z3907,Z146,Z146⟩,Z981,Z1771,Z2479⟩,⟨⟨Z404,(R (R Z4064 u27 27) u91 91),Z404,Z404⟩,(R Z1154 u151 151),(R u101 Z1938 101),(R u120 Z2795 120)⟩,⟨(R (R Z559 u79 79) u91 91),Z1433,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u15 Z780 15),Z1545,(R u101 Z2311 101),Z3495⟩⟩,⟨⟨⟨Z172,Z3932,Z172,Z172⟩,Z1026,Z1810,Z2560⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,Z1199,(R u101 Z1987 101),Z2849⟩,⟨Z603,(R u21 Z1456 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z796,Z1588,Z2371,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,Z898,(R Z1656 u128 128),(R u15 Z2398 15)⟩,⟨⟨Z261,Z4019,Z261,Z261⟩,(R u21 Z1078 21),Z1849,Z2636⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,(R u121 Z1271 121),Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z671,Z1507,Z2256,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z930 u81 81),Z1751,Z2435⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4047,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1112 85),(R u101 Z1895 101),Z2663⟩,⟨Z509,Z1320,(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨(R u15 Z730 15),Z1530,Z2272,Z3385⟩⟩,⟨⟨⟨Z151,Z3911,Z151,Z151⟩,Z990,Z1782,(R Z2485 u128 128)⟩,⟨⟨(R u1 Z414 1),Z4070,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R Z2804 u117 117)⟩,⟨Z567,Z1437,Z2156,(R u57 Z3124 57)⟩,⟨(R u15 Z784 15),Z1550,Z2325,Z3505⟩⟩,⟨⟨⟨Z176,Z3939,Z176,Z176⟩,Z1036,(R Z1815 u97 97),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R u120 Z1215 120),(R u101 Z1997 101),(R Z2858 u117 117)⟩,⟨Z610,(R u21 Z1467 21),Z2203,Z3193⟩,⟨Z815,Z1608,Z2375,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,Z820,(R (R Z1630 u64 64) u160 160),Z2383⟩,⟨⟨Z181,Z3949,Z181,Z181⟩,(R Z1041 u116 116),Z1822,(R Z2592 u122 122)⟩,⟨⟨Z474,Z4125,Z474,Z474⟩,(R u120 Z1221 120),Z2020,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨Z616,(R u85 Z1482 85),Z2218,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z906 u17 17),Z1724,Z2409⟩,⟨⟨Z287,Z4031,Z287,Z287⟩,(R u21 Z1085 21),Z1866,(R Z2644 u116 116)⟩,⟨⟨Z498,Z4166,Z498,Z498⟩,Z1296,(R u120 Z2053 120),(R u121 Z2939 121)⟩,⟨Z709,Z1514,Z2261,Z3318⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,Z943,Z1756,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R Z376 u136 136),(R (R Z4054 u27 27) u91 91),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1132 21),(R u37 Z1911 37),(R (R Z2776 u53 53) u56 56)⟩,⟨(R u15 Z517 15),(R Z1336 u122 122),(R u121 Z2102 121),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨(R u15 Z741 15),Z1538,(R u37 Z2287 37),Z3445⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,(R (R Z1014 u28 28) u148 148),Z1797,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,(R u37 Z1970 37),(R (R Z2830 u53 53) u56 56)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1442 u91 91),(R Z2167 u122 122),(R u121 Z3143 121)⟩,⟨Z789,(R u15 Z1561 15),Z2362,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z824 u79 79),Z1635,Z2388⟩,⟨⟨Z185,Z3953,Z185,Z185⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1839 u44 44) u164 164),Z2606⟩,⟨⟨Z479,Z4132,Z479,Z479⟩,(R u120 Z1226 120),(R Z2034 u56 56),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨(R Z643 u5 5),(R u85 Z1490 85),Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z1729,Z2416⟩,⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R Z1870 u116 116),Z2650⟩,⟨Z502,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2057 120),(R u121 Z2943 121)⟩,⟨Z720,Z1518,Z2265,Z3323⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,Z968,(R Z1763 u97 97),Z2468⟩,⟨⟨Z401,(R (R Z4058 u27 27) u91 91),Z401,Z401⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R u120 Z2792 120)⟩,⟨(R u15 Z530 15),(R Z1340 u122 122),Z2126,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨Z777,Z1542,(R (R Z2299 u46 46) u173 173),Z3489⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,Z1018,Z1801,Z2547⟩,⟨⟨(R u65 Z450 65),Z4106,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1193,(R Z1983 u167 167),(R u120 Z2840 120)⟩,⟨Z600,(R u21 Z1449 21),Z2188,Z3158⟩,⟨Z793,(R u15 Z1573 15),Z2368,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,Z1653,(R u15 Z2392 15)⟩,⟨⟨Z189,Z3960,Z189,Z189⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1845,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,(R u57 Z1245 57),(R u120 Z2045 120),(R u57 Z2926 57)⟩,⟨(R (R Z665 u69 69) u79 79),Z1503,Z2253,Z3257⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,Z926,(R Z1737 u33 33),(R Z2430 u79 79)⟩,⟨⟨(R Z323 u5 5),Z4041,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2657⟩,⟨Z506,Z1316,(R u57 Z2070 57),(R u121 Z3027 121)⟩,⟨(R u15 Z725 15),Z1524,Z2269,Z3351⟩⟩,⟨⟨⟨Z147,Z3908,Z147,Z147⟩,(R (R Z983 u81 81) u91 91),Z1773,(R Z2482 u128 128)⟩,⟨⟨Z405,Z4067,Z405,Z405⟩,(R u85 Z1156 85),(R u101 Z1939 101),Z2796⟩,⟨(R (R Z564 u79 79) u91 91),Z1434,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u15 Z781 15),Z1546,(R u101 Z2313 101),Z3496⟩⟩,⟨⟨⟨Z173,Z3933,Z173,Z173⟩,Z1027,Z1811,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z462,Z4113,Z462,Z462⟩,(R Z1205 u56 56),(R u101 Z1988 101),Z2850⟩,⟨Z606,(R u21 Z1458 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z797,(R (R Z1600 u79 79) u91 91),Z2372,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,(R Z1657 u128 128),Z2399⟩,⟨⟨(R Z270 u5 5),Z4022,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1080 21),Z1851,Z2639⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,(R u121 Z1280 121),(R u120 Z2049 120),(R u121 Z2935 121)⟩,⟨Z677,Z1510,Z2257,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z932 u81 81),Z1752,Z2444⟩,⟨⟨Z359,Z4048,Z359,Z359⟩,Z1128,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2667⟩,⟨Z511,Z1325,(R Z2086 u33 33),(R u121 Z3039 121)⟩,⟨(R u15 Z731 15),Z1532,Z2273,Z3412⟩⟩,⟨⟨⟨Z152,Z3916,Z152,Z152⟩,Z992,Z1785,(R Z2486 u128 128)⟩,⟨⟨(R u1 Z415 1),Z4071,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1167 85),(R u37 Z1960 37),Z2806⟩,⟨Z576,Z1438,Z2158,(R Z3129 u53 53)⟩,⟨(R u15 Z785 15),Z1551,Z2356,Z3506⟩⟩,⟨⟨⟨Z177,Z3943,Z177,Z177⟩,(R Z1037 u116 116),(R Z1817 u97 97),Z2586⟩,⟨⟨Z470,Z4117,Z470,Z470⟩,Z1216,(R u101 Z1998 101),(R u120 Z2888 120)⟩,⟨Z612,(R Z1470 u157 157),Z2205,Z3204⟩,⟨Z816,Z1620,Z2377,Z3604⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
