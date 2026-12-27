import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2690079 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362592303) (lf 1135037413527748780) (lf 57349)) (node (lf 47832447049751) (lf 114912455598217) (lf 8188182622) (lf 47832447049751)) (node (lf 10847144907794660253702) (lf 50583239802948) (lf 3342691) (lf 10847144907794660253702)) (node (lf 3691421747) (lf 123710025162911) (lf 3691421747) (lf 3691421747))) (node (node (lf 1543577607) (lf 35738289045536) (lf 62129789829200) (lf 1543577607)) (node (lf 4093911061) (lf 14027432133) (lf 3326211) (lf 4093911061)) (node (lf 483373) (lf 14430027926) (lf 1638472) (lf 483373)) (node (lf 34088551858198) (lf 1153045214564941984) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 110512261177481) (lf 11953940565911115702276) (lf 811059) (lf 110512261177481)) (node (lf 6509830175) (lf 16040730831) (lf 3162411) (lf 6509830175)) (node (lf 1433647) (lf 6241869909) (lf 117659958689846) (lf 1433647)) (node (lf 136352328237224) (lf 60480052543558) (lf 136352328237224) (lf 136352328237224))) (node (node (lf 3556941843) (lf 12027736550504854511622) (lf 8389615675) (lf 3556941843)) (node (lf 55528894308389) (lf 132506252353743) (lf 3227975) (lf 55528894308389)) (node (lf 35737416605737) (lf 1008927827197329612) (lf 138553766936676) (lf 35737416605737)) (node (lf 68723839311925) (lf 1941613) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 9798992004) (lf 4228309039) (lf 7584211023) (lf 9798992004)) (node (lf 100615985488019) (lf 1044949476249747592) (lf 141304224686305) (lf 100615985488019)) (node (lf 127005875298439) (lf 120960574849172) (lf 3211631) (lf 127005875298439)) (node (lf 3691405331) (lf 1008928926708908190) (lf 3691405331) (lf 3691405331))) (node (node (lf 4765048839) (lf 9445602264933595480224) (lf 141303419347177) (lf 4765048839)) (node (lf 270233571573268492) (lf 14832738445) (lf 3277079) (lf 270233571573268492)) (node (lf 12483674284) (lf 8255168603) (lf 1867876) (lf 12483674284)) (node (lf 12282290327) (lf 194620404039779) (lf 12282290327) (lf 12282290327))) (node (node (lf 927837191354310790) (lf 1026932878649892996) (lf 2040037) (lf 927837191354310790)) (node (lf 6509830161) (lf 62127843434569) (lf 3326251) (lf 6509830161)) (node (lf 4228243495) (lf 6510321749) (lf 125357211287616) (lf 4228243495)) (node (lf 4501284810151336230938) (lf 130857454854342) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 5704425477) (lf 118210990497927) (lf 68727732019293) (lf 5704425477)) (node (lf 10773348923201055662084) (lf 132506252353737) (lf 3244363) (lf 10773348923201055662084)) (node (lf 35737416572945) (lf 6510338135) (lf 35737416572945) (lf 35737416572945)) (node (lf 4094074925) (lf 68727060930637) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 2483200005) (lf 106115691405495) (lf 13503521126143398363182) (lf 2483200005)) (node (lf 118209782145159) (lf 14631420108) (lf 1157563659344281792) (lf 118209782145159)) (node (lf 26940786663433) (lf 52232641372183) (lf 3187075) (lf 26940786663433)) (node (lf 32988906012708) (lf 53332690051105) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 1122313) (lf 55531042054213) (lf 8892402629997261095088) (lf 1122313)) (node (lf 52229017165847) (lf 6376005711) (lf 3227941) (lf 52229017165847)) (node (lf 4094009381) (lf 14832853147) (lf 2064508) (lf 4094009381)) (node (lf 16711606453) (lf 59380406698052) (lf 16711606453) (lf 16711606453))) (node (node (lf 1543675923) (lf 56630151028807) (lf 2072789) (lf 1543675923)) (node (lf 123708011454623) (lf 62128917192781) (lf 3326259) (lf 123708011454623)) (node (lf 7449600047) (lf 68725718556749) (lf 125357748158536) (lf 7449600047)) (node (lf 35738222026805) (lf 132506789404901) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 117110136283269) (lf 1646665) (lf 68727664771132) (lf 117110136283269)) (node (lf 25841275035655) (lf 5839167571) (lf 3178833) (lf 25841275035655)) (node (lf 91880723694654925561987088) (lf 6376087583) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 139101174472891) (lf 13429734148748914294828) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 13221568645) (lf 106115691307167) (lf 131957436039342) (lf 13221568645)) (node (lf 2214813717) (lf 7315529805) (lf 3227907) (lf 2214813717)) (node (lf 26391030824968) (lf 51682885550102) (lf 1376296) (lf 26391030824968)) (node (lf 1499191) (lf 53332622835744) (lf 1499191) (lf 1499191))) (node (node (lf 40134926016521) (lf 46734412128261) (lf 1007715) (lf 40134926016521)) (node (lf 122606352326811) (lf 5302181903) (lf 3211559) (lf 122606352326811)) (node (lf 15906250925) (lf 53332555817045) (lf 126454441230366) (lf 15906250925)) (node (lf 16711688373) (lf 1892455) (lf 16711688373) (lf 16711688373))) (node (node (lf 10134659219) (lf 56630687948871) (lf 1745077) (lf 10134659219)) (node (lf 1351717) (lf 101553901350691461298487312) (lf 3227973) (lf 1351717)) (node (lf 35737416622121) (lf 123709890978005) (lf 123159664394326) (lf 35737416622121)) (node (lf 68723570860085) (lf 132506789404841) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 47830836371475) (lf 43985364631560) (lf 1153060608667254972) (lf 47830836371475)) (node (lf 56627600613383) (lf 5839151123) (lf 3293535) (lf 56627600613383)) (node (lf 132504104607917) (lf 105784551419033653416149022) (lf 132504104607917) (lf 132504104607917)) (node (lf 35738356244535) (lf 139104396091565) (lf 35738356244535) (lf 35738356244535))))) (node (node (node (node (lf 155655) (lf 4362592287) (lf 1957999) (lf 155655)) (node (lf 47832446984199) (lf 1044949476249747652) (lf 8188182590) (lf 47832446984199)) (node (lf 10847144912193109417990) (lf 50583239802900) (lf 3244397) (lf 10847144912193109417990)) (node (lf 3959857203) (lf 123710025097375) (lf 3959857203) (lf 3959857203))) (node (node (lf 4764803079) (lf 35738154827808) (lf 62129789829168) (lf 4764803079)) (node (lf 6241394709) (lf 14832771277) (lf 3350935) (lf 6241394709)) (node (lf 163831125229612) (lf 122060220711062) (lf 1736788) (lf 163831125229612)) (node (lf 30239925518358) (lf 1153045214564843680) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 94567664820356) (lf 117111747322053) (lf 679987) (lf 94567664820356)) (node (lf 53328528793617) (lf 16040845519) (lf 3195179) (lf 53328528793617)) (node (lf 3288719399) (lf 8389369947) (lf 109964048269376) (lf 3288719399)) (node (lf 136352328220840) (lf 60480052543526) (lf 136352328220840) (lf 136352328220840))) (node (node (lf 5704425491) (lf 118211393167559) (lf 1007707) (lf 5704425491)) (node (lf 55528088969221) (lf 123709085556937) (lf 3293511) (lf 55528088969221)) (node (lf 26941055115281) (lf 1826911) (lf 138553901154406) (lf 26941055115281)) (node (lf 4362575917) (lf 68727060930661) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 1409359877) (lf 4228309023) (lf 7584210991) (lf 1409359877)) (node (lf 118209782145171) (lf 1044949476249731208) (lf 141304224686273) (lf 118209782145171)) (node (lf 1035923583082487942) (lf 1761367) (lf 3285391) (lf 1035923583082487942)) (node (lf 11289668611578937106450) (lf 1004422578034032798) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 11208302727) (lf 1613893) (lf 141303419314353) (lf 11208302727)) (node (lf 1302559) (lf 8707854109071898083468) (lf 3326231) (lf 1302559)) (node (lf 3288703013) (lf 6376087579) (lf 1884262) (lf 3288703013)) (node (lf 104465886920854) (lf 59930162520133) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 26940249612297) (lf 1026937276964839556) (lf 2040021) (lf 26940249612297)) (node (lf 6510092321) (lf 53331750412305) (lf 3178801) (lf 6510092321)) (node (lf 3154436111) (lf 68725987057741) (lf 126456722931776) (lf 3154436111)) (node (lf 12685107355) (lf 130857454854310) (lf 12685107355) (lf 12685107355))) (node (node (lf 5704687637) (lf 127007083520135) (lf 68726792364093) (lf 5704687637)) (node (lf 10773348927599370608644) (lf 123709085524113) (lf 3260747) (lf 10773348927599370608644)) (node (lf 62126769446953) (lf 6510338127) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723570810925) (lf 68727060930605) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 4630683653) (lf 106115691405471) (lf 132507192058063) (lf 4630683653)) (node (lf 10404369013426501148690) (lf 1679437) (lf 3162371) (lf 10404369013426501148690)) (node (lf 26391030841380) (lf 51682885648454) (lf 3219847) (lf 26391030841380)) (node (lf 32988906012692) (lf 53332689952801) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 22541129293831) (lf 46734143692805) (lf 9445818464107209818288) (lf 22541129293831)) (node (lf 52231030448159) (lf 7449747535) (lf 3260709) (lf 52231030448159)) (node (lf 3020201997) (lf 14967070875) (lf 92369580261406) (lf 3020201997)) (node (lf 12953510057) (lf 59380406698020) (lf 12953510057) (lf 12953510057))) (node (node (lf 3422724115) (lf 56630687899719) (lf 2072757) (lf 3422724115)) (node (lf 123708011454609) (lf 53331750395921) (lf 3211583) (lf 123708011454609)) (node (lf 4058562945784431820814) (lf 6241820749) (lf 138551887888456) (lf 4058562945784431820814)) (node (lf 4362575931) (lf 128108608659657) (lf 4362575931) (lf 4362575931))) (node (node (lf 98966046916740) (lf 40136939708425) (lf 563017030879117372) (lf 98966046916740)) (node (lf 56628003282983) (lf 6107603027) (lf 3211601) (lf 56628003282983)) (node (lf 91882494582086001678942224) (lf 6376054863) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 139101174472885) (lf 13429788193594314162220) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 10000375941) (lf 1581121) (lf 1974385) (lf 10000375941)) (node (lf 4093911067) (lf 6241755205) (lf 3252619) (lf 4093911067)) (node (lf 11879653513) (lf 14899929286) (lf 1474612) (lf 11879653513)) (node (lf 34638307680279) (lf 53332488618016) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 9740205138888510980100) (lf 55531042021381) (lf 1007699) (lf 9740205138888510980100)) (node (lf 8191210140077751713934) (lf 7449862223) (lf 3227943) (lf 8191210140077751713934)) (node (lf 15906218149) (lf 68725987057755) (lf 131951999451166) (lf 15906218149)) (node (lf 16711590057) (lf 61029808365607) (lf 16711590057) (lf 16711590057))) (node (node (lf 10403094675) (lf 56630687883271) (lf 2039929) (lf 10403094675)) (node (lf 29140078370853) (lf 123709085573321) (lf 3293509) (lf 29140078370853)) (node (lf 26941189333009) (lf 139103322218715) (lf 125358687682646) (lf 26941189333009)) (node (lf 8389107771) (lf 128108608430249) (lf 8389107771) (lf 8389107771))) (node (node (lf 47832446984211) (lf 43985364615176) (lf 8255299647) (lf 47832446984211)) (node (lf 56628540203047) (lf 12470404365078758055954) (lf 3318163) (lf 56628540203047)) (node (lf 106114751733905) (lf 123710025195735) (lf 106114751733905) (lf 106114751733905)) (node (lf 4362592315) (lf 132507057627309) (lf 4362592315) (lf 4362592315))))) (node (node (node (node (lf 141838207991812) (lf 4228341815) (lf 7584211047) (lf 141838207991812)) (node (lf 10256632915856606773254) (lf 936859236700815496) (lf 8188051518) (lf 10256632915856606773254)) (node (lf 127005875314855) (lf 46734747664404) (lf 3309933) (lf 127005875314855)) (node (lf 3557187603) (lf 122610245099679) (lf 3557187603) (lf 3557187603))) (node (node (lf 2617434119) (lf 106115557105825) (lf 62129789599792) (lf 2617434119)) (node (lf 6241624097) (lf 14832738501) (lf 3178761) (lf 6241624097)) (node (lf 1532077) (lf 6376104027) (lf 1753174) (lf 1532077)) (node (lf 34088551759894) (lf 1153045214430625952) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 112159850864772) (lf 125907840344261) (lf 67076786634802) (lf 112159850864772)) (node (lf 53330676293663) (lf 1712209) (lf 3244331) (lf 53330676293663)) (node (lf 4228259887) (lf 53332555767885) (lf 116561118134336) (lf 4228259887)) (node (lf 4228358203) (lf 56631426072614) (lf 4228358203) (lf 4228358203))) (node (node (lf 46732801122323) (lf 127007486189767) (lf 1007675) (lf 46732801122323)) (node (lf 55528894341157) (lf 132505178579145) (lf 3162443) (lf 55528894341157)) (node (lf 35737416605713) (lf 6510338139) (lf 35737416605713) (lf 35737416605713)) (node (lf 68723839311917) (lf 62129722662989) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 2483101701) (lf 4228243487) (lf 7449927759) (lf 2483101701)) (node (lf 100615985488007) (lf 181425459019852) (lf 141304224555201) (lf 100615985488007)) (node (lf 1384489) (lf 52232641470535) (lf 3342703) (lf 1384489)) (node (lf 1482805) (lf 1843297) (lf 1482805) (lf 1482805))) (node (node (lf 13355786375) (lf 46734412161093) (lf 9445818464107210014928) (lf 13355786375)) (node (lf 34636831121435) (lf 1695823) (lf 3277083) (lf 34636831121435)) (node (lf 4094042157) (lf 4501428942933745877018) (lf 1966192) (lf 4094042157)) (node (lf 12953510069) (lf 59930162520101) (lf 12953510069) (lf 12953510069))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 2039989) (lf 7674638247921714299016)) (node (lf 106113677910161) (lf 53331750395977) (lf 3326257) (lf 106113677910161)) (node (lf 7449468967) (lf 6510321741) (lf 138551351017536) (lf 7449468967)) (node (lf 104466222637210) (lf 1071984270166769830) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 46732801122309) (lf 127008023109831) (lf 68727664902236) (lf 46732801122309)) (node (lf 1368103) (lf 132505178546321) (lf 3293515) (lf 1368103)) (node (lf 62125695639569) (lf 6510338079) (lf 62125695639569) (lf 62125695639569)) (node (lf 8389107765) (lf 68726792429645) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 4630814725) (lf 106115691372719) (lf 132507192058031) (lf 4630814725)) (node (lf 120409073901723) (lf 5436448837) (lf 3187075) (lf 120409073901723)) (node (lf 22542538801160) (lf 51682885648406) (lf 1179664) (lf 22542538801160)) (node (lf 29140413874196) (lf 53332622934096) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 40134925950983) (lf 55530236715013) (lf 9445818464106941382832) (lf 40134925950983)) (node (lf 34636696870935) (lf 6375989319) (lf 3309861) (lf 34636696870935)) (node (lf 7315234853) (lf 122060556427418) (lf 105563719991326) (lf 7315234853)) (node (lf 16711688375) (lf 55531914428452) (lf 16711688375) (lf 16711688375))) (node (node (lf 3422740499) (lf 47833655336967) (lf 1876181) (lf 3422740499)) (node (lf 105563922088080) (lf 62128917192777) (lf 3350935) (lf 105563922088080)) (node (lf 16040452263) (lf 8389369941) (lf 123159530176596) (lf 16040452263)) (node (lf 68723839311931) (lf 128108608659625) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1237015) (lf 43985364631620) (lf 563017030879117372) (lf 1237015)) (node (lf 30239321546759) (lf 5704933395) (lf 3227987) (lf 30239321546759)) (node (lf 91882494649641645491191824) (lf 6376054815) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 139101174472877) (lf 139104396091621) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 7231862348606289805445) (lf 35738289143856) (lf 62129856946257) (lf 7231862348606289805445)) (node (lf 6241394715) (lf 7315497029) (lf 3260675) (lf 6241394715)) (node (lf 8560081976655523119240) (lf 122060220711062) (lf 1490998) (lf 8560081976655523119240)) (node (lf 34638307581975) (lf 1153045214564942032) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 110512261111943) (lf 11953868503918762827780) (lf 1007667) (lf 110512261111943)) (node (lf 1318945) (lf 7449731087) (lf 3309863) (lf 1318945)) (node (lf 15906218125) (lf 6510321755) (lf 138549069316126) (lf 15906218125)) (node (lf 16711688361) (lf 56631493189671) (lf 16711688361) (lf 16711688361))) (node (node (lf 10403111059) (lf 12027664488512367419398) (lf 1024123) (lf 10403111059)) (node (lf 55528357437477) (lf 132505178595529) (lf 3342661) (lf 55528357437477)) (node (lf 35737416622097) (lf 123709890928845) (lf 138552827412566) (lf 35737416622097)) (node (lf 35738221977645) (lf 132506789388489) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 30238650327047) (lf 114912455614661) (lf 8255168575) (lf 30238650327047)) (node (lf 56628540137479) (lf 1744981) (lf 3162467) (lf 56628540137479)) (node (lf 132504104607913) (lf 123710025195679) (lf 132504104607913) (lf 132504104607913)) (node (lf 35738356211759) (lf 139104127590605) (lf 35738356211759) (lf 35738356211759))))) (node (node (node (node (lf 1106053) (lf 4228341791) (lf 62129856897103) (lf 1106053)) (node (lf 10256777031044682629126) (lf 1044945627757707400) (lf 7382745150) (lf 10256777031044682629126)) (node (lf 127005875364007) (lf 50583239688212) (lf 3342701) (lf 127005875364007)) (node (lf 3959873587) (lf 122609976598687) (lf 3959873587) (lf 3959873587))) (node (node (lf 4764917767) (lf 12953460897) (lf 132507192107185) (lf 4764917767)) (node (lf 6241624085) (lf 15906480325) (lf 3211543) (lf 6241624085)) (node (lf 1532079) (lf 6376087635) (lf 1835104) (lf 1532079)) (node (lf 12819292311) (lf 6913040483) (lf 12819292311) (lf 12819292311))) (node (node (lf 927837190414786694) (lf 117111478853765) (lf 2072825) (lf 927837190414786694)) (node (lf 4362346513) (lf 53331750412361) (lf 3309867) (lf 4362346513)) (node (lf 7449485359) (lf 68725987057749) (lf 117660629778496) (lf 7449485359)) (node (lf 4094124083) (lf 60480052314150) (lf 4094124083) (lf 4094124083))) (node (node (lf 3556941829) (lf 127008023060679) (lf 2072701) (lf 3556941829)) (node (lf 55528894275589) (lf 132506252353741) (lf 3195211) (lf 55528894275589)) (node (lf 62126769446957) (lf 53332690001999) (lf 62126769446957) (lf 62126769446957)) (node (lf 8389140541) (lf 62129722662957) (lf 8389140541) (lf 8389140541)))) (node (node (node (lf 4630585349) (lf 96111964126363120197550110) (lf 7449927727) (lf 4630585349)) (node (lf 118209782210711) (lf 1794253) (lf 141303419248833) (lf 118209782210711)) (node (lf 26940786663461) (lf 52232641470487) (lf 3252619) (lf 26940786663461)) (node (lf 33538661720085) (lf 53332690051153) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 13355901063) (lf 42336097181701) (lf 9445818464107210014896) (lf 13355901063)) (node (lf 52229017165851) (lf 5436465223) (lf 3178789) (lf 52229017165851)) (node (lf 7315267629) (lf 14967087323) (lf 2031736) (lf 7315267629)) (node (lf 12282405033) (lf 59930162274341) (lf 12282405033) (lf 12282405033))) (node (node (lf 1204243) (lf 47834058006599) (lf 2072805) (lf 1204243)) (node (lf 123705863954577) (lf 62127843418185) (lf 3277107) (lf 123705863954577)) (node (lf 4228243471) (lf 8389402717) (lf 116561655005256) (lf 4228243471)) (node (lf 1548349) (lf 127558852591782) (lf 1548349) (lf 1548349))) (node (node (lf 117110136283283) (lf 127008023044231) (lf 68727664902204) (lf 117110136283283)) (node (lf 30239724216359) (lf 132506252353681) (lf 3342667) (lf 30239724216359)) (node (lf 62126769446929) (lf 6376087639) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389107757) (lf 68726792429613) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 10000343173) (lf 106115691372703) (lf 131957436235982) (lf 10000343173)) (node (lf 102265185853586) (lf 6241787981) (lf 3195139) (lf 102265185853586)) (node (lf 26391030841352) (lf 47834259308566) (lf 1294366) (lf 26391030841352)) (node (lf 32988905898004) (lf 53332622934048) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 40134925950981) (lf 55531042086981) (lf 9445818463007429755056) (lf 40134925950981)) (node (lf 88521357615255) (lf 7449731143) (lf 3326245) (lf 88521357615255)) (node (lf 7315365933) (lf 1810525) (lf 125354929586206) (lf 7315365933)) (node (lf 12953493673) (lf 59380406452260) (lf 12953493673) (lf 12953493673))) (node (node (lf 5570224147) (lf 56629748359175) (lf 1876149) (lf 5570224147)) (node (lf 123156108132496) (lf 101553901283135817486237712) (lf 3178821) (lf 123156108132496)) (node (lf 1450033) (lf 8389369933) (lf 138552693194836) (lf 1450033)) (node (lf 4094124085) (lf 132506789404873) (lf 4094124085) (lf 4094124085))) (node (node (lf 30238650327059) (lf 40136872591368) (lf 68726725247036) (lf 30238650327059)) (node (lf 56628540153895) (lf 6107619411) (lf 3211615) (lf 56628540153895)) (node (lf 132504104607919) (lf 6375989279) (lf 132504104607919) (lf 132504104607919)) (node (lf 1564735) (lf 139104396091597) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1105927) (lf 35738289143840) (lf 62129856946225) (lf 1105927)) (node (lf 6241345557) (lf 7315628109) (lf 3293443) (lf 6241345557)) (node (lf 385069) (lf 14899929238) (lf 1572928) (lf 385069)) (node (lf 34088551858214) (lf 1013431976714698912) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 110512261111941) (lf 11953940561512800755716) (lf 811091) (lf 110512261111941)) (node (lf 4362346527) (lf 4058707078566841466894) (lf 3326247) (lf 4362346527)) (node (lf 8707709976289488437388) (lf 68725718605909) (lf 116560447045686) (lf 8707709976289488437388)) (node (lf 105565331554472) (lf 61029808136231) (lf 105565331554472) (lf 105565331554472))) (node (node (lf 1220629) (lf 12027736546106405347334) (lf 8389615707) (lf 1220629)) (node (lf 29139809902597) (lf 114912858284177) (lf 3211591) (lf 29139809902597)) (node (lf 62126769446959) (lf 139103322218701) (lf 126459138850916) (lf 62126769446959)) (node (lf 4362575925) (lf 132506789159081) (lf 4362575925) (lf 4362575925))) (node (node (lf 47830836371463) (lf 114912455614601) (lf 7449862207) (lf 47830836371463)) (node (lf 10846928735012546469894) (lf 51132995510293) (lf 3228003) (lf 10846928735012546469894)) (node (lf 132504104607889) (lf 123710025162959) (lf 132504104607889) (lf 132504104607889)) (node (lf 4362592311) (lf 1080994217999302828) (lf 4362592311) (lf 4362592311))))))
set_option maxRecDepth 65536 in
private def p2690079 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12122b2c2530625 0x15a6105856788ba 0x12122b5c2f10629 0x11040d1456d8876) (w 0x3bc0cf456f878a 0x131407481230412 0x126424a849b095e 0x120a2b8c0050926)) (q (w 0x16c04b4573880a 0x15d621e81a080b7 0x2042bbc1810341 0x15e617883028103) (w 0x84e10982190251 0xc4a10cc3a70781 0x144c273457b85e2 0x15fe21f83b48afb))) (q (q (w 0x14642c0c1b30a3d 0xc822c2c51d0b07 0x6f4297458784ce 0x12022c4c5190a3e) (w 0x10ec240458b88ba 0x147a2c7c3130b1b 0xc120dbc519036e 0x1174241459185e2)) (q (w 0x16560ff84848b27 0x67a2cbc1810329 0xc220a5c14f0296 0xfd423c414f8486) (w 0x131c27d84ec8b33 0x222cdc123051a 0xaf42c7406f80de 0x128c26442b98572)))) (q (q (q (w 0x11041da42bd8246 0x163e20284868993 0x14c2255c4a30955 0xf8423c459d868e) (w 0x168623184848b3f 0xe722d1c43d0909 0x110c18245a586be 0x131e26381228b4f)) (q (w 0x65a037c07100dd 0x7fc10f407181c2 0x16ae0c081928b53 0x11c22d6c34f08e1) (w 0x117423745af88ba 0x79c1a785ae8b63 0x7fc0cf45b38a62 0x6422dbc1810b6b))) (q (q (w 0xda418945b983da 0x16f621e84708b77 0x16b22dfc4430325 0x7b42d745ad83da) (w 0x14222e1c5310b83 0x1044284c28d0afa 0x171e0ef82228b8b 0x13142e4c50f0931)) (q (w 0x172427445cb800a 0x6422e4c28d000a 0x143c27445cd8302 0x174621c83b28b9f) (w 0x67a2e9c2310601 0x3841da45d58302 0x128625184a08baf 0x128e180843f0761))))) (q (q (q (q (w 0x44a2ecc1e708e1 0x117423645db81c2 0x177e03583028bbb 0x3841db45e18692) (w 0x41608285188bc7 0x100421a81390859 0xfac2374139885a 0x126c24c80048803)) (q (w 0x6542218302885b 0x126e11882768933 0x11b22f2c2bd0a19 0x172c09145e7853a) (w 0x131626281228b97 0xa322f4c4390761 0x10ec23844e989d2 0x77c03845eb8602))) (q (q (w 0x17b61a4839680e3 0x124e24a84930009 0x179224ac3490605 0x12140a8841103f6) (w 0x6040d145ef8902 0x17ce1f1846c8be3 0x11ca2fac5bd0325 0x1ac0c9447388ba)) (q (w 0xe5a2fcc1ed0bef 0x179420845fb8182 0xfac0f5846e8bcb 0xa342be84f68bfb) (w 0x15f621d831289ef 0xc222ffc381073d 0x80c24246018456 0xd54238460386ea)))) (q (q (q (w 0x11041d9460583da 0xd542bc4607832a 0xf02305c06b0c13 0xc0a306c317087e) (w 0x1014240460f86aa 0x184e1bf831a8c23 0xc8230ac37b0635 0x10e423646178116)) (q (w 0x1034207859a8c33 0x187621f83c48c37 0xf0230fc3750ad1 0x10142114621880a) (w 0x189621c83c08c47 0xd7c313c2e30749 0x18ae1c083a28c53 0x18b6170837f0745))) (q (q (w 0xc5a317c3e308dd 0xd542d7461d8c3a 0xb601683ce8c63 0x12319c4050b15) (w 0xe9c1e144a18942 0x18de13582888c6b 0x94c31cc3a70789 0x14540b6852c8c77)) (q (w 0xba41eb828882db 0x7d40f881288c7b 0x7d622e860283e3 0x1362301c26b0c79) (w 0x173e11f828d0b9e 0xae231ec3750acd 0x127c00242b986e6 0x125e24b8004893f)))))) (q (q (q (q (q (w 0x48a002c49d0009 0x130c091449d8982 0x1306267818a8247 0xa320c5c4d10315) (w 0x139c14644c389ca 0x1346275828c899f 0xa32272c4ed0519 0x13d417d428d89de)) (q (w 0x139e27f83a885f7 0xea2275c5010751 0x144424e43a989fa 0x130e28884c2893b) (w 0x125a1d4c5110751 0x144c09144978a26 0x133e28984ce8247 0x12ea258c50f0961))) (q (q (w 0x143c26c44bb8a1e 0x138628784e089b3 0x139a17dc50f05f5 0x142c25944e78a1e) (w 0x1628580048967 0x136a268c50b09a1 0x13ec27144db89f6 0x13b627d84f889c7)) (q (w 0x139224fc4fb093d 0x135425b44e589f6 0x12fe26a84be896f 0x62a266c4d50999) (w 0x384303418b89aa 0x384264819089ab 0x13be12380088993 0x87a040c20b0101)))) (q (q (q (w 0x13e60ef84f58406 0xc6417c82550859 0xb841ce44fb862a 0x13f6070819085c3) (w 0xeca27fc62f087a 0xb5413d45018c32 0x143e2d381928a17 0x682288c3650b41)) (q (w 0xd941cb45138312 0x68219cc3390b4f 0xeac22246078886 0xcf619e85a68c33) (w 0x18822d3c0f70789 0x10f40cf4621874e 0x190607a81a28c7f 0xb461a482d10735))) (q (q (w 0x18ba321c2070909 0x1184238464588ba 0x1772324c1db0c8f 0x51c241464b87c6) (w 0x51c243464d828a 0x18fc326464f828a 0x132a31fc1450286 0x5d60ba849d893a)) (q (w 0xb5c265c4c309e1 0x13c6102819e85af 0xfca328c2670635 0x61c2784653825e) (w 0x8f425084dc89e3 0x5140cf46558026 0xfb411b84a2828b 0x19661eb84308caf))))) (q (q (q (q (w 0xeca1e2c0270789 0x941e2465b874e 0x19761d383b0878b 0x197e14d829f076d) (w 0x141a109c3f90425 0x194e3298661857a 0x7ec331c4650909 0x199e14f83b08ccb)) (q (w 0xf12334c2670791 0x7ec10f466b874e 0x11a41d684448cdb 0x11a62f4846e875b) (w 0x11122f4c46b076d 0x4408a466f874e 0x19ce03a831c8ce3 0xc7233ac08f0355))) (q (q (w 0xa64251467786c6 0x93433b44a3852a 0x1194241467780ea 0x139428283f08cf3) (w 0x10da33ec1370cf7 0x19b2109c2290426 0x58426341d583aa 0x41c1e5466d82b2)) (q (w 0x24419043cb882a 0x19942cd467f84d2 0x1a0617983008ccb 0x8a2341c3a70769) (w 0x84a342c17f019a 0x122c0bf82ed019a 0xdac1b284e4819b 0xdac1b284e88427)))) (q (q (q (w 0x5e40bb81288d0f 0x1a26131829082ef 0xa0a345c2950761 0xa0a00cc2890032) (w 0x24418e468d8496 0x3ec0cf426984d2 0x68a348c1fd0d1f 0x784237469381fa)) (q (w 0x1425480848d2b 0x1a5e06585ec810b 0xb234cc2db0745 0x9441e0402b8056) (w 0x8c4183402d880e 0x124c26b823e8d37 0xae615c82be8d3b 0x10da15fc409049e))) (q (q (w 0xc9c181469f85d2 0x7fc0d04327864a 0x1a8e0f385ae8d43 0xe722c8c06b0b21) (w 0x32c2d446a585d2 0x1aa613283c88d4f 0x1a32355c06b0609 0x1a7c17483f70032)) (q (w 0xc6c017831e8d1b 0x1ab60ef8192805f 0x16aa357c1ed0325 0x60435746b183be) (w 0x1ace20285928d5f 0x100235ac37b0669 0x1174302440183ca 0x99613282888c0b))))))) (q (q (q (q (q (q (w 0xa2a144c0cb043d 0x12242cc46b785d2 0x1ae61b1839e8b33 0x92a27cc0bf09f1) (w 0x92e1418019054e 0x1aee14f83250519 0x1af610282090b35 0x1afe032806d0941)) (q (w 0x1ad22f5c3470bd5 0xb8c14846b586b6 0x11742d646c185b6 0x1b160f584708d87) (w 0x6040c280150109 0x1b1e17f8193032e 0x7ac0c8813508ed 0x68c014831688ef))) (q (q (w 0x2fc10f46c98106 0x8c41da46cb83ce 0x1b3e05f84f48d9b 0x9d2368c3490bf5) (w 0xd8c30846d3853a 0x1b5e0e7859e8dab 0x10da300c05f0c01 0x195a36cc3f705ce)) (q (w 0xdcc15f465786a2 0x1a36244868c857f 0xafa251c2970945 0x16419042bf8592) (w 0x1b7607085968db7 0x66c25084eb0889 0x159c12a825300f6 0x6520cdc313062a)))) (q (q (q (w 0xa9c23c40e781ce 0x1b8621f83028dbf 0xc02371c253062d 0x128434e828d067e) (w 0x1ec0c481a28dcb 0xd442f383008dcf 0x1bae09580ea8dd3 0x10922e8c5d10c5d)) (q (w 0x21a376c143029a 0x21e0d0819f004a 0xecc14e83e70b35 0x99c30a43b5876a) (w 0x15d62ba848287cf 0x1bbe1b783730b35 0x87a378c3d30cd1 0x166a062c203018a))) (q (q (w 0x12920b2c2d702ca 0x127c25a44938926 0x12ec07f44a581d2 0x8242ea40ff898a) (w 0x22c18f46f381f6 0xa9615286de8deb 0x129236fc0e10329 0x460c881930022)) (q (w 0x102424082b10841 0xc140c783b6894b 0x3940c843b78462 0x1be60a384108def) (w 0x1bee1aa806b0be9 0x17222fbc1df0bed 0x5c14246fd845a 0x126237fc2470612))))) (q (q (q (q (w 0x138412f470181c2 0xeec0cf470389d2 0x1c1617885de8777 0x1722383c0f70ba9) (w 0xe6a384c07b0106 0xfac2cd470b8692 0xc5603d831487d7 0x10b41a0835309d1)) (q (w 0x168e2d1819e8e1b 0x1c3e09881370765 0x187201dc4930075 0x1312249c25b0106) (w 0xcfc23644b18962 0x38432d461d88be 0x16de07b85b68e23 0xc12389c49f0979))) (q (q (w 0x60c0c847158462 0xdac20684808e2f 0x8c419f86808e33 0xbdc1b783128d03) (w 0xefc08a471b84a6 0x132e26582d88e3b 0x96e07c825b0c71 0x109238fc1fb0cf1)) (q (w 0x10b2390c2b10812 0x11b207ac4c501ea 0x11ba391c45f064a 0x166c392c46103b2) (w 0x1ca6096859a8e4f 0x1082395c1670439 0xe6a396c425025e 0x48c25c4345868a)))) (q (q (q (w 0x11b414b84208e5f 0xad413a473187d2 0x1cbc08047338562 0x8040fd84c68e5f) (w 0x15ce31285728e6b 0x87a312c2f10dd1 0x10e41e147378146 0x1cee20286110e73)) (q (w 0x124a39ec0a30b55 0x5441e1473f81fa 0x43c0c847418292 0x12a2087c21d0baa) (w 0x15fa002c087000a 0x110c2f044a98462 0x1b4216457f8bee 0x8c01481168e87))) (q (q (w 0xad418b474584be 0x8dc33383008e8f 0xad415b858a8ccf 0xcfc22f84708e93) (w 0x1d361f7846e8e97 0x40a11bc2370601 0x1d3e08a81190286 0x17723a8c0290229)) (q (w 0xa742ee4753875e 0x45c08f81028eab 0x1d5e3a786eb01d6 0x1d5a3acc1ff0905) (w 0x125c24f84b9096a 0x45437581168eb7 0x3c139869c8ebb 0x162c15b859a8ebf)))))) (q (q (q (q (q (w 0x1174312828c8ec3 0x65a3b1c36f06e6 0x1d823b2c1dd01ca 0x1d862c5856702a2) (w 0x1d323b3c4530a61 0x19bc12f474d83ca 0x13a425084e100aa 0x162c22e82b7051a)) (q (w 0xba41414055804e 0x1d9c28d466f87ae 0x1da419f80548ed3 0xc0c14d83130ad6) (w 0xbc418282310476 0xfd41ee843680ab 0x94c0cd875687bb 0x12dc22e85cf04e6))) (q (q (w 0x1c0a0cdc28d097e 0x8cc00780150e3a 0xcfc2c582b70336 0x9c14d84530a62) (w 0x146c2b582f10626 0x66e1788303060a 0x13ac25784bf0ead 0x93c2e443f58752)) (q (w 0x1540cd47038466 0x964079859a80ab 0x1c7608483ce8337 0x19c2386c0690e19) (w 0xd5429846718016 0x544262476b88a6 0x162c2b3864903de 0x6b428e46318c62)))) (q (q (q (w 0x56e0ad84c48edb 0x10b422986310a61 0xc041898013004e 0x154178856b00a2) (w 0x65a02ac76b031a 0x65a318c0db03ba 0x190a3b5c0db025a 0x193c262464388ca)) (q (w 0x118c146464f8ed6 0x1dbe2438485056e 0x464220870f0ebd 0x131406d8195032e) (w 0x190c327876f041a 0x1d7e09781188c9f 0xc0c182829b0c9d 0xc4c01384a1085a))) (q (q (w 0x9c042856b05e2 0x193e2b582f10626 0x15c438182050b41 0x165c07080db0d3a) (w 0xc4c013818100f6 0xc0c182829b0ad6 0x18443a7457185e2 0x4c118875a8ee3)) (q (w 0x15602a851a8eb7 0x13540cb813707e5 0x113c29443f381c2 0x6140ca80e10ee7) (w 0x14b425c87708eeb 0x4b40a185990246 0x14a421e8183039e 0x6540cb8119022a))))) (q (q (q (q (w 0x193c06f823b001e 0x15ac18980270eea 0xbc41818337060a 0x165c06f85708b33) (w 0x166603585990ae3 0x152331c2050cc5 0x1d822ccc5270b32 0x64c298833f03b2)) (q (w 0xc1414d8313030a 0x66a3b0c2f10606 0x131425d874f0682 0x4640c181430ed6) (w 0x37c0078195022a 0xa6c2b58313004e 0x66e1788303060a 0x6140ca80db0ec1))) (q (q (w 0xcb20cdc19b0c9e 0x2d415b84e9067e 0x11742b3858b0dd2 0x19421680850a62) (w 0xc4c013819b00da 0x15c205ac56b05e2 0x166402a80b500d6 0x66e3b6851a816b)) (q (w 0x15c623281c50909 0x2d417885e100a9 0x2d60b1815a80ab 0x2d40a1803b0229) (w 0x1c5a01dc42d098a 0x9cc3ad415b83b2 0x76c23a416384a6 0x60c336459988c2)))) (q (q (q (w 0x8b412a87028c9f 0x1ba601187508cdb 0xc5c01280210229 0x193c10e46e98dd2) (w 0x139439a81df0bee 0x8da318c6310536 0x14c211bc28d0cbe 0x10b4281464f8ee6)) (q (w 0x197c11d818507e6 0x3841818305032a 0xdbc1b9823687e7 0x38437483f30d7e) (w 0x8de02a82f10c9e 0xc0c18283270c61 0xbc4035816b0e42 0xe820b5c23700aa))) (q (q (w 0xd8c293851701a2 0x8de28f837506d2 0xfce06d81e9032d 0x8dc28f848d0a4d) (w 0x5ac1788303066e 0x14c4035805506d2 0x8de30d83c682d7 0x9da0b5c60b02d5)) (q (w 0x1d5a281c255006a 0x182e18b86e304e6 0x1d7411f84db0969 0xc5c010802504f2) (w 0x18c600082b50562 0xd43ae8025062d 0x13942e784b504aa 0x88a32fc0010c62)))))))) (q (q (q (q (q (q (q (w 0x12f430546bf8146 0xc5a305c051096a 0x4c178808502c6 0x197c272860b02c7) (w 0x173c1788013045a 0x18c38645cf8026 0x146a281c5030c17 0x11f4222445388a6)) (q (w 0x144e03d85128e07 0x9ea381c1890e06 0x29c39b470d8016 0x1c5e0c38444814f) (w 0x1302075c13501d5 0x12cc1d48445038e 0x1c8c3a580eb095e 0x4c32785cf0652))) (q (q (w 0x5ac31886e90006 0xfd2001c2f100aa 0x14c18b844504e6 0x5ac178816300a2) (w 0xea422240eb8026 0x1b9411f805309ae 0xbc42e7832901d6 0x4c327816b00aa)) (q (w 0x14404240538006 0x15400180530e8e 0x1d72001c2f10026 0x1d1418b80250042) (w 0xa028c6e90dd6 0xdd417f864f0eaa 0xd54180400380aa 0xe178864f0006)))) (q (q (q (w 0x1c0a029c4a10ec5 0xa3427484a109ce 0xbc41b783730cbe 0x4c001805502d6) (w 0xa742ee85308007 0xe17f87730006 0x1a4305850300a1 0xa3427484b709c2)) (q (w 0xbc4180832502d6 0xc180835300aa 0xe02a837305e2 0x145a028c4610e2d) (w 0x173a042c52701a2 0xdbc1b9845d0c4a 0xbc41aa830106ea 0x14a075c16b00aa))) (q (q (w 0x3dc37384930ce2 0x14c4001805501d6 0xe32786090ee6 0x1862029c1fd098d) (w 0x11743b185dd0316 0x15417883010c92 0x15e4031800302d6 0x5340a4859280ab)) (q (w 0x1561aa805481d7 0xec26280ef0225 0xeac1f780510077 0x10b401d4163885a) (w 0x10e40f784748077 0x58c2cc83b30076 0x18c03487530dd2 0xd5430785d30602))))) (q (q (q (q (w 0xe001805505e2 0x1da201dc60b0609 0x1464001c16b0006 0x18e1ed828280ab) (w 0x9e20b1c1810d91 0x10f40c8416b8042 0x71e0d780548317 0x131a139c3bd0201)) (q (w 0xc5a194c1d103ba 0x1ac28d425584aa 0x956041825486a7 0x11121d4c3df0d3d) (w 0x117c196427384e6 0x93c336803a87b7 0x4a201dc34105e2 0x57c11043418422))) (q (q (w 0x5bc2e341fd83fa 0x1a603484a082df 0xc0dbc1b70a35 0x11f4104827287eb) (w 0x1cea139c1a10346 0x8541a0446181da 0x97c01d83008683 0x133c24b84e30472)) (q (w 0xa408084b9097a 0x15d40d283bf029a 0x9da01dc2f1062e 0x2e11983050016) (w 0x1c3213bc2330df9 0x97c2088305059e 0x125c271850d0472 0x12e425e84bf099e)))) (q (q (q (w 0xadc1df814d0202 0x1ec24385a308c6 0x9c00181ff0b2a 0x4062b582f10626) (w 0xea0e3c1c70a39 0x144c1b9836f0006 0x1a43b1403b83fe 0xec04181ff0a26)) (q (w 0x1d9c30483f5038e 0x1a620584828077 0xfd401d8101038d 0x4062c8803b8a36) (w 0x8720e3c1350321 0xb6211cc4830df2 0x31c23f82790846 0xc5c054821d0042))) (q (q (w 0x24c09a812b0266 0x60c07482770cda 0x77c2fb8197030a 0xda401d800305e2) (w 0x133c27982ff06ea 0xa3425b84d1095a 0x8cc1b9836f0536 0x193410e40218462)) (q (w 0x1d9439a86ef0127 0x4ce20584228153 0x60c00a80a9047d 0x77c2fb8197087a) (w 0x139417f803b0042 0xdcc14d84c309ae 0x404001858506de 0x841a985788043)))))) (q (q (q (q (q (w 0xd4a010c03b031a 0x77c36340a9831a 0xbc4189802709f2 0x160401d80210ad6) (w 0xec382851d0202 0xedc37b402180aa 0x48c35d844509d6 0x12fc0a4847d040a)) (q (w 0x9cc0d181a10972 0x604178831104a6 0xa5c13a402786e6 0x128413b828d00ab) (w 0x9c18b800b00f6 0x8417881630006 0x2e1b9836f0076 0x138c22283bd04bd))) (q (q (w 0x68c0d084bd08fa 0x9e1b9831104e6 0x65414d80150b91 0xc5c03d806b060a) (w 0xdbc1b9800b004e 0xbc40b181810006 0x1dba001c0210076 0x128421684c50412)) (q (w 0x6542b880150262 0x1aac17f829b0d8e 0xc2bd856b00f6 0x20417881630302) (w 0xbc42ef80210076 0x5dc11440038076 0x8614c82748017 0xfaa013c64d0265)))) (q (q (q (w 0x10e41da403b87d2 0x2060a6848280f7 0xa42080c32f06c1 0x24a098c35b06be) (w 0x6042fc40938402 0xd4419f859a8267 0x8ce33083f082c7 0x10da11fc2e70749)) (q (w 0x3942cd425f85ca 0xa5e07e85ca84e7 0x14a16cc4b101d1 0x6e428d405383f2) (w 0x65c36b84d48373 0xbc6209843483f3 0x1214205840900f5 0xf7203dc643090e))) (q (q (w 0xb74178430585d2 0xbc620986a885bb 0x121424081fb0c35 0xc5e24f83288623) (w 0x642081c7130205 0x122436c432981b6 0xc162448304876b 0x194a178c3d705e1)) (q (w 0xc1434643b7825e 0xef609b8422860b 0x14520fcc0e103f1 0x114429140c98192) (w 0x1d3a1f5c00307bb 0x115429443f581be 0x74c0f184c68823 0xbdc231832c886b))))) (q (q (q (q (w 0x7a4263432d86de 0x60c0c9447583ae 0x11f631482908327 0x13ea0b7c16f0a29) (w 0xc5203fc42d00fe 0x3bc2ea431585f2 0x20c32044938412 0x132430081968107)) (q (w 0x184033849e8943 0x60427e447588ea 0x39e03380e6895b 0x12be0cb81850ca9) (w 0x18ea258c22b0bc5 0x16403944b381ee 0x12de10284c680e7 0xd36166834d0735))) (q (q (w 0xb720acc1590441 0x8040ac42dd87ae 0x70e0c681c282b3 0x14a25cc0f70e75) (w 0x14e111821f02ce 0x1e627d807900fd 0x38427e84af0991 0x12be071811280ff)) (q (w 0x5860f181610445 0x10d2052c0a50e79 0x14e272805303fa 0x9e413a800f0481) (w 0x12f603085aa83c7 0x146a132c2df04c9 0x2340d541af835e 0xb7e30386e2811b)))) (q (q (q (w 0x676306819d078d 0x2320e6c2110399 0x7ec2cd408d8212 0x1ee2d0807a8213) (w 0xc0a1e4c4130791 0x77c06244bf8b7e 0x3d607780f4818b 0x13061be8359073d)) (q (w 0x25a07dc0fb0c69 0x72e05b805d0396 0x4f409d805b0039 0x9f413f8009024a) (w 0x113c18d802f07fe 0x17405b81cb08f2 0xc7c292401d863e 0x2de001852480b7))) (q (q (w 0xe74174801d0741 0xd6c14780b70d6a 0xc6c1268274803b 0x148429285290462) (w 0x74001839d058a 0x761ee835b089e 0x7209dc08f0a49 0xfac292401d86f6)) (q (w 0xdfc131831a827b 0x3c432681168397 0x6600c800881e3 0xb6c13182690dea) (w 0x1c04294426386fe 0x6b428d83530a32 0x9a619b81b307ba 0x146429481f90a35))))))) (q (q (q (q (q (q (w 0x6b41ee848d06a6 0x7e622781b304d2 0x3a213ec1ad0a35 0xdfc34c40e983d2) (w 0xa3e0e5829084ff 0x2216dc06b0b55 0xca2048c0910116 0xd5c2cd431b83d6)) (q (w 0x5740af82d68653 0xffe0f0821c82bb 0x130e00184510aa9 0x37432d812f0225) (w 0xbdc192831281bb 0x15614d8054899f 0x11ca268c4f706f1 0x8ac1d78309066e))) (q (q (w 0x135e20684d08457 0x13860ef806b0a1d 0x604032806d0009 0xad615a859a800b) (w 0x1d0a273c0750aed 0x95c1e344eb80ca 0xbd418144f381fa 0x2cc1cd44f780ca)) (q (w 0xd7431340b3872a 0x5c624e817089f7 0x18aa24ec2050cf1 0xa8c1d0450381a2) (w 0x15561ac83a08a1b 0x12441d0456b86f6 0xcdc2cf83b08aeb 0x1c540e78307087e)))) (q (q (q (w 0x15ee17585fe8af3 0x76c0f780270b35 0x160631783570686 0xba2c8c37f005d) (w 0x7bc237402f86f6 0x160201dc2bd0076 0xf8c22e85dd094a 0x16562de84fc8b03)) (q (w 0xca2254c4a90601 0xca60ed81ef0686 0x17c21e4c26d0791 0x9b4309459981ee) (w 0x8fe1ae823e8b3f 0x168609b812f0445 0x168e0f380c70445 0x19ba2dec37b063d))) (q (q (w 0x4ac0cb45bf84ce 0x79c2d445c9825a 0x97e1fd825e8b53 0xea1fdc6890641) (w 0xa34268820d040e 0x23c18f403b88ba 0x173e05884d08b97 0x162a2e9c18701e9)) (q (w 0x8440d545df8806 0x178e10185668423 0xa8414084550491 0x13640f142498612) (w 0xa06202857283c7 0x17ea150c3c50d25 0x9341e043c586da 0xf4c0aa83ce89b3))))) (q (q (q (q (w 0x55620b841904ce 0xf2220bc3b50d11 0xadc13a43c987a2 0xade1b582c70902) (w 0x9d413d802304c1 0xdac16383948047 0x9be137832084c3 0x8fa13dc1e70d9d)) (q (w 0x3c11e4321891e 0x8f6135871c801f 0x147a135c0030a45 0x2dc29143d183ce) (w 0x153c2fc8552816f 0xbcc19f83da8833 0xaec19285c487b7 0x12142418147083e))) (q (q (w 0x117434a829f043a 0x168a20fc1e10b5e 0xb94145416982d2 0xa7c284454f8486) (w 0x11742d7846f0472 0xaec22e8471064a 0x95211cc5930ace 0x79c11c42558886)) (q (w 0x177411780208a13 0x186c2638055093e 0x4bc2374021881e 0x1420f2c1e5043a) (w 0x8418781870776 0x159c28982df06de 0x82117c73f04a6 0x11fc18a856505ee)))) (q (q (q (w 0x94c39f822f040a 0xfc411a82748043 0x8be27282bf0566 0x1542ee82990da5) (w 0xacc0b5842c80ab 0xbdc17c859b045e 0x141c2c583190626 0x131c15e84c50dde)) (q (w 0x159c0a8858a82d7 0x8d61c085ca845f 0x12a215fc0cf0af5 0x5740b242df8462) (w 0x16c409a85cc82bb 0xd1c238416583d6 0xf9c122829085ef 0x11c2122c5bf0792))) (q (q (w 0xd1217cc45f064a 0x51408942cd859a 0x107415985e4828b 0x162c1ca861b02a2) (w 0x1434315430f8ace 0x28c2d743138702 0xac42c543198142 0x5441e343458566)) (q (w 0xdf42aa43bb8292 0x173423a859686fb 0xbcc17a8276878f 0x21a13bc3070606) (w 0xbd414686bd0956 0x16c21e4c44305e6 0x16ba1f3c3ef0e1e 0xcec19683970136)))))) (q (q (q (q (q (w 0xda4117409b86d2 0x107622085a6865b 0x141c14683f10c39 0x12a62d085b0851b) (w 0xc42163c2c70731 0xa6423643998dde 0x2a14cc34b072a 0x3dc06e400b8916)) (q (w 0x1094097817081bb 0xacc35e41718842 0x16ac2b6848103d2 0xc1c21d82f3052a) (w 0xd241ca806b0bc2 0x5160778144852b 0x179a0f9c1f30a35 0x1644148429b8536))) (q (q (w 0x8140e4402f805e 0x20a232c465030e 0x12242d2408384aa 0x166c0af867a84ab) (w 0x9be137800882bf 0x148a255c1890ba5 0x111c29845078896 0x14a407085b88a1b)) (q (w 0x60422384490a62 0x6f428c81b50a3a 0x82434741b58372 0x54e31f81528373) (w 0xc220dec1d90c8d 0x111e19b846b0962 0x15dc0d18149052d 0xd740a741498302)))) (q (q (q (w 0x68e158839a829f 0x146a14bc1ed0b61 0xcdc0fc85310b82 0xd8c2ef84328563) (w 0xa5a219c2e90d4a 0x14c4219844987c2 0x6b40fc851b0562 0xcdc2e142b1891e)) (q (w 0x146c1588227074a 0x7e424782e9035a 0x5e60bc825e835b 0x89e1d1832f0749) (w 0x1a220d6c1ad0a59 0x22e04586170b7a 0x146a0d6c1ad0a41 0x2b41ed425f8c0a))) (q (q (w 0x15c41cb8299061e 0x4dc22e836d0ace 0x65a056c3470bba 0xac60f585b1026a) (w 0xcbe103820d0b35 0x26c2ee8299061d 0x11742d781ef03b6 0x1a24191409b869e)) (q (w 0xacc25182d68533 0xe5c1ca84870186 0x145c294851106da 0x7dc0d685270a46) (w 0x114419b844f042e 0x122c1a083f908f2 0xace10a81f10a5a 0xb5e28c87110a51))))) (q (q (q (q (w 0x122c19b847907c2 0x5fc28a430f8a5a 0xe5c05e80c30452 0x9f4187851706da) (w 0x113c24582b30366 0x6b4293852b0a5a 0x5fe26185588187 0xbd434e80e10b09)) (q (w 0x12641838303002a 0xfdc15282ab066e 0xa62172c29305ca 0x10c1728291070e) (w 0x2540858007003e 0x86c09281cd0422 0x7e047848b0332 0x4fc00382a90089))) (q (q (w 0x12640d580d90216 0x4a41fc8479066e 0x23c342801f02ee 0x6341a9848b0366) (w 0x30c2288523027a 0x14b429082b304fa 0x109c33480b6800f 0x2e41c4401f87ae)) (q (w 0xf3c0d483230666 0x7c11480b704ce 0x122c23c845105e2 0x1634181401f87ae) (w 0xc8c1b1852306a6 0x19a41e784030352 0xf5c0c6826708a2 0x73400f8525066e)))) (q (q (q (w 0x4ec05d401f87d6 0xd8408080d70662 0x1144176823d008e 0xfe40bc8479086e) (w 0x5dc005812905ba 0xf5c24583eb003e 0xacc13e81ad000e 0xf2a003c52d0a42)) (q (w 0xb5c295400b87ae 0x10e2278268803f 0x10c23c83e1003d 0x6cc22780070016) (w 0x14b4245827d0a42 0xf34133813c800f 0x2e1eb8415020e 0x44a00fc1f1003e))) (q (q (w 0x1ac03f83b701f2 0x13f40cb829d0306 0x14a429580e10992 0x1484005801f0a32) (w 0x7c40a081cf08ce 0x113c13e852d000e 0x134c107400b8366 0x17c223401f8246)) (q (w 0x10e070850109aa 0x1652022c0e10941 0x9ba022c045066e 0xfac29840478122) (w 0x2461f185d080ff 0x6c4225825f0a45 0x5aa04ac50d0a3a 0xf3205cc5ef049e))))))))) (q (q (q (q (q (q (q (q (w 0x16ba05dc41304da 0x7840ff85ab014e 0x35e2fe87268187 0x6840cf80250009) (w 0xd4c35640058302 0x6ec28d85070302 0x116c0868589012a 0x66422681be81f3)) (q (w 0x2560da80f9012a 0x3e60d084ab0349 0x722080c181021d 0xaec2f285c50656) (w 0x42e3028530820f 0x10441f1804309fd 0x11a411580908087 0xac31b409187c6))) (q (q (w 0x43e0e9859a8057 0x117431783290c95 0x4a61b58394824b 0x11ba09dc22d0d79) (w 0x156a09fc1eb038e 0x13a20a0c5370702 0x1b24216801107da 0x10ec22f806100ce)) (q (w 0x11dc23885ab08e6 0x15f2008c18103da 0x7b40088471055e 0x2cc058857682ef) (w 0xd1c05685ae8163 0x2ce1a28128815b 0x664094c21b0b09 0xbdc33e85dc82f3)))) (q (q (q (w 0xd9422e834700aa 0x12a439a41a986d6 0x6ce17382548363 0x188a0dac443027d) (w 0x4ac0c541bb826a 0x7742d082230d2a 0x62e22c851a8257 0x146a0dfc4570a35)) (q (w 0x634039406f80de 0x1ec333827280e7 0x102424284390ada 0x35a03dc4870816) (w 0xf8c252861d004e 0xdc4197402788ba 0x195c01340d786ee 0x159c15d84d0804f))) (q (q (w 0x9e20c6c45d0906 0x13420e3c3450e92 0x193439441cd864e 0x12942118723038a) (w 0x1cc42c585930b62 0xddc01d41c588ba 0xd3c008403b86e2 0xd9c0bb83948023)) (q (w 0x10c2008c34f0022 0xf7c201828b0236 0xa4429984810486 0x16c410183e1008a) (w 0x11741b181e10ace 0x17c1a185f48237 0x6c22482aa82ef 0x1534121818b05c6))))) (q (q (q (q (w 0x8da107c14f08a2 0xfbc0d5817701da 0x159c14b81f7040e 0xd8c12682670a96) (w 0x2437a86db00b2 0x14d42a681ed041e 0x19fc11a84550a92 0x62c0a784510526)) (q (w 0x6ac230855e82ef 0x159c14b81f707c6 0x62c22a8271035a 0x99c37a836300b2) (w 0x6b202cc14f0db6 0x1642b085630c42 0x934228845504e2 0x1660a786db04ce))) (q (q (w 0x83e37f86150d81 0x93413386210ac5 0x242b081ad041e 0x7e433f845504e2) (w 0x18cc01d86b28423 0xf8c1f485370abe 0x83c0c58267052e 0x9c41c681ad0012)) (q (w 0xc2c33f823508aa 0x164045403b8422 0x46c29d403b8076 0xc2c0a085390c66) (w 0xdec1b181cb046a 0x14c402cc3630bc6 0x99c171845102ee 0x62c37a86170116)))) (q (q (q (w 0x14f2045c03b08aa 0x62c228823509f2 0x124208dc03b02ee 0xa2c155839d0852) (w 0x115400b801b00b2 0x90c0c5844b08a2 0x53c01d81770236 0x19fc045800905c6)) (q (w 0x99c37f804680b3 0x11e02c82e30116 0x354026842b0921 0x1361ce839f0516) (w 0xba417580d50ae9 0x25c0938049009a 0xdec19a80170036 0x91c22882910612))) (q (q (w 0x72c33f82350896 0x24023808b0076 0x14c200bc08b0cfe 0x114400b851d0d5e) (w 0x53c00bc05f0316 0xee2de83fa8037 0x5c01784ef0611 0x17419a40178036)) (q (w 0x5c148837b063e 0xea200bc01b0396 0x14c200dc48f02fa 0xd64147402f8b5e) (w 0x1a2200bc01706ba 0x140a023c35b06be 0x135a024c2e9091e 0x16bc2c985670686)))))) (q (q (q (q (q (w 0x1341ab85ae809b 0x10740cf404d83ce 0x17635e859280b3 0x7ac089812f0b61) (w 0x7e428e408b81b6 0x147c2988527012f 0x1bc206ac2010412 0x3dc02c411b82aa)) (q (w 0x36e06d875e80b3 0x49e11885e905bd 0x4220a0c29f07e1 0x32c144815902c2) (w 0x5340a885d48213 0x1c940708140829b 0x26a0a0c12102b6 0x6c410f409b86d2))) (q (q (w 0x6c622e80b882ef 0x108a107c36d0c85 0x7740b38191026a 0xa601480fe826b) (w 0x108207fc1d10325 0x86c0db41678592 0x19ec05082cc8423 0x177412b813704ee)) (q (w 0xdac1a382f70352 0x1c7a050c45d06ca 0x6a633d82330576 0x50e32681430e71) (w 0x962ea80250aed 0x10d2119c4eb04ed 0xd1413a42378c7e 0x254297423d8e92)))) (q (q (q (w 0x7413f847c848f 0x6840238672849f 0x120c1b1843d073a 0x145c10584050b1e) (w 0x7429686c10a06 0x92a023c48d027a 0xf7c00d817d082e 0xba4246801d002e)) (q (w 0x1c1c229401b889e 0x82c023801b0a32 0x123409e824f010a 0x894152401b871a) (w 0xf5c2df83f70d3e 0xb6c0f94047891a 0x114a0f9c479039e 0xc40b6811901c2))) (q (q (w 0x14a403182850a32 0x11c0f983fd054e 0x167c14882e306be 0x34c00d852b04ce) (w 0x5c291801d049e 0xb6a00dc48d027a 0xc611880a90af2 0x14a2023c0a90a45)) (q (w 0x1234290844f0062 0x6e22885230036 0x18b4148403188a6 0x34e118852880c7) (w 0x20610480810ba9 0x1cc438f82010ddd 0x100420286b30c66 0x1604294411988ba))))) (q (q (q (q (w 0x1304148416d837e 0x6c4290414f829e 0x145417780cf029e 0xab428c806f02d2) (w 0x139437781af011a 0x7dc0fd87350a4e 0x8e41a7834306ae 0x14b40f385af0b62)) (q (w 0x1d3400185230772 0x145c22e81bf0a52 0x24a037c51f03ea 0x117428f806f03ce) (w 0xc4406786b880df 0xbb41a783430a4e 0xe62046c33708ba 0x1174063834303aa))) (q (q (w 0x24c1f6808d0a2a 0x145c0f3802f0b62 0x14a41d383e703ea 0x14c422e851f08aa) (w 0x4440b9402f8a56 0x132c31c84cd04f2 0xc441b981a90d76 0x78a046c253025e)) (q (w 0xae2067c4e90996 0x4461a2840d06e6 0x33c10e874d0e69 0x13940bb80c7011a) (w 0x24c267834f0222 0x1540f385af0b62 0xbf4017852104a6 0x14ac296845d0a3e)))) (q (q (q (w 0x5b4135853100de 0xbe185813d0a62 0x83c288807b04f9 0x149c294836d0a5a) (w 0x175c2c2406f83f2 0x8c4242843904fa 0x664037841b000e 0x7e4293836d0436)) (q (w 0x113c22885290a46 0x145c10a81f703e2 0xdd402d4007842e 0x7dc0d3856706c6) (w 0x1c29882170a2e 0x16e09384c8800f 0x147a037c3d70cd1 0x1ee22e80070bb2))) (q (q (w 0x1340b98071005d 0x133405f80c7014e 0xa7c35d867b0722 0xf4410f85b1043a) (w 0x794206807b064a 0x7dc2b38593081e 0x1ee22e80070a3e 0x7dc03d85090a3d)) (q (w 0x494294407b800e 0x1014205841f037e 0x1ec2b385930576 0x1e003851f03ee) (w 0x107a03dc1af0a31 0x59425b408d83fe 0x7e42a041258412 0x2cc1e441278062))))))) (q (q (q (q (q (q (w 0xaec2f240ad815a 0x1a606a80688167 0x149a05fc0bf0a2d 0xbc29240d58196) (w 0x2fc10d80d5046a 0x140128276805f 0x4f61ef851881ab 0x3ea0a7c0170609)) (q (w 0x51c0a140fb881e 0x24e22e80928287 0x57a088c2590221 0x5ec28c4147825e) (w 0x5b60be851882bf 0x14620b9c3d50a31 0x10428c417787b2 0xf601e85188083))) (q (q (w 0x146201fc03f0a31 0x4340e0411d823a 0x43608681c282f7 0x36e0f580db0b61) (w 0x1a6a022c1ed0089 0xd1c16f85eb031e 0xd5c2ee417d8462 0x101c0b3418f87da)) (q (w 0x69e1ee853082cf 0x1e4000803707e9 0x136418e40798976 0x120c03a83630872) (w 0x101410585770b1e 0x6be0ee872a8353 0x554160802b0031 0x6613386f107a6)))) (q (q (q (w 0x242015c1df0df5 0x165a048c5ab00be 0x64a009c0150026 0x5cc1e7415583b2) (w 0x103c2c94173820a 0x1d0415a41938402 0x186c24182190b16 0xeca0d8c45d074e)) (q (w 0x5d20e0c3ef01ca 0x3d42ed81150066 0x7a40eb83c700c2 0x12b407086df028a) (w 0x12620a2c18101ce 0x70e070806b0692 0x14fa0f1c37f05c1 0x7c62a2803103f2))) (q (q (w 0x7ce29886050a45 0x18a0fac23f0521 0x18e068831306fa 0x7d6316856b03e9) (w 0x7e61be83830521 0xe8c1d083590d81 0x7e4161838a8403 0xc841d182270272)) (q (w 0xe54058839a8273 0x59c23586e08163 0x3f42b7402d805a 0x14c207ec25700fa) (w 0x12f42164097812e 0x59e2cd84e903ae 0x14a044c0890355 0xb441a486970346))))) (q (q (q (q (w 0x62417a844480a7 0x68e0c0831a8313 0x4de238813708d9 0x165426482ff032d) (w 0x1c92107c1e101c2 0x14c210ac1210cf6 0x30429a421788a2 0x1cc12440c18196)) (q (w 0xa1c141803f0546 0x1ce12182670b0e 0x8662ee86c50cf5 0x1a6c24c80e9097d) (w 0x5f410c40e980d6 0x8661b2836b08ba 0xe3c119800101d1 0x139434384b50e16))) (q (q (w 0x17b41b2836b059a 0x121a000c5210a46 0x142a074c209029a 0x5c435e804b045a) (w 0x814104872d084a 0x8b427180228097 0x8640be81250142 0x23c28b402384c2)) (q (w 0x35423f804a8143 0xb541ca80b106ca 0x122c298404b84c2 0x3540fb80230452) (w 0x98405e839306da 0x4c24b40238a5a 0x21c00284a7060e 0x1627b8181004a)))) (q (q (q (w 0x4e00080cb0b09 0x4a043c0cb0001 0x4ea052c001014a 0x35418382f303d2) (w 0x98403585e105b6 0x2c606085430156 0x8a060c22d0791 0x16ac14a815f039e)) (q (w 0x148405480c90096 0x418580a50162 0x629180870026 0x75c01a80f10b35) (w 0x12fc13b843b045a 0x1ac1f985e1060e 0x54400f401386ca 0x10ec2b681d70902))) (q (q (w 0xfcc2f083c5097e 0x15fc130801300d6 0x154a009c0010692 0x70c3028551089e) (w 0xc5a009c0010026 0x124c0ff8101004a 0x178406083068047 0xf14130806b07e6)) (q (w 0x4009830b0692 0x70c22785508097 0x4c0c0804b0832 0x90415b40138002) (w 0x141406f867b09b6 0x7640a0815b09fa 0x117409081830e4a 0xa42025c33b0696)))))) (q (q (q (q (q (w 0x12240d9801d03c6 0x2962ce8522810f 0x148a058c25106f1 0x1bb40a940c186aa) (w 0x53a06ac2090296 0x122400e83b50d12 0x7a40eb82d8803b 0x1ac16d81950102)) (q (w 0x1dc216406b8302 0x50c08b407780fa 0x1d418f407d81e6 0x14ac25c859906c6) (w 0x37e36a85ca80eb 0x4e2038c04700e1 0x3c624782e908aa 0x5ca079c5c50b15))) (q (q (w 0x31c2d44101849a 0x64423a8194818f 0x4862d4851c822f 0x496202819d0d65) (w 0x22015c02b0a45 0x352004c03f007a 0xef201ec181029a 0xdac240403f825a)) (q (w 0x4c29140d58812 0x1494138801388a2 0x1b0c293853107d6 0x49c2a3412d8a4e) (w 0x81c05781c8824f 0x11740ec81830c86 0x17240dd8196815f 0x4ee0f885568273)))) (q (q (q (w 0x1d6414084630161 0xf0a058c40503fe 0x1572014c3c10052 0xfc09c4127824e) (w 0x2cc2c9403f880a 0x164a00fc01f0ace 0xac430d859b0776 0x94c088871b00aa)) (q (w 0xc429840b382aa 0x4b43578031812e 0x115402340978252 0x160404b85290253) (w 0x25e296812d0062 0x4e600184110a45 0x1c8423182cf0b9d 0x1a401e81fd01d2))) (q (q (w 0x26410f403d8c7e 0x1cbc0e884650b56 0x1a840d78025007a 0xf60c085b503fe) (w 0x26611a84f90a2d 0x147a074c44f0a61 0x147409680970132 0x147c096838d007a)) (q (w 0xf6292852d012e 0x14740a0c2350a2d 0xf420f808d0406 0x25c28f812d0a4a) (w 0xfa4080816a807b 0x7ec200851d0a52 0x23432285b10126 0x14b4295841f08ba))))) (q (q (q (q (w 0xf41f5853103c2 0x2c201ec0970a3e 0x131c2c784ed09f2 0x60434881ff026a) (w 0xc428f871f071a 0xf42968405025a 0x11040348028812f 0xfc3568405087a)) (q (w 0xc428f871f071a 0x148c054852d080a 0x4b4298809708a2 0xb42d54029807a) (w 0x115429184eb039a 0x1274279820b098a 0x4b41c681810372 0x11742fe86330e62))) (q (q (w 0x7141f185290d66 0x502016c52d080a 0x17f4016851d01ae 0x18cc22e86b30e62) (w 0x1494202812d0052 0x1612014c03d0a5a 0x69c12981250232 0xa401e852d0006)) (q (w 0x91c22d810d0053 0x14b2016c12d0062 0xb423381f30086 0xfbc2d840298052) (w 0x56c00f402d83d6 0x84c16384e4803f 0x85a01ec34d067a 0x147c0bc851d0d5e)))) (q (q (q (w 0x149c00d810a807f 0x9c401f85230002 0x149428f81790a3a 0x6e065803c8003) (w 0x6c21e864d098d 0xf606586ad0b8e 0x10fc28786d70761 0x113c29487150462)) (q (w 0x122409884510a46 0xa40bb81050176 0xfc01e8526807f 0x2840d5403d81fe) (w 0xfe20f80070406 0x41401f803d0a61 0x429586b10a3a 0xac4327403d8a4a))) (q (q (w 0x6000803d0eca 0x14c401880130a4d 0x147c361801384e2 0x940b3403d8a4a) (w 0x8ac14f873305f2 0x15a410585cd0b5e 0x7b403382970a52 0x123c0fa8129010a)) (q (w 0x402f803d0a4e 0x1474009845d0102 0xa4292851f02f2 0x1732012c001008e) (w 0x14a4072803d83d2 0x14740b28531089e 0x9628f802502f2 0x60008451008d)))))))) (q (q (q (q (q (q (q (w 0x147428b81050ce9 0x107c04681f70406 0x149429580010a62 0xc3413a4001804a) (w 0xb141d683af0b16 0x10bc21b85290806 0x17342d883e108aa 0xa429581770b5e)) (q (w 0xc29183eb0a62 0x123c0f681810002 0xfac29880110a4e 0x147c000802902da) (w 0x1bbc05c40118b0a 0xb4208402588ba 0xa7c0018523004a 0x16bc2d8809303f6))) (q (q (w 0x784014841b083e 0x400883eb0a62 0x46009851e8003 0x3f424f40138a4a) (w 0x18c28b806700c2 0xa32016c029091e 0x13cc3358055081a 0x1b4275814904ae)) (q (w 0xaf4016852300ca 0xa420d84c7098a 0x27c232402d8de6 0x1abc01681bd03b2) (w 0x147c29286c30a4e 0x4e2c280010026 0x148c270844f01a5 0x4c2988217005b)))) (q (q (q (w 0x166c1c881d4807f 0x117438c833b0cca 0x10c04c85268087 0x1a5414f80c30a3a) (w 0x64c22e81e10b5e 0x14940008013007e 0xfe07287728027 0xfc2c2803d0025)) (q (w 0x70201ec0130a62 0x5942c2403f874e 0xf6009803d0087 0xb601e84510059) (w 0x16c4158812f0d7d 0x77401685310b5e 0x172009c013007a 0x94c02a81110042))) (q (q (w 0xc0d385850e36 0x69c02180010026 0x29a010c0130006 0x16bc05984e50e6a) (w 0x94c08880550e36 0x4c00181a703c2 0x16ea016c0210002 0x2ca01ec45d036a)) (q (w 0x84016812b0632 0x40098003034e 0x4e10d810c8003 0x44123800108b6) (w 0x193407585da8023 0x11540f9402188ba 0xb600884670a52 0x16a021c0450001))))) (q (q (q (q (w 0x38402185230462 0x14940088001005a 0xb602581bc8023 0xa420d81450821) (w 0x400880030a46 0x12e09c80108087 0x12c0708021003d 0x4400181a70086)) (q (w 0x7e014841b0002 0x83410380790989 0x7c31e83750c3e 0x40088003034e) (w 0xd401b8102803f 0x36c0d1808b030a 0x117400f813f023e 0x40088003034e))) (q (q (w 0x7ec14f8024803f 0x8e42d885af0126 0x116c009801e8043 0x131a009c2470002) (w 0x7e001832d005a 0x85401c807d0b35 0x6c2012c055019e 0x7c01280e102b6)) (q (w 0x1c6c088805509ca 0x33a00fc2530006 0xfc06d803d0072 0x1c6c0888055003e) (w 0x69c00982530006 0x106c00080110006 0x49c2ac40018052 0xf9434584208023)))) (q (q (q (w 0xe1403982908027 0x6200fc651070e 0x114409d40198c2e 0x460bf80110006) (w 0x7e2012c40d04b9 0xa6068820109f6 0xb614d83ed0cb9 0x1cc42fe80d70c21)) (q (w 0xd622e84050d66 0xaa00cc2670031 0x12428f802b802e 0x16ba01cc0010a42) (w 0x429080170182 0x1b0c293403d83da 0x147201ec525007a 0x21c2d5813104c6))) (q (q (w 0x148400b8381008e 0x80c10e403f8002 0x77c01f851f0a2e 0xc400e851f02ae) (w 0x14c40008521027a 0x11c1a484be803b 0x149c228803f8a46 0x14b401e801d0a62)) (q (w 0x1b441ee40438a4a 0x18e2025c51706da 0x4740768635004a 0x137c216804f0012) (w 0x45c09184c501b2 0xe9c15080e70372 0x4f4292801f0a56 0x14a40b680010a42)))))) (q (q (q (q (q (w 0xf242f0401f8302 0xd241cd82cb05a6 0x1454064801f0a46 0x149c09e80ab019a) (w 0x113c0f481d7003a 0x14740e785210a5a 0x10c0ef851f0016 0x4292803d0a62)) (q (w 0x7429385310096 0x2e292852d007a 0x76000802b0a41 0x17fc15f80bd02dd) (w 0x23c01d835f05c6 0xc428f80010a42 0x16ac28e86050a62 0x148400b8523008e))) (q (q (w 0x1b0c10b401f8002 0x7c293803f004b 0x4a00fc00b0a4a 0xa5403583c908fe) (w 0x3540bc851d000a 0xc1c21d843f002a 0x11c1a48499092a 0xc429382170a46)) (q (w 0x7b40ef81e90a3e 0x16055800b003e 0x148c00e81330b09 0x42908525002e) (w 0xc427c851e8027 0x4e00285170026 0x4c29380c50b05 0x139a009c0050a2e)))) (q (q (q (w 0x5628b851d0416 0x542c381a90a55 0x429080130a3a 0x149400285170016) (w 0x1adc30184ee800b 0x222004c13d0012 0xa42003c105000e 0x130402082650a9e)) (q (w 0x48406380bd0a2a 0x1c28e82e9027a 0x148418580b70012 0x141f585310002) (w 0x2604280f0800f 0x2ac00480070a3d 0xc2c05b83eb027a 0x42908527000a))) (q (q (w 0x78405f821e800f 0x14740d6851f0406 0x149c00385170c3e 0xfac298841b0002) (w 0x14c422e85ad000a 0x752003c00507d6 0xd0c0d881550146 0x7842d7869507da)) (q (w 0x70400081ad0a3e 0xc0d3845d074e 0x24061851e8017 0x106c005851d0c3e) (w 0x104400181a708a2 0x14841858527016e 0x148409e80050002 0x94003852b0002))))) (q (q (q (q (w 0x1e00280030a46 0xf8c2d881e10b09 0xc2c05b84550a52 0x1400181a70332) (w 0x2da004c0070a5a 0x2e002830b08aa 0x2c29481ed0121 0xc2c05b80070a5a)) (q (w 0x14740028003034e 0xddc0a340058012 0xffc057829f067e 0x13d42d885af0ace) (w 0x83c01c85170406 0x5c291800503c2 0x12003c0010a42 0x4290801700e2))) (q (q (w 0x147c00385310ee6 0x1e000852d035a 0x14ac06f80350a2d 0x117401385290032) (w 0x2620d80010a42 0x1c00480310219 0x5c291800508b6 0x91c00085210a4e)) (q (w 0x14a405486dc800f 0x148400b8523000a 0x12428b40098002 0x16dc383851f0416) (w 0x148400482450a56 0x147a004c0050002 0xc4032806d0046 0x2e00280270dba)))) (q (q (q (w 0x14a403a81cb0235 0x1474004852d0016 0x148400b8523000e 0x629380050002) (w 0x1fc00280450821 0x600080b70a4a 0x70c29140078d86 0x14a4003853108a2)) (q (w 0x3a2000c001000a 0x71a000c001000e 0x40df4005806e 0x26000807a800f) (w 0x9f2005c0010335 0x1b2c02640138002 0x14440658052802b 0x40db401783fe))) (q (q (w 0x1ce423d819e8033 0x4229401d887a 0x8e000818a803f 0xba012c0010421) (w 0x1dc07c40018002 0x69433b8058804f 0x7607b801d090a 0xd4419f84d101e5)) (q (w 0x4e009851e8057 0x6c14482370441 0x16ca00dc1ff0196 0x149c28f852308a2) (w 0xdac251815c805f 0x74c34b839b0442 0xd2406586a70036 0xbc29481ff0a22))))))) (q (q (q (q (q (w 0x42200dc51d000e 0x63201ac4a3021e 0x149a01bc6810cae 0x147401780170036) (w 0xe6a00bc51f0a4e 0x14a41a48161006a 0xce40ac869706d6 0xbc00480070002)) (q (w 0x5e28f8527002e 0x8242f2401b804a 0x148a017c5670b16 0xcc21640238046) (w 0x45431f8175016a 0x62402880f50226 0xc0411d83af0756 0x17742f98137015a))) (q (q (w 0x14c4052845d0cae 0x1c10d852905fa 0xaa019c00b003e 0x149a015c16301ba) (w 0x5c011801b0066 0x5c04d807f002f 0x1e0038528802f 0x5200bc0170a4d)) (q (w 0x14240ff8017071a 0x560ff84510a62 0x5c11a827b0a2d 0x5410b851d0a4a) (w 0x6e00f8530802b 0x6c00a80c10d45 0x126c00686cc802b 0x15c1df807705f6)))) (q (q (q (w 0x61c028819f0342 0xb41f381b109d2 0xddc2c9845d074e 0x36105856706e2) (w 0x76037801d0a55 0x3bc32684af004d 0x1c2e284e9023e 0x34290401f8416)) (q (w 0xdc4201801f003a 0x82c2b4859306ee 0x14b4012818f08ba 0x149400b851f0062) (w 0x4da006c007002a 0x82410286bd0056 0x8c401b8681047a 0x7d402485230a42))) (q (q (w 0x63c00680850a2e 0x1c292838d004a 0xc422e852d091e 0x2c00b80150a3e) (w 0x1192005c0150a3e 0x87c11c81b1013a 0x79435181e706ae 0x7fc003856706de)) (q (w 0x117400c80090a3a 0x14c2004c00b00fe 0x36185838d0022 0x5ea008c07f0015) (w 0x196429040158436 0x162c29580210806 0x6c41f0815705de 0x16c411185150dde))))) (q (q (q (w 0x79c0b483570686 0x40ac81d50d46 0x11743a68017002a 0x1c00580090022) (w 0x2c00680168003 0x3c341400d8002 0x137424f80e3022a 0x1b9c27882bd098e)) (q (w 0x3ec01680f707ce 0xc1d384b304b6 0x3e22e800b000e 0x5ec290848f0051) (w 0xbc002849e8023 0x2c26386ef062a 0x12740ed8106800b 0x1410281870cc6))) (q (q (w 0x16003818f08ba 0xdcc1b780e30e11 0x193411781a50226 0x20c002820901de) (w 0x2c0c7800f08ba 0x7bc2d84005800e 0x145c008800507de 0x2400b851d0c3e)) (w 0x4c006800b000e 0x2c00185230002 0x6a000c52d012a 0x380010b02)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2690079 : (runProg 5 (evenMask 217) (s2690079,get4 s2690079 0) p2690079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h63 h64 h76 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2690079 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z1562 63),(R Z2804 u117 117),(R u1 Z3 1)⟩,⟨Z531,Z1857,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z531⟩,⟨(R Z959 u17 17),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3774,(R Z959 u17 17)⟩,⟨(R u57 Z1239 57),Z2415,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z90 1)⟩,⟨(R u14 Z683 14),(R u101 Z1932 101),Z3327,(R u14 Z683 14)⟩,⟨(R u21 Z1046 21),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3928 u12 12) u76 76),(R u21 Z1046 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2484 u108 108),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z186,(R Z1737 u33 33),(R u57 Z2927 57),Z186⟩,⟨(R u14 Z781 14),(R u101 Z1987 101),Z3517,(R u14 Z781 14)⟩,⟨Z1129,(R u14 Z2336 14),Z4055,Z1129⟩,⟨(R u92 (R Z1445 u76 76) 92),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩⟩,⟨⟨(R u14 Z465 14),(R Z1791 u33 33),(R u57 Z3112 57),(R u14 Z465 14)⟩,⟨Z898,Z2045,Z3645,Z898⟩,⟨Z1193,(R Z2377 u78 78),Z4146,Z1193⟩,⟨Z1513,Z2753,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u63 Z1571 63),(R u63 Z2814 63),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z550,(R Z1869 u108 108),Z3304,Z550⟩,⟨Z982,(R (R Z2165 u105 105) u108 108),Z3820,Z982⟩,⟨(R u57 Z1251 57),(R Z2432 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z104 1),Z1656,Z2896,(R u1 Z104 1)⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 Z1940 101),Z3427,(R (R u14 Z692 14) u142 142)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2290 37),(R (R Z3932 u12 12) u76 76),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u92 Z1375 92),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1761 u97 97),(R u122 (R u121 Z2974 121) 122),(R Z352 u69 69)⟩,⟨(R u14 Z792 14),Z2017,Z3525,(R u14 Z792 14)⟩,⟨(R u21 Z1140 21),(R u14 Z2342 14),Z4071,(R u21 Z1140 21)⟩,⟨(R Z1470 u157 157),(R (R Z2641 u113 113) u123 123),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u14 Z477 14),Z1800,Z3166,(R u14 Z477 14)⟩,⟨(R Z906 u17 17),Z2054,Z3665,(R Z906 u17 17)⟩,⟨Z1199,(R u63 Z2388 63),Z1199,Z1199⟩,⟨(R u14 Z1517 14),Z2767,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1580,(R Z2829 u53 53),(R u1 Z43 1)⟩,⟨Z558,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3312 u127 127),Z558⟩,⟨Z995,Z2188,Z3866,Z995⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2439,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,Z1726,Z2908,Z141⟩,⟨Z731,(R u37 Z1960 37),Z3491,Z731⟩,⟨(R u21 Z1081 21),(R u101 Z2311 101),(R (R Z3938 u12 12) u76 76),(R u21 Z1081 21)⟩,⟨(R u92 Z1424 92),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u92 Z1424 92),(R u92 Z1424 92)⟩⟩,⟨⟨(R u1 Z408 1),Z1771,(R u122 (R u121 Z2978 121) 122),(R u1 Z408 1)⟩,⟨Z813,Z2025,Z3561,Z813⟩,⟨(R u21 Z1144 21),Z2346,Z4106,(R u21 Z1144 21)⟩,⟨Z1501,Z2674,Z1501,Z1501⟩⟩,⟨⟨Z505,Z1818,(R (R (R Z3181 u58 58) u64 64) u190 190),Z505⟩,⟨Z942,(R u57 Z2067 57),Z3689,Z942⟩,⟨Z1203,(R u63 Z2398 63),Z1203,Z1203⟩,⟨Z1530,(R Z2776 u53 53),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1587,(R (R Z2856 u117 117) u127 127),(R u65 Z65 65)⟩,⟨(R u14 Z672 14),(R u37 Z1908 37),Z3321,(R u14 Z672 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3922 u12 12) u76 76),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1341,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1341,Z1341⟩⟩,⟨⟨Z160,Z1730,(R u57 Z2923 57),Z160⟩,⟨Z754,(R u37 Z1971 37),Z3500,Z754⟩,⟨(R u85 Z1106 85),Z2330,Z3974,(R u85 Z1106 85)⟩,⟨(R u92 Z1433 92),Z2594,(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1782,(R u122 (R u121 Z2982 121) 122),(R u65 Z434 65)⟩,⟨Z883,Z2035,Z3635,Z883⟩,⟨Z1187,Z2356,Z4124,Z1187⟩,⟨Z1507,Z2680,Z1507,Z1507⟩⟩,⟨⟨Z525,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z3208 u125 125),Z525⟩,⟨Z946,(R u57 Z2080 57),Z3755,Z946⟩,⟨Z1223,Z2404,Z1223,Z1223⟩,⟨Z1554,Z2794,Z1554,Z1554⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z1563 63),Z2806,(R u1 Z9 1)⟩,⟨Z532,(R Z1865 u108 108),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z532⟩,⟨(R Z962 u17 17),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3813,(R Z962 u17 17)⟩,⟨(R u57 Z1242 57),Z2417,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u1 Z92 1)⟩,⟨(R u14 Z684 14),(R u101 Z1933 101),Z3328,(R u14 Z684 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2222 u105 105) u123 123),(R (R Z3929 u12 12) u76 76),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2486 u108 108),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1749,(R u57 Z2928 57),(R (R Z294 u69 69) u78 78)⟩,⟨Z786,(R u101 Z1998 101),Z3519,Z786⟩,⟨(R u21 Z1130 21),(R u14 Z2339 14),Z4067,(R u21 Z1130 21)⟩,⟨(R u92 (R Z1446 u76 76) 92),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u92 (R Z1446 u76 76) 92),(R u92 (R Z1446 u76 76) 92)⟩⟩,⟨⟨(R u14 Z466 14),Z1796,(R u63 (R u57 Z3117 57) 63),(R u14 Z466 14)⟩,⟨Z899,Z2048,Z3649,Z899⟩,⟨Z1194,Z2382,Z4152,Z1194⟩,⟨(R u14 Z1514 14),Z2764,(R u14 Z1514 14),(R u14 Z1514 14)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z1572 63),(R u63 Z2815 63),(R u1 Z37 1)⟩,⟨Z554,(R Z1870 u108 108),Z3305,Z554⟩,⟨(R Z985 u81 81),Z2170,Z3823,(R Z985 u81 81)⟩,⟨(R Z1256 u17 17),(R Z2434 u127 127),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),Z1712,Z2903,(R u65 Z117 65)⟩,⟨Z724,Z1957,Z3430,Z724⟩,⟨(R u21 Z1077 21),(R u37 Z2291 37),(R (R Z3933 u12 12) u76 76),(R u21 Z1077 21)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2547,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z370,(R Z1763 u97 97),(R u122 (R u121 Z2975 121) 122),Z370⟩,⟨(R u14 Z793 14),Z2020,Z3545,(R u14 Z793 14)⟩,⟨(R u21 Z1141 21),Z2343,Z4072,(R u21 Z1141 21)⟩,⟨(R u85 Z1481 85),(R (R Z2642 u113 113) u123 123),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u14 Z478 14),Z1801,Z3178,(R u14 Z478 14)⟩,⟨(R Z908 u17 17),Z2055,Z3666,(R Z908 u17 17)⟩,⟨Z1200,(R u63 Z2390 63),Z1200,Z1200⟩,⟨Z1518,Z2768,Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1582,Z2838,(R u1 Z44 1)⟩,⟨(R Z644 u5 5),Z1905,Z3317,(R Z644 u5 5)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3868,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2444,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z147,Z1727,Z2909,Z147⟩,⟨Z734,(R u37 Z1961 37),Z3493,Z734⟩,⟨(R u21 Z1082 21),(R u101 Z2317 101),Z3963,(R u21 Z1082 21)⟩,⟨(R u92 Z1425 92),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u92 Z1425 92),(R u92 Z1425 92)⟩⟩,⟨⟨(R u1 Z414 1),Z1773,(R u122 (R u121 Z2979 121) 122),(R u1 Z414 1)⟩,⟨Z823,Z2026,Z3608,Z823⟩,⟨(R Z1154 u151 151),(R u14 Z2347 14),Z4112,(R Z1154 u151 151)⟩,⟨(R u14 Z1503 14),Z2676,(R u14 Z1503 14),(R u14 Z1503 14)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z1822,(R (R Z3182 u64 64) u190 190),(R (R Z506 u76 76) u78 78)⟩,⟨Z943,(R u57 Z2070 57),Z3690,Z943⟩,⟨Z1205,(R u63 Z2399 63),Z1205,Z1205⟩,⟨Z1539,(R Z2777 u53 53),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1606,Z2859,(R u65 Z66 65)⟩,⟨(R u14 Z674 14),(R u37 Z1910 37),Z3322,(R u14 Z674 14)⟩,⟨(R u92 Z1032 92),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3923 u12 12) u76 76),(R u92 Z1032 92)⟩,⟨Z1353,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1353,Z1353⟩⟩,⟨⟨(R Z163 u12 12),Z1732,(R u57 Z2924 57),(R Z163 u12 12)⟩,⟨Z776,(R u37 Z1972 37),Z3501,Z776⟩,⟨(R u85 Z1109 85),Z2332,Z3977,(R u85 Z1109 85)⟩,⟨(R u92 Z1435 92),Z2607,(R u92 Z1435 92),(R u92 Z1435 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1785,Z3052,(R u65 Z437 65)⟩,⟨Z894,Z2042,Z3639,Z894⟩,⟨Z1188,Z2358,Z4125,Z1188⟩,⟨(R u14 Z1510 14),Z2683,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨Z528,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u63 Z3226 63),Z528⟩,⟨Z954,(R Z2086 u33 33),Z3756,Z954⟩,⟨Z1225,Z2409,Z1225,Z1225⟩,⟨(R u63 Z1557 63),Z2795,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u63 Z1566 63),(R u63 Z2811 63),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z533 u12 12),(R Z1866 u108 108),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R Z533 u12 12)⟩,⟨Z971,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3816,Z971⟩,⟨(R u57 Z1245 57),Z2421,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z102 1),Z1646,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z102 1)⟩,⟨(R u14 Z687 14),(R u101 Z1936 101),Z3351,(R u14 Z687 14)⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),(R (R Z3930 u12 12) u76 76),(R u85 Z1062 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2487 u108 108),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1750,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z295 u69 69) u78 78)⟩,⟨Z787,Z2011,Z3521,Z787⟩,⟨(R u21 Z1131 21),Z2340,Z4068,(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z469,Z1797,(R u63 (R u57 Z3118 57) 63),Z469⟩,⟨Z901,Z2049,Z3661,Z901⟩,⟨Z1196,(R u63 Z2385 63),Z1196,Z1196⟩,⟨Z1515,Z2765,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z1573 63),(R u63 Z2823 63),(R u1 Z38 1)⟩,⟨Z555,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3306,Z555⟩,⟨Z989,Z2181,Z3825,Z989⟩,⟨Z1288,Z2435,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z118 65),Z1723,Z2906,(R u65 Z118 65)⟩,⟨Z727,Z1958,Z3446,Z727⟩,⟨(R u21 Z1078 21),(R Z2299 u173 173),(R (R Z3936 u12 12) u76 76),(R u21 Z1078 21)⟩,⟨(R u92 Z1421 92),Z2548,(R u92 Z1421 92),(R u92 Z1421 92)⟩⟩,⟨⟨Z402,Z1765,(R u122 (R u121 Z2976 121) 122),Z402⟩,⟨Z811,Z2022,Z3551,Z811⟩,⟨(R u21 Z1142 21),(R u14 Z2344 14),Z4077,(R u21 Z1142 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z2643 u113 113),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z479,Z1808,(R (R (R Z3179 u58 58) u64 64) u190 190),Z479⟩,⟨Z936,Z2056,Z3668,Z936⟩,⟨Z1201,(R u63 Z2392 63),Z1201,Z1201⟩,⟨(R u14 Z1519 14),Z2770,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1584,Z2839,(R u1 Z45 1)⟩,⟨Z660,(R u37 Z1906 37),Z3318,Z660⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3895 u12 12) u76 76),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z151,Z1728,Z2910,Z151⟩,⟨Z736,(R u37 Z1969 37),Z3495,Z736⟩,⟨(R u21 Z1083 21),(R (R Z2325 u105 105) u125 125),Z3966,(R u21 Z1083 21)⟩,⟨(R u92 Z1427 92),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u92 Z1427 92),(R u92 Z1427 92)⟩⟩,⟨⟨(R u1 Z420 1),Z1774,(R u122 (R u121 Z2980 121) 122),(R u1 Z420 1)⟩,⟨(R (R Z824 u76 76) u78 78),Z2028,Z3613,(R (R Z824 u76 76) u78 78)⟩,⟨(R u85 Z1168 85),(R u14 Z2348 14),Z4115,(R u85 Z1168 85)⟩,⟨Z1504,Z2677,Z1504,Z1504⟩⟩,⟨⟨Z512,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z3183 u58 58) u190 190),Z512⟩,⟨Z944,(R u57 Z2074 57),Z3701,Z944⟩,⟨Z1206,(R u63 Z2401 63),Z1206,Z1206⟩,⟨Z1541,Z2790,Z1541,Z1541⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2862,Z87⟩,⟨(R u14 Z675 14),(R u37 Z1911 37),Z3323,(R u14 Z675 14)⟩,⟨Z1038,(R (R Z2218 u105 105) u108 108),(R (R Z3924 u12 12) u76 76),Z1038⟩,⟨Z1358,(R Z2482 u108 108),Z1358,Z1358⟩⟩,⟨⟨Z177,(R Z1734 u33 33),(R u57 Z2925 57),Z177⟩,⟨Z777,(R u37 Z1974 37),Z3505,Z777⟩,⟨(R u85 Z1112 85),(R u14 Z2333 14),Z3979,(R u85 Z1112 85)⟩,⟨(R u92 Z1438 92),Z2610,(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1787 u33 33),(R u63 (R u57 Z3106 57) 63),(R u65 Z443 65)⟩,⟨Z896,Z2043,Z3641,Z896⟩,⟨Z1190,Z2366,Z4131,Z1190⟩,⟨Z1511,Z2685,Z1511,Z1511⟩⟩,⟨⟨Z529,Z1845,(R u63 Z3227 63),Z529⟩,⟨Z956,Z2117,Z3765,Z956⟩,⟨Z1226,Z2412,Z1226,Z1226⟩,⟨Z1558,Z2796,Z1558,Z1558⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z1569 63),Z2812,(R u65 Z19 65)⟩,⟨(R Z534 u12 12),(R Z1868 u108 108),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z534 u12 12)⟩,⟨Z980,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3817,Z980⟩,⟨(R u57 Z1248 57),Z2426,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1649 92),Z2889,(R u1 Z103 1)⟩,⟨(R u14 Z690 14),(R u101 Z1937 101),Z3424,(R u14 Z690 14)⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),(R (R Z3931 u12 12) u76 76),(R u85 Z1066 85)⟩,⟨(R u92 Z1373 92),(R u57 Z2490 57),(R u92 Z1373 92),(R u92 Z1373 92)⟩⟩,⟨⟨(R Z349 u69 69),Z1753,(R u122 (R u121 Z2973 121) 122),(R Z349 u69 69)⟩,⟨(R u14 Z791 14),Z2016,Z3524,(R u14 Z791 14)⟩,⟨(R u21 Z1133 21),Z2341,Z4069,(R u21 Z1133 21)⟩,⟨(R u21 Z1452 21),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u14 Z476 14),Z1799,Z3158,(R u14 Z476 14)⟩,⟨Z903,Z2051,Z3663,Z903⟩,⟨Z1197,Z2387,Z1197,Z1197⟩,⟨(R u14 Z1516 14),Z2766,(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1574,(R u63 Z2824 63),(R u1 Z39 1)⟩,⟨Z557,(R u101 Z1891 101),Z3310,Z557⟩,⟨Z990,Z2183,Z3854,Z990⟩,⟨Z1305,Z2437,Z1305,Z1305⟩⟩,⟨⟨(R u65 Z129 65),Z1725,Z2907,(R u65 Z129 65)⟩,⟨Z728,(R u37 Z1959 37),Z3488,Z728⟩,⟨(R u21 Z1080 21),(R u101 Z2304 101),(R (R Z3937 u12 12) u76 76),(R u21 Z1080 21)⟩,⟨(R u92 Z1422 92),Z2560,(R u92 Z1422 92),(R u92 Z1422 92)⟩⟩,⟨⟨Z406,Z1770,(R u122 (R u121 Z2977 121) 122),Z406⟩,⟨Z812,Z2023,Z3559,Z812⟩,⟨(R u21 Z1143 21),(R u14 Z2345 14),Z4103,(R u21 Z1143 21)⟩,⟨Z1500,(R (R Z2644 u113 113) u123 123),Z1500,Z1500⟩⟩,⟨⟨Z495,Z1811,(R (R (R Z3180 u58 58) u64 64) u190 190),Z495⟩,⟨Z941,Z2057,Z3670,Z941⟩,⟨Z1202,(R u63 Z2394 63),Z1202,Z1202⟩,⟨(R u14 Z1520 14),Z2771,(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1585,(R (R Z2853 u117 117) u127 127),(R u65 Z63 65)⟩,⟨(R (R Z665 u69 69) u78 78),(R u37 Z1907 37),Z3319,(R (R Z665 u69 69) u78 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3919 u12 12) u76 76),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z157,Z1729,Z2911,Z157⟩,⟨Z751,(R u37 Z1970 37),Z3496,Z751⟩,⟨(R u21 Z1085 21),Z2329,Z3973,(R u21 Z1085 21)⟩,⟨(R u92 Z1431 92),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u92 Z1431 92),(R u92 Z1431 92)⟩⟩,⟨⟨(R u1 Z421 1),Z1775,(R u122 (R u121 Z2981 121) 122),(R u1 Z421 1)⟩,⟨(R (R Z825 u76 76) u78 78),Z2034,Z3632,(R (R Z825 u76 76) u78 78)⟩,⟨Z1182,(R u14 Z2349 14),Z4122,Z1182⟩,⟨(R u14 Z1506 14),Z2679,(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨Z524,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z3184 u58 58) u64 64) u190 190),Z524⟩,⟨Z945,(R u57 Z2076 57),Z3752,Z945⟩,⟨Z1217,(R u63 Z2402 63),Z1217,Z1217⟩,⟨Z1553,Z2793,Z1553,Z1553⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2863,Z88⟩,⟨(R u14 Z678 14),(R u37 Z1913 37),Z3325,(R u14 Z678 14)⟩,⟨(R u21 Z1044 21),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3925 u12 12) u76 76),(R u21 Z1044 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2483 u108 108),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z183,(R Z1735 u33 33),(R u57 Z2926 57),Z183⟩,⟨(R u14 Z780 14),(R Z1983 u167 167),Z3506,(R u14 Z780 14)⟩,⟨Z1128,Z2335,Z4054,Z1128⟩,⟨(R u92 (R Z1441 u76 76) 92),Z2613,(R u92 (R Z1441 u76 76) 92),(R u92 (R Z1441 u76 76) 92)⟩⟩,⟨⟨Z459,(R Z1788 u33 33),(R u57 Z3111 57),Z459⟩,⟨Z897,Z2044,Z3644,Z897⟩,⟨Z1191,Z2369,Z4141,Z1191⟩,⟨(R u14 Z1512 14),Z2692,(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨Z530,Z1851,(R u63 Z3231 63),Z530⟩,⟨(R Z957 u17 17),Z2135,Z3769,(R Z957 u17 17)⟩,⟨Z1228,Z2413,Z1228,Z1228⟩,⟨(R u63 Z1560 63),(R Z2802 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2690079 ok2690079)
