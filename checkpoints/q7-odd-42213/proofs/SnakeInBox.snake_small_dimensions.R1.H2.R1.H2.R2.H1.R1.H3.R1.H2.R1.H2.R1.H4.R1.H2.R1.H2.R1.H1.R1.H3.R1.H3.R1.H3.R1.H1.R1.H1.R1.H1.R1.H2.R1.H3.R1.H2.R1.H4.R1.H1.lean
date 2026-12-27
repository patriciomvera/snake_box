import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644735060) (lf 155655) (lf 155655)) (lf 11611185293) (lf 14698586323) (lf 2072701)) (node (lf 43432789811215) (lf 1564851) (lf 53332555767885) (lf 3547567)) (node (lf 14563877013) (lf 1581121) (lf 141302345490593) (lf 3178845)) (node (lf 53330676293657) (lf 1695949) (lf 139104127393965) (lf 11275567132))) (node (node (node (lf 11074117765) (lf 17047683198) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 9002984002601856041108) (lf 1720444884832075870)) (node (lf 10403094675) (lf 35738221977629) (lf 121510733455517) (lf 3195179)) (node (lf 837756402579759250) (lf 1153027620231053472) (lf 1876069) (lf 3506533)) (node (lf 106113677861009) (lf 14832738501) (lf 1657386792662171696) (lf 131951999451166))) (node (node (lf 40133852209159) (lf 97318390276241) (lf 136904298930391) (lf 141304358969585)) (node (lf 99516071190661) (lf 106115557073053) (lf 69825498701911) (lf 3408193)) (node (lf 8117414155484147122316) (lf 97926681079912863791333380) (lf 2040049) (lf 3441021)) (node (lf 125906229502117) (lf 14027448463) (lf 2007267) (lf 16107503728))) (node (node (lf 110512261177481) (lf 12148170899) (lf 9150593986187843240088) (lf 9482770506747171700960)) (node (lf 1253511) (lf 106115691405471) (lf 140202833862815) (lf 3260747)) (node (lf 18144022470673) (lf 13893165191) (lf 1941739) (lf 123154966773776)) (node (lf 11342749833) (lf 123709085573321) (lf 16980549813) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 16644833376) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 1744981) (lf 14020088513050138345532)) (node (lf 927837191354310790) (lf 20938489908) (lf 53332555702301) (lf 3522835)) (node (lf 17044376608787) (lf 106115691421873) (lf 141302345474209) (lf 3375457)) (node (lf 123705863954589) (lf 1794255) (lf 69826572574767) (lf 123155772080156))) (node (node (lf 13221798021) (lf 1450033) (lf 1540282755446358086) (lf 141304358887615)) (node (lf 29139004497941) (lf 68723570810909) (lf 139103322218701) (lf 3178801)) (node (lf 51129237069845) (lf 680003) (lf 1603340847750594596) (lf 3441009)) (node (lf 7084274890716363292816) (lf 15906480269) (lf 132507192107217) (lf 2031651))) (node (node (lf 9739988966106397196292) (lf 106114751733905) (lf 123709622493385) (lf 141304358904001)) (node (lf 117108525670533) (lf 139100905971885) (lf 69825498701855) (lf 3547567)) (node (lf 10551960982613844549658) (lf 117111747289221) (lf 1646761) (lf 3359103)) (node (lf 1026919682631049348) (lf 16040845519) (lf 2056403) (lf 105565196386356))) (node (node (lf 7379454317793767399556) (lf 3557187621) (lf 6241869851) (lf 3162371)) (node (lf 14429708435) (lf 17114341567) (lf 140202699579551) (lf 3375445)) (node (lf 35736342749209) (lf 44535120453641) (lf 68727060930661) (lf 11275534360)) (node (lf 1532077) (lf 132506252353737) (lf 17249018073) (lf 2031683)))) (node (node (node (node (lf 106662426886276) (lf 138553766936676) (lf 106662426886276) (lf 106662426886276)) (lf 7449600047) (lf 1531274456545771540) (lf 141304224522429)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 68725718556701) (lf 3522841)) (node (lf 10404369013426366930962) (lf 106115557105825) (lf 9445746397716005191888) (lf 3490145)) (node (lf 123705863954577) (lf 6241787981) (lf 17114718415) (lf 139648446742556))) (node (node (lf 4764803079) (lf 11215908654132681342992) (lf 14967054551) (lf 1153061709118554302)) (node (lf 46732801122309) (lf 106115557187741) (lf 121510330736797) (lf 3506485)) (node (lf 85837127663781805736280084) (lf 1728707) (lf 15906676901) (lf 3359091)) (node (lf 1351717) (lf 7449731143) (lf 9445818464107209818288) (lf 1597608))) (node (node (lf 110512261111943) (lf 8855301943827497320616) (lf 119311307448473) (lf 141304224751809)) (node (lf 7822122132367603810436) (lf 9298023808194401632412) (lf 52232641437727) (lf 3342663)) (node (lf 12819112095) (lf 1630279) (lf 15369576617) (lf 3473791)) (node (lf 11342766215) (lf 53331750412361) (lf 1728691) (lf 125356405981236))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 16846119067) (lf 3252619)) (node (lf 1761439) (lf 12819325087) (lf 1585320401457348688) (lf 3490133)) (node (lf 53330676293663) (lf 1477224663142154248) (lf 68727060930605) (lf 109961363914776)) (node (lf 3288703013) (lf 8855378520966094717072) (lf 8389615675) (lf 116561655005256)))) (node (node (node (node (lf 10000343173) (lf 16913358972) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 121510599237781) (lf 9445872513899808129212)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 123709890978005) (lf 3522845)) (node (lf 102814874558611) (lf 869299194305052832) (lf 9445746397715736690848) (lf 3375461)) (node (lf 123705863938201) (lf 14027432133) (lf 9372026984762365821102) (lf 13087522846))) (node (node (lf 1368199) (lf 106114751783057) (lf 123709622509781) (lf 141304359002361)) (node (lf 117110136283283) (lf 139100906021021) (lf 1826911) (lf 3178813)) (node (lf 6936696433977169445004) (lf 55531042054213) (lf 1958055) (lf 3219847)) (node (lf 95119098552453) (lf 100949364644900102929432590) (lf 811091) (lf 15033761888))) (node (node (lf 92919001325701) (lf 3959857203) (lf 136904298930329) (lf 141303956250849)) (node (lf 10671562899) (lf 69823216705567) (lf 140202833862875) (lf 3457353)) (node (lf 14966579355) (lf 12027664488512300269574) (lf 16711753897) (lf 85771570872336)) (node (lf 1433767) (lf 62128917192777) (lf 16712114389) (lf 123158187999296))) (node (node (lf 112710479093893) (lf 1098981675319574692) (lf 68725987057755) (lf 3416479)) (node (lf 2214797333) (lf 17114325167) (lf 1585320401457250336) (lf 3424599)) (node (lf 35736342732817) (lf 14564270277) (lf 139104396091597) (lf 16644243480)) (node (lf 12685025453) (lf 5704933395) (lf 16980599003) (lf 138551887888456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 14295916691) (lf 1711436586065690716)) (node (lf 96217938927759) (lf 1564839) (lf 68725987057749) (lf 3383707)) (node (lf 14563877001) (lf 4362592305) (lf 141302345474265) (lf 3277149)) (node (lf 53330676293649) (lf 1679555) (lf 8855504637150434525356) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 139654889193596) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 9003002017000365523092) (lf 1720444884832075838)) (node (lf 1269907) (lf 68723839311925) (lf 123709890928845) (lf 3260715)) (node (lf 981871590655615122) (lf 1153027620096835744) (lf 55531981545509) (lf 3211631)) (node (lf 123705863905425) (lf 15906480325) (lf 1657386792661942320) (lf 16644292638))) (node (node (lf 13745036271621) (lf 132503030833321) (lf 123709622509721) (lf 141304358969569)) (node (lf 117108257235077) (lf 139101174472877) (lf 53332690001951) (lf 3473729)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 1974441) (lf 3473789)) (node (lf 125906229436549) (lf 14966972615) (lf 2007251) (lf 2031784))) (node (node (lf 110512261243017) (lf 1532083) (lf 9150562459341049888920) (lf 9482770506747171569856)) (node (lf 14429659271) (lf 140200686117051) (lf 140202699612375) (lf 3293515)) (node (lf 35736342749213) (lf 7896134315035445444742) (lf 1958123) (lf 16644177936)) (node (lf 792726454291169416) (lf 123709085573265) (lf 16443547861) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 51132995624981) (lf 1711436585126035516)) (node (lf 1187857) (lf 20938489880) (lf 68725987057693) (lf 3375385)) (node (lf 32437673631771) (lf 106115691421857) (lf 141302345441489) (lf 3408225)) (node (lf 106113677910169) (lf 1794243) (lf 13503521126143666798638) (lf 125354795368476))) (node (node (lf 7231862348606289805445) (lf 62126769446959) (lf 188022797295698) (lf 141304358756543)) (node (lf 46731190542357) (lf 68723570745373) (lf 123709890863261) (lf 3211569)) (node (lf 51131384569883) (lf 811075) (lf 1603336999258325028) (lf 3457393)) (node (lf 8264866511433774596240) (lf 5436465223) (lf 132507192107185) (lf 12080971828))) (node (node (lf 92918464454791) (lf 132504104607913) (lf 136904298930389) (lf 141304358772929)) (node (lf 117110136348821) (lf 139100905971869) (lf 69825364451415) (lf 3178821)) (node (lf 10551960982613844549646) (lf 125908377182341) (lf 16712081637) (lf 3383707)) (node (lf 11745435815) (lf 14966972559) (lf 2056371) (lf 13087703092))) (node (node (lf 1155085) (lf 4094074917) (lf 14967087323) (lf 3187075)) (node (lf 1761427) (lf 106115691307167) (lf 8265145767599913156766) (lf 3391829)) (node (lf 53328528793625) (lf 44535120437257) (lf 62129722662989) (lf 98966247473176)) (node (lf 1532079) (lf 123709085524113) (lf 140754200461528) (lf 2031811)))) (node (node (node (node (lf 1089541) (lf 139653278580836) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 1531270608053633044) (lf 9445872513900345131228)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 105180088500219139439820828) (lf 3277083)) (node (lf 87421711769747) (lf 141300197728433) (lf 8302034753247350751392) (lf 3514795)) (node (lf 123708011454623) (lf 6241755205) (lf 17114718383) (lf 11275583518))) (node (node (lf 1122439) (lf 106114751783081) (lf 14564384967) (lf 1153061709118423230)) (node (lf 99516071190675) (lf 139101174472891) (lf 139103053717661) (lf 3522869)) (node (lf 85837127663781805736230924) (lf 1613893) (lf 15369543845) (lf 3252619)) (node (lf 55528894341157) (lf 5302181903) (lf 1007715) (lf 13423149128))) (node (node (lf 84122371432581) (lf 8855234388183685070992) (lf 136903762026649) (lf 141304224686305)) (node (lf 7822230220957885309074) (lf 9298010295745849426076) (lf 69825364418591) (lf 3375433)) (node (lf 14966595743) (lf 47834058006599) (lf 16712081609) (lf 3506559)) (node (lf 1384615) (lf 62127843434569) (lf 1126034062429536434) (lf 16644472884))) (node (node (lf 95117487743109) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 3293443)) (node (lf 1761415) (lf 17114325179) (lf 12986944728738600452128) (lf 3539285)) (node (lf 18143888220177) (lf 1477224663142137864) (lf 68726792429645) (lf 123155503644696)) (node (lf 4094042157) (lf 1728595) (lf 8523833435) (lf 123158724870216)))) (node (node (node (node (lf 11074084997) (lf 16644964464) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 9003002018649834406084) (lf 9335178535360133824700)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 139103322218715) (lf 3440927)) (node (lf 120407060603027) (lf 1153027620231151792) (lf 9445746396616225063072) (lf 3391845)) (node (lf 106113677893777) (lf 14832771277) (lf 1974385) (lf 109961766567966))) (node (node (lf 1630343) (lf 132504104607919) (lf 119311441764553) (lf 141304359002353)) (node (lf 86321931657349) (lf 106115557138605) (lf 53332690034775) (lf 3211583)) (node (lf 8117288054694580748428) (lf 46734143692805) (lf 130857051930790) (lf 3375485)) (node (lf 99517145063557) (lf 14027448519) (lf 811059) (lf 15302197348))) (node (node (lf 110511187370117) (lf 3557187603) (lf 136903761928345) (lf 141303956250817)) (node (lf 1253523) (lf 69823216607263) (lf 123710025162959) (lf 3162443)) (node (lf 12819095695) (lf 118211393167559) (lf 1117024664285675688) (lf 86871082516496)) (node (lf 1368199) (lf 53331750363153) (lf 16712114357) (lf 15772155968))) (node (node (lf 918828891648401540) (lf 1098981675319574676) (lf 53332555816989) (lf 3449251)) (node (lf 1677893641) (lf 17114325151) (lf 1585320401323032608) (lf 3473751)) (node (lf 53330676293661) (lf 14564335817) (lf 139104396091565) (lf 138548666662936)) (node (lf 11879686285) (lf 6107619411) (lf 16980598971) (lf 139651399532616))))) (node (node (node (node (node (lf 1106053) (lf 16644751446) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 14698602707) (lf 1711436586065690684)) (node (lf 113810124972175) (lf 12752142502) (lf 53332555767837) (lf 3178761)) (node (lf 119307817394325) (lf 4362575921) (lf 123709890961569) (lf 3211615)) (node (lf 88521357631641) (lf 1794253) (lf 1957999) (lf 105563585773596))) (node (node (lf 11074183301) (lf 16040452239) (lf 9003002018649834291348) (lf 1720444884831944766)) (node (lf 1220629) (lf 68723839311901) (lf 139103322218709) (lf 3309867)) (node (lf 981886983952621714) (lf 565315) (lf 59930162274341) (lf 3285391)) (node (lf 123708011454617) (lf 13758931085) (lf 1657386792527724592) (lf 138549069316126))) (node (node (lf 40133852209157) (lf 106114751766673) (lf 136903762043081) (lf 141304358969537)) (node (lf 117110136316053) (lf 139101174472861) (lf 69825498701903) (lf 3506497)) (node (lf 1302559) (lf 125908377215173) (lf 2040009) (lf 3506557)) (node (lf 1026919682631073957) (lf 16040714439) (lf 2007219) (lf 16912810108))) (node (node (lf 7379382255801213173892) (lf 1466515) (lf 9150593986187843141784) (lf 9482770504547611443392)) (node (lf 1761433) (lf 12953575599) (lf 140202699579599) (lf 3342667)) (node (lf 53328528793629) (lf 1646665) (lf 2056427) (lf 85772107743256)) (node (lf 10994736881380318609442) (lf 123709085556937) (lf 16443547829) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 139653010145376) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 51132995510293) (lf 141304224768189)) (node (lf 26939175837705) (lf 4228358203) (lf 68725718556749) (lf 3408153)) (node (lf 50029859676187) (lf 106115691323553) (lf 141302345441441) (lf 3440993)) (node (lf 123705863954585) (lf 1925339) (lf 17114734831) (lf 16644276252))) (node (node (lf 1105927) (lf 62126769446957) (lf 188022327492678) (lf 140203773386943)) (node (lf 46732801155093) (lf 95507501207548606221221916) (lf 139103322218653) (lf 3326257)) (node (lf 51131384602653) (lf 1614019) (lf 1603340847750348836) (lf 3482023)) (node (lf 8265006124671624773784) (lf 7449747535) (lf 16175177937) (lf 12886278208))) (node (node (lf 92919001325703) (lf 132503030800529) (lf 123709622493337) (lf 141304224751857)) (node (lf 117110136283269) (lf 139100905906333) (lf 52232909938719) (lf 3227973)) (node (lf 10805829787) (lf 8412670172896167502018) (lf 16711983305) (lf 3408255)) (node (lf 96218610196615) (lf 16040714383) (lf 1859795) (lf 109963242962996))) (node (node (lf 24740957921293) (lf 4094074901) (lf 14832853147) (lf 3195139)) (node (lf 1302663) (lf 140200686117039) (lf 9371950412022486253726) (lf 3424597)) (node (lf 35736342749201) (lf 1477224663142154308) (lf 62129722662957) (lf 105563317338136)) (node (lf 128655344124076) (lf 132506252353681) (lf 2056315) (lf 16913031292)))) (node (node (node (node (lf 4630585349) (lf 2031723) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 12544200348022960848916) (lf 9445872513900345131196)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 105181121531399715726917660) (lf 3326235)) (node (lf 102815008792731) (lf 141300197728417) (lf 9445746397716005191840) (lf 3539297)) (node (lf 88521223381137) (lf 7315497029) (lf 16040714415) (lf 98966650126366))) (node (node (lf 1171591) (lf 97318524493969) (lf 14967038151) (lf 1153061708313116862)) (node (lf 99516339626131) (lf 103916399665309) (lf 9298167940976811344076) (lf 3211577)) (node (lf 88521223397525) (lf 46734412161093) (lf 130307497435301) (lf 3449251)) (node (lf 55528894275589) (lf 7449862223) (lf 1007699) (lf 14228455508))) (node (node (lf 92918464454789) (lf 8855301943827497320592) (lf 136904298930377) (lf 141304224686273)) (node (lf 7822230218758660702340) (lf 1564735) (lf 105785658223678075989245982) (lf 3408201)) (node (lf 10671579279) (lf 47833655336967) (lf 16712081577) (lf 3539327)) (node (lf 11342766215) (lf 62128917192783) (lf 16980582645) (lf 138550545711156))) (node (node (lf 95118293082253) (lf 103915996881045) (lf 1810525) (lf 3326211)) (node (lf 963857191877623942) (lf 140200551866527) (lf 1585320401457348640) (lf 3359063)) (node (lf 35736342732825) (lf 114912455614661) (lf 68726792429613) (lf 125354526933016)) (node (lf 7315365933) (lf 5839167571) (lf 8523833403) (lf 131954818023496)))) (node (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 8117540287063797563540) (lf 9445872510601273245884)) (node (lf 10109185075051814354963) (lf 1548349) (lf 123709890977949) (lf 3522847)) (node (lf 120409073885339) (lf 1153027620231151776) (lf 1859683) (lf 3424613)) (node (lf 123705863938193) (lf 15906513101) (lf 62129856716849) (lf 123155906297886))) (node (node (lf 1122313) (lf 132503030849681) (lf 136903762043093) (lf 141304359002337)) (node (lf 99516339658901) (lf 106115557138589) (lf 69825498701915) (lf 3350935)) (node (lf 8117414157133615939732) (lf 55530236715013) (lf 2040037) (lf 3391869)) (node (lf 125906229469349) (lf 14966989007) (lf 1666398938913718322) (lf 1376363))) (node (node (lf 110512261111941) (lf 1482931) (lf 9150593986187843240136) (lf 141303956119745)) (node (lf 10671562887) (lf 11732417495893935505438) (lf 140202833862871) (lf 3195211)) (node (lf 1318945) (lf 14430052551) (lf 909419) (lf 11275468816)) (node (lf 11342766245) (lf 62127843385361) (lf 16980549861) (lf 16644571200))) (node (node (lf 918828892453732493) (lf 1098977826827436180) (lf 68725718605909) (lf 3482023)) (node (lf 1261025489527668744) (lf 140200551768223) (lf 123710025212065) (lf 3490135)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 139104127590605) (lf 139648178307096)) (node (lf 15906250925) (lf 5839151123) (lf 17114816731) (lf 117661971955796))))) (node (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 14698569875) (lf 1711436586065559612)) (node (lf 113811198713999) (lf 4362510361) (lf 68725987057741) (lf 3375377)) (node (lf 972865490711117960) (lf 11806208975238779502624) (lf 141302345474257) (lf 3318163)) (node (lf 106113677910173) (lf 1695939) (lf 69826572574799) (lf 13087506460))) (node (node (lf 13221666949) (lf 8781505959783715618958) (lf 1761367) (lf 1720444884026638398)) (node (lf 46732801122323) (lf 68723570810925) (lf 123709890928797) (lf 3326251)) (node (lf 1286173) (lf 581699) (lf 1603340847750594628) (lf 3408241)) (node (lf 123708011454609) (lf 14832738445) (lf 16175194349) (lf 1376291))) (node (node (lf 40133852274697) (lf 132504104607917) (lf 136903762043033) (lf 141304358904033)) (node (lf 99516339626117) (lf 103915996946589) (lf 53332689936415) (lf 3522881)) (node (lf 10551960966121102983182) (lf 117111478853765) (lf 2039977) (lf 3539325)) (node (lf 1026915284316102788) (lf 13893165199) (lf 2056419) (lf 17047027838))) (node (node (lf 7379454317793767399558) (lf 1482805) (lf 6241869907) (lf 9482761497348356702400)) (node (lf 1302675) (lf 12953575583) (lf 122609976598687) (lf 3359055)) (node (lf 18144022437905) (lf 40136939708425) (lf 1941613) (lf 86871619387416)) (node (lf 1433773) (lf 123709085556881) (lf 16443416757) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 16644866148) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 1531274456545771588) (lf 139105067180253)) (node (lf 82209907429036952849055752) (lf 94905178124558541550665754) (lf 51132995575837) (lf 3473689)) (node (lf 10404368998033204142098) (lf 141300197744801) (lf 141302345375905) (lf 3473761)) (node (lf 106113677910161) (lf 1053962173398220994) (lf 140203907735727) (lf 138548935098396))) (node (node (lf 1006706695) (lf 62126769446929) (lf 188022797295686) (lf 1153061709118554334)) (node (lf 46732801187861) (lf 106115557187765) (lf 139103053717709) (lf 3391797)) (node (lf 33537050976269) (lf 1630403) (lf 125909316706469) (lf 3539313)) (node (lf 811043) (lf 6375989319) (lf 132507057660081) (lf 1376323))) (node (node (lf 110511187370119) (lf 132504104607889) (lf 136903762026697) (lf 141304224751841)) (node (lf 6641530511650192507012) (lf 7084401006900703232156) (lf 69825364418639) (lf 3227975)) (node (lf 122606352326811) (lf 8412634141899923931268) (lf 16711983273) (lf 3441023)) (node (lf 11745435815) (lf 1712209) (lf 1859763) (lf 123157382692916))) (node (node (lf 42333143965709) (lf 3557072917) (lf 14967070875) (lf 3227907)) (node (lf 14429708423) (lf 140200686117023) (lf 1843297) (lf 3473749)) (node (lf 53328528793617) (lf 1477220814650114056) (lf 68727060930637) (lf 13087473688)) (node (lf 1417261) (lf 8855446076609906966728) (lf 8523849851) (lf 17047249022)))) (node (node (node (node (lf 9463472261) (lf 2031851) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 1531274456545656852) (lf 9445872513900345000124)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 105181121517887267174711324) (lf 3391773)) (node (lf 120407194837147) (lf 141300197630113) (lf 9445746397716005126304) (lf 3342691)) (node (lf 106113677893785) (lf 7315628109) (lf 140203773255855) (lf 105563719991326))) (node (node (lf 11208351879) (lf 132503030849705) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 117108525670547) (lf 139100906021045) (lf 9298167940976811278492) (lf 3522875)) (node (lf 103914654638235) (lf 55530505183301) (lf 1859783) (lf 3187075)) (node (lf 99517413531813) (lf 7449731087) (lf 1007667) (lf 14362673238))) (node (node (lf 110510650499205) (lf 1466419) (lf 123709622395033) (lf 141304224555201)) (node (lf 7822230220957885309060) (lf 69823350956063) (lf 123710025195735) (lf 3424585)) (node (lf 12819095707) (lf 12027628456416746422278) (lf 16174882985) (lf 83572547584016)) (node (lf 11745419399) (lf 62127843418185) (lf 16712114405) (lf 13087801408))) (node (node (lf 112710479126669) (lf 846776247694688404) (lf 53332555817045) (lf 3350935)) (node (lf 1253401) (lf 12819226783) (lf 12986944728738600452128) (lf 3408215)) (node (lf 53328528777241) (lf 114912455614601) (lf 139104396091621) (lf 131951596797976)) (node (lf 11879686309) (lf 6107603027) (lf 17114833147) (lf 16644636744)))) (node (node (node (node (lf 10000375941) (lf 16913465468) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 9003002018649834406036) (lf 2089087)) (node (lf 1220755) (lf 68723570860085) (lf 139103053766869) (lf 3162411)) (node (lf 102815008776339) (lf 9445602264933595480224) (lf 13060772240729089523746) (lf 3457381)) (node (lf 123708011454621) (lf 14027432077) (lf 1657386792662171728) (lf 125354929586206))) (node (node (lf 13745036271623) (lf 106114751766697) (lf 123709622509769) (lf 141304359002305)) (node (lf 117108525703317) (lf 139101174472885) (lf 53332690001999) (lf 3375425)) (node (lf 8117414157133615939724) (lf 55531042086981) (lf 1876137) (lf 3416479)) (node (lf 99517413499013) (lf 16040730831) (lf 2056437) (lf 1925288))) (node (node (lf 92919001391241) (lf 12550840499) (lf 8265118743802991411352) (lf 141303419248833)) (node (lf 1302681) (lf 12953575611) (lf 140202833862863) (lf 3244363)) (node (lf 18144022470681) (lf 14430101703) (lf 876643) (lf 98965710602256)) (node (lf 11879653541) (lf 62128917192721) (lf 16980549845) (lf 138551351017536))) (node (node (lf 918828892453707908) (lf 1098981675319459988) (lf 51133398294557) (lf 3514795)) (node (lf 10805780629) (lf 9371810785588751483038) (lf 123710025179297) (lf 3539287)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 139104127590573) (lf 86871887822876)) (node (lf 12684992677) (lf 14430150867) (lf 17114816699) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e321bdc37b07dd 0xa74150861b0966 0x9dc2e2827e904b 0x31c0df82c704ef) (w 0x31c0dd827684ff 0x20a62f78624904f 0x103a415c3f50855 0x1d0437786030b6a)) (q (w 0x1c7438f867b0cfa 0x19ee2b483390a5a 0xb8e17182ed03d9 0x1c6a33ec5b50c49) (w 0xe9403d482d8e7e 0x18742df8618905f 0x1876261842e8c33 0x1bd2418c2bd04f5))) (q (q (w 0x20d636988338e96 0x1c2c41bc73f0e79 0x13d441dc6031073 0x20fe2b98487107b) (w 0x107c2bb8027069d 0x177c2fc86130836 0x28409045778802 0xa4c09240a1826a)) (q (w 0x1a2a09ac13b0286 0x1072420c42b1066 0x107a20ec4250b86 0x10962ef86130b92) (w 0x210e2ef85f70c25 0x1d22422c3f50821 0x212639d88478e96 0x134c425c6070c4a)))) (q (q (q (w 0x20dc393484d8bde 0x176c2f0881e909f 0x194432787d890a3 0x202c32e87de8fb3) (w 0xbac0f647d98fb2 0x116c3f842e185c2 0x114440042eb88a6 0x1fca175c2eb0fee)) (q (w 0x1fda3f8c45b08b2 0x1fc63f8880908ae 0x1de43b884550ee5 0x1cfc34b47f38fe2) (w 0x17dc31f86168d2f 0x1bd43a586e890a7 0x1e8c0c987dc90ab 0x1cc42de48579012))) (q (q (w 0x1cfc36045bd8d06 0x191431c87de8e63 0x208c32887e090b3 0x1ce436e485990b2) (w 0x1ed422687b890b7 0x217e2fb861690bb 0x1d24430c74b0e11 0x13e2431c4f90e93)) (q (w 0x1c4427c48658e12 0x1f7233fc6c50cfe 0x216440f88210c7e 0x219e2c6863090b3) (w 0x1baa434c5b90a55 0x21b6385886b8e7e 0x13ea430c8610de9 0x21be37586790e16))))) (q (q (q (q (w 0xc1a388c7130e21 0x17bc310467f8cfe 0x21ce2ea85ea90e3 0x1882376c7350dd9) (w 0x21de21488758b6a 0x203243cc8630c49 0x18523fdc7fb08ae 0x18f442f480d8bee)) (q (w 0x21ee11f81ec90bf 0x21f62ea85df1001 0xdfc35287070dc5 0x17543e946e383ca) (w 0x98413d487f8bc2 0xedc43b48818172 0x92c18d43b38766 0x220e0db827690ef))) (q (q (w 0x1784442c2bf0c2d 0x79433b86a6910f 0x21b420946a78dca 0x185a444c3f509f2) (w 0x7b2445c2cb0bc2 0x177c20f488d8bf6 0x97413d488f8966 0x224e0fb81ec9123)) (q (w 0x42357c73f0d5d 0x1cb437747eb8fd6 0xb2c13d48958e3e 0x226606585df112f) (w 0x105a44dc2f303d9 0x1c4c378489d90de 0x140628086168de3 0x6160cc81850f39)))) (q (q (q (w 0x11ca44fc5f30c49 0x1a940f248a18bf2 0x177c252885e8d4b 0x228e2e2861290bf) (w 0x46e203811b08e5 0x41a203c24b0641 0x42452c197017a 0x130c44447998f32)) (q (w 0x9742f08896914f 0x38406d8010912f 0xb1419147ef8fde 0x1cd43a048a9832e) (w 0x22b642486049157 0x86e10d82130631 0x41a398c7310e79 0x5c43b3473d8176))) (q (q (w 0xdfc42d8722915f 0x1cd437c458b8b16 0x1b5a458c74f0e47 0x22d638688b38e6a) (w 0x22e627c88b786e2 0x19ba45dc5f70c5d 0xb240f648bd8e66 0x22fe13d82b7856e)) (q (w 0xdfc00188bd0dbd 0x20ee41d84f0917b 0x1b7a460c8390c0d 0x16cc29448c38e66) (w 0x231e12e827c918b 0x2326375873f0da9 0xae615c82cd03d9 0x21e2166c7490c49)))))) (q (q (q (q (q (w 0x19d243cc2d70992 0x16e429346758cee 0x1bac38d840f0cef 0x98c2e946798cf2) (w 0x1bf638986fc8dd7 0x225a389c0b5112d 0x2bc20848cb818e 0x17bc30348cd890a)) (q (w 0x23461ec84f8919f 0xc72469c83909f5 0x21b427a48d585be 0x235e1ec84fa90db) (w 0x13d246cc0ad1089 0x218427a48c19182 0x17fe2ff81ec91b7 0xb82348c6810d21))) (q (q (w 0x61c19183210582 0x237e1ef84f891bb 0x1e0a470c339081d 0x1bb43a048e38156) (w 0x19c4337800291cb 0x19c614e86068cdf 0x9e2473c3950c05 0x196c3d648e984ba)) (q (w 0x23ae3dd85690f82 0x4fa476c5690f81 0x1a0435948ef822a 0x1ace0e088e88d03) (w 0x180c478c8e50821 0x23d62d9852691e7 0x7b236fc6df06fd 0xad40f648f7855e)))) (q (q (q (w 0x1f6c3c282b5858e 0x1cc6398860a8fb7 0x1caa47cc5b50c0d 0x23ee387872b8e5a) (w 0xdb247ec4fb0b4a 0x9413d48ff8672 0x240e0ff827a9203 0x238a36cc72d0db1)) (q (w 0x1c40a148e3815a 0x16de2db8624920b 0x1a32483c4771179 0x19a4001490990d6) (w 0xb9c18c46698cd6 0x17fe2b285fe8cd7 0x10b2484c9090821 0x1a0e37486830dea))) (q (q (w 0x22fa485c5f70c61 0x218427c48bf84ba 0x13043e3490d885e 0x37c3ca490f8f6e) (w 0x244e24287809223 0x264048839f07dd 0x121443788cc873f 0x15a4301486f87ea)) (q (w 0x15c41538604922b 0xdfc42d87048ae3 0x87404844d589aa 0x216e03181068e0b) (w 0x8bc183491788b6 0x246e3a289149233 0xb4247bc2bb11ed 0x239420741ff83fe))))) (q (q (q (q (w 0x189248ec3390c16 0x181a48fc4d305ae 0x2bc248884511ca 0x87404449218552) (w 0x249604f80d09247 0xc74191824505c5 0x24a622085ea924f 0x1042495c3dd06e1)) (q (w 0x434371492d8922 0x112c2f5410b8216 0x24c632e892f8bb2 0x85417f81e904a1) (w 0x79c0f482fe9267 0x1c00280f4926b 0x24e62e28284926f 0x94a49dc59303d9))) (q (q (w 0xc8418e821903f2 0x104c4648372927b 0x1814455871c9193 0x136c21b48ab8a5a) (w 0x7e415881ec927f 0x25060cf8321063a 0x974480c90111d1 0x101426b84369287)) (q (w 0xce44348412928b 0x251e07587ea90d3 0x252619181f704ed 0x252e17484dd0c65) (w 0x10424a6c4d31041 0x23da42ac82b10aa 0x7b24a7c2bf1032 0x18ca4a8c2b10582)))) (q (q (q (w 0x1a4407e495389c2 0x242648480fc92ab 0x23c624888f10c0d 0x256605589578bde) (w 0x7a412f81c704f1 0x25760d8827692b7 0x9f2394c7350e51 0x257e06081070036)) (q (w 0xc8419182e512a1 0x7b44a888d492c3 0x23564b082470476 0x258e25483e50a35) (w 0x259620a88e50c11 0x1c722b9c33f0ae6 0x2254293471d8e6a 0x259e02d873c912b))) (q (q (w 0xa124b4c5690c09 0xba4318896b8a72 0xce42b488aa92db 0x208c26987a49157) (w 0x1cb438f4807900e 0x9ec14881fe8e3f 0x1ca436b41ff84fa 0x1ca610983208daf)) (q (w 0xc74191824505c1 0x25be2e5827a8e5b 0xb7c172824703d9 0xa124b8c31d0646) (w 0xb7c0f6497383b2 0x25de08a829a92eb 0x20aa4bcc33306f9 0xba4142497b9162))))))) (q (q (q (q (q (q (w 0x25fe199852a92fb 0x260600c801b04ed 0x252a4aec0a512b9 0x185440c494b8c96) (w 0x7dc0f685650ac2 0x15964a788e90646 0x108240cc2151125 0x213c2d24893818a)) (q (w 0xa74456484f8c06 0x17042e78278929f 0x26161ee83729307 0x261e2e085cf04f9) (w 0x42a33ac6750005 0x584098813300da 0x213e2f7884e80db 0xa124c4c23b11ed))) (q (q (w 0x23da394c2e50e52 0x262e191832105ca 0x161c1e987270b3d 0x11f438d837f0e7e) (w 0x15a433d852d091a 0xb5c426467b8672 0x1cfe17c889a8e37 0x21362f281c304f9)) (q (w 0x103c094c1290291 0x1cd4374869b0826 0x10ac37a86f90e96 0xa1237ac3f50672) (w 0xbe431886f9843e 0x240c13e47358bee 0x240e2c286369137 0x1c6a4bcc9790fed)))) (q (q (q (w 0x1b1a38dc2a50922 0xb5c18346c78d92 0x263e16a8284931b 0x10aa4c8c3dd0b49) (w 0x22c6269891f1162 0x7dc12849938bde 0x97439a82b683ef 0x265e2ff8630932b)) (q (w 0x26662ed865d0bd5 0xc824acc3f512b1 0xa124cdc19305c2 0x129420f499d8072) (w 0x268625c8514933f 0x268e16182b303d9 0x242a4d2c0af1259 0x18c210cc9a30432))) (q (q (w 0xfd442a49a78b96 0x15a4398830690ab 0x26a62f788aa8e63 0x20a234ec6c90d39) (w 0xa7c35348ad915a 0x19ee2f788ab0cf6 0x247a353c4751341 0x163c2ff49a18bde)) (q (w 0x18ca4d5c6350c66 0x230c36649ad85aa 0x25c2366c34106fe 0xc8a461c98b1312) (w 0x20a24c4c2bb048e 0x8040e3498b89a6 0x8c41749af8042 0xde01b8922905f))))) (q (q (q (q (w 0xd321b1c32f06c5 0xcb41a7434d865a 0x16662b18598869f 0x23a22b0c5610b05) (w 0x176c46345838bb6 0x20c605e8830918f 0xd62192c3250681 0xc9c1ab4341864e)) (q (w 0xd662af851e86af 0x1cb228fc5e71125 0x12342b9455f831e 0x15de1c585768ae7) (w 0xeca396c5df1049 0x178445f43b3899e 0x8661898218904b 0xa339c6730005))) (q (q (w 0x1a2404e40038cda 0x19b634f81e4813b 0x792344c6a103c9 0x1adc14741e58d46) (w 0x1a7e36d837e851f 0xdfa350c6dd06fd 0x1b941bf46a38dc2 0xee637383b886ff)) (q (w 0xee21acc71706b1 0x1b2434c43b98e96 0x276364809c8d33 0x19b2147c6c9051d) (w 0x1cdc34f466d8e6e 0xe39c80028d3f 0x1a82344c7390d11 0x1ccc36746a18e72)))) (q (q (q (w 0x79639281e48d6f 0x19ca351c7250d45 0x1af434a46738e0e 0x1ab635e86ac8d2b) (w 0x421c3c3870021 0xcb400843318662 0xcbe1978010865b 0x421c1c3830021)) (q (w 0x1ec4008438b8716 0x1b263f380108d7b 0x42367c7e30021 0x1fb400846db8fae) (w 0x1b863b780108dbb 0x42372c7e50021 0x1e1c00846e78f96 0x3e007838e8023))) (q (q (w 0xe3a004c009071d 0x176c4a1400d801a 0x6be0d78358871f 0x21e21acc3850aed) (w 0xc2410c457782e2 0x38406d86da8433 0x226c00d81c68613 0x3c3f5470784fa)) (q (w 0x1c5e40b8009001a 0x1c9607080db0659 0x1cce07080db0fd5 0x185a39bc1ff0509) (w 0x1d2e2b08739840e 0x107c20e83a30b92 0x109625284250bbe 0x9f212ac21504a9)))))) (q (q (q (q (q (w 0x26423b7c1bd04c2 0x19ba3c3c22f0ad2 0x10ac21783fd06aa 0x1ec60dd827c87fb) (w 0x1f5e2f087cb84ba 0xe8c3a5c74b0c25 0x36c35e47e38836 0x36c37347e581c2)) (q (w 0x159c39646e781c2 0x8e412289748e5b 0xc823f3c323063a 0x268c11c87ed85ca) (w 0x88404848798fce 0x9413c4893842a 0x50a45fc95b04be 0x180a491c277135e))) (q (q (w 0x20b441b85290b66 0xfe41fb88bc9287 0x256e0558416917b 0x186430b81fd1119) (w 0x176421e85ea911b 0x26462fb863292eb 0x9ec0128203038d 0x186430b85cb04f2)) (q (w 0x97c45f827a9363 0x91411c81ec917f 0x26d616a83189367 0x26ca25ec4bd113d) (w 0x1d2427a489f917e 0x26e607887a2936f 0x21ac423867d0821 0x26ee27a870b0e12)))) (q (q (q (w 0x185a4dec4e30e2d 0x32c20f49bf8bf6 0x270e36b83729383 0x15e03880570135) (w 0x18924e2c63f1321 0x17bc4b449c785b2 0xab635c82ac9393 0xc8c18c82e90cc1)) (q (w 0xe94011834e8d73 0x23f61ec88fc9397 0x188a4a3c0f3128d 0x2032106c20d041e) (w 0x15ec17149cd8c7e 0x274617d8990939f 0x1e3a356c6ad06fd 0x22423c7c2bf057a))) (q (q (w 0x23a24e9c5e1057e 0x14b24eac5e1057e 0x18924ebc393072e 0xe5c29349d98bea) (w 0x200e2f3880293b7 0x108a4eec1110291 0x7cc30249df87fe 0x23d430249e18aea)) (q (w 0x2796014832c93c7 0xdca4e0c3ff1381 0x23144f049e787b6 0x163433345758aea) (w 0x200a4f4c6330c6e 0x61c09248038bc2 0x10841d084b693d7 0x27be45f81ec93db))))) (q (q (q (q (w 0xdca4f8c2e50635 0x27ce27c88b5916a 0x13ea4fac29d119d 0xfdc20748b7916e) (w 0x27be15b89ee93ef 0x26aa4fcc5fb0c35 0x265a4fdc64905c6 0x1924123823b05c6)) (q (w 0x27f61af853a932f 0x179c15e80cb1121 0x10841d0834e93ff 0x1c05c8a01883e) (w 0x26de4db88289407 0x232c16581c711d1 0x23a41c781c6940b 0x17bc4604a078bb6))) (q (q (w 0x26ea505c4c91413 0x107a4ddc4850156 0x2032506c3ff087a 0x27942104a0f8c72) (w 0x15a42d24a11918e 0x28561e286369427 0x7b250bc48309e9 0xc6c50cc2470476)) (q (w 0x28760cd83229437 0x287e46085ed0c61 0x9da45ac8b509e1 0x8f404b4a21857a) (w 0xd6c2738436847b 0x23a416580d089cf 0x13d2511c5db118e 0x1d243104a258e22)))) (q (q (q (w 0x1dc0a1474989ea 0x15e4257884280ef 0x28a64ca8a06944f 0x9ea515c2f712e5) (w 0x160a516c0cb056a 0x265451486150406 0x28a62ed86390bee 0x26c049808303ed)) (q (w 0x12e450f41f7935e 0xaec47b89fb0b1e 0x286a4fdc31b053a 0x11c4f348bf917e) (w 0x1ed44e0878093cf 0x286e1d1834e9383 0x287e04c8017012d 0xd8a517c1cb0509))) (q (q (w 0x10d601d83c3086a 0x2302518c0a30249 0x2f444b4a338986 0x5dc245883c946b) (w 0x5fc1ed84f8946f 0x26400b807e9473 0x193c4394a3b812e 0x25a418285a090e7)) (q (w 0x1c6c3e343058ad2 0x28f632786430f8a 0x108251fc6430bd5 0x3943db4a418bb2) (w 0x29164af87e49487 0x192c17182bb1291 0x291e24888549293 0x1682524c5450f85)))))))) (q (q (q (q (q (q (q (w 0x1402525c6310b0a 0x1164439450189fa 0x293e252841c949b 0xacc4d18a190fd9) (w 0x29343e1497192e2 0x1f1c38d87b694a3 0x1f0238dca3f1252 0x1bbc2a0872b0f0e)) (q (w 0x290c0578491108a 0x176c2eb87ab0f76 0x29243d984590e36 0x6343c98a510f8a) (w 0x68c3ae81990f02 0x1c6e3e181a50f5a 0x1c6c3da892f0f85 0x294e29e87ba8e37))) (q (q (w 0xc1c360883712d2 0x1f042f782d7045e 0x295632186590f8e 0x1eb4152871b0f86) (w 0x6943c987810eba 0x5740c681990346 0x1e4a38dca510f8a 0xbe44b94a5781be)) (q (w 0x176c12e8a4494b3 0x1052522c4590f56 0x1d04376871d0cee 0x1e1a52dc4910c16) (w 0x1f024e1c3dd1386 0xce44e18a5d8a82 0x24bc2eb87b50f76 0x1d740b68a550bd6)))) (q (q (q (w 0x295622c803d00a6 0xce452fc56913c5 0x1c7c3a287bb0f82 0x1bbc37885d70a82) (w 0x124451e88450bd6 0x2ec06187810f6a 0x1e4c52a8107014a 0x1f9407280df0f6e)) (q (w 0x1f0c22c8a450546 0x29443e28a490f66 0x11d428a48458e36 0x20ac3538608947b) (w 0x149c29685b304d6 0x1bc4419871f0e8a 0xfd420986e90dde 0x16e44b246a78672))) (q (q (w 0xaa452d49658b66 0x38c35e80bb0f02 0x176c3d586a70f6e 0x41c2f580a5013e) (w 0x1c6c2ad84590cba 0x1f042b488450f5a 0x1eec19c8a510f8a 0x1052071ca490f66)) (q (w 0x149c2da87210de2 0x1f9220ac9650c12 0x217408386098186 0x1c6c27780e30f6a) (w 0x19742eb85ea81c7 0x1f0c42287ad08b2 0x16344cb40e381c6 0x1c6e2a087c28d4f))))) (q (q (q (q (w 0xd5400140e381c6 0x1b64209836f014e 0x20ac37b86fb10d6 0xce43f283f50026) (w 0x17ac3d585d70f76 0x1e9c14589990d6a 0x134c01e80f70f5e 0x1e4c3e1865d08b2)) (q (w 0x29243d980e301be 0xe52188450f5a 0x16fc2e2864b12d9 0x1eb43e18459147e) (w 0xe00187c7108a 0xc3da89310f85 0x17aa001c8450f5a 0x20fc3dd40e38c8a))) (q (q (w 0x1b7c2ef85e30f8a 0x16d41f983fb0842 0x10bc1fe842b06a6 0x11d427987091066) (w 0x107426183db02de 0x743c987b30eba 0x1edc009805b00a6 0x1e9c07287e501be)) (q (w 0xc3dc87bd0f5e 0x10aa1b7c609020e 0x211638486099066 0x181c41cc83909ed) (w 0x1f042f782a907be 0x1f1c3c0875d0f8a 0x65c0d086510cb6 0x1f1242ec15d01c6)))) (q (q (q (w 0x194442e87810916 0x130c52b4965832e 0x1ee407287b7132f 0xa8c52f4a3f8006) (w 0x29462da842a948b 0x1f1431c87c7123e 0x211c2a087c1148a 0x1c2441688371066)) (q (w 0x217427a87ad0e16 0x57406f87930bd6 0xd2c23a87bb0bb2 0x1ee4520841f0666) (w 0x1f942ec836f0006 0x211427c485d947e 0x264c3e24a4187b2 0x1f04320864d0f8e))) (q (q (w 0x1ecc06f87931482 0x211427a4a41868e 0x107423a87b9108b 0x17642f587ad1482) (w 0xc3dc815d07e6 0x217451f87e506de 0xc3dc85eb12ca 0x290c51f85d906de)) (q (w 0x217407f836e90bb 0x21762618a4286df 0x268c18d85ab1399 0x1f0a2d5c90b0b1e) (w 0x18fc485436f86de 0x259632a89709217 0x41a4b8c48510a9 0x1d7405d89cd80a6)))))) (q (q (q (q (q (w 0x1e4c0b2816f0f02 0x29060ae87e501be 0x19142df85c512d9 0xfd442240e381c6) (w 0x120c07287b7121e 0x17aa071ca4101c6 0x1f144b6c5d50ca2 0xc3dc87c301c6)) (q (w 0x241a071c36f0f6a 0x222420780a70902 0x21ac29e87bb0672 0x2434385835306aa) (w 0x1ef43d787a709f2 0xcec453488987ea 0x20aa444c8890162 0x241e37488a79066))) (q (q (w 0x104c19c854b0f75 0x14c3f24a4587ea 0x65452280a5020e 0x1f0448388cd0f02) (w 0x22241ed83d90eba 0x26343e3488987ea 0x17ac3e08639045e 0x290a522c5d50a82)) (q (w 0x1f0c1b787b51112 0x1eb400187b902e2 0x190447640e381c6 0x17bc41b87c70c16) (w 0xdbe27a88c10e16 0x38c444c5450f65 0xc3dc885d0f86 0xf7c2d240e394ae)))) (q (q (q (w 0xc8c3ae822910bb 0x2112476c7bf124e 0x1edc3c983f50986 0x295607280df1482) (w 0x225c52a84830f89 0x2f43da80030f72 0x227252dc0e30f56 0x121452a4a5f8672)) (q (w 0xc3da87b90f02 0xb8c18e4a5594b6 0x11d44224a5b9312 0x147e28f841d07e6) (w 0x29862f380c51121 0x14ce0148533038d 0xa43db84c30a3d 0x29043f280e50f26))) (q (q (w 0x1ee412e827d01be 0x29542f380c50006 0x71a071c0e30f56 0x9f444d85d30a5e) (w 0x14be01981068a3f 0x290646085b51089 0x116e071845b0f85 0xc9633486cb0649)) (q (w 0x1c22365c8d30c15 0x22344b048d3914e 0xb943e186510baa 0x295616281970f7e) (w 0x7ec12980710fc9 0xb1418c81010286 0x10042114a63832e 0x4f4011845d024a))))) (q (q (q (q (w 0x1f9407280df0286 0x298c0f5810101b6 0x65c162831d0ca2 0x298e072845c8fcb) (w 0xc7432887e50bbe 0xb140cb859b14aa 0xc743288a628fcb 0x1f9425982c5032e)) (q (w 0x1ad44ec868894ab 0x211c31385890516 0x13240f784f10e12 0xba43c981ed0f8e) (w 0xb5417382e505be 0x1efc3f2847514aa 0x38c07b87bd0f4e 0x116c3d983d90602))) (q (q (w 0x1592145c0030f72 0x21fc32889d3020a 0x180446687c30f56 0x1c2c43582e505be) (w 0x13e438488470cfa 0x1e4c26483d902ca 0xba43e382d505ce 0x159622987c2820b)) (q (w 0x41608287e58f6a 0x243a4ecc10113a5 0x1c2c27884b91322 0x27643d588cd10d6) (w 0x111c32887b707ea 0x15943da84850f86 0x38c1458781020a 0x1ee422d87b307b2)))) (q (q (q (w 0xff436f41058006 0x103c19c8a528517 0x13c4385856590d6 0x1ed44cb83f50906) (w 0x1f0c22384530f6e 0x1ee41ec81050f8a 0x116c3d980e30006 0x265e2f3827a820b)) (q (w 0x416082871b0f81 0xbbc3ae816f0f25 0x5743df831d124e 0x1f1c4bd8624924f) (w 0x19e24ecc5ed0bee 0x1c2c29e87bb0672 0x13c41ec8a5c94ab 0x159c23a8a5514c7))) (q (q (w 0x29562ea86150c2e 0x27643e382d714ad 0x1edc3da8a550bee 0xc3dc844708a6) (w 0x1eb422d87b301c6 0x1c9a4ecc7c3020a 0x1eec2cf83390cf2 0x7b43e0857f07b2)) (q (w 0xbf423a85850b4e 0x185c317856705ea 0x17dc50786330f26 0x1edc48787b50986) (w 0x1efc22384530baa 0x1ee44ec87c30972 0x116c3d980e30006 0x169e0bd886e85eb))))))) (q (q (q (q (q (q (w 0x18be209826f0a55 0x1e4c419817110c9 0x18ba432c0df0856 0x2192317c86b105a) (w 0x243c3e083f507b2 0x18e432687b70f6a 0xbd43e1844708a6 0x1ecc07180030f72)) (q (w 0xbd608287ad08b6 0x21be0b884c309f1 0x18e43c982fd0c65 0x12e448784c30bee) (w 0x14f422e42fd884e 0x116c21380e30812 0xbf443249d98006 0x238424287810572))) (q (q (w 0x1efc43589d90f76 0x38c204845d05ea 0xf6408287ad084e 0xc3dc845b0f66) (w 0x1c2c4378a5685eb 0x116c3d983d905ea 0xc3dc81050f5a 0xc204845d14ba)) (q (w 0x1f94213845b01c6 0xfd43f2410581c6 0x41652180e3020a 0xbd604182130121) (w 0xfd42b2870b14c5 0x1edc22987b50906 0x1f143e180e3088e 0x1ee422d87b3020a)))) (q (q (q (w 0x28b2001ca3f0006 0x122c3da878114b2 0x6043df84f50906 0xa1c3d585db04ba) (w 0x1c2c00187690f86 0x11d424589c081c7 0x3b44f28422820b 0x10ac3c983f301ce)) (q (w 0x38c3e385ef123e 0x32c4638a0d0f6e 0x13d423a848b0f02 0x1c2c3a68a170f6a) (w 0x1eac2ed81810dee 0xc3b487c3050e 0xbf611186f881c7 0x264c223ca2b0f25))) (q (q (w 0x14cc211445b84ba 0x1f962ed88c70df3 0x1f1c3f283f308b5 0x9743df8a2d1136) (w 0x1e040658a0d0f6e 0x1eac2ed84750916 0xc3b487c3050e 0x54c010813a88b7)) (q (w 0x18dc07a86bd02b2 0x75c37c85c90806 0x231c22d82f9050a 0x11d40658a0d1136) (w 0x122c3c08a2d05fa 0x1eac12e85db0f7e 0xc3b487c3050e 0x9744fa827a82b3))))) (q (q (q (q (w 0xa1c3d587c30bb6 0x116e3e380030ed2 0x32c3c082a5119d 0xa1c3d587c708b6) (w 0x1af222dc0030ed2 0x28ca37cc09f019a 0x1edc3c988450b6a 0x18c23f2c0eb01ce)) (q (w 0x15a42f687c10c82 0x70c3dd860b0c0e 0x9ec14e87e50d7a 0xa140eb86f9118e) (w 0x60417e845b05f2 0xa1c3d585db04ba 0x20dc00187690f86 0x219a0ebc15901c6))) (q (q (w 0x1f1c2b487c10c82 0x1eec14a88cf0c16 0x226c0ff884d03da 0x1804180838f019a) (w 0x9745168781054a 0x1af214ac5db0f7e 0x1e0415281810fca 0x176c3df825d145a)) (q (w 0x20dc0ac81d7052a 0xa1c3d587c301c6 0x1d7214ac0030ed2 0x8a4046c08d0122) (w 0x1a44035830701fa 0x29438a81330d8e 0x6b416a81ff09ea 0xd40768033050a)))) (q (q (q (w 0x60427782950072 0x56407186970c02 0x75c5168781054a 0x176c3df830104ba) (w 0x1da43e182870f56 0x226c39f41598006 0x262c20887c7014a 0xa143c983f505aa)) (q (w 0x3cc01c80ed0f6e 0x1eac2ed825d0f7e 0x38c43587c3050e 0x285c38488470906) (w 0x1da40c081590f6a 0xdbc31841d78006 0xad442682fd0f76 0x2ac07587810d7a))) (q (q (w 0x1cfc41584110f6e 0x181c3e385ed0b6a 0x9ec44d829d119e 0x1eac2ed825d0f7e) (w 0x20dc43587c3050e 0x1c24419848301c6 0x6040ac87b5142e 0x7fe0eb80030ed2)) (q (w 0x1af42da8671071d 0x7fc052809f0822 0x21ac3e182870f56 0xc3b480e3106e) (w 0x75c0ac87b50906 0x1e0405a86bc81c7 0xa74152838f02b3 0x29420885b50c0e)))))) (q (q (q (q (q (w 0xc1c0d6808c83af 0xb5417b8221042a 0x236035803d0602 0x11c52284450f65) (w 0x1e4c0d680910eba 0x84c41587b701e2 0x2360468285043a 0x3f4099803d00d6)) (q (w 0x1b1c34886991066 0x2ac27a87150e12 0x225c3c0818109de 0x97413d82b7053a) (w 0x38c3e287bf0bb6 0xa1c3d587c30602 0x28320ffc0030ed2 0x147a10ec9750c22))) (q (q (w 0x21141f984230052 0x8743db86110c1a 0x111a14ac5db04f6 0x1f1c42285b5123e) (w 0x1c244238295132a 0x1efc15b88c709ea 0x97413d821d0f6e 0x6040ff87b50bb6)) (q (w 0xa1c3d580e30f8a 0x7fe00187690f86 0x108c2018a2b01e9 0xadc44d88c70a66) (w 0x97413d821d0f7e 0x1f0c14387ab0bb6 0x12143da80030ed2 0x225c3c081ff08ea)))) (q (q (q (w 0xc3b482870f56 0x4ca10ec0e30f8a 0x1a6441980fd011a 0x1c5438486c70d22) (w 0xa7415b848509ea 0xe3c00c801f0f02 0x60427787bf1196 0x1f14180825d0f86)) (q (w 0x1be43da80a501c6 0x1da414387ab043a 0x27c35e408d8006 0x2672046c21d011a) (w 0x3b449a421d84ba 0xc043df8a071452 0x288c13a853d043a 0x1f1414387ab0812))) (q (q (w 0xc3b487c301c6 0xa56046800b000a 0xa5444b891303fd 0xc3b482870f56) (w 0x1d720ffc0e30f8a 0xdbe1ed82958132 0x231c44d853d038d 0x1f0c04680050bb6)) (q (w 0x1da414387ab04ba 0xf7c14a41c78006 0x265430b4295879e 0x111e2ed85f70c72) (w 0x15dc38485b50c11 0x24cc14a445b89f2 0x8541b742958b36 0x152c2a989ef0f66))))) (q (q (q (q (w 0x116c1e782950f82 0x1edc3c981ad126a 0x3cc01a80ed0066 0x176c0c084ef0f7e) (w 0x22643e1808d043a 0x38c3e281ff0f6a 0xa1c3d5830104ba 0x2363e380030ed2)) (q (w 0x38c3e287bf088e 0x1da414387ab0f86 0x18e404642958006 0x71c14a84190bd6) (w 0x38c3e281ff0f6a 0x1f0c14387ab0bb6 0x6aa046c0030ed2 0xb1410c807f012a))) (q (q (w 0x11ac1bd88530586 0x13ac01a8033070a 0x54c21880f5126e 0x54e19c895a81c7) (w 0x279c1a9833d0515 0x66c3c9875d0c3a 0x22cc39588ed030e 0x1c24386870f1066)) (q (w 0x1f042b483d909f2 0x1ebc3d389270a82 0x11e400187690f7a 0x1f0c4ba87b7090e) (w 0x2343d6848b0f02 0x25f20e3c4830f6a 0x7fe0ec8593134e 0x71c160895105c6)))) (q (q (q (w 0x1eb424587810f7e 0x17ac22787b3011a 0x1ed43e185d90c8a 0x71e04687ad0906) (w 0x249c18d822911f9 0x1f042b481ff12a2 0x19143df82e90a82 0x151404687ad0f66)) (q (w 0x26aa14ac7c3038e 0x17140d5829b029e 0x93c50c82470b7e 0x296c001831b117e) (w 0x1eb427782e90f7e 0x53e14a8521011a 0xba418d82291495 0x1f042b486030bda))) (q (q (w 0x20dc04687ad029e 0x13d4387872b0e16 0x1da414a878102ee 0x1f0a0a7c1c70006) (w 0x8ec4fd42478c8a 0x182c17685690f82 0x1efc0a7829d11ee 0x13d4123870b106e)) (q (w 0x1da414a878102ee 0x2343d681c70006 0x18c42c687c0829f 0x181c17485690bda) (w 0x53c3d582a90c16 0x13d43858837048e 0x71c14a878102ee 0x2343d680030ed2))))))))) (q (q (q (q (q (q (q (q (w 0xac44d988dc829f 0x1e4c3ae8781038f 0x5ac0bf8177124e 0x8ee00187690f7e) (w 0x53e3e1814f14a5 0x91e16284b310a5 0x165c39a826501c5 0xc8448589910b56)) (q (w 0xb0c4d1821905c6 0x17544b680030f7e 0x8a42d040e38c7e 0x18fc485831b0b0a) (w 0x8662b387c105d2 0x1cac10c89cf0b55 0x214c23a84f50e1e 0x1efc2ea80e3141e))) (q (q (w 0x1f1431f823b09de 0x1f0c04687ad029e 0x27c01c86bc81c7 0xb3427a414f850a) (w 0x185423a85ed0433 0x1d4c0b58a248477 0xb5417388290f26 0x1a2435a8288849f)) (q (w 0x1e9c3a488290422 0x1c24423808d0f7a 0x230441e81f509ea 0xa3407187c70bde) (w 0x13d438488471052 0x38c3e385ef1182 0x1b8c1db81468513 0xfe41fb83950222)))) (q (q (q (w 0x1a743d78411082e 0x13d4385886b0e2a 0x20f40fa81e50d26 0x1e9c3de85ef1182) (w 0x79602380fc8223 0x66c227875d0f66 0xc3b4831d0bd6 0x23ac2908a52852b)) (q (w 0xa7438a8691052a 0xb7408887b50f02 0x20f40fa86890d76 0x20a410887a70f7a) (w 0x93c27a8709108e 0x9b400187690e92 0x230414482a9053e 0x38c3e387c30bde))) (q (q (w 0x1ed42ec808d0f5a 0x1a2435d82dd0222 0x1e9c3a488290422 0x211c3e1808d0f7a) (w 0x20f40fa84f50e12 0x2304136829f0552 0xa2407187c70bde 0x105c07d88b48223)) (q (w 0xfec145424f8672 0x211419e833706a6 0x20cc07d8373116e 0x13d438688b30e12) (w 0x13d44aa87148513 0xa541b3842e852b 0xa2427a87091066 0x149c2b586de8513))))) (q (q (q (q (w 0x21141fe85b907f6 0x22d41b6804506a6 0x1ed44ba87b70512 0x1ecc3e083d9049e) (w 0x14f43dd85450a82 0x22cc08887c50ca2 0x1c34435882d1066 0x1e9c27a870b0e12)) (q (w 0xc3b487bd0f5e 0x4463e1808d0f5a 0x119c29383970dbd 0x10ac1fe83530b72) (w 0x1f143288974849f 0xa2624084870f6a 0x414296826b0f55 0x1f142f7856912d2))) (q (q (w 0x17644ba843d0ca2 0x1f1c04687ad0812 0x1882082c7c301c6 0x104c2da88bd0b0e) (w 0x1edc14481050f6a 0x211c459836d049e 0x21ac41688371066 0x1c3407d8041008a)) (q (w 0x13e44f9870b0e12 0x1ef43d787a707b2 0x2343d680030ed2 0x4443e180e30f8e) (w 0xc6a020c7c314ba 0x119c21540fb83fa 0xd4c1d983b8820b 0x93e42388330b0e)))) (q (q (q (w 0x20cc12781050515 0x1f041ec84f90e12 0x1e9c4ba87b70a82 0x38c3e387bd0f5e) (w 0xcf408883930f86 0x41602083390f6a 0x1c24419824f0515 0xf641ff84f90f6e)) (q (w 0x1f143e0841b08f2 0x414328865b0bd2 0xce419e87b50bb2 0x1e9c02083330726) (w 0x2343d687bd0f5e 0x11d43e180e30f8e 0x1063e18a530222 0x4160cd89b30645))) (q (q (w 0x1060208a490f65 0x161c2c486ad0461 0x25a42cf85a503e6 0x1d343a888370e56) (w 0x9cc3d541118bde 0xc6434085bb057a 0x7c417087470a52 0x8c40f789e103e6)) (q (w 0x1c7c39585a50452 0xc620f9c7ad0f7e 0xa9c17087ab113e 0xa2614e87bf03de) (w 0xa24371828d1051 0x1aac0f9874312d2 0x1e9c2c385890d42 0x4442f7875d0f5a)))))) (q (q (q (q (q (w 0x18843d787bd0f76 0x120c3da85d90222 0xf6441d8479090e 0x1eec47585450f66) (w 0x5fc0ae87bd0f5e 0x1e040b5879301f2 0xc3b4804102ee 0x1f142f7865b0f82)) (q (w 0x1f0c04687ad0ca2 0x1f0c29e80e30f8e 0x38c0e3855e81c7 0x5fc3ae81770f02) (w 0x1da4020816b0f26 0x2343d687bf0006 0x75c01688bc8083 0xcec43588370822))) (q (q (w 0x235c44e870b066a 0x1ef43d787a70906 0xb605283d90302 0x265451481c10b05) (w 0x1efc44d802d0f8a 0x131c38d87c104ba 0x11143d989750f6a 0x17ac02084c30f6e)) (q (w 0x1f0c14387ab0bb6 0x23600187690f5a 0x18d431982fd0bfd 0x25ac31a40e38e7e) (w 0x38c046879305f6 0x97402084b90f7e 0x1da43d682870f56 0xb4444408d8006)))) (q (q (q (w 0x176c44d86f90f6a 0x18e43e2871b0f82 0x3c43db84bf011a 0xbec10e825d0082) (w 0x1eb43e182870f56 0x18da07cc0030ed2 0x10425c85ff0a72 0x1eac17d825d050a)) (q (w 0xc3b487ad050e 0xbec14281d901f2 0x1eb414387ab04ba 0x159207cc0030ed2) (w 0x1c2c14e883711f2 0x120c01688d704f6 0x1c6c3e0825d0302 0x131c04686390f8a))) (q (q (w 0x3e43c985450f66 0xa1c3d585db0082 0xc3b487ad0f86 0x9f444d8532805b) (w 0x10f41ff86f90842 0x1f0c2ed802d0f6a 0x1eb414387ab04ba 0x130c3db80030ed2)) (q (w 0x3cc02080f90f26 0x3e43c984c30f6e 0x3c43c9402d8082 0x2363e3890f0992) (w 0x1e4a016c041005a 0xba417387c70992 0x172c29c897c81f3 0x23432286330c6a))))) (q (q (q (q (w 0xb402084b901f2 0x1060a78890805b 0x1f0a046c25d1202 0x176c3e1402d805a) (w 0x446172897281f3 0x23dc172825d12e5 0xd1420d41c18f7e 0x11c4c241c78892)) (q (w 0x7ce225899883af 0x1e0402380ab01f9 0x5740d3819f0eba 0xb43dc80030ed2) (w 0x1a2c26988a68513 0x1ee40c982890f26 0xce44644295805a 0x2492158c53d0f76))) (q (q (w 0x19743e142cd833e 0xc8a16ec02d0f72 0x1efc16f8819059a 0x97448088e905ba) (w 0xc0e080f91122 0x3e4046802d0f72 0x1b4c1b8408d8382 0x70601d843681f3)) (q (w 0x1ee404681f30f85 0x4ac0a4408d805a 0x1244154884a83e7 0x223419142cd8bde) (w 0x1edc42a829508ea 0x268c22a84410f66 0x2b43df88730baa 0x1ee432e892f0f6a)))) (q (q (q (w 0x1f1c17287c3005a 0x1da404687ab05d2 0x22cc3a742958006 0x11c1ee882906e6) (w 0x41446a875d0f82 0xb343c0819f0582 0x197449787b50672 0xb543e1802d0f72)) (q (w 0xb7c0f682e90f8e 0x2343d582e50f7e 0x1f0c44480030ed2 0x1f12082c7c314a6) (w 0x28f2082c105052a 0x1d3434886790512 0x24bc3da83390eaa 0x1f0c01687b90cba))) (q (q (w 0xa2451e8416852b 0x1d1c3a086910dda 0x197449787b5015a 0x1eac3e1802d0f72) (w 0xa260018769011a 0x9ac31185890cf5 0x1e9c2b48969052a 0x7b40f787bd0f5e)) (q (w 0x17bc17287bf05be 0x24bc3da83390512 0x175c3dd85450f66 0x24a416a88730f8a) (w 0x134c3db84410cba 0xba43e382e70f26 0x1ee404687ab0f86 0x297408284b9005a))))))) (q (q (q (q (q (q (w 0x225420941058f86 0x14b413589e28513 0x1bbc378871f0e8a 0x12444a08780852b) (w 0xce40ec8295082e 0x1ed405687bf0f66 0x4142e28285125e 0x17ac2eb87bb0ad2)) (q (w 0x1f0c01687b90cba 0xc3b4808d0f56 0x1f0c52e87c30a8a 0x15a414a8412820b) (w 0x11543d980ad0672 0x1ed422087b707ea 0x41438d87c1125e 0x1f0c01687b90cba))) (q (q (w 0xc3b4808d0f56 0xfd43418412820b 0x1f0c0828a52852b 0xb060d38878820b) (w 0x1d7402383dd0561 0x1edc3e083f50582 0x1154220871b0f66 0x2b408287c510e6)) (q (w 0x1f0c32e892f0f6a 0x1da43df808d0f56 0x23601687b90006 0x160a082c2c70d65) (w 0x15a40d887c5056e 0x1f043df85270a56 0x1bbc38f81e70a82 0x97444d80a50826)))) (q (q (q (w 0x1eec22a87b30672 0x1edc1fa85eb0a7a 0xa1c3d585db1252 0xb43dc892f0f6a) (w 0x1da404687ad0f86 0x188c3e342b18006 0x161418287c51452 0x14741a882830a76)) (q (w 0x1d1415885b3052a 0x1bbc37888470e56 0x226c05284130dd2 0x1edc1fa825d0f7e) (w 0xce42a087c11252 0x11543d9853d0f76 0xa1c3d585db0bd6 0xb43dc892f0f6a))) (q (q (w 0x1da404687ad0f86 0x1e0214ac2d50006 0x264c37a87c5140a 0xbdc3c9816909a6) (w 0x1cfc14887c703da 0x1efc16a8295140e 0x1ed449487b707ea 0x17ac22a87b3125e)) (q (w 0x1eec01687b90bb6 0x1f0c14387ab0a7a 0xc3b4808d0f5a 0x20941c7814e852b) (w 0xa140ec87bf056e 0xa1c3d5825d052a 0x1da404687ad0f86 0xe3c020414f8006))))) (q (q (q (q (w 0xa1c3d585db04ba 0x1da404687ad0f86 0x239420a40418006 0x1e040558491125a) (w 0x15a4020829d056a 0xa140ec814f0f8a 0x1f043dd8339052a 0xfd43d985410a7a)) (q (w 0x24bc3db84550f6a 0x1ee43df89290bd6 0x1eac2ed825d005a 0x2343d687c3050e) (w 0x10720a7c0030ed2 0x1c1c0fb89e50a0e 0x1be40c880e7118e 0x247c3da87930896))) (q (q (w 0x19642ed825d12b2 0x1f1432187c70bde 0xb43dc814f0c9e 0x1f0c14387ab043a) (w 0xc3b4808d0f5a 0x28420fbc041053a 0x1eac2ed86f907fe 0x1eb43e18441050e)) (q (w 0x1ee40018769011a 0x12440a94295805a 0x1edc07582950f6a 0x1cac3c3875d03ee) (w 0x1d043a188470dda 0x1f0429089690e76 0x190c3e385ef0cb2 0xa740a7864f0f8a)))) (q (q (q (w 0x1043df82b50f02 0x1eac10e85450f66 0x2343d687c3050e 0xb43dc80030ed2) (w 0xa140ec87c314a6 0x1eb414387ab04ba 0x1060018769011a 0x281a0ecc53d0f85)) (q (w 0x1e4c49a89a1129e 0x1eac07987b701da 0x190c3e385ef050e 0x7643dd85690082) (w 0x193c3e286590f82 0x2343d687c3029e 0xb43dc80030ed2 0x640fc809083ef))) (q (q (w 0x1af444d8073071e 0x39c0ad815103da 0x9743df82f11456 0x1cac3c3875d03ee) (w 0x1042a287b30e86 0x1eec14387ab0bb6 0x1f0432787c503b2 0xb43dc814f0cb2)) (q (w 0x1da404687ad0f86 0x1c1c44941518006 0x1af40ce80c700e2 0xa4407582ff05a2) (w 0x24d44d08a070f6e 0x1e1c3ae81510f26 0x211c39585450f66 0x176c12e873b0e86)))))) (q (q (q (q (q (w 0x19643e082870f56 0x193c3e286430f8e 0x2343d687c3029e 0xb43dc80030ed2) (w 0x7dc0ec87bb0082 0xe3c0ac827a8083 0x176c12e829d054a 0x193c3e282870f56)) (q (w 0x2343d687c3029e 0xb43dc80030ed2 0x104302400383ee 0x7643dd85690006) (w 0x1f1c3e087c50bde 0x53c32186590c9e 0xe01687b90f86 0x2062016c3fb1089))) (q (q (w 0x106191831d052e 0x9e20d8027083d 0x2792046c0590e79 0x108c13b827b04c2) (w 0x5460b788de829f 0x56626181651089 0x56e06483470839 0x18d203cc0790269)) (q (w 0xb1430c41d989be 0x8762c8853a83ef 0x9da14ac2c50c2d 0x12cc30d40418082) (w 0xb0c30a42b18bbe 0xb362bf85dd0bee 0x1082168c5df133d 0x107a16ec41f0742)))) (q (q (q (w 0x5ac27a42ed93da 0xc162ed827a85ff 0x237a19ac5470f5d 0xb8418c433b82fe) (w 0xdbe26b88a0868b 0x91a1b8c6571109 0x17f423942478bbe 0xefc31a437b89b2)) (q (w 0x634276438f877a 0x8bc1ee85a2872b 0xece43186268743 0x4f21dcc4c309e9) (w 0x1dba1dfc197017a 0x1fa21fbc5e50166 0x114c2f54335866a 0x177c20d43f98bb2))) (q (q (w 0x18f44214415894a 0x179c13e4417894a 0x3ec4064419818a 0x9742f2827c81f7) (w 0x47e08f829a887b 0xa6a21ec1bd0879 0x30436741198232 0x8cc43d44458166)) (q (w 0x23340b2886c888f 0x17bc41e4449890a 0xf407e44678906 0x60c0b8875a898f) (w 0x147e0c088ae89db 0x14ae05380b10ce9 0xdbe24d840506dd 0x184c103829103d9))))) (q (q (q (q (w 0x5c0f145338c2e 0x640f140178042 0x5bc27c4539804a 0x172c394454587b6) (w 0x154e37e882a8a97 0x157e24582a51181 0xa2b2c1d30509 0x151c3d345778a8e)) (q (w 0x16361728a2e8b07 0x165e2f380cd0f61 0x1ea22d5c0c10fad 0x28c07a45838b06) (w 0x21d421545d783a2 0x18260c5831c8bd7 0xd12306c0c104ed 0xba420343458316))) (q (q (w 0x18462c2859e880f 0xa121dcc16b0771 0x8242b0462384c6 0x115c42d43a98752) (w 0x19062e484228c73 0x125a322c3bd0a35 0x98c4bb44978722 0x196e02c81068ca3)) (q (w 0x272a338c5ed0c65 0x107c0a1841d0bc6 0x6be19581ae8cf3 0x1112166c63f0599) (w 0x1794082432b818a 0x71e2f181c6820b 0xefa1b8c5e106e1 0x127c1ac43bf857a)))) (q (q (q (w 0x11162f38a0286b3 0x26c233dc5e71459 0x179c0a746838bc2 0xb0632b82c0829f) (w 0x93a0f8c1f10ae9 0x5dc4dd424f899e 0x116e260845a8aeb 0x19e033800500d1)) (q (w 0x1a6069800701ad 0x7fa069c4030889 0xf4c12740d785f2 0x1f0c030876283ff) (w 0x93e0db89d480c3 0x111623b848106fd 0x32c165896f1115 0x50a34bc5df0966))) (q (q (w 0x1ab630c86a18752 0x22ea192c5830649 0xe8c30c46b38c7a 0x14ac22246b5869e) (w 0x1aee2c188e10826 0x1b3e1ec85690d95 0x15a446b89430e15 0xcdc2b585268ddf)) (q (w 0x239c20746f58b72 0x1be641b886b091a 0x41a383c0c11399 0x165a38dc44d034a) (w 0x87c0f1459784ba 0x87e2b188f7088e 0xe2c19684b70845 0xec29d44b78706)))))))) (q (q (q (q (q (q (q (w 0xe610f84b70072 0x15a40b2848b0d95 0x1e3440782eb07b2 0x87e3d1881b103e) (w 0x179c07080db096d 0x3142cb82bd057e 0x3742a1821e8d97 0x102436584030662)) (q (w 0xafc14e84530b2e 0x174401c421f857a 0xfdc0de827d130e 0x3142f38103043e) (w 0xaf415782bf0b2e 0xe606285e71122 0x1b920e6c1cd03c5 0x25a210fc0e101b6))) (q (q (w 0x165c10f4331918a 0xc541fc40398072 0x3140f081070e66 0x87e2cb803914c2) (w 0x13422381cd03d9 0x98417684b7071a 0xaf410f827d0ba2 0x298415d82bf055e)) (q (w 0xe42cb80c50bce 0x14ec2b1893a8073 0x87e3228514839b 0xabe24188d309e1) (w 0x25f2176c2ef12a5 0xd744a2431583a6 0xfde266842a871b 0x160c26584cf0dc5)))) (q (q (q (w 0xf9c1f1800887f3 0x13e41c884f488a7 0x42e2c1810a8723 0x19a2036c58300d9) (w 0x160c33a44b78b06 0x133e2c1866e899b 0x1a922b1c5830ce5 0x160c33645978b06)) (q (w 0x19a62c186888c8b 0x1b8a1fec58307f9 0x160c145466d8b06 0x14ae2c1852a8517) (w 0x162a275c46b09d5 0x13e41c8859d075a 0xc1c10783350aba 0x1ac435787110d82))) (q (q (w 0x132425e862702e2 0x74c001458385ae 0x16941cb866c8b17 0x203c1ec81b309ee) (w 0x161c2a4853f0fee 0x1b0c395855d0b12 0xe5e18386c50e22 0xe5c27bc5431035)) (q (w 0x16760e981e2872f 0x13dc117876300be 0x12f431383970452 0x9cc0d883350bea) (w 0xa1c3bc80030b06 0x13242db86250aee 0x27721cbc2d702e2 0x1c040948497014e))))) (q (q (q (q (w 0xeb41bf869f0d2a 0x4a627a84f90722 0x10ac1c8c0e51009 0xa1c33e87230ef2) (w 0x4a21d6c2d70992 0xcd41d6869b0e1a 0x20a4313855d02e2 0x132431285f5097a)) (q (w 0x4a62bb839705ae 0x1fda1cbc3d909ed 0x13e41cb83ad8a92 0x1d4c38880030aee) (w 0x4a60b884c90252 0x168a1cbc44110e5 0x234399444187b2 0x12f6266837e892f))) (q (q (w 0xf461e8835306d9 0x50a2aec5cb1145 0x124a2c1c209040e 0x242249c69f0e02) (w 0x19be02989b300e6 0x7f610381fd063d 0x12fe25f84bb0dbd 0x1072339c73f0c6d)) (q (w 0x19d61a380c308a2 0xd1c20e801906f9 0x1a262a387be86fb 0xd5a34ac4d30855) (w 0x41a34dc6df0d6e 0x30c38d469f813e 0x1abe06181068d4b 0x9a20cc25d0831)))) (q (q (q (w 0x1ac625285df07fe 0x19b2360c97f0845 0x7c09e46c58422 0x1304278401f827e) (w 0xce4209413f87b2 0xce423e89f68d97 0x17c414f86048dc7 0x181617383208be3)) (q (w 0x1be2344c689102d 0x12b40fb46f987ea 0x8c0a147018cae 0xcfc4ed840e8e37) (w 0x1a8c3818494867f 0xdfc3718356892b 0x3421abc4cd0da2 0x1b464e989d5004a))) (q (q (w 0x1a0e15f86570d05 0x1c0e0c3819f0f39 0x1e7238fc22f0b49 0xaf4491473581be) (w 0x167a39ec197017a 0x271a1d5c3ab0762 0xd5c0d745f58bea 0x274c3b541af899a)) (q (w 0x1cfe344873e8ea3 0x1d76246847d0dbd 0x27120c6c18d0efd 0xba4319476f85d2) (w 0x1e9e39a87728f03 0x1a240d289490639 0xb8e34482e28f53 0xb820f6c68903d9)))))) (q (q (q (q (q (w 0x1a2415c42e18d12 0xad634482b48573 0x25423d6c68911ed 0x1a244b047af8d12) (w 0x1ece34488c28f63 0x266a3ddc6891031 0x1a244d147bd8d12 0xade34482b68f7f)) (q (w 0x223e3c6891329 0x1a243f340098d12 0x1f9e344888c8fcb 0x32406c6891365) (w 0x1a24007400d8d12 0x19ee344867a801f 0x1a9a40bc6891431 0x1a244b246a78d12))) (q (q (w 0x209634488d49033 0x102071c68901c5 0x1a2416040418d12 0x14ce34485328583) (w 0x114a223c689088d 0x1a241a244538d12 0x19ce3448672868b 0x9da337c6890cdd)) (q (w 0x197c3d946898f5a 0x20c62f288308f67 0xada156c6450559 0x226c13d867305fa) (w 0x1a22339c25d0bee 0x92c30246898376 0x276084809c9077 0xc7441ec2330f5d)))) (q (q (q (w 0xba4325884b8642 0x26243de484d833e 0x242242dc65f0496 0x72c3d64863807a) (w 0x111c2ff865090cb 0xbbc35c8233047e 0x8fc1714651830e 0xc6235cc31d0646)) (q (w 0x111a433c2e1088e 0x111c19048758566 0x1ae416182b305c6 0xb7c22346b98c7e) (w 0x1fb243cc323063a 0x21e415987bf088e 0x17843e388908fdb 0x1acc2d486ac8f8f))) (q (q (w 0x17dc30b86190bba 0x40428a45a98a2e 0xa140a685d68203 0x175e0f682630536) (w 0x1592359c73f0ac9 0xa8c305487b84ba 0x1d94057876a910b 0x2b43ba476b91c6)) (q (w 0x6343c447d18fa2 0x17843394185830a 0x19ce2b4852c831b 0x28ba2b2c2fb0ac9) (w 0x97416387db0e7e 0x1cfc15a88828fb7 0x20c048488385f2 0x18f415c85a89113))))) (q (q (q (q (w 0x17dc31982f90202 0x90c0f641018c7a 0x6f44744243846e 0xbc40f645a98bca) (w 0x2343f742f185ee 0x1b423fdc7fb1117 0xb1443c488d813e 0x21d43024893833e)) (q (w 0x8cc11f85d690eb 0x1b822ebc2e90636 0x22663b280b5018e 0x22763cd88e10f3d) (w 0x16f204ec25b0139 0x8fc190425b8a46 0x7b2291c64b05d2 0x225c3c845bd85be))) (q (q (w 0x1dea44fc0a50156 0x219a3a8c76d0ea2 0x173c1424867822a 0x8fc433813c9147) (w 0x28ac15b48678632 0x64c43a8878914f 0x195c44948758cae 0x22be26989109127)) (q (w 0x1824191823f05c1 0xacc22387bc8c13 0xace32b86090586 0x28ba2dec2e50b79) (w 0x9fc3dec2b505e2 0x1b9245ac25d104e 0x1f5c45bc0e701da 0x3b407386e0917b)))) (q (q (q (w 0x1d9c45fc77b0fae 0x1dc62a487709183 0x2092461c5b30c49 0x16242d048258cbe) (w 0x231615c81428b43 0x232625681990201 0x20f643c883d0f61 0x78408348cf832e)) (q (w 0x1e8c3ca8459118e 0x1cda0f0c19901be 0x231c0ee873784ba 0x1e8c3ca88d38bb6) (w 0x784300830101be 0x226c3de41e18e6a 0x1cd612e85db04f6 0x1ef607680e70fd5))) (q (q (w 0x1f4a46ac8b50e6a 0x239e46a88dd8a8e 0x15043d048eb814a 0x1e7c14e879b1352) (w 0x10f413d85590362 0x1e542ed88c704ba 0x2ac3bc479b8f46 0x74c39b48ed8f1a)) (q (w 0x1dac46988ec91ef 0x1804180879b11d6 0x29426084d303c2 0x1e5444b87a483c3) (w 0x202e45e880a8f37 0x423cdc8e70f35 0x37c45f80e70156 0x97413e81bb01da))))))) (q (q (q (q (q (w 0x1f5245ec0a510a2 0x22fe3e9876b149a 0x1dfc52680ab1181 0x22fc45e87a30f4a) (w 0x202c3ce48bd814a 0x7843cd88bd0f9e 0x78605284c109a6 0x1fac0f680a30535)) (q (w 0x209c2df81b70f37 0x74415a889104ee 0x208444182850396 0x22f62a3880b84ba) (w 0x66422c808d0dcd 0x230645e88dc917f 0x168a473c2f90a65 0x7e439f45a391f6))) (q (q (w 0x74c475c28503c6 0x1ccc02c81bb04ee 0x208447688f984ba 0x1df2487c0a511fb) (w 0x234c526818d113e 0x227e18080a5121e 0x23b406f84c30f45 0x2ac3be490f9012)) (q (w 0x23da3f7c7ef0f22 0x231c0dd87ef031a 0x29444f890f0bb6 0x230446e84b90602) (w 0x264a0c6c0a503c2 0x225c40f81e187ea 0x22d43de489f814a 0x227e44f88b58f46)))) (q (q (q (w 0x1e8c2d58993103d 0x23b42d5c0df0e66 0x23742a383f5113e 0x180446988fc913f) (w 0x1ccc47648c1814a 0x1fbc32787c691ef 0x9f40dd88f711a6 0xc0405288c110a2)) (q (w 0x15a427b47c784ba 0x1c2c41b82a50c16 0x23da460c17b09ea 0x1214460881f0fae) (w 0x10f4407878d1012 0x1acc3f747d7814a 0x176c463889b0376 0x97445e87c70fae))) (q (q (w 0x5c442247c7814a 0x227c3e388dc8faf 0x37c476418d831a 0x1f1e05287a311aa) (w 0x9ec39a82bd0f2d 0x1cda39ac25d0bb6 0x293422c81dd1332 0x1e720eec8c70bb6)) (q (w 0x219436d4737916e 0x3b417880e7050a 0x2ac3b346db84ba 0x1cdc0ee86db0efe) (w 0x9ec44d81bb0e6a 0x134c3e385db118e 0x1b6e12e80a50982 0x7440f6811901e9))))) (q (q (q (w 0x20a416a82850396 0x1ef441586fd0ea6 0x209c2df81b70e66 0x109c15e889104ee) (w 0x4664e9881f04ba 0x206c47088e51229 0x69431c87b30fee 0x274c40f843d101e)) (q (w 0x21140b287a2887b 0x124421e880901be 0x17bc08c878d11da 0xfd43ee89d3103e) (w 0x189221ec6db014a 0x20ac16a86fd0ea6 0x1f7c0e585ef050a 0x9ec44b82bd056a))) (q (q (w 0x594505462584ba 0x1e6436e8011090a 0x38406d89d30dca 0x6ec0ee830901be) (w 0x176c13d829d118e 0x219414241dd84ba 0x20a424882d50f0a 0xa7412e85ef0c0e)) (q (w 0x2ac3c787848dbb 0x1d4c0ee86dd0ea2 0x20ac37b86fd106e 0x10f42ed827b0c4a) (w 0x776052825d0db6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,168),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,792726454290980997),(15,8117414157133615939717),(19,9003002018649834406021),(22,3579091739248268337184),(27,113260906135695),(28,8265100717857529208985),(32,77378373745324965554774164),(43,62871559003799854209179781),(48,136352931848208),(51,900812294652559497),(52,954862087519273109),(54,3166850113202627131669033295454382120826470417),(59,66498484090639526938181777),(60,4462669916623847844076646281920645),(70,7969754636151019479173),(78,130869245478019521155596307),(80,837758051981418645),(105,8412688192242479177875),(107,140754602696879),(113,1153061707239014572),(124,1855527031841275912),(125,633902378470266619079974944941),(128,631425892895669318737445757081),(130,125906229502109),(133,2150128559605231334346751075393563),(136,12953469103),(140,41209982822571273962540459999250538581),(141,9224371956933029240979),(143,75564874335441879278280851),(148,4685909879624235917343),(154,544759509646406076895413289100),(159,106390158108042179981795401),(167,66498779337639292866560134),(168,12987016787982039638033),(169,102762421323924269040902169),(172,3579082729299630088221),(173,8117540287063193264261),(194,725163659088871452),(198,6235391356815016362005),(215,3791296842547945516467084161223374730959044612),(224,999917878962176135),(227,8449622216635707965641),(230,9408857399971791863974),(235,12101573059248096747537),(236,9445881514501254799550),(238,448185376023051232219461222421),(240,4686035992510108016671),(242,10330505461644010881041),(246,12483674284),(248,14021128846212858257453),(249,708130115659372115452030607389),(251,9445872506202152771741),(254,9445800424966601416864),(255,15237582624165011775561),(262,1720444884831576111),(268,38387896215219308503482400),(269,869298093920936096),(270,1148542163686572198),(271,9445746396616225054880),(285,348491185511900002340614545331755707514912),(286,72845455265533976401526924),(289,132503634845865),(291,1148557007496159389),(295,1139516820744937641),(298,8855301951524280041616),(301,124826092335673094391087141),(315,103366241058964),(319,99517413433477),(324,32644723813297375276466196),(325,56826646987983072070380302455825514500),(327,130870721258093759498174490),(330,77380587633871626241056925),(342,262462633392378466706752110620),(343,4612122919274128515152),(344,9335178530960543547549),(345,76472859994746112152166553),(346,103915996954781),(347,139100905971886),(348,139100905914525),(352,139103321989265),(358,1148557008569901229),(360,9335065929974743187604),(366,9002984002601856114836),(368,106115691282591),(369,140200686117036),(373,119307279958088),(374,9445881521098324451487),(376,12819202207),(378,52896666541324006669254792),(382,16040476847),(383,12986944728738600050713),(386,1121499673456427156),(388,105563385004096),(394,140200686010537),(402,247610980104290664207699984388),(405,815235655193903188),(406,108311694327940),(407,109411205955716),(408,940942028867029695485570416676),(410,67),(413,12987016787982039588881),(415,107606942186589563183054925),(416,1468220762757849094),(418,7121289985950399848601),(422,1026937276964864197),(423,1026932878649892996),(427,3791296842547986081286291464564222625461616644),(428,77380587593325485431103688),(433,963883583378350214),(439,1139534415481462938),(440,9335178524913699397813),(445,9408852908469007302810),(446,66498890031625530464845957),(447,15053020595190753755202),(449,112709740839044),(451,113809252466820),(453,120406322233476),(454,1013430327178879177),(455,1153061706366836926),(456,16644251734),(458,628941550262556261794629034137),(459,139104932864215),(463,4868332964281059952614886513688712),(464,13577312605486161862673),(468,131957302001805),(469,1657386792527716423),(470,16644382792),(473,38387453493361538668937248),(476,12986944727638752878617),(479,8117436686676624883865),(488,12101501009351378804804),(507,1540281106178916383),(508,2576128491667288936085707345477676),(510,119998505593084561551015940),(515,9445881516148374446240),(522,9335065929974743187652),(523,1148557009039925461),(524,117110136406169),(526,990910679573102740),(530,633901773527669425848832401556),(538,14966915271),(544,13577312605487772540976),(546,123314344747336099095494722),(547,106115355779241),(548,29319919496391666742583325),(553,1013429776952729733),(557,38386973832971928358617119),(563,38388006945224996063715360),(585,2150173130585465956269840052797468),(586,2515281263158786803703400460992540),(587,9150557930998920880281),(603,1751936540138848260),(606,262470492037476332790507159556),(607,119687567288493311217205314),(611,1261083214357930004),(614,1842008532686258180),(615,1787965337157812228),(618,2555846082063747991168796903096350),(627,7969961829225025052831),(629,8265145769249180598430),(630,711647912471830561),(635,16644382832),(640,76473782561664169179316385),(655,711652310518341665),(657,9408852893622512984224),(661,15089819494550180372486),(663,972865490711117959),(665,77380587633871626241040558),(668,792726454291046533),(674,12986944728737324982289),(677,1153059506269577376),(681,235851553103957),(686,1153060608667254963),(687,37783433305411992103944221),(688,1080994217999302828),(689,1823994134176776196),(690,140199679303839),(696,14020088513050473570349),(697,309521885785468468857410125844),(698,38386973864499874327928857),(699,249),(705,8744747577974843482260),(709,167),(710,106114818891945),(715,1819512527466643500),(716,1144046262788145326),(718,96768365985928),(720,13577375657532561162287),(721,1589832798251384880),(723,29319661241973536102719517),(724,125906699329705),(725,614072969614574795801764708417),(731,1720444882952634419),(734,12953575596),(747,5192928283520622974146659508035736),(757,14094852773213029253207),(760,1711436585125765173),(762,1720444882952609823),(767,140204578291884),(770,1153027619291398303),(772,77378373745318368485040281),(774,846776246755074181),(776,1657456062096048208),(780,1153060608667254972),(782,1540284404713701407),(785,12752216230),(791,126034243378527479022518325),(796,8301940149613870915732),(800,9261364524271848161428),(802,1751958533056086060),(808,42374254146955116969491821969605386397),(813,7969754636150751002757),(820,1769972931565568044),(821,869298093987987615),(822,262470492037476332793191841836),(823,477901076598062975933941399685),(824,1153061707239112827),(825,13134644792563807584292),(826,990909029500002437),(827,1603340847750471748),(828,4462664967283387205360403575185556),(829,959366238379032733),(830,1720444882952806462),(831,240188780329896536974230421536),(832,3547445),(833,76472970819353782246613160),(836,7121258459653295210629),(840,3547417),(842,1540300897388216351),(843,1153060607123431581),(844,3547421),(845,262470492037476336092599304198),(846,3547423),(847,972865490711109768),(848,594282856124500891624589729940),(849,14794766178158820032578),(850,8301994206003068993669),(851,140203907358897),(854,5192923328738667914020240177209492),(855,7969952794534355206277),(856,9335065929974877429893),(857,140199679328425),(858,633901773084911525537613578372),(859,3252551),(860,1148557006153785504),(861,3791270980257251462960290220463081835398078470),(862,92368775725188),(864,7221142000137945274116669495328804),(866,2251609936497372893390938420232236),(867,3547457),(868,1026900988382969956),(869,12544240880419607224340),(870,2150183033198643116711202311913476),(871,309519165702428384634585186336),(872,76472380379406792505098386),(875,3023177),(876,3481929),(879,14610298737421724516418),(880,684627416702812184),(881,12544348975607361216585),(882,1008886589873487968),(883,98966315237428),(885,1126034062429536443),(886,3449173),(887,309519165702428384634584989728),(888,3514709),(890,13134590742770001485897),(892,15385147574503235821645),(894,3514711),(896,1139540463197888669),(897,869283249305419806),(898,53199193175658590463164552),(899,7969808679346279424133),(904,3514721),(905,139100368904339),(907,136354073264332),(909,66498188942734347585355909),(910,3449189),(911,13577312604387119996945),(913,3449175),(914,13221699716),(916,1153027619425738912),(917,3481969),(918,626473226892672720630689800245),(920,2535581005434108737882547498123296),(921,16644251780),(924,77380587633871627382128813),(926,68916889154720540321357977),(927,17114325164),(932,38387896273767753061204000),(933,633901773896676373164203933900),(942,119688268305299409180672066),(949,810733705034899477),(951,140204712902849),(952,92918933684248),(960,1153061709118423233),(963,111225787599526599590420497),(972,711649014467035166),(973,5071216476603316363806166104457348),(979,123151745007640),(980,633902377437019264621860823188),(982,106115557138606),(983,106115557081245),(984,1153027619291398301),(989,105015844151461),(990,16644300932),(991,139101174472878),(997,1098977826223325317),(1000,8412526029114077519893),(1003,29319919527919614859681823),(1004,1157562001754161216),(1005,631407455448569946712972984348),(1009,348491185633614272747359012979740235178194),(1010,1153027620096704657),(1011,77380587606836832189685934),(1013,136349240836228),(1014,1153060605781156000),(1016,119307280056392),(1017,119303454654488),(1021,628924622976517150581036154952),(1025,134702322122836),(1027,9372081014208897974367),(1029,9150400305011761512574),(1030,106115355779217),(1035,132504104681649),(1036,139104395731104),(1042,1085491218207735965),(1043,846776247090651269),(1044,1720444885033271358),(1045,188022797295701),(1046,3416421),(1047,108313439240333),(1048,8449478080004806123673),(1049,3383639),(1050,2810185),(1051,3416445),(1052,14056855885013754445856),(1053,9445818439363701506207),(1054,1153027618821636253),(1055,37783433323428041827393568),(1056,154487692648530),(1057,9445881522748330311893),(1058,3579091739247999860768),(1059,3383679),(1060,3137917),(1061,9445602264932320280733),(1062,1148541612990996637),(1063,38388006967749041380261936),(1064,16443154556),(1065,9408979022452780179644),(1066,423388948346871828),(1067,1116981224716894238),(1068,141295700901952),(1069,72846082535908822301802655),(1070,13577312604388260708369),(1071,1148557008301629628),(1072,2892119),(1073,41409103905561662242103316),(1075,4462608015089444818717415562256532),(1076,107606942186582415551791124),(1077,3416405),(1078,1535780805556273184),(1079,12986944724889504325663),(1080,1720444885033402462),(1081,139104932864216),(1082,1139534413736255647),(1083,9445818439365111021737),(1084,1153027620096778400),(1085,12752167081),(1086,16980549716),(1087,16980549684),(1088,1098995419684708499),(1089,9408699764637844086932),(1090,14020088505352482988085),(1091,9445872513898734166197),(1092,53199193144132843315757192),(1093,76774759300165103613321342),(1094,76472380379406792505098389),(1095,9335025395928627650708),(1096,134153036538004),(1097,1139534413736255645),(1098,1535786853340037188),(1099,139100368904340),(1100,6678405983748827086872),(1101,1098977826827509908),(1102,841868142865185869602547712030),(1104,9335052421375286984858),(1105,15235268774),(1106,7969862734086948462728),(1107,1139514621721723039),(1108,9445872482559699689625),(1109,309521886228262385869476298788),(1110,38388007008281438160666684),(1111,6641516987103790686260),(1112,4686022481711024578591),(1113,3449161),(1114,1116992224732880926),(1115,123155973701728),(1116,29319919473868721944264712),(1117,1153061709319880926),(1119,75263934116584687620268084),(1121,1720444883288440894),(1122,76472675441732034132869260),(1123,136901345706132),(1124,9408979012007553638553),(1125,139100368904325),(1126,12544222866021097578525),(1127,1153027618821611673),(1128,12987016787982039982112),(1131,12987016787981905764384),(1132,12544200349122673680409),(1133,1544788004811014176),(1134,12080980020),(1135,12987016787982039646225),(1136,12544240884268099321929),(1137,810733700538114069),(1138,3121493),(1139,77380661434362020107092159),(1140,134153036538020),(1141,77075994671426125643939976),(1142,1116978479696093205),(1143,66497856896837421320347788),(1144,37783433251362199170162708),(1145,37783433354950489835978772),(1146,1603349094557589572),(1148,9408956469816604172436),(1149,3023201),(1151,12101519022650443767878),(1152,1098981675319574661),(1153,1148555358832672879),(1154,66497856775238581375606917),(1155,187473041481813),(1156,27808430166941764950327304),(1157,1148557009173881022),(1158,3579091736498750930976),(1162,14020088513050473963612),(1163,9187383865151929393300),(1164,96718234826099057001496593),(1165,15790975944126590918748),(1166,309517654545131344502293340220),(1167,14093884496542821785631),(1168,4612235505416387600413),(1169,564567155771003225575670390932),(1170,954848893111279748),(1173,12101573059248230899720),(1174,12544348966810663755796),(1175,140754200305877),(1176,136904298897601),(1178,1144019871287582878),(1179,117658348617861),(1180,16443228326),(1182,633897844481704544924962390160),(1183,8302007728900404797638),(1186,1013430327178879174),(1187,16644759684),(1189,1148555359034204353),(1190,1144050651170005023),(1195,38388006841633956014825492),(1198,103366240018453),(1199,73752444805181622010978437),(1201,77380587521266241387438240),(1203,7969898751339095335045),(1204,14020088513050473963580),(1206,139104932790465),(1208,3579091736499086139412),(1212,74961370746404434629689413),(1213,210562785665109),(1214,140200686010534),(1216,103366240837765),(1217,124807187701924),(1218,12101573059248096681992),(1221,14093884498192089202719),(1222,96718751334932020552007711),(1223,11946737727),(1224,1153061709319749822),(1225,4686035992509906690079),(1227,959370086871089300),(1230,12752142471),(1232,14093884498192089227295),(1234,12544348966810663952413),(1235,1153061708312854707),(1238,1153061709118423103),(1239,125355601207437),(1242,869298093987987519),(1243,38388006895683750760792096),(1244,16644759582),(1246,9408956492909435797708),(1247,9445872510600199241915),(1249,309519165702320285048851537928),(1252,14020097521898996146236),(1256,1153061709319749791),(1257,139101174407316),(1259,1603336998922854436),(1263,9003002018100078477460),(1265,114861087508179586625601596),(1266,108312969494662),(1268,631425591586668714559125586110),(1269,65893578449967793822720146),(1272,1153027620096835759),(1273,29319919473868721810046984),(1276,9335151509363249086651),(1278,1071980970558218406),(1279,117110941851805),(1280,604183655912936430039030988932),(1284,38388006895683750760775712),(1289,13577366650332836921392),(1290,9408965499558397796542),(1291,12987070831177568526368),(1293,1067478469435760772),(1294,9445602263833278390417),(1295,7674638256168252850309),(1296,869294244891959444),(1299,9445881522748665798861),(1303,104465551450281),(1304,119859250970779),(1306,139100368904345),(1307,37783433354953239218593817),(1308,12986944728737324933137),(1309,515044718053547161499015979150),(1312,37782510954696409709248544),(1315,4612109404626821029908),(1319,9335065929974743072916),(1320,188024743510103),(1324,17114218671),(1327,250093207781356229803358027796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c32e82e71095 0x130426987cf0f2a 0x9242f487b0887b 0x20cc38485450ebe) (w 0x37c415808d0f2a 0x22fc3e781970dce 0x10f40cb89170f9a 0x67c32e883c8c4b)) (q (w 0x8440fa82ac8cbb 0x21c43038603051a 0x7d62f784831052 0x1f544b6855908bd) (w 0x154c3a2875303ea 0x10f4312865d0f9e 0x2942138409024e 0x196c37341f58f92))) (q (q (w 0x1e52108c459034a 0x121406f884502ca 0x1dac45782110f9e 0x1f4c3e481f50f06) (w 0x77605283f503ba 0x25f439981cb0d11 0x208440587dd11da 0x1f820fac25d014a)) (q (w 0x84609382bd0fb6 0x1e1405583090ed9 0xab62c687ac8157 0x9ec0dd82110156) (w 0x9740fa85db118e 0x6340ee88dd014a 0x6361fa85aa8157 0x225c40f89931169)))) (q (q (q (w 0x1ef43d141dd87ea 0xe4c24a41f589a6 0x104c31383b708d2 0x21ac3a9814b0292) (w 0x264c16b81690d3a 0x1e8c37f86f70dfa 0xfd43de88551056 0x49c27781f50fd2)) (q (w 0x104c1b5897883eb 0x1a4443583cf01fa 0x1e8c37f86f708b6 0x1ef4019803b1056) (w 0x11840c084c107ea 0x1de43f581f51012 0x77405e80b5018e 0x77605584270812))) (q (q (w 0x7d62f782a511e1 0x9743de88a71201 0xfd40fa881f10a2 0xbc25e42118f1a) (w 0x189c00a8109076e 0x3f40a4814b0826 0x1a4434e886b0ea6 0x11fc37f86f70dfa)) (q (w 0xb5c42a882b091e 0x5d410887a309a6 0x7743c6818d0ef2 0xbe3f480ab07ea) (w 0x42619c80471385 0x90440d8763075a 0x78c40788510486 0xad40db810504f2))))) (q (q (q (q (w 0xcc17c82f30e7e 0x1de43f581d1050a 0x202c05e80b5018e 0x416017882104ba) (w 0x63647c80c10e65 0x207c475849110c5 0xbe439f82b7036e 0x9741fa81d3050a)) (q (w 0x9dc0db86b283bb 0x1e340ba825d03ba 0x3442b2893683bb 0x9742138409013e) (w 0x6343bc81dd0423 0x2ac0178821020a 0x25ec48f402f8a8e 0x1407080d0820b))) (q (q (w 0x134c08c40d1813e 0xb544c541199016 0x63612e8851050a 0x6dc0eec5bd0509) (w 0x1bf43a9818d04f2 0x25f441084d31056 0x46405a87eb03a2 0x209c12e87bd0f46)) (q (w 0xbc2a387dd057a 0x17bc4be88208233 0xa743d686070396 0x7443cd418d84ba) (w 0x6ec2de82850396 0x224413b85bf036e 0x24b43788745031a 0x9744e9881f0922)))) (q (q (q (w 0x206c48a880e83a3 0x215c0c6885b0b52 0x1bc426087451012 0x17bc248892d10aa) (w 0x1b440a28821103e 0x1fac06089370422 0x109c204809f01a2 0xfd43ee878d03a2)) (q (w 0x974156418d8a8e 0xbc08c818c83a3 0x237a017c8dd0156 0x1fda055c82b10c2) (w 0x1faa08cc80f0aa2 0x1f5a0c6c0d901ba 0x90e3d182118986 0x3e60ff835301f1))) (q (q (w 0x1cc2156c57f03d9 0x66c18c436b845e 0xede47a89148727 0x37436480d90f3d) (w 0xad413b40d98f3e 0xe54288443d817a 0xe041c2839d0a36 0x16821cac74b0c26)) (q (w 0x5ac422420d841a 0x1274255800e88b7 0x118644a840e88bf 0x118437885b31235) (w 0x116a207c569081e 0x67c41e445b8986 0x136426f8716897b 0x118619c84608aa7)))))) (q (q (q (q (q (w 0x37c2b2c2870ef1 0x20841fa89930f46 0x6ba2c6c02f0c8e 0x149c1d58355014e) (w 0x1c74395842d0826 0x1d043a188330dda 0x22ac4b481b50e76 0x15a448e848d0672)) (q (w 0xd541ab41af87ea 0x1bc4393842d0756 0x1c64390882d1066 0xa2429380a70162) (w 0x247424681af0b66 0x6be2b483f50672 0x13bc3f88199092d 0x1d1444241b58aca))) (q (q (w 0xa264d284910de2 0xa8c3f481af0369 0xbc2b482890f1a 0x16340dac81b07ea) (w 0x1e821abc81f101e 0x20741fa80df1326 0x245c06f889c8b1b 0x1fea2d0c4ef030a)) (q (w 0x247c2d4c7910332 0x22ac339840d0b42 0xa2427780a504de 0x1cec42383f50ad2) (w 0x25a43a0871d0dda 0x4087440d8546 0xfe434d8259051e 0x1694116822b0606)))) (q (q (q (w 0x1a8c2898693079e 0x10b441583ab0972 0x13bc4d0818507ea 0xbc14483350546) (w 0x11f419c85a907ea 0x15cc479841308ea 0xa2422c84ef081a 0x20cc3a383f50ad2)) (q (w 0x1d04376873b108e 0xa8c4b487430e56 0x222a000c58d005e 0x15a414487910332) (w 0x116400085ef103a 0x1dda000c02f07ea 0x43e0178659050e 0x1df42f788ab0ee1))) (q (q (w 0x9a412d8412830b 0x1d04376818504de 0x1df42f789690e76 0x43c15183f5050e) (w 0xbc32c86430002 0x1e9440381048003 0x416411842701be 0x1bdc41580df100d)) (q (w 0xfd421383390c5e 0x43c2ac87f8821f 0x41601781050b66 0xbc08282870ef5) (w 0x61ab86430002 0x23429780db0d91 0x1f443c584590332 0x41613380a5015e))))) (q (q (q (q (w 0x264c0cc808d01b1 0xfd40fa878b08b2 0x364143877481b3 0xbc3218813020a) (w 0x61ab80011022 0x206cc0df0f45 0x37c12140018a7e 0x1de4082c48307ea)) (q (w 0x2024017881f050e 0xec19740018002 0xf4441a882a821f 0x14ac2678445097e) (w 0x61624080a70162 0x203a000c5470001 0x14fc33687f10dc6 0x1e3416d8587011a))) (q (q (w 0x15c44c588710bea 0x20dc37c8753134a 0x20ac37b86fd10d6 0x37c39987a309a6) (w 0x20842f7833507ea 0x197c32581a51036 0x151c01788090fba 0x219c0ab813c811b)) (q (w 0x103c0d78475053a 0x55e01783f50672 0x203a046c0010119 0x98c22341af8a7e) (w 0x7d60e982850a72 0x1ef40fa8157035d 0x197c40d87e905ce 0x17bc490878d033e)))) (q (q (q (w 0x55e017864b1042 0x17d416d85870cd9 0x1d4c2b8898b0c42 0x1bf4246847d106e) (w 0x134c41588550dee 0xeb20fac5ef015a 0x20840fa87a302ae 0x1de432f864b1036)) (q (w 0x401787e90fba 0x2022046c547011a 0x207a046c08d0a8e 0x236000808d0fb2) (w 0x181c414829d1369 0x1bdc37e88370ea6 0x2114415824b02ba 0x187c2f784c10cc2))) (q (q (w 0x120c3ee84ef07ea 0x92402b4157903e 0xf3c1ec87630fee 0xabc3c6815d02de) (w 0x1e8c2618159108a 0x120c1fa80df0e66 0x7d619c840e82b3 0x8ae1fa853f101e)) (q (w 0xa7415486510f19 0x1544407422d903e 0x1fdc116860b0ad2 0x1e8c37887450456) (w 0x1de4056845b0822 0x120c27783f502b2 0x14a20acc81b103e 0x19240ac422b84de))))))) (q (q (q (q (q (q (w 0xbc04681571042 0x125a000c0010fba 0x151c000408d832e 0x5fc1ef84fa8003) (w 0x12140bb886c82af 0x6d40d74159919a 0x1f74404881f0a86 0x6d4082881e836b)) (q (w 0x1f7414387dd0ef2 0x2bc5234105805e 0x1e8c26988250f1a 0x1e320dac8211076) (w 0x155c3fb422d919e 0xb4c13183148487 0x2bc4ab88210a46 0x12f443c878d053a))) (q (q (w 0x69412cc81f04ce 0xa2606f877884b7 0x1de41fa825b1011 0x130c224822c84b7) (w 0x1de41fa82890f46 0x414000802f04b6 0x96e0c9883a845b 0x12443c6819f0369)) (q (w 0x96c3d184d310aa 0x24220dac0ad1042 0x1e343b18491008e 0x101c0ae819f034e) (w 0x6d605683f5036a 0x5740c781e50ec5 0x104437986911076 0x202424183f5015a)))) (q (q (q (w 0x13ca0f2c02f036a 0x5ac30e890906d2 0x1c2c0f287a30986 0x1044374886b1066) (w 0xfd40da88090906 0x4121802f015a 0x6d61168105103e 0xe3c38b85fd05d9)) (q (w 0x64c28a85190736 0x9620f2c2ef09c2 0x401783f50326 0xfd412c425b820a) (w 0xdfc268885484b3 0x4c4266806f021a 0x27401f80430266 0xaa437989090d32))) (q (q (w 0x1e343b189a50922 0x9640ae819f034e 0x41fa825b0f46 0x2b4082881f0fd2) (w 0x1812086c02f045a 0x1e8c3b18249031e 0x21ac38583b902ae 0x43440484830822)) (q (w 0x8b405681b51036 0x401783f5020a 0x1252000c547103e 0x16cc2f98587067e) (w 0x1d4c470891f0c4e 0x1bdc37e886b105a 0x1e8c26982d71056 0xbc1fa80af01be))))) (q (q (q (q (w 0x4163f480010c02 0x37c3d184d31055 0x41420986e91066 0x20843fb833907ea) (w 0x206c32b87dd0c7a 0x41600088090ca6 0x187c2a1808d0cc9 0x102421384ef08ba)) (q (w 0x1e8c26184490f1a 0xbc08283f501be 0x23fc1aa86ba811b 0x1c3443588b307a2) (w 0x206c1ec886f0e16 0x23441088590c76 0xbc1fa80df0f46 0xce43f480010c02))) (q (q (w 0x6bc3bc81050fee 0x8d403888c4811b 0xf7c3b1819500ae 0x20cc384886f079e) (w 0xfd4108882b08ea 0x11243c680bb0986 0x37c39987a30986 0x4017805787ea)) (q (w 0x152404641059012 0x43636b859e811b 0x216432b84c11011 0xa1c098c6010fba) (w 0x55e017808d0002 0x195c0dac2870fb9 0xbc04680011012 0x104c19c83ac8423)))) (q (q (q (w 0x20ac1fa86f710d6 0xbc0568157045b 0x9243354259811a 0x5fc0b587630f46) (w 0xf54366425b82ba 0x3f427c801507b2 0x21ac384841304b6 0x1bfc37b88330d22)) (q (w 0x206c415848108ee 0x1f7432a82c510aa 0x1e3405687e9050e 0x84412c83f502b2) (w 0x4017808d02ae 0x23626980d8802b 0x12b425c81011042 0xbc057878d0332))) (q (q (w 0x55e40487790002 0x58c3c684ad0201 0x23441080df0f46 0x40625c800102ba) (w 0xdec0acc0a30241 0xf841f285c30e2e 0x1fdc3f985110a66 0x104c208833908ea)) (q (w 0xbcc17c80df0bee 0x1de440488c91322 0x16740dc87328423 0x8a4117876300be) (w 0x84437986c7060e 0x1cfc464878d0542 0x234410899105aa 0xfd42a1881b0202)))))) (q (q (q (q (q (w 0x1de400a8001005e 0x2360ab88090972 0xacc35c894d0f45 0x2343bc87dd034a) (w 0x2082046c0011012 0x4080c4c113a2 0x12e400a84c30f46 0x9bc4eb408d811a)) (q (w 0x5b40a48469092a 0x12406f87a305ae 0xd541a984b70d0a 0x1b64470836d06e6) (w 0x1bec34e886b105a 0x208441586ff0dee 0x2343f4860107ea 0x145c1e780b1014e))) (q (q (w 0x12b428a87f30672 0x2bc3c681990002 0x544048779005e 0x2bc3c680011192) (w 0x1263bc8809005e 0x1bdc1fa88c30c5d 0xce441586fd0ea6 0x1fdc06f87a305ae)) (q (w 0x66405288210c72 0x202401780af0f1a 0x36c03c8732814f 0x136438b8199095a) (w 0x12405384e109be 0xbc05280af0f1a 0x202404687790002 0x258a024c08d045a)))) (q (q (q (w 0x1e640487f70fe6 0xfd419c89070825 0xb1412586ac814f 0x2bc3c688a9095a) (w 0x1efa058c1a5014a 0xe542e288790e52 0x1e410f87170bf2 0x11d419c82430fe6)) (q (w 0x21ac05888550826 0x69435c882b0dee 0xfd421380490fba 0x1de400a8001005e) (w 0x126404808d0a42 0x117402bc05709ed 0x13bc2138409092e 0xbc057878d0002))) (q (q (w 0xdcc018836c80f3 0xce447083db030a 0x41440d40b187ea 0x1b6405887f70a86) (w 0x20ac37b86fb10d6 0x6543b184ef0fd2 0xbc057878d00f2 0x29c02b87f680f3)) (q (w 0x29e117885c80af 0x1e40008057005d 0x206c0a887a280af 0x92412586090ec6) (w 0x1e340cb88a9058a 0x20cc4358709119a 0x1f741fa882b0dee 0x54000802f00ae))))) (q (q (q (q (w 0x6bc024808d0ef2 0x15e09681f28093 0x12203cc4b90201 0x2082046c02f050e) (w 0x2be25c84d30ede 0x14a42b685571035 0x165c0d982730b76 0x51c16c82db0256)) (q (w 0x1fdc1bf80810296 0x10c02384cd0ac6 0x27441680fd007e 0x1bdc348869d0d02) (w 0x20ac247847f0dfe 0x2b43f483f510aa 0x1d8c449878d005e 0x543f6815d0582))) (q (q (w 0x21d43d180af0092 0x206000808d0fba 0x175c31885930f7d 0x20441085f705d2) (w 0x1fb402480f7084e 0x400a808d0fba 0x10c02383248103 0x21ac07e8413007e)) (q (w 0x1bfc37b8691013a 0xfd442a882b091e 0x1fa40178081015a 0x1d8c449878d0092) (w 0x543f6815d0582 0x1f7443a87a3015e 0xfe4048001011a 0x10e26180790f45)))) (q (q (q (w 0x15ec03cc5bd0635 0x206c30c80818496 0x1d8c42a80ab08ea 0x1fb40ae82c50336) (w 0x25c43c6409d8086 0xfc0568043013a 0x54024808d0fba 0x13e2000c001005e)) (q (w 0xb8a00ac59f11f6 0x10e319803f859a 0x2642024c2c510a5 0x2362fb86310792) (w 0x16da04ec59503d9 0x1f0a055c257131e 0x1f0a000c5770002 0x13c3f540b18fda))) (q (q (w 0x4062c9890a809f 0x15dc000c8150001 0x4cc037806c820b 0x1be2a487c280db) (w 0x1efc16182e30201 0x4ae12785bc8203 0x7b2032c03300c9 0x16c02741478af6)) (q (w 0x16e0ba8788809f 0x26c049821704a1 0x55e2fd82ac8297 0x18620c2c39d0e95) (w 0x55e15c861702ae 0x24120c2c1850c25 0x10fc1c641af8176 0x7ce21c86b08367)))))))) (q (q (q (q (q (q (q (w 0xfda108c64b05d9 0x13240a8422d87f6 0x55e2ee815682a3 0x202121c64b0f51) (w 0x192c0f240818caa 0x3e61e980f883cb 0x107c1d18379069d 0x108c29a814f000a)) (q (w 0x9ec2e5861b0ba2 0x32c13b85e10966 0x193c497414f8596 0x9460d0866e849f) (w 0x51a12cc45510e5 0x51e30b86190bf6 0x4661b281190f85 0x9be0bd81810ec9))) (q (q (w 0x178415b89bf03d9 0x171c2e086168513 0xab62fc874a851f 0x232157c5a309f1) (w 0x12cc0fb42b385d2 0x406080885283ef 0x1f9a012c0250839 0x210a165c31f0472)) (q (w 0xb362ef85f70e72 0x50a169c3b10d89 0x24a16cc0710192 0x55608b815508a6) (w 0xb6e24f84af0e2d 0x1f72171c21503d9 0xa1c46e42ed8a8e 0x78a176c00305da)))) (q (q (q (w 0x1194210801d13ca 0x98c22385390a92 0xa1407387bd0ba2 0xbe60e980ed05ce) (w 0x14b42b5822d0515 0x1d8c12481e30362 0xf4023804506ce 0x1a44416883301fa)) (q (w 0x1c54385870906a6 0x203c1ec84f9121a 0x152429f881b0fee 0x1e8c261816b0a86) (w 0x74c213880905f2 0x151c40087e9102a 0xa2a022c10510fa 0x10ac4c286f5067a))) (q (q (w 0x20b441986d9045a 0x3e4346868b0d1e 0x1fdc407804701fa 0x150c2a4853f1036) (w 0x1d8c057815f1042 0xb043c687a30202 0x1144498875094a 0x151c40a87e91002)) (q (w 0xc176810510fa 0x1c40c48154808b 0xfec37a86de815f 0xd3a07cc42b07fa) (w 0x134c52841018732 0x228c29d4155923e 0x19f41a8858505aa 0x211c215842f0bd6))))) (q (q (q (q (w 0x151c3bc41899066 0x1faa022c003008a 0xca4214428b816e 0x211c0aa42ed864e) (w 0x16f416541559066 0xb140a18583105e 0x67c03784648597 0x1724211888f0596)) (q (w 0xb1425981f70c2e 0x109c43e88010f1a 0x11405480a5020a 0x23443fb406f836a) (w 0x96c0c485490e12 0xb143e1880903a6 0x19543c681311036 0x6d4180806f0cae))) (q (q (w 0x151c3e980450152 0x1e32037c8210006 0x91c0da40a58152 0x2004022806f014a) (w 0x1f4c022c577020a 0x2962a387aa80df 0x10aa022c04500de 0x1de2037c4cb07f6)) (q (w 0x151c3b44131808a 0x952022c0450262 0xa140d181e3126a 0x293c2e881070052) (w 0x1ccc061802700b2 0x113425285df0602 0x4c606f800303a6 0x3fc18486570fd9)))) (q (q (q (w 0x195c3ee42558186 0x4c412a853f084a 0x2024022844d0006 0x9562a180028263) (w 0xd3c20a41318262 0x93c2a387b884b7 0x41440081318262 0xb2c2a387b48597)) (q (w 0xa12098c1050262 0x16e436042cb8ba2 0x11c3fb42f987e6 0x286c21143038ec6) (w 0xc560038a1a8613 0xa562ef84b30529 0x51a192c5c90835 0xbf42d841478f7e))) (q (q (w 0x177c013825a864f 0x172c13c425b894a 0x6f615f8887037a 0x502194c09f019d) (w 0x81451d433593d6 0x7f42b04205812e 0x177c192861683fb 0x12cc35082b0864b)) (q (w 0xd56392841c867f 0xc6207cc35301f1 0x14fc00143578b7a 0xda6133804486cf) (w 0x17443df830b145d 0x3e607c842e86f3 0xdee32686550fb9 0x10f411a870503c5)))))) (q (q (q (q (q (w 0x17c0ca80710376 0xdfe2ab8002846b 0x1b3a1c6c56908cd 0x4dc09043958916) (w 0xe660a680a30526 0x82410180a10055 0xdd41bb832f03d2 0x177421b81c10ac2)) (q (w 0x5341cc86170c32 0xd641f841c18146 0x612104c3850712 0x17e410483e9038e) (w 0x7041b741c78936 0x10040e341c1880a 0xdba0e3c80110fa 0x71c0828805029a))) (q (q (w 0x126c28a81910a22 0xe242d683f0829b 0x126c2ea8613070a 0x15340c241c78bf2) (w 0x71c104c5d507d2 0x5340e3c5f90936 0x126c28a81910a22 0x17e41c281c0829b)) (q (w 0x126c28a851107d2 0x4dc2d686188323 0x126c288851506de 0xb7c2d7831a826f) (w 0x28c1cc81210c32 0x67c0a6851106de 0xfb40d4849b0a2a 0x18640f485dd0ac2)))) (q (q (q (w 0x28c1cc81210c2e 0x144428a85f9070a 0x6a61b7814d0936 0x6a40ce813707e1) (w 0x144428a83850712 0xfb40e341378936 0x6a429e85608353 0x175430b8613040e)) (q (w 0x17e41c28137100a 0x4de082849b0a22 0xfa410481c11009 0x14542fc8385026e) (w 0x4de082849b0a22 0x17e410481911009 0x64624d81050a22 0x39440285550f6d))) (q (q (w 0x4dc0d1819107e2 0x14541c28389020a 0x28209bc49b0a22 0x100416884730526) (w 0x1ed2050c49b0bf2 0x14442d681850a9e 0x185c05088010c26 0x126c28a85f910fa)) (q (w 0x242050c137029a 0x5a43ad41378112 0x7a40ac414d82fa 0x186404085dd0ac2) (w 0xe2a0acc3990c2e 0xd340e2802b01e6 0xa4c03e86170bba 0x17e41c2812103d2))))) (q (q (q (q (w 0x1f616186188057 0x28c01541858af6 0x17e4443806900ce 0x10e4221836f0582) (w 0x135c24d80a1087e 0xc7a015c6570fda 0x19e40b857b0b7a 0x641728005026d)) (q (w 0x158403a880d01aa 0x19c1f886a103fa 0x1c0408e86170bba 0x3c4015811b058a) (w 0x17e444383850712 0x10fc21c844306de 0x126c32b85170142 0x564001402b89ae))) (q (q (w 0xdbc0158193033e 0x126c2fc83850cae 0x17542ef84628057 0x11bc05083990c2e) (w 0xac24d85f90cae 0xde430b4067834a 0x41440040698b86 0x177c06ac8050143)) (q (w 0xac28085d50237 0x195c001806908e6 0x19e033849b0bf2 0x1a60f185310391) (w 0x24dc49c861300ca 0xc2c18887bf0396 0x126c44380670586 0x64c01586570bf2)))) (q (q (q (w 0x19600181a5034e 0x994034805101e9 0x1efc0e58285126e 0x184c161830b0622) (w 0x96408d88870c2e 0x17e424d800300ca 0x6940c9802b0cae 0x19626c878080a3)) (q (w 0xac32b87ed0f6d 0x1fb43da402b80a2 0x195c05888730896 0xac082805100cf) (w 0x195c0de80448057 0x14600185df094a 0x17ec034c4470635 0xdc434182bf0256))) (q (q (w 0x195c2528051008a 0x67c44689d280a3 0x116022805100ce 0x10da028c0eb0da1) (w 0x7cc4a3406786b6 0x2c61278045100a 0x2c43fe83971001 0xa040344045808a)) (q (w 0xa6c223406984c6 0x14dc2e940b18636 0xfcc484411b886e 0x80c0f1803d0236) (w 0x2c42de830d0506 0x140430b84750a0a 0x48c3f6815d0c2a 0x1a40158875097a))))))) (q (q (q (q (q (q (w 0x5c105411b8cae 0x5e21b832f0372 0x172427e85050c1e 0x1fdc19c8984823b) (w 0x1b6440787631036 0x174095c0fd0d1e 0x78c01e8717070e 0x15fc02ec5810406)) (q (w 0xa0c08e8619028e 0x111c18d82e50b7a 0xe5c015811b0bf6 0x238c3f6815d0582) (w 0x46e0798657097a 0xe5c015808100b9 0x238c3f6815d0582 0x1762ee8657097a))) (q (q (w 0x186427e8505002d 0x16f4186828300ba 0x46c2df85c30162 0x3ac09187ed00d2) (w 0xac43a8657097a 0xf14113401781e6 0x10dc1978009078e 0x17625484fd0a0a)) (q (w 0x14441dd839d0011 0xc0c0954069886e 0x242bc857d0a92 0x1a61cb806909b6) (w 0x1a41c383830e2d 0x174471815d072e 0x150c29f812a80d3 0x1574034843f0606)))) (q (q (q (w 0xde40e5828500ba 0x5c18583110f7e 0x14447180eb01e6 0x12f43f682c102ba) (w 0x114204802b0cae 0xe5c3bc4017872e 0x151c4024017802e 0x5e00b8045020a)) (q (w 0xae26d843f00cd 0xa00bc0170005 0x5c0d286570fda 0x1162a88002802f) (w 0xcb2028c1e30005 0xb7202ec0f301d6 0x4a2033c5c50ba2 0xa8c09440698542))) (q (q (w 0x2c61ed88b88103 0x46e0cf87af0639 0xa08ec09f01e9 0x11d430541298a92) (w 0x4ae1998525083a 0x8c209bc6110a75 0x1af20acc6690d56 0xc8a0c8c7eb0a8e)) (q (w 0x106a0c9c31d0f76 0x113c20d41a98bce 0x14b413889e2837b 0x21ac41688370d96) (w 0x83433641c18672 0x14ec0e9855a838b 0x16d42d98460838f 0x3144cb41c98c06))))) (q (q (q (q (w 0x9601480248397 0x74e04d83c10121 0x220f1c2390f5d 0x24fa0f9c4b10942) (w 0x28c09c41fd86be 0x11b40924203813e 0x81e2608a08824b 0xa104c2250111)) (q (w 0x24f4318405980b2 0x42e08581488417 0x1462067c005019d 0x78c3f24149871e) (w 0xf3410441e38f62 0xfe01f808c8413 0xfa021c63f0085 0x5ac27c403f8c7e))) (q (q (w 0xc41a0408d8992 0xa018c36d06e6 0x132417f405f80be 0x29605287d2844b) (w 0x23ba005c00b019d 0x33e11c880d0f5e 0x89e2f1834b13bd 0x289a0dec5d90379)) (q (w 0x88c45d42398c76 0x18ec2fb86330a66 0x20dc4f1424f8bbe 0x167c3938259905a) (w 0x88c2cc42718ad2 0x1761a3805c8447 0xce42b486770d95 0xa12140c82d10d6)))) (q (q (q (w 0xb8a149c6370b96 0x157a148c29103f2 0xf0c50a42c182f6 0x5a43bf42d186c6) (w 0x2d4063819085bb 0x1d840b6879c816b 0xb9639f862285c7 0x76e0ed83610439)) (q (w 0x1c5a03ec58100f9 0xaca17fc4990946 0x179c44042b38c7e 0x9460f482508617) (w 0x1920d7c195035d 0x19540a340658bfa 0x33e0cd80ce828f 0x3e2036c16100d9))) (q (q (w 0x85c04440f985da 0x6420b0c09b0126 0x45c08980098012 0x45e08287fe8227) (w 0x8f210bc5ef1229 0xae4158423d87da 0xae61fa86ca8563 0x21a2176c5470f89)) (q (w 0x207a186c86b105a 0x152c12942ed85da 0xc8418e81f90416 0xd4410e41f985d2) (w 0x3ee16180fa8417 0x24a10ec3490839 0xe2425a42c3874a 0xa941ca43118702)))))) (q (q (q (q (q (w 0x192c032431f82f6 0x7b42ff86ea80cb 0xcbe2fb8666865b 0x186a126c24d0005) (w 0x78c0fc43418b8a 0xc120fcc64b109a 0x2921a4c2610166 0xafc052434b8f5a)) (q (w 0xd362fe8632857f 0x33e3d780cf1111 0x8721acc4e51379 0x2dc0c8421d8946) (w 0x17bc45640b78192 0x21142da821886b7 0x139c0f942198982 0x3bc074819102b6))) (q (q (w 0x1fd2074c43b07fe 0x642077c7c10a92 0xd8e079836181d6 0x3ba1b7c0db0321) (w 0x17c433640ef86fe 0xdce4ff80a486e3 0xa6421183150669 0x5042df85c908e2)) (q (w 0xa6620180f48283 0xc6a0dfc1bf0c19 0x21dc00143158d4e 0x13641a643358caa) (w 0xdd646d842e869b 0x146a0e4c8e50391 0x67c0fc437787ce 0x12440e4815283f3)))) (q (q (q (w 0xba407d41c98ad2 0x20b441b833081f7 0x49409c43318ad2 0x7ce0f9802686f3) (w 0x15a44168837076d 0x2940658a208707 0xdc62b88370870f 0xe0c140840b0381)) (q (w 0x16440ec41c18ad2 0x15a419c825883b3 0x149c2dc81f48707 0xcc21c5c7410e3a) (w 0x20dc2b482590256 0x96618280a48257 0x26404981fb00fd 0x26006800883f7))) (q (q (w 0x36255845f093a 0xdda004c00f0011 0xe2c10b400f833a 0xeac1b643058ad2) (w 0xcc639386d507a6 0x44c09d807107e1 0x161c1d94113800a 0x19cc14e895c8277)) (q (w 0xce441683830502 0xc1619c83048503 0xb625d847b0059 0xdb624f84af0011) (w 0x28721bbc3e50011 0x136400443838492 0x3e0078515043e 0x56a10fc22f1319))))) (q (q (q (q (w 0xaf4052438b8966 0xab61c282ac857b 0x292104c2090121 0x1724210438f9202) (w 0x16fc32043958b7e 0x32e06580a48733 0x29205ec0bd0149 0x30c10e426184c2)) (q (w 0x19540c2439d889a 0xe8e2a887c2830b 0x292163c2c70149 0x9e405241b7836e) (w 0x9f613e80a484f3 0x29213fc27f0149 0xaec052427b84f6 0x31606280a48577))) (q (q (w 0x29213bc2770149 0x2cc05240c7818e 0x2e605c80a48167 0x292060c0c10149) (w 0x176c05240cd819a 0xec62f380a4875b 0x2921dbc5e50149 0x97405241bb8376)) (q (w 0xb3e13382ce84bb 0x29212fc25f0149 0x9d405241c38386 0xb2616480a484eb) (w 0x2921dcc8510149 0x23a405243bb914a 0xf1646580a48787 0x29215ac2b50149)))) (q (q (q (w 0x260405243c7918e 0xf3644d80a48793 0x29215bc2b70149 0x260c05243d192be) (w 0xf5640180a487a7 0x2921edc9d30149 0x34c05243e59122 0xfa633d80a481a7)) (q (w 0x2921f6c9230149 0xcac05240418082 0xefe1df80a48657 0x29201cc0390149) (w 0x1a5c05243f18e0e 0xfde51a80a487e7 0x292121c2430149 0x74405243f98e7a))) (q (q (w 0xfee41880a483a3 0x2921fec8990149 0x10f405244019106 0x53e0a780a4880b) (w 0x292203c7130149 0xa2405241cb8396 0x4c613381308513 0x292205c87b0149)) (q (w 0x99c1944235846a 0x6a60d480a48653 0x292185c30b0149 0x99c00540b5816a) (w 0x99e30680a48017 0x292206c7cb0149 0x6fc052440f8832 0xd261a480a4837f))))))))) (q (q (q (q (q (q (q (q (w 0x2002052c2810149 0x8341b842818aee 0x1284258800886e3 0xba432581488823) (w 0x15dc402414989be 0x18dc19786348827 0xdde1f08376865f 0x1c5a1f0c4010815)) (q (w 0xa2a1cdc46b0736 0x16fc013428b82b6 0xdf44a283768833 0x3cc3f5835d087e) (w 0x1de21aec0eb1262 0x6a43f58675036a 0xffc0798343037a 0x6a6075835d087e))) (q (q (w 0xac0d481b30011 0xac00441a987fe 0x6a4251849907fe 0x6a62bb87dc8057) (w 0x3ea0d9c3790285 0x41c840fb8c7e 0x6f62018a008003 0xe241c283ef02c1)) (q (w 0x2ec06f8071026a 0x2ee0ca8007000a 0x4d61c083e303f5 0xa0cac0b904f9) (w 0x92400141fb8496 0x17dc31588e68493 0x1de25880768497 0x12cc162819b05b1)))) (q (q (q (w 0x8ce11980028687 0x9da1aec4d70e2d 0x15f400443778376 0x314012835486f3) (w 0x6ec001437d881e 0x26821c2c2670703 0xa1c8c9c91092 0x17420d43ef8816)) (q (w 0xa0202ec3ff0876 0x100e2bb881f0906 0x113440281e11001 0xf7438f41e18886) (w 0xe601c80028843 0x104a212c3770005 0xaf413b442981ca 0x10b60db80028857))) (q (q (w 0xa026c04d0005 0x2f421541d583aa 0x6fe15d81be8857 0x1eea0e1c1c304cd) (w 0xfec191831d04be 0x1d8a133c1970856 0x73c00142bb87e2 0xe601c8800839f)) (q (w 0xc8e2df85cb04f5 0xfe21f8c1050851 0xe21fcc139024a 0xe61f882430aee) (w 0xe32121c3db05d9 0x200440784c102ca 0x206c3d1878d1042 0x9640e583b71012))))) (q (q (q (q (w 0xe4214825d07ca 0xe0c03d41cb8486 0x4e401089af074e 0x64c02081e9077e) (w 0x1060cb827704ce 0x1ee0c885e90a5d 0xd24020819706ee 0x9dc4d783f88327)) (q (w 0x70c03d4243832e 0xd2412f81930486 0x65c01c866104b2 0xe61ed81cb0082) (w 0xddc03dc0e106dd 0xfb412e83fa8327 0x10602081a50a06 0x97410183fb135d))) (q (q (w 0xeec297801b0322 0x69413b81930082 0x6c1b740418072 0x69413b852f020e) (w 0xe2409141c38072 0x7b4129829b02c2 0xc7418c821b0a16 0x6440df85bd03ba)) (q (w 0x694070810301b6 0xf941db89af04ba 0xe413b83230386 0x47a01cc1930082) (w 0xd140c8844704c2 0x6dc1bb80dd05c2 0xc01c82770646 0x36c21287ea8073)))) (q (q (q (w 0xe601c854101c2 0xa017c815005d 0x4441a5404183a2 0xa01cc25d0072) (w 0xcaa017c429005e 0x15dc01c802f01c2 0x26c1e08088805f 0x6840f3824504a2)) (q (w 0x1f8c309403980a6 0xaa4245860a8113 0x1de03b834e81bb 0x6ca08fc111028d) (w 0x7a416380750406 0x1dfc11a879880eb 0x6ec1e3878c8247 0xaec3f54161846a))) (q (q (w 0x6ce17d83ee8327 0x18b4314800d0a29 0xf4c0e3846303b6 0x2f40db810f0a92) (w 0xad41f480c7016a 0x29642a184010e7e 0x57412e80030816 0x9da087c3670aee)) (q (w 0x296415a8203135e 0x27c1f0836704ba 0x1d9a04fc15d021e 0x1d92087c17502c6) (w 0x1e320dbc10f05ba 0x1e8c04f857702c6 0x52a04fc1b30aee 0x191c1f683c90a0e)))))) (q (q (q (q (q (w 0x97452c80e3056a 0x1d403883e106ce 0x1b841fe875700eb 0x574180816902da) (w 0x43c07980eb09ba 0x6cc04f80e5036e 0x534063807481c7 0x6dc07187670f32)) (q (w 0x39426e80eb01e6 0x57418081b3013e 0x1e740b4877280eb 0x394078809f8a3e) (w 0x1d40d9809e81c7 0x27a41798124821f 0xc444d784eb0272 0xfa4202832307da))) (q (q (w 0x2f452c83e1056a 0x43c06f80db07ee 0x15dc0ae830104ba 0x38e03a80e306ce) (w 0x43e0bd81710efd 0x43c3d381630f11 0x38c03a80f701be 0x9bc02d8772821f)) (q (w 0x16e03a80e3021e 0x2cc00881630f31 0x58c3d140758182 0x1d6a059c4590f1a) (w 0x1dfc3cc817900a6 0x44029875881c7 0x36c071816302da 0x460ae852f020e)))) (q (q (q (w 0x4406280d100e9 0x64a008c0df0166 0x14e0ae87a302da 0x9741d683d10321) (w 0x38406d810300a6 0x2082029c0df02ba 0x41c22c87a303c2 0x2f417680df00a6)) (q (w 0x16c0ae801107ee 0x1b940b887988023 0x16e27682e280a7 0x58c0b881610f71) (w 0x36c029805b0182 0x14e00880df01c2 0x1e740bd81230f25 0x38406d805b00a6))) (q (q (w 0x4e2008c01101be 0x14e03883c9015e 0x16e3ab81810ec1 0x1d60be81830ee5) (w 0xad400d82f50509 0x9ec13e807105e2 0x1b841d6801b879a 0x49c12e877907fa)) (q (w 0xeb4063801a815f 0x2bc0c08809116e 0x1d402d80ed01ce 0x440ae825d013e) (w 0xfac00681128037 0x287c11e83e307ce 0x64404180c700e2 0xa1407380ed0426))))) (q (q (q (q (w 0x14a006c25d05ee 0x15dc3de4053818e 0x3600682b500a6 0x15dc3d181690ef1) (w 0x440ae801b001a 0x1b842068002801b 0x1d9c07680e707fa 0x1de43ab83ad02da)) (q (w 0x6e00681270022 0x6c0be85770ec5 0x5d43bc400d801a 0x10b41e1401b8f1a) (w 0x342bb801a80a7 0xef41cd400d8022 0x6e0cd81e28023 0x772021c5f70085))) (q (q (w 0x1401c405b84ba 0x1d62bb81c68073 0x87a007c19d001d 0x63c067408382da) (w 0x2262ef8088813f 0x50a057c3ff0531 0x8fc00140b38282 0x3061208002817b)) (q (w 0xa062c1b90005 0x77c00140c7846e 0x18e0318002819f 0xa02ac0550005) (w 0x269c14240038096 0x23e097808e8097 0x15a42dd82690a51 0x38e26d835c81a3)))) (q (q (q (w 0x10ec44780f30515 0x25f2073c3ff0966 0xc0c49541038b16 0x1082087c7f70ec6) (w 0x16435241138ace 0x1a7c07081908247 0x4940268190824b 0x48e06d8123024f)) (q (w 0x142097c58b0311 0xe042074139818a 0x52e01383288283 0x2620a6c6af0249) (w 0x1641b74161849a 0x1cc01c4163809a 0x2f402c81388073 0x1744132832d0322))) (q (q (w 0x3842c585c50b9e 0x4a416840738206 0x7ac2e585cf039a 0x40c070858b03ce) (w 0x2022039c2e900e6 0xba418a40e18aee 0x5a60d880508273 0x12e2c781cf0095)) (q (w 0xdb427183791085 0x22201fc03f0086 0xacc3b7836d0862 0xfe01f83ff0bee) (w 0x10e00280550411 0x22622681a50245 0x524093839d0011 0x19422681a501b6))))))) (q (q (q (q (q (q (w 0x7641a6800880cb 0x2c27f80668013 0x252c05e80f50642 0x98c0f682110c66) (w 0x35c0fc85cb04ca 0xba400480650206 0x252c20c83628013 0x642005c3ff0872)) (q (w 0x14a026c04d00b2 0x1eba029c87f0592 0x12e17481390096 0x8cc22085ff1205) (w 0x19618c8229017a 0x66403189670249 0xa44028406788ae 0x9241c941238506))) (q (q (w 0xc84119811a824b 0xce40e0411b833e 0x173c07d832c824f 0x40c06b89390596) (w 0x35e31f82e90b16 0x130c1fa816f1089 0x40c2e5894a81f7 0x52612e81028273)) (q (w 0x6420b6c0e500e5 0xa4a001c00300aa 0x5f63d78175839e 0x60e01a8033073d) (w 0x89a01fc63f007d 0x10c401341898192 0xffc07589390322 0x64e0cb8318831f)))) (q (q (q (w 0x1de209dc4c50275 0xa1c2bb819d81ca 0x6ce2e58340834b 0x26e20dbc4c91371) (w 0x8e41ac41b985ae 0x52c20f41bb849e 0xce402389f28297 0x1762ef805c808f)) (q (w 0x2da0dfc23313e1 0x55c1d480b301e6 0x172c07381bf023e 0x177c23a81f7052a) (w 0x2ce0d287dd058a 0x2dc0c8871b13bd 0xd0c0cd8076823f 0x277c19989f30606))) (q (q (w 0x13240b580f3016e 0x3c43fb87a307b2 0xdec40d836701ce 0x202423a82c50166) (w 0x1de2ef81a50fba 0x161438b858b13f9 0x159c0f6859f00fa 0x186414781bf0bf6)) (q (w 0x1cac40d82ad0c2e 0x4da03ec08d0e1e 0x173c0d984330ace 0x162408540b3850a) (w 0x16f409d83b303de 0xffc01380b305aa 0x1a7426481770bbe 0x234387872b0e2a))))) (q (q (q (q (w 0x131c028410b86c6 0x1efc13982330362 0x162c055810b053a 0x1c243488681108e) (w 0x1e8c264808d0e2a 0x1743fb83d901e2 0x6943ee84751036 0x5dc24487e9102a)) (q (w 0x1dc3c680a91012 0x25202ec5770ef2 0x1c5c2d68021010e 0x228402a857900a2) (w 0x63c09081910aba 0x6ac07980eb050a 0x206407885bd039e 0x6140a381fb03d6))) (q (q (w 0x11d403b805d06f6 0x15dc3bc81a50fba 0xfa010c5df07fe 0x11d401088210376) (w 0x862bb81a50fba 0x924186858b02d1 0x27cc3b1870b007a 0xf6419c804709f2)) (q (w 0x1fda01ec80f1036 0x2b401e803f8252 0x6dc07887a302d6 0x20043bc803d86ce) (w 0x15dc3ee88090042 0x7ec03c4047834a 0x11c1bd8185058a 0x2004242878d08ea)))) (q (q (q (w 0x15dc3ee88090042 0x17140814047834a 0x1f74242878d0092 0x2004023882108ea) (w 0x15dc0d288090042 0x11e2c280748043 0x14a400a83510a3a 0x1fdc181826b1172)) (q (w 0x203c09485691392 0x1c2c416883706ce 0x13240b583df02a2 0x3c400d87a30ec6) (w 0x122c3c681a50fba 0x1de4330881f1036 0x187c2bb88090042 0x1c402a809e8093))) (q (q (w 0x2c202ec18705b2 0x1de3fb87630606 0x12203cc43b02b5 0x434087404984aa) (w 0x17426a83b5075e 0x2054213814501d2 0x5d2043c81b0fd2 0xb6403887af0086)) (q (w 0x3f2021c19b0492 0x1c9c348882d0456 0x74028408d8e5e 0x1e044ef831713ca) (w 0x40c2c585cb0b8a 0x1e0648005000e 0x167c032858502f9 0x9b44b4406585d2)))))) (q (q (q (q (q (w 0x1a4441b85b301fa 0x1943978727011a 0x203c2b48303000e 0xba402183650312) (w 0x18da003c81b0ef2 0x27cc2c283330732 0x1d8c181817f002a 0x13a4177805d010e)) (q (w 0x206c1ec80c91042 0x1a021c0790fee 0x1e43fb83d90972 0x1de43d1816b1036) (w 0x8c40458076800f 0x191433686a90756 0x17c4509820f03e2 0x1c3c41688370e56))) (q (q (w 0x1c00a84f90e16 0x1f7402187a302d6 0x1de43f48815034a 0x1244108479090e) (w 0x206c1ec880f0ad2 0x1e340c480790fee 0x207c24188010916 0x11d42bb88090042)) (q (w 0x1924025400786c6 0x1e340d287dd000e 0x2024010881f0916 0x1e2bb80491042) (w 0xffc23a8027128d 0x1e3424888010872 0x6943ee8017103e 0x4443d74015800e)))) (q (q (q (w 0x32401386790b8a 0x10e401583ff128e 0xf3c0184021833e 0x9e03880550136) (w 0x124440085e30029 0x1f7400b881f0f1a 0x1c5a015c007034a 0x1442398019043a)) (q (w 0x16f416f80bd0242 0x942c581fd1272 0x544a380eb0b7e 0x3c421c83ff08ea) (w 0x207c3c684911002 0x1c0d287dd002e 0x6405e8050802b 0x6c40c7821d0b7a))) (q (q (w 0x3ac13980f30322 0x12e4071858b0156 0x1cec3408847002a 0xac40789690e8e) (w 0x2a415488010872 0x17bc23a878d0922 0x5c40f881b1042 0x1de400381a50fba)) (q (w 0x9240138946802b 0x75c3ae87630d6e 0xce409386d50662 0x67c3f48815084e) (w 0x15a423a80211002 0x1f7400b881f101e 0xd9c01f881b034a 0x560038779002a))))) (q (q (q (q (w 0x1e34248800b1001 0x1f7400b881f08ea 0x540fc8007034a 0x95400381a50fba) (w 0x1ec405e85bc800f 0x560cf811b0017 0x1e0728577000d 0x1f418780b30295)) (q (w 0x1440d88273053a 0x2a40d582490006 0x1c5434083d901d6 0xffc43e870f0e56) (w 0x3c43d184c90156 0x1c2c43581531002 0x211c2c58821101e 0x4a43fb88d70e12))) (q (q (w 0x1e340bb800706ce 0x202406b881b0ef2 0x9e18180fc804b 0xd5c015c0c5128d) (w 0x1440d88273053a 0x9401382490006 0x3c43d184c90156 0x1c243488681108e)) (q (w 0x4a43fb88d70e2a 0x206c00380d71042 0x1e34054880902ee 0x962c580eb0ef2) (w 0x203c09486cf0fed 0xaa4003803186ce 0x5dc40d8025103e 0x963bc878d1012)))) (q (q (q (w 0x173c131809d0a75 0x14401585bd050a 0x1a4401382490006 0x4a43fb88d70e2a) (w 0xdb41af858b01d6 0x2a40bb881b000e 0x1fdc1ec8a5e804f 0x20041b3880f0252)) (q (w 0x5dc40d8007004e 0x1de43c680a91012 0xaa40184025804a 0x1e340bb8025103e) (w 0x206c4048779000e 0x223c18780b2804b 0x1f407980b7023e 0x1cac2c5836701d6))) (q (q (w 0xf643d182250e1e 0x208407387f701e2 0xffc2ef82470966 0xb1440d8809000e) (w 0xf406b8820804f 0x20243bc80271002 0x9ac3774025804a 0x203c09487f70d9e)) (q (w 0x5ac40d8367000e 0x9440f80f10f46 0x6d412a88090ef2 0x161c03640258ef2) (w 0x9e1ee859f0b12 0x5a2015c0eb0005 0x2440e98273006e 0x69c124802b01a2)))))))) (q (q (q (q (q (q (w 0x1fa440a80270ec6 0x1cac3a0871d0fee 0x57c099806b0e86 0x2a434080f10f46) (w 0x182c3a386990ef2 0x207c154881b0ad2 0x9e0038025002e 0x203c01381391041)) (q (w 0x9e012878d06ce 0x82015c367101d 0x860138025094e 0x1c41083050055) (w 0x206c0128017103e 0x1f7401088010fee 0x943ee802703f2 0x3942b282550252))) (q (q (w 0x9240018050800f 0x1e2bb80068007 0x4bc3b187090675 0x1984245878d0036) (w 0x13bc2608369103e 0x1c40288211036 0x1d141b840218ef2 0x3f4097868a804b)) (q (w 0x134c3c683030152 0x57442b819f034e 0x20844048007100a 0xc4c02840278fba) (w 0xa4011801d0286 0x1e3400a80b70846 0xc0c0b980fc802b 0x6c4001801d8ec6)))) (q (q (q (w 0x1d1c348868104e6 0x206c05482a91392 0x95c13287bd002a 0x3b449c82850596) (w 0xe00b881f05ce 0x49403a8351021d 0x20a443882d50b0a 0x147407c86fd0ea6)) (q (w 0x1e343398529067a 0x25a414e82a904d6 0x4bc39d86d30e32 0x205400187a309a6) (w 0x17bc3bc8007100a 0x203c2b487f71042 0x162c00b881f1036 0x1d3437880248007))) (q (q (w 0x49c15c83310e4e 0x2b419c848d08fa 0x203c2b480031002 0x207c2f7802706ce) (w 0x1fa40108809002e 0x2014410881b102a 0x1c3fb87dd08ea 0xda440f40158ef2)) (q (w 0x7a010c007100a 0x2f40f687bd022a 0x7e17387af0632 0x1de414381290029) (w 0x129c0428204802b 0xc8417f85070946 0x92417380030632 0x94054801c804b))))) (q (q (q (q (w 0x134c25387a30f1a 0x148409780270006 0x1cec3bc87dd0056 0x4fc40487470d22) (w 0x17bc30387450e22 0x206c00a88210042 0xe00388050fee 0x1bb400188d91001)) (q (w 0x1c40286070e82 0x842f780150ef2 0x1cac0e240039042 0x1cec3a1884703fe) (w 0x1fa40158569122a 0x206c00a8805102a 0x1c3fb88210bde 0x8400182a7053e))) (q (q (w 0x8340eb8158804b 0xd9c4078337109e 0x1d0c42388b30e56 0xf5c301873b0e82) (w 0x5440a80250ade 0x1fdc41085ef1036 0xc153829f0ef2 0x15a408c40038042)) (q (w 0xe0948002804b 0x201439d883300dd 0x85c0154027800e 0x8440d8015004e) (w 0x1de414380031042 0x7c2c982928007 0x560c382e90b16 0x122c261878d0f46)))) (q (q (q (w 0x11d40018007100a 0xec023401f8972 0x203c05b833304e2 0x17441b3841f0836) (w 0x206c08185c50b9e 0xf6424584650f1a 0x1fdc40d800709de 0x22013c00308ea)) (q (w 0xa640480098c96 0x1f740018021004e 0xccc0bf89f2804f 0x49420d87630606) (w 0x1fdc08185c50ba2 0x7c232803185d2 0xc40d84ef07b2 0x11d43bc80070fee))) (q (q (w 0x7e154878d053a 0x1e3400f81f91011 0x843ee80270552 0x210407e401f8006) (w 0x1d8c18184b902ce 0x79400785150f46 0x20243c6864b033e 0x100c05683f50922)) (q (w 0x201400f880108c6 0x18043bc80070fba 0x3e23a80030042 0x1d04419871d01f1) (w 0x7cc3c6401f8e76 0xb2c367859102ee 0x203c3de82931272 0x1fdc40d83670b16)))))) (q (q (q (q (q (w 0x1e8c00182e90ef2 0x201440484650986 0xc00484b9000e 0xa4c2c884108013) (w 0x1e8c174858b002a 0xc40288090986 0xaa43c684b9000e 0x24154878d03f2)) (q (w 0x294430340098006 0x1c2c38488371066 0x1c40283d909e2 0xc3fb80291036) (w 0x1044105810e802b 0x40c01885cf024a 0x1fdc1ec82e90b16 0x13c438688b31036))) (q (q (w 0x206c404846507b2 0x1de400387f70006 0x54154878d053a 0x54154878d03f2) (w 0xaa001c0030012 0xc40083f503ea 0x1fdc3ee881b100a 0x4a40078021000e)) (q (w 0xe12a8779050e 0x1c22004c4350399 0x130427c800f825e 0x201440d83d91042) (w 0xc0b687f7000e 0x37c00140158fba 0x1fac1c481828043 0x49414b80a31462)))) (q (q (q (w 0x12cc09e81af0492 0x1e343b180bf058a 0x843d1816502de 0x3543ee84ef0006) (w 0x540ae8007103e 0x41c061818c802b 0x4a400a40278316 0xa633a8732802b)) (q (w 0x272200ac2550029 0x4c1b3880f003e 0xc2608733102a 0x206c3fb8007100a) (w 0x208400380728027 0x1f7400a80030026 0x3741ef88388027 0x6843c687630916))) (q (q (w 0x534001815d032e 0x203c3d185690986 0xc22883a3004e 0x37200fc007100a) (w 0x23343788745004a 0x2004003880507ea 0x960018063003e 0x198407d801b0ec5)) (q (w 0x1e8c402880109de 0x943c6802100e6 0x18c00f88010906 0x1f74003881b0026) (w 0x95400180150c02 0x8c1cc833e8027 0x2fc399814306ce 0x2c18e401b81aa))))) (q (q (w 0x4b43c6801b0cc2 0x4fc27c847502ba 0x206c1ec812f0e12 0x130427787f7053a) (w 0x8ea005c8051042 0xb542de81470af6 0x206418d81bf02ba 0x207c082887d06f6)) (q (w 0x6e3ee81fb0982 0x15143b180390e65 0x20a43d187530e22 0x64c16a82e70b7a) (w 0x7ec00d82a90f1a 0xa743ee80030016 0x208426087f70026 0x5c007100a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644251733),(1,16644243509),(3,1761333),(4,77077359933166607154905254),(5,9372062992109712965685),(6,4362502177),(7,194072325898327),(8,136354408931537),(9,1116946038197289013),(10,1116960883818889269),(11,16980385985),(14,84633957858883694424694804),(16,16644300853),(20,1117013668162773145),(21,2031716),(22,436899197472735261),(23,12953264180),(32,12953559092),(34,1876169),(38,10268852361),(39,1117003218775326857),(40,96768164659336),(41,16979959860),(42,9731907717),(43,86441664509200697687007261),(44,10268778629),(45,106114416164916),(47,10268844169),(48,136352931848208),(49,13490135177),(51,123708548292761),(52,4685909879623765975069),(57,140202095419545),(58,8855509137451392762054),(61,1253508),(64,4686035998006323879967),(65,96718751551107552250159121),(68,123709353894041),(71,5517013501037429796842939644780552),(80,16644735063),(82,126035128889805807785943092),(83,13577312604388260847633),(87,959382729711091846),(90,86321663098932),(92,117107988783156),(93,4868332968512300235693847414374533),(94,12953460909),(96,11879686289),(98,11611185285),(99,16174686383),(101,117108525670452),(102,117107988668468),(103,1450149),(105,8412688192242478899252),(106,16644751572),(108,16644251678),(112,1835104),(119,13489799240),(128,1026935627428962436),(130,712789),(132,309519165702374330993159118865),(137,13577871053489223245841),(139,125358553464919),(142,963857191877648518),(145,105016045371528),(148,201),(149,1032507282617245916113484423228),(151,227057674731607),(152,1144053400016183349),(154,557135585493246925617446846596),(160,117108257103924),(164,17114341428),(166,972894628239057032),(167,139102516387892),(170,1860056470931382303),(176,8892267480221159112840),(177,1253513),(200,9798992004),(202,9002970472558433034292),(206,16644759576),(212,1572928),(219,1117010913611489375),(220,1117010913611227199),(222,604183655912936424537983180932),(228,37783101282028116576018457),(230,9408857399971791863974),(231,1433767),(234,1368199),(246,12483674284),(250,37783101282031965672456265),(259,38388006895682650913603616),(267,14020097521898996146268),(268,4685909894469454905376),(273,1144046262788145343),(278,188022595969055),(293,9408979022452981727423),(298,241),(301,626466576952128180762808254664),(302,1466420),(304,12013690932),(314,103914923008052),(315,103365100077108),(316,1098981675118133300),(317,1098981675118002228),(318,1098976176620339252),(319,95118292983860),(320,1736788),(324,9445872497402972569652),(327,1153060608063275196),(328,12819341489),(343,34156213124710336557350944),(344,9335178530960543432861),(346,103915527053364),(347,139100905914420),(350,106115556941876),(351,139101174472756),(352,4612235510914549817373),(353,62871706672328035255042184),(357,14161526950),(358,9445881522747256512685),(359,7084401006900166230069),(361,2251609936497299083896645445173292),(365,1139547059999383758),(370,140200283308198),(373,119307279958088),(374,2064508),(376,12819202207),(380,881487060563713988631305281572),(382,16040476847),(385,1117002668414541833),(388,4949494795786518098501909433450628),(389,117110606028852),(399,37783101282034713646080029),(402,77380587498748243787415740),(403,77380144848943668400619695),(406,9408938480159857950892),(407,631424382291869182459486142654),(410,1139543209829449916),(413,12987016787982039588881),(423,1026932878649892996),(426,8117540287059971965060),(429,4686036004055584063548),(432,14429503620),(433,1761412),(435,229),(437,2535581005434108737882547497992209),(441,117110941655092),(442,3579091739247999762464),(446,990910679572750388),(447,1974473),(448,11074052148),(450,103364361756724),(451,959372834509135924),(453,9335025395928023670917),(455,1098981675117879348),(456,314474553079768619039928582175),(458,1130522268021588116),(459,139104932864215),(462,1013427027905290373),(464,13577312605486161862673),(468,131957302001805),(472,16443416628),(476,16442687540),(481,134153036398644),(482,139098758094900),(490,134698496589876),(493,139101174136884),(500,959364588843016244),(505,1153060607123234868),(515,139098758209588),(521,1753174),(522,9335065929974743187652),(523,1148557009039925461),(526,990910679573102740),(534,11611185204),(538,14966915271),(563,38388006945224996063715360),(585,2150173130585465956269840052797468),(681,1148554259522642124),(698,38386973864499874327928857),(699,249),(709,167),(723,29319661241973536102719517),(734,12953575596),(824,1153061707239112827),(826,990909029500002437),(831,240188780329896536974230421536),(842,1540300897388216351),(846,3547423),(858,633901773084911525537613578372),(867,3547457),(871,309519165702428384634585186336),(890,13134590742770001485897),(913,3449175),(917,3481969),(918,626473226892672720630689800245),(921,16644251780),(927,17114325164),(932,38387896273767753061204000),(963,111225787599526599590420497),(990,16644300932),(1046,3416421),(1051,3416445),(1055,37783433323428041827393568),(1071,1148557008301629628),(1079,12986944724889504325663),(1086,16980549716),(1087,16980549684),(1112,4686022481711024578591),(1164,96718234826099057001496593),(1170,954848893111279748),(1179,117658348617861),(1187,16644759684),(1221,14093884498192089202719),(1223,11946737727),(1230,12752142471),(1238,1153061709118423103),(1243,38388006895683750760792096),(1244,16644759582),(1252,14020097521898996146236),(1276,9335151509363249086651),(1280,604183655912936430039030988932),(1291,12987070831177568526368),(1293,1067478469435760772),(1307,37783433354953239218593817),(1308,12986944728737324933137),(1312,37782510954696409709248544),(1324,17114218671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2c3ee80730005 0x13c0a6400b800e 0x2014050845101b6 0x1e340cb800b000e) (w 0x1f7400980150552 0x21bc06c400b8006 0xf64260812f0e12 0xc40d87f7100a)) (q (w 0x95400388210016 0x2fc1c583548027 0x1e3440082eb0966 0x2040348105103e) (w 0x1c40280210f46 0xd94410800b0006 0xb5419740138026 0xc041d089190b0a))) (q (q (w 0x1ccc062832c802b 0xa1416580510b9e 0xabc114858b0b26 0x21f42fb86370b0a) (w 0xb0200dc7f707b2 0x6c40f86670ce2 0x17c2d384c30602 0x1c3c39580150ec6)) (q (w 0xf6443787150d8e 0xa8401087a31036 0x1c40287f702f6 0xc277800b0026) (w 0x3142c580508037 0x1cfc39980c100be 0xa8400a87630036 0x1c3c39587150d8e)))) (q (q (q (w 0x1e8c0bd83d910de 0x1fdc00980030042 0x13bc00388050016 0x8a4157401b9036) (w 0x31429d80510b0a 0x1ccc21a81cd009a 0xa142e7826304ca 0x4c001858b0986)) (q (w 0x5ec40d87f707b2 0x201400580210f46 0x14200fc01b000e 0xf2c02f80950402) (w 0xb6c00882290ec6 0x1cfc125867f1232 0x6c43e801f05aa 0xd9c407831f103e))) (q (q (w 0x200438a86c70b16 0x206c1ec85a710de 0xa840bd87f70026 0x2c01087a30986) (w 0x9540018007100a 0x5439680a68023 0x35440d800b09de 0x5600985f7000e)) (q (w 0x6e02f80bb0e65 0x79c0f585cf0011 0x159c12582b1050a 0x6c3b180a7002a) (w 0x1c3c363872b0b16 0x1e8c0b8886f0e2a 0x21f425985f701be 0x2014005810501aa))))) (q (q (q (q (w 0xf64008878d09de 0x4c00187f71036 0x11d400d4009800e 0x203c3c386cf0ec6) (w 0x21bc387872b06ce 0xa8c06f87a302e2 0x2c0018009103e 0x1e342778007100a)) (q (w 0x1fdc40d83d90022 0x4c4004c12904aa 0x105a005c007100a 0x1b0c395800b0226) (w 0x2243ee87f71036 0x2e00180091012 0xb34167858b05c9 0x20c410863d10be))) (q (q (w 0xa8440d84a50016 0x1f7406f87a30f1a 0x202400188010112 0x3fc095400b8012) (w 0xd9c40787870e4e 0x68c3b1800b103e 0x11343fb881b029a 0x2243ee878d0542)) (q (w 0x2440480031002 0x532005c00302c6 0x1134005819902c6 0xc00488091002) (w 0x2c00080028017 0x2e25280288003 0x463d18391103e 0x14241ca89ad06d5)))) (q (q (q (w 0x19d41a3855308ea 0x207c39980ff073a 0x1d8c00888210016 0x1f740ae81a30542) (w 0x22406f814d101e 0x206c0038805008a 0x19c3c6806308ae 0xc00488090002)) (q (w 0x95400388050142 0x207c00b87dc8003 0x62bb80008007 0x652003c1bd0321) (w 0x41c3400984c2 0x2600080088017 0x9e2008c9f903d9 0x413e40138002))) (q (q (w 0x5e000827e802b 0x9da00dc00104f5 0x4065401f8002 0x8e00080b88043) (w 0x21fa012c0010199 0x41d840278002 0xc6000825c8053 0xafa01bc00104e9)) (q (w 0x41dc40398002 0xfe00083c2807b 0xad2021c0010789 0x415b40458002) (w 0x12600083d4808f 0x34a025c00107b5 0x41f4404d8002 0x176000838e809f)))))) (q (q (q (q (q (w 0x101a02fc00107e5 0x414440638002 0x19e000814e80cb 0x16a034c0010615) (w 0x41b9405b8002 0x1b600082bc80d7 0x292037c0010169 0x401740718002)) (q (w 0x1ce0008380805f 0xdf2006c0010019 0x421640778002 0x1f6000838480f3) (w 0x102029c00100a5 0x40a040418002 0x600081488103 0x2462036c06d0035))) (q (q (w 0x64091408382f2 0xc40e7828506c6 0x1a402e8190810b 0x940c840878052) (w 0x1cc00a40238046 0xd84044c029004a 0x2004045c03101e6 0x10c0c8408d900a)) (q (w 0x120c4db404380c6 0x1e8c40f82d70992 0x3cc00680f10086 0x6e40db857480c7) (w 0x20240ce80630f1a 0x18e402808d0fba 0x23605e807900a1 0x7a048c0390669)))) (q (q (q (w 0x2760c8809b80e6 0xc40798041010d 0x644012809a810f 0x1740218924804b) (w 0xbc01880f30096 0x1bc04e40438072 0x3cc03983608097 0xa4010806c8137)) (q (w 0x96034802480db 0x14c01285bd1339 0x95440d40698072 0x20042338569013b) (w 0x26e4043816b0992 0x207c407802f0ef2 0x18c40283671012 0x9c0438042813f))) (q (q (w 0x15dc031809f100a 0x2004040807a8087 0x18e02181050ef2 0x92040c367022d) (w 0x21e0e781d5008e 0x1d8c01a803302c1 0x1fdc0268a3901ea 0x13e41e7837f08ca)) (q (w 0x4bc1788709035a 0xc40338087050a 0x207c06a818100a6 0x1304213881b0fba) (w 0xd9c021806301ee 0x286c0808326809b 0x11d41bf8465083a 0x6c063829d040e))))) (q (q (q (q (w 0xa40448021009e 0xd9c0188043084e 0x20040078a16813f 0x604160878d013e) (w 0x17bc331881b0fba 0x18c07b804d0c02 0x15dc02184c10c3e 0x1361b280ee801f)) (q (w 0x86423a86b50649 0x1954048817705aa 0x9440d878d000a 0x1de440f803900ce) (w 0x1342328367005e 0x10c007802f084e 0xa3415582d2800b 0x20fc4db874906ea))) (q (q (w 0x5dc245802d1482 0x2802016c5ef0982 0xbc3bc40398ba2 0x1b4039803880c7) (w 0xd9c014800b0042 0x203c016878c8017 0x119400587e9102a 0xbc2138063009a)) (q (w 0xd9c0028043001e 0x162bb80430142 0xc4044807b0ef1 0x1fdc03080988017) (w 0x19410a83d90442 0x6b43b18475079e 0xbc419d84f509f2 0x14c09782850e12)))) (q (q (q (w 0x3dc40f805f010e 0x166c33284c10016 0x34018861f000a 0x41440080430fba) (w 0x263c1ad400b8086 0x840e7801b053a 0xb04018878d009e 0x130401585690fba)) (q (w 0x2c2f780050086 0x34233400f8052 0x2042b487dd1002 0x10c005800f0982) (w 0x42005c577000a 0xc4034400f808e 0x462bb800b103e 0x15a40358a370f19))) (q (q (w 0x10c26080630056 0x442f7800b000a 0x41414040058aee 0x1607080050086) (w 0xc4079805d06c1 0x5c3de400b804e 0x15dc04e401185e2 0x1cc0428014802f)) (q (w 0xc40058047128e 0xf400282ed072e 0x12c3c6400b8826 0x14200dc29d054a) (w 0x2464114876300aa 0x27243a386c7060e 0x3ac4a380730036 0x203c00680f30b16))))))) (q (q (q (q (q (w 0x15dc1b380170372 0xd8a005c00b0826 0x162c02d808d0032 0x6604d8041003e) (w 0x104c00c800b0351 0x1422680768017 0x184c01b83088033 0x1442e385cd051e)) (q (w 0x166c01d803300ea 0xbf40948089002e 0x12940298065042a 0x21c0188285000a) (w 0x17b4458401b86ce 0x286c0d8861305f2 0x8c0578423002a 0x1425280190036))) (q (q (w 0x1c6409480310112 0x561b3800b02aa 0x8bc04183dd011d 0x5c3b18303003a) (w 0xb5c033878d001a 0x1a2c34386bf0fee 0x1de4001812902aa 0x1ef43d184a50032)) (q (w 0x41440080310112 0x36005800505da 0x105412d81010585 0x4d411180750b9a) (w 0x5c2cd80050c3e 0x173403a401b86ce 0xe94007841505fa 0x5c2cd83a900fe)))) (q (q (q (w 0x19c00284a50062 0x33c01f401d86ce 0x143c00e80950522 0x14c04480050036) (w 0x4a4043828500ce 0xd401980310076 0x8541d4800e8037 0x142c28680990126)) (q (w 0x166c01980350036 0x14c00284a5002e 0xd9c0438031050a 0xe942868096801f) (w 0x1c1108101069e 0x2bc02382910846 0x3400780250046 0x1e8c1428129002a))) (q (q (w 0xc404480870f7a 0x640018049101e 0x200400282ed094a 0xe1b3800b020a) (w 0x15c1a986f50925 0x85c2178695045a 0x20b441b87231392 0x1d543a6874f0d3a)) (q (w 0xb543d1898b09a6 0x1fdc2c582850f7a 0x13bc20480890252 0x2054018800b000a) (w 0x5c001880f0fd2 0x443d1400586ce 0x162c14282d51316 0x1c4248874d0f1a))))) (q (q (q (w 0xfd409487f703ea 0xc400580051002 0xd9c00b8003101e 0xc452c40038aee) (w 0x1bc022801e800b 0x164091807c800f 0x7243fb400b80f6 0x1c006c78d0252)) (q (w 0x203c04580f30502 0x14c40f881b000a 0x1e4005877904aa 0x162c14288210e7e) (w 0x1e1b380030062 0x4c0c880330245 0x2601880290012 0x3043fb81090ec5))) (q (q (w 0x47401980510252 0x95440d880f003e 0xa043bc8053103e 0xbec00389370012) (w 0x208439f80790016 0xc018858b050a 0x114006400f86ce 0x24dc0048281001e)) (q (w 0x207c0058779000e 0x1cfc17d807900a6 0x9542c5881b050a 0xc44078821000a) (w 0x162bb83670006 0x1f72001c0031041 0x15dc00280030002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h60 h64 h75 h81 h91 h115 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4121 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),(R u121 Z2096 121),Z3158⟩,⟨Z309,(R u91 (R u75 Z1379 75) 91),Z2340,Z3339⟩,⟨(R u75 Z595 75),Z1606,Z2471,Z3742⟩,⟨Z796,(R u101 Z1889 101),Z2799,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2167,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z437 65),Z1512,Z2362,Z3519⟩,⟨(R Z665 u69 69),(R Z1657 u92 92),Z2541,Z3782⟩,⟨Z820,(R u101 Z1936 101),(R (R Z2881 u52 52) u64 64),Z3977⟩⟩,⟨⟨Z150,Z1220,Z2255,Z3295⟩,⟨Z499,Z1540,Z2388,Z3615⟩,⟨Z722,Z1735,(R u116 (R u115 Z2678 115) 116),Z3876⟩,⟨Z927,(R u101 Z1988 101),(R u121 Z2932 121),(R Z4030 u20 20)⟩⟩,⟨⟨Z186,(R u121 Z1271 121),Z2272,Z3311⟩,⟨(R u91 (R u75 Z546 75) 91),Z1582,Z2418,Z3666⟩,⟨Z779,(R u115 Z1810 115),(R u101 (R u85 Z2736 85) 101),Z3909⟩,⟨(R u116 Z1031 116),Z2042,(R u121 Z2979 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4138 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),Z2117,(R Z3183 u58 58)⟩,⟨(R Z352 u69 69),(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u60 60),Z2344,Z3410⟩,⟨Z619,Z1634,Z2477,Z3758⟩,⟨Z807,(R u101 Z1895 101),Z2815,Z3952⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R (R Z2191 u44 44) u59 59),Z3246⟩,⟨Z471,Z1519,Z2369,Z3545⟩,⟨Z678,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u52 52) u58 58),Z3828⟩,⟨Z824,(R u101 Z1941 101),Z2888,(R Z4011 u60 60)⟩⟩,⟨⟨(R Z162 u20 20),Z1225,Z2260,Z3299⟩,⟨Z503,Z1544,Z2392,Z3620⟩,⟨(R Z747 u11 11),Z1756,(R u116 (R u115 Z2683 115) 116),Z3880⟩,⟨(R Z934 u81 81),(R u101 Z1998 101),(R u121 Z2940 121),Z4035⟩⟩,⟨⟨Z193,(R u28 Z1290 28),(R u37 Z2285 37),Z3317⟩,⟨(R u75 Z551 75),(R u91 Z1586 91),Z2427,Z3707⟩,⟨Z783,Z1825,Z2764,(R Z3922 u20 20)⟩,⟨(R u85 Z1062 85),Z2054,(R u116 Z3095 116),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4146,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),Z3200⟩,⟨Z400,(R u85 Z1475 85),Z2348,Z3439⟩,⟨(R Z643 u5 5),Z1646,Z2482,Z3762⟩,⟨Z812,(R u37 Z1907 37),(R u115 Z2849 115),Z3960⟩⟩,⟨⟨(R u1 Z92 1),(R Z1203 u20 20),(R u75 Z2203 75),(R Z3259 u123 123)⟩,⟨Z479,Z1529,Z2373,Z3569⟩,⟨Z694,(R u101 (R u65 Z1703 65) 101),(R u116 Z2580 116),Z3833⟩,⟨Z883,(R u37 Z1970 37),Z2909,(R Z4021 u20 20)⟩⟩,⟨⟨Z177,Z1230,Z2264,Z3303⟩,⟨Z507,Z1550,Z2400,Z3651⟩,⟨(R u75 Z756 75),Z1765,(R u116 Z2689 116),Z3884⟩,⟨(R u91 Z970 91),Z2016,(R u121 Z2944 121),Z4042⟩⟩,⟨⟨Z284,Z1305,(R u101 Z2322 101),Z3322⟩,⟨(R u91 (R u75 Z557 75) 91),(R u91 Z1591 91),(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨Z787,(R (R Z1843 u44 44) u52 52),Z2768,Z3928⟩,⟨(R u21 Z1077 21),Z2060,(R u57 Z3112 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4159,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2156,Z3208⟩,⟨Z404,(R u85 Z1493 85),Z2356,Z3458⟩,⟨Z650,(R Z1653 u92 92),Z2486,Z3775⟩,⟨Z816,(R u101 Z1932 101),Z2856,Z3968⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1216,Z2250,Z3291⟩,⟨Z495,Z1536,Z2382,Z3598⟩,⟨Z718,Z1726,(R u116 (R u115 Z2627 115) 116),Z3868⟩,⟨Z921,Z1983,(R u57 Z2926 57),(R Z4025 u20 20)⟩⟩,⟨⟨Z181,(R u57 Z1242 57),Z2268,Z3307⟩,⟨(R u75 Z539 75),Z1569,Z2411,Z3656⟩,⟨(R u75 Z763 75),(R Z1791 u51 51),(R u116 Z2693 116),Z3896⟩,⟨(R u115 (R u91 Z980 91) 115),Z2028,(R u121 Z2975 121),Z4070⟩⟩,⟨⟨Z291,(R Z1336 u92 92),Z2332,Z3331⟩,⟨(R u28 Z577 28),(R u91 Z1597 91),(R (R Z2460 u44 44) u64 64),Z3719⟩,⟨Z791,(R u116 Z1858 116),Z2793,(R Z3937 u60 60)⟩,⟨(R u85 Z1104 85),(R u57 Z2074 57),(R u121 Z3137 121),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64)⟩,⟨Z334,(R u91 (R u75 Z1384 75) 91),Z2341,Z3341⟩,⟨(R u75 Z600 75),(R u28 Z1611 28),Z2473,Z3746⟩,⟨Z797,(R u101 Z1890 101),Z2802,Z3944⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4167,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),Z2168,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u75 (R u65 Z443 65) 75),Z1513,Z2366,Z3522⟩,⟨(R Z666 u69 69),(R Z1658 u92 92),Z2551,Z3820⟩,⟨Z821,(R u101 Z1937 101),(R (R Z2884 u52 52) u64 64),(R Z3978 u60 60)⟩⟩,⟨⟨Z152,Z1221,Z2256,Z3296⟩,⟨Z500,Z1541,Z2389,Z3617⟩,⟨Z723,Z1749,(R u116 (R u115 Z2680 115) 116),Z3877⟩,⟨Z929,(R u101 Z1995 101),(R u121 Z2933 121),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨Z187,(R u121 (R u91 Z1274 91) 121),Z2273,Z3313⟩,⟨(R u75 Z547 75),Z1583,Z2420,Z3668⟩,⟨Z780,Z1813,(R u101 (R u85 Z2742 85) 101),(R Z3915 u60 60)⟩,⟨(R Z1036 u92 92),Z2046,(R u121 Z2980 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,Z2124,(R (R Z3184 u58 58) u64 64)⟩,⟨Z353,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u60 60),Z2345,Z3432⟩,⟨Z621,Z1635,Z2478,Z3759⟩,⟨Z809,(R u101 Z1898 101),(R Z2829 u51 51),Z3953⟩⟩,⟨⟨Z87,Z1191,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3247⟩,⟨Z472,Z1520,Z2370,Z3546⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u52 52) u58 58),Z3829⟩,⟨Z825,(R u37 Z1959 37),Z2889,(R Z4017 u20 20)⟩⟩,⟨⟨Z173,Z1226,Z2261,Z3300⟩,⟨Z504,Z1545,Z2394,Z3632⟩,⟨(R Z749 u11 11),Z1758,(R u116 Z2684 116),Z3881⟩,⟨(R u91 Z967 91),(R u101 Z1999 101),(R u121 Z2941 121),Z4037⟩⟩,⟨⟨Z247,(R u28 Z1299 28),(R u101 Z2304 101),Z3318⟩,⟨(R u91 (R u75 Z554 75) 91),Z1587,Z2430,Z3708⟩,⟨Z784,Z1831,Z2765,Z3923⟩,⟨(R u85 Z1066 85),Z2055,(R (R Z3101 u92 92) u123 123),(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4147,Z35,Z35⟩,(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),Z3205⟩,⟨Z401,(R u85 Z1481 85),Z2351,Z3446⟩,⟨Z645,Z1647,Z2483,Z3763⟩,⟨Z813,(R u37 Z1910 37),(R u115 Z2850 115),(R Z3963 u20 20)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1213,(R u75 Z2205 75),(R Z3260 u123 123)⟩,⟨Z488,Z1530,Z2374,Z3570⟩,⟨Z697,Z1712,(R u116 Z2583 116),Z3854⟩,⟨Z901,(R u37 Z1971 37),(R u57 Z2923 57),(R Z4022 u20 20)⟩⟩,⟨⟨Z178,Z1231,Z2265,Z3304⟩,⟨Z508,Z1551,Z2401,Z3652⟩,⟨(R u75 Z757 75),Z1770,(R u116 Z2690 116),Z3885⟩,⟨(R u115 (R u91 Z971 91) 115),Z2017,(R (R u121 Z2945 121) u123 123),(R Z4047 u60 60)⟩⟩,⟨⟨Z285,(R Z1313 u58 58),Z2325,Z3325⟩,⟨(R u91 (R u75 Z558 75) 91),(R u91 Z1592 91),(R Z2457 u44 44),Z3715⟩,⟨Z788,(R (R Z1844 u44 44) u52 52),Z2770,Z3931⟩,⟨(R u21 Z1078 21),Z2064,(R u57 Z3117 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4162 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2164,Z3209⟩,⟨Z405,Z1496,Z2358,Z3463⟩,⟨Z651,(R Z1654 u92 92),Z2487,Z3776⟩,⟨Z817,(R u101 Z1933 101),Z2859,Z3969⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1217,Z2251,Z3292⟩,⟨Z496,Z1537,Z2383,Z3608⟩,⟨Z719,Z1727,(R (R u115 Z2646 115) u123 123),Z3873⟩,⟨Z923,(R u101 Z1985 101),(R u57 Z2927 57),(R Z4026 u20 20)⟩⟩,⟨⟨Z182,(R u57 Z1245 57),Z2269,Z3308⟩,⟨(R u91 (R u75 Z541 75) 91),Z1573,Z2413,Z3661⟩,⟨(R u75 Z767 75),Z1796,(R u116 Z2699 116),Z3897⟩,⟨(R u115 (R u91 Z982 91) 115),Z2029,(R u121 Z2976 121),Z4074⟩⟩,⟨⟨(R Z296 u69 69),(R Z1337 u92 92),Z2333,Z3333⟩,⟨(R u28 Z579 28),(R u91 Z1598 91),(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨Z793,(R u116 Z1861 116),Z2794,Z3938⟩,⟨(R u85 Z1105 85),(R u57 Z2076 57),(R u121 Z3138 121),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64)⟩,⟨Z335,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2342,Z3351⟩,⟨Z604,(R u28 Z1617 28),Z2474,Z3752⟩,⟨Z804,(R u101 Z1891 101),Z2806,Z3946⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),Z2169,(R (R Z3234 u59 59) u64 64)⟩,⟨Z459,Z1516,Z2367,Z3524⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1666 1) 37),Z2560,Z3823⟩,⟨Z822,(R u101 Z1938 101),(R (R Z2885 u52 52) u64 64),Z3979⟩⟩,⟨⟨Z156,Z1222,Z2257,Z3297⟩,⟨Z501,Z1542,Z2390,Z3618⟩,⟨Z724,Z1752,(R u116 (R u115 Z2681 115) 116),Z3878⟩,⟨(R Z931 u81 81),(R u101 Z1996 101),(R u121 Z2934 121),(R Z4032 u20 20)⟩⟩,⟨⟨Z189,(R u121 (R u91 Z1277 91) 121),Z2274,Z3315⟩,⟨(R u91 (R u75 Z548 75) 91),(R u91 Z1584 91),Z2425,Z3670⟩,⟨Z781,Z1818,(R u101 (R u85 Z2746 85) 101),Z3918⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2048,(R u121 Z2981 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),Z2135,Z3188⟩,⟨Z365,(R u21 Z1449 21),Z2346,Z3433⟩,⟨Z622,Z1640,Z2480,Z3760⟩,⟨Z810,(R u101 Z1901 101),(R u115 Z2837 115),(R Z3958 u60 60)⟩⟩,⟨⟨Z88,Z1197,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3257⟩,⟨Z475,Z1521,Z2371,Z3551⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u52 52) u58 58),Z3830⟩,⟨Z826,(R u37 Z1961 37),(R u116 Z2897 116),(R Z4019 u20 20)⟩⟩,⟨⟨Z175,Z1227,Z2262,Z3301⟩,⟨Z505,Z1546,Z2395,Z3635⟩,⟨(R u75 Z751 75),Z1759,(R u116 Z2687 116),Z3882⟩,⟨Z968,(R u101 Z2000 101),(R u121 Z2942 121),Z4038⟩⟩,⟨⟨Z261,(R u28 Z1300 28),(R u101 Z2311 101),Z3319⟩,⟨(R u91 (R u75 Z555 75) 91),Z1588,Z2434,Z3710⟩,⟨Z785,(R (R Z1839 u44 44) u52 52),Z2766,Z3925⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2057,Z3105,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4156 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),(R Z2142 u58 58),Z3206⟩,⟨Z402,(R u85 Z1482 85),Z2353,Z3449⟩,⟨Z647,Z1648,Z2484,Z3764⟩,⟨Z814,(R u37 Z1911 37),(R u115 Z2851 115),Z3964⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1214,(R u75 Z2214 75),(R Z3262 u123 123)⟩,⟨Z491,Z1532,Z2376,Z3582⟩,⟨Z698,Z1723,Z2586,Z3861⟩,⟨Z903,(R u37 Z1972 37),(R u57 Z2924 57),(R Z4023 u20 20)⟩⟩,⟨⟨Z179,Z1232,Z2266,Z3305⟩,⟨Z509,Z1553,Z2408,Z3653⟩,⟨(R u75 Z761 75),Z1774,(R u116 Z2691 116),Z3886⟩,⟨(R u115 Z972 115),Z2019,(R u121 Z2973 121),Z4048⟩⟩,⟨⟨Z287,Z1331,Z2329,Z3327⟩,⟨(R u75 Z560 75),Z1595,(R (R Z2458 u44 44) u64 64),Z3716⟩,⟨Z789,Z1845,Z2771,Z3932⟩,⟨(R u21 Z1085 21),(R u57 Z2067 57),(R u57 Z3118 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),Z2165,Z3210⟩,⟨(R Z429 u11 11),Z1500,Z2359,Z3467⟩,⟨Z654,(R Z1655 u92 92),Z2488,Z3778⟩,⟨Z818,(R u101 Z1934 101),Z2869,Z3972⟩⟩,⟨⟨Z141,Z1218,Z2252,Z3293⟩,⟨Z497,Z1538,Z2385,Z3613⟩,⟨Z720,Z1728,(R u116 (R u115 Z2675 115) 116),Z3874⟩,⟨Z924,(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4028 u20 20)⟩⟩,⟨⟨Z183,(R u121 (R u91 Z1265 91) 121),Z2270,Z3309⟩,⟨(R u75 Z543 75),(R Z1574 u27 27),Z2414,Z3663⟩,⟨Z777,(R u115 Z1799 115),(R u37 (R u21 Z2716 21) 37),(R Z3900 u20 20)⟩,⟨(R u116 Z1019 116),Z2030,(R u121 Z2977 121),(R Z4076 u60 60)⟩⟩,⟨⟨(R Z297 u69 69),(R Z1338 u92 92),Z2335,Z3335⟩,⟨(R (R Z587 u11 11) u44 44),Z1599,Z2465,Z3722⟩,⟨Z794,Z1866,Z2796,Z3939⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z3143 121),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64)⟩,⟨Z336,(R u28 Z1406 28),Z2343,Z3392⟩,⟨(R Z617 u92 92),(R Z1630 u64 64),Z2475,Z3756⟩,⟨Z806,(R u101 Z1894 101),Z2814,Z3948⟩⟩,⟨⟨(R u65 Z70 65),Z1180,Z2170,(R (R Z3236 u59 59) u64 64)⟩,⟨Z469,Z1518,Z2368,Z3525⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u52 52) u58 58),Z3827⟩,⟨Z823,(R u101 Z1940 101),(R u116 Z2886 116),(R Z3981 u20 20)⟩⟩,⟨⟨Z159,Z1223,Z2259,Z3298⟩,⟨Z502,Z1543,Z2391,Z3619⟩,⟨(R Z746 u11 11),Z1753,(R u116 (R u115 Z2682 115) 116),Z3879⟩,⟨(R Z932 u81 81),(R u101 Z1997 101),(R u121 Z2939 121),(R Z4033 u20 20)⟩⟩,⟨⟨Z192,Z1288,(R u37 Z2281 37),Z3316⟩,⟨(R u91 (R u75 Z550 75) 91),(R u91 Z1585 91),Z2426,Z3680⟩,⟨Z782,Z1822,Z2753,Z3919⟩,⟨(R u85 Z1060 85),Z2052,(R u121 Z2982 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4145 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R (R Z2138 u44 44) u58 58),Z3192⟩,⟨Z379,Z1470,Z2347,Z3436⟩,⟨(R Z640 u5 5),Z1642,Z2481,Z3761⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),Z2841,Z3959⟩⟩,⟨⟨(R u1 Z89 1),Z1202,(R (R (R Z2195 u11 11) u44 44) u59 59),(R Z3258 u123 123)⟩,⟨Z478,Z1527,Z2372,Z3564⟩,⟨Z688,(R u101 (R u65 Z1698 65) 101),Z2577,Z3832⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1969 37),Z2901,(R Z4020 u20 20)⟩⟩,⟨⟨Z176,Z1228,Z2263,Z3302⟩,⟨Z506,Z1547,Z2399,Z3645⟩,⟨Z754,Z1761,(R u116 Z2688 116),Z3883⟩,⟨(R u115 Z969 115),Z2011,(R u121 Z2943 121),Z4041⟩⟩,⟨⟨Z262,(R u28 Z1302 28),(R u101 Z2317 101),Z3321⟩,⟨(R u75 Z556 75),Z1589,Z2435,Z3712⟩,⟨Z786,(R (R Z1842 u44 44) u52 52),Z2767,Z3927⟩,⟨Z1076,Z2058,(R u57 Z3106 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4157 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R (R Z2143 u44 44) u58 58),Z3207⟩,⟨Z403,(R u85 Z1487 85),Z2354,Z3452⟩,⟨Z648,Z1652,Z2485,Z3774⟩,⟨Z815,(R u37 Z1913 37),Z2852,Z3966⟩⟩,⟨⟨(R u65 Z126 65),Z1215,(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨Z492,Z1533,Z2379,Z3596⟩,⟨Z700,Z1724,(R u116 (R u115 Z2623 115) 116),Z3866⟩,⟨Z920,(R u37 Z1974 37),(R u57 Z2925 57),(R Z4024 u20 20)⟩⟩,⟨⟨Z180,Z1235,Z2267,Z3306⟩,⟨Z511,Z1563,Z2409,Z3654⟩,⟨(R u75 Z762 75),(R Z1788 u51 51),(R u116 Z2692 116),Z3895⟩,⟨(R u91 Z979 91),Z2023,(R u121 Z2974 121),Z4066⟩⟩,⟨⟨Z288,(R Z1335 u92 92),Z2330,Z3328⟩,⟨Z565,(R u91 Z1596 91),(R Z2459 u64 64),Z3718⟩,⟨Z790,Z1851,Z2790,Z3936⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),(R u121 Z3132 121),(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z4165 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),Z2166,Z3211⟩,⟨(R u75 (R u65 Z434 65) 75),Z1507,Z2361,Z3517⟩,⟨Z656,Z1656,(R Z2511 u51 51),Z3780⟩,⟨Z819,(R u101 Z1935 101),(R (R Z2880 u52 52) u64 64),Z3973⟩⟩,⟨⟨Z146,Z1219,Z2254,Z3294⟩,⟨Z498,Z1539,Z2387,Z3614⟩,⟨Z721,Z1729,(R u116 (R u115 Z2677 115) 116),Z3875⟩,⟨Z926,(R u101 Z1987 101),(R u121 Z2931 121),(R Z4029 u20 20)⟩⟩,⟨⟨Z184,(R u121 Z1268 121),Z2271,Z3310⟩,⟨(R u91 (R u75 Z544 75) 91),(R u91 Z1580 91),Z2416,Z3665⟩,⟨Z778,(R u115 Z1808 115),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R u116 Z1028 116),Z2031,(R u121 Z2978 121),Z4077⟩⟩,⟨⟨(R Z298 u69 69),(R Z1340 u92 92),Z2336,Z3337⟩,⟨(R u75 Z592 75),Z1603,Z2468,Z3724⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),Z2797,Z3940⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),(R u121 Z3144 121),Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
