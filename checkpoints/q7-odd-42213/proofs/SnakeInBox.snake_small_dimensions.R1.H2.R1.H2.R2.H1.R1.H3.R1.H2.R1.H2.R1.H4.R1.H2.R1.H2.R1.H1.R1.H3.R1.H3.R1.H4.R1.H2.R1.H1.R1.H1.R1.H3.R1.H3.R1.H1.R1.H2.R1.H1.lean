import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2733367 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101167217803412) (lf 8389500989) (lf 9518817198302440767492)) (node (lf 10604372102) (lf 15369543813) (lf 3375433) (lf 10604372102)) (node (lf 10330320810210796666888) (lf 14027399313) (lf 98966247473176) (lf 10330320810210796666888)) (node (lf 55528894275589) (lf 107598678058756990325784612) (lf 12080611380) (lf 55528894275589))) (node (node (lf 13221666949) (lf 101717107974313) (lf 3178761) (lf 13221666949)) (node (lf 29139004497941) (lf 99135754527527676485877828) (lf 3490145) (lf 29139004497941)) (node (lf 10404369013426501156891) (lf 12617969311018801217558) (lf 13087506460) (lf 10404369013426501156891)) (node (lf 56628540153895) (lf 57731273498697) (lf 15301640259) (lf 56628540153895))) (node (node (lf 22541666164743) (lf 68723570860085) (lf 3309861) (lf 22541666164743)) (node (lf 1237015) (lf 1671362) (lf 3482023) (lf 1237015)) (node (lf 87971601793174) (lf 66526426767385) (lf 10604216350) (lf 87971601793174)) (node (lf 1044936279962468516) (lf 15638012073) (lf 125358687682646) (lf 1044936279962468516))) (node (node (lf 110510650499205) (lf 581699) (lf 3391797) (lf 110510650499205)) (node (lf 87421443301511) (lf 5436465223) (lf 83572547584016) (lf 87421443301511)) (node (lf 10805813401) (lf 52232641437727) (lf 109962437656616) (lf 10805813401)) (node (lf 167129056133136) (lf 811091) (lf 1015915) (lf 167129056133136)))) (node (node (node (lf 1597575) (lf 34638307680295) (lf 3162371) (lf 1597575)) (node (lf 936836693155233928) (lf 56630151028807) (lf 3244363) (lf 936836693155233928)) (node (lf 10330573015638421454856) (lf 5839151123) (lf 109961363914776) (lf 10330573015638421454856)) (node (lf 11342749829) (lf 127558718357668) (lf 117659958689846) (lf 11342749829))) (node (node (lf 2617434119) (lf 12416639129) (lf 3490065) (lf 2617434119)) (node (lf 10268876947) (lf 99135754527527676485861384) (lf 3391845) (lf 10268876947)) (node (lf 85837127663781805736280084) (lf 14430027926) (lf 10469818396) (lf 85837127663781805736280084)) (node (lf 88859811120685952352403462) (lf 57731273269289) (lf 1597547) (lf 88859811120685952352403462))) (node (node (lf 40133852209157) (lf 1548445) (lf 3457321) (lf 40133852209157)) (node (lf 17044108140551) (lf 6241755205) (lf 3375481) (lf 17044108140551)) (node (lf 53328528793629) (lf 68725987057741) (lf 1597475) (lf 53328528793629)) (node (lf 1342130966965370914) (lf 68726792429645) (lf 125359358771296) (lf 1342130966965370914))) (node (node (lf 92919001391241) (lf 1630403) (lf 3359031) (lf 92919001391241)) (node (lf 118207768879239) (lf 53331750395977) (lf 98965710602256) (lf 118207768879239)) (node (lf 10805780625) (lf 6510288977) (lf 11275165736) (lf 10805780625)) (node (lf 3959873587) (lf 8389599349) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 2483101701) (lf 1396146124410372118) (lf 3252619) (lf 2483101701)) (node (lf 1812127763) (lf 56630687948871) (lf 3244369) (lf 1812127763)) (node (lf 828750302635278484) (lf 14765555860) (lf 10201382936) (lf 828750302635278484)) (node (lf 125905424130181) (lf 56631493189671) (lf 12214689846) (lf 125905424130181))) (node (node (lf 11208302727) (lf 16711622837) (lf 3408153) (lf 11208302727)) (node (lf 10537345173) (lf 128106595147913) (lf 3408231) (lf 10537345173)) (node (lf 121508719730837) (lf 66526963769431) (lf 92369580261406) (lf 121508719730837)) (node (lf 1384489) (lf 66527500509225) (lf 1597564) (lf 1384489))) (node (node (lf 40134926016521) (lf 12617973920) (lf 3195179) (lf 40134926016521)) (node (lf 47830433718279) (lf 7315496973) (lf 3539321) (lf 47830433718279)) (node (lf 53328528777241) (lf 123709890863261) (lf 15301640227) (lf 53328528777241)) (node (lf 1548429) (lf 1941733) (lf 15033401440) (lf 1548429))) (node (node (lf 15944059559941) (lf 11953832472922519257092) (lf 3522871) (lf 15944059559941)) (node (lf 118209782145171) (lf 12396644407632502292496) (lf 123154966773776) (lf 118209782145171)) (node (lf 303139) (lf 15101296800) (lf 12080144436) (lf 303139)) (node (lf 33538661720085) (lf 8389566517) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 4630683653) (lf 101167352037526) (lf 3391749) (lf 4630683653)) (node (lf 1220629) (lf 109964519030918) (lf 3539287) (lf 1220629)) (node (lf 1269787) (lf 47834326425623) (lf 10469269532) (lf 1269787)) (node (lf 1368103) (lf 1612345848116068390) (lf 13423370312) (lf 1368103))) (node (node (lf 13355901063) (lf 16711622809) (lf 3293467) (lf 13355901063)) (node (lf 10537312389) (lf 1044949476249747592) (lf 3178861) (lf 10537312389)) (node (lf 17044242358287) (lf 66526426882073) (lf 117658348077086) (lf 17044242358287)) (node (lf 10920940892388331929608) (lf 136904835899593) (lf 13422608456) (lf 10920940892388331929608))) (node (node (lf 92919001325703) (lf 1507488) (lf 3326251) (lf 92919001325703)) (node (lf 47832446984199) (lf 15906480325) (lf 3391869) (lf 47832446984199)) (node (lf 123705863954585) (lf 53332690034719) (lf 98967321215016) (lf 123705863954585)) (node (lf 4228259887) (lf 15839592656) (lf 876646) (lf 4228259887))) (node (node (lf 112710479126669) (lf 13490495621) (lf 3178821) (lf 112710479126669)) (node (lf 118209782145159) (lf 123709085556881) (lf 85772107743256) (lf 118209782145159)) (node (lf 1351717) (lf 6913040483) (lf 123157382692916) (lf 1351717)) (node (lf 11363716796102272647188) (lf 1693419988130267224) (lf 11363716796102272647188) (lf 11363716796102272647188))))) (node (node (node (node (lf 1106053) (lf 103366241058964) (lf 14020088509751603462204) (lf 1106053)) (node (lf 82209907429036952849072136) (lf 8412634141899923931268) (lf 3457353) (lf 82209907429036952849072136)) (node (lf 84628054144109948558278664) (lf 15101206673) (lf 100065759117336) (lf 84628054144109948558278664)) (node (lf 10773132748219717271556) (lf 107598678076773038304034852) (lf 12214362166) (lf 10773132748219717271556))) (node (node (lf 13221798021) (lf 101717107974297) (lf 3178765) (lf 13221798021)) (node (lf 29138736029701) (lf 99135164195684672269221896) (lf 3514795) (lf 29138736029701)) (node (lf 87421711769747) (lf 12617996333166656798742) (lf 109961632350236) (lf 87421711769747)) (node (lf 56627600613383) (lf 57731273498665) (lf 15302418532) (lf 56627600613383))) (node (node (lf 40133852209159) (lf 68723570810909) (lf 3211559) (lf 40133852209159)) (node (lf 17044108140563) (lf 1679437) (lf 3359091) (lf 17044108140563)) (node (lf 87421510402190) (lf 6376087579) (lf 11274616867) (lf 87421510402190)) (node (lf 1044928033423917192) (lf 1117020815994978472) (lf 14362132566) (lf 1044928033423917192))) (node (node (lf 92919001325701) (lf 680003) (lf 3473717) (lf 92919001325701)) (node (lf 100615985504407) (lf 6376005711) (lf 85771570872336) (lf 100615985504407)) (node (lf 10805813393) (lf 1843297) (lf 117659019165736) (lf 10805813393)) (node (lf 3691421747) (lf 811059) (lf 16644014200) (lf 3691421747)))) (node (node (node (lf 1597587) (lf 34638307581975) (lf 3187075) (lf 1597587)) (node (lf 936836693155217544) (lf 56630687899719) (lf 3293515) (lf 936836693155217544)) (node (lf 10330573015638421438472) (lf 1802436) (lf 117657945423896) (lf 10330573015638421438472)) (node (lf 15369314469) (lf 129757741613220) (lf 123157516910646) (lf 15369314469))) (node (node (lf 4764917767) (lf 16711622839) (lf 3358995) (lf 4764917767)) (node (lf 99516339626131) (lf 128106595147973) (lf 3457381) (lf 99516339626131)) (node (lf 85837127663781805736280076) (lf 14430027926) (lf 136349911810076) (lf 85837127663781805736280076)) (node (lf 100616656707719) (lf 66527500738633) (lf 16643981379) (lf 100616656707719))) (node (node (lf 40134925950981) (lf 34638576148511) (lf 3506473) (lf 40134925950981)) (node (lf 30238650343447) (lf 7315497029) (lf 3408249) (lf 30238650343447)) (node (lf 18144022437905) (lf 68725987057693) (lf 13422362659) (lf 18144022437905)) (node (lf 1548453) (lf 1639370194860933196) (lf 15033221216) (lf 1548453))) (node (node (lf 110512261177481) (lf 1613893) (lf 3408183) (lf 110512261177481)) (node (lf 118209782161559) (lf 53331750395921) (lf 100065222246416) (lf 118209782161559)) (node (lf 15100813465) (lf 6510223393) (lf 136350717116456) (lf 15100813465)) (node (lf 3691405331) (lf 8121131109) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 4630585349) (lf 1396149973036613654) (lf 3293443) (lf 4630585349)) (node (lf 82814444134824463330082835) (lf 56630687883271) (lf 3359063) (lf 82814444134824463330082835)) (node (lf 828746454143238280) (lf 14765555860) (lf 10201423896) (lf 828746454143238280)) (node (lf 15369412773) (lf 1612345848116297798) (lf 136351656640566) (lf 15369412773))) (node (node (lf 13355786375) (lf 136901614280857) (lf 3473689) (lf 13355786375)) (node (lf 99516071190661) (lf 1044949476249747652) (lf 3457383) (lf 99516071190661)) (node (lf 6936696433977169445004) (lf 53332287348761) (lf 98966650126366) (lf 6936696433977169445004)) (node (lf 26940786663433) (lf 16712016101) (lf 117661166649416) (lf 26940786663433))) (node (node (lf 40134926082057) (lf 1540280) (lf 3244331) (lf 40134926082057)) (node (lf 47832447000599) (lf 14027432133) (lf 3187075) (lf 47832447000599)) (node (lf 53328528744465) (lf 14832738461) (lf 835619) (lf 53328528744465)) (node (lf 1941693) (lf 1941709) (lf 15301656676) (lf 1941693))) (node (node (lf 1207006482650996740) (lf 11953940561512599404548) (lf 3211583) (lf 1207006482650996740)) (node (lf 100615985488007) (lf 123709085556937) (lf 9664512016) (lf 100615985488007)) (node (lf 319523) (lf 123709823778976) (lf 13087703092) (lf 319523)) (node (lf 11363464594523139899412) (lf 7852564533) (lf 11363464594523139899412) (lf 11363464594523139899412)))) (node (node (node (lf 78582687194285503361908741) (lf 101167352037526) (lf 3514795) (lf 78582687194285503361908741)) (node (lf 15944596496403) (lf 117661100425350) (lf 3318163) (lf 15944596496403)) (node (lf 17044376608787) (lf 52232641372183) (lf 92369446043676) (lf 17044376608787)) (node (lf 30239724216359) (lf 1612345298024710182) (lf 14362894422) (lf 30239724216359))) (node (node (lf 13356032135) (lf 9150418326558640242840) (lf 3490077) (lf 13356032135)) (node (lf 12147990677) (lf 1044949476249731208) (lf 3309933) (lf 12147990677)) (node (lf 52231030431771) (lf 66526963769417) (lf 123155906297886) (lf 52231030431771)) (node (lf 10920940892388331913224) (lf 128108474212521) (lf 136352864600136) (lf 10920940892388331913224))) (node (node (lf 110511187370119) (lf 12617973920) (lf 3178801) (lf 110511187370119)) (node (lf 87421443301523) (lf 13758931085) (lf 3416479) (lf 87421443301523)) (node (lf 10805829777) (lf 53332690001999) (lf 100066832859176) (lf 10805829777)) (node (lf 4228243495) (lf 958563) (lf 16643981414) (lf 4228243495))) (node (node (lf 10537246853) (lf 125907571875973) (lf 3227973) (lf 10537246853)) (node (lf 7895918115861830975622) (lf 14027432081) (lf 86871619387416) (lf 7895918115861830975622)) (node (lf 29139809902597) (lf 1876069) (lf 125356405981236) (lf 29139809902597)) (node (lf 11363716799950764670996) (lf 2040040) (lf 11363716799950764670996) (lf 11363716799950764670996))))) (node (node (node (node (lf 1597573) (lf 846777897163456660) (lf 8389599329) (lf 1597573)) (node (lf 936828446616682632) (lf 1630279) (lf 3490121) (lf 936828446616682632)) (node (lf 10330573015638421454868) (lf 1008921229187940496) (lf 10201096216) (lf 10330573015638421454868)) (node (lf 10773348921001831055364) (lf 128108474179749) (lf 13087719478) (lf 10773348921001831055364))) (node (node (lf 7231862348606289805445) (lf 136901614297269) (lf 3244301) (lf 7231862348606289805445)) (node (lf 29139004465157) (lf 99135754527523827993837576) (lf 3539297) (lf 29139004465157)) (node (lf 10470252690) (lf 1761478) (lf 117658213859356) (lf 10470252690)) (node (lf 56628540203047) (lf 66527500755017) (lf 835651) (lf 56628540203047))) (node (node (lf 40133315338245) (lf 1548469) (lf 3375401) (lf 40133315338245)) (node (lf 30238247673875) (lf 5436448837) (lf 3391859) (lf 30238247673875)) (node (lf 1318945) (lf 1810525) (lf 12080021539) (lf 1318945)) (node (lf 1044936279962468488) (lf 893035) (lf 136353804124246) (lf 1044936279962468488))) (node (node (lf 110511187370117) (lf 811075) (lf 3506485) (lf 110511187370117)) (node (lf 118208171548823) (lf 1712209) (lf 9663963152) (lf 118208171548823)) (node (lf 123705863938193) (lf 6510338129) (lf 123156577386536) (lf 123705863938193)) (node (lf 3959857203) (lf 679987) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 106662426886276) (lf 1396149973036711974) (lf 3195139) (lf 106662426886276)) (node (lf 1204243) (lf 47833655336967) (lf 3342667) (lf 1204243)) (node (lf 88520954929301) (lf 1802388) (lf 123155503644696) (lf 88520954929301)) (node (lf 99517145063557) (lf 1062977070777794724) (lf 125356540198966) (lf 99517145063557))) (node (node (lf 4765048839) (lf 12416622761) (lf 3178773) (lf 4765048839)) (node (lf 10537312403) (lf 110514274869385) (lf 3539301) (lf 10537312403)) (node (lf 85837127663781805736230924) (lf 14430027926) (lf 10469998620) (lf 85837127663781805736230924)) (node (lf 11275657350) (lf 66527500738601) (lf 16644595832) (lf 11275657350))) (node (node (lf 22541666230281) (lf 34638307647519) (lf 3522857) (lf 22541666230281)) (node (lf 47830836387863) (lf 5167947789) (lf 3473785) (lf 47830836387863)) (node (lf 53328528793625) (lf 15101305037) (lf 14362001443) (lf 53328528793625)) (node (lf 1351821) (lf 1639378441399517260) (lf 15033262176) (lf 1351821))) (node (node (lf 110512261243017) (lf 55530505183301) (lf 3473719) (lf 110512261243017)) (node (lf 100615985488019) (lf 53331750363153) (lf 13087408144) (lf 100615985488019)) (node (lf 15100813457) (lf 106389051217826615441096736) (lf 11275305000) (lf 15100813457)) (node (lf 3959840787) (lf 8121131061) (lf 3959840787) (lf 3959840787)))) (node (node (node (lf 4630618117) (lf 12349530278) (lf 3326211) (lf 4630618117)) (node (lf 10134659219) (lf 98531217785703672605851654) (lf 3473751) (lf 10134659219)) (node (lf 828750302635278472) (lf 1761367) (lf 136349643374616) (lf 828750302635278472)) (node (lf 125906229436549) (lf 1612345848116297766) (lf 12214829110) (lf 125906229436549))) (node (node (lf 13355835527) (lf 12416524441) (lf 3490073) (lf 13355835527)) (node (lf 10268876933) (lf 936859236700815496) (lf 3506535) (lf 10268876933)) (node (lf 8117414157133615890572) (lf 66526426882121) (lf 100066161770526) (lf 8117414157133615890572)) (node (lf 10920940892388331929636) (lf 15638241481) (lf 123158724870216) (lf 10920940892388331929636))) (node (node (lf 79791760605864921497911300) (lf 12617973920) (lf 3260715) (lf 79791760605864921497911300)) (node (lf 47832446984211) (lf 14832771277) (lf 3219847) (lf 47832446984211)) (node (lf 10805829789) (lf 123160135041180) (lf 16643981347) (lf 10805829789)) (node (lf 129754989887628) (lf 15906676941) (lf 136354743648356) (lf 129754989887628))) (node (node (lf 86321394720901) (lf 13758963909) (lf 3277119) (lf 86321394720901)) (node (lf 118208171532423) (lf 14027432137) (lf 136349106503696) (lf 118208171532423)) (node (lf 417827) (lf 15101198496) (lf 109963242962996) (lf 417827)) (node (lf 11363716799950764785700) (lf 2039929) (lf 11363716799950764785700) (lf 11363716799950764785700)))) (node (node (node (lf 10000343173) (lf 12282282134) (lf 3547567) (lf 10000343173)) (node (lf 29138736029715) (lf 1646665) (lf 3375457) (lf 29138736029715)) (node (lf 32437673631771) (lf 12617996333166656897094) (lf 98966515908636) (lf 32437673631771)) (node (lf 56628003282983) (lf 1908841) (lf 15033172035) (lf 56628003282983))) (node (node (lf 1122313) (lf 4228358203) (lf 3522845) (lf 1122313)) (node (lf 12147925125) (lf 12175328519692063703106) (lf 3342701) (lf 12147925125)) (node (lf 52228882882575) (lf 53332287234073) (lf 10604036126) (lf 52228882882575)) (node (lf 101716168319113) (lf 16712016073) (lf 13422788680) (lf 101716168319113))) (node (node (lf 110512261111943) (lf 1597507) (lf 3211569) (lf 110512261111943)) (node (lf 100615582834835) (lf 15906611405) (lf 3383707) (lf 100615582834835)) (node (lf 123705863954577) (lf 53332690001951) (lf 11274838056) (lf 123705863954577)) (node (lf 26941189333009) (lf 958547) (lf 1015910) (lf 26941189333009))) (node (node (lf 13758603405) (lf 15369609413) (lf 3342661) (lf 13758603405)) (node (lf 1253401) (lf 15101206729) (lf 10200834072) (lf 1253401)) (node (lf 55528894308389) (lf 107598678076773038304280644) (lf 12080431156) (lf 55528894308389)) (node (lf 103366442524836) (lf 2039992) (lf 103366442524836) (lf 103366442524836))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 25770819704) (lf 1204359)) (node (lf 936836693155233932) (lf 47834058006599) (lf 3162443) (lf 936836693155233932)) (node (lf 10330573011789929414664) (lf 6107619411) (lf 13087473688) (lf 10330573011789929414664)) (node (lf 12148088997) (lf 129757943210180) (lf 109963377180726) (lf 12148088997))) (node (node (lf 1105927) (lf 12416639145) (lf 3457297) (lf 1105927)) (node (lf 10182728842672787832836) (lf 99135754527527676485877768) (lf 3375461) (lf 10182728842672787832836)) (node (lf 10604470418) (lf 1761430) (lf 123155772080156) (lf 10604470418)) (node (lf 56628540137479) (lf 66527500754985) (lf 1597542) (lf 56628540137479))) (node (node (lf 22541666164741) (lf 12685058205) (lf 3408169) (lf 22541666164741)) (node (lf 47830433718291) (lf 5436448781) (lf 3252619) (lf 47830433718291)) (node (lf 18144022470681) (lf 68725987057755) (lf 12214255651) (lf 18144022470681)) (node (lf 1044936279962452104) (lf 1941613) (lf 14362312790) (lf 1044936279962452104))) (node (node (lf 110512261111941) (lf 1614019) (lf 3522869) (lf 110512261111941)) (node (lf 100615582834823) (lf 53331750412361) (lf 92368640737296) (lf 100615582834823)) (node (lf 15100813469) (lf 6510338081) (lf 11275124776) (lf 15100813469)) (node (lf 3557187603) (lf 1666395640378834994) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1409359877) (lf 1396149973036711958) (lf 3227907) (lf 1409359877)) (node (lf 1543675923) (lf 56629748359175) (lf 3178833) (lf 1543675923)) (node (lf 720660063086346376) (lf 1605780) (lf 125354526933016) (lf 720660063086346376)) (node (lf 125906229469349) (lf 57731273252903) (lf 12214648886) (lf 125906229469349))) (node (node (lf 10134560903) (lf 12416622745) (lf 3375385) (lf 10134560903)) (node (lf 12147925139) (lf 114912455614601) (lf 3359079) (lf 12147925139)) (node (lf 121506840682645) (lf 53332287348809) (lf 10603487262) (lf 121506840682645)) (node (lf 12215181446) (lf 57731139051561) (lf 1015875) (lf 12215181446))) (node (node (lf 40133852274697) (lf 1432179320012783646) (lf 3162411) (lf 40133852274697)) (node (lf 30238247673863) (lf 7315628109) (lf 3506553) (lf 30238247673863)) (node (lf 18143888220177) (lf 15101304989) (lf 15033172003) (lf 18143888220177)) (node (lf 1941669) (lf 15906676941) (lf 136354475212896) (lf 1941669))) (node (node (lf 6198790635083801870468) (lf 55530236715013) (lf 3506487) (lf 6198790635083801870468)) (node (lf 118208171532435) (lf 12396576851988690042896) (lf 117657408552976) (lf 118208171532435)) (node (lf 8264866511433774596240) (lf 15101296848) (lf 100067638165556) (lf 8264866511433774596240)) (node (lf 1482805) (lf 8389566565) (lf 1482805) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 12349530262) (lf 3350935) (lf 2483200005)) (node (lf 84672462880915) (lf 118210990497927) (lf 3490135) (lf 84672462880915)) (node (lf 828750302635262088) (lf 48934106488855) (lf 10201563160) (lf 828750302635262088)) (node (lf 1026919682362613892) (lf 13208337187768711561254) (lf 13422362691) (lf 1026919682362613892))) (node (node (lf 11208417415) (lf 16711622825) (lf 3522841) (lf 11208417415)) (node (lf 12147957909) (lf 1044945627757707400) (lf 3539303) (lf 12147957909)) (node (lf 1302559) (lf 48934106505241) (lf 13087522846) (lf 1302559)) (node (lf 10920940888539839889416) (lf 15638241449) (lf 125357748158536) (lf 10920940888539839889416))) (node (node (lf 110510650499207) (lf 1540256) (lf 3309867) (lf 110510650499207)) (node (lf 47832447049751) (lf 14832738501) (lf 3375485) (lf 47832447049751)) (node (lf 10805829785) (lf 53332690034775) (lf 1015843) (lf 10805829785)) (node (lf 3288719399) (lf 1908945) (lf 15301836900) (lf 3288719399))) (node (node (lf 10537279629) (lf 15369576645) (lf 3547567) (lf 10537279629)) (node (lf 118209782210711) (lf 15101206733) (lf 9664692240) (lf 118209782210711)) (node (lf 811043) (lf 123709823778976) (lf 117659824472116) (lf 811043)) (node (lf 11363716799950764785684) (lf 8121032793) (lf 11363716799950764785684) (lf 11363716799950764785684)))) (node (node (node (lf 13221601413) (lf 12416639157) (lf 3383707) (lf 13221601413)) (node (lf 15944596496389) (lf 40136939708425) (lf 3408225) (lf 15944596496389)) (node (lf 50029859676187) (lf 12617996333166656897046) (lf 100066027552796) (lf 50029859676187)) (node (lf 30239321546759) (lf 66527500755045) (lf 15033983072) (lf 30239321546759))) (node (node (lf 40133315338247) (lf 1548349) (lf 3227941) (lf 40133315338247)) (node (lf 6641530511650192507012) (lf 1679555) (lf 3285391) (lf 6641530511650192507012)) (node (lf 52231030431759) (lf 66526963769369) (lf 136350046027806) (lf 52231030431759)) (node (lf 828755251310133384) (lf 16712016041) (lf 123159664394326) (lf 828755251310133384))) (node (node (lf 92918464454789) (lf 565315) (lf 3375413) (lf 92918464454789)) (node (lf 118207768879251) (lf 8707854109071898083468) (lf 3309953) (lf 118207768879251)) (node (lf 15100813471) (lf 52232909938719) (lf 13087604776) (lf 15100813471)) (node (lf 167129056133160) (lf 958515) (lf 16643981419) (lf 167129056133160))) (node (node (lf 87420906365063) (lf 13758931077) (lf 3342663) (lf 87420906365063)) (node (lf 18143619768341) (lf 123709085524113) (lf 92369177608216) (lf 18143619768341)) (node (lf 55528088969221) (lf 107598678076773038304280612) (lf 136351522422836) (lf 55528088969221)) (node (lf 103366442524820) (lf 8389501021) (lf 103366442524820) (lf 103366442524820))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1796145832f0639 0xc8a254c4db0951 0x179e217841f0926 0x17a61ae83330212) (w 0x17ae1ae83330645 0x11a2249c4dd0925 0x83c21785ed89ba 0x13622f7c1e3020a)) (q (w 0xf9418f44d989b6 0x17ce0f1820e8be3 0x39419345f581ae 0x2f413c830e81cb) (w 0x17e605081f68bef 0x15022f5c0cd0bd5 0x4522fdc5d102be 0xde41c9411582ae))) (q (q (w 0x173c0af853e8bfb 0x8e411a856a8bff 0x5ac0ab853a8c03 0x181617e836e8c07) (w 0x130e20f84c307cd 0x181e25984c10929 0x1282304c39d0729 0x8dc28a44a18946)) (q (w 0xc2a305c60109fe 0xe7c2e4460d84ea 0x184613a83128c1f 0x7e2309c2fd06ed) (w 0xf7c0f9461583c6 0x2dc08941f383f6 0x106e20d843a83f7 0xaf422b849b0915)))) (q (q (q (w 0x2bc0ff443b8392 0x1866057800c8c2f 0x81230dc2970019 0x55c12c4205830e) (w 0x72420b84588c3b 0x118426d84ca88b3 0x188626d84608c3f 0x11922d6c5ad0019)) (q (w 0x5ac2bc46238946 0x186e134861a8c4b 0x12ba313c16b0b7d 0x18ae253862989ba) (w 0xdd222bc4570391 0x14dc006415982b2 0x18b61a5812c8a6f 0x1862317c3310645))) (q (q (w 0xd4c3084619817a 0x18c613b83888c23 0x422984c7081d 0x18d60f181f48c67) (w 0x1052106c1e30419 0x128c24b4415882e 0xe0224bc46f082f 0x95a31bc17d075e)) (q (w 0x125c1084639847e 0x34c0f18323092f 0x17a606685e88c77 0x10da242c4a30909) (w 0x55412c4437883a 0x104420780008c7b 0x10460268108881f 0x11c2226c41d0899))))) (q (q (q (q (w 0x10742334471883a 0x119e31981c8883b 0xa92229c4530391 0x122415e463380a6) (w 0x118426d84308913 0x18fe254844688c3 0x10cc241c4c10905 0x14c02784e68c83)) (q (w 0x102c20480008c87 0x102e26084488813 0x125c19044498866 0x19160ad8250892f) (w 0x16222f4c14d0bd1 0x33429a46478456 0x192e23081f88c93 0xa8a326c1e30421))) (q (q (w 0x42a327c31104d6 0xebc0db46518146 0x11a4108465382fa 0x188c0fb441f883e) (w 0x19040844469886a 0x195602986528c47 0x195e0568123012d 0xa8232cc4dd0889)) (q (w 0x9140ff465b8902 0x1976135831283ff 0x7e432fc3e306fd 0x198e224810a8cc3) (w 0x199619083e10725 0x16b2333c0f10651 0x1904081466981e2 0xf841cb4641854e)))) (q (q (q (w 0x186613486188cd7 0xdda259c4c10965 0x1964257435186a2 0x12ae26084aa895f) (w 0xc8232cc0c1042d 0x124c264466d8cd6 0xe9c2dc466f8646 0x2dc18746718762)) (q (w 0x105620a80008ce7 0x22233ac28b0731 0xde41ca408980fe 0x19e61bc83968cef) (w 0x18ac1c0467b8516 0x19f619b85ba8c57 0xc7233fc15f04b1 0x9a414d46818516))) (q (q (w 0xa6613482988537 0x85a141c2670505 0xf141e64683843e 0xf2e1e283ca879b) (w 0x9ca0d4c1730351 0x98414a427384be 0x60e0b88182852b 0x612138c25f04e1)) (q (w 0xfb430a418582e2 0x19ee1d0867a8c2b 0x231bc3f30c6d 0x103400044138826) (w 0x6e20c801a8003 0x722049c42b0125 0x11440e4440d889e 0x72622a81c88833)))))) (q (q (q (q (q (w 0xaf2215c4870579 0x123415e444f8916 0xf9e26283e6857b 0x6a049c4dd0125) (w 0x136c1f3401b89b6 0x109e260842687cf 0x10d2214c4a30851 0x11dc21e44358946)) (q (w 0x1036269840c887b 0x2215c4d30855 0x135420c400189aa 0x10fe263843e8833) (w 0x722228c4c708f5 0x126c21c41c9897e 0x104e24d84128873 0x32227c49b089d))) (q (q (w 0x1524006426784ce 0x11de2d4800c88ab 0x3212ec25d0019 0xafc006426984d2) (w 0x11ee2af800c857f 0x32243c5a30019 0x16c4006448b8b32 0x126e2cd800c891b)) (q (w 0x32251c5850019 0x141c00644bf8b4e 0x13162cf800c8983 0x32263c5730019) (w 0x148400644d389da 0x2e00582c0801b 0xb02002c0050581 0x5f433040098012)))) (q (q (q (w 0xed413b82ba8583 0x2c2d644d585fa 0x99a26dc0050012 0x80226ec0e701ba) (w 0xf0415c44ed831e 0xa2c2be450785fa 0xa3420745218aea 0xa3618f83230612)) (q (w 0x39c26e8269056d 0x63410044dd81ba 0xfa41f585d6831b 0x6740d184668403) (w 0x1526062840e833b 0x19da2afc09f0215 0x3bc04b45738342 0x85a04bc0ab0246))) (q (q (w 0x48e10f80ab81ee 0x161604c81790405 0x104a2ccc1a1072d 0x67c108459b8136) (w 0x1d4030808a8b3f 0x22602b808880eb 0x422045c0cf0a91 0x72423a454980a6)) (q (w 0xa0a0e4c23d049e 0x4d418882db003e 0x2242d6401f8176 0x264187407580ea) (w 0x3bc07a85ac8113 0x4d607c866881df 0x95a16dc0990215 0x103422d447582aa))))) (q (q (q (q (w 0x10ac24741e183c2 0x9c420a847c8857 0xc9a00cc25f0032 0x6cc108448f81ee) (w 0x168e21b84710212 0x87c2d3c24504a5 0x16c61f183968b53 0x4242d185dd0366)) (q (w 0xc9c19280c1050a 0x132431484d1086e 0x6ce19f85a90b2a 0x17dc07c80f10919) (w 0x5c40db45a3864e 0x56c12b466182e6 0xae01583968cd3 0x1332342c1d70ced))) (q (q (w 0xde41fc837f0956 0x91c296468787d6 0x1a2e2d485948d13 0xaa346c6830b29) (w 0x15cc2ee40298052 0xae1fc84c90c52 0xfe4084843709a1 0x95a348c0cb0d1f)) (q (w 0x1a260a881450d12 0x6ca349c2c504e1 0xfac19f83f9080a 0x6da0d9c4050d12) (w 0x304341468980a6 0x10d426783f88d2b 0xb2416783828d2f 0xf3422c84bc8593)))) (q (q (q (w 0x6842ee42cf878a 0x116602982a68707 0xaa234cc2e7054d 0x5c0db42a985da) (w 0x1a7620285d68d37 0x11c0dd41b38366 0x168c2de469f82fe 0x1a8605e848c8b47)) (q (w 0x664219840b0371 0xfe2351c2150212 0x42a352c40b099a 0x32c34646a78d2e) (w 0x32c108468d8182 0x168e2d185948d53 0xcfc2d183eb0055 0x1aae06083268b47))) (q (q (w 0xd522d1c4050b45 0x1502356c30f05ae 0x6e2091c5950246 0xfe4268844d0706) (w 0x14c1f5833f0246 0x87c34686a28373 0xe0c34885948707 0x10142d180530372)) (q (w 0x6ce1f581b3067e 0xfe40dcc4b30999 0x101401581228707 0x6cc0a683eb067e) (w 0x48e00582688057 0x6ce22784bb0795 0x1a72015c02b0d39 0x126a015c02b075a))))))) (q (q (q (q (q (q (w 0x113e00580050012 0xac266c4050b8d 0x168e05781fe8057 0x1a3614b80f90651) (w 0x1a4617a82750569 0xc4234ec2970649 0xb4c16a843705b6 0xf4c2b983d9096e)) (q (w 0xcf42ed83c309b6 0x16ec02985d5075e 0xac0d885a90b26 0x58c1a9801e85b7) (w 0x6840db401f848e 0x1abe16184da8d47 0x1ac623684b30ae5 0x14fc2fb80ef064d))) (q (q (w 0x1ace1d1857281df 0x7a40f5824d08cd 0x1ac406586a90426 0x177c2aa80470082) (w 0x1aa60d083a30b56 0x11340808585036d 0x15ca2c2c0cb086e 0x9143548585096e)) (q (w 0x3bc2ed81a10746 0x17142ea85a90b26 0x136a077c2db0056 0x7c26d42db85ea) (w 0x7c1808074803f 0x14ac29f84f5012e 0x5140a8814d02a6 0x7e01585c501de)))) (q (q (q (w 0xa92015c22507f9 0x11c425b407584d6 0x198431f8380812f 0x402077c17102ee) (w 0x11240844225886a 0x15ce11883fc8893 0xdb22c2c2850659 0xa5c091449f893e)) (q (w 0x18fe057830e8247 0x17dc14b82ab04d2 0x7e2b9801e8557 0xc92154c04f0551) (w 0xf241be42ab8556 0xcfc19e85ba86fb 0x22c0d382108d53 0x1ac622b84530826))) (q (q (w 0x9a235ac2e10725 0xc3c1a68095000a 0x86a35bc0390616 0x45a35cc1990182) (w 0xa62032c0650166 0xe942b340b38066 0x19ac2f246bb8ac2 0x19ae14583228bcb)) (q (w 0x105235ec0370359 0xaf414680c701a2 0x181c1cb46bf8912 0x1b0e13b830a8d83) (w 0x199624986290cc9 0xf62362c481054d 0xd3400446c785fa 0x1b2e17e83748d93))))) (q (q (q (q (w 0x1322366c0d30641 0x8418646cf8bda 0x5ac1b840218616 0x1b4e05081048da3) (w 0x1b5605c82790625 0x97236bc30306e5 0x16ba36cc00b000a 0x1b762ce86db880a)) (q (w 0x1b7e13282610b31 0x1692370c277061d 0x95a371c6290dbe 0xd3c1b846e582be) (w 0x107425646e782ce 0x1ba61de83fa895b 0x1bae0f180cb041d 0xc3a376c23907f9))) (q (q (w 0x1ab418642d785ae 0xb5e16b830c8d5b 0x1b7a377c23707f9 0x5741ba46df8752) (w 0xc9401c83268de3 0xa9437184808de7 0x1bd601b83288dc7 0x42237bc16706e1)) (q (w 0xec41fc46f9809e 0x1bf60f181f68df7 0xdc237fc0e9064d 0xd3c1b94701869a) (w 0x1c161d683f88e07 0x1b62383c3d107b1 0x1c261a686d98012 0xd42364c6c90615)))) (q (q (q (w 0xbdc1b7435185ee 0xdd236cc7090db2 0x8cc1fe470982d6 0x165c36f85a48467) (w 0x59c38145a5877a 0x18dc11985708dbf 0x160c2d284b10952 0x157413286e90b2e)) (q (w 0x97c1d985a1077e 0x996058830c8467 0x1b8a119c23307f5 0x98402983fb073a) (w 0x141419e858304be 0x167437485970466 0x1bbc2ae42338db2 0x6c41e142338466))) (q (q (w 0x157614c83248787 0x8cc2d586d90db9 0x15c607583268467 0x160e1c481cf070d) (w 0xfe22cbc0a90dc1 0x8a412c45a18996 0x8cc31bc16b0b4b 0x1b6c1fe85aa8db3)) (q (w 0x167236dc2330452 0x168236cc6db0db2 0x6641cd45a18952 0x1b762f882108db7) (w 0xacc15d80330535 0x2400584c08dc7 0xbcc004470b800a 0x1c3e1f683f88e1b)))))) (q (q (q (q (q (w 0xe2a388c1470da5 0xd3430643d587aa 0x3642cf81848c1b 0x115c2298413087e) (w 0xa561708294830b 0xc8a21fc6970209 0x167e145867b0c0e 0x17a2303c0af08a9)) (q (w 0x11522f4c0530516 0x5cc344469780b6 0x2f40c6468982e2 0x85401b8682831b) (w 0x1c56202854e8e27 0x2bc0c6c18d08a9 0x1c5e11082190356 0x25410a80370319))) (q (q (w 0x7fa01bc2210e2e 0x115201bc0370442 0x153407c80f10bee 0x15541a083390a96) (w 0x2f430340f18056 0x150c1d38552817b 0x6360158555006e 0x5cc14286790aa5)) (q (w 0xaec15c826b0c56 0x18ae1f5817702e2 0x7ee11180eb03f5 0xdc2fb868d00dd) (w 0x16c0d682188d1b 0xdc346822301d6 0x13f407883268433 0xab431f40f183f6)))) (q (q (q (w 0x15c03084550cce 0x13f202bc0f10432 0x15c2a583410ae2 0x7fa02bc02b0aaa) (w 0x3c61118061816e 0x15c2a6833909fa 0x6da02bc02b0aaa 0x5b422684e5009a)) (q (w 0xfe42a784d104aa 0x5cc2ab83e9080a 0x91402b818d02e2 0xdc2a180f109fa) (w 0xae10f802b0aaa 0xde23684b30729 0xfe402bc6cf0421 0x1152078c17502e6))) (q (q (w 0x63600280090016 0x7ee07480df08a9 0x96210cc0d301e1 0x16141cd422382d6) (w 0x86212ac17702e6 0xfa401585470672 0x8662ab85730aaa 0x13b21cdc14f0215)) (q (w 0x743034455845a 0x71c0e0803108aa 0x1156116818f076e 0x134128815b09c9) (w 0x1344297844d0cc2 0xfa407883f90196 0xe9c01585470aae 0x9462b985550aa6))))) (q (q (q (q (w 0x153c2a582770d91 0xe5a272c33f0682 0x30426486290b0a 0x2f427280f107f2) (w 0x155c1f4817702e6 0xac2a382190a9a 0x154c22a8543074e 0x94205ec5730aaa)) (q (w 0x1b842a54251848a 0x150c05e82510682 0x2f62b9855508aa 0x153c0b581fb0221) (w 0x1b84140854b0676 0x2dc2b985550ce6 0x45c03286968223 0x153c2d180b702d6))) (q (q (w 0x153419a83310a96 0x1962b985550222 0x1134330803d0225 0x15cc2aa8553074e) (w 0xfe406084d1016e 0x155c1f4806501e2 0x150c1d3802b0a8e 0x15cc2aa855308aa)) (q (w 0x19405e84fc80cb 0xc9c35b832480cb 0xfe419f854f04ee 0x8642a6855707d2) (w 0xe9c032822f09fa 0x15542a984550a86 0x18a41ca40b78ae6 0x5cc2a580b70992)))) (q (q (q (w 0x11542a183a702ee 0x2de2b985550aa6 0x2dc1a086a50d11 0xe9c032822f09fa) (w 0x15541f484550a86 0x1962a985570ae6 0x150c05bc22d0b4d 0xfe4268844d0d12)) (q (w 0xe7c2ab83e90682 0x15cc2aa85530aa2 0x30412a40bd80ca 0x132423886290422) (w 0x15340ba817309a2 0x154c2a8839f0432 0xac2a385730aaa 0xab435b402b80ca))) (q (q (w 0xc9c15583250c56 0xfe419f854f05fa 0x153405e854b0056 0xe7c2ab83e90432) (w 0x15542a980650aa2 0x88c2a7402b8ae6 0x15cc2aa8557080a 0xae01584fd045e)) (q (w 0xc42032c16104ad 0xbf436f40bd84ee 0x4460b586ca81e3 0x7ee268841d03e9) (w 0x12da10cc0990cb9 0x8ac1fe4251883a 0xaae0b4825884ab 0x6dc1c0829f072d)))))))) (q (q (q (q (q (q (q (w 0x118c314840b0956 0x5dc0b8817308be 0x1156015854507e6 0x3bc0fc826b0111) (w 0x154c02983f308aa 0xef427e85510a96 0xfec376839d0766 0x5c40ba86ef0a86)) (q (w 0xdd2044c02b0a8a 0x2d435640ef8606 0xdd417b818c88ab 0x2242aa85570e2a) (w 0xf64314860889cb 0x7d417b83d308be 0x14641218553031a 0x5c40ba817302ce))) (q (q (w 0x2242aa83ed02ee 0x155c272802b0a8a 0x155c04485550e2a 0x22636c85048057) (w 0x19da0b8c39f0cf1 0xfac3824173873e 0x5de1cf868682eb 0x9620c6c33d0551)) (q (w 0xfcc16042a9843e 0xe9c1d685d28583 0x5f41f9838089cb 0x27c2cd44ed86f2) (w 0x19c435d409f8056 0xe7c2d084ec89fb 0x23c01484668a0b 0x7e40fa81d9047a)))) (q (q (q (w 0x10741068211036a 0x6840f18471089a 0x3c0fc40298056 0x8cc0f1841d0052) (w 0x6040fc4029840e 0x68c02081b6836b 0x17b424986dc83b3 0x8c1c2828288cf)) (q (w 0xde414583928047 0xe1606981068507 0xc821c9c0c7063d 0x25c10845198516) (w 0x8bc030452f8cf6 0x3341af831e80c3 0x676015819c845f 0x2204c02b0811))) (q (q (w 0xac20a40018056 0x103e015840e882b 0x115a209c02b0825 0xac22944578056) (w 0x1036015840c88a7 0xa3220cc02b0831 0xac21d428d8056 0x78601581e08877)) (q (w 0xb3a00cc02b0031 0xac0e442cf8056 0x22e015808a8393 0x1afa2a1c02b0d61) (w 0xac0c245458056 0x61617283d88057 0x13da209c41308ad 0xf322a3c5bd05da))))) (q (q (q (q (w 0x1024210454b8596 0x24262405580aa 0xaf2210c00b000a 0x58c12b454d882a) (w 0x8441f183948a9f 0x134426484710c52 0x154e0be81f88aa3 0x12222aac229042d)) (q (w 0x83a2abc35b06ae 0x6ea2cdc1e301a6 0x68410645a182fa 0x168e0a58108841b) (w 0x622aec6f30ab9 0x1af410b45a7813a 0xd1410c4607842a 0x18260b683768433))) (q (q (w 0xc7a315c30907cd 0xa2c2f2465d81aa 0xa4c06c866c8bcb 0x3ae075821a8cc3) (w 0x43a336c0530375 0x1bd2059c3290166 0x18a42f2410f8076 0x18a435945e58926)) (q (w 0x19de24985188ce7 0x19e60be83f303e9 0x150a343c34f0625 0x60c1c04689813a) (w 0x1a3604e854c8307 0x9ca34bc1e503e9 0x6741cb46a588fa 0xbc621582f08d63)))) (q (q (q (w 0x5c2076c0ed0cad 0x103a0b8c1a30526 0x10520cfc453033e 0xa9a0d1c0c701a2) (w 0x364207442b80a2 0x102421680a68caf 0x10b60d38660814f 0x6da330c1db0729)) (q (w 0xa60be83790052 0x6dc0dd81d70351 0x1ade239824e8353 0x1aee0aa81670a75) (w 0xaca35ec24908e9 0x8a410d46bf85fa 0x1a6e007869a8d93 0x114a0d4c4430351))) (q (q (w 0x90434b41dd83ba 0x1a5e0d083988887 0x13ea367c0e70919 0x180e301850d02be) (w 0x128a263c005098d 0x123236cc0050016 0x1c3400286dd8016 0x2425f46df85e6)) (q (w 0x131a382c0050016 0x11ea263c00b0012 0xdfa23dc0050016 0x2436e470d86f2) (w 0xde41c046dd800a 0x1c5e1e086c68e2b 0x14d238cc0cd0e21 0x51c21f471b82be)))))) (q (q (q (q (q (w 0x24006471d819a 0x165238fc0050016 0x2423d46cf8d9e 0x1b6600486d888f7) (w 0x1b8a38dc71b0b15 0x59c12c47218782 0x36c07085ac8e47 0x386123820481b7)) (q (w 0x1b32102c2f909b5 0x34c08242f98d82 0x1b3601d81ae8d83 0xada392c483054d) (w 0x118408247278536 0x7260ed81c88e53 0xbd41ec472b8422 0x1cbe11387228e5b))) (q (q (w 0x15320c2c3c70309 0x104a1e3c2930522 0xecc2e94413834e 0xdfc33984a68e63) (w 0x1042253c37902fa 0x8ac2b7441182a6 0xee41fd47338462 0x1cd623081068773)) (q (w 0xe2239bc15f0a61 0x8420cac27b032a 0xde1ef83db006e 0x2c00280090915) (w 0x34c066871a84f7 0x1c6e23081f287b7 0x15d2386c3a30e19 0x79435847398dd2)))) (q (q (q (w 0x1cee1f186b183ce 0x48239ec0410211 0xe8c27641218686 0x5760ae86d68687) (w 0x1412276c3ed0df9 0xc1c117450587d6 0x6d61f981b4845f 0x181a37ec3ed0df5)) (q (w 0x8b4070473f843e 0xf1e13083c681c3 0x129a3a0c0a10e39 0xcdc2a244a78746) (w 0xa0e1d082828a8b 0x129a3a0c3390e81 0x14c1c244a787e6 0x1d0e0cc85e4870b))) (q (q (w 0x10ba1cbc097072d 0x5ec0fc4745883e 0xbe41f184968e8f 0xe7c2be42f981a6) (w 0x183c2e5457b8af6 0xeac1cf85b88c1f 0x16dc1d285d28757 0x1ca40fc43ab8756)) (q (w 0x4123a4c1e7018e 0x1c9421945e78bce 0x1d2e05685ac8e4b 0x19f22a9c3f30aa5) (w 0x59436b467d8672 0x24005826682cb 0x6a236bc28104fa 0x34439e41a98002))))) (q (q (q (q (w 0x78c0be802a8e7b 0x1922015c2070466 0xc1c18f464981a6 0x29e04480a68e9b) (w 0x131232ec3090cb9 0x19e2054c0a9016a 0x182c1fe474f83c6 0x1d4637485088c17)) (q (w 0x1aca3a9c1a108cd 0x1c3a259c46d0966 0x78c1d381a100ae 0x1d5611a825280af) (w 0x1ae23a9c0d70ea5 0x6842f246b98452 0x35c337870e8eaf 0x1d6606980568cdf))) (q (q (w 0xde01b855107f1 0x16ea208c0d30821 0x13ea2a8c4f5009e 0x167a27dc0d701a6) (w 0x85410b81990182 0x10bc24985f08b3f 0x1d761d983fa8eb7 0x2840a887290aa5)) (q (w 0x1c96392810a8e53 0x194a3afc2550a05 0x42a257c67b095e 0x188c153471b8e36) (w 0x8441f083968c47 0xbe41f28397892e 0x125e19a85b485f3 0x1c72256c4ad03e5)))) (q (q (q (w 0x9bc1c0471d8672 0x13b20bfc3af02fe 0xcd428443818142 0x34c17c47618672) (w 0x1d8e0d0828b05f3 0x13223acc3390eb1 0x2fa3b2c0d30cca 0x192c1c24095812a)) (q (w 0x192e376875e870b 0x1d8a3b3c22704a5 0xa23b1c3a9066e 0x125a014c44d0342) (w 0x54436044978662 0x984131831c8ed3 0x5a60b485a484c3 0x157a0d1c0470345))) (q (q (w 0x11c3284263808e 0x194600c85528abf 0x9ca32bc0d50cad 0x1dae15382a10026) (w 0x1b4a3b6c28b0ec9 0x27420a46d381a6 0x2ec070476f8146 0x119c1c7832281c3)) (q (w 0xe942ba438f8926 0xa2c31947718afa 0xaec01982b28c67 0x1dd629087648ee7) (w 0x10fa360c3390d81 0xbd400247778142 0x34414983228ef3 0xe4e18483928ef7))))))) (q (q (q (q (q (q (w 0x18a4332820b0731 0x88611082148417 0x16ea053c08f014d 0x6a1ccc5cf065e) (w 0x9bc0528071008a 0x14c311401b8302 0x2960cd819e808b 0xc72039c2d100e5)) (q (w 0x67e35a82e307c2 0x28c052808b0421 0x10fa045c1e3013a 0xec10e426f8196) (w 0xb8e1f6874085a3 0x14c32981d70375 0x13c35341bb82fa 0xc7602685a283af))) (q (q (w 0xe022d1c0090531 0x3c08243818486 0xa4c17c46b58212 0x9a41924293834e) (w 0x1d062f2849c85f3 0x10bc141c6290505 0x7fa3bec3370212 0xecc2c1477f845a)) (q (w 0x1e0e1d383f88f03 0x9c2196c2990659 0x197c0da478588fa 0x6041f986210952) (w 0x197e339845e836b 0xc2a3c3c15f06e9 0xc0c3044789869e 0x14243b086fa8c13)))) (q (q (q (w 0x1bec1f485168df7 0x1e2e05a830e8df7 0x2389c21f0e25 0x8c187478d813a) (w 0x684326402385ae 0xe160f183848f1f 0x1e460d0828b072d 0x10c0d387450211)) (q (w 0x1da619987688e8b 0x194a351c0530d45 0x12224c0530892 0xd04353479386a6) (w 0xd04387479580a6 0x28412181f28f2f 0x1e6e12080a48f33 0x11e420681ed0811))) (q (q (w 0xec433641ed84e2 0x19b6395820e88f3 0x684259c4b30421 0x9ca3cec1e30e57) (w 0xcf42a44273858a 0x1e7e11681c08a93 0x19e23c5c2790f15 0x1a1a32fc1e30cbe)) (q (w 0xf4c39646878162 0x18ce19b86328f43 0x131a091c0050245 0xc05f47a3869a) (w 0x1e9e17b84c68f4b 0x15721b8c7a306e1 0xff42bf47a98dd2 0x1eb612482568f57))))) (q (q (q (q (w 0x1ce2052c1e90149 0x1ccc2bb857d0ec6 0x8dc2ac82390a02 0x15fc3d4857f0f56) (w 0x1ce60b082588e67 0x18962bc862506e1 0x1eae3b8860d098d 0x15e23d7c4050b01)) (q (w 0xcaa3d5c7af0f56 0xbfc37845a38b46 0x1ccc202862485ff 0x1c3d246f18b02) (w 0x1be60a986f88f4b 0x14ca03fc07f010d 0xdc42bc814d0d7a 0x14743788501028a))) (q (q (w 0x5141b8857902a2 0x188a043c6f10a02 0x14042ba8341009e 0x147627482e5050a) (w 0x5b428e82f3098d 0xc941b880c106de 0x1ccc3d586f1064e 0xa041884087810e)) (q (w 0xbce3d180868503 0x1bc4280833f0af2 0xdc4374857e86e3 0x15d41a0873286e3) (w 0xdc6378850106e2 0x67a28ec0a30f19 0x284292419f85c2 0x9c2292c5770a16)))) (q (q (q (w 0x32420740138026 0xd042d940c38186 0x9c633e85c50ec2 0xe1a1eac19307a9) (w 0xd3423d43878dae 0x9d417a82ba8de3 0xe6e050839a8f1b 0x98e131873d081d)) (q (w 0xe623d5c34d09b5 0x3f41384399892e 0x18ce1d4863284e3 0x104237cc33d0df1) (w 0xea435144118666 0x986130828c8d47 0x1dda146c09d0e91 0xea43c8474987da))) (q (q (w 0xa61d180288eef 0x1d120f6c25f03d9 0xe942ee425f819e 0xe7c2eb47458b7a) (w 0xfc40fb47918bba 0x90c2fc47b183c6 0x3a426245f987e2 0x3e410e47b381be)) (q (w 0xa9c13982a48f6b 0x1ede376851684e7 0x175a112c22508c9 0x16023dcc17d0eba) (w 0x1bbc2b647bb8ae6 0x16861d785a08f7b 0x32c2fd87010b45 0x1a8a2d1c3630182)))))) (q (q (q (q (q (w 0x844236840b0f72 0x15cc2c081e30b46 0x145c14e87630b8e 0x11b63de81a10dda) (w 0x1eec259c1e30965 0x1ef40d083b90bae 0x1e1a1dcc46d0b7a 0xee406585410dbe)) (q (w 0x1bb428b846d0b7a 0xcdc1c243b98bba 0xee412a8594870b 0x135415886e28773) (w 0xfe2158c2770dbe 0x8043c8846d8eca 0x178c19c82850562 0x15b2158c5c70772))) (q (q (w 0x1a3c01e85070d66 0x175c0698375028a 0x1e441fc84c90c52 0xee42f182010672) (w 0xed415943b98dbe 0xac41dc82770dbe 0xeec3cf42b18b8e 0x63c0e043b9831e)) (q (w 0x54c27b41c1845a 0xf403581090777 0x160428e861480d7 0x1ad40a8852d01c2) (w 0x93c23985af0002 0xc841c883e68003 0x34c10480010612 0x1602104c1a50666)))) (q (q (q (w 0x134423885f3016e 0x82205bc0d307f2 0x2f42eb420986ba 0xbac1b683450592) (w 0x1ad404c8055078e 0x5342de843f0d1e 0x18bc00083070516 0x1784104865d063e)) (q (w 0x15b414980d30b5e 0x12a4268841d034a 0x128426484930996 0x702000c3f9099e) (w 0xfb41008581076e 0xdfc2a58714817b 0x6fc0c785d706f2 0x1a3c04f803d0976))) (q (q (w 0x38429681510ed2 0x12a431a8581045a 0x1344265823d083a 0x66405e83f90002) (w 0x15b414980d30b5e 0xda000c0d3006e 0x2f405b41c181a6 0x15b400081c10332)) (q (w 0x2de0a887488003 0x17720c8c191038d 0x1232104c56d074e 0x42a11ec0e901be) (w 0x1a620d1c1050346 0x9fc189424f850e 0xa4e1fa8732850f 0x184a164c3b108b1))))) (q (q (q (q (w 0xbb4215431382be 0x148419285768643 0xdc42bb4391850a 0x1ad41e343718672) (w 0x5342f580cd0726 0x19c0c843c786ba 0x85c04a86e080cf 0xe743b880670222)) (q (w 0x15642bd872f044e 0xa4c2bf857d074e 0x446066832280cf 0x131c240807505bd) (w 0x74c0e8804f0cca 0x15f430285750722 0x5b427487a700ce 0xa4c2bf83390ece))) (q (q (w 0x1e8c0438577019a 0x57c299816b0a02 0xce4066868e80eb 0x156402680870aee) (w 0x140429984e900ea 0x5140b5815f02da 0x15fc2c0806707d2 0x1e8c1bb87a30526)) (q (w 0x1ebc2bc40678f4e 0xa4c2bf806700eb 0xa4c03a857e80cf 0x15fc3b8877480eb) (w 0x15f4033856f0526 0x15fc1f4858080cf 0xdc42bf40878526 0xbcc03a41918526)))) (q (q (q (w 0xc8e3d1807485e7 0x64403a860500cd 0xfe417985770646 0xa4c2bf80870322) (w 0xa4c3b8857e80cf 0x1d419180670c0a 0x19c312850080cf 0x1a3a033c07506c6)) (q (w 0x113a03ac04f0296 0x113a043c37705ee 0x16fa043c087069a 0x1a22043c087099a) (w 0x91403341918496 0xbce306844e8527 0xe9403a432384e2 0xfd419182f30b66))) (q (q (w 0x32c0b684ef07d2 0x142c2df815f0a72 0x21c2e384050c4e 0xdc617e872085e7) (w 0x189c28583f50645 0x171c20285bf010e 0x30434185248647 0x1341d3868f0d4e)) (q (w 0xdc21c8c50b0ac6 0xe4438b844f05b2 0x189c1f481450646 0x21c0b684ef02ce) (w 0x10142df82f30b12 0x149435343238b8e 0x13c1c88767048a 0xc8c2d98271074a))))))))) (q (q (q (q (q (q (q (q (w 0x5141fa82f30b12 0x189c285816707d2 0x10142df816d09de 0x21e2e180870b8e) (w 0x63c116824503f9 0x1dfc30b86a083fb 0x6fa179c22d048a 0x10dc000806b02f2)) (q (w 0x1e442e883f909a2 0xc5406981fd0562 0x18428b83390362 0x8542ca4001845a) (w 0x62ee822d0002 0x600083b90401 0x2f4110846d0b29 0x42de87450516))) (q (q (w 0x18428b83390bba 0x8043c883f88003 0x1b0421a84cf03fa 0x191404c84f7029e) (w 0x8b419c82450efe 0x38429680610a2e 0x18428b871d0a82 0x14b404c87910402)) (q (w 0x1ae0fe877f0176 0x1ac2ca81ab05e5 0x2bc35040018002 0x171a057c1ff00d7) (w 0xd0419c85bd0d3a 0x2f605780610a2e 0x702057c6f3015d 0x15b42ee80e18342)))) (q (q (q (w 0x171c03085170412 0x2be34580bd015e 0x19a052c1eb0149 0xbac1b640bd8ae6) (w 0x17e4230839a8383 0x7f62ae85b283d7 0x16dc2b080d30e55 0x1d7437781fd0b72)) (q (w 0x1bb405e81e30ea2 0x9542c341fd8dd2 0x4020fec1fd0dd2 0x5f43cc41ff8296) (w 0x8440ed84128413 0x1a3a110c1e30be6 0x19640844245809a 0x87e10f80668563))) (q (q (w 0x12179c1e70c55 0x1c6403343238c1a 0x134439f8537086e 0xce4037878305fe) (w 0x1c2a17fc4bf01fa 0xad423d82ff0c6e 0xfa4133826906e2 0x2436e800b0e3e)) (q (w 0xaa403342ff85fa 0xc4017821a8553 0x21c07882fe86e3 0x48c33342ff8646) (w 0xc8c17f800905f2 0xbfe2d480668247 0xdca091c60d0245 0xd341b7432382be))))) (q (q (q (q (w 0x48e091827b05ee 0x2ba13dc0dd0aa9 0x145a000c5c70002 0x43435640af80c2) (w 0xdce16585a6821b 0x5dc38a82cb0025 0xe4616580188027 0x15221dcc0a30d19)) (q (w 0xf9e2de8541029a 0x1d32093c1270265 0x7240fb413386ae 0x11bc232859b0422) (w 0x7261f881e301a6 0xa1e0028793050d 0x8cc10780a50425 0x8cc3cd40a5840e))) (q (q (w 0x2ec0334413840e 0x154c07f82108177 0x111c22286210bda 0x3fe02981e30ca6) (w 0x11c215c7350aa5 0x14c21544478146 0x112404e84128857 0x78c065814d0856)) (q (w 0x104c310874e8827 0x53422385490862 0x1ec2209c1e30196 0x482215c10508c2) (w 0x98418480930276 0x10e41c2817b0056 0x8cc22984570116 0x166c2498337040e)))) (q (q (q (w 0x34c2f682110336 0x1cd42fc402b83c6 0x51c215408b8142 0x17e41f8802a8127) (w 0x9e4393402b83c6 0x4ee11586068243 0x14c20cdc24700cd 0x153a115c5eb0d7a)) (q (w 0x1be427382478492 0xa2c1158499086e 0x158c06981fd0ace 0x7242b6422b8aca) (w 0x1b4c2f3843506ba 0x5442b980670142 0x15a42b2822b0a36 0x7f419b85670516))) (q (q (w 0x3ba0e4c56301a6 0x22c2158643028a 0x78c050856d0486 0x158c06981fd066e) (w 0x146a077c0bd0392 0x3be0e480ef0dce 0x182c077813b0ab5 0x19a077c7a907ea)) (q (w 0x1c0423d413b8462 0x15b2115c7370393 0x8c6077856b080a 0x98602480a3020d) (w 0xdd213cc0cd00e9 0x1594181c30302da 0x32c03a43098462 0x158c27e827880eb)))))) (q (q (q (q (q (w 0x139c2b683e90456 0x5ac27f83410612 0x158411885650392 0x3be2ae80ef0ad6) (w 0x159407786f10c09 0x3042f840ef8462 0x61e0c380668393 0x2fa101c20300cd)) (q (w 0x8b403340bf83de 0x63e0c780668457 0x8ea0c9c19300cd 0x7bc0cb422d83de) (w 0x8c63418066832f 0x19a11dc5f700cd 0x1864033401f803e 0x186030806684f3))) (q (q (w 0x19a184c69500cd 0x7bc04a4195832a 0xdd631f8066812b 0x19a1c2c71300cd) (w 0x7bc3d243d587aa 0x2be057806683df 0x19a000c00100cd 0x13c1cd406780d6)) (q (w 0xf64169838c80d7 0x19cc22242d3879e 0x158c0d085c10caa 0x191c2e181fd0eba) (w 0x1d1a11bc13b046e 0x8dc1fe438d8146 0xf1e19983c68737 0x1d2a21cc02f0651)))) (q (q (q (w 0x2b415f44478daa 0xd3400544498daa 0x1417c444f8c0a 0x18141a6844f0012) (w 0x13243148696889f 0x49e124812688af 0x1b42230c4690209 0x142a234c70905aa)) (q (w 0xaea11bc2370472 0xff211cc3b50ef2 0x21c11bc5c5046e 0x8a43aa860688db) (w 0x18541b9871488e7 0xde41cf83eb06fe 0x11ee05886e086e7 0x12ee11487b10b25))) (q (q (w 0x9a2263c2d506a9 0x16e15d82b300b6 0xb541aac2fd06a9 0x1e2c1da805b05ab) (w 0x9dc2cb847b0d86 0x9dc16a82b280b7 0x1b8216ac29b076a 0x254193401d803a)) (q (w 0x16c370801d012b 0x131c15d447b85aa 0x9dc16a844f08f6 0x7bc37042bb876a) (w 0x9dc185805b0576 0x1bc0de825a8577 0xadc15986310602 0x2b4098812f04d2))))) (q (q (q (q (w 0xd4c004805b0dc2 0x9dc1da82bb0d86 0x1bc00e823880df 0x2ec370401d84ee) (w 0xd54185406f803a 0xed413482bf0566 0x1bc13b801d06ea 0x2417a877280df)) (q (w 0x740ca827700de 0xeec28b401d876a 0x2b6069842a80df 0x2b201cc03905a1) (w 0x2ee0a882430142 0x4be0d1873d0edd 0x4c6199822f078d 0x18520cac42500e5))) (q (q (w 0x17120d1c70f0c3e 0x3ba0dec5bb0cd6 0x10543c24235846a 0x96e12585f48473) (w 0x122417884510ed5 0x28c023871a84d3 0x14c33186a284ef 0xaee37780ee856f)) (q (w 0x3ba019c0330651 0x63c07741c7838e 0x25e04b8598831f 0x3a606f80e90b59) (w 0x16d215fc1a1006d 0x742ea42d1803a 0x16602c80ee85ab 0xbc62c5865f0b91)))) (q (q (q (w 0x172a17ac28b0b95 0x1bf41d882f508ae 0x35c23342f5866a 0x3ae11480ea8603) (w 0xe4200bc017014d 0x14140d180c5019e 0xcfc0be84a700ae 0x1312053c3ad003e)) (q (w 0xf0407740c5880a 0xa1e05c8286819f 0x6ea1aac3f10885 0x58c12c41bb875e) (w 0x93e197824e8723 0x2da164c3410591 0xea43ab40b7867e 0x6ce1e281b2876b))) (q (q (w 0x1d21ddc39f0bf9 0x1bb425d40758682 0xf1619e84128783 0x3ba1dfc3bf01dd) (w 0x61c07741898312 0xede1db80ee830f 0x3ba113c22701dd 0x1a4077422b8456)) (q (w 0x1b603680ee80d3 0x3ba031c06301dd 0x174077405f80be 0x62e0c580ee80bb) (w 0x3ba0d5c1ab01dd 0x71407741bf837e 0x3be0e180ee838b 0x65a0d6c1b10359))))))) (q (q (q (q (q (q (w 0x6c411641978362 0xc3c3c480be8363 0x70e202848c817f 0xe22116c01d0915) (w 0xd043c1418f831e 0x19ec179819c8713 0xd5425185710936 0x9740be817f0d66)) (q (w 0x122c24683e908ee 0x1ce20bfc3790952 0x88c06242f3846a 0x126a111c48d046a) (w 0x8b424343c785f2 0x1cea116c3ad0762 0x2640f981f702f6 0x1a1c006830f0486))) (q (q (w 0x107431481c3098a 0x12fc26884c90516 0x74245833507f2 0xfa4133847704ba) (w 0xf1c111822d091a 0x10740bf84be84bb 0xcd41fc84d10996 0x88c11683e9053a)) (q (w 0x123412e8487078e 0x12fc06b878e82ff 0xbf425181590a6e 0xf1c0bf848b0246) (w 0x31431485ed0446 0x90c31a4159891a 0x48c34384a3001a 0xfe42028335098a)))) (q (q (q (w 0x5f40ac845f0992 0x8b41e3825d090e 0x12341f482670446 0xedc0c7400d80c2) (w 0x3437685ac82b3 0x3413380be801b 0x16b4374848a817f 0x2fc262833f067a)) (q (w 0xada0bfc00d0982 0x95425181a101fe 0x5f41fd83bd0916 0x26415d8781090e) (w 0x1304133830f097e 0x16b207fc17f001a 0x131207fc0ff0386 0xefa05fc0ff017e))) (q (q (w 0x12fc25183fb0ec6 0x3426081fd04aa 0x5fe113825881ff 0x3fe1e380ff0b59) (w 0x63e07f839f097d 0xfe42648283097d 0x342608339031e 0xbe424d848d07d2)) (q (w 0x1afc06241c381fe 0x122c0678267050a 0x1d9407f848d0386 0xce40c783f9097e) (w 0x12341f4800d0982 0x31607f82f90936 0x2fc06282ff0945 0x8c433f80fa818b))))) (q (q (q (q (w 0x128c20284c5043e 0x3fc05f800d091a 0xc7426941c385f2 0x96433f816d0a6e) (w 0x130417c849b0672 0x123420284c5001a 0xc0c262422381fe 0x8c607f848d080a)) (q (w 0xc7429b82930dc9 0x10dc05f823109a6 0xce40c783f909a2 0x34c24380c507d2) (w 0x130417c849b0386 0x123420284c5001a 0xc2411140c581fe 0xfe42688437043e))) (q (q (w 0x12341f48339045a 0x99c05f80c502b2 0xbe424d800d0982 0x51415440ff81fe) (w 0x12fa0c7c21f0562 0x122c07f84a30ec6 0x126c062801d02b2 0x3426080bf05f2)) (q (w 0x8041fc400d84ce 0x5661158000818b 0x175c1fc81b902e5 0x33c0e341738402) (w 0x742eb800102fa 0x66418041b982f2 0x33c11380ef0b2a 0x5f410f85948387)))) (q (q (q (w 0x5e40dc81c30d66 0xe4c20a847d0026 0x10fc01e800f0ef6 0x16bc0a6835d0d1e) (w 0x132c25485d7019a 0xfe426486290926 0x7410087910672 0x7e2009c3150b7a)) (q (w 0x4605181070022 0x3fa0dcc2270389 0x8ac12940ff8356 0x88e37685108387) (w 0x442090c0030241 0x16ec2e282710516 0x9fc05c8310845b 0xf3c1db83d88463))) (q (q (w 0x73416f425d85ee 0xbdc1e781cd8716 0x9fe1a6870a84cf 0xaa60d580f90435) (w 0xeb423c869f0471 0x2740f381f88473 0x8ec1ba84c483cf 0x8ee308842083f3)) (q (w 0x18441a986f30891 0xd042da83390b7e 0x2c411d42b18842 0xade158850d0477) (w 0x2ca03dc07b024d 0x2c414387b302c2 0xadc24b850d0b7e 0x1bb42e741278562)))))) (q (q (q (q (q (w 0xade37485ce8563 0x16d217cc55d024e 0x1434181c337056e 0xbe609382f90b7e) (w 0x18a410883170b31 0xbe2184c1a10bda 0x49e09385cf0dda 0x81c17886d70b05)) (q (w 0xbc62b8858a840f 0xfec1cc85bf040e 0x90c2e84207853a 0xbe410385ca85f3) (w 0x117a103c1270a4e 0xde40f1874f0612 0x1e8421043098746 0x1a5a103c2070b6a))) (q (q (w 0x1b242c587b104a2 0x1ecc0878329050a 0x1ab404c80b50152 0xbe4103839d0b96) (w 0x81e2e881270a4e 0x8a412c810d0aa9 0x172c184858b021b 0x174402d82430b92)) (q (w 0x149c10385bf092e 0x81e03082b1024e 0x1b22042c2fb0109 0x94a128c0e70356) (w 0x1b406781c70396 0x8d42df8399061f 0x6ba188c6ed040e 0x72c0df410f821e)))) (q (q (q (w 0x15c4129810f062f 0xcd61888207046a 0xcd403187b3064d 0xad2103c311040e) (w 0x108413a830b098e 0xa5c13c86ac856b 0x1e342104279856a 0x108215ac5b5019e)) (q (w 0xabc1ec830b05ba 0xd042da80cf055a 0x173c19282070a1a 0x9d421042ad8576) (w 0xd0415682b4855f 0x81c28682bb0b9e 0x474048819c855b 0x4b40948101002a))) (q (q (w 0x174429d83ff028e 0x1c540d0858b091e 0x10d420d81b70e1a 0x118c232840b0956) (w 0x13942e4817d03e6 0xbe41f6801d0b96 0x173c2e6859d0142 0x10e2048c03d0dd2)) (q (w 0xabc04881f9052e 0x117c31485fc8123 0x742e4817d03e6 0x2842e58285074e) (w 0x7ce37485cf05f2 0x9e40f986910841 0xa62048c5270122 0xc9421082d703de))))) (q (q (q (q (w 0xd042e783fd0276 0x49c15680910b6a 0xc0a048c2070a1a 0x143404885bf0672) (w 0x1acc0674091840e 0x25c106412787b2 0x4ee1d982d2812f 0xac2017c02f0065)) (q (w 0x48426e403387ea 0x8d40368113019e 0x1ada089c2510152 0xbd42da41218832) (w 0x162c35985c900b6 0x132431480c10aaa 0x172c04880610f06 0xcc2e785d107d2))) (q (q (w 0x16d4145866483df 0x39c06e84c50f16 0x7bc3c7858b0aaa 0x1e0c26884c908e2) (w 0x17441f48091074e 0x172c03080330b9e 0x6e401181be81cf 0x2a406e84c500c6)) (q (w 0xc5412886c90226 0x712011c0e7046a 0x2a611a806d019e 0x11c40f1820b041d) (w 0x173c38784c909a2 0xa2c03080910066 0x8d430e40dd8b96 0x37406b853b03df)))) (q (q (q (w 0x8c2c580a90b6a 0x712011c19901ce 0xe741d285b500da 0xcc2e781990046) (w 0x8e07382350b96 0xcc2e7805b0c1d 0x90c0bc81fa80b7 0x149c0e381e30e1e)) (q (w 0x44c11d80cf0b16 0x2442da806d00b6 0x173c18a85d107d2 0x39c11a80610066) (w 0x18a42d881f480b7 0xfe426884c9083a 0xfa404881c702f2 0x16c1d2828b0046))) (q (q (w 0x1ce429382430b96 0x174403080e7046a 0x19ea054c0330b9e 0x2441db85c90706) (w 0x16c1d2802307d2 0x173c2e880e70b96 0x35c06e40238066 0x18c006827b0b16)) (q (w 0x14ec01180a900b2 0x16c1d280e703de 0x8e01985cf0b96 0x13641bf81f10805) (w 0xce1f083dd0952 0x172c30783a505a1 0x2a6060821c80b7 0x13b404c82d70841)))))))) (q (q (q (q (q (q (q (w 0x24438784d1083a 0x3761788061047e 0xf8c10e81990729 0x149a073c5cb03ee) (w 0x39c05081138492 0x1c4408941ef847e 0x7bc06080f70a76 0x132421b841d0c52)) (q (w 0xfa4048870f09a2 0x7be17f80dd0a1a 0x107414983810225 0x162c089c3f909a2) (w 0x24406e850d03de 0x9ba06ec5d107d2 0x95c0a286bb0322 0x17cc326801103b6))) (q (q (w 0x11c41f485cd0b3a 0x10742fc8527086e 0x78c048870f09a2 0x32c35e853a8023) (w 0x172c2fc85270022 0x1c3c268841d03c6 0x8d412941db8122 0x1434355878f03df)) (q (w 0x1c3c268847103b6 0x115a0edc5cb0122 0x70c15f80c10b0a 0xfa404881db07f2) (w 0x87c12941db8b96 0x7ce2a784f083e3 0xc72054c0a90e91 0x13c410e853b0182)))) (q (q (q (w 0x2a429386bd0a9e 0x24438784d1086e 0x94c11381ad0a1a 0x95a054c47303e2) (w 0xec19541f5828a 0x39a01dc0f90f6a 0x10741f482430142 0x1c3c26884c90c52)) (q (w 0xec05440f98122 0x3740ed858b03ea 0x11d429d403b8ba2 0x13c4026868f019a) (w 0x24407c85270a9e 0x8c28681f107d2 0x7ca054c253044e 0x1d243478527009a))) (q (q (w 0x89c0fa80a90182 0xfa404881f104a6 0x70a054c0230a1a 0x162c0698011057e) (w 0x14342e580910152 0x24408940118046 0x44011850d07d2 0x30407340a98ba2)) (q (w 0x92429380a10e92 0x1344264841d0c52 0x5fc0a282930e1e 0x8c28683e90122) (w 0x2a42c58011047e 0x16c2e8803b0b7e 0x146416885c881bb 0x39c1f2817d0182))))) (q (q (q (q (w 0x149c05085f90f32 0x1074008823f0492 0x1324314849309a2 0x143404885cb0f06) (w 0xbfc2df83e90046 0x16fc054858b01ba 0x4602d85d10076 0xa201dc22704a5)) (q (w 0xa626884c90c52 0x145a02dc2270551 0x7140bc823506e6 0x6640b940a981de) (w 0x132c20e84a90152 0xa74013870f09a2 0x175c1cf80cf00ba 0x33c0d581b88153))) (q (q (w 0x1bfc04340dd80ba 0x101419f83310a2e 0x374054859481cf 0x71430d86f48153) (w 0x1774054822b02b2 0x1c00e80cf00ba 0x61c0e3405d8006 0xbc0e240318062)) (q (w 0x8ac0ac80310153 0x16c08780a88063 0x6641ae83008153 0x16430e81c50a82) (w 0x1c3c26487650a2e 0x6ac1b881c481f3 0x11b414580f90b2a 0x13da054c3a50152)))) (q (q (q (w 0x11d42a080750a9e 0x18d4050823f0a5a 0xfe4268841d0346 0x3ba07cc3ed074a) (w 0x43c07c8179005e 0x145c2ca876d010e 0x2a411a822707f2 0x16f41d2803107da)) (q (w 0xbe20280e700ba 0xcac09280350285 0x1c2a086bd01ea 0x1bac12681908063) (w 0x604018814d04de 0x1db407c8471010e 0x145c2ca84d103c6 0x8ac11a822707f2))) (q (q (w 0x16f41d285e10b5e 0xd620280e700ba 0x1bac04e824b0441 0x2a606585e10b5e) (w 0x11040c1829f0775 0x9640b1852d013e 0x11c425486290152 0x13dc26884cb0992)) (q (w 0x1d41fc868f001e 0x16bc0a680cb04de 0x145a007c379074a 0x165400780758dfe) (w 0xc5a007c02700b6 0x165401d81ab06e2 0x564145835d0cde 0x16f41d2800f08da)))))) (q (q (q (q (q (w 0x3e10085d700ba 0x56c05081d709ed 0x96428b852d028a 0xc430e863d02b2) (w 0x80401a800f0a82 0xe9401783b70bae 0x1014073805d0b7a 0x1322007c4050bba)) (q (w 0xe32017c1750ce6 0x12e4167840903ca 0x79c11c83cd0d0a 0x107431485550a2e) (w 0xb0c26884c9089a 0x1414004878302ee 0x16541c280f302fa 0x9c2d783eb005e))) (q (q (w 0x157c3524035874e 0x1164319836b025e 0x55c2d2405d8516 0x10dc242805d0a2e) (w 0x2426884cf0586 0xe9c20283850dfa 0x115c38740e78662 0x39c2ca8763015e)) (q (w 0x175c00e85bd0516 0xc42368331006a 0xe9c20285af0a82 0x1d0c3644031801e) (w 0x1bf42ca86cf0992 0xe9c28b80af0cde 0x17a4145835d0676 0x1614139403588da)))) (q (q (q (w 0x304242841508fa 0x1a3c267808f0146 0x16bc1f686fd0f2a 0x107a047c053004e) (w 0xf9c347842f07be 0xe142ca81a10196 0xe9c0a68053011e 0x1d42de833b026e)) (q (w 0x175c00e85bd006a 0x23e2ee8003000e 0x79c20a84bd0799 0x10dc20e82cb0abe) (w 0x1e0c0be84d102ee 0xcfc00f814d0a0a 0x9c2d7831500ea 0x1552013c3eb06f6))) (q (q (w 0xbc28b85950d9e 0x11b401a83310026 0x1774018808f004e 0x10140038003001e) (w 0x72433c40038022 0x124c268841d0aaa 0x1e1f687830992 0xa2c2f286b90c5d)) (q (w 0x1c2eb801d0b7a 0x1d4c2ca8473047e 0x132424983a706ba 0x1e1f683310f06) (w 0x3e07181ad0d91 0x175a009c28b08ad 0x4c01785bd003a 0x1c2a0800f0b2a))))) (q (q (q (q (w 0xfb419883a70f06 0x1e28b80af0bba 0x314007c2830991 0x9e1d883310bae) (w 0x10dc242805d031d 0xc602984d1099e 0xc437e821f0001 0x1b74161802706f6)) (q (w 0xec42ee87630b2a 0x11b400383310b5e 0x600884050006 0x1a1416781e50aa5) (w 0x5dc0f382390032 0x1b740be85050586 0xbc0b8859505fe 0x134420e844d0b5e))) (q (q (w 0x8041fc84c90c52 0x742eb83ad0662 0x1c00085dd0b7a 0x44202800308da) (w 0x154c34281ec8003 0x53400c82390abe 0x18a42a081d903ce 0x123c21b844d083a)) (q (w 0x165426884c90596 0x29c3c1850502ee 0x17842d7801f02fa 0x175c1d68201062a) (w 0xa42b88594800f 0x1c05785170f06 0x742eb82010bba 0x1e3a003c5e10b7a)))) (q (q (q (w 0x165419384710182 0x145c37e857109a2 0xcb200cc5dd015e 0xa7402b80278182) (w 0xbe14982028053 0x1a8c0bc802900ce 0x642ee84d1089a 0x19c0c9802e8053)) (q (w 0xa43c186fd0402 0x1bf417f40298bba 0x9e01383e6805f 0x10dc01380f70659) (w 0xa42ca802f09a2 0x1e003829d0032 0x25c125824d059d 0xca436e82850586))) (q (q (w 0x12ca00cc4a706f2 0x15040d080190182 0x6b4075401981ca 0x175c2ee80190b2a) (w 0x2bc28b85bd003a 0x1c19f833b07ee 0xc00884050002 0x534054826e8003)) (q (w 0x1e5c268847107da 0x1e19f80f90302 0x1af406080b70a59 0x21c0038541065a) (w 0x16f43cb833f0eda 0x196405b4007880a 0xec124852d0033 0x17740038595044e))))))) (q (q (q (q (q (q (w 0xe741db80cf0bae 0x743a24007880a 0x14b400c80278f22 0x6611382530492) (w 0x3040698327010d 0x741b985d68053 0x13dc0bc804f0b7a 0x12a4124854f01de)) (q (w 0x14b401e81a7083a 0x1a3c01b84d10996 0x6bc013870f016e 0x16541f6833f0bba) (w 0x924334402f8032 0x1bc0a6852d0a82 0x1654014802f02a2 0x407e80070032))) (q (q (w 0x1e00884050006 0x1c00cc2930385 0x7bc28b40078002 0x442028001000e) (w 0x21c11e83268053 0x133c24282a70516 0x18c03485470e1e 0x16f419d85dd007a)) (q (w 0x179432d402f880a 0x941ae828b04d6 0x342a3846d016a 0x6bc13d81690ae2) (w 0xcec01781bf0332 0xe7406785dd0b7a 0x101411a861d0a82 0x1b4013802e804b)))) (q (q (q (w 0x10140e88025038e 0xc01481cb046a 0x1c05780010a2e 0x1cb2000c011080a) (w 0xedc3834003819e 0x460b68258800f 0x962ee87630b29 0x140058009017d)) (q (w 0xa60b38350804f 0x14a2017c469004d 0xc62ee85110702 0x9a01ac02f00c1) (w 0x3c2c6805784ba 0x1d841fc85870b1e 0xfb40008035010e 0xe04291405d8aba))) (q (q (w 0x199414585bd0a12 0x10743b080010052 0x1d841fc84c909a2 0x1b9c018406787da) (w 0xbdc19184fb00ce 0x107402e8027069a 0x21c3b083f909a2 0x401a83ed0aba)) (q (w 0xc402b83aa8063 0x99a00cc0190002 0x16341358027069a 0x161c2c7800f0c66) (w 0xfe426784850a06 0xfb4043802f0ec2 0x157400080190ce2 0x15e12d802a8063))))) (q (q (q (q (w 0x17642dc85110a7a 0xc8c27d878f0bba 0xc4013834d05ee 0x13442648471083a) (w 0x21c017876107f2 0x6433880010aba 0x8bc134402787da 0xc8c29a8649063a)) (q (w 0xb940cf86d9069a 0x121431982c9058a 0x3c21b84930c52 0xa2c26884c9099e) (w 0x161c2c783e90712 0xd8c2c885950a06 0x6433880010466 0x21c01380610ec2))) (q (q (w 0x4c37d400f8aba 0x4e33885110a12 0x1d8433880e10e09 0x95a018c0610026) (w 0x5140a385290336 0x14f41f480530d1e 0xc8c07085dd0b72 0x34c018834d05ee)) (q (w 0x19c4000800f0026 0x9c03087610032 0x32007c55d010e 0x160058009000a) (w 0xaf4152803f0829 0xd7c1b084810036 0x19d42cf86650962 0x1384301850f0516)))) (q (q (q (w 0x224289851109f2 0x1a3c02784e28013 0x3ec04680090e92 0x85406081990356) (w 0x74416f826b042e 0xb0c091836307a6 0x21c17b832307da 0x9740b681450e46)) (q (w 0x141a6802f044e 0x94c12c83ab0002 0xbc3b0822704ba 0x1417f855d010e) (w 0x99a004c001001e 0xf62005c34d04fa 0xbdc00583d30786 0x41fa8009000a))) (q (q (w 0x2e38080048013 0xe342a2400d82be 0x3e34083e5060e 0x4e00486cb0001) (w 0x33c37182750009 0x24000844f05fa 0x14d4171851e8033 0x1e74287401b8a06)) (q (w 0x1d2429440278a22 0x13ec01383390eb2 0x7409184e50036 0xa7400c844f010e) (w 0x57c0b381450012 0x4e000801302d6 0x13ac19c83db0489 0x4c03083630a06)))))) (q (q (q (q (q (w 0x51400c844f010e 0xa74000812302da 0x6e004801d0402 0x113c04384fb006d) (w 0x6840af801300c2 0x400486cb0036 0x9fc30240278032 0x4004801300c2)) (q (w 0x13401384f28063 0x13ec01883390d1e 0x4c03084e50036 0x51400c844f010e) (w 0x74100816d02be 0x600480010d96 0x2602c8063017d 0x4e10d818901fd))) (q (q (w 0xea00cc0230b7d 0x1e84002401b8492 0x642864023819e 0x92c12684528033) (w 0x7a40904027814a 0x3a018c2130422 0xa02007c053049e 0x113c2ae40378172)) (q (w 0x111c30884da807f 0x12b41a1404f8d3a 0x8404a405982fa 0xbdc0024021861a) (w 0xa3c1dc405d86de 0x1e403f40638512 0xc12033c15505f6 0x1c0ea82d300ee)))) (q (q (q (w 0xedc12483d10316 0x93421d4007809e 0x1dbc21585ef0482 0x1542034c0cb057a) (w 0xb9c14486230a9e 0x78c065825f00d2 0x177c124803b0b26 0x176c35485bb0b56)) (q (w 0xd2435e853f029a 0x17541d08515068e 0x14ac02785bb000e 0xd142e785e30696) (w 0x94a003c7a90bb6 0xe4196406f8362 0xdc03781350656 0x75201bc249009e))) (q (q (w 0x1f41e98231032e 0x1c124803709b6 0x173c2f1834b0a56 0x82003c7a9068a) (w 0x1c1a286f7068a 0x861138722800f 0x178c1a582650a55 0xde00383450b9e)) (q (w 0x1bb401b802f000d 0xc2a84007800e 0x136c0a083d302b6 0x14fc08581290232) (w 0x30406584350836 0x90c2fc846108ca 0x54400385e307e2 0xe0f1852b0142))))) (q (q (q (w 0xe00180230d51 0x136a011c2270155 0x17c0e88081010a 0x16c0b78217026a) (w 0x89c011817f04a6 0x14542e780030b26 0x8e1a980048007 0xdb2017c6bd0005)) (q (w 0x15441768083027e 0xde27a814d0b76 0xdc011c023009d 0x153c206845b03be) (w 0x10dc1268427094a 0x17bc11f82410866 0x177c003842b020a 0x77a01cc0cb029a))) (q (w 0x12943758037049a 0x10cc21b85ed084e 0x32c27a86f9085e 0x147422e82470b76) (w 0xe401185bb04be 0x5340f185ab000e 0x1bc53f0bb6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,121),(1,614085967264249632391663362088),(2,204),(3,118205553811509),(4,689131016530862120),(5,1843360),(6,1843359),(7,140707112654038088790201726983710848934182781868654294004431921177),(8,15101001873),(9,6789226068576700612648),(11,1365185175439756402694),(12,123159664394264),(13,12282208296),(14,1876169),(15,8412152194057900466201),(16,123707340333096),(17,1117010918578036856),(18,6715173337017725820953),(19,980542206775998775629145358340),(20,15101173917),(21,562197647966791730944219014152751562432537),(23,614085967264263143190545473576),(24,93695661977600658287869974),(25,8458074322377402419131193340895253),(26,1843353),(27,2765585073708786841210150545075742213402853401),(29,12617965608),(31,1843415),(34,2109588500407897883220757520261142),(42,178283314408939000453610389508),(43,4605525884809369043811123131964265614845141017),(44,31133566403657354145243156),(46,1843420),(48,1253428),(49,17614360255191490793514664174337335317),(50,12617752729),(51,923325345322639495),(52,11419163603659476353200405990188287074855647649798),(53,84628054328772926913060881),(54,110511187370024),(57,1207024624592855044),(61,5903669758649777143941),(68,548888),(69,309511608144956658305802092552),(72,15033172057),(73,20770972434753861260879126160298131476),(79,14942159953224739758086),(86,2535519104199723463555937063870484),(89,7933000759591780401300),(93,309514329519489523862856769561),(94,2039860),(97,14647012049144898576388),(103,15638011944),(109,9150301217023463555192),(110,110513200619560),(116,9150553418602596302968),(118,100615985537171),(119,1044926384022028328),(120,15101141149),(134,123157584511129),(136,103366625961301252495368217),(138,828749752879464584),(147,108207568655571332369260599),(152,6937277362911205783907758458003481),(153,12618009845614873600022),(157,136904567267492),(174,123709823377553),(178,123709823361169),(180,12282175633),(191,12282232872),(194,15570149457),(198,99135754568056224505602065),(202,1783485376896278532),(205,12684861492),(206,262474420603587144030517084164),(212,402911604467305548626650698080924291088388),(217,4021840617514677665858),(218,126034501659974902866935813),(221,89464237222577361268318233),(222,6937198167393267421107041015103510),(224,871539107576435633693263134737),(225,12616892456),(227,1044936279626678312),(230,8707894648065815584964),(238,14610298719827592028177),(240,477413449627189264),(245,309511608144956658305802051592),(254,2039880),(255,84625951183758698876117000),(258,1117016416672948344),(260,93091900251237576014536729),(268,6241689621),(273,16710942744),(274,11400231966485950660616),(275,12416639016),(278,6937198167393267421107041014636569),(279,12617982822367774367769),(281,1491011),(283,14362280022),(291,1286289),(298,2039991),(301,11437373171306787676191),(304,84628054328772926644600837),(305,65968618583419216146528560072083316754),(312,1117010368754556953),(315,217895582757060687011158106117),(317,12282175635),(323,1286277),(326,287228688692211925017509961747),(329,1548340),(330,12027736547755672788998),(333,14362927238),(341,12349284497),(347,123158792175712),(349,2039848),(350,15053020595190753755202),(352,881506399244266231986032812052),(361,127558718431396),(362,136352931709028),(365,136353469243512),(377,10537345064),(383,1499188),(384,124825059259460919339827231),(388,255046176753645897292802596905),(391,110513267875880),(393,123709823721631),(398,84628054184645643940839441),(400,812120101421584147896101838865),(401,123709823778975),(417,13134545706772720951337),(426,1387177408666705956),(446,881451091183166767883663024196),(451,15839592677),(455,1022570210552941657016003649558),(456,12349317265),(457,12617996333166656430099),(459,2109625641027444592700024500305942),(460,1117015866312695895),(461,136903559659545),(474,1022569605868670920266206339113),(480,762626982664218128420459421716),(482,20771337619650504671431755893536186393),(485,200118431940684),(490,125907840303156),(493,6715339975152680247319),(516,1751936540138848260),(517,3481897),(519,1787965337157812228),(520,84628386433217748785111057),(522,1842008532686258180),(523,3514711),(525,3514653),(526,3547445),(531,3481873),(532,3514641),(534,886468435123296014099766763527),(538,3514649),(539,3547417),(542,3547421),(550,3547433),(553,217710416314414),(554,123155772547205),(568,3547447),(569,12617965721),(577,3481929),(578,3514697),(583,14429905055),(585,3383639),(591,125731864331660682236395552),(592,3514721),(596,3416421),(597,3481957),(599,255046176679795866753950859272),(609,1860050424355766322),(620,3416445),(621,16644669560),(637,711652309847171095),(652,103366958002694580072947734),(663,255046176679795867854066466838),(673,421967749342159459622661963987297761378308),(676,84628386370159656816549910),(678,262470492037476332790507159556),(679,12617752721),(680,9150485859658302169097),(682,12282175638),(683,119687567288493311217205314),(686,1761480),(716,108202698242201285109932073),(717,11437373172956055117849),(720,89464237222577361335427080),(726,1116972980930379896),(755,232759326963731751916120752148),(756,31133418915280303409061913),(757,12618009843414641926169),(758,3383607),(760,12617996333166656643094),(767,1116981226327769118),(768,101715094208552),(769,88517128732696),(770,15101296841),(772,15101296785),(782,12349333657),(784,3416373),(788,3383655),(790,703187724824897537175839735820),(794,11363716799950899028004),(796,1310781),(797,232759326963731764562383650841),(800,17281748995341499459303909360840900616),(805,16710549528),(807,812155162151920871509034844168),(808,51177326549277879107529656045695811590),(810,89464237222577360865640473),(811,14647106643980540108804),(812,12349530135),(815,3800484175735572308009),(816,13208337187768711503919),(820,12617769105),(822,93695662004627204659724310),(827,124825391300854247923982358),(830,1117002664724062233),(836,3456759802610970293228846919682433647319883780),(841,1459210814321369092),(843,13208337187766832390185),(845,10920940888539839766533),(852,1117002665260949529),(853,1761303),(855,16643981389),(856,487301963811353673864000347708434151710724),(858,10330573015638421454853),(862,1302685),(866,124523196739434889154707464),(867,129757943177417),(868,100616455266454),(869,15101141152),(870,13356155047),(875,1876165),(877,1612380482732572742),(883,1843357),(884,2040009),(886,2039961),(897,123709018079389),(902,107598678076772488547999780),(908,84628054391823321830498329),(909,217895582757038166813528195080),(914,2109588500407897883215809248133128),(916,2048763556934763688188181169250326),(920,136904834859108),(924,12349317273),(926,84628054391816724827807751),(928,874017103607254634468232208422),(935,11363649245956488470569),(937,1022569605757963434224976732191),(941,10367493556174091345942),(942,2040037),(943,136899398647832),(945,3800421132487614603289),(955,255042247670882120309248696342),(957,103366958029716727928135687),(958,255046176679795855208004894728),(967,11437445226701668032534),(972,11363757328497979400217),(980,2040023),(981,136354543149176),(982,1310877),(984,11363757332347545362452),(987,16711122968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2733367,get4 s2733367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2733367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xbc01b80230d51 0x178c00185cf0a2a 0xbc00d8592805f 0x1aac08240038006) (w 0x5f43cc8465086a 0x178c050801d0baa 0x173c0a880030aba 0x176a00dc5150a56)) (q (w 0xb6c26d83d3024e 0x742ea848f0b26 0x4e40ee8082805f 0x13403881010186) (w 0x540ce4037823a 0x176c1d18059036e 0x17540be85ab0bbe 0x1cc3864015803a))) (q (q (w 0x10420485db0846 0x46c01b8015008e 0x4b4017853f023a 0x12ac21a841b0252) (w 0x119431484270816 0x90c3cc845f08c6 0x16ac2ef80070bc6 0xda429580a102a2)) (q (w 0x742ea817d07e6 0x14542e7801b0d52 0xd4c0e640158006 0x1b5c1c3800507ae) (w 0xb0200dc01507a2 0x5f41d7871b0802 0x1884254801b0baa 0x14c354810b0862)))) (q (q (q (w 0x14fc0a680030b76 0x173c28a80150d7a 0x103c01682a6805f 0x19540f0845305da) (w 0x120c1aa81bb0b42 0x10c421986210816 0xb61d7817d00a6 0x1284041813d06d9)) (q (w 0xbb42d0844b0852 0x9b41ac8062806f 0x6a40c682a706da 0x119420584830942) (w 0xdc0ee835508c6 0x2740a6805305da 0x3241e283af02fa 0x13d201bc0a30186))) (q (q (w 0x152401b8039848e 0x27400d85d5005a 0x14fc0a6802f0146 0x177c00385e30d7a) (w 0x16ec00a80030b56 0xe28a85cf0d52 0xe00180230029 0x5b43d5820506ed)) (q (w 0x28411287b0800f 0x1340ff40158486 0x5606580148037 0x3a2001c03f0005) (w 0xd4001832708aa 0x1ec074402d8006 0x58405880b301be 0xe01680030d7a))))) (q (q (q (q (w 0xe00180230059 0xa011c34d0009 0x53c08140038f52 0x24a016c4f50aa2) (w 0x114113402f8142 0x10bc1f28676806f 0x188431c87b0807f 0x22a020c1070862)) (q (w 0x17142a8802d007e 0x28400182710b76 0x22c01f8106808b 0x114008822700a6) (w 0x9c42dd85c50142 0x57201fc5150006 0x2b40a885cf0f56 0x17140508243008a))) (q (q (w 0x11628a800304e2 0x114023c6bd0a55 0xd6c0d98402808b 0x124c1d08133037a) (w 0x10c4217864109b2 0x13d42a8802d05da 0x171414582710b56 0x13e0a8834b0b76)) (q (w 0xea42f38365006d 0x13c0ad825902fe 0x1714145827102a2 0xb0c1f885bb0006) (w 0x90c28a80a109b6 0x1eac17b8322806f 0x173c01b8046809f 0x1142c984db009e)))) (q (q (q (w 0x196201bc5db0bc6 0xdc0698593044e 0x11600185c50a2a 0x124c2418557001d) (w 0x10bc219840f0c42 0x42c0bd82e90862 0x90c0a8871b0e4a 0xfc41d480530516)) (q (w 0xbb40a98724801f 0x136c2d6806709ea 0x3c29580ed050e 0xa2c13885df0b56) (w 0x145402980030b8a 0x11a007c5bb0752 0x176c28a800f0142 0x31c06880450bc6))) (q (q (w 0x145401b80d30b26 0x1ac2007c0030b8a 0x10bc1f1817b0c52 0x53c03581eb0e36) (w 0x90c05083a900a6 0x11400384f4808b 0x9c42ef85ab0a56 0x176c14585e30a2a)) (q (w 0x1e2dd80030b8a 0x5fc003802909b5 0x4dc00785cf0bfe 0x145401b80d30b26) (w 0x178a003c0030b8a 0x171419985930176 0x3e28a80470006 0x3c2e785ff0d95)))))) (q (q (q (q (q (w 0xaca007c007026e 0xa6c16d84db04ea 0x1c06e80cf0006 0x654316400f801e) (w 0x106c026870d04c6 0x1c6c13b84ab086a 0x1e64121846308ca 0x5f40a8828d0142)) (q (w 0x178c014c3f30666 0x145400185c50b56 0x1754023800f0bb6 0xc4a007c007003a) (w 0x1c00785cf0f56 0xb1c173854c800f 0x4b41b6811f0236 0x178c121834b0252))) (q (q (w 0x28408180430092 0xccc06685df0b56 0x14fc1ae8515029a 0x3e00185c5000e) (w 0x41413081a50d11 0x16ac0f1825b0c76 0x53419980cd0bbe 0x1c29f835d0a2a)) (q (w 0xde00185c50516 0x40c1b682190545 0x16ec27a855105da 0x164c11383908087) (w 0x17a4007852b006e 0x10f4241849d0086 0x12542498471086e 0x176c145822d0932)))) (q (q (q (w 0x14540a68333019a 0x1714003853f06ba 0x15a007c0030b76 0x28c0da40378bda) (w 0xa4403485430792 0x10b41178393034a 0xc041c7825b0bd6 0x10bc2f684930c52)) (q (w 0x53419980cd0862 0x127a021c1e306ba 0xf2402a803305d6 0x4c4216831f0692) (w 0xd742498629071e 0x41404e86b50212 0x53406683330086 0xd240e080548067))) (q (q (w 0x4241ae81310ef6 0x53419980cd0d6a 0x166c1268542808b 0x11424c847104b6) (w 0x1ad404e8033093a 0x17542f18043020a 0x177c2d581e3003a 0x14540a68333019a)) (q (w 0x3c14e80070a7e 0xce00185c50bb6 0xd2c201818506d9 0x94a021c3f10486) (w 0x10c29580458492 0x10c421b84d9094a 0xd7428a814d0666 0x89c2e280cf0a7e))))) (q (q (q (q (w 0x3c01985930bc6 0x71a021c003000e 0x40c129803d0396 0xccc066852b0142) (w 0x171429f8515029a 0xc0038227019e 0x164c1138045001e 0x1c62019c0430066)) (q (w 0xccc06687290eb6 0xf24328404386ba 0xd0c386877b0be2 0x10bc31084a90926) (w 0x1160be83f30862 0x178c022831d0071 0x5f414680430a56 0x176c00e85d507e6))) (q (q (w 0x14540a68333019a 0x1714003853f06ba 0xcc007829d0006 0xbe121802e801f) (w 0x10cc04c84830c9d 0xb942a881090082 0xa2c1a7870302ca 0xbc29581670b76)) (q (w 0x14fc00185c5019a 0x173c28a85e3000e 0xd3c3044033801e 0x1714066802f0a56) (w 0x52c27a85e30006 0x1c29f85150066 0x852019c00f0b9e 0x18a428c83e10db6)))) (q (q (q (w 0x284016842f0926 0x89c01080110a56 0x176c14580330b26 0x1714003853f019a) (w 0x3c2e785150006 0x1d8c2ed40118b76 0x145400185c50b26 0x14aa008c0110b76)) (q (w 0x442ed803f0dce 0x1c29f80cd0bc6 0x173c28a80030b8a 0x3c42954011801e) (w 0x14fc066802f0043 0x145400185c5000e 0x4400785cf0bc6 0x136c16c82b2805b))) (q (q (w 0x33c06e86c70536 0x173c00882fd0006 0xb60168593001e 0x7431082090ba9) (w 0xc2e287190862 0x178c003853f0a2a 0x173c010802d0022 0xae2008c011001e)) (q (w 0x5401e80ef0d9a 0x73c01d81470b26 0x178c003853f03a6 0xbf436380f10a56) (w 0x19f4067800f0b9e 0x145400185c50022 0x13d40b686ca802b 0x1e6423284350036))))))) (q (q (q (q (q (q (w 0x14ac050801502fa 0x19f400e80f10baa 0x3c2e785e30022 0x1714003853f019a) (w 0x36a003c5150006 0x55c08a8117016a 0x78c0d08396801f 0x5630e80068023)) (q (w 0xdb417682ab09e9 0x176c0de8493093a 0xd8c2e283990b76 0xd74003834b0292) (w 0xc2e280150a7e 0x6c179852a8037 0xc3c003401b800e 0x178c00386010036))) (q (q (w 0x78c3bb85da8037 0x16ec00382290b26 0xd8c00185c50732 0xc8427a4015802a) (w 0x12542c9848302d2 0xa2c1d481bd0022 0x17141cc85bb000e 0xd742ed83630006)) (q (w 0xc2e280150a7e 0x563a782d48023 0x164c3c7846b0c42 0x176c00880070452) (w 0xb6003861d0043 0xc2e2835d0a7e 0x1d4c22f8014805f 0x176c00ac0030b8a)))) (q (q (q (w 0xce00382290b26 0xd8c01cc10d000d 0x14fc2ed80150b26 0x1ce4008802f005a) (w 0xb429f8033000e 0xe200ac011005e 0x176c18485930e72 0x742ea80030b8a)) (q (w 0x4400a8021000e 0x1872008c3630036 0x1d0200ac0070c02 0xbb40e3836d073a) (w 0x66427a81cb0696 0x11cc29581450012 0x5fc13d86c902d2 0x30400385db05e6))) (q (q (w 0x171406b859306ba 0x178c00a853f0006 0xc2e285bb0732 0x1c300801106c6) (w 0x3e00780068013 0x35c2c9827b0025 0x33c0e3800f0a7e 0x1714300800900da)) (q (w 0x4406080070006 0xea41da86c48013 0x3e17680510516 0x55c1a587ad0a55) (w 0x4ac16682bc8027 0xa8434d8017082a 0x10f424283c10c6a 0x12dc25a844d083a))))) (q (q (q (q (w 0x4641d481a10d2e 0xd941b381410bb6 0x16ac1ab835b0636 0x35406080fd0bbe) (w 0x14fc1f8815701b2 0x1c114859301ae 0x100a00ac0030b8a 0x102425c86af0796)) (q (w 0x111422f83c10d36 0x6841da865f09ae 0x4c00a85db0752 0xd8c2d585bb0732) (w 0x14fc06c80d50012 0x44114859301ae 0xfc400380030b8a 0xc642cc40138bc6))) (q (q (w 0xe8c22f86290986 0xfc40f1874f06f2 0x178c00985db05aa 0xc2e282290b26) (w 0x260048011000e 0x1c06b861d0a7d 0x164a009c0030b8a 0x30400380130aaa)) (q (w 0x14fa004c0090022 0x14aa008c35d0d7a 0x1c2f1824300ca 0x1a004c009047e) (w 0x1e00485cf006a 0x2611180d30b1d 0x4e28880bb0bb9 0x143a00ac6ed0a25)))) (q (q (q (w 0xaec00340178dda 0x1c001839a8037 0x1ddc37684fa803b 0xccc048402183c6) (w 0xbe1ed800a805b 0x12019c1450015 0x5e439885d305a6 0xac33683550e9e)) (q (w 0x10bc31085ed006e 0x242ec801b0862 0x1c2c781e3003a 0x53435e853c8057) (w 0x4c294802b0a92 0x1c2c78009004a 0x7419b801b01fa 0xa435e851e8027))) (q (q (w 0x14d401282330b1a 0x7400d87630bd2 0x4e00980070eba 0x78c04586e70a51) (w 0xcdc2c780090b96 0x74009802500a6 0x1df2004c01b000e 0x1d74019858d005e)) (q (w 0x4c00487630b16 0x6c029801d000e 0x1c12a800703fa 0x1d7425780168013) (w 0x2242ab86570096 0x68400a8003046e 0x1416180090446 0x5e409d4013800e)))))) (q (q (q (q (q (w 0x8fc32f8635002e 0xed4270845f0cd2 0x1edc1f88013001e 0x78c0108777000a) (w 0xc11b80070446 0x24003875f0012 0x3e00d80070dda 0x3e00781fd000d)) (q (w 0x8dc111800d0041 0x6400380030012 0x192c00d80030012 0x7f40038009001e) (w 0x180c005400d800e 0x14bc3ae850e8017 0x78c0d0800b01ae 0xaec19780190c96))) (q (q (w 0x34001823703fa 0x1bb400480070446 0x1812001c001000e 0xc03040078046) (w 0x2400085148013 0x1436b83d48017 0xc05e40058006 0x3e0018292801b)) (q (w 0x7a009c00305fd 0xc0cd40158006 0xe00181c2802f 0x662e287630b75) (w 0xa004c0090a29 0x19840184003801e 0x6e00181a10426 0x19a2005c1fd0015)))) (q (q (q (w 0x1400a400f801e 0x153c27a40158006 0x5e00180170822 0x10bc00ec7530bb5) (w 0x1af4008853f002e 0xdf2008c0030dd2 0x1a4c17082ef0746 0xc7c1b683e1052a)) (q (w 0x12a420b84a10222 0xd74013846b08de 0x124400580d30bbe 0x1400185d507de) (w 0x5c007853e802f 0x11f423f84070696 0x27c131841509be 0x1ad408284f50136))) (q (q (w 0x54406984110e7a 0x2c37480110a56 0xd7400e400f8006 0xde400d40118006) (w 0x18a400885db0746 0x34c007842f0bda 0x177c00580150466 0x1400186e90baa)) (q (w 0x5401686e90b26 0x415b80010016 0x7f42dd40058026 0x1c002800b8002) (w 0x3400440058016 0x642ed40078002 0xc00a83150b26 0xe000829d001a))))) (q (w 0x4001800d0b9d 0x60098005000e 0x802300b9 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h59 h64 h81 h95 h96 h106 h108 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u125 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u123 123) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3262 u95 95) u111 111) u123 123) 127) u128 128)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u86 := (R (R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93) u117 117)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have good : Claims4 f s2733367 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1338 u89 89) u122 122),(R u64 Z3173 64),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R Z352 u69 69) u87 87) u103 103),(R u106 Z1758 106),Z3652,(R (R (R Z352 u69 69) u87 87) u103 103)⟩,⟨(R Z586 u28 28),(R u120 Z2056 120),Z3923,(R Z586 u28 28)⟩,⟨Z903,Z2565,(R Z4048 u126 126),Z903⟩⟩,⟨⟨(R u65 Z70 65),Z1422,Z3351,(R u65 Z70 65)⟩,⟨Z471,Z1839,Z3762,Z471⟩,⟨(R Z642 u5 5),(R Z2194 u59 59),Z3948,(R Z642 u5 5)⟩,⟨Z945,Z2650,Z4087,Z945⟩⟩,⟨⟨Z149,Z1507,Z3495,Z149⟩,⟨Z512,(R (R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109) u117 117),Z3830,Z512⟩,⟨(R (R Z773 u95 95) u111 111),Z2243,(R Z3979 u126 126),(R (R Z773 u95 95) u111 111)⟩,⟨(R Z1037 u88 88),(R u120 Z2692 120),Z4125,(R Z1037 u88 88)⟩⟩,⟨⟨Z180,(R u37 (R u1 Z1672 1) 37),Z3564,Z180⟩,⟨Z543,(R u37 Z1959 37),Z3895,Z543⟩,⟨(R u96 Z815 96),Z2400,Z4022,(R u96 Z815 96)⟩,⟨(R (R (R Z1206 u22 22) u32 32) u56 56),(R u57 Z2926 57),(R Z4158 u126 126),(R (R (R Z1206 u22 22) u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1352,Z3317,(R u65 Z27 65)⟩,⟨(R Z404 u88 88),Z1771,Z3665,(R Z404 u88 88)⟩,⟨(R Z590 u28 28),(R u57 Z2080 57),Z3928,(R Z590 u28 28)⟩,⟨(R u86 Z921 86),(R (R Z2591 u113 113) u122 122),Z4055,(R u86 Z921 86)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1426 96),Z3397,(R u1 Z102 1)⟩,⟨(R u106 Z489 106),Z1844,Z3776,(R u106 Z489 106)⟩,⟨Z694,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3954 u115 115),Z694⟩,⟨Z962,Z2657,Z4093,Z962⟩⟩,⟨⟨Z156,(R u96 (R u86 Z1540 86) 96),Z3512,Z156⟩,⟨Z517,(R u37 Z1910 37),Z3858,Z517⟩,⟨Z781,Z2343,Z3990,Z781⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u22 22),Z2770,Z4133,(R (R u21 (R Z1059 u5 5) 21) u22 22)⟩⟩,⟨⟨Z184,(R u101 (R u65 Z1698 65) 101),Z3572,Z184⟩,⟨Z547,Z2022,Z3901,Z547⟩,⟨(R u96 Z820 96),(R u64 Z2452 64),Z4028,(R u96 Z820 96)⟩,⟨(R u57 Z1248 57),(R u57 Z2947 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1365 u28 28) u59 59),Z3322,(R u1 Z38 1)⟩,⟨(R u1 Z417 1),Z1782,Z3691,(R u1 Z417 1)⟩,⟨(R Z614 u108 108),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z3933 u115 115),(R Z614 u108 108)⟩,⟨Z925,Z2610,Z4059,Z925⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1433 96),Z3433,(R u65 Z117 65)⟩,⟨(R u106 Z498 106),Z1854,Z3786,(R u106 Z498 106)⟩,⟨Z716,Z2229,Z3963,Z716⟩,⟨Z989,Z2667,(R Z4100 u126 126),Z989⟩⟩,⟨⟨Z160,(R u96 (R (R Z1653 u88 88) u95 95) 96),Z3519,Z160⟩,⟨Z521,(R u37 Z1915 37),Z3864,Z521⟩,⟨Z790,Z2370,Z4001,Z790⟩,⟨(R u86 (R u85 Z1110 85) 86),(R u120 (R u86 Z2792 86) 120),(R Z4139 u126 126),(R u86 (R u85 Z1110 85) 86)⟩⟩,⟨⟨Z258,(R Z1734 u42 42),Z3579,Z258⟩,⟨Z554,(R Z2035 u56 56),Z3909,Z554⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2484 u108 108) u111 111) u128 128),Z4036,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1305,(R u57 Z2953 57),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1391 u89 89) u123 123),Z3330,(R u1 Z44 1)⟩,⟨Z459,(R (R Z1814 u103 103) u115 115),Z3724,Z459⟩,⟨Z618,Z2185,Z3941,Z618⟩,⟨Z936,(R (R Z2619 u55 55) u59 59),Z4080,Z936⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1439 96),Z3447,(R u65 Z129 65)⟩,⟨(R u106 Z503 106),(R Z1869 u108 108),Z3810,(R u106 Z503 106)⟩,⟨Z735,Z2233,Z3971,Z735⟩,⟨(R Z1014 u28 28),Z2687,(R Z4107 u115 115),(R Z1014 u28 28)⟩⟩,⟨⟨Z175,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z3525,Z175⟩,⟨Z532,(R u101 Z1937 101),Z3874,Z532⟩,⟨Z810,Z2386,Z4017,Z810⟩,⟨(R u21 Z1131 21),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z4148 u115 115),(R u21 Z1131 21)⟩⟩,⟨⟨Z288,(R u106 Z1753 106),Z3632,Z288⟩,⟨Z558,Z2052,Z3918,Z558⟩,⟨Z883,(R u57 Z2490 57),Z4041,Z883⟩,⟨(R Z1312 u28 28),(R (R Z3076 u28 28) u59 59),(R Z1312 u28 28),(R Z1312 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1339 u89 89) u122 122),(R Z3183 u61 61),(R u65 Z19 65)⟩,⟨Z378,Z1761,Z3656,Z378⟩,⟨Z587,(R u120 Z2057 120),Z3924,Z587⟩,⟨(R Z904 u22 22),Z2567,Z4051,(R Z904 u22 22)⟩⟩,⟨⟨(R u65 Z71 65),Z1423,Z3372,(R u65 Z71 65)⟩,⟨Z473,Z1840,Z3763,Z473⟩,⟨Z645,(R Z2195 u59 59),Z3949,Z645⟩,⟨Z946,Z2651,Z4088,Z946⟩⟩,⟨⟨Z150,Z1519,Z3500,Z150⟩,⟨Z513,Z1905,Z3833,Z513⟩,⟨(R (R Z776 u95 95) u111 111),(R u37 Z2291 37),Z3981,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1038 u88 88),(R Z2697 u115 115),(R Z4126 u115 115),(R Z1038 u88 88)⟩⟩,⟨⟨Z181,(R u37 (R u1 Z1677 1) 37),Z3568,Z181⟩,⟨Z544,(R u37 Z1960 37),Z3896,Z544⟩,⟨(R u96 Z817 96),Z2435,Z4024,(R u96 Z817 96)⟩,⟨(R u57 Z1239 57),(R u57 Z2927 57),(R Z4165 u126 126),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1358,Z3318,(R u65 Z32 65)⟩,⟨(R Z405 u88 88),Z1773,Z3668,(R Z405 u88 88)⟩,⟨(R Z591 u28 28),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3930,(R Z591 u28 28)⟩,⟨(R u86 Z922 86),(R (R Z2592 u113 113) u122 122),Z4056,(R u86 Z922 86)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1427 96),Z3401,(R u1 Z103 1)⟩,⟨Z491,Z1847,Z3780,Z491⟩,⟨Z695,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3958,Z695⟩,⟨Z970,Z2661,Z4097,Z970⟩⟩,⟨⟨Z157,Z1565,Z3514,Z157⟩,⟨Z518,(R u37 Z1911 37),Z3859,Z518⟩,⟨Z782,Z2345,Z3993,Z782⟩,⟨(R u86 (R u85 Z1107 85) 86),(R (R Z2776 u22 22) u56 56),(R Z4134 u115 115),(R u86 (R u85 Z1107 85) 86)⟩⟩,⟨⟨Z186,Z1712,Z3574,Z186⟩,⟨Z548,Z2026,Z3902,Z548⟩,⟨(R u96 Z822 96),(R u64 Z2455 64),Z4031,(R u96 Z822 96)⟩,⟨(R u57 Z1251 57),(R u57 Z2948 57),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1366 u28 28) u59 59),Z3325,(R u1 Z39 1)⟩,⟨Z429,Z1785,Z3716,Z429⟩,⟨(R Z615 u108 108),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3934,(R Z615 u108 108)⟩,⟨(R u86 Z927 86),(R (R Z2615 u55 55) u59 59),Z4062,(R u86 Z927 86)⟩⟩,⟨⟨(R u65 Z118 65),Z1436,Z3436,(R u65 Z118 65)⟩,⟨Z499,(R Z1865 u108 108),Z3789,Z499⟩,⟨Z718,Z2230,Z3964,Z718⟩,⟨Z995,(R u120 Z2684 120),Z4104,Z995⟩⟩,⟨⟨Z161,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z3521,Z161⟩,⟨Z522,(R u101 Z1932 101),Z3866,Z522⟩,⟨Z795,(R u106 Z2373 106),(R Z4003 u115 115),Z795⟩,⟨(R u86 (R u85 Z1111 85) 86),(R u120 (R u86 Z2795 86) 120),(R Z4141 u115 115),(R u86 (R u85 Z1111 85) 86)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R Z1737 u42 42),Z3608,(R (R Z270 u5 5) u22 22)⟩,⟨Z555,Z2048,(R Z3911 u115 115),Z555⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2485 u111 111) u128 128),Z4037,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1309 u28 28),(R u57 Z2955 57),(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1392 u95 95) u123 123),Z3337,Z61⟩,⟨Z460,(R (R Z1817 u103 103) u115 115),Z3756,Z460⟩,⟨Z619,Z2188,Z3943,Z619⟩,⟨Z941,(R (R Z2620 u55 55) u59 59),Z4084,Z941⟩⟩,⟨⟨(R u65 Z130 65),Z1444,Z3456,(R u65 Z130 65)⟩,⟨(R u106 Z504 106),(R Z1870 u108 108),Z3816,(R u106 Z504 106)⟩,⟨Z740,Z2240,Z3972,Z740⟩,⟨(R Z1015 u28 28),Z2689,Z4111,(R Z1015 u28 28)⟩⟩,⟨⟨Z176,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z3545,Z176⟩,⟨Z539,(R u101 Z1938 101),Z3875,Z539⟩,⟨(R u96 Z811 96),Z2387,Z4018,(R u96 Z811 96)⟩,⟨(R u21 Z1140 21),(R u57 Z2916 57),(R Z4151 u115 115),(R u21 Z1140 21)⟩⟩,⟨⟨(R u86 Z290 86),Z1754,Z3635,(R u86 Z290 86)⟩,⟨Z560,(R u120 Z2053 120),Z3919,Z560⟩,⟨Z897,Z2541,Z4042,Z897⟩,⟨(R Z1314 u28 28),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),(R Z1314 u28 28),(R Z1314 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1340 u122 122),(R u64 Z3276 64),(R u65 Z23 65)⟩,⟨(R Z402 u88 88),Z1765,Z3658,(R Z402 u88 88)⟩,⟨(R Z588 u28 28),(R Z2059 u103 103),Z3926,(R Z588 u28 28)⟩,⟨(R Z906 u22 22),Z2583,Z4052,(R Z906 u22 22)⟩⟩,⟨⟨Z87,Z1424,Z3375,Z87⟩,⟨Z476,Z1842,Z3764,Z476⟩,⟨(R (R (R Z669 u69 69) u93 93) u109 109),(R (R (R (R Z2217 u105 105) u108 108) u111 111) u123 123),Z3951,(R (R (R Z669 u69 69) u93 93) u109 109)⟩,⟨Z954,Z2655,(R Z4089 u115 115),Z954⟩⟩,⟨⟨Z154,(R u96 (R u86 Z1537 86) 96),Z3508,Z154⟩,⟨Z515,(R u37 Z1906 37),Z3835,Z515⟩,⟨Z777,Z2329,Z3983,Z777⟩,⟨(R Z1040 u88 88),(R u37 (R u21 Z2710 21) 37),Z4130,(R Z1040 u88 88)⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1678 1) 37),Z3569,Z182⟩,⟨Z545,Z2011,Z3898,Z545⟩,⟨Z818,(R u64 Z2443 64),Z4025,Z818⟩,⟨(R u57 Z1242 57),(R u57 Z2928 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1363 u28 28) u59 59),Z3319,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z406,Z1774,Z3670,Z406⟩,⟨Z592,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3931,Z592⟩,⟨Z923,(R Z2593 u122 122),Z4057,Z923⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1431 96),Z3412,(R u1 Z104 1)⟩,⟨(R u106 Z492 106),Z1848,Z3783,(R u106 Z492 106)⟩,⟨Z697,(R (R (R Z2222 u105 105) u111 111) u123 123),(R Z3959 u126 126),Z697⟩,⟨(R (R (R Z985 u81 81) u87 87) u115 115),Z2662,Z4098,(R (R (R Z985 u81 81) u87 87) u115 115)⟩⟩,⟨⟨Z158,Z1570,Z3515,Z158⟩,⟨Z519,(R u37 Z1912 37),Z3862,Z519⟩,⟨Z784,(R u106 Z2366 106),Z3997,Z784⟩,⟨(R u86 (R u85 Z1108 85) 86),(R (R Z2777 u22 22) u56 56),Z4135,(R u86 (R u85 Z1108 85) 86)⟩⟩,⟨⟨Z187,Z1724,Z3577,Z187⟩,⟨Z550,Z2029,Z3905,Z550⟩,⟨(R u96 Z823 96),Z2457,(R Z4032 u126 126),(R u96 Z823 96)⟩,⟨(R u57 Z1254 57),(R u57 Z2950 57),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1389 u89 89) u95 95) u123 123),Z3327,(R u1 Z42 1)⟩,⟨(R u65 Z434 65),Z1788,Z3721,(R u65 Z434 65)⟩,⟨(R Z616 u108 108),Z2170,Z3937,(R Z616 u108 108)⟩,⟨Z929,(R (R Z2616 u55 55) u59 59),(R Z4063 u126 126),Z929⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1437 96),Z3437,(R u65 Z127 65)⟩,⟨(R u106 Z500 106),(R Z1866 u108 108),Z3791,(R u106 Z500 106)⟩,⟨Z723,Z2231,Z3965,Z723⟩,⟨(R Z1011 u28 28),(R u120 Z2685 120),Z4105,(R Z1011 u28 28)⟩⟩,⟨⟨Z164,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z3522,Z164⟩,⟨Z528,(R u101 Z1933 101),Z3868,Z528⟩,⟨(R u96 Z806 96),(R (R Z2379 u109 109) u126 126),Z4011,(R u96 Z806 96)⟩,⟨(R (R u86 Z1128 86) u88 88),(R u86 Z2798 86),Z4145,(R (R u86 Z1128 86) u88 88)⟩⟩,⟨⟨Z284,(R u106 Z1749 106),Z3610,Z284⟩,⟨Z556,(R u120 Z2049 120),Z3915,Z556⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z2486 u108 108) u111 111) u128 128),Z4038,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1310 u28 28),Z3052,(R Z1310 u28 28),(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1393 u89 89) u95 95) u123 123),Z3339,(R u65 Z63 65)⟩,⟨Z462,Z1818,Z3758,Z462⟩,⟨Z621,(R Z2191 u59 59),Z3944,Z621⟩,⟨Z943,Z2647,Z4085,Z943⟩⟩,⟨⟨Z141,(R u21 Z1449 21),Z3458,Z141⟩,⟨(R u106 Z505 106),(R u37 (R Z1888 u5 5) 37),Z3817,(R u106 Z505 106)⟩,⟨Z742,Z2241,(R Z3974 u115 115),Z742⟩,⟨Z1029,(R u120 Z2690 120),(R Z4112 u126 126),Z1029⟩⟩,⟨⟨Z177,Z1659,Z3546,Z177⟩,⟨Z541,(R u101 Z1939 101),Z3881,Z541⟩,⟨Z812,Z2389,Z4020,Z812⟩,⟨Z1188,(R u57 Z2917 57),(R (R Z4152 u115 115) u126 126),Z1188⟩⟩,⟨⟨(R u86 Z293 86),(R u106 Z1755 106),Z3641,(R u86 Z293 86)⟩,⟨Z565,(R u120 Z2054 120),Z3920,Z565⟩,⟨Z898,Z2562,(R Z4043 u115 115),Z898⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R u64 (R (R (R Z3286 u32 32) u56 56) u63 63) 64),(R u65 Z25 65)⟩,⟨(R Z403 u88 88),Z1770,Z3661,(R Z403 u88 88)⟩,⟨(R Z589 u28 28),(R u57 Z2076 57),Z3927,(R Z589 u28 28)⟩,⟨(R u86 Z920 86),(R (R Z2588 u113 113) u122 122),Z4053,(R u86 Z920 86)⟩⟩,⟨⟨Z88,(R u96 Z1425 96),Z3395,Z88⟩,⟨(R Z481 u42 42),Z1843,Z3775,(R Z481 u42 42)⟩,⟨(R (R (R Z670 u69 69) u93 93) u109 109),(R (R (R (R Z2219 u105 105) u108 108) u111 111) u123 123),Z3952,(R (R (R Z670 u69 69) u93 93) u109 109)⟩,⟨Z956,Z2656,(R Z4090 u115 115),Z956⟩⟩,⟨⟨Z155,(R u96 Z1538 96),Z3509,Z155⟩,⟨Z516,(R u37 Z1909 37),Z3854,Z516⟩,⟨Z778,Z2332,Z3985,Z778⟩,⟨(R Z1041 u88 88),Z2753,(R Z4131 u126 126),(R Z1041 u88 88)⟩⟩,⟨⟨Z183,(R u101 (R u65 Z1692 65) 101),Z3570,Z183⟩,⟨Z546,Z2016,Z3900,Z546⟩,⟨(R u96 Z819 96),(R u64 Z2445 64),(R Z4027 u115 115),(R u96 Z819 96)⟩,⟨(R u57 Z1245 57),(R (R (R u57 Z2929 57) u59 59) u61 61),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1364 u28 28) u59 59),Z3321,(R u1 Z37 1)⟩,⟨(R u1 Z408 1),Z1775,Z3689,(R u1 Z408 1)⟩,⟨(R Z613 u108 108),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3932,(R Z613 u108 108)⟩,⟨Z924,Z2604,(R Z4058 u115 115),Z924⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1432 96),Z3432,(R u65 Z116 65)⟩,⟨(R u106 Z495 106),Z1851,Z3784,(R u106 Z495 106)⟩,⟨Z710,Z2228,Z3961,Z710⟩,⟨(R (R (R Z988 u81 81) u87 87) u115 115),Z2663,(R Z4099 u126 126),(R (R (R Z988 u81 81) u87 87) u115 115)⟩⟩,⟨⟨Z159,(R (R Z1577 u32 32) u63 63),Z3517,Z159⟩,⟨Z520,(R u37 Z1913 37),Z3863,Z520⟩,⟨Z788,(R u106 Z2368 106),Z3999,Z788⟩,⟨(R u86 (R u85 Z1109 85) 86),(R u120 Z2791 120),Z4138,(R u86 (R u85 Z1109 85) 86)⟩⟩,⟨⟨Z188,Z1728,Z3578,Z188⟩,⟨Z551,(R Z2034 u56 56),Z3908,Z551⟩,⟨Z825,(R (R (R Z2482 u108 108) u111 111) u128 128),Z4034,Z825⟩,⟨Z1288,(R u57 Z2951 57),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1390 u89 89) u95 95) u123 123),Z3328,(R u1 Z43 1)⟩,⟨(R (R Z455 u89 89) u105 105),Z1800,Z3722,(R (R Z455 u89 89) u105 105)⟩,⟨(R Z617 u108 108),Z2179,(R Z3938 u126 126),(R Z617 u108 108)⟩,⟨(R Z933 u81 81),(R Z2618 u59 59),Z4079,(R Z933 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1438 96),Z3439,(R u65 Z128 65)⟩,⟨(R u106 Z501 106),(R Z1868 u108 108),Z3792,(R u106 Z501 106)⟩,⟨Z724,Z2232,Z3968,Z724⟩,⟨(R Z1013 u28 28),(R u120 Z2686 120),Z4106,(R Z1013 u28 28)⟩⟩,⟨⟨Z174,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z3524,Z174⟩,⟨Z531,(R u101 Z1936 101),Z3873,Z531⟩,⟨(R u96 Z809 96),Z2383,(R Z4013 u126 126),(R u96 Z809 96)⟩,⟨(R u21 Z1130 21),(R u120 (R u119 Z2891 119) 120),(R Z4146 u126 126),(R u21 Z1130 21)⟩⟩,⟨⟨(R u86 Z287 86),(R u106 Z1752 106),Z3620,(R u86 Z287 86)⟩,⟨Z557,(R u120 Z2051 120),(R Z3916 u126 126),Z557⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2487 u108 108) u128 128),Z4040,(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1311 u28 28),(R u64 Z3069 64),(R Z1311 u28 28),(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1421 96),Z3341,(R u65 Z68 65)⟩,⟨Z470,Z1822,Z3759,Z470⟩,⟨Z622,(R Z2193 u59 59),Z3945,Z622⟩,⟨Z944,Z2649,Z4086,Z944⟩⟩,⟨⟨Z148,Z1500,Z3491,Z148⟩,⟨Z506,(R u101 Z1890 101),Z3823,Z506⟩,⟨Z744,Z2242,Z3978,Z744⟩,⟨(R Z1036 u88 88),(R u120 Z2691 120),Z4124,(R Z1036 u88 88)⟩⟩,⟨⟨Z179,(R u37 (R u1 Z1666 1) 37),Z3563,Z179⟩,⟨Z542,Z1957,Z3891,Z542⟩,⟨(R u96 Z813 96),Z2395,Z4021,(R u96 Z813 96)⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R u57 Z2918 57),Z4156,(R (R (R Z1204 u22 22) u32 32) u56 56)⟩⟩,⟨⟨Z331,(R u106 Z1756 106),Z3651,Z331⟩,⟨Z566,Z2055,Z3922,Z566⟩,⟨Z899,Z2563,Z4047,Z899⟩,⟨(R (R Z1337 u89 89) u122 122),(R u64 Z3172 64),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
