import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 1433647) (lf 132505178595473) (lf 69826572574767)) (node (node (lf 9731956871) (lf 17047249022) (lf 9731956871) (lf 9731956871)) (lf 34088551759894) (lf 6376104027) (lf 16980549813)) (node (lf 14429905047) (lf 140200686117051) (lf 123710025195735) (lf 9408965512754617893054)) (node (lf 811043) (lf 57179973910536) (lf 468430992672604198) (lf 3277119))) (node (node (node (lf 4630585349) (lf 15436415078) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 102157552558725185994768402) (lf 140203773255855)) (node (node (lf 7674638256168252850316) (lf 139653010145376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228358203) (lf 51133398294557) (lf 8389615707)) (node (lf 14698373275) (lf 17248559293) (lf 9371954918371161194702) (lf 3162371)) (node (lf 125905692565637) (lf 7315497029) (lf 66528037642341) (lf 3178845))) (node (node (node (lf 2617434119) (lf 12886392886) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 50583239688212) (lf 9445818464107210014896)) (node (node (lf 46732801122309) (lf 17047576702) (lf 46732801122309) (lf 46732801122309)) (lf 33538661785629) (lf 139103322218715) (lf 68727664902236)) (node (lf 8117414157133615939732) (lf 6778560517) (lf 8302034753247350751392) (lf 3227927)) (node (lf 97318121824421) (lf 6375989319) (lf 1007723) (lf 3211631))) (node (node (node (lf 92918464454791) (lf 15302393956) (lf 92918464454791) (lf 92918464454791)) (lf 1482805) (lf 51682885550102) (lf 2007219)) (node (lf 1237015) (lf 139101174472877) (lf 9298167940976811344028) (lf 69827243663455)) (node (lf 15100813469) (lf 6912794631) (lf 468429893160960036) (lf 3309863)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 139104396091621) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 16107462768) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 132506252353681) (lf 110620845065368920025317422)) (node (node (lf 113811198713999) (lf 131955623329876) (lf 113811198713999) (lf 113811198713999)) (lf 1499317) (lf 8255168603) (lf 16712130791)) (node (lf 1220745) (lf 140200686117039) (lf 140202833862871) (lf 141304359002305)) (node (lf 1859747) (lf 12175328519692063703106) (lf 9076870068535266394278) (lf 3227975))) (node (node (node (lf 9463472261) (lf 16644374648) (lf 9463472261) (lf 9463472261)) (lf 62125695688721) (lf 14698602707) (lf 62129856946257)) (node (node (lf 5570207763) (lf 131956697071716) (lf 5570207763) (lf 5570207763)) (lf 4228341787) (lf 53332555767837) (lf 114248139091603012690067514)) (node (lf 33537319477275) (lf 581699) (lf 53332689952801) (lf 3252619)) (node (lf 56628540203047) (lf 14832771277) (lf 132506789404901) (lf 3211615))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 132504104607889) (lf 8117540287063797563540) (lf 9445818463007429755056)) (node (node (lf 14295408787) (lf 139654889193596) (lf 14295408787) (lf 14295408787)) (lf 11658617006051033448476) (lf 139103053766813) (lf 68726725247036)) (node (lf 999887088542466190) (lf 125908377247941) (lf 9445746396616225063072) (lf 3293467)) (node (lf 15637749897) (lf 7449731087) (lf 1941613) (lf 3252619))) (node (node (node (lf 11342585993) (lf 16107700336) (lf 11342585993) (lf 11342585993)) (lf 32988906012708) (lf 9076770979996205891734) (lf 2023603)) (node (lf 1252047976952643590) (lf 139100905971869) (lf 1826911) (lf 69827176546398)) (node (lf 12953329809) (lf 127008023109831) (lf 9003074085041039229124) (lf 3244331)) (node (lf 7315365933) (lf 62128917192783) (lf 139104396091565) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 12215189558) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 1080987069898670224) (lf 132507192058063)) (node (node (lf 927837190414786694) (lf 126458199326806) (lf 927837190414786694) (lf 927837190414786694)) (lf 2039991) (lf 14698569883) (lf 17114783927)) (node (lf 972865490509791368) (lf 17114325179) (lf 17114603743) (lf 141304224751857)) (node (lf 55528894275589) (lf 1794255) (lf 9076870067985174806694) (lf 3195211))) (node (node (node (lf 11074183301) (lf 12886376500) (lf 11074183301) (lf 11074183301)) (lf 132503030849705) (lf 1744981) (lf 508966138500743216)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845873339) (lf 68725718556749) (lf 17114816731)) (node (lf 51129505521685) (lf 1630403) (lf 53332622835744) (lf 3350935)) (node (lf 127005338443943) (lf 13758931085) (lf 132506789404841) (lf 3195235))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 9003002018649834291348) (lf 811091)) (node (lf 10537312389) (lf 139101174472891) (lf 139103322218701) (lf 139104127525053)) (node (lf 999903581216882830) (lf 954875284410613892) (lf 15504023779) (lf 3326241)) (node (lf 1433773) (lf 16040730831) (lf 68727060930637) (lf 3342715))) (node (node (node (lf 95118293082253) (lf 14228676692) (lf 95118293082253) (lf 95118293082253)) (lf 103915996995749) (lf 14564384981) (lf 1859795)) (node (lf 1761431) (lf 9298023808194401697948) (lf 69825498701911) (lf 141304358887647)) (node (lf 12953329821) (lf 963883583311200390) (lf 9003074083391570215076) (lf 3211569)) (node (lf 15906250925) (lf 62127843418129) (lf 130307497500845) (lf 1376291)))) (node (node (node (node (lf 873787397950718084) (lf 14228455508) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 6107603027) (lf 132507191861423)) (node (node (lf 2951695242168969052172) (lf 15772418144) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1581225) (lf 53332555817045) (lf 2039929)) (node (lf 10537361555) (lf 17114325167) (lf 140202699579599) (lf 141304224555201)) (node (lf 125905692598437) (lf 5436448837) (lf 7047274597) (lf 3342667))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 97318390276241) (lf 51132995510293) (lf 132507192074417)) (node (node (lf 46732801122323) (lf 16108052592) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 105180088500219139439820828) (lf 68727732019293)) (node (lf 121508719730843) (lf 6778626117) (lf 141302345490593) (lf 3244303)) (node (lf 127005338427527) (lf 1695823) (lf 1117024664621449384) (lf 3178861))) (node (node (node (lf 1140924423) (lf 1597632) (lf 1140924423) (lf 1140924423)) (lf 3691405331) (lf 52232641372183) (lf 2023669)) (node (lf 99516339626117) (lf 106115557138605) (lf 121510330736797) (lf 9445872513899808129212)) (node (lf 158336117121052) (lf 6912860231) (lf 59930430971941) (lf 3309861)) (node (lf 1532079) (lf 13893165199) (lf 110016824881924623630630988) (lf 12886081552))) (node (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 34638307581975) (lf 15101272277) (lf 16712114405)) (node (lf 14429642899) (lf 69823216672815) (lf 105785658228184424664186958) (lf 9445881521099734106302)) (node (lf 15100813457) (lf 57179973926980) (lf 56631493189671) (lf 3309885)) (node (lf 12684992653) (lf 62128917192721) (lf 69826572574823) (lf 1572899))))) (node (node (node (node (node (lf 155655) (lf 15302156388) (lf 155655) (lf 155655)) (lf 3288719399) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 96216999387271) (lf 125358553464916) (lf 96216999387271) (lf 96216999387271)) (lf 12819292327) (lf 6241869907) (lf 16443547861)) (node (lf 1237141) (lf 12953575607) (lf 140202833862875) (lf 141304359002361)) (node (lf 1351843) (lf 647245) (lf 495453140528185382) (lf 3350935))) (node (node (node (lf 2483200005) (lf 1376363) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 14430150867) (lf 8855513644349823500462)) (node (node (lf 7674638256168252850312) (lf 126459138850916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124083) (lf 68725718605853) (lf 8389615675)) (node (lf 981886983818403986) (lf 17248559281) (lf 1843297) (lf 3187075)) (node (lf 125906229436549) (lf 7315628109) (lf 7584161893) (lf 3244381))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 106114751733905) (lf 121510599237829) (lf 8892402629997261095088)) (node (node (lf 10182836931262867980292) (lf 138554572243056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570810925) (lf 123709890977949) (lf 68727664902204)) (node (lf 8117414157133615939724) (lf 55531042086981) (lf 9445746397716005191840) (lf 3277079)) (node (lf 11879653541) (lf 7449731143) (lf 1941739) (lf 3285391))) (node (node (node (lf 11342520455) (lf 15436611686) (lf 11342520455) (lf 11342520455)) (lf 33538661834773) (lf 9076798002144061571270) (lf 2056439)) (node (lf 47832446984211) (lf 139101174472861) (lf 9298167940976811278492) (lf 69827243663423)) (node (lf 1319057) (lf 56630687948871) (lf 486445941139210276) (lf 3326247)) (node (lf 7315267629) (lf 1712209) (lf 132507057823949) (lf 12886179868)))) (node (node (node (node (lf 1335429) (lf 16644333688) (lf 1335429) (lf 1335429)) (lf 3154436111) (lf 1080987069898670284) (lf 110621361578709332567638062)) (node (node (lf 11745222791) (lf 138552693194836) (lf 11745222791) (lf 11745222791)) (lf 12953510057) (lf 4501428942933745877018) (lf 16712130775)) (node (lf 1777813) (lf 17114341567) (lf 15101321431) (lf 141304358904033)) (node (lf 1351717) (lf 1695949) (lf 8781695141208057757862) (lf 3293511))) (node (node (node (lf 13221568645) (lf 16912810108) (lf 13221568645) (lf 13221568645)) (lf 62125695672337) (lf 14430134419) (lf 508967238281003088)) (node (node (lf 3422740499) (lf 138553766936676) (lf 3422740499) (lf 3422740499)) (lf 4501284810151336230938) (lf 68725987057741) (lf 17114833147)) (node (lf 51129237069845) (lf 680003) (lf 53332555735073) (lf 3260675)) (node (lf 56628540137479) (lf 15906513101) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 13355786375) (lf 125356540198966) (lf 13355786375) (lf 13355786375)) (lf 8855301943827497287824) (lf 9003002018649834406036) (lf 1007715)) (node (lf 99516339626131) (lf 11658900734477227884572) (lf 123709890928845) (lf 139105067180221)) (node (lf 999903581619568790) (lf 117111747289221) (lf 1859683) (lf 3326235)) (node (lf 8560081976655523119240) (lf 4058707078566841466894) (lf 68727060930661) (lf 3187075))) (node (node (node (lf 1155085) (lf 16644571256) (lf 1155085) (lf 1155085)) (lf 32988906012692) (lf 9076798002144061472918) (lf 2056419)) (node (lf 1237139) (lf 139100905906333) (lf 53332690034775) (lf 69827176546366)) (node (lf 15100813457) (lf 118211393151111) (lf 9003074085041039229092) (lf 3260715)) (node (lf 11879686309) (lf 6510223437) (lf 132507057627309) (lf 131951865233436)))) (node (node (node (node (lf 1597575) (lf 1573032) (lf 1597575) (lf 1597575)) (lf 4058562945784431820814) (lf 1080987069898653840) (lf 132507192058031)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 12953493673) (lf 16846119067) (lf 16577781975)) (node (lf 1270046982634954770) (lf 12819292335) (lf 140202699612375) (lf 141304224751841)) (node (lf 10773132750418740527108) (lf 1794243) (lf 1908841) (lf 3244363))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 106114751783057) (lf 51132995625029) (lf 141303419363565)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 12819325083) (lf 51132995575837) (lf 17114816699)) (node (lf 51131384602653) (lf 1728707) (lf 53332488618016) (lf 3178761)) (node (lf 127005875314855) (lf 15906611405) (lf 136905372803301) (lf 3228003))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 1761367) (lf 811059)) (node (lf 14295474325) (lf 103916399665309) (lf 123709890863261) (lf 9445872513900345131228)) (node (lf 1318945) (lf 1026932878448541828) (lf 1876069) (lf 3178789)) (node (lf 1417379) (lf 14027448463) (lf 68727060930605) (lf 85771570872336))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 9002857884217955877012) (lf 15101272279) (lf 1728691)) (node (lf 12282159239) (lf 9298023808193998979228) (lf 69825498701903) (lf 141304358887615)) (node (lf 15100813469) (lf 1035941177349128326) (lf 9003074085041038983332) (lf 3326257)) (node (lf 12684992677) (lf 7584096337) (lf 8855504637150434525356) (lf 1376419)))) (node (node (node (node (lf 1089541) (lf 14362673238) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 5704933395) (lf 140203773452495)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2040001) (lf 68725987057755) (lf 9445854497302812360920)) (node (lf 12550643867) (lf 9371810785588751548590) (lf 14967038159) (lf 141303419248833)) (node (lf 125906229469349) (lf 6241787981) (lf 66528037642343) (lf 3178833))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 132503030833321) (lf 50583239802948) (lf 141303419363537)) (node (node (lf 29139004465157) (lf 16644923512) (lf 29139004465157) (lf 29139004465157)) (lf 33539064504349) (lf 105181121531399715726917660) (lf 68727732019261)) (node (lf 103914654638229) (lf 5167947781) (lf 123709890961617) (lf 3178773)) (node (lf 127005875298439) (lf 5436465223) (lf 893035) (lf 3244397))) (node (node (node (lf 1140924421) (lf 14228652116) (lf 1140924421) (lf 1140924421)) (lf 12550856883) (lf 51682885648454) (lf 2056437)) (node (lf 117108525670533) (lf 106115557138589) (lf 139103053717661) (lf 9335178535360133824700)) (node (lf 1319069) (lf 5302181895) (lf 59930162274341) (lf 3326245)) (node (lf 1053944579064430754) (lf 16040845519) (lf 110016382146554406048989228) (lf 131951059927056))) (node (node (node (lf 918828891648401540) (lf 15436636262) (lf 918828891648401540) (lf 918828891648401540)) (lf 34088551858214) (lf 16711885013) (lf 16712114389)) (node (lf 118209782145171) (lf 1432179320012849198) (lf 12913153249393756520526) (lf 9445881521099733975230)) (node (lf 15101075617) (lf 43985163288584) (lf 61029808136231) (lf 3326269)) (node (lf 15906349229) (lf 101553901350691461298487312) (lf 62129856897103) (lf 1573027))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 123709085556881) (lf 69826438291503)) (node (node (lf 11745239183) (lf 126458065109076) (lf 11745239183) (lf 11745239183)) (lf 16577388711) (lf 8255152219) (lf 16443547829)) (node (lf 1777815) (lf 140200686117047) (lf 15101321435) (lf 141304359002353)) (node (lf 1368227) (lf 745549) (lf 131407277777095) (lf 3227973))) (node (node (node (lf 4630683653) (lf 1925288) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715618958) (lf 14698586323) (lf 9372026984762365821102)) (node (node (lf 7674638256168252833928) (lf 15301697636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094124059) (lf 53332555767885) (lf 8523833435)) (node (lf 1286173) (lf 9445602264933595480224) (lf 53332690051153) (lf 3195139)) (node (lf 6641602578041397330052) (lf 6241755149) (lf 8121032805) (lf 3277149))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 132504104607913) (lf 134705007239381) (lf 9445818464107209818288)) (node (node (lf 10182981046450943836164) (lf 139654083887216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723570810909) (lf 139103053766869) (lf 68727664771132)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 9445746397716005126304) (lf 3244315)) (node (lf 15637749925) (lf 5302181903) (lf 1958123) (lf 3309935))) (node (node (node (lf 9731907717) (lf 1572971) (lf 9731907717) (lf 9731907717)) (lf 29140480991253) (lf 8191327264458147414166) (lf 2023651)) (node (lf 47832446984199) (lf 103915996946589) (lf 9298154428528259072156) (lf 69827243532351)) (node (lf 1581217) (lf 56630687883271) (lf 130307766132933) (lf 3162411)) (node (lf 4094009381) (lf 6510223439) (lf 132507057823917) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 17046986878) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 1008921229322190992) (lf 110621361574202983892762670)) (node (node (lf 13892706439) (lf 139652204838996) (lf 13892706439) (lf 13892706439)) (lf 1581239) (lf 14832853147) (lf 17114783975)) (node (lf 1777825) (lf 12819325111) (lf 140202833862863) (lf 141304358904001)) (node (lf 29140078338053) (lf 1794253) (lf 9076843046387410583718) (lf 3342663))) (node (node (node (lf 11074117765) (lf 17047027838) (lf 11074117765) (lf 11074117765)) (lf 1369121227842879504) (lf 14698569875) (lf 508967238281003056)) (node (node (lf 3025491222364862709779) (lf 139653278580836) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819341499) (lf 53332555702301) (lf 16980599003)) (node (lf 51131384569883) (lf 811075) (lf 53332622934096) (lf 3293443)) (node (lf 10846928735012479320070) (lf 14832738501) (lf 128108608659625) (lf 3342687))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 8855301943827363070096) (lf 9002984002601856041108) (lf 1007699)) (node (lf 117108525670547) (lf 106115557187765) (lf 139103322218709) (lf 141304224719037)) (node (lf 999903581619568782) (lf 125907840311429) (lf 6913040483) (lf 3244321)) (node (lf 483375) (lf 14027448519) (lf 62129722662989) (lf 3219847))) (node (node (node (lf 86321394720901) (lf 16913006716) (lf 86321394720901) (lf 86321394720901)) (lf 29140413874196) (lf 9076798001593970114710) (lf 2056403)) (node (lf 14429642899) (lf 7084401006900703232156) (lf 69825498701915) (lf 69827176415294)) (node (lf 15101075617) (lf 127007486173319) (lf 8707908163813707907236) (lf 3309867)) (node (lf 12685025453) (lf 7583965261) (lf 139104127590605) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 1376323) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 1728595) (lf 140203907735759)) (node (node (lf 26940249612297) (lf 125359358771296) (lf 26940249612297) (lf 26940249612297)) (lf 1581237) (lf 9224371956933029675162) (lf 16577781943)) (node (lf 1270064574820999186) (lf 140200551833775) (lf 14967070935) (lf 141304224686305)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 62129454243941) (lf 3260747))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 132504104607919) (lf 51132995624981) (lf 132507192107217)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 12550824091) (lf 68725718556701) (lf 16846119099)) (node (lf 103914386186381) (lf 1613893) (lf 141302345490653) (lf 3211529)) (node (lf 127004935774343) (lf 15906480269) (lf 132506789388457) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 139650191573046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 52232641470487) (lf 679987)) (node (lf 14295408773) (lf 139100906021045) (lf 139103322218653) (lf 9445872513900345131196)) (node (lf 53328528777233) (lf 1630279) (lf 59930162520101) (lf 3195173)) (node (lf 1532077) (lf 14966972615) (lf 68726792429645) (lf 11275468816))) (node (node (node (lf 95118293049477) (lf 15301640259) (lf 95118293049477) (lf 95118293049477)) (lf 1499191) (lf 16711885015) (lf 9224480056518695862450)) (node (lf 14429642887) (lf 1564735) (lf 69825364451415) (lf 140203773386943)) (node (lf 123708011454621) (lf 5436399685) (lf 1892455) (lf 3178813)) (node (lf 11611185293) (lf 6510223377) (lf 9298240007368015970476) (lf 12080930868)))) (node (node (node (node (lf 1409359877) (lf 15033761888) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 6107619411) (lf 140203773452463)) (node (node (lf 7674566190327676371080) (lf 136354475212896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 2039977) (lf 53332555816989) (lf 2056315)) (node (lf 14698127515) (lf 17248559295) (lf 17114587351) (lf 9482770504547611443392)) (node (lf 125905424130181) (lf 7315529805) (lf 7584161895) (lf 3162451))) (node (node (node (lf 2617319431) (lf 15772057652) (lf 2617319431) (lf 2617319431)) (lf 106114751766673) (lf 50583239802900) (lf 132507191877809)) (node (node (lf 46731190509573) (lf 16912449643) (lf 46731190509573) (lf 46731190509573)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 68727731888189)) (node (lf 6936696433977169445004) (lf 6778691653) (lf 141302345474265) (lf 3227925)) (node (lf 6715398561535624495238) (lf 6376005711) (lf 909419) (lf 3309933))) (node (node (node (lf 1188959098322862084) (lf 14362869846) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550824083) (lf 51682885648406) (lf 2007267)) (node (lf 117110136283269) (lf 139101174472885) (lf 139103053652125) (lf 9445872510601273245884)) (node (lf 10805813393) (lf 6912925767) (lf 486445941139456068) (lf 3211559)) (node (lf 1417261) (lf 14966972559) (lf 110016824881924623630434348) (lf 139647641436176))) (node (node (node (lf 918828892453707908) (lf 16107724912) (lf 918828892453707908) (lf 918828892453707908)) (lf 34088551858198) (lf 1117015867454570708) (lf 16980549861)) (node (lf 12282159239) (lf 1432213954964701230) (lf 12913288357932669026382) (lf 9445881521099197104318)) (node (lf 303139) (lf 57179302821896) (lf 495453140528414790) (lf 3211583)) (node (lf 15906218125) (lf 132506252353743) (lf 62129856897071) (lf 1597603))))) (node (node (node (node (node (lf 1106053) (lf 1925283) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 132505178579089) (lf 69826438094895)) (node (node (lf 13892722831) (lf 15772319828) (lf 13892722831) (lf 13892722831)) (lf 9076653868811560468630) (lf 6376087635) (lf 16443416757)) (node (lf 1319061) (lf 12953575599) (lf 123710025162959) (lf 141304359002337)) (node (lf 1466531) (lf 745551) (lf 9076870068535266394310) (lf 3211591))) (node (node (node (lf 4630814725) (lf 16107503728) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 14295916691) (lf 1974385)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 8254890043) (lf 68725987057749) (lf 8523833403)) (node (lf 18143888236565) (lf 565315) (lf 53332690051105) (lf 3227907)) (node (lf 1368103) (lf 14027432133) (lf 8121098345) (lf 3342685))) (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 132503030800529) (lf 9003002018649834406084) (lf 9445818464106941382832)) (node (node (lf 10537312403) (lf 139654620758136) (lf 10537312403) (lf 10537312403)) (lf 68723570745373) (lf 121510733455517) (lf 563017030879117372)) (node (lf 855771900466610318) (lf 97926681115943859833552900) (lf 9445746397715736690848) (lf 3277083)) (node (lf 15637815465) (lf 7449862223) (lf 2056427) (lf 3342703))) (node (node (node (lf 11342520453) (lf 1925312) (lf 11342520453) (lf 11342520453)) (lf 33538661720085) (lf 9076798002144061571222) (lf 2023635)) (node (lf 1252030384766599174) (lf 139100905971885) (lf 9298167940976408625308) (lf 69826438225983)) (node (lf 1843361) (lf 98531217821735768159698950) (lf 130307497435301) (lf 3195179)) (node (lf 7315234853) (lf 7583965263) (lf 139104396091597) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 12080971828) (lf 1204359) (lf 1204359)) (lf 4228243471) (lf 1080978823360118928) (lf 140203907735783)) (node (node (lf 13892968591) (lf 125358687682646) (lf 13892968591) (lf 13892968591)) (lf 1499305) (lf 14967070875) (lf 17114783959)) (node (lf 1777801) (lf 140200551866551) (lf 15101321423) (lf 141304358772929)) (node (lf 55528894341157) (lf 1695939) (lf 9076870068535266164902) (lf 3162443))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 97318524493969) (lf 8043744303020015894674) (lf 508967238012370992)) (node (node (lf 12013756563) (lf 15435915366) (lf 12013756563) (lf 12013756563)) (lf 12685107355) (lf 68725987057693) (lf 16980598971)) (node (lf 33537319477269) (lf 1614019) (lf 53332622934048) (lf 3326211)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 136905372803303) (lf 3162467))) (node (node (node (lf 13355835527) (lf 12214689846) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 9003002017000365523092) (lf 1007667)) (node (lf 117110136283283) (lf 106115557187741) (lf 123709890928797) (lf 141304224653501)) (node (lf 999903581619536014) (lf 125908377182341) (lf 106993846205060452603936802) (lf 3293473)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 62129722662957) (lf 3309947))) (node (node (node (lf 112709673787525) (lf 17047224446) (lf 112709673787525) (lf 112709673787525)) (lf 32988905898004) (lf 123709622509781) (lf 2056371)) (node (lf 1237127) (lf 9298023808194401697964) (lf 53332690001999) (lf 69826371108926)) (node (lf 10805813393) (lf 127008023044231) (lf 9003056068993060733092) (lf 3326251)) (node (lf 11879686285) (lf 62128917192781) (lf 139104127590573) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 1597608) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 5839167571) (lf 140203907735727)) (node (node (lf 2951695233922430500872) (lf 126458870415456) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1482921) (lf 1810525) (lf 16577650871)) (node (lf 1270064576834273307) (lf 17114325175) (lf 17114587355) (lf 141304224686273)) (node (lf 95119098552453) (lf 1679437) (lf 66527500755045) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849681) (lf 46734814781461) (lf 132507192107185)) (node (node (lf 46731190509587) (lf 16107044971) (lf 46731190509587) (lf 46731190509587)) (lf 9224227824150620029082) (lf 68725718491165) (lf 2072701)) (node (lf 121506572230797) (lf 5704884293) (lf 141302345490641) (lf 3211535)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 1117024664621465768) (lf 3342691))) (node (node (node (lf 1122313) (lf 1572931) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 47834326425623) (lf 67076786634802)) (node (lf 14295670933) (lf 139100906021021) (lf 139103053717709) (lf 9445872513900345000124)) (node (lf 158331889221648) (lf 5839118407) (lf 55531981545509) (lf 3227941)) (node (lf 1925293) (lf 16040714439) (lf 68726792429613) (lf 100065222246416))) (node (node (node (lf 112710479093893) (lf 15302418532) (lf 112710479093893) (lf 112710479093893)) (lf 34638307680279) (lf 136904298930389) (lf 16980582645)) (node (lf 14429905047) (lf 69823216705591) (lf 69825364418639) (lf 9445881521099734106334)) (node (lf 12953329809) (lf 7047012421) (lf 61029808365607) (lf 3277117)) (node (lf 15906218149) (lf 7583965201) (lf 1957999) (lf 12215148598)))) (node (node (node (node (lf 2483101701) (lf 15302197348) (lf 2483101701) (lf 2483101701)) (lf 12819226767) (lf 5839151123) (lf 131407143362735)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1116998272919437480) (lf 68725718605909) (lf 8523849851)) (node (lf 102814874558611) (lf 12953559217) (lf 17114587343) (lf 9482761497348356702400)) (node (lf 125906229502117) (lf 6241755205) (lf 8121032807) (lf 3277139))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (lf 132504104607917) (lf 46734747664404) (lf 9445818464107210014928)) (node (node (lf 46732801187861) (lf 17046683755) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860061) (lf 123709890978005) (lf 68726792364093)) (node (lf 8117288054694580748428) (lf 5704818693) (lf 9445746397716005191888) (lf 3211543)) (node (lf 8486322024707295297670) (lf 7449747535) (lf 876643) (lf 3342701))) (node (node (node (lf 9731907719) (lf 15033958496) (lf 9731907719) (lf 9731907719)) (lf 6863008549520194945170) (lf 47834259308566) (lf 2007251)) (node (lf 7822230220957683957892) (lf 106115557073053) (lf 9298167940976811344076) (lf 2089087)) (node (lf 12953329821) (lf 5839052807) (lf 486445941139456036) (lf 3227943)) (node (lf 3288703013) (lf 16040714383) (lf 110016824868412175078228012) (lf 11275567132))) (node (node (node (lf 1216014783430647814) (lf 16644595832) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 30239925518358) (lf 1794139) (lf 16980549845)) (node (lf 14429642887) (lf 12953575611) (lf 12913288357382577635406) (lf 9445881518900173848766)) (node (lf 319523) (lf 57179973926920) (lf 495453140528414758) (lf 3244351)) (node (lf 8707709976289488437388) (lf 123709085573265) (lf 69826572574799) (lf 14228414548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x116a354c5c10d51 0x13bc22d48cb86ba 0x1a7c37648cd86c6 0x234620b845c919f) (w 0x234e360864d0875 0xc06180830903b5 0x152246ac64d0dd9 0x196c36c48d78e1e)) (q (w 0x146423146d98dba 0x19742b946dd8d1e 0x1d4c0ca456d8ada 0x15ce00287210e46) (w 0x1baa46cc2230121 0x19b437b48db8bf2 0xcc1a948dd8cce 0x1b4c223844b0bc2))) (q (q (w 0x237e212867f0d5a 0x238628785050729 0x1122471c65508b9 0x112a224c4510cbe) (w 0x114633f86d30cda 0x1b4a472c25104f9 0x10f2473c67f0d56 0x1a3c23348e9882e)) (q (w 0x11aa476c0f111d7 0x6fa232c4650cce 0x204a141c2190506 0x1b4a235c86b053a) (w 0xa5440948ef8cc6 0xc1c0ed48f1852e 0x15342be42ff85fe 0x23d614c883091e7)))) (q (q (q (w 0x1c2436b48f7901e 0x35c22548f98d56 0x23f614d846a91f7 0x21a443085e111cd) (w 0x23fe42d886d10de 0x20a2480c7cd0f21 0x11ae23588fd0532 0x23f640c84791039)) (q (w 0x23e2481c6ab0dad 0x116a482c2dd0d02 0x19dc34d4907882e 0x19ee33d869a9213) (w 0x5b4288870f0a85 0x243618c81da9217 0x1582487c317028d 0xa3c42049118ca2))) (q (q (w 0x204248ac8131227 0x245448bc28d0532 0x246e34f86e89233 0x1ba248ec50b08cd) (w 0x248622d891f8c9a 0x1baa491c417087d 0x1aac36a49258d3e 0x23ee34388fa924f)) (q (w 0x39a494c7071205 0x1cfc074492b8e7e 0x1f8c14c87de925b 0x24c6128826c925f) (w 0x82e107820b04f5 0x1b62499c15b0291 0x23c447b49358bc2 0x1db43d58796926f))))) (q (q (q (q (w 0x76a49cc1cf0712 0xb4417085c50c2e 0xf141e489209277 0xf2633f86d6878b) (w 0x1dba490c2dd0dad 0x112a3b7c1cf0e62 0xc2c0a7493d8846 0x25063298560927f)) (q (w 0x76a4a1c2991035 0x147447649458d5e 0x1d063e4874091db 0x251e407828f105d) (w 0x251c14b82891021 0x202c43f8018928f 0x208c147884e9017 0x25262f386d890ff))) (q (q (w 0x20c24a5c30f03b5 0x217a41ac83502f6 0x4424a6c17302e2 0x142c232494f82e6) (w 0x254e35286ec92a3 0x14fa4aac6ad0929 0x195421f495789a2 0x1db63b681ce92b3)) (q (w 0x256e0b385110a8d 0xa7640e829d1139 0x24fa44ec11d0291 0x1b1249fc16d0a22) (w 0x1b124aec4af058a 0x123c290495f8d3e 0x148635a8674891f 0x9aa4b0c2c504d1)))) (q (q (q (w 0xfcc29849638caa 0xe2448087c092cb 0x9ea4b4c60912cf 0x1aac37b496b84a2) (w 0x25be3e4872692db 0x15a42b781f70be9 0xb5417381da83ef 0x144b7879285ab)) (q (w 0x944134496f8712 0x157e325855e92e3 0x10ea4b9c4f108b5 0xcd421d4975867a) (w 0x474264849492ef 0x25ee2f6856a92f3 0x76a4bec65304f5 0xc6a16bc2d705d6))) (q (q (w 0xc6e0a781490566 0x1572397c7310e5d 0x25fe21d87318ca2 0x10a435a825b0ce9) (w 0x260634f86c08d6b 0x10f24c1c6ad0ce9 0x261e2548985817e 0x1bda4c4c69908d5)) (q (w 0xcf4430498b8a3a 0xdc61988370931b 0xae4192498f87aa 0x264e1f985329323) (w 0x19041e685eb0729 0x18fa2f5c3310c8e 0x76a4cac64703e2 0x94413f49978d66)))))) (q (q (q (q (q (w 0x266e1fc85309333 0x124cec33d0881 0x10f2393c7290e4e 0x1b02394c26d0caa) (w 0x46c0a5499f8b96 0x268e1d086c09343 0xde24d2c1b103b5 0x263422049a787e6)) (q (w 0x1da63b481ce9353 0x15724d5c4a71325 0x1e4c1c449ad8c96 0xb3616681da8f27) (w 0xb4e17282d303b5 0x10ec4d7c64d0d89 0xcf42d183789363 0x145c08e84949367))) (q (q (w 0x17c42b549b58d62 0x26e64b28826936f 0x1102057c0af04bd 0x1b40a2425f866a) (w 0x26f608d82b69377 0x1bb24dfc5ef0ad5 0x129421d49c18c9e 0x1c8c39080049387)) (q (w 0x1c8e08c814a8e43 0x265a4e2c4a90a5d 0x6cc40945c78b8e 0x271e08e8394932f) (w 0x112a4e4c6ab0df1 0x21a24e5c0b3092e 0x195413f49cd92ca 0x27461a7856e939f)))) (q (q (q (w 0xdc24e9c65508bd 0x4640a049d580a6 0x276603880a093af 0x276e135864f0d89) (w 0x20b24eec2c504d5 0x1c024efc81b09e2 0x265c42049e18622 0x28c039840a932f)) (q (w 0x2724f1c16f0136 0x46449949e580ca 0x27a626d844a93cf 0x261a4f5c11d0281) (w 0x2fc13549ed882e 0x263421d49ef858a 0x27ce211846693e3 0x27d62e982c30d85))) (q (q (w 0x24061c489010f51 0x1b44f244ff89fe 0x27de15782ee93cb 0x1acc0de830f0e01) (w 0x2782187c18503b2 0x86c04849e18d66 0x27ee16287e293f3 0xb324fec64d08b5)) (q (w 0x75417942cd85b2 0xf644e342d985e2 0xcc4470814f0296 0xbce1e6854085e3) (w 0xa724e3c4230899 0x12d4362429d8d32 0x117c328857c93ff 0x280e04280a29403))))) (q (q (q (q (w 0x10f2502c5f90dd1 0x15442c64a07896a 0x76a504c6890b56 0x141c2314a0b8c3a) (w 0x283e0ba8144941b 0xb3e16782df03b5 0x10fa508c5110df5 0x1a7c4ff4a13931a)) (q (w 0x28561eb862493ff 0x285e30186051271 0x162250cc6510b01 0xdd421d4a1b8aa2) (w 0x287e2748546943b 0x20f6419883d11c1 0x151a470c50b0a8d 0x1522510c3fd0a0e))) (q (q (w 0x150a511c40309a6 0x1b0a512c5010986 0x125c2244a278b96 0x28ae50c845e9453) (w 0x27ca516c35d08c1 0x46c0a049f388de 0x28c62f086d4945f 0x28ce44485f91109)) (q (w 0x163251ac35d08bd 0x1a342c64a378096 0x28ee19a83809473 0x152251ec3f70701) (w 0x1cbc0024a3f8756 0x2906042814e8e5f 0x252a521c0810145 0x1724322494b862a)))) (q (q (q (w 0x291e2a6857e948b 0x18c2475c50911d5 0x15342c04a4987ee 0x1b6a526c35d1497) (w 0x112a527c5c90d3a 0xb440ed4a51899a 0x2fc5034a5385c2 0x29562a88586940f)) (q (w 0x1bfc37d86170b8d 0x183c4f0890d14af 0xc4437d490d8d1a 0x1bfa52cc5c703b6) (w 0x236237ec6fd0cc6 0x1344fc46ff87be 0x188e2e28622809b 0x10ba1b9c33106e5))) (q (q (w 0xcbc1a8442f8666 0xd4e197835286a3 0x6fa0dec1850379 0x171431241bf830a) (w 0x17ce2e185f28c4b 0x6922e1c5c30be9 0x61414141a58306 0x2be15a80ae8507)) (q (w 0x176215ac5c51429 0x16ec2ef45d98b76 0x17762dd85dc8bbf 0x6b22edc5bb0bb5) (w 0x5fc0d741ad82fe 0x6be195842082ff 0xd9a1a3c327068d 0x5f40c943678652))))))) (q (q (q (q (q (q (w 0x10862de860a8327 0x18222fac5bd0c19 0x16fc2a746098b7a 0x6560be81948a9f) (w 0x26fa305c67d12f5 0x5bc4f2460d8cfa 0x25ee34189d091b3 0x17aa4dfc5991499)) (q (w 0x58417841d783ae 0xe4e1c988de85e3 0x285a1e2c4f70789 0x5f42b945eb8b7a) (w 0x15ce396800482fb 0x12392c7250009 0x1d940e740058e56 0x1cb63b381ce8e57))) (q (q (w 0xe220e7c76b039d 0x1e441c447658f1e 0x1dae3ca83888ecf 0xe223c7c7970711) (w 0x1e7c0d743898f32 0x6be3ce81ae8f23 0x153a3cac7b30a9d 0x1ec42a747978f6e)) (q (w 0x1e763da854e8f33 0x1aa22a7c7af0a9d 0x1f3c354479f8fa2 0x1cae3e5872a8d53) (w 0x6ba3b2c7cb0ec9 0x1f2c2a741af8f96 0x1d563e687548a9f 0x1cb2392c7cd0e49)))) (q (q (q (w 0x1f343b3472d8f9a 0x1e663e687988ecf 0x1d5a39ec7c90e79 0x1f243af47578f92) (w 0x1e163e487848ebf 0x1e523c4c7c90f11 0x1f0c00247958f92 0x73e3e181ce800b)) (q (w 0x1d223b5c7c30ed5 0x1eac3a747498f56 0x1e2e3d5878a8e9f 0x1e3a2b9c7ab0ae5) (w 0x1e0c3ad478f8f56 0x1d2e3c1874a8eb7 0x1dea3b1c7830ec5 0x1e0c3a8477b8f06))) (q (q (w 0x1dce3c187728ea3 0x621c7c38f0031 0xcbc00c43338666 0xcc61988018865f) (w 0x623c1c8170031 0x21c400c47ab90ee 0x1ec642c80188f5f 0x623d9c8810031)) (q (w 0x210c00c47b590fa 0x1f0e43d80188f6f 0x623e4c8730031 0x5c1ca40199066) (w 0x1f2e3fe8394802f 0xe52006c00d0729 0x201c3e540138026 0x2be0c380ae872b))))) (q (q (q (q (w 0x1e723cbc1810f2d 0x6042a7479d8302 0x1e660c087988a9f 0x1e0a0c0c1810f29) (w 0x200c3d547838fe6 0x1eae3ff87ae8f2b 0x1eca3d7c7fb0f61 0x20243da47b1901a)) (q (w 0x1ed63fb87b68f67 0x1f223dbc8050f85 0x1fd400c47c39002 0xe4e1c683928033) (w 0x202a3e4c94104d1 0x22ec0068013002e 0x6cc34a858c8f97 0x1abc11d82ec8f9b))) (q (q (w 0x178436c86d30c92 0x18fa3e7c5b50cfa 0x4a31fc5e30806 0x1b5a3e8c5030a1a) (w 0x1ffe2f987fd83f6 0x112c22483af0cda 0x200626684510cfe 0x1e0a401c25104d5)) (q (w 0x1902402c0c901aa 0x1c9a403c5b10c1e 0x1174230841f06be 0x203619e88ac9017) (w 0x212a40bc5a51159 0x169444148338b4a 0x1ffe3ff86d29087 0x143442cc3fd0a7d)))) (q (q (q (w 0x111c1d787fe90e3 0x133433f88e70d56 0x20de2d2883690e7 0x292243bc5a51155) (w 0xcd4227487b8b4e 0x106c20c896e90fb 0x220e1f983809103 0x2512455c95904d5)) (q (w 0x22b636c86d703e2 0x76a45dc6ab0df5 0x164211ec23d0466 0x13b44a948df8c4a) (w 0xfa41f78388928b 0x254e2e6862a87df 0x1ab428a842912f1 0x1e3c3de85de92df))) (q (q (w 0x274612c827c92f3 0x14ba4f2c4990875 0x285624c89f989da 0x285e347851d1175) (w 0x9f2524c68f1175 0x1abc36b4a4d8caa 0x297604380a094b7 0x1c2428e830b1491)) (q (w 0x27e624e89f894bf 0x1b5a530c3b100f9 0x17e42be4a638766 0x5c3d74a658a9a) (w 0x1ba2533c00d0026 0x9ea527c62b149e 0x4c3d84a698c9e 0x22ea3d8c8c1001a)))))) (q (q (q (q (q (w 0xc2c1924a6b8e12 0x16ec2de862a94db 0x29c61e3862a94df 0x1572539c5f90c55) (w 0x1b0c45e4a758b96 0x289a53bc5bb0b82 0x1dd41644a798d3e 0x1e0253dc7650593)) (q (w 0x1e0615082fd039e 0x29f61d8802f06a5 0x95c32b4a7f889e 0x2a0e28d84649503) (w 0xafc542c6a30d89 0x2a263478700950f 0x2a2e10282070dd5 0x2a3610282070ddd))) (q (q (w 0x1772547c709124d 0x2a462dd87650f72 0x8141018a691515 0x2a4e3868a6c94d3) (w 0x25b23cdc7650f35 0x80c1404a958e0a 0x7843644281840a 0x2a660b48a92952f)) (q (w 0x17541cc89ad0d81 0x2a7628e886e9537 0x15f2021c0430b01 0x10a54fc3c1078e) (w 0x183c32340438082 0x2a8e2a6855c9543 0x158a552c3e50f25 0x6ba553c39f0746)))) (q (q (q (w 0x6be21a84830152 0x2aa6139866f0dad 0x2aae2e085bd0dd1 0x2ab6382870910d1) (w 0x2ab443787171189 0x21b438688c8955b 0x1572556caad1186 0x1a045544aaf8746)) (q (w 0x2ac630786fc9553 0x1ae4559c5550cad 0x2ad64d686c28d73 0xcba55bc3e506fd) (w 0x4c3ca4ab9806a 0x2a5a3cac00d002e 0x183c38f4a9783c6 0x2ae255dc6fb0e02))) (q (q (w 0x219c5334ab98306 0xe641ce897e94cf 0x2afe35386ea957b 0x138e22683ad09c5) (w 0x249a560c61512d9 0xb9e34082e70bd2 0x1a04481c7051205 0xe641ce88d29587)) (q (w 0x295c11f8324958b 0x2b1e386830b02be 0x2b263c787bd0bb5 0x1f1c3044acb83d2) (w 0x2b3e2f481fe959b 0x1b6a568c66b0e01 0xc2c37e4ad38d5e 0x2b5e35786d495ab))))) (q (q (q (q (w 0x29244b6822114b1 0x17a436a42e785ce 0xdf256cc1db05aa 0x19ac2c34adb866a) (w 0x13b43c74add8dee 0x13b43c94adf89e6 0x10644f24ae189e6 0x230400b87b093cb)) (q (w 0x145428d8a668f63 0x2b8e38189269183 0x76a572c5cb0c61 0x14c211fc23f046a) (w 0x9dc32b4ae787ea 0x5c00987b295d3 0xe642ae47b39172 0x161c10e81bc95d7))) (q (q (w 0x8843114aed8b1a 0x2b8a577ca4912da 0x1a7c46d4ae394c6 0x2bce215833295e3) (w 0x2bd62f384d711cd 0x8dc57bc0850141 0x2bee040809a95f3 0x2bf61bc83c10a61)) (q (w 0x2bf257fc75b0325 0x17542ae4afd87ca 0xebc1a94b018672 0x2c161e083789607) (w 0x234a583c35906f1 0x72a1a1c5d50686 0x6ac13f4b09837e 0xefc1dd857c9617)))) (q (q (q (w 0x20403687ae961b 0xde2036c0a3014a 0x1f042104b0f86aa 0x2c4e1b081ac9623) (w 0x138258ac51308c5 0x39a270c4e7071a 0x1f2073c0050e86 0x1f605080a30052)) (q (w 0x52c0a4821f0121 0x3ac077878289cf 0x2c662668448962f 0xdca58dc5e10da5) (w 0x3c448e4b1d8096 0x12451b491d88e6 0x28de05f87de8093 0x119a58fc5c90ab9))) (q (q (w 0x16844134b2181ee 0x1c244e44b23903e 0x2c9e0428146964b 0x2ca62fd83590af9) (w 0x209a595c59f1041 0xb8c3ef4b2d8b36 0x286650c88ca965f 0x209a598c5f713c1)) (q (w 0x15442b54b338b4e 0x2cde2118468966b 0x33e06e80cf0f05 0x37617184db11f1) (w 0x1ba259cc2270c59 0x79c5484b3b8bfe 0xf161e283ca967b 0x1e4a59fc5ff06ae)))))))) (q (q (q (q (q (q (q (w 0xcf421f4b418eae 0x1cc6398843e9687 0x2d1624084870879 0x112a5a3c5510ce9) (w 0x195a019c4470066 0x185c37e4b4984a2 0x1bf4111814e9697 0x2d3e14c8814969b)) (q (w 0x150247dc47911f5 0x1bda5a8c47302d6 0x23b25a9c68d0c1e 0xbca476c42308e2) (w 0x143437e42f38a0e 0x2d5e02b837c96ab 0xf4c0a74b598222 0x1a4c2344b5b8a8e))) (q (q (w 0x2d7e17186d896bb 0x1bf22b3c567089d 0x2d8e30a8b618a3e 0x2d9633f84db0db5) (w 0x19f435582e10da9 0x1d5c0ca4b678bde 0x294633f8a5096d3 0x3440a280290221)) (q (w 0x119c1ea84688053 0x2db6344869a96d7 0x2dbe22583ad0899 0x2812271c4e30895) (w 0x16bc34d4b718d3e 0x16ac5b645af8d12 0x2db626584488d37 0x2dce231805108cd)))) (q (q (q (w 0x11925bac3af0be5 0x15aa5bbc0ff06d6 0x34c4f44b798bc2 0x108c23889e98cfe) (w 0x1244246844a96f7 0x2c6e33e8b1a8923 0x2dca5a7cb4f10ad 0x1b625bec6630cda)) (q (w 0x5ec2a14a3f947e 0x9444ee4b7f8e32 0x18f631e832493bb 0x14fa5c0c2450c91) (w 0x109c2254b838a12 0x2b5e2f08ad6970b 0x170a5c3c2170c89 0x15442b74b8983fa))) (q (q (w 0x255628089549717 0x28c2490c7191241 0x19fc06e4a318cfa 0x140c358849481bb) (w 0xf3c1e886fc971b 0x2e460b38548971f 0xeac223866d0da5 0x151a5c9c67f074e)) (q (w 0x9444f74b9582f6 0x2e5e1fb862e93df 0x116a5ccc42916e5 0x2925cdc32b0652) (w 0xb9a5cec40700e6 0x62c2b642e78e0a 0x2e8630c8640973f 0x118a5d1c0f10221))))) (q (q (q (q (w 0x129c21d4ba586e6 0x2ea6070827e974f 0x24f606b84711279 0x2eae214851508cd) (w 0x24d25d6c42908cd 0x1c143694baf8e2a 0x2ec633e86ab0bc2 0x111a5d9c20d0841)) (q (w 0x239a5dac4cd0cfe 0x2b025dbc4cd0e0e 0x7d40d24ac18a1a 0x2ee6471827e83eb) (w 0x4c00680170f55 0xdbc57947ab910e 0x221e349846508ce 0xb5c30982310c81))) (q (q (w 0x105c22f4af38db2 0x2ef634685869777 0x2efe1d184810711 0x2f0617b82f91271) (w 0x69233dc4770cf5 0x8340d64bc3806a 0x1f325e2c57d0b02 0x16745944bc78aa2)) (q (w 0xb8c38b86d89653 0x76c16b8ad29793 0x2e4060872e95a7 0x26c625389b09797) (w 0x2556260842912a9 0x2842159c2b30245 0x2f3633686670e0e 0x2f3e2cf85a71161)))) (q (q (q (w 0x7ec5e8c2ad03b5 0x1eca5e9c6d70da6 0x2c523d9c8b9001a 0x52245cc68f0852) (w 0x1a7c4ae42b38566 0x2f5616186c4962b 0x2f5e22d83750a59 0x94412a802701cd)) (q (w 0x39e21c826b04de 0x1da25e3c5ad178d 0x79c3644b6996d2 0x88c1ef862297b3) (w 0xb0c5ec826897b7 0x9fc022845e97b3 0x6dc50d4bdd81ca 0x247e48f845c9437))) (q (q (w 0x2f7e307868d1391 0xde25f0c2b90db5 0x125c2964be38742 0x1e463b5879097cb) (w 0x11b25f3c3af06a1 0x1ba25f4c7010cda 0x195a5f5c69f09e2 0x259c2104bed8832)) (q (w 0x16241eb83708843 0x1fe414c87f092cf 0x1f364b387cc8fe3 0x1fe61da81fd0be5) (w 0x280a4b3c61714a5 0x1522117c069045e 0x1a9432b4bef879e 0x286e34a8a1a97e3)))))) (q (q (q (q (q (w 0x19225f9c03506a1 0x28fa5fac5e70806 0x10242a34a3f89a2 0x1a0c53e4bf782f2) (w 0x2fe622581450892 0x1e725fdc4e912c9 0xcb40c0479d865a 0x1e5e19687968303)) (q (w 0x1e622a7c32d0a9d 0xed45c4432d865a 0x2d9e3848b668f33 0x24f25c4c70517bd) (w 0x1c2c43846878d0e 0x24f62cb8a4a90e3 0x2e4a525c2491531 0x19f456b4a998752))) (q (q (w 0x2486340892095af 0xe4a5c9c5bb177d 0x16545324393898a 0xd0e258834294cb) (w 0x23fa571c6ab15c5 0x1c1c43948ff955a 0x25e62dd897890e7 0x29d2577c68f15dd)) (q (w 0x1a0456c4a758b42 0x1b60ae806c95b3 0x2aea59fc4f7167d 0x16c45794abb8d1a) (w 0x92c0e8824c95e7 0x104c1c584108497 0x162c332858e849b 0x104e3818ae28823)))) (q (q (q (w 0x2a6a2c5c39b1579 0x12c4562458f8736 0x2a6e1f38b3e8e07 0xe22173c68f05cd) (w 0x159a55ec499094a 0x1b5c36c8aa90cda 0x1fe63fc81448acf 0x1e5c32b4aa98db2)) (q (w 0xd7407182770e5e 0x116c22e88cf06be 0xcf419f87f1169e 0x9de20b843b082e) (w 0x25b2562c19104d9 0x13543f14ae38e0e 0x2efe1d786d8967f 0x2af25efc3ad17e5))) (q (q (w 0x1fc44ba843f1796 0xa84151827a97fb 0x8144be857e97ff 0xd742be497d840e) (w 0x21f2601c54d1803 0x21f622d8379082a 0x19d23cac8a70f29 0x2d7a453c6ab0d22)) (q (w 0x194421e4c058e12 0x302601e81ac980f 0x302e3b387a909f9 0x194419c85cd0ab9) (w 0x1a3c214846c981b 0x5440ad8122981f 0x96413f4151829e 0x268c21d4c1181c6))))) (q (q (q (q (w 0x8342fa4c138962 0x1c8439d80c28beb 0x169445440c38fe2 0xfd43ed4c158b4e) (w 0x187438047db87e6 0x157e2af8a26982f 0x1a342c885c51415 0x15740f385dc8b8b)) (q (w 0x150a505c6510ac2 0x129c2964bef97de 0x80c106862e9833 0x2cee3268b3a9837) (w 0x284260ec46f1769 0x78c4bc4a118616 0x2f4260fc62b0c5e 0x4fc0a0821f03f2))) (q (q (w 0x3a210fc14b1266 0x2f4613e827b0082 0x3086023804b08c9 0x2428580f9110d) (w 0x13d43744009802a 0x13dc49c4c238d4a 0xde2612c7f109ea 0xffc0064c278b4a)) (q (w 0x17bc3694c29880a 0xe6c2974c2b8ffe 0x1c444844c2d8a62 0x1fc42f5468b8d16) (w 0x1c863f887208bd7 0x1c92002c7f10009 0x1fc444047258fe2 0x1cbe3f8872e9103)))) (q (q (q (w 0x15ca393c7f10e4d 0x1fc43b645738fe2 0x1dbe3f8876e8edb 0x1caa3b4c7f10ed1) (w 0x1fc4396472b8fe2 0x73e3f881ce8e5b 0x24e2405c7f11015 0x1fc43c049098fe2)) (q (w 0x24e63f88bc08f03 0x2f2a073c7f101cd 0x1fc45b44bc18fe2 0x2da61f289088fe3) (w 0x2f2e2b9876102fd 0x1e92617c28f10a5 0x15cc3b64c318ed6 0x30d63a981949867))) (q (q (w 0x162261bc5e106a5 0x30e62a881b30b5a 0x6b63b4875f0359 0x1f0a61dc3f30c5d) (w 0x226400b800d0026 0x226639783888f87 0x30f613f86530afd 0x30fe0d482f912d5)) (q (w 0x10ac34b80fb08cd 0x2efe1d68bbe81f7 0x15224b3c9671649 0x512620c17b08e6) (w 0x2692621c1fd03f6 0x308408849a5830a 0x8c0be4c2181ea 0x18aa622c26904d6))))))) (q (q (q (q (q (q (w 0x311e2ff86e9077a 0x169421f82670ac5 0xd5c22d4c49867a 0x2f043cb4c4b89ee) (w 0x24aa626c35d06be 0x764176492b8e4a 0x63c1344c4f83a2 0x13bc275879298a3)) (q (w 0x12d405f89da98a7 0xecc1d5854093b7 0x315e19b889898ab 0x15aa62cc1bd0b21) (w 0x30e262dc56917e6 0x16a42c44c5d8d2a 0x1624029858698bf 0x318e106817e98c3))) (q (q (w 0x319634f84f104ed 0x15b2633c41712e9 0x174c484425f84be 0x31ae15e876c98d3) (w 0xde2412c2991049 0xd542084c6d86ba 0x15ac5e1856898df 0x31ce071845c98e3)) (q (w 0x14ca63ac68d1649 0x13c0a84c77892e 0xc6a63cc00f00a2 0x9ea18dc051009e) (w 0x108c60e4c7b9382 0x19fc2118032983b 0x192c6004c7d899a 0x219a63fc5f911b6)))) (q (q (q (w 0x8c0c94825904a 0x3206397878c90cf 0x2862496c7251259 0x3945154a1986ba) (w 0x127c360436586ca 0x3c42324a2b8d42 0x11a458e81109907 0x32163b787c6963b)) (q (w 0x1b0a643c5fd1211 0xfcc3154c898d3e 0x3236278852c9917 0x17344844c8f87e6) (w 0x13c1b94c918b9e 0xc601881a49927 0x150264ac25304d1 0x116a64bc50b08de))) (q (q (w 0x32661ae841d09ea 0xfea64dc72b0f71 0xe7c29943fb8f36 0x14ca3cdc3eb0702) (w 0x2abe1f58339155e 0x1b0264ec20d0edd 0x1b0a64fc6a10902 0x2422650c6a3057a)) (q (w 0xcf453a4ca383c2 0x78c3154a758a9a 0xce41bc4ca58c5e 0x32a62528532994f) (w 0x1d72154c2a9022d 0xe6c3154cab8e5a 0x2c12656c5d10d82 0x32be19a8b05877a))))) (q (q (q (q (w 0x5fa4f9c10113e5 0x1a5c4f94cab9956 0x32c620b8c1293e7 0x2d7a46dc6a711b5) (w 0x2472659c71909aa 0x77c1344cb58cbe 0x32e624b8c8e996f 0x18ba65dc64b0afd)) (q (w 0x3943934cbd8422 0xd960d58364997f 0x33065e880050e85 0x244256dc05715b5) (w 0x99c2b04911867a 0x330e4ba899d0ca2 0x24c2662c0c10e4d 0xef43174cc78316))) (q (q (w 0x3943974cc9878e 0x33361e1891a9997 0x12ea667c4f708b6 0x12ea3d2c76b0f4a) (w 0x1df417e4cd1870e 0x1b6c34e86e899a7 0x335e35186c299ab 0xc9266cc62b116d)) (q (w 0x1aa432b4cdb844e 0xe241af872e8d53 0xb2c0e7877699bb 0x2b1c16f8a568eef) (w 0xcfc1ab8898958f 0x3386153865699bf 0x2f425084b31131 0x17042df86569133)))) (q (q (q (w 0x339619b838899c7 0xf0c673c6a50711 0x2fc2674c6ef0dda 0xcf419b8cdf189a) (w 0x152675c0b9082e 0xa843764ced8102 0x15445de4cef8d4e 0x1d92678c5a90c1e)) (q (w 0xe7c25d87a106ae 0x33ce3c7879c8977 0x195c67ac35706ba 0xe7c25d86bd19ef) (w 0x33d43c786a88977 0x127c3c946a986ae 0x2cfc42f4cf98962 0x325615e8c94967f))) (q (q (w 0x1e7a668c38319a1 0x15c2153c485054e 0x10ea242c67d0da2 0x83c03f46d199ca) (w 0x33ee1d086c8841f 0x9543548ce104d5 0x10fc20b8cf519be 0x12642528abd1782)) (q (w 0x337a354c357082e 0x51266fc33706be 0x1c5c42f4ce180f2 0xe843184cf58e2a) (w 0xb601681f499fb 0x33f41c441f58ae2 0xc145354cfd87de 0x1c644504a6b8d22)))))) (q (q (q (q (q (w 0x1c24383885e99ff 0x340467f886e9a03 0x2f865f0826a99ff 0x117a681c0e30159) (w 0x19f42b74d0581c6 0x15443078c5e9a0f 0xc1437d4c5f8d1a 0x19ac2b443058d22)) (q (w 0x2de05b88989a13 0x2266346861d15c5 0x2742685c5a90ad1 0x154468549d181c6) (w 0xc0641283009a17 0xbfa0edc82503b5 0x209416b42ff904a 0xb4e41282d285af))) (q (q (w 0xb320fbc82503ed 0x209416742cd904a 0xbc641282f0859f 0x252a486c8251219) (w 0x2094529494b904a 0xb5641282d494a7 0x3252cc82514b1 0x2094456400d904a)) (q (w 0x8f6412823c915b 0x5a009c8250025 0x20943e84017904a 0xb9e41282e68fa3) (w 0x8fa56cc82515b1 0x20945e9423f904a 0x2bce4128af297a7 0x30a2569c82515a5)))) (q (q (q (w 0x209410f4c29904a 0x269641289a4843f 0x24aa412c82512cd 0x2a02495cb4f014e) (w 0x3400c49678d46 0xb2639582c88033 0x10fa540c9391815 0x310c2f940b7816e)) (q (w 0x1ed2686c6db076a 0x5123dac00d002e 0x4c3db4d0d9a1a 0x226a3dbc00d002e) (w 0x2f72687c70f0e1a 0xef45384d1184a2 0x2f02689cc0b14e3 0x8a43b64d159a22))) (q (q (w 0x345e3a682bd02ae 0x6600b80130031 0x16d40cc85e50ad5 0x18dc31c85689a33) (w 0x199430b82cf1526 0xc2c56386fd0cb2 0xcd43f984e90e1a 0x18e605f87df02e2)) (q (w 0x55c68dc05906fd 0x33f43a88bc119be 0x1d4605c80bf169e 0x1c9c2b98d171889) (w 0x2a5c48c82511a22 0x13ac4c985290ea2 0x10ec0128b4f09de 0x105c21e80bf0172))))) (q (q (q (q (w 0x1e740d485828ea3 0x18b435d83750cae 0xc942fb82270c5e 0xc2c15c85730dfa) (w 0x15cc62282bd0eda 0x20441288d1117b2 0x1d4440e870f051a 0x1f7c0b88639104e)) (q (w 0x23c440780bf0172 0x207c21e843b004a 0x13a420b882d1056 0x55a3a8cb4f18ce) (w 0x17942b64cfd8452 0x1d4268bc5b50332 0x2f0467247518532 0x215c20b89191a22))) (q (q (w 0x1da2672c8f11062 0x2e9a67ec74d19fa 0x105c27784eb19ca 0x2a7c6054ba790da) (w 0x1b1a672c64b0912 0x1b1e1348c4503ce 0x46c1888669056d 0x8040ed85c714b2)) (q (w 0xae415e82c30ed2 0x24344318ce50d8e 0x34443f18727066e 0x246405f80b904a2) (w 0xcd40128d17126e 0x215c27484170876 0x218443687fb1026 0x2e9c42f88690e16)))) (q (q (q (w 0x1b1e3a8886f18ce 0x1e740d485fd0b05 0x1aec68945fd989a 0x17f62fe86570912) (w 0x17f41c1838509f9 0x2e4012857304a2 0x105c6888bc10f5a 0x1c9c62282bd0ed2)) (q (w 0x24641288d1117b2 0x9447888310172 0x105c5d386c70876 0x1d44633886d10ae) (w 0x5c3c1438591d2 0xe8431545fd801a 0x1cbc4138c5307de 0x2e468886390e4e))) (q (q (w 0x10ec01288f1101e 0xc2c37e85f7087a 0x2d3c20b881f1022 0x13a438486ab060a) (w 0x319c1c2829909d6 0xb8c26a88f8860b 0xa5440780bf0fbe 0x207c40e867d087a)) (q (w 0x319c1828299082e 0xa644164305870a 0xc645a54305860a 0x1b4231cc2d507df) (w 0xc640ed46bb9782 0x344435d843c8d8f 0x13bc27589371232 0x1aee1828857082e))))))))) (q (q (q (q (q (q (q (q (w 0x19f457186351551 0x1aac36b86d90cb2 0xeac36946358a8a 0x2e3c4da865914ce) (w 0x1aac18c8bcd1176 0x25342a2863505ae 0x1b4605f87e3167e 0x3bc04682b3029d)) (q (w 0x10f405986d08567 0x1aec67f885f126e 0xe1418287fb10de 0x3452182c4e9082e) (w 0x10c5e24385882e 0x1b4632782688d77 0x5fa3a8c5ad1715 0x30bc41545798af2))) (q (q (w 0x3941af845e91d3 0x29662a68560929b 0x305a571c3191699 0x1bf25a6c68d0632) (w 0x9d44a34b8b8bee 0x56c0b187d2974f 0x241414b88128fa7 0x1c1431c8ac2978b)) (q (w 0x1a140cd87508c73 0x1c1c16b86349587 0x8c411d81da8c6b 0x305e1478848979b) (w 0x1c9c4e882a91a05 0xe14136843f004e 0x1d2c20b8d1104a2 0x1d2e14c88408553)))) (q (q (q (w 0x504038811b03b5 0x1f8a633c2d7028a 0xaa448c4ce58532 0x13bc55e84a50f26) (w 0xc142548481169e 0x305c40e4d13926e 0x1eb45e0843e982f 0x120460584fd073e)) (q (w 0x1e9c15487a289fb 0x344424084fd19a2 0xa6442f47a3882e 0x344c3d6c81d0f4f) (w 0x5ec0b987e299a3 0xde401f84fc9a27 0x204a27ecb050702 0x29ae415881114d6))) (q (q (w 0x30d268ac0b91889 0x39c49887210586 0x13f421c833d067e 0x12045a78c0b077a) (w 0xf0422f80e30962 0x344429184811816 0x24645a784b1082e 0x39e6688305126e)) (q (w 0x1e8a27ec5790cad 0x3344291830501ce 0x39e49b8919169e 0x1d4c32b85570329) (w 0x340c39787210f3e 0x9c15d812d0582 0x12d4498826b087e 0x9445a780e7017e))))) (q (q (q (q (w 0x105c49b89191a22 0x76a073c3050902 0x21ba096c313061a 0xc3641683058532) (w 0x20b42bcc28f10a9 0x1e8e19e86a88f3f 0x1bda42ac6611379 0x13245334c3587ae)) (q (w 0x105c5eb843a99a3 0x18dc316882697af 0x89c32c8b250bee 0x301419288f90b92) (w 0x20ac3ef870905c6 0x2f5c24b84a70952 0x39c409830b02ca 0x155c1538656980b))) (q (q (w 0x1e8c5fe42a78e5e 0x3012354c6a906ae 0x147c53347a38532 0x39c5eb4bfd8a2e) (w 0x129c20b86a897af 0x20c420b8d1108b6 0x125c253886d178a 0x2d3c5eb80e71232)) (q (w 0x2b1415346a98f46 0xa9e21f826d04d6 0x1e8e4088289101d 0x2da5e2c119043d) (w 0x128420b835719be 0x195c2ab84ba816f 0x10fc22d86bd093e 0x24c41358a07087a)))) (q (q (q (w 0x1af635487ac8977 0x2440a284d30025 0xc940ed823d03de 0xf7c167811b023a) (w 0x24fc571814b0dfa 0x1f7c38785110616 0x195a048c7f31026 0x25d466f8c4d0d42)) (q (w 0x116c1ab8cf90876 0x24641288d110e4e 0x2e45a780e7082e 0x18d20f7c9370182) (w 0x218c2888b3f1132 0x344c14c87fb10da 0x24422d835d19ca 0x344c0f788d101c2))) (q (q (w 0x39c20b80b3017e 0x24635e89370d52 0x105c48c82510975 0x2d3c49b86a901ce) (w 0xa9c0be41ef8122 0x10f421f802703ca 0x2344071893104d6 0x7bc48c82511a22)) (q (w 0x24dc07384170122 0x4c2fe4091969e 0x5f600987b481cf 0xc320f7c4a90fdd) (w 0x28bc0ed40918122 0x8240bf42a785ae 0x17f660889d10977 0x13f231ac16d1091)))))) (q (q (q (q (q (w 0x9f413f86e505f2 0x1aa60758bc489fb 0xcfc21f801d06f9 0x1ed619f8c568d7b) (w 0x1ed23f7c76302fd 0xb4c1394899864e 0x24fe1cd837885a7 0x1aa2571c6010dd5)) (q (w 0x127c67b46a9802a 0x2f1619484170d3e 0x30e25ebc79717e1 0xad634a8bc7056a) (w 0x76a5f8c1e704d1 0x21b2602c12d1342 0x2f1261cc71b0e2a 0xcf41938cdf04aa))) (q (q (w 0x3136300862c978b 0x2e4060872719f1 0x342262bc43f0876 0x2c6c2da85e10cfa) (w 0x315c24f8bc499bf 0x105c625869f1962 0x315e0f28194978b 0x195c3cb8c4918a1)) (q (w 0x1b9417b872d1726 0x9f43ae87630412 0x11641ae84fd04fe 0x13dc5a78251082e) (w 0x1ed449f838889fb 0x117c35e80e30e5e 0x2d3c20b8d1109fa 0x13dc27a89371232)))) (q (q (q (w 0x63c2b144fd8122 0x18243b487970b9e 0x308c17c82f70cae 0x9443d28ce90d4a) (w 0x1bba35ec7c7169e 0x32da3d2c96b18c6 0x83c3b4809903c2 0x1743d282f905ee)) (q (w 0x1af41cd83a50702 0x1d34399875d02b2 0x1c9c39087250e72 0x94421f80c1070a) (w 0x2445e2835d1896 0x105c6888907016e 0x2d3c49b88d101c6 0x1cbc5eb40999232))) (q (q (w 0x56619f833d0f6a 0x244625835d0132 0x2d3c20b8d1104a2 0x24dc46880e3120e) (w 0xaa43c940999232 0x26455e84a50932 0x105c6888c4b016e 0x38c4838091169e)) (q (w 0x13f448c893711a2 0x13d427b87b48133 0x2d3c688843b0122 0x105c04c843d0172) (w 0x241a05bc9371232 0x10ec21e80b719d6 0x105c68882510132 0x246449b8091169e))))) (q (q (q (q (w 0x26611f83248123 0x24441182971075 0x195c128887e816f 0x2dc2df84170b82) (w 0x1e6401b40918122 0x9444140378ada 0x7a416440b7803a 0x664306420f8422)) (q (w 0xb2630985888553 0x19121cdc50f0f95 0x15c51e43a58c32 0x18363f78abc89fb) (w 0x2c6a30cc39d06f1 0x16d42b546bd8e2a 0x1c1c4e447338bc2 0x1e964d6899e8e73))) (q (q (w 0x170a3dac4a718c9 0x15aa3e5c56b075e 0xeac5c847ef97ce 0x313243fc7ff0da6) (w 0x77c31649079516 0x15fe0d4857e935b 0x5a5c8c5d118d1 0x7da5e2c4c309a6)) (q (w 0xf8c5874bd786a2 0x2f9e2a88732961f 0x2992624c5f70821 0x186c1b84c4d86ba) (w 0x53c5ed870098a3 0x1964332856e97b7 0x31960d3827e98c7 0x31a613f82090f01)))) (q (q (q (w 0xa1a4d0c3111341 0xad60d982b50626 0x4fa189c4030a91 0x1d7c6294cb7823a) (w 0x30ce0d58c3299cb 0xad2624c3551891 0x24423542b58d2a 0x136026828699d7)) (q (w 0xdfa67bc1e50eed 0x3bc3d74d0387ea 0x147c0be4d0981d6 0xb5c36b4d1d8a2e) (w 0x334626e8cd09a3f 0x20260c187331011 0x22ea5b3cb670601 0xf6e35586f907b6))) (q (q (w 0x69245dc5e90601 0x22ec4934d2183e6 0xb845df48bb9712 0x15ac01a8bc306a2) (w 0x19f42f085a90ad2 0x2efc1a84b898aa2 0x19f45bc4bc38346 0x31d630e8c7496f3)) (q (w 0x2f9a691c61d0b11 0xb745e14be78336 0x17845c4856b0ad2 0x209c40f867d0aa2) (w 0x169414c85931656 0x11ac67584310b4e 0x169c14c88269713 0x33ac2358b890e2e))))))) (q (q (q (q (q (q (w 0xb841808c749713 0xbfc04c4bc394a6 0x33ae2cb882098eb 0x2d6a41dcb491075) (w 0x184c5294b5b8a1e 0x2b5c11f4d258c82 0x13042688a6695af 0xeb457987ce9a4f)) (q (w 0x15a40ce8351074e 0x178433e85510e66 0x167c434886110c6 0x164c3fd85a70b4a) (w 0x269469147cf9026 0x1f3a691c68d03b6 0x2e2443580910862 0x169404847cf9312))) (q (q (w 0x34a64c48b8910d6 0x1544695c59f10c5 0x1784409819b0ad6 0x2442c98d2910c2) (w 0x1a044c48b8910d6 0x187c2c447cf8f9e 0x1abc53381db134a 0x26963fd86630d5a)) (q (w 0x1f3c696c5a710d1 0x26245c4886b0122 0x34be11886428f9f 0xeb41d38ad30c26) (w 0x1ccc2b4819d06a2 0x218c3f185510552 0x1784409859f13da 0x164c3fd843119ea)))) (q (q (q (w 0x1f3c4c4886b0122 0x34a4430867d1062 0x21ac0488d2d1712 0x218a399c9891712) (w 0x16942cf886117ce 0x1a044c4886b0122 0x34b45c488130e66 0x26245c4886b0122)) (q (w 0x1f3e2f481da8e67 0x27b62f481ed0c81 0x15aa501c2371405 0x31225c4cc7103e6) (w 0xc443634be7834e 0x2cd62d48b348d8f 0x31c2311c6231391 0x1ffa4e4c6d30cd6))) (q (q (w 0xf6c3114d298756 0x34c615682ec8c47 0x286a694cd290da5 0x17ec6434d338c3a) (w 0x26ee06889ba990f 0x104a530c02f14c1 0x144c60744138cee 0x31f62378c7c981f)) (q (w 0x2b0233cc6790d35 0x168c606469b8e0e 0x28463878a109583 0x20225fac71517e9) (w 0xcac44048098312 0xb9e28e82e69103 0xaca061cb4f0185 0x16ec5c842b3801e))))) (q (q (q (q (w 0x30362dd8c909723 0x9da643c5bd190d 0x56c10f42778d3e 0x25f60d4897c843f) (w 0x17f2563c30b158d 0xbdc55f40038006 0x269633589a48bfb 0x562194c32919d1)) (q (w 0x19f44044159864e 0x300e2cc8c029013 0xaca4edc2c513b5 0x31c35442b38722) (w 0x2b1e3868ac68d53 0x1f3a194caab0651 0x1f3e36b86d90d5e 0x130443f4c9185ae))) (q (q (w 0x19bc1434ce98d5a 0x14141cd4d358cc6 0x4b45208c048737 0x29065318926825b) (w 0x317a531c11d0295 0x1940884d378432 0x16be38885ae9a73 0x207a388cceb103d)) (q (w 0x2f9c3774ceb8b4a 0x25ce278897318f6 0x150a63dc3a706a1 0x31c269dc4c10a0a) (w 0x34f62a88b3503e6 0x34fe5e681d71a45 0x228a6a0c1210929 0x2cc10f48a38b3e)))) (q (q (q (w 0x317c0e08806843f 0x178433e8b350e0a 0x201e2cf88388383 0x225241cc59f1099) (w 0x296c0ed484d8b4a 0x228a44ac68105aa 0x169c42848a38b4a 0x20fe2d3883e94b7)) (q (w 0x20f233dc7130cf5 0x135c073483d9532 0x136c5af4d43898a 0x35165e188f896bf) (w 0x8ce19282331159 0x19fc35587fd11cd 0x22b612782868ffb 0x351e38a87051141))) (q (q (w 0x35262878087029d 0x21c0a783cf0145 0x17b41a485709a97 0x85c0ed4d4d8cfe) (w 0x6cc34a87cc842f 0x1f360438a668367 0x13d420e86a50915 0xaec160876c8917)) (q (w 0x2b141a089408577 0x2b043c949418322 0x202e22e880b083a 0xa1a030c06119d9) (w 0x9aa676c94b04b6 0x2f9c48f4d4f84a6 0x275e06689d6923f 0x29a43008c1b0425)))))) (q (q (q (q (q (w 0x1dd439582f90416 0x323c4b281330596 0x13c467785a707e6 0x13c446a89728eeb) (w 0x9fc022846092e7 0x136c68f404581ca 0xf442c84be78cfe 0x35462d3862a9a3f)) (q (w 0xe540098017065d 0x33726a9c34f0692 0x33761c0837f0672 0x1c4c23b86791001) (w 0x11de33b84770b5e 0x346a33bc2af05d9 0x1cec062467987ee 0x346e5a787210e77))) (q (q (w 0x355668d802304d1 0x319a639c41f18e5 0x27e45524d5782ba 0x1172552cc2d0a62) (w 0x24ae68d892b083e 0xdb42c883df00a9 0x356613a891880ab 0xde4207835500c1)) (q (w 0xacc2a083e3074e 0x20404e4061866a 0x270434e8be09ab7 0xc6c46f49c18dda) (w 0xc6e62a86db189e 0x1ebc46fc2990f05 0x31562b982ba97c3 0x21844e08ac505f2)))) (q (q (q (w 0x31cc0098d53075e 0x184274850f0a0a 0x11e4266867f169e 0x944432803901a6) (w 0x21a42d380b31006 0xaec102832880c3 0x1f642b9872f10f6 0x13a46ad8c7308b6)) (q (w 0xed41cb831b0756 0x1b6c56280130b92 0x19c4212886100aa 0x1d44333866d082a) (w 0x62c15c8061088e 0x219412889311006 0x2464497886f10d2 0x4245a78299036a))) (q (q (w 0x34c5f08039020e 0x11e405980c901aa 0x26a02ac67f099a 0xc7c530840f0106) (w 0x1b5c6158bb514a6 0x2a6400986ad084a 0xa7c38c854917de 0x41c5f0801100aa)) (q (w 0x11e4266867f0212 0x356406980d50192 0x152454c839a80ab 0x21ac0bd871916fe) (w 0x15623c84cd00aa 0x1c644008bef1aa5 0x1334088802b0f5e 0x294421284271632))))) (q (q (q (q (w 0x1c6414f406188f2 0x1242dc856508a2 0x1334088806100c6 0x294433886671632) (w 0x356402a816708f2 0x2dfc41e85488093 0x15641888350e32 0x1260248479099a)) (q (w 0x9fc00681a71a3d 0x210468483a704a2 0x13a41aa8b7f0a82 0x59c070845d08be) (w 0x10543338b19099a 0x11e452884250ce2 0x1540248d590206 0x1263d684cd08f2))) (q (q (w 0xe54199832f1769 0x100c009800d002e 0x13342a48bef0726 0x59c02ac71508f2) (w 0x2b32024c04900c3 0x17a463a40838ede 0x40e36b86d90d5e 0x2ed2084c0490f59)) (q (w 0x2a64336831b86a6 0x41c2d5854910fe 0x19ec266871301aa 0x11ec2d7868908ee) (w 0x41e084829d0cfe 0x2062084c67d1669 0x41c14ec85b0532 0x136c554431f8e66)))) (q (q (q (w 0xa3c428432981a6 0x114621288a68737 0x111a23bc0bb1589 0x159633f84c5084a) (w 0x22ea2d7c2c10f01 0x24ec37e467b9786 0x39c6a1851711f2 0xc2c5b18af50cfe)) (q (w 0xe52389c2990d13 0xc2c5b187130726 0x484176471395ea 0x131424a87fd0dae) (w 0x2d8c37d8a670cce 0x2ff41f78be70cfe 0xbb63fd86ab15ea 0xcd441ac3e318d9))) (q (q (w 0x2cc22681ed0c8a 0x27b415c85931006 0x17a430a892711ba 0xc4426281db14ce) (w 0x2ff41f782ed17a6 0x19fc38987fb10c6 0x1c4e57a86ab04c2 0x20941f786911a39)) (q (w 0x5f241ec30b14a6 0x20f447c84c5051a 0xc2c5b18af50cfe 0x1fdc228839482fb) (w 0x2d8c0be81870312 0x1c4c57a867f0616 0x210418b82ec82fb 0x5f6130871302fa)))))))) (q (q (q (q (q (q (q (w 0x6140c4898f0b21 0x2bd45fe41858022 0x1aac5a981850cf6 0x19fc229868d0c1e) (w 0x16a469e417d82fa 0x57c08141858bc2 0x31620c3c67f09b6 0x19ac1e783cd0566)) (q (w 0x17a436a86450cc6 0x59419282ff060e 0x1a220c4c611051a 0xf3e14c82b38fe6) (w 0x53a228c3eb194d 0x2146a58147091e 0x76c28b83ee891f 0xb8416887f50032))) (q (q (w 0x19161858b6305ba 0x641ca82930d11 0x2d8c32288f9098a 0x66185867f15ea) (w 0x2b64533831116c5 0xb8418088248623 0x337c3568d528c8b 0x31942c6467b9636)) (q (w 0x1ffc1d784488e27 0x1fd6355867f11ce 0xc62b88031089d 0xb44529823f0749) (w 0x20962818b52874b 0x21223e7ca530f9d 0xb8c0c3483d8516 0x131426b87c2830f)))) (q (q (q (w 0x2e840ed47c38cf6 0x19ac35782a9179a 0x294a424c5b50bc2 0x2d5243dc2451742) (w 0xcc18d48bb8612 0x19ea18dc4cd0cfe 0x5ec46b48499092 0x1aac69488d788f2)) (q (w 0x1fd249dc4cd0cfe 0x263e266847901ae 0x5c4f6c3331769 0x1f446a98395001a) (w 0x133423c8b7f0a06 0x19da3e8cbb70bda 0x10945c688fb13d2 0x11e433f84cd1252))) (q (q (w 0x4c19784468cef 0x3540648a99072a 0x20042a48ce90cda 0x19fc23c817b10fe) (w 0x5ec5f74801899a 0x188445d487f88f2 0x22ec3f98a529177 0x22ee33f84cd1252)) (q (w 0x2e3c46e88fb1a61 0x2fbc29f817307a2 0x1642530c50d08f2 0x187e30f81b906da) (w 0x19fc46b87d11a51 0x2c9246bc6ab099a 0x113c3338c030bee 0x2aa633f88030166))))) (q (q (q (q (w 0x256a566c4cd10fd 0x19fc3558d2908f2 0xbd45c5495b899a 0x16b46914ad99402) (w 0x133443f8800964b 0xc6e336831a9003 0xc6a04fc09f0fa9 0x133433f8d291532)) (q (w 0x2d8e1ca83328637 0x4ec6988c4f0c45 0x133433f89290ffa 0xff428785468277) (w 0x2dfe17b876c8c47 0x2352159c2b31025 0x286451688cb04f2 0x114c41689df1743))) (q (q (w 0x2f9e2cb881d179b 0x14b41f583e50711 0x2a9409381310916 0x9a4011872f0e4e) (w 0x1146398b4f1006 0x9243ea412784a2 0x350c297818902aa 0x49c15c8103092e)) (q (w 0x208c3f9867f0fbe 0x204c4ef818702ca 0x208422987f3105a 0x40c18f88968207) (w 0x204a081c26117ce 0xc7e4088187851a 0x24dc40f82b30206 0xace1fa87d88207)))) (q (q (q (w 0x2a961f584ad0a65 0x204c3f986891059 0x2d4c1e788628d13 0x2ff431c4be78d56) (w 0x18e657a89050ff6 0x13145fe83ef0621 0x1fec57a86ab0c72 0xe9200cc2610032)) (q (w 0xcd46a98593106a 0x61401889c91042 0x19b435682e105ba 0x19fc58d89350cd6) (w 0x20820c2c7f30bc2 0x19240c48593179a 0x9242008811074a 0x14bc0aa87d5051a))) (q (q (w 0x13c40c284971a86 0x2d7c3ef86890dbe 0x178433f87f31026 0x7e403e41038206) (w 0xb7463841858142 0x2c6c49a866b05c2 0x8dc0ed41898bc2 0x40e081881c83f3)) (q (w 0x20845548bfb14d5 0x20b440783011a8a 0x207c3f988271026 0xebc15c867f0d6e) (w 0x2bda11bc1fb0be6 0x1f7c0aa87d5047a 0x204c17182d114a6 0x8dc188c1530fe6)))))) (q (q (q (q (q (w 0x7ec2f983b50756 0x2140b480a0846f 0xb4452987d5047a 0x1fcc41388131336) (w 0x17cc1da83ab09e2 0xed4188823703f6 0x8de0fd85f30756 0x16242c381b906e1)) (q (w 0x281452988210b72 0x114c3f988271026 0x20b427886e90bee 0x1b4c331866b0d3a) (w 0x1a6433f823711ce 0x8dc16e8812846f 0x5dc03e42378206 0x1f541f1823d0112))) (q (q (w 0x1fcc1c5899b0a62 0xf342dc85868623 0x1f5411e808900fa 0x1f7c188815302aa) (w 0x2d7c1708a531042 0x1fcc4138813140a 0x1ba42fb84f10716 0x198c34c882d09e2)) (q (w 0x1aac357869d0cd6 0x19fc1c587ff0d96 0x2d8211bc103046e 0x1f2184c3090c42) (w 0xf8c3ea823d0112 0x14bc296815302aa 0xb84529830913be 0x204c6a187df05a2)))) (q (q (q (w 0x136c24b84530fe6 0x22611b807d89ae 0x297211bc15314d9 0xf8c1fc87d502d2) (w 0x7c40fe82370a66 0xecc24b8d430be6 0x209c33f892711f2 0x5de0bb823283e3)) (q (w 0x54c0aa83290fbd 0x19fc0bb87d51336 0x1bb417a88270fe6 0x20b433f86d70d3a) (w 0x32e422981f113be 0x209c40981f1105a 0x7c633686d482ef 0x226081808902ed))) (q (q (w 0x9a405a89ad1889 0x94440183650bee 0x25942748a6b0dfa 0x2cb403e88e70b92) (w 0x2f0c3ef880f1042 0x20b417182dd16ce 0x20543f988271026 0x40c15c85530d6e)) (q (w 0x102c0c241778112 0x1f447385ed0612 0x5543ea823d010a 0xb8c1688a530fbe) (w 0x40c3f98813105a 0x1f60bb81530112 0xc920bbcc731a35 0x1bf40b485f71672))))) (q (q (q (q (w 0x14bc1fc84e90faa 0x147c5c541698a66 0x5a411b82270c5a 0xf6c3468821165a) (w 0x23e42e484971a86 0x204c4168b67124e 0x1f433f87f3104e 0x246203ec0890206)) (q (w 0xb743ef880f024e 0x13c4411881305c6 0x193446541698572 0x5a403e4185940a) (w 0x40c27889b882d3 0xbfc66d41fd80fa 0x1b642e485ef0c62 0x169c1f98c8f092e))) (q (q (w 0x40c41381530fe6 0x7f40b4807d0112 0x19fc2b3407d9026 0x33c30f80e68113) (w 0x22444a86630d5a 0x15443f9867f0dae 0x1f603e881c8113 0x1dd2067c823024d)) (q (w 0x208c12880cf0582 0x246422989df105a 0x1c5c41387090d6e 0x24dc291807d1026) (w 0x2d943368a7e819f 0x34c0b887f9028a 0x1f7c17184db0cfe 0x1f44098717019e)))) (q (q (q (w 0x30c425e41038a46 0x136c3fc8b6482d3 0x2e6c6398cca83fb 0x8cc47180448467) (w 0x8ce6398b9b0e5e 0x117a11bcaab117d 0x277c4b242d1883e 0x1c5c41384530e12)) (q (w 0xc26291807d1026 0xc4637482110c11 0x892194c64d11aa 0x8f43c180850372) (w 0x46c3f989bb1aae 0x25a0dcc2e30282 0x15cc03f822b00b6 0x6043ce87370ed2))) (q (q (w 0x94417b8657065a 0x6e43ea891918e6 0x1a944a282f513ae 0x208c5a78553083a) (w 0x61441083f31536 0x514035845313be 0x1c244168c8f092e 0x148c03e8717104e)) (q (w 0x203c171815301a6 0x355a035c813052a 0xbd4082807f891e 0x114c20a88d513d2) (w 0x25e069882d0fe6 0x1174070831d00fd 0x15c04a87d5012e 0xe7c3188883044e))))))) (q (q (q (q (q (q (w 0xd7c03581690746 0x293c43e85f70c02 0x33c3ef82e301a6 0x323c54d83f3092e) (w 0x1c5c41689df104e 0x1fcc41188130e12 0x19fc39984530d6e 0x54c081852300fa)) (q (w 0xca2035cb4f0612 0x76a03fc78f0f8a 0x17242f7862b1662 0x25e3558b4d0d1a) (w 0x33e4098717104d 0x148c03e87171665 0x1182035c06b1026 0x232c1ae86510d76))) (q (q (w 0x30042de842080fb 0x232c0d48651083a 0xa6403541039432 0x6e638b83ce820b) (w 0x4c609981311005 0x4ce4b283f30a5a 0x1dd2115c0bb1281 0x9444988803031e)) (q (w 0x8cc4328388847b 0x127429883e5185a 0x8ac43043098a5e 0x355440143098612) (w 0x49469882ec8653 0x200c13480231a36 0x1ccc3fe86d70572 0x1aac12882610cfe)))) (q (q (q (w 0x2bd45fe8be6874b 0xfac1f28103079f 0x2d3c1d284970a5a 0x1140828c730c4e) (w 0x414437870504a2 0x21bc00c88308207 0x21ba00cc103020a 0x6608280190e0a)) (q (w 0x1f64069822f18cd 0x125c3e987fb0fc6 0x40c18489368207 0x4145a7806b07ea) (w 0x8be29883e30a5e 0x31cc1158c55024d 0xc2612880451556 0x191c042808f0819))) (q (q (w 0x6c430985e7044a 0x136c6488af30462 0xbd417c83090fc6 0x218443185b112e6) (w 0x1ac291867f0ff6 0x1d43d740859742 0xb5c153814513ae 0x136c3fd81b50362)) (q (w 0x18ec637887c874b 0xb5c66a43db87c6 0xfe62fb86330c26 0xfac1f2841d00fd) (w 0x10441aa887d08b6 0x136c06983a507f2 0x25cc17c83090fc6 0x218443180850b62))))) (q (q (q (q (w 0x1ac33f8ba10ff6 0x2aac3138105169e 0x24dc11781530032 0x25941cd40199232) (w 0x1fe117801900d6 0x24da042c3571015 0x3432099c8690266 0x9ac43782b90d56)) (q (w 0x218443286b7047a 0x2dc68d422f84a2 0x2dc1178936816f 0x1f8c069887d06be) (w 0x125c63981530e66 0x4cc43483f30a5a 0x41400c807f0cfe 0x1c5c5c040199232))) (q (q (w 0x270417c82ba80ff 0x23fc41881270176 0x1e3c1c4823300fe 0x178414b8bb1046e) (w 0x2d3c39986b70b6a 0xf8c4b28c2d0aa6 0x127424b853107ca 0x414434422f8a5e)) (q (w 0x1ac4b2867f045e 0xb0449c42338032 0x17dc09386ef1846 0xf943248643155a) (w 0x4c429683e307d6 0x21943ec8831048e 0x16d42f08297020a 0x2d3c03586b70c4e)))) (q (q (q (w 0x49e11981550032 0x49e09381050265 0x49c03581050205 0x14bc29883f507c6) (w 0xf6c69782a68267 0x2bcc1d282a907f2 0x23fc5d088630aa2 0x1adc3f184db01a6)) (q (w 0x16d40a9867f0e66 0x1ac31388090bc2 0x154c0938133020a 0xa6443442338032) (w 0x16b41548d22847b 0x218c08d886f0aa2 0x7941ae81410eea 0x200c498887d0572))) (q (q (w 0xfcc05b84db01a6 0x21a43fd87e310ca 0x1adc1288045020a 0x54c639867f0e66) (w 0x6409381330466 0x6648c893700d6 0xf8c1e88c770cf5 0x1c5c122807f0c82)) (q (w 0x32fa03fc5e10b6a 0xf439340b781c6 0x200c05a8cdd024f 0x9fc13e82090b5e) (w 0x13c45528c53016e 0x4ce12884eb09de 0xb5c2a68b4d10c5 0x1f8c0b481fd155e)))))) (q (q (q (q (q (w 0x1fec43287330d6e 0xfcc29986ab10c2 0x8ac09941fd90d2 0x34c0ad81fc8267) (w 0x21a41f981330fc6 0x13ac27784e9169e 0x21bc4308865126e 0x64278806b0532)) (q (w 0x6a455784208267 0xf3c4df8c030a9a 0x21bc09986270e0a 0x2d3c14c886510c2) (w 0x6427584ef09e2 0x300c457413380d6 0x16f466c41fd8b7a 0x834588422b8b76))) (q (q (w 0x7f460189bf0ece 0x34c42218d1683fb 0x136c176892702fa 0x1adc47f8aad10de) (w 0x13c4035867f0e66 0x178431382610aa6 0x64035807f02fb 0x841a3407f8266)) (q (w 0x9fa119c37f06f2 0x8cc22c835d0bea 0x1d9c3c287c1183e 0x13ac27784f118a6) (w 0x16b451c42a787e6 0x9fc43181a70aa2 0xde41aa845906ba 0xa9a15dc39f0532)))) (q (q (q (w 0x14cc15d8c1f0b7a 0x1ccc35b823d07e6 0x154c27584ef169e 0x94403f84f1060a) (w 0x24dc099801900d6 0x1ac14c891280ff 0x1e14629407f80fe 0x329c0fe41338466)) (q (w 0x6e4431886106ba 0x2d3c313870516a6 0x13ac27784f109d2 0x1aac00c807f0a52) (w 0x1c9c05b82d083fb 0xde41a0833918a6 0x218a119c35d06ca 0x254c3b342bb8532))) (q (q (w 0x5fc380875d0bee 0x9fc13e820905ea 0x29bc274845906be 0xc093827e85a3) (w 0xce4629875f016e 0xb441bc837f0682 0x29bc11982bb0d1a 0x13ac2778b4f047a)) (q (w 0x1fc294806b0d56 0x49e0fe82510032 0x1ac093829910c1 0xf44e74127926e) (w 0x107c68241fd929a 0x5f60dc817c8467 0x17439a82330e49 0xa9c1d08631012a))))) (q (q (q (q (w 0x840be823d14de 0xd741b2837906fe 0x2d3c03587330d6e 0x154c00c807f0a52) (w 0x1c4a0bec251024e 0x25a0dcc35508b2 0xcd43a885690306 0x1a3411e81b906f2)) (q (w 0xaec2a885ad0382 0x13a4035867f02fa 0x49c00c807f0a52 0x1aa03fc93704a2) (w 0x64278807f060a 0x94419440199232 0x25e2cf801880ff 0x2182093c5a71189))) (q (q (w 0x1ac0e0817d8b4a 0x8bc08141838032 0x19fc2d283f510c2 0xf8c297801900d6) (w 0x60c43784f10a62 0x218c42085a710d2 0x40e00c8097020a 0x60e1d583a70ad1)) (q (w 0x25e04b82bb00d5 0x41600c810502f9 0xae40978b650fc5 0x2694128893104d2) (w 0x62c1a482991062 0x154459a82a90ad2 0x164c33f81050bc2 0x1ac00c810311e2)))) (q (q (q (w 0x25e035874b012e 0x1faa081c5a50fcd 0xa6469641058b4e 0x6604b801900d6) (w 0x1aa04bc59f1169 0x218200cc019051e 0x2072035c8690b42 0x20720dcc01900c2)) (q (w 0x5b440941c18032 0x24ec626882c845f 0x8ce4138719103e 0x150c41684e90309) (w 0x5ec43f84790fa2 0x8cc38c8827099a 0x7040dc88211026 0xcd420a8bb4830b))) (q (q (w 0xf8c27483791196 0x5ec23c85490a86 0x1f420dcc35d099a 0x19dc53341c19176) (w 0x24a43fe85ed14c2 0x8ce266867f176e 0x152454c8d3b0f6d 0x13340bd887f08f2)) (q (w 0x199c09d8548854f 0x21cc3fa898f1a52 0x133433f86ab0e0e 0xaee21289b48277) (w 0x1e9a0e0c1c10465 0x184168c1850032 0xc2638c880085db 0x218409d8c4d10dd)))))))))) (q (q (q (q (q (w 0x11e4176830910d2 0xfc4315413b85a2 0xc265268a3485db 0x2ebc33d887b11fd) (w 0x16d42a986b7099a 0xca631388090bc2 0x22843e1887b151d 0x16d433f832910be)) (q (w 0x189c4048d470bc2 0x133442486bc8653 0xca21a0c6271012 0x643d643298e66) (w 0xe8656688d68737 0xca41cd83050466 0x61409d801919fe 0x19dc6a98b188467))) (q (q (w 0x24a4383847914c2 0x2edc2f784cd0cfe 0x354c1ca89ec8653 0x19dc06480d50026) (w 0x1c1c23c832914c2 0x17b4266867f1252 0x160a194cbb70bde 0xd021d2ca0104f2)) (q (w 0x17e41d243cf99ea 0x4ec1e7835d047a 0xb441198019030a 0x6e638c81b8847b) (w 0x21a211ec23d1231 0x4ec1e78c7f0372 0xb4411e8019030a 0x1c541a0413b8466)))) (q (q (q (w 0x4ee2cf813a830b 0x225c4318719054d 0x256a09dc13b0032 0x27542c441b98e0e) (w 0x21423042338b0e 0x1840dc8048810b 0xe6c09d80190d32 0x19b449088128093)) (q (w 0xe6c02484cd11f6 0x18414b804880c3 0x1863678b888093 0x346a02fc05f15f5) (w 0x34040e040a7814e 0x12409d8019020e 0x17b42f780888373 0x204c38c82dd0db2))) (q (q (w 0x1241cd81b9099a 0xca408340898276 0x6e6024813b0032 0x41c0dc87090741) (w 0x2240c2813b0032 0x22414b839b0092 0x12614d88128033 0xbdc37640899052)) (q (w 0x123426f41078d4e 0x4f41d4853b0277 0x8aa0c2c0a5028a 0x1b120dcc8b707e6) (w 0x1c1c5e941c1894e 0x2d6c026814e8457 0x1c545fb81670ce6 0x3dc34b8473123a))))) (q (q (q (q (w 0x8f63088a54809b 0x11b2153c65f08c5 0x258c21e42d1882a 0x33e42518d1a8653) (w 0xd065a787270f26 0xe6e28284bf0a81 0x6f21d0c65b10a9 0xe962c4858700a6)) (q (w 0x2a8a1e7c70715dd 0x150a1edc33d0b32 0xdca1f8c4c102ce 0x6442e43f996e6) (w 0x1a3c508440d90b6 0x17a417086d88823 0x108600c881885c3 0x206a246c33d1545))) (q (q (w 0xb040ca448f8e66 0x123e2478818893b 0x12f61e6801306e5 0x136e26084d101cd) (w 0x1c642a384bd1905 0x11cc26884c102f6 0x159c28384da8acf 0x141c1b48c828acf)) (q (w 0x136e239856709b6 0xae41718a371005 0x159c51f80e68acf 0x150c280871917de) (w 0x206438c817b08e6 0x136c407828d1022 0x136a2b3c43109b7 0xcbc60e44db899a)))) (q (w 0x1eac0098017072a 0x103a197c4051852 0xcbc40c80551532 0x31042a18bef0a02) (w 0x5ec38c856709b6 0x2ac29508e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1324114371378864147),(2,1805979735667294212),(4,1040455223477985427),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,139102516093015),(20,66498889919009148548333701),(22,98967322140813),(24,332154806985943009991273135773549839351976),(25,9003002018649834406021),(27,5111761501465224958596606862622853),(33,468430992672219143),(34,423386197420032007),(36,2039976),(38,76473450434700799683051703),(42,1139534415212847272),(47,792721505079361671),(48,5213205739551393018564695593222312),(53,1080989267780378729),(54,62871226962404877431611528),(62,10847153946333620658230),(63,25389656068923176257732614),(65,277332120402588641210264829996),(66,279806489139381418887819214852),(68,1376376),(72,66527433515093),(75,1144040757646008425),(76,633898145016045481903791554720),(79,62870636630557474967060496),(83,3099179117818564100100),(87,100067639189659),(91,14647106643980540108804),(97,1918587496001439842308),(103,141304224088176),(110,1148557007496159389),(115,119860593524904),(125,999917878961954963),(129,1026906485068472348),(130,1080949680596918300),(131,69825297080375),(132,9335137998565105508516),(147,1144046255204147305),(150,549700692145365843807141281937),(152,418865005472260125),(153,144297005566904261862805316873531551170626),(157,9298167940976408625307),(168,67103426624814250410000526),(172,21103644621068987272914609235778748422),(180,2515281262251981731506388558430236),(187,232759024621528827622867386372),(190,125357211459689),(191,1324114368627269638),(192,218259904036963),(193,9003056068993060839629),(194,343040685466027991641699281211697637982344),(195,1499304),(196,5192923329948073403046525343899816),(201,1315079681447600132),(202,1315106069726666756),(210,810742502202318980),(214,32038674285319895036256262),(215,1751951388109856789),(217,70126220951341721758015622),(220,131948576833633),(222,819750800968704134),(223,1035927981531652230),(224,563017030140862524),(231,1806001728584532012),(235,633898146676441616215547707565),(237,102266259734690),(247,9371648620262064889941),(248,9445872510601273172156),(250,604186074244249544311061151885),(251,623995533130310267332200071364),(252,8892168410377017901201),(254,391843405627465735),(261,30239925592079),(263,274855635860932423614562992156),(267,860289795288826018),(271,67103500285673813031698453),(277,5172640922157921110978816971751586),(279,15100870817),(281,74357719601440902302318798),(283,17046528094),(286,74357830281905344760897734),(287,1085473625552068770),(293,1080969475564830864),(294,131956429430928),(303,71335183677927803335647252),(315,38388006882171852031696951),(320,30239858483222),(321,126456656355462),(334,1736788),(339,9076901588234093125830),(340,9335097462319832473769),(345,105562780737617),(346,628946084029577244384978870422),(349,1148538865957118109),(356,74357830281905344559308966),(358,869298644079460514),(359,869298643609600157),(360,9076798001593164415059),(361,604169449632427742867517317268),(362,1139514621721690274),(363,1139514621251829917),(364,1135012671898681500),(368,9445872508950931841197),(371,9408979020803177095330),(374,4169459615997977272337),(376,8301953676907440742550),(377,68010194893611054185111712),(383,106115691282594),(384,1148524020670759074),(386,17047036030),(388,463918594536169494),(390,2080894),(391,631423777755100320911433457798),(392,906210496653181138927253831743),(393,77380144799410672119685280),(397,633901773527669425848832401617),(399,1376310),(404,414377898989232148),(406,216060880781411),(408,896305396087570564),(409,950348591616016516),(416,2535563671855190644012429787316228),(417,68726255427661),(419,11953940565911115702276),(424,116561924366468),(425,125358017388676),(434,468430991934283783),(435,12027736550504854511622),(440,117661570228358),(441,126457663250566),(450,123615875171906914477318165),(452,15053020595190753755202),(455,932334193106534532),(457,9445872508950864920789),(461,8302021240249244057760),(464,1103486374928408733),(466,609138438975003871658447847592),(482,38387453479846891496267846),(484,9445872513898734330044),(487,631425893449107672498691563726),(493,59380540940373),(503,1153061708514443439),(504,9445872500154973249752),(508,609136020754362200886062203079),(509,2271892347914856037619194541916176),(518,1139528366354800724),(520,1148555359034204353),(521,1148557009912176828),(528,1139503072822354004),(535,981902380739747986),(548,990910679573102740),(552,468429893093924934),(562,999917878962077846),(565,120),(571,454892702778236933),(578,76473007717346079250292900),(581,572007736318550042),(582,486445941273698389),(583,139102583947432),(584,9002997515050206584980),(590,88255274455431388474875908),(605,1324114369768120326),(606,1035947775090065607),(624,1135030266232471708),(625,5111771402567281864138860839272596),(627,67102983767830900373586054),(638,617055278336606225),(639,311992929939422362203222278210),(656,74357940935341590908985522),(679,213861857525859),(687,37783101313563761207377956),(690,1139531116745236676),(694,1062977070777794724),(697,1823994134176776196),(700,139649319157814),(703,4058752127208773836847),(709,468429892288651341),(711,563007134804615245),(737,1135039063399170220),(738,631419243840446821342454792354),(739,1148555905367113890),(748,13429788193594314358860),(749,13429734148748914294828),(750,13429788193594314162220),(751,13429788191944442740780),(757,314470321470415540720478142508),(766,69826370822199),(773,9335097462319832735908),(774,17614339990118186069326309215617474566),(780,490949539155984452),(785,9445818456959042052256),(786,1144046262788145326),(794,869294794445946934),(798,633898146713231507827038060704),(799,77380144857964065217847501),(802,77078356160951919358484642),(828,508963937195270151),(835,120960709206197),(837,9335174030110970544343),(845,9408979023553701355727),(852,999920074294010003),(858,74357940935341591244529847),(860,37782953708079925550268453),(862,9335178533710396661980),(867,140200551743650),(872,67623992074276),(876,1153060608667254972),(878,9408812373322977894598),(894,1153061708313116862),(895,131401304367238),(897,68725181653069),(904,1035953269896061033),(912,1751936540138848260),(913,8191210140627708854419),(914,1769950938648330244),(915,1787965337157812228),(916,414377898519330836),(917,1751958533056086060),(918,1769972931565568044),(919,1842008532686258180),(920,3984965149813551693844),(921,16979255381),(924,9408979023553500029118),(925,14315051718961883398148),(926,3252501),(928,3252503),(932,3318043),(935,3318049),(938,3219749),(939,3252517),(941,3350821),(943,3252519),(945,3350823),(946,14352044320389790793794),(947,14499618272979467206722),(948,1783483730447679532),(949,14794766178158820032578),(950,1819512527466643500),(951,1842030525603495980),(953,3350833),(955,37480611392548597035008028),(957,3350845),(960,4649056922774018572332),(961,92368775725188),(962,3252549),(964,3252551),(965,3318087),(967,14942340130748496445506),(968,2150158273189152981948456065581074),(969,14610298737421724516418),(970,1026940575633997924),(971,224307217989731),(972,138554573168781),(973,468427692728123400),(974,222108194734179),(975,17046683702),(977,11274731572),(978,37783101313563761207640132),(982,1835104),(983,105562915258500),(984,1144034165945630846),(985,1080983771162443888),(986,4686035998007800537143),(987,1035947774888738918),(996,3837377668281373466660),(997,5111771407403501709985382514655396),(998,981896881838891151),(999,633901773675301922483341738146),(1001,10804756496),(1005,131951059804241),(1015,604184865318429938479120285828),(1016,32040223829836485148057604),(1020,594282856124500891624589729940),(1022,9445881522747256512685),(1025,32989040254996),(1026,117109263868038),(1027,1035926878462746676),(1030,1144039658134085701),(1035,1144039658134380649),(1042,77380661420846272550281435),(1049,1026920778719633462),(1051,1026919679208005684),(1052,1035927977974374454),(1053,6641377364520427208759),(1054,1008912430745255990),(1055,1080962874736451636),(1057,1026937271394050132),(1062,1026943868463816800),(1068,77380144799411771899838671),(1075,1315079681447600149),(1080,9408924968811891458255),(1083,1135032458745421929),(1088,32039670540121858879045636),(1089,508963939007627272),(1091,69823657410009289765077124),(1100,32039855016569794759639046),(1102,8191340745016902598798),(1105,126459139006569),(1107,77078356151936474907336882),(1109,382843355748802580),(1110,9076653868810755031091),(1116,1148538315999994054),(1120,122609976574144),(1125,56631157776466),(1126,463924093772251215),(1127,69827377741886),(1128,51682885672982),(1129,563009333223923780),(1130,69825297276990),(1132,936835043887792261),(1133,572019281995743291),(1134,1153061708313116883),(1135,106112671072388),(1136,9445746394417134698656),(1138,34088551882774),(1139,9445881522748330311893),(1140,16912449590),(1141,9408852906269715611798),(1142,17114521813),(1143,9445872512251077689564),(1144,181),(1145,495453140528439366),(1146,12080980020),(1147,1474612),(1150,119308286689364),(1152,12950091770787864870978),(1153,9408979022454189686972),(1155,4686022496006420889647),(1156,262470492037476332793191841836),(1157,1148541614803321025),(1158,77380661380308377741394082),(1159,9408663724294946341006),(1160,468429892288667684),(1162,1572918),(1163,1581110),(1164,54),(1165,69827377872990),(1166,135255031472338),(1167,574473998380395573308752715798),(1169,47834460618772),(1170,69827377872958),(1171,9445881522748867313852),(1173,232759024621524324023240015876),(1174,3173137230899041058820),(1175,1277980),(1176,30240126828564),(1177,999885439275024526),(1178,9445872508951536042172),(1179,52),(1180,2576128490155799620174094440783916),(1182,544992186539229222),(1183,468425493705179204),(1184,468429890140667909),(1185,14362878038),(1186,69825498669118),(1187,442420),(1188,9445872508950931939516),(1189,1148522920622260386),(1190,47834259185671),(1191,8302007697010540576904),(1192,1013428677844189334),(1194,1139534415481462938),(1195,77380587521269540660576461),(1196,46733808001044),(1198,563017030140600349),(1199,69827377725500),(1200,562979093835186205),(1202,62128917299232),(1203,563003834994483255),(1204,2271904730338006202848682145497134),(1205,34088551882790),(1206,9445881522749001547998),(1207,139102919516317),(1208,32989040255012),(1210,55531511914578),(1211,108308070047826),(1212,307042076661112988414421516332),(1213,8560320698775009263749),(1214,468430989786751023),(1215,3984965149814021595204),(1216,69827377856604),(1217,76473634987712128990462130),(1218,414377900465627165),(1219,436895898602479645),(1220,249),(1221,9445881521099734106327),(1222,125357211164741),(1224,9445602264932790042685),(1225,62128917282848),(1226,9445818464106941382829),(1227,127006479278134),(1228,30240126844950),(1230,55531511914516),(1231,563017031214735452),(1232,9408839379524223475862),(1233,563017029805252677),(1235,508963939007643716),(1236,1026926274331451412),(1237,563012082338537504),(1239,68725651431484),(1240,563003285440069692),(1241,508962288934977606),(1243,73753035317191154129543332),(1246,9224227824150620029085),(1249,436895898602676292),(1250,436900846605959197),(1251,9002984003701568995476),(1253,9002984002601855197205),(1254,1080969470195515424),(1256,47832917008403),(1257,47833453846550),(1260,62870636653085369849487502),(1261,68725181423645),(1262,562980193548083220),(1263,1144031964371361887),(1264,1148553160883421371),(1265,594278926303732229409510375560),(1266,53332421550148),(1267,999885439006564494),(1269,8117553784115428565140),(1271,562996686356914205),(1272,1026926274331451474),(1273,1013431976379195575),(1274,563017031214342189),(1275,9298023808193998979227),(1276,572010485097168925),(1277,864776898751209525),(1278,67626274054214),(1279,572025877857533981),(1281,8892267488468502978696),(1282,572024230469492830),(1283,562996688168853533),(1284,1121523316177813670),(1285,901257829432703996034072281156),(1286,74357239914028594649227462),(1287,68010194790013415992754316),(1289,1026926273861664788),(1290,572010485097603104),(1291,1153061709319692478),(1292,468430992404308006),(1293,8781695141208258961583),(1294,414377900465856583),(1295,9445746394416664543327),(1296,77380144799408473029337248),(1297,77380144799408472357863581),(1298,77379554476576516559077533),(1299,563017031214735420),(1300,972894630654935133),(1301,68726725238869),(1302,56631157776406),(1303,8117414171977224265876),(1304,9445872513900143747260),(1305,8855473099851636269140),(1306,56630687973398),(1309,108308875313160),(1310,508963937061052424),(1312,77380661434362020106969276),(1313,7674638256168252801159),(1314,9445818464105330507885),(1315,495453140528439334),(1316,9445881522747390746814),(1317,1148550409084174481),(1320,9335065929974743187604),(1321,1139516821281816738),(1323,633902378211998707192077582498),(1324,468430992873914404),(1325,1080963974248079414),(1327,140204712845505),(1329,8191340761509778399382),(1330,572019281996062790),(1331,119860593524928),(1332,69822679752751),(1336,508966138500866127),(1337,4685981960860727042128),(1338,4612231016111619743829),(1339,16912310332),(1340,572025879736918076),(1341,17614096554156082120650568836170743836),(1342,15302434957),(1344,17614218290707897049534109230584750124),(1345,972895730905170070),(1346,68725651243067),(1347,68725651234845),(1348,9408965508355497582782),(1349,69827176046639),(1350,69825296998447),(1352,307042983687519092713074475052),(1353,9408924951217557602464),(1354,9408979023553701462238),(1355,68725651152941),(1357,69826572378191),(1358,122609976475774),(1359,468430992672809039),(1360,77380661380308928101482672),(1361,486445941273698372),(1362,53331481591837),(1363,468429892825489444),(1365,8523702366),(1366,141295700902000),(1368,9445881516150925017278),(1369,4501496501875354517541),(1370,4612172464368527114300),(1371,468427692862652424),(1372,108312969494662),(1373,5172638446277990141194655717916862),(1374,123314344747336099095494722),(1375,69826370846779),(1376,62129185644621),(1377,1040457421158785193),(1378,454892702778163205),(1379,77078097884006443927224477),(1380,2271899778577775274351287710793772),(1381,2271899778577775274351287710793789),(1383,76473450268042321884119180),(1384,9408947493957323702462),(1385,626471413061253001856599474333),(1386,1153061708313116865),(1387,633901773564567400001813487778),(1388,5192928275054083547768540738609174),(1389,108311090102342),(1390,633902378211985201893505482950),(1391,122408425186410819356295234),(1392,119688342092277903713206338),(1393,572024230469156911),(1394,4612194982366664065072),(1395,53332622442513),(1396,4501446951832817950743),(1397,3984965149814424215629),(1398,609136625549358428175966994566),(1400,572025879736934462),(1402,9445881522748665798861),(1404,8892267488468502978700),(1406,468427692862636064),(1407,1842000837849948164),(1408,563007134804754509),(1409,130307430326404),(1410,57180980633668),(1411,468430991464718404),(1412,4706088535477877643381044008779910),(1413,463901001544548359),(1414,468430992672694351),(1415,114912320618564),(1417,10847149425139122552871),(1418,572025878662783005),(1419,11275526276),(1421,9445872513900143747292),(1422,4990042280206309504228330138943636),(1423,1067410293070250052),(1424,9076798002144061571255),(1425,1080989266169765993),(1426,631419243951253386574278500514),(1427,7010550965915685666961),(1428,62129319985231),(1429,126455112474729),(1431,1139516821281767452),(1433,131952670613609),(1434,9003096605238333579428),(1435,9076770979996407218326),(1437,572019281391935567),(1438,307042983687519092713074475045),(1439,1139532214645293084),(1440,10810269458237556883522),(1441,55531042127892),(1442,52232909922324),(1443,75566940623003906559590578),(1444,549493036112338997),(1445,9445881516150320775343),(1446,1148555359436914863),(1447,67),(1448,8302034753247283642513),(1449,9445881521099398504670),(1450,9445881514501254799550),(1451,75323526398020),(1452,65287897892914877436575812),(1454,8523368657784919343254),(1457,65894242622850078675615876),(1460,2150175605558518084890695901233196),(1461,9076770979996205965462),(1462,8302007727800557535380),(1463,9002984002601856114836),(1464,572025879736934494),(1465,9076798002144061571207),(1466,1080994217999245484),(1467,999917878962151559),(1468,9335137996365948010660),(1469,139102651064477),(1470,1130525566757953671),(1471,122106193731488467680346156),(1473,77380661308244735987212496),(1474,9003002018649833898131),(1475,77380144857966262831538351),(1478,9408852908469007302810),(1479,1153061706366836926),(1480,309519165997544756919495245870),(1481,15053034108739421585474),(1482,9445746397715736690881),(1483,508967238012108817),(1484,9076798003793396162695),(1485,6308945987),(1486,72845344589573134576918664),(1487,1062977070777794597),(1489,972895727750643848),(1490,609136020754362200886062203014),(1491,1499188),(1492,83016819294246),(1493,1108005919353659542),(1494,9076798003793396162710),(1496,1148557009375502556),(1497,13503584177088541343783),(1500,423386197419933718),(1501,47834460635158),(1502,9408911461862038323398),(1503,1153060606586691772),(1504,15089819494550180372486),(1506,1013431426018943123),(1507,1040457421293019305),(1508,9335137998564367016093),(1509,30830043577577798159613956),(1511,131956831363177),(1512,10256777048639016419346),(1513,633901773896676362166604251298),(1514,563017029805056045),(1515,5111771407403501709985383521550468),(1516,563000534513369133),(1517,5172633493308612027649046307143830),(1518,391858251249369095),(1519,121510263562405),(1520,9798992004),(1521,490949539357368390),(1522,121502545199184),(1524,631423777755100336306609701014),(1525,572025879535558743),(1526,549493036716564530),(1527,9445746396616225054880),(1528,490925348289396781),(1529,116561924366501),(1530,9335137996365679403184),(1532,544758907139085345617897300116),(1535,33539064520742),(1536,495453140528414807),(1538,549700692219197857197966205078),(1539,54432000286740),(1540,1324087980348203017),(1541,311992929976338370547801489474),(1542,279807395833728110513388732462),(1543,1148538315932745878),(1544,47832447107091),(1545,563017029335531597),(1546,131956697145449),(1547,15033172022),(1548,563003286044188752),(1549,508963937866604583),(1550,1139534415213011140),(1551,20605326119329653072614739004164243522),(1552,8191327264454791561351),(1553,69826371084375),(1554,2576128491667288936085707345477676),(1555,544991085618315332),(1558,53332622811168),(1559,138549807513654),(1561,17614360195764928077432756408097587204),(1562,77380661420849020725223623),(1563,9335137999113049120900),(1564,141303419248764),(1565,508967238012510256),(1566,4058752127205888016406),(1567,572013781216305199),(1568,9445746396616157954241),(1569,8744747577974843482260),(1570,247607957346947703477347958790),(1571,4686022496006420889679),(1572,1044962118283944007),(1573,69824827506767),(1576,9408915964910768808070),(1577,119687567288493311217205314),(1579,1315106070867517444),(1581,73753182904656193365115084),(1582,1071983720276615337),(1583,1148550411634647206),(1584,9076870068535266394247),(1585,1112516666678870180),(1588,311992928758700120052307689494),(1589,122106119944511073196294188),(1590,468430991934488644),(1592,604186074354943536044875022504),(1593,51682885427219),(1596,8191336262859966857351),(1597,116562259910788),(1598,1139534415213011077),(1600,1472713363241877508),(1602,1652879341253935148),(1603,279808000370424893023302664236),(1604,69827377856572),(1605,508967238281003105),(1606,572010485164728400),(1607,572019281593335895),(1609,126457663250575),(1610,68723436593188),(1611,8302025743299115614368),(1612,69825901322327),(1613,1643872141999194156),(1614,15089936610131060293671),(1615,68726725271643),(1616,68726724976693),(1617,2150158270771006118243477641109550),(1618,508967238012370989),(1620,436895898468458528),(1621,32040297616812779986280454),(1622,4612235519711716900941),(1623,108308875436111),(1624,563017029469773901),(1625,1139540463197888669),(1626,135256373731543),(1627,8117553768722064375948),(1629,554003234286264358),(1630,4169432579004298559535),(1632,212945636320753039272520499204),(1633,31435797966661147397955637),(1634,119989023840511190087385094),(1635,90713400713236),(1636,508963938873499696),(1638,572025878461669447),(1639,572025877991931983),(1640,1139532215585603741),(1641,1765480327390117934),(1642,626471413061253009550160543838),(1643,68726724984891),(1648,66498484090646673965162644),(1649,7181320242),(1650,89162190343223924555874370),(1651,123315119627687931564097602),(1653,125355600846953),(1654,631423775873356776761120276630),(1655,69825297096763),(1656,1148550411634647238),(1657,262474119626695511910847709250),(1659,37480611392548597034950684),(1660,119688268305299409180672066),(1661,563000536124137532),(1662,980482667179396270340092207132),(1663,141304223744096),(1665,468427692258238472),(1667,9335097462319832662180),(1668,12886139012),(1669,9003096605238333579460),(1671,1157565304919687264),(1672,391858251249393671),(1673,15100813340),(1674,2028451430121335428689955502858246),(1675,1085493417432424617),(1676,9003096601389706879145),(1677,3099179116718851145732),(1680,851279296895164548),(1681,631419546256495266526410383522),(1682,42540427911505465924779328036943560866),(1683,1139534415615606976),(1685,126456723087465),(1686,131954281226345),(1688,7084410015749225414812),(1689,9408884439714383716527),(1690,1130507972356915350),(1691,9408924972111030116527),(1692,7969714098256210960517),(1695,2854842513474000280329566383196065650500247714),(1696,9224371956933029675195),(1697,1139532216055480488),(1700,8301967182756507205777),(1702,9335083949870810767524),(1703,32989308690452),(1704,544997684701659216),(1705,1031444175731146949),(1707,76472675441733133644497041),(1708,183),(1709,7674566190327542120583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152197c65911dd 0x14041f840558532 0xa9e32c82a6872b 0xfc627985ff0ddd) (w 0x31b215dc4c70575 0xda45de44058b3a 0x312422d440f8c36 0x273442f44db9236)) (q (w 0x1b6c355871c8acf 0x14c62f45998db2 0x5dc495405399e2 0x604574845c82ef) (w 0x8445c887690906 0x233c50281070bfe 0x11762e9869f1236 0x95c4b3845504f9))) (q (q (w 0x2b8c57881810eda 0x120449c87930f1e 0xe8c34f845d09ee 0x126c1c4445d8ba6) (w 0xcc419984628907 0x211c39988448b5f 0x17ce048885c8bd3 0x17d63b787bf0bbd)) (q (w 0x182635186a11721 0x151a084c5e10211 0x354c1a9461188e6 0x18861cf893e8c3f) (w 0x1b22319c90109f5 0x28b231cc449092e 0x156c31c464784f2 0x2c345834639866a)))) (q (q (q (w 0x1aac3828a308cef 0x1b6c2f687f88cf7 0x3302344c4dd1206 0x1a8e12880b90182) (w 0x1a3c1ec83df17d1 0x106c5e843df829e 0x1aee05c8cc48d5f 0x4400580150f5d)) (q (w 0x6ac1b085828d97 0x1b5e20d843c8d9f 0xf640a447138172 0x53a273c46509ce) (w 0x554573473787b2 0x1d461e683728e97 0x44005801511bd 0x1424308400b8d96))) (q (q (w 0x1dc411640118e1e 0x174446940158e5a 0x1c7c37c4611866e 0x1dc626784488d97) (w 0x150a3bac3a90a85 0x108c48e47a7897e 0x11cc07889508f57 0x1f0e28e846c8f5f)) (q (w 0x1892308c4b10c21 0x8762c68587043a 0x1b423e2c0b31451 0x1b464fa82c3031e) (w 0x2d0c2b182671569 0x241c48447d1867a 0x12dc25182bf058e 0x12de23c87708947))))) (q (q (q (q (w 0x1ac43598d3f1779 0x2d4c30785b10cd6 0x193422f47718e16 0x2e4416386c288bf) (w 0x128c51347e78ede 0x172c34f8981188e 0xc6728c728947 0x1fe6488843a8feb)) (q (w 0x1ffe1f584ab0a65 0x26a11ec3690479 0x12f204dc0a507a6 0x150c2a384bf0996) (w 0x1a4c1b48a0c87a7 0x202626583129003 0x1b22405c2f511c9 0x1aa22e9c2c70ba6))) (q (q (w 0x27dc0a246a982b6 0x31a413e480f827e 0x12de06984b69063 0x14ca41ac70b1541) (w 0x2db2381c4a70e06 0x34408848498692 0x3fc07c85ae90ab 0x282c5a140ff910e)) (q (w 0x21ce078846c8b5f 0x16562e585951545 0x21ee11a8a5315ad 0x8f2058c25d0161) (w 0x178c685423d8d26 0xdca43fcd5310fb 0x11b2443c8b91732 0x2c8244ac1010d2e)))) (q (q (q (w 0x14c1b848a18d2e 0x1d7425d405399e2 0x22de392827f04fa 0x1b7245dc6931239) (w 0x234e1e883cd11ba 0x2a442ee86071935 0xfc43008c0c8c0f 0x15742b081e70c0e)) (q (w 0x181e0218b0a87e3 0xf3a43dc71710f5 0x1a3c54a43cf8a12 0x270a46bc6150a32) (w 0x16a411e48dd866e 0xc4618886ec847b 0xf9437483c306f1 0xfc1b343c389e6))) (q (q (w 0x14b21b3c3790702 0x246a46fc4f307ca 0x257c15086c1041e 0x1e42107c69f119e) (w 0x2d72243c4870152 0x34c4a7479186de 0x23be0f2856291c7 0x32da47cc71b1011)) (q (w 0x1c3455848fb898e 0x93612683b691ff 0x25b2480c70515e9 0x1aac37d8bd30442) (w 0x15442d682a88443 0xbc1d883508553 0xcf42e587309207 0xab40f682168e63)))))) (q (q (q (q (q (w 0x7d60fa83b6842f 0xc4467782111909 0x1a7c27a8c23119e 0xd2c03783b6855b) (w 0x10fc32a826c80df 0xede21685208697 0x1b6a216c4291305 0x3645f0452189ae)) (q (w 0x14f436d40cb8196 0x3484242453d8daa 0x1bcc11086d5075a 0x17b4355867d0dea) (w 0x35346908520890b 0x12142c8836f085e 0x229c143894b0552 0x6ec14485510d2a))) (q (q (w 0x10be2f686ab0cfa 0x14f629e852108f9 0x15c423e83ad0455 0x16ac29e8d211a9a) (w 0x252c15484850b12 0xa242a88695062a 0x8ae2f686ab0cfa 0x16ac2c2873908f9)) (q (w 0x19f42a8856b1a9a 0x104c29e42a98bda 0x7cc59243158d56 0x8ac15483151a42) (w 0xa242a8869506de 0x8ae2f6867d0376 0x1b5429e86f108d9 0x1bc40a542a98d56)))) (q (q (q (w 0x15c409183ad0da6 0x4341548d2105d6 0x28242c885c5090a 0x19cc12d822b178e) (w 0xa242a88695085e 0x17b4355867d0376 0x61a079c0f30026 0x354c2b4422b978e)) (q (w 0xbae67681da8553 0x436091810d121d 0x43426c89e30499 0x6940f581d50be2) (w 0x12c0098289005a 0x2f84115804f00a2 0x1b2a086c4791aa6 0x16144a58d35051a))) (q (q (w 0x4342b8856f0be2 0x1a0c6a9847b08f2 0x4c0dd85510d2a 0x8ac028800b01e6) (w 0x2ccc41440f397c2 0x206c0488818821b 0x936086882903d7 0x8ac148836f01e6)) (q (w 0x542079c28f17c2 0xaa20a8c3170a22 0xa44126422b8d06 0x1544115828f06de) (w 0xbac5f080130be2 0x6ec00586951a66 0x37a126cbe100a2 0x1cc1da83b10062))))) (q (q (q (q (w 0x14dc29a8111013a 0x31ec04e40318a72 0x35340b185711206 0x92c018871f0bda) (w 0x19cc12d81db044a 0xa1c38086f90cc2 0x1a540d2894b1a6a 0x3cc00982890aa2)) (q (w 0xa3c148804f0096 0x6ec028828d0016 0xc6126858517c2 0x123a025c349091d) (w 0x12c2b88d210a42 0xa3c1b782890aa2 0x198400980310be2 0x1440dd8d35050e))) (q (q (w 0x1c7a025c69517c2 0x34d437c804b02a2 0xa34148804f0d2a 0x9342c281bb00a2) (w 0xc5c5f0803103aa 0x12e19e897e8063 0x37e06480d5071d 0x3ce25f84cb01cd)) (q (w 0x17846858bdf0211 0x19ac3598d2282a3 0x24f45d988f2834b 0x7563418b468377) (w 0x14bc298849b16d1 0x12ec13f4225985a 0xcec30c424b84fa 0x1db431085731302)))) (q (q (q (w 0x9ea126c6050bd6 0x115412b89670aee 0x274418484f5049a 0xd745a785bd119e) (w 0x1074126425b86ca 0xbdc3738c731196 0x16f41ae836504b6 0xe745f1424d969e)) (q (w 0x246a12dc6211302 0xa2646782878422 0x3522154c50b13e5 0x5ec008416b82d6) (w 0xbae28c88d28023 0x1482184c47911c5 0x1c5c3e743158cfe 0xcee28f83de862f))) (q (q (w 0x3fa1c7c5bb0be9 0x16f404140ff8d26 0x4b60ae812c8107 0x1820c4c7170311) (w 0x142c02640618d9a 0xed63558688809b 0x2c721efc33d0ff1 0x1684251441396d6)) (q (w 0x2165cd8084885f 0x22ca23dcb4f0d45 0x20ec42744858b3e 0x512251c5c10b7e) (w 0xb6016880f03e6 0x12ee3cc8c43101d 0xbd407088ad0cad 0x105c34f89251776))))))) (q (q (q (q (q (q (w 0x341988cf08a3f 0xcc63d880170026 0x190c2c482150749 0x1c2c35888248a43) (w 0x1a444a58a568a6b 0x171c10a85888a6f 0x1e5229cc68d0cd6 0xff420183310b4a)) (q (w 0x164c3078535132a 0x74e0e9870b0dbe 0x6fc14182850df5 0xac35885030396) (w 0x100c1a88007001a 0x345c0cc864907fa 0x2cac451823b0bca 0x1c2c2c981d103a6))) (q (q (w 0x2c2888536837f 0x10c404881bf0e16 0x33ac69b85c68397 0x183c3b88b530dfa) (w 0x1eda0e9c70b0016 0x1b1c37e42838b3e 0x6fc288870b0016 0x1fa2142c0910862)) (q (w 0x2c36343318b3e 0x24421881bf0a07 0x24c405f83308a6f 0x201c0908b8d0986) (w 0x228c595818b0336 0x185c0ed81cb1072 0x74c14286150506 0x6fc29b8a570cce)))) (q (q (q (w 0x24400585110862 0x1c58441218e16 0x15ac1a8802b0c6e 0x1964332812118c6) (w 0x2c2c9853714ae 0x228c59581cb0e16 0x10c40df851103a6 0xae14286170122)) (q (w 0x1c2c20181670a89 0x24c2090c5110056 0x66c4038283817e 0xeb4198856d0316) (w 0xac2f1812109a6 0x74c59588a31072 0x10c40df81cb0a22 0xc2015c0910b26))) (q (q (w 0x2f1c0d9800f000e 0x3e1c6838b0aa2 0x1bea018c5a71185 0x4864348d0f0602) (w 0x15b42b481990cb6 0x17c40d28120837f 0x15440058523037e 0x30545e785930d1a)) (q (w 0x2440158699021a 0x3452090c0910b4e 0xb9441f82511a22 0xae41578d2303ba) (w 0x4140b0813f028a 0x248c059843b096a 0x4340058593082e 0x30542a885530d32))))) (q (q (q (q (w 0x2d3c3998031179e 0xeb4048802b14b6 0x10c409083351206 0x43460a8bcf001e) (w 0x2442c9802b0d32 0x25dc561400f88a6 0x1a6408689db107e 0x48625a8bcf182a)) (q (w 0x248a007c511001d 0xddc08e84c3043e 0x1444007800b0f66 0x1ccc0188121020a) (w 0xd545de861b082e 0x2f3c60a85510b26 0x3842d380910056 0x24420b845b11a2))) (q (q (w 0x4c027889c834b 0x1a1416941bf86e2 0x2f8441f824f01b2 0x69c08c896b04f6) (w 0xf641b685890292 0xc640cc81bf0c36 0x58417882f50d8e 0x15441aa8bbb01c2)) (q (w 0x4141478a5b0d1a 0x13a420b80310242 0x30545e7800f034a 0x1ccc2c9800b021a) (w 0x244015869908a6 0x5260068be081b3 0xb4a0dfc11d0232 0x93c34280cb8196)))) (q (q (q (w 0xbd44b5827b107e 0x348c0cc81bf0296 0x43400585931342 0x2f3c60a85510d32) (w 0x1a140cd80ca8397 0x4341278251107e 0x72a065cc150d32 0x32c13f816101c2)) (q (w 0x69c0da81b10c36 0x296c06c858d177a 0x13a40908105051e 0x1a34018800f034a) (w 0x43460a8bcf0aa2 0x1a64399800b0056 0x3e0488593082e 0x1e3c67c81130915))) (q (q (w 0xbdc3ce81810e92 0x32c671827b0cae 0x105c0d381b11822 0x1a7c2ba85530016) (w 0x6cc52d8b4f020a 0x164c34c810d08a6 0xc45e78c150aa2 0x195a015c0910e66)) (q (w 0x1f2a06ccce319e6 0x7443428ac30336 0x36412880cb107e 0x296c01584db09ea) (w 0x164c22981b3169e 0x15442a9810d0016 0x4145e78575182a 0x1a7c65886990242)))))) (q (q (q (q (q (w 0x2443998031199e 0x66c3f7402b882e 0x32e2a886851586 0x94452d80fd0569) (w 0x20fc5a780d9049e 0x6d426d84f50196 0x32c4667802b000e 0x49c2a985750d3e)) (q (w 0x43460a8bcf0062 0x105c34c87330862 0x147a015c0910b26 0x317434a83550bee) (w 0x2f0449140fd978e 0x3f425183891132 0x136c6588ccf09ea 0x193c0488593082e))) (q (q (w 0x30bc5a782550ca6 0x32c0da80390e66 0x10c40488593000e 0x136c27a878e81fb) (w 0x44e32b879d1896 0x214c427869f1962 0x15e407e828f169e 0x2442c984170e66)) (q (w 0x3f60da85530aea 0x1a7c65884a30225 0x15d40488593082e 0x5644914113969e) (w 0x9443b183850006 0x48620b8c4b169e 0x1ec12384091485 0xa6403187ed101e)))) (q (q (q (w 0x2cc05f849702ce 0xd44491843b1a2e 0x1a941c48397066e 0x312c09087971692) (w 0x3c01584170862 0x2d3c2a98039000e 0x15d40898733117a 0x1c06581b50aa6)) (q (w 0x94421880910b26 0xc1400780fd04ea 0x10c406588f5001e 0x32e00380910b26) (w 0x36407ec251126d 0x127c27a82768227 0x32c434f84170226 0x2d3c20b8ccf0d3e))) (q (q (w 0x154c2ba87331056 0x208c44c41138196 0xc9c24f80d904aa 0xe42ba8923087a) (w 0x333c34f8cb10aa6 0x1e8c20b87331056 0x98c53b8388824f 0x1e5c188865709ea)) (q (w 0x49c5a78bc10f8e 0x32c466781130f46 0xac31384170d3e 0x154c01c8575001e) (w 0x20b439980cb1056 0x2182065c00f0196 0x20da089cceb0516 0x20cc0908127852e))))) (q (q (q (q (w 0x229443a83890226 0x32c401c85750b4a 0x136c27a8ccf0d3e 0x1ccc43b8593082e) (w 0x3c40b8ceb036a 0x33aa065c0cb0122 0x176a089c091024e 0xd043df898117aa)) (q (w 0x1a7c06080b91782 0xac3138113024f 0x205c667869f1962 0x105c3998877001e) (w 0x2442d28875114a 0x36405588988227 0x10f41bb849f1776 0x169465884171246))) (q (q (w 0x13d418840ab8122 0x2aa0acc7c70712 0x169445288750226 0x21dc34f8417199e) (w 0x15d404888170e66 0xa3c4194113801e 0x2446758113129a 0x253448c4113882e)) (q (w 0x6cc42741a5882e 0xc9c05541cb9046 0x105c667869f1246 0x74e007830c8157) (w 0x87e0558127126d 0x333c5a782970946 0x9d434f8cb1082e 0x9562a985750c4e)))) (q (q (q (w 0x49c4a342639026 0x114c13181cb0156 0x154c2ba86270b26 0x333c0488b4f0aa2) (w 0x98e34f8cb1082e 0x1e8c0d98293105d 0x114c0e580ab024e 0x154c2ba86270b26)) (q (w 0x333c0488b4f0aa2 0x98c34f8cb1082e 0x32c08981a504aa 0x2ae0e9800f0056) (w 0x32c40558823043d 0x105c0e9869f199e 0x6942a985750c4e 0x3c0158113169e))) (q (q (w 0x32e67381588157 0xa6439980ab10d9 0x2ae39980ab1056 0x25340908297100d) (w 0x32c443c80cb1656 0x105c66788af0d3e 0x2ac04b8733090a 0xac31380910b3e)) (q (w 0xa3c41c400f801e 0x2ac0488b2b001e 0x32240f38970801f 0x12e44c0402b8586) (w 0xe2434f8b910fce 0x1b12055c7650f42 0x32a2065c6a10902 0x3c42e411387d6)))))))) (q (q (q (q (q (q (q (w 0x20a090c86b10b6 0x17ac1088629077e 0x49e467891b0a5a 0x56615182a104f9) (w 0x696347850916e5 0x14820d9c0cd1709 0x1a4c0d1819b18f6 0x16a46858b350aa2)) (q (w 0x1dd447041a38d0a 0x2d1431941cb8a16 0xe2c5be8ba483a7 0x333210fc66d0cc6) (w 0xef448d42558782 0x174453d4263877e 0x1b14360815903d2 0x9de210882a82b3))) (q (q (w 0xa1610482110b05 0x1e9a147c15b14c5 0xea42a342938a0a 0xfe415342978a86) (w 0xabe15488528547 0x47608e84c30929 0xad643682991055 0x2bb41c5800717ad)) (q (w 0x7f2169c551043a 0x106c44c41fd8076 0xb96220843d0832 0x11cc076842b11d5) (w 0x2d0c1d188808603 0xfea182c33d0882 0x83a193c49f0962 0x122c297895f0252)))) (q (q (q (w 0xa22094c4f10936 0x32743e3420f89e2 0x17446438c008513 0x1b14364864b0d42) (w 0xce42c7838086db 0xdc61ab8ab68673 0x7e21bbc9d304f9 0x197c15141f98482)) (q (w 0xa8e1f285308483 0x1efc1c485db1455 0x18ac1f38764870b 0x1aac38f43bd9456) (w 0xfee0688d3887f3 0x12ac296839d0d81 0x26638b8098873b 0x2262204c6550d5d))) (q (q (w 0x13b45c840438086 0x116e3238a188843 0xfa61f484ef0a59 0x1cbc20f8a350fe9) (w 0x16941a34495816e 0xd7c0fe837e868f 0xd5416844a3892a 0xcea168c9b31686)) (q (w 0x1042258c0f10616 0x19c42a44118d62 0x12e607880ff053e 0x5226dc4730a81) (w 0x56315862f03c6 0x3084078873706e5 0xf6464944f588e6 0xb041df89388a3f))))) (q (q (q (q (w 0xe6440188d50dd2 0x261c220864d0832 0xe66254852d017e 0x223a1dfc2cd11ed) (w 0xb7447b45378b4a 0x14f61cf89a285bb 0x15e634686b10df5 0x1a9c12b82f70555)) (q (w 0xaae38a895684af 0x163e0888069053d 0x27aa2d5c04502ed 0x2c9c16745bd898e) (w 0x24e209ac15d026a 0x299a2dfc8d51676 0x2f822e2c68310fe 0x108c5288c7d0192))) (q (q (w 0x17d607a87908be3 0x24e208ec5050239 0x1a7c01588cf073a 0x6a453482128a0b) (w 0x185617c820b0c0a 0x5da30cc2bd1509 0x82461946378046 0x190e12888e504fe)) (q (w 0x191e34785131759 0x76c18585c7056d 0x52c1ee8146856f 0x19861628c8887bb) (w 0x1982339c335173d 0x328448446898b92 0x8fc1678a2e8d23 0x49a11ac15f046a)))) (q (q (q (w 0xafc0948981073a 0x12bc34f895f058e 0x129c25787e4824f 0xafe1db80168253) (w 0x298a163c5c318e1 0xd3400643b78a2e 0x145e2e5855e869b 0x4f20a6c1610299)) (q (w 0x172c3d2413b8276 0x3941af8460827b 0x157e00180c482c3 0x1a422e1c51d01fd) (w 0x10423d469193ea 0x11ee128827d04f6 0x4f439884350fa1 0xb9209ec5a30b96))) (q (q (w 0x1e5c0c08bc119f2 0x2d5234acb4f1692 0xfec37f46a38c36 0x3c42e1814f000e) (w 0xfee05f8802800f 0xc6e266831b0a91 0x145a2a4c0f11505 0x145e2e58ab50c72)) (q (w 0x1b6a2e1c0d30fbd 0x131421281d504e2 0xcf440c41d58d5a 0x18e620a843e84e3) (w 0x522006c00d16c5 0x2f1426181498026 0x5c0a446af89a6 0x52620a8800802f)))))) (q (q (q (q (q (w 0x1b2e42d873310b9 0x186e30d851912d9 0x2202006c0130019 0x97415f46cd9582) (w 0xafe19b893884bb 0x1b0e1618bf10d85 0x196c1538c350481 0x151c0b984e4854f)) (q (w 0xe2e1c8838b0a7e 0x39a0d9c4cf0365 0x14546a046d58a02 0x350c1e445158852) (w 0x1bc62fc8c8a8793 0x39a173c2e711ed 0x8bc14988f90c46 0x1bce6a984468c47))) (q (q (w 0x2a2c31746f581e6 0x12a459786d88dff 0x13a456a46d9892e 0x1cde52f882a8e63) (w 0x165640f83350b29 0x237c29684ed183d 0xf5c4b6473987e6 0xf5e34785190dba)) (q (w 0x19142898d5316e9 0x239c11087fd088e 0x108c1eb8d430792 0x6433f881b0d1e) (w 0x20a43f987090d56 0x23b441643c98536 0x31142ea87928a33 0x2d405d8bdd0e4e)))) (q (q (q (w 0x200c364864d0d42 0x9441628bd90d8a 0x23c447b83e9016b 0x208c40a80bb904e) (w 0xfa61e4882b095e 0x2d4362864d1199 0x2962350c4af058a 0x62c0cf881f0e22)) (q (w 0x23dc1668273056e 0x113424883350d42 0x2084333866909c6 0x1c345a98b4b0df6) (w 0x1fcc411881507d2 0xf2441581250a46 0x67e059829b1052 0x67c33686b109c5))) (q (q (w 0xc2c09285230166 0x277449b419f8792 0x67e1e4882b033e 0x196c37d870d07d1) (w 0x67e185819f0cb2 0x2d436283bb13f9 0x14b449b8273858a 0x206c0cf84e9056f)) (q (w 0xf2441584af0a32 0x67e4168823102a 0x20ac166c9db126d 0xb3439b43bb8e66) (w 0x20641dd881b0793 0x11f20cfc82d033e 0xf2421885230536 0x205435089368777))))) (q (q (q (q (w 0xa6c41482771046 0x1cc415b43c98776 0x1c341e488210c1e 0x9dc2578823102a) (w 0xa6c414881b0776 0x206c13b84af0176 0xa6c4148823102a 0xeec40c84710776)) (q (w 0x123a05dc82d033e 0x2b1a06ec0dd14be 0x209c34787df0fe6 0x3e4391419f8a3a) (w 0x1e0215bc30b0a3a 0x24c43ea847b0452 0x42c0c5818512e2 0xa540ff88f7021e))) (q (q (w 0x30ec31582270b92 0x77403c8b3307e6 0x88c00382cf03b6 0x208c3808bdb0bee) (w 0x189c34784530fe6 0x39c0a789a1033e 0x147418580f1051e 0x23b440c81710962)) (q (w 0x20b405d87df01ba 0x1e02003c29b1052 0x24c40ed847b0402 0xd342b8818b0342) (w 0x7a440f85c90f06 0x267c36088f718f2 0x1a7414a846d0382 0x1c32d866b0cda)))) (q (q (q (w 0x206414789a1094e 0x147425880f1056e 0x1fcc411830b11da 0x1a3c22980dd1056) (w 0x1f7c0b8882d033e 0x239449b40078176 0x56447f882680f3 0x9fc61e82511042)) (q (w 0x7a43c082090422 0x208c40a86c50d82 0x32f2085c82d0616 0x155c580410f8502) (w 0x1d641288bd9032a 0x15cc49b893118a6 0xdfc0108d1b016e 0x394071845906f2))) (q (q (w 0x20a40488823102a 0x2a5c3c040218536 0x42c30486c90c62 0xfcc0108079021e) (w 0x208c40a88271666 0xa6c41480dd1056 0x13a405d87df105a 0x1c40d84eb09de)) (q (w 0x26f411f8a928043 0xfbc3318669059e 0x13a4010870d158e 0x20b40af830b0fe6) (w 0x2912010c0bb0fbe 0xae416786c90c2e 0x1f543868a4b0492 0xf8c1f983f5104e))))))) (q (q (q (q (q (q (w 0x20ac3f980210a5a 0x20b405d87df01ba 0x200c31b82688043 0xae416d88f704a2) (w 0x2a4c069823480f3 0x20640af87f300f2 0x25aa03cc7df02c2 0x321c1038cab0f02)) (q (w 0xaf4161862b0c62 0xa5447b807f0d7e 0x1e44138b3307e6 0x208c40a8c7302c2) (w 0x1c40d829b1052 0x129c255849b092e 0x1f7c06e882b0042 0xdea03cc82d0176))) (q (q (w 0x7f41af84a3068e 0x39a085c7850002 0x23416781db19c2 0x2c5c0a789a10116) (w 0x42c24a801b0f06 0x314c1c480d30d52 0x1e427484ef0a4a 0x129c25588190576)) (q (w 0x57c01084970936 0x20ac003881b0616 0x205405d87df01ba 0xa6c41487f31046) (w 0xa344084007905a 0x1e00389168043 0x151c4858b8f0d5d 0xc2c28881750e1e)))) (q (q (q (w 0x206c00788fc80f3 0x1c40e807908e6 0x1e614d8829105a 0x20b400380111039) (w 0x207c2a581f68117 0x20842db85cb1802 0x111459986a30c5a 0x151426580f30886)) (q (w 0x1adc40c86270a8e 0x2ee414800f04ee 0x1c40e85111059 0x89c4c8836c81bb) (w 0x2a1c35180bb1042 0x3cc2fb8b330ba6 0x3742a286fd092e 0x189c416870f102a))) (q (q (w 0x9dc40c80790fbe 0x2074045881b001e 0xc2c14d8829000e 0x10440734079905a) (w 0x1c3c29d83a905d6 0x2074007881b00f2 0x20b414d8829000e 0x22c23985428117)) (q (w 0x20a4007881b0a12 0x1c40e870f0536 0x1c47e408b905a 0x242a06ec08b0177) (w 0x1c3c1858b8f01e6 0x37403c8007103a 0x8bc416808b1032 0x2ea03cc007103a))))) (q (q (q (q (w 0x207438786230862 0x1e4413882d000e 0x2e643a888b88117 0x288420180e70a6a) (w 0x1a3c239817b0022 0x2064007881b0a12 0x1c3c14d88290116 0x209c4168007103a)) (q (w 0xb7c03d400780f2 0xe340af85bd11f6 0x13dc17c80aa8023 0x246c49285fd195a) (w 0x8203cc69f1846 0x18a429684991272 0x205437686e90bfe 0x173c2e680071046))) (q (q (w 0x1a9437183f080f7 0x1dc3c1408b8d4e 0x15cc01c81bf0232 0x2a34484876d0772) (w 0x5140a0808b0c5e 0x156c0c880b30172 0x208c40a826904d6 0x1a9432785cf0b9a)) (q (w 0x261c3ef82e30d4e 0x125c415807b0c9a 0x168429881530a5a 0x1de14d8829000e) (w 0x1ddc3008a8d0c5d 0x1a9c2e7882300ee 0x168403d864d130e 0xfcc14d8829000e)))) (q (q (q (w 0x1ee02a881c80ef 0x20ac218848f00ee 0x1c64117831a80ef 0x4c4010408b88de) (w 0x14b45bd87df0157 0x22c40e83f312ca 0x1dc40c82771036 0xa6c41486270aa6)) (q (w 0x1baa03bc5cb1056 0x17e42be82f50c96 0xd5428f8821029e 0x3c423384650d26) (w 0x1c3138b3309d2 0x23da045c29b1052 0x14b424b86870156 0x108c1f9808b12ca))) (q (q (w 0x2dec3ef816508e2 0x2cac11e8cea8117 0x70456589808157 0x13b434f84a704b6) (w 0x1f0418840bb89e6 0x3761f285250ece 0x1d9c4b4875d00f9 0x42e18e881280fb)) (q (w 0x59c3d784f507a6 0x1eba0a0c4710a0e 0x506402814106e6 0x288407384d10625) (w 0x57e20182aa82b3 0x61630b8b870df1 0x67e1c88513110d 0x276403780810f05)))))) (q (q (q (q (q (w 0xb3c17781ed03f6 0x5146ab81190236 0x1be03987f3027e 0x46c0a18217028d) (w 0x356c050804703f2 0x36c06687830102 0x1cc3f98af900de 0x1be341887e808f)) (q (w 0xb82039c6010dfd 0xb1449b40818e2e 0x33606b88f68143 0x23da06bc68111ed) (w 0x66c47b40db8d0a 0x50e130829e827f 0x23da0cdc26105b1 0x98405741bf85d2))) (q (q (w 0x77616a88f6815f 0x1820f6c2611a61 0x984016406184c2 0x7d613081f4805b) (w 0x23da0fcc2610975 0x98425c41a38346 0x85e130858e83f7 0x23da113c261058d)) (q (w 0x98402341d583aa 0xd144ac8ac4808f 0x6bc054873a8453 0x67e239819e835f) (w 0x15b406d818b12c1 0x241c34842358ad2 0x1a7c2e58c471456 0x18ca11fc5a10686)))) (q (q (q (w 0x1d0c0744249878e 0x28ac623869084c3 0x2a2c651427f8d3e 0x311c3168c9f0542) (w 0x32b448d89251912 0xfe437e42818d3e 0x2d214ac68d0e02 0x9cc29640b5895e)) (q (w 0x1b142e080b509de 0x2d61628b4f095e 0x11bc21186830de5 0x2ee448f846084e7) (w 0x1e65f58078853f 0x1bda155c9391249 0xade34786b10a26 0x642f4828d0819))) (q (q (w 0xabc44942c788a6 0x1032157c88b113e 0xb3e146885b0552 0xe545f78bbf0c3d) (w 0x31f40b68a530e32 0x21042378c1d099a 0xb3c42288470fee 0x9da0b6c2af182e)) (q (w 0xb1c429886d0516 0x1ccc15a416d82da 0x1f5c52d8b968517 0xc94122824310a2) (w 0x1c643fb863514a6 0x23a4010883d051a 0x1f640b58d26848b 0x18bc1f183f70a8a))))) (q (q (q (q (w 0x1b2a157c8690b4e 0x40428582af009a 0x136a026c8410d96 0xfdc3ec816b1a4e) (w 0x21a42d3862f07c6 0x217c285804d1872 0x10c447486cb0202 0x91442f81671082)) (q (w 0xbe4102821102da 0x21a2026c2f50402 0x16942d388610b8a 0x7ea0b6c98910d6) (w 0x7ee23989890a16 0x8163b387a909f1 0x237c29680730841 0x169c4af82bd1302))) (q (q (w 0x25aa122c69f07e6 0x2172106c20d0422 0x109400642af9286 0x1994568400d884e) (w 0x4b609687d4858f 0x188a13bc28b04ed 0x204c23c82cf8e36 0x207458a812685ab)) (q (w 0x208c409800705aa 0x49e13b87df102a 0x33ac055806f01cd 0xc740a1406f9656) (w 0xf4c610814f019a 0x1ebc34981410a3e 0xaa448e850b01e2 0x11bc211869902ce)))) (q (q (q (w 0x90632c82408283 0x112c22486830b29 0x151c19188128553 0x28c0bc83ff0a1e) (w 0x151a16ac17907fe 0x2c5c287816b0216 0x5e41ff82d500ca 0x287c0934065810e)) (q (w 0x50440d83fd0e36 0x322422e80208217 0x209c21780a112be 0x204c003817b0216) (w 0x9dc40a88230fbe 0x32aa050c1411036 0x26644fa88e505ee 0xc2449b80e11232))) (q (q (w 0x101451e805700b2 0xfdc34f84b7066a 0x1c6c41383f700e6 0x1c0ba869f17de) (w 0x50440d82771046 0x28426780650faa 0xb3c40940659026 0x1960328b330143)) (q (w 0x1f7a085c683103d 0x246406980cd13ba 0x2cc0a0881b04ee 0x1a0c2dc821c824f) (w 0x208422586590cba 0xde4202800d06aa 0x49c2248335074e 0xf8c40980070dbe))))))))) (q (q (q (q (q (q (q (q (w 0x209c03280f30d32 0x50440d80a11666 0x8cc2fb8280824f 0x1a0c40f85b90b96) (w 0x112c41086590cba 0x1a6440a88230552 0x5ae40d8277104e 0x10bc15c8a0f0fbd)) (q (w 0x354c1d8881f0a2e 0x11240b58425001a 0x19407988151046 0x9dc0508b33104e) (w 0x3600381411036 0x2054411842f0b85 0x9dc0508827000e 0x28600681411036))) (q (q (w 0x1f7c066868903e9 0xd2437a867101a6 0xe34050881f0d06 0x206c13b806501e6) (w 0x3400381270282 0x49c0bd839a801b 0x204c032800d002e 0xfc397400d88f2)) (q (w 0x1364203804680cb 0x2860038812808f 0x141448c40cd8dbe 0x277c40a88231536) (w 0x20b413b881d08a6 0x167c22d807c81e7 0x41c3b6407d92d2 0xec02d89190ae6)))) (q (q (q (w 0xd3c008403b86e2 0x33ac341844f1aa6 0x107c23086c30076 0x312c1ab8655082a) (w 0x126c079807d0772 0x204c1fa8c8d092e 0x24dc40a88230126 0x233c1078beb01a6)) (q (w 0x277c416869f073a 0x9dc006881d08a6 0x23ec07081348023 0xd5c07384610b7a) (w 0x56c06987f30772 0x1b1415280828077 0x126c24588cb17aa 0x11c01d807d083a))) (q (q (w 0x24dc40a8823104e 0xe741078beb02b6 0x207446782f50d3e 0x3ca01dc277001a) (w 0x204c01d8c8f0936 0x277c416893704ee 0x1f54006881d08a6 0x463ef80cd0022)) (q (w 0x444098b15000d 0x3440e8277126e 0xee0378b328023 0x20b400888ed1035) (w 0x2b7c1438944808f 0x1ee43de8ac90e56 0x1f635f85db11be 0x42a041c20d0dd5))))) (q (q (q (q (w 0x8c0d7844b0d72 0x3254362826b092e 0x10c415e8cd704a6 0x206c238869f0846) (w 0x2c543ef80d30022 0x24e006881d008e 0x9a40c881af0d71 0x994675856081e7)) (q (w 0xcd421880f30ca6 0x112c341881f0892 0x1f7c0698423092e 0x3ce008881b08e2) (w 0x17ac10883c312d1 0x2284274891b119e 0x9bc40185591022 0x322453c85d701e6))) (q (q (w 0x24c34f88151046 0x112419a849b0956 0x125c2258683103e 0x2c543ef80d30846) (w 0x11c4006881d008e 0x2fe2049c0111036 0x24c15c881302e2 0x206c2388423092e)) (q (w 0x2c543ef80d30022 0x24e006881d008e 0x15c1be8335138d 0x2dac08883550cb2) (w 0x39c03780f10a92 0x91426c84c7104e 0xae4409817117f2 0x11c406980930d8a)))) (q (q (q (w 0x4440d8423102a 0x11c58a87df0d3e 0x11e49b800d103a 0xee008803b1035) (w 0x206c0238b7b1055 0x1724539406f8022 0x1b6c03081d48127 0x154426286ad0726)) (q (w 0xec2f086930212 0x164c6758b331656 0x11c4023882b0cfe 0x51a01dc0111036) (w 0x11a4027816505fe 0x2c6c581404f81ea 0x48c0278663065e 0xcc0ec88050192))) (q (q (w 0x20418b844b088e 0x1bc33f84230fe6 0x209c23880cf0726 0x3440e88130116) (w 0x11c41580111036 0x4441aa8b56801b 0xcd407881650a92 0x146c5bb80df138e)) (q (w 0xec409800d1a86 0x4440d87f308e2 0x224023882b0cfe 0x462cd86f0801b) (w 0xb7417189870fbd 0x207400885c90db6 0x281434e864d00aa 0x3440c829b1052)))))) (q (q (q (q (q (w 0x20ac33e88131036 0x3440c8b710516 0xce336891c8023 0x150c51084030da9) (w 0x1c6c0bd84731882 0x15d459581eb0077 0x20a40068011104e 0x2042023c8130536)) (q (w 0xa343ef82dd0732 0x17840678bc9126a 0x3440c88151046 0x1f2027c813104e) (w 0x26041ce82a103d2 0x1a7c46781c1094e 0x1bc027882a80df 0x44023804f903a))) (q (q (w 0x3440c88151046 0x39a008c0a10aa6 0x183c29a870b0c7e 0x3c40d823d0b52) (w 0x2624414800d1032 0xee01d8812808f 0x3440c800f1036 0x208c02789891052)) (q (w 0x3440c8553102a 0x3062027c0a10c4e 0xa43ef408187e6 0x105449b8321140e) (w 0x247407880ff0a86 0x11cc409817b0a16 0x1a4c3f98081103a 0x13c413810d03d6)))) (q (q (q (w 0x2624414800d1032 0x362014c0111042 0x1b6c66a869d0bfe 0x7840ef89708103) (w 0x18c42ff820d1212 0xb8c04085c90c56 0x261c29687df0932 0x41c40e83f311ba)) (q (w 0x2054411800700aa 0x20a4006881903d6 0x22aa040c2511312 0x10d42df893103ca) (w 0xfcc29684a50866 0x154040881d0832 0x20544118813000e 0x209c08681eb0aa6))) (q (q (w 0x20a40068819009e 0x20ac33e80111312 0x4618f89370052 0xa6413810d134d) (w 0x54c32a8ba9029d 0x2ffc484870311ba 0x286c183821b1022 0x7a440a88230402)) (q (w 0x129c4c0869f0382 0x69c0068819000e 0xa342a88589074a 0x39c4f587de809f) (w 0x110411e80b3025e 0x1c0c19b882702a6 0xbe449c8b91072e 0x13c2fb89250bfa))))) (q (q (q (q (w 0xae40f4828d1022 0x13b427989810382 0x129c40980070d3e 0x13a440a88231056) (w 0x3440c86930022 0x17241cb8c5a809f 0x4341f98d51183e 0x62427684f3104e)) (q (w 0x442a98815000e 0x19f435b800d1052 0x17642d38c3a8103 0x1d944bc87b903c6) (w 0x15ac01a8351072e 0x22e2a985c90ad2 0x204a06fc3f31aa1 0x154402785f70102))) (q (q (w 0x1842cc40819312 0xe940ed8ba70bde 0x88418782950432 0x1fcc41680071762) (w 0x19f44c4801109d2 0x1862a8858918c2 0x2fc5d381a30051 0x1aa43ef84a90882)) (q (w 0x15a42b583351572 0xd54630867d09d2 0x20400885510b0e 0x20644c48693009e) (w 0x9ec4084029801a 0x93c0ed86e71436 0x10b4356851501be 0x17b42f080e7104e)))) (q (q (q (w 0x18401485c90bde 0x161c2c48369034e 0x148c027867d0102 0x1a4c2a880110fe6) (w 0x204a014c9891052 0x28ac124404f80aa 0x13c415825b0502 0x114c00888151046)) (q (w 0x209c08685c9103a 0x1864c4800d1032 0x18441680331699 0x2074349801109d2) (w 0x180413f4033837a 0x39a030c25b0502 0x17bc2f681db0d6a 0x20634985510fe6))) (q (q (w 0x812079c3e70c55 0x28ac308806114e2 0x2e9c50d80811056 0x208c413810d0066) (w 0x26242298011102a 0x3184014800d1032 0x161c1b483550b12 0xce2e486930aa2)) (q (w 0x154450d86b503b5 0x19bc08e40618d26 0x19d4249814c8103 0x6f410c821b0102) (w 0x10a425a87df00c2 0x20ac41680e71302 0x178402385e50bc6 0x13a43f985c90066))))))) (q (q (q (q (q (q (w 0x207400688190022 0x161c1b48c610052 0xce34985510b12 0xdf41fb8057013d) (w 0x86c413810d06f2 0x26240de8521042a 0x161c1aa858918c2 0x11c23980fa808f)) (q (w 0x240c01a8ab918f6 0xcc2b4856b066a 0x2074006801109d2 0x1a4c2a88c610052) (w 0x13a423988a08067 0x197c014881d0022 0x5d40a740358066 0x86c4cc881301c2))) (q (q (w 0xd440881bd0432 0x19f441589db0fbe 0x16240d3803301b6 0x154400884e918c2) (w 0x207400688190d26 0x22ec40e40338052 0x15aa01ac65f0052 0x3fc06881f9005a)) (q (w 0x1c307847302e6 0x4427487f3105a 0xcc014881d0aa2 0x276c3ef86b7006a) (w 0x89a016c00d1032 0x60c31d862503a2 0x5cc2a0854307a2 0x1f7c01686df08e6)))) (q (q (q (w 0x4427486b713b6 0x207400688190aa2 0xb601a80330052 0x2074016804f1055) (w 0x13c40e402d8052 0xda416940478052 0x2ae2027c693047a 0x53c2b4856b01f2)) (q (w 0xa041b782230b92 0x209c08682d30c4a 0x1a4c2a888151046 0x20ac2fb892505ea) (w 0x3436f804f1312 0xefc31e8544809f 0x8bc02786130e36 0x1fcc49282f51026))) (q (q (w 0xa440e801109d2 0x2e9c01a80330bee 0x284023882b005a 0xcb45f687668053) (w 0x9f4020817f0eba 0x2b8c1e380fd04f6 0x208c308869f124a 0x15d40088553102a)) (q (w 0x206401485a9104e 0x61c40880a1001a 0x306c30682e4805b 0x25ac23d83f309e6) (w 0x23944b5804100f6 0x208c016882b126e 0x15d42298011102a 0xa42c985a9104e))))) (q (q (q (q (w 0x2044050800d1032 0x2472016c813030e 0x1da40c08b49082a 0x208c02a882b0056) (w 0x204c37289371022 0xbdc17c80110d26 0x2840c38811005a 0x195a019c5750aa6)) (q (w 0xd9a01ac41b04b2 0x1cb419b80478f0e 0x30ec5c881e3183e 0xfcc27684f301be) (w 0xbe417b8033103a 0x61c408802d0dce 0x164c2d488270142 0x26242ba88290052))) (q (q (w 0x3440c88151046 0xa622980110aa6 0x220c00e809500b9 0x44c19b87350882) (w 0x78c60f872d094a 0x1b3c06f8c3b1722 0x167440a88231052 0x20641f988210bf2)) (q (w 0xa444088049001a 0x2541b0805c805b 0x11044418379003a 0x129419b81130e6a) (w 0x2e440f18c1f0e5a 0xb441480df1876 0x208c1f984ed09e6 0x16740068819102a)))) (q (q (q (w 0x1cb2016c8210bf2 0x1ea4317862b03c6 0x208c31984fb07da 0x17e42ce8453102a) (w 0xfdc5a887d48067 0x13e00884e907c6 0xbec36786bb126d 0x78c39687690efa)) (q (w 0x1bac027862f0c56 0x208c0198b450912 0x20742fc859d102a 0x20842a98011005a) (w 0xb600688190052 0x36c08b86bb0159 0x15a43a3823504f2 0x1da41c781ad0e4e))) (q (q (w 0xf437585c9039e 0x19442a5862b03c6 0xcd419f86530c96 0xf9c664858306fe) (w 0xe1c1e08b05153e 0x208c2db802d0706 0x154c0068819102a 0x17e42ce86270022)) (q (w 0xb602480291042 0xc7a019c8db1041 0x32ea019c03305ee 0xfcc02ec0731836) (w 0x18641085f90b3a 0x13c02ec5f900b9 0x18440e88210b3a 0xb60148033005a)))))) (q (q (q (q (q (w 0xc5a010c2f90041 0x84492882b0cfa 0x80401688270fe6 0x204c01488210c0a) (w 0xcdc1f583788043 0x13e23d88108067 0xae416e80bf0651 0x2f2449a86d90fbe)) (q (w 0x3440c8813019e 0x18601688270bc2 0x118c29f821f0979 0xcbc35684730cda) (w 0x18440e87150d7a 0x209c00884e90bc2 0x209a030c029005a 0x30a01dc02d0076))) (q (q (w 0x4bc00e857318d6 0x304c08983810836 0xb94564833707d6 0x2ec4c0836103d2) (w 0x13b427984a70382 0x207203dc69f0b3e 0x184415807b0076 0xb402488290042)) (q (w 0x3440c88151046 0xa441080110aa6 0x2a2c1018cba8043 0xb625284fe8053) (w 0x84050403b8932 0x207427880a08043 0x8440d8011001e 0x46044800d1032)))) (q (q (q (w 0x3440c82cd0fbd 0x18628f814e8043 0x206a040c3690f5d 0x3440c800f00aa) (w 0x844158813013f 0x2d02010c0491052 0x9c0ca8419066e 0x20840a48694815b)) (q (w 0xb9435d8769187e 0x125c2a988151046 0xee400688190022 0x10447240bb8d3e) (w 0x3c4178404192d6 0x2ec02082f50f5e 0xa344088937057a 0x206c4c081e908e6))) (q (q (w 0x20a434f800f0d8a 0x39c409829b000e 0x135426984c31056 0x125c00688190042) (w 0xc0c02740218022 0x137c220828f05ea 0x277c1cb833701e2 0x1bc03e84e909e2)) (q (w 0x260412281e9057a 0x208c00386df12be 0x206424b8553102a 0x20a4006801109c2) (w 0x8440e86b70092 0xeb409d404f9026 0x24da037c4e11206 0xd54439404f809e))))) (q (q (q (q (w 0x22c01986650ce2 0x16dc2fc8d510e72 0x206c40a88231042 0x13a4415867d0516) (w 0x154c027852d09da 0x20b41f98011092e 0x20a4313810d019a 0x3440c8021103a)) (q (w 0xfc0608c8080fb 0x110444183670836 0xfcc19b88dd0066 0xb5c2f781f08117) (w 0x6dc60288950e3a 0x25ac4088101051a 0x17dc3738591034e 0xda4349808b0e72))) (q (q (w 0x43403e85750aa2 0x14cc27481530092 0x1fcc31383f30a5a 0x207424b8553102a) (w 0x2064145881b0042 0x334416867d001a 0x132426e80e70772 0x1f6027882b0022)) (q (w 0xdfc0d080590259 0xe41b088110666 0xcd435d847b0ae2 0x1054215843b087a) (w 0x19f440a87f308da 0x2ac11e88210bc2 0xa2c40d807d104e 0x20ac26484dd01ce)))) (q (q (q (w 0x125c29684e9009e 0x3440c88290022 0x1aea05dc021103a 0x62c3ea872900b2) (w 0x15c09b8571013a 0xde41bf8933066a 0x2ec1aa83cd07b2 0x2ac2f0867d102a)) (q (w 0x1f4413853302a6 0x20ac26484dd01ce 0x13a4027828b1036 0x20a400884970a5a) (w 0x8440e800d1032 0x30242048b48813b 0x11b41aa837f0b02 0x208404e86710a96))) (q (q (w 0x1f441380ab047a 0x1374073828b1036 0x13a4027882b0992 0x2b843a08adf0ec2) (w 0x4424b852d1046 0x205400688191052 0x8440e80cd105a 0x2ee35d82e4813b)) (q (w 0x204434b81010139 0x208c57080bb0082 0x137407383b9102a 0xa2c40d882b0992) (w 0x4424b852d009e 0x8440e800d1032 0x204204ec0cd105a 0xd542bd889512d6)))))))) (q (q (q (q (q (w 0x27446e8033082a 0x14b427486e70dc2 0x207441480ab092e 0x33441686050042) (w 0x1f4413823d1042 0x4426484dd01ce 0x13c145881b1056 0x1e0a04ec00d1032)) (q (w 0x30e46c80f113ce 0x2b8405d80870072 0x206440a882309d2 0xfac1f183b9001a) (w 0x30a06dc3f50faa 0x146c04383e106d6 0x2741f183f50faa 0x39c145881b0bee))) (q (q (w 0x20ac00884c909ba 0x2064010881d009e 0x28742be409d801a 0x36c374864b0c9a) (w 0x2b82061c00d1032 0x237421e83610d76 0x36e325864d0afa 0x4e408d80990285)) (q (w 0x3c420a83dd112a 0xd8405d8ae111ba 0x20543f9882306aa 0x132426e80e70772) (w 0x14b4274853302a6 0x2660068819092e 0x160c570803d0175 0xbd404c803306fe)))) (q (q (q (w 0x30c29680db0dd6 0x208c41480ab013a 0x8440e8497102a 0x209c11e88210772) (w 0x132426e80e700fa 0xa2c40d882b0022 0x20b40068819009e 0x11d4345403d819a)) (q (w 0x1f4413803d0b66 0x3440c828b1036 0x2b201ec04f1056 0x7944c3844111be) (w 0x1f7c05f87290652 0x154c40a8823007a 0x8440e8011092e 0x334416800d1032))) (q (q (w 0x2c8c0444011926e 0x1d9c02340218022 0x2af40328378807b 0x15440e83f31106) (w 0x24dc09e80b91056 0x19446238b430046 0x157402585630c96 0x206413888151046)) (q (w 0x4440f85a3001a 0x1aec18240479026 0x7c03b84f315c2 0x206440a88230aaa) (w 0x4440f85cd001a 0x192c1e18792809f 0x13c1a585610d76 0x27942e688151046))))) (q (q (q (q (w 0xfcc1bc8883007e 0x4440f85a304e2 0x207449b800d1032 0x17242e5882b1966) (w 0x4440f8813008e 0x13e0608228808f 0x2bfa023c0470141 0x11041c4802304ce)) (q (w 0x17542eb83df13ca 0x26044af88df19d6 0x20ac02484a71052 0x207c13888151046) (w 0x1de00688190022 0x1d4c1c0803f0e41 0x2a440c9858b0066 0x7a403ec0230836))) (q (q (w 0x25fc46f83df12ea 0x219c2b1409993ca 0x129455e8a910eb6 0x192c58f86da813b) (w 0x7a447740a18d3a 0x2743dc85ae8157 0x129405083c30eca 0xae44f286b7092e)) (q (w 0x110204ec0d70156 0x26635b809d0132 0x1584548864b0785 0x2a442ae409d8ac6) (w 0x10fc32686510786 0x330c252809d04ce 0x279435b80ab0132 0x192c06e83668133)))) (q (q (w 0x1d9c246855d0f0e 0x1eea04ec4a51522 0x15741ad85dd0d76 0xf0c1f2864b06f2) (w 0x190a055c4a5013a 0xd9c074881104ae 0x1e3439f8895022a 0x1aec5e087250e8a)) (q (w 0x14b41aa803f09d2 0x10542c580330702 0x25fc46f89751522 0x2e43e4818f0156) (w 0x2054411804f1156 0x4440f89e508a6 0x27c00d1032 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1324114371378864147),(2,1805979735667294212),(3,12953387134),(4,1040455223477985427),(5,163),(6,1745064),(7,123703179010133),(8,1876136),(9,119860593524871),(10,279807698249713506401535770640),(11,14631420108),(12,139102516093015),(16,16107503721),(20,4685968447862754123823),(21,572025875844210733),(22,20937491109219495116379289342525947970),(24,1135039055815188585),(25,468427693265363014),(26,549493036313665555),(27,5111761501465224958596606862622853),(29,2555846082668395399946444628148290),(30,17614380567315887108058750832987373634),(32,34088551882759),(33,17614380569794185185865211228478169106),(34,423386197420032007),(35,118208775561329),(36,2039976),(37,486445941139406933),(38,4686031507602916499503),(39,292670751916091624459098369352562200977436),(41,9408924972111030304974),(42,139103322169537),(46,4685981958661636489263),(47,792721505079361671),(48,8486502182437828952214),(50,15089756444153048276996),(53,1080989267780378729),(54,62871226962404877431611528),(55,623989487800145829798079627412),(57,4686022496006152257583),(59,138549740429409),(60,21104030014093694190864440739932684343),(61,1416267481397000367316133220515861836755124270),(62,6227571561078879499059005615070691208545384576982926364024853),(63,25389656068923176257732614),(64,127008694264015),(65,4686022467965317193775),(66,34156065568772145859969028),(68,1376376),(69,153824911881255357140351893032896446349365),(72,66527433515093),(73,8744328710220390654032),(75,1144040757646008425),(76,344386859090315160897531027937547673681981),(77,7637744768020833730696),(78,778600532807515946796601865968512747919626159120447979564),(79,1139534413736247417),(80,626471412470813048267707555908),(83,3099179117818564100100),(87,100067571884085),(88,7748474768760792842387),(90,4612122915423690072093),(91,14647106643980540108804),(93,982956431121395484359301439494),(101,68725852823612),(102,2089128),(103,141304224088176),(107,16980549684),(108,2474706541639984282934696663859250),(110,172883715394664809134959159140970698211394),(111,544997684701659233),(115,119860593524904),(121,508967238281003087),(127,8523395679932774629508),(129,1026906485068472348),(130,1080949680596918300),(131,69825297080375),(132,1139543212379906212),(135,34155991687203214269472790),(137,53332018831392),(144,1117016417009041600),(148,954848891298914397),(152,418865005472260125),(153,144297005566904261862805316873531551170626),(158,4612194980716322783285),(159,125905424130100),(168,76473561187227784720392404),(172,5192923329040788679467652812701856),(175,9335137992517187469517),(176,51682885427207),(180,2515281262251981731506388558430236),(182,8523377663884393971817),(187,28412966872730374338822148),(190,125357211459689),(191,1324114368627269638),(192,218259904036963),(194,633902378359595188228338614447),(202,1315106069726666756),(205,1135012671898484789),(207,9408947489559142949079),(210,9408852906269715611783),(217,9003024536647970824339),(220,131948576833633),(221,7423673912400549873440004898406470),(223,139100905775156),(229,9445746394417134674080),(233,2150173131189781296628164591108116),(235,633898146676441616215547707565),(237,102266259734690),(238,1139514621251829812),(245,963886879765110888),(246,7084410015748688412725),(247,9371648620262064889941),(251,623995533130310267332200071364),(253,4685793756448061462810345623232565),(254,47832446869511),(261,30239925592079),(262,61026586763311),(263,572025878663061551),(267,5030572429837740226421119087943733),(272,633902378470275654318923940002),(274,2535563673064706714421764238442528),(277,71335183677961896652873934),(283,17046528094),(286,1085494519158989007),(287,2576175541247758973850308131176501),(288,9039940546092263465166),(293,10847144912743133528070),(294,314474553005995162341541863468),(298,69827377619015),(299,571990141984759834),(301,572025879132741702),(302,74357940935334443680751763),(303,71335183677927803335647252),(304,1801487131491844102),(305,69827377635407),(312,116559507660869),(313,69219305198682468769243342),(321,382836208453320733),(322,468430990793498671),(324,13540410107939457957927),(325,8322211925),(327,999919526551462038),(329,9445746396066469290144),(330,5172628539734992374234409397125310),(331,9445746397715736666272),(334,1736788),(335,70126220505419381507285014),(337,53332622827552),(339,633902378212016725990781419735),(341,21104030006664844438919634463823945772),(342,21104030011616605038841566175724806188),(343,1753174),(345,105562780737617),(346,2064508),(347,1153061708313092311),(349,140202431127709),(351,21103644591358426182450996003482296364),(355,1148548762098712766),(356,74357830281905344559308966),(358,8389304349),(360,4990022472861050969603798968434708),(363,1139514621251829917),(370,3911124121526621863942),(371,9408979020803176939572),(374,4169459615997977272337),(377,68010194893611054185111712),(384,140202833797267),(386,269902968825057839341090422788),(390,2080894),(392,110621398517234025747955790),(394,9335178530960543686844),(395,76473561187221734990135458),(403,20771459326487225480858085001590751248),(404,414377898989232148),(407,1153060609405583580),(408,1035913684323213340),(412,563007134804582408),(413,9408807865323961450646),(416,2535563671855190644012429787316228),(422,1031444175261311109),(425,125358017388676),(434,468430991934283783),(435,98531291680774055686422596),(441,126457663250566),(443,391851654649405462),(450,67793163363561775000773786327532978220),(452,15053020595190753755202),(453,633901470742785173434417152207),(458,9445872500154771898583),(462,563017030140936269),(464,1103486374928408733),(474,631425893596569014752557375636),(475,9408825870374608806038),(478,64636246876049689102260114804122943554),(481,4686022491057880162372),(482,38387453479846891496267846),(487,77078356133924276428005582),(491,77380661434343326463181007),(493,59380540940373),(495,468429892758446116),(509,382838957366747165),(518,1139528366354800724),(519,9408884439714182652111),(521,609136020532996765649785241748),(534,76473634987712128990503090),(535,314474553374970577862586286109),(552,468429893093924934),(559,67625804152854),(562,999917878962077846),(565,120),(571,454892702778236933),(573,3173222820734921252885),(577,1010196854899879905402200621122),(578,1135033558257049705),(579,2150170652589545835751205056823317),(582,486445941273698389),(590,88255274455431388474875908),(603,123709353918621),(606,1035947775090065607),(627,549710667369788644338594611334),(638,617055278336606225),(639,311992929939422362203222278210),(641,17114325164),(651,534854477731978015660810477628),(655,15436669071),(666,1148550411634614491),(667,1026938370905677910),(668,631425288912419899384035377314),(670,68727664648261),(679,213861857525859),(687,5963711797206095146526712759754756),(690,1139531116745236676),(691,1080987068756901920),(694,1062977070777794724),(697,1823994134176776196),(700,9445881510652762874046),(703,4058752127208773836847),(725,232759024621528839717965176836),(735,21103786607842453527155179008228253740),(739,1148555905367113890),(751,13429788191944442740780),(760,9335065929974877429894),(761,963875881494577237),(762,1040450275608510599),(766,69826370822199),(771,3837386691972967055367),(773,9335097462319832735908),(776,68727060734029),(778,572013781216280623),(780,68725651234869),(781,77380661434359820211380431),(784,57180846399558),(796,116004181540884),(799,77380144857964065217847501),(802,77078356160951919358484642),(803,1148538315999994006),(816,572025879400980509),(825,1062977070776754213),(827,468430992672677956),(828,508963937195270151),(829,1148557009375502524),(840,170161456479584663999728471862468642512942),(845,9408979023553701355727),(855,123709890871453),(860,37782953708079925550268453),(861,14647097636781151133702),(865,563017027187785773),(867,140200551743650),(869,139102583947456),(870,279806489139340884292954800132),(871,495453140528062471),(872,563012082606710829),(875,50583239294995),(894,1153061708313116862),(905,50583239565331),(914,1769950938648330244),(915,1787965337157812228),(916,414377898519330836),(917,1751958533056086060),(918,1769972931565568044),(919,1842008532686258180),(921,16979255381),(926,3252501),(928,3252503),(933,53332622417937),(935,3318049),(938,3219749),(939,3252517),(941,3350821),(943,3252519),(945,3350823),(948,1783483730447679532),(949,14794766178158820032578),(950,1819512527466643500),(951,1842030525603495980),(953,3350833),(955,37480611392548597035008028),(957,3350845),(960,4649056922774018572332),(964,3252551),(965,3318087),(967,14942340130748496445506),(969,14610298737421724516418),(973,468427692728123400),(975,17046683702),(981,135255031472341),(982,1835104),(983,15101255878),(986,4686035998007800537143),(993,9408947481311798935702),(994,972894630654484501),(998,981896881838891151),(1000,37782916828106975261376565),(1001,10804756496),(1005,131951059804241),(1016,32040223829836485148057604),(1023,68725986926624),(1024,8523409190731657134287),(1025,32989040254996),(1028,77380144799408472895103136),(1029,105007051874326),(1030,1144039658134085701),(1048,38085074302354262623354902),(1049,1026920778719633462),(1050,77077913376038260135559344),(1057,1026937271394050132),(1060,8449622214436684669076),(1062,1026943868463816800),(1068,77380144799411771899838671),(1080,9408924968811891458255),(1081,1108007568553951430),(1083,1135032458745421929),(1085,9335137994714264248482),(1086,9003096602489420095684),(1089,508963939007627272),(1098,999917328870719671),(1105,126459139006569),(1115,252559717319608257646059110404),(1120,122609976574144),(1125,56631157776466),(1127,69827377741886),(1131,1148557009375387855),(1135,69825498677327),(1136,9445746394417134698656),(1138,34088551882774),(1141,9408852906269715611798),(1142,17114521813),(1145,495453140528439366),(1152,1148557009375371469),(1153,14228693133),(1156,262470492037476332793191841836),(1158,77380661380308377741394082),(1162,1572918),(1164,54),(1166,135255031472338),(1170,69827377872958),(1171,9445881522748867313852),(1174,3173137230899041058820),(1175,1277980),(1176,30240126828564),(1178,9445872508951536042172),(1179,52),(1180,2576128490155799620174094440783916),(1182,544992186539229222),(1184,468429890140667909),(1188,9445872508950931939516),(1194,1139534415481462938),(1198,563017030140600349),(1199,69827377725500),(1202,62128917299232),(1205,34088551882790),(1207,139102919516317),(1208,32989040255012),(1210,55531511914578),(1212,307042076661112988414421516332),(1213,8560320698775009263749),(1214,468430989786751023),(1215,3984965149814021595204),(1216,69827377856604),(1218,414377900465627165),(1219,436895898602479645),(1220,249),(1221,9445881521099734106327),(1222,125357211164741),(1225,62128917282848),(1226,9445818464106941382829),(1227,127006479278134),(1228,30240126844950),(1230,55531511914516),(1232,9408839379524223475862),(1236,1026926274331451412),(1237,563012082338537504),(1239,68725651431484),(1240,563003285440069692),(1243,73753035317191154129543332),(1250,436900846605959197),(1251,9002984003701568995476),(1253,9002984002601855197205),(1256,47832917008403),(1261,68725181423645),(1262,562980193548083220),(1264,1148553160883421371),(1266,53332421550148),(1271,562996686356914205),(1272,1026926274331451474),(1276,572010485097168925),(1277,864776898751209525),(1279,572025877857533981),(1281,8892267488468502978696),(1289,1026926273861664788),(1290,572010485097603104),(1291,1153061709319692478),(1292,468430992404308006),(1296,77380144799408473029337248),(1297,77380144799408472357863581),(1298,77379554476576516559077533),(1302,56631157776406),(1305,8855473099851636269140),(1309,108308875313160),(1310,508963937061052424),(1312,77380661434362020106969276),(1315,495453140528439334),(1316,9445881522747390746814),(1324,468430992873914404),(1330,572019281996062790),(1331,119860593524928),(1338,4612231016111619743829),(1339,16912310332),(1342,15302434957),(1344,17614218290707897049534109230584750124),(1348,9408965508355497582782),(1358,122609976475774),(1359,468430992672809039),(1362,53331481591837),(1363,468429892825489444),(1365,8523702366),(1366,141295700902000),(1369,4501496501875354517541),(1373,5172638446277990141194655717916862),(1374,123314344747336099095494722),(1375,69826370846779),(1380,2271899778577775274351287710793772),(1383,76473450268042321884119180),(1385,626471413061253001856599474333),(1388,5192928275054083547768540738609174),(1389,108311090102342),(1390,633902378211985201893505482950),(1391,122408425186410819356295234),(1392,119688342092277903713206338),(1393,572024230469156911),(1394,4612194982366664065072),(1397,3984965149814424215629),(1406,468427692862636064),(1410,57180980633668),(1415,114912320618564),(1417,10847149425139122552871),(1418,572025878662783005),(1421,9445872513900143747292),(1423,1067410293070250052),(1428,62129319985231),(1434,9003096605238333579428),(1435,9076770979996407218326),(1438,307042983687519092713074475045),(1439,1139532214645293084),(1441,55531042127892),(1442,52232909922324),(1444,549493036112338997),(1446,1148555359436914863),(1447,67),(1449,9445881521099398504670),(1452,65287897892914877436575812),(1461,9076770979996205965462),(1463,9002984002601856114836),(1467,999917878962151559),(1468,9335137996365948010660),(1469,139102651064477),(1470,1130525566757953671),(1471,122106193731488467680346156),(1473,77380661308244735987212496),(1481,15053034108739421585474),(1482,9445746397715736690881),(1486,72845344589573134576918664),(1489,972895727750643848),(1490,609136020754362200886062203014),(1493,1108005919353659542),(1496,1148557009375502556),(1501,47834460635158),(1504,15089819494550180372486),(1509,30830043577577798159613956),(1511,131956831363177),(1512,10256777048639016419346),(1514,563017029805056045),(1516,563000534513369133),(1517,5172633493308612027649046307143830),(1520,9798992004),(1522,121502545199184),(1524,631423777755100336306609701014),(1525,572025879535558743),(1529,116561924366501),(1530,9335137996365679403184),(1532,544758907139085345617897300116),(1535,33539064520742),(1536,495453140528414807),(1539,54432000286740),(1541,311992929976338370547801489474),(1542,279807395833728110513388732462),(1543,1148538315932745878),(1546,131956697145449),(1549,508963937866604583),(1550,1139534415213011140),(1551,20605326119329653072614739004164243522),(1554,2576128491667288936085707345477676),(1555,544991085618315332),(1563,9335137999113049120900),(1564,141303419248764),(1565,508967238012510256),(1568,9445746396616157954241),(1576,9408915964910768808070),(1577,119687567288493311217205314),(1579,1315106070867517444),(1583,1148550411634647206),(1593,51682885427219),(1603,279808000370424893023302664236),(1606,572010485164728400),(1610,68723436593188),(1611,8302025743299115614368),(1612,69825901322327),(1616,68726724976693),(1618,508967238012370989),(1621,32040297616812779986280454),(1623,108308875436111),(1626,135256373731543),(1635,90713400713236),(1640,1139532215585603741),(1641,1765480327390117934),(1643,68726724984891),(1653,125355600846953),(1656,1148550411634647238),(1659,37480611392548597034950684),(1661,563000536124137532),(1662,980482667179396270340092207132),(1663,141304223744096),(1665,468427692258238472),(1667,9335097462319832662180),(1668,12886139012),(1672,391858251249393671),(1673,15100813340),(1676,9003096601389706879145),(1677,3099179116718851145732),(1682,42540427911505465924779328036943560866),(1685,126456723087465),(1686,131954281226345),(1703,32989308690452),(1708,183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x237c220807d12e9 0xf0a03ec9e512fe 0x1f424b809d0142 0x27606b89e50d6e) (w 0xf61e180dd0079 0x1574025864b094a 0x272025c9e5091a 0x192c01e409d83ce)) (q (w 0x158452c83df154e 0x13c0df804b013a 0x208c67589e50132 0x9c42298125102a) (w 0x20640238011103e 0x20b403b86b7001a 0x56201ec089019a 0x33ac044404f872a))) (q (q (w 0x288c07340898022 0x209c38d8a251442 0xf440e8175008e 0xf440e881308e6) (w 0x20a467581ea807b 0x34008803d0092 0x20a404481ea807b 0x114c00688130536)) (q (w 0x11cc0b3804e808f 0x3440c82cd1056 0x11c40d803d0fbe 0x79c05f807c809f) (w 0x12c35b83df133a 0x1c138808900ee 0x13c40e84a91026 0x3440c88151046)))) (q (q (q (w 0xf43ef8011103e 0x2072025c627008e 0x33c003871b00ee 0x12e02586271026) (w 0x20ac1f9809f1039 0x2054008881f085e 0x20a440980071046 0x1f7c02588270092)) (q (w 0x2f4366404f807a 0x12a446f899d0876 0xe0401f8055103a 0x3440c804f06f2) (w 0x10bc41580471036 0x2054008881f0042 0x20a440980071046 0x1f7c02588270092))) (q (q (w 0x4440f8271007a 0x13444a44007801a 0x4614c8006801b 0x864aa80af0859) (w 0x103201ec0411795 0x20a023c7330022 0x1ed4145404985f2 0x180c27b83c48097)) (q (w 0x664003404f84c6 0x1a0c68c800680ef 0x16d4003407d8aa2 0x2264e586c48107) (w 0xe041bc801d00c9 0xbe40158b7e80cb 0x2761fd87e28133 0x27e2c48c510b19))))) (q (q (q (q (w 0x2c3a037c06f0289 0x1a050c541066a 0x16c4003406980d2 0x18e03180068157) (w 0x1a056c1b5000d 0x28cc61d40af827e 0x1a05ec88d1112 0x13fc29740c38362)) (q (w 0x25c04840cd8226 0x100c6204097918e 0x22440140cf89a6 0x36e1508abe8113) (w 0x376355868f1315 0x29a026c04d15c5 0x32053c0410046 0x1aac520400d8e2a))) (q (q (w 0x11ec02082e481cf 0x3ee3858b8281d3 0x1f0a07ec30507b5 0x186a080c68f01e2) (w 0x19f40a8410b8d1a 0x45623c85f0821b 0x3fa08bc68f033d 0x262455d40ff8016)) (q (w 0x48e1958486823b 0xa9a093c5bb1591 0x81c014412d8cb2 0x4be4c482948053) (w 0x6ea04fc68d013d 0x129c19341358b2e 0x13e1b1804e826f 0xce209cc59f0499)))) (q (q (q (w 0x2d3c496413b8b4a 0x5061c382ac827f 0x1a0a1c32b0b7d 0x8ec00341478472) (w 0x5360cb80068293 0x1a0a8c243000d 0x91c00341598b5a 0x5ae118800682cb)) (q (w 0x1a0b8c1c7000d 0x724003406780ce 0x5e60e2800682eb 0x1a0c1c19d000d) (w 0x24403c40078386 0x26bc2578d1a80f3 0x8342bf40918152 0x26c4133899c8153))) (q (q (w 0x61e19e84a707be 0x3f2023c453008d 0x187409740fd86b2 0x13cc55e41898632) (w 0x76a0c7c5330a62 0x21ca0c9c14902d6 0x2f6c0a7866d0a3e 0x56c078868f0a3a)) (q (w 0x3ce2fd80f2832f 0xd4c32b85530301 0x1da41d8802f082a 0xae415e814517f2) (w 0x6660118194805f 0xaf41298c9504d6 0x2f820cec7550e5a 0x2c2075c0ef01d6)))))) (q (q (q (q (q (w 0x2cc28b40b1823e 0x60c4bd40ef9006 0x119208fc1590aa2 0x94498406180c2) (w 0x1cb46694025804e 0x172c3688ca1004f 0x68615e8d4e833f 0x19120d1ccaf1815)) (q (w 0xea40c241ad8d1e 0x179c07386d303ba 0xada06bc0d70d56 0x35c0ee8a670c2e) (w 0x35e0d688d70d1e 0x7cc0c2c08304bd 0x292442d81ed017e 0x125c2f08513098a))) (q (q (w 0x235c5d88cd10fc6 0x6be33d80d7035a 0x20c0c280070c91 0x24041d4885b017e) (w 0x125c2f081af14ce 0x235c5d88cd10fc6 0x1e33d80d7035a 0x1474070880b1491)) (q (w 0x296433b8b3c81af 0x3720c2c54d07b6 0x43449a41ad8c1e 0x271a0d7c5e11a4a) (w 0x6ba0d8c3f51476 0xb220d7c87b0b52 0x5a061c0ab0186 0x2fca0dac4d10982)))) (q (q (q (w 0x64c2b48b7917ea 0x24d458d82b10cd6 0x20c33e85e10016 0x6ee2838858836f) (w 0x5ac2a58b1f0c81 0x5ae05586130186 0x42c0da8cb50441 0x6f6284800b0d1e)) (q (w 0x3ec438840314cd 0xe2a07dc473022e 0x2bc2b641bf87fa 0x6945d240af8106) (w 0x4d20d2c68f0a12 0x4d649e88f30512 0x14e20e0c5a90c7d 0x70e3078835132a))) (q (q (w 0x18740ed8077136d 0x1bf432d86b3002e 0x154400586fb0af2 0x71e23c8b94838b) (w 0x150c1fe84bf002d 0x11e40bd81c71012 0xa4c5108016838f 0x5a0e4c46f0396)) (q (w 0x5a0e7c2930a1e 0x5ec5108a25019e 0x71c40481ce819f 0x73e0bd8479038f) (w 0x12a436d82d70fc5 0x2a7c02141d1892e 0x301c22086d7168a 0x21a41f981d10a5a))))) (q (q (q (q (w 0x10e0058cff10b6 0x19f42f780770ad5 0x18c0338be083ab 0x7662f9885a80cf) (w 0x77605c843900c9 0x172418c867d03a1 0x2bf40798197131a 0x120425484ff0fc6)) (q (w 0x1b7c2b381130a66 0x2f3c0dc84530016 0x21a41f988630d56 0x17bc021892681e7) (w 0xb4415c88610cfa 0xc64472847b1006 0x54c5ed82f50d8e 0xfcc54e80f101e6))) (q (q (w 0x1aac42d886310d2 0x114c5a7800b0dbe 0x2f3c48a81b90d1e 0x3a46038b288087) (w 0x1f8c0cb82f508f6 0x218c43489ef094e 0x6e4021886d10b6 0x217c2298915179e)) (q (w 0x10c5e781d88087 0x2c1734043926e 0xcec1db801681e7 0xae4059806e832f) (w 0xcd448189b10882 0x35c420406f894e 0xd5460780f701e6 0x6141cb803314ce)))) (q (q (q (w 0x1c4c6886113ca 0x189c35b870511ae 0x7643fd88570086 0x1e42d88630b3e) (w 0x2ec360864b0c0d 0x2f642cf8793024e 0x11fc3e6403384a2 0x5bc5ce80a30066)) (q (w 0x1a448c89ef0fc6 0xf941fa87d902ca 0x189c089853307c6 0x61c253886510ae) (w 0x66c0ff40338b3e 0x1dc2b6890300de 0x35e04181490bca 0x76c28f861717d1))) (q (q (w 0x3c436389a1029e 0x1a3c3fd86df153a 0x35c48c89ef0fc6 0x61c430803302a6) (w 0x218c2cf81d90086 0x24dc42d800710da 0x10544c2400790be 0x8841eb8497167e)) (q (w 0x11cc38383cf025a 0x48443685090d1e 0x2c00385230d32 0x200c0598ba28067) (w 0x1d4a021c06708e6 0x940ca8c87077a 0x10fc498849f0d7e 0x44420a80b3087a))))))) (q (q (q (q (q (q (w 0x29d42398b4f11d6 0xb0c308830100ce 0x65449840f3857a 0x1cac3b487530d76) (w 0x2f8410481ab0036 0x38407a899911ca 0x10c16182bd01e6 0x356442089ef1a26)) (q (w 0x218c434830114ea 0x2d3c01988650242 0x24dc5e780070d32 0x1a6c0da401b90b6) (w 0xa5c00b40338442 0x11cc08b81bf02e6 0x5a021c5090e16 0x1c2c01940f3810e))) (q (q (w 0x27c2019c68f0a12 0xecc4f78415015e 0x13943f181a5075a 0xcc4368043037e) (w 0x356409684971082 0x1c2c239811701f6 0x48428487fb0036 0x4442d80070d32)) (q (w 0x6e02d8a3c800f 0x220c00f801d1261 0xb0c3f84033804a 0x10e40189310342) (w 0x2be05f84a91351 0x26c0ff83ab0815 0x22da04dc071014a 0xb4402c80b9027e)))) (q (q (q (w 0x263443080331106 0x21a412884530fb2 0x26840ed809b0fb6 0x1474078815b05ae) (w 0x2bc28e8b4d0fc6 0x217c355868d0aea 0x1a6438f817902ea 0x39a02cc1590b26)) (q (w 0x200c32f80170572 0x161423d8101181e 0x42c50b80dd05ea 0x21b204dc0f108a6) (w 0x26c06ec861030e 0x16442f859302b2 0x1665a7884102e2 0x2c144f2808b12f1))) (q (q (w 0x7442b4852d066a 0x17dc652862b0b92 0x19f40ea86c7025e 0x154c2ba86b70d56) (w 0x22e1f981890aa2 0x11ec4b58c1b0085 0x1c7c43681c505ea 0x1a641f980330116)) (q (w 0x14740dc85530d1a 0x103c4208453169e 0x1c00580590aa2 0x65a02ccd2d10d2) (w 0x40417a865f076a 0xb441aa80b308f6 0xfcc613815b05ae 0x263443080dd0fc6))))) (q (q (q (q (w 0x3c4057868d0016 0x114c60a851d0312 0x210402c8869000e 0x169c0ec405990be) (w 0x1666ac805910d2 0x191c32f834d0add 0x1c1c0de408b91d6 0x163405080368137)) (q (w 0x344c0d380d10d5e 0x3844ed89990fc6 0x19c0c1808b10da 0xc0423980ff0136) (w 0x21a42d385090d1a 0x21042a88159081e 0x4f404d886c806f 0x21a401b898d10c2))) (q (q (w 0x1a640908059000e 0x2cd201bcd5900b2 0x196c2e380770bca 0x9ec17a8a9d1512) (w 0x30c0d3899704a2 0x2c36f855118be 0x1c01b860f0d1a 0x21b455681ac80b3)) (q (w 0x16940c386270dbe 0xdc42f805910c2 0x1cbc1c24059800e 0xcfc19b80e317b2) (w 0x944688843b1776 0x14c1aa89970772 0x16944308cf118be 0x105c43288570c4e)))) (q (q (q (w 0x1b2c43684a710ba 0x1c02c885f03b2 0x100c00b4059806e 0x2d4c33581c3081e) (w 0x48429a870b0a12 0x1a6401b80ab00b2 0x24dc00880070016 0x1c40a380a4806f)) (q (w 0x1a3456e405982ba 0x1de1af867880e3 0x22e3af80030e4d 0x26e3ff8c5312c9) (w 0x7940ca8cfd15c9 0x24c440181a10eb2 0x2d463981770ae6 0x43c0cf80428143))) (q (q (w 0x2dc00188e5018a 0xa72001c73d0ebe 0x64c0eb4037806e 0x14444f0890d00e2) (w 0x14d4055860f0d1a 0x19cc22040718e16 0x70400b40a584da 0x2be307870b0a6a)) (q (w 0xebc40182b90629 0x135c5b784470166 0x23b401b40c58cfe 0x376262801681a3) (w 0x171a073c47101fd 0x183c08e82c70186 0x3545f040f58016 0x3ee0b78b9c81ef)))))) (q (q (q (q (q (w 0x21a207fc96f10d9 0x3fe07f885b1356 0x4064c08bd5024d 0x1f8a07fc01101fd) (w 0x7bc446410b8952 0x6c1b080fc821f 0x307c116833d14ca 0x17e402e8c3b194a)) (q (w 0x2af43f4877303ba 0x6e1f981130952 0x299452385fd1625 0x2e4c4bc89090ec6) (w 0xa406f8ca5095a 0x2f44428a330fca 0x14cc08784f30036 0x6e0dc83f312ca))) (q (q (w 0xdcc0d5889510a1 0x13a41ba80390b02 0x237c22082e5180e 0x12a405f89c50a66) (w 0x222446288b10fd6 0x3440dc84290722 0x6c09485328073 0x11fc068803907e6)) (q (w 0xa74008810a8073 0x15ba02ec3f30a66 0x154433e8851198e 0xcd44548d5902b2) (w 0x276c4618441133a 0x22243f584a9017e 0x2d3c07f803900ba 0x114c016888c8073)))) (q (q (q (w 0xb606884810772 0x307c2e4832f05a1 0x218c07885f901be 0x34434c871d10da) (w 0x17600883f30a46 0x129c2528abd03ba 0x125c24084e90772 0xfcc29981b9005a)) (q (w 0x17f448c40fd92ca 0x37c65283a31212 0x2f44428a330052 0x12040dc802d01fa) (w 0x2d3c06889650a66 0x14ca014c3f30772 0xfcc22989650076 0x34444680d1117e))) (q (q (w 0x161c0ac884a805b 0x19c42fb86e11692 0x11b460f8181082a 0x77457080f105a2) (w 0xfcc253818f094a 0x120427486930aea 0x1d8c0bf896a8077 0x37c3c686010dce)) (q (w 0x1e6c1d18367007e 0xfe1f9839f0c42 0x36403985cb0d21 0x105401f81690d3e) (w 0x2114078825108da 0x12040dc802d0076 0x35644b2853309d2 0xa42ba869306d2))))) (q (q (q (q (w 0x4941dc8b4f08a6 0x44434402987e6 0x3b406380b0805b 0xcfc62b403f8856) (w 0xd9c49888031686 0x76a039c53303ba 0xa4016403f807e 0x231408789928053)) (q (w 0xec14e40b181a2 0x14cc4b283b91ab2 0x4a400d836907e6 0xfcc4b285330902) (w 0x6e0dc8b4f01a2 0x21c43481510145 0xf8c3ed806902c6 0x22243f584a90a66))) (q (q (w 0x5c01480b10036 0x24c43cf401b8072 0x177c3df875b032a 0xcf421c862b194a) (w 0x13fc57e83c7067e 0x126445f839708a6 0x3441f98533094e 0x6c068888d12ca)) (q (w 0xe5c02e4029969e 0x10cc03989188073 0x114c01c857506ce 0x1e243ab849709d2) (w 0x14cc0ee84a715c2 0xe5c276838907e6 0x6e45a7896509e6 0x6e14e801b0052)))) (q (q (q (w 0xb2014c5770069 0xa343f0401b8036 0x22d42a58a9e806b 0x20c33e887d0ad2) (w 0x5c19a880d0bce 0x13fc4b783b915fa 0x14cc24084a71192 0x44c06888bf08a6)) (q (w 0x21c23f80168073 0x59407d80a3019a 0x14943ee806902de 0xe41f183f507ca) (w 0xe606888bf08a6 0x28c043896f002d 0x1a40b7816501f6 0xf9409b87dd1192))) (q (q (w 0x14c429783e307ea 0x34445f888d0072 0xe65a7801b0c4e 0x2f44020802902fd) (w 0x7343538bff0bfa 0x200c0f282cb1272 0xa65a782511262 0x1d7c56f87791232)) (q (w 0x129c5a78ae10e82 0x774229812509e6 0x44c50a8b4f0712 0x219201dc53309e6) (w 0xee01d805d8022 0x1640368a03007d 0x1f4c3ec806902ca 0xf8c008800b024a)))))))) (q (q (q (q (q (q (q (w 0xec02cc3f5007f 0x200a01cc0390036 0x14c201dc93119ee 0xe429883f5007e) (w 0x3cc051401b8036 0x6c14e403981f6 0xe60ae80388037 0xd201fc0d10619)) (q (w 0x4a425487e30052 0x1d841c4853303ba 0x1dac3a1878f0ef2 0x44c5a784ed09e6) (w 0x1ca424e83288053 0xd649780bf133a 0x13cc34f81870201 0x401a406d89da))) (q (q (w 0x1d6401485250176 0x2d3c229878f15c2 0xfc27684f30226 0x24ba014c05d0036) (w 0xa7400d8029138a 0xe420080168037 0xb2a014c165173a 0x774401893103ca)) (q (w 0x83437740358ef6 0x9844cc403985f2 0xd641ad8bcb000a 0x2e4060843906f2) (w 0xd455e80390076 0x129c11b8919020e 0x344229852b0a4e 0x6c01f8b4f024a)))) (q (q (q (w 0x25419b8882800b 0x329431780151272 0x1b9c01682f705f2 0x114c29484ed01d2) (w 0xb201ac8df169e 0x246401a852d07e6 0x10dc06c4035807e 0x1943678337067a)) (q (w 0x2b3a01cc2511782 0xb5c0ed8075029a 0x5c046808f17c2 0xec01c8389072e) (w 0x2c0c9812510da 0xcdc3c583668073 0x1b40c3809900f6 0xe2032c2f911be))) (q (q (w 0x53c08d81190022 0x194078828f0296 0x1b9437382f905ee 0x14a427680e905ea) (w 0x2d3c0a9845309d2 0xe631388df0e26 0xd401c80590a59 0x1402e8919007e)) (q (w 0x9439240058036 0x2f4423d873f0882 0x1c4c1288b4f0082 0x16002829c806b) (w 0x1448c8131125d 0xb0415f401b8036 0xfec07484410832 0x219446f80bf130e))))) (q (q (q (q (w 0x6c0088b4f0fc6 0x114c0028919007e 0x7545694005853a 0x2c668867d0bc2) (w 0x15a41d081da8037 0x172406b806f05ea 0x26040ad80350572 0x6c43684a712be)) (q (w 0x1a4c43480c3047a 0x5f469585a70aa2 0xfc2c9852308a6 0x4400580051232) (w 0xcd40c58d068037 0x276c22089310062 0x4142a884a9017e 0xc62c98bcf182a))) (q (q (w 0x276c05285e10909 0x228c19884a9017e 0xa0c3f140398b26 0x42408683170316) (w 0x30c15a800b0cfa 0x440be40598aa2 0x944018803900b2 0x16458a892e80b3)) (q (w 0xc401c8693007e 0x1448c82510036 0x36c3bb4005853a 0xa60ae80288037) (w 0x57c1ca81bb002d 0x141c13940318e2a 0x1c6c0e440398a02 0x11cc38d80ce807f)))) (q (q (q (w 0xaf4161876880b3 0x1b600581da80cb 0xc5a037c00b05ad 0x2c0fd40738016) (w 0x1ee00581c280eb 0x1c2041c00b035d 0x1a4c3d5400b8016 0xe4265801680e3)) (q (w 0x72c25e40398a0e 0x21e0b387af11c2 0x3da046cbe50895 0x1a4014408f8192) (w 0x25605b87688053 0xdda04cc5250265 0x39403f40a395b2 0x25f461d407f81c6))) (q (q (w 0x296235859f041a 0x2c60d087c50c31 0x2f642e88cfd0c61 0x2842938c530c32) (w 0xc3a6815700ee 0x2d3c1288033016a 0x115c1be407787e6 0x9400f86570496)) (q (w 0x94402181810002 0x200c032875f1262 0x214373827c8087 0x1940218941016e) (w 0x94403c88030092 0x224203cc46b0d3e 0x6da042c8b501a2 0xc42050c715021a)))))) (q (q (q (q (q (w 0x32ac13d40b984c6 0x34442e40bb8f02 0xa8c3c740bd90de 0x30655289f915be) (w 0x31e40181e51261 0x30c11584c500e5 0x2ac11e85510bc2 0x1c5c041867f0d26)) (q (w 0x13dc2788a8080e7 0x7f40b080410276 0x6443b481410116 0x24c40d088030086) (w 0x106235869f0092 0x115c22a80b906f5 0x9400f86570496 0x1da43f881810002))) (q (q (w 0x1f0412889310342 0x1a7c024819d0eba 0x9400e837a8003 0x1da405b825504c6) (w 0x124083829f0622 0x29c13e401d8d3e 0x7e12882f7192a 0x96c02781390555)) (q (w 0x11ac2cf8c9906ba 0x30041e388ca8087 0x1884325864d0682 0x38c5ec86c3031a) (w 0x9441b280c712e2 0xb0c235859f06ba 0x12ac67d8378809f 0x117c361408387d6)))) (q (q (q (w 0x13e1ae8251009e 0x200a053c4d701b9 0x25aa05cc9710332 0x3034176403d807a) (w 0x48c32b40cd9212 0x33606686a50dd2 0x18aa067cab304d1 0x2232068c5cd15d6)) (q (w 0x12ac24140d7806e 0x36e11f846a81b3 0x5a06ec5cb0cc1 0x135403781bb001a) (w 0x139a037c715072a 0x2e206fc11901f2 0x17f400d872b0ea6 0x11ac03885368037))) (q (q (w 0x40c02c817c81d3 0x11ac4198c1513de 0x21dc02a817c81db 0x3564074884301da) (w 0x11ac426846b0a6e 0x2d4a074c46b1146 0x212412e407b80f6 0x1b42fa808f17c2)) (q (w 0x1a0c08f807d0846 0x1544061823d08e6 0x19c088406d8d26 0x11cc07881670012) (w 0x1f8c68980748013 0x4442d89db00eb 0x140401c40c380da 0xb201cc11f01ce))))) (q (q (q (q (w 0xabc07487ad0186 0x28443640c39ab2 0x21a2036c06d0022 0x1b603688c300aa) (w 0x226c44f807310bd 0x3a415780c300da 0x218c0bd803e80db 0xcc402c8862807f)) (q (w 0x11ac01f888513b6 0x1c541ca8086807f 0x22c4239803f1166 0x169c03688971122) (w 0x1c6c0e7403f88d6 0x26059800880db 0x25d43e886bf019d 0x247420a842310b6))) (q (q (w 0x44430884104a2 0x1ce6ac86930d3e 0x21e42980551081 0x3403782b90139) (w 0x21844c6801702d6 0xa7415a8055072a 0x30e4040808700e2 0x366ac869308e6)) (q (w 0x1cc037c0110179 0xb401f846b001a 0x27fc442400d855e 0x22cc3f481c9058a) (w 0x15402c817b0e36 0x3404288b110c6 0x363d682af08d6 0x15643080dd0fc5)))) (q (q (q (w 0x247406d842310b5 0x445a7886110ca 0x17d408a40598d26 0x2a02038c4730846) (w 0x50c026803d160a 0x12cc250864d0836 0x2fc22080c71426 0x21841288b4f08ee)) (q (w 0xa7403a898d08d6 0x3564043886d00e2 0xfc02c805d0022 0x218a006c00d055e) (w 0x1bc006803d8022 0x1ea006c7ad08d6 0x2e201fc3fd0a1a 0x153c0c0875300ca))) (q (q (w 0x219448e84151692 0x4434f80490056 0x2002026c9190d26 0x15bc00b83350c72) (w 0x11cc498818b0c16 0x84004867d0aa2 0x1a4c0ac886d0cfa 0xa746ac89190aa2)) (q (w 0xabc01c8553009a 0x1bc01e8011001a 0x71a004c7ad08d6 0x11ac0be817b0e36) (w 0x1164125400d88f2 0x309409d825b03fa 0x1cb43ae87c1003a 0x10434f804904a2))))))) (q (q (q (q (q (q (w 0x5e2358b4f0056 0x95c00f812b0c31 0x21940208017057a 0x1eb40078b4f10c2) (w 0x11ac48c80090056 0x2ac036886d001a 0x11ac00480190f5a 0x44090400d805a)) (q (w 0x114c34c800d002f 0x3623580090f5a 0x12dc0698049005d 0xac077869f099e) (w 0x2184432886d00aa 0x94423c862700d6 0x64008816708d6 0x246400487ad08d6))) (q (q (w 0x1eb4007829d001a 0x21ba006c46b0012 0x3c06b800b00da 0x3054235400b88d6) (w 0x34c53e8144803b 0x27ec68984cf096e 0x21b407782b9058a 0xb4008847910c2)) (q (w 0x6448c800b003a 0x1eb4007800d01ae 0x28f2005c46b0012 0x27ec044400d866a) (w 0x44403384270366 0x59c68480010166 0x2194436869f0056 0x189c6ac80111082)))) (q (q (q (w 0x1a0c23580190aa6 0x1eb423c800b023e 0x343ec40018012 0x44410b81f700ae) (w 0x169c03c80b31092 0x5645a7869910ca 0x3ac0b386830aa2 0x46ac8919005a)) (q (w 0x2400c87ad08f2 0x21b4005811f08d6 0x2423580190022 0x1c2c01f80ae8003) (w 0x1632006c159061a 0x1f8a007c0ad00a2 0x7605980d313ba 0x85c08884fd0fb1))) (q (q (w 0x7e23585a70d32 0x3c4cc81a7013d 0x7dc19a801f01c2 0x21a4346801d1092) (w 0x15440ac886f10da 0x346ac84790d06 0x448c81670022 0x243d684530032)) (q (w 0x1a6400b800b08d6 0x11ac00487ad08a6 0x140c07a4001807a 0x33c4029807d07aa) (w 0x1bc235400b8d1a 0x3400c82b4801b 0xc04d400f88d6 0x2d42d383f300ee))))) (q (q (q (q (w 0xe2358001169e 0x5e39e875f0abd 0x9ac13480230b55 0x12ac30c401f84a2) (w 0x82400f8c5305fa 0x1dfc03f88e51332 0x9ac53b8023002e 0x2d41288b4f04d2)) (q (w 0x169c01940178002 0xe23580010006 0x86629845908a1 0x14b406c83570795) (w 0xfd4105820d0042 0x5f43ec872f0176 0x38c07280b710c2 0x20c415d800b0052))) (q (q (w 0x114c1288523169e 0x6400b82bd0586 0x423580b50fc6 0x2194001886910de) (w 0x15d4218800d001e 0xfd402d8380802f 0xa615d80288043 0xa40be80210fb1)) (q (w 0x21a400b80250016 0x21943f1886f0006 0x405a84530a46 0x10c4006846b0032) (w 0x2464008800f0aea 0xdec12a80d88007 0x55c1fa805b191a 0x1d3c3b78b4f044a)))) (q (q (q (w 0xac555820f0eda 0x22c01284f1020e 0x2d4107801f00ca 0x642188b4f10da) (w 0x13c45558251008a 0xc008846b0002 0x340a005c9190aea 0xd540b687d900ae)) (q (w 0x2dac5d582170222 0x1f8c0ad80f1166e 0x1a4c2fa808f12ba 0x1a6442e84710846) (w 0x9d400585750002 0x44001869f08d6 0x29c0788b6a8007 0x1a4c2fa808f0896))) (q (q (w 0x217433f84710846 0x44001800b10da 0x12c42d40039232 0x2174235803710de) (w 0x1400185750002 0x11ac00185750002 0xe00889150022 0x2a4032400b90c6)) (q (w 0x14f4418864b016e 0x4cc1bc805b0106 0x4d43ec83f51a06 0x9445a786270052) (w 0x13c05a87e310de 0x11ac432800b06ba 0x28a006c4ef0862 0x1c7c01980a5012a)))))) (q (q (q (q (q (w 0x2d3c34c800d10d2 0xd74027886f0a46 0x11ac00c88650016 0x1ae404c400d89d2) (w 0x186404180230122 0xaf466b8c950342 0xd941288b4f001a 0x10c4432800b06ba)) (q (w 0x15cc0128676801b 0xaf41ce876d1212 0x1934328841d0352 0x232c50c8c73003e) (w 0x34ac1b2804f001a 0x2c05a8003169e 0x21b4218846b10ca 0x84a005c46b0032))) (q (q (w 0x82c4be820d050a 0x2d62006c2510352 0x27442b980e1004a 0x2d3c013876d04fa) (w 0xe8c0d1400f84a2 0x335c30c80b10196 0x2d3c0b3800f057a 0xd9400e886508f2)) (q (w 0xd740068865009e 0x44456d80b0802f 0x28b40708167001e 0x13c1ae800d002e) (w 0x11e4695801d06ca 0x4001846b10ca 0x1eb4235801910da 0x4442e80110016)))) (q (q (q (w 0xac09c400b9232 0x11ac5f588631082 0x3e0058003001b 0x2194420804f0085) (w 0x3c000c001169e 0x11ac00c886d0016 0x2e1578d590022 0x15340688b290199)) (q (w 0x18545a7801b0076 0x167c2fc85fd04a2 0x554060400f88d6 0x32943b68015001e) (w 0x2d3c2fc83f30bfa 0x11ac2cf82510c2a 0x5604b888c801f 0x1c00a800d0001))) (q (q (w 0x11ac001800b0d32 0x11ac02382b48003 0x1c0088000800f 0x2f2000c2af1ab2) (w 0x1e235800108a6 0x37c32c84e90119 0x19c031841307ea 0x3c410b81110fb2)) (q (w 0x7458a87e302b6 0x11c423580030d32 0x210400380010846 0x3240d887d88017) (w 0x11c402b806700d2 0xacc1bc400d8002 0x271c088833502c6 0x1b6a00ac0f108e2))))) (q (q (q (q (w 0xae40538565186e 0x23c4018b770026 0x31400a80b301aa 0x119c232866306aa) (w 0x3c433f842308e2 0x58c1d8805e8027 0x1f64223808f02ca 0x23043a580a716de)) (q (w 0x3400984e90a36 0x10c4229800f10d2 0xc431842308e2 0x2dec3f1867f10ca) (w 0x2104005800110da 0x133c4fd400b800e 0x7432c844b0112 0x108c238891d0d3e))) (q (q (w 0x59c5878c96801b 0x133460e83350f5e 0x210442f800d10da 0x1e00380010016) (w 0x1c23580050001 0x2df404986da800b 0xdcc12083e310d2 0xae417985410062)) (q (w 0x11ec01a8803092e 0x59c285806105ea 0x21b423987af01e2 0xc42d884110be) (w 0x114c0028009000e 0x114c23580bd0002 0x180c0e9400b8002 0x96c49288cf08f6)))) (q (q (w 0x142c1aa806105ea 0x11cc68987af01e2 0x216c420885f13b6 0x140048007169e) (w 0x4005886508a6 0x422980bd0006 0x34ac235400188d6 0x356400880010006)) (w 0x126e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h32 h36 h44 h58 h59 h64 h76 h79 h92 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,Z2047,Z2815⟩,⟨⟨(R u79 Z331 79),Z4102,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R u121 Z2979 121)⟩,⟨(R u79 Z557 79),Z1583,Z2409,Z3263⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4027 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),Z2086,Z2852⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,(R u21 Z1449 21),Z2336,(R u57 Z3111 57)⟩,⟨(R u79 Z660 79),(R u92 Z1645 92),Z2429,Z3317⟩,⟨Z928,(R u37 Z1911 37),Z2658,Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4050 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2907⟩,⟨⟨Z479,Z4161,Z479,Z479⟩,Z1517,Z2358,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z720,(R u36 Z1728 36),Z2483,Z3425⟩,⟨Z1016,(R u37 Z1969 37),(R u37 (R u21 Z2720 21) 37),Z3820⟩⟩,⟨⟨⟨Z173,(R Z4071 u32 32),Z173,Z173⟩,Z1288,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨Z512,Z1541,Z2378,Z3225⟩,⟨(R u79 Z807 79),(R u36 Z1775 36),(R (R Z2565 u58 58) u178 178),Z3505⟩,⟨(R u21 Z1078 21),Z2009,Z2790,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),Z2057,Z2829⟩,⟨⟨Z336,Z4120,Z336,Z336⟩,(R u92 (R u76 Z1423 76) 92),(R u37 Z2290 37),(R u121 Z3027 121)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1588,Z2414,Z3294⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),Z2642,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4031 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1192,(R u121 Z2102 121),Z2862⟩,⟨⟨(R u1 Z415 1),Z4144,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1461 21),Z2342,Z3129⟩,⟨Z674,(R u37 (R u1 Z1672 1) 37),Z2444,Z3322⟩,⟨Z954,(R u101 Z1933 101),Z2674,Z3752⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1228,Z2165,Z2911⟩,⟨⟨(R u76 Z489 76),Z4167,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1521 u32 32),Z2365,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z772 79),Z1755,Z2487,Z3447⟩,⟨(R u92 Z1035 92),(R u37 Z1974 37),Z2753,Z3854⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4075 u32 32),(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2220,(R u121 Z2938 121)⟩,⟨(R (R Z534 u12 12) u15 15),Z1545,Z2382,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z811 79),Z1808,Z2588,Z3521⟩,⟨(R u21 Z1085 21),Z2019,Z2794,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1144 21),(R Z2062 u100 100),Z2838⟩,⟨⟨(R Z349 u69 69),Z4126,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 (R u76 Z1430 76) 92),(R u101 Z2320 101),(R u121 Z3038 121)⟩,⟨(R u76 Z613 76),(R u79 Z1595 79),(R u79 Z2418 79),Z3301⟩,⟨Z903,(R u101 Z1895 101),Z2646,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4035 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1215,Z2117,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,(R u85 Z1482 85),Z2346,(R u121 Z3143 121)⟩,⟨Z684,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3328⟩,⟨Z969,(R u101 Z1938 101),Z2680,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1239 57),Z2169,(R u57 Z2926 57)⟩,⟨(R u76 Z496 76),Z1530,Z2369,Z3204⟩,⟨(R u79 Z776 79),(R Z1760 u100 100),(R u121 Z2516 121),Z3475⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z2767,Z3872⟩⟩,⟨⟨⟨Z287,Z4082,Z287,Z287⟩,Z1319,(R u76 Z2253 76),(R u121 Z2942 121)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1549,Z2388,Z3245⟩,⟨(R u76 Z815 76),(R Z1813 u100 100),Z2592,Z3546⟩,⟨(R u85 Z1106 85),Z2027,Z2798,(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4023 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),(R u57 Z2070 57),Z2842⟩,⟨⟨(R Z377 u136 136),Z4136,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u92 (R u76 Z1437 76) 92),Z2330,Z3052⟩,⟨(R u79 Z645 79),(R u79 Z1599 79),Z2425,Z3306⟩,⟨Z922,(R u37 Z1906 37),(R u36 Z2650 36),Z3670⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z1220,Z2135,Z2892⟩,⟨⟨Z469,Z4155,Z469,Z469⟩,Z1500,Z2351,Z3166⟩,⟨Z707,(R u36 Z1724 36),Z2471,Z3385⟩,⟨Z981,Z1958,(R Z2699 u100 100),Z3810⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4066 u32 32),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u57 Z1251 57),Z2188,(R u121 Z2930 121)⟩,⟨Z502,Z1537,Z2373,Z3208⟩,⟨(R (R (R Z800 u12 12) u15 15) u32 32),(R u36 Z1771 36),Z2554,Z3495⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),Z2774,(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z293,Z4089,Z293,Z293⟩,Z1358,(R u76 Z2262 76),(R u121 Z2974 121)⟩,⟨(R u79 Z551 79),Z1571,Z2403,Z3259⟩,⟨(R u76 Z821 76),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2610,Z3603⟩,⟨(R u85 Z1110 85),Z2031,Z2811,(R Z3987 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),Z2051,Z2823⟩,⟨⟨Z332,Z4116,Z332,Z332⟩,(R u92 Z1372 92),(R u37 Z2281 37),(R u121 Z2980 121)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u79 Z1585 79),Z2411,Z3291⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1873 37),(R (R Z2619 u59 59) u179 179),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),(R u121 Z2093 121),Z2855⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,(R u21 Z1452 21),Z2339,(R u57 Z3112 57)⟩,⟨(R Z669 u69 69),(R u92 Z1650 92),Z2435,Z3318⟩,⟨Z929,(R u37 Z1913 37),(R u36 Z2659 36),Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1225,Z2154,Z2908⟩,⟨⟨(R Z480 u12 12),Z4163,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1518,Z2359,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z721,Z1729,Z2484,Z3427⟩,⟨(R u92 Z1026 92),(R u37 Z1970 37),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4072 u32 32),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1294,Z2217,(R u121 Z2935 121)⟩,⟨Z528,Z1542,Z2379,Z3226⟩,⟨(R u79 (R u76 Z808 76) 79),Z1782,(R (R Z2567 u58 58) u178 178),Z3506⟩,⟨(R u21 Z1080 21),Z2011,Z2791,(R Z3946 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1141 21),(R Z2058 u100 100),Z2830⟩,⟨⟨(R u79 Z343 79),Z4122,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u92 Z1425 92),(R Z2299 u173 173),(R u121 Z3028 121)⟩,⟨(R u92 (R u76 Z607 76) 92),(R u79 Z1589 79),(R u79 Z2415 79),Z3298⟩,⟨Z883,(R u101 Z1889 101),Z2643,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4032 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1198,(R u121 Z2106 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1470 u157 157),Z2343,(R u121 Z3132 121)⟩,⟨Z678,(R u37 (R u1 Z1677 1) 37),Z2450,Z3323⟩,⟨Z956,(R u101 Z1934 101),Z2675,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1233,Z2166,(R u57 Z2923 57)⟩,⟨Z491,(R Z1524 u32 32),Z2366,Z3193⟩,⟨(R u79 Z773 79),Z1756,Z2488,Z3449⟩,⟨Z1038,(R Z1983 u167 167),Z2764,Z3866⟩⟩,⟨⟨⟨Z247,(R Z4076 u32 32),Z247,Z247⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2221,(R u121 Z2939 121)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1546,Z2383,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z812 79),Z1809,Z2589,Z3522⟩,⟨(R u85 Z1103 85),(R u36 Z2022 36),Z2795,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4019 u20 20) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1154 u151 151),(R Z2063 u100 100),Z2839⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,(R u92 Z1431 92),(R u101 Z2322 101),(R u121 Z3039 121)⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1596 79),Z2420,Z3302⟩,⟨(R Z904 u20 20),(R u101 Z1898 101),Z2647,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1216,Z2122,Z2887⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,(R u85 Z1487 85),Z2347,(R u121 Z3144 121)⟩,⟨Z687,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3351⟩,⟨Z971,(R u101 Z1939 101),Z2684,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),Z2170,(R u57 Z2927 57)⟩,⟨(R u76 Z498 76),Z1532,Z2370,Z3205⟩,⟨Z777,(R Z1761 u100 100),Z2541,Z3488⟩,⟨(R u85 Z1061 85),(R u101 Z1988 101),Z2768,Z3896⟩⟩,⟨⟨⟨Z288,Z4086,Z288,Z288⟩,Z1339,(R u76 Z2256 76),(R u121 Z2944 121)⟩,⟨(R u76 Z546 76),Z1552,Z2390,Z3246⟩,⟨(R u76 Z816 76),(R Z1814 u100 100),Z2593,Z3551⟩,⟨(R u85 Z1107 85),(R u36 Z2028 36),Z2802,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4024 u20 20),Z35,Z35⟩,(R u85 Z1167 85),(R u57 Z2074 57),Z2849⟩,⟨⟨Z400,Z4137,Z400,Z400⟩,(R u92 (R u76 Z1439 76) 92),Z2332,Z3099⟩,⟨(R u79 Z647 79),Z1601,(R u79 Z2426 79),Z3310⟩,⟨Z924,(R u37 Z1907 37),Z2652,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1221,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2893⟩,⟨⟨Z476,Z4157,Z476,Z476⟩,Z1506,Z2353,Z3167⟩,⟨Z709,(R u36 Z1725 36),Z2472,Z3412⟩,⟨Z982,(R u37 Z1959 37),(R u37 (R u21 Z2710 21) 37),Z3813⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4068 u32 32),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u121 Z1274 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2931 121)⟩,⟨Z503,Z1538,Z2374,Z3209⟩,⟨(R u79 (R u76 Z804 76) 79),(R u36 Z1772 36),Z2560,Z3496⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),Z2776,Z3914⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u76 Z2265 76),(R u121 Z2975 121)⟩,⟨Z554,(R (R Z1574 u15 15) u32 32),(R Z2404 u15 15),Z3260⟩,⟨(R u76 Z822 76),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2613,Z3604⟩,⟨(R u85 Z1111 85),Z2035,Z2812,(R Z3988 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1131 21),Z2052,Z2824⟩,⟨⟨(R u79 Z334 79),Z4117,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1376 92),(R u37 Z2284 37),(R u121 Z2981 121)⟩,⟨(R u92 (R u76 Z601 76) 92),Z1586,(R u79 Z2412 79),Z3292⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),Z2626,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4029 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1180,(R u121 Z2096 121),Z2856⟩,⟨⟨Z405,Z4142,Z405,Z405⟩,(R u21 Z1455 21),Z2340,(R u57 Z3117 57)⟩,⟨Z671,Z1656,Z2437,Z3319⟩,⟨Z930,(R u37 Z1914 37),(R u36 Z2661 36),Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1226,Z2155,Z2909⟩,⟨⟨(R Z481 u12 12),Z4164,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1519,Z2361,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z723,Z1732,Z2485,Z3445⟩,⟨(R u92 Z1030 92),(R u37 Z1971 37),(R u101 (R u85 Z2742 85) 101),Z3824⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4073 u32 32),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1296,Z2218,(R u121 Z2936 121)⟩,⟨Z532,Z1543,Z2380,Z3227⟩,⟨(R u79 (R u76 Z809 76) 79),Z1785,Z2579,Z3517⟩,⟨(R u21 Z1081 21),(R u36 Z2016 36),Z2792,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),(R Z2059 u100 100),Z2832⟩,⟨⟨(R u79 Z344 79),Z4123,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 (R u76 Z1426 76) 92),(R u101 Z2311 101),(R u121 Z3036 121)⟩,⟨(R u92 (R u76 Z610 76) 92),(R u79 Z1591 79),Z2416,Z3299⟩,⟨Z900,(R u101 Z1891 101),Z2644,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4033 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1203 u20 20) u32 32),(R u121 Z2109 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z429 u137 137),Z4147,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1475 85),Z2344,(R u121 Z3137 121)⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3325⟩,⟨(R Z957 u20 20),(R u101 Z1936 101),Z2677,Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1234,Z2167,(R u57 Z2924 57)⟩,⟨Z492,Z1527,Z2367,Z3197⟩,⟨(R u79 Z774 79),Z1757,(R u57 Z2490 57),Z3471⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),Z2765,Z3868⟩⟩,⟨⟨⟨Z284,(R Z4077 u32 32),Z284,Z284⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,(R u121 Z2940 121)⟩,⟨(R u76 Z542 76),Z1547,Z2385,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z813 79),Z1810,Z2590,Z3524⟩,⟨(R u85 Z1104 85),(R u36 Z2023 36),Z2796,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4020 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),Z2064,Z2840⟩,⟨⟨Z370,Z4133,Z370,Z370⟩,(R u92 (R u76 Z1432 76) 92),Z2325,(R u121 Z3040 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1597,(R u79 Z2421 79),Z3304⟩,⟨(R Z906 u20 20),(R u101 (R Z1904 u69 69) 101),Z2648,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1217,Z2124,Z2888⟩,⟨⟨Z465,Z4153,Z465,Z465⟩,(R u85 Z1490 85),Z2348,(R u121 Z3150 121)⟩,⟨Z705,Z1712,Z2464,Z3352⟩,⟨Z972,(R u101 Z1941 101),Z2686,Z3773⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,(R u57 Z1245 57),Z2183,(R u57 Z2928 57)⟩,⟨(R u76 Z500 76),Z1533,Z2371,Z3206⟩,⟨Z792,Z1765,Z2548,Z3489⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),Z2770,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z290,Z4087,Z290,Z290⟩,Z1341,(R u76 Z2259 76),(R u121 Z2945 121)⟩,⟨(R u76 Z547 76),Z1553,Z2394,Z3257⟩,⟨Z819,(R u36 Z1819 36),Z2594,Z3598⟩,⟨(R u85 Z1108 85),(R u36 Z2029 36),Z2803,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4025 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z2850⟩,⟨⟨Z401,Z4138,Z401,Z401⟩,(R u92 (R u76 Z1440 76) 92),Z2333,Z3105⟩,⟨(R u79 Z648 79),(R u92 Z1639 92),(R u79 Z2427 79),Z3315⟩,⟨Z925,(R u37 Z1908 37),(R u36 Z2653 36),Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1222,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2895⟩,⟨⟨Z477,Z4158,Z477,Z477⟩,Z1507,Z2354,Z3168⟩,⟨Z718,(R u36 Z1726 36),Z2473,Z3415⟩,⟨Z983,(R u37 Z1960 37),(R u37 (R u21 Z2716 21) 37),Z3816⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4069 u32 32),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u121 Z1280 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨Z505,Z1539,Z2375,Z3210⟩,⟨(R u79 Z805 79),(R u36 Z1773 36),(R (R Z2562 u58 58) u178 178),Z3500⟩,⟨Z1076,(R u101 Z1999 101),Z2777,Z3917⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4096,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2270 u100 100),(R u121 Z2977 121)⟩,⟨(R u79 Z555 79),(R (R Z1577 u15 15) u32 32),(R Z2406 u15 15),Z3261⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3608⟩,⟨(R u85 Z1112 85),Z2045,Z2813,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z2053,Z2826⟩,⟨⟨(R u79 Z335 79),Z4119,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1393,(R u37 Z2287 37),(R u121 Z2982 121)⟩,⟨(R u92 (R u76 Z603 76) 92),(R u79 Z1587 79),Z2413,Z3293⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),Z2641,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R u121 Z2100 121),Z2859⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1456 21),Z2341,(R u57 Z3118 57)⟩,⟨Z672,(R u37 (R u1 Z1666 1) 37),Z2439,Z3321⟩,⟨Z936,(R u101 Z1932 101),(R u36 Z2664 36),Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1227,Z2164,Z2910⟩,⟨⟨(R u76 Z486 76),Z4166,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1520,Z2362,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z771 79),Z1737,Z2486,Z3446⟩,⟨(R u92 Z1033 92),(R u37 Z1972 37),(R u101 (R u85 Z2746 85) 101),Z3825⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4074 u32 32),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1305,Z2219,(R u121 Z2937 121)⟩,⟨(R (R Z533 u12 12) u15 15),Z1544,Z2381,Z3231⟩,⟨(R u79 (R u76 Z810 76) 79),Z1791,Z2586,Z3519⟩,⟨(R u21 Z1083 21),(R u36 Z2017 36),Z2793,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4017 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1143 21),(R Z2060 u100 100),Z2837⟩,⟨⟨(R u79 Z346 79),Z4125,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 (R u76 Z1428 76) 92),(R u101 Z2317 101),(R u121 Z3037 121)⟩,⟨(R u92 (R u76 Z611 76) 92),Z1592,(R u79 Z2417 79),Z3300⟩,⟨Z901,(R u101 Z1894 101),Z2645,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1214,Z2112,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1481 85),Z2345,(R u121 Z3138 121)⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3327⟩,⟨(R Z959 u20 20),(R u101 Z1937 101),Z2678,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,Z2168,(R u57 Z2925 57)⟩,⟨Z495,Z1529,Z2368,Z3199⟩,⟨(R u79 Z775 79),Z1758,Z2511,Z3473⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z2766,Z3871⟩⟩,⟨⟨⟨Z286,(R Z4078 u32 32),Z286,Z286⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2250,(R u121 Z2941 121)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1548,Z2387,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z814 76),Z1811,Z2591,Z3525⟩,⟨(R u85 Z1105 85),Z2025,Z2797,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4021 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),Z2841⟩,⟨⟨(R Z376 u136 136),Z4134,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u92 (R u76 Z1434 76) 92),Z2329,(R u121 Z3041 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1598 79),(R u79 Z2424 79),Z3305⟩,⟨Z921,Z1905,Z2649,Z3668⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,Z1218,Z2126,Z2889⟩,⟨⟨Z466,Z4154,Z466,Z466⟩,Z1496,Z2349,Z3158⟩,⟨Z706,(R u36 Z1723 36),Z2469,Z3384⟩,⟨Z980,Z1957,(R Z2698 u100 100),Z3774⟩⟩,⟨⟨⟨Z141,(R Z4065 u32 32),Z141,Z141⟩,(R u57 Z1248 57),Z2185,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z501 76),Z1536,Z2372,Z3207⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),(R u36 Z1770 36),Z2551,Z3491⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),Z2771,Z3902⟩⟩,⟨⟨⟨Z291,Z4088,Z291,Z291⟩,Z1353,Z2261,(R u121 Z2973 121)⟩,⟨(R u76 Z548 76),Z1566,Z2399,Z3258⟩,⟨(R u76 Z820 76),(R u36 Z1821 36),Z2607,Z3602⟩,⟨(R u85 Z1109 85),(R u36 Z2030 36),Z2806,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4026 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1169 85),(R u57 Z2080 57),Z2851⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,(R u92 Z1442 92),Z2335,(R u57 Z3106 57)⟩,⟨Z650,(R u92 Z1643 92),(R u79 Z2428 79),Z3316⟩,⟨Z927,(R u37 Z1910 37),(R u36 Z2655 36),Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1223,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2906⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,Z1510,Z2356,Z3178⟩,⟨Z719,(R u36 Z1727 36),Z2482,Z3424⟩,⟨Z988,(R u37 Z1961 37),(R u37 (R u21 Z2719 21) 37),Z3817⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4070 u32 32),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1282,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨Z510,Z1540,Z2376,Z3211⟩,⟨(R u79 Z806 79),(R u36 Z1774 36),(R (R Z2563 u58 58) u178 178),Z3501⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),Z2778,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4098,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2276,(R u121 Z2978 121)⟩,⟨(R u79 Z556 79),(R u79 Z1582 79),(R Z2408 u15 15),Z3262⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3609⟩,⟨Z1128,Z2046,Z2814,Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
