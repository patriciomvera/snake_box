import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2756145 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116557896908816) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 1613893) (lf 139104127590573)) (node (node (lf 92919001325703) (lf 704547) (lf 92919001325703) (lf 92919001325703)) (lf 1925307) (lf 647235) (lf 2072701)) (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 22951944274) (lf 3309863)) (node (lf 51129237069845) (lf 68723570810909) (lf 57731273252903) (lf 3473749))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 125907571875973) (lf 130857723101360)) (node (node (lf 24740957921293) (lf 11275165736) (lf 24740957921293) (lf 24740957921293)) (lf 15906218149) (lf 15906513101) (lf 1958079)) (node (node (lf 86321931657349) (lf 14227783764) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136010772) (lf 12765696388745191374874) (lf 3211569)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 57731273498665) (lf 3457381))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 56630687883271) (lf 2056371)) (node (node (lf 17043571204103) (lf 138550545711156) (lf 17043571204103) (lf 17043571204103)) (lf 16040468655) (lf 14027432137) (lf 3514795)) (node (node (lf 100065692762246) (lf 138553766936676) (lf 100065692762246) (lf 100065692762246)) (lf 170427993702438) (lf 121510330736797) (lf 3277119)) (node (lf 35736342732817) (lf 12953575611) (lf 136904835915945) (lf 3359091))) (node (node (node (lf 22541666164743) (lf 13422362654) (lf 22541666164743) (lf 22541666164743)) (lf 128104984289445) (lf 110514274869385) (lf 2039929)) (node (node (lf 10403094675) (lf 12885606464) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 116562394103954) (lf 3473689)) (node (lf 7969714099905612644488) (lf 16845873339) (lf 1053968771944571074) (lf 3457353)) (node (lf 29140078370853) (lf 106115691323553) (lf 1007723) (lf 3506557)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349106503696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 810742502202318980) (lf 46734143692805) (lf 61029808201775)) (node (node (lf 92919001325701) (lf 16643981347) (lf 92919001325701) (lf 92919001325701)) (lf 3288702989) (lf 1679555) (lf 68727732019261)) (node (node (lf 29139004465157) (lf 16643981379) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 14564368585) (lf 3457321)) (node (lf 85837127663781805736230924) (lf 139101174472891) (lf 13208364209916567142438) (lf 3408215))) (node (node (node (lf 10000343173) (lf 10201423896) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 8412670172896167502018) (lf 1007699)) (node (node (lf 86321394720901) (lf 100067638165556) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 13758931085) (lf 25770819648)) (node (node (lf 117108257235077) (lf 15772319828) (lf 117108257235077) (lf 117108257235077)) (lf 134702859460773) (lf 68725718605853) (lf 3424565)) (node (lf 10551816850933027127310) (lf 9298023808194401632412) (lf 66527500738633) (lf 3408231))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 57727649128487) (lf 126457193447558) (lf 1126034062429536434)) (node (node (lf 1187857) (lf 109963377180726) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 1712329) (lf 3457287)) (node (node (lf 153933775577108) (lf 138553901154406) (lf 153933775577108) (lf 153933775577108)) (lf 104465887019174) (lf 1810641) (lf 3440961)) (node (lf 106113677893777) (lf 12819325111) (lf 15638241449) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 15435874334) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957412) (lf 114912455598217) (lf 16712106216)) (node (node (lf 14161207443) (lf 15772155968) (lf 14161207443) (lf 14161207443)) (lf 106114751766697) (lf 1531274456545771540) (lf 3391773)) (node (lf 972865490711117960) (lf 9224227824150620029082) (lf 13134568226422340206628) (lf 3195211)) (node (lf 55528088969221) (lf 869299194305052832) (lf 2056427) (lf 3342721)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 97926090784102505085681668) (lf 1958063)) (node (node (lf 110511187435657) (lf 105564391079976) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 5436448837) (lf 68726792364093)) (node (node (lf 83418980732527781374738436) (lf 116561655005256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550856883) (lf 119311307448473) (lf 3244331)) (node (lf 121506572230805) (lf 106115557138605) (lf 1071984270166999238) (lf 3539287))) (node (node (node (lf 11074117765) (lf 10469228572) (lf 11074117765) (lf 11074117765)) (lf 100617059360903) (lf 8412670172895966150788) (lf 679987)) (node (node (lf 112710479126669) (lf 109963242962996) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 8707854109071898083468) (lf 3227907)) (node (node (lf 117110136348821) (lf 15435874390) (lf 117110136348821) (lf 117110136348821)) (lf 1098981675319574692) (lf 12839492372788972978204) (lf 3359031)) (node (lf 18144022470681) (lf 35738356244511) (lf 15638257893) (lf 3539303))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331913224) (lf 57729259970569) (lf 16712114357)) (node (node (lf 7674638247921714299016) (lf 126456051843126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 1728595) (lf 3244301)) (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 855784546461073558) (lf 1712289) (lf 3178821)) (node (lf 12953329817) (lf 35738356260897) (lf 16712016073) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 16912449566) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915941000) (lf 8560262142083443769540) (lf 2056315)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 121510330671253) (lf 3440927)) (node (lf 50029859676187) (lf 68723570860085) (lf 128108474179749) (lf 3342667)) (node (lf 88253503491431971867082756) (lf 565315) (lf 13429788191944845393964) (lf 9663963152)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 56627600613383) (lf 125907840344261) (lf 16040927409)) (node (node (lf 7379382255801213173892) (lf 116559507521576) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686285) (lf 7315497029) (lf 1139548161054703804)) (node (node (lf 117108257235091) (lf 13422649416) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136125476) (lf 16711884953) (lf 3391789)) (node (lf 103914386137229) (lf 139101174472877) (lf 1071983720075411622) (lf 3318163))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (lf 1035927981531660455) (lf 56630687899719) (lf 2007251)) (node (node (lf 774704907479523460) (lf 126455917625396) (lf 774704907479523460) (lf 774704907479523460)) (lf 91277957943850287122137102) (lf 1712209) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 16912449622) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1098981675319459988) (lf 16980353229) (lf 3522871)) (node (lf 35736342749209) (lf 34638576148511) (lf 16712016103) (lf 3211631))) (node (node (node (lf 13356032135) (lf 12214255646) (lf 13356032135) (lf 13356032135)) (lf 97318121824393) (lf 12101532526851584983048) (lf 16443547861)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 6107619411) (lf 3178773)) (node (lf 119307280507017) (lf 94905178124558541550665754) (lf 120960776274080) (lf 3342661)) (node (lf 319523) (lf 4362575905) (lf 9150634525732254580904) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 12885426211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532077) (lf 8560262142083443769480) (lf 13946297033705294348346)) (node (node (lf 29139004465171) (lf 1597526) (lf 29139004465171) (lf 29139004465171)) (lf 11879653521) (lf 9002984002601856041108) (lf 3309861)) (node (lf 12483526811) (lf 68723839311917) (lf 9003056068993060733092) (lf 3342673)) (node (lf 125905692598437) (lf 1614019) (lf 16980484301) (lf 105562780467216))))) (node (node (node (node (node (lf 548869) (lf 9664380944) (lf 548869) (lf 548869)) (lf 125906229502117) (lf 46734412161093) (lf 139104127393965)) (node (node (lf 110511187370119) (lf 15301640227) (lf 110511187370119) (lf 110511187370119)) (lf 128655344124076) (lf 745551) (lf 8389615709)) (node (node (lf 29138736029701) (lf 1925187) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 188022327492678) (lf 3375401)) (node (lf 51131384569883) (lf 95509714830349899919622172) (lf 13208364209916567371846) (lf 3490133))) (node (node (node (lf 4630683653) (lf 10201251864) (lf 4630683653) (lf 4630683653)) (lf 88859811120685952352403462) (lf 125908377247941) (lf 130857454665904)) (node (node (lf 42333143965709) (lf 15771959336) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 14027432077) (lf 16779165886)) (node (node (lf 99516339658901) (lf 125358553464916) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995733) (lf 1810525) (lf 3309873)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 66527500755017) (lf 3506533))) (node (node (node (lf 4765048839) (lf 116558702215196) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 98531217821735768159698950) (lf 1859795)) (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 12819226791) (lf 1712333) (lf 3522821)) (node (node (lf 1253401) (lf 15435915366) (lf 1253401) (lf 1253401)) (lf 170428463505446) (lf 139103053717661) (lf 3350935)) (node (lf 35736342700049) (lf 106115691372719) (lf 128108608430249) (lf 3391859))) (node (node (node (lf 40133852209159) (lf 14227767326) (lf 40133852209159) (lf 40133852209159)) (lf 128104447385737) (lf 119311039013063) (lf 25233924200)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 1744981) (lf 3490073)) (node (lf 972865490711134356) (lf 12819325083) (lf 1876069) (lf 3490121)) (node (lf 55528357437477) (lf 869299194305052832) (lf 1941739) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 1026915284316102788) (lf 55530236715013) (lf 1648378493627121710)) (node (node (lf 110511187370117) (lf 16912449571) (lf 110511187370117) (lf 110511187370117)) (lf 7315267629) (lf 1925325) (lf 8389501021)) (node (node (lf 46731190509573) (lf 16644595832) (lf 46731190509573) (lf 46731190509573)) (lf 12282405043) (lf 16711885013) (lf 3506473)) (node (lf 121506840682651) (lf 103916399665309) (lf 131407277777063) (lf 3424599))) (node (node (node (lf 11074084997) (lf 15771828248) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 7822338331541218279556) (lf 1007667)) (node (node (lf 95117487743109) (lf 105565196386356) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 15906611405) (lf 3162371)) (node (node (lf 117110136316053) (lf 136353669906516) (lf 117110136316053) (lf 117110136316053)) (lf 134702859460757) (lf 68725718556749) (lf 3473717)) (node (lf 1288063580436160538) (lf 9298010295745849426076) (lf 66527500738601) (lf 3424615))) (node (node (node (lf 11208302727) (lf 10469859356) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929636) (lf 1646665) (lf 16980582645)) (node (node (lf 114910844559501) (lf 116560447045686) (lf 114910844559501) (lf 114910844559501)) (lf 16040583343) (lf 14027399313) (lf 3178761)) (node (node (lf 153933305774088) (lf 16643981419) (lf 153933305774088) (lf 153933305774088)) (lf 104465887019158) (lf 1810593) (lf 3473729)) (node (lf 10805813393) (lf 12819292335) (lf 136904835899593) (lf 3408249))) (node (node (node (lf 40133852209157) (lf 876574) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 119310502109321) (lf 16712106200)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 1531270608053633044) (lf 3440925)) (node (lf 1269787) (lf 1548349) (lf 13134550210374361710628) (lf 3244363)) (node (lf 55528894341157) (lf 106115624206496) (lf 1941613) (lf 83572547584016)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 97926681079912863791333380) (lf 16040911023)) (node (node (lf 110512261177481) (lf 11274838056) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238059478307602444) (lf 6241787981) (lf 14020088513050138345532)) (node (node (lf 83418980840616371454885892) (lf 13422477384) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388627) (lf 136903762026649) (lf 3260715)) (node (lf 103914654638229) (lf 106115557138589) (lf 1071984270166999206) (lf 3391835))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 1630279) (lf 1666398938913718322)) (node (node (lf 112711552868493) (lf 116560312827956) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 5436465223) (lf 3252619)) (node (node (lf 117110136283269) (lf 876630) (lf 117110136283269) (lf 117110136283269)) (lf 1098981675319574676) (lf 14832804045) (lf 3408183)) (node (lf 18144022470673) (lf 35738356211759) (lf 136904835916005) (lf 3178861))) (node (node (node (lf 13355835527) (lf 286750) (lf 13355835527) (lf 13355835527)) (lf 97318121824421) (lf 12101532530700077023300) (lf 16980549861)) (node (node (lf 7674638256168252850316) (lf 15772074038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 5839167571) (lf 3326221)) (node (lf 119307280507029) (lf 1531963) (lf 14832836817) (lf 3227973)) (node (lf 12953329809) (lf 4362592317) (lf 16712016041) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 11274616867) (lf 40134926016521) (lf 40134926016521)) (lf 385059) (lf 7969930299079227113608) (lf 8389615707)) (node (node (lf 15944596496403) (lf 14227767363) (lf 15944596496403) (lf 15944596496403)) (lf 11879686289) (lf 9003002018649834406084) (lf 3490079)) (node (lf 10404369013426366930962) (lf 35738221977645) (lf 9003074085041039229124) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 581699) (lf 16980484325) (lf 92368640737296)))) (node (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 112713432342661) (lf 16040730801)) (node (node (lf 7379454317793297612932) (lf 11274993704) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906250925) (lf 7315628109) (lf 1139548161054572732)) (node (node (lf 99516339626131) (lf 15772221512) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125460) (lf 136903761928345) (lf 3457325)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 1908841) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 105563585773596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583082487942) (lf 47833655336967) (lf 2007219)) (node (node (lf 918828891648401540) (lf 12080472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 44535388905489) (lf 3350935)) (node (node (lf 100615582834835) (lf 126459138850916) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 14832738461) (lf 3359035)) (node (lf 35736342749201) (lf 34638307647519) (lf 15638257865) (lf 3285391))) (node (node (node (lf 1122313) (lf 12885426206) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 12101532530700077023240) (lf 16443547829)) (node (node (lf 5570207763) (lf 13087801408) (lf 5570207763) (lf 5570207763)) (lf 35737416572945) (lf 5839151123) (lf 3277077)) (node (lf 88520954912905) (lf 12819341499) (lf 1859683) (lf 3342663)) (node (lf 417827) (lf 11806208975238779502624) (lf 893035) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 1597475) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 8560262142083443753096) (lf 2072827)) (node (node (lf 46732801122323) (lf 15301640259) (lf 46732801122323) (lf 46732801122323)) (lf 12953460881) (lf 9003002017000365523092) (lf 3326245)) (node (lf 102265051635858) (lf 68723839311901) (lf 9003074083391570215076) (lf 3375445)) (node (lf 99517145063557) (lf 1630403) (lf 16980484269) (lf 9664225296))))) (node (node (node (node (node (lf 286727) (lf 126453501706256) (lf 286727) (lf 286727)) (lf 125905692565637) (lf 55530505183301) (lf 9298226494919463764140)) (node (node (lf 110512261111943) (lf 15435874339) (lf 110512261111943) (lf 110512261111943)) (lf 1417261) (lf 745539) (lf 8389615677)) (node (node (lf 46730922074117) (lf 1597547) (lf 46730922074117) (lf 46730922074117)) (lf 3557187603) (lf 22951944262) (lf 3408169)) (node (lf 51131384602653) (lf 106115557187765) (lf 13208364209916567371814) (lf 3539285))) (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 117111747289221) (lf 129757943038128)) (node (node (lf 9887797112474236461060) (lf 136350717116456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15906349229) (lf 14832738501) (lf 8389599297)) (node (node (lf 117108525703317) (lf 126458065109076) (lf 117108525703317) (lf 117108525703317)) (lf 99517816152213) (lf 68725718605909) (lf 3375413)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 66527500754985) (lf 3539301))) (node (node (node (lf 9666409167489381498887) (lf 10469687324) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 57727112241189) (lf 127007083520135) (lf 1859763)) (node (node (lf 43433863667727) (lf 12214362166) (lf 43433863667727) (lf 43433863667727)) (lf 11745419407) (lf 14027432081) (lf 3547567)) (node (node (lf 1261025489527668744) (lf 15772467302) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711974) (lf 139103053652125) (lf 3375425)) (node (lf 106113677893785) (lf 12953575607) (lf 16712016101) (lf 3539315))) (node (node (node (lf 40134925950983) (lf 704542) (lf 40134925950983) (lf 40134925950983)) (lf 128104984289417) (lf 119310502125705) (lf 136905641238745)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 51132995510293) (lf 3522841)) (node (lf 972861642219094152) (lf 16845889723) (lf 57731139018789) (lf 3539273)) (node (lf 29139809902597) (lf 106115624304816) (lf 1958123) (lf 3178881)))) (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (lf 1026919682631049348) (lf 55531042086981) (lf 1958119)) (node (node (lf 110512261111941) (lf 98967321215016) (lf 110512261111941) (lf 110512261111941)) (lf 4094009381) (lf 15705145538) (lf 8389500989)) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 14564368537) (lf 3522857)) (node (lf 86322065875085) (lf 139100906021045) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 8412634141899923931268) (lf 811091)) (node (node (lf 112709673787525) (lf 12080144436) (lf 112709673787525) (lf 112709673787525)) (lf 3288719399) (lf 14832738445) (lf 3187075)) (node (node (lf 99516339626117) (lf 138552693194836) (lf 99516339626117) (lf 99516339626117)) (lf 134702322458773) (lf 51132995575837) (lf 3506485)) (node (lf 1288063580436160526) (lf 1564735) (lf 57731139051561) (lf 3457383))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 10920940888539839889416) (lf 40136939708425) (lf 16712114405)) (node (node (lf 6493974569610265067656) (lf 12214517814) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 14027399313) (lf 3227913)) (node (node (lf 153933775577096) (lf 16644923512) (lf 153933775577096) (lf 153933775577096)) (lf 100617260679318) (lf 1777873) (lf 3522881)) (node (lf 12953329821) (lf 864796144299327662) (lf 136904835899561) (lf 3449251))) (node (node (node (lf 40134925950981) (lf 1925150) (lf 40134925950981) (lf 40134925950981)) (lf 1044928033423917192) (lf 128106595131529) (lf 136905574121688)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 12544200348022960848916) (lf 3490077)) (node (lf 17044376608787) (lf 68723839311931) (lf 13134568224772871192612) (lf 3260747)) (node (lf 55528357404677) (lf 106115489988768) (lf 68726792429645) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 30239321546759) (lf 97926681115943859833552900) (lf 16040960233)) (node (node (lf 110512261243017) (lf 13087604776) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 7315529805) (lf 139105067049149)) (node (node (lf 86321931657363) (lf 125357748158536) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 16711885001) (lf 3309867)) (node (lf 121506840682645) (lf 139101174472885) (lf 1044962122311188646) (lf 3277149))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (lf 127005875298439) (lf 47834058006599) (lf 2056437)) (node (node (lf 112710479093893) (lf 12080300084) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 7449747535) (lf 3260675)) (node (node (lf 6641530511650192507012) (lf 1925206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1098977826827436180) (lf 16980353237) (lf 3473719)) (node (lf 35736342749213) (lf 35738356211743) (lf 128108608659657) (lf 3342701))) (node (node (node (lf 11208417415) (lf 11274616862) (lf 11208417415) (lf 11208417415)) (lf 92919941079177) (lf 12101424440460528091144) (lf 16980549845)) (node (node (lf 7674638256168252850312) (lf 136351656640566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 6107603027) (lf 3358995)) (node (lf 88520954929289) (lf 4228358203) (lf 14832836769) (lf 3260741)) (node (lf 864779649611399312) (lf 35738356162593) (lf 15638012073) (lf 3162491))) (node (node (node (lf 40134926082057) (lf 12080021539) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609442) (lf 8560226109437932765320) (lf 8389615675)) (node (node (lf 29138736029715) (lf 14228676692) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 8117540287063797563540) (lf 3522847)) (node (lf 102814874558611) (lf 35738221977629) (lf 9003074085041039229092) (lf 3211601)) (node (lf 99517413531813) (lf 680003) (lf 15906676941) (lf 98965710602256)))) (node (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 56628540137479) (lf 125908377215173) (lf 130857723298000)) (node (node (lf 1155085) (lf 125355600674856) (lf 1155085) (lf 1155085)) (lf 12684992677) (lf 14027432133) (lf 1139548160517701820)) (node (node (lf 117108525670547) (lf 136352864600136) (lf 117108525670547) (lf 117108525670547)) (lf 1387137825643986964) (lf 1117012018828214424) (lf 3522861)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 66527500755045) (lf 3375461))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 1035927981531652230) (lf 56629748359175) (lf 2056419)) (node (node (lf 918828892453707908) (lf 15772057652) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 1513254010252525584) (lf 3416479)) (node (node (lf 100615582834823) (lf 15772450916) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036711974) (lf 16980353181) (lf 3178813)) (node (lf 18143888220177) (lf 11732417495893935505438) (lf 15638257833) (lf 3342703))) (node (node (node (lf 22541129293831) (lf 548894) (lf 22541129293831) (lf 22541129293831)) (lf 128104447402121) (lf 12101532530700077006856) (lf 16443416757)) (node (node (lf 10109185075051814354963) (lf 109964048269376) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 11215841098488869093392) (lf 6107586579) (lf 3375385)) (node (lf 119307280490633) (lf 12685107379) (lf 6913040483) (lf 3375433)) (node (lf 811043) (lf 106115691421873) (lf 909419) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 13422362659) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 647245) (lf 16980598971)) (node (node (lf 15944596496389) (lf 15302418532) (lf 15944596496389) (lf 15944596496389)) (lf 7084346957107568115856) (lf 9003002018649834291348) (lf 3211559)) (node (lf 12483518610) (lf 33538661785629) (lf 9003074085041038983332) (lf 3391829)) (node (lf 125906229469349) (lf 1728707) (lf 15906480301) (lf 13087408144))))) (node (node (node (node (node (lf 286739) (lf 15771762704) (lf 286739) (lf 286739)) (lf 125906229436549) (lf 55531042054213) (lf 1957999)) (node (node (lf 84122371432581) (lf 1925155) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 12175328519692063703106) (lf 68727732019293)) (node (node (lf 46732801155093) (lf 1925315) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 188022327492678) (lf 3424553)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 13208337187768711561254) (lf 3359063))) (node (node (node (lf 78582687194285503361908741) (lf 126454038577176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 96218610196615) (lf 125908377182341) (lf 1007715)) (node (node (lf 9887797121271134814221) (lf 138549740404776) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 15906218125) (lf 15906480325) (lf 25770819704)) (node (node (lf 99516071190661) (lf 14227955796) (lf 99516071190661) (lf 99516071190661)) (lf 103915996881045) (lf 51133398294557) (lf 3391797)) (node (lf 34636831121435) (lf 9298023808194401697964) (lf 57731273269289) (lf 3359079))) (node (node (node (lf 9597689991) (lf 125354795368476) (lf 9597689991) (lf 9597689991)) (lf 26940786663433) (lf 109964519030918) (lf 1728691)) (node (node (lf 11678113926) (lf 13087719478) (lf 11678113926) (lf 11678113926)) (lf 16040452263) (lf 14027432081) (lf 3383707)) (node (node (lf 1261025489527668744) (lf 136354877866086) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015642742935) (lf 1810649) (lf 3408193)) (node (lf 10805813401) (lf 12953575599) (lf 15638241481) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 15301640222) (lf 13745036271621) (lf 13745036271621)) (lf 792726454291169416) (lf 128106595147913) (lf 136905574121688)) (node (node (lf 12013723795) (lf 12885778496) (lf 12013723795) (lf 12013723795)) (lf 11879702673) (lf 1531274456545771588) (lf 3244315)) (node (lf 972865490711134344) (lf 12550824091) (lf 13134568226422340206660) (lf 3162443)) (node (lf 55528894308389) (lf 106115624304800) (lf 1925347) (lf 3211649)))) (node (node (node (node (lf 1597573) (lf 10200793112) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 55531042021381) (lf 16040911023)) (node (node (lf 92919001391241) (lf 100066832859176) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 1679437) (lf 8389369917)) (node (node (lf 46732801122309) (lf 16913031292) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 136903762026697) (lf 3162411)) (node (lf 103914386186389) (lf 139100906021021) (lf 131407143297191) (lf 3490135))) (node (node (node (lf 10000375941) (lf 138548666662936) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 8412670170696942895236) (lf 811059)) (node (node (lf 95118293082253) (lf 13087703092) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 15906480269) (lf 3195139)) (node (node (lf 117108525670533) (lf 15301640278) (lf 117108525670533) (lf 117108525670533)) (lf 846776247694688404) (lf 68725718556701) (lf 3522869)) (node (lf 1318945) (lf 35738356244535) (lf 66527500509225) (lf 3506535))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 10920940892388331929608) (lf 57729259986953) (lf 16712114389)) (node (node (lf 7674566190327676371080) (lf 125356540198966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 1712273) (lf 3326217)) (node (node (lf 1261025489527668744) (lf 16913358972) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104465886920854) (lf 1777825) (lf 3547567)) (node (lf 10805780625) (lf 1581121) (lf 128108474212521) (lf 3473785))) (node (node (node (lf 22541666230281) (lf 16643981342) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957384) (lf 119311039013001) (lf 16712007896)) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 1531274456545656852) (lf 3522845)) (node (lf 32437673631771) (lf 33539064504349) (lf 13134568226422339960868) (lf 3293515)) (node (lf 55528894275589) (lf 1597507) (lf 68726792429613) (lf 9663922192)))) (node (node (node (node (lf 106662426886276) (lf 100065759117336) (lf 106662426886276) (lf 106662426886276)) (lf 56628540153895) (lf 117111747322053) (lf 16040960177)) (node (node (lf 6198790635083801870468) (lf 109962437656616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 6241755205) (lf 1139548161054703836)) (node (node (lf 99516071190675) (lf 126457259802696) (lf 99516071190675) (lf 99516071190675)) (lf 29140480991253) (lf 14564270233) (lf 3326251)) (node (lf 103914654638221) (lf 106115557073053) (lf 1071984270166769830) (lf 3342685))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 819750800968704134) (lf 56630151028807) (lf 2007267)) (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 7449731143) (lf 3293443)) (node (node (lf 7822122132367603810436) (lf 16643981398) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9002857884217955877012) (lf 14832803997) (lf 3506487)) (node (lf 18144022437905) (lf 35738356146207) (lf 128108608659625) (lf 3162479))) (node (node (node (lf 13355901063) (lf 12080021534) (lf 13355901063) (lf 13355901063)) (lf 128104447402149) (lf 99135754491495030974873608) (lf 16980549813)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 5704933395) (lf 3391763)) (node (lf 119307817394327) (lf 8254890043) (lf 14564335777) (lf 3293509)) (node (lf 303139) (lf 4362575921) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 12214255651) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433773) (lf 8560262138234951729288) (lf 8255135803)) (node (node (lf 46730922074131) (lf 704579) (lf 46730922074131) (lf 46730922074131)) (lf 12953460905) (lf 9003002018649834406036) (lf 3178789)) (node (lf 10470252690) (lf 68723839311925) (lf 8707908163813707907236) (lf 3293521)) (node (lf 95119098552453) (lf 811075) (lf 15906676909) (lf 100065222246416)))) (node (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 88858040197222780681601030) (lf 117111478853765) (lf 130857723297968)) (node (node (lf 15944059559941) (lf 126455112319016) (lf 15944059559941) (lf 15944059559941)) (lf 11611185293) (lf 14832771277) (lf 1139544861982818492)) (node (node (lf 117110136283283) (lf 138551887888456) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 8255152219) (lf 3440943)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 57731273498697) (lf 3391845))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 56630687948871) (lf 2056403)) (node (node (lf 1171471) (lf 136351522422836) (lf 1171471) (lf 1171471)) (lf 11879702671) (lf 14027432137) (lf 3482023)) (node (node (lf 83573018345606) (lf 136354743648356) (lf 83573018345606) (lf 83573018345606)) (lf 170428463505458) (lf 139103053717709) (lf 3277117)) (node (lf 35736342732825) (lf 106115691405495) (lf 136904835915977) (lf 3482023))) (node (node (node (lf 40133315338247) (lf 1597470) (lf 40133315338247) (lf 40133315338247)) (lf 97318121808009) (lf 119310502125765) (lf 9298276040562678857908)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 14295916691) (lf 3408153)) (node (lf 720660063086346376) (lf 12685107355) (lf 15504023779) (lf 3408201)) (node (lf 1351717) (lf 106115691421857) (lf 876643) (lf 3441021))) (node (node (node (lf 110510650499207) (lf 14227767331) (lf 110510650499207) (lf 110510650499207)) (lf 1925295) (lf 630851) (lf 2056379)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 188022327492678) (lf 3227943)) (node (lf 1286173) (lf 68723570810925) (lf 1892455) (lf 3424597)) (node (lf 125905424130181) (lf 1859779) (lf 139104127590605) (lf 109960827043856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa2f0c5e10cf1 0x18ec19c46798872 0x8041ce832f865e 0xc2c1a54953825a) (w 0x4b40fd832e92ab 0x2566269850092af 0x256e14e829f0335 0x25761e083c70505)) (q (w 0x1e7a4afc5c308e9 0x1e1c28249618fba 0x53436e89638d8e 0x1a7c31a869c92cb) (w 0x1a7e083831a8d3b 0x1f8c3c349678602 0xd024b5c75d12d3 0x1cdc4b6c5870c5e))) (q (q (w 0x1e3c35f86c10f5a 0x85c35fc5050f1a 0x25c621c85a712df 0x1b744b9c7e30e61) (w 0xc040a4833f12eb 0x1f6a4bcc10712ef 0xb1c1a8497b8fba 0xe8c14183cb0d46)) (q (w 0x15f24bec69d071e 0x164a2bbc5770c6e 0xd7c0be457d8c8a 0x26060ce81a512ff) (w 0x14044c1c9690db9 0x261e038814d130b 0x13d24c4c6310a01 0x13da27ac4fd0c72)))) (q (q (q (w 0x13f632a86970c7e 0x1a5a4c5c301067d 0x263e32a898d8cf6 0x140a4c8c4d309d1) (w 0x107c27c499389a6 0x18fc31a89958266 0x266607f831a932f 0x22da4cdc63106ea)) (q (w 0x25424cec8c10be6 0x160a4cfc6510cae 0x145c48e49a18aba 0x145440f49a38a32) (w 0x1ba24d2c9a3105a 0x19ec34d46e98fba 0x26a609584f6934f 0x26ae3c387e30ef5))) (q (q (w 0x22624d6c7dd0e8d 0x195c4d349af8a1a 0x13aa4d9c3951363 0x26de27f89b59356) (w 0x1f0431949b989a6 0x192c33347c18d8e 0x26f632786669377 0x26fe33d839f0d35)) (q (w 0x270628b850d1221 0x244a394c7cd0e51 0x1efc3c649c38a2e 0x25cc39249c58f5a) (w 0x272630686a2938f 0x1df24e5c5d70cdd 0x173c2b949cd8fba 0xf6c4d68726939f))))) (q (q (q (q (w 0x274e325866a93a3 0x1bac3bfc7cd0efd 0x13ca375c18909da 0x145c43049d5882e) (w 0x276633d869893af 0xa0a4d4c65d1351 0x276e0fa81fd127a 0xc824eec9730e89)) (q (w 0x277e1ed87490e52 0x210a4f0c5d10cdd 0xa0a4f1c8370256 0x105c27a49e585d2) (w 0x27a617b83ec93cf 0x15624f5c7310679 0x2dc0d049ed8992 0x27c628b884093df))) (q (q (w 0x23024f9c3010639 0x1a724fac6510c96 0x1b0437649f78be6 0x192c32a892a8d83) (w 0x24b409588c08ddb 0x195c32a88b293f3 0x1c543cc876e93f7 0x22fa3b7c275090e)) (q (w 0xd324fec6570c96 0x194445849ff8456 0xc3c1994a01923a 0xf92502c11f1407) (w 0x7d41974a0785ee 0x282e308861e9413 0xe5434d4a0d8be6 0x9d435d8716941f)))) (q (q (q (w 0x1c9c3ee87ca8e2f 0x284e02c826c9423 0x15aa50ac22b069d 0x195c34d4a178c5e) (w 0x19f41414a198742 0x48c09288b29437 0xa5414149e393c6 0x287e3ee8726943b)) (q (w 0x1a72485c90b002d 0x288e2a28a218bf2 0x1e0c512c79b0e59 0x28a6275831d144f) (w 0x28ae3d087bf0f01 0x13d2516c56b09d6 0x150620b8541023a 0x28be2a1867b1431))) (q (q (w 0xd3a518c3a10665 0xf241414a33844a 0xc7c31884ec946b 0x28e63cd8782946f) (w 0x237a51dc1d11155 0x7444704a3d83a2 0x290617b8270947f 0x1f2a521c5eb0d39)) (q (w 0x291e2758a45939a 0x1e9a524c29b0505 0x29363ce8a4b8fc6 0x13aa527c5f30c3d) (w 0x1c5413a4a518c62 0x195429a89a68e2b 0x170c117826e94a7 0x295e29e8a1894ab)))))) (q (q (q (q (q (w 0x123252cc4a70c39 0x1a5a52dc559094a 0xfaa4bec97d0c76 0xbb43124a5d85ee) (w 0x217c00b4a5f8bf6 0x175417b826e90bf 0x7141cd83ec94c3 0x1ca639487de94c7)) (q (w 0x1c123edc9ad0fb5 0x5a2532c7270fba 0x1f343a44a678242 0x10742bc47078e0e) (w 0x105c260847a8e93 0x193c287866c94d3 0x29b603987ea94d7 0x1c44537c7c70d61))) (q (q (w 0xe7c1414a718012 0x29bc3b54a73871a 0xcd2537c4870012 0xc0418c42018402) (w 0x29de185833494eb 0x1d7a53cc64f0cd1 0xcf253dc77d0fba 0x2c40674a7d8602)) (q (w 0xe3c1d1828294ff 0x2a060f3856a871f 0x3ba35cc6bb0d71 0x18b42b346bb861e) (w 0x1af43be879f09ce 0x2a0e18886488f3f 0x1cdc542c79b0f1d 0x280a544c4ff150f)))) (q (q (q (w 0x79c1254a038236 0x2a3618882829517 0x2a3e0f385ad0ad5 0x19a2548c3bf07cd) (w 0x101c46e4a938c96 0x19343334a9591c6 0x2a661b583e8952f 0xfec30f85fd0919)) (q (w 0x188c14d861c9537 0x2a7e30e8605153b 0xd02550c67f0505 0xc042828aa3950e) (w 0x1d8e3cd8762954b 0x1c2e127845b0e16 0x139a372c6c50dc9 0x40441b4aa7880e))) (q (q (w 0x2aae32886689553 0x223bfc77f0fbd 0x27aa358c6b30d62 0x19342b946b38d8e) (w 0x27ae36f814e8fbf 0x2ab616182bb07c9 0x2abe18e863109d1 0x1812558c4b90c39)) (q (w 0x2ace30f86230942 0x2ad603a85ad08b1 0x2ade4588407116d 0x192255cc30b0661) (w 0x1b143864abb86ca 0x1ce255ec24f0e1b 0x8a414147398d8a 0x2b0608389f2957f))))) (q (q (q (q (w 0x2b04362c6c50e5d 0x102448a472f8f0a 0x29c413a4ac3881e 0x2b161018ab894e3) (w 0x1162388c71104e9 0x1dac2434ac780ea 0x2b261c282828ed7 0x2b2e1ce838b0505)) (q (w 0x1b7a566c5f30ae9 0x1d7a393c7270fba 0x4044204acf92c2 0x2b4e4b0870495a3) (w 0x26a56ac0350665 0xa741994ad78056 0x2b6e083831c95b3 0x2aa23b0c7bf0ec1))) (q (q (w 0x29ec2754aa9820e 0x1d403887f295bb 0x2b86300857495bf 0x1b7a4bac9750299) (w 0x2b962758ae3939a 0x1aae35686ab0011 0x19344fa81e71281 0x1af43be84e88d5b)) (q (w 0x2b9e4b487248d7b 0x1b84384c7bf0e11 0x2bae4c1850295d3 0x140a576c4d30292) (w 0x2bc61808aef9546 0x2b6a579c3c50d45 0x17a45504af58d8a 0x2bde57181489543)))) (q (q (q (w 0x2b8c2744af989d2 0x75c0ed8ada95f7 0x2bf6037880295b7 0xd0a57fc40109cd) (w 0x134c57c4b01876a 0x2c1633d86a29607 0xc724d6c9ad0ef9 0xc041a04b078e4e)) (q (w 0x140c31883409613 0x2c3621385789617 0x932587c6310a05 0xd02588c1e70b5a) (w 0x34a363c6c70e62 0x289418d4b13815e 0x109c27a4a258dc6 0x2c5e07884fa962b))) (q (q (w 0x2c6626f83130c91 0x15ba58dc7e30eb9 0x26f258ec79b0f46 0x1f8c38149bd8a26) (w 0xe9a398c731163f 0x2540b44b2186be 0xd1654483449647 0xccc592c3911591)) (q (w 0xa741d44b278466 0x2cae07484e09653 0xc6a596c5190cdd 0x14542234b2f938e) (w 0x163402c83fb0cde 0x2cc620084f48b1b 0x15a2599c7e30f39 0x187a59ac31d0c5e))))))) (q (q (q (q (q (q (w 0x31a59bc6230942 0x8045644b39858a 0x1d412742018666 0x241c59586489593) (w 0x2c92595c5e90bce 0x2cee1f583e705c6 0x264259ec1011071 0x2d060808b3f8a5e)) (q (w 0x19a25a1c50b0cd5 0x18044ae4b458b8a 0x19ec1ca869907ce 0x190414a8330968f) (w 0xfaa5a4c29b0d32 0x14bc2744b4b85ca 0x2d3e2658472969b 0x2d460b781710edd))) (q (q (w 0x2d0a5a9cae3028d 0x16e43344b558c9e 0x34005813e96af 0x2d6e309828296b3) (w 0x13aa53dca7b08b9 0x2d760d8810116a6 0x2b561858ad51571 0x13a24f7c53b13dd)) (q (w 0x1ffa5afc9591356 0x2c925b0c07500de 0xa0a5b1c395129e 0x51a1c3c387072e) (w 0xbc41414b658dca 0x2da60be819a96cf 0xa660e683ed0532 0x51a5b5c2f107d9)))) (q (q (q (w 0x2a542754afb95f6 0x14542e5866c96db 0x2dc64e2850296df 0x9e4186820b0661) (w 0x2dd60e683ec96e7 0xd325bbc7dd0f51 0x242a5bcc05700b2 0xccc55c80df006a)) (q (w 0x18b42c34b7b8616 0x2dfe264847a96fb 0x19ba5c0c51513c1 0x25ac22c4b838b72) (w 0x2e1e2af8592970b 0x140a5c4c04b02cd 0x10e44c88b8b9356 0xac19a4b8d89a6))) (q (q (w 0x161a5c7c12702d2 0x1e3c317879b0f5e 0xe042978a368f1f 0xf0c1c34a37821a) (w 0x2a425c8c3eb07da 0xbc41728283070e 0xb945924a919722 0x140c3c783449727)) (q (w 0x1e3e1c88b6a868b 0x14e45b5c4bf0ab1 0x1dfe3bf8692972b 0x174448d4b9789da) (w 0x2e6e51585669733 0x1a620b8c171030d 0x1efc3d64b9d8bd6 0x1df65bb877c8f5b))))) (q (q (q (q (w 0x112c2698ab709d5 0x130c29d855896ef 0x2c7e58f87a6973f 0x8ea5d0c5d11221) (w 0xd241a582bb027a 0x2e960458a669747 0x5b406080c314e1 0x6cc0d581ad02de)) (q (w 0x6b63bd84e68187 0xf14351858b0691 0x2c7658e87828b17 0x28de3c0872b146d) (w 0x1e825d3ca2709d9 0x16cc54b4ba98f7e 0xccc1ad8b289757 0x14645c14b29866a))) (q (q (w 0x2ebe15d83ea975b 0x257459282ef07d9 0x2ec60e98b3b078e 0x1a6c5d9c6410665) (w 0x139c275852301e2 0x19045ce856e976b 0x2e7619c833303be 0xfb41df83c316cd)) (q (w 0x10cc2ca4b6787ce 0x1cb418f4bb7841e 0x1e0c547879b0c5e 0x4343df84e70f42) (w 0x79c2038a370a5e 0x1e862a783ea8f07 0x1f225becb7d0a05 0xa0a5dcc50512d2)))) (q (q (q (w 0xf141a44bbb877e 0x2efe200856a977b 0x2f06014802b065d 0x2f0e2d785a5122d) (w 0x1e1a5e2c5f30d31 0x140c2b58b339666 0x2f1e2ae8439080e 0x213a50ec2bd1439)) (q (w 0x2f260788123169a 0x28725e5c04d0b29 0xfb41998339061a 0x2f3609584f88673) (w 0x1a8a5e7c02d0af1 0x2d2a5e8c5990c7a 0x19141984b4b92ba 0x191419a4bd38c6e))) (q (q (w 0x12842ac4bd58c6e 0x171c264862297af 0x1ae635c800897b3 0x61c0c480a116a1) (w 0x2ebc1a44bdb8366 0x18d45794baf8786 0x2f7e11a834c97bb 0xfb41f583c31649)) (q (w 0x2f8e21c834497c3 0x8ea5f2c4390b11 0x1a8c1a486110c1a 0x28d61e58a3497cf) (w 0x2fa632d82070669 0x6aa5f5c6070d45 0x1bc427584e70302 0x1e2c3f187cd0ef6)))))) (q (q (q (q (q (w 0x134c20385010f0e 0x1bc616383488303 0x19ec1e587878d46 0x2554161834c8f17) (w 0x2fbe1418bed8616 0x15742c24bf18cfa 0x2fd6222847897e7 0x50256ccad90669)) (q (w 0x11625fbc00d0016 0x1d3c3a64add95ba 0x2fe651a89548e9b 0x161a5fdc4cf01ad) (w 0x2ffe21c8bfd8aba 0x154e34b85530c41 0x29ca600c3c512a9 0x1a8a601c30b0f16))) (q (q (w 0x10741054c059542 0x19aa603c33509f2 0x16ec23c4c098ca2 0x2d4c2774c0b8992) (w 0x12c02880cc96a7 0x1e9c58d8458981b 0x4400581368f4f 0x303e02a83489637)) (q (w 0x13da3d5c7cd0f55 0xe2414147cd8a6a 0x4345a64c118732 0x9dc13e83aa9827) (w 0x305e32086a2982b 0x30425afc4d316bd 0xb427c4c1985ca 0x1bd63a786f49837)))) (q (q (q (w 0x302a58ecb1d09cd 0x16bc48f4c0b888a 0x2d9a60ec6630d4a 0x15ea5c9cbe11726) (w 0x1a625f0c6970c7a 0xccc19c86410bc6 0x250219cc39507ce 0x50260fc91f080e)) (q (w 0x82a610c30b061e 0x2ce2611c031053e 0xfec2244b3980a2 0x15861ff85608893) (w 0x10a2223c3fb088d 0xff4270442987f2 0x10c61fc843089c3 0x10b2215c3f90855))) (q (q (w 0xfe4217442d87f2 0x18162f18604885f 0x1ab2612c6511571 0x194453b46ad8c96) (w 0x17c62ed85f094ef 0x88a10fc1d9043d 0x764110422383b2 0x10561f884148443)) (q (w 0x110a209c3f10825 0x75c0f8444387e6 0x182e2ee860a83e3 0x7ca208c3f10821) (w 0x195c4df41f383ae 0x29560428a54937f 0x2b823a4c6590e91 0x19645864ae18ca6))))) (q (q (q (q (w 0x2f3632e8bcc961b 0x2f825ffc59f17fd 0xe7c5a44be18ca6 0x296e1fc8a5a9693) (w 0xa6254dc27b1535 0x194c5a3429984f2 0x25f633d897c968f 0x2e725dac6571769)) (q (w 0x1adc0044b9d8cae 0x1abe35780088d6f 0x9a004c6b50011 0x1b2402240278d86) (w 0x1ad636a80dc808b 0x9d206ec6d701b9 0x1c4c13a46c38e1e 0x1b2638c829284eb))) (q (q (w 0xa4a36ac71b0525 0x1c7c15c42938e3a 0xd6639d83588573 0x121a36bc767090d) (w 0x1db4243470f8ed2 0x121e3b884868e27 0x18ca290c7930a41 0x1f1431947198f86)) (q (w 0x17863ea85e08c67 0xd6235ac7e30d69 0x1f7406e43598fc6 0x1b263ee86c881bb) (w 0x1c62290c7dd0a41 0x1efc02247198fba 0x1b563df86d4808b 0x1bca371c79b0dc5)))) (q (q (q (w 0x1d3c37746f38f36 0x9e3a780268ddf 0x1eda149c74f0525 0x1f5c361471b8fae) (w 0x1b5e3eb86d68d87 0x1aba2f0c7d70bc1 0x1f6438746af8fb2 0x1b363e386cc8e1f)) (q (w 0x1d4a37fc7c70dfd 0x1eec3aa471d8f8e 0x263dd80088e3f 0x1c4a13ac7bb04e9) (w 0x1e643ab47138f76 0x1d3e3cc87768e77 0x1bea35bc7990d6d 0x1d0c36746fb8e86))) (q (q (w 0x1b4e3a186d28d9f 0x5a3a1c907002d 0xfe400b43fd87fa 0x1d4e43d801687f3) (w 0x5a3aac905002d 0xfec00b43ef87de 0xffe1ff801687f7 0x5a244c489002d)) (q (w 0x23f400b4757912a 0x1da647880168ecf 0x5a3b6c8f5002d 0x243c00b477191b6) (w 0x1e4e47c80168eef 0x5a3ccc8c7002d 0x207400b479b9202 0x1eee45780168f6f)))))))) (q (q (q (q (q (q (q (w 0x5a3dfc7fd002d 0x542464017907e 0x3e007848c802b 0x2b52009c0130919) (w 0x195c5a4448d8ca2 0xa661cb82988f87 0x2f1a3c1c3810f05 0x79c59a47c58b3e)) (q (w 0x4c00783fc8f8f 0x4f409d87708fab 0x262c4ee83da8faf 0x79c2b747d9876a) (w 0x79c50b83188fbb 0x178c2fc87d48fc7 0x14d427b84fd09be 0x20c60547d58caa))) (q (q (w 0xdd41bb88508ffb 0x16bc2d58914903b 0xc141818a70907f 0xc8418d81e510f7) (w 0x171c20e847a912b 0x82a463c4c9115f 0x236e19a8ad90056 0x1f8e50f89610fc5)) (q (w 0x3c00980151215 0x25842b448f1929a 0x4f409d83f891eb 0x4f409d890a91f3) (w 0x24061da833e91fb 0xe92482c22d0b29 0x1a5c312867d05da 0x172432985f30d3a)))) (q (q (q (w 0xc342fb83a8920f 0x2f5419783350aea 0x243e2e481fd0cb6 0x10e42698b8b1825) (w 0x17d4261861c93bb 0x2b56152869a942f 0x295413682950419 0xcca59ac22f0b86)) (q (w 0x190433f8ad90752 0x2846508831a9693 0x2f1e0fe830f0669 0x198a613ca350695) (w 0x11e2523c10d148e 0x1dba614c4c90baa 0x15ac2ed828b0932 0x10e445c4c2b8ad2))) (q (q (w 0x183430f4c2d9162 0x1ac2618c5bd185f 0x140428284db0876 0x30d60fd83349867) (w 0x30e632b8c378616 0x30ee49185a91221 0xfe25a4c6351691 0xed44644c3d89be)) (q (w 0x16a445b4c3f90c2 0x16a448f4c419162 0x27c3754c439282 0x5b435a46eb881e) (w 0xf2450e46b5860a 0x15f4137826d0692 0x3116116860d0b7a 0x311e30685bd0af9))))) (q (q (q (q (w 0x262a3ecc3750fb1 0xed4597c301165e 0x4f409d87ba9893 0x17dc1148aa09897) (w 0x183461886a30b26 0x164a626c5c90abe 0x31463068c4f845a 0x3064629c3c707d5)) (q (w 0xbbc5dd4c199822 0x2eee1f683e705c6 0xb8c62ac3c307d5 0x13ea62bcbbb1822) (w 0x30641f34c598802 0x3036606834c9833 0x316e15e82c90199 0xc3462ec0350661))) (q (q (w 0xaf41418b7396e6 0xce41f683e70f86 0x1f0e3a884108673 0x317e1978c230349) (w 0x29be26b84d514dd 0x13ba630c10109dd 0x294418d4c6395c6 0x286a528ca1f139a)) (q (w 0x286e34e869b0536 0x84e109821914e1 0xce61ca86570671 0xccc01a82a10415) (w 0x1a7434d86410662 0x319e107824a98cb 0x2dce1868b730665 0xb8e17782e30505)))) (q (q (q (w 0x29c2177c21717e5 0x75c1254a71860e 0xb8c4044c6983b2 0xc2419f42e3929a) (w 0x273407884ea98d7 0x31be2918a4298db 0x23ec2b385eb13b1 0x522638c3f107ee)) (q (w 0x18c419f4c7381ee 0x27344b984e918eb 0x31de0a486df0dba 0x1b6a63cc67d0d35) (w 0x85c2c340098012 0x47c09983ee98f7 0x31fe09884f698fb 0x1dc2640c0f30d6d))) (q (q (w 0x320e0078013002a 0x321603a840708b9 0x532643c2150681 0x15a44414c8980c2) (w 0x682645c1d703ba 0x1bd40d54c8d82fa 0xef413a8740991f 0xeb41f443bd86aa)) (q (w 0x12a4019842c8e83 0x197409881a509f6 0x12a632e89948067 0x26561fa83f109cd) (w 0x2572648c5fb13b1 0x1ecc2f84c938bf6 0x15ba64ac5db0dae 0x1b5c3b94c978046)))))) (q (q (q (q (q (w 0x1dce14585f08daf 0x8c20886b90eb1 0xc2c1994c9987e2 0xfcc1f88ab49937) (w 0x177e2ef8568993b 0x327e2f282c714e5 0xcf2650c62f0b0d 0x75c12642af855e)) (q (w 0x10343cf4ca383b2 0x240894ca58bda 0xac41568bf28013 0x1a4082814e8227) (w 0x2fce5d487ce8563 0x329e2ae86630ad2 0x32a61ca839310a1 0x32ae32b83951935))) (q (q (w 0x198a656c3c507c9 0x1f4c3314caf8f96 0x1b8c3e886629963 0x53437287d29967) (w 0x18345824cb58cc6 0x32e61d6833c996f 0x188a65dc5e31925 0x15742b34cbd8c1a)) (q (w 0x330603a824c997f 0x2c1264bc1e9192d 0xe5455c4c939926 0xc2c1a64cc38cae) (w 0x1c243e78662998b 0x33261858348998f 0xcdc665c6410d35 0x1dcc38b87b4999b)))) (q (q (q (w 0x126c2b34ccf8bb6 0x333632b8ccc99a3 0x177a669c65d1259 0xe41fc45db8bb6) (w 0x335611983508bbf 0x1d9a66bc0210499 0x336600780150026 0x336e0f4806904a1)) (q (w 0x522669c65719a5 0x4cc3bb4cdd8dc6 0x53c574825099bf 0x338e3b187d099c3) (w 0xa0a672c60d0b2d 0x23a46414ce785ca 0x15be0ef856e9907 0x53a674c30b1779))) (q (q (w 0x12543cf4ceb9966 0x331c12744958922 0x198c3d687ce8f3f 0x195c1cf8c908f9f) (w 0x33b65b982829923 0xb4616882d50e29 0x33be30782330b25 0x5400780130f25)) (q (w 0xf0c1f24cf1926a 0x47c56c8c0699e7 0x301e254865d061e 0x139a67ac41708e5) (w 0x29cc6764cf789aa 0x33e658f824e99db 0x33ee370876108b9 0xbc4172895d1809))))) (q (q (q (q (w 0x33fe205845899fb 0x85c2b58ad30499 0x4c464d4d018aba 0xd0a681c65d0726) (w 0x12dc2c3497592ea 0x85c2ae85a105de 0x16ec3068b369a0b 0x34263068cfd1a0f)) (q (w 0x10b2685c4c111e1 0x343627b84f9094a 0x1a62687c00d023e 0x12341054d118cfa) (w 0x1ac2246c6511572 0x344e6448c730562 0x10b268ac0130bbd 0x13e42528d17801e))) (q (q (w 0x1ce43d84d1989ee 0x34764e684ea9a37 0xf6a359c6b30e05 0x2b4c2b547078e0e) (w 0x328e0eb81dd1946 0x161a68fc3b512e9 0x16842ae821719f2 0x93c574814c99f3)) (q (w 0x348611d834c95d3 0x339a691c10118ed 0x85c4ba4ce785e2 0x349e648895c9a4b) (w 0x4da694c6410669 0x25842b34195832a 0x34b617d83ec9a57 0xfea697c2fb100d)))) (q (q (q (w 0x15843244d31823e 0x15862f385609a67 0x34d623c802d08e1 0x13e269bc43108e1) (w 0x31741994d39823e 0x34ee2e8866698bb 0x1a8a69ec6e50f61 0x14fc4c74d3f8c22)) (q (w 0x300c2464d418bf2 0x4c45658332891b 0x29ae2e88a6a9a87 0x123434c82a11849) (w 0x1236328867b1806 0x35166118647066d 0x2d32221c75b0885 0x17b42b3475b8202))) (q (q (w 0x26544794d47880a 0x10b6253842c9a93 0xd026a5c1df04d5 0x353638a86b7043a) (w 0x353e25a84b30b05 0x182a6a8c43308a5 0xf2c1a447b98f72 0x350c6aac2251aa7)) (q (w 0x114c4774d578616 0xd226acc3f307e2 0x16f46284d5b844a 0x16442c6859298a3) (w 0x357602b84468b1b 0x13e26afc0e502f9 0x152c34d4d618c9e 0x359627086489ac7))))))) (q (q (q (q (q (q (w 0x1a5a6b3c51913a5 0x35ae3298d698be6 0x19aa60cc3c51831 0x18b45cb4d6d8a32) (w 0x18a434946278c4e 0x35be51c84ec972f 0x1a4c2b386290f46 0x17dc4ae46278c4e)) (q (w 0x35ce30f83eb1ae3 0x2f2a6bac60d19f9 0x17d43124bcb8096 0x35ce3068d729aef) (w 0x14646bcc64d0cd5 0xd3402581649af7 0xf9430b89d89afb 0x35fe58286111822))) (q (q (w 0x19b26c0c08702d1 0x20c1fe4d838b72 0x361e2e58a969b0b 0xf9a6c4c5f313b1) (w 0x227a6c5c78f12ba 0x82a6c6c8970b46 0x5a26c7c0390ae2 0x16426c8c1630092)) (q (w 0x2f542bc4d938c1a 0x1aac3a884129b2b 0x366656c820a9b2f 0x19741994d9b866a) (w 0x17dc10185749b3b 0x36860868b5e9b3f 0x15d258ec4071639 0x157c3ef4da38abe)))) (q (q (q (w 0xb2c37847df8b66 0xd241078bfe8de3 0xc2c60789549b4b 0x369e6938d7e981f) (w 0x1412630c40718c1 0x305c5de4da98872 0x8ea6d5c2330c26 0xd2c3788dad80aa)) (q (w 0x36be1e28bdd177a 0x269a6d8c64d1689 0x32526d9c39b0a86 0x30cc3b54db5851e) (w 0x14144e285829b6f 0x36ee2e886689b73 0x28b26dec9c50b0d 0x15742cf8dbf880e))) (q (q (w 0x142420e84f29b83 0x19f41508bee9b87 0x2fbe55c869b0d3a 0x8ea6e2c3bf1439) (w 0x371455c4dc78576 0x372629a869c9b8b 0x6aa6e5c4c90c49 0x2e6c27541838306)) (q (w 0x315e0e98c569b9b 0x2fa26e7c39d1589 0x86c5384dd1825a 0x29c61a1833f18d6) (w 0x133c22a80710ff5 0x11561f883f30972 0xfb41f383631439 0x37560db814c9ba7))))) (q (q (q (q (w 0x1fec42e8dd780de 0x25cc3e44dd985f6 0x3776180831a9bb7 0xc6c66eccdd0e59) (w 0x378634d890c9bbf 0x299a631cc630291 0x1b940a44a678112 0xccc18785de9bc7)) (q (w 0x3fc0a44de5865e 0x37a62cd86689bcf 0x224a6f5c0e107dd 0x16e42e988ff18f6) (w 0x1eb41fb83f30b36 0xfcc2814ded8cd2 0x14bc4ca4def87ea 0x37ce513831a9be3))) (q (q (w 0x26a26f5c1291bd5 0x14244774df58a1a 0x1f243314df78b46 0x23da6fdc9691bf3) (w 0x107c27a4dfd8a06 0x16a42b34dff825e 0xfc42f585f311f6 0x13244774e0187ee)) (q (w 0xfcc4c988f69c07 0x381e2d5856a9c0b 0x2432647cc8f0f21 0x2d44c04e098d4a) (w 0xfbc0bb800f016b 0x16a447d4e0b9206 0x323c2834e0d8ca6 0x2432647c3f507e6)))) (q (q (q (w 0x262c35288ad1362 0x140a707c3b50e72 0x21741af8e0f0f22 0xfd41f981c702f2) (w 0x547054e0f91ee 0x11642d788929c23 0xfc41f9805b0112 0x38566f788f69c27)) (q (w 0x1a9470bc7d51219 0x386646c8deb0a1a 0x240c2ac84c31c21 0x23ec32986969c23) (w 0x145c47785a91c02 0x1a94486867b1c22 0x23cc275866301e2 0x27344b087c91c32))) (q (q (w 0x383c70a878912d2 0x231446c83f107ea 0x386612985929c1f 0x157c3068c310aea) (w 0x23ec44988ff0ca6 0x166c2d485af0b46 0x2ea43e58e010cc6 0x386e4ca8781139a)) (q (w 0x14f429c801502ed 0x240c352890d1c3b 0x37bc4d589949c3f 0xfba710c8f7132b) (w 0x383a711c015001e 0xc6a707c8d91c3e 0x194c5e24ba7974e 0x38960e883e6978b)))))) (q (q (q (q (q (w 0x58a713cdd3065d 0x38144794e2983a2 0x38ae086831a9c0b 0x139c3bd89691c09) (w 0x23cc29183f107ea 0x38b632d8bc69c0b 0x5ea710c5231c41 0x15aa717c35f0726)) (q (w 0x224c2d5866317e6 0x38c6286816297e7 0x38a2719c35f02f1 0x23ba71ac0e50a1a) (w 0x7140bb4e139c26 0x38dc0a08e309c6f 0x383c7028deb1c6a 0x38c667186629c0b))) (q (q (w 0xfc41f985af08b1 0xfc40f38e069c6b 0x25846574e0787ee 0x38ee15082089c73) (w 0x181c306858311fd 0x25a41f98dfc9c7b 0x5a271fc3f50f92 0x384c1f78e370116)) (q (w 0x58c0b480e507de 0xfdc1f98c7a9c27 0x13d424e8e2298f7 0x240c0e8850d0ab2) (w 0x1d847094e379bd6 0xfd41f984ff0f1a 0x17d400a4e1383a2 0xd8c2a6862502fa)))) (q (q (q (w 0x390e2618e229c83 0x23ec17b8e4107d5 0x23bc2d785a91126 0x7442cd89030a2e) (w 0x384c07889b89c83 0x23cc1f883f31c82 0x38fc47b86631c6e 0x5e2702ce051c1e)) (q (w 0x240c713835f0726 0x384e6fd85029c1f 0x2fca71bc395065d 0xfc45f9c3ef03f6) (w 0xcca720c1df07ee 0x195c47d8e4101d6 0x107427c4e41872a 0x38dc6c48e409c8b))) (q (q (w 0x32f271bc657072a 0x23fc720c4c91aea 0x166c2d785a511de 0x140c4b487c90cc6) (w 0xfcc0fe889311ee 0x38ca723c3f51206 0x38ce7078333039a 0x20f4080852f18c5)) (q (w 0x23cc70781af039a 0xfc40758e330cba 0x77c72388fb17e6 0x381440d83f707e2) (w 0x9a25f9ce37121a 0x224c10782f70baa 0x1f245258c7b17fa 0x23ec1f9859d0cc6))))) (q (q (q (q (w 0x83c5fe88fe9c1f 0xbdc13882670b7a 0x327422c889300b6 0x1f243e88a4b0ec6) (w 0xfc41f985a90cc6 0x16ec7204c9d91f6 0x32744778e0f11fe 0xc3c0be4c9d9206)) (q (w 0x327432d8335061a 0x2314702881b17e6 0x317432d8c9c97e7 0xd4096817b06ce) (w 0x2fcc07083ef1c5e 0xd9e4628e051036 0x1cf25f9c0e102ed 0x7ac1ab83830bc2))) (q (q (w 0x1f045d4856d0636 0x1dec3c085eb0d8a 0x13ac340869d0f0a 0x64409788f30cbe) (w 0xfc41fa8bf302fe 0xc04330848507ee 0x63c07888fb115a 0x1a146f0435797e6)) (q (w 0x1b143e0831b0ce2 0x23cc27587850ef6 0xfd40c78191025e 0x5dc07883f707e2) (w 0xd5c07088ad0602 0x3841f788c5079e 0x16a4709418f86ce 0x64628488ef11ee)))) (q (q (q (w 0xfcc0e685371c22 0x19546d9435787ea 0xd5e1ab88fa890b 0x6461fa83f30321) (w 0x258418d836b18e1 0x198c3e987cb0d8a 0x30c43068c928bc3 0x16ac47f88931aea)) (q (w 0xc0448185e10b3a 0x37f22f0c65511f6 0xc6c392865f92d2 0x3fc2f0890d0702) (w 0xfd41f98357107a 0x23141808e051036 0x63e0c78367115a 0x38521abcd351a6d))) (q (q (w 0x1786275877b12d2 0x63c39ec8f3020e 0x381440d83f107ea 0x1a620c7c367115a) (w 0x1804329867b0732 0x38446fb88fe97e7 0x73429b82f7189a 0x3fc122883d1126)) (q (w 0x352418d831901e2 0x20f2122c6830d0a 0xc6c47980ff1b66 0x3622638c30112ce) (w 0x24343298c7106d6 0xcfc33183ad048a 0x1b144e687190f92 0x1e443c489690e72))))))))) (q (q (q (q (q (q (q (q (w 0xfcc47b8af10a06 0x381440d83f707ea 0xd9c45688c50602 0x1154701418f831e) (w 0x63c70488d8848b 0x115633d8a5686cf 0x5e470e835f134d 0xd9c22a86571206)) (q (w 0x1cdc5428dfc86cf 0xfd41f9885d1202 0x31c64568af18602 0x63c46c88c506ce) (w 0x6446b488fa831f 0x1f2a0c8c5350caa 0x17e434b436798da 0x150c4bf869a98db))) (q (q (w 0x150e325867b02ee 0x324e1fb83f11501 0xfd42738ded0f01 0x269a64ec64b07e2) (w 0x25fc0c789090c96 0x150c4798c9d0a46 0x150e462818f1212 0x206c0df810118c5)) (q (w 0x1e924bfc3f10a32 0x260c0a44c9d8d8a 0x6c41f88c629a6f 0x389440d4c638202) (w 0x20f429a88f318c6 0x148c1b1817510ba 0xfb415e8a4882eb 0x5e2524c90307ce)))) (q (q (q (w 0x1a640ba8a490316 0x34ca0bac64b0d36 0x1a642f986670b72 0x3ac076864b1206) (w 0x62e0808aec81d7 0x148c29e897f1079 0x3ac285869b11e6 0x3ae325817511b2)) (q (w 0x5d63e087250635 0x3aa4bfc7190e65 0xe6c0bc40eb8cf6 0x4345d34a4986be) (w 0x37ba5d3c3f107ea 0xc044808737150a 0x21740bc83a1115a 0x292447b88d906be))) (q (q (w 0x2424462854301d6 0x129427c40eb831e 0x193c335454389ee 0x2424289c5131493) (w 0x34ce63d889298c7 0x34ca6b4c5a718f5 0x240c7214d338ba6 0x23cc32785429b13)) (q (w 0x37c407080ed002a 0x386481883d02ee 0x14dc70580ed09ed 0x71c28c864f1bd6) (w 0x5425f8d5881db 0x148c2ac8e0b0972 0x23cc27584e701e2 0x1d8407081c701da))))) (q (q (q (q (w 0x37bc3c4878d139a 0xfc41fa890311ee 0x1162070c519121a 0x166c59640ed8ec2) (w 0x3ac0c7890901c2 0x1ebc3b18ab481c3 0x36ce29984f481d7 0x1cf26f0c9b51bdd)) (q (w 0xfc41fa86670c9e 0x63c48480e11036 0xfd4285873c9bd7 0x38f4351473d87e2) (w 0x1eb419f8671075a 0x1e243c687390e32 0xfdc1fa83f30f22 0xfd41f985030b36))) (q (q (w 0x37de2e988929bdb 0x1cf46f58ded11ed 0x206c46288ad0602 0x3860c7890901c2) (w 0x2dc239eca850a05 0x23fa6f5c3f507e6 0x23dc6f585b91a66 0x24240708aab0b36)) (q (w 0x1cda070c8c5031e 0x24041da81ab0de6 0x6ae2af8d92831f 0x2362699c4c30ab1) (w 0x6bc0e68c8f076a 0xfd408384ea991f 0x18342c64deb87e2 0x16e433486371bfb)))) (q (q (q (w 0x38162e986689c07 0x35a44498e0b8ca2 0x37ac456878d0f5a 0x23cc6f78789139a) (w 0x23bc28c881b0a16 0x130c0094e0f8a2a 0x1c40a64e118ab2 0x23cc29980129c27)) (q (w 0x38764818523132a 0x21740b58c8f02ed 0x444818e1d1c22 0x380c47b88ff1c1e) (w 0x188a0b5c8c501c2 0x19647224c8f85f2 0x387633e817a9c23 0xfa2712c3810635))) (q (q (w 0x16bc3314e2f8c2e 0x5ee1af817a9c67 0x195429a8e1d0d36 0x378271bc0e10022) (w 0x37861f883f50202 0x38f61f883f31371 0x43445683951c4d 0x240c0e88e3d01e2)) (q (w 0x390641e8de11036 0x195c34d801102f5 0x4470e810d115a 0x20f472088d91c3e) (w 0x38dc47989b911e6 0x242407083f107e6 0x295c638417b82d6 0x129c0094c718cf6)))))) (q (q (q (q (q (w 0x240c51180129c3b 0x5ec63888d90736 0x1a720bdc8c501c2 0x5ec47b4bd797ae) (w 0x5ac4848e0902f7 0x198c6718e349c3f 0x2044498ce38b5e 0x38fc3314e3780b6)) (q (w 0x23da721c5af1c83 0x38f628688f31c7a 0xf9c1f582df070d 0x14bc41e829912ba) (w 0x23cc71e80f1132a 0x44481850d11ee 0xa66721889303a2 0x20f44cac3011c49))) (q (q (w 0x23cc0958125115a 0x1e2436289cd09d6 0x5a470a80f10f22 0xfc41fa8e370532) (w 0x12fc009429983a2 0x14dc71bc5591c2b 0x744008890302ee 0x38f614c88ef0a2e)) (q (w 0x7444818e211c6d 0x23cc14c88ef0a2e 0x440bb42999c7a 0x3764449417781c2) (w 0xfa43c882f70dca 0xd7c1fa83f30a06 0x440be88f706c6 0x5dc0e682991036)))) (q (q (q (w 0x5ec4868e1f11b2 0x384462816b1212 0x148c29b8d4881c3 0x7341c9819e82d7) (w 0x1a94638890c82ef 0x22b40bb88d902f7 0x5ac2758deb01e2 0x37843c4883d139a)) (q (w 0x142447b88f30a06 0x3841f883f507e6 0x5ec462416b918a 0x243433d819082f7) (w 0x383434b41918d4a 0x386c70086630a46 0x24345d487cb0cf6 0x13ac3528781139a))) (q (q (w 0x20f40c888f30202 0x23bc1f883f502f6 0x5dc41e417b82d6 0x148c0788101115a) (w 0xfd46a484eb1bd6 0x32f20bbc8f307e2 0x224c47f819185ee 0x198c2cd85af0b46)) (q (w 0x25a43b087c9048a 0xfcc47b85030f1a 0x23640b588ef07ea 0xe544f4416b82f6) (w 0xbdc4818d7282f7 0x168c47d889311fe 0x7442cd85a90b5e 0x145c4778e3f0cc6))))) (q (q (q (q (w 0x31c64b489928533 0x37663318d738f92 0x143447988f707e6 0x26326f0c16b1036) (w 0x38363298e018be6 0x23ec70dc5471c12 0xa6446c8de10b52 0x5ac40d851711de)) (q (w 0x9b402c8c2882d7 0x4ac0ad83ef0856 0x17cc4878117024e 0x7f42ba8579094e) (w 0xa660e881c70cb6 0x7446f0c6a511b1 0x372c160861c9c3f 0x24344fb85f314e6))) (q (q (w 0x388648184c91c3e 0x3884477807319c5 0x388644981cf0ff6 0x338a14cc16b0532) (w 0x1341fe4ce380ea 0x1d24015847109be 0x1324463841d1b86 0x522671cce311de)) (q (w 0xfc41fa8ae595ca 0x1a94700890c9c6f 0x40441e81cd11b2 0x6bc67188f31c6e) (w 0x20f40e68de099c7 0x37860d78e370202 0x9c4134804b0131 0x1a9446c82f703a6)))) (q (q (q (w 0x37844798749161a 0x7f42ba85f3121a 0xa6440d8ce31126 0x362214cc65b02d6) (w 0x197c3ae4ce38026 0xfd41f98559048a 0x15642618ce2848b 0x107427a4d899206)) (q (w 0xa646c44de18256 0x4c224429982d6 0x156471080951852 0x132420c855f1206) (w 0x1122700c29902d6 0x11c423d8e37809a 0x157c2648e011c7b 0x198a700c29902d6))) (q (q (w 0x38840fe833506ce 0x380447785a31b12 0xfc41fa89a911e6 0x190c322865b02d6) (w 0xd9e14c855f11fe 0xcd232fc65f0f91 0x2bb447b49a981e2 0x169444981fd1352)) (q (w 0x19141f98e3f0cc6 0x6bc14c855f11fe 0x196c1b3881b048a 0x378c3e949a982d6) (w 0x3c42d18e018cc6 0x23cc6e184f711de 0x206c12281af1352 0x190c2af88ff06ce))))))) (q (q (q (q (q (q (w 0x91632d816b0532 0x206c3fd81cf0ab1 0x356403a80730972 0x1d8c14cc8ef1c6a) (w 0x23bc4498d690f5e 0x16c42e385c911fe 0x5ac46282450b36 0xd9e3e78c7a848b)) (q (w 0x302c47f859d1c81 0x243453989b08f9f 0xbdc17088d90d4a 0x352c2b647fb9206) (w 0x372c31185eb0b1e 0x175426483f707e2 0x1f3c61487fb0892 0x15b66f7878912c2))) (q (q (w 0x224c2c7c5ab0cc5 0x37bc4b487c90ada 0x137c27b456d91ee 0x26a632e8c7d0f9f) (w 0x10c425387fb0c49 0x132404283ef1352 0x23ec2b6846d005a 0x198a236c16b048a)) (q (w 0x15b644985ab0cbe 0x23ec1fa83f308da 0xfcc2b6446d848a 0x259447b465f87ea) (w 0x11ec02d80951036 0x6bc236865f0baa 0x5ac1f984c90ab2 0x206a236c24511f6)))) (q (q (q (w 0x12f42f880711c3e 0x1be437d874f0f6a 0x7c223fc47f0902 0x12e42ac847f0532) (w 0x159c6ac8459051e 0x1f444b087630ad6 0x23bc2d486630f96 0xfcc12288fb08da)) (q (w 0x5ac1fb83f10006 0x14d47044003862a 0x9163e589cd1a92 0xda2147c54b0005) (w 0x2c941868aa112ba 0x240c17282f119ce 0x4c711429981c2 0x240c31284ab08db))) (q (q (w 0x23fc1b3889288ff 0xd9e2cd85b10b92 0xd9c2a4829908fd 0x382214cc8c50006) (w 0x3442240c90314e6 0x1a9448685498be6 0xbb417082830902 0x338a240c65b1206)) (q (w 0x197e24f85f19206 0x197c1b3848108fd 0xc462829911b2 0x916291824488ff) (w 0x17cc240c60d0c39 0x169435288ff121a 0x11fc44982450cc6 0xd9c14c88d90cbe))))) (q (q (q (q (w 0x11b214cc003118a 0x1a94477890d172a 0x240c12286630b52 0xd9e4ae83ea848b) (w 0x15b448182f70f1e 0xa6447d824511b2 0x5ac1fa83f3051e 0x240c23640038006)) (q (w 0xa3e26f8e10848b 0x178214cca450cc5 0x11b61f883f501e2 0x14f40cf447f91e6) (w 0x43440d883d038e 0xfc41fa85e1020e 0x11fc47988ad01c2 0x37cc275447f8006))) (q (q (w 0x17861f883f50adb 0xe6c32fcaf111b1 0xdac2f0810d107a 0x22b4462830108fe) (w 0x156223fc8f30006 0x2e7c12246fb8be2 0x43440d883d03a2 0x1a143e0474f820e)) (q (w 0x1d3c27585e10ef6 0x11fc48686a511b2 0x5ac1fb83f107ea 0xc45688c50602) (w 0x3c470b447f91e6 0x1cdc37181490d4a 0x206c46c885d1202 0x17860d781c7039a)))) (q (q (q (w 0x14dc2f08b9f0df5 0x22b4462830102d6 0x378a2f0c47f0006 0x37bc40d879101fe) (w 0x2bc446c88f703a2 0x9142618559035e 0x231400188ad02d6 0x912001c5e1107a)) (q (w 0xe23f80030a66 0x22b41808381174d 0x23cc486883d1812 0x148c29985390a76) (w 0x11fe2e9866e82d7 0x197a2f0cc091159 0x3024456855903a2 0x193c0bb416b82d6))) (q (q (w 0x37b43c48667139a 0xc0407088f71bde 0x236446280031212 0x24240b5881b15e2) (w 0x24242f088c50006 0x183454f40e18006 0x16e4333864b0c9a 0x2a3c2f0416b9206)) (q (w 0x224c6b487a912c2 0x17142e988ef11f6 0x5ac47f866f1702 0x242446283f707e2) (w 0xfba070c0e10006 0x17c4070416b8232 0x23fa070c0e10986 0x22b43288e0f16ae)))))) (q (q (q (q (q (w 0x140c3c489cd1bd6 0x231447b83f307ea 0x142c47985191036 0xe001890901c2) (w 0x5aa070c3770631 0x25446d416b8252 0xfde33d8bc482ef 0x35a2f0c5d11525)) (q (w 0x197e26385f18162 0x266237dcae30295 0x12bc0d1474f8602 0x8fc2ec47b581e2) (w 0x58604181608ff7 0x34fa42ec5111bc1 0xc4c1a648c5878e 0x15e471d857291b7))) (q (q (w 0x9b24d4c6390c86 0xc445d14a45845a 0xfac6ba8ce705ee 0x2bc60018903078a) (w 0x24346c485390489 0x91657888d90d4a 0x19ec2f9854b0d2d 0x2364352890d0ca6)) (q (w 0xa3a122c24503a2 0x20c0b3428f8232 0x2a5c4844b9f827a 0x4f46be4ba7848a) (w 0x2e9e2e28ba698f7 0x9165d382451211 0x2bc25d3c5f70aed 0x386c46c4af183a2)))) (q (q (q (w 0xad43054c7d95e2 0x91663e824499c7 0x9161228db11211 0x272a63ec3170e31) (w 0xfd42754d118a36 0x324c6fb4d3f87e2 0x20f2649c59b11f6 0x3c40868163038e)) (q (w 0x23ba69fc5191a7e 0x5a45d2805b08b2 0x35261f883f3038e 0xfd4086852f09d9) (w 0x4846a44d4b87e2 0x4ec1f78d4b107a 0x1d8c51c8d3f027a 0x14642cd8c930f46))) (q (q (w 0x9140018d67121a 0x193c4798651115a 0x324e28c866f1ada 0x224c264809508f5) (w 0x23ec2d485ab11de 0x166c6498909048a 0x14d432a84f29a7f 0x352e29a898e9a93)) (q (w 0x324c4848d3f1c81 0x23bc2d48e409a7f 0x242469f85171ab3 0x34fe12288fb1926) (w 0xcd26b4c22d0699 0x5926bec12b0cba 0x318a6c4c02d006e 0x2bc657888d90d4a))))) (q (q (q (q (w 0x1f5434b8e1d02d5 0x34fc481867b0a6a 0x2bc4486850d0caa 0x2bc62dc8a9282d7) (w 0xa0a631c64d16dd 0x196c19a4de18596 0x45c19a4de38616 0x9c26f5c65b03fa)) (q (w 0xbb46e54ded852e 0x195c19a4df78bee 0x37c4456890d0616 0x273441e84eb021a) (w 0x140c0b48789038e 0x23dc2ef802d006e 0xfcc09e813b11f2 0x34fc00183f107ea))) (q (q (w 0x37c628b816b11e6 0x195c236817702c9 0x5ac28b8df111e6 0x5de001830b048a) (w 0x45c1f78e1f173d 0x362464989090006 0x243469f85171be2 0x387c0b1446d82ee)) (q (w 0x24240bb890d08da 0x5de6f885171926 0x224c41e85ab148d 0x5940b18095038e) (w 0x324c48483f107ea 0x91447d816b11e6 0x5dc4568df10a2e 0xc4c350834a88db)))) (q (q (q (w 0x71c09c85d50c3a 0x381c449809502ce 0x3c427587811752 0x12740bb88ad08da) (w 0x37c46c48431094e 0xc1f883f50a2e 0x23cc64989091a7e 0x5ae12288fb02d6)) (q (w 0x23ec6498d591211 0x88a0b5c24502d6 0xa7c10441778dfe 0x11b62fb8574848b) (w 0x9b241ec1fd1bc5 0x10c2523c5c3011a 0x2e7e2388d35094e 0x1db2649c9890681))) (q (q (w 0x24a4009800f002a 0xbb451a8c049a6b 0x45c093876c9a7f 0x454090876c9ab3) (w 0x14ec058819c9be3 0x7f418683309c0f 0x279616f89e49c13 0xe3c30782e10c3d)) (q (w 0xb841374e0f8d3a 0x13c42184e178452 0x90c22c44f1806e 0x22aa70dcbff0872) (w 0x404083883b1432 0x387601c82089433 0xc9c13882bb04d9 0xad410f4e1f94e6)))))))) (q (q (q (q (q (q (q (w 0x2412710c5830b0e 0x43c35c4e238abe 0x543db4e3581f6 0x38ee415800f0026) (w 0xcfa71fca351609 0x25a44b98e419312 0xa941ad82829c87 0x379a722c69b0d2e)) (q (w 0x21ec18d4de78362 0x254288816890f7 0x388e2db8e229c8f 0x18dc4eac53313a9) (w 0x9f41d34e498c86 0x76c07043a784ee 0x2a144ac40e183ae 0x262c726c7371c97))) (q (q (w 0x2245e387529c9f 0x2c9c1a44e518102 0x2c9e443830b0cba 0x14123e2c4d30f89) (w 0x394e21c8bff138a 0x395619980df0ea5 0x1d4c72bc12717d1 0x3966185813d0276)) (q (w 0x28d272dc65116ad 0x101c6514e5d83ea 0x16cc439888300ea 0x161a651c59b0b82) (w 0x328c442843916e2 0x220443f887d09a6 0x19ac5aa859b0a2a 0x19440ee81d91556)))) (q (q (q (w 0x328e1e18d5a96e3 0x204472fc6511ad9 0x10e42c34b7196e2 0x2f32730c1dd03b2) (w 0x33022b8cd7d0ae2 0x30d25e6c1d703b2 0xd2261ac65d0266 0xcd456c8257146a)) (q (w 0x380212bc30b110e 0x2ef443c8853036a 0x47c40887530456 0x20cc12b80f10256) (w 0x166c18588871aae 0x214e32e8b711112 0x2ef4660c6a510f1 0x398e6008cc09aaf))) (q (q (w 0x22241858d5700aa 0x171c43e4d5796e2 0x198c3e9870d179a 0x2fe4105813b1022) (w 0x1d4c08f833515b2 0x166c18588871aae 0x21cc32e8b711112 0x802429c87f10a6)) (q (w 0x4cc56c8a350f0e 0x3304443830b0cba 0x21fc5b88889132e 0x80643f850910a6) (w 0x28d42ec8b271981 0xc2c4438ad917d2 0x4cc12b8b711112 0x80443f865d10a6))))) (q (q (q (q (w 0x182c38d86ca8403 0x161c16d84b700ee 0x8ac3a942578b0a 0x214e203856a8f0f) (w 0x22224cbc1dd03ae 0x3952593cb710d4a 0x38044084be998ba 0x355e0d780f102a2)) (q (w 0x204272ac1011c01 0x2e4c0d78e5503a2 0x166c44383931066 0x21e41008b711112) (w 0x162c11d4201964e 0x18d45de8aad1cab 0x2ef402a820117d2 0x2c9c43c8c010616))) (q (q (w 0x96c59283e48403 0xf145de8201044a 0xc2c4438b2710f2 0x32445e28cec8403) (w 0xc2c4438c030f16 0x222c5f4c67b0cae 0x2222100c23f0402 0x33b62cd8b710cc6)) (q (w 0x21f44428bff1101 0x17242ea85bd1106 0x33b43e48a4b03b2 0x30e2100c20110e6) (w 0x4ec3a94c39824e 0x2c946604ced827a 0xcbc136888b044a 0x49c0fd80891872)))) (q (q (q (w 0x2224100888719da 0x33044454c3996e2 0x195c732cb251983 0x2fb44438335065e) (w 0x2dc4444830b1872 0x399c0fa8bf89ccf 0x1d4a733cc39110e 0x399c734c117024e)) (q (w 0xc2c61c834d0456 0xa0c2b08aba9873 0x221c19681f503fa 0x195c731888a9577) (w 0x3992731cb711112 0xa0c7318331073e 0x221c0718abb0792 0xd34116895517da))) (q (q (w 0x2aee5b888890616 0xa0c14b8e6318b9 0x7ec01482710792 0x25541158abb0ea6) (w 0xc2c443834d17da 0xa41364abb8402 0x39741364e6383f6 0xd1c73187530092)) (q (w 0x397606f8201110e 0x17cc732c6a51115 0x38042ce88830aee 0xbdc43c4e67837e) (w 0xa441982711cce 0x22140fd8037025a 0xd2402a822d0ea6 0xc2c55d80df1cba)))))) (q (q (q (q (q (w 0x20441008b711112 0x28ca55dc0f11872 0x16a443e4e5d8786 0x221c5398e649ccf) (w 0x4fa732cb711112 0xd241b4822b01ca 0x2fe451a82831cd7 0xccc197863503ea)) (q (w 0x2aec18588871cca 0x30e61858d551872 0x25541a480e50f0d 0x7d414183bf06d2) (w 0xccc197863503f6 0x2aec1858887164a 0x21e46518c3910f2 0x2eba3c3c30b1872))) (q (q (w 0x95a55dc30b03a2 0x292c634824d1cc2 0x198c3e987c90e1a 0x40ec8abb10f2) (w 0x9cc0ee81d7000a 0xf2c1a48233110a 0x220472c88830b56 0x1e1c4398bed1022)) (q (w 0x161858b711112 0x95e2d78cc71799 0xea2139c233170d 0x2fa406880d5032e) (w 0x21f413e8277099a 0x16c63482cf04ae 0x1c34126806f0fe2 0x2dc444486630fa6)))) (q (q (q (w 0x21cc00281d703b2 0x65e18583330f0e 0x1fc40cb88871761 0x1f4c386824d00de) (w 0x1e1c439866303ae 0x2dc444481d9000a 0x18d43514005858a 0xc2c37882c3000a)) (q (w 0x220a002c30b1aa6 0x16942d5888504e6 0x222418586f1000a 0x1e1c439820116e2) (w 0x65e1198d52800b 0x3343f842578616 0x20cc70081bd1aae 0xbc09680291022))) (q (q (w 0xaec1188753024e 0x3c41e58349058a 0x222412b88850b4a 0xc2c3c3887316e2) (w 0x160028bed01be 0xa0a12bc5eb0ad1 0x17cc2a485750406 0x14100888714e6)) (q (w 0x16ac441855f0cb6 0x2dc444485a5110a 0x2f62100c78710e6 0x21e4139cd750c1a) (w 0x221c100888b0d4a 0x169444285af10fa 0x1e1c43985ab1106 0x2d9a100cb711112))))) (q (q (q (q (w 0x73c06a4abb83a2 0x17cc4414b87899e 0x30e62b588829763 0x3302663c54b02c5) (w 0x22244438b2514e6 0x21e2002c00516e2 0x2aee44386a51576 0x148c660c29909d1)) (q (w 0x33b443f8bef09a6 0xccc62e80f10256 0x221c55d888b0cae 0x222400282010616) (w 0x1e1c5f44bef96e2 0x33b6037814e97d3 0x1c343f8806f0499 0x21e43e98b6703a6))) (q (q (w 0x2fa444586a50cc6 0x8040eb888703b2 0x21cc5f78811000a 0x165b888890f0e) (w 0x4c00a800f0ea5 0x1600288808403 0x368a3c3c5f913b1 0x220c44281fd0be6)) (q (w 0x166c32b85a90b46 0x2fa64b98df896cf 0x2fbe3318ddb0681 0x166c6a9c1db03b2) (w 0x274c444800510ee 0x146a988769aab 0x274c72cc8891aaf 0x29cc7348de49ccb)))) (q (q (q (w 0x25470b87fd08f6 0x167443e88850992 0x222432b88870b52 0x39b67328d5513a6) (w 0x2f545e980951c3d 0x17cc5b3857510fa 0x220c0fe8657110e 0x35544e988891cda)) (q (w 0x29cc6f24e1f9cca 0x187473485730c1e 0x13242af87fd0be6 0x16ac43e88851106) (w 0x387c43985af0b4a 0x195c4438d551cca 0x354a3fec9d31112 0x355600288770b5e))) (q (q (w 0x35544398b671aa5 0x1464444800510ee 0x1ff63fe851710fa 0x35560ed81d90681) (w 0x20cc0df81010291 0x1cdc371867b14ae 0x21dc3fe88111aaa 0x13443e64de5800a)) (q (w 0x6bc0a4850101e2 0x220426485350ab2 0x2a1437186570a12 0x1ff44088d550e6e) (w 0x21fc3e6c00510ee 0x16bc4394de59bca 0x379443e8b6796ce 0x35544b987c90cc6))))))) (q (q (q (q (q (q (w 0x21f26f2c00510ee 0x1f366ab8b670f9a 0x17ec1f28de10c45 0x16ac43989e50992) (w 0x2d9c43e859b110e 0x19f41ca869d1aae 0x379443c8657141e 0x21e41ca869d1762)) (q (w 0xb946e54a0f9bca 0x19f42ba82030506 0x221c2f986990c7a 0x379443c83950cae) (w 0x355c5b3887d0b36 0x6bc1d68c7696cf 0x21cc17b89e907ca 0x4045b388830b56))) (q (q (w 0x283c291853d1066 0xe546ab87cd10fe 0x1443b8de510f2 0x37a23e6c7fd1022) (w 0x283e3e688890cae 0x1f3444486570cd1 0x1f342e8888896cf 0x1b1c3814bb196ce)) (q (w 0x21f403a824d1bc3 0x75c0ed81d91762 0x1ff4408800510ee 0x2d5443f47fd941e) (w 0x1ebc542850309a6 0x22144408bff0872 0x17342e0887d1106 0x2d9c3fe88730bae)))) (q (q (q (w 0x1f360ec87cd1112 0x2b823fecaa30a01 0x7d41344a0f8406 0x2d9e2d288849547) (w 0xfaa5d8c4a70855 0x134c38c4de583a2 0xd0270fc1dd03b6 0x39b63d88e658e72)) (q (w 0x2c9e3e68b271115 0x21dc0ed81d91cc9 0x39a47284e6f800a 0x2c9470482829ca3) (w 0x15d411485f71cd3 0x196c2af81fd04d2 0x16bc441887305ee 0x2224443859b0b52))) (q (q (w 0x39c6593887916e2 0x17dc13482291cd1 0x2c9c43c888705ee 0x157c32d81fd0aea) (w 0x2dc472c4e698b6e 0x7440958e469cb3 0x341c2648a9e9ce7 0xbdc3e688870c1a)) (q (w 0x39a42de8b2710f2 0x21f47388d529a0f 0x222400288771a0e 0x39bc3e9400596e2) (w 0x22247388d569a0f 0x9cc4414e6996e2 0x2dc444488870b1e 0x39a443e8b2710f2))))) (q (q (q (q (w 0x16683800510e6 0x3822139c4df180d 0x53a603c65b070a 0x2047284d07837a) (w 0x2f3c3a94e518cb6 0x12c32d8bc717aa 0x27942e4826904e2 0x2c9c43c8887180e)) (q (w 0x17ac5cb4bc783fa 0x27344bd8577169a 0x53c5a986df0802 0x21f404987f1037a) (w 0xdac2978e590b46 0x21fc08d83311066 0xa43a9830f023e 0x39444088bc701e2))) (q (q (w 0x9c4134805b0096 0x7f460389e50b92 0x222c5b88889110e 0x221459388790f9a) (w 0x355a3a9c65b000a 0x22143a988730b4a 0x1d4e5b88889000a 0x2214441859d1cb1)) (q (w 0x1d4c5b88889000a 0x1e3c5a58b24800b 0xe0441947539b16 0x76c0788125063e) (w 0x1f36002887503ae 0x15ac2b485ed0821 0x1fc60ee81d70002 0x166c2d589bd1111)))) (q (q (q (w 0x26f47238872937b 0x44436d871f0fe2 0x21e441981c5063a 0x40ed83770702) (w 0x1443a81d7000e 0x287c3e6814312c2 0x220c18c887d10fe 0x76c43e85111c22)) (q (w 0x1f34002887503ae 0x2972000c87f143e 0x2040af4007878a 0x27a443946db827a) (w 0x144c4448d530b5e 0x222238fc879038a 0x1c7c43b8abb0a26 0xc641b583811066))) (q (q (w 0x21fc0eb800101c2 0x21d438c84d1143e 0x60ed81dd000a 0x166c34685c51915) (w 0x287c0eb83190cd2 0x76c002887512c2 0x38443a471f8c9e 0xb3c63440e1800a)) (q (w 0xf142ea887307ca 0x166c33187d30e1a 0xc641b580e110f2 0x287c0eb800510ea) (w 0x142470847cd83b6 0x322a4dec4d10fe3 0x1c644b089bd0d1a 0xc7418c80f103ba)))))) (q (q (q (q (q (w 0x21d40eb81db143e 0x26f643f887d000a 0x8b4482846514c1 0x16742d5888510e6) (w 0x13d431b86591106 0x18dc27b4b2789f6 0x2984230846b120a 0x16ac4428873045a)) (q (w 0x2c9c20e88830b3a 0x1c6426889bd0a6e 0x3c4070887903ba 0x287c18e80ff1066) (w 0x1443a81d703b6 0x1c7c444887d0f9a 0x11ae000881110fe 0xbdc1378bcb088d))) (q (q (w 0x21cc2af822d1c46 0x16a42d788851106 0x1f36225859b0b46 0x16c0cf8dd304d9) (w 0x10cc2008459039a 0x8b432c8e2309f6 0x2f2c2238904937b 0xbdc27d826f0c6e)) (q (w 0x26f4441856b0802 0x112c0ee81d7110e 0x14dc11688890f9a 0x398443988850b7a) (w 0x1c345258763179a 0x198c3e987c90fa2 0x13444b0846b0f9a 0x38443c81dd0e32)))) (q (q (q (w 0x20cc18c836b01e2 0x1c7c444831d01fe 0x75c0ed8a1f10fe 0x1443a80011022) (w 0x38442008c3888d7 0x7740eb850f1ac2 0x2f3470288728a1f 0x2224327850f10fa)) (q (w 0xd0439a87091aa6 0x37a2287c1db03b2 0x35c4618471f8c9e 0x221444182f7189a) (w 0x1c7c44485a30b52 0x29e4444471f910e 0x166c38f88730b5e 0x14dc0e685588e3f))) (q (q (w 0x21f43e6c4c90a12 0x3fc419850f0e3e 0x11ac43b831d01e2 0x440880e110f2) (w 0x75c0ed871909a2 0x21fc002887503ba 0xc62000c961143e 0x75c0ed80e18d0a)) (q (w 0x287c000800510ea 0x164c11784468003 0x157c306846b8b22 0x16a444288731106) (w 0x166c43e85a30b5e 0x167420e88828a1f 0x166c30688851c7a 0x35d45b388728e3f))))) (q (q (q (q (w 0x21e438f862305ee 0x166c43f88870d4a 0x143c284850f0992 0x43e5866310fe) (w 0x39845ab88848a1f 0x43d48a6b10fa 0x21fc28788890c9e 0x222453c887e8003)) (q (w 0x6000859b0a1e 0x22145ff8a4d132d 0x17142dc887d1106 0x7662cd81d90ba2) (w 0x387a287c001165a 0x35543998a1f01c2 0x1443a81d703b6 0xc441a440e18002))) (q (q (w 0xc641b58aba8e3f 0x1443a81d703b6 0x21e24cbc0e110ee 0x20cc35281c71522) (w 0x265c3968a391826 0x134c0028875110e 0x38600080e110ee 0x386070850f1111)) (q (w 0x13a2287c5150ccd 0x1cb43e08a390d06 0x20440838adb0e4a 0x76c00084d301c2) (w 0x6002887503ba 0x18341e58d3f0c45 0x22142648887196e 0x222c2d4859d10fa)))) (q (q (w 0x25cc6aa88770002 0x287c3e586630b36 0x386002887515b6 0x19c44458d6b1105) (w 0x3842d5887290ef 0x287c3e5866310ee 0x41c2748adb0a46 0x7740ed87c10002)) (q (w 0x386269800510ea 0x1a5c2b9852315fd 0x221432985f30abe 0x166c2d585a51106) (w 0x132f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8389320739),(1,1491011),(2,1482787),(3,106115154387104),(4,1703885830509216145507382959587332),(7,15705145477),(9,15705145479),(10,15705145491),(11,702641815212294172),(19,130868728892618215167950853),(25,4624934147632914851794182187778205),(34,15680047735518695325703),(90,66498483964537087500370053),(97,47522050948155554692716881770698645508),(110,15384953880132746117139),(112,124834135206163974155690009),(117,108504818881517118028062745),(118,15680200877151237996552),(137,13208337187768912715823),(176,65289410570967669760229511),(181,1253443),(184,703177750965524787600768081940),(186,36875853429412795251048468),(187,14647174191377277050886),(189,1139516820744904864),(192,250090185208498723104602972189),(193,86441627476100410117447709),(197,3210116313278843166745),(199,2398324455051685519386),(200,1044962121103188137),(202,66800973678358627643179140),(203,127005875388591),(213,127558852845766),(214,1855533629716447300),(236,1121524406159056931),(248,10773132750418941878276),(249,10773348923201055662084),(256,15705145379),(265,17614360195764927671581866039235985412),(271,10846928735012546469894),(272,10847144907794660253702),(273,10847144912193109417990),(290,810740302977540228),(299,13135149190774271000612),(313,7969952817076222886035),(314,14794766160564486242338),(327,8449581680389965160595),(329,130870204740245898366582796),(332,22885113960),(343,11437229051170506792998),(344,10330559509787811454981),(348,126941269622481847775969294),(360,122105418783587037975224354),(369,9150454357554480742416),(375,108202919607636520111366185),(407,103366241058964),(412,76473192193778621430956192),(418,257522661221316976362241056806),(427,574473094970082798742581878982),(428,124826092160020613624643610),(435,1053948427489345696),(451,1053948428361777309),(455,1139539361270186141),(467,1135012671898681519),(478,262462633466178950501803245598),(503,80273342496835),(507,16980418748),(508,108311694327940),(509,109411205955716),(510,116008275722372),(511,124804368744580),(520,11953868503918762827780),(521,11953940561512800755716),(522,11953940565911115702276),(532,1026937276964864197),(533,954875284611965060),(534,1067478469435760772),(535,1026937276696404100),(536,1026937276964839556),(545,15053002578593220976646),(547,13423403142),(548,15436669062),(554,16980025501),(565,8781695141208057774249),(566,9003056068993060544676),(575,16711876777),(576,129757943226576),(578,139102516682909),(579,15053020595190753755202),(580,112709740839044),(582,76473745623141672069537960),(586,126034354072506568654069837),(596,7969952822025367494789),(624,14228807826),(632,1026942224767164565),(634,990910679573102740),(638,9335115471769868869780),(647,136905574121673),(649,16711852185),(656,15385134047211947704346),(672,7969952819276588228755),(673,9002984002601856114836),(676,1139544861512794299),(681,76473782561671316877549744),(688,15436906723),(694,25692699239116721896177684),(695,13134824933800324931652),(696,576949277280112967647269109913),(699,1062977070777794724),(702,1071984270166614182),(709,9224421502574499651762),(710,1121527164670107874),(711,206716307021865),(749,1603340298196131876),(751,108312969494662),(752,16980582601),(760,62871706577752443885592712),(770,1135037413527748780),(773,201218077605934),(787,63140865368410444705342629295335899156),(793,1945622115810689074),(815,7563957791726800871560),(828,1540287703248683081),(846,139104060407996),(847,11363577188362316300313),(853,14351864145614343290884),(854,1121531005711491109),(855,14499438098204019703812),(856,14647012050793696116740),(857,1337603177880895526),(858,124824616379946375282065427),(859,14942159955973048942596),(860,15089733908562725355524),(861,7748447747163028619411),(862,1878051627853299732),(863,3837386685926659776550),(864,3514653),(865,14352044302795457003554),(866,3547445),(867,227052842532902),(868,126034501461787381667758092),(870,3252489),(871,3350793),(873,3350797),(874,128452353101016640017170444),(875,12433582936723997425730),(877,6752269527285920596103),(881,3514649),(882,3547417),(884,3416349),(885,16783369638942690720659733891573227525),(886,139104663568468),(887,3547421),(888,131403921899695),(889,3514655),(890,3547423),(893,187468410421256),(895,3252519),(899,10957658747848140128288),(900,3481897),(901,257515709381291302889053274120),(902,3547433),(903,14499618272979467206722),(904,14610298719827390726178),(905,14794766178158820032578),(906,14905446625006743552034),(907,15089914065743839068194),(908,1878068121400131634),(909,3187055),(910,3252549),(911,104466155495590),(915,2531609),(916,3121461),(919,12581062294478367522841),(920,2548009),(924,3547447),(925,3318085),(926,235851083300934),(928,869298093987987519),(929,129202415255684),(932,8560320698775009566884),(934,3547457),(935,11363464595622852796441),(937,128655813943456),(938,80273342496875),(939,756685010740740136),(941,12544348966810663755801),(944,3481929),(945,3514697),(947,1026900988382969956),(948,900800198816596040),(949,14610298737421724516418),(950,954843394345042004),(951,2150158270771006118241827568320546),(952,864771401797632064),(953,1639378441399271473),(955,1134987379439861884),(958,2941269),(959,12581242475300793319484),(961,309515538334606165947242061853),(963,139104597156028),(965,139100503294127),(967,106115020202144),(969,80273342496854),(972,819735405523927094),(973,1035908187637710950),(975,4464580466589988864008),(976,119309965181104),(979,13245230659421577183240),(981,3449191),(982,3481959),(986,71636972302900499045367829),(987,684627416702812184),(988,215511728767022),(989,810728206269186100),(991,657604719426961424),(992,1860053722890649650),(993,14315051745353585434628),(994,3800484190580992712740),(995,881506399244266231986032812052),(998,117111478821021),(999,9003002018649833898131),(1002,139102718173332),(1003,7084373967159050666048),(1004,19647073949303002817093661),(1005,3121473),(1006,107598382910851808959569961),(1007,1121526065091354820),(1009,126034354072493372836585513),(1016,1031441426750709908),(1021,9150634525732254580777),(1022,391858251249369126),(1038,1134992872366907445),(1054,1031424932129874068),(1055,1026930674324283433),(1065,107598235323386772274618404),(1070,8449599694788474871961),(1071,80273342496798),(1083,990860095997640739),(1085,419245489656327939787882393938688118669316),(1098,419245489656327939787882393942537349005318),(1111,8449581680390435315848),(1122,16778797231),(1123,1031443076219478152),(1133,100616455241875),(1144,16644669560),(1146,15385071003414905503780),(1148,887309742174822532),(1150,9150409303414520447096),(1152,1396151622304153631),(1154,8560329705973257527465),(1155,626466878999079603339101806748),(1157,1116972980930379896),(1159,76170776109298042581254292),(1193,99517413433477),(1194,104465887043734),(1195,846776247090651269),(1196,22951944277),(1197,6383316631413488566420),(1198,128655814025388),(1199,69823140833611887920095368),(1200,3416421),(1201,27716673606),(1202,391851652635893768),(1203,11363577188362450542617),(1204,3383639),(1205,2810185),(1206,108210298305266001851637798),(1207,3837386685926659776553),(1208,463918595274367017),(1209,3383607),(1210,2287643984012358393864),(1211,2287643992258695602196),(1212,3136225745947647541273),(1213,3416445),(1214,76473266007791357574488214),(1215,1400686560898859058),(1216,8117288054694178078860),(1217,2810137),(1218,18858303570),(1219,3210102804129228464145),(1220,22951944243),(1221,170428463505461),(1222,139104597410012),(1223,139104060408021),(1224,1531274456680013844),(1225,188022327517254),(1226,11363757329598631878676),(1227,6896645738463774657466021146075171),(1228,11363464594523139842073),(1229,11363568183911840456729),(1230,1067452076055625780),(1231,134702322122872),(1232,13208364209916567396422),(1233,119307280253000),(1234,119305065267224),(1235,139104597278908),(1236,70126147096801536703266948),(1237,2810197),(1238,2793793),(1239,977373488384475176),(1240,139102986404021),(1241,139102986444981),(1242,1544781406935744532),(1243,3210116319878463389716),(1244,391859901523591188),(1245,139104932921560),(1247,139102986346669),(1248,119307279958088),(1249,119307279974472),(1250,2941271),(1251,2548021),(1252,16779108542),(1253,136903694819497),(1254,3416405),(1255,73753182891143743537709225),(1256,11400380605617169367072),(1257,16980582616),(1258,9002984002601856114889),(1259,119307279859742),(1260,139104597409980),(1261,6863004042621361627236),(1262,37782732284096247601995805),(1263,160950945671151468505186172948),(1264,16711876809),(1265,689132662241525788),(1266,1053948428160475305),(1267,8117540287063462060180),(1268,106115489931424),(1269,1873515038850056200),(1270,120960776216736),(1271,7564011842069356322970),(1272,977366891314610204),(1273,1387138925356941332),(1274,136905640345652),(1275,139103590645948),(1276,9297848145814540156980),(1277,139104663273524),(1278,139104663568436),(1279,824256599686299783),(1280,1103491867922202676),(1281,1098981675319402643),(1282,1098995419684708499),(1283,106115624304809),(1284,846776247359185044),(1285,129757942775983),(1286,1139538264442929327),(1287,9335097462319832539309),(1288,1697890048424689684),(1289,8560185559446818193543),(1290,855784545856962695),(1291,130857454837965),(1292,626473225859560463716573192213),(1293,76473561155696537263022254),(1294,1053947328648847525),(1295,3416373),(1296,139102986543292),(1297,139101979771037),(1298,1265544484197122068),(1299,2793781),(1300,25692699239112873404039188),(1301,2924885),(1302,257522057164249056065618214932),(1303,139102516584605),(1304,9335151479123860496532),(1305,855784546259771542),(1306,128655679742124),(1307,128150748948012475185659933),(1308,3514709),(1309,810736453880905780),(1310,954851641956925504),(1311,88520954396736),(1312,1044941227764777096),(1313,139102986403949),(1314,8560329682331811217544),(1315,8523301078498788278405),(1316,16711876821),(1317,3383655),(1318,2941285),(1319,1139541563179573424),(1320,15384967400829514850324),(1321,16980287676),(1322,1040442026653720711),(1323,139104999612573),(1324,1071984268623323333),(1325,1053961074020753568),(1326,106115624149152),(1327,1139538263033618601),(1328,905329639316308104),(1329,1139516820409262233),(1330,2531625),(1331,7969754636151019479173),(1332,8560262144832491298952),(1333,16711852233),(1334,5608458756888971116553),(1335,2150145892881844370974053398265860),(1336,51509735027119074808543427316129251332),(1337,1139539361270243502),(1338,1387141674270367780),(1339,1121496924677243028),(1340,16712007893),(1341,12581147876616525348872),(1342,1396149973036736550),(1343,62871706505693199774892168),(1344,107598235323386771133603881),(1345,9224471039422762541239),(1346,3514711),(1347,2810167),(1348,170979897262150),(1349,89464348029142593159110694),(1350,1053942930132549804),(1351,107598124629397786098835497),(1352,1053948427959009437),(1353,16980582632),(1354,8412616123095850721344),(1355,136904768790744),(1356,869299193499615293),(1357,1071984268019105965),(1358,130857454665901),(1359,76171108339870595209101516),(1360,16845750444),(1361,8560104498502420471974),(1362,391851654179627046),(1363,12544240884268099321929),(1364,810733700538114069),(1365,16712007861),(1366,106115489980583),(1367,102770058275970783453151252),(1368,130857723297873),(1369,76171108339870595208839340),(1370,99135643779503741924089881),(1371,8412616116498780954676),(1372,1098981675453816996),(1374,15975348768584749072392),(1375,8634116660276118233255),(1376,11363577185613537116185),(1377,1026930671908069381),(1378,9003042535651304448173),(1379,99135754459968184181399577),(1380,89464347903039054343880729),(1381,1053946228801650845),(1382,9335151507164830122148),(1383,2924873),(1384,7379400237759766667285),(1385,2924841),(1386,9335178535360200933549),(1387,7379454324941129851014),(1388,1098977826827509908),(1389,1387155418031349785),(1390,257517220870620737397615394824),(1391,756683907134595081),(1392,9335097462319832473764),(1393,2793753),(1394,3136315825085611188244),(1395,2810165),(1396,31433842382079912250122248),(1397,154487222845510),(1398,3210116313278843133972),(1399,3210102802481504731174),(1400,16980582631),(1401,137454926962871),(1402,15975263202941212065817),(1403,187468880224276),(1404,3394583760613008416788),(1405,27808430166941764950327304),(1406,648565628093014025),(1408,1396151622304055327),(1409,3394592769461530599444),(1410,16980492478),(1411,1265540635704983572),(1412,170427993727014),(1413,12618969110135272038438),(1414,8560320698775009263749),(1415,188022327394355),(1416,89464237222577360865640456),(1417,62870636653085369849487502),(1418,8449599696438547349637),(1419,9003002017000365522965),(1420,9224471039422963835027),(1421,954848893111279751),(1422,267426484283608800526548410404),(1423,2941225),(1424,9298023808193998979227),(1425,7969898756287098986644),(1426,1053948428361834670),(1428,623995531359238162279860240532),(1429,1099007515923202199),(1430,16712007833),(1431,279256165937225748),(1432,990910679572709445),(1433,2924887),(1434,571997214337965579348380541060),(1435,130857454641328),(1436,1368207),(1437,8633945525689905315985),(1438,6715317451105014849557),(1439,12544348967910376710164),(1440,12544348967910376710169),(1441,16712106197),(1442,16712106213),(1443,9335106469516872687776),(1444,9298289522221348257940),(1446,12544348966810663755796),(1447,7969898772232433442952),(1448,17613853160286055090968586459025743899),(1449,27808430103891370167140360),(1450,2040021),(1451,16712106215),(1452,10201784453),(1453,1076488969305669804),(1454,25692699239100777366757384),(1455,50583374045204),(1456,900799093062967305),(1457,869298644079460476),(1458,1950076232515354632),(1460,56826376431345253139759244),(1461,990910679036272800),(1462,841868142865338988141386137620),(1463,136905574097097),(1465,9003038032051945513128),(1466,106115489988765),(1467,841868142126996347231526092820),(1468,109413689344135),(1469,614092010897345138692159750264),(1470,108211478896886720403914790),(1471,1044953874296242312),(1472,2040009),(1473,16711999704),(1474,12654934849062871531528),(1475,792717656788680840),(1476,7969745628951496278151),(1477,187472571678790),(1478,3800443658184346378260),(1479,73752444805181622010978437),(1480,8633945521841279074461),(1481,1053948427959181472),(1482,1139529466739499168),(1484,136904970149960),(1485,12581165904211053658180),(1486,881489779466072385641662685252),(1487,586853704731496090487578239174),(1488,1121524414547656776),(1489,69520245214845787398537369),(1490,7969898751339095335045),(1491,1044961020786090148),(1492,3481957),(1493,136904701681880),(1494,16711999641),(1495,869295345343258784),(1496,1067469673342738564),(1497,1130537659506532500),(1498,102768029566521018336034884),(1499,1044962122310148135),(1500,25300754502),(1501,8633945524590527905937),(1502,106115154460838),(1503,13134969046789176180772),(1504,103366240837765),(1505,1035937873579024425),(1506,139105000005820),(1508,6896633338210592205112012689809490),(1509,1044962122310688903),(1512,1071983718196297894),(1513,124807187701924),(1514,124806717800596),(1515,9335043411976069284000),(1516,130857253281968),(1517,25942836127355921462632720756362311845709443399697),(1518,134706147893431),(1519,1040432131183132807),(1520,9335115476717939490980),(1521,257522661221316978011508498470),(1522,108202919607636519171989542),(1523,9224227821401236897926),(1524,20871848040),(1525,16778772591),(1526,100617462079638),(1527,544992733207871526),(1528,76473819410093227761827990),(1529,139103590424749),(1530,70126220906302428157116551),(1531,12215050373),(1532,1053942930266751126),(1533,792721505079361672),(1534,13208337187768912887846),(1535,13208332683068834390054),(1536,106115154485398),(1537,1139539361270259893),(1538,130854635815084),(1539,1031430430090764457),(1540,16711876789),(1541,1040450274668380295),(1542,453139858071396603970599354503),(1543,104465887043719),(1544,1139539361538744494),(1545,12544348966810663952413),(1546,1135011022027219100),(1547,15973466291),(1548,1139539361538695328),(1549,73752444949314401467441285),(1550,13873086560494963662889),(1551,9298185943824139460677),(1552,99517816037510),(1553,125355601207437),(1554,1121499673590669476),(1555,1053942930065424534),(1556,972888033719558280),(1557,3969674219586581375372662935562599130225475618),(1558,8486403092793753395252),(1559,129757943226544),(1560,129757875667113),(1561,119998505561551667108003844),(1562,959366238378991749),(1563,9002835366219214913669),(1565,8412670170691841892436),(1566,959382732328190084),(1567,900819985864597567),(1568,8412616116501197168692),(1569,9298185943824139755625),(1570,1053969318680010888),(1571,127005606879398),(1572,2398346975800010727444),(1573,6752319063033396625460),(1574,1040457420756091049),(1575,8781695141208057634985),(1576,127008761110697),(1577,106114684674208),(1578,869295345209041056),(1579,1139539361538695313),(1580,9003002017000365129797),(1581,7047444454062500708488),(1582,1098981675319574661),(1583,564567155771003225575670390932),(1584,102762421323924269040902169),(1585,16711983305),(1586,76473561128674939498832040),(1587,10921224649951651635236),(1588,1333122667527872547),(1589,170428463505427),(1590,1139548161054572749),(1591,139100838273117),(1592,227054990303302),(1593,1261054627055607827),(1594,170429872848951),(1595,27808430076882417256439828),(1596,1139544860908814523),(1597,7969817696441138839687),(1598,126035018141776923609833493),(1599,73752592536779443454517405),(1600,1002751380351690879196421210116),(1601,13691781184),(1602,812120101569144593535388164121),(1603,1396146124410396679),(1604,1261030437799796743),(1605,1603406818918072355),(1606,66497856892333821558669452),(1607,1071984268623028369),(1608,16980025517),(1609,1540401502701936678),(1610,37480722203628425615786028),(1611,107598382910851807147368453),(1612,207996898847158477818943389702),(1613,1098981675453816980),(1614,2924853),(1615,1139542110049312935),(1616,13208337187766832357414),(1617,869295345343258793),(1618,126035128849273411609469005),(1619,4464598511778985189412),(1620,869298644079050780),(1621,1139516820879220884),(1622,106115490046128),(1623,27918278760),(1624,28992020584),(1625,18858582120),(1626,544992731664162824),(1627,16980435134),(1628,1396220891536703526),(1629,139104127295679),(1630,127558852673712),(1631,13134568226422474448964),(1632,4464580490782197825556),(1633,1139516820879220900),(1634,100617462005910),(1635,995414275173564564),(1636,104465887043750),(1637,1139544860908814515),(1638,9335043396581295685780),(1639,307042075775525141743355133986),(1640,107598235323386772811522116),(1641,134702322122836),(1642,8523251546600273993878),(1643,89464347758918367367462917),(1644,128658162942052),(1645,89464348029139843910148101),(1646,169876694179860),(1647,76170185763930494244798588),(1648,257506036793989633953746812936),(1649,201218077605927),(1650,127558852591782),(1651,128655813984433),(1652,106115154485414),(1653,4464580457792821952520),(1654,10330361346455935025169),(1655,1044962122311065775),(1656,1671254),(1657,869298094457880751),(1658,65289853509026811628535944),(1659,1531274456948449348),(1660,31133566412661804285370376),(1661,10367538587771379154952),(1662,130857588760753),(1663,99135754586070623149162501),(1664,257522661737762751783578664968),(1665,959372835784401053),(1666,13208332683068297371689),(1667,10330307299411780313096),(1668,1053969320156668097),(1669,136353469243512),(1670,604183655912936430039030988932),(1671,604183655912936430039031259283),(1672,136902687924377),(1673,983009019136208714960434626585),(1674,1053954476212527250),(1675,1053967670822109381),(1676,604185469744401222200643354772),(1677,2941239),(1678,1878047779361161236),(1679,19647073881740212246355976),(1680,69519986937908557700579462),(1681,27808430076882417256472601),(1682,31132127499062362874519560),(1683,1139539361538760885),(1684,1130537659036631188),(1685,15385071003414905503812),(1686,106115489857681),(1687,129205569724432),(1688,7859209291241918349444),(1689,120960776249504),(1690,14228750420),(1691,188568391852052),(1692,73752444949314404689027219),(1693,136905573990601),(1694,2941209),(1696,16980287693),(1697,73753109032085114106265757),(1698,604183655728356383366185123981),(1699,107599010100150317097787465),(1700,1139529467276443844),(1701,16980476117),(1702,3456759802610970293228846808983953707645419524),(1703,13208337187768711651407),(1704,12101960385859286540356),(1708,7822234722908043788372),(1709,855784546461147305),(1710,13423403159),(1711,12483518615),(1713,1139548161054310561),(1714,9224471039422896685202),(1715,16980582553),(1716,1040432131183288470),(1717,139105000005852),(1718,16712106137),(1719,15827720793143261036564),(1721,207263781003334),(1722,128658364178609),(1723,1044961021591658672),(1724,16711983320),(1725,16711983257),(1726,959366238378950809),(1727,1139544861848379582),(1728,7969714099905478402181),(1729,136905574113496),(1730,7785431306752970793092),(1731,136904567357641),(1732,972885831676248197),(1734,8486403086198965608488),(1735,1049447026616762533),(1736,972865490711117959),(1737,127558852821190),(1738,73753035317174659844440212),(1739,2028429149014349121198275170451460),(1740,604183654621506695800311414916),(1741,73752887527039391577047172),(1742,959370086871089300),(1743,9003056068993060610221),(1744,414379000178581533),(1745,9003074085041173471396),(1746,886422498857074000056566865993),(1747,1139544861848379573),(1748,188023401275465),(1749,1040437629546848431),(1750,1035923583082487959),(1751,9039940530147129966760),(1752,2040037),(1753,972894631259308180),(1754,37480722203628425615786021),(1755,56826646978078644729682147108987355140),(1756,4058752127208774099014),(1757,16712106185),(1758,12654934865557425012774),(1759,257522057164249056065953759252),(1760,31133566480230643780583444),(1761,9003042553245503996105),(1762,604185468453016533304583037105),(1763,1035925232349929606),(1764,139104060350652),(1765,129757942980784),(1766,267426484283635822124312592404),(1767,9003042532902391095453),(1768,1031423832416821381),(1770,1261024939771830280),(1771,1261030437732687889),(1772,544992735355641926),(1773,3088695),(1774,1387141674270367764),(1775,2213848007115335213076),(1776,163281168121894),(1777,1031424932129833108),(1778,106115624206489),(1779,1261037034802487321),(1781,8449424035159406223507),(1782,8560140525649903517832),(1783,22951944259),(1784,7822126636516986896468),(1785,1535760461839351828),(1786,990909030104211609),(1787,1044961021121634473),(1788,27649843304),(1789,23019331688),(1790,136904768807138),(1791,8117540287063193264261),(1792,544992731664162836),(1793,2040039),(1794,16712106153),(1795,7563885732483294199953),(1796,9003042535651572883625),(1797,16711590057),(1798,16980418780),(1799,626468995135880870838242975901),(1800,8449581680390569533588),(1801,1261048029985841169),(1802,128656887849095),(1803,1044962118888398984),(1804,71939646596776407743144101),(1805,59489605699247644798192750719882567717),(1806,887308094182588581),(1808,7261830578286269596025549368918022),(1809,1040457421293019305),(1810,11363757328498918924308),(1811,70729281737444505093890196),(1812,972883632652992660),(1813,11363577188362316300317),(1814,1031423831812767891),(1815,8818611126460476784800),(1816,22079807592),(1817,206716306792489),(1818,123615801299355078483943430),(1819,15436669065),(1820,23958855784),(1821,13691453464),(1822,8560325196876743254212),(1823,1139541563313414316),(1824,1540401502701994039),(1825,227054990114871),(1826,76473782561669116780339374),(1828,1022435876964769993),(1829,28790415445),(1830,20871569493),(1831,391859900986613813),(1833,463926292795432998),(1834,5071179339308647699668153648078982),(1835,1031423832416788613),(1837,16711999669),(1838,869295345141883030),(1839,16711590041),(1841,8560104494653659848837),(1842,238047958810662),(1843,900786452974837795),(1845,5071072874954259478919012758519959),(1846,197366028582950),(1849,7859218305040390627481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756145,get4 s2756145 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756145 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43443c8a631065 0xc6418e82cf07ae 0x1f4c38686c518d2 0x222c0eb89970cc6) (w 0x76c3e086710002 0x134c002887503ba 0x322a1ebc0e11022 0x20cc5e2853d1486)) (q (w 0xc6418e836b021a 0x1f4c3e586c512c2 0x222c0eb81db0cc6 0x21e600288750002) (w 0x21f44cbc51713d9 0x145c5bf49bd8b52 0x16a443e80951577 0x13ac291840110ee))) (q (q (w 0x383a43bc59b09d2 0x16a444288830be6 0x14f44cb887d0b46 0x21dc0868833038e) (w 0xf5c43988790b36 0x19c4000888b110e 0x21d40ee81db0f82 0x38440884d3000a)) (q (w 0x13a4086883281c3 0x1443a85230a7a 0x21de1b58a4287af 0x222243cc5171645) (w 0x26f444140e181c2 0x19ec5e283d7038e 0x2044086836b1066 0x2b6c18e83190cc6)))) (q (q (q (w 0x76c07087250f92 0x134c000888b03ae 0x386444800510ea 0xf5e2d58bc51105) (w 0x71c43c8e671105 0x20cc1eb8873178a 0x2044078810d06d6 0x2b6c18e83190cc6)) (q (w 0x1443a81d703b6 0x1b143e087cb0ce2 0x3843c2877b139a 0x222c0ee81db1112) (w 0x764002c4d30002 0x222c002864b0cd2 0x14f434d40058002 0x75e31f84fa81c3))) (q (q (w 0x32ba0ecc0f11661 0x77618c81db943e 0x8021ebc6111821 0x14d44c785f9110e) (w 0x1443f80011116 0x132428485588003 0x80651384e8800b 0x2202338c5b91bf9)) (q (w 0xa5c17e40018002 0x20ce01c842a9023 0x21ce2fc84c30c49 0x206a43ac53917ad) (w 0x1294278416b82d6 0x206e32589d889e3 0xa3a43ec12b1ab1 0x1424724428f8a22))))) (q (q (q (q (w 0x220628488c690ff 0x373a441c59d17f9 0x19646e148858cb6 0x15263298548910f) (w 0x381a444c5bd1c2d 0x196c704488b8396 0x1ad607c86b4918f 0x2d223ecc1b50fb1)) (q (w 0x167465349bd8cf6 0x2bfe32e8d0e95b7 0x3212591c00b1669 0x19746a14b278b5a) (w 0x2cd632b8c649663 0x2a420c7c1b9031d 0x42c3754b49838a 0x1bae2d08d008217))) (q (q (w 0x37aa5a5c5bd1c1d 0x16841774b67861e 0x2bfe26f8afe85df 0x3422591c0851645) (w 0x14ac6524b718916 0x12562498494972f 0x369a5e3c3cb1b55 0x16ac49d4bcd8cae)) (q (w 0x24c4044bcf8b4a 0x2144854bd7914a 0x7d46614bfd914a 0x2c00881949873) (w 0x2a062ae8a80832b 0x319600080fd1901 0x3632634c0151a29 0x29b440f4c819786)))) (q (q (q (w 0x38e45404a6d96c2 0x31f42754c858b3a 0x322e3c4867898fb 0x32963318a510f95) (w 0x3992508ca110cc5 0x92a653c2170602 0x168408982b70d66 0x3782359c2ef042e)) (q (w 0x18ca657c2170602 0x1adc208867309ae 0x7c22684990ee6 0x1e942b585691856) (w 0x9341258041194e 0x1b0c39d87b3195e 0x341419d80030e2a 0x157410b85a10b0e))) (q (q (w 0x17740f383010d66 0x18ca339c00105de 0x18ca26ec67709ba 0x1c7433a841114de) (w 0x424c876b192a 0x1aac26a87c28d67 0x1acc33b84dd0c66 0x113424c828b0ce6)) (q (w 0x329c3d2856b0ad2 0x1774682833b0006 0x934020824b05de 0x157410b85a10b0e) (w 0x7bc18e444d8002 0x101c53d84e689bb 0x184126463389a6 0x46cb46738432)))))) (q (q (q (q (q (w 0x13a451383208cef 0x1a5c34c852306d6 0x68c006817c8d67 0x28c239dcc230416) (w 0x40450c883b0c82 0x20ea3b9c0f10c96 0x206408087730a7a 0x2a4a3b9c64b1ada)) (q (w 0x359c40c47b38ba6 0x2ea470d856a8f87 0x1dec3c08a4b0ec2 0x28662ae84d3154e) (w 0x22442cd852311c2 0x16e447288dd0ba6 0x238c46f85d1152a 0x17ac4c64a318b8a))) (q (q (w 0x26362ae8ba90ace 0x1e045b684d311c1 0x2a545188773131a 0x23942cd864b11be) (w 0x17442e288e30b72 0x2636253869c8ee7 0x1dce3b9864b1685 0x28c64b989691925)) (q (w 0x19a253dc4cb0ab1 0x140a3b9c64b0ee6 0x30ae21c8b4389b6 0x324e18e8c9d0ad5) (w 0x52464ec98312b1 0x340621c8582995f 0x24f466c4d098aba 0x3362687c53919b3)))) (q (q (q (w 0x19ec68786970bf2 0x204115826c9a1f 0x4400581389a2b 0x350e7368bfe9a7f) (w 0xd02698c1331a61 0x49c6c04d538612 0x355e51887c89aab 0x37ec4ac4d598b1e)) (q (w 0x19746cc8d7c9ac3 0x7440b44d718256 0x17945ad4d818a1a 0x18ec6b44b5b8b32) (w 0x3c00a87be9b17 0x1f1a6c6c8070026 0x38b457f4d9792c2 0xc0c34f4aff823e))) (q (q (w 0x18dc32184fa8d3f 0x369e0dc814c9b33 0x2d42061c0010185 0x45ed4b518002) (w 0x2256000889497b7 0x1aaa109c0010425 0x435746ab8002 0x29be0008a6e8d5f)) (q (w 0x1ac235cc0010d71 0x435b46b18002 0x1c5600087148d6f 0x1c4238bc0010e2d) (w 0x436147118002 0x9d600082748d87 0x1dba619c0011865 0x4168476f8002))))) (q (q (q (q (w 0x344e0008d1285a3 0x3262004c0010011 0x46674c998002 0xef600083bc999f) (w 0x29c26a6c0011a99 0x46db4a718002 0x21ee000887a9b57 0x9ba000c0011c69)) (q (w 0x242a6dbc0810456 0xd326e1c1150242 0x29142be808911fa 0x1c041104dcf845a) (w 0x16744684dd38d6e 0x1adc38a4de1919e 0x37ae2be834c9bd3 0x37ee49781e71135))) (q (q (w 0x19f41a682250505 0x1aac3654dfd8c82 0x1be2703c0790d97 0x3812704c1f30d6e) (w 0x1bfc10f4e0f8c9a 0x15746df421f8e22 0x36fe0808cae8dff 0x385e2fc84c10c39)) (q (w 0x2dd270dc6b9090d 0x12ac71d4b75870e 0xe5432b89d91366 0x38d60e483e89c3f) (w 0x292c1a0862f0b09 0x391e2f986249c73 0xc724c6c4a51319 0xf5c5824e4983ce)))) (q (q (q (w 0x9bc015826887af 0x396607f88429ca3 0xa940d24e61820e 0x2afc2cb4e65854e) (w 0xc6c0108e089ccf 0x8142bb40218632 0x38260dc8cae840b 0x39a613b827d0749)) (q (w 0xd3c1a582251519 0x38ae1ba8e2a951b 0x13d2201c4031c35 0x39b620f81290a22) (w 0x107c27a802908e5 0x18f432283689cdf 0x39d61e288d29ce3 0xeb43c287391316))) (q (q (w 0x101c3ef893c9cef 0x41c73b84eb0802 0x145428c891b1c76 0x24d426985e30916) (w 0x24a43278b568fbf 0x2e0c72d88bd0fbe 0x9440398d2e8fbf 0x79c2d482cf0e1a)) (q (w 0x1662658c5a91962 0xbdc4514d2f845a 0x1f7c4a68cb11cb7 0x24d42698cc09963) (w 0x27345574cc1929a 0x2abe3e987cb0d8a 0x16ac72d4e798cc6 0x39405d819a9cf7))))))) (q (q (q (q (q (q (w 0x5a40b187430122 0x20ac4268ba51b22 0x9ec0788107021a 0x148c4f64e7d8916) (w 0x1f7c4a68e7b1982 0xf74658891b1cfa 0x132430e49ed87c2 0x16d4658c5e30bca)) (q (w 0x1a62660c9ed127a 0x39f62f185e90ca6 0x164410784330e15 0x1cc2f385e50b26) (w 0x187445184b90b5e 0xb3c6c685b105ee 0x25342f1848b0bca 0x24f4660891b0fbe))) (q (q (w 0x83c2cc470b93da 0x1c2e17d870a93db 0x1a62660c5af1cb5 0x39fe2f185e90caa) (w 0x262a740c04d088d 0xf144698e8397d2 0x3a163ef894d075a 0x15d42b982f71c39)) (q (w 0x166c73d893d0cb2 0x9ec38589291d0a 0x1f7c4a685e70bc6 0x118c2c8470b862a) (w 0x166c660891b0c3a 0x118e2f385e30bca 0x79c660c5771279 0x83c22f824b03be)))) (q (q (q (w 0x178c2f285930b22 0x198c3e9870d0bce 0xbdc4a688a30b76 0x25343858463059e) (w 0x16c42c9445f8fbe 0x79c107893d1cf7 0x1f4c3868251049e 0x3a162f385e50cc6)) (q (w 0x3a12743c1e704a1 0x228c17d8d8d00e6 0x118c22f891b05ee 0x253424582cf0e16) (w 0x1444415445f8fbe 0x1c2e039806f1236 0x2ae417f833f11a5 0x9440ef8e858662))) (q (q (w 0x198c3e987390e1a 0xbdc6c688a30e16 0xeb424582cf05f6 0xf7422f88bd0cba) (w 0x118e3ef894d08c6 0x179c2f282611c31 0x164c02c859084c3 0x177c1308d8f0e17)) (q (w 0xccc323830f09f2 0x179c2f2827b065e 0x179438545df8cba 0x2fa419e470b8bce) (w 0x166c5f48e84867b 0xc961d683250e16 0x98438585b10415 0x1974192833104f6))))) (q (q (q (q (w 0x4cc3a187df129a 0xf7423185df023e 0x1662130c45f117a 0x179c2f2823516f2) (w 0x10cc6ec8934864b 0x1ce41a144639252 0x166410786630fa6 0xeb42f385e508c6)) (q (w 0xc94469870b0b36 0x16ec2234325929a 0x166412d823688c7 0x179c13f85e508c6) (w 0xbdc11b44638676 0x9fc2f284630b26 0x984192833b0bce 0xcfa192ce750fbe))) (q (q (w 0x234c49a84639c9a 0x24a419282ff0616 0xeb422f88bd04c2 0x1f1428b891a84c3) (w 0x234c10b8d42864b 0x317464d891b05fe 0x7ec451865d0a22 0xcbc245820719b2)) (q (w 0xc94494445f824e 0x81c66c81df08be 0x33c4093832f0916 0x122c5e0812702d2) (w 0x17a432b869888bf 0x276c45145df8bc6 0xa0413f85a50b3a 0x1c2c2ba893c8e17)))) (q (q (q (w 0x166c334894d0b3a 0x2cfa3efc5e70bc6 0x48c494884d0532 0xd1214cc0f10256) (w 0x246c4518439042e 0xeb4269851705ee 0x1f7c14c8c9b11a6 0x253c49a8261128a)) (q (w 0x24a23efc3dd0bbe 0x14644a687df0a1a 0xcbc0ef83248fbf 0x33644a6859d0532) (w 0x197432d86511252 0x251424589350fbe 0xf742ef894f04c2 0x5a412f820a864b))) (q (q (w 0x33642ce8299065e 0x253c22f848b04f6 0xc9413089450bbe 0x1d0a3efc3e107ba) (w 0x36440b1833301ce 0x166c385857481cf 0x1f7c32d80e70532 0x253c22f85e70bc6)) (q (w 0xf841ee83250bbe 0x3022073c261128a 0x39c6784299864a 0x39e2458299129a) (w 0x169418082170679 0x253a14cc3ad1cea 0xa6472d43259cfe 0x39c45e8261128a)))))) (q (q (q (q (q (w 0x59c06f81688533 0x29f4398824e867b 0x994451845f842e 0x1c2e2cd82cf00b6) (w 0x246c0d085231719 0x9ec17a85d70176 0x25141ee83e10916 0x271c18e40bb84c2)) (q (w 0x2ec45181e7067e 0x1934494813919b2 0x5f449a866b0a26 0x1c2c0b4833d01e2) (w 0xeb424582810602 0x22f4130894507c2 0xa644a6866f01ce 0x4ec09e87428177))) (q (q (w 0x12c132823a85eb 0x18ec17a8167069a 0x19bc05d88d30cd6 0xf8413f8299129a) (w 0x192c34c40bb84c2 0x39f4712894e84cb 0x3c4090893d109a 0x1c2c125816903ce)) (q (w 0x287c10b82cf0b36 0xcfc39a87090e66 0xdc2bb42998602 0x77c0f38169127a) (w 0x169422f824b00b6 0x1c2414c866f129a 0x228c10b833f0e6a 0xf14469830105ee)))) (q (q (q (w 0xeb42f182cf0176 0x9844a283dd07c2 0x29f205dc0e7117a 0x10e46ec40e7842e) (w 0x143449485171236 0x9844a2848b19e2 0x146405d42998176 0xa642d28e5a8177)) (q (w 0x9844a280bb129a 0x33640f38aae8177 0x122c34e8e7d0a46 0x85c1a142998bc6) (w 0x178c2f4826485eb 0x234c0db8d2484cb 0x1bc1d683c510da 0xbec17b8d8d1146))) (q (q (w 0x251424580bb1c76 0x41c0a540bb84c2 0x17942f486a284c3 0x52a05dc0bb07c3) (w 0x85c6ac445f8dca 0x1cc610b824e8e17 0x22f408382990cc5 0x178c6e485df1252)) (q (w 0xd246d6834a8533 0x1d0e4e286788bbf 0x5a23efc1291b01 0x74c2ac49db8252) (w 0x1664219850494fb 0x34960f388bc955f 0x246c66c80731d0d 0x122c2cd85bb0b62))))) (q (q (q (q (w 0x15d470e85728917 0x363626d87189ab3 0x58a6c7c12102bd 0x4641fd4dad8232) (w 0x2e2602a8b889bb3 0x179470cc4cf0c39 0x19744944e258bc6 0x17a426884d30c92)) (q (w 0x389417e4e5b8bce 0x389605d827f04f6 0x178c20084071981 0x1d46d3886c9983) (w 0x1b942dd891b1146 0x23a42cd86630fa6 0x2ec71285b9129a 0x39f61858d709ceb))) (q (q (w 0xc961b583770649 0x22f41928b0f0631 0x39f4692882b1cfa 0x111c00589931252) (w 0x228c05d88e90866 0xc964158935127a 0x195c587c6a5129d 0x101c27580f1066a)) (q (w 0xc2c72d8d7d1252 0x92c0ef81e7117a 0x20ac1928599041e 0x1b144e689691cea) (w 0x1f4c3e587c90e1a 0x179c2f289350cc6 0x246c2cd88a3059e 0x16c449e88e90b76)))) (q (q (q (w 0x2ec71285b9129a 0x17a41e686a2864b 0xc941408d258bca 0x16f4192c27f0176) (w 0x17a432a86969c4b 0x17946274e5b8bc6 0x31d42814c4f8bce 0x164712859298eb)) (q (w 0x39d622385e70bca 0x34be2f385e51a5d 0x38962f28e250b2d 0x1794712825b0b21) (w 0x3492712c3250bce 0x313c05d828104fe 0xc947128e750b76 0xa341488568864b))) (q (q (w 0x198c6b989288523 0x349649a8e5b189f 0x10e46928535189d 0x32c448d85a3126a) (w 0x2ec47486a5129e 0x3822627c325128a 0x19bc28c882b020e 0x24a445e893510da)) (q (w 0x2ec4748a791556 0xd32627cc4f129a 0x32c6328830b1656 0xd22692ca510f51) (w 0xc141094d738c76 0x101c5404e258606 0x1de36580769ceb 0x1a8a365c44116f9)))))))) (q (q (q (q (q (q (q (w 0x2df62f285e9075a 0x14144b487c91c65 0x352c5874e7d8872 0x1f244b489591252) (w 0x2ec47485e30cc6 0x39fe627859b126a 0x22f427f8b331ce9 0x2d544948cb109a6)) (q (w 0x2e6449e89350872 0xf342e988a30b8a 0x17a473f894d0d46 0x2ec140827f0bca) (w 0x313c2cd8325128a 0x182c38b87bc989f 0x313c12d86688e2f 0x3a1673f894d0ca2))) (q (q (w 0x96c73f8b2d1299 0x34945ff4e89989e 0x83c19289451982 0x24f4627825304b6) (w 0x192c4a783770c9a 0x24a408380bb11d2 0x22f473f894d0c9e 0x3306744882b1d0a)) (q (w 0x253466085151235 0x253433786691cfe 0x24d4627825b1cfe 0x39d45698a8a84b7) (w 0x166c2e28b99127a 0x83c1928945059e 0x228c73f894d189e 0x169c50c4a8b84b6)))) (q (q (q (w 0x19441858d6495a7 0x144c4948a8b117a 0x8ec00885e70bd2 0x313c13f825b0472) (w 0x8e673f894d064a 0x1c0c5258bff1269 0x24f411c882b1592 0xb3c2cd85c51732)) (q (w 0x39fc4a6820f128a 0x96c1928c4f1146 0x2ec12d82fd1c32 0x178c13f85e504f6) (w 0x178c2f2861e8177 0x25a433c42398176 0x388435b870084b7 0x24a4289882a84f7))) (q (q (w 0x2642192c10d01fe 0x24a449a83eb1cee 0x19ac192850b0aaa 0x178c34b85230176) (w 0xe6c426864b0bd2 0x9961328395117a 0x22f2192c5b90471 0xdac42687e30726)) (q (w 0x2ad41f6852f0ebe 0x188445185571432 0x2ec2f185e50ba6 0x146441582390b36) (w 0x10e45aa8929080e 0x9944a78325128a 0x19ac28a891b126a 0x115c21c893484cb))))) (q (q (q (q (w 0x201c3d180730ec6 0x228c25c84cf1502 0x2e642e98621080e 0x166c05d85e30bca) (w 0x22f419289450472 0x2d5449482650ca2 0x9942e2893c84cb 0x2b3c22942658472)) (q (w 0x174c45143258ace 0x32c445e44578472 0x25841278e75041e 0x114c3b2875f0e1a) (w 0x234c5aa8929080e 0x201c03982db19f2 0x166c49a8439099e 0x2e6422b826511d2))) (q (q (w 0x171449e85b9128a 0x179431084b90472 0xc62132c0bb0bc6 0x79c18c4457938e) (w 0x115e0f384568aaf 0x8540d880230011 0x5340a58b2708ba 0x1d8c635898b0686)) (q (w 0x1f4c3e887390dca 0x1d4469886d0b1e 0x24f448d83ad078a 0x16c42dd86a31146) (w 0x253448185e91862 0x12e430f859b04ca 0x2ec2f185e50c42 0x1c0620384ea8047)))) (q (q (q (w 0x10e40388e3108b5 0x12e42678935100e 0x25142ea891b0e07 0x166c132894d0046) (w 0x178c2f286210c3e 0x17a4579484d8176 0xeb417a49038bca 0x198c3e9873907c2)) (q (w 0x179405d861f0b36 0x228c132894d0bc6 0x251448188d3109a 0x3d46a640238046) (w 0x24f601a8208909b 0x8e415802311d1 0x29424c8c3030631 0x33da545c107080e))) (q (q (w 0x161a567c4070a4a 0xb541284af38426 0x1b5c25e4b9983c6 0x7a4207856a8daf) (w 0x70c2678806989f 0x253435280229963 0x1d341ed4cc184ca 0x198c14c87d306d6)) (q (w 0x133c40382db16fa 0x33044a78265129a 0x32c430f859b1146 0x178c2f286210046) (w 0x2512011c82b0176 0x17542de891b0e06 0x8c30f86210b36 0x253405d85e30bca)))))) (q (q (q (q (q (w 0x1ac2011c82b04ca 0x396a14cc711042a 0xfc58547038a6a 0x10e44a2482b8082) (w 0xb6c039848b08b6 0x1324267891b100e 0x179430f86210972 0x2c52245c0bb0bc6)) (q (w 0x11842bb4807825e 0x17a42a9446788ce 0x195c05d85e30bca 0x23a4132894d161e) (w 0xc2c5958cc68aa7 0x178c32b86970046 0x3c41e687030bd2 0x1f2c4e684e907c2))) (q (q (w 0x148c49484d30cc6 0x17a432b86970e06 0x25342f1828104fe 0x25342a98b0f04ca) (w 0x253213fc8e904ca 0x1882140c2651ac2 0xa0449443e18a9a 0x35922a9c0230a1a)) (q (w 0x45c095832b0646 0xc8e01185e70bd2 0x17946b885710c3d 0x15c601180bb0bc6) (w 0x24a42b88e7315fd 0x2fdc07480230502 0x36440b181411842 0x240c1f685530646)))) (q (q (q (w 0x8c05d827f03a2 0x178c2f283e08283 0xeb44c5427f8176 0xc8e04a8c288503) (w 0x34bc4a284391236 0x13fc219848b1146 0x1f4438689690ec6 0x134c33187d30f92)) (q (w 0x253401187031252 0x133c310448b84ca 0x23a42458b0e8aa7 0x122e132894d117a) (w 0x1f4c39c890110d9 0xc04132894d0cc6 0x22f4474848b11a6 0xa0213fc27f0282))) (q (q (w 0x240c46983eb17d2 0x50445e827f03a2 0x8c132894d0176 0x166c11c4023926a) (w 0x2246c740238046 0x50610e86ca8177 0x8e615982b70b09 0x99610781df04cd)) (q (w 0x1ac213fc5c90419 0x1840a54281821e 0x15c60dc8e008917 0x178e35c84410a05) (w 0x25222f2c3a101c1 0x139a2f3c84908aa 0x343a2f4c40d19a2 0x1e2365c9410cae))))) (q (q (q (q (w 0x1e5429847038386 0x132423a47138e26 0x120e24185308f2b 0x29c2298c96912b1) (w 0xe5459a486d8766 0x94415682229147 0x14ec6414223849a 0x234e02a8bbc917b)) (q (w 0x308c0e68e270335 0x8c2b18393065e 0x240e2e38e4691d3 0xf9a48dc39507d9) (w 0xdd41904929878a 0x9d439f493583ce 0x10d424342758706 0xdcc0f583208707))) (q (q (w 0x1c0e02087028e7f 0x20544068455105d 0x25360118bf8928b 0x317a4a7c4c908e1) (w 0xc1c38a4b0b873a 0x5de0bb8710961f 0x2c5640a8e1f105d 0x235a595c3c50695)) (q (w 0x8c5f84b7d9802 0x33342f5856e97e3 0x6c66b456f8d3a 0x88e37e822297f3) (w 0x246a169c2d30e21 0xdcc190491b83a2 0x171c2384c2183c2 0x32c628b84c918bf)))) (q (q (q (w 0x265a0d5c5b10355 0x8c71f4cc1838e 0x28d60118a34998f 0x334629585250ed5) (w 0x2102169c2d705a5 0x14f47064cd78a7a 0xab403b824c99f3 0x5ac358871105a6)) (q (w 0x26461b8899080ef 0x34961d883b70e21 0x19da23ec47d0905 0x120e27484eb092e) (w 0x238a697c1d107d9 0xd9a6b2c8ed1c1a 0x14f466043678046 0x91601882449ae3))) (q (q (w 0xdf41904d8f8af6 0x183473d4e1983c2 0x19422c4e1f8abe 0x85c2c44e218876) (w 0x38c609e87769c4f 0x15ca71fc63d0ae5 0x387c45c4e478b62 0x157c7234e5b916e)) (q (w 0x2576011895c9c8f 0x25f2141c0230505 0x8c52d497d8046 0x2ace0118ab294b7) (w 0x2b2a1c7c023071d 0x8c5924acb8046 0xe1e0118386964b 0x2a7a5a3c023168d))))))) (q (q (q (q (q (q (w 0x8c5c84a9f8046 0x2e4e0118b929723 0x304250ec0231439 0x8c5394c118046) (w 0x300e0118c0294e7 0x309a59dc0231675 0x8c6224c278046 0x3e011800e988b)) (q (w 0x2eea19cc0230671 0x8c50d4bbb8046 0x4e01180129437 0x33f200ac0230029) (w 0x8c68c4cfd8046 0x345e0118d169a33 0x2f32598c0231661 0x8c6bf4bcd8046))) (q (q (w 0x339e0118ce69aff 0x1d4a246c0230919 0x8c69347538046 0x35d60118d749a4f) (w 0x2a4260cc0231831 0x8c62b4a918046 0x37160118dc498af 0x39125a4c0231691)) (q (w 0x8c4f24e458046 0x2d2e0118b4a93cb 0x31a270ac0231c29 0x8c5464c698046) (w 0x2dd60118b74951b 0x2afa733c0231ccd 0x8c1eb4abf8046 0x8e0118dfc87af)))) (q (q (q (w 0xf9a6fec3070f81 0x19d46fe4e738726 0x77c167824a9bfb 0x39ee0e8880e9cef) (w 0xc2c1e28baf0bbd 0x39fe00787ba975f 0xf9a742c3b30e29 0x543cc4e899822)) (q (w 0x300c1994e8b801e 0x543bb4e8d8616 0x12fc70a800f1d1f 0x54009879a9c2b) (w 0x7344f44e91801e 0x16f46724e938726 0xf9c16f83869d2b 0x3a5e0e683c507d6))) (q (q (w 0xfb474cc39112b9 0x25741f34e9b87d6 0x3a6c16f82e9164a 0x257274ec1d11d37) (w 0xbdc1f583ed072e 0x26ae4d586789d3f 0x3a8604a85d516fd 0x7f42e4865b1b29)) (q (w 0x3a8e1128b249b2b 0x39fa752c5f712b9 0x11b273fc0150026 0x2e9a236c5c903f2) (w 0x9c25d3c5c903f2 0x281a753c42b0112 0x1d5a693c3951a4e 0xfaa3abc00f002a))))) (q (q (q (q (w 0xe641c4895d13ca 0x3aae0e88ea993d2 0xfb41f383bf13c9 0x30444f28c549d5b) (w 0x15a262acead0712 0x195c7464eaf8aba 0xa0c1888e6a9d1b 0x2a401d4e6b951a)) (q (w 0x3ac63068a9e8077 0x3a3a436c86d0e21 0x21e2747c00f0026 0x145c1914eb3838e) (w 0x3ad63088a728647 0x220e4d08ce31105 0x2ece1d08bb314ad 0x338e2e485f30aed))) (q (q (w 0x3a8275bc43b0a05 0x15742b54ea18a2e 0x203408688149d73 0x41c4124ebb9552) (w 0x17546e54ebd916e 0x3b0635288189d7f 0x20ea761c6a51185 0x22145854ec58d4a)) (q (w 0x2b2c51a8d5a910b 0x2b2c5044b0b873a 0x1faa504c3cb146a 0x145c0b24d5b8376) (w 0x22aa764c0951d8f 0x4f450a4ecb8d4a 0xb841768282942b 0x3b3e2ea826b1d9b)))) (q (q (q (w 0x235a768c1b11c01 0x2ae2769c8c31d52 0x3ab276ac65b03fa 0xf6a756c1cd0736) (w 0x2c5440c4ed7859e 0x3b6631d8d7e962b 0xf9416f82e91cd5 0x1c7694e6b878a)) (q (w 0x2a3651a8a8c9da7 0x1a6431282c114e5 0x195c2fc84c11c2e 0x3b3430886209db7) (w 0x1a6424f838d14e6 0x195c33d85f90d2e 0x3b7e0fa8ab89dbb 0x3c00a8013002d))) (q (q (w 0x2cf659e88169dc3 0x11ec02b85c30891 0x2c12771c55108e6 0x4b43db4ee58c26) (w 0x27fa773c80d0236 0x4c7454ee98616 0x35a41168c469d17 0x13242ea86229dd7)) (q (w 0x38c671888d69ddb 0xc62241c0250905 0x1c621b9c37303d6 0xc4c6b4451f8a3e) (w 0x3bc60e88c189ddf 0x3bce1918c450891 0x3bd604a8ec91a7e 0x25f277bc4930979)))))) (q (q (q (q (q (w 0x187a732c53d1cca 0x3be62de860d05da 0xa0a3abc0130ead 0xf946798efb877e) (w 0x33ce61c839505ee 0x35a432285bd1209 0x3bfe1858d689dfb 0x170c6b486451209)) (q (w 0x88615982209e03 0x38f2781c22d0691 0x3b341374f058baa 0x3bee1e18efa9e0f) (w 0x9fe133827f04dd 0x100a0b0c51702c1 0x41435c44038812 0x16dc1364f0981ee))) (q (q (w 0x15742f44f0b845e 0x3c1a2f4c961139a 0x3c046b484650622 0x37a2780c5d5045a) (w 0x13fa6f4c0fb021e 0x194c71f4f07970a 0x38fe6b585c90be6 0x3c36728820d04d1)) (q (w 0x2842787c2a10505 0xa340f94f1186d6 0x3c4e67383e883e7 0x2a42759c1231d65) (w 0x39945464f15839a 0x14bc1c0877e9ccb 0x27145ff477f9826 0x2e0445849c58cf2)))) (q (q (q (w 0x170422385949e2f 0x3c663af84588b2b 0x3c6e42781011059 0x242c14180e506d1) (w 0xcbc4ab863503ea 0x8941158acb1936 0xc2c50489550692 0x194458583329e3b)) (q (w 0x2c2e6b0830b1e3a 0x391278fc5151395 0x100423a4f218796 0x99c14b8a349e47) (w 0x106c2394f258692 0x26ac5534f27897e 0x3cae47e894c9e53 0x203a796ce031171))) (q (q (w 0x2c92797c8310202 0x2b2c76f4ca39946 0x7d40fd8f2a9dbf 0x23f44ff890a9e63) (w 0x328a4ffc127022e 0x3a041374ca38616 0xa0c1768f011e67 0x15f4482866d0596)) (q (w 0xc44322834f0b82 0xc2c4ff466d869a 0x2ff406f834e93ff 0x398c134826d057a) (w 0x7f441e823f0b9e 0x17043344f01844a 0x3cde22484749e6b 0x247476a8f0114e5))))) (q (q (q (q (w 0x164a780c951127e 0x1bec2754f398c1e 0x9b408d8bfc9e77 0x3cf64ab823f065e) (w 0x99c3b0805b08b1 0x19e40ef820f0f1a 0x251c21c87c5138a 0x18441708ab30b7a)) (q (w 0x101c2b18d6109a6 0x18441708ab29e7f 0x261a7a1c5d51e83 0x23c24c3c1b909a6) (w 0x3d1e2ac8f458a76 0x2b927a4c1cb099e 0x10043ca4ae589a6 0x3d2e13b8f428f2b))) (q (q (w 0x2bda7a6caf71699 0x3c6c4168b4d037e 0x156257bc84f09a6 0x9944e24f4f899e) (w 0x134c44489470f8a 0x111c733426585c2 0x98c3e289470c1e 0xc3c08b833503be)) (q (w 0x99404480811216 0x3d4648e8a73071a 0x17547768c9f04dd 0x29cc7a882e1012a) (w 0x3ca62698f289ea3 0x15d425382e11d4d 0xcbc5ea8d951596 0x7f432d8eb30246)))) (q (q (q (w 0x2f5c48e4d958b92 0x25d41a281c30872 0xed44374ea780b6 0x2afc4a38ea71ea7) (w 0xb841388269041e 0x8fc565838b073a 0x9a4025890a9d4f 0x255c766811b04e2)) (q (w 0x20b475388c7065e 0x3d560fe85c91b2a 0x251c21c83231239 0x9b4785850300b2) (w 0x242c3bd808112d2 0x365448781271792 0x7f426984e30b92 0x15d25e4cb670d02))) (q (q (w 0xa0a6cac5f30b92 0x2b841414f0b8c02 0xc8c2ea8a1295c3 0x3b742184a13812a) (w 0x2f4c5704f579d42 0x9c415d8a73118e 0x2542e788c784da 0x146423f4ae183fa)) (q (w 0x22404087769eb3 0x48c565832e9eb7 0x2e745158bb49ebb 0x15ac638879c9457) (w 0x2e76203855d0872 0x2ac2463c1fd118d 0x10e468484530c0e 0x2ed678484869563))))))))) (q (q (q (q (q (q (q (q (w 0x5240a587030a05 0x1e42381c6e3150a 0x6fc5724c7188be 0xdc5d84f5f8202) (w 0xd1201bc5790aea 0xa0a5d8c441043a 0xccc197830d03ea 0x31aa7b1cacb1ec3)) (q (w 0x1c0e35c87030e6e 0xa542ca800b0419 0x30b45c28678841b 0x9ba5c2c8b11172) (w 0x83631b826d041a 0x139a7b2c53b0029 0x7437d4b9b9736 0x1c0c2078a2d09d6))) (q (q (w 0x334424386cd1e12 0x134c5d8855d0a56 0x1a742fc88f08d9b 0x20244c3886e8e07) (w 0x138c48e851d1e92 0x261e6b0882d15ee 0x159c08285ef14e1 0x1ce44e6896109d6)) (q (w 0x10fc28187910f12 0x14942698bb10d9a 0xfc70346cd8aba 0x1ce40a5834318d6) (w 0x32bc3c886dd0386 0x532538c9591c86 0x17ec40d4cfb99f6 0x213c0918f1c9ecf)))) (q (q (q (w 0x27fc7464f1d8a5e 0x3a366b08f1d12a2 0x24741918a130891 0x24fc62889471e52) (w 0x27fc798883d17aa 0x23544168e8d1ac2 0x24724ffce0b1ac2 0x101c02483c91d9e)) (q (w 0x15746e6834d0692 0x24fc628832d128e 0x3c418586370cb6 0x3b7c51a4a138456) (w 0x284c6e6c3490796 0x46c096890b0456 0x14bc345884f1616 0x284e1858d6109a6))) (q (q (w 0x4b479e822b1215 0x2c2c196832b0236 0x3c6c5af432b9ac2 0x24742ea832b065b) (w 0x314449f89471e52 0x35840a186370cb6 0x242c1158dcc8657 0xc2c585811b025a)) (q (w 0x284c195832d1ac2 0x1c0a195cd610286 0x96c36e4a138742 0x16f40a389471617) (w 0x3736133826900b6 0x98c4a3855b1e71 0x101c13286ff145a 0x37340ef81fd127e))))) (q (q (q (q (w 0xe345398ecd044a 0x2fc2131cd6109a6 0x317434d813701be 0x1b7a09bc30b1936) (w 0x251c0a3855d11ea 0x183c0ef805b0bd6 0x3bb4134826f1b96 0x98c780891d0baa)) (q (w 0xe345398ecd044a 0x213c78d81bf026e 0x50c27189bf1426 0x51e6b08951133e) (w 0xe5461c8ead026d 0x4dc0a388ea826f 0x25444cf814309c6 0x14e447841379ac2))) (q (q (w 0xcac4a88137028f 0x27fc7058d6111aa 0x322c3458d2a826f 0x98e269855d1e52) (w 0x16f42354265880e 0x247413289470c1a 0x139a195c6371ac2 0x1004219852f1716)) (q (w 0x3acc7508323109e 0x1394538446b89a6 0xcec00186cd081e 0xca475346cd876a) (w 0x15a42f7886c8653 0x390c3c8879d0e72 0x3d0c141835312b2 0x1ac419781df03ea)))) (q (q (q (w 0x31dc07880f7020a 0x134c2ae8bb10d9a 0x112c49f8003047e 0xed441681b90676) (w 0x3584235868110de 0xd8c29d87b486a7 0x2a7c30e8caf1d9a 0x251c3068eed0d46)) (q (w 0x21bc0dc832906a6 0x1324235882d15ee 0x196c49f832b0baa 0x358434084d30c6a) (w 0x3d7413b8f3e8653 0x213c2978f288657 0x251c5ce81df0656 0x1a042e485bd127e))) (q (q (w 0x7d47a043539ac2 0x24fc091832b1ec6 0x17ac5cd432b9ac2 0x292c203855d1562) (w 0x2a9c3c087610ef6 0x8a41e646cd89a6 0x1a8c594830d188e 0x35421e6c60d137a)) (q (w 0x8bc30e8ce50972 0x45c313890b0bd6 0x18341e680f1024e 0x1d843f086cd128e) (w 0xdec55387811472 0x101c195884f0a5e 0xcec6b084d3127e 0xd4c5e483cf0d02)))))) (q (q (q (q (q (w 0x247409b8329079e 0x1e52195c9871ac2 0x2bb45728bfd0866 0x3d8c078811b025a) (w 0x3d5443781b91e96 0x1754235882d15ee 0x134c27183290656 0x35843408137047e)) (q (w 0x14bc74e832c8653 0x296a195ce93109e 0xcb675081d10992 0x3584194832b11d5) (w 0xcae1cf8f508653 0x3654044808107fd 0x7f45b385c9118e 0xed40da818086a7))) (q (q (w 0xd4c1cfc93f10de 0xf3633d85e5109e 0x11ae6b08951133e 0xe842f2ca2311e1) (w 0x101c7af884f0c4f 0x14e46b547959ac2 0x3654016842b0c7a 0x7f42e488c719c6)) (q (w 0x11ac4168795127e 0x25444cf84e3123a 0x13c4515446b9ac2 0x100449f832b0e06) (w 0x35842698ea106a6 0x189e31389508657 0x213c381c1bf1b7d 0x11ac1958627105a)))) (q (q (q (w 0xcae6b08951133e 0x23aa235cbf71b11 0xca44a8832b1a4e 0x2f6209bcd61026e) (w 0x15da194c61105c2 0x1dea195c5f50832 0x1a2c2b346278a62 0x4de70581368f2b)) (q (w 0x22e23dace0f1275 0x383c45b8e0304ca 0x358445f8f1f1162 0xe5c3088ab284cb) (w 0x9944604397870e 0x157c3384265826e 0x35843d988be8fc3 0xa0c55f8f3890db))) (q (q (w 0x4dc4368264918f 0x99629c8e7e826f 0x1f143c489cd18f9 0x157420384d30cf2) (w 0x3cca47ac13710db 0x35a477e83111d9a 0x312446a4987845a 0x5a447e80f110de)) (q (w 0x2540e38a6702ce 0x19b24ffc91d1346 0x15da336cd8b045a 0x173e2e781ff0842) (w 0x259c509c5310e49 0x165611685949457 0x83c1168bff128d 0x2ac666e832094e3))))) (q (q (q (q (w 0x8f255fcb7907f5 0xed47274ae58576 0x2ca62008d1c95ef 0x1dba522c5b71489) (w 0x242a5c5c52b0a4a 0x1a1c2b34b9b8626 0x101c4368f29173b 0x19e43c489610aba)) (q (w 0x2a845f5486d89a6 0x8941a382ed0b12 0x7fc1368271041e 0x1eb4436893f0b92) (w 0x251c21c86790f1a 0x4dc6b084d3188a 0x16266b088fd0112 0x25442c48ef31239))) (q (q (w 0x20b447e8089027a 0x1bfc49f45899ac2 0x36dc13385c903be 0x3c408a890b0456) (w 0x213c0e380bb02be 0x134c622894713ba 0x4566b08a8d05da 0x358420387a714e1)) (q (w 0x1894261842a8f4f 0x1e9c49f85f7174e 0xd344a3825d0872 0x20448583131ad2) (w 0xbb408a805b0112 0x112c6b08a8d09c6 0x4566b08951026e 0x45448e89ff1de9)))) (q (q (q (w 0xddc18a84e30b12 0x23ac416813712a2 0x2bdc43741159ac2 0x235447581370b13) (w 0x296c75047a79ac2 0x4543d349ff8992 0x1e9e6b0886e822b 0x287c4b489890635)) (q (w 0x524538c6df0dba 0xddc43781b91763 0x25446b08137020e 0x4566b088eb022a) (w 0x14bc77c8b8d128d 0x257442782a5021a 0x7441f683eb1d3e 0x2f2617b8d61105a))) (q (q (w 0x247441689a50659 0x4dc6b08bc9065b 0x2f2608a8d6112a2 0xeb446a81b112f1) (w 0x3a7c1f58007109e 0x6c457c4beb85ee 0x213c5fec52f17e3 0x14bc0388afa9873)) (q (w 0x7340e9884f1012 0x134c4378beb035e 0x259a5f5c1071ac2 0x2fac09b4c4786d6) (w 0xe1c35083e897d7 0x41c2698c390c22 0x3d344274c7d85ee 0x21bc63e81af039a))))))) (q (q (q (q (q (q (w 0xbdc08384d31dda 0x3476260862498fb 0x25445f58c7d1239 0x4dc5e481151ac2) (w 0x23d44b08b9c822b 0x101c366855d1916 0x380c412881f104e 0x134c702864d1e3e)) (q (w 0x1b3608a8f590ba6 0x21a447ac1b90291 0x41c545886d0dbe 0x34dc33c4b9d86ee) (w 0x2e7443387b50372 0x21823dac10709a6 0x4dc08387b51c12 0x237443688e48f6b))) (q (q (w 0x3c7c70187b511c6 0x45409b8e050c9a 0x41c5d846cd8d9a 0x10cc23a47b586ee) (w 0x3c7c60f4b9d80b6 0x24025e4ce050c9a 0x2f242754beb8602 0x6e40a486df139a)) (q (w 0x23b4417810710e2 0x4dc2698f590d9a 0x2a1c48046cd822a 0x2f2c10649939326) (w 0x3cd431b822d0b2a 0x2edc281420d8b82 0x832543c9690682 0xed44bc420d9c1e)))) (q (q (q (w 0xf2450e49798372 0x31f67ac88269793 0x2aca695c1cd1d3d 0x380c63e4d378596) (w 0x11fc08a486d90da 0x4dc6b0886d134a 0xe1c1f6486d822a 0x9dc69b4c7d838a)) (q (w 0x34de0e68b7507d6 0x101c6a8c62709d5 0x21b40838d8989a6 0x189c609486d826e) (w 0x134c69b88410c4f 0x1b3478f85d305ee 0x21b409b8563022a 0x34ac313884690db))) (q (q (w 0x1b3409b8e0f09a6 0x15b2313c86d022a 0x3b4c1b5810d0602 0x34ac60f89e910a2) (w 0xf3c2698e0f03a2 0x19e44a4486d9a22 0x3c7c48f84d3041a 0xacc14683bc9a23)) (q (w 0x259c5608de70682 0x344446b83011316 0x1ce437286c512d2 0x214427587850ef6) (w 0x134c78f8d2b183e 0x20bc08383cf062a 0x4543668e0f10da 0x386a08ac1370c4e))))) (q (q (q (q (w 0x35a21dec441087e 0x26da05dc0bb1736 0xc7a313c4330802 0x23aa366ca2d0c5e) (w 0x289c366486d9d56 0x110457746cd89d6 0x185c2cb49b7843a 0x2d2c47e8d5d1ca2)) (q (w 0x23f205dc0bb0b7a 0x14f4732813b016a 0x2bdc46a4617838e 0x213c43788f10c2e) (w 0x45409b80f1021a 0x2e5230bcd61105a 0x3542513c91d134a 0x34fc2244b9589a6))) (q (q (w 0x11ec2398ec90b86 0x71c5ca84011dc6 0x26945138095097e 0x138c4788d89123a) (w 0x185c08a8137062a 0x4544368d61105a 0x23c225fcd61105a 0x2a3429e897d0c06)) (q (w 0x185e2fd82828c07 0x3a124bec4331d29 0x18f46ca4b95875e 0x14f45cdc6531ad6) (w 0x34466b0810d109e 0x34445af85231735 0x20b446a88fd03fe 0x148c5af4d119ac2)))) (q (q (q (w 0x213c34b810d1a6f 0x19ec54686030c02 0x358446a86531a22 0x2e6c0fc80228c07) (w 0x8e32985f30d2e 0x213c08682011c55 0x180a688c5230a7a 0x12fc49f81370b12)) (q (w 0x60a25fcd61022a 0x12fc4364183830a 0x12fe6b0882d022a 0x41c301ce0910dd) (w 0x21b66b08137097e 0x31a26a8cf390505 0x2e6c4838e3f0986 0x294424183209ad3))) (q (q (w 0x259a241ca1f139a 0x118c1e887910d8a 0xc040838caf12b2 0x36260d78cae87a3) (w 0x41c08a8d8b98aa 0x21b44758137097e 0xeb454c4db79ac2 0xd5414682749b7f)) (q (w 0x259c56082b3030a 0x1e4439c86c50682 0x32bc4ac8b5f08c6 0x1a046db88d50602) (w 0x4dc25f8107022a 0x39aa08acd6110da 0x1b740a441858cf6 0xa3629c8e8a84eb)))))) (q (q (q (q (q (w 0x320a159c1df0af1 0x1b1462343558a8a 0x140429187910d36 0x12fe08384d316be) (w 0x113228dc51b13c1 0xaf450d4c479496 0x148c6dbc3ed07ce 0x192c18d84e906d6)) (q (w 0x79c2038a289b9b 0x39964b485009c37 0x209a070c39b01c1 0x39ae3258d6716ae) (w 0x1bfa742c5eb0fb9 0x16cc46746ff83ce 0x171449d4e8d91a2 0x172c4674e9d8b72))) (q (q (w 0x18bc2c145cb9192 0x1b144e687ad1b9a 0x37363c887890f1a 0x1e943ce870d188d) (w 0xc042ae81e70ad2 0x3a7e2f0881e988f 0x3aea753cbf312b9 0x19ec18a864b01c2)) (q (w 0x153c6e684fe9d5b 0x2fcc4ae86a30c0e 0x39ac21c86ff104a 0x19ec7568e9f0cd6) (w 0x1ecc32584d31026 0x373630c8cfc8dff 0x1b3620381e70d99 0x276237fcd670dfd)))) (q (q (q (w 0x1e041b58ba91d0a 0x238c54a8b6d0d9a 0x1bfc3e14e6b91ba 0xce42aa8b348dff) (w 0x359c58a47c3872a 0x389a37fc6ff0d02 0x19ec35186070e86 0x1dcc45547438872)) (q (w 0x2c5606f834c8ee7 0x386c713c62f1459 0x1b94121814a9c37 0x284c3fe87911582) (w 0x41c269830112b2 0x3a7e63889589d0b 0x2d822dfc5bf0a1d 0x101c70d4b6198ae))) (q (q (w 0x31c433c4e1b83ce 0x100e1f8840298e3 0x177a756c1b1195d 0x2252759c349155a) (w 0x3a1437f4ec99c32 0x145470d88c89d0b 0x153c60c4ed3919e 0x134c3358ed31dbf)) (q (w 0x31c2769c1070c96 0x172c7468ee380ea 0x158c33586691dbe 0x134c0838e851da6) (w 0x3822e5c6ff0c96 0x2aa475640e18c96 0x19ec42b80e1106e 0x172e2e586ff179a))))) (q (q (q (q (w 0xc6c44782ff0f15 0x269c1b58c1112ce 0x192c26984e90a46 0x52436f89cd143e) (w 0x38441a81010362 0x1f0a070c67b10aa 0x26cc3358555168e 0x192c2e580e1111a)) (q (w 0x331a070c6ff0f66 0xe3c1d185cb8c22 0x3a163628320968f 0x21de19088770f8d) (w 0x15744ac8b330ad1 0x1acc2df85eb11ca 0x134c2b181e71cd6 0x1bfc08388910c96))) (q (q (w 0x16fe070867b0f66 0x2374599c0751d3d 0x192c2df88e316de 0x1ecc37f81071122) (w 0x386070877301c2 0x386070859b1525 0x2734560856509d5 0x25643c887890d8a)) (q (w 0x23222dfc10709a6 0x1c9c0a546ff8a2a 0x2dbe509831c8ee7 0x806087820109b9) (w 0x27644d384ab11e1 0x2c143098c1109bb 0x2fce3298bf312ba 0x387421583991319)))) (q (q (q (w 0x16c42b985750072 0x38762af86530be6 0x2dbc0868d71109d 0x3bc446a4b6f8602) (w 0x20b448e8b6f1cd7 0x339a5b7c1e71ac2 0x14f41f3819f06c6 0x434427839b14c6)) (q (w 0x22fc5b78e1b01e2 0x134c2b181d10672 0x358408a88a5105a 0x2fcc49f419f81c2) (w 0x3846b08947033e 0x103c7138200833f 0x32ec30f4201821e 0x298e6ba860d196e))) (q (q (w 0x251c0cf8b6f8b36 0x81c2bc4e8d81c2 0x26342154ed38842 0x15cc779c2071dbf) (w 0x24fc2af85f30aea 0x3bd6225859b0b5a 0x67c2cd8a63104d 0x15cc20c8c689dfb)) (q (w 0x183c6084c698aea 0x2b363298acc9e03 0x31a278ec9e504dd 0x17cc3298bc50c7a) (w 0x30446738a0a98d3 0x2f3c2f98bc50712 0x227a505c67b0b36 0x3bf45b78a0b1d56)))))))) (q (q (q (q (q (q (q (w 0x227a0cfce8d033e 0x3a365b78a0b9416 0x15d42b983951de5 0x194c2af85f31c3a) (w 0x38762cd8c81113a 0x17cc0ff8edf0ae5 0x3b7e329855f1b2a 0x35842cd8a631285)) (q (w 0x67e0cf80e11296 0x1c243d68c4f0899 0x1574399873512c2 0xd04627c30103ce) (w 0x3aca779c301042e 0x22fa76cc3c51db2 0x23547798efd979a 0x15fc634893f1db2))) (q (q (w 0x252c08a88a5123a 0x3bcc76c88d49e63 0x252c08a88a50afe 0x247479885c7127e) (w 0x31a449f4ef39dfa 0x22fa77ec59b0b42 0xcb44524f319a4e 0x24740cf8ef31dfa)) (q (w 0x31a4412432d81c2 0x31a444e4ef3903e 0xbdc6974f33912e 0x35842cd8ef31e66) (w 0xcb46b085a50b3a 0xc043fe432d833e 0x39ac3fec4d3042e 0x252c0cf8115114a)))) (q (q (q (w 0xcb41ca88bf105a 0x339c5064e6b81c2 0x3bce2cd85a1127e 0x39ac7798eab1149) (w 0x30444168389033e 0x2832735c0e1065a 0x204c4128c1113ca 0x283444e4ef38712)) (q (w 0x6240518bda9e6b 0x339c7558f3497b7 0x35842ce85a50b36 0xcb477983891822) (w 0x35842ce85a50b36 0x322a196c19f1cd6 0x169c2698e7512c2 0xf9c753893e9cd7))) (q (q (w 0x2292735c1d11cd6 0x67c0e88e6b13d2 0x27a6070882d065a 0x101c59a85231431) (w 0x39ae2d3823f0ac6 0x39ac1fbc3f7127d 0x167c1a9893e9cd7 0x22fc73588a5026e)) (q (w 0xcb40cf89e913fa 0xd4e070882d1296 0x1cc1278a650635 0xb3c17182170602) (w 0x3a9c60c83eb11aa 0x134c2d386cd127e 0xb8e45f81d1021a 0xfac49f82cb149d))))) (q (q (q (q (w 0x4544f2859b0b3e 0x213c0e882e3114a 0xe241cd83951822 0xcb40cf835306d6) (w 0xb8e070882d1296 0xcb417185a31ac1 0x31bc3e3419f833e 0x287c4e6896109d2)) (q (w 0xcb62dd8a6285c7 0xd4e0708947123a 0x30441cc895d1dc9 0x1f1e329893e8d9b) (w 0x1e2429182e3134e 0x41c269895916be 0x38477e819f117e 0x27f62e38c6893d3))) (q (q (w 0x2d7c0a184551e35 0x3844f489b30a46 0x16fc3e349e9833e 0x12fe4a58115097e) (w 0x19ec0c288d51e62 0x67c0a189e9114a 0xd4c070891d01c2 0x1f1e264890286a7)) (q (w 0x67c5548ead10dd 0xd4c1ca839b109e 0x27f4467435381c2 0x8fc74649039192) (w 0x2624f4cd610b4a 0x31a67288a4f8092 0x1da2637c1af07d1 0x39ae00a800f0026)))) (q (q (q (w 0x3ccc5b7859d1415 0x298c45c4a0b8b36 0x232419688d096df 0x41c2df8d8b1d5b) (w 0x35842cd859d16de 0x118c0d787409b17 0x22dc75e8301195e 0x19ec0c28bc51206)) (q (w 0x349c17b81431b16 0x259a231cd611416 0x118a0f9cac103e6 0x1bdc0f9446393d2) (w 0x67c23183529207 0x282e74287d288c7 0x233c6c5c2251e19 0x3b9651588b69d7b))) (q (q (w 0x2dba779c7270641 0x3ab25b7c59d0b36 0x27946c58b6f1456 0x166c2b1859d1d1a) (w 0xca44584b6f9ac2 0x2dbc7728a2b111a 0xe641c483951822 0x172c4474e8d86d6)) (q (w 0x27945068ebc8b97 0x30445b78e8d0b96 0xdac4f48d610b36 0x118c1ca83890732) (w 0x386a1a9c19f06a6 0x113c4dc43898b5a 0x113e6b08e9f08a2 0xbdc76f8f010c3d)))))) (q (q (q (q (q (w 0x1a0462088b9133a 0x148c2b744518b36 0x101c4e68961154e 0x15be3c4895888c7) (w 0x101c79d80f108c6 0x251a231c07509a6 0x172e32b85a71dea 0xf942a4c54919cd)) (q (w 0x330c1ca82031df6 0x2fcc6388946933b 0x134c03a8389127e 0x23524dcc8bf020e) (w 0xf141eb44bf897e 0x229425f8185830a 0x19ec0a188bf1372 0x2fcc4b88946897f))) (q (q (w 0xe542e58463127e 0x2dea231c4e3097e 0x32ac6008c19032a 0x6564d983950cae) (w 0x23542318d271149 0x38427184bf032a 0x6561a9819f0286 0x168c2288107089d)) (q (w 0x35842d485af1c3a 0x138c1a9844b032a 0x16a470e8d27033e 0x112c0ca8d610b5e) (w 0x320a0cac4e306a6 0x35642b9829d131a 0x194c2f9855f0aea 0x16ac2d288e311ca)))) (q (q (q (w 0xc820cfc59b047e 0x1e243628a510aca 0x2d2c48343538f22 0x7fc215849d094a) (w 0x194c2af8d950ae6 0x168c47188e50be6 0x22442cd844b0b52 0x3114461444f833e)) (q (w 0x22ac65b83ad1c9e 0x67c4488819012a 0x23ac6b0844f11ba 0x11460ca84e301c2) (w 0x1f5c546829d1bd9 0x1e143628ddd1186 0xd5441d810d09d2 0x2f1429185cf06d6))) (q (q (w 0x16744718d650be6 0x206404a845111ca 0x22ac2cd868109a6 0x19ec46e819f1122) (w 0x3844758d61089e 0x3be2227c19509c6 0x230c66384518bf6 0x1674472860d0b7e)) (q (w 0x35840cf88911156 0x113c0ca80e111d6 0x1b946f3885a833f 0xd54274883b0f0a) (w 0x41c0cf8d650a46 0x22ac34084d3089e 0x13c44af419f832a 0x29542cb861b1436))))) (q (q (q (q (w 0x45c3b88445045e 0x2544448f61024e 0xd5644886571032 0x40441d8a231905) (w 0x13042fc8624889f 0x118e33e8ecd1906 0xd5434d844f1a6d 0x166c44884630cae)) (q (w 0xb8477643559ac2 0x2394306835514e6 0x16a42ce889111ba 0x23ac6b085630b56) (w 0xd560cf80e1032a 0x157c2b984191905 0x16bc2d288dd11ca 0x113e2f986570b36))) (q (q (w 0x189464f84691d9d 0x168c17088dd0c3e 0x2f144728a73071a 0x338c2ba863d0abe) (w 0x17cc227889103fa 0x35842cd835511c6 0x195c070819511d6 0x385c47840e1833e)) (q (w 0x67e33481958c1a 0x67e0cf86691239 0xd562dc85bb1239 0xa5c30f419f833e) (w 0x2472231c5fb089f 0xd540cf864b032a 0x80462388c8832b 0x17ec30a8523198e)))) (q (q (q (w 0x19ec40d869b0bd6 0x174448a891703ce 0x134c549864b0b36 0x1784458419f832a) (w 0x39a0cfc19f0403 0x16847574355989e 0x12fe28a891688d3 0x1cac2f58ba908d1)) (q (w 0x343c0f383210d66 0x269433d8107097e 0x654269866b0c96 0x67e0cf836b0c96) (w 0x80225fc3ad13bd 0xb8c2b7419f833e 0x331a100c5a109a6 0x3b5c31044f18c2a))) (q (q (w 0x23d417186de8acb 0xb8e07084d3020e 0x35c4427810d0401 0x24742d082e3105a) (w 0x284c190420190de 0xdac5a3884f021a 0x251c45f81e70402 0x8060cf893f032a)) (q (w 0x313c171c90110dd 0x168410088d50602 0x67c45f893f128e 0x18920cac0e1032a) (w 0x36c40ca419f852a 0x35640cf85748403 0x194c34c863d1a16 0x38320cfc5c70be6))))))) (q (q (q (q (w 0xa542ba45bf828e 0xd6c2ef45cb9ab2 0x2f1429e8297074a 0x18f4322855f1ad6) (w 0x132430e82c10b96 0x171c2f986530f8e 0x80407083cf123a 0x151447842c1832a)) (q (w 0xe8c6ac863d1ad6 0x171c2f98653033e 0xdd4624886e833f 0x23540cf884f021a) (w 0x24740ca80e10582 0x225a0cac201117e 0x6560ca88a50bc2 0x2bca0cfc5fb09e1))) (q (q (w 0x80631783050606 0x19a4160c19f1035 0x79c58e43a38c96 0x10cc19244f18b5a) (w 0x187c67284b90bd6 0xa0c15e82c30c46 0x32dc2ad846306b6 0xc962dc86710c1a)) (q (w 0x3aea231cd67104d 0x1cc77b4545968e 0x286422c845308fa 0x2a4c2dc84630872) (w 0x388400087790f2e 0x41c086875f02d6 0x16b470d84070fc6 0x343c1b5868109a6)))) (q (q (q (w 0x13c21d1c64b0746 0x206c34d85eb0a46 0x11f6269864b0cf6 0x43f486810d4d) (w 0xdac3f1875f1c42 0xe8c001840708fa 0x134c0ca85ad1c36 0x43258d0e8003)) (q (w 0x2e1419289a68003 0x1d4325844b04ca 0x2adc2698d67102a 0x445b85ad0896) (w 0x63258b45032a 0x1e1437288f510a9 0x101c08384eb01c2 0x22346b3881309a6))) (q (q (w 0xc946d8889c864b 0x1792000c1950002 0xe24086884f168e 0x1ccc171432589a6) (w 0x101c2d6836b0fc6 0xb8a1d1c30101c2 0x17ac3ee87a50e72 0x235418083a30d3a)) (q (w 0x14f420385ad064a 0x3841c4810d109e 0xc961fb82e389a6 0x22941718cf9127d) (w 0xe260ca8001117e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76473745379914302614069333),(1,1491011),(2,120960574890144),(3,106115154387104),(4,207993875794555023565875363844),(7,1671301),(9,1671303),(10,1671315),(11,702641815212294172),(16,51177306242105847302383458256748167174),(17,9335083946570262323350),(19,130868728892618215167950853),(25,4624934147632914851794182187778205),(27,604184865318429938479321612437),(29,59243416400319521383055493),(34,15680047735518695325703),(59,27038962371686654977368224277283319955580394717188),(90,66498483964537087500370053),(93,23112760247156985053131600141008477989127561724024),(97,5801031609882269859949141830017028),(110,15384953880132746117139),(112,139094060081216),(115,11437445230550093045801),(117,108504818881517118028062745),(118,15680200877151237996552),(133,2048751176628746425861783922286597),(137,13208337187768912715823),(138,9150346227178059522133),(155,6235476935654773530676),(160,108211478896886720403791879),(163,139104865722488),(176,7416311777694326096007),(181,548888),(184,703177750965524787600768081940),(186,36875853429412795251048468),(187,262474118076966323544475885574),(189,1139516820744904864),(192,250090185208498723104602972189),(193,10551956479016163336221),(194,1139516820879122584),(197,3210116313278843166745),(199,2398324455051618369561),(200,1044962121103188137),(202,76471199675162544673824840),(203,127005875388591),(207,139104127623351),(213,15504023750),(214,1855533629716447300),(235,9261364524271848161428),(236,990910679572062229),(237,20737630312),(238,4464580473187864035364),(248,10773132750418941878276),(249,6247705145133938837241673724141572),(256,487301963811353665401371977905545115148292),(258,8707908163811694452869),(262,9187518990184724463785),(265,2150190453584585897409895756611588),(271,262460819745340580137078677510),(272,10847144917140509089798),(273,7951437456570546440298380358909958),(284,13208337187768711503919),(290,98967322140813),(299,13135149190774271000612),(301,1860043276791988297),(304,1261054628464893960),(305,309516445693139239664316129348),(306,139103053447220),(313,7969952817076222886035),(314,226501543010324),(317,487301631484059930168359232224634370834436),(319,54408155911284314405404804),(320,119989023840511190087385094),(321,12483674284),(326,139103053463606),(327,1031441426146336915),(328,13134550210374361653293),(329,130870204740245898366582796),(332,17613609726801645310645872814238875652),(343,11437229051170506792998),(344,10330559509787811454981),(345,9003056068993060732965),(348,126941269622481847775969294),(352,1139547610560299191),(360,14905446628855839596585),(361,14610298719827592028177),(369,5132063684254859388476670836383785),(375,13208364209366676987945),(378,1396172513494884393),(401,110514207531161),(402,5132063704807299298200167769350185),(404,125907571695785),(405,1044961021390299300),(406,139103724708033),(407,103366241058964),(412,9335079428127093751968),(414,972865490711109768),(418,257522661221316976362241056806),(425,103669263303120226372460564),(426,257522661737839316826474324009),(427,574473094970082798742581878982),(428,124826092160020613624643610),(435,106114684649632),(441,11363649248705133297709),(449,1010191111911895880212456988738),(451,106115557081245),(452,76471199675182887853547605),(455,139100905914525),(459,76170886951898669836009629),(463,5030602118634513103298077886177309),(467,1135012671898681519),(478,2150190460839210870385628521054212),(486,2821381868267234804408198223682669909459345463),(488,3210116310531607797785),(491,139101174481085),(496,130857723175088),(503,80273342496835),(508,108311694327940),(509,109411205955716),(510,116008275722372),(511,124804368744580),(513,262470492295739760873408970758),(520,11953868503918762827780),(521,11953940561512800755716),(522,11953940565911115702276),(532,1026937276964864197),(533,954875284611965060),(534,1067478469435760772),(535,1026937276696404100),(536,1026937276964839556),(545,15053002578593220976646),(547,13423403142),(548,15436669062),(550,59488956659663841706005026728650768388),(551,1071986469257060525),(552,139103724478633),(554,16980025501),(555,11474329710398611537961),(559,238045945298952),(561,1139547610358267928),(563,8707894637619850805385),(564,13134568225872583925796),(565,972885833622429829),(566,1099004218327802025),(575,16711876777),(576,129757943226576),(577,567607605098280528745254924711213544914950),(578,139102516682909),(579,15053020595190753755202),(580,112709740839044),(581,1261030437329993735),(582,9335174022960856342696),(586,15385052987366054699085),(596,7969952822025367494789),(607,472912742265432008751646507028),(622,1139547061542682744),(624,14228807826),(634,990910679573102740),(638,9335115471769868869780),(647,136905574121673),(649,16711852185),(653,16711753881),(655,15385025961370646626354),(656,15385134047211947704346),(664,27716673621),(672,7969952819276588228755),(673,9002984002601856114836),(674,76471531784142855567220757),(676,1139536612759666865),(681,130857722839185),(683,11363649245956354228265),(688,15436906723),(690,792353564936710433623025090592),(694,25692699239116721896177684),(695,27918000213),(696,4464580475935166504980),(699,1062977070777794724),(702,1071984270166614182),(708,74957828426544600312111157),(709,9224421502574499651762),(710,1121527164670107874),(711,206716307021865),(714,75264155684696199169122438),(735,139104865788024),(741,604186074354943536044875063464),(749,1603340298196131876),(751,8486358058452854882472),(752,16980582601),(753,1012738319093439253098075930628),(755,1035927428419862556),(756,126034354081518715711144013),(760,62871706577752443885592712),(769,74957828426544600311865364),(770,1135037413527748780),(773,201218077605934),(779,139104127238318),(787,7342691398297454264340),(793,257522056942897136030431387656),(815,7563957791726800871560),(822,1121523313090568342),(824,16711999714),(825,89464348038143194538647559),(827,247610980104290664207699984388),(828,1540287703248683081),(846,139104060407996),(847,11363577188362718978073),(853,1751936540138848260),(854,1121531005711491109),(855,1769950938648330244),(856,1787965337157812228),(857,5132068673496697549942326563209236),(858,15237379929192672763923),(859,1823994134176776196),(860,1842008532686258180),(861,7748447747163028619411),(862,1878051627853299732),(863,3837386685926659776550),(864,3514653),(865,1751958533056086060),(866,3547445),(867,227052842532902),(868,126034501461787381667758092),(869,125356473286756),(870,139103724642493),(871,3350793),(873,3350797),(874,128452353101016640017170444),(875,32039854998555396720312336),(877,6752269527285920596103),(881,3514649),(882,3547417),(884,3416349),(885,31133566403654604560826376),(886,139104663568468),(887,3547421),(888,131403921899695),(889,3514655),(890,3547423),(893,187468410421256),(895,1121515616441270326),(896,12544240880419607224340),(897,391859901187727385),(899,10957658747848140128288),(900,3481897),(901,4464575992130506776617),(902,3547433),(903,14499618272979467206722),(904,1783483730447679532),(905,307041169708493860410606764060),(906,1819512527466643500),(907,4095654608808867905580),(908,1878068121400131634),(909,3187055),(910,3252549),(911,104466155495590),(915,2531609),(916,3121461),(919,12581062294478367522841),(920,89464348038150891925479432),(924,3547447),(925,4624934140076242909375426030968980),(926,235851083300934),(927,11363649248705133256724),(928,869298093987987519),(929,5131920078374672792880911409930281),(932,8560320698775009566884),(934,3547457),(935,11363464595622852796441),(937,12953493664),(938,80273342496875),(939,13691584552),(941,12544348966810663755801),(944,3481929),(945,3514697),(947,1026900988382969956),(948,900800198816596040),(949,14610298737421724516418),(950,954843394345042004),(951,262470492037476332793191841836),(952,864771401797632064),(953,169876224376840),(955,1134987379439861884),(958,2941269),(959,37783433354946641343717405),(961,309515538334606165947242061853),(963,139104597156028),(965,139100503294127),(967,106115020202144),(969,80273342496854),(970,107599010100150317097918532),(972,819735405523927094),(973,1035908187637710950),(975,4464580466589988864008),(976,119309965181104),(979,1116949888031694878),(981,3449191),(982,3481959),(985,16980582569),(986,37782141979267693182976025),(987,684627416702812184),(988,215511728767022),(989,810728206269186100),(991,657604719426961424),(992,1860053722890649650),(993,9335079441322038698152),(994,3800484190580992712740),(995,139103590490288),(998,117111478821021),(999,9003002018649833898131),(1002,139102718173332),(1004,2398324456702026702877),(1005,3121473),(1006,107598382910851808959569961),(1007,959372833770766469),(1008,16711999717),(1009,126034354072493372836585513),(1016,1031441426750709908),(1021,9150634525732254580777),(1022,3800421139084684468265),(1027,8449599696438547423365),(1032,7084401001952498221200),(1037,139104932954300),(1038,1134992872366907445),(1045,12618969110134265028615),(1049,954875284611965093),(1054,1031424932129874068),(1055,1026930674324283433),(1062,28317776302989068642130713966038496449290116964356),(1065,107598235323386772274618404),(1070,8449599694788474871961),(1071,80273342496798),(1078,74959636293042663605313601),(1081,139103791849648),(1082,1139529466739392672),(1083,59156893421050835694568873673198174228),(1084,905316444572688532),(1085,51177427936563469212387987540404125700),(1086,815235655193903188),(1087,124808865620169),(1088,125908377215112),(1089,906280312082334367367880622150),(1090,544748932320315260028465684628),(1091,1031445275242807497),(1092,127005338443912),(1093,923324245609709713),(1098,51177427936563469212387987541813526534),(1105,9335079442971306139816),(1111,8449581680390435315848),(1118,121508921057344),(1122,16778797231),(1123,8560329705972452130985),(1129,869295345343062151),(1133,100616455241875),(1140,7121258456353955020901),(1144,16644669560),(1146,1261043631872221204),(1148,887309742174822532),(1150,9150409303414520447096),(1152,1396151622304153631),(1153,7870337527507329603326250598998020),(1154,8560329705973257527465),(1157,1116972980930379896),(1159,76170776109298042581254292),(1165,1139516820744962201),(1172,106115490046112),(1178,93091014645392451370721300),(1182,810742502202318997),(1186,684615316571127832),(1190,100617462055062),(1191,1044953874296258756),(1193,99517413433477),(1194,104465887043734),(1195,846776247090651269),(1196,22951944277),(1197,6383316631413488566420),(1198,12953575596),(1200,3416421),(1201,27716673606),(1202,391851652635893768),(1203,11363577188362450542617),(1204,3383639),(1205,2810185),(1206,108210298305266001851637798),(1207,3837386685926659776553),(1208,463918595274367017),(1209,3383607),(1210,2287643984012358393864),(1211,2287643992258695602196),(1212,3136239256746529644569),(1213,3416445),(1214,127004935766087),(1215,1400686560898859058),(1216,8117288054694178078860),(1217,2810137),(1218,18858303570),(1219,8560329691678599618710),(1220,22951944243),(1221,170428463505461),(1222,139101979844796),(1223,139104060408021),(1224,1387177408666705956),(1225,26297272838398426908868639),(1226,11363757329598631878676),(1227,120959769247897),(1228,11363464594523139842073),(1229,11363568183911840456729),(1230,1139536612759625909),(1231,134702322122872),(1232,13208364209916567396422),(1233,119307280253000),(1234,119305065267224),(1235,139104597278908),(1236,70126147096801536703266948),(1237,1535784103621312585),(1238,2793793),(1239,977373488384475176),(1240,139102986404021),(1241,139102986444981),(1242,1544781406935744532),(1243,3800421137435417001991),(1245,139104932921560),(1246,1130509071734243476),(1247,139102986346669),(1248,119307279958088),(1249,119307279974472),(1250,3800484190580791386150),(1251,2548021),(1252,16779108542),(1253,136903694819497),(1254,3416405),(1255,73753182891143743537709225),(1256,11400380605617169367072),(1257,16980582616),(1258,9002984002601856114889),(1259,119307279859742),(1260,139104597409980),(1261,7969952794534355206277),(1262,37782732284096247601995805),(1263,160950945671151468505186172948),(1264,16711876809),(1265,689132662241525788),(1266,106115355779241),(1267,8117540287063462060180),(1269,1873515038850056200),(1270,1071983720075411495),(1271,7564011842069356322970),(1272,977366891314610204),(1273,1387138925356941332),(1274,136905640345652),(1275,139103590645948),(1276,9297848145814540156980),(1277,139104663273524),(1278,139103590490300),(1279,972888031773327513),(1280,1103491867922202676),(1281,1098981675319402643),(1282,1098995419684708499),(1283,106115624304809),(1284,7047480494406002516116),(1285,1697890048424574996),(1287,9335097462319832539309),(1288,4464580473187864035348),(1289,20737351765),(1290,855784545856987271),(1291,130857454837965),(1293,9335151500565008490670),(1294,105015844151461),(1295,3416373),(1296,139102986543292),(1298,1265544484197122068),(1299,76473708599011747832594456),(1300,25692699239112873404039188),(1301,3210116307782828728345),(1302,257522057164249056065618214932),(1303,139102516584605),(1304,227054990057510),(1305,855784546259771542),(1306,12819292332),(1307,128150748948012475185659933),(1308,3514709),(1309,810736453880905780),(1310,954851641956925504),(1311,88520954396736),(1312,1044941227764777096),(1313,139102986403949),(1314,8523427186985137373320),(1315,8523301078498788278405),(1316,16711876821),(1317,3383655),(1318,2941285),(1319,7379382259649973657732),(1320,15384967400829514850324),(1321,16980287676),(1322,1040442026653720711),(1323,139104999612573),(1324,1071984268623323333),(1325,118761216057504),(1326,106115624149152),(1327,1139538263033618601),(1328,905329639316308104),(1329,139103792062657),(1330,2531625),(1331,7969754636151019479173),(1332,8560262144832491298952),(1333,16711852233),(1334,900803498021822473),(1335,262468981064678267941168398340),(1336,1265559328073883668),(1337,139100905971886),(1338,1387141674270367780),(1339,1121496924677243028),(1340,16712007893),(1341,990910678767501457),(1342,990910679237533841),(1343,62871706505693199774892168),(1344,107598235332395619655786537),(1345,9224471039422762541239),(1346,3514711),(1347,8377402759258717772132548228866098),(1348,170979897262150),(1349,126034243319974085320417305),(1350,100616858050710),(1351,107598124629397786098835497),(1352,106115154313373),(1354,8412616123095850721344),(1355,136904768790744),(1356,869299193499615293),(1357,1071984268019105965),(1358,130857454665901),(1359,9298230997419579539660),(1360,16845750444),(1361,8560104498502420471974),(1362,391851654179627046),(1363,12544240884268099321929),(1364,810733700538114069),(1365,16712007861),(1366,106115489980583),(1367,12618644930137408454743),(1368,2213847999418753818644),(1369,9298230997419579277484),(1370,99135643779503741924089881),(1371,8412616116498780954676),(1372,1098981675453816996),(1373,1044945627623137416),(1374,15975348768584749072392),(1375,896316943107244164),(1376,11363577185613537116185),(1377,1026930671908069381),(1378,9003042535651304448173),(1379,99135754459968184181399577),(1380,89464347903039054343880729),(1381,103915996954781),(1382,1139538264443338916),(1383,12544348975607361216585),(1384,7379400237759766667285),(1385,255046176864326375480163336233),(1386,9335178535360200933549),(1387,7379454324941129851014),(1388,1098977826827509908),(1389,544994935452770340),(1390,257517220870620737397615394824),(1391,756683907134595081),(1392,9335083936124767641753),(1393,2793753),(1394,1035927981732978822),(1395,2810165),(1396,31433842382079912250122248),(1397,154487222845510),(1398,3210116313278843133972),(1399,3210102802481504731174),(1400,16980582631),(1401,3991977687542609296293890848450006720660520964),(1402,15975263202941212065817),(1403,3210116310531607797791),(1404,3394583760613008416788),(1405,27808430166941764950327304),(1406,648565628093014025),(1407,7969952816526467080339),(1408,1396151622304055327),(1409,3394592769461530599444),(1410,16980492478),(1411,1265540635704983572),(1412,170427993727014),(1413,1265568125979082825),(1414,8560320698775009263749),(1415,14905446623357811671084),(1416,89464237222577360865640456),(1417,62870636653085369849487502),(1418,824256599484965011),(1419,9003002017000365522965),(1420,9224471039422963835027),(1421,954848893111279751),(1423,2941225),(1424,9298023808193998979227),(1425,8523422693281852891271),(1426,106115557138606),(1427,99135643833552435346219033),(1428,1878109352213757972),(1429,106115154460822),(1430,16712007833),(1431,279256165937225748),(1432,959366238379032733),(1433,3210116314928714555412),(1434,9335079442970970595496),(1435,130857454641328),(1436,1368207),(1437,869299193835159697),(1438,6715317487940734992405),(1439,12544348967910376710164),(1440,12544348967910376710169),(1441,188022327394323),(1443,139100905988253),(1444,106115154288793),(1446,12544348966810663755796),(1447,7969898772232433442952),(1448,2150128559605231334346751075393563),(1449,27808430103891370167140360),(1450,2040021),(1451,16712106215),(1452,10201784453),(1453,8523413684433733386406),(1454,25692699239100777366757384),(1455,50583374045204),(1456,76471937657550115268927497),(1457,869298644079460476),(1458,1950076232515354632),(1459,1031423831812808851),(1460,56826376431345253139759244),(1461,990910679036272800),(1462,841868142865338988141386137620),(1464,127007351972033),(1465,9003038032051945513128),(1466,106114684666013),(1467,841868142126996347231526092820),(1468,109413689344135),(1469,614092010897345138692159750264),(1470,9298028307393566179382),(1471,1044953874296242312),(1472,2040009),(1473,16711999704),(1475,792717656788680840),(1476,972869339471618183),(1477,2535563671855448907461402672087084),(1478,3800443658184346378260),(1479,73752444805181622010978437),(1480,869295345208918173),(1481,106115154485408),(1482,14905446628856175190060),(1483,15385147564608570695757),(1484,89464348029149190027550728),(1485,1139536614571450532),(1486,8560226109437797523465),(1487,586853704731496090487578239174),(1488,1121524414547656776),(1489,69520245214845787398537369),(1490,7969898751339095335045),(1491,125907236135081),(1492,3481957),(1493,136904701681880),(1494,16711999641),(1495,8486371569251938271392),(1496,3210003713942310035476),(1497,1139544858291314836),(1498,2150158272886700134584116373004294),(1499,1044962122310148135),(1500,25300754502),(1501,869298094457749649),(1502,106115154460838),(1503,13134969046789176180772),(1504,103366240837765),(1505,1035937873579024425),(1506,139105000005820),(1507,127006546518191),(1508,105015642824869),(1509,1044962122310688903),(1510,16980123829),(1511,1035953266741813289),(1512,1071983718196297894),(1513,124807187701924),(1514,124806717800596),(1515,9150490359409638965264),(1516,130857253281968),(1517,3166850113202627106908418604445470220431294481),(1518,134706147893431),(1519,1040432131183132807),(1520,9335115476717939490980),(1521,257522661221316978011508498470),(1522,108202919607636519171989542),(1523,9224227821401236897926),(1524,20871848040),(1525,1396151622304178207),(1526,100617462079638),(1527,544992733207871526),(1528,27808430166941215462989844),(1530,70126220906302428157116551),(1531,12215050373),(1532,10920940888539839766533),(1533,792721505079361672),(1534,37782068178761906154315796),(1535,13208332683068834390054),(1536,106115154485398),(1537,139100905988277),(1538,130854635815084),(1539,1031430430090764457),(1540,16711876789),(1541,1040450274668380295),(1542,453139858071396603970599354503),(1543,104465887043719),(1544,139101174472878),(1545,12544348966810663952413),(1546,1135011022027219100),(1547,15973466291),(1548,139101174423712),(1549,73752444949314401467441285),(1550,13873086560494963662889),(1551,9298185943824139460677),(1552,11363487112520941248532),(1553,125355601207437),(1554,1121499673590669476),(1555,100617260728470),(1556,972888033719558280),(1557,1540287703248609299),(1558,8486403092793753395252),(1559,129757943226544),(1560,129757875667113),(1561,14648255073431599988740),(1562,959366238378991749),(1563,9002835366219214913669),(1564,5030423856781230768170589231456276),(1565,8412670170691841892436),(1566,959382732328190084),(1567,900819985864597567),(1568,8412616116501197168692),(1569,9298185943824139755625),(1570,127005875314824),(1571,267426484357436292723412115460),(1572,2398346975800010727444),(1573,6752319063033396625460),(1574,1040457420756091049),(1575,770030140307300700825265283113),(1576,127008761110697),(1577,106114684674208),(1578,1139516820879122592),(1579,139101174423697),(1580,9003002017000365129797),(1581,7047444454062500708488),(1582,1098981675319574661),(1583,8449581677641186459844),(1584,102762421323924269040902169),(1585,16711983305),(1586,14942159953224739758086),(1587,10921224649951651635236),(1588,4706014257261873500687430625394825),(1589,170428463505427),(1590,1139548161054572749),(1591,869299194305052705),(1593,1261054627055607827),(1594,12618969110135272095799),(1595,27808430076882417256439828),(1596,1139544860908814523),(1597,7969817696441138839687),(1598,869291496783978649),(1599,73752592536779443454517405),(1600,1035937876733272169),(1601,13691781184),(1602,4464575992129231691817),(1603,1396146124410396679),(1604,1261030437799796743),(1605,1873554075674099785),(1606,66497856892333821558669452),(1607,1071984268623028369),(1608,16980025517),(1609,257522057164172478927826354196),(1610,37480722203628425615786028),(1611,107598382910851807147368453),(1612,25390246441303524251942918),(1613,1098981675453816980),(1614,18858303573),(1616,13208337187766832357414),(1617,869298644213735593),(1618,36573843348953219870400532),(1619,1950115267191676969),(1620,869298644079050780),(1621,1139516820879220884),(1622,106115490046128),(1623,391859898973102100),(1624,1031434828875595929),(1625,18858582120),(1626,544992731664162824),(1627,16980435134),(1628,1396220891536703526),(1629,139104127295679),(1630,127558852673712),(1631,13134568226422474448964),(1632,120959769223321),(1634,100617462005910),(1635,139104194322604),(1636,104465887043750),(1637,1139544860908814515),(1638,9335043396581295685780),(1639,37480722140567033904218156),(1640,119688268305299409180672066),(1641,134702322122836),(1642,8523251546600273993878),(1643,1139532215181967388),(1644,15302492260),(1645,89464348029139843910148101),(1646,169876694179860),(1647,76170185763930494244798588),(1648,257506036793989633953746812936),(1650,127558852591782),(1651,12953534641),(1652,106115154485414),(1653,4464580457792821952520),(1654,10330361346455935025169),(1655,1044962122311065775),(1656,1671254),(1657,1139516820879220905),(1658,65289853509026811628535944),(1659,1531274456948449348),(1661,31435023117832310411698184),(1662,15973490865),(1663,99135754586070623149162501),(1664,108202919607636519910301769),(1665,959372835784401053),(1666,13208332683068297371689),(1667,10330307299411780313096),(1668,108202919607636520111628361),(1670,604183655912936430039030988932),(1671,139104597344356),(1672,5132063714780937301012009401622578),(1673,119996218156275477900427289),(1674,8560113501852780404871),(1675,125358017413317),(1676,73752887684684622807498900),(1677,2941239),(1678,1062977069167222960),(1679,19647073881740212246355976),(1680,69519986937908557700579462),(1681,27808430076882417256472601),(1682,14610298723676822274079),(1684,1130537659036631188),(1685,12953395357),(1686,106115489857681),(1687,106115489988761),(1688,959376134184804486),(1689,120960776249504),(1690,14228750420),(1692,73752444949314404689027219),(1693,136905573990601),(1694,2941209),(1695,954862087519248519),(1696,16980287693),(1697,31133566489232894025154598),(1698,604183655728356383366185123981),(1699,107599010100150317097787465),(1700,1139529467276443844),(1701,16980476117),(1702,421967749342159459622661963987299036446724),(1703,13208337187768711651407),(1704,8560329705972452130982),(1705,170427993604115),(1706,7969808679346279424133),(1707,207263780757542),(1708,604186074354943536044875022504),(1709,5608458752490387791896),(1710,13423403159),(1711,12483518615),(1712,66527433515093),(1713,1139548161054310561),(1715,16980582553),(1716,76473007690308537493561500),(1717,139105000005852),(1718,16712106137),(1719,15827720793143261036564),(1720,139101711081625),(1721,134702926586022),(1722,15503728817),(1723,1044961021591658672),(1724,16711983320),(1725,16711983257),(1726,959366238378950809),(1727,139104597057726),(1728,959372833770864776),(1729,136905574113496),(1730,7785431306752970793092),(1731,136904567357641),(1732,725127374466916372),(1733,574473093752453557095543177385),(1734,15385134050510213890067),(1735,604186074244249544311061151885),(1736,972865490711117959),(1737,127558852821190),(1738,9335151505515360886948),(1739,1032535084037082625523725967380),(1740,1022438075987951764),(1741,73752887527039391577047172),(1742,959370086871089300),(1743,9003056068993060610221),(1744,414379000178581533),(1745,9003074085041173471396),(1746,886422498857074000056566865993),(1747,1261043631872221192),(1748,188023401275465),(1749,6936846554941240811728777723265028),(1750,7969952794534355320979),(1751,9039940530147129966760),(1752,2040037),(1753,972894631259308180),(1754,37480722203628425615786021),(1755,9335151500565344125088),(1756,4058752127208774099014),(1757,16712106185),(1758,12654934865557425012774),(1759,869291495843684413),(1760,31133566480230643780583444),(1761,9150292209824074612856),(1762,73751596299995726747181233),(1763,1035925232349929606),(1764,139104060350652),(1765,129757942980784),(1766,15637946545),(1767,5030626911290534863811967796322424),(1768,1031423832416821381),(1769,252559716987521837668862312452),(1770,1261024939771830280),(1771,1261030437732687889),(1772,7859209275848755560580),(1773,3088695),(1774,1387141674270367764),(1775,2213848007115335213076),(1776,8486529194685113376822),(1777,1031424932129833108),(1778,106115624206489),(1779,1261037034802487321),(1780,2150145887743171664255145149112326),(1781,8781695141205171814550),(1783,22951944259),(1784,7822126636516986896468),(1785,1535760461839351828),(1786,990909030104211609),(1787,1044961021121634473),(1788,27649843304),(1789,1026913079789002789),(1790,15237573608719084118071),(1791,8117540287063193264261),(1792,544992731664162836),(1793,2040039),(1794,16712106153),(1795,178283314408939000453610389508),(1796,3210116310529996955668),(1797,16711590057),(1798,16980418780),(1799,16711983273),(1800,8449581680390569533588),(1801,1261048029985841169),(1802,138552492499068),(1803,1139541563179376841),(1804,11363433064927097757716),(1807,15504023718),(1808,99135754523020228232028167),(1809,1040457421293019305),(1810,2150190453584401461496005454520324),(1811,257522056684620191652565516308),(1812,972883632652992660),(1813,11363577191111095369757),(1814,1031423831812767891),(1815,8818611126460476784800),(1816,76167972019532010070442038),(1817,206716306792489),(1818,7121298999746992775313),(1819,15436669065),(1820,124833028351989302738477094),(1821,13691453464),(1822,8560325196876743254212),(1823,1139536614571671721),(1824,1540401502701994039),(1825,227054990114871),(1826,9335178535359059845294),(1827,1099008066954502340),(1828,11363649242107862130708),(1829,28790415445),(1830,20871569493),(1831,391859900986613813),(1832,1044931881915957381),(1833,463926292795432998),(1834,5071179339308647699668153648078982),(1835,1031423832416788613),(1836,7822122094977765023765),(1837,810739199237718068),(1838,869295345141883030),(1839,16711590041),(1840,954848886466486293),(1841,8560104494653659848837),(1842,27716673618),(1843,71939646596761015184359593),(1844,864795044384989340),(1845,13691846728),(1846,990909029500002437),(1847,66498890031625530464845957),(1848,1022421581635739802),(1849,869299193835159709),(1850,881444743842984925567394422825),(1851,10921269719486788083750),(1852,36573843380487762640928788),(1853,106113676853272),(1854,544992185599729705),(1855,13691682868),(1856,13423403145),(1857,544992733677674549),(1858,1950091627557322772),(1859,89464348029142593159110664),(1860,1139516821348925600),(1861,13691699254),(1863,16913105020),(1864,15436709990),(1865,106115020169373),(1866,127006881947814),(1867,106115154387101),(1868,106115691421877),(1869,106115020169376),(1870,136904834859108),(1872,110514073313433),(1873,7121294493398921978023),(1874,130307497402559),(1875,139103590424767),(1876,139101174309024),(1877,139101174309017),(1880,9298203975272059502796),(1881,69520355926840925008314536),(1882,139104261480629),(1883,1540278906820042759),(1884,13134550211474074664996),(1885,810733705034899477),(1887,129755862401193),(1888,864774699728445464),(1889,864791192402862134),(1890,864776898751701020),(1891,905307647808536712),(1892,51177427936563469212387985891740778502),(1893,864790092891234356),(1894,12483698857),(1896,4464580457243334615060),(1897,73753035317191153861173381),(1898,1031427681043259561),(1900,9335088435326818377896),(1901,9335178528760983527605),(1902,139101979713705),(1904,13691486236),(1905,31133049957880831081127956),(1907,6678405983748827086872),(1908,824258248953741447),(1909,127005875314838),(1910,130855374028969),(1911,1040432130579153043),(1912,139101174423705),(1913,1265544484197007380),(1917,106115691372716),(1919,1040432131384615062),(1921,1040435979809603753),(1922,8486475165788605546665),(1923,31435281412784490321313800),(1924,15089819494548301324294),(1925,1139541013222080686),(1927,130304611565733),(1928,6973414252595284164628),(1929,869299194305134752),(1930,12953510045),(1931,136901277843508),(1932,15348159483824466067464),(1933,9150287705672744869909),(1934,8560158547195238596744),(1935,16711753897),(1936,9335178535359059845303),(1937,8560226109437932273733),(1938,57128497286855859746668680),(1939,7969916788280344510597),(1940,3800484193329906098249),(1941,74960153139684087350460536),(1942,136901278089268),(1943,702645110458007573),(1947,70126183976781635092807814),(1948,1044962122311000230),(1954,136354274189432),(1955,9150557952439397621880),(1956,1117011465380962424),(1958,37782068178762455910129684),(1959,120960775880849),(1961,1116958682648141879),(1963,626466576472445263257011429508),(1964,16711491737),(1965,9297920205609078169724),(1966,815247201072816281),(1967,3210116312181546131481),(1968,9002857884217687482516),(1970,14832345235),(1971,139104932561069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756145 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bca1d1c5b11b45 0xe8c4a385a70872 0x77c0f081e51496 0xc1418186b30ef6) (w 0x344434a84e90c5e 0x24244a584d30a46 0x24fc2f9865301c2 0x84a1fbc32505c6)) (q (w 0xc0c2c38add00da 0x10e43d4862f060a 0x251c2cd8a510ada 0x2f841d185750802) (w 0x19f41d28285053a 0x134c1fb8d6b0c7a 0x384484894b079e 0xb8c49f85f30ca6))) (q (q (w 0x213c086832506d6 0x44528389117e 0x70c6704001832a 0xaac3b7406d80de) (w 0xb8e33e8f0a832b 0x1562192c3b510ad 0x1a721c4c519038e 0xb8e1c7869b05c6)) (q (w 0xb8a1d2c29d0af5 0x14f453d42e38a7a 0x6ec4d2884f1012 0x24740d781b9036a) (w 0x11f60f0831887ef 0x37c2278c64b0f0d 0xc2c61a456d824a 0x17961858e568b9f)))) (q (q (q (w 0x2a02195c5c70655 0x194c6ca46158b42 0x187e32d8ed28c37 0x333a1fac3f514dd) (w 0xf746e246958516 0x1a6626c850087bb 0x1cc233bc3f10ced 0x16b473a46a78b4a)) (q (w 0x1de628b89fe8e63 0xef2171c65305c5 0x3fc76843bd87e6 0x1e1e2d08c4687e7) (w 0x11323cbc5bd130d 0x167c684444d83ce 0x1fa62038ad28faf 0xe5a483c5a1189d))) (q (q (w 0x1d40a543978736 0x28d4300881a92bf 0x1e2c2ef848d1806 0x2bc400089878616) (w 0x27a66c485589373 0x21024ffc1bf195d 0x19ec2f08a570e06 0x44e989a501c2)) (q (w 0x28662698ee2941b 0x234450c8d6d102d 0xeb41a24a198c96 0x169c21c84d30e86) (w 0x2092231c463042e 0xed41a247439ada 0x28645998462868b 0x6fc52b883488c7))))) (q (q (q (q (w 0x286633d80e115da 0x10e450c8d6d1025 0x26e45068463113e 0x118e000864b15e2) (w 0x26e61d0853d1669 0x185a231c7b308c5 0x185e34d869d0cfa 0x3832506c42b0aed)) (q (w 0x1c40a7428d851a 0x1c242264a198386 0xef42c34a239496 0x20b430180e094df) (w 0x19041a8460388c6 0xc8c3138ea09503 0x35743cb462789a6 0x15c5464a939c46))) (q (q (w 0xc8c6228a5f0892 0x373a569c0950992 0x32dc47e8e511792 0x251c3cb822d0c1a) (w 0x24fc569891d0b3e 0x2b7646a859b0b7e 0x180c436886f15ee 0x118c4a588bf0002)) (q (w 0x183c539460381c2 0x10ac261898d0c3a 0x157c1d18573040e 0x21b62f986570b62) (w 0x331a4c6cd1b0b0d 0x324432b84dd1d6a 0x60c12483da89bb 0x295c5af8343109e)))) (q (q (q (w 0x1e443a687390dea 0x19ec269850107ee 0x235443780e1076a 0x60e231860309ba) (w 0xc1c16a824100ed 0x24041ed8c6b042a 0x38241da83f71602 0xdac49f840f10de)) (q (w 0x13ac29189b11ad6 0x19ec070894b16be 0x1c3439c874d0306 0x14043c489cd0f22) (w 0x118c30184dd11aa 0x1c0449f407789a6 0x1e244a389cd10da 0x134c271850112e2))) (q (q (w 0x118c30184dd11aa 0x20b203bc0770896 0x24744378e090c4e 0x118c0708077114a) (w 0x251c2cf893e8307 0x38241e6882c8483 0x21bc26e88d50cae 0x1dc45280e10306)) (q (w 0x3c3a03bc4630c06 0x300c19889d916e6 0x6fc0a441838f16 0xfde36386dc8493) (w 0x118e7ab846b1d41 0x20240e781471e9d 0x289c478414785b6 0x195c185818288d7)))))) (q (q (q (q (q (w 0x195c33d8d628307 0x180e2248c2889bb 0x118a363c5d515a5 0x1f8c382446395c2) (w 0x179456c8f2a8f17 0x16cc55549b18616 0xa8439d4987930e 0xe8434e8ccd0cfa)) (q (w 0x207a33ec53d14ae 0x40441a473b95a2 0x169c5f14a279026 0x2a142804ad1842e) (w 0x2c047974ae18e6e 0x404424821715c2 0x3cba570c0e109a6 0x16b410b8439068a))) (q (q (w 0x2bc45708743104e 0x123459e85e10e76 0x192c2698d67144e 0xd1633d8a5701c2) (w 0xc34324801509c1 0x184c539828309e2 0x157c2d9858d141e 0x209a246c67b0c96)) (q (w 0x2b4424685e70202 0x2cf439d8f2f076a 0x134c2718681144e 0x318c33d8a5701c2) (w 0xd144c38d7b068a 0x22c21a2c0770002 0x2122246c841021a 0x163645c84e1821a)))) (q (q (q (w 0x184e45b810d108d 0x403b80f10cf9 0x3841cf884e8e87 0x1d0c000818311aa) (w 0x39943a2439f868a 0x13741da836b07b6 0x51c235886f035e 0x2294269839f1346)) (q (w 0x2354070884f0202 0x1d0c78d80010306 0xd142df834500ee 0x21220a3c7b30003) (w 0x9ba0c1c8270202 0xe345398ecd044a 0x3d821a2c6571936 0x8b405d438d94e6))) (q (q (w 0x23f205dc53d038e 0x8c71f8b9b0072 0x2ec4a3859f127e 0x21e448e853d0db6) (w 0x162446a4023838e 0x252c08a80e10046 0x3c4000810d109e 0x51c03b8107105a)) (q (w 0x2eca011c147117e 0x8c32b807701e2 0x2541a284628177 0x2b721a2c91d134a) (w 0x3c42718345079a 0x408a859b01c2 0x3c6c01186571296 0x51c05d884f0202))))) (q (q (q (q (w 0x20fc44b400180ee 0x22742ce889e8047 0x16a444e4077979e 0x227205dc83f0046) (w 0x18720a3c5a90b5e 0x2f142648a730c22 0x1d5a1a2c5f30cf6 0x183470b8cd90b56)) (q (w 0x51c01180770b36 0x30ba011c0011ac2 0x46b0859b0b96 0x8c2af85f30ca6) (w 0x3a442d28756828f 0x21b21cfce0d0a72 0x138c1cf8147068a 0x8c0008d610b36))) (q (q (w 0xe8c14e8d588047 0x114451a41478abe 0x393c3dd4345996e 0x3a2c009800f002a) (w 0x130c2fc861c873f 0x18341d68345073e 0x46b0859b196e 0x167445c439f8046)) (q (w 0x16341a943a3916e 0x17e434e836b071e 0x331c3088e910a72 0x167448b84c914be) (w 0x20921a9c59b0b52 0xe3c30986271c12 0x336429c85f90d3a 0x132452f8cc70c22)))) (q (q (q (w 0x24ec43385a3122a 0x8c2cd895906a6 0x3846b0839f0746 0x38ac42443538002) (w 0x209c3998d71143e 0xed418089791316 0x1674468891710d2 0x40708d610b52)) (q (w 0x219c57b88ce879b 0xe7c1d18353079a 0xd4e00080e11ac2 0xf3670685391d21) (w 0x4c00a83ff0c35 0x1acc29c81df001e 0x8c269867b1c1a 0x11461a985f30ca6))) (q (q (w 0x276466b8ad30a89 0x168c228810d1c1a 0x46b0859b079a 0x8c1a985f30ca6) (w 0x37741464451873e 0x148c27487850d8a 0x194c4ec836b1c1a 0x4c301428d8be6)) (q (w 0x3aec24689f1012a 0x14e429e828d021a 0x11441e685a31c1a 0xd4c0118d6109a6) (w 0x35a2146c001073e 0x1f1c17082e304ca 0xa3445c85a31162 0xf3c6b08353073e))))))) (q (q (q (q (q (q (w 0x996011800101c2 0xe32146cedd1d21 0x167441342e38cae 0x16744234353904a) (w 0x16741a2828c871b 0x46b086810d96 0xa0a146c2650046 0xe7e32b8a7318f2)) (q (w 0xf362d4859d122d 0xf3448a85a31275 0x114600a885e879b 0x3c1ff83fb0b21) (w 0x183476e8013002a 0x9940118d610b36 0xe342f344dd8002 0x19ec52b89ff071b))) (q (q (w 0xd4c07082650d02 0x3860008d6109ba 0x40434084550719 0x358426e835301c2) (w 0x39aa070c2650002 0x14e468786270b52 0x195c01180011ac2 0x111a1c6c0e104ca)) (q (w 0x22247338eed0102 0xe7c13e82e10c1e 0x35842cd838d137e 0x99401180e10002) (w 0x22247408e66871b 0x118a22ac27d0c1e 0x9dc22a44638a2e 0xf341c680f105c6)))) (q (q (q (w 0x138c14680e108c6 0x8c0008d610b36 0x3c1ff400184ca 0x186c29c8013002a) (w 0x99400081fd1736 0xc4446340018046 0x8b451a83490c8a 0x3860e38d3e8047)) (q (w 0x79c50f896110ed 0xa364c2814884cb 0xb8e1828cdd0639 0x1cfc19081ef10f5) (w 0xe3650f8d9683df 0x269a22ac1c91721 0xd427a44638d9a 0x13762138b0d006b))) (q (q (w 0x195433d8ad5131d 0x16362848a7a8a8b 0x2a6054812f0349 0x1d22097c5391a69) (w 0x24122dfc55f0b6a 0x16562e0859500ae 0xa0a29fc53f11e1 0x391465b45cb857a)) (q (w 0x14d429e88428bcf 0xffc1fd89048c07 0x186e14e82828c27 0xdbe1b7837d0e29) (w 0x11ea1bec3030635 0xb6c12844cb8996 0x4c00a83f88c4f 0x13ea213c4270846))))) (q (q (q (q (w 0x345c00a86b387fa 0x36da365c013001e 0x1abc11146db839a 0x1b6e1cd86da8447) (w 0x44239fc1c31c25 0x4460b586ab0db2 0x3bba36cc4db0a01 0xfe46a447438276)) (q (w 0x4c007801507fa 0x143429a85590986 0x1f8c0788c588e93 0xc823e3c65504ca) (w 0x1ada0ecc7e303b2 0xc82436c0f90212 0x21b41b7487794ca 0x21b6180855686df))) (q (q (w 0x28c222bc4571315 0x4242264879842e 0x287c38487ad1c92 0x241618087330e6a) (w 0x261e0a487271bb9 0x27c643483f31091 0x27fe1cc895d07ad 0xc042d2821717dd)) (q (w 0x276465d83e4941f 0x27641ef8d7e93b3 0x276632a82f71d52 0x379a52bc3f31071) (w 0x16c40a34a5f94e2 0x2ee433141478be6 0x21e643c87c894cb 0x1f2439c89691c81)))) (q (q (q (w 0x1aba538c6630fa6 0x7d41984a7b8816 0x2024038891c95a3 0x27fc7b3895c95a7) (w 0x17ec14b862095ab 0xc2406c818e95bb 0x1b145fc8e4881b3 0x1e1c23487a50e1a)) (q (w 0x85c18085a103ce 0xd241078e52831f 0x2b8636285568f0f 0x1b1407383d30aad) (w 0x2c42578c3010e72 0x53a57bcbff163e 0x2c761ba80ff1de6 0x38fa13aca3104e9))) (q (q (w 0x18b44c64b1f884e 0x13d24c6caef0682 0x27fc76c4b33894e 0x2cf600a8134966b) (w 0x1f725a2c5f31a95 0x18fc2f584fb0802 0x18bc12b86969697 0x19543e385570c7e)) (q (w 0x95e0f389610a6a 0xdac6e48b4b0d35 0x195413280f104ae 0x2cf212bc9610a6a) (w 0x1b1412b469b801e 0x16ac33187d30f96 0x15ec49e84fa84af 0x77618081dc8f8f)))))) (q (q (q (q (q (w 0x17e466c82570ead 0x350473f42579a96 0x23c212bc257127b 0x95e12b8b3d9a82) (w 0x24745a5c0751b4d 0x14d4706825696df 0x2e1610b8bfe84af 0x2e6e12b85351145)) (q (w 0x2ece4b982f5128d 0x2f16095850d0fa9 0x2f145e4cd411c75 0x35043ab4bc584ae) (w 0x1f5428486ca97c3 0x2f8e6a085350caa 0x33640df85ab1c01 0x35045178c831dc2))) (q (q (w 0x2f145f08be301e2 0x15aa12bcb9b04ae 0x102e2d681e90816 0x95e5a282571679) (w 0x95a30bcc110c2d 0x293c13f49d993b2 0x89451985d516b2 0xbdc62b8efb1b16)) (q (w 0x17e4365427f84ee 0x179a27ec65509fa 0x1f2c33183cd0cf6 0x13f40788ddd143e) (w 0x71c529836b1cd2 0x14d432a850d0e92 0x4c6ec45e79792 0x3a8473684170faa)))) (q (q (q (w 0x14d42848a2f8646 0x179e49e85e71792 0x35042a28a8d1d15 0x14343a484fd02a2) (w 0x2f242868a2f0a6a 0x284227ec5350bce 0x336473580f10b52 0x39fc1b583010d96)) (q (w 0x14d432a8d41134e 0x40c41586b68bcf 0x261c73f493d81ea 0x269c3ea836b01e2) (w 0x6bc29a86551a82 0x14d42f38509000a 0x545a381348bcf 0x1954745800f0d96))) (q (q (w 0x14d432a8d41134e 0x1a6a517c4fd0286 0x35044d387d50326 0x142400285350caa) (w 0x13f40a185e7145e 0x15c43db41938a6a 0x4ac2d480f110be 0x3c3658013002a)) (q (w 0x35046418cd91cd6 0x3bb227ec5350caa 0xe7c17084fd0c22 0x64e0c98535137e) (w 0xecc1d7893d0e29 0x262c1b98e01029a 0x1b1437287390602 0x198c3e489690fa6))))) (q (q (q (q (w 0x95c0c98b3c86e7 0x95c29a8b1f13b2 0x95e1808a108327 0xe7e33c862d1a01) (w 0x10e435f43af8c0e 0x37c09a43b3842e 0x390c36e8da689fb 0x2bc43d88b848bcf)) (q (w 0x1b2e583895e8d37 0x24f60df81e71639 0x352a4dfc2db0fb1 0x2d540c9419f833e) (w 0x24942de8a628327 0x27fc2788d3493b3 0xeb453844f19256 0x2e14517c925196e))) (q (q (w 0x292c0c980011132 0x28ce2d486630f92 0x1a5c527c5f91a69 0x1a72578c12f0cf6) (w 0x181c2f58cc7089e 0x24942ec87d708d2 0x1f2452587cb12c2 0x79c09785a90cc6)) (q (w 0x28cc4658af113f6 0x248c44c892b1222 0x2b72227c0010326 0x17ec69a869d0986) (w 0x4bc227860d198e 0x248c4888a331196 0x113e0c980011256 0x353c36c8a7b08a5)))) (q (q (q (w 0x2ffc0a082b50c16 0x276421c855d0fae 0x1f444b48a4b0ec6 0x1f94331871b0f92) (w 0x1a041e786a90fce 0x16a4000819311e6 0x240431886788283 0x28bc0c9800110c6)) (q (w 0x1f4c3e4873912d2 0x40a088df0cc6 0x34d20a0c5a90326 0x17ec17686210986) (w 0x292c3eb8607198e 0xd1449286630f92 0x40a088cb0b52 0x2444495844f0326))) (q (q (w 0x50600081931246 0x31d21a2c30108ad 0x165c4b989690866 0x25d40a6820f0dba) (w 0x115e3258af0889f 0x5060a080010326 0x5042fdc12f1c19 0x22ca0a0c1930002)) (q (w 0x163c3e98ca7179a 0xcb449288991246 0x1f9e0c980010282 0xcb43f38b351195) (w 0x13c400081930282 0x27f2196c0010326 0xcb41ebcea707ae 0x1264208432d8282)))))))) (q (q (q (q (q (q (q (w 0x2ea43a8861508d2 0xc84171872b0d56 0x24f407f806100d2 0x23cc1b58b471086) (w 0x50422580010326 0x293c34e441183ce 0xd1224cc9ff025e 0x218c1ba8345876a)) (q (w 0x237c44c8d711086 0x5040c98001065a 0xf6457087d289e3 0x13c441083730b1e) (w 0x237c49388f30602 0x444c85ab065a 0x2fa458043d98326 0x1aae2d584f1842e))) (q (q (w 0x19ec2dd8edb1a69 0x249435588628ea3 0x5041ec88b30ea2 0x248c19688df1132) (w 0x24aa1ecc0010326 0x64c0a083d91702 0x1a842ef43d98002 0x1a7473488110c42)) (q (w 0x265c0e78d350bf2 0x195c31d84c91ae2 0x1aae2bf812f15e2 0x6e456d84111485) (w 0x218c0a086ab1042 0x2bc44fd81e7025e 0xf64465832d11be 0x40c989231132)))) (q (q (q (w 0x104654e8a34865b 0x24942dd8cb70c1a 0x232c0a084c9065a 0xcb60c9800107b2) (w 0xcb43768dbb1255 0x17ec0c980010282 0x34d2196c1930002 0xf662ea82f710e6)) (q (w 0x10c6750800f0861 0xdcc355c1b910c5 0x249c47984311042 0x1f6443143739246) (w 0x1844167838f1086 0x17e470b88730d3a 0xf6446f85d506e6 0x64c0008141065a))) (q (q (w 0xdce0c98001025e 0x210c1f986c71041 0x34d42fc869d168e 0xdcc4658863025e) (w 0xcb40a081930002 0x183470b8d3486e7 0xdcc4fd8af087b3 0x17541ec89250b3a)) (q (w 0x4491832d0282 0x7443bc43738326 0xdcc78f892a87b3 0xcb40a081930002) (w 0x50600081930bf6 0x18820c9c0730c4d 0xa0a196c4b9059e 0x244239437385ce))))) (q (q (q (q (w 0x17ee16787408863 0xce0198d450349 0xfaa313cc991c91 0x1f5c4a146c7835e) (w 0xad43dc47418bba 0x1d043eb8bff0e1e 0x114c00f84148e83 0x10e45dc475188b6)) (q (w 0x19e03383bc8ef3 0x1ee6472859d11c5 0x1f5e47185a911b9 0x1f9e45c85a31161) (w 0x204678e83bf0e3d 0x1f1a49ec439158d 0x4a44d443a5874a 0x11ec02684708f8f))) (q (q (w 0x27ee6168bb893b3 0x33fa517c0ff1c01 0x11042824a3380d6 0x10e4615827a9487) (w 0x293e29a8b1e84f7 0x111a53dc1b10299 0x2b1e2c8859300b2 0x155a56ec22d1991)) (q (w 0x35fa1b7ce4906de 0x292c13d4ae195aa 0x2a6c141427b92d2 0x18f433f8cef0b22) (w 0xf143068d750d46 0x2bc600a83fa9537 0x2c1e595863b0cd5 0x101c64986311459)))) (q (q (q (w 0xb0258fc1e70b5a 0xf92160caab1806 0x29342ed4b3584a6 0x17742d081e71342) (w 0xa6610882988bb7 0x1dac66885290221 0x13ca088c16b0d62 0x13fa2eec4f50f8e)) (q (w 0x198a27fcd4f0c5a 0xc623e3c3751416 0xd02505c24b1c4a 0xc0407a81030532) (w 0x164402c8236967b 0x1ca43494b458b26 0xe04086852f0636 0x2a9c2d687948e53))) (q (q (w 0x37cc6094b47880e 0x10245144b9b821a 0xdd46524bc583ca 0x5044904bc9821a) (w 0x18c4182848297c3 0x70c0dc87ee8907 0x216c0db87f897c7 0xbfc5124bef97c6)) (q (w 0x28961198349028a 0x2fce40080711221 0x185a19ccc550671 0x195429a8cf304fe) (w 0xce42a588a284ff 0x9944f54339933a 0x21142d580ff037a 0x2d5403786db126e)))))) (q (q (q (q (q (w 0x226c401892f0a6a 0x50445a89211046 0x248230bcc570672 0x185e0a086170caa) (w 0x1d458882ad04a1 0x18fc1d246db83ce 0x17fc34b8dc90c7a 0x126429a842719e2)) (q (w 0x50419c86170ca6 0xe922ffca4f074b 0x50449085ff04fe 0xe962038cbe84ff) (w 0x94712843d1941 0x3864764831b0642 0x24c450f8a511496 0x53c51286df0dba))) (q (q (w 0x22d455482ab037a 0xe546088efb108a 0x23dc1b583990736 0x155466543998002) (w 0xf0c55683e70692 0x3a242aa8a1a8737 0x24ba1cdc39b07ca 0x99634e82650c02)) (q (w 0x22d22aac5551831 0x1a7413286011146 0x53c36f85551136 0x200c1cc839b1df6) (w 0x2d84334859b18ae 0x208c44d85e11226 0x192c3358933030a 0x22d2132c27f0002)))) (q (q (q (w 0x407881071956 0xce60c283388733 0x24bc329814713f9 0x16942d589131262) (w 0x1b8c3e886631c66 0x200a0a3c0011136 0x51c0a7806f18ae 0x61444d8265126e)) (q (w 0x419c88230732 0x6dc432414784fe 0x51c62b8803030b 0x51e13f80011046) (w 0x99656f8a6d112d 0x24ba0a3cef1028d 0x9fe44d89370b56 0xce667880011a69))) (q (q (w 0x1d3a1ccc4c31cfd 0x6c0a4439b8702 0x110435f401b829a 0x7b42b44555843a) (w 0x17fe17980d683db 0x387a300c1d301a9 0x11f230bc1ab00b2 0x191c2a1447d86fe)) (q (w 0x2f54586474f8c76 0xd7c1d44207840e 0xfc020858686bf 0x28d4602403f829a) (w 0x2a841ae858a8083 0xfac1f382970506 0x1c1a1aec3c5178e 0x79c5f38251075a))))) (q (q (q (q (w 0x19ac49186350c76 0x20040dd82db1b62 0x16c04389110b4e 0x299c0b48ba51132) (w 0x1db44318e03124a 0x4f4421856d0276 0x14644e9892d06ee 0x210c0e38e5f1166)) (q (w 0x1cc38382508753 0x2ac2ff456d85b6 0x200426781cf010e 0x2f9c1d68a350ada) (w 0x2e8431a863b03ce 0x19bc33588990b36 0x4ec09e876d08fe 0x6d472f88b306ea))) (q (q (w 0x36c449188630752 0xc4467340ab8a32 0x162e2ef83eb0753 0xf144948c15000e) (w 0x397c3408a3d0bff 0x2ac46f8b491c06 0x274c0ab8c188e0f 0x2ac46f8707125a)) (q (w 0x31ec0708b888157 0xd2c1a682c30476 0x14647ac866b0c76 0x397c70180ab01c3) (w 0x19ac67387a08157 0x55e188863b078a 0xddc2ab89630e49 0x381444c815711be)))) (q (q (q (w 0x24b421c82ff0c76 0x2ce4137415788ae 0x133c0e585d301aa 0x2fcc421889905f2) (w 0x369c6f3805b00ea 0x112c4b186dd10c6 0x1c1e05588210872 0x74c3d88bf316c9)) (q (w 0x17fc5ff80ff035e 0x2ef478a820f1086 0xc540ab870711be 0x2ac41089230896) (w 0x2e4a0abc4570afe 0x115e328866b0a9e 0x1aac2ffc43912c9 0x226403a845711be))) (q (q (w 0x55c45986511c0a 0xf9a0abc0ab1042 0x4fa22bc1cd070e 0x2aac106470781be) (w 0x380c492420d8b82 0x19aa0abc1570b83 0xf745c848a39ae6 0xf760e6839307ce)) (q (w 0x9b468a80890c25 0x19e2309c743045a 0x1b7450f89691336 0x92607f82490dbe) (w 0x3d823a1c5d31481 0x18b4380499b964a 0x50445a499d963e 0x85c11c834293d7))))))) (q (q (q (q (q (q (w 0x1a943b84a1b8e72 0x353c21b8452944b 0xa0607d8280947b 0x2daa520c5a50cc5) (w 0x41c4ce4a4f8a66 0x1c94511872a933b 0x2b9c2814a238602 0x79c397899c94cf)) (q (w 0x2ab629b84f48e5f 0x1ada573c1c319d9 0x2ae2586c0f7020a 0xc2c6518349166a) (w 0x2d2603a8260966b 0x2d86327853709e5 0x134c4af8ae30e01 0x2ab62868aac96cb))) (q (q (w 0x99a5c8c14112a1 0x133c53e4ba58456 0x2f1e719881e94fb 0x30025eac12909f1) (w 0x1e4a469c30b11a6 0x3ba25f9c117024e 0x4f43c94bf9827a 0x4ac6ce4c038276)) (q (w 0x270c2038920980b 0x1ec3c949c38a1a 0x3d4357407b810e 0x8e408983da810f) (w 0x292c3e9874d0aba 0x14dc69a41138f92 0x299c4b34c198a76 0xe045cd4a6789a6)))) (q (q (q (w 0x1ac031827a9737 0x30be3278d8284f7 0x2c2258ec1bf1639 0xc043654c35842e) (w 0xd601c80348d97 0x26a6708841d1351 0x263610b84391319 0x18c10e83f70299)) (q (w 0x313e285847e988f 0x324a4f9c1db13e5 0x197469c4c558aba 0x31662998d3298af) (w 0x31ae06f80e50335 0x31c607f83810641 0xa6262bc4df18ad 0x137c27c4c7986e2))) (q (q (w 0x67459081a49927 0x2c865b98ce6833b 0xc0410b89050681 0x10562488414993f) (w 0x3152248c4b90ab1 0xbdc1344c5583ce 0x2f5620f8bd49943 0x1dfa556c1251559)) (q (w 0x1ca23bfc62b0c62 0x18a63bf8b9b0c52 0x5a427b802d1879 0x71c29b8aad1b22) (w 0x1ca62fe8d1c89ef 0x30f62fa85c90c49 0x25a45188bb70a09 0x32ae2118db2976f))))) (q (q (q (q (w 0x32ee45b87e91171 0x31a05ac53b0169 0x27d46b642cd859a 0x22cc3f488b4997f) (w 0x2eb444688b916aa 0x148c6bd88b71eb2 0x330e59685d11162 0x2d54459852f0fd1)) (q (w 0x22d42618389106e 0x16e444688b91cfe 0x330c28d88b11eb2 0x35ec45b8b2d197e) (w 0x22e43f488b0997f 0x3d3a661c5b90ba2 0x5044604cc9839e 0x354c26d897e9997))) (q (q (w 0x332c45a44db8612 0xb2e16582829997 0x161a666c00b0269 0x3ae2ae85a701d6) (w 0x20dc459852f1985 0x25c44548f1516aa 0x174444688b71162 0x330e66585d30b8a)) (q (w 0x189431182a50595 0x10f422c42cb86b6 0x18ec2a7866a999f 0xfac1f28c150bbe) (w 0xf1470182fb08aa 0x335e31a88c488ab 0x34b442b8dd70fe9 0x1b9469581cd111a)))) (q (q (q (w 0xe1c45989590f22 0x205445f864f19ae 0xf046734cdd916a 0x33740e28c7d07ce) (w 0xfb21f3ccd7070e 0x22fc33481cd1b9a 0x7346e683ea99af 0xe1c1e388bf0cd2)) (q (w 0xfa21f3c3e719ae 0xc1c14c4cd7870e 0x33861d483e499bb 0x7160e28c5318f9) (w 0x4dc45b859f1e59 0x32ea629c8bb1c1e 0x314c4468db11c06 0x22fc665852f1162))) (q (q (w 0x22d445983e7106e 0x22fc28588bf0a2a 0x22e4661866e87cf 0xf9c45a88bf1706) (w 0x314e121856a87cf 0x257e5a08ae312bd 0x35da571c59b1535 0x30442a44c7d8982)) (q (w 0x17d4723454985ca 0x1ac2661c4271977 0x111a031c06b00c6 0x3104671c1ab0c2e) (w 0x30444fe4ced8fce 0x304679184e693fb 0x323a677c08b1b09 0x38d2647c4cd0baa)))))) (q (q (q (q (q (w 0x17a46da4cf385f6 0x17a64b08853074a 0x33e608283f509cd 0x306a2a9c2fb0aa5) (w 0x14cc73f4c1b8252 0x33360088ccc99ff 0x2d2684c3630b95 0x342e0e3800d0242)) (q (w 0x13fa043c103010d 0x4ec3b644ff8966 0xa5c2e54d0f827a 0x363c25845cb86b6) (w 0x52a688c5f50cb2 0x3fc422426584ca 0x1d0268ac8b51046 0x2b425847418afe))) (q (q (w 0x14dc2c640ad884a 0x125c33b458d8396 0xcca24bc4eb09d2 0x255233bc30b06b6) (w 0x196c071867701d2 0x326c06f895481c7 0x38c324836106ca 0x38e32d830b0abe)) (q (w 0x157c1198d9f0505 0x2c521b2c0e30cb6 0xcda33bc3650616 0x196c1018575054a) (w 0x38c1b286771aa2 0x111a071c30b0abe 0x8d41fd800b0c3e 0x38c2af85930b22)))) (q (q (q (w 0x196c6cf40e38c1a 0x15d61fd8d9286cb 0x2b12071c5b101c5 0x164632d8efb164a) (w 0x2f7a33bc1b91061 0x2b646134ac5827a 0x44114b158616 0x444d4bdf9042)) (q (w 0x109c2b94d179132 0x34762698b9a9a37 0x22d2540ca810d45 0x349e45988bf1ac2) (w 0x24da68dc6591a35 0x12c2699c92b0002 0x14cc3ab4245848a 0x34e61888a1c9a6f))) (q (q (w 0x25a43e987391055 0x3fc683482b8f92 0x18f433f88c69a8b 0x33e667c84ee918f) (w 0xd0a6a4c53311e1 0x4ba544c4d31512 0x1974502412f8a6a 0x2b461c88ad0940b)) (q (w 0x2752103c133040d 0x142c5b049d58a12 0x31f62e38c7c96c3 0x2d21e1c3c30b21) (w 0x169c49e40b5801a 0xb2e2e582ca8b23 0x26c2226c3010899 0x192c570493d8cb6))))) (q (q (q (q (w 0x2b862d08c549363 0x1b2619cdef1865 0x3d4171406d85b6 0x177632c85dc85c7) (w 0x9924c6c5a71319 0x4c401942658286 0x2f160878bc48067 0x2f6a13dc07504f5)) (q (w 0x167401f4bdb8366 0x33c15f80c6807f 0x145c23c42bf81ae 0x247c2d1894898ab) (w 0x25242ce89409a9f 0x3bec4f28aa29aa3 0xefe1168add077e 0x2302551c4c91979))) (q (q (w 0x13a256ec82f020e 0x287c4e689670d1e 0x15be26981070ade 0x134c1308b9d0a05) (w 0x1e2436f8d610b36 0x2e7677d8f0284c3 0x9162fa82450655 0x6aa65dc4191975)) (q (w 0x54009800f07f6 0x35642fa84809ab3 0x12062648d610b36 0x32823bfc77f1735) (w 0x6bc57c4ca183fa 0x28ac1b5868f07d2 0x25746038ebb106e 0xbdc31285f70506)))) (q (q (q (w 0x166c26988350652 0x35960a184c91ac2 0x3594297810116bd 0x21a26b2cd610b4a) (w 0x22426b4caf90362 0x1c7a6b8c8e50b4a 0x3b341298d73946a 0x10641958c7d174e)) (q (w 0x25242d288a71d1e 0x35de0008d610902 0x3a8422484190025 0xf4c4c54d7f8646) (w 0xbdc46088ed1456 0x3a3c1958c7d03fa 0x235c6bf882f1c9a 0x25242d288a71aee))) (q (q (w 0xf4e2408d610002 0x1a943628ac11155 0x3b0426985030f22 0x97c23a84331d86) (w 0x10646b0859b05ee 0x97e19581fd03be 0x41c130868f0d79 0xfe46038e7f1456)) (q (w 0x3c0098c830506 0x134c1948e8b002a 0x166c31285f718fa 0xf4c35284c91ac2) (w 0x320a130cc7d1c76 0xf4c12f82f70d4a 0x223212fc2610992 0x9d2130c1070ea6))))))))) (q (q (q (q (q (q (q (q (w 0xbec3f98855036e 0xc04446839307d2 0x39341a18341075a 0x9d60e6858104c2) (w 0xf436781b700f1 0x104c224875910aa 0x14ac200801f08ea 0x52c27484eb00b6)) (q (w 0x112c6b0859b15da 0xf4c24085630992 0x1e244e687910dca 0x9d413084d30a06) (w 0x22446b08d65039a 0xf4c240889f0d4a 0x1e612f888f1026 0x35a212fc1cd0ea5))) (q (q (w 0x209c42481830a5e 0x22e43528d7104be 0x169441388d10ade 0x35842698079047e) (w 0x227a03cc3d30902 0x23944028e971bae 0x12c442486a50162 0x1b944e685471682)) (q (w 0x25643c887891c7a 0x21a474884190bea 0xf4c2648d610b36 0x1e424088270902) (w 0xa5419587568307 0x97e2fb8dcb05da 0xa0c09f83110695 0x3b32130c013002a)))) (q (q (q (w 0xcac63e82530e3e 0x166c2d2825f04c2 0x1a9444842538652 0x151c2a78245175e) (w 0x94c3ab84191c7a 0x13242cd825f146a 0x169403c83d30902 0x38f203ccd610306)) (q (w 0xf6464141838832 0x169435281830eae 0x12042648d610b36 0x91603c851707a6) (w 0x145c12281831d21 0x35842cd848100f2 0xe5c1f440798992 0x2c945034183839a))) (q (q (w 0x60c42486291172 0x35442fe861112ba 0x18942f58eed0002 0x166c03c807705ee) (w 0x60e74884c91ac2 0x14bc0808bf110cd 0xd4c0008d5109a6 0x167403c807707b2)) (q (w 0xcfa122cd610306 0xc045158e4d1b7e 0x3a5c7498de1116e 0x16741228847039a) (w 0xf6417b83530306 0x60e03c8d6100ee 0x35440c186a50f71 0x60e03c80011ac2))))) (q (q (q (q (w 0x9164a085ab114d 0x35d444885ab11c5 0x166c12286a5197a 0x97e52c8a9e84a7) (w 0x166c1298ea10c1a 0x35d465e42618992 0x20bc352881904eb 0x35842cd800104c2)) (q (w 0xd4e0c180790992 0x13246b0859b0321 0x3b1442841918306 0x32bc07881010346) (w 0x231c35182cb06c6 0x3b3425784ab17de 0x2a7c647861d153a 0x94c0c8860d197a))) (q (q (w 0x13246b0859b0002 0x1e61a9818300f2 0x60e1658d090345 0x18f455082bb0b25) (w 0x35642d48cd88323 0x183454e84c31cd6 0xb413841a38b36 0x7e431284c30856)) (q (w 0xf3417685f7174e 0x68e2cd81a31902 0x30f417b86a511c9 0x94e4a48e910986) (w 0xbdc15dc6a511b9 0x247c73584c3187a 0x1e40008d610b46 0x358464083cd04a6)))) (q (q (q (w 0x1f5a129c0790002 0x310c5598d750d4a 0x4129860d19c6 0x358403c81a30b36) (w 0x16bc453425389c6 0x169444c4363923e 0x17f42584397924a 0x15a2209c0b707a7)) (q (w 0x3bec1a4442b850e 0x34008809a8903 0x237c12988e089d7 0xabc125456f91d6) (w 0xabe1c089988497 0x10862da84210af1 0x38235ec127065d 0x397c45840e1975a))) (q (q (w 0x1c7e08e87ce8d9f 0x5fc297873b1605 0x39346a947cf903e 0x2b0472484970486) (w 0x1a429887250ef6 0x41c64e848b0296 0x3a6a034c4d30602 0x2e6c3e788b1035e)) (q (w 0x247c2698d2b1082 0x1f3c42044978002 0x14c63a981af039a 0x2a1468986990ed5) (w 0x1ccc39b8b970dc6 0x237458081b90faf 0x25bc458843f0a62 0x23bc48c8069042e)))))) (q (q (q (q (q (w 0x245c6d889150b42 0x2d5448881431c06 0x3c405a8d9a80d3 0x30242a78caf1cd6) (w 0x24446d886510616 0x231e43081b916aa 0x41c1bb81e71561 0x1f3c42088c71162)) (q (w 0x50c6d889150372 0x1a44648b551222 0x1f3a463c89710c2 0x115442087ff0366) (w 0x231c46e85311e2a 0x225c0a180691192 0x247c5aa891110c2 0x94c48e800100d3))) (q (q (w 0x247c0d887ce88ab 0x14c643081430002 0x3d3a3e7c1cb1e9d 0x50449848c78a7a) (w 0xc4423682829333 0x3264629446d8c8a 0x18c431680db0682 0x18603a80610a02)) (q (w 0x36e22d841508b1 0x24b420ac2531271 0x19aa54fc50d14b3 0x18c6674b0393ea) (w 0x135c51e876b07ea 0x26d433c4b9b89aa 0x2cb456e49b589a6 0x193c4968661133e)))) (q (q (q (w 0x24e25d3c8a70ba6 0x247c3268c1f136a 0x229c78f864f125a 0x2edc3bd4bad974e) (w 0x165426988d70e02 0x18dc78f891f1272 0x193c496864d1282 0x134c38045958ba6)) (q (w 0x2eb42ca894897e3 0x1dea2cac8a7174e 0x392c5f88737150e 0x18dc48f8b2d15ba) (w 0x19344a08661133e 0x193c49684d30ba6 0x2e0449c89f50602 0x2eb44a4866d11ae))) (q (q (w 0x229a2cac8a70b2a 0x179a2cac5951c0a 0x24b22f3c3b500ea 0x14645818e4f0a26) (w 0x21c41da85e7105e 0x16b4743466d8b2a 0x1c144b08852933f 0xc1c14c8b9903c6)) (q (w 0x16b419f83430c5e 0x14ec6d08850950f 0x2c0c49c85590a46 0x2b7649685191d1e) (w 0xeb43848c670691 0x1f644ef872b11ae 0x43416d881d126a 0x744428880b11da))))) (q (q (q (q (w 0x2e9e0d781c7039e 0x166c5d384c315b9 0x19bc31d86ad1282 0x1654747866b1af6) (w 0x2b7649685191606 0x2e9e58f862f1451 0x2b762718add10e1 0x2b7656e8b551259)) (q (w 0x1b525d6c62d1add 0x25c448f46d58142 0x24e45c18d3b1292 0x314e285864f0b2a) (w 0xd5a633cb81123d 0x24e21abc471094a 0x27d43568ac11426 0x24b456e882f0b2a))) (q (q (w 0x1ab628a8d3b18a6 0x19344fa872f1281 0x247c33689389427 0x25c449c466d8d5a) (w 0x40c2264ac18b2a 0x1c243998a1f1c92 0x11361a087350f5a 0x24b2560cac118cd)) (q (w 0x2c0c4a0872f185e 0x247c56089491756 0x2b7441785950d5a 0x16cc2af8bb69757) (w 0x1cbc5a489410dba 0x2dcc50e832e8b67 0x32a40e68e7307da 0x2d94078810110a2)))) (q (q (q (w 0x16cc66587e11282 0x142c49c892d1426 0x2524356891f1756 0x8fc33688ed1582) (w 0x16ce56e882f0b2a 0x34005813f1629 0x27d4078866d9b36 0x2522356cccb0616)) (q (w 0x1e043b0859116ae 0x250460f86ad17e2 0x20bc2ca891f047e 0x142c496893915ba) (w 0x1ab62d988d713ea 0x32a44768da710e1 0x52c07881010666 0x252433c89690dba))) (q (q (w 0x27d418586ad01c6 0x1d42d988d71996 0x2b744178595123e 0x142c496893909a6) (w 0x19e44c18b488b67 0x79c5d346ad89a6 0x41c6d88941183e 0x24e449684d30b66)) (q (w 0x2b7441785950a16 0x18bc57a45b3923e 0x79c4ce8b1f0f0a 0x247c5818983820e) (w 0x16cc56e882f0b2a 0x292449645959282 0x16cc6bc85b30b2a 0x16ce52d8b7e8b2b))))))) (q (q (q (q (q (q (w 0x28a22cacb810b29 0x292c4b6499d9c4e 0x25b63e987c90e72 0x254412988811259) (w 0x24e42bf8e370b2a 0x27d46a88a6493eb 0x16544a8857f0866 0x105c74749f59272)) (q (w 0x1c2c45385d508e2 0x24b428489410992 0x284e2ca895104a6 0x284c20e8e1518bd) (w 0x94c496850913ea 0x27d649c859512a2 0x27e2509c5c91941 0x105654f8169082a))) (q (q (w 0x15a415684050d29 0x247c4a083db0ad6 0x30a4487836b03be 0xc1c4968c051afa) (w 0xd0c6b082ff0c5e 0x15c1da8939067e 0x1d341e787771c62 0x1f2c4b087d30e72)) (q (w 0x77c5df42ad953e 0x18bc4968d7d18ae 0x250449c89011ac2 0x4ec1878b6711ae) (w 0x71c0a88871055a 0x1f4c39c8415035e 0x2a7c46087cb12c2 0x3d6c57f8a58855b)))) (q (q (q (w 0x2542202ca9f012a 0x9c220ac59504a6 0x3a9462641ff83fe 0x288a2b5c2f71862) (w 0x2ca436f4695881e 0x28a60838cae93f3 0x296661b813b1c61 0x2b0620a8cd31c09)) (q (w 0x354252cca5911ad 0x198a130cc4304c2 0x243c2028261055a 0x2b044a8831511da) (w 0x334c52c833b17ee 0x10146c04261882a 0x254420a892d04c2 0x2b641af42619582))) (q (q (w 0x137c18786bb140a 0x3d6c54f8164855b 0x2b044a88cd3055a 0xab620a892d04c2) (w 0x9841568a9f1c51 0x1122130cac112a2 0x191c5c742ad8b76 0x32ec747435f9836)) (q (w 0x101620a892d0cb2 0x16944a48363048a 0x24e2122c939114e 0x2d8c55c4363880a) (w 0x13dc1308d9a880b 0x32ac27a8939084a 0x197409585330e9e 0x34a2130ce8f0a1a))))) (q (q (q (q (w 0x105449c46bb8c6a 0x986130890f925a 0x39743bb80491749 0x4341808ae094b3) (w 0x6fc3a988e0953f 0xfd42f44ac1835e 0x1b7c297852d0a4e 0x7a4560814f16a6)) (q (w 0x404375843d086e 0x24cc47b807501d6 0x17a610b855d080e 0xcb6127832d08b9) (w 0xcd435182ff1971 0x17ac1f0445d8d76 0x1a8c4b082bd074a 0xcbc35d87331596))) (q (q (w 0x1bac42281df08ba 0x101c10b80750bd2 0x1c042498b9a87c3 0x1d8c51c8b2709de) (w 0x15743ce87a31496 0x126c1fa445d880e 0xfd620384ef0e02 0x1e0438687610659)) (q (w 0xe942f583f50f0a 0xf840f480f108ba 0x22d4375843d086e 0x208c397807501d6) (w 0x24cc47b84070a32 0xcb66d8892f042e 0x258407883f50749 0x2b2c3d4832f139a)))) (q (q (q (w 0x1844422843d05de 0xcb42f480eb0c0e 0x101c2d38933042e 0x79c45a81e903be) (w 0x158c2bf85d90cca 0x2d4a075c23f0896 0x1e4a196c52f1582 0x4b408d83cb181e)) (q (w 0x24e419688451596 0x29dc61282c101e2 0x77c20380eb119a 0x15fc2ec81e7116a) (w 0x8fc22580750ac6 0x12cc64a856681d7 0x2e645938ab50c5a 0x258438487610e02))) (q (q (w 0x1b842968527139a 0x6fc0a78b530dbe 0x23dc49c87c311c2 0x1d420385ad0ac6) (w 0xcb411f8983116a 0x260c45a8075080e 0x2dcc67383ec8583 0xcb62b181cd0726)) (q (w 0x16b475c80eb0cd1 0x14744c188b50ca2 0x12cc22584e30286 0x3ae2038ab5164e) (w 0x1b414486d3014d 0x14ac243870d19b6 0x7a42778acf004e 0x1e943d1845d1472)))))) (q (q (q (q (q (w 0x2c9c55a84b301d6 0x5fc03a84070b5a 0x23dc4998b571262 0x14744c188b50ca2) (w 0x9e22584e30286 0x1d4013845f0ec9 0x9c19688e0804f 0x8fc4c188b50ca2)) (q (w 0x112c27181430a3a 0x9c4dc8938804f 0x8fc4c188b50ac6 0x9c1608844804f) (w 0x1c043168794804f 0x8fc474406d89de 0x211408388b501e2 0x19b2053c8e10202))) (q (q (w 0x19442b1823f0616 0x3dc03a8a8681d7 0x2e645ca8739020a 0x2c342d680750e1a) (w 0xb060dc88648513 0xa2647b89330511 0x233407586a5126d 0x260c45a81430512)) (q (w 0xf54564428981e2 0x233464482150686 0xa24352893701d6 0x22d40a185ad01e2) (w 0x1c3437287391306 0x3ac160814e81d7 0x33c2075c6e500ea 0x231c422421590ea)))) (q (q (q (w 0x2b9c0d781bf1006 0x1b9403a8027029e 0x2112144c0eb1272 0x3c408083d58cfa) (w 0x8fc07589390512 0x3ae2b18983116a 0x41c08083d51169 0xa262b1823f01e2)) (q (w 0x135425984bb0e25 0x1d843808b27156a 0x2d4c36f86e1139a 0xf5603a8407029e) (w 0x23dc1ea81af0429 0x5fc14480271266 0x24e44c188b50742 0x8543e78802842b))) (q (q (w 0x24e414480270a7a 0x33ac0d88864842b 0x1d42d689d3126e 0xa240138215108a) (w 0x1e9403642159272 0x101c2d680eb0f0a 0x1244593406d842a 0x24dc328832c8513)) (q (w 0xa243b187d10cc6 0x148c2978845039a 0x101c2d6823f09de 0x9c4c188b5042a) (w 0x1d437d806d11c2 0x10f46a38bb4804f 0x3c24221406d8aba 0x14ac3168aa68513))))) (q (q (q (q (w 0xb6c574432d9a8e 0x1c3c3ba84bd0386 0x1b41448043065a 0x2c9c55a8acf0966) (w 0x3ac3b287850f4a 0x1d410a8027014e 0x101c2d6893311ee 0x1b61168810804f)) (q (w 0x29e15384af0c09 0x22fa075cc591cfd 0x6e442b42158d4a 0xe6420886a28513) (w 0xa9e338860d0c7a 0xcb66d5862d0815 0x7a42ad89ed0499 0x29921d0c5ad0816))) (q (q (w 0x25f428143d58b5a 0x3c40c143e18f12 0x188c30e8a9d095e 0x39fc5bb8aa90d46) (w 0x22cc31e854d0a8e 0x29e43388b830c1a 0x60e10783e1139a 0x20dc1658d090341)) (q (w 0x188c30e8a9d095e 0x39fc2a38f5f0d46 0x2adc31e854f0732 0x1f843388b830c1a) (w 0x22ac2e98a791166 0xf86225866107ce 0xf8461683251511 0x29e445988a90896)))) (q (q (q (w 0x19841f388ab0ba6 0x10cc02d8c2887c3 0xa241928a8912ea 0x22cc1f088b10a2a) (w 0x22ac45485d314f2 0x22e21f0c66107ce 0x3c5c1face0312e2 0xf8645483e1111a)) (q (w 0x10de4b9896918e9 0x177a21ec42509e9 0x60c58044438de2 0x14542af88571162) (w 0x134c2e98b830ce2 0x22ac4548c4f1166 0x32fc40a866107ce 0x3cb421c8f168307))) (q (q (w 0x133c61e8e7e88bb 0x22dc39f87f505f2 0x22ac45d81370b3e 0x22e4372866107ce) (w 0x140c3c887390306 0x313c45984d308ba 0xf6a22fccbf102a 0xc1c38a837905b2)) (q (w 0x2c3407b8e07067e 0x2bb40a6801b064a 0x87410d845f0512 0x1ce437281831172) (w 0x140c3c883e10e9a 0x22b445d88a908ba 0x19841f388ab1996 0x134c11f8cbf102a)))))))) (q (q (q (q (q (q (w 0x22e20c1cc4f1166 0x3c5c45b820d0b3e 0x4dc0c18e0f1e3e 0x60e45d8c4f1166) (w 0xa9a106c2f306e5 0x2bac6d342898b72 0x22cc2698857054f 0x19841f388ab14f2)) (q (w 0x223465f881500ea 0xa242258c2d0306 0x164412d875c864b 0x32fc40a84d3156e) (w 0x22e42258183111a 0x96e19285c50512 0x1d407581af12c9 0x60c4468cbf102a))) (q (q (w 0x142c2258289185a 0x22a212dc25b1166 0x60c446825b07ea 0x1c520c1c8b51e2e) (w 0x7dc523425b961a 0xc9631d846c8513 0xdce2db81f90c25 0x119c04c802d0409)) (q (w 0x9a452282eb0536 0x15c01181f906e6 0x8161168e230b6e 0x8b417685bd04d1) (w 0x22ac0dc8cb48537 0x1eec1898bbd10ae 0x60c45f805b0092 0x7dc6228c4b102a)))) (q (q (q (w 0x814620822d0536 0x7de0c188bf1dd6 0x19141888d5d16b5 0x8b40fb8a351e06) (w 0x2ef476541f79dd6 0x8c14487bb0626 0x27ac2e18b231182 0x22fc775820503ee)) (q (w 0x852011c22d0306 0x7de4f588c10306 0x8164558a3b06b9 0x241c38c6f029d) (w 0x215a10ac8ad106e 0xe8436c821514f6 0x1c344b089690466 0x1f2c3e485990dca))) (q (q (w 0x198c219843b0fa6 0x81440a807507aa 0x1a8c2dd863d1162 0x7dc4558a9b19fa) (w 0x22342d58d610c1a 0x60c45f88b50046 0x8162d88a9a8047 0x8561418aa11505)) (q (w 0x23042da8a9b1d95 0x22dc0c188bf13d6 0x8c45b8ce30046 0xa2612988b48047) (w 0xf1414dc1f71155 0x143407540238046 0xdce05880d281d7 0xe8672e83250695))))) (q (q (q (q (w 0x22ca0ffc08d03fd 0x4fc12980e90fe2 0xd2427e8055116a 0xc940ff83d90742) (w 0x37dc77d83e5182a 0x3a5c17b859b0fce 0xe8c0fb88ab028e 0x8c45c85a5111a)) (q (w 0x1412074c183117e 0x2daa0ffc8b5185a 0xc962848e7f19fe 0xe860c180e91a4d) (w 0x36e461684171e09 0xe8e45a88b90c0e 0x188435185fd1541 0x30f445b855d0746))) (q (q (w 0x30541d0854f1cfe 0x8c45c82f7195a 0x51c1cc80e9078a 0xe860fb88ab039a) (w 0x22341d1c06f1969 0x74c40a87f50742 0x22ac07481af03a2 0x7de0c188bf03ee)) (q (w 0x1f24192896903fd 0x3a40fb86631a4e 0x8e0c188bf0046 0x3a617b85bd1979) (w 0x3ac0fbc2891165 0x22d2075c183117e 0xa2601188a91c86 0x9c4192c04b0479)))) (q (q (q (w 0xbb42e481f904d2 0x8840308e5a8743 0x136424786fd077a 0x140473f86af041e) (w 0xa2436c8a310a0a 0x380465a801b1056 0x22d427188ad1176 0x25843e986e50e72)) (q (w 0x198c3e489690f96 0x60c45f80231152 0x18842fe83668047 0x18341cc8e7f00c3) (w 0x6bc00289fb1aea 0x22fc67f86630046 0x1614d88b50306 0x8e0c18ced117d))) (q (q (w 0x2dc4110c4171c79 0x8c26485091cfe 0x7dc14d80050b36 0x30f2002c183117e) (w 0x28ec07540238986 0x1440a829b079e 0x1c40db8cb4800b 0x35425180bc81d7)) (q (w 0xe442e582c918b6 0x152459040bd964a 0x195c1ca891b02f6 0x1c34125417b83a2) (w 0x33c20c1c2110e72 0x33c20fbc5590986 0x7de0fb824b8a66 0x263c49785eb031d)))))) (q (q (q (q (q (w 0x186471e42899c1a 0xa6e1e283eb19fa 0x14242ac84a119e1 0x7fa164c5351a96) (w 0x21d44d9836b12ce 0x1b144b483390a72 0x198c28e87d30f92 0x95a0ffc66109c6)) (q (w 0x269c68a800506d6 0x4bc32a84851366 0x51c46681ff1242 0x14e4678412f9046) (w 0x24bc20387dc83ff 0x1a7400286530bd6 0xce429c89b308c6 0x226c33187cb12c2))) (q (q (w 0x24c43668a531242 0x166c2dd85bd1226 0x24ba12bc93114c6 0x258439881ff1c1a) (w 0x144908a410f96 0x3aac0bd87491136 0x95c2bf8913025e 0xbbc50d860a825f)) (q (w 0x1f4c3e48a4b1a0a 0x3aa42ae889b1482 0x233409783d7125e 0x27f2097c257028e) (w 0x24bc44d89130652 0x4bc2ce85a50b46 0x1aa43f2871b04ae 0x35aa097c681079e)))) (q (q (q (w 0x1674497817b83fe 0x19ec0bd43678cf6 0xb2429c833882f7 0x44c08381ee8733) (w 0xfc32b836b000a 0x17e40dc86970d3a 0x265c411833910ca 0x5ec497855d0732)) (q (w 0x1f2437286c51496 0xb2449086630fa6 0xd9c33d88f71266 0x135428f8cf6807f) (w 0x28f40f58317192a 0xe9442989eb14a2 0x248432b836b080e 0x17e46a086970d3a))) (q (q (w 0x1a0447b8cf1091e 0x24bc2ae89130cf6 0x1f2c01f8961139a 0x1f443b187c91496) (w 0xfe0ff83670cc6 0x17e434e85cb0c41 0x33c426185390227 0xfc4988cb70c1a)) (q (w 0xfe09788e102f6 0x182097c7530009 0x186261860d1aea 0xc0411c83b91099) (w 0x7ac1b5898b1bba 0x1c00283e9119a 0x23dc4998e9b05ee 0x1c5a0f7c59d0aba))))) (q (q (q (w 0xbd468282b70772 0x145c988cd05de 0x7bc44d8dfb03c6 0x159c4e180251046) (w 0x1ce436289611496 0x2b6c3e987cb0f92 0x17ac2fe895d0cc6 0x24bc2ce855d1266)) (q (w 0x181c2a98802804b 0x2e4c46682ef1bae 0x37ec4e180051046 0x16742ae8adb0ace) (w 0x25843e986e5125e 0x29043e48a4b0f96 0x329c09741ef9136 0x1ac416988028473))) (q (q (w 0x40c33980b11416 0xc8425888231a2a 0x10044e183050606 0x1464285571bf6) (w 0x17bc11c88cd1726 0x1c3436281ef0d1a 0x24cc44d8a410fa6 0x94497859d11ee)) (q (w 0x156443280611262 0x24e435288e10986 0x1a8452e41ef807e 0x940f782f70c42) (w 0x156443280611262 0x24e435288e10986 0x12ccf1007e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1491011),(2,1474612),(3,106115154387104),(4,207993875794555023565875363844),(7,1671301),(9,1671303),(10,1671315),(11,702641815212294172),(13,153933775577093),(16,51177306242105847302383458256748167174),(17,125907840139433),(18,1026941672057938006),(19,3726629659191426752537),(25,40546078805587566669428981001855697053),(26,990910679572848773),(27,604184865318429938479321612437),(29,59243416400319521383055493),(31,139098959323222),(32,130854166053036),(34,15680047735518695325703),(49,14647043593583743614985),(51,17614360255194815450199046304487841801),(52,76171514015082635653087257),(54,8560329687830308921480),(59,1035953269896061033),(60,110509039476821),(61,689131017068421206),(67,14499438108649850052614),(83,138554371768461),(84,66498779238544706290983045),(85,1121512867729973332),(86,71334740884036637108084869),(90,923325895078477957),(93,1026930677478531177),(94,3914978003728202825894454344351876),(97,5801031609882269859949141830017028),(108,2398324444605855211539),(109,6653432566578965862610439078215684),(110,15384953880132746117139),(112,9187433412445754040470),(113,127008962437301),(115,11437445230550093045801),(116,127007553233065),(117,4464580480333213016081),(118,15680200877151237996552),(133,2048751176628746425861783922286597),(136,20771337599837721755763337266649415684),(137,9335124478968586674367),(138,9150346227178059522133),(151,12953321524),(155,6235476935654773530676),(160,2072663),(163,16980123831),(171,75264044941172009836642377),(176,7416311777694326096007),(181,548888),(184,703177750965524787600768081940),(186,36875853429412795251048468),(187,262474118076966323544475885574),(189,16980418646),(192,250090185208498723104602972189),(193,130870057143776410199203876),(194,47281214791697),(197,3210116313278843166745),(199,3984960646211910934569),(200,9261337509272361509036),(201,89464347903048400192700433),(202,433311053604868139712348897324),(203,127005875388591),(206,5111711971772587458231506138464396),(207,139103859024055),(209,954873083776147561),(213,15504023750),(214,1855533629716447300),(226,106114684526745),(235,9261364524271848161428),(236,567642167764628043597491691458048284762148),(237,20737630312),(238,4464580473187998277668),(246,107598382910851810972770309),(248,10773132750418941878276),(249,6247705145133938837241673724141572),(251,118761551298646),(255,16980353110),(256,487301963811353665401371977905545115148292),(258,127008962519223),(259,1044961021927006341),(262,12483698833),(265,2150190453584585897409895756611588),(266,9003029036947050184876),(271,262460819745340580137078677510),(272,70126184012817029987410121),(273,402911604467305548626650698080924291088388),(288,9150621013826612305993),(290,1134999473396588649),(292,31133049917344037193621529),(293,14832803926),(297,8120885333),(299,1139516816717824086),(301,2150145887743171632728846970822662),(303,9298230997419579539653),(304,138550613057660),(305,309516445693139239664316129348),(306,10331077493571463618580),(313,7969952817076222886035),(314,127558852673729),(317,68623504908040331697814292930874253321),(319,1117018063188598870),(320,14647097636781151133702),(321,12483674284),(324,626464158657258117148145262633),(326,391858249705660436),(327,1031441426146336915),(328,13134550210374361653293),(329,130870204740245898366582796),(332,2150098843603716459575852614696964),(333,569517707740284982382399250592),(339,26297162157933983040741384),(342,128106595147910),(343,11363757328498918924313),(344,10330559509787811454981),(345,9003056068993060732965),(348,126941269622481847775969294),(349,900825486979965000),(351,7674566190327542120582),(352,47283362340889),(357,127557309030589),(358,16040190086),(360,14905446628855839596585),(369,238710573607624723),(378,1396172513494884393),(401,110514207531161),(402,1035927981531652233),(404,125907571695785),(405,125907840344228),(406,3969998169230718453386984154138543687526268969),(407,103366241058964),(414,972865490711109768),(418,30527775292245186672140319),(425,905290051394117656),(426,257522661737839316826474324009),(427,574473095154568256077478568134),(428,124826092160020613624643610),(430,1049465719723843744),(431,604180029024652979030228803717),(433,1135034115059949692),(434,1044961022799421613),(435,1139477233225490518),(439,51177428023221085351112044226535464966),(441,62871706577752443885592718),(446,1387141674538803220),(449,1010191111911895880212456988738),(451,106115557081245),(452,1121517267454238873),(454,126034501659974902867107860),(455,139100905914525),(459,8486457129394494054484),(461,11363757329598631878681),(463,108211478923908868997832777),(464,8486533698288298074281),(465,4464580462741094080529),(466,107598382910852910686052425),(467,1135012671898681519),(468,106115154469041),(471,108211479504873220928626761),(473,3837386685926861103145),(478,262474421489161483201370275844),(479,8560329687830309019817),(481,1031430430359216309),(486,1035953272043544681),(488,3210116310531607797785),(489,8117504253867792375948),(494,1098984424232886429),(503,80273342496835),(505,4464580469338096771097),(507,154485075099686),(508,108311694327940),(509,109411205955716),(510,116008275722372),(511,124804368744580),(513,262470492295739760873408970758),(514,73751596263963080833400956),(517,13134536697924534214661),(520,1071984268623208631),(521,8117504253867792375965),(522,138546787311701),(528,73752998423703006441930885),(531,15369674949),(532,1026937276964864197),(533,107598382910851810972803117),(534,1067478469435760772),(535,1026937276696404100),(536,65289669010057028514816145),(539,1860034479557951543),(542,8117540287063461625989),(545,8818579599613347905704),(547,13423403142),(548,15436669062),(550,255046175499114172394724704281),(551,4827787959666002072814074915397640),(552,112159179702302),(554,7379454282055679541273),(555,106115624190109),(564,13134568225872583925796),(565,9335169481973604876312),(574,11363757328498919055401),(575,16711876777),(576,869295345343234214),(577,69288037731720674820661510648021286918),(580,112709740839044),(581,1261030437329993735),(582,7379508363184359145493),(586,15385052987366054699085),(587,495234352620632607708978675762),(588,139102449573972),(596,7969952822025367494789),(607,472912742265432008751646507028),(613,8560262138234817093768),(621,4501446954581060010003),(622,70126147164368727669645445),(624,8486204891529061244949),(629,900812294652584073),(632,36573843430016363559985183),(634,990910679573102740),(635,9002984002598298919060),(638,6641530511650326749316),(639,108211478896886720404004943),(647,136905574121673),(649,16711852185),(653,16711753881),(656,15385134047211947704346),(664,7379089489385478135833),(671,1139547059999383672),(672,7969952819276588228755),(673,9002984002601856114836),(674,139102986608813),(681,130857722978449),(682,468430991934283783),(688,15436906723),(690,792353564936710433623025090592),(693,127008962519209),(694,2109551357672841624852033526038545),(695,136353670496320),(696,4464580475935166504980),(698,8560329705969767465092),(699,1062977070777794724),(702,1071984270166614182),(708,74957828426544600312111157),(709,69520355926838175625183392),(710,117111478526097),(711,206716307021865),(714,16913473660),(729,8560262142083443458184),(735,1040457422299799716),(736,136903425572948),(741,12819341489),(743,959367338091946117),(749,3948067158065498464297),(750,4706086071084070274140598082797721),(752,16980582601),(753,1012738319093439253098075930628),(754,1031424932129742981),(755,26296830094017161244958745),(760,62871706577752443885592712),(765,869298092913451057),(767,3800421132486070968328),(768,7674714826158011170952),(769,139103052660764),(770,1135037413527748780),(778,13134545706772720951337),(779,15504023687),(781,103916332499109),(783,8560320698774204096645),(787,419244659253953566905695262797196106547206),(788,563009332753899549),(793,257522056942897136030431387656),(815,7563957791726800871560),(827,702597278212522009),(828,1540287703248683081),(842,765078077844845233383405953065),(844,22951977047),(845,255046176679795873351960272937),(846,139104060407996),(847,11363577188362718978073),(851,89464975227449398050234376),(853,954809304853258265),(854,31133049971391630768676889),(856,1787965337157812228),(857,604181237950540141056274514052),(858,15237379929192672763923),(859,1823994134176776196),(860,1842008532686258180),(862,846776246755074181),(863,3837386685926659776550),(864,3514653),(865,1751958533056086060),(866,3547445),(867,106115624206369),(868,126034501461787381667758092),(869,22064925588528413144195092),(871,1121506268646277172),(874,1052281676603528315020660416529),(875,32039854998555396720312336),(876,22951944211),(877,732891939054826197901163962393),(881,3514649),(882,3547417),(884,3416349),(885,31133566403654604560826376),(886,139104663568468),(887,3547421),(889,3514655),(890,3547423),(895,1121515616441270326),(897,391859901187727385),(899,83573018370182),(900,3481897),(901,4464575992130506776617),(902,3547433),(904,1783483730447679532),(908,1878068121400131634),(910,3252549),(911,9003002018649833971859),(915,2531609),(916,1044947826982125741),(920,107598198429891477224464425),(924,3547447),(925,7379400274594278998037),(926,235851083300934),(927,1261048032200433681),(928,7261357684284088551168453196193858),(929,1121502421430075528),(932,139102516412569),(934,3547457),(935,972894631259168916),(936,6653432566578965862614287772098630),(937,12953493664),(938,80273342496875),(939,13691584552),(941,12544348966810663755801),(944,3481929),(945,3514697),(947,1026900988382969956),(948,900800198816596040),(949,14610298737421724516418),(950,954843394345042004),(951,262470492037476332793191841836),(952,864771401797632064),(953,169876224376840),(955,1134987379439861884),(956,207264854761545),(958,2941269),(959,4612172453921891459101),(961,309515538334606165947242061853),(963,57430728741723228793921609),(965,89766579484054497595400233),(967,106115020202144),(969,80273342496854),(971,1040441477367668886),(972,819735405523927094),(973,1035908187637710950),(975,4464580466589988864008),(976,119309965181104),(979,1116949888031694878),(981,3449191),(982,3481959),(985,16980582569),(986,37782141979267693182976025),(987,684627416702812184),(988,8486529200182671515712),(991,657604719426961424),(992,1860053722890649650),(994,3800484190580992712740),(995,36573843258872979374972948),(998,117111478821021),(999,120960775856273),(1002,139102718173332),(1003,3467936037169352932579636176921313463501062169),(1004,2398324456702026702877),(1005,3121473),(1007,959372833770766469),(1009,126034354072493372836585513),(1012,31133566511758590756855849),(1021,9150634525732254580777),(1022,3800421139084684468265),(1027,8449599696438547423365),(1037,139104932954300),(1038,1134992872366907445),(1049,954875284611965093),(1054,1031424932129874068),(1055,1026930674324283433),(1065,107598235323386772274618404),(1070,8449599694788474871961),(1071,80273342496798),(1078,11363649245956488470569),(1081,139103791849648),(1083,1337602078234935316),(1084,1697913690206429225),(1085,51177427936563469212387987540404125700),(1086,815235655193903188),(1087,124808865620169),(1088,125908377215112),(1089,906280312082334367367880622150),(1090,544748932320315260028465684628),(1091,1031445275242807497),(1092,127005338443912),(1093,923324245609709713),(1098,51177427936563469212387987541813526534),(1105,1121515067223236774),(1111,8449581680390435315848),(1118,121508921057344),(1122,16778797231),(1129,106115154485383),(1133,100616455241875),(1144,16644669560),(1146,1261043631872221204),(1148,887309742174822532),(1150,9150409303414520447096),(1152,1396151622304153631),(1153,7870337527507329603326250598998020),(1154,93997782959210404992327709),(1155,93997782959226897801060393),(1157,1116972980930379896),(1159,16913170556),(1172,106115490046112),(1178,93091014645392451370721300),(1182,74961850249151015686406264),(1186,684615316571127832),(1190,100617462055062),(1191,1044953874296258756),(1193,99517413433477),(1194,104465887043734),(1195,846776247090651269),(1196,22951944277),(1197,6383316631413488566420),(1198,12953575596),(1199,309511307094196964754687467540),(1200,3416421),(1201,27716673606),(1202,391851652635893768),(1204,3383639),(1205,2810185),(1206,13909313462567795351590),(1207,3837386685926659776553),(1208,463918595274367017),(1209,3383607),(1210,2287643984012358393864),(1211,2287643992258695602196),(1212,3136239256746529644569),(1213,3416445),(1215,1400686560898859058),(1216,8117288054694178078860),(1217,3726625148993387438105),(1218,18858303570),(1219,2213857015963857395732),(1220,22951944243),(1221,170428463505461),(1222,3800421132487614677033),(1224,1387177408666705956),(1225,26297272838398426908868639),(1226,11363757329598631878676),(1227,120959769247897),(1228,16980426854),(1229,9002880402215824334996),(1230,257522056684620191652699734036),(1231,89464237222577361335427080),(1232,13208364209916567396422),(1233,119307280253000),(1234,119305065267224),(1236,4706086069875033720009534223843460),(1237,1535784103621312585),(1238,2793793),(1239,977373488384475176),(1240,16980582593),(1242,3800421139085892550676),(1243,3800421137435417001991),(1245,139104932921560),(1246,1130509071734243476),(1247,19647073949299154459271185),(1248,119307279958088),(1250,3800484190580791386150),(1251,2548021),(1252,16779108542),(1253,136903694819497),(1254,3416405),(1255,73753182891143743537709225),(1256,11400380605617169367072),(1257,16980582616),(1258,1098995421161300169),(1259,119307279859742),(1260,8560262142083443753095),(1261,7969952794534355206277),(1262,37782732284096247601995805),(1263,160950945671151468505186172948),(1264,16711876809),(1265,689132662241525788),(1266,106115355779241),(1267,8117540287063462060180),(1268,66498890009041004088467476),(1271,7564011842069356322970),(1272,69518990556984911287722009),(1273,4464580470439084851220),(1274,1135017615338299447),(1275,139103590645948),(1276,1265619802891370516),(1279,16980123837),(1280,1103491867922202676),(1281,1098981675319402643),(1282,117110606307475),(1283,106115624304809),(1284,7047480494406002516116),(1286,584377824689800799288105926788),(1287,544992183452082217),(1288,4464580473187864035348),(1289,1031430429688012966),(1290,855784545856987271),(1291,130857454837965),(1292,10330505479785952739345),(1294,105015844151461),(1295,3416373),(1296,139102986543292),(1297,93393320049403090404974596),(1298,7084207323526202368121),(1299,6198808653876867432469),(1300,391859900382445593),(1301,3210116307782828728345),(1302,257522057164249056065618214932),(1303,4464580469338163879961),(1304,227054990057510),(1305,99135754586070623149301765),(1306,12819292332),(1307,128150748948012475185659933),(1308,3514709),(1310,886464203882927368394676707396),(1311,88520954396736),(1312,206716307038249),(1313,188023401275399),(1316,16711876821),(1317,3383655),(1318,2941285),(1319,972894631259349152),(1320,15384967400829514850324),(1321,16980287676),(1322,1040442026653720711),(1323,450657326871423860490423754777),(1324,41874596825417608340495592820216725628),(1325,118761216057504),(1326,106115624149152),(1327,26296350424614854323281940),(1328,905329639316308104),(1330,66527433515078),(1331,26297272838395678129823769),(1332,8560262144832491298952),(1333,16711852233),(1334,900803498021822473),(1335,487301963811353673864738312059618219671556),(1336,544992735355453495),(1337,139100905971886),(1338,1387141674270367780),(1339,1121496924677243028),(1340,16712007893),(1341,1261024940040331272),(1342,120960776151185),(1343,62871706505693199774892168),(1344,1071961177201098902),(1345,9224471039422762541239),(1346,3514711),(1348,3210116313280856645670),(1349,126034243319974085320417305),(1350,100616858050710),(1351,107598124629397786098835497),(1352,106115154313373),(1353,1040457421427237033),(1354,8412616123095850721344),(1355,136904768790744),(1356,869299193499615293),(1357,127558852550839),(1358,130857454665901),(1359,255046176605986373561292759069),(1361,127558852616368),(1362,391851654179627046),(1363,12544240884268099321929),(1364,810733700538114069),(1365,16712007861),(1366,117111142981785),(1367,12618644930137408454743),(1368,2213847999418753818644),(1369,9298230997419579277484),(1370,99135643779503741924089881),(1372,1098981675453816996),(1373,1044945627623137416),(1374,15975348768584749072392),(1375,896316943107244164),(1377,1026930671908069381),(1378,1040432131183157383),(1379,1071984270166999240),(1381,103915996954781),(1382,1139538264443338916),(1383,12544348975607361216585),(1384,9002880402216092803241),(1385,9150485859658302169097),(1386,139104932602047),(1387,7379454324941129851014),(1388,1098977826827509908),(1389,544994935452770340),(1391,756683907134595081),(1392,31133566403653505653219348),(1393,127006546518121),(1394,1035927981732978822),(1396,31433842382079912250122248),(1397,154487222845510),(1398,3210116313278843133972),(1399,3210102802481504731174),(1400,112163541794948),(1401,3991977687542609296293890848450006720660520964),(1403,255046176679795866753950859272),(1404,3394583760613008416788),(1405,27808430166941764950327304),(1406,648565628093014025),(1408,1396151622304055327),(1410,16980492478),(1411,1121515067424563350),(1412,170427993727014),(1413,1265568125979082825),(1415,14905446623357811671084),(1416,89464237222577360865640456),(1417,62870636653085369849487502),(1418,1098978926540275860),(1419,9003002017000365522965),(1420,9224471039422963835027),(1421,954848893111279751),(1422,2398315440155648008200),(1423,30528992889953937791459348),(1426,106115557138606),(1429,106115154460822),(1430,16712007833),(1431,279256165937225748),(1432,959366238379032733),(1433,8744747601617900642452),(1434,9002880407164230738089),(1435,130857454641328),(1436,1368207),(1437,869299193835159697),(1438,51509734935509093791522633484526100501),(1439,12544348967910376710164),(1440,12544348967910376710169),(1441,188022327394323),(1442,71939646596776408078729384),(1443,7221379655909367276171702131302441),(1444,10330559527381406916633),(1445,10330505479787026571289),(1446,12544348966810663755796),(1447,7969898772232433442952),(1448,2150128559605231334346751075393563),(1449,27808430103891370167140360),(1450,2040021),(1452,10201784453),(1454,25692699239100777366757384),(1455,50583374045204),(1456,1121513419298078877),(1457,869298644079460476),(1458,30528587061584315375886356),(1460,56826376431345253139759244),(1462,841868142865338988141386137620),(1463,693321382779867158128326074393),(1464,127007351972033),(1466,106114684666013),(1468,109413689344135),(1469,614092010897345138692159750264),(1470,9298028307393566179382),(1471,1044953874296242312),(1472,2040009),(1473,16711999704),(1474,108202661339699891323461673),(1475,792717656788680840),(1476,972869339471618183),(1477,2535563671855448907461402672087084),(1478,3800443658184346378260),(1480,136347764326487),(1481,106115154485408),(1482,14905446628856175190060),(1483,15385147564608570695757),(1484,89464348029149190027550728),(1486,8523265057399156080809),(1487,586853704731496090487578239174),(1488,1121524414547656776),(1489,69520245214845787398537369),(1490,6752301057431852613767),(1492,3481957),(1494,15827752322189144653844),(1495,8486371569251938271392),(1496,3210003713942310035476),(1497,124830741496164911380095017),(1500,25300754502),(1501,869298094457749649),(1502,106115154460838),(1504,103366240837765),(1505,1035937873579024425),(1506,25692699261630871540932613),(1507,13872852346926061133848),(1508,36573843348953220205944861),(1509,1044962122310688903),(1510,16980123829),(1511,1035953266741813289),(1512,1071983718196297894),(1513,124807187701924),(1514,73752444949314405024342149),(1515,9150490359409638965264),(1516,130857253281968),(1517,386578382959305066761281567924922548912145),(1518,134706147893431),(1519,139102449238040),(1520,16980279380),(1521,79169199546393),(1522,108202919607636519171989542),(1523,9224227821401236897926),(1524,20871848040),(1525,1396151622304178207),(1526,100617462079638),(1527,105562780213273),(1528,12544240881519320178708),(1529,815235655193903190),(1530,70126220906302428157116551),(1532,824258248953766023),(1533,792721505079361672),(1534,37782068178761906154315796),(1535,13208332683068834390054),(1536,106115154485398),(1537,824242854582845526),(1538,959370086871089305),(1539,1031430430090764457),(1540,16711876789),(1541,1040450274668380295),(1542,453139858071396603970599354503),(1543,104465887043719),(1544,6896593732291355463455466140115026),(1545,12544348966810663952413),(1546,1135011022027219100),(1547,15973466291),(1548,14832345172),(1550,13873086560494963662889),(1552,11363487112520941248532),(1553,125355601207437),(1554,1121499673590669476),(1555,100617260728470),(1557,1540287703248609299),(1561,1788117074393505796),(1562,1396172513025105961),(1563,9002835366219214913669),(1564,5030423856781230768170589231456276),(1565,8412670170691841892436),(1566,1031438677635891369),(1567,900819985864597567),(1569,9298185943824139755625),(1571,31132533327436932286980103),(1572,2398346975800010727444),(1576,127008761110697),(1578,8560226109437932413064),(1579,972894630655205523),(1580,118761551667360),(1581,7047444454062500708488),(1582,1098981675319574661),(1584,102762421323924269040902169),(1585,16711983305),(1586,14942159953224739758086),(1588,4706014257261873500687430625394825),(1589,6936696433976968110220),(1590,1139548161054572749),(1592,11363757328497979400217),(1593,1261054627055607827),(1595,27808430076882417256439828),(1596,170158797070203461017491916287379673071620),(1597,7969817696441138839687),(1598,125907840344240),(1599,73752592536779443454517405),(1600,1035937876733272169),(1601,13691781184),(1603,1396146124410396679),(1605,1873554075674099785),(1606,66497856892333821558669452),(1608,16980025517),(1609,9002984002600916123795),(1611,107598382910851807147368453),(1613,1098981675453816980),(1614,18858303573),(1615,3800484172986658922525),(1616,8560320680630919962790),(1617,869298644213735593),(1618,36573843348953219870400532),(1620,869298644079050780),(1621,1031443076219510932),(1622,106115490046128),(1623,391859898973102100),(1624,1031434828875595929),(1625,18858582120),(1626,544992731664162824),(1627,16980435134),(1629,1099005318041018569),(1630,127558852673712),(1632,120959769223321),(1633,1099005318041084109),(1634,100617462005910),(1635,139104194322604),(1636,120960775823505),(1638,810733705035423879),(1640,119688268305299409180672066),(1642,8523251546600273993878),(1643,7121298993149788815517),(1646,2150098842696874520912291057254404),(1647,76170185763930494244798588),(1648,869299194305110195),(1649,15504023752),(1650,127558852591782),(1651,12953534641),(1652,106115154485414),(1653,4464580457792821952520),(1655,950370032562618505),(1656,1671254),(1657,869299194304897169),(1658,65289853509026811628535944),(1660,6896281736338326593711902633959430),(1661,31435023117832310411698184),(1662,15973490865),(1664,108202919607636519910301769),(1665,959372835784401053),(1667,10330307299411780313096),(1668,105015240130715),(1669,112710479192197),(1670,604183655912936430039030988932),(1671,7822243730107432730708),(1672,4645231414632768847609615416197288),(1673,119996218156275477900427289),(1674,810733705034907669),(1675,139102449369128),(1676,73752887684684622807498900),(1677,1062977070778040533),(1678,4612077878327770497053),(1679,19647073881740212246355976),(1680,69519986937908557700579462),(1681,27808430076882417256472601),(1682,14610298723676822274079),(1685,12953395357),(1686,106115489857681),(1687,106115489988761),(1688,959376134184804486),(1689,139104865648760),(1690,14228750420),(1691,121510330433576),(1692,860288146155643045),(1693,136905573990601),(1694,2941209),(1695,954862087519248519),(1696,16980287693),(1697,31133566489232894025154598),(1698,10330415388002196004872),(1699,107599010100150317097787465),(1700,136354274648184),(1702,421967749342159459622661963987299036446724),(1703,9298194951023394496617),(1704,9298194966416557285481),(1706,7969808679346279424133),(1707,207263780757542),(1709,5608458752490387791896),(1711,12483518615),(1712,66527433515093),(1713,1139548161054310561),(1715,16980582553),(1717,139105000005852),(1718,16712106137),(1721,102816619528358),(1722,15503728817),(1724,16711983320),(1725,16711983257),(1726,959366238378950809),(1731,136904567357641),(1734,15385134050510213890067),(1740,1022438075987951764),(1746,886422498857074000056566865993),(1747,1261043631872221192),(1748,188023401275465),(1749,6936846554941240811728777723265028),(1750,7969952794534355320979),(1751,9039940530147129966760),(1752,2040037),(1756,4058752127208774099014),(1757,16712106185),(1758,12654934865557425012774),(1759,869291495843684413),(1760,31133566480230643780583444),(1761,9150292209824074612856),(1763,1035925232349929606),(1765,129757942980784),(1766,15637946545),(1768,1031423832416821381),(1769,252559716987521837668862312452),(1770,1261024939771830280),(1771,1261030437732687889),(1773,3088695),(1774,1387141674270367764),(1775,2213848007115335213076),(1777,1031424932129833108),(1778,106115624206489),(1779,1261037034802487321),(1780,2150145887743171664255145149112326),(1781,8781695141205171814550),(1786,990909030104211609),(1787,1044961021121634473),(1788,27649843304),(1789,1026913079789002789),(1790,15237573608719084118071),(1791,8117540287063193264261),(1792,544992731664162836),(1793,2040039),(1794,16712106153),(1795,178283314408939000453610389508),(1797,16711590057),(1798,16980418780),(1799,16711983273),(1804,11363433064927097757716),(1807,15504023718),(1808,99135754523020228232028167),(1810,2150190453584401461496005454520324),(1813,11363577191111095369757),(1814,1031423831812767891),(1815,8818611126460476784800),(1817,206716306792489),(1820,124833028351989302738477094),(1821,13691453464),(1822,8560325196876743254212),(1825,227054990114871),(1828,11363649242107862130708),(1829,28790415445),(1830,20871569493),(1834,5071179339308647699668153648078982),(1836,7822122094977765023765),(1839,16711590041),(1840,954848886466486293),(1841,8560104494653659848837),(1844,864795044384989340),(1845,13691846728),(1847,66498890031625530464845957),(1848,1022421581635739802),(1851,10921269719486788083750),(1852,36573843380487762640928788),(1853,106113676853272),(1854,544992185599729705),(1857,544992733677674549),(1858,1950091627557322772),(1863,16913105020),(1866,127006881947814),(1867,106115154387101),(1868,106115691421877),(1869,106115020169376),(1870,136904834859108),(1873,7121294493398921978023),(1880,9298203975272059502796),(1881,69520355926840925008314536),(1883,1540278906820042759),(1887,129755862401193),(1888,864774699728445464),(1891,905307647808536712),(1896,4464580457243334615060),(1898,1031427681043259561),(1902,139101979713705),(1904,13691486236),(1907,6678405983748827086872),(1910,130855374028969),(1913,1265544484197007380),(1917,106115691372716),(1919,1040432131384615062),(1922,8486475165788605546665),(1923,31435281412784490321313800),(1924,15089819494548301324294),(1928,6973414252595284164628),(1929,869299194305134752),(1930,12953510045),(1932,15348159483824466067464),(1933,9150287705672744869909),(1934,8560158547195238596744),(1935,16711753897),(1936,9335178535359059845303),(1938,57128497286855859746668680),(1939,7969916788280344510597),(1940,3800484193329906098249),(1947,70126183976781635092807814),(1948,1044962122311000230),(1954,136354274189432),(1955,9150557952439397621880),(1956,1117011465380962424),(1958,37782068178762455910129684),(1961,1116958682648141879),(1964,16711491737),(1966,815247201072816281),(1970,14832345235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756145 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2652030c49f19e1 0x14ec67841ef821a 0x24840f788450473 0x198c3e986c50496) (w 0x24c400288cd0b3a 0x1840748e9b000e 0x43473c40619272 0x8e62918239108a)) (q (w 0x37ec11c824b1241 0x24bc012806104fe 0xfc49c86a511c2 0x1a94470812f0cc2) (w 0x31f2012c03f1272 0x12030c32b1cee 0x111a11cc753141e 0x35d40d5861717b2))) (q (q (w 0x8e4498824b8c1a 0x157c2d88b448473 0xe844ae42b78c1a 0x226c2b58a5d078e) (w 0x2e8a11cc33b0472 0x33aa164c3eb0752 0xbec401806f030a 0xe1c25b8194830b)) (q (w 0x14ac29285850b0e 0x304c2748e25108a 0x18bc31881e103ca 0xdac50883210d3e) (w 0x208c083818507d2 0x1b144e68a4b0592 0x16943e987cb0f92 0x1444d89311482)))) (q (q (q (w 0x2e4c1e28007040a 0x23dc4998239119a 0x33c42fa857a832b 0x181c351863d084e) (w 0x7840f28e250b0a 0x2844190862f03be 0x169432c88f71266 0x36642618d108473)) (q (w 0x345429b842719e2 0x2a6411c42d381e2 0x1b1452582d3030a 0x169441187d30f92) (w 0x1449882c91482 0x61644d8b93040a 0x1a9a11ccb091199 0xb4e16782fb15fa))) (q (q (w 0x654490850d03ed 0x24e435288e1004a 0x2c9400241f7807e 0xb4c11c83e905df) (w 0x1f4c10b87390e1a 0x226c0c28a41119a 0x24c441181951242 0x8c67841858496)) (q (w 0x8e308818505ee 0x172431082e50309 0x33c42618a170bea 0x376c52040238046) (w 0x226c15b893105ea 0x3ac4014185919a 0x189448984cf0b46 0x15ac2e48df71262))))) (q (q (q (q (w 0x219467385f7030a 0xf1c1e283c112ba 0x7dc4118023075a 0x24e435288e1004a) (w 0xd9c12b4023807e 0x6bc0808e01004b 0x74441181cd108a 0x17e4678403f8046)) (q (w 0x28bc00283950d3a 0x208c0e68845035e 0x248429a802303a2 0x348a012c025007e) (w 0x80c13f403f8a5e 0xbfc32e833115a2 0x25cc1cd833f000a 0x52436f86dd143e))) (q (q (w 0xfc49086611c02 0x13242dd8274830b 0x25741ef8184832b 0x21141d683c5119a) (w 0xf3c51f8823039a 0x8c0d780251272 0x1bc13f8cb4830b 0x266c197889b0406)) (q (w 0x6140788d150cba 0x2574466803f1242 0xeb41ef83c7078a 0x28fc41181af0cc2) (w 0x200c0e68845079e 0x8c012893903a6 0x13d420b8cf0807f 0x3aa0c2c5090a96)))) (q (q (q (w 0x6140fbc9130b46 0x211407881011242 0x21940e98803039a 0x8c1e78a3f1046) (w 0xa0c6038004830b 0x287c6fb83290736 0x167436f889b125e 0x38040a4859b0b4a)) (q (w 0x6140e68845035e 0x21940e9880303ee 0x8c1e78a3f1046 0x3c12012c0251272) (w 0x28436441858992 0x17bc14881e305ae 0x169465a423992c2 0x95e411889b00de))) (q (q (w 0x33c4253854f0309 0x6bc12b82f71d7e 0x74c40183cf147e 0x33aa148c57f0046) (w 0xbdc6568ca31a2a 0x244c2d1807104ae 0x6bc01288cd0522 0xf3c51f8823039a)) (q (w 0x9601181d31006 0x129c01384f31241 0x3a43108cf11136 0x153c48986350c7e) (w 0x1a8c49785510a96 0x18346ba824b032a 0x208c01f80251262 0x9601183cf147e)))))) (q (q (q (q (q (w 0x33c42a8854b0225 0x1f1a01fccb70c1a 0x24c41b3817b1bf6 0x21140868023007e) (w 0x172c5828611071e 0x146a089210d3a 0x19ec2fc86970cae 0x238435289390a72)) (q (w 0x1b146ee40e9804a 0x268450a87b1119a 0x5ec49784330892 0x8c01f893106ce) (w 0x9447086a51272 0x244c2038bc88227 0xbe40ea81130646 0xe3c422810d01d2))) (q (q (w 0x2c1400286070c22 0x24841b585cb0cae 0x17e46a0869d0d2e 0x5ec497867b0a72) (w 0x8c01f893106ce 0x9447086a51272 0xdd44e8831a81d3 0x3a467841138602)) (q (w 0x24e476e8cf081d3 0x1401288e10d4a 0x95c278889a84af 0x8c01f893106ce) (w 0x2384352893910ca 0x29cc6b14257804a 0x95c4668cc70c22 0x8c00286571922)))) (q (q (q (w 0x238435289390cf6 0x31b46784257804a 0x3292148c67b0a96 0x8c01f893106ce) (w 0x9447086a51272 0x244c203892104ae 0x1a9449c817b125e 0x5ee490802511c2)) (q (w 0x188475f86a10885 0xe3c422810d02f6 0x33c42fc869d06d6 0x18ec32a89210aa2) (w 0x8c01f81ff0522 0x9447086a51272 0x38aa0bdc25701d2 0xfc498836703b6))) (q (q (w 0x238435289390046 0x76e12b8301004a 0x71c411897910c9 0x9447081db108a) (w 0x33c20edc2570046 0x23340ed89211a82 0x2384352893902f6 0x7dc401417b804a)) (q (w 0x72c776882310ca 0xa24734889b038e 0x76c490853514a6 0x9dc3088cc7119a) (w 0x3a412b831502f6 0x1a9449c803f1262 0x8e011802511c2 0x248201fc3950009))))) (q (q (q (q (w 0x47c52c40e9804e 0x197441e85cf080a 0x28c20bdcc0713ca 0x198c50987c9041e) (w 0x1ddc08f8e2c83b7 0x81c65082710096 0x301c4f281db0b36 0x337a0edc14103fa)) (q (w 0x1974592899b140a 0x11942308c9283ef 0x2342cb87771a62 0x7dc44482290c1e) (w 0x354462182f714aa 0x202a0ffc65d0b36 0x16c0498cb5037a 0x27d212bc5c31e3a))) (q (q (w 0x2b4424042898282 0xa2446b865d0616 0x235a144c1411292 0x5040fe81db02f6) (w 0x353c21c8a6482f7 0x252414481db923e 0x16dc65042898282 0xade0ff86628523)) (q (w 0x7da148c2910511 0x21c2169c22f0452 0x2b445ce42d79da2 0xb5c42842e58616) (w 0x266c181c0f10262 0x1974169829103fe 0xc8e0a08261105e 0x3f448f806b0295)))) (q (q (q (w 0x6bc1f18ca904ae 0xeb40218dd30036 0x29c42828a310db2 0x20bc2bf823f121a) (w 0xaac16f896904c2 0x1f24372832304fa 0xb9446b82b70fa6 0x1974169829103fe)) (q (w 0x355c15b406b8282 0x1ac1448141041e 0x8ac0fb417b82f6 0xa240bd88d7044a) (w 0x1dda035c14100d6 0xc2c32e8c5d11a6 0x5ee46b8b25140a 0x9ca0fbcce911ad))) (q (q (w 0x247c5be813f0a12 0x1f4c386824d00ea 0x7dc10782310cc6 0xcd40ef824502f6) (w 0x235c32e830b01e2 0x5ee4538261105e 0xb5a0fbc11f19bd 0x984417824502f6)) (q (w 0x5ee46b8d0310a2 0x5ee0bd859512a1 0x20ba0ffc1b110e1 0x2f2118c2610606) (w 0x202c02d8c5b0062 0xe4c6598dd7029a 0x32a40d883df16c6 0xcd44388261105e))))))) (q (q (q (q (q (q (w 0x914453865d0666 0xcfa05ec2450462 0x2f417f8be9075a 0x21c205ec17b048a) (w 0x74c59d423194f6 0x984417806f1016 0x163c3e986e50462 0x27d44a483631282)) (q (w 0x98441780bd114e 0x7fc65a417b82f6 0x247c130882f00ea 0x5ee12288a702f6) (w 0x6bc0e483a31015 0x4c4199830d1e26 0x2f40bd8ca910a2 0x98441788a70cba))) (q (q (w 0x16c41b240bd848a 0x18e458a417b8abe 0x8c61b0828283ff 0x320a122c4cf01a9) (w 0x10f212bc6591986 0x26f400242738a66 0x5640aa835e84fb 0xc2466e41558cba)) (q (w 0xa461858d7c8513 0x18ec5ee82c71ca9 0x228c337813d0c6a 0xaae1e28b070cd6) (w 0xaaa15bc6611345 0xaae15b866f0ba6 0x2a7c18f8ac31445 0x79c420848d0702)))) (q (q (q (w 0x71448f89110602 0x274c328864f1402 0xaac464866b1b9a 0x174c2e28897122a) (w 0x19845c1866f122e 0x2b82155c51b056e 0xade1808e490d2a 0x29843a182c30c35)) (q (w 0xfb41ad82cb08de 0x174417b89cb07d6 0x2c14717881a8587 0x1132169cad513fe) (w 0xf142c542d7842e 0x292448842e5982a 0xc8e6d888248607 0xc0410b89070681))) (q (q (w 0xcc660a858a8653 0x2a444948a9b05c9 0x207c4d289e085cb 0x1345bf43398cc2) (w 0x1362648a5b0892 0x156454b83571706 0xd7e28a85d10992 0x2444489849708a9)) (q (w 0xd7e180833906be 0xd7c271850b0605 0xd7c53582ab025e 0xcc2181c2ab025e) (w 0x24a400383c51c06 0xb4e46482d31522 0xb0c2e885e105c9 0x156402683568587))))) (q (q (q (q (w 0x1bfc264819518c6 0x2d5416985d10586 0xb0e09783150606 0x31c20a2c1b70289) (w 0x153c33742d383ce 0x73442042e58ba6 0x244429889128607 0x2322181c3030a16)) (q (w 0x244408382b71b5e 0x2454335863b0c9e 0x2e0c33789170b8a 0xb0c17288970606) (w 0xb963188af88587 0xb0a181ce031261 0x36bc40b42c39702 0x2094413863b0652))) (q (q (w 0x20846d88e030cd2 0x204c40f85d114d6 0xaac161881f1e3e 0xca62e88aaa8587) (w 0xca40024331903e 0x2f34702806886af 0x14198865106ae 0x244a034c2ab0586)) (q (w 0xb0c00280690652 0xb0e18082d680d3 0x4ac16bc53313cd 0x3c414643298a2e) (w 0xa36299841709ea 0x3632198cea31941 0x12c2394357860a 0x170c036435f80b2)))) (q (q (q (w 0xd966708eb286c7 0x35121b3c4ab0c09 0x2aa472c438f80de 0xbc43944395800a) (w 0x11d40ca84488733 0x106c005802b0992 0x22642d589228743 0xe84195827f04a6)) (q (w 0x79c742427f8b36 0x226449187d30702 0xe5412986631086 0xe8419543a9862a) (w 0x9fc01183a90b8e 0x2341b18f3684ff 0xd8e20d800b0baa 0x13241b18f1504fd))) (q (q (w 0x208a13fc147121e 0x3c9a1a9c82106a6 0x145c0458b7f055a 0x2002156c41b0016) (w 0x94c44c88631bae 0x145ac8c0086c7 0x9fe156835304fe 0x14cc7378b710891)) (q (w 0x2c264827f0a12 0x210a13fc069001e 0x372a1d0c84504a6 0x94c69a43d58b8e) (w 0x379c00243d799e2 0x1f4c5d7885f0dca 0x50c04b8a4103a6 0x74416440978f36)))))) (q (q (q (q (q (w 0x11cc3ab80971c76 0x6541fc83fb030a 0xf1400980151dc2 0x2e4c00240978992) (w 0x12c024834e830b 0x1f3428480968593 0xb5a04bc27f07ae 0x94c49242d78a12)) (q (w 0xb5c0ca83d99262 0x142467a43df81be 0x15c024819507b2 0xf7e26483df0912) (w 0x37c27e88d3027d 0x1f3452782d703a2 0x375c40143e18a12 0xd8e1b188651136))) (q (q (w 0x921f1c2fb0c01 0x1f44331839700f2 0x1e62bf83630dc6 0x1241a983e314c2) (w 0x132409e8055009e 0xe5e1d4802286c7 0x2e4c63e800500ee 0x1e40e982fb1116)) (q (w 0xea62bf8147121e 0x1c75f854f173d 0xea417b85d5187a 0x4ec07280df06a6) (w 0x15fc1b184890892 0xd8e1f084c907be 0xe662ea83991519 0x30040028f15072d)))) (q (q (q (w 0x1dc63e8147121e 0xbec03c439798fa 0xd8c1cc83d9072e 0x2dc414d407996e2) (w 0x74428b8997094a 0x1e6264807906a6 0x275411d82c717b9 0x137c1cc8b7106a2)) (q (w 0x300409a8ccd0626 0x293c16b81d1078a 0xd8c03c85090f9a 0x32d203cc27f012e) (w 0x207c44b8c8114da 0x2b4477d8b34812f 0xfcc002830b0cba 0x25c17b8c3d079a))) (q (q (w 0x7340e9881f1082 0x25e26181af03a2 0xef469681031e21 0x262436c85050ffe) (w 0x1b944b48dd70d32 0x320452087d30f92 0x1440f8007112e 0x25c62c8b930a1a)) (q (w 0x123c4898919122e 0x2c5c1c6409790c2 0x17ac216863f0f96 0x2f7431086a30cc6) (w 0x35d444b8915107e 0xf140038ce30c1a 0x14cc2618b93000a 0x29b45718cb484ff))))) (q (q (q (q (w 0x31a214dc81f112e 0x16f43cb806d045a 0x7440e9829b05ee 0x9fe04b827f035e) (w 0xa0a04bc079012d 0x188433f82330bfa 0x18346ba86a31502 0x14342618b59078a)) (q (w 0x25c03c827f18b2 0x2d643cb829a86c7 0xd8c0d781d103a6 0x39ac03c827f012e) (w 0x94c489409780f2 0x1e603c80971222 0xfaa04bc35d1535 0x340c002427f878a))) (q (q (w 0xcc61988ed48537 0x24e4487806b0179 0x2f6130882e80d7 0xf945038d751b8d) (w 0xe545584261977a 0x2ac410435d862a 0xe3603a8b1c86c7 0x1a720abc1571221)) (q (w 0x260c48943978a7a 0x345c4978bdf1242 0x79c50f81d88733 0x2ad4784838283b3) (w 0x18b44ce43839c42 0x2aac00243a9963e 0x55e0ab892087bf 0x2ea43968bad151d)))) (q (q (q (w 0xe040868a370642 0x16ca1f0c52f03ce 0x3bcc47a43e78992 0x101656581a487eb) (w 0x101c2d681e70751 0x106e53589148753 0x10b626989851691 0xcda21ec2a50c09)) (q (w 0xaba223c30f023e 0xddc6ee444d8d8a 0x1176596882288ab 0x208222fcc090009) (w 0xd0a230cb2d14f2 0xcec001833f0512 0x60c643836e88c7 0xcec00187390d8a))) (q (q (w 0x31e20c1c1e70602 0xdbe19d800306fe 0x3a6459d44658632 0x2f2c5fa44679a5a) (w 0x225c203889888db 0x11ce00783fc88df 0x257a074c0e9125d 0x6e44ba41018202)) (q (w 0x12164b9846288eb 0x226a239c01308e5 0xd02243c89914ce 0xc0439c86c508ca) (w 0x124603488dc88cb 0x2cf436581e51865 0x25a419d80030e22 0xc044b983410422)))))))) (q (q (q (q (q (q (q (w 0x125e0d889868927 0x210c431849b8702 0x124a1cac315072a 0x1c7a249c30108fa) (w 0x2cfc20a44af8a6e 0x1a1c1d244b38002 0x1e2418b89610e32 0x26d42818f290f8a)) (q (w 0x22742cd855d08de 0x14646b6864d0cde 0x42ca84d309c6 0x380c44f84390896) (w 0x2e3218bc51908be 0x42ca84b78a5e 0x12ee0838e03113e 0x148c37287cf04c9))) (q (q (w 0x20d42818b8d0f22 0x10e422584d30976 0x12ee0838e03113e 0x2a4442a81b91121) (w 0x112c13281490396 0x134c28187910dca 0x996701889f0872 0x2b5c15f80b10ead)) (q (w 0x303c2a6854f0fe6 0x2b644488a350e7e 0x30241ee8a770616 0x3c408380050ca2) (w 0x140c3c886e504ca 0x227c21c844b09a6 0x1e1a132c8131c06 0xf761e286a30c82)))) (q (q (q (w 0x1ec4002844d1069 0x340417f830b070e 0xf7430384430c22 0xd9444f855d00d2) (w 0x26c44538e03078a 0xe4e1c98004870f 0x102439686c31205 0x26d4725821b08de)) (q (w 0x41c1b8837f15de 0x345c24384d3082a 0xc0422588a11132 0x121bfc89b0872) (w 0x2d541bf43dd88ce 0x1a4701889f06ff 0x6bc0c588988887 0x110c002875316aa))) (q (q (w 0x227c034889b0872 0xdfc002418b9c06 0x62c41a81cd0ea6 0x62e0348e03113e) (w 0x36c444e859f070d 0x380c44f818b111e 0x22620c5c89b00d2 0x62c4098513062e)) (q (w 0x7ca0c5c0691136 0x226a0f9c6b70df2 0xbec2f8437f8282 0x34dc2ac41c98392) (w 0x22940758854870f 0x26bc40987f30316 0x92c05d444389c6 0x29ec41a40bb9902))))) (q (q (q (q (w 0xa940be88550336 0x75a125c95d0782 0x92c3518d370c6a 0x11c04d8029005a) (w 0x35c069805b09d6 0x9d42a985b1014e 0x5044d788130c1a 0x110c17d81d3099e)) (q (w 0x198c3e986e5112e 0x2294271889b0176 0x36a444f402d8316 0x198c3e48969005a) (w 0x62c452889b0176 0x34dc53e402d912e 0x92e62c875683af 0x1fcc42a80bb01d5))) (q (q (w 0x92c0e8881303ae 0x62c4528897005a 0x86c10e825a805b 0x75e129889a8177) (w 0x2294016825b9132 0x94c44c402d8316 0x145c125825a84eb 0xb40c588a503a2)) (q (w 0x96c28483868887 0x75c452425b8992 0x221c03b41d78316 0xa3407884d11da2) (w 0x226c69b875705ae 0x20d40eb88990a12 0x96c0d78855039a 0xb40ca84431026)))) (q (q (q (w 0x2292016c18b114a 0x1de28a850904ea 0x75e288841d0bb9 0x1212dc5bb1545) (w 0xc5c44d42758262 0x146c5aa88971132 0x194425d8004851b 0x2e0444b88990cd6)) (q (w 0x2b7a18bc8131136 0x9242ff88350396 0x92c0d78c09000a 0x204c5c08897062e) (w 0x224444d8e03113e 0x6a2125c28d0316 0x1a4c05f852502e6 0xf6c167828b01aa))) (q (q (w 0x18c05d86e706f2 0x31cc315830700b6 0xed41538b0111ea 0x1ce43a681b91326) (w 0x25ec3c886f50dca 0x140c3c489cd0eb6 0x72c42a84d30872 0x1d6c3f98835099e)) (q (w 0x1e2437289cd0e7e 0x228444985030f22 0x227c21c818b1122 0x226c44c84d31c06) (w 0x20d451384b680c7 0x204c031888f04ca 0x142c28c88971132 0x504453824b00ee)))))) (q (q (q (q (q (w 0x18e701889f1136 0x224203bc16f06b1 0x229a016c6a5005a 0x18c452802d06fe) (w 0x18e0918004805b 0x1205fc9550009 0x4c420240d5861e 0x4c632c8cc28247)) (q (w 0x5be286812904e5 0x120b9c39d0009 0xcd4002418b83ea 0x7d64a980048353) (w 0x12125c3330009 0xe440024265870a 0x4ae095800484e7 0x12146c3370009))) (q (q (w 0x255c00242a7865e 0x4d618a8134861f 0x4e2096c12d0009 0x46c0024139862a) (w 0x45e08b80048237 0x1208fc11f0009 0x4cc0024127824e 0xc5e32880048267)) (q (w 0x12197c65d0009 0x7ec00243338cb6 0xc2e185800483f7 0x1219ac3150755) (w 0xe2c002430d861a 0x7f60fe8004866f 0x822101c2030009 0xc9c0024209862a)))) (q (q (q (w 0xd6655c8004864f 0x121bfcc250009 0x29dc00243859596 0xe2e3c78004870f) (w 0x121c8cc010009 0x2b64002439d9782 0x10165bd80048757 0x12221c94d0009)) (q (w 0x2f4c002444d97da 0x11be18a8c1488cf 0x12243cc9b0009 0x2cc400244a98952) (w 0x12ee6078004896f 0x1225ec85d0009 0x374400244d59bea 0x147e43e800489e3))) (q (q (w 0x12293ce630009 0xc541d3452d9afa 0x14c66f18004874f 0x34fa29acd550009) (w 0x173c002453d862a 0x15362f280048a93 0x122abccc50009 0x3bfc00245679dce)) (q (w 0x162e76a80048ad7 0x122c7c8850009 0x3d7400245919412 0x16ce50180048b33) (w 0x12322dac93d0009 0x187c002448d862a 0x16e660280048b6f 0x12019c0330009))))) (q (q (q (q (w 0x397c0024207840e 0x13f618a84fc8b87 0x120cec3150339 0x315c00245cf97f2) (w 0x177646980048bb3 0x12071c0e30009 0x2c5400243c38786 0x178670580048bbf)) (q (w 0x33321dfc3bf0009 0xc5407045e5862a 0x17a635e800481c3 0x122f8cc370009) (w 0xcc400242918522 0x2f605e80048663 0x122fccbf30009 0x7fc002406b80d6))) (q (q (w 0x111e223800483ff 0x120aac1550009 0xc544d441f783ee 0xca619480048c03) (w 0x120bdc17b0009 0xc540eb460b98fe 0x16091800483af 0x24aa091c023126d)) (q (w 0x157c21043158b82 0x2c420c84b08843 0xee090803a8b83 0x15da307c0711a89) (w 0x184e2fa8625093a 0x28e46308db1125d 0xc04157852f0e5a 0x2112157c9211272)))) (q (q (q (w 0x1a4548840707c2 0x193449785d31136 0x2d546b6845f06c6 0x9449b851908ba) (w 0x24e41e78143147e 0x3c2284025828e 0x449843638026 0xc343244451862a)) (q (w 0xcdc14646178cfe 0xe045974619861a 0x143427b461b821a 0x37fc08e848889ef) (w 0x107e20f83f8823b 0x232a145c28b0855 0x210c73088630936 0x9dc2308b7502ae))) (q (q (w 0x178470789b1125a 0x1a422582f70ba6 0x11fc3d0895d1256 0x248a215c92b05ee) (w 0x420a44619b62 0x16a412b88e2882b 0x320a24dce0311d6 0xe84427461f8a66)) (q (w 0x81610289468743 0x74433c8097128d 0x134c609877b12d2 0x61420a8f15109e) (w 0x2d74427463983a2 0x1b402d86499e2a 0x22944a381150b36 0x134c2038983136a))))))) (q (q (q (q (q (q (w 0x18e441681071296 0x213c4ee894680db 0x10542258e971526 0x812328c06d127e) (w 0x20b432888a50d5a 0x1b6036893f0c72 0x166c19883bf0481 0x192208ac94b022a)) (q (w 0x229403a84d3080e 0x18e4416806d022a 0x3c6c1c98486840b 0x1e44372814b01e2) (w 0x38c19989470cf2 0x229403a8205127e 0x18e4416806d022a 0x1b6269825311aa))) (q (q (w 0x24da08ac3131655 0x69c19f406d80da 0x17d42e38572834f 0x3d6444d42058832) (w 0x24c46bc892f056e 0x9446685191c06 0x3c409485f91242 0x14644708a3f02d2)) (q (w 0x101c1f042418016 0x244c28989210663 0x359c49c8b810b86 0x14640b481c7108a) (w 0x24e21dfcf591136 0xdd41bb8845072e 0x35ec497439786d6 0x2e0448943bf877e)))) (q (q (q (w 0x1cac5d4873107c3 0x24846bd892f126a 0x48409485f9108a 0x3d6444d83bf01e2) (w 0x2c70189310482 0x18d431d8be68243 0x6ec2b68d6d075a 0x24e44328dfb06ee)) (q (w 0x946b3838711c2 0x200c01580290016 0x169c6bd800d00f6 0x22444d808b1226) (w 0x3670189310242 0x24846fd84070dd5 0x34466851308be 0x16c28c8e031262))) (q (q (w 0x22c48980891136 0x360908d7b125e 0x2ea4126801f0c29 0x21b43958a230e12) (w 0x85c0c785eb072e 0x144c070401f8b42 0x37ec00f88cd1806 0x3470189311136)) (q (w 0x170c49b8f59125e 0xeec6f4400d926e 0x321c15b85ef0772 0x226c0c7890706aa) (w 0xc0449088651eb2 0x274c22f8b551272 0x9422e88cd0b36 0x24cc497800d11c2))))) (q (q (q (q (w 0x380c498814311ee 0x24dc6bd89370a32 0x5a200fc023001b 0x281c1b2402580c6) (w 0x23342a7800680f7 0x193c6958845055e 0x208c2f08e0508fe 0x2d5407440079362)) (q (w 0x36c4003889b0117 0x208c011893700d2 0x22ba003c8e1003e 0x3861478cef0a22) (w 0x11ca090c5c703ad 0xa3c070818f893e 0x128423941218242 0x190c20e8659139e))) (q (q (w 0x48609080e1051e 0x384090818f0979 0x20c1fd40e1851e 0x171c264847b08e2) (w 0xa3c28880e117aa 0x253a041c41d0cb2 0x2bc2070c5c7083a 0x14cc22485bf0056)) (q (w 0x2202015c0e11102 0x2c2f28601010a 0xae2e380830056 0x190c26f84dd0269) (w 0x196401584f309ea 0xae2e38083083a 0x190c1fe82050025 0x196427988070e3e)))) (q (q (q (w 0xac29b802b083a 0x171c1fd894e8057 0x20e20e802b0bb2 0x38600984c113b1) (w 0x4862db86430951 0x48420e80e10105 0x8a015c5c70056 0x137c23940838282)) (q (w 0xae284802a8243 0x15da0c7ca350d45 0x251a0ebc5f70406 0x81610782171c3e) (w 0x3c82120c141126d 0x80c146428f8cf6 0xabe1438a74851b 0x13ba15bc2d91c0d))) (q (q (w 0x14e451043558d22 0x24746d4893686cb 0xefe4b88910872f 0x10761e78141000d) (w 0x48a22ec7491a65 0x24da239c7b30282 0x114223fc14116aa 0x2f7c0748e0312e2)) (q (w 0x11cc016847f1a66 0x3a40a0800c81d3 0x23e40ff40e98106 0x4ac26a803509ea) (w 0xee44c540358522 0xc2c2c883488523 0x1b5c38e875088a3 0x162c01644738ed6)))))) (q (q (q (q (q (w 0x121e1e28ec088ff 0xa431082a50335 0x13ac04d82cd02fa 0x2bc58980d7008e) (w 0x6bc0da880d099e 0x167c1d24029841a 0x232c12988cc874b 0x14546d88398893f)) (q (w 0x192c1ef8a790cce 0xe663d98661001a 0x17142e8808b1225 0x208c3d9802d0732) (w 0x377a045c661001a 0x10c22c4399820e 0x12860e789968087 0x4ba254c2710059))) (q (q (w 0x191412544bd83a2 0xbdc01644c18c6e 0x7f60fe802c85ef 0x35608b80d50351) (w 0xda226ac5351011 0x18fc3514369861a 0x18d4320824a89bb 0x1cc55e87848497)) (q (w 0x20401644b38966 0x13ae2e9802c8103 0x2cb46bd893b0f06 0x13be2698e03097a) (w 0x71429ccdcd1659 0xaac70184ef1092 0x4344d58b4c89df 0xaac27784d3097a)))) (q (q (q (w 0x16de7ac802c8b17 0x1ce425e83ad01ce 0x134c27786790f22 0x14e41f540e78556) (w 0x20e2073c1d101ce 0x14e40e283eb078a 0x342c581d101ce 0x105400640e78cc2)) (q (w 0x10ac073c66101ce 0xc046a1442b8cc2 0x198400644ef842e 0x10ac277802c8a73) (w 0x232c3308315097a 0x39c29c82ab0156 0x267a073c0e708c2 0x13da155c1e710ee))) (q (q (w 0x144c0734125824a 0x9b6136802c81cf 0xe12215c95d07d1 0x11861858349044a) (w 0x38ec1b9c4c506e5 0xd446e3823b058a 0xf2c69044ef8616 0x13be406830b09de)) (q (w 0x20b41bf82951819 0x28d42438173015e 0x29fc00944f78616 0x12c02884cf0a73) (w 0xc2c27784f706a2 0x32c4c044ef901a 0x14e413a85370022 0xf2401440cb848a))))) (q (q (q (q (w 0xc5c25d8dbb146a 0x32c4108253105a 0x203402780491046 0x25140dd87eb09de) (w 0xa60d7880f036a 0x5cc0578c6b16d1 0x1424257424584f2 0x3944458e3a895f)) (q (w 0xa42b38b590f6e 0x20344a281af09de 0x203c0dd87eb036a 0x1edc07283688053) (w 0x914187824b0506 0x114405f8461044a 0x91640685670b22 0x28d4175818b1749))) (q (q (w 0x914115807d0692 0x6d40dd87eb0052 0xa60d7830b101e 0x210c42581371089) (w 0x218c09b886480fb 0x166c03e81b510d6 0x62c138852d0b32 0x23c185827705d6)) (q (w 0xbe459c8b8680fb 0x1f451a8349011e 0xe8203ec0290616 0xe1c792834708c2) (w 0x152404485e902be 0x6bc185812703f6 0x1efc0dd885e826f 0xc5c19783a0848b)))) (q (q (q (w 0x45c05f85df0b22 0x173c09b82450276 0x7040da87ee826f 0x1f6014807d026e) (w 0x2194431825310dd 0x8ec5c4850d0a32 0x218a09bc44d0aae 0x143428c85a10f4e)) (q (w 0x217c2a6853510ce 0x4dc09e813b10ca 0x7040da88690fde 0x1f40168029035e) (w 0x27142698862848b 0x1e7a138c50d13ae 0x1fbc437805b05b6 0x9c429a845f02d2))) (q (q (w 0x28d42d08349041e 0x217c2a681f510ce 0x18c09e813b10ca 0xc2c4348831026e) (w 0x13544854137805a 0x23e45568d0e84e3 0x9de09d813d002e 0x9dc29a81551001)) (q (w 0x1e4a0aac9e302d2 0x55412988030a6a 0x4ec09e845f04e2 0x9c600f802882ab) (w 0x292c4918a351b49 0x9dc3e4854d03ea 0xf641298a411382 0x146428683a10616))))))))) (q (q (q (q (q (q (q (q (w 0x10a40ef803a84ef 0x268c49f80b50f8a 0x202449589470b6a 0xe8413882771216) (w 0x54c0ac85190a2e 0x6ec01681550a1a 0x6bc03e8245026e 0xee014813b027a)) (q (w 0x18c09585190741 0x8ec0258b8902be 0x91401d844d0aae 0xa60d7802900fa) (w 0xee01481bf0ced 0x371c162837306c5 0x14431407d8476 0xb041b182530a76))) (q (q (w 0x28d405783cb035e 0xd32002cbe30372 0xec5f181af00fa 0x1f601481b90616) (w 0x2bc646853b0025 0x4451a83c902e6 0x6bc5f1807d017e 0x217a03ec03b0052)) (q (w 0x164411581f50236 0x1f405f834d0886 0xa40dc830b0076 0x9e01389128077) (w 0x1c1c072888b06c5 0x12ec03ecb5910be 0x28741bf886e826f 0x2bc43180cd04a6)))) (q (q (q (w 0x28d41e480cb02e6 0x1f409b804f0092 0x6e401d8be310ca 0x20c40d780290286) (w 0xa601481b9037e 0x92c6af8279031d 0x16641c28c230336 0x38c1858063032e)) (q (w 0x2dc26183d28077 0x357c4f78012809f 0x2f4451a83c902e6 0xec09f805500ae) (w 0xee01481af0c1a 0x18dc55f85270be1 0xc2c6288e950b7a 0xee014803b045a))) (q (q (w 0x222c5f78d5b101d 0x37c09d80e5002a 0x203a01dc3cf0076 0x203202ac1bf036a) (w 0x55202ac0550cee 0x6d40dd83a10a1a 0x1540148e03035e 0x143429a407d8076)) (q (w 0x70412987ef10c6 0x20c4437886510be 0x1f4065c055035e 0xec02a8ac50276) (w 0xee0148e030616 0xcc0028cd50709 0x218c29b832f0b1a 0x2f8c437886504a6))))) (q (q (q (q (w 0x38c701830b0372 0x6bc014803b0ad6 0x2a425787b6800b 0xce29b832f0066) (w 0xcc41082531045 0xd4411a8233070a 0x25140dd84870fd6 0xc2c002882d101e)) (q (w 0x15ac0718e03035e 0x1540bf80290076 0x256c7b2817c800b 0x15ac03185990b1e) (w 0xce2218279089a 0xcbc1d081b50195 0x380c0ff85df01de 0x14019830b158a))) (q (q (w 0x1560d780290076 0x45c00b81b510bd 0x5e402a407d824e 0x110c13c803300fa) (w 0xa401d8005158a 0x2002002c1af0616 0xa6401880904a6 0xce43781b91059)) (q (w 0xee42781bf1059 0x1dda02ac4cd0861 0xb203ec7930282 0x50404540a98baa) (w 0x33619784468197 0xf8a06fcb410829 0x14245274137899e 0x556197860a82a7)))) (q (q (q (w 0x1b6a0acc4c70391 0xc2c240417d8b5a 0x7064ee84148337 0x220a0e4c61b0829) (w 0x40420a41f58b3a 0xeac118824a8203 0x98a0ffc6410c6a 0x8c620384150b3e)) (q (w 0xb211ac2e90059 0x62c016424585da 0x92e16f802c8317 0xb2131c5cd0059) (w 0x172401642718bae 0xb162de802c84ef 0xb216fc2f90059 0x96401642e185c2))) (q (q (w 0x23e047802c84b3 0xb2049c0930059 0x2240164095812a 0x216042802c8113) (w 0xb20fdc1fb0059 0x894016425d84ba 0x89e113802c844b 0xb2114c2290059)) (q (w 0x8b4016422f845e 0x7e60fc802c845b 0xb2046c08d0059 0x8ac016425584aa) (w 0x9a6134802c8457 0xb2133c2670059 0x9ac016426f84de 0x8de11f8236805b)))))) (q (q (q (q (q (w 0x82a11dc23f0475 0x8fc104420b847e 0x9ae11f82fc8413 0x2fa04dc23f0135) (w 0x1a9403e423f8786 0xccc0fe857885d3 0xbb6352890a85d7 0x15e42b982a10411)) (q (w 0xbe617b826e8543 0x34a17ec4bd1449 0x29c30881d3018e 0x1a9431286230ee2) (w 0xc3e267807d0d02 0xd8e04a80a908ed 0xdce13b86590af1 0x15745ff8a4d10a5))) (q (q (w 0xc64344835686ff 0x1e4c5ff8e250426 0x102c56d89910bde 0x1f43aa83ef03ce) (w 0xd5e2ae89610ed2 0xd2203dc3c500f5 0xd6c19a4387982e 0x2ab40e883ed07d6)) (q (w 0x7e4352877105ee 0x1a041ff83f906e6 0x14441b141f980fa 0x1f417b8a2486c7) (w 0x3a0c1e2879886e7 0x1dc40e883eb075a 0x1da42d4837305d2 0x7e43b383fb06c6)))) (q (q (q (w 0xac3b441f987f2 0xd8e2d585af0ece 0x8021b9ca2500f9 0xc8418d8e1903ca) (w 0x5c27c838101e2 0x1b145258aad0a1a 0x1f4c3e483fd0872 0xa842d886630f36)) (q (w 0xfbc01586590ed2 0x1f41ff83f90eaa 0x8063c981f906c6 0xd5c3cc80970f35) (w 0x1f4c3e586c50306 0xd8c3aa844b0cc6 0x744100876703f2 0xfe4556801706e6))) (q (q (w 0x65461a879a812f 0x25c3b480790f32 0x292c4b981f906e6 0xbf40fc83631bf2) (w 0x9dc175409780fa 0x7e624483d68307 0x14644854097812e 0x19bc4854201812e)) (q (w 0x1db2100c201012e 0x380c3cd85130462 0x17143b385d10ed2 0x3404b890b0402) (w 0xffc2ba4097812e 0xe941aa8a8a8403 0x25844e68107080e 0x80616282008543))))) (q (q (q (q (w 0x16a467581b710bd 0x13cc48586590ece 0x3c4090807116c2 0x13d462c87690f7e) (w 0x14dc0e687cd14fa 0xbae04b87b707f2 0x3fc3c98a5f10bd 0x1f41c080970f6e)) (q (w 0xe32175c2eb002e 0x13ac3b4876703ce 0x193c3338a6b0b8a 0x1f400b86a51216) (w 0xbac3b880970f6e 0x84c33a817485fb 0x1e245a18a331c4a 0x10e457b855d0ebe))) (q (q (w 0x1d40ec82ab05aa 0x171427587690ece 0x13443338a6b0b36 0x380c3278b610f36) (w 0xddc3c9875507de 0x1edc175877100fa 0x14dc27a80f1012e 0x1dc417683f905fa)) (q (w 0x1d9a109c07d05d6 0x168c2d4879b19c6 0x1812155c7690cc6 0x2bc311862104ee) (w 0x133c09b80d7059a 0x1d43df815905ee 0x5c0d781b700b6 0x1b946f381490296)))) (q (q (q (w 0x1dc442f82ab0fa6 0x1da403e868105d2 0x84c285890b0a12 0x36aa00bc0970f6e) (w 0x141431684351a8e 0x1d541f786990a02 0x1d9c2d4879300fa 0x1edc00b81030ed2)) (q (w 0x25a43e58961012e 0x142c48582ab0f92 0x1aca09bc2130a12 0x3c41fc81370cb2) (w 0x5e1098547002e 0x4de6d882310ecd 0x1e6c00b876d0f26 0x217a109c0691c06))) (q (q (w 0x1edc00b876d12f2 0x9ec78c42ab812e 0x101c15084390ef6 0x1da42cf8bf10aba) (w 0xaac6d88b810ece 0x380c3cd82130ee2 0x1db4083807d07de 0x25c3db8793002e)) (q (w 0x7e600b81f88427 0x7e60fc82131215 0x1e6c5c081370ed1 0x13ac33441379c06) (w 0xaae275866e8427 0x4de09b8b550ed9 0x4fe3b8813f0721 0x4de3c981371215))))))) (q (q (q (q (q (q (w 0x1e6a16ac79304a6 0x4dc1b1859d0402 0x258a174c2d50eda 0x178c3de42eb8872) (w 0x292c3a081f509b2 0x7d64b48c2b0872 0x1f2410082eb0f35 0x4dc3c982e90cc6)) (q (w 0xbf6284894e85db 0xb543b683f90866 0x2ee417687690152 0x4dc3c982e90cc6) (w 0xbf622482fc85db 0x1f43cc86a5027d 0x4fe09b81f9012e 0xd5642f8dd70f7d))) (q (q (w 0x1edc0fc812f03a6 0x1f43528771012e 0x29c3104357826e 0x26c3fd80d70c1a) (w 0x133c33080970d02 0x1f4352877103a6 0x1c2c3cd4373826e 0x339c1878373032a)) (q (w 0x1db419783fd0c2e 0x1dc40fc83ff05aa 0x1d9c176813f0d4a 0xd5409b879300fa) (w 0xba433187d30dca 0x25c3db876705da 0x1b941ab407d826e 0x1db41b186630fa6)))) (q (q (q (w 0x7e403e818305aa 0x1f609b83f907fe 0x4de16f81cb17f5 0x254209fc509169d) (w 0xc72035c59500d6 0x60e081814b003a 0x5c64278f1b02e1 0xb564a58e031285)) (q (w 0x380c41380e711c9 0x914170828285d3 0x194021824c85db 0x11e2021c75f0e0a) (w 0x1f2032c0950152 0x224040825d11b6 0x9761168bbc849b 0xc3e2fa84230aed))) (q (q (w 0x2f0c31282f70575 0x247c26181310bea 0x166c28489130282 0xc7617b86248577) (w 0x26646a786a511ca 0x142426181310bea 0xaec2d785a30b36 0x202416f86248577)) (q (w 0xc8439686e31432 0x130c41688eb06ee 0x254418e835581e2 0x346c31e8d990d2e) (w 0xc3c2fa81df03fa 0x4c44a385a70986 0x19642cd82bb123a 0x142428685330846))))) (q (q (q (q (w 0x9dc31242bb8a16 0xc7626185f505ee 0xc4104829b0171 0x6347388f1286af) (w 0xbc05c81cd0332 0x3bec1ab857b1b32 0x34f42c1402f8cb2 0xd64303855b0c1e)) (q (w 0xa8c310884f0af6 0xbc17880b7053e 0xaec40484c30962 0xc744b888d50872) (w 0x142448e850d105a 0x108c32c8937128e 0xbe2fa850b0a66 0x17941a8846f0475))) (q (q (w 0xbec0c284fd07d2 0x19642bd86451b32 0x2de0e981470a1a 0x3bec05b82090309) (w 0x2b425880b10166 0x17d401781d3098a 0x24dc18e897111aa 0x142448e85330846)) (q (w 0x11ca017c50b128e 0x62422d852909fe 0x25a4525876106f6 0x1b7437089510dd2) (w 0xc9c0a783650dbe 0x24244a5848f01e2 0x53a05bc0750872 0x2dbc43741479616)))) (q (q (q (w 0x1d6406d87650dca 0x51c07e80f30d72 0x134426f83fd007a 0x138c10480b709f6) (w 0x10e448482bb0ac6 0x20b403a802f11d6 0x251c284891d0a1a 0x14cc2118659126e)) (q (w 0x12d423940b78a16 0x1d8426c8d0108b6 0x1b7437081471496 0x156c6cc80f1029e) (w 0xec42780b70af6 0x12c404e80b10166 0x158c271848f015a 0x10e4484894b0576))) (q (q (w 0x108c32c8937128e 0x1d401788eb0a66 0x14344168509123a 0x17d426280c90a16) (w 0x20240e189648077 0x143441680750076 0x247449b89470872 0x142c01788eb0a12)) (q (w 0x1a5c1aa89508077 0x18f46cc81df03fa 0x17d413b8d1b0aee 0x14cc21186590a1a) (w 0xbc2858509123a 0x11c069402f8076 0x4c4017403b81ae 0xa7c0188208805f)))))) (q (q (q (q (q (w 0x2322018c57b0962 0x11e46688d11b52 0xc626185f50061 0x1f204ec0890fbd) (w 0x2b619e8167027a 0x1f2059c13b1b59 0x1f205bc0ad0592 0x38ea064c0ad0102)) (q (w 0x8bc2cb40d78a66 0x276c05640db888a 0x49c0fd82a6815b 0x12a4572826c81e7) (w 0x1934131866881fb 0xd3469c826e824f 0x8941414131869e 0x309c51a8311069e))) (q (q (w 0x53e51e8110828f 0x3ada0b3ca4b0ec6 0x10e42d382191b7a 0x6360fe8530830b) (w 0x66611682c504dd 0x4520e1c37106f9 0x4c413641158276 0x82611580850263)) (q (w 0x29ba117c7730641 0x1a1c0ba83051c4a 0x11a427485ef0a4a 0x1cb45258ba91472) (w 0x103420787250e56 0x16840f38a2d0642 0x5d620a84d30aba 0x98e2208aeb0915)))) (q (q (q (w 0x7ae2f781eb0ad1 0xf1418585dd04c1 0xbbc112819a84c3 0x62c4ae419b84e6) (w 0x2a411582f884df 0x183406d429f810a 0x62c25440db8152 0xaee113804b0506)) (q (w 0x257417cc18b04d1 0xbbc03d83e5047a 0x8941c3432785ee 0xac6a743518c22) (w 0x9bc15343559aa2 0x128c310426f87ca 0x3ce2154c5fd0552 0x20ca114c2c50452))) (q (q (w 0xbb42b98acd10e6 0x27dc6b583610c7a 0xd5e13b86530be6 0x18921b0c49911bd) (w 0xd8e13b85f7048a 0x198448786a50add 0xc41b143658106 0x12c409586430172)) (q (w 0x109c65585f509e6 0x130c0b78cc90cb2 0x2e62868c59038e 0x20c35281db1291) (w 0x13fc0fa41db8046 0x1d8c6a38a3308b6 0x25844b48a4b04f6 0x10e43e587c90fa2))))) (q (q (q (q (w 0x29920fac55d0b46 0x23941b1c4390b46 0x76e01181db11ba 0x79c16d84bf069d) (w 0x3124054835f11ae 0x20744058a6900fa 0x33040a8815b0232 0x20bc05e84a1055a)) (q (w 0x105c07881af0ae2 0x3a3c29982d702a6 0x1a941aa894110e2 0x76c01584c90a12) (w 0xbf20a8c08306ca 0x762070c50901c2 0x290456d87cb0d1a 0x2394476850903ce))) (q (q (w 0x187c01588e30f72 0x320c20b80e10152 0x20c0ed836502a2 0x2064768883a81c3) (w 0x3c4070832904ea 0x1ee442d8c8305ae 0xd940ed802b02a2 0x1a94041890e81c3)) (q (w 0x14342b8882e82a3 0x190c6cc84f301e2 0x1834563825f0c6e 0x14cc6718c4310e2) (w 0x1a9474784c302a2 0x33220adc08301c2 0x64c40541db8a1a 0x20bc05e81db03ce)))) (q (q (q (w 0x1f4c372870d1696 0x14cc0ad82c5183a 0x338c7478c431282 0x38448f815110e2) (w 0x21420a8c6a50106 0x4740d781f70226 0x21fc0a9846d01e2 0x3a3c284853305ae)) (q (w 0x63c1d688d7121e 0x2a7416781911392 0x54426485bb04b6 0x20c070860d0d4a) (w 0x4762d88a168227 0x32f40a8ca9d0321 0x3ac40c415b8c1a 0x190c3fc84f30a1a))) (q (q (w 0x97c56382df0c6e 0x338c30682c5166e 0x237424d861f10b6 0x44c64184c306ca) (w 0xcb20c8c08301c2 0x1a642828501086a 0x1f2c3e4896112d2 0x238c24781910cc6)) (q (w 0x8c671849b1906 0x236407088dd06ca 0x9620c8c11311ce 0x11b423d8593046e) (w 0x320c284825f10fe 0x63c15e856f04ae 0x96c54e815b1392 0x44c0c884c90b76)))))))) (q (q (q (q (q (q (w 0x20c33080e10c1a 0x44e0e983dc81c3 0x3c00a801303f1 0x68c741849e831f) (w 0x21220c8c3ad12ba 0x68e4a488270736 0xf6412983631221 0x31640c741db8046)) (q (w 0x143425e81f783a2 0x95e18e818e846f 0x232446881f5119e 0x198c00188d7102e) (w 0x3840ed82370046 0x73466b42598106 0x207c0c183bc857b 0x140421c84d91232))) (q (q (w 0x1b1437286d90a0a 0x198c3e489690fa6 0xfaa0c1c48f0602 0x63c0c181a3039a) (w 0x198c3e986c504b2 0x76c11b802305ee 0xf320c1c08301c2 0x3840c1818f84ae)) (q (w 0x25a44c580468307 0x198c3e987c90e72 0x1c46ea4047875a 0x245c4138869100a) (w 0x60c0c780468347 0x18fc462404781c2 0x38ec31084a709e6 0xbbc30885510a9e)))) (q (q (q (w 0x150a06bc32f01ae 0x153c2808e6b09a2 0x1b944b481a30ef2 0x38043e987c901e2) (w 0x74c0d7832f0cc6 0x89c04c418381c2 0x81c17782690952 0x60c2cd83cd03fa)) (q (w 0xf941f581d301ae 0x8c0ed823705ee 0x9a204cc0e1008e 0x15746dc41838576) (w 0x209c40f88250872 0xaa4303859b1c02 0x1f40c182770026 0x3340d780f10266))) (q (q (w 0x9cc0c5838b04de 0x11c04c895d0782 0x76c07082f7046e 0x14340fb40478046) (w 0x232417588d08133 0x2f0c01186630f92 0xa4424940cd808e 0x250c48b882710d2)) (q (w 0x1b140668c351292 0x198c3e987c90e72 0x76c07080830132 0x63e0238bc30046) (w 0x2f1c10b843912d9 0x76e5e18827103e 0xfa20fbc8790cc5 0x6c417d88490726))))) (q (q (q (q (w 0x3ac65a8805035e 0x7dc48b886900ea 0x11c5e180cd03b6 0x8c070818f097a) (w 0xeb453880cc831f 0x8c0238bc3031e 0x4c007807c808f 0xbdc59b800f802a)) (q (w 0xdba066c60d058a 0x25a45188c970db2 0x17ac0ee89f312c2 0x249c0f387cb0f92) (w 0x30ec49186630c42 0x127c67384c304a6 0x3c011890f19c6 0x33430689c90cfe))) (q (q (w 0x63e04180e1008e 0x76e26185fd0c41 0x6440c741dd801e 0x29f4014418f81c2) (w 0x218c41084ab01d6 0x94c61d86211222 0x338c28e8ce70986 0x272433f800f0046)) (q (w 0x12f4023860d0cc2 0x772075c0e1031e 0x3ac0c7c95d05e2 0x3ae023860d01c2) (w 0x188425387a109e5 0x3c67385330986 0x272431a863f0cfe 0x3ac0c781918c1a)))) (q (q (q (w 0x11e07080470c1a 0x8c1ec8e7d05ed 0xf1403c81d107d6 0x2082075c0e1008e) (w 0xe84129886307e6 0xd441e682bd0046 0xf140078661063a 0x63e07580e1008e)) (q (w 0x248c2fa83af0c41 0x1f240fa89691496 0x94c71988f31042 0x2f0c011890f07b2) (w 0x1e419d8083031e 0x384023800f0986 0x292c1d740eb81d6 0x38cc3e48cfd12d2))) (q (q (w 0xbdc5e1802307b2 0x384023807901d6 0x18842fa87fa81d7 0xbbc6738611166e) (w 0x63e13082650336 0x77641387871049 0x28bc65a80710fd9 0xcd4188807183ba)) (q (w 0x6bc1e280230106 0x1d3a0eec0e103a6 0x10940388313026a 0x7742fe82a30962) (w 0x3c5401184c300f2 0xc742a781d3035e 0xf1400785330132 0xf941f583cd01c2)))))) (q (q (q (q (w 0x130c0c780eb063a 0x11c1e28661001e 0x108c018407181c2 0xc631e86350a66) (w 0xe7c15e89f1104d 0x4d607086070c22 0x1a8c59b80310ff5 0x1f244b48a4b026a)) (q (w 0x1e40388bc31c66 0x63c07580230132 0xf14330800f0986 0x68a018c0e1008e) (w 0x1b944b48a4b073e 0x38cc30387d30f92 0xbdc17d8cfd1786 0x3ac04c80230062))) (q (q (w 0x130c03c8661031e 0xc60708047001e 0x1f241198969155d 0x35d40ed8663042a) (w 0x16bc31e863f0046 0x183406689c917ba 0x1e41e2800f0062 0x322018c0e1008e)) (q (w 0x14340e880b3013a 0x112c03c80e0808f 0x13403240718062 0x13240ca80a90a2e) (w 0x8c12980e11042 0x4c00b40998062 0x38404a809d067a 0x38ec01881530a12)))) (q (q (q (w 0x4e018809902a6 0x241438480611245 0x14ec58483a10e6a 0xf641eb82170b4a) (w 0x127c4108997032a 0x8c12980e10cc2 0x4e009803100e2 0x4c00bc153001d)) (q (w 0x1a8415e40138062 0x1324311861101c2 0x1e424f83950062 0x20c49680a905ee) (w 0x4c129844b01c2 0x127a009c0310046 0x65403c83d9141e 0x38400b801300c3))) (w 0x9c0310896 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,1491011),(2,100609676443681),(3,704576),(4,207993875794555023565875363844),(6,10268639318),(7,204),(9,10738409525),(10,1671315),(11,14295834784),(13,153933775577093),(15,1253462),(16,51177306242105847302383458256748167174),(17,991318),(18,7969714102104837128244),(19,7379152540330889650201),(20,136353670103056),(21,15369674953),(22,8560081975006121230376),(23,1031443625975324792),(24,1638521),(25,1116976278525190177),(26,8117540287061985271860),(27,604184865318429938479321612437),(29,7674638256168252833927),(31,139101174472756),(32,130854166053036),(33,125732122491488924701327367),(34,15680047735518695325703),(35,959372835784171560),(38,8560325196876273475744),(39,990904631118110877),(42,7969898772232433508497),(48,64080484899954230867435561),(49,86321931657268),(50,7969930299079226761256),(51,17614360255194815450199046304487841801),(52,16711688264),(53,138551418126388),(54,74960521799798150146736159),(59,1022575346974888866813080494109),(60,106115153993800),(61,126456790745271),(62,9798992004),(64,84121834545192),(65,2072697),(66,110510113611816),(67,14499438108649850052614),(68,84121834528808),(69,16980582486),(70,110510113595432),(71,84122371432488),(73,110510650499112),(74,110511187370024),(75,84122438516868),(77,7379382251952721133609),(83,138554371768461),(84,15638011944),(85,1121512867729973332),(86,7969952807179208827016),(90,923325895078477957),(91,65289004846184688071622788),(92,1031445275242766489),(93,17614360242809067532637432951517421589),(94,138546787024920),(95,104465886789684),(97,5801031609882269859949141830017028),(101,2072825),(102,15503728680),(106,1098968479300739124),(107,527420794380030384882221219864),(108,2398324444605855211539),(109,127007082995752),(110,15384953880132746117139),(111,1531271707766267929),(112,1572985),(113,127008962437172),(115,16711688345),(116,139103522332727),(118,15680200877151237996552),(121,846760851511083048),(126,70126183859667699789512744),(128,3210116314928714588185),(133,2048751176628746425861783922286597),(136,20771337599837721755763337266649415684),(137,12953198644),(138,106115154256019),(139,84122639949876),(141,86321663205428),(142,130857387729101),(143,117107988783156),(144,14295916748),(145,2031702),(146,134154714063001),(147,16711983144),(149,117108257234996),(150,86321663090740),(151,12953321524),(152,8560113500202573299752),(153,117107988668468),(155,707144865486536744),(156,7822122130718134927413),(159,7859218307790176133256),(160,2072663),(162,10330316306611035054088),(163,100616857894952),(167,17979630097842858151111933999928537181339597799759201393754116),(168,9261337509272361762993),(170,8117540287063797243956),(171,9187505485984052994132),(172,923344037020311688),(173,138004280434896),(176,7416311777694326096007),(179,21545544932026387227182504230299722810808166063516315421818884),(181,548888),(183,117111746928773),(184,386601978054487695099226113023435073650719),(185,103915459944500),(186,17614360282429496646496306924706144276),(187,262474118076966323544475885574),(189,127008962355252),(190,89464237222577361268318233),(192,250090185208498723104602972189),(193,70124560519167615516966952),(194,31133455808773400778055687),(197,95118829191208),(198,1031424929914322984),(200,127007888777406),(201,89464347903048400192700433),(202,15503794369),(203,127005875388591),(204,1040432131048800296),(205,869298644212678696),(206,5111711971772292256281481385705525),(207,139103859024055),(211,11437229051169432920091),(212,1098976176620339252),(213,15504023750),(214,1855533629716447300),(224,3800421139085892427805),(225,1387177408666705940),(226,106114684526745),(228,3210116308882340356125),(235,1044961020786090036),(236,8458309563629885174702225714749481),(237,130855642464429),(245,107599010100150317097590829),(246,107598382910851810972770309),(247,11363757346091440709661),(248,10773132750418941878276),(249,419244493120711739455552024906689547386884),(252,80273342496821),(253,90718635196456),(254,125905154768936),(255,138000387440692),(256,1040411787265081384),(257,125905692565556),(258,9150616450848994435111),(260,8560194574341714796584),(261,1026915284114505769),(262,12483698833),(265,16712106024),(266,9003029036947050184876),(271,262460819745340580137078677510),(272,70126184012817029987410121),(273,402911604467305548626650698080924291088388),(274,100617059360808),(276,127008761045032),(277,100616522227752),(278,127005875298344),(279,2213847999418284015624),(280,463926292795531337),(282,106114751766568),(283,14295769241),(284,8458074321168365905515481684746257),(285,1035923583015108649),(287,1031430429822074932),(288,16980574328),(290,11879686184),(292,31133049917344037193621529),(293,106114751782952),(294,8597006981203166830632),(297,8120885333),(298,91820295004200),(301,15503794352),(302,1040437629077045288),(303,9298230997419579539653),(305,31133049957863237821300743),(307,792724804889280552),(308,1044931881714614312),(309,7084346957107567919145),(310,1044926384022028328),(311,7121289985948788359208),(312,136904835670056),(313,106115557072948),(314,117108525670452),(315,15638241320),(317,68623504908040331697814292930874253321),(318,1130509070056456244),(319,106115154444448),(320,14647097636781151133702),(321,12483674284),(324,262463237633895815541051154436),(325,13134550210374361554989),(326,73752924452052736723288116),(327,1139544860908839095),(328,1396148323769294879),(329,130870204740245898366582796),(332,2150098843603716459575852614696964),(333,959372835784204340),(335,905329640255578152),(336,1032479775496354295908254785561),(339,103365100077108),(341,16711876648),(342,112713431982213),(343,11363464595622852960301),(344,10330559509787811454981),(345,9003056068993060732965),(347,11964390762045099975159079520547422212),(348,126941269622481847775969294),(351,7674566190327542120582),(352,47283362340889),(353,3800484172986658922521),(354,15638257704),(356,104465886683271),(357,127557309030589),(358,16040190086),(360,14905446628855839596585),(361,93091900251237576014536729),(362,8053940326),(363,117111747322004),(367,11879456808),(368,11879702568),(369,238710573607624723),(370,3394583743570578186260),(372,136896043286552),(373,227056064061513),(374,12483698728),(375,106115557081140),(378,1396172513494884393),(379,12953460776),(380,8560081978854545457192),(385,16710942806),(389,12282388532),(390,12550823988),(391,1044961021927202980),(394,116556286443604),(395,16712114228),(401,136899399024664),(402,1035927981531652233),(403,70126183909212793113837608),(404,959379434061897780),(405,125907840344228),(407,16443416628),(408,37782658488106155097006109),(409,16443547700),(410,9298010295745312423989),(411,103916399468596),(412,136899398795288),(418,30527775292245186672140319),(425,954873632122675224),(427,9335083946572208734248),(428,1098981675453677620),(430,64078824093971460756078617),(431,7969930299079092658311),(432,139102448681024),(435,1135037413527888044),(436,9224227824150619832372),(447,257522661737848336671320621092),(449,245448422574926069058695310666755232196014489836134421),(450,103915527053364),(452,1121517267454238873),(455,10330415394599534272529),(456,106115154231348),(457,106115556941876),(458,64078824386722480240631833),(459,1540367425425309799),(460,3136216737648679845913),(462,103363288014900),(464,136353670201372),(465,4464580462741094080529),(466,13134568225872584286281),(467,1135012671898640437),(468,3726625148993387438100),(469,1098976177224319028),(473,3837386685926861103145),(478,262474421489161483201370275844),(479,64080447601123426092638249),(488,3210116310531607797785),(490,129757741654192),(495,16712007732),(496,16710811720),(499,1044953874295947400),(506,19647258416737142775685140),(507,154485075099686),(513,262470492295739760873408970758),(514,614092010897345122198344368180),(517,13134536697924534214661),(520,1071984268623208631),(521,8117504253867792375965),(522,8322211925),(525,1121521665835827272),(526,2072769),(527,959377234770149510),(528,9003051565391755378821),(533,869298093988085920),(534,3210116314929519992857),(535,1026937276696404100),(539,1860034479557951543),(542,1135037413527748797),(545,100616857894964),(548,15436669062),(550,100617059221556),(551,4827787959666002072814074915397640),(554,11363757335096324431892),(555,106115624190109),(558,1139547055905251448),(559,16711876660),(561,93695662009130803884531716),(562,8782592875429558238986988423364612),(563,124807187562548),(564,13134568225872583925796),(565,9335169481973604876312),(567,1135011021691519029),(570,19647332212721736380260360),(574,11363757328498919055401),(575,1031427681042202664),(577,69288037731720674820661510648021286918),(578,124825501864207505133215748),(582,7379400237759766896661),(584,136902620020800),(586,15385052987366054699085),(587,18135916674775370298499092),(591,116560447348790),(592,120959769190545),(596,1044931881580167208),(601,17281728725311295388871088463302262801),(603,959364588843016244),(606,12953264180),(608,124807187431476),(613,8560262138234817093768),(621,4501446954581060010003),(622,15973638334),(624,8486204891529061244949),(629,16712015912),(632,1031422181739896884),(647,136905574121673),(653,16711753881),(655,689132665597231156),(656,15385134047211947704346),(670,954848892909838389),(671,1139547059999383672),(672,7969952819276588228755),(674,139102986608813),(678,1031424930250530868),(681,130857722978449),(682,468430991934283783),(683,100616455241780),(688,15436906723),(690,792353564936710433623025090592),(694,2109551357672841624852033526038545),(695,136353670496320),(702,1071984270166614182),(708,74957828426544600312111157),(714,16913473660),(716,783716505653289012),(729,1098981673708707892),(730,74961850249135622187843636),(731,16711360552),(732,959370086669557812),(736,584376917663376681140766351505),(737,16711360564),(741,12819341489),(749,3948067158065498464297),(750,106115154108468),(751,1098978924459884596),(755,26296830094017161244958745),(765,869298092913451057),(767,3800421132486070968328),(769,139103052660764),(770,1135037413527748780),(777,1044961021390094500),(778,13134545706772720951337),(780,9002853371271070253108),(787,419244659253953566905695262797196106547206),(788,563009332753899549),(793,257522056942897136030431387656),(815,7563957791726800871560),(828,1540287703248683081),(845,255046176679795873351960272937),(853,954809304853258265),(854,31133049971391630768676889),(856,1787965337157812228),(858,15237379929192672763923),(859,1823994134176776196),(863,3837386685926659776550),(864,3514653),(865,1751958533056086060),(866,3547445),(867,106115624206369),(871,1121506268646277172),(874,1052281676603528315020660416529),(881,3514649),(882,3547417),(886,139104663568468),(887,3547421),(889,3514655),(897,391859901187727385),(899,83573018370182),(900,3481897),(902,3547433),(904,1783483730447679532),(915,2531609),(920,107598198429891477224464425),(924,3547447),(925,7379400274594278998037),(926,235851083300934),(927,1261048032200433681),(934,3547457),(944,3481929),(951,262470492037476332793191841836),(958,2941269),(959,4612172453921891459101),(965,89766579484054497595400233),(981,3449191),(982,3481959),(986,37782141979267693182976025),(992,1860053722890649650),(998,117111478821021),(999,120960775856273),(1002,139102718173332),(1003,3467936037169352932579636176921313463501062169),(1004,2398324456702026702877),(1005,3121473),(1009,126034354072493372836585513),(1012,31133566511758590756855849),(1022,3800421139084684468265),(1065,107598235323386772274618404),(1078,11363649245956488470569),(1085,51177427936563469212387987540404125700),(1098,51177427936563469212387987541813526534),(1118,121508921057344),(1144,16644669560),(1146,1261043631872221204),(1150,9150409303414520447096),(1152,1396151622304153631),(1159,16913170556),(1178,93091014645392451370721300),(1196,22951944277),(1198,12953575596),(1200,3416421),(1202,391851652635893768),(1204,3383639),(1205,2810185),(1207,3837386685926659776553),(1208,463918595274367017),(1209,3383607),(1210,2287643984012358393864),(1211,2287643992258695602196),(1215,1400686560898859058),(1216,8117288054694178078860),(1217,3726625148993387438105),(1219,2213857015963857395732),(1220,22951944243),(1221,170428463505461),(1222,3800421132487614677033),(1224,1387177408666705956),(1227,120959769247897),(1228,16980426854),(1230,257522056684620191652699734036),(1231,89464237222577361335427080),(1233,119307280253000),(1234,119305065267224),(1238,2793793),(1242,3800421139085892550676),(1243,3800421137435417001991),(1245,139104932921560),(1247,19647073949299154459271185),(1251,2548021),(1252,16779108542),(1254,3416405),(1258,1098995421161300169),(1260,8560262142083443753095),(1263,160950945671151468505186172948),(1268,66498890009041004088467476),(1276,1265619802891370516),(1286,584377824689800799288105926788),(1287,544992183452082217),(1291,130857454837965),(1294,105015844151461),(1295,3416373),(1300,391859900382445593),(1301,3210116307782828728345),(1303,4464580469338163879961),(1304,227054990057510),(1306,12819292332),(1310,886464203882927368394676707396),(1312,206716307038249),(1313,188023401275399),(1317,3383655),(1320,15384967400829514850324),(1323,450657326871423860490423754777),(1325,118761216057504),(1332,8560262144832491298952),(1333,16711852233),(1334,900803498021822473),(1338,1387141674270367780),(1340,16712007893),(1341,1261024940040331272),(1342,120960776151185),(1345,9224471039422762541239),(1346,3514711),(1348,3210116313280856645670),(1349,126034243319974085320417305),(1354,8412616123095850721344),(1358,130857454665901),(1362,391851654179627046),(1363,12544240884268099321929),(1366,117111142981785),(1367,12618644930137408454743),(1369,9298230997419579277484),(1373,1044945627623137416),(1379,1071984270166999240),(1383,12544348975607361216585),(1385,9150485859658302169097),(1392,31133566403653505653219348),(1396,31433842382079912250122248),(1398,3210116313278843133972),(1401,3991977687542609296293890848450006720660520964),(1404,3394583760613008416788),(1405,27808430166941764950327304),(1408,1396151622304055327),(1410,16980492478),(1413,1265568125979082825),(1415,14905446623357811671084),(1416,89464237222577360865640456),(1417,62870636653085369849487502),(1420,9224471039422963835027),(1421,954848893111279751),(1431,279256165937225748),(1433,8744747601617900642452),(1435,130857454641328),(1436,1368207),(1443,7221379655909367276171702131302441),(1445,10330505479787026571289),(1448,2150128559605231334346751075393563),(1449,27808430103891370167140360),(1450,2040021),(1452,10201784453),(1455,50583374045204),(1458,30528587061584315375886356),(1462,841868142865338988141386137620),(1463,693321382779867158128326074393),(1466,106114684666013),(1468,109413689344135),(1471,1044953874296242312),(1472,2040009),(1474,108202661339699891323461673),(1475,792717656788680840),(1477,2535563671855448907461402672087084),(1478,3800443658184346378260),(1480,136347764326487),(1482,14905446628856175190060),(1483,15385147564608570695757),(1484,89464348029149190027550728),(1488,1121524414547656776),(1492,3481957),(1496,3210003713942310035476),(1497,124830741496164911380095017),(1501,869298094457749649),(1506,25692699261630871540932613),(1511,1035953266741813289),(1515,9150490359409638965264),(1516,130857253281968),(1517,386578382959305066761281567924922548912145),(1519,139102449238040),(1520,16980279380),(1522,108202919607636519171989542),(1525,1396151622304178207),(1528,12544240881519320178708),(1534,37782068178761906154315796),(1535,13208332683068834390054),(1541,1040450274668380295),(1544,6896593732291355463455466140115026),(1548,14832345172),(1552,11363487112520941248532),(1555,100617260728470),(1562,1396172513025105961),(1564,5030423856781230768170589231456276),(1567,900819985864597567),(1571,31132533327436932286980103),(1578,8560226109437932413064),(1580,118761551667360),(1585,16711983305),(1586,14942159953224739758086),(1595,27808430076882417256439828),(1597,7969817696441138839687),(1598,125907840344240),(1605,1873554075674099785),(1614,18858303573),(1615,3800484172986658922525),(1621,1031443076219510932),(1623,391859898973102100),(1624,1031434828875595929),(1626,544992731664162824),(1627,16980435134),(1629,1099005318041018569),(1632,120959769223321),(1636,120960775823505),(1640,119688268305299409180672066),(1649,15504023752),(1650,127558852591782),(1657,869299194304897169),(1660,6896281736338326593711902633959430),(1661,31435023117832310411698184),(1662,15973490865),(1664,108202919607636519910301769),(1667,10330307299411780313096),(1668,105015240130715),(1669,112710479192197),(1670,604183655912936430039030988932),(1673,119996218156275477900427289),(1676,73752887684684622807498900),(1678,4612077878327770497053),(1679,19647073881740212246355976),(1682,14610298723676822274079),(1687,106115489988761),(1689,139104865648760),(1693,136905573990601),(1696,16980287693),(1697,31133566489232894025154598),(1700,136354274648184),(1702,421967749342159459622661963987299036446724),(1707,207263780757542),(1712,66527433515093),(1721,102816619528358),(1722,15503728817),(1724,16711983320),(1725,16711983257),(1731,136904567357641),(1747,1261043631872221192),(1752,2040037),(1757,16712106185),(1759,869291495843684413),(1760,31133566480230643780583444),(1761,9150292209824074612856),(1765,129757942980784),(1771,1261030437732687889),(1774,1387141674270367764),(1778,106115624206489),(1779,1261037034802487321),(1781,8781695141205171814550),(1790,15237573608719084118071),(1793,2040039),(1795,178283314408939000453610389508),(1798,16980418780),(1808,99135754523020228232028167),(1810,2150190453584401461496005454520324),(1820,124833028351989302738477094),(1822,8560325196876743254212),(1825,227054990114871),(1829,28790415445),(1830,20871569493),(1840,954848886466486293),(1853,106113676853272),(1870,136904834859108),(1880,9298203975272059502796),(1883,1540278906820042759),(1891,905307647808536712),(1917,106115691372716),(1923,31435281412784490321313800),(1930,12953510045),(1933,9150287705672744869909),(1940,3800484193329906098249),(1954,136354274189432),(1955,9150557952439397621880),(1956,1117011465380962424),(1958,37782068178762455910129684),(1961,1116958682648141879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756145 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235c46586291071 0xd4c129839480e3 0x17ac0388023121e 0x2a417b80791b96) (w 0x734018844b0106 0x1c6070801303a2 0x2a471e8417001d 0x1c428484c9032a)) (q (w 0x182038c03101c2 0x1c407080310896 0x205c52b885880c3 0x209c64f88248133) (w 0x28bc424409d901a 0x2f3c04c809d141e 0x1840ca802b00f2 0x6bc018844b00e2))) (q (q (w 0x38400981d1039a 0x9bc58d83268027 0x188c30882ef16ea 0x132405482f7019a) (w 0x38400984bd0062 0x85c6ab8a4080c3 0x127c1298195124a 0x112c03080790046)) (q (w 0xc9a030c0e10062 0x181413c818b0306 0x3343088e3d082e 0x1324311802b0a12) (w 0x18405482f71b96 0x38401880130106 0x205c1d187f680e3 0x6bc0388013097a)))) (q (q (q (w 0x384225807903a6 0x355c33140998062 0x5c04c82170046 0x276038803100c2) (w 0x1dbc5a885290a41 0x18c42478507087e 0x3c1dd83b90c56 0x8e454283430682)) (q (w 0x1ec43d487af0e72 0x85c41486070b0a 0x2ce01588250aba 0x17f44ae80d707c9) (w 0x4c25e8621001e 0x18400b84c901c2 0x3260708cfd0062 0x35e00784dd13a9))) (q (q (w 0x20343f580b30191 0x74c0e688271cf6 0x1e4001808300d6 0x1c45e780990896) (w 0x4c25e80230056 0x3840188061002e 0x1bc04e88048027 0x1c45e78013196a)) (q (w 0xac07081d3035e 0x6540188061002e 0x7e2009c03101c2 0xc4c011c0810112) (w 0x4ec08b85de8063 0x12a4044807c80c3 0x166430c82e10306 0xccc06a827700c6))))) (q (q (q (q (w 0x14ec007406b83fa 0x7f4309800e80e3 0x17dc506407984ee 0x2540e380248107) (w 0x172c13340258a2e 0x16407e4099868e 0x92c22b409d84da 0xf9a059c1cd07d6)) (q (w 0x2a404a851703a2 0x18445ec8ab28193 0xfe139803f05de 0xf2401182ed0331) (w 0x15f46f583490276 0x38630682c5045a 0x6a2075c4c3001d 0x8a401b8283061a))) (q (q (w 0x157c0bd81fd0666 0x541004135858a 0x7f41998cbb0842 0xc2c12e401581b6) (w 0x5600a813481b7 0xf2451a82ed05f1 0xb14185822d0692 0x54e140887a826b)) (q (w 0x118c1dc83bb0e21 0x26e04d82be82f7 0x5ce19981730519 0x60e18484d70f81) (w 0x54e1db81531a49 0x63e46184bd102d 0x5420ccc21902a5 0x18344e4825b0b76)))) (q (q (q (w 0x12f441241518992 0x17dc1ea41a391c6 0x183408e800e83bb 0x25e0948096823b) (w 0x4a6054809514d1 0x26720fac22d19c9 0x16840f38ae10c62 0x7e6138866e83ef)) (q (w 0x56602d815915a5 0x512008c0111301 0xb342a9414580de 0xa8c152803b01a6) (w 0x74c5dd83eb1df6 0x20411e40d3899e 0xa62100c2690952 0x21ba04fc0a1013e))) (q (q (w 0x47449f406d80da 0x1b6036892a840f 0x132a055c0ab1195 0xc9425442278126) (w 0x260c492422984d2 0x260c46742399276 0x2b4c683423d9196 0x3fc24b424b9012)) (q (w 0x9660178caa84af 0x23aa12ecb91126d 0x36fc6ee4261883a 0x1b7c36e8a1f086e) (w 0x338c49f414b8296 0xdac515426583ce 0x5c49582f707d2 0x2022137c82d126e)))))) (q (q (q (q (q (w 0x24fc1ea82fb071e 0x1e142f581750dca 0x242406f877f0702 0x41c20e89511296) (w 0x9c6416893709a6 0x24fc139cc7d11e1 0x24241f4836b02ea 0x189a140c9371296)) (q (w 0x11a452189890bda 0x287c4b089690c2a 0xa360f386df0dba 0x259212bc38104ad) (w 0x247421c88f102b2 0x21bc49b8257109e 0x20b4475841d12a2 0x7ac1488d4c8533))) (q (q (w 0x1ce44b0810301ea 0x86c0a5855d0b3e 0x56449f87910f12 0x23c40178397154a) (w 0x252c484853714fa 0x73448e84390602 0x254449b8257109e 0x6dc40488eb083a)) (q (w 0xbe437882d0532 0x2024017851d1e91 0x95c4278299036e 0x10744a8882d10de) (w 0x25a41cb402f91d6 0x213c07f824b0dba 0xbc46a8f1501a6 0xbdc017c82d128e)))) (q (q (q (w 0x34e47580cd11d6 0x6446ba83c716e9 0x95c4a3892b109e 0x21bc46a8971085a) (w 0x10744a8882d126e 0x52e069891d11d6 0x375a017c02f11d5 0xbec40482eb0dba)) (q (w 0x21bc4758947005e 0x34c48e882d126e 0xe04132822e805f 0x23ac20e895101fe) (w 0x20b448e80d300ea 0x3c54475402f805e 0xbe017884f0296 0x5f421d847d02ed))) (q (q (w 0x264428289891622 0x1b8450f89690e12 0x79c03a86df0dba 0x9bc350862281a7) (w 0x73426480a905ee 0x1f3449587fd11d6 0x24dc4378257109e 0x23ac20e8951105a)) (q (w 0x153c238414b805e 0x9fc22488f1094e 0x2a417b829f1b96 0x235401784c911d6) (w 0x24fa0acc9470296 0x1b7c0158a1f05a6 0x20b41388de71256 0x23ac20e895110de))))) (q (q (q (q (w 0x5de0ac8947005e 0xbec40481b71451 0x24ac08383c50502 0x5dc42787cd039a) (w 0x251c0a588d502b2 0x23ac437882d126e 0xe045d8414b805e 0x52a0acc0ff0362)) (q (w 0xbe475802f032a 0x2fac16281f511a9 0x10cc21c8973128e 0xcc6d389650dba) (w 0x20b448e893710de 0x6ac49f414b805e 0x10cc21c894701a6 0xcc5a585e712ca))) (q (q (w 0x24dc4a5814b10de 0x974416891d005e 0x213c0ac886e81a7 0x52e416825d126e) (w 0x52c0e5865f11e1 0x16c569807505be 0x34e416891d01a6 0x17020a5c0a9044d)) (q (w 0xcc5d841598bea 0x9741bb882d126e 0xb5c478402f805e 0x3c4083892b02ef) (w 0xbe41680d3005e 0x8b41a680310261 0x46404b4031858a 0x15845418282812f)))) (q (q (q (w 0x4843088e0d0a8a 0x19ec65b8b050a7e 0x14fc14740d39a82 0x34e27186ed01a6) (w 0x714059823512b9 0x14bc794893e82fb 0x251c100892b04ee 0xcd414e80cd046e)) (q (w 0x254449b884f08de 0xd6c064891d083a 0xbc17b8d2f1bca 0xbc475817d11d6) (w 0x156424e88f08193 0x17c107804482fb 0x84016843b0182 0x2022022c56304ee))) (q (q (w 0x252c484808f0186 0x1cdc37983b5005e 0x29d414384550212 0x25445f58733143e) (w 0x21bc3ec83750282 0x17e49b88d50192 0x83c49f8d43128d 0x12a41338045058a)) (q (w 0xbc48481cf1012 0x29d40ef87350602 0x24dc5f58733143e 0x23c2022c8d50192) (w 0x17c022808f98b2 0x115453a80f9050e 0x1ccc1678951143e 0x21bc5f587d90282))))))) (q (q (q (q (q (q (w 0x2354064893706ea 0x116017850d123a 0x71c29b817d1559 0x1434022805f909e) (w 0x16244954045805e 0x23540648937008a 0x145c09488f0808b 0xf9a060c02f008a)) (q (w 0x24ac0e4884f038e 0x2a443783b50182 0x3240228517012a 0x116017893711aa) (w 0xcec017804700d9 0x19d403b4047808a 0x34042c382b5043e 0x157418f87251496))) (q (q (w 0x9dc133893f03be 0xa1412282ff0b36 0xeb40a3834d0262 0xf41158439069e) (w 0xc40788097128e 0xcec49b894b02ca 0x71c427837510de 0xbc022850d015a)) (q (w 0x23c201ec04711d6 0x254401e88fd02de 0xbc022891d0482 0x51c13c8178807b) (w 0xc4c0778163038e 0x8c08c84df0276 0xbc022850d007a 0x77c6e0893e807b)))) (q (q (q (w 0x8ac098826704ee 0x71c0af80f11b86 0x51c12281c1109e 0xbc0228031128e) (w 0x247401e892b09a6 0x342c4784047926e 0x3844a381c1109e 0xbc022804711fa)) (q (w 0x24dc48e803d1256 0x1de3098082808f 0x10bc7a2804f11e1 0x9540e0884f00ee) (w 0x51c126834d048a 0x4ec1898031128e 0x24ac02380230112 0x11449b891d007a))) (q (q (w 0x8242244023805e 0x19405480450062 0xbc01185170992 0x9b411684488063) (w 0xc447e813d0072 0x2540548b7f00ca 0x11401185170992 0x26fc4044023805e)) (q (w 0x8c01781cf10de 0x14340e8808e8063 0x1434018808e8073 0x17c017803911d6) (w 0xc646a802f0a1a 0x3ec23287910a01 0x338c49f81e70752 0x10544a5898d128e))))) (q (q (q (q (w 0x2354180891d178a 0x24dc018892b09a6 0xec06340318046 0xa5c01ec0af1626) (w 0x1160d2819d074e 0x2474017803900d9 0x24aa01cc0310676 0x24dc28680478382)) (q (w 0x13e48e884f005e 0x17e4cf81d90e09 0x17c49f80b911e1 0x1cc4278375005e) (w 0x23ac01182db123a 0x13c02380398072 0x24742d3884f126e 0x11c4a38d490046))) (q (q (w 0x24744a3884f126e 0x17e0698d32809f 0x1b60e7850d011d 0x251c0278809008e) (w 0x213c48e802f126e 0xe42d68206808f 0x1434023891d0046 0xcc44958d49005e)) (q (w 0x2474011811d127e 0xc402f8951109e 0x16c430e4039808e 0xcc43bf893f0bd6) (w 0x133c036892b09a6 0x11c30680391012 0x24dc427805f12a2 0xc448e8023005e)))) (q (q (q (w 0x267c203878a8073 0x7940cc40478b5a 0xf6c0c9824f03c2 0x1e443a6870d0d8a) (w 0x338c4a385a70cf2 0x24ac2698047127e 0x23c426185590a1a 0x242403982db0376)) (q (w 0x247401189371296 0x23ac22e895106ee 0x71c018886f1e2a 0x35ca023c02f0072) (w 0x33c179820d1672 0x1146e1815d0076 0x133c66488f10162 0x117478a80471012))) (q (q (w 0xc401c802f038e 0x2542018c0391e8a 0x27c0c4403984c2 0x25cc35a86c10682) (w 0x724392872d0772 0x134c086852f03de 0x254400b83811256 0x1f6447581d1083a)) (q (w 0x252c48488d50602 0xc4011802f126e 0x275409c403b8366 0xd2c31d86470626) (w 0x11607889df075a 0x5b42ae85a115e5 0x61c4a380a1087e 0x1b040a8818917b6)))))) (q (q (q (q (q (w 0xeb41d883b71496 0x24d44ef87250e5a 0x134c086852f0216 0x79c02282d71256) (w 0x6cc49b894b1212 0x23f402f895106ea 0xb6c01d88f1055a 0x21bc01181d111d6)) (q (w 0x116017884f0062 0x171c20c811d1c79 0x145c4788045127e 0x11601884c9005e) (w 0x96c4b98c35128d 0xec0f782cf0e4a 0xc4437802311aa 0x4740268cb08077))) (q (q (w 0x2da023c5170b8e 0x942026c115078a 0x54402e89470b42 0xf6c69283ad0d62) (w 0x5b402688eb05b6 0x1d1c0c481870142 0x1cb450f87090d82 0x79c08583210e56)) (q (w 0x43401d8047127e 0xe0415684a509a6 0x254447885231256 0x1142358997002e) (w 0x24dc4a589090366 0x145c22580230286 0x213c017803110de 0x14f402b81608047)))) (q (q (q (w 0x12b425282bf00aa 0x73c03684a111e2 0x145c01188090122 0x8e01780310992) (w 0x8c01dcf451981 0x239a011c02f0062 0x238a017c82901ce 0x237a018c82501ce)) (q (w 0x208a022c82101ce 0x14540fc400d801a 0x1360458938808f 0x13e046808500f9) (w 0x15e40f80e711b9 0x8a02ec3011319 0x8d45ba405f8cd6 0x2082036c95d078e))) (q (q (w 0x361c49140738156 0x1b405940838a2a 0x22e13d845880db 0x2484327850b00bd) (w 0x1b7c0a4405f8046 0x36c449782c10542 0x1c0838e031262 0xf84011804d00be)) (q (w 0x2d541b0405f8046 0x1b1a046c0230b2a 0x23e5978987075a 0x1a446e8a6b11bd) (w 0x27e6d88156812f 0x39844218381011d 0x142c04f88cb00da 0x8c15582f7008e))))) (q (q (q (q (w 0x11c53c88de808f 0x11e01184eb011a 0x14bc0478b8d11a1 0x23608384150702) (w 0xf940d783ad12ed 0x41c047836b07da 0x23c0368838811f 0x9fa046ce03011a)) (q (w 0xbdc04682f70a9e 0x17c01180690556 0x69c06e81f2811b 0x1e2439b872d0812) (w 0x392c11889b515da 0x26dc08384390cf2 0x27a2047c4d30602 0x237428a84c9117a))) (q (q (w 0x347441d885b011e 0x41c20a88c30602 0x380c47288d900be 0x23e023808d0046) (w 0x1e0421c827b01d9 0x23742ae859f0ef6 0x2e044718a9516da 0x2394047833b024e)) (q (w 0x8c701808d11b2 0x17c023810709a6 0x2ffc10d82dc808f 0x1eb41ed873f0042) (w 0x1cd43a286dd0e4a 0x10e45ca898b086e 0x180a010c301188e 0x29e44cc83570492)))) (q (q (q (w 0x8c2758e0301d2 0x236225805f008e 0x23e01184eb14f1 0x1d1439282af07b5) (w 0xed443140a1886e 0x1adc39080210142 0x261c08180f5010e 0x249c1bb8301188e)) (q (w 0x23c49286ab0872 0xc023808d0b2a 0x8602f80231c06 0x21e01180cb0b29) (w 0x11e401680590891 0xf6c0ef805b059e 0x1b8c3a28a751b4e 0x1ccc39b8973143e))) (q (q (w 0x13ac4318901076a 0x11c1bb83011c06 0x244426480230a2a 0xb60108087011e) (w 0x6fc2ac8c191085 0x1454264802d035e 0x11c010808f1222 0x23c46540218046)) (q (w 0x14540ab40218042 0x19bc33481270c9e 0x8601184eb0042 0x11c01087b50829) (w 0x2a2c36f402d80be 0x41c434893b11ea 0x219a02cc41506ee 0x6e470180590462)))))))) (q (q (q (q (q (q (q (w 0xb40dc8b8110c2 0x8c02f8021024e 0x2d5411c4021808e 0x840118e031b62) (w 0x36c45aa823c805b 0x17c011802d12e2 0xb0c47140478042 0x380c47288c31b62)) (q (w 0x84011804700d2 0x380c5c0891680b3 0x106a043c023008e 0x36ec464408d9b62) (w 0x11c327808d0586 0x21e04380210046 0x2e0446483d11221 0x8c0238059010e))) (q (q (w 0x29ac48b404780be 0xb8c146814c80b3 0x36c411c408783ce 0x23e01080231c06) (w 0x8a000c00106c1 0x2d5404f40a196aa 0x27e01180470896 0x23a04bc023012e)) (q (w 0x17c27180210d5a 0x100471e408f812e 0x132463188e303ee 0x237447285d10a2a) (w 0x25c083808f00d2 0x23e01180211c06 0x17c04f86ad0059 0x164492402d8042)))) (q (q (q (w 0x1c9c49a40599c06 0x1ffa04bc0ff1bce 0x76436f8dd70f9e 0x218404b88410a6e) (w 0x29e40cf859506ee 0x2342d08a6b0a16 0xb402c808f0042 0x21a023c023008e)) (q (w 0x72c52d40878372 0x16c0378b7f1002 0x218c0dc835d010e 0x26ec0f3890f06ee) (w 0x244428a84c90106 0x17c02c80471742 0xb404780230042 0xe6424186de808f))) (q (q (w 0x5d402cc1b911ea 0x2464477886104c6 0xddc08384d3122e 0x79c49d4087882a) (w 0x380c4348c6307ea 0x23ec02c8866811b 0x10541bb810718c6 0xfc4435817480b3)) (q (w 0x1640f381f707ea 0xddc043808d04c6 0x11c20a84d3020e 0x8402f8e03005a) (w 0xc8a010c08f0046 0x8400680230d36 0x11e4e38bea805b 0x380c49d834510d1))))) (q (q (q (q (w 0x35e449140598046 0x249403980450d36 0x16dc28c800d1c06 0x17e01180211042) (w 0x20c436804710c5 0x16541bb805f1222 0x208403985b717c2 0x8401180a1008a)) (q (w 0x11e6d88022808b 0x3402382311049 0x380c2db8827008a 0xe2202fc0210046) (w 0x8640b3407381d6 0x43c1bf879d0f46 0x1cc42ae852b01f6 0x1fa41d4840703ce))) (q (q (w 0xba42d380470062 0x11420a8023005e 0xbe010805f001a 0x8c701802d104d) (w 0x35e449d402d8042 0x3402e80231c06 0x17c017802d0a32 0x162016c0210046)) (q (w 0x17c01685630d36 0x11420a802f06ee 0xae2016c021001a 0x1eac30482d1018a) (w 0x100c35b889502a6 0xc1471281850b0e 0x30840e184090c5e 0x5ac50f8a510636)))) (q (q (q (w 0x1054017837709a6 0x3421c8829008a 0x8c70188270b4e 0x322a018c05f0042) (w 0x25ac710404789a6 0xc6202cc5a71d6e 0x12d43178be50486 0x1eb42298459147a)) (q (w 0x44433c878d0ec2 0x3ec08784e500b2 0x203c0238a1f0062 0xddc269852b0a4a) (w 0x20a40228415005e 0x209c2d3800d0872 0x17c01080231c06 0x156c15983188063))) (q (q (w 0x285c00740478c5e 0x1e343d685830c0e 0x139c20080470cf2 0xddc2698a1f139a) (w 0x3421c8415005e 0x17c70188270b4e 0x8c412864d0b8a 0x322c01080450062)) (q (w 0x209c006804509a6 0x11e01080231c06 0x209c02380310fd1 0x3402280231c06) (w 0x88a018c05f0042 0x71c382816900b6 0x43c27087e30086 0x101c0f380f101f6)))))) (q (q (q (q (q (w 0x19bc2cd8e9d0752 0xddc02f816b1c06 0x340228415005e 0x8c0188519005a) (w 0x1c4039402d8042 0x35e40e08847008f 0xc428c8045001a 0xc601680210046)) (q (w 0x14ac3af87a9029d 0x3ec08787e30086 0x79c2ae87e90bb6 0x169c01883a9080e) (w 0xbc1bb802d0872 0x34022841500be 0x8c19c802d8042 0x146c02b402f8042))) (q (q (w 0xbc0118021005a 0x380c28d89168063 0x10e0178023005a 0x246448a848d02e9) (w 0xddc2db802d02d6 0x3402284150062 0x10c28c8d790042 0x146c011802f008e)) (q (w 0xd22010c023005e 0x4404d4023844a 0x82008c0b1016a 0xbdc31140218026) (w 0x2dfc605841e805b 0xbe28480a9009e 0x5c16f854103a9 0x96c284802f001e)))) (q (q (q (w 0x3164007402f832a 0x10e28681cf0063 0x208a022c01304b9 0x4c4164047803e) (w 0x15e00988ea809f 0x23c202ccce3128d 0x4c010812b04b2 0x844587405d809e)) (q (w 0x23c202fc343067e 0x4c13b81fd061e 0x4744a340718042 0x1664b8805880e7) (w 0xac48e80710246 0x8408940838026 0x9b42e582c8810f 0x9dc046c22b04d2))) (q (q (w 0x1c403a8964811f 0x2474091843900ba 0x1407189470056 0x84009808311aa) (w 0x29ec17586dc812f 0x23ac14d884f10de 0x1c403a8123012e 0x38c4a3802b123a)) (q (w 0x174009808311aa 0x14dc0aa402b8042 0x25cc71c405d8042 0xac2e283de80e3) (w 0x22407e402b8042 0x12f4470408380fa 0x1f2044c0211046 0x841c985b3073a))))) (q (q (q (q (w 0x25c0428036812f 0xbdc15384670952 0x7f401583330726 0xfda01bc02104ee) (w 0xf7a04bc14905ca 0x1054026409b8042 0xac6bd8820809b 0x286009892a813f)) (q (w 0x6a204fc02b013e 0x8405f40ab8042 0x2be01082a6815b 0x45a059c02104e9) (w 0x8408f40b58042 0x2e60108132816f 0xc5a05fc02103e1 0x8419740c18042))) (q (q (w 0x31601083328187 0xc32063c0210615 0x8419b40c98042 0x34e01082028197) (w 0xe1206ec02106b1 0x841c840e18042 0x3a601083aa81cf 0x1132076c0210809)) (q (w 0x8413e40ef8042 0x26010800881eb 0x4ba07cc021096d 0x8427840fb8042) (w 0x3fe010854c81fb 0x1662081c0210aad 0x842da41078042 0x436010845e8213)))) (q (q (q (w 0x16e2087c0210b85 0x842ee41118042 0x38e01080e28227 0x2f208ac0210d9d) (w 0x8419440bd8042 0x466010811a822f 0x18a08dc0210a3d 0x8409540638042)) (q (w 0x47e0108392823b 0x75a094c0210259 0x840fe412b8042 0x4be01084bc825b) (w 0x7fa098c021047d 0x841b441338042 0x4ee01084c08273 0x1209ec02103f5))) (q (q (w 0x8401a40058042 0x51e0108442806b 0x3520a7c0210315 0x8403540d58042) (w 0x1e6010807880d7 0x6320a9c02108fd 0x8407941558042 0x96010802481e7)) (q (w 0x18201fc021007d 0x840cd40618042 0x36e01080da82bb 0x63a0afc0210345) (w 0x840b941618042 0x4d6010813482c7 0x7a00ac0210029 0x2f40158bdf082a))))))) (q (q (q (q (q (q (w 0x132462a401f813e 0x845c6891c8043 0x11c1d082530a5e 0x32405580f10b6e) (w 0x204254809d05da 0x31403580d50106 0x9dc096857f0056 0x94c093882c8043)) (q (w 0x7c04f80211046 0xf6c16782728043 0xec1d0837b036a 0xed458089730e8a) (w 0xac28b8d7910de 0x2064b8891c80d7 0x25c44d140839af2 0x3410b806b0106))) (q (q (w 0x7e00f80210026 0x4bc00f8d7b0add 0x35e4416401f8056 0x25c44d2406b84a6) (w 0x7c411825300d6 0x1cc00fc09f0042 0x13a010c0131af6 0x7c01088271c06)) (q (w 0x86094807c803f 0x50c43780331a3d 0x20e1df892080d7 0x86c05d8b8b15f1) (w 0x53415b83da813b 0x41407b86e30e8a 0x31dc05d873712e6 0x1a143418675067e)))) (q (q (q (w 0x27e10e83b50c56 0x2e0405ec32b11e1 0xb7c03c40c9825a 0x1e44372873f1012) (w 0x134c00a89470cf2 0x49c4958937123a 0xd0a00ac02b0192 0x24dc1028f531c9a)) (q (w 0x143c00a802b1256 0x247203cc0c50b8e 0x219202cc93700b2 0x85c43283b508ea) (w 0x380c489893100ea 0x30fc72682f48193 0x4a6015808312e2 0x4a448b85e710d1))) (q (q (w 0x1e402c8e030192 0x5600f8013002a 0xb411482c704d1 0x6c457d402d85ee) (w 0x134c437805b0a5e 0x24ac25483a11e36 0x49c17b8037126e 0x243c0a1812d04ee)) (q (w 0x24da01bc02b083a 0x380c2b740798102 0x318c248408191ca 0xac2b7812712e2) (w 0xbc40ee40c9800e 0x375c51886dc8253 0x59608f8cf30052 0x3c6c29781b1012d))))) (q (q (q (q (w 0x24ac0a181650742 0x2474094895d10de 0xdc10b897100d2 0x243c00f80130192) (w 0xac00a80070002 0x112c03480728003 0xdc6d8805880e7 0x4c000808100e6)) (q (w 0x600f802b002a 0x235200acb0b1695 0x600080131b62 0x7e40f81151239) (w 0xde487804d1a65 0x2bb202cc303126d 0x105405d809d087e 0x3c6c5fe407389a6))) (q (q (w 0x134c01b81430742 0x23c08d4081926e 0x54c096802b1042 0x1f204bc00102aa) (w 0x4b406280ff01aa 0x234027809d8002 0x4b43308d610b36 0x2ee023800102a6)) (q (w 0x4b4416808f0139 0x2ec6d8800102a6 0x26c495408f812e 0x25e01582770026) (w 0x31c07e811900f9 0x2f204ec00102aa 0x19e448e40bb825a 0x37c3bd89690176)))) (q (q (q (w 0x9dc046809d0742 0xac49b894709a6 0x40a9812d01c6 0x49c04780970026) (w 0x3c40b18f1a811b 0x282047c001018e 0xb6c25940978056 0x1dc014891d0b36)) (q (w 0x12c14b8b8703ba 0x1f442780dd00a2 0x3c4031820f01a6 0x424081814700c2) (w 0x94c41680ff11fa 0x11c01580c5012e 0x12e6d8808d0002 0x9aa028c01304e5))) (q (q (w 0x23c450b81590c22 0x171c2648f45011a 0x2dba028c0510026 0x23d2030c91d1616) (w 0x144047812b13f2 0x251c04080610b8e 0x28409184d30026 0xf3c00080e30056)) (q (w 0x36c4046804b0286 0x12c009886e8097 0x4bc410404b9b62 0x4bc027405191be) (w 0x186025805780ae 0x3b408f8f1b1871 0x23ac43781310226 0x48c20a84d30026)))))) (q (q (q (q (q (w 0x401580c50142 0x36c403081430096 0x2dc05c807c8003 0x2e409e80aa8057) (w 0x464010404b8186 0x18614582dc8043 0x343203bc0e90415 0x4c49f408d8c8e)) (q (w 0x25e5cc8288811f 0x2764e68b9719f1 0x2d4a008c1cb0021 0x24ac78d852f080e) (w 0x2aa05bc84f0286 0x53203bc00100ee 0x45c00740ab993a 0x23ac097882c8173))) (q (q (w 0x1b0c37b80be8177 0x23e000808e817b 0x408880f30119 0x17416b8120811b) (w 0x34202ec5090166 0x97c31282cd014e 0x754049814b05be 0x24e00084c90152)) (q (w 0x2cca059c0c30249 0x421e82a506ce 0x1ebc268873c817f 0x30c3038d011a32) (w 0x316000891d0872 0x32600980b91059 0x10cc20084370359 0x21bc032847b076a)))) (q (q (q (w 0x213c29784c90152 0x28426980250a2e 0x48c02280950192 0x96009882d11aa) (w 0x23c05982310141 0x9448e882d0246 0x3142b240658026 0x6d421b874501d6)) (q (w 0x23443780bf076a 0x1574061811d0a1a 0x167c41688d50d02 0x194427837b0872) (w 0x48c0098025123a 0x2f205fc08f008a 0xe9410d801d0bde 0x2ea45ff845910a6))) (q (q (w 0x1e045258dfd0ec2 0x101c29784e70ef6 0x213c05f80a109a6 0x24742cf843900ca) (w 0x23c022855d004a 0x4c46a894b0246 0x23c420b89d8803b 0x132405480170126)) (q (w 0x1424340805d079e 0x4c00e80450286 0x2a2426d8066804b 0x1961da894b00d6) (w 0x25842c081ed0779 0x1d143a384370306 0x19e2ae82d907b6 0x1cc183897f1201))))) (q (q (q (q (w 0x1a2c03280670127 0x1a3c29286830a56 0xed40dc84d30aba 0x273460840659296) (w 0x2a24399805b0866 0xed42698b0100d6 0xdb41bc807280cf 0x1a4c3ed83da80d7)) (q (w 0x1ac04985ef05b2 0x15740328067013e 0xed40dc84d30896 0x9405080a90992) (w 0x1144a588d5003a 0x48c0098003011e 0x4dc0538dca80cb 0x1944048bd705be))) (q (q (w 0x1c0c42786810152 0x11409180250142 0x21bc0008013003a 0x36400440258026) (w 0x1c8c030400982fe 0x213c1bd8c6507b6 0x6c39f81490012 0x10dc3a286dd0f3a)) (q (w 0x157400181b9076a 0x86c1188555008a 0x48c00e84390d7e 0x23c012891d0b3e) (w 0x4c437801311aa 0x1f407a8b188013 0x31c1e580228037 0x30c015801a803b)))) (q (q (q (w 0x53c04c80dc8037 0xd341a48049146a 0x12c07c801b0456 0x6e00e80c70186) (w 0x8601080e1015d 0x2a9a011c0951d8d 0x8c48e8bff0efa 0x41c05a884f0a5e)) (q (w 0x83c115814f00fa 0x24fc47e8103028e 0x2842698415003a 0x42bf85610036) (w 0x8c15688f08047 0x240098123105a 0x8c448e4023879e 0x284091893f0046))) (q (q (w 0x158400480130036 0x8e00083cf0afe 0xd340a7822b0041 0x9600e80c7028e) (w 0x28d40a782ed04cd 0x8ac04283490792 0x48c118891d018e 0x2400d80a1127e)) (q (w 0x4c1e7857f0ac2 0x4e414140458002 0x4cc072814f146a 0x114383807d0042) (w 0x50c00e80e1004a 0x2d7a012c0230012 0x944278f1b0a5e 0x2840118143082a))))))))) (q (q (q (q (q (q (q (w 0x158400480130036 0x409183cf0afe 0x11040518e06804b 0x5b457d8503077a) (w 0x134c484894b02e2 0x6240c3877b12d2 0x14bc06f87850dde 0x50c78d8415109e)) (q (w 0x64002844b10de 0x84427841506f6 0x74012800b027a 0x24009801b0142) (w 0x48c1e7857f0ac2 0x22a00cc0010046 0x24742cf8439080e 0x1dec3c087610032))) (q (q (w 0x4f4010884f01be 0x48c01180250016 0x157400e801b0142 0xcec0098909127e) (w 0xf3c2bf85610012 0x2cdc75840098002 0x4162860d01d6 0x1a8c165808c8017)) (q (w 0xb1430680eb0172 0x3d4286811d0186 0xf3c41680b3023a 0x660098009128e) (w 0xcc56983b5089d 0xb1430682df10de 0x50c0a0802f0016 0x244a388d50032)))) (q (q (q (w 0x2aea00cc0130246 0x18c427401b812a 0x247456381810276 0xa416581bb0036) (w 0x56c16f83b51392 0x3ac005825f10de 0x251c49f82c50c1a 0x34cc004831511aa)) (q (w 0x4c41681230032 0x153c0d0401b8002 0x16c5698d0916fe 0x29c22786a30196) (w 0x56c17682df1e8a 0x2a7430e825f0066 0x1834075800b1ea6 0x50c381884f058a))) (q (q (w 0x6418a8d330036 0x4c46a89470246 0x251a005c0010012 0x240058013026a) (w 0x2e06082128013 0x88447840098012 0x6628480a90992 0x247456985ff126d)) (q (w 0x3340d789470032 0x2ec47580fb010e 0x6605080090026 0xb41f2814f12b9) (w 0xbdc05484c9007e 0x2400988eb019a 0x247456980b68037 0x6f401c893f0036))))) (q (q (q (q (w 0x213c05d80871012 0x4c00488eb00da 0x66000801909c6 0x6406d815d00f5) (w 0x2c004801311d6 0x208428d89108013 0x2e400f400b8142 0xeb406b40198026)) (q (w 0x34ec027401b8c0e 0x30c00c881f0a12 0x2d6403b400b8016 0x23ac07381130056) (w 0x31c0618a6b0033 0x29ac0bb401d8012 0x1b746058bb28043 0x3c401588f500fe))) (q (q (w 0x21bc0ea83b50042 0x5c02e801311aa 0x1424005814314d6 0xbd2011c009079e) (w 0x1b744b980710036 0x85c01080f1028a 0x74c4a388090b42 0x24fc43788eb032a)) (q (w 0x29ac00b801311aa 0x24061800b0046 0x105c478401b8002 0x8c5bc813e8047) (w 0x4c010802b00fe 0x50c00b805d03aa 0x6c5aa80c70016 0x4c00e4017879e)))) (q (q (q (w 0x2c0a1801b002e 0x2d54009891c8017 0x2e04488400b8016 0x2082005c00b0142) (w 0x121200bc0a1021e 0x15b43a281e303d2 0xed4427837b07b6 0x6bc0e385ad05b6)) (q (w 0x23544a8880910de 0x1f54018894b127e 0x474286810f0086 0x203a00dc0010012) (w 0x2e143d887391602 0x20b47018827042e 0x4c00d8825102e 0x240058017008e))) (q (q (w 0x152c018401b8002 0x2d54027850d006a 0x15a00bc01b002e 0x5e00b805116aa) (w 0x85c03a81b91a3d 0x233402c88650012 0x242f3886e8037 0x102c2cd8096803b)) (q (w 0x25cc38489010c5e 0x1b7c36e86e112c2 0x24ec0dc8d1f1b4e 0x380c285866710d2) (w 0xb540618075003a 0x76000800912e2 0x6c00e8b5511a9 0x232a00dc0030026)))))) (q (q (q (q (q (w 0x7600983150106 0x5c005844b0036 0xb3c0ed401b8012 0x1d42ff89468043) (w 0x852011c00916aa 0x83c1198ae90042 0x3c31e863f155e 0x86004860d1392)) (q (w 0x76c50e85cb01b9 0x841e48a3511e2 0x21bc6d386dd12d2 0x16b449b80230c1a) (w 0x30c5aa8013127e 0x14005801700ea 0x8600080090036 0x84011c1570141))) (q (q (w 0x4005844b0036 0x235403c89468037 0x86004844b16aa 0x18844ae85fd11e1) (w 0x23ac67e80eb0322 0x4c0108e030c1a 0x6c005844b003a 0x4c00c401d8012)) (q (w 0x31c0a180c316aa 0x6c00e80230012 0x4005844b002e 0x2374097881e8017) (w 0x66271800a802f 0x6e00482471601 0x760d282e701c1 0x54430685bb0821)))) (q (q (q (w 0x20400540218992 0x104c61340238032 0x342c29d842f11fa 0x112c00988f10986) (w 0x960008019018e 0x118c2f781e30da9 0xf6c3a2874b12e6 0x14bc1bd82db0216)) (q (w 0x152015c00b0012 0x129415f80cf00a6 0x24425088f1095a 0x6d40158029039e) (w 0xec43783a1076a 0xdc49f894b1346 0x132446a812309a6 0x2c00c8013123a))) (q (q (w 0x10fc3eb402b8002 0x2c2d0896f05ea 0x78c149402d8012 0x6c05285ef06f2) (w 0x375c39c86d102f6 0x1e446d38d130562 0x123c43780330dba 0x3d4c4788e4312b2)) (q (w 0x252c015882d0e06 0xdc091893f1212 0x2c004801311aa 0x2d1a00dc0010032) (w 0x27344b089010c5e 0x25643c887890e72 0x134c009893f10de 0x6c00080090016))))) (q (q (q (q (w 0xdc09188eb11aa 0x6e00c800b0026 0xb3c27689ad07b5 0x31ec200862101e2) (w 0xd7c2fe83ad0d42 0x40c61380ad0476 0x23c415688fd01de 0xec1d0837b0a5e)) (q (w 0x48c26980371346 0x13244758005018e 0x6c009891d0042 0x8600c80090016) (w 0x72c058801d0cbd 0x16c03780f10052 0x23c40558caf0a76 0x6409180050026))) (q (q (w 0x21ba00ec00b0012 0x20b400e80238046 0x4c475801b0042 0xeb431a89c8803b) (w 0xa5414b83db01ba 0x1d3402081db059e 0x251c3c2860d032e 0x14bc3f48aa711e2)) (q (w 0x24fc01283a106f6 0x31c2698013006e 0x240058123000a 0xe0a010c0010032) (w 0x27343b08bf1159e 0x33ec36f86e1092a 0x1d44378b6f004b 0x101c2d68021105a)))) (q (q (q (w 0x6c002801d0896 0x24fc4848123006e 0x400988eb1296 0x6e00580090032) (w 0x36ec013401d9702 0x304330800d125e 0x400580090036 0x25c46dd8914801b)) (q (w 0x6c0608e031276 0x860048001001a 0x2a013c10f0035 0x6e4016402b8462) (w 0x7c48c8861187e 0xcec0018661003a 0x13400680210056 0x17a016c00b0036))) (q (q (w 0x1ccc3828b99172a 0x1adc3588cd1013a 0x3dc08284350876 0x16b403a8b651e0e) (w 0xc269804d080e 0x198416a80210676 0x380c016810f104e 0x2c004800d0036)) (q (w 0x8400e89168043 0x8600d8e03005a 0x209448a801510cd 0x134c00d810f003a) (w 0x2c0008009001a 0x1984118801e802b 0x3400a801d0036 0x3c4008401f8016))))))) (q (q (q (q (w 0x24267800f195e 0x151c086400f8016 0x29b405540118036 0x23240028011001e) (w 0x240068021003a 0x1cec7a6400f8016 0x2324002800f1082 0x74013801f0462)) (q (w 0x134c00d804d002a 0x3e005800d0042 0x1d443480251695 0x36ec2cd8917080e) (w 0x43c00288270cd2 0x23fc16a893b11a2 0x380c0068021001e 0x6c02680c10cc2))) (q (q (w 0x1600080090016 0x238c015801d11b9 0x238400d8e0311ca 0xf3c002c001000a) (w 0x3e0978004801b 0x4600281cd1e8d 0x33cc21583c70079 0x47c0e684c905f6)) (q (w 0x17ec4ba4015800a 0xa403781b715d2 0x168410b886f002a 0x47c0e6804f011e) (w 0x1422580690026 0x8c00780190012 0x112c034804f0026 0x251a00ac00f000a)))) (q (q (q (w 0x1a400a8013032a 0x22200ac0050896 0x13c00b82e90056 0x3c006801502be) (w 0x12e400840018002 0x10ec3588cd10c66 0x3c6c07b8105086a 0x14742698b651e0e)) (q (w 0x16b403a84070246 0x4c01c891d1296 0x5419d8003011e 0x3c00580190002) (w 0x2122001c00d0012 0x1c0e683b30202 0x26c2cd80fb00d2 0x2c00080031c06))) (q (q (w 0x600680050012 0x44c5ac870700ed 0x58406080c701ce 0x140078009009e) (w 0x8a001c00d0002 0xc00988d51e2a 0x304000c001000a 0x19ac2a780fa8007)) (w 0x18001000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h11 h28 h44 h58 h59 h64 h81 h92 h111 h112 h120 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2418 111) 112) 127)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756145 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3907,(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,Z1712,Z2797⟩,⟨⟨Z175,(R Z3997 u107 107),Z175,Z175⟩,(R u85 Z1073 85),(R u37 Z1878 37),Z3158⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,(R u57 Z1239 57),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3505⟩,⟨Z678,Z1519,Z2604,Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3929,(R u1 Z43 1),(R u1 Z43 1)⟩,Z959,Z1754,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z261,Z4028,Z261,Z261⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z496,(R Z4114 u107 107),Z496,Z496⟩,(R (R Z1314 u28 28) u58 58),(R Z2299 u47 47),Z3546⟩,⟨Z721,Z1545,Z2651,Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3949,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,Z1785,(R u121 Z2941 121)⟩,⟨⟨Z305,Z4048,Z305,Z305⟩,(R u85 Z1159 85),(R u120 Z2049 120),Z3337⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4146,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2373,Z3610⟩,⟨Z791,(R u127 Z1583 127),Z2682,Z3833⟩⟩,⟨⟨⟨Z149,(R Z3969 u79 79),Z149,Z149⟩,Z1028,Z1848,Z3052⟩,⟨⟨(R u65 Z437 65),(R Z4069 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1215 120),(R (R Z2112 u107 107) u109 109),Z3436⟩,⟨Z613,(R u85 Z1482 85),(R Z2537 u81 81),Z3656⟩,⟨Z894,Z1640,(R u37 (R u21 Z2720 21) 37),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z930 u81 81),Z1727,Z2825⟩,⟨⟨Z181,Z4011,Z181,Z181⟩,(R u21 Z1079 21),(R u101 Z1890 101),Z3167⟩,⟨⟨Z476,Z4097,Z476,Z476⟩,(R u57 Z1251 57),(R u112 Z2260 112),Z3512⟩,⟨Z697,Z1530,(R Z2619 u59 59),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3934,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,Z1759,(R u57 Z2924 57)⟩,⟨⟨Z284,Z4034,Z284,Z284⟩,Z1128,(R u101 Z1938 101),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z500,Z4119,Z500,Z500⟩,Z1332,Z2339,Z3566⟩,⟨(R Z745 u11 11),Z1550,Z2661,Z3786⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z996,(R (R Z1817 u103 103) u107 107),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z353,Z4053,Z353,Z353⟩,(R u85 Z1169 85),(R u120 (R u112 Z2054 112) 120),Z3345⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4152,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R (R Z1389 u92 92) u123 123),(R u112 (R u111 Z2463 111) 112),Z3616⟩,⟨Z817,(R u127 Z1592 127),(R u120 Z2686 120),Z3858⟩⟩,⟨⟨⟨Z155,(R Z3974 u79 79),Z155,Z155⟩,(R Z1037 u92 92),Z1857,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1219,(R (R Z2140 u44 44) u58 58),Z3452⟩,⟨(R Z617 u92 92),Z1496,(R Z2563 u58 58),Z3663⟩,⟨Z899,(R Z1656 u128 128),(R u101 (R u85 Z2746 85) 101),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,Z1734,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z185,Z4019,Z185,Z185⟩,(R u21 Z1085 21),(R u37 Z1906 37),Z3178⟩,⟨⟨Z481,Z4103,Z481,Z481⟩,(R u121 Z1274 121),Z2264,Z3521⟩,⟨Z704,Z1537,(R Z2641 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3940 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z979,Z1763,(R u57 Z2928 57)⟩,⟨⟨Z288,Z4038,Z288,Z288⟩,(R u21 Z1133 21),Z1957,Z3321⟩,⟨⟨Z504,(R Z4126 u107 107),Z504,Z504⟩,(R Z1336 u92 92),(R Z2353 u48 48),Z3572⟩,⟨Z778,Z1556,(R u120 Z2674 120),Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1015 u28 28),Z1834,(R u121 Z2976 121)⟩,⟨⟨Z402,Z4058,Z402,Z402⟩,Z1187,Z2064,Z3375⟩,⟨⟨Z592,Z4165,Z592,Z592⟩,(R Z1393 u123 123),(R u112 (R u111 Z2470 111) 112),Z3632⟩,⟨(R u112 Z822 112),Z1609,(R u120 Z2690 120),Z3863⟩⟩,⟨⟨⟨Z159,(R Z3979 u79 79),Z159,Z159⟩,(R Z1041 u92 92),Z1865,Z3105⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,(R u120 Z1223 120),Z2161,Z3463⟩,⟨Z622,Z1507,Z2583,Z3670⟩,⟨Z904,(R u37 (R u1 Z1666 1) 37),(R Z2777 u56 56),Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,Z946,Z1750,(R u120 Z2892 120)⟩,⟨⟨Z189,Z4023,Z189,Z189⟩,(R u85 Z1105 85),(R u37 Z1911 37),(R Z3206 u128 128)⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2268 112),Z3528⟩,⟨Z714,Z1541,(R Z2646 u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z984 u81 81),Z1773,(R u121 Z2933 121)⟩,⟨⟨(R Z294 u69 69),Z4043,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1154,Z2011,Z3327⟩,⟨⟨Z510,(R Z4131 u107 107),Z510,Z510⟩,(R Z1340 u92 92),(R u112 Z2369 112),Z3579⟩,⟨Z783,Z1565,(R u120 Z2678 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3965 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,(R Z1842 u44 44),(R u121 Z2980 121)⟩,⟨⟨(R u1 Z411 1),Z4065,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1196,(R u57 Z2076 57),Z3412⟩,⟨Z600,Z1470,(R (R u112 Z2487 112) u128 128),Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),(R u64 Z1622 64),Z2697,Z3868⟩⟩,⟨⟨⟨Z164,Z3987,Z164,Z164⟩,(R u85 Z1062 85),Z1869,(R Z3129 u63 63)⟩,⟨⟨Z465,(R Z4084 u107 107),Z465,Z465⟩,(R u120 Z1227 120),Z2167,Z3495⟩,⟨(R (R (R Z668 u69 69) u79 79) u109 109),Z1515,Z2591,Z3696⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3908 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,Z927,Z1723,Z2799⟩,⟨⟨Z176,Z4001,Z176,Z176⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1879 37),(R u64 Z3161 64)⟩,⟨⟨Z473,Z4092,Z473,Z473⟩,(R u57 Z1242 57),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3508⟩,⟨Z681,Z1524,(R Z2615 u59 59),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3930 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,Z962,Z1755,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z262,Z4029,Z262,Z262⟩,(R u85 Z1110 85),(R u101 Z1935 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,Z1320,Z2329,Z3550⟩,⟨Z722,Z1546,Z2655,Z3782⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3950,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,Z1791,(R u121 Z2942 121)⟩,⟨⟨Z308,Z4050,Z308,Z308⟩,(R u85 Z1166 85),(R u120 (R u112 Z2051 112) 120),Z3338⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2374,Z3613⟩,⟨Z794,Z1584,Z2683,Z3835⟩⟩,⟨⟨⟨Z150,(R Z3970 u79 79),Z150,Z150⟩,Z1031,Z1849,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2117,Z3437⟩,⟨(R Z614 u92 92),(R u85 Z1487 85),Z2541,Z3658⟩,⟨Z896,(R Z1653 u92 92),(R u101 (R u85 Z2736 85) 101),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z932 u81 81),Z1728,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z182,Z4013,Z182,Z182⟩,(R u21 Z1080 21),(R u101 Z1892 101),(R u64 Z3172 64)⟩,⟨⟨Z477,Z4098,Z477,Z477⟩,(R u121 Z1265 121),(R u112 Z2261 112),Z3514⟩,⟨Z701,Z1532,Z2627,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,Z1760,(R u57 Z2925 57)⟩,⟨⟨Z285,Z4035,Z285,Z285⟩,Z1129,(R u101 Z1939 101),Z3317⟩,⟨⟨Z501,Z4121,Z501,Z501⟩,Z1333,Z2346,Z3568⟩,⟨(R (R Z747 u11 11) u47 47),Z1551,Z2662,Z3787⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1011 u28 28),Z1818,(R u121 Z2973 121)⟩,⟨⟨Z395,Z4054,Z395,Z395⟩,(R u85 Z1170 85),(R u112 Z2055 112),Z3351⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4156,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R (R Z1390 u92 92) u123 123),(R u112 (R u111 Z2465 111) 112),Z3617⟩,⟨(R u112 Z818 112),(R u127 Z1597 127),Z2687,Z3859⟩⟩,⟨⟨⟨Z156,(R Z3975 u79 79),Z156,Z156⟩,Z1038,Z1859,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,(R (R Z2141 u44 44) u58 58),Z3454⟩,⟨Z618,Z1500,(R Z2565 u58 58),Z3665⟩,⟨Z901,(R (R Z1657 u92 92) u128 128),Z2753,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,Z943,Z1735,(R u127 Z2850 127)⟩,⟨⟨Z186,Z4020,Z186,Z186⟩,Z1102,(R u37 Z1907 37),(R Z3183 u58 58)⟩,⟨⟨Z484,(R Z4104 u107 107),Z484,Z484⟩,(R u121 Z1277 121),Z2265,Z3522⟩,⟨Z709,Z1538,(R Z2642 u123 123),Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z289,Z4039,Z289,Z289⟩,(R u21 Z1140 21),(R u37 Z1959 37),Z3322⟩,⟨⟨Z505,(R Z4127 u107 107),Z505,Z505⟩,(R Z1337 u92 92),(R u112 Z2366 112),Z3574⟩,⟨Z779,Z1558,Z2675,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3961 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1016,(R Z1839 u44 44),(R u121 Z2977 121)⟩,⟨⟨Z403,Z4060,Z403,Z403⟩,Z1188,(R u57 Z2067 57),Z3380⟩,⟨Z595,Z1447,(R u112 Z2472 112),Z3635⟩,⟨(R u112 Z823 112),(R u64 Z1610 64),(R u120 Z2691 120),Z3864⟩⟩,⟨⟨⟨Z160,Z3981,Z160,Z160⟩,(R u21 Z1049 21),Z1866,(R u57 Z3111 57)⟩,⟨⟨Z460,Z4081,Z460,Z460⟩,(R u120 Z1224 120),Z2164,Z3465⟩,⟨(R Z643 u5 5),Z1511,Z2588,Z3689⟩,⟨Z906,(R u37 (R u1 Z1672 1) 37),(R u120 Z2790 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3926,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,Z1751,(R u120 Z2895 120)⟩,⟨⟨Z191,(R Z4024 u107 107),Z191,Z191⟩,(R u85 Z1106 85),(R u37 Z1913 37),(R Z3207 u128 128)⟩,⟨⟨Z491,Z4109,Z491,Z491⟩,(R (R Z1311 u28 28) u58 58),Z2269,Z3531⟩,⟨Z718,Z1542,Z2647,Z3763⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,(R Z985 u81 81),Z1774,(R u121 Z2934 121)⟩,⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),Z2024,Z3328⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,Z1341,(R u112 Z2370 112),Z3589⟩,⟨Z785,Z1570,(R u120 Z2679 120),Z3823⟩⟩,⟨⟨⟨Z141,(R Z3966 u79 79),Z141,Z141⟩,Z1022,(R Z1843 u44 44),(R u121 Z2981 121)⟩,⟨⟨(R u1 Z415 1),Z4066,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1199,(R u57 Z2080 57),Z3417⟩,⟨Z602,(R u85 Z1475 85),Z2488,Z3651⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1627 u28 28),(R u37 (R u21 Z2710 21) 37),Z3874⟩⟩,⟨⟨⟨Z172,Z3990,Z172,Z172⟩,(R u85 Z1064 85),Z1870,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z469,Z4087,Z469,Z469⟩,(R u120 Z1228 120),Z2168,Z3496⟩,⟨(R (R Z669 u69 69) u109 109),Z1516,Z2592,Z3707⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3911,(R u1 Z10 1),(R u1 Z10 1)⟩,Z928,Z1724,Z2804⟩,⟨⟨Z177,Z4003,Z177,Z177⟩,Z1076,(R u37 Z1882 37),(R u64 Z3162 64)⟩,⟨⟨Z474,Z4093,Z474,Z474⟩,(R u57 Z1245 57),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3509⟩,⟨Z687,Z1527,(R Z2616 u59 59),Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3932,(R u1 Z45 1),(R u1 Z45 1)⟩,Z967,Z1756,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z269 u5 5),Z4031,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1936 101),(R u64 Z3277 64)⟩,⟨⟨Z498,Z4117,Z498,Z498⟩,Z1322,Z2335,Z3563⟩,⟨Z723,Z1547,Z2656,Z3783⟩⟩,⟨⟨⟨(R Z113 u11 11),(R Z3951 u107 107),(R Z113 u11 11),(R Z113 u11 11)⟩,Z993,Z1801,(R u121 Z2943 121)⟩,⟨⟨Z320,Z4051,Z320,Z320⟩,(R u85 Z1167 85),(R u112 Z2052 112),Z3339⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4149,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,(R (R Z1367 u11 11) u59 59),Z2375,Z3614⟩,⟨Z815,(R u127 Z1586 127),(R u120 Z2684 120),Z3841⟩⟩,⟨⟨⟨Z151,(R (R Z3971 u79 79) u107 107),Z151,Z151⟩,Z1034,Z1853,Z3092⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1217 120),Z2135,Z3439⟩,⟨(R Z615 u92 92),(R u85 Z1488 85),Z2557,Z3660⟩,⟨Z897,(R (R Z1654 u92 92) u128 128),(R u101 (R u85 Z2742 85) 101),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z934 u81 81),Z1729,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z183,Z4017,Z183,Z183⟩,(R u21 Z1081 21),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),(R u64 Z3173 64)⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,(R u121 Z1268 121),(R u112 Z2262 112),Z3515⟩,⟨Z702,Z1533,Z2630,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3937,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,Z1761,(R u57 Z2926 57)⟩,⟨⟨Z286,Z4036,Z286,Z286⟩,(R u21 Z1130 21),(R u101 Z1940 101),Z3318⟩,⟨⟨Z502,Z4122,Z502,Z502⟩,Z1334,Z2347,Z3569⟩,⟨(R (R Z749 u11 11) u47 47),Z1553,Z2663,Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1013 u28 28),Z1822,(R u121 Z2974 121)⟩,⟨⟨Z400,(R Z4055 u107 107),Z400,Z400⟩,(R u85 Z1171 85),(R u120 Z2056 120),Z3353⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4157,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R (R Z1391 u92 92) u123 123),(R u112 (R u111 Z2466 111) 112),Z3619⟩,⟨(R u112 Z819 112),(R Z1600 u79 79),Z2688,Z3861⟩⟩,⟨⟨⟨Z157,(R Z3976 u79 79),Z157,Z157⟩,(R Z1039 u92 92),Z1860,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1221 120),(R Z2142 u58 58),Z3456⟩,⟨Z619,Z1504,(R Z2566 u58 58),Z3666⟩,⟨Z902,(R (R Z1658 u92 92) u128 128),Z2770,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,Z1737,(R u120 Z2886 120)⟩,⟨⟨Z187,Z4021,Z187,Z187⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z3194⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,Z1288,(R u112 Z2266 112),Z3524⟩,⟨Z710,Z1539,(R Z2644 u123 123),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,Z1770,(R u121 Z2931 121)⟩,⟨⟨Z291,(R Z4040 u107 107),Z291,Z291⟩,(R u21 Z1142 21),(R u37 Z1961 37),Z3323⟩,⟨⟨Z506,(R Z4128 u107 107),Z506,Z506⟩,(R Z1338 u92 92),(R u112 Z2367 112),Z3577⟩,⟨Z780,Z1559,Z2676,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3963 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1018,(R Z1840 u44 44),(R u121 Z2978 121)⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,Z1193,(R u57 Z2070 57),Z3401⟩,⟨Z596,(R u21 Z1449 21),(R u112 Z2474 112),Z3637⟩,⟨(R Z824 u79 79),Z1614,(R u120 Z2692 120),Z3865⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,(R u21 (R Z1059 u5 5) 21),Z1867,(R u57 Z3112 57)⟩,⟨⟨Z462,Z4082,Z462,Z462⟩,Z1225,Z2165,Z3467⟩,⟨Z650,Z1512,Z2589,Z3690⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),(R u120 Z2791 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,Z1752,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R Z3208 u128 128)⟩,⟨⟨Z492,Z4111,Z492,Z492⟩,(R (R Z1312 u28 28) u58 58),(R Z2273 u107 107),Z3534⟩,⟨Z719,Z1543,Z2649,Z3775⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,(R Z988 u81 81),Z1775,(R u121 Z2939 121)⟩,⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R (R Z2035 u48 48) u56 56),Z3331⟩,⟨⟨Z546,Z4143,Z546,Z546⟩,(R (R Z1363 u28 28) u59 59),(R u112 Z2371 112),Z3598⟩,⟨Z788,(R Z1577 u63 63),(R u120 Z2680 120),Z3825⟩⟩,⟨⟨⟨Z147,(R Z3967 u79 79),Z147,Z147⟩,Z1025,(R Z1844 u44 44),(R u121 Z2982 121)⟩,⟨⟨(R Z429 u11 11),Z4067,(R Z429 u11 11),(R Z429 u11 11)⟩,(R Z1205 u56 56),(R u57 Z2083 57),Z3432⟩,⟨Z606,(R u85 Z1478 85),(R u57 Z2490 57),Z3652⟩,⟨(R u21 (R u1 Z849 1) 21),Z1634,(R u37 (R u21 Z2716 21) 37),Z3875⟩⟩,⟨⟨⟨Z173,Z3993,Z173,Z173⟩,(R u85 Z1066 85),(R u37 Z1873 37),(R u121 Z3138 121)⟩,⟨⟨Z470,Z4088,Z470,Z470⟩,Z1229,Z2169,Z3500⟩,⟨(R (R (R Z670 u69 69) u79 79) u109 109),Z1517,Z2593,Z3708⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),(R u120 Z2795 120),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,Z929,Z1726,Z2806⟩,⟨⟨Z178,Z4006,Z178,Z178⟩,(R u21 Z1077 21),(R u37 (R Z1888 u5 5) 37),Z3166⟩,⟨⟨Z475,Z4094,Z475,Z475⟩,(R u57 Z1248 57),(R (R (R Z2196 u11 11) u47 47) u59 59),Z3510⟩,⟨Z694,Z1529,(R Z2618 u59 59),Z3716⟩⟩,⟨⟨⟨Z61,Z3933,Z61,Z61⟩,Z968,Z1758,(R u57 Z2923 57)⟩,⟨⟨(R Z271 u5 5),Z4032,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,Z1331,Z2336,Z3564⟩,⟨Z727,Z1548,Z2657,Z3784⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,Z995,(R (R Z1813 u103 103) u107 107),(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u103 103),Z4052,(R (R (R Z352 u69 69) u79 79) u103 103),(R (R (R Z352 u69 69) u79 79) u103 103)⟩,(R u85 Z1168 85),(R u120 Z2053 120),Z3341⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4151,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1384,(R u112 (R u111 Z2462 111) 112),Z3615⟩,⟨(R u112 Z816 112),(R u127 Z1588 127),(R u120 Z2685 120),Z3854⟩⟩,⟨⟨⟨Z152,(R Z3973 u79 79),Z152,Z152⟩,(R Z1036 u92 92),Z1854,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4073,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1218 120),(R (R Z2138 u44 44) u58 58),Z3445⟩,⟨(R Z616 u92 92),(R u85 Z1490 85),(R Z2562 u58 58),Z3661⟩,⟨Z898,(R (R Z1655 u92 92) u128 128),(R u101 (R u85 Z2745 85) 101),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3919 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,Z1732,(R u120 Z2839 120)⟩,⟨⟨Z184,Z4018,Z184,Z184⟩,(R u21 Z1083 21),Z1905,(R u64 Z3174 64)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,(R u121 Z1271 121),Z2263,Z3517⟩,⟨Z703,Z1536,Z2639,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3938,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,Z1762,(R u57 Z2927 57)⟩,⟨⟨Z287,Z4037,Z287,Z287⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z3319⟩,⟨⟨Z503,(R Z4125 u107 107),Z503,Z503⟩,(R Z1335 u92 92),Z2348,Z3570⟩,⟨Z777,Z1554,Z2667,Z3791⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1014 u28 28),Z1828,(R u121 Z2975 121)⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,Z1182,(R u120 (R u112 Z2057 112) 120),Z3359⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4159,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1392 u92 92) u123 123),(R u112 (R u111 Z2468 111) 112),Z3620⟩,⟨(R u112 Z821 112),Z1606,Z2689,Z3862⟩⟩,⟨⟨⟨Z158,(R Z3978 u79 79),Z158,Z158⟩,(R Z1040 u92 92),Z1862,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,Z1222,(R (R Z2143 u44 44) u58 58),Z3458⟩,⟨Z621,Z1506,(R Z2567 u58 58),Z3668⟩,⟨Z903,Z1659,Z2771,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3924,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z945,Z1749,(R u120 Z2889 120)⟩,⟨⟨Z188,Z4022,Z188,Z188⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R Z3205 u128 128)⟩,⟨⟨Z488,Z4107,Z488,Z488⟩,Z1296,(R u112 Z2267 112),Z3525⟩,⟨Z711,Z1540,(R Z2645 u123 123),Z3749⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z983 u81 81),Z1771,(R u121 Z2932 121)⟩,⟨⟨Z293,Z4042,Z293,Z293⟩,(R u21 Z1144 21),(R u37 Z1970 37),Z3325⟩,⟨⟨Z507,(R Z4130 u107 107),Z507,Z507⟩,Z1339,(R u112 Z2368 112),Z3578⟩,⟨Z782,Z1561,Z2677,Z3818⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3964 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1019,Z1841,(R u121 Z2979 121)⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,Z1194,(R u57 Z2074 57),Z3403⟩,⟨Z598,(R u21 Z1456 21),(R u112 Z2479 112),Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),(R u64 Z1621 64),Z2693,Z3866⟩⟩,⟨⟨⟨Z163,Z3985,Z163,Z163⟩,(R u85 Z1060 85),Z1868,(R u57 Z3124 57)⟩,⟨⟨Z463,(R Z4083 u107 107),Z463,Z463⟩,(R u120 Z1226 120),Z2166,Z3488⟩,⟨(R (R (R Z666 u69 69) u79 79) u109 109),Z1513,Z2590,Z3694⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),(R u120 Z2792 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3928,(R u1 Z39 1),(R u1 Z39 1)⟩,Z957,Z1753,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z258,Z4027,Z258,Z258⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R Z3210 u128 128)⟩,⟨⟨Z495,Z4112,Z495,Z495⟩,(R Z1313 u58 58),(R u37 Z2284 37),Z3539⟩,⟨Z720,Z1544,Z2650,Z3776⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3948,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,Z1782,(R u121 Z2940 121)⟩,⟨⟨Z300,Z4047,Z300,Z300⟩,(R u85 Z1158 85),(R u112 Z2048 112),Z3335⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4145,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2372,Z3602⟩,⟨Z789,Z1580,Z2681,Z3830⟩⟩,⟨⟨⟨Z148,(R Z3968 u79 79),Z148,Z148⟩,Z1027,Z1846,Z2998⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R u121 Z2100 121),Z3433⟩,⟨(R Z612 u92 92),(R u85 Z1481 85),(R u121 Z2516 121),Z3653⟩,⟨Z883,Z1635,(R u37 (R u21 Z2719 21) 37),Z3876⟩⟩,⟨⟨⟨Z174,Z3995,Z174,Z174⟩,(R u85 Z1068 85),(R u37 Z1874 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z471,Z4089,Z471,Z471⟩,Z1235,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3501⟩,⟨Z671,Z1518,Z2594,Z3710⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),Z2796,Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
