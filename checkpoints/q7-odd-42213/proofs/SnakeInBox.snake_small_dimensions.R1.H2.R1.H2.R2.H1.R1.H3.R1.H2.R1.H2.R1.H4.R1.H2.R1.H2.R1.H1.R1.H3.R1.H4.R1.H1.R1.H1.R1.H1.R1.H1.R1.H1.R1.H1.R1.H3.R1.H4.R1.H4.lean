import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2505891 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357211287616) (lf 57349) (lf 57349)) (lf 4228243495) (lf 14966972559) (lf 140203773255855)) (node (lf 7379454317793767399556) (lf 12282306713) (lf 9076770979996205891734) (lf 1144052860663316666)) (node (lf 1253401) (lf 11732696719070832541742) (lf 123709890977949) (lf 3309861)) (node (lf 94569275629700) (lf 1646665) (lf 486445941139456036) (lf 85771570872336))) (node (node (node (lf 882795696314450053) (lf 139652204838996) (lf 882795696314450053) (lf 882795696314450053)) (lf 35737416622121) (lf 123709085573265) (lf 811059)) (node (lf 2951623176328392572936) (lf 12819341499) (lf 136903762026697) (lf 1139544861982818492)) (node (lf 119859250946194) (lf 35738289045536) (lf 9298154428528259072156) (lf 3277117)) (node (lf 100067236438150) (lf 8560262142083443769480) (lf 7449665575) (lf 125354526933016))) (node (node (lf 13356032135) (lf 12953460905) (lf 5839151123) (lf 1859763)) (node (lf 204819) (lf 68723839311917) (lf 8255168603) (lf 3187075)) (node (lf 53328528777233) (lf 11953940561512800755716) (lf 140202833862863) (lf 3260747)) (node (lf 8560081976655523119240) (lf 5167947789) (lf 16712016101) (lf 1490998))) (node (node (lf 84122371432583) (lf 499749) (lf 1098997070630109380) (lf 1144050661371592886)) (node (lf 30238247673863) (lf 1135012671898730652) (lf 53332555767885) (lf 3178773)) (node (lf 123708011454617) (lf 1630279) (lf 53332488618016) (lf 3318163)) (node (lf 7315234853) (lf 6376005711) (lf 15906676941) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 116561655005256) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 53331750412361) (lf 16040960177)) (node (lf 95118293082253) (lf 16711688361) (lf 119311441764553) (lf 68726792364093)) (node (lf 17593863946248) (lf 140200686117047) (lf 123709890928845) (lf 3162411)) (node (lf 30239724216359) (lf 44535120437257) (lf 130307497435301) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 114912724066449) (lf 2056437)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 123709622395033) (lf 69826438225983)) (node (lf 6241394717) (lf 12953559201) (lf 53332690001999) (lf 3309887)) (node (lf 26940786647049) (lf 745551) (lf 60480119423014) (lf 1277980))) (node (node (lf 22541666164743) (lf 1466419) (lf 14295916691) (lf 16712114405)) (node (lf 1946361861) (lf 8389107741) (lf 14832853203) (lf 3252619)) (node (lf 53330676293657) (lf 112713432342661) (lf 1144037465621479630) (lf 3260753)) (node (lf 163831125229612) (lf 14027432133) (lf 128108474212521) (lf 1753174))) (node (node (lf 84122371432581) (lf 34638307581975) (lf 52232641470535) (lf 2056315)) (node (lf 47832446984199) (lf 35738356244535) (lf 53332555702301) (lf 3277079)) (node (lf 3020234789) (lf 47833655336967) (lf 1013431976714764448) (lf 3309933)) (node (lf 12685025453) (lf 5302181903) (lf 15906480301) (lf 105565330604086)))) (node (node (node (node (lf 303109) (lf 136352864600136) (lf 303109) (lf 303109)) (lf 11879702671) (lf 53331750363153) (lf 1071986469257216176)) (node (lf 918828891648401540) (lf 136352328237224) (lf 136904298930391) (lf 563017030879117372)) (node (lf 972865490711134344) (lf 864796144299327662) (lf 123709890863261) (lf 3309867)) (node (lf 2751782919) (lf 468418346611146760) (lf 9003056068993060733092) (lf 1245208))) (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (lf 106114751783081) (lf 15101206729) (lf 2056439)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 9150562459341049888920) (lf 69826371108926)) (node (lf 990895282853224602) (lf 46734412161093) (lf 69825364418639) (lf 3227973)) (node (lf 468400752277372936) (lf 1794255) (lf 7047258153) (lf 109961632350236))) (node (node (lf 40133852209157) (lf 3959873587) (lf 1744981) (lf 16443547861)) (node (lf 696345) (lf 139101174472891) (lf 14967070875) (lf 3326211)) (node (lf 10625756967207516209176) (lf 125908377247941) (lf 53332690051105) (lf 3342675)) (node (lf 12483674284) (lf 15906480325) (lf 136904835670185) (lf 2064508))) (node (node (lf 110512261111941) (lf 34088551759894) (lf 51682885648454) (lf 8523833435)) (node (lf 100615582834835) (lf 69823350956079) (lf 68725718491165) (lf 3277083)) (node (lf 3020201989) (lf 12027664488512367419398) (lf 1859683) (lf 3285391)) (node (lf 15906218149) (lf 4058707078566841466894) (lf 1135037413527748780) (lf 123157516910646)))) (node (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 123709085573321) (lf 1007715)) (node (lf 113811198713999) (lf 136352328122520) (lf 136903762043033) (lf 1139548161054703804)) (node (lf 120407060603027) (lf 35738356162593) (lf 139103053717661) (lf 3244337)) (node (lf 10846928735012546469894) (lf 8560262142083443769540) (lf 7047012391) (lf 109961363914776))) (node (node (node (lf 10134610055) (lf 139653278580836) (lf 10134610055) (lf 10134610055)) (lf 11879702673) (lf 1728595) (lf 2056419)) (node (lf 679955) (lf 4362575917) (lf 6241869907) (lf 1148555359906676926)) (node (lf 18143888220177) (lf 46734143692805) (lf 123710025195735) (lf 3293511)) (node (lf 97318121808009) (lf 6241787981) (lf 66527500738633) (lf 125354795368476))) (node (node (lf 40134926082057) (lf 12550824083) (lf 121510599237843) (lf 16712130743)) (node (lf 10182981046451145162756) (lf 139101174472861) (lf 68725987057755) (lf 3178765)) (node (lf 106113677893777) (lf 1026937276964864197) (lf 436900847076114464) (lf 3293533)) (node (lf 3288702989) (lf 15906480269) (lf 68726792429613) (lf 109962437656616))) (node (node (lf 110512261243017) (lf 9076653868811560468630) (lf 122609976533143) (lf 16980599003)) (node (lf 118209782161559) (lf 96114251527134608856891438) (lf 105181121517887267174711324) (lf 3293473)) (node (lf 95119098552453) (lf 118211393151111) (lf 59930162520101) (lf 3219847)) (node (lf 1433647) (lf 14966972615) (lf 1648386740299874350) (lf 109964048269376))))) (node (node (node (node (node (lf 141838207991812) (lf 136352327729216) (lf 141838207991812) (lf 141838207991812)) (lf 3154436111) (lf 16040714383) (lf 139654017433774)) (node (lf 9887797121271134789636) (lf 16711606441) (lf 9076798002144061472918) (lf 2072701)) (node (lf 2214797335) (lf 106115691405495) (lf 139103053766869) (lf 3211559)) (node (lf 125355869667493) (lf 44535120453701) (lf 468429893160960036) (lf 1179664))) (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 26941189333009) (lf 14027448465) (lf 679987)) (node (lf 2951695233922430500872) (lf 12685107379) (lf 119311307448473) (lf 2089087)) (node (lf 1286173) (lf 35738154827808) (lf 1826911) (lf 3162431)) (node (lf 1384489) (lf 8560262142083443753096) (lf 60480119652422) (lf 136349643374616))) (node (node (lf 1122313) (lf 11879653521) (lf 12470404365078758055954) (lf 1728691)) (node (lf 5704458259) (lf 68723839311901) (lf 6376087579) (lf 3195139)) (node (lf 53330676293661) (lf 11953940565911115702276) (lf 140202699612375) (lf 3293515)) (node (lf 385069) (lf 7315628109) (lf 15638241481) (lf 1572928))) (node (node (lf 110510650499207) (lf 4026941476) (lf 1098999269653364932) (lf 2039929)) (node (lf 47830433718279) (lf 1135011022429847708) (lf 68725987057749) (lf 3293461)) (node (lf 123708011454609) (lf 47834058006599) (lf 123710025212065) (lf 3342687)) (node (lf 4094009357) (lf 7449747535) (lf 15906676909) (lf 136350717116456)))) (node (node (node (node (lf 9798992004) (lf 117661166649416) (lf 9798992004) (lf 9798992004)) (lf 4058562945784431820814) (lf 53331750412305) (lf 15906709713)) (node (lf 112710479126669) (lf 16711688345) (lf 136903762043093) (lf 68727664902236)) (node (lf 10805780631) (lf 140200686117039) (lf 139103322218709) (lf 3195179)) (node (lf 3154452519) (lf 468418346611163204) (lf 9003074085041039229124) (lf 138548129792016))) (node (node (node (lf 2617434119) (lf 139652339056726) (lf 2617434119) (lf 2617434119)) (lf 35737416572945) (lf 15101206733) (lf 2007267)) (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 136904298930329) (lf 69827176546398)) (node (lf 6241624093) (lf 12953460897) (lf 69825498701911) (lf 3326271)) (node (lf 216195324652584968) (lf 181425459019852) (lf 1908841) (lf 92369446043676))) (node (node (lf 40133852209159) (lf 450611) (lf 14698602707) (lf 16712114389)) (node (lf 237593) (lf 68723570745373) (lf 16846135515) (lf 3260675)) (node (lf 53330676293649) (lf 125908377215173) (lf 1144036915530088654) (lf 3293521)) (node (lf 1433773) (lf 14832771277) (lf 16712016073) (lf 1835104))) (node (node (lf 92918464454789) (lf 34088551858214) (lf 52232641470487) (lf 8523849851)) (node (lf 10256632912558071889926) (lf 69823350956091) (lf 68725987057693) (lf 3293463)) (node (lf 55528357437477) (lf 4899528711) (lf 1013431976714698912) (lf 3342701)) (node (lf 15906250925) (lf 7449862223) (lf 139104127590605) (lf 109963377180726)))) (node (node (node (node (lf 565253) (lf 138551887888456) (lf 565253) (lf 565253)) (lf 16040468655) (lf 12396644407632502292552) (lf 130857723101360)) (node (lf 918828892453732493) (lf 136352328237208) (lf 123709622509721) (lf 68726725247036)) (node (lf 1270046982634954770) (lf 1581121) (lf 139103322218653) (lf 3326251)) (node (lf 3691372583) (lf 128106595147973) (lf 9003074083391570215076) (lf 92369177608216))) (node (node (node (lf 10134560903) (lf 139653010145376) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 14027399313) (lf 2023651)) (node (lf 1204243) (lf 4094124061) (lf 9150593986187708924056) (lf 1148555360443678942)) (node (lf 990895282651873420) (lf 55530505183301) (lf 12913153249393756520526) (lf 3293509)) (node (lf 468400752277356552) (lf 14631420108) (lf 8121032777) (lf 116558702215196))) (node (node (lf 22541666230281) (lf 3691405331) (lf 5704933445) (lf 1135043461982748884)) (node (lf 237573) (lf 139100906021021) (lf 9224371956933029675162) (lf 3350935)) (node (lf 88521223381137) (lf 117111747289221) (lf 53332689952801) (lf 3178845)) (node (lf 1417261) (lf 13758931085) (lf 1117020815994978472) (lf 2080894))) (node (node (lf 92919001391241) (lf 12819292339) (lf 51682885648406) (lf 8523833403)) (node (lf 118207768879251) (lf 69823216705591) (lf 105180088500219139439820828) (lf 3293467)) (node (lf 6778363941) (lf 118211393167559) (lf 827491) (lf 3342703)) (node (lf 15906349229) (lf 14027448519) (lf 1957999) (lf 125356540198966)))) (node (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 14027448521) (lf 1007699)) (node (lf 95667176464518) (lf 4228358203) (lf 123709622493385) (lf 1139548161054572732)) (node (lf 120409073885339) (lf 35738221944865) (lf 139103053652125) (lf 3309873)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 7449894983) (lf 116558433779736))) (node (node (node (lf 13355835527) (lf 139654620758136) (lf 13355835527) (lf 13355835527)) (lf 11879686313) (lf 5839167571) (lf 2056403)) (node (lf 10403111059) (lf 4362575901) (lf 8255152219) (lf 1148553160883421374)) (node (lf 35736342732825) (lf 55530236715013) (lf 140202833862875) (lf 3162443)) (node (lf 11342749833) (lf 7315529805) (lf 66527500738601) (lf 138548935098396))) (node (node (lf 79791760533807327459983364) (lf 102266796662930) (lf 9003002018649834406084) (lf 17114783959)) (node (lf 1237015) (lf 139100905906333) (lf 53332555816989) (lf 3244301)) (node (lf 123705863938193) (lf 954875284611965060) (lf 53332622934048) (lf 3342685)) (node (lf 7315267629) (lf 8707854109071898083468) (lf 1639370194458083372) (lf 116559507521576))) (node (node (lf 7379454313395251101828) (lf 12953510057) (lf 9076798002144061571270) (lf 16980598971)) (node (lf 118209782145171) (lf 11732696719620923932726) (lf 105181121531399715324264476) (lf 3178789)) (node (lf 125905692598437) (lf 113263121064070) (lf 59930430971973) (lf 3309947)) (node (lf 3288719399) (lf 16040714439) (lf 17114718415) (lf 116561118134336))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 8781650092566125265038) (lf 16040960233)) (node (lf 86321394720901) (lf 16711606425) (lf 9076798001593970114710) (lf 68727732019293)) (node (lf 1677910025) (lf 140200686117051) (lf 121510733455517) (lf 3227943)) (node (lf 125355869642884) (lf 40136939708425) (lf 486445941139210276) (lf 109960827043856))) (node (node (node (lf 1543577607) (lf 125358687682646) (lf 1543577607) (lf 1543577607)) (lf 35737416605737) (lf 123709085556937) (lf 67076786634802)) (node (lf 2951695242168969052172) (lf 12685107355) (lf 136903762026649) (lf 69827243663423)) (node (lf 2214830107) (lf 12953575601) (lf 53332690034775) (lf 3211583)) (node (lf 22542605918217) (lf 647245) (lf 60480119652390) (lf 138548666662936))) (node (node (lf 13745036271623) (lf 12953460881) (lf 14430150867) (lf 9224480056518695862450)) (node (lf 237587) (lf 4094009373) (lf 4501428942933745877018) (lf 3219847)) (node (lf 35736342700049) (lf 117111747322053) (lf 140202699579599) (lf 3342667)) (node (lf 483373) (lf 6241755149) (lf 15638241449) (lf 1638472))) (node (node (lf 110511187370119) (lf 1499191) (lf 1098999269854716100) (lf 16712130777)) (node (lf 47832447000599) (lf 1135012671898615964) (lf 53332555767837) (lf 3326229)) (node (lf 864779649611399312) (lf 5302198343) (lf 1013431976714764496) (lf 3178861)) (node (lf 7315365933) (lf 6375989319) (lf 16980484301) (lf 138549740404776)))) (node (node (node (node (lf 73733) (lf 123158724870216) (lf 73733) (lf 73733)) (lf 11879702695) (lf 53331750395977) (lf 130857723298000)) (node (lf 112710479093893) (lf 16711491737) (lf 119311441764505) (lf 68727664902204)) (node (lf 14563877015) (lf 140200551866551) (lf 123709890928797) (lf 3244331)) (node (lf 30239321546759) (lf 468414498119122952) (lf 9003074085041039229092) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 11215841098488869093392) (lf 123709085556881) (lf 2007251)) (node (lf 7674638256168252850316) (lf 1548349) (lf 136903761928345) (lf 69827176546366)) (node (lf 103914654638235) (lf 869299194305052832) (lf 69825498701903) (lf 3350935)) (node (lf 468400752277372964) (lf 1695949) (lf 8121032805) (lf 100066027552796))) (node (node (lf 40134925950983) (lf 483379) (lf 14430134419) (lf 16980549861)) (node (lf 204805) (lf 95509714830349899919622172) (lf 14832853147) (lf 3293443)) (node (lf 10625612834976674545680) (lf 117111478853765) (lf 1843297) (lf 3342673)) (node (lf 1532077) (lf 15906513101) (lf 16712016041) (lf 1867876))) (node (node (lf 110510650499205) (lf 34088551858198) (lf 47834326425623) (lf 8389615707)) (node (lf 10256777027746147745798) (lf 35738356211759) (lf 68725718556749) (lf 3195163)) (node (lf 2751766533) (lf 5839118407) (lf 1013431976446263456) (lf 3211631)) (node (lf 12684992677) (lf 6375989263) (lf 139104127590573) (lf 116560447045686)))) (node (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 12396576851988690042896) (lf 130857454665904)) (node (lf 1216014783430647814) (lf 136351657033880) (lf 136903762043081) (lf 139104127525053)) (node (lf 1270064574820999186) (lf 35738356260913) (lf 139103053717709) (lf 3178801)) (node (lf 3154436103) (lf 128106595147913) (lf 9003074085041038983332) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 136354743648356) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 15101206673) (lf 2023635)) (node (lf 188435) (lf 8389107771) (lf 1794139) (lf 1148555360443678910)) (node (lf 990895282853224588) (lf 42336097181701) (lf 12913288357932669026382) (lf 3342661)) (node (lf 11342766245) (lf 1679437) (lf 8121032745) (lf 117658213859356))) (node (node (lf 40133852274697) (lf 12550856883) (lf 6241820741) (lf 17114800375)) (node (lf 696349) (lf 106115557073053) (lf 1810525) (lf 3178761)) (node (lf 106113677893785) (lf 125907840311429) (lf 53332555735073) (lf 3195229)) (node (lf 3288703013) (lf 15906611405) (lf 1941613) (lf 100066832859176))) (node (node (lf 110511187435657) (lf 12282388631) (lf 47834259308566) (lf 13946306041455445753914)) (node (lf 100615582834823) (lf 69823216672815) (lf 105181121531399715726983196) (lf 3178785)) (node (lf 6778298373) (lf 113812943986823) (lf 1868003) (lf 3252619)) (node (lf 15906218125) (lf 14966989007) (lf 8523735119) (lf 138550679928886)))) (node (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 114912858284177) (lf 1007667)) (node (lf 113261375774854) (lf 4094124083) (lf 136904298930389) (lf 1139548160517701820)) (node (lf 102265051635858) (lf 35738289143856) (lf 8265136760400524181660) (lf 3326257)) (node (lf 100617059360903) (lf 8560226109437932765320) (lf 7449894951) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 139654889193596) (lf 11208417415) (lf 11208417415)) (lf 12953460909) (lf 6107603027) (lf 2056371)) (node (lf 945853788618670227) (lf 8389140541) (lf 6241869851) (lf 9408965512754617893054)) (node (lf 53328528777241) (lf 55531042086981) (lf 123710025162959) (lf 3195211)) (node (lf 11879653513) (lf 6241755205) (lf 57731139051561) (lf 139648446742556))) (node (node (lf 79791760605864921497911300) (lf 499763) (lf 990910679573217476) (lf 17114783927)) (node (lf 30238247673875) (lf 864795044787617948) (lf 68725718605909) (lf 3211535)) (node (lf 123708011454621) (lf 1026932878649892996) (lf 436900847076114464) (lf 3211615)) (node (lf 4094009381) (lf 1695823) (lf 1639378441399271468) (lf 117659019165736))) (node (node (lf 7379454317793297612932) (lf 12953510041) (lf 8191327264458147414166) (lf 17114816731)) (node (lf 118209782145159) (lf 11732696719620923932718) (lf 123709890978005) (lf 3195173)) (node (lf 125905424130181) (lf 117661167575174) (lf 59930162274341) (lf 3342715)) (node (lf 4228259887) (lf 13893165199) (lf 17114718383) (lf 117660629778496))))) (node (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 4228243471) (lf 1712209) (lf 16040960209)) (node (lf 95117487743109) (lf 12953395353) (lf 123709622509781) (lf 68727732019261)) (node (lf 2214797321) (lf 106115691372719) (lf 139103053766813) (lf 3309863)) (node (lf 1368103) (lf 44535120453641) (lf 130307497681061) (lf 117657408552976))) (node (node (node (lf 2617319431) (lf 136353804124246) (lf 2617319431) (lf 2617319431)) (lf 26941055115281) (lf 14027432137) (lf 2023669)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 136904298930377) (lf 69827243532351)) (node (lf 4093911069) (lf 12953575585) (lf 69825498701915) (lf 3277119)) (node (lf 26940786663433) (lf 745549) (lf 57181181886502) (lf 139648178307096))) (node (node (lf 22541129293831) (lf 7084346957107568115856) (lf 14698586323) (lf 16980582645)) (node (lf 696339) (lf 8389107757) (lf 14967087323) (lf 3227907)) (node (lf 53328528744465) (lf 125907840344261) (lf 1008928926708973774) (lf 3211601)) (node (lf 483375) (lf 3984911095072614285324) (lf 136904835899593) (lf 1736788))) (node (node (lf 110512261111943) (lf 34638307680295) (lf 1761367) (lf 1121531563521933528)) (node (lf 47832446984211) (lf 1564735) (lf 68725987057741) (lf 3211543)) (node (lf 1351717) (lf 5839069255) (lf 8302034753247350751392) (lf 3244397)) (node (lf 11879686309) (lf 7449731143) (lf 16980484269) (lf 139649252048936)))) (node (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 53331750395921) (lf 130857723297968)) (node (lf 112711552966797) (lf 105565331456152) (lf 123709622509769) (lf 68727664771132)) (node (lf 14563942553) (lf 140200551833775) (lf 139103322218701) (lf 3260715)) (node (lf 3691323431) (lf 468418346611163144) (lf 8707908163813707907236) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 136354475212896) (lf 4765048839) (lf 4765048839)) (lf 11215908654132681342992) (lf 14027432081) (lf 2007219)) (node (lf 7674638256168252850312) (lf 4362575931) (lf 8265118743802991411352) (lf 69827176415294)) (node (lf 990879889489084556) (lf 1613893) (lf 69825364451415) (lf 3178821)) (node (lf 468396903785332744) (lf 1794253) (lf 7047258185) (lf 105563585773596))) (node (node (lf 40133315338245) (lf 417811) (lf 14698569875) (lf 16980549845)) (node (lf 5704458245) (lf 106115557187741) (lf 14967070931) (lf 3318163)) (node (lf 10625756950164750401552) (lf 125907571875973) (lf 53332690051153) (lf 3277139)) (node (lf 1532079) (lf 14832738501) (lf 15638012073) (lf 2031736))) (node (node (lf 110511187370117) (lf 30239925518358) (lf 52232641372183) (lf 8389615675)) (node (lf 10256777044238822162438) (lf 69823350956087) (lf 68725718556701) (lf 3244315)) (node (lf 6778331173) (lf 5839052807) (lf 1013430876934635680) (lf 3244399)) (node (lf 11611185293) (lf 7449731087) (lf 130307497500845) (lf 117659958689846)))) (node (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 12396644407632502292496) (lf 129757943038128)) (node (lf 96216999387271) (lf 1116998272919339160) (lf 119311441666201) (lf 1139548161054703836)) (node (lf 102814874558611) (lf 35738356260897) (lf 121510330736797) (lf 3211569)) (node (lf 3691307015) (lf 119311039013061) (lf 7449944135) (lf 105563317338136))) (node (node (node (lf 13355786375) (lf 138553766936676) (lf 13355786375) (lf 13355786375)) (lf 12953460911) (lf 8265082710607389065360) (lf 2023603)) (node (lf 417811) (lf 68723570860061) (lf 6376104027) (lf 1148555360443547838)) (node (lf 1318945) (lf 55531042054213) (lf 12913288357382577635406) (lf 3211591)) (node (lf 11879653541) (lf 5436448837) (lf 7047028777) (lf 123155772080156))) (node (node (lf 40134926016521) (lf 12282388627) (lf 50583239802948) (lf 16712130775)) (node (lf 696325) (lf 139101174472877) (lf 53332555817045) (lf 3211529)) (node (lf 123705863938201) (lf 125908377182341) (lf 53332622934096) (lf 3277149)) (node (lf 4094042157) (lf 14832738445) (lf 68726792429645) (lf 105564391079976))) (node (node (lf 110512261177481) (lf 12819292311) (lf 51682885550102) (lf 17114833147)) (node (lf 118207768879239) (lf 11732417495893935570990) (lf 105181121531399715726917660) (lf 3244321)) (node (lf 10773348923201055662084) (lf 118210990497927) (lf 1876069) (lf 3187075)) (node (lf 8707709976289488437388) (lf 16040730831) (lf 8523735087) (lf 139650191573046)))) (node (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 15101206735) (lf 811091)) (node (lf 1187857) (lf 4501284810151336230938) (lf 123709622493337) (lf 9335178535360133824700)) (node (lf 119859250954395) (lf 35738289143840) (lf 9298167940976811278492) (lf 3244349)) (node (lf 95668787273862) (lf 8560262138234951729288) (lf 6644359207) (lf 123155503644696))) (node (node (lf 13355901063) (lf 11879686289) (lf 6107619411) (lf 1859795)) (node (lf 1946361875) (lf 35738221912093) (lf 6376087635) (lf 3162371)) (node (lf 35736342732817) (lf 11953868503918762827780) (lf 140202833862871) (lf 3244363)) (node (lf 15637749897) (lf 7315497029) (lf 66527500509225) (lf 1376296))) (node (node (lf 79791760605869319544422404) (lf 417829) (lf 1098999269854716114) (lf 16577650871)) (node (lf 47830433718291) (lf 1135012671898730668) (lf 68725718605853) (lf 3244303)) (node (lf 123705863905425) (lf 1026937276964839556) (lf 53332622835744) (lf 3244383)) (node (lf 3020201997) (lf 5436465223) (lf 16980484325) (lf 123156577386536))) (node (node (lf 7379454317793767399558) (lf 16711688375) (lf 9076798002144061571222) (lf 17114816699)) (node (lf 819738705199775878) (lf 11732696719620923899950) (lf 139103322218715) (lf 3227941)) (node (lf 125905692565637) (lf 117661570228358) (lf 486445941139456068) (lf 83572547584016)) (node (lf 7449485359) (lf 16040845519) (lf 16040714415) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11c241fc36708e1 0x1aba420c36d0a52 0x10ec23948438cd6 0x1a2c30d8456908b) (w 0xc1418581d0908f 0x212630d86ae860b 0x212e032806f0015 0x1a72048c3d30121)) (q (w 0x11ea34ec6a10c52 0x9ba350c65b0a8a 0x11da426c5a70c42 0x18ac2ca484f86ce) (w 0x624135458f8b1e 0x1c340bb81c905ea 0x1b1c36086c90df6 0x1aca2cac0030d7e))) (q (q (w 0x117a428c6350c76 0x215622388538c9e 0x4bc09a82a50241 0x2166311847290af) (w 0x1176232862d08b9 0x193c34b863b08bd 0x216e125826c88cb 0x193c42ec6770d2d)) (q (w 0x218632d847e90bf 0x11f623e86350905 0x1182241c53d06e6 0xa343eb4863869a) (w 0x191c42e48039006 0x207c2ef881a90bb 0x219e318869690cb 0x2022434c5730b45)))) (q (q (q (w 0x2072435c4a5095a 0x21ae43588110946 0x1e8c3cc84a10f35 0x12ac406486b90d6) (w 0x12a4408486d895a 0x1e7a437c86d105e 0x21bc3d18799094e 0x21c633b869a90df)) (q (w 0x217a401c28b1005 0x1f9c3f287e10bbe 0x1de439e48738fb6 0x21de0b087ca90eb) (w 0x199a43cc4310ac9 0x187c2c1487b8c96 0x1fe425187fa90fb 0x220614087e890ff))) (q (q (w 0xa1c3ea48838fae 0x1aaa441c88304fa 0x221e23888858c36 0x1a62444c34508b5) (w 0xddc23e488b8cee 0x223e17786ae911b 0x20b2448c53f1119 0x1de437648938b5a)) (q (w 0x1ea244ac75d0ddb 0x22663e1889782aa 0x3b244dc6e701d5 0xa1c3d5489d8dce) (w 0xa1c3df489f8f5e 0x9aa451c7c31143 0x1172101c2070406 0x10c42b748a5868a))))) (q (q (q (q (w 0x1ec425487b6914f 0x93435583009153 0x177c34e48ab8c3a 0x1b3e36786ea915b) (w 0x1bae323864f1039 0xeac38887610e85 0x17f40e848af8392 0xfa41f788869163)) (q (w 0xfbe1bb800a87d3 0x1c4e0e486d30e25 0x742443c6210b05 0x146442948b38cf6) (w 0x141428b83b2916b 0x1eac14087ac916f 0xe7c1e483a09173 0x22f62f2869c9177))) (q (q (w 0x145c22e48bf8a36 0xc340e848c1868a 0x208c0b087fc9187 0x231e0ab87ca918b) (w 0x2232464c5d50d39 0x55c088488d8a72 0x233633886ae9197 0x1592467c67909a5)) (q (w 0x141c1d948d18a1e 0x1c4638881c891a7 0x2356327850b10e1 0x183246bc3fb0c05) (w 0xf3c1d948d987a2 0x15bc1fc84c711b7 0x18bc34b48dd8ada 0x113c08c84d28c5f)))) (q (q (q (w 0x113e42484728233 0x237e07b80f30015 0x3c607a80f10015 0x1a3a265c4cb0d01) (w 0x238e27588e18592 0x1a3a472c35708c1 0xa143f648e78cd6 0xbbc13548e98f36)) (q (w 0x23b615e88e691d7 0xe8a477c34b0b21 0x23ce1a288f1884e 0x23d61d588750ed9) (w 0x23ac47bc61d111d 0x19dc35948f98a56 0x23f63ba86c691f7 0x1cfa47fc16f0359))) (q (q (w 0x23f61d5800311fa 0xc36186c51135 0x226e12582628d8b 0x1602480c7750e7d) (w 0x14ac23849038c32 0x241e2f5858a920b 0x742484c24b04d5 0x234a485c2d305b6)) (q (w 0x5bc2c1490d8a36 0x1b4636986d0921f 0x1b4e22b861f0afd 0x244622b832f0b15) (w 0x11c2489c6690d5d 0xbbc48449158876 0x24662f283b2922f 0x183248dc1490ab5)))))) (q (q (q (q (q (w 0x199a48ec61503d6 0x17c248fc64b0916 0x74248ec60d123a 0xaf419149218cfe) (w 0x249607284769247 0x87c30a49278a56 0x24ae06d81089253 0x115a496c5bd035d)) (q (w 0x101c2b0492f866e 0x24ce335868a9263 0x1b24386c70d0391 0xa49ac0030d8e) (w 0x162a363c6c90d8e 0x3443c846c98c92 0x24e600f8180926f 0x24ee3f983370fd5))) (q (q (w 0x9aa49ec3bf0d15 0x18642bf493f8c42 0x250e02c838c9283 0x1a3a39fc73f0755) (w 0x251e22b89458c36 0x16324a4c1cd0621 0x2240fb494b8bbe 0x253e2f6858c929b)) (q (w 0x1eba4a8c6470ccd 0x1aba4a9c149027a 0x1afc00149558c3a 0x13942ad46bf8d82) (w 0x255e07284748d83 0x148c2ad49598876 0x2576197845692b7 0xaaa4afc0e10211)))) (q (q (q (w 0x19dc35a42ab84aa 0x258e27287ac92c3 0x20824b2c27f0f81 0x92c1374967922e) (w 0x24b60b7892c92d3 0x117a4b5c0430211 0x188c137496d89aa 0x164084496f88ea)) (q (w 0x25ce04480ac92e3 0x25ba4bac61d0d1d 0x164496496f81ca 0x1f7429587e692ef) (w 0x112412b864492f3 0x25f6295855a92f7 0x2a24bfc7650bb9 0x1cc057498180d2))) (q (q (w 0x261628c845e9307 0x1d724c3c44508fd 0x14dc43ac3ab10ea 0x260604289808a6f) (w 0xc8a4c4c2a505bd 0xb243d7498b8456 0x263e30d8470931b 0xb924c1c2431305)) (q (w 0x21ea170c2e1039a 0x4dc2b542e5894a 0x14fc3e5499189aa 0x2656197845c9327) (w 0xc8a4cbc44508c1 0x18842c049998276 0x18541e6860e9337 0x11d430f85a2933b))))) (q (q (q (q (w 0x123c218839a933f 0xc0c18381d09343 0x112c29c847a9347 0x3ec2268480934b) (w 0x14fc35b49a78cbe 0x7424d4c65f0612 0x22ba167c2cf05aa 0x169a4d5c5f50bee)) (q (w 0x10c41d149ad8c3e 0x26c626a8564935f 0x26ce28784250add 0x1fca4dac5d50d31) (w 0x107c2b649b78b82 0x107c29e856c9373 0x14e428085689377 0x26fe4d68474937b))) (q (q (w 0x160a4e0c487130d 0x177c34c49c3865e 0x271e1b38474938b 0x27262e184310c29) (w 0xe42368c6d10005 0xc3c46149cb80ae 0x27362b985a49187 0x169a430c53f10c1)) (q (w 0x27461b389cf8ae6 0x7424e9c50b08bd 0xb8a4eac2d705a2 0x1ab2171c1cb039e) (w 0x17f449049d78cd6 0x1cc2490c6bb0d6e 0x24061a083ab1202 0x1aea4ecc6390b25)))) (q (q (q (w 0x24235cc6b90c62 0x123c2414091803a 0x1aee32b891e8907 0x23ba448c48f1121) (w 0x19344a748ef8ca2 0x253e0a98980923f 0x200a4c0c5af13a1 0x14c41f448038cc6)) (q (w 0x22ae12588aa87d3 0xa366c6cd0005 0x1b2c00146c38d86 0x1b2e38481c88007) (w 0x722384c70b0391 0x1cec1d541c98e1e 0x1c3e39e83aa8e17 0xeaa39dc7410755))) (q (q (w 0x1d141d5473d8e86 0x1d063a784428757 0x19d2221c7510885 0x1dec33a47438efa) (w 0x1c8e3bb87228ceb 0x1c2a365c7770d95 0x1de437e470b8eee 0x1d163bc87548dfb)) (q (w 0x1c22361c7790d85 0x1de438747098ef2 0x1bfe3ba86fe8e1f 0x1cc2382c7750e09) (w 0x1dc43a447318eea 0xe3b880028e93 0x1cea0e4c7710391 0x1d84371473b8ee2))))))) (q (q (q (q (q (q (w 0x1bce3b086f28dc7 0x1cca37cc7610df1 0x1d8439c47338ec2 0x1d2e3b0874a8e73) (w 0x1b323a7c7610eb1 0x1d8439e46cd8ec2 0x1cae396872a8e7b 0x1c72372c72d0dc9)) (q (w 0x17ec1d9471d8e5a 0x1d460b785848e5b 0x1d560b7888704c5 0x2a3acc5410765) (w 0x11742248761869a 0x1dc6327850b08be 0x1dd615d82bd0f75 0x1dde2e1834b0745))) (q (q (w 0xd3c1d147798862 0x1d623bdc5c30862 0x7cc34d47598a76 0x221e15d83228efb) (w 0x274621885cf0741 0x160c0ed83bf115d 0x86418849db8b02 0x277633b88fb0d6e)) (q (w 0x11044efc3690d8d 0x20524f0c47308ee 0x1f124f1c839066e 0x15924f2c7cd0b72) (w 0x27a62a089e7883e 0x118a4f5c5190d39 0x186434549ed865e 0x7ac45949ef8b02)))) (q (q (q (w 0x24d2459c69d0d36 0x1ada4f8c18b0322 0x37436349f38cee 0x233629388cc93eb) (w 0x27324fbc63b0901 0x1aa42af49f9831e 0x27f600186e893f7 0x38436840ef81de)) (q (w 0x27fe08480cf0186 0x1c32500c25304d9 0x135c22b4a038312 0x281e293855a940b) (w 0x196c4f94a0989ae 0x283626a88c89417 0x71e17d81c705fd 0xbee3e083090fa5))) (q (q (w 0x1c8217fc62304d9 0x136c50347218392 0x283e0c785a6940f 0xeca508c3730d41) (w 0x14544444a138a06 0x285e05f86cc942b 0xe4250cc61d04d5 0x6341374a1b866e)) (q (w 0x21403680b0943b 0x21609e87a880db 0x27d250fc1590f05 0x288613789f581c2) (w 0xbf4511c1c90e4d 0xd72513c29b144b 0x1a3a514c3d3003a 0xade15b8a2b8cde))))) (q (q (q (q (w 0x1af2516c6cd0e01 0x7fc3564a2f8cb6 0x7fc3584a3183fa 0x222c3e94a3383fa) (w 0x28de3878746946b 0x1c2c4bf4a39882a 0x28ee0ed83bb12ff 0x28c251ec1db12fd)) (q (w 0x28660fe81fb1432 0x28fe11786cb0e29 0x1772520c5730afd 0xdcc1d94a4383b6) (w 0xcfc3688734948b 0x122423f4a478026 0x15d43224a49888a 0x1b3417487109497))) (q (q (w 0x293e31085a6949b 0x9aa528c71d0755 0x15cc3124a5383fa 0x295e0eb869294ab) (w 0x29662eb833d0da5 0x1a2a52dc2b11455 0x25062eb83b71282 0x189238dc7330e35)) (q (w 0xb42d34a5d8af2 0x7fc0fd89cc94bf 0x298e2b9858094c3 0xf94532c3eb0b45) (w 0x297e0158a5e94cf 0x9aa534c6c70e31 0xe9c20a4a6b85ce 0xf0c2c24a6d8752)))) (q (q (q (w 0x2fc27c4a6f877a 0x1cec36387570186 0xbdc35640bf8e7e 0x290c389876a94e3) (w 0xbac33986ae9487 0x29d61e1857e94e7 0x118a53bc57314bd 0x15cc2c14a79888a)) (q (w 0x29f6174870c94f7 0xe3a53fc5d50d2d 0xf8c3554a8180b2 0x1a32541c52d0abe) (w 0xc7a542c5d903ae 0x1a1452e4a8785d6 0x297620883908d0b 0x2a162ec89031509))) (q (q (w 0x6ba544c18f04dd 0x76c52b4a8b8022 0x2a360c781b094af 0x74204bc0970015) (w 0x5243e14a8f846e 0x9e402084849523 0x1e36122878c9527 0x1ea254ac6730d59)) (q (w 0x17ec47d4a978a32 0x2a6e11c81d09533 0x2a7606d818704f1 0x211e1db83bb108d) (w 0x2a7e39e87690bb5 0x16ec3e64aa183ca 0x2a961dd88ae9547 0x1c42543c2b1150d)))))) (q (q (q (q (q (w 0xc02553c221044a 0x3f424043018e4e 0x1212393c65f06ee 0xb40774aa9888a) (w 0x2ab653988ae9557 0x1a7a557c43d08ad 0x1b34553469f8cf6 0x23de47b826c9563)) (q (w 0x115a559c3051241 0x109c1d94ab58872 0xf3c1ae4ab78836 0x1a6255cc45f08c2) (w 0xbbc4214abb8cf6 0x2afe197838c957b 0x236e22f88db08c1 0x2b0629685270e79))) (q (q (w 0x149c39f4ac38d5e 0x75c4574ac58a5a 0x2b26204855e958f 0x1582502c43d1409) (w 0xeca565c4e1081a 0x122c22f4acd8cf2 0x103c2b04acf888a 0x2b4e275855a95a3)) (q (w 0x1212547c23d151d 0x1fd256ac0db06c2 0xd7c1cf4ad789c6 0xbbc47b48bb9176) (w 0x18c21983a091ef 0xe8400c839880c7 0x2b6e1af839895b3 0x11f24dac2ad1369)))) (q (q (q (w 0x1aaa56ec37701fa 0x22c09a4adf8cd6 0x2b8e2fe86b495c3 0x2b962f2851510bd) (w 0x8b2573c6550ccd 0x15452e4a5194a2 0xe2c1f2855e94bb 0xd945324ae98812)) (q (w 0x2bae1e8835c94cb 0x157a576c57314c9 0x1ccc3b44aef94ce 0x4c578c5db0682) (w 0x64c1354af383ca 0x65c1374af585da 0x1c3436689f515ef 0xf7c2d14af98e22))) (q (q (w 0x2bbe5778afb87c6 0xc8a57ec76d0bf1 0x150c23d4aff8452 0x1af42f985a49603) (w 0x2c0e34786690c32 0xdea582c2bd0d19 0x13f41d94b0787f6 0x2ec0904b098a12)) (q (w 0x1b2c3b285da9617 0x51c208855e961b 0x1b060a186c0961f 0x15b2588c2ef063d) (w 0xff41bf4b138832 0x2c5e1fc837e962b 0x2a58cc64b08c1 0x19744b04b1b80ca))))) (q (q (q (q (w 0x2c7e2ef8696963b 0x2c8e33c8b218c9a 0x185a592c42b0765 0x3e423f4b278bc2) (w 0x2cae2f3869c9653 0x8560208215033d 0x2cb623f83f906f5 0xd02597c5b30fb1)) (q (w 0x20fa598c6bf0e5e 0x111424049ad935a 0xb6428c88709667 0x2cde0f0897e966b) (w 0x2ce606f80e30da1 0x278639f83ab13c2 0x27ca1f8c3e907e1 0xd2c22d4b3b8caa))) (q (q (w 0x8340cf4b3d8936 0x2cfe285869c841b 0x156a5a0c4310c2d 0xc8a5a1c4d90a4a) (w 0x15925a2c2c114ae 0x2d2629e8b478832 0x123c5a5c4310ad9 0x2d3e325845e969b)) (q (w 0x1b025a8c1610ad1 0x123c2b24b538a56 0xd3422e4b558862 0x2d6621a856a96af) (w 0x1ae23bdc06f0ef5 0x2d762fd8b5b8a82 0x6024e2c64d1389 0xb6434e4b5f83e2)))) (q (q (q (w 0x2d8e1a5846096c3 0x179456dcad915b5 0x2d965a08431091e 0x274a5b3c34b0b1d) (w 0x540884b698c9e 0xfe42404b6b826a 0x122c23f4b6d88fe 0x172c5734b6f8cae)) (q (w 0x12041fc854896e3 0x191c24e89d296e7 0x117c1e7846096eb 0x2de62a28b6e96ef) (w 0xc825bdc5fb0d71 0x17cc2d14b7d8456 0x2e06125862496ff 0x11fa5c1c5c10ccd))) (q (q (w 0x11f25c2c47b007e 0x122c5c2437986f2 0x199a5c3c657088a 0x199a5c4c6470cae) (w 0x12025c5c6570922 0x10ac2b7403d807a 0x2e3e02a8108971b 0x2af247cc18f11f1)) (q (w 0x19445b14b918a56 0x28563278a1496c7 0x22d25c9c4450912 0x1a6a5cac445091a) (w 0x18ec5c24b978c76 0xd1c1cd4b998c62 0x14fc5a64b9b884a 0x2e761208616969b)))))))) (q (q (q (q (q (q (q (w 0xeca5cfc34b08b9 0x1592446c483111a 0x112422f4ba18a7e 0x2aee2ef8aba9747) (w 0xde25d2c20f0c25 0x2e9e29e837981ee 0x3dc1bb8b9b1119 0x11245b1488d80ca)) (q (w 0x233e29c88ce9737 0xc725d4c0430221 0x193c59a4bab85de 0x14ec33e84d2966b) (w 0xfd41fb86b8975b 0x2ec6177826c975f 0x2b3a5d9c44b1709 0x22c0584acf8c96))) (q (q (w 0x18525dbc42f176b 0xd2c1cc4bb98836 0xdcc20d85c31777 0x2efe0b3858e977b) (w 0x174a5e0c5ff0c1d 0x50c18f4bc38346 0x1941fa839a978b 0x11ea5e3c0f708fa)) (q (w 0x2ebc3094bc986f6 0x2f2e2518b9e975f 0x11fa5e6c4e308ad 0x18fc2c54bcf8896) (w 0x16445af858a97a3 0x163a5afc62d0c7e 0x197c13c4bd38bc6 0x193433b8b1e97ab)))) (q (q (q (w 0x2f5e10285f8963f 0x29fe2bf84d514fd 0x217a5ecc0790745 0xebc2a44bdb8a16) (w 0x261e32f898697bb 0x60254cc5411531 0xaf418f41ef83de 0x2b641e8835e97bf)) (q (w 0x21641374be18732 0xba405a893497c7 0x2f961358af504de 0xdfa5f3c43b08e9) (w 0xe641d183fb006e 0xf0c25b83aa97d3 0xbcc17a88ae97d7 0x21ee24e887a97db))) (q (q (w 0x163436481ed1271 0x177c45686970c72 0x169c102819897df 0x52c3c14bf18b46) (w 0x2fd60a4879097e7 0x1a7e0e8890b0d3d 0x2fde06380d70da1 0x233a5fcc4e3128d)) (q (w 0xeca467c4ff0896 0x2c725fdc419084a 0xa840e84b1d9186 0x2ff634d869703e6) (w 0x1a3400886d117d5 0x2c025f5c2630d1e 0x238a580c65b0896 0xb1c3474bff8cd6))))) (q (q (q (q (w 0x222628488889803 0xb1c13181e10d25 0x72c0e782de9807 0x9bc017847485bf) (w 0x148c2394c0581d2 0x30262ea8580980f 0x222a442c88508e5 0x12245b14c0b8bca)) (q (w 0xefc1c54c0d888a 0x304639d8740981f 0x1ae2609c00506b9 0x18ec2424c158a46) (w 0x19ac29586aa982f 0x306e2ed868c9833 0x17e260ec3830aad 0x40c23b48f591ea))) (q (q (w 0x19441a58462983f 0x14340ae856e9843 0x2ee2611c4310936 0x5641964bb98bf6) (w 0x309e2538666984b 0x2322453c4a9114d 0xd9c49248c9855a 0x118a614c52b124b)) (q (w 0x17f44ea4c2b8c76 0x30be03c8110985b 0x142c5cbcb9713a5 0x15ba618c64f093e) (w 0x19c43124c3387ea 0x30de1dc84f8986b 0x15ba61cc52b1235 0x241261dc4310936)))) (q (q (q (w 0x30f654183df0c36 0xd6a506c2ad1419 0x10ac30b4c3f803e 0x10d42b64c418bca) (w 0x121c4e94c4382be 0x22fa622c4450c9e 0x19445144c4785b2 0x117c09a845d1453)) (q (w 0x1434328845e9893 0x3136323888a9897 0x2e6a5b7c44516dd 0x126c3bc4c4f8946) (w 0x273e2d689ce8ef3 0x29da628c5ad1399 0x11145bc4a778b5a 0x2cf63288b3c96f3))) (q (q (w 0x1dea55dc64d1575 0x12245de477b8952 0x21562818854977b 0x298a3b8c49b0ee1) (w 0x125c4464c538b5a 0x2d262478b48911b 0x2fba62ac41f1649 0x7545424bef8c92)) (q (w 0x1fc0028080950b 0x2062d889f880ff 0x2fba4fcc4ed14b1 0xee44a04a598b82) (w 0x211e27688469283 0xeaa5f7c5ad0f11 0x243a62bc4d709c2 0x32450b490f8ae6)))))) (q (q (q (q (q (w 0x285e2da8b2e8193 0x1d42597c5ad121d 0x16e43aa892f141a 0x2d452f893498b3) (w 0x6b413181fd0536 0x63c125890904de 0x6b40eb826298b7 0x340c7824b18b6)) (q (w 0x63c2d88c5b835e 0x317e0b78c5d8ae6 0x20fa630c76f0bf1 0x1240d74c638876) (w 0x3944224c658322 0x31a61e8869c98cf 0x315a635c5151425 0x37c23a4c6d97ee))) (q (q (w 0x12c2637c3670882 0x12c62b4856b0862 0xa7614d829d04d5 0x7f449fc93f0b49) (w 0xd9c2d14c7183fe 0x191263ac57318e7 0xeca63bc6770cba 0x159263cc4ff0a1e)) (q (w 0x16a263dc4310936 0x9c0cc4c7d8056 0x320606f847298ff 0x14d2641c36d11f9) (w 0x115a642c70f0eba 0x1b4459883ab09ba 0x39c129826e990f 0x13b449e845684a7)))) (q (q (q (w 0x322e0728be29913 0x1f24646c52b0fa5 0x18d429186b7191f 0x5043d44c918c76) (w 0x30cc2b44c938f06 0x196c29f84849867 0x10ac288856a992b 0x12fe25f8740992f)) (q (w 0x3b23a0c14515fd 0x3b6136826b0056 0x3266019803708f9 0x326e338852f0d55) (w 0x327621684210765 0x327e315863f08c5 0x32862af83b90ab5 0x209a651c409115d))) (q (q (w 0x1e72652c7a3091a 0x3296652848b094a 0x329e40b84990f35 0x1fca654c0db08e5) (w 0xa043fa4cab8b5a 0x1cec3ab4cad8f4a 0x15223abcc370e77 0xdac2d34caf898e)) (q (w 0x28e411488ae9963 0x198c6528ca68453 0x329e5fb83aa994b 0x7c60f881e70c21) (w 0x174659c6bf0da9 0x28b65168176996b 0x32de38687050331 0x2b4a65cc65511f5))))) (q (q (q (q (w 0x18842d24cbb8286 0xbd44844cbd84de 0x3ec23f4cbf8326 0x31a2660c44d0cbe) (w 0x30b44b04c69879e 0x18be31e862e985b 0x344661c0cb0f65 0x584249856e998b)) (q (w 0x7d40f98134998f 0x3dc64c811083eb 0x261e07c89869933 0x3326385875309e5) (w 0x4451644bd897a 0x7ac1964a2d84c6 0x81448441eb83e6 0x13745f688af13ae))) (q (q (w 0x332e16382b509da 0x33360e581cf05b9 0x98a180c1c90601 0x149439f4ccf82e6) (w 0x230c35e4cd18a52 0x335619888fc99a7 0x335e1a684a308b9 0x336612580e504d9)) (q (w 0x9aa66dc16f0365 0x63c484459d8b3a 0x9bc311895699bb 0x163449c858a99bf) (w 0x338622086249273 0x1582671c0e708e5 0x39447b4ce589aa 0x1b1423a48f78a56)))) (q (q (q (w 0x33a6286856a99cf 0x255a675c95504d5 0x118a676c0e505fe 0x11bc13849c39386) (w 0x7740f2858099df 0xabc15c871283bb 0x33ce424883e99e3 0x33d62d8818f11fd)) (q (w 0x33de126824f13e1 0x2f2267cc1490641 0x293c4754cfb970a 0xcdc4874a4f831e) (w 0x2276361889c99fb 0x16a4d6c3671359 0x3a44df4cb39966 0x137434549bf86de))) (q (q (w 0x1640d94cff8cda 0x340e06386c49a03 0xbbc5278cef19d5 0x10401e4a4f831e) (w 0x33be24d89d0807b 0x1a32682c16704c5 0x13644d54d078cd6 0x20fc30f8c729a13)) (q (w 0x343629585569a17 0x20fa687c43b08ad 0x5bc1314d118c46 0x345601d837a9a27) (w 0x2be268bc2e719b1 0x23f268cc0cd0182 0x9341314d1b8182 0x14b42fa86aa9a3b))))))) (q (q (q (q (q (q (w 0x348653b86cc9a3f 0x11c2542ca851269 0x348e1b3843f0a5e 0x5ae0b582250365) (w 0x273a51bca37082d 0x1582692c19106de 0x349e2068391077a 0x10341998a750ac1)) (q (w 0x1440258a689a53 0xbac54a4a69845a 0x34b610287129a57 0x34be386818d0d8d) (w 0x34c633684b70d15 0x34ce33782b50d19 0xe2a69ac14917bd 0x9c66f4d378666))) (q (q (w 0xc7a66fc0e50052 0xbac3884d3985ce 0x29dc5f34d3b85e2 0x34f621d8c8897cf) (w 0xc740d981691a75 0x117269fc22b00ae 0x144c5b04d418032 0x351603c89d09a87)) (q (w 0x16926a3c22b110d 0x139c5684d498c32 0x352e29283aa95a3 0x26fa6a6c0e90d8d) (w 0x8242d249bf832e 0x6446584d4f8402 0x3b64fe80ec9963 0x27f60b7857318b5)))) (q (q (q (w 0x2df243ec33710f9 0x35c3634b7d8296 0x3546598845698b7 0x2ce4368836f08e9) (w 0xd0425b8aae9aa7 0x115a6aac7350756 0x189253ac33d14ea 0x1cec27b4d578976)) (q (w 0x356e1f38ade9ab3 0x13da5f3c36f17cd 0x19b43474d5d8752 0xcf422b4d5f89ba) (w 0x358e28883b29ac3 0xbc0d74d658a02 0x35a639282fc9acf 0x12c60ae85130961))) (q (q (w 0x1f2a6b5c66f0d19 0x167c3124d6d82ba 0x2cc26b8c6a71adf 0xb326b9c00f070a) (w 0xeaa390c1d70e42 0x14bc298866b1a7a 0x35d60a485609a7b 0x35de2ef85c30c2d)) (q (w 0x3aa6bcc53b0765 0x35aa383c7070d9e 0xd8c47e4d6b8562 0x345454d7b8672) (w 0x3400881b29517 0x55c45387c49afb 0x36060af87829aff 0x1c326c1c02d0d89))))) (q (q (q (q (w 0x35c68142238446 0xf9c33883aa9a07 0x6ca6c2c6b10d5e 0x170c1cc4d8783b6) (w 0x1d526c4c4a90862 0x283622b8751141a 0x6cc6c5c0a51965 0x363e0eb81e31b1b)) (q (w 0x98a62cc33718b1 0x1c3404a81691b1e 0xedc66e82f505e6 0x1cd41b38341074a) (w 0x35c36386df17ee 0x16526c8c24b018e 0x16560b7824b02d2 0x10ec238802d1a05))) (q (q (w 0xa6c3574d03908a 0x2c7c49d4d938ce6 0x104c0524d958fee 0x229a02dc1b100b6) (w 0xb643f440a582ae 0x9f43fb4d978f5a 0x13b426e873e9b33 0x88e11382229b37)) (q (w 0x89e41685130f71 0x367640685130f61 0x367e2ef85c30b1d 0x6ba6d0c513163d) (w 0x1c3411181fb1966 0xad468e4cb38d8e 0x35761d28d5c9a3b 0x104c050c0a1045d)))) (q (q (q (w 0x362e6c581b09b47 0x36964f88cb30359 0x75c312859f0359 0x369416382cd0e86) (w 0x1b12166c6c70e3e 0xb405a80d101ae 0x211421d84710e3f 0x369e05a86c48e87)) (q (w 0xe426d4c1a90141 0x280c0d64dab834a 0x36b60c78be49407 0x35461d28d5d1aa1) (w 0x36be3e885130f51 0x280a6d8c1890359 0x98c15c82af154e 0x1d6c6a84a038496))) (q (q (w 0x20c02d4d518da2 0xf141dc8d8a80b7 0x1d34101805b80b6 0x1b5c36386db0da2) (w 0x25402d4db38d86 0x1b6c368874d1b66 0x1b0c36b86c70dbe 0x20c6d1405b831e)) (q (w 0xf141dc80a09b47 0x31c40d480951b46 0x1b6c368874d00b6 0x5440c787190dbe) (w 0x25202dc6c70dee 0x31c46d44207840e 0x2cc41db83c11b16 0x36b40a8805b08ae)))))) (q (q (q (q (q (w 0x1c6437b824b02d2 0x354466e8207031e 0x1b1c36f843b01aa 0x75c14e8cb280b7) (w 0x16c0d68263040f 0x28202dc24b031e 0x16a050cd8d034e 0x5a46d6405b98be)) (q (w 0xefc34946db9406 0x366c64384570dbf 0x9841b68c878d8e 0xb1c6d24cb38876) (w 0x92c6598263056a 0x35c1b3805b18be 0x16e07480e701a2 0x11c2659c61d0d15))) (q (q (w 0x10ec3a1884500b6 0x1d0e60e845680b7 0xb43a1836318d9 0x1d0e21d884508e2) (w 0xb45fb884118ad 0x3076422843b08e2 0x35c59883b70aad 0xb460e8457016a)) (q (w 0x1d0c422843b08e2 0x36643d3405b80b6 0x31c62e8d828e87 0x5bc238884501ae) (w 0x16e02d843b01a2 0x135462ecb1f0f99 0x181c485869c98db 0x55c47d856b0bfa)))) (q (q (q (w 0x1fcc3dc82270cba 0x35ea303c82d0f42 0x22c26a8c33106d2 0x18cc49088fb0542) (w 0x170c6cf858b03da 0x19dc4e285df0c9a 0x184c2b88b7e9af7 0x87c0b384070b26)) (q (w 0x940d881af071e 0x193423786c50056 0x36744e38d838bbe 0x35c291843b1af6) (w 0x2c7c06a832f018e 0x181e06a85230c0e 0x1f146c18d5108e9 0xcbc291843b1af6))) (q (q (w 0x115c30385250f9a 0x31c06b843b18da 0x31b62548b4a8c0f 0x34402d86070fa1) (w 0x360e20f8acc8c0f 0x55c64b856b0d2e 0x323c4194d8b8a26 0x1ef432685df1b16)) (q (w 0x181c3d3883d1072 0x148c068846701aa 0x144c052460780b6 0x1f143e587a9014b) (w 0x359e0148d669b17 0x35419b8d8b0f21 0x1b1a6ccc43b141a 0xcf46688da99a4a))))) (q (q (q (q (w 0x35c6cc843b141a 0x940d74a0d818e 0x16c50687d09b33 0xac6cc4a0d81a2) (w 0x181a6b3cd6708ea 0x34fc20b4607941a 0x1346b3838f04c2 0x24045fb87471aa2)) (q (w 0x10ec1d5873d0e1e 0x15aa3a3c0c701ae 0x203c6ce8b211b06 0x55c3d44a0d98da) (w 0x1e443e58a0d18db 0x34fe1da8331141b 0x2c823a3c0d50e8e 0x15ac3c4841f159a))) (q (q (w 0x28326c0cd8116b2 0x148c0688d811396 0x10ec22b84d500b6 0xed41dc87910f96) (w 0x148c3a384571ab2 0x14ac297853101aa 0x10ec068860700b6 0x29bc6b047478fa2)) (q (w 0x31c3688a0d8756 0x1d1c0b78d6701ae 0x10ec303852f0a62 0x19746cb474780b6) (w 0x19342ef89f31116 0x1f0c3e682fb0e86 0x1d0e3e880d50a46 0x1f343d482d91159)))) (q (q (q (w 0x15c452f4d818f86 0x11d46b381670b26 0xeac4808d5117ee 0x3604113864d0bbe) (w 0x31c06b80d50876 0x135422b8d3f065e 0x1f4406a843b1b02 0x1d0c295852f0a62)) (q (w 0x14c450645938a46 0x359c5fb86070a5e 0x10ec3a3859302de 0x7ba2c9c05b01a2) (w 0x93c368401b8036 0x181e1f28ce683df 0x1b6a3a1c24d1b49 0x301406386c70d9a))) (q (q (w 0x1b6e06b843b0496 0x33742d482090bf1 0x35541b38747831e 0xea63b983a9074e) (w 0xfac506c18f0b51 0x1d8c29a8ce787ca 0x35465fb83a91a7f 0x63c66e86a90b51)) (q (w 0x5446a88d911aab 0x31c35f86f501aa 0x34fe5fb8d3e9aa3 0x34fc544846f1aa9) (w 0x1b6c6a88457096e 0x92c60280d700b6 0x1b6e06885930876 0x14ac3a3846f1511))))))))) (q (q (q (q (q (q (q (q (w 0x2fdc3b986db0a52 0x10ec1258c0500b6 0x69c6d146db8b26 0x104c6c780831b1a) (w 0x25435f87150db2 0x1b0c36e816f0312 0x1bd40a88337067a 0x81c47f40958d7e)) (q (w 0x1d3404a41a782de 0x28204ac337034e 0xf841f68d8f0106 0x5440d38189012a) (w 0x3540b78337067a 0x1c5437a86d917ee 0x13da041c0c70d7e 0x115a04aca6f096e))) (q (q (w 0x5bc21d80950106 0x20e5fb875b01aa 0x14a46688c571ac1 0x1b343638a030106) (w 0x5bc13180c717ee 0x92c06b8c050db6 0x16c068843b0b26 0x2560c585a88107)) (q (w 0x2cc4050c6c5138d 0x187422a8691077e 0x10ec12f8d6704ba 0x366a0a8c0c701ae) (w 0x10ec6b386c70c0e 0x115c0d3c0c701ae 0x54621d825f02a2 0x1a4c103c3bf0bb5)))) (q (q (q (w 0x1dac15e8c0307db 0x31c06b80a08827 0xc2435b40a18876 0x98434944f78cba) (w 0x98415a82cc8b27 0xe9c3628c8708ea 0x104c0508341074a 0x3545fb87351a7a)) (q (w 0x10ec0a880c701ae 0x176c34940a188aa 0xe3c1a087330ed2 0xf941f08475004a) (w 0x5a422a80d7190a 0x1b7c21d8d6704c2 0x359c13088e71abe 0x20c21d84550142))) (q (q (w 0x2a7a0a8c0d100b6 0x14a42928693077e 0x359c0b4826102a2 0x16c04184550142) (w 0x11d2050c43b01a2 0xeac37483e501d6 0x35c21d8bf70006 0x1341c64151818e)) (q (w 0x31f423a42cd86d2 0x306a303c3e507d6 0x1da43ae85350cd6 0x12dc271873d0e1e) (w 0x9840a8860709da 0x12dc27681a702d2 0x16c06880a108ae 0x1d0a050c43b0106))))) (q (q (q (q (w 0x15cc62986250bb2 0x69c0a8892f0982 0x27e46b380d7018e 0x34421d80a102de) (w 0x366a050c08300b6 0x301406386c719ce 0x69e06b843b0496 0x2fdc69e80d70751)) (q (w 0xea621d824b180a 0xad41118db10e21 0x300c349814d04c2 0x14d41db83bf0ac2) (w 0x339c3b1824b0756 0x69c22b84130752 0x1b343638d3d0dea 0x3440638bf70d7e))) (q (q (w 0x35c04180d500b6 0x28421d824b180a 0x23fc0fe890880b7 0xb1c36687110312) (w 0x5bc13180c7056a 0x92c06b8c0500b6 0x16e21d80830142 0x13fc2878a990765)) (q (w 0x2861fd860c8107 0x28020d3c6390b15 0x29ac35c43a981ce 0x28342d385f30c42) (w 0x4a418f4413831e 0x944312412b8256 0x1a4649987d08c0f 0x1e42303c66f0c0d)))) (q (q (q (w 0xbb438846c590ee 0x81410089d68db3 0xf941f588688db7 0x1c5613d87c08dbb) (w 0x92c19e8c05194d 0x1d0e21d87a5179a 0x30123a3c05b0f7d 0xf841c5475d8496)) (q (w 0x1d745fb487787ca 0x1e42e789ae93f3 0x280e6b687a89403 0x1d1a598cc031459) (w 0x306e49b8bcd850e 0x2f4e2e2817b17a5 0x248260dcc1b0f85 0x14d2643c65d1186))) (q (q (w 0x1e52653c3a5074e 0x10ec4fc4ce781a2 0xedc1d58ce713f3 0x2cc269fc5250a52) (w 0xaf43ae80c70496 0x34fc6ba87a50e86 0x1494294805b19ce 0x2fc23a1c43b08ae)) (q (w 0x15f40bb4b3194be 0x33441318c030dfe 0x1a4c34783bf0c3a 0x1a4a3f2c7e5057a) (w 0x35463fa8d3f857a 0x176a6aacd3f0fa1 0x187460182630afa 0x32b46a882bd0d1e)))))) (q (q (q (q (q (w 0x1da44fc82810202 0x149429483ab0e7a 0x10ec22b80130fca 0x3552656c05b1836) (w 0xa423a4d51877e 0x30c59c81090da2 0x98a6aac43b0292 0x32b43a14d618c3a)) (q (w 0x10ec22b8d511836 0xedc1d547439836 0x115c0098d751aaa 0xa0449b4cad8876) (w 0x115c00987430fca 0x1d0e60d805b0876 0x357c30c8a671909 0x306c3a182bd0d1e))) (q (q (w 0x1d0c1df8d3e8e87 0x1d0e21d8c1b08ae 0xc723f2c4a9185d 0x299e1318a2d03aa) (w 0x1c42617c59f04dd 0x1e7a6a8c2af0572 0x35843474d5581a2 0x1f426c0c57d1adb)) (q (w 0x12a46a247438e86 0x21a45eb89ce9a8b 0x14a42928cac97af 0x17142ef858e995b) (w 0xda61b484749b07 0x1e3a500c4a91401 0x1e826c6c0d101aa 0x27e41d54d8f81a2)))) (q (q (q (w 0x1f326c8c5250a52 0x10ec22b8d91067a 0x3543dc4d998f82 0x35ee6bd87c49b3b) (w 0xcbc2918d910662 0x1d0c3e0843b08ae 0x12a46ca4d919b32 0x1eb40ab85130ad2)) (q (w 0x115c29187f101aa 0x36443a189370876 0x32142608a549b33 0x27e43b18ca70dba) (w 0x36446cc824b0876 0x3543d444c18f9a 0x29562f986b88dbb 0x1ea21b4c0e906d1))) (q (q (w 0x36843d548c7918e 0x3412653c05b0fbe 0x329c4e28d83055a 0x3664260824b01aa) (w 0xcbc3a186771b22 0x13063e9843b08ae 0xcf41988d7b0f99 0x17cc63e4ca7865e)) (q (w 0x5441b788fb08ea 0x19741328523194e 0x32b421d84570a4a 0x1ea40a9878282a3) (w 0x230c4858b2a98fb 0xc3c6c68d550a26 0x2d02653c65d13e6 0x234c34e4cad8b9e))))) (q (q (q (q (w 0x17ec48585e7117e 0x234e18787b71186 0x36bc6c5892f18b9 0x27cc06a88d30d06) (w 0x329c32e843b11f6 0x306c3a184c102a2 0xc7a0a8c7d30a46 0x11408442b18562)) (q (w 0x54427187ca8983 0x8cc11d81d08e87 0x1f445f38c5c91a7 0x1d0c2948c5717ee) (w 0x1d0e3e5815109aa 0x12dc29a8bf70ec5 0x35744fc875a8a6b 0x14d621d875d0a6a))) (q (q (w 0x5da3b1c15d0f85 0x13dc3e046fb8df6 0x1eba497c6770f86 0x1faa5f3c16102ae) (w 0x36c22a87e510ee 0x10ec64283e508ea 0x24dc636854d096e 0x13b402d87d50e86)) (q (w 0x13546ca4c1b82a2 0xd9c1c54c5d8fea 0x12a420387eb18ba 0x148c60d85690ad6) (w 0x1d0c49b8c6d09aa 0xa043df4c1b82a2 0x306c49b805b18bb 0x7540514c1b81aa)))) (q (q (q (w 0x35fc3d841df83be 0x24dc46387470fca 0x11d422a80db10ee 0x13542768c8507ca) (w 0x1d0c2a68151096e 0x15340a885350876 0x54606a8c1b0e86 0x1f4a29ac57317e1)) (q (w 0x344681815182a2 0x1d1e63387908e87 0x14d23a1c1510e86 0xfec35948778e06) (w 0x31b61bf83f91837 0x27cc4b083ff0a8d 0x1f0c5e68742990b 0xe0c3a68414979b))) (q (q (w 0x52c5fb83b707be 0xb42ad855708ae 0x3074422843b08e2 0x1a721c1c151179a) (w 0x19b4262474d83da 0x10c42e78614979b 0x329e1c187ca983b 0x1c42667c2b9199d)) (q (w 0x1f0a681ca2d055e 0xa1c3e14d0584f6 0x53e051814e9abb 0x1efc3f283670f89) (w 0x11c446380db00b6 0x5444228ca70876 0x5463a1838301aa 0x1ef21c1c2810f81))))))) (q (q (q (q (q (q (w 0x35c4137474389ca 0x341c64ca784da 0xce466a4d718672 0x1ac42d08cea8673) (w 0x54421d847105de 0x30c06786d099ab 0x33e07287908187 0x24da53ac57314e9)) (q (w 0x7841314ceb8706 0x35fe20f856a9af7 0x33ae02d8ceb0f7d 0x366a6c5ca310639) (w 0x115c06380d70d8e 0x177c32681a69b23 0x1fe20d3cb210b8a 0x69c3d04d959402))) (q (q (w 0xee41c54d998f4a 0x1b4419c83ab1b43 0xd9c23a8d7101ce 0x14bc675843b0eba) (w 0x329a6b8c1510a62 0x53c1904ca788de 0x53e1778a190406 0x340e53382b91a05)) (q (w 0x1b5402f814f14ea 0x1b341dc83c50dee 0x35c6ac86c70d7e 0x92c06a82ef1b22) (w 0x39c298852f08aa 0x1d746b88ca708ea 0x10ec02d81510496 0x332c5f543b999d6)))) (q (q (q (w 0x1f121e2c24b0cd6 0x35446387e58fca 0x11d406d8beb8a9a 0x10ec1258d71194e) (w 0x2faa665cceb02a2 0x332c42280db18c6 0x11442588d8c97d7 0x1e5c1e284b18f4a)) (q (w 0x256423a83b901ce 0x119c2918531194e 0x1d7412581510cc6 0x1d1c2a68ceb0876) (w 0x1ffa1e2cceb17d6 0xee43cf8747850e 0x92c2958ca712b2 0xf1467581510876))) (q (q (w 0x25664fc8c568773 0x28e0f181d70145 0x53405181df04c5 0xbd4179855f0e1a) (w 0x315c6c283df07d2 0x1bdc48a824b09c2 0x28c3a38d548147 0x1b1c35f86d500be)) (q (w 0x318c06a80d713f2 0x319c66a884501ce 0x1d7402d83c50772 0x28e67581510876) (w 0x92c177814f1a05 0x1d1c1438d94829f 0x1e7c258879683bf 0xf041db814f03be))))) (q (q (q (q (w 0xce41d5805f067a 0x14ac29785311a7a 0x16c33184670a46 0x115c19780d102a2) (w 0x1bdc36689f901aa 0x35c35f86d50d8e 0x10ec05180c70eba 0x1f943a3405f99d6)) (q (w 0x30d20a7c791118e 0xedc1a083ab0ae6 0x36c0a7855707be 0x245466a884506ce) (w 0x35c4fc873500be 0x28c068845701aa 0x33ac0a8843b0496 0xe6a02dc05b0f7e))) (q (q (w 0x247a02fc4250692 0x14041d940a382f6 0x54621a856e829f 0xe2a0efc5ff0c25) (w 0x17142c641e38776 0x17b40e843418bbe 0xf063638cd08773 0x115a1e2c52b1085)) (q (w 0x56c5ac43e994fe 0x1b5610c890a8963 0x1d1e2f083470b1d 0xeca3f2c4c70a39) (w 0x97c2c1484586ea 0x362a4fcc625122b 0xbbc42d4a7f85e2 0x1d7e363875e97d7)))) (q (q (q (w 0x164631386330b21 0xe3461ac0270b4d 0x319e1fe839a98c7 0x329e27684dd115d) (w 0x332e1378201144d 0x109c30b4cd599b2 0x340e0728bea99d7 0x2d025a5c4a71695)) (q (w 0xd841ce4be197c2 0xa343ca4d3d8086 0x35c6277878e9ab3 0x24d2641c36f1905) (w 0x1b3469d4d85832e 0x204443789b29b17 0x179c0e84d91905e 0x1b6617486d89b2b))) (q (q (w 0x3212118c2311165 0x1f2a6d1c5071186 0x31041af4da58956 0xe640dd81bd0682) (w 0xd0621889d115b2 0xfa26acc2831ab1 0xcdc2b989f90cd2 0x27e6485869a87d3)) (q (w 0x1ef26d6c28d0f4d 0xd9c4824daf81aa 0x36ce32a87d29b63 0xe422cac16d0b29) (w 0x12b43e24db5881a 0x1a742ea87509b6f 0x1f0c14587909b73 0x272e20889ca9b77)))))) (q (q (q (q (q (w 0x1e5c6dec2850fd1 0x15cc0b785809b7f 0x370e16c88709b83 0x27ca6e2c5d51b81) (w 0x371e33b86b507fe 0x2c726e4c0d11b75 0x372e48582db0bfa 0x1efa613c5c7184d)) (q (w 0x37243e74dcd8512 0x373e07484729b93 0xd1c1d9841b0c2d 0x37462c58679151e) (w 0x374e3ef85bb1059 0x37563e685bb0f7d 0x37424a5c64d1295 0x19344e28abb0c72))) (q (q (w 0x1e643d08dd18bbe 0x1f146e887cc9baf 0x16c2d6805b0b56 0x227c3c74dd99b92) (w 0x16d46ec82d901aa 0x244244fcdc900b6 0x22b44e284d50c72 0x16a488c64d0bbe)) (q (w 0x227c6e48dd98b66 0x37263268834913f 0x35da6e8c5c31ba1 0x37443e64d778862) (w 0x8c6118832c9bb7 0x1efa6eec0e50f81 0x34444f4ddf8e2a 0x2aee55d8a8e913f)))) (q (q (q (w 0x241a44fc89f0f85 0x46c2694907868e 0x1e9a6f0c62d0c52 0x19646d14de381a2) (w 0x179c32386770d36 0x9cc3224da3989a 0x147426384c91676 0x19dc34d8da31816)) (q (w 0x114432c82851bc6 0x1534323857508ce 0x18c46e2869884e7 0x378c2d884ad0cce) (w 0x132632388151072 0x203c28ec5b11b81 0x313414785d5095a 0xc4c13984c915ce))) (q (q (w 0x3132139c89f0c8e 0x172c40788151b8a 0x34443744c98b56 0x191c32c86671677) (w 0x21b6436828e9b47 0x9cc6d187d315ce 0x191c44f83130992 0x52c11f877e84e7)) (q (w 0x19ec2ff855b03a2 0x175434c860d0c2e 0x15cc0b7841b0b02 0x1e843c7890d0b62) (w 0x14ac32384d51236 0xeca264c89f16a6 0x16c4531491b8836 0x368e28e87cc94c7))))) (q (q (q (q (w 0x12bc264869d0baa 0x199c23384510a9a 0x2cec32c8647050a 0x132632c86470cce) (w 0x132459dc5cb0f89 0xbbc66e44c984e6 0x1fca6e2c7951b83 0x1a642ea851d11f2)) (q (w 0xa3a6f1c89f0c8e 0x378c3188667095a 0x378e323889f0626 0x1fc26f2cdc10fd5) (w 0x14726f3c7ad014a 0x191c34c8de98baa 0x21b643686668d33 0x1a6c34c80d5044d))) (q (q (w 0x172c6f1886d0c62 0x227c18984c91bca 0x1e62113c2730c8e 0x17fc306427381a2) (w 0xa143c844c98836 0x1fda436c0d10d33 0x5bc3238ae71136 0x2b9a6f1c2ad1b6e)) (q (w 0x378c4078839095a 0x191c44f8313051e 0x13241d94b3b9676 0x175434b851b0a0e) (w 0x2d4c3d6890b14c6 0x18c46e0889f02de 0x3446e284ad0cce 0x1f342e5889f0c8e)))) (q (q (q (w 0x379a264c89f1bca 0x34406a8dc51b82 0x2cec6f284c9113e 0x1f3c113889f10da) (w 0x79e0f38616844f 0xe5e49c858d072e 0x271449c81ed0b19 0x177c32686310c66)) (q (w 0xe5c36441ed8b82 0x17fc48543978b82 0x106c31c860d138a 0x36343cc890d072e) (w 0x29642ef828501a2 0x170432681ed0cce 0x36dc1474397844e 0x199c44f8313072e))) (q (q (w 0x89c2e0864d03da 0x12ba113c7bf0f9e 0xe5e32c8667050a 0x191c21d85bd07d1) (w 0x231c2b743e98f9a 0x21b615687548993 0x30fa1f4c3e9044d 0x18e4364858d18d2)) (q (w 0x17042ef8647138a 0xecc1fa860c8d93 0x146c28389dd0bfa 0x1fdc3d6890b05a6) (w 0x15c42d34b3b8bbe 0x2cec0c7895d0b16 0x177c44f83130876 0x35432385c109aa)))))))) (q (q (q (q (q (q (q (w 0x257447c87c092bb 0x15341cb85b706ce 0x191c2e0889f08ce 0x257622883810d92) (w 0xe5c14285131b19 0x114432385c108ce 0x3694147439794b2 0x227c189895d072e)) (q (w 0x191c2e0866714b2 0x89c1f4838103da 0x157a113c7cf0f7e 0x1b346a843978816) (w 0xee633d83b887d3 0x17ae2f5851b0d2d 0x98a455c8ab04c5 0x124084495d8b2a))) (q (q (w 0x12ac0ab856e8093 0x1a6c1dc869c96a7 0xa8416e43b99216 0x17b43a6891e987f) (w 0x1d3628983b88bdb 0x98a48fcd790ad1 0x13440904c6982d2 0x36de02681b09b4b)) (q (w 0x261a030c0610015 0x48c44c4987891a 0x1d1e2e187469133 0x309a487c5b1121d) (w 0x19342f54c278c92 0x290e0ed8a428bd7 0x334a546c5b51519 0x16f467e4cd38cba)))) (q (q (q (w 0xee632683b899fb 0x2d923a6c64d0e99 0x64c6384b659aee 0x31d62d78c7498e3) (w 0xd026b9c0291ae5 0x19ec6ca43418b9e 0x242c6cac69b0d3a 0x106c2ff86149b8b)) (q (w 0x1a6c45f8acc9bc7 0x37961ba839c959b 0x1fcc54c8c79163d 0x2fa65f4860c9bcf) (w 0x9e26f5c28b0fad 0x247a6f6c6310c7a 0x1504589491f9866 0x364448fc91f18f2))) (q (q (w 0xdfa6c8c82f1022 0x274421885df0142 0x25ac1ce40a18b92 0x37be0a18b1092d7) (w 0x1cb632a872d11f5 0x1a40884df18a46 0x37ce06a87ac80d3 0xc426fac0d50f61)) (q (w 0x191c5734df78542 0x89c14689369bf3 0x16d43f342278f9e 0x37f66ea805a9bf7) (w 0x16d43c94dff844e 0x227c18982989c03 0x2412701c2270cc6 0x10ec29584730e3e))))) (q (q (q (q (w 0x22e606a88b88e3f 0x19dc4e28dcb0b6a 0x994113805b1bfe 0x29445c4dff9c06) (w 0x37ec2da871f0fbe 0x285c70182651bfe 0x198c148822700b6 0x22e6113889f0626)) (q (w 0x16a6ffc5ad1071 0x380e11387cd0b5a 0x11c422b85231361 0x35145008361065e) (w 0x166448b49b18952 0x25622ccc71f120a 0x135458f87f71082 0x2566701843b08ae))) (q (q (w 0x98c06380d707d1 0x1fdc125875d15ea 0x226c59d4e058876 0x381458f888b055a) (w 0x360c2c581670c66 0x16ac06a8959065e 0x193445c831300b6 0x89c44f8e030bbe)) (q (w 0x222c6e587a892b3 0x177c32680d50fa6 0x25643e54b3b9c06 0x24c430b49599676) (w 0x11c2498c323043e 0x1c7c3e54b3b8b2e 0x10ec2cc471f84ca 0x1666113889f00b6)))) (q (q (q (w 0x1d740c983e914cd 0x1fc417789170496 0x31c06b871f0b32 0x15dc45c81a30876) (w 0x166644f89591c06 0x35dc119874d1b5d 0x380c2cc85b3102a 0x1c7e113805b1172)) (q (w 0x351403c88450141 0x3546c68df51152 0x2c7c27f850f0a26 0x16c23385b30e3e) (w 0x16642a68e031172 0x8cc6bb40a1844e 0x1e3c3cc85130772 0x299a38fc5b30502))) (q (q (w 0x1d76177824b0eba 0x1e542d980a50fd5 0xab438f875d0f5a 0x35406380d11222) (w 0x16ac44f843b0142 0x22e40d1822700b6 0x2862cc8e030aee 0x1ee22ccc5ad0f41)) (q (w 0x1284333471f8b5a 0x211607184728ebb 0x2d8244fc4491169 0x9fc3cb48a98a32) (w 0xcb411a88b29173 0x244605087c6846b 0x193c33b877d10bd 0x256610781d08efb)))))) (q (q (q (q (q (w 0x14643db8c390f79 0x290c2c04a6789aa 0x142c28987b29b07 0x10fc33884c49beb) (w 0xb143884e038a5e 0xf241ae4e058566 0x95612a82789c0f 0x3a4137802f08ed)) (q (w 0x193c28c89f89c13 0x1d8e3b187ae93f3 0xeca705c49b173d 0x52418f4e0d86a2) (w 0x384602581089c1f 0x7d404889a30469 0xe420fac2d9026a 0x10e42394235820e))) (q (q (w 0x385639783429c27 0x12270bc3b70719 0x38c708404981c6 0x1a6c0fa8c2a9c23) (w 0x146416c815d1a86 0xc7c1758aa683eb 0x372c45f4e198646 0x7400c80a89c37)) (q (w 0x10fc239401986ba 0x36270fc52f1c3b 0x98a370c6bf0dc2 0x338a710c6e10022) (w 0x188c1314ce38882 0x369c22084729c47 0x6244844e258dc2 0x7442b4e2785ea)))) (q (q (q (w 0x2c66b87c49c53 0x3a450e40f581ea 0x30cc42a8b24943b 0x127c2858e2b8ade) (w 0x266e4cd8d129c5b 0x1a5c41685d502de 0x27b43aa4e2f9642 0x26543aa49ed8c9e)) (q (w 0x31406986cc932b 0x92c6894e059c0a 0x170c5e88b629c63 0x2f4632785df0696) (w 0x116a719c24f148d 0x38d63278503088e 0x1e4459a80cb0f51 0x38e61258a889c6f))) (q (q (w 0x1f3271dc50310e1 0xab44e28e3d98be 0x17f460a89ac9c7f 0x27145e889d50f8a) (w 0xb9c71f8d130f9a 0x1efc2da818f19ba 0x38dc1258677050e 0x30b471d4c158f86)) (q (w 0xbec3e0865d190a 0x1a8c2a6864f08ce 0x1a545d785469c77 0x314a34ac6b90a06) (w 0x305471d4baf82de 0x187c2384c158f86 0x38fe1438e369c77 0x1efa5dccbb90765))))) (q (q (q (q (w 0x118c19787cd165e 0x30b434a8635163e 0x27541828a8f0bfa 0x153423382d705a2) (w 0x43c19646958c9e 0x43e44585e7060a 0x15643c184110f89 0x182464986b90a46)) (q (w 0x179c182810f048a 0x1a54438888b09aa 0x38dc2518b350c9e 0x32c3de410f9c7e) (w 0x270a304c2d90ab3 0x31da34ac4390c3e 0x1df42ba82dd0546 0x270e2818447163e))) (q (q (w 0x2cd616b83051859 0x30b62ea8da30f7d 0xa84188820f0c26 0x195417285c10b9a) (w 0x33743df4c77850a 0x14743ea4da38b9a 0x17542e68da3136e 0x32e41fa8c77189a)) (q (w 0x321417383b30bf6 0x1294172828510aa 0x2b9432a854d08ce 0x193c4e18c84989b) (w 0x270c5098bfc9387 0x119c1478dcb199a 0x19545728c4d0a9a 0x19124e1c64f0cee)))) (q (q (q (w 0x1df42ba82dd0546 0x32142818447163e 0x37dc151c6770c9e 0x1c5754c77999a) (w 0x292c575c25b08c6 0x217c4ee8547088e 0x31dc28c82d3163e 0x270c2e682830eba)) (q (w 0x19dc32a854d08ce 0x151c39642d38c9e 0x119c169869b0a06 0x2b9433b854d0c9e) (w 0x179c0f4861285a7 0x18546d187c08a8f 0x372c1738311041e 0x371c150854705ba))) (q (q (w 0x17ec65c83f50caa 0xaec3d6420f85a6 0x27e415143118fd2 0x258428185fd0d36) (w 0xa8e33b864f190a 0x1e42396c3f50a8d 0x25224e1c7a90196 0x30b45b049498396)) (q (w 0x1d72525c9c30a32 0x14644e14c2d8b96 0x292e1458a4b14b2 0x92c28e89b51a25) (w 0x31de4c0881494b3 0x203c41c8c290f41 0x19945a74c298fe6 0x19e470646658c6a))))))) (q (q (q (q (q (q (w 0x20b25a7cb21034e 0x20be41787df175e 0x38ba642c1611c59 0x32e632789ed0c76) (w 0x118c3a8c32f0ea1 0x1a746d1c63b0baa 0x193c65c82ad0d36 0x389c50e8e049973)) (q (w 0x302434b4df78496 0x27b4689863b0c42 0x27b60b7850b0c9e 0xab459f8da30d35) (w 0x27b6285864f13da 0x302628583291c55 0x1f3c3e685bb13d9 0x193c2314da38f7e))) (q (q (w 0x38be1ff86129c57 0x107c30985ff13a9 0x77a71bc2d1151e 0x77e16889d5151e) (w 0x197458e872d11f5 0x63c4c0472d8bf6 0x38fe24d8b68963b 0x3652720c5cf1bc5)) (q (w 0x2f040e84d9593aa 0x18e433d80a311a6 0x2752051c5c50bbe 0x2d6a469c2411782) (w 0x19843224b5b8616 0x15fc003857104b6 0x1754231832f06ba 0xebc33c84470d2e)))) (q (q (q (w 0x2f060e7850b0c9e 0xecc2f2842b0c25 0x2f061208c1d1782 0x96c004877115d5) (w 0x19e422386970c8a 0x1e6212dc50b0c9e 0xbcc57c477198ea 0x5cc3b88cd90182)) (q (w 0x173c156826302ea 0xecc2f28c41167e 0x17cc2ba866104b6 0x904233824b1782) (w 0x36540fc81cf190a 0x994351864f0a16 0x4e609c8b8e82eb 0x96a0bac1750f99))) (q (q (w 0x365c56641f98cc2 0x5d43e0425b8f5a 0x2b946bc417584f6 0x1dc657283b28cc3) (w 0x7442fe8d170d71 0x111c29d8bad054a 0x21c43be83b3159b 0x2bae285864f15ca)) (q (w 0xa9416e8dcb0f81 0x193c4388447175a 0x2b941d9850b0efa 0x304c2314b3f8fa6) (w 0x2ff410b840506fa 0x17ec2a086350d72 0x142c32786771532 0x119c3e9841f075a))))) (q (q (q (q (w 0x22cc4858164842f 0x30746a282330486 0x30ec63d83ff07f2 0x85e285864f042e) (w 0x2852051c0a3169d 0xd9c4b7437d8946 0x18045ad48b3831e 0x25be13282948c03)) (q (w 0x1ef247ec43f11f9 0x8c611880cb02ba 0x18d421c8c0713e5 0x193c66c82e708c6) (w 0xb9c52a4a1581ca 0x29560728ced133e 0x15925a3c49b168d 0x2e5a212c49b084a))) (q (q (w 0x2d6e285864f1812 0x1efa5c7c6030c25 0x148c23b4b9793da 0xccc0ee897e975b) (w 0x5bc4878d1318a6 0x29525e0c5730b72 0x27f252ac0e5175a 0xbcc38849fd831e)) (q (w 0x30260878c14980f 0x20fc1028a6518c1 0x291c3638c751302 0x344c31180b70026) (w 0xefc2ea888b055a 0x5bc692890f0b02 0x2de35180a10ae6 0x193c3e68a170f7e)))) (q (q (q (w 0x2a9c6b386cc9827 0x188c126824f0026 0x16ec0b78d130eaa 0x1b843908d7c98c3) (w 0x389c6fb8d9319c6 0x1c861258a1d0a56 0x188c21f85f51781 0x1f1468bc83f18ea)) (q (w 0x323c3df87d30d06 0x9f43e04d9788ce 0xeac0f78bc09bef 0x345c1df833b0a5e) (w 0xf744178b2f1a4a 0x203465c8c6b1066 0x1a0c6cb87df1ba6 0x7be3e68c130cc6))) (q (q (w 0x188c417cccf196d 0xaec63088869783 0x4f43d64c138286 0x1034274856098c3) (w 0x32e6110832089d3 0x2c6a68bc1430f51 0x2c6e22f81110892 0x156c52384d51b71)) (q (w 0x27f2692c0a11942 0x17544cd49fd8b76 0x193c34d885f055a 0x2da42fc67702de) (w 0x21b24cdc5bb0c9e 0x359c05a8d25148e 0x156c26a869508e6 0x16ec32780a11942)))))) (q (q (q (q (q (w 0x1e34196486d82de 0x1e9c304814705f6 0x1fdc436813704fa 0x1e361c0899b100e) (w 0x1e3464785bb016d 0x1efc327846713fa 0x4044b740b783de 0x1a0c1258d130e42)) (q (w 0x1c862dd86630142 0x1e362518cd71635 0x40c09b864f0f22 0x193c34a847301b6) (w 0x1e4234ac16f0b76 0x1a5428c8df7010a 0x2161c0852b10da 0x1a563278c2b0d2d))) (q (q (w 0x1efc39080850f85 0x1f2c3e681ef016e 0x2de1978a14810b 0x1f4c3d4851910bd) (w 0x2143df85bb1826 0x217e2b98aee8e43 0x255413585a11209 0x14ac17788490d62)) (q (w 0x227c07a81109093 0x1ea425180750a32 0x4dc5f98bf50f82 0xe043df8c1310da) (w 0x97c62940f58a56 0x3d212fc3231486 0x2140f787211092 0x32e2042c7cb0f9a)))) (q (q (q (w 0x43c3e140f585e2 0x7be3e9810f982a 0x287467182f312b9 0x324c2af47218496) (w 0x22a40ef84070846 0x26b454e884e90db 0x1c8443687e90ff2 0x18bc715834b1c1a)) (q (w 0x19e431d86310bbe 0x1abc17388ad055a 0x7bc2958b210cd2 0x77e0ef8c6a8c5f) (w 0x1aac2f98abb0c25 0x177c0ef89c50cd2 0x13542ab84070f86 0x77e0f7852b0c5e))) (q (q (w 0x22b431c82d71271 0x77a0f7c5df1642 0x77e04287bf0b6a 0x1f5406d81871bd9) (w 0x223c42789ad05ce 0x21cc4bc87d90d5e 0x18be50b866908ce 0x26b441f81a51c45)) (q (w 0x20541b3838d191e 0x87c30941a588ce 0x1c862af8323080e 0x1e0a211c4230f05) (w 0x184c16e83b90472 0x1c840a584230a8e 0x69429586ab0be6 0xd2c7068a170c5e))))) (q (q (q (q (w 0x2843418e2b065e 0x177c58f83130aee 0x19e433d86690c76 0x69645682ad1642) (w 0x184c1d985fb0fa5 0xc8c2b0821f080e 0x177c54b8143055a 0x69426a85150a06)) (q (w 0x8e62ef864f146a 0x8e42958d170ab5 0x77c0d2851909aa 0x1dfa042c7cb010a) (w 0x1b820a0c78f0282 0x10e465441a599c6 0x8e60c78cbc83bf 0x1b3216ec4a316c5))) (q (q (w 0xbc46a883b9819a 0x10fc23980df119a 0x13e639d84f88847 0x128c22f81df0f19) (w 0x344c719875483bf 0x1c8661e855e8c5f 0x1c8239dc4a31169 0x894191478d8a56)) (q (w 0x146422e42bf857e 0x20543de834b0946 0x187c598847690db 0x156a439c83f06ce) (w 0x25aa26dc52509b6 0x212447c36108de 0x23d463949398a9a 0x20fc0c9861f087e)))) (q (q (q (w 0xc4c604495d935a 0x25be143893892d7 0x266e34d82ad1c41 0x157c650840912b9) (w 0x201c43f8c1492bb 0x75452649fd8142 0xc8c18f801103fa 0x205250ac24b04c6)) (q (w 0x18ec33b87bd0e76 0x285415682bb0d36 0x193c1258e0913fa 0x25742ad84d519c6) (w 0x14644cd473b92de 0x193c3e181430f52 0x338c08080a10cee 0x92c704896f0e76))) (q (q (w 0xbbc679473b8fa6 0x1cec42487c292bb 0x1104383473b92de 0x20fc439884f0056) (w 0x40449c81a3135a 0x1d1461b47078e76 0x20fc439843f0e06 0x1f0432e82a28e8b)) (q (w 0xc7c173899b8fa6 0x26b62a684670576 0x1ea418785191b89 0xc3e32787c11336) (w 0x27f60a1899b8fa6 0x1cfa441c1a31105 0x186c21f87051a3e 0x24e2382c83f10e6)))))))))) (q (q (q (q (q (w 0x1cec4d688739102 0x1534233899b12de 0x119c4fe896f0e76 0x25bc39d88730a9a) (w 0xc7c0fe822890e7 0x8a650382bb110e 0x1d246a88aff14d9 0x1b9c37486cf0e12)) (q (w 0x1b3c05a80ea8d9f 0x11cc23882f1005a 0x8a427c843f119a 0x1c8408087c314e6) (w 0x1a0c650855b0abe 0x1c1c39d896f0142 0x77c3e240eb90e6 0x220c0a187a90a32))) (q (q (w 0x1cec38380eb026e 0x2f62075c9390c9e 0x2e743fc887f0696 0xe8a0efc5c50bbe) (w 0xd2c25180790b92 0x2c7c42488148453 0x24e411480a103be 0x38d420e83b28d9f)) (q (w 0xd2c25182290852 0x2d3a373c7b10f02 0x183c20383f719ca 0x177c2e28241173a) (w 0x1c1e0738d4c8dd3 0x15cc0c98d2911e9 0x14ac3e6898118ea 0x1cee07585250a52)))) (q (q (q (w 0x2604387820515f9 0x21ce274874998ea 0x271426a82ad1261 0x22062ef8677163e) (w 0x171437487c3191e 0x1cec075893908ce 0xe2c00783428dd3 0x24bc647400f871e)) (q (w 0x1cee075852308ce 0x119c3e688731335 0x1494294852b0a9a 0x1ba439d831301d6) (w 0x21ce2e288808e77 0x220e007873119a1 0x148c49c8873125d 0x323439d86e901d6))) (q (q (w 0x34dc3a446e981d6 0x14a429587cd06ce 0x3ac37485530a4a 0x23d628c8b1e8e77) (w 0x24e46ae81430f52 0x3ac646873b0dd2 0x1cee31f89068dd3 0x214c1568d391921)) (q (w 0x214e327846710e2 0x128c087856109aa 0x241e07586e90f8a 0x1ea42bf8a3b110d) (w 0xe8c28c8573065e 0x14a434185cf10a6 0x1f1403c84a30a4a 0x101c49c86e901d6))))) (q (q (q (q (w 0x21cc08787cd120e 0x37122bfc10f1272 0x2bc28c889f012e 0x1e4121843300da) (w 0x1f145f987a90946 0x1ba40a181370c9e 0x323c087857f1272 0xc7a036c0eb08ce)) (q (w 0x30436840978576 0x26fc49a40af819a 0x31417682e903aa 0x34c15d831f04c6) (w 0x3ae1258143110e 0x30da2bfc06d0f21 0x157c2ad8473087e 0x267c2348d6e8dd3))) (q (q (w 0x14a429286750bf2 0x1b343b687530dd2 0xba466f86c30d7e 0x9bc06680c105da) (w 0x15fc0728cd90212 0x92c35180a10d06 0x43c5fa810f01d6 0x22143e9406d80da)) (q (w 0x3ae07284770b42 0x2f8a33ac5a11109 0x39403680eb81d6 0x1b60368c8d0afe) (w 0x1ba62e4834b0739 0x11a630f84690b45 0x42422080cd1969 0x1d4e23b836f08e6)))) (q (q (w 0x9043f58e4104b5 0x1fa438280cb1b2a 0x135465081a30fee 0x33405f425b8ab6) (w 0x32842ad8473087e 0x43c682825a817f 0x193c49c806d0afe 0x214e03687c084b7)) (w 0xab470782e70545 0x1534327846710e2 0xa8e32e857f0626 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(7,802216581217963559589350285382),(12,564563529583925776382690467982),(13,11275640973),(30,9076770979996205637767),(36,391835709717291015),(45,66527433515093),(47,68010047270111171421732997),(48,689131017068421252),(49,8560262138234951311495),(52,7969714099905612619909),(54,76472416948593431595900983),(63,900812294652559497),(64,60479917973545),(65,1148557009711014109),(66,9335061424722827747415),(72,108313439240333),(74,495453138313404457),(75,35738288914461),(80,16979255381),(81,9335183030712350187689),(82,1139534414273028249),(87,27447730182),(91,631425892711161272480072917017),(95,2515258979633395342053765455986694),(97,224855832338438),(100,222653050986502),(103,83568722632727),(117,9371369375641872048150),(118,212944427136656475319624056836),(119,3173083187703512612868),(120,100615582834820),(122,571992889958408224),(135,77078356012267154514305088),(140,9224371956933029240979),(149,51131653275677),(156,328778717394550801),(160,5756068777312087449624),(167,1013431426019328157),(168,1013430876934242449),(181,3837377666631099293704),(186,344406966016805584450155220848513246888023),(210,232759024621528827623068712964),(211,1139536614571671721),(227,1432213955031851062),(228,220455974060076),(238,468429893160902701),(239,5132016670644839822630680403705920),(241,4021858624766025973828),(243,1062977069368320165),(245,1067459227310989472),(246,1139547611500159144),(247,76473561146694287958220968),(248,1071984268623061157),(250,76473561115160292661584029),(252,345768926657642327519408412058928291463350),(257,30239925592079),(259,1639370194458026028),(262,97318054715526),(263,631425893781072486487640776791),(266,131404995559591),(267,5132014198391723349312987246608471),(273,1783457341564592145),(275,139096274690133),(276,8449568166842304110745),(280,345768926576505259649996566420142920024089),(282,3837283095438514462745),(284,495453137306722326),(297,47832447107091),(298,9076653871010919268502),(301,5131977028754451592266472464318496),(303,20605488356315097806696777984837533728),(313,109961364021320),(334,33539064520742),(337,42374274360031916658941232373901746241),(341,9224227824150620070042),(344,562985691710447648),(347,68725651234845),(351,292758717542432797),(358,3837314620635906121735),(359,106115557081245),(361,631425893781072494184423497815),(366,1031441426750709913),(367,138551351550127),(368,138551351550108),(369,138551150108828),(370,1121531562716471449),(381,106115690905654),(383,45633893752854),(384,4648863265240792809516),(386,140200686117036),(391,5172640914298796424780711708770332),(392,864791194482745398),(412,27203967239142594794635270),(416,5132053812775654698786604252184745),(436,391858252457369607),(444,8191327264457945718919),(446,9335011883480142913689),(449,11342651446),(459,436900846203306001),(468,47832917008403),(469,224306412503116),(476,222652782493702),(480,29319956398883712532529156),(482,572025878663061566),(500,2398351474449486757892),(502,110016861721360227189096492),(503,968384434159108228),(504,38387453479846891496267846),(521,9408839333888450289705),(529,2576106208444497967828737890394118),(530,8302034753247149400265),(545,15052948535398095282194),(551,572008835561537558),(558,120960776315076),(562,1139540462862532821),(564,495453139991453779),(574,999917878962077846),(577,1013428127551529110),(600,1013431976714281105),(606,29017651143494064922656795),(607,14757823148216879308818),(608,144128933447737351),(612,68010194893607202269691932),(613,1144052860663341242),(621,436899197472735261),(628,436891499951816733),(635,1148555358832697527),(636,37480131907821365579317276),(654,7248584745),(666,88859885119344624823238662),(667,4649007398023202455628),(675,1139541561568633005),(684,139648446742553),(703,76472416948593431595900952),(711,1062977070777794724),(712,1112516666678870180),(713,68726725247013),(714,38385534842797548581830662),(716,1026904286045216792),(718,499953988624900146),(757,1139548160047816861),(758,9335097462319832858797),(768,1148541613930717359),(771,563003834994483255),(772,9372085506265733644313),(791,257522056647699684107009466374),(816,9408979012007621206222),(818,136905775349973),(826,4685896380920719794198),(834,37782953708079925550268453),(840,138546988810332),(842,1139540462862508228),(844,16711606296),(846,139104060407996),(847,76473561164703735578198173),(848,9408812373322977894598),(860,140203706269886),(861,136904768676053),(863,213856219611140),(864,436900846606229533),(865,216055242866692),(866,106113677393944),(867,218254266122244),(868,9335174023512558469308),(869,213858904293420),(870,222652312633348),(871,344403808938026606371687908099711537053751),(872,224851335888900),(873,3984965149814021595204),(874,1139542110183596189),(876,1819489987813892140),(877,69827377356839),(878,1278037),(879,563000536124137532),(880,3099179118368118587396),(881,3318037),(882,3350805),(883,5132016670643400918046135097196560),(884,69218862422772157221511304),(885,139104663568468),(886,3219739),(889,3318043),(892,3318049),(893,14315123785353289572356),(894,3219749),(895,3252517),(898,2576123540511853008334048735969320),(899,1787976884513071108),(900,216057927548972),(901,213861052039244),(902,217707194990636),(903,216060075294796),(904,222105241501740),(905,224854020571180),(906,12953395254),(909,2662705),(910,3350833),(911,1026906485068472348),(912,4685909895568966672416),(913,3187007),(915,7969961829224622252167),(917,3350847),(918,1148557007093473463),(920,3252549),(921,3318085),(924,3318087),(925,76473561146694287354339529),(926,222657145061452),(927,217709342736460),(928,292766964148019217),(929,9371648620262064889941),(930,168797335863507467671981649814386905514012),(931,125907840344228),(932,38084889965535508786937929),(933,3318097),(934,1139536614907035805),(935,3318109),(936,887268507200036905),(937,232759024178739418058719412240),(938,468429891147628585),(939,307037240588872628475169177628),(940,140202833862860),(942,9187586568371679437001),(943,192965498683396),(944,959377234770149510),(945,1013415480079679516),(952,1148557007831867598),(954,138548934615101),(955,8449581680390435315848),(956,1031448024021803144),(957,1031448023216103557),(958,1148557007966085293),(966,572010484829118496),(1010,8265145769249046364316),(1025,136899465838632),(1047,2048684319705342670231765751488518),(1055,51682885648457),(1056,53332153090127),(1057,69827377741886),(1058,423386199231766535),(1059,68725181653069),(1060,572010484829003831),(1061,110511187443849),(1062,468412847844802582),(1063,51682885574678),(1064,140203706269907),(1065,76472417223322355184181335),(1066,139102919524565),(1067,8117549265122436989068),(1068,51682885394454),(1069,4161200150),(1070,1148557009912430812),(1071,468429893093941280),(1072,9408852906269715611798),(1073,9002984002601856082053),(1074,1067469668241670228),(1075,1139546511787262172),(1076,60480119676998),(1077,977347095474798616),(1078,628950012964631941544755658780),(1079,977347096280104984),(1080,1148557009576755388),(1082,192970331111500),(1083,118478567699903039603539974),(1084,1013431976714764489),(1085,1121531562716569813),(1086,3837377677628765970468),(1087,8006751703236677795904),(1088,77078356097894921062064160),(1089,17281992426353354334483322461829537862),(1091,35737349390365),(1092,73752777004220180550230217),(1093,1148557009576886460),(1094,8449622213886123122823),(1095,4706034071859284243751928628248601),(1096,9408852905719019782279),(1097,1026943868463816800),(1098,2875675),(1099,106113677860892),(1100,88521223381056),(1101,4026982436),(1102,3172948079714691497988),(1103,1139529467276009619),(1104,12953264168),(1105,10268180520),(1106,990910679573176521),(1107,1013430875927609497),(1108,1139540462392582301),(1109,96113661366432239106506788),(1110,139103590645948),(1111,3320765255823988736044),(1112,140203773083820),(1113,391853303446970393),(1114,1139529467276443805),(1115,121510330744989),(1116,1121496922730266648),(1117,574473094970082794893887996036),(1118,139102986543292),(1119,139101979771037),(1120,972894631259349149),(1121,140200551833772),(1122,7895931627206777421888),(1123,88520954478620),(1124,139102985756733),(1125,8302007697010741919880),(1126,69825498669118),(1127,1139534415481462938),(1128,9335065933273479381197),(1129,76473265998777012165517481),(1130,1148557008301629628),(1131,139654017376430),(1132,1071984268623323333),(1133,9002993011450579665102),(1134,8302007725051375820960),(1135,118207768879236),(1136,68727664771101),(1137,68727664812061),(1138,9003042551046480740485),(1139,69827377725500),(1140,1121512861085384728),(1141,571992890495352870),(1142,69827377725505),(1143,8560320698775009566884),(1144,8560262140434176311432),(1145,8560262144832491298952),(1146,1148557008570065053),(1147,4685909891719199383577),(1148,4685909891719199383593),(1149,1148557009711120606),(1150,26297199087456973920190468),(1151,468429889805295654),(1152,30226466255621554296102916),(1153,554002134774620196),(1154,572010484829143110),(1156,4161200166),(1157,139100905914525),(1158,139103053660317),(1159,6778552361),(1160,16980279383),(1161,137997232881726),(1162,468429893160960051),(1163,69823350890534),(1164,139104127500494),(1165,119860794851529),(1166,9298230997419579539660),(1167,77078356066362584026652832),(1168,1148553159809417388),(1169,68723839205408),(1170,423386198628032537),(1171,4685909891719534927897),(1172,130857454665777),(1173,83015275585544),(1174,454903697290608648),(1177,69827377856604),(1178,2140029502323630850052),(1179,1245269),(1180,9335011860384760733783),(1181,8412616117598292582454),(1182,563017029805252677),(1183,495453137776599078),(1184,563007134804615245),(1185,3837251568591855493145),(1186,68725651431484),(1187,563000536661000252),(1188,105565935550637),(1189,1139538264443338916),(1190,71333560125763489279221905),(1191,7674552683927042113669),(1192,1139547611433074904),(1193,864776896871931929),(1194,69825297104947),(1195,391858252256043033),(1196,105015844151468),(1197,122602056810528),(1198,4685896380920854224951),(1199,247715573369208839),(1200,1148557009711120574),(1201,6715317457704702353462),(1202,16711688246),(1203,9371900798749305659430),(1204,3691298838),(1205,77078356012306738543599703),(1206,1098997070630109277),(1207,76472417272879544412151895),(1208,328785314934104086),(1209,62870636653085369849487502),(1210,68725651243059),(1211,454903697290608665),(1212,9371909852130196578344),(1213,75566940623001156706558099),(1214,572010485164728352),(1215,4575283472122610548780),(1216,55531176271910),(1217,7674606730971398152334),(1218,9335151498367663227037),(1219,999917329071923353),(1220,1135012671898615963),(1221,292766963879641105),(1222,864776898751234109),(1223,67626274054214),(1224,1013431975908450337),(1225,140202699579488),(1226,66498890031568349148184617),(1227,1098997070764351684),(1228,292766964349378585),(1230,130857454641328),(1231,495453139454443542),(1232,8302003217603390636168),(1233,106115691372716),(1234,9076811514592278274246),(1235,972895730301067411),(1236,9408965501208202059959),(1237,4685972943763988234284),(1239,8560302678878136598664),(1240,557135889237393394508434677842),(1241,9335065929974206242976),(1242,1139548161053663293),(1243,1121524412534521910),(1244,1013431976446255264),(1245,1013428677844263072),(1246,8302021240249377882269),(1247,57180443566087),(1248,9076811516241478590614),(1249,1278104),(1250,139105000005820),(1251,47834259333142),(1252,1071982620496699568),(1253,3837359656632179826705),(1254,60480119676966),(1255,66527232049190),(1256,8302007721203017785480),(1257,9335151503315666903250),(1258,139101174472878),(1259,69827377872958),(1260,9261364533069014925476),(1261,2109620692289712716710386317246500),(1262,77078356160941473930887350),(1263,14647106647829904506884),(1264,232759931426677612220204130308),(1265,9371972920119111884869),(1266,125357748330601),(1267,1013431976714764495),(1268,1148541614803321039),(1269,1139540462392541341),(1270,9335065928318159986729),(1271,4612172464368527310884),(1272,2140020493476518051844),(1273,1148557009710989502),(1274,1787959290313760772),(1275,9261373529272213880982),(1276,1139548158973821085),(1277,4685972947612547407904),(1279,15089819488501457166344),(1280,1013420430231675033),(1281,106113677393948),(1282,53332421550148),(1284,572010485097603104),(1285,1148557008100319422),(1286,495453138313469993),(1287,468428242014363689),(1288,9408812373322977894601),(1289,1139532216055480524),(1291,109962438058089),(1292,69822679752751),(1293,3837377677628564643848),(1294,391843407506776071),(1295,106113677893648),(1296,14646962519995230396420),(1297,175375997321260),(1298,4648867771589467684908),(1299,4648867771589669011500),(1300,1103499020117516429),(1301,68725651243067),(1302,30225359324858747822686214),(1303,9408965508355497582782),(1304,69827176046639),(1305,69825296998447),(1307,3542180230654153293840),(1308,3320778767723590647824),(1310,4575283472122610548785),(1311,2361444477154332344336),(1312,59380608049220),(1314,981902929958609095),(1315,3099395317541934088198),(1316,9076798001594171465878),(1317,1139547609218162856),(1319,4685941416916590977065),(1320,222852783928976735628062687248),(1321,247725470584791078),(1322,9408307899786571735065),(1323,68725651152941),(1324,9335178535351072776233),(1325,68725651284027),(1326,3837359656632179695633),(1327,57181181501447),(1328,57181383041071),(1329,59380406231076),(1330,468428243692281929),(1331,5152358504695403008716067936895001),(1332,1480737233094692327419541605974025),(1333,105007051849766),(1335,468429892825489444),(1336,787368252881775604444546121774),(1337,69825297129531),(1338,468429892288659533),(1339,66527231664135),(1340,1098999269787607236),(1341,57181383196708),(1342,14610114074992051601452),(1343,572024227247915055),(1344,3837283095438648746009),(1345,572024229395554336),(1346,2535558722512147150374194114510852),(1347,572025876515348512),(1348,30239925542934),(1349,57177356419077),(1350,544965794703155208),(1351,12953534641),(1352,105559626096665),(1353,4990022472863264925714901640593543),(1354,69826370846779),(1356,1148557009711014095),(1357,102266461061265),(1359,4021840617514677665836),(1360,4021840617514677665853),(1361,125352446599209),(1362,32946549363266367393218604),(1363,1819489987478298665),(1364,9076798001594171441302),(1365,3173159765939943784452),(1366,314465183056012789434441646124),(1367,50583642480708),(1368,19647184611749197334495236),(1369,1148553159809441964),(1370,116004651442244),(1371,14631444681),(1372,73752887684684622807498884),(1373,1139536612759666865),(1374,572025878461554743),(1375,887266306096152584),(1376,1824027674583752780),(1377,14942434723934132338750),(1378,1783495277937418316),(1379,27203708975711765798461486),(1380,436900846203641888),(1381,436895898267099168),(1382,42373706452564828908009710374586081305),(1383,136903963369685),(1384,563003284902903825),(1385,563003286043754525),(1386,9076798001593969074199),(1387,9297978721614351212598),(1388,8560262142083443769477),(1389,574473094970082798742581878982),(1390,8191327264457543311495),(1391,69827377872990),(1392,8117490733720645378193),(1393,1148555360443285679),(1394,140204712829133),(1395,1148554810553598168),(1396,3837359659931050475552),(1397,631425892895628778639318245401),(1398,468429892959723593),(1399,468428243826499616),(1400,32946918275626545650696196),(1401,4021840609817693560893),(1402,35737819299887),(1403,30239925387271),(1404,143617669132005410184198504452),(1405,57181181976655),(1408,1148538315999994054),(1409,5172623582532897679568862473322534),(1410,68727664902209),(1411,131405062922374),(1412,123709890928846),(1413,119859250946199),(1414,4021840609816753848364),(1415,436900845800595473),(1416,571992890830938144),(1417,8302034751047723458720),(1418,117661100007558),(1419,122609909424262),(1420,1121515068766961860),(1422,454911396019626025),(1423,140204712960220),(1424,139105000005852),(1425,139103590645979),(1426,123709689569486),(1427,1044961021591658672),(1428,74357129233564152391721113),(1429,139102986404013),(1430,609131789255712102807176921222),(1431,66527232032809),(1433,9076770979996407218326),(1434,1148557009710751933),(1435,4575283472122610548773),(1436,1842020078028251140),(1437,499957289307529298),(1438,8449622216635707965641),(1439,76472860084838447811903542),(1440,1062977070509400240),(1441,563003285842878496),(1442,563000535318634528),(1443,8302034753247149416649),(1444,1013430876867518665),(1445,1121520017173192864),(1446,1148541614467653792),(1447,9335083946572275892393),(1448,8302034753247350628505),(1449,9187491979583754051737),(1450,1013431976714756297),(1451,990910679573143685),(1452,1013431976714305681),(1453,1139534415280120001),(1454,140202833731774),(1455,8560320690527531237508),(1456,1139540462862344349),(1457,1031443076219551945),(1458,626467785877943291241995747504),(1459,8707908163812835532964),(1460,1139534415280120018),(1461,544758906216522944908151144581),(1462,9076770979996205965462),(1463,1121518367436087446),(1464,1148554810553467081),(1465,5152341173534926822957440892027030),(1466,1139547610023633106),(1467,1098997070630109389),(1468,9408960992110882447510),(1469,140202632405182),(1470,436884902143926289),(1471,131398619643974),(1472,67076786634807),(1473,1121531563521908952),(1474,9076798002144061571207),(1475,1121518367436087431),(1476,1139547610493419735),(1477,1121530463204942039),(1478,1013430876934611104),(1479,9372008953319546814638),(1480,4686035998007800373303),(1481,1139528917520589001),(1482,1139528917520195737),(1483,9335065928322454978661),(1484,1130525566757953671),(1485,1031443076219478163),(1486,1062977069368484009),(1487,1031445275444158665),(1488,9408852908468806017232),(1489,1098999269854716051),(1490,1071986467646464175),(1491,8302007728900203028615),(1492,972865490711134217),(1493,571992890830938160),(1494,122601385541654),(1495,66527702065193),(1496,571992890495352854),(1497,9076798003793396162695),(1498,62871706577752443885592712),(1499,7563957791726800871560),(1500,9408884432565880561840),(1501,70126147119328882568274118),(1502,1031442526463713481),(1503,1062977070777794597),(1504,2048728887662524720214251361591302),(1505,1117020815994978345),(1506,436884902144081949),(1507,534855084371945943980223701127),(1508,609133602681357536394523246726),(1509,1031445275242733721),(1510,4612109407376003186714),(1511,9076798003793396162710),(1512,1139536614303375561),(1513,125907236135081),(1514,7932955736241568268438),(1515,110621361619237880587731014),(1517,1148557009039925461),(1518,1144037465621381325),(1519,68723839320096),(1520,4706083596715148973401333604860080),(1522,19647073935790005314174980),(1523,1013398437112578076),(1524,71335183619408503756103876),(1525,69823350890518),(1526,38386715538020300621275180),(1527,1026899887998705680),(1528,88859885105833825941127174),(1529,79171347292193),(1530,83569393803297),(1531,27448221702),(1532,563003285440069692),(1533,123709689569481),(1534,9335178535359059845294),(1535,69827377766429),(1536,68727664771117),(1537,68725651161133),(1538,391858251249369095),(1539,14905541203348301398060),(1541,1148557009576632508),(1542,125908511531209),(1543,4021858626415561875526),(1544,27204004159657838140555282),(1547,9261373532570748764310),(1548,572025879535558743),(1549,9408965512753544028359),(1550,1071980419862626473),(1551,423386198426525721),(1552,1031445275242807497),(1553,1013427027637182621),(1554,7121298999746992775313),(1555,1121531562515243209),(1556,628942456108208581697310826583),(1557,1130537661654278340),(1558,1121531563521777865),(1559,445895399463862294),(1560,1139534415078588569),(1561,1013430876934627488),(1562,468428242013986823),(1564,4685909894469454929945),(1565,1013430876733251744),(1567,864796144500572316),(1568,1139538264174731440),(1569,1013431976445812881),(1570,139103322169557),(1571,139101979811997),(1572,544758907139085352216846139549),(1573,8449622214436684710045),(1574,631425893781072486485224857687),(1575,1031441426146336915),(1576,66527836282918),(1577,66527702065188),(1578,15101280465),(1579,1837521980522930254),(1580,76469022657601430123782185),(1581,218258762514438),(1582,12282175528),(1583,6778445865),(1584,6715317457702084681753),(1585,3837364160231941636103),(1586,468396903651024903),(1587,65289669037080275546398856),(1588,32988704645161),(1589,139103053717710),(1590,9408965512753007091846),(1591,47833654960147),(1592,57178296033327),(1593,495453140192780361),(1595,9371846778645937578022),(1596,139103322218702),(1597,1013431976714739913),(1598,88520953921552),(1599,10846928735012546469897),(1600,423386199231766547),(1601,3320805788221507256324),(1602,1139534415078629529),(1603,140202632208556),(1604,563017029335531597),(1605,423386197419933721),(1607,139652338819167),(1609,85771571437601),(1610,9408852905719624155286),(1611,1013431975707672733),(1612,8191327264454791602311),(1613,69826371084375),(1614,123709689569425),(1615,124809335447748),(1616,53332622811168),(1617,240187571441019956135555612716),(1618,1121515609998917656),(1619,37782363340203724858834988),(1621,1026920778719633462),(1622,1062973220607885481),(1623,1144037465621504206),(1624,468428242215575559),(1625,68726725247027),(1627,17531416839961858464342022),(1629,563003286044024861),(1631,8523276335),(1632,999917878961954963),(1633,116558702215193),(1634,14228357145),(1635,8302025743298779947161),(1636,29017651170518961356374044),(1637,311980235037594166445973274646),(1638,105565801275548),(1639,55529699688493),(1641,9408965508355497320620),(1642,2555799030972009993921715719315478),(1643,990909029500002437),(1644,47832917008409),(1645,468429889805295624),(1646,4161200169),(1648,549493036447842323),(1649,51682885427219),(1651,100065759371318),(1652,8302034749398522790045),(1653,1062977069167222960),(1654,391851654649405465),(1655,8301994210404135673992),(1656,224854490456110),(1658,55529028583465),(1659,229707773003489284),(1660,436884902143983641),(1661,74357129233564152391909576),(1662,55531042054185),(1663,68726725238869),(1664,3837251556495415607321),(1665,572004985794387993),(1666,12282306624),(1667,69827377856572),(1668,314474553005963631645853958188),(1669,495453139924344905),(1670,572010485164728400),(1671,50583374045252),(1672,51682885574707),(1673,55529364144169),(1674,113263121064079),(1675,85768417058849),(1676,2140070038020691427353),(1677,3320765255821773815812),(1678,8389091364),(1679,69827176439887),(1680,14942407690786529492996),(1681,69825095983177),(1683,3837359658831538552840),(1684,31435797993689342836023328),(1685,69826370871355),(1686,1842033274382549031),(1687,143617668984422448746939432964),(1688,68726725271643),(1689,8389492795),(1690,563003284097843225),(1693,1819524072808636460),(1694,8560226109437797523465),(1695,68726725247041),(1696,990910679572619397),(1697,1139540463197888669),(1698,1013420430365892761),(1699,292756517915172881),(1700,67627347935270),(1701,15052980065543490486348),(1703,57181181829167),(1704,222105711386670),(1705,15089828510543649062916),(1706,123155503644757),(1707,441403896880578610),(1708,136900539498520),(1709,572025878461669447),(1711,68725584339004),(1712,8254881828),(1713,1013431426824650909),(1714,123709890871453),(1715,3837314625581896466439),(1716,14462814842529937571886),(1717,68726725025851),(1718,68725651243044),(1720,5756068766866458976280),(1721,3689691127350883926025),(1722,436899746759057433),(1723,1139536614907257008),(1724,1148541615004565708),(1725,59927410655277),(1726,57177826205701),(1727,1013431976714690720),(1728,4612176966318283071548),(1729,2515276312909971341079932716826660),(1730,17531453733450005816164356),(1731,4021858607171692167176),(1732,8449622206189340754073),(1733,38385793133245025526792196),(1734,10470228053),(1735,125354526933077),(1736,5172640921552424890714416912859160),(1737,69825297096763),(1738,1139544860908855470),(1740,66498151963673406984716312),(1741,1783494178157273166),(1742,125354795368533),(1743,1139536613296603300),(1744,3837341644433029382212),(1745,9335169519364047806632),(1746,122608030015634),(1747,243207575561093124),(1748,119990352163729177172918276),(1749,31435023117832311015792677),(1750,1144051205892194328),(1751,139648446742613),(1752,572010484829143113),(1753,16712130686),(1754,3837359658831538847752),(1755,3837251556495415623687),(1757,16710631448),(1758,1121501870599700534),(1759,1121501864626929688),(1760,69823350890537),(1761,9408979022452780179613),(1762,1139544860908699805),(1763,1148557009710866622),(1764,1139547061609234532),(1765,1148557005885464733),(1766,16711688232),(1767,423386199232012295),(1768,1139536613296578748),(1770,125355600846953),(1771,626467784697230040342517579800),(1772,66526292648009),(1773,1139521219596877924),(1774,100061396803607),(1775,12952453160),(1776,9039904516195933970589),(1777,1044948926493753519),(1778,70125372315538792245166215),(1779,77078356160943122526535734),(1780,15905628201),(1781,1121488676460167208),(1782,1130507972356915350),(1783,4685909879624235933725),(1784,9408979025201425121375),(1785,100066027806774),(1786,1139534415614607388),(1788,1148557009912398040),(1789,1144006672785547369),(1790,1026913082138091605),(1791,1144039658134380649),(1792,756688308402987032),(1793,572007736318550042),(1794,33538191892486),(1795,1026935627428962436),(1796,423386197420032007),(1797,1031448024491663561),(1798,1031444175731146949),(1799,436884902144081945),(1800,391853301903335431),(1801,116004785676310),(1802,14315123807345938309124),(1803,3837287601237500936200),(1804,14905541204448148529184),(1805,1148557006959206557),(1806,51683154124822),(1807,69825095983126),(1808,25389656046391433957097478),(1810,232759024621524324023441342468),(1811,69822679736361),(1812,66498963746517840032841861),(1813,1139531666299699396),(1814,1139534415078359193),(1815,1062972121566273712),(1816,55529364185129),(1818,1139531116745236676),(1819,9335115474518043795645),(1820,3691323414),(1821,54432134520902),(1822,15301271593),(1823,1139534415078768841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505891,get4 s2505891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa3a2c0cb0e89 0x42423b840b0052 0x1d5a05fc55f0ea6 0x187c21f80cb15de) (w 0x135415188528817 0x1842151c25b0ab6 0x97c40785c50bbe 0x166c1918625043e)) (q (w 0x326c21182f10be6 0x101c40a8a73119a 0x1d5c25d846d01c6 0x32840d180bf0196) (w 0x1a0c050836d0abe 0x97c312459b8ab6 0x2334211857305e2 0x32843e987cd14e6))) (q (q (w 0x163a211c55b0976 0x177c1a586e90376 0x101c2cd85cf0846 0x1d5c236836101c6) (w 0x1b43a280bf0196 0x157c65089390346 0x2841b6857f0ab6 0x1a0c20584710d06)) (q (w 0x156c2af8ca10142 0x2fe12d82a30afe 0x323a0ddc0cb09f1 0x43e05f8467021e) (w 0x153423380cb061d 0xc4c05f852b00da 0x119c647857f021e 0x1724477406d817e)))) (q (q (q (w 0x43e6828938817f 0x214c2bf806d0292 0x36642138a1280db 0x177c1a58b9d11a6) (w 0x25bc2cc87991bae 0x16cc2d585ad0d06 0xeca12dc93900da 0xd2c20d84271c6a)) (q (w 0x21fc40087f903be 0x24e4050825b0f2e 0x77e03685b30b5a 0x13e430a85f31935) (w 0x156c65080cb080e 0x1f4c29587210abe 0x24e405086830482 0x25ac0ef806d0b56))) (q (q (w 0x16b43e641df8f86 0x1b42d5888104b7 0xf242c542a383be 0x2124655440b879a) (w 0x1b3c3f544239bfe 0x156c20384d50452 0x2f4225dc9390abe 0x12ec29588150946)) (q (w 0x1b42d981df0846 0x1e5442487a68977 0xa8c0ef84bb0aff 0x166e3198dc68977) (w 0x299c1a58c9f0b15 0x193c47b80cb102a 0x1b3e03685ab0a9a 0x10fc64d85971209))))) (q (q (q (q (w 0x30e465080cb09f2 0x1b3c3fb852b0f1a 0x28434184230bbe 0x1b42d984bb03be) (w 0x16b440041df8546 0x14ac07280ea8547 0x25ac1438dff0b32 0x3ae03689390546)) (q (w 0xa8e03685b30f89 0x8a41be8e351235 0x324a211c34b0946 0x1e5c5ce88a90866) (w 0xd2c2c5863f0846 0x1b42d5864f0546 0x108e49c80eb0bbe 0x12ee3fc88a90f61))) (q (q (w 0x2e7445484330f01 0x51c2d984bb0f86 0x3ac2ef8423027a 0x77c03685ab1272) (w 0x1e544548c6081d7 0x1fa465582870bbe 0x77c036893901d6 0xe8401d8b1481d7)) (q (w 0x128c03c84331306 0x16ac4f2859917de 0x2c7c424886c8077 0xa1e49c86e70a32) (w 0xa1c3c788f50afd 0x52c01d81430b66 0x1b40ef81370292 0xee07584671272)))) (q (q (q (w 0xec0a483830f29 0xee0ef80eb1272 0xfcc1d9873b06f9 0x1e41148e35073e) (w 0x3ae1a5864f0946 0x77e01d82811271 0x326a114c5b30ff1 0x6ea140c43f1676)) (q (w 0x14ac390855b1942 0x43e087803a8377 0xc3a143c4470765 0xec132854d08ce) (w 0x32c351810f0626 0xc3e03681df0b32 0x37fc29582810375 0x5240508683061e))) (q (q (w 0x43c03681df0b32 0x222c3968c6a8377 0x77e2ef864f163e 0x18440ea85f31155) (w 0x87c5198d3b0e56 0xc7c1d5873d080e 0x1e342af8ca10646 0x14ac0a182bb09b6)) (q (w 0xc3e2d987988503 0x9e21bec0cb0f4d 0x6d63208633036a 0x1e3a140c28106f9) (w 0x153464f851914ce 0x3ac2c581df0502 0x16ac32782a30696 0x177c087803b00da)))))) (q (q (q (q (q (w 0x200201dc9390376 0x1b664287d713da 0x1b43c989ed0f41 0x3ae64287c280db) (w 0x2163318da30109 0x31ec2918e131c7d 0x27b43e6410f8a16 0x43a0efc7bf0377)) (q (w 0x3834231410f81ca 0xd9c4a142819c6e 0xdf601d87ca8547 0x1b41cfc5df08c9) (w 0x108e2858101093e 0x2c8431d86790501 0x1b43cb85df115a 0xa02036c50b0c9e))) (q (q (w 0x18ec45685df0c9e 0xa062858b210cf2 0xd9c02c8abf1c55 0x2c8431d82810ff2) (w 0x108c03687bf010a 0x1b650b837d0a16 0x30c2140c9ed0f11 0xa041158323055a)) (q (w 0x38b40af81370f7e 0xa06285849f073e 0x77e50b81df06f9 0x118c19782a30f89) (w 0x2c8431d87bf0f22 0x142c327828103be 0x1b60368a1706fa 0x177c1a585c317d1)))) (q (q (q (w 0x1b424d8431010a 0x1cd2036c46706fa 0x3ac3c840859672 0x2dc52040eb86fa) (w 0x2de2858bdb0baa 0xb9c05b86090461 0x1c54285864f19b2 0x1e0c09c8a02816f)) (q (w 0x100404c856b0f8a 0x61c2ff841f043a 0x9bc1738d9502ea 0x193c12580e519b2) (w 0x904285803b0cc6 0x29543f940998e2a 0x203c41c836704f6 0x27940368099016e))) (q (q (w 0x152a04cc37d01d6 0x19840e7827b03f2 0x198c32784671b2a 0xffc036850b0aea) (w 0x90404c8c7b183a 0x1f0c1be850b00da 0x1c0c12786c28133 0x353c35381990c4a)) (q (w 0x3ae17f89c6816f 0x1c34366870715ed 0xc7c09cc2e90db2 0x231c15d80d3018a) (w 0x4dc1258ccf15ea 0xdf404c803b1c5a 0x1b201dc7910f9a 0xee01d87910706))))) (q (q (q (q (w 0x1aac1b7861d105d 0xbc417589cd10d2 0x11c453b8bc082eb 0x2da0efc5a108ee) (w 0x21a4234836f019a 0x2de2b986a9139a 0x333c53b80df1269 0x29cc4aa844f0bee)) (q (w 0x4ec04b41f98d62 0x7e606681f8812f 0x2be210ecaeb1029 0x333c10e8c6f019a) (w 0x43c18982170496 0xec04c806d06fa 0x2642b98d4f05d2 0x87610b8b3e821f))) (q (q (w 0xc4c10b810f167d 0x43e036809906fa 0x8740878cd90075 0x1b404c837d0626) (w 0xecc566821c821f 0x20e457288710efa 0xc4c3278217021e 0x26401d837d0a16)) (q (w 0x333c6c5410f80da 0x85e23988590882 0x160c62983bf04bd 0x34ec6a881730206) (w 0x37c23686cd0c4a 0x77c2d3836f042e 0x15cc68181750d4a 0x2dc06682f105d6)))) (q (q (q (w 0x12c43c140b79a06 0x9844ed41758f52 0xc8418f8a61055e 0x5140ba41df8ae6) (w 0x148c298852f03be 0x2dc04b850b03f2 0xdf408781a30d06 0x1f34036803b0132)) (q (w 0xdbc23b403b84b6 0x1104640409781c6 0x142c0518b208133 0x2de30c8c728147) (w 0xec03680a306f9 0x267c35484768077 0xc72036c0e519da 0x2d437040a385e2))) (q (q (w 0x5d62528df8821f 0x20440efc28b0ff1 0x20d458e87e283f3 0x200210ec03b042f) (w 0x8741458803163a 0x1fa20fcc03b03f2 0x1f3a10ec2850516 0x7e410e82318076)) (q (w 0x1eac0a1855a83f3 0x204210ec7df12f2 0x20e210bc03b042e 0x97e58e882d11f2) (w 0x1f6210ec467043a 0x874140c80f14b2 0x18d433288b509aa 0x12940ba82e50c62))))))) (q (q (q (q (q (q (w 0x8760fc864f042e 0xc8c17582f113b5 0x50c1ee831f087e 0xc443d683b31b62) (w 0x175434a85190a2a 0x160c5318855065e 0x1fdc2db857302de 0x1fc43ea87eb0fe6)) (q (w 0x8c4252828502ea 0x5d60fc8313043a 0xa2c4008b1d0ff1 0x2c7441641f99bd6) (w 0x5d40fc85d2843b 0xa1452587e883f3 0x7e60ba85d303f2 0x872172cc4d0fbd))) (q (q (w 0x19dc14082e5189a 0xc4c0ba85d30c9e 0x25743f3421d83f2 0x97c23387df12f2) (w 0x244a12fc21d03f2 0x205414082ef0a56 0x87412f8281901a 0x28f210ec1f90c9e)) (q (w 0x36c41ee8323087e 0x1eb41d9825f8286 0x1a5428c85150622 0x298c19783330baa) (w 0x5bc62687f7121e 0x26dc3f887d50fd6 0xa1442a8683043a 0xc4c0ba85d3094a)))) (q (q (q (w 0x292c3e1417583f2 0x37c42ad41f98462 0x2fd41d8887109aa 0xc4c32782d3041e) (w 0x22cc406421d95ca 0x85c10e87df0f3e 0x249210bc1f902ea 0x876233879312f2)) (q (w 0x63c47c8c771851 0x1e7a10ec21d04ca 0xa0410e87df1166 0x5d40fc864f042e) (w 0x87626a895a842f 0x2fd42fd887111f6 0x8c432a82d3041e 0x5d40fc83130c9e))) (q (q (w 0x1034382420f8f96 0x1f9c2d781490abe 0x119c3f0879312f2 0xecc15d825e8463) (w 0x146428185150f1e 0x175419783330d2a 0x15cc0b78a630b06 0x16dc34187a10f4e)) (q (w 0x1f4c47e890484bf 0xd9c2af8409081a 0x64406680c10292 0x1f342338c8f1302) (w 0x83c3e5823104be 0x1f1410b817503f2 0x1f842d78b9682eb 0x7e42db81ba83f3))))) (q (q (q (q (w 0x16c45cb41bb82ea 0x5d40dd880f0fb2 0x1640a4810882eb 0x19cc17986ae8377) (w 0x14fc247847a83f3 0x85e271868e841f 0x11ea118c5b50b45 0x1a7212fc445090e)) (q (w 0x18b423d42818652 0xb9656c800a85a7 0xeb4213860303e1 0x62469741f18396) (w 0x366c26f86e085ff 0x38ea188c6c70e7e 0x157a1b7cafb07c2 0xbfc510437d8296))) (q (q (w 0xe0e12580c1019a 0x4721cfc1931399 0x108e05d82a5025a 0x2902227c4ff10f1) (w 0x2094234c3370b5e 0x2c843058b891016 0x13fc32386970baa 0x215440b446d8cf2)) (q (w 0x10c4236860b1712 0x19e427f86470d2e 0x11f4004837a88db 0x108e1528423023a) (w 0x33ea25dcb8506f5 0x108c26fc69b0c4e 0x55c211c44b119e 0x13fc33c83b10ad2)))) (q (q (q (w 0x15ae05087c9089e 0x137a2bfc0d10f39 0xec422588cf025a 0x4b627f86790ad2) (w 0x59409680a10afd 0x10d42b5844f0ad2 0x1e7226fc4ff0aca 0x113c05083b10846)) (q (w 0x15a426f815d0cf2 0x108a2b5c56b09fe 0x15a40ae86790762 0x16e450d458389fe) (w 0x1e1c412880b00aa 0x10d426f856b0b06 0x159420386791642 0x137e22780a109fe))) (q (q (w 0x15a421a858302c9 0x4b609684ff0aca 0x1594096846d104d 0x10c426f80a109fe) (w 0x1f72096c4ff0aca 0x191c14686971bd2 0x10d65908827104a 0x10d2085c10b179d)) (q (w 0x4b40ab844f0846 0x19e41d880a109be 0x1f1a096c4ff0ad2 0xe3a096c12d10aa) (w 0x1f1a211c10915aa 0x4fc6a344358076 0x11b60a28782889f 0x10413c44df8f86)))))) (q (q (q (q (q (w 0x2c07e8a928ad7 0x19341ac81830042 0xa9415480930d36 0xebc08e81cd054e) (w 0x24e225865f0cf2 0x121208ec2d71655 0x2405d82a586f6 0x9ec03fc07f0126)) (q (w 0x13fc1d8816302ba 0x124c225865f119e 0x14e4096848f090e 0x197c1d8807e8127) (w 0x124c4678b590896 0x13fc096848f090e 0xcb203fc27b0a72 0x46c54785e71346))) (q (q (w 0x233c03f82d91a86 0x89c375407f8126 0x28421a4093904e 0x89e29d84f68237) (w 0x1f3a03fc07f0f91 0x1fc08d82a984fe 0x1f1c01d82a880ff 0xb5e1b9847a8553)) (q (w 0x1ed21acc48716b5 0x1e7432780cb03ea 0x14f46bf41f586b2 0x4d41ec83b306b3) (w 0x1ecc16c8d4302ba 0x7ec0d945838196 0x165e0b78059125a 0x1e6c2c180cb1be9)))) (q (q (q (w 0x1fc15481f5102e 0xaa662287c883eb 0x184a2c1c3371481 0x2843e445d387f6) (w 0xb5a320c1f50c13 0xb9216bc53d091e 0x10641b98add1982 0x7d2172c53d091e)) (q (w 0x106628981f59b1a 0x1fc1ac88bf0765 0x10640fa82d902ba 0x14f4589407f8c82) (w 0x26cc1d981f5891e 0x1fe13e807e86b3 0x31e220cc65b11f5 0x190624981611376))) (q (q (w 0x14e46198b25198d 0x30cc59246618ad2 0x58432086608ccb 0x189c43346418926) (w 0x1a562158cc68cc3 0xb4a352c5390259 0x196c10742d38c4e 0xe842e1835e841f)) (q (w 0x1b3e31889f68d4f 0x289a373c00501fd 0x1522165c2c30596 0x133e23e8481099e) (w 0x1c32382c00d0211 0x27ca390cb4514b6 0x31a2395c65b0a7e 0x694712472d858e))))) (q (q (q (q (w 0x1cee26c83aa834b 0x42401380290b4d 0x3ec05e402794ee 0x1fb23a2c44d04ae) (w 0x262a3a9c7ef0142 0xec40c4757828a 0xaf4131477d8142 0x14fc428820e8f0f)) (q (w 0x1eae532883e8f1b 0x11c23eac4930ad9 0x36823ebc43f096e 0xf0c66447d9877a) (w 0x1f8643a85328fbf 0xe2a3f1c53f0831 0x27123f3cafb06ca 0x35c07648038cee))) (q (q (w 0x22ba408c24b018e 0x31c62d482f87ca 0x65c1b585a890a7 0x219e1f9837a90b3) (w 0x2a523eac53f0fa9 0x143422e486d85e6 0x21d629f89c090e7 0x21e629c84fd0ad1)) (q (w 0x1b3421f852f1089 0x34406580c109e6 0x2c623a7c74f019a 0x34c423848458916) (w 0x127c439487f887e 0x221629e8b8490e7 0x11d2445c5391709 0x239400544758c36)))) (q (q (q (w 0x123423f8b8501e6 0x18ae31f862b0c66 0x344a361c0c10d85 0x52c4c548a992ea) (w 0x234e43e84569157 0x239620684e70ac1 0x30b247ac5c110f5 0xd2c5af48f78c96)) (q (w 0x2adc1d148fd96c6 0x244e2948476920f 0x422422c4451089 0x108a492c04b0056) (w 0x120c1d9492d80b2 0x24c62848b8c925f 0x26ec49888790765 0x7940ed832290f3))) (q (q (w 0x250e025895e9273 0x156a4aac2e710b5 0xad417f495b9a96 0x1cb406080cd12bf) (w 0x25ae125826f1136 0x10524b7c24b0f0d 0x10562b0855b07c2 0x4be09789890269)) (q (w 0xd0a4bacccb04d9 0x14e45e74979876e 0x2626282845e9307 0x125624a85cb1711) (w 0x2c424c5c6471b91 0x211c2b0499b8586 0x17a467549ad89c6 0xeb41d8851e936f)))))))) (q (q (q (q (q (q (q (w 0x171e2e38bba9383 0x253a10dc21b0139 0x1076037841d18ce 0x26124e6c21903a1) (w 0x15a24c2c48b088a 0x21a20a7cc97029e 0x7cc4e649ed86c2 0x7ce15086170c2a)) (q (w 0x2e0a4e6cd630add 0x109c59349f78c92 0x197c181825493fb 0x8dc4ea8aba84ab) (w 0x96612c80bc940f 0x284e5808bb306f5 0x1b1a10dc4030435 0xd72028c0510096))) (q (q (w 0x123423d435d8ca2 0x5f405f4403888a 0x285632f8b28817f 0x1a8250bc65d1565) (w 0x1a861fb83f310a2 0xd7622e835d08bd 0x2f7250dca5f15ed 0x2341ed4a21875a)) (q (w 0x914612408d8692 0x17ec2a28418946b 0x1aac1f3838a8833 0xc8a1f3c52d0812) (w 0x10242ab4a3b8292 0x196c5594a3d8a5a 0x290e0a48b109483 0xdd603383750dd1)))) (q (q (q (w 0x1ab2374c5090765 0xb0417b4a4b9a9e 0x2b7c1048d93115e 0x1cf4394866b0d5e) (w 0x29360eb83208583 0x23ea42bc00710ad 0x19dc35b8bfd0432 0x23ee0ad85668433)) (q (w 0x334a52ac64f0431 0x9c49a48b19162 0xd6a49ac57314c2 0x1b0a1e9c01d07a6) (w 0xf7c1b746c3819a 0xa840f4895886df 0x1e7406587b48543 0x13ec1d384f492b3))) (q (q (w 0x1642df838c89eb 0x1e6c050879c89f7 0x29863b5820694b3 0x209e40e80a1104d) (w 0x118200dc01b07b5 0xcdc3694a67888e 0x10f426e8bcc8da7 0x1a4c0fe8aa494db)) (q (w 0x2d1452d8323063e 0x2a4e081831e94ef 0x328a43ac65b10e9 0x32842ad855f09b2) (w 0x18645bf86bc952b 0xcd40f146bd8cd2 0x1c443ec86cd1266 0x181a0f1c5f71356))))) (q (q (q (q (w 0x78c23582510b3a 0x210c1d480eb0a5e 0x78a075c9bf06ce 0x1aa4671883f087e) (w 0xd9c4df80eb05e6 0x24cc1dd8c0e81d7 0x82456f41e38fb2 0x24a235c843066b)) (q (w 0x14ec09640938c8e 0x1676325875c825b 0x2222212c5090849 0x5843ea475d8936) (w 0x89e33e82268fab 0x27f2444c44b1115 0x12842e3488b8b86 0x27f63238c2c8b8f))) (q (q (w 0x232a350c5450d41 0x16dc15148cb893e 0x7ce15081f28547 0x244a437c86f1b21) (w 0xcdc469436386c6 0x244e325898491a7 0x9a231c65108c5 0x16b449a40278b5a)) (q (w 0x2a4108809c926b 0x16cc40940a98162 0x26162d688368423 0x2efa54bc5b30fd5) (w 0x115469f8d6d0baa 0x4ba54ec2bd065e 0x2843e840918122 0x178400d8746954b)))) (q (q (q (w 0x12a446385668037 0x2bcc5574ab78a9a 0xe9c26e8d5f19fe 0x231c27787d0874f) (w 0xcbc01f811108ae 0x1e46a28a0106fe 0x284233854d0952 0x16d43df48c78876)) (q (w 0xec402d88c71577 0x13bc55b48c78f22 0x3444634ab789aa 0x2afe59d8ade918f) (w 0x27a2566cbb90f4d 0xd1c22b83b309aa 0x35146c48dfb065e 0x10ec2388abf06c2))) (q (q (w 0x24dc2548aa5118e 0x10c455b447180b6 0x231e2918937154a 0x115c1978a010f7d) (w 0x24dc21d8471118e 0x1f34238c05b0b6a 0x2aba463c05b0b5a 0x137467f83a70af6)) (q (w 0x10ec4d843a780b6 0x37f226ec7910862 0x2472238c4dd08e2 0x107c20244dd91b2) (w 0x23662d987b08af7 0x1f124d8c1131c05 0x226a463c8c71bb2 0x7861638d0703c2)))))) (q (q (q (q (q (w 0x280633684b70d1d 0x30a557c0a11035 0xa92061c9ff0096 0xa9632f800901f6) (w 0x2e124ffca530359 0x2e2a529c65b0a7e 0x14f42b34ab78b82 0x14f44f345678842)) (q (w 0xf961f28d5a95ab 0x49c56cc12911cd 0xf8c1f08ade824f 0x1ecc01d87ba87c7) (w 0x80410485a895d7 0xe3c4bc838c95e7 0x17c40e5860292f3 0x6f448e8cad07fe))) (q (q (w 0x1d742188cef0b8e 0x173443d86350c96 0x12ee25d82d28b8f 0x44257bc5bd19b5) (w 0xf3c56d4afd80de 0x14345ab4aff8732 0x16d40c7884c9623 0x111c27e8b3c909b)) (q (w 0x4e657a81389627 0x218258ace051135 0x2c6e24980f3089a 0x1dca593c52b08d5) (w 0x385c1c74b299a5a 0x1db43b7870f00a2 0xd4c22e476d8bf2 0x2cae0de8cac8edf)))) (q (q (q (w 0x1aca11fc23f1535 0x2cac4d74a9b8c52 0x2ada595c3cf07aa 0x18b425d4ab78c92) (w 0x2d7c00b88ee8977 0x17045734b318c7e 0x138c6874b3b8c92 0x29863898a60967b)) (q (w 0x1dac1d585db19fd 0x2a062df8a80967f 0x15825a2c36f0755 0x10646354a7794ee) (w 0x7fc2d44b5994aa 0xeec34545a983f6 0x1b2a5adc4e70aae 0x196c5ac4b7f85da))) (q (q (w 0x2e0e4f48d7896b3 0x23ea1e4c3c908b9 0xff468a48fb8a1a 0x27fe0c489fe87fb) (w 0x247a2a0c5411371 0x4b41d9491f9366 0x126c2b78c33079a 0x2d421e6c50b17b6)) (q (w 0x2c8a4d9c4fd0a76 0x24f24dcc3b309fe 0xec3e843bd877a 0x2c8e06e8af8927b) (w 0x221644488850765 0x19cc12882f3053d 0x2e36272881e84a3 0x2e5e08880730521))))) (q (q (q (q (w 0x3641d482ed14f9 0x5dc38086ff0dc6 0x38240d246e38022 0x1c0601d8aae834b) (w 0x243a53ec053147d 0x3443e34aaf865e 0x1f342508b629767 0x11825dcc8f70c6a)) (q (w 0x18d4250864b155e 0x1efc5d988f71772 0xa7453e4bb98512 0x38c40d781db1c4e) (w 0x5bc2d8851d19ea 0x3444104a7d831e 0x2ee65dc87c49777 0x176a5dfc67d0765))) (q (q (w 0x1dac37a814d081e 0x1e42207c7130d96 0x289a5dcc28b1772 0x33742ec8d1313fe) (w 0x92c0b785b10a3a 0x2c5c01b89ae944f 0x206246ec43111ba 0x4140d74bc181a2)) (q (w 0xbcc06e80e10b2a 0x3760c789091c72 0x7844218b5b17d9 0x31c410540e18cd6) (w 0xbd410185f70326 0x64c50c820a97b3 0x80e17a82030bee 0x19f42a1811907dd)))) (q (q (q (w 0x2d6c0668c828233 0x26423b861b087e 0x28aa105c0e508e6 0x5bc4b54473856a) (w 0x28661df8af092d7 0x300c6b686930afa 0x85c30d80d708ae 0x1172515c24b09c6)) (q (w 0x1d4626a86890ea2 0x216c13782011b09 0x347c4574af18496 0x14244524bdd8406) (w 0x2f8e1278ce0914b 0x2fa602080350735 0x1e9a5f7c53f190d 0x2ff608487a51a0e))) (q (q (w 0x1852604c3d50be1 0xb9621882e50c06 0x14f45a4825f0a41 0x235c1d683b1181f) (w 0x14f42024c138c06 0xf54309440586e6 0x260c2b786030766 0xc1c19283270906)) (q (w 0x10c4247865f04ee 0xc9e3298644864b 0x112c4c184fd04ea 0x58c04d84050766) (w 0xf540e681eb0996 0x197c002807f1812 0xb243c7409b891e 0x2ff408487a502c7))))))) (q (q (q (q (q (q (w 0x9d61648d0683d7 0x11e402f804303d5 0x17a40e8825501b6 0x14e409b815d0766) (w 0x26c5aa8b490ade 0x9f403f85d50c0a 0x9ec002819f064a 0x10c424785c30aea)) (q (w 0x180c0ae89ba8137 0xb9404d86131826 0x10c4247865f00fe 0x26f44dd89cc8137) (w 0x3543cd41eb82ba 0x36c08482558f1e 0x84021839508fa 0xf541eb81831682))) (q (q (w 0x123c4458349084a 0xb2447387a68043 0x36343d941838196 0x1fc0c1c7d10306) (w 0x158c01083b309fa 0x123c0f5827b09aa 0x20e2010c1370862 0x5456f89a113da)) (q (w 0x148c30983db0be6 0x222c6ea834916aa 0x15643d340158862 0x1ee41308c5285cb) (w 0x175417282751a0e 0x1eea00ac88b002a 0x54172c7a50196 0x845aa85390766)))) (q (q (q (w 0xcb40e5827d04f6 0x10c424781eb05c6 0x56192807f0136 0xeb41d88373181d) (w 0x1e94068881e8043 0xecc28481828137 0x15b42b7853909aa 0x8413e80150656)) (q (w 0x197c218848f03d6 0x331412a401580fe 0x89c1d984250307 0x7ac01080150a7e) (w 0x1fc247865f04fa 0x231c3e340158862 0x7ae11e89b68043 0x3443ed8baf1035))) (q (q (w 0x1444046801b0baa 0xd24218827b198a 0x1e6c238879c8037 0x1bc1bf805e811b) (w 0x17e1d680050952 0x232171c0210f91 0x6e00a805f0036 0x6c24d850916ad)) (q (w 0x89c5ae83b28037 0xb24473405f8612 0x1fc3d487d30fa2 0x2c445ab84d5011b) (w 0x15ba192c05f0936 0x205a196c56d098e 0xc94171439581a2 0x565dc80150036))))) (q (q (q (q (w 0x6e3da88c70f65 0x232192c5c31681 0x23661d84d51846 0x2342a680cb1405) (w 0x1b12046c2e300be 0x9f40b143d78a9a 0x1e920b1c66b0d1e 0x30ec26a816304fa)) (q (w 0x308c03f87d307ae 0x17e171805f011a 0x2912046c9830765 0x123c07d89a71306) (w 0x222449741638cbe 0xf5e32f848f01fa 0x58e1eb81630015 0x17a1ebc53916a9))) (q (q (w 0x184a02fc01502c6 0xf3c1e8856f0656 0x2f540ce8be90c06 0x3f444883ad0862) (w 0x58e24787270c86 0xc1c54785e9171d 0x58c0cec3031346 0xeb421880fd1122)) (q (w 0x6761d6819c82c7 0xf54322845d0ca5 0x184c34085750726 0x8540e7888b133a) (w 0xebc03f819f041a 0x21840ce8bd5134e 0x3ec218844d091e 0x197c0b1800b04ae)))) (q (q (q (w 0x126c45240fb84f6 0x17c07d82e302c7 0x563e28bb9002a 0x29e202fc48710f1) (w 0x1c9417b40fb8ca2 0x138c27587b2833b 0x83626a8c20833f 0xe5210ac9110f91)) (q (w 0x1f1a171ca591222 0xcbc4cb42f7926e 0x1f1c487864f0912 0x1e4406887bf0f9a) (w 0xc0e3e28dd104f6 0xb8c183c03b0f91 0xcae3be882285c7 0xcfa171c30305c5))) (q (q (w 0x17743b48733019a 0x298c1df862f03ba 0x15cc0b7890f18ca 0xb8e13e82e28607) (w 0x1f3219fccc30f35 0x375406887bf0606 0xc0e13e86830f22 0x60a1c9c7011049)) (q (w 0x7bc13e83b30a06 0x170c326888b1bc6 0x8dc16c87c50606 0x8de13d82e313aa) (w 0x3422171c3bf148d 0x1c240ce430389ce 0x14ac5938843033b 0xebe0668d1a872b)))))) (q (q (q (q (q (w 0xf3e07a8d511c31 0x1a921eac0d11011 0xd541d943db8922 0x5bc3a889ee880b) (w 0x10b6216856e884b 0x1fea238c2851171 0x135445444cb81a2 0x132c3cb45dd932a)) (q (w 0x18163ab87828997 0x22a2329c2830f7d 0x1a643e04701857a 0x1c9e47b880e8d33) (w 0xf3a3a8c73d079d 0x22dc22f43b98772 0x1d5e1c08bb8879f 0x186088806900c1))) (q (q (w 0x116a430c5251c39 0x21e632584450916 0x1dbe1d988b70edd 0x2042158c2e90561) (w 0x2fac48b88118056 0x2044135488b85de 0x53a135c24b04da 0x257a0a7c7af17ce)) (q (w 0xa2c3e14811858e 0x229606d8b6c9123 0x2c1245cc4471311 0x138c3e349039206) (w 0x2840ba881a925f 0x157c25b84f892bf 0x13e628c87b4896f 0x1f224c4c4290745)))) (q (q (q (w 0xf2c48d499d81ca 0x10b60ad842c9237 0x1ff23f0c3eb0fc1 0x1f0a4d0c7fb0142) (w 0x1dc4c449a39772 0x269e4fa885a9313 0x38521c1c3830e19 0x35ec34649cd8e16)) (q (w 0x21ec3e349ed858e 0xa343c880d10caa 0xb4c60d84ba948f 0x173452344bb8c52) (w 0xb0c56c899a948f 0x2a3e52387d294f3 0x2c844d785e506bd 0x158c00280670d2e))) (q (q (w 0xd041fc88dd06fe 0x18c4319863513a6 0x17343238b890cce 0x3443cb4341894e) (w 0x87c3e3892313a7 0x1f4414685890382 0x1042e689af0682 0x2ee4253806713a2)) (q (w 0x185c0db858c8083 0x18cc218835f0082 0x19c4d780050cce 0x235a020c5cd094e) (w 0xf4426e86170426 0x26bc4e88041068e 0x10c425385cd00ce 0x2a3a020ca470682))))) (q (q (q (q (w 0xd043e8852315be 0x27440de8c1d0be6 0x17345c58041162e 0x6f44e44041894e) (w 0xfe41ff8adb13a2 0xeca2c4c431075a 0x4dc2b7832d1656 0x129c2c484310082)) (q (w 0x291446e40418b9a 0x15bc1968b2b15fe 0x17c45a0432d8862 0x235c2f8c2130396) (w 0x23762188adb123a 0x247618f82ef0f81 0x1f4414182bd151e 0x192419681370682))) (q (q (w 0x1d8c2e684a70082 0xf444c481650246 0xa3446b82131682 0x10432488dd065a) (w 0x17345238bb90682 0x6f44d7432d894e 0x6f6218861509ba 0x180c109832d17c1)) (q (w 0x16240208649037a 0xd0421884a70b9a 0x17c43014041948e 0x1d740338779037a) (w 0x171c31a8b1707f2 0x104325859d0d76 0x173452384a70682 0x55c29040418f8a)))) (q (q (q (w 0xec41d685650ada 0x199c32b8a58837b 0x1e5a109c647051a 0x23b43e8432d851a) (w 0x1e3a109c2130683 0x142c28687d11336 0x35642b284d50426 0xa345a58431026e)) (q (w 0x129c1448041065a 0x291c6d687c50ba2 0x2d5459588dc8427 0x129c2e88495156e) (w 0x129e2868ba2865b 0x1fb226ec0d10425 0xa243fd82831a06 0xa0c19688168507))) (q (q (w 0x1f140208a4709ba 0xe8a141ca8f0426 0xcb61a58b1317f6 0x143447680cb0f5d) (w 0x84c1448c7b09aa 0x1043e28283151e 0x1f442858c7a8427 0x1f1402082830426)) (q (w 0x84e1748b7e8083 0x10b2141c6571349 0x14645ab442d8a22 0x162600386e689bb) (w 0x1cfa22dce0d08b5 0x30143638a2d0bae 0x186c33680c501a6 0xb24601868f0d26))))))))) (q (q (q (q (q (q (q (q (w 0x14a42ab459d8496 0x1a3c1ef898e8b8f 0x2ed21efc2c90b3a 0x11822e8c159048a) (w 0x30aa230c6290c76 0x10fc5c045f18c52 0x176445783950ae6 0x2c9c335893316b6)) (q (w 0x103a1cac8e71b26 0x2c9c6c9839517fe 0x24cc0f28d0d0ab6 0x2fb4160439591ce) (w 0x1a941d942c19086 0x19261b98bc6881f 0x25cc053803710cd 0x24ca053c3fd0112))) (q (q (w 0x138c0f182171542 0x19b629685270cd6 0xdc2373cbb70765 0x2e9435a475d87ba) (w 0x151c61f47638bfa 0x2b2246ec6770d6a 0x150c50949898a52 0x13642ad498f8762)) (q (w 0x269631189ec9337 0x1f1a4e4c62913b1 0x16cc03649d980b6 0x7546b0406d86ce) (w 0xae449c8323160a 0x291e35087d49427 0x210a547c493131d 0x1f8633586ad0fc2)))) (q (q (q (w 0x16722cac2f30b29 0xf7c2ab459d89d6 0xf7e275859d0a52 0xe04020851d0f25) (w 0x167632a8c270f42 0x121c222865108b5 0x2a8632d8aa888b7 0x284622284891421)) (q (w 0xafc69d80490191 0x1172064c143178a 0x117c31388850ec2 0x1d862478163088a) (w 0x14e45e780bb09a5 0x18a416b87610766 0x123c0b1845f0c4e 0x32c3ca40bb888a))) (q (q (w 0x3cc4e144d38f5a 0x13f41d984830a1a 0x1efa27ec0bb0a12 0x27443e087cd0102) (w 0x2ef427e80ff0066 0x197c24783730906 0x2a284c44505ae 0xdcc169844510c6)) (q (w 0x15ec01c80fe85a7 0x120c27e85090be6 0xb5c32f83730a7a 0xde41694039888a) (w 0x13f4247853d0072 0x291201cc0bb1612 0x259a05dc4ff0a1e 0x63c58e880916e2))))) (q (q (q (q (w 0x12ac14587fb0fb6 0x3fe40e86eb051a 0x7b60f685c112a1 0x3704410808310b9) (w 0x205c32086570ff6 0x206c28e80ff0baa 0xa343ed84ab03da 0x244440b40ff903a)) (q (w 0xb4e1648d6c83db 0x1cfa16bcbed13ad 0x33408186c71942 0x1f0403f87c286e7) (w 0xbc417a87d10f96 0x14260b48d8689fb 0x14fc3ea83cb16a1 0x17842e1858a8af7))) (q (q (w 0x3dc0884761868e 0x2c623eac065092e 0x13e441447db8c6a 0x176a27cc2bd0576) (w 0x1a3c582881d8786 0x2a0c4574885857a 0x241e2e189069223 0x226c109c2130df5)) (q (w 0x183a37dc0d704d6 0x2fe2150c9610542 0x24224a8c2bd153a 0x2072104c2050412) (w 0x71468e8d3302de 0x29ec06082e2903b 0x15cc2d680d10b02 0x13e627c87fc85c7)))) (q (q (q (w 0x25863d682c90fe9 0x313c42584a30eed 0xb745e584471236 0x1e040a3856085bb) (w 0x32c3cf47778f1e 0x5042b047818f6e 0x1e043bb82dd0196 0xe6420384310866)) (q (w 0x13542e182dd0696 0xec4e0837e8283 0x5062a6814108ce 0xb740a08c0d12b1) (w 0xe66285832a8283 0x5060a082dd0f01 0x2a3bbcb3116c5 0x1c43bb491b9736))) (q (q (w 0x1de448d87778696 0xdfa0a0c5c30282 0x5043e7491b875a 0xd2c3ed88f68283) (w 0x1de428f41418282 0x23f431f80670ec2 0x145338b6317a2 0x170c1a586510282)) (q (w 0xdd20a0c34b08ba 0xecc5af800b0836 0xdd62e1834b0892 0x2e7c28b850516c6) (w 0x1ddc48344498282 0x5045cf85050892 0x1fba0a0c5c30696 0x1e0a224cddd133a)))))) (q (q (q (q (q (w 0xb742b08791028e 0x13542238c208a3f 0xecc20384330a3e 0x35b220dc41b084e) (w 0x1f2a106c2bd041a 0x106e0a0849b0836 0x147e0a0849b0f95 0x2c3bbc0671bc9)) (q (w 0x2acc66982928ef3 0x1f6e2fd839d07f2 0x15aa47ec5231565 0x19d4493403f807e) (w 0x15ae072852b1916 0x92c0f08d3317b9 0x24cc26c84e70cd6 0x147c0a084891052))) (q (q (w 0x1e4233ac5df0baa 0x147c33a82dd0ad6 0x13e65ce84f88ceb 0x13e401d856b0f49) (w 0x33465f8af889f3 0x2d6c16049278496 0x1e74295843f1a3e 0x347431280b9124e)) (q (w 0x98c27c866b03c2 0x122416e824b1842 0x18fc28f841b0282 0x59c328858b0ae2) (w 0x170c1a586750b1e 0xdbc1ca87a48173 0xec2958d0d149e 0xe563ce87931c02)))) (q (q (q (w 0x15ac3ee85b501b9 0x122461084d5072a 0x162c31f851f0282 0x170c1a586750ca2) (w 0x169a05cc2dd0172 0xd2c0c781af1a7a 0x2aec3df841b0b86 0x3946178956872b)) (q (w 0x2b1a27cc61f0c42 0x6b427384d9053a 0x21044ff868b0d1a 0x1e4c70087a5031e) (w 0x15c42c585d509f2 0xe5431086190c3e 0x147c2e1834b0ca2 0x6c214ec03b05ba))) (q (q (w 0x17cc1ce80431252 0x63c50785a506c2 0x223a1cac7931c02 0x188c65989570aa2) (w 0x15ae0728c8b04de 0x17542b5818f0f7d 0x163c2b883950fa2 0xd2c14e816711de)) (q (w 0x147c20d85c305ba 0x50424487c90076 0xe560b3896e853b 0x18fe0a084890f91) (w 0x1e4407284df0211 0x18e431986b48ceb 0x1dc33a47938bf6 0x2f4c18282dd0086))))) (q (q (q (q (w 0xc1631f834b053a 0x1e4c1828c6d0739 0x106c0a084890eee 0xd2c31c8633053a) (w 0x26743c843058b86 0x1ea4165826c8ceb 0x13542828cb30d26 0x1f442b58193193e)) (q (w 0xc141d986750f22 0x170c3a3858f0baa 0x18fc01d80b90836 0xb740a084890a3e) (w 0x23f410542cb8696 0x18cc3e883950f86 0x147c16e82cb0f22 0xec14e834b17a6))) (q (q (w 0x2e43e9420b8c7e 0x111c1ba420b8416 0xae43618d688597 0x80414d8af9032e) (w 0x33466c896904c6 0x92c05c81670182 0x39410585c311de 0x141456643058c7e)) (q (w 0x1e5c3c782411842 0xc143d2839507be 0x23bc3b080bf0596 0x68c31f803b0416) (w 0xb7432880b9053a 0xaaa05cc51f0b86 0x133450b88b105c2 0x230c33e8505098e)))) (q (q (q (w 0x82e16e8790817f 0x256214ec0b90e29 0xb74155c03b0a32 0xe72170c1410912) (w 0x18340dc823311ae 0x8343f441b98c2e 0x1141e0420d8fea 0x1c142ad83e11472)) (q (w 0x218406085610212 0xed428b895912a6 0x184406d85fb0766 0x230c05f81b7036a) (w 0x163c0b381b9041a 0xb7432883810b16 0x2e420d84890b86 0xd2c5e9845909aa))) (q (q (w 0xa7428f82e10416 0x1a2c3e840458282 0x1eba0dac4d50cd2 0x1de41d985050eea) (w 0x191412482630196 0x6d42c3865112f6 0x2e422c8167041a 0x1142ea85e102fa)) (q (w 0x106c10582e1053a 0x6d61a585c30282 0x24cc4148c391009 0x8340da865d0fa6) (w 0x116426a80b90912 0x147c170820b0282 0x59c02285d5053a 0x148c26f855a836b))))))) (q (q (q (q (q (q (w 0x1f6c2fd807719a6 0x135425080bf0766 0x2a442ad40778c72 0x13542448077191e) (w 0x1fd469f87e880ef 0x6d42c888ef00ee 0xb8402285d50bc2 0xd2c5e9820b053a)) (q (w 0x106c0a085c305ba 0x11626a80b90a3e 0x2fc1d985fb0d69 0x24cc3e986391186) (w 0x178c3e087d109aa 0x367c477858f0baa 0x170c1a585910e8e 0x175434840778172))) (q (q (w 0x5c1ce83fb0c1a 0x106c2e1834b0302 0x1dc3e984d5008a 0xd2c00b839d06fe) (w 0x504244841b0b86 0x11403b8181000a 0xfe450b8298836b 0x246c0da80bf0766)) (q (w 0x6040028017073a 0x106c24485c30696 0x1dc0a084a105ba 0x178c0f34045808a) (w 0x1dc20d85c3008a 0x50424482dd0556 0x1f02022c0b90f82 0x25438940778172)))) (q (q (q (w 0x139c16383ab0606 0x24cc68385b509b2 0x241441487dd1a66 0x2c5c1fd8cd30fa6) (w 0x1400b839d06c2 0x17542ef85e307ba 0x10e414382cb02fa 0x23bc2c587610c76)) (q (w 0xd2c3288c9f1842 0x106c0a084890b86 0x1f3c03b80450a3e 0x7ba00bc1410942) (w 0x1240574045834e 0xa601486d080ef 0x244204ac41106f9 0x139c26c81db150e))) (q (q (w 0x2c140a48a7f0646 0x2e633582bd11ce 0x1b2c56083351199 0x28f43b28769153e) (w 0x23da05fc6890bb6 0x195410c41418cb2 0xbe0178cb682fb 0x2d6c14d81e5017d)) (q (w 0x210c10b84e31266 0x75444d40bf8cd6 0x6d62498a14834f 0xdea0dbc0d104d5) (w 0x195c24882831112 0x76e526831e8373 0x79e51881fb1a91 0x275a0dcc3b10371))))) (q (q (q (q (w 0xac42d420b8bee 0x300c37d420d9212 0x300a124c2bd0496 0x36045fc42838c3a) (w 0xa7627182bd1a7e 0x179445f87631215 0x1a72155c3b3084e 0x144c3f1872b0daa)) (q (w 0xb862df8db68597 0xd62182c50f1179 0xeca19ac48f0d4a 0x14fc1a5c41911a2) (w 0x123c35284310fa6 0x10471c87be86b3 0x394410803b1076 0xd641c0882b0142))) (q (q (w 0x18040b183b28083 0x235424d89d5025a 0x10d2096c757104e 0x10409687c90c12) (w 0x58448f404186b2 0xf32096c79b0952 0x4b401d879d118a 0x4b6189854d0c12)) (q (w 0x14fc35284310695 0x17542ce434b891e 0x4b452c87a317b6 0x584145886e86b3) (w 0x15341a5812d06b2 0x38b4410412d8702 0x19040b0882b0142 0x106020812d0f4e)))) (q (q (q (w 0x4b63048c8503d9 0x296401d8bb90f45 0x4b61c0812d0f3a 0x153409686c50669) (w 0x2f4168811e825b 0x47e247840e817b 0x47c0fa815d1989 0x47e01c812d0bca)) (q (w 0xe408f8d431989 0x7b610a811f825a 0x2d1c1ff82411839 0x1a6a0fac1ed0a16) (w 0x152c33c82d18652 0x1a8c0fa8c7b1876 0x193c285811f0082 0x112471c404183da))) (q (q (w 0x1efc08f812d04ca 0x18ec16840418082 0x142c3278c3308be 0x47c24e87ce823f) (w 0x47e08f8487060e 0x47c096c6410429 0x47c5d941ed8f22 0x1043e2411f83da)) (q (w 0x31044dc89e483db 0x16ac08f80410482 0x7d60f685bf0f7e 0x7d41d981b90f9d) (w 0x9046208041023e 0x2e2c41a42d18b56 0xb443df43079316 0x7b42d583070b7a)))))) (q (q (q (q (q (w 0x10141ad42d183ea 0x281c02286791882 0x19342ef8c790d2e 0x47c62285ab05a2) (w 0x2d3c0f740458082 0xb46049882718f2 0xa242d58c7903dd 0x24e04985ab05a2)) (q (w 0x24c14485af1069 0x47c0f681f5008a 0x16f44af882483df 0x11404981ef0f7e) (w 0x47c02081ed03ea 0x3fc4598a58808b 0x118a049c0a11012 0x2c8431d86791c1a))) (q (q (w 0x1efc63c809302ea 0x24e08f80410f92 0x24e04982890f9d 0x15ba07fc11f0765) (w 0x3fc28785e50502 0x1f3c24883db18aa 0x311c0c140938126 0x350c2ea858281ff)) (q (w 0x19e459087a11b1a 0x3443cc83b309fe 0x1f1c022811f0082 0xaa2020c12d01fe) (w 0x10604980410076 0x4e41348441138d 0x1c6409f822c808b 0x11ec08684848127)))) (q (q (q (w 0x28dc398800e81ff 0x14c41f8410d8e7e 0x38ba08fc3e30bea 0x25b4347412d87ea) (w 0x5d622a8a5a827f 0xe441c5800d0051 0xa6272878e801b 0x7b617a81e1180d)) (q (w 0x1eea0f7cad70fd9 0x1fb20cfc19f171a 0x28441541f592c6 0x124c0a742819042) (w 0xaa626a88e08513 0x1fba168cc650771 0x192217ac04100fe 0x9043df43078d4e))) (q (q (w 0xca62048a9e8483 0x2a9219ac92f0fa1 0x324c3e5434b967a 0xd6e2e687be86b3) (w 0x1f02146c28d0f7d 0x278c4874375850a 0x144434a437d9072 0xb743f5437f8766)) (q (w 0x13ac34943958fe6 0x178c309439d8592 0xf360b789028783 0xc8c17582250e25) (w 0xf8e07a8cf1063e 0x291a0fbc23d03ed 0x4408743f18926 0x216c1fcc20d021f))))) (q (q (q (q (w 0x101624d8b1087ff 0x1f2a207c8511929 0xe43e3441b97ea 0x110662287c6884f) (w 0x1d4a223c5431231 0x21ea224c7ef0076 0x266a22cc5c10caa 0x173c3df44639402)) (q (w 0x1614130831e8953 0x2ba439e897f0db2 0x333c19b8a051596 0x2a9457544c78496) (w 0x1a60a98068899b 0x263a26fc4970c91 0x10bc2e844ff8cb6 0x147e25188628a1f))) (q (q (w 0x15ea0bec64702f9 0xc2c571454b8926 0x15ae2de85968617 0x2a3a152c44d0549) (w 0xd3c483457b8cb6 0x160e01c8b64869f 0x1b4a1cfc5f7073d 0xe9c55245858b72)) (q (w 0x161e13f8ce6874f 0x79a25dc6270975 0x1c71441e783fe 0x16462d68bd6800f) (w 0x1822cbc66b14fd 0xdb408f406182a6 0x3ae2d980ea823f 0x1772013c573004d)))) (q (q (q (w 0x8ec3df436d884a 0x5e60bc87be8477 0x1efa212c5c50f7d 0x9ec3df459d8b92) (w 0x90e12187be84f7 0x1efa119c2330f7d 0x1e43df407380e6 0x1ae03587be80f3)) (q (w 0x1efa033c0670f7d 0x66c3df41bf837e 0x5ee0bd87be8337 0x1efa038c0710f7d) (w 0x68c0c041c18382 0x91e0d182468303 0x1ea14bc1a3052d 0x68c03e407b8346))) (q (q (w 0xa660d1829880fb 0xa3a14ac1a30529 0x68c148428f8346 0xb1c2848d068347) (w 0x16be2fb8a4a8523 0x20043fc82dd0ff5 0x8240c985a48b73 0x16f6208838e8413)) (q (w 0x2bdc68e802b1509 0x1640b789770ad6 0x18bc3118d668057 0x2074390456b84c6) (w 0x30436686c7154e 0x1dc02480cd0ed6 0xf845008a768b8b 0x17262ad83e18ac2)))))))) (q (q (q (q (q (q (q (w 0x164421f8d530ee5 0x173663783670e92 0x20143fe84950ff1 0x17d443445cf9772) (w 0x114e2298b2e8ba3 0x180611d823303a1 0x1e2304c4e31a7d 0xe82306c1110346)) (q (w 0x2b52308c0790952 0xd442c7462f8922 0xc4056458f8bc2 0xec40440318162) (w 0x347400881768163 0x29f22f0c6fd0e12 0x122422e46339b82 0x191645b8b568c7f))) (q (q (w 0x191458085050231 0xaf42ee41199422 0x45c12c45058b76 0x1c4033800a822f) (w 0x145c1a8845c80cf 0x18845358a2e84b3 0x63c5068a0f0be6 0xf601e81a086a3)) (q (w 0x265a0d0cb2d1665 0x15c51f464986ae 0x33d428e81af03ca 0x7960c7816f1c62) (w 0x2e141bc8c6b0cc1 0x4b42a44379888a 0x4b62ef8a0706f2 0x23c20f8c1f10301)))) (q (q (q (w 0xd6a1a3c3470b86 0x2e1a1bccb89051e 0x111432b80fd16e6 0x11140d0464d90aa) (w 0xcc01b8b328343 0x19d600b880c8067 0x2f92256c4ad1675 0x2a94125818f0e5a)) (q (w 0x1a461db8a368d13 0xd0a349c5bb11fd 0x99c02246958e62 0x82e178820a808b) (w 0x20ba133cc6f00a1 0x1ab44348adf1a9e 0x1a6e33585731356 0x16062ec81730b01))) (q (q (w 0x19d204bc52b012d 0x174a33ac8930b66 0x11c51f43f387e6 0x31417f88ff035e) (w 0x27fc16282b3162a 0x92c0698e3102de 0xb1632d8b348567 0x141c4ee8de10431)) (q (w 0x1fea2e9c65b0a86 0x1ebc28186a781aa 0xb1420c8b1f121a 0x2b9435345039006) (w 0x24343d785030766 0x200c1628419163e 0x9040bc81c08a07 0x5e603884a91482))))) (q (q (q (q (w 0x11a453d87e7166d 0x1a8430a44698ae6 0x5c10846a18bf6 0xb646d746a7930a) (w 0x5bc43e8c588d6b 0x1b4e0c7893e8d8b 0x180c2a382470c25 0x10403f87ea848f)) (q (w 0x10403f87ec8a8f 0x7c0c0407f8ff6 0x2e844f48b24803f 0x185a0c0c4930af6) (w 0x8ee21285e30476 0x6f236ac0d50f75 0x294c5e441bd883e 0x2a37dc65b0a7e))) (q (q (w 0x148237ec77b111a 0xfbc4d783490216 0x14fc254861100f2 0x2c6c218848f0cb6) (w 0x17ec3c6410b82ae 0x144428083b3148a 0x2a6a1a4c53f16aa 0x2ca42c845018c4e)) (q (w 0x2722288c9cf10d2 0x5fe2f7817f06aa 0x97c35c83fb0df5 0xd5629f8445090e) (w 0xeca1fdc15d192d 0x1fb21f8c3f10af6 0x2efc35b452199ce 0x164632d853f16ba)))) (q (q (q (w 0x17ec30a83c11785 0x36c20743c1883e 0x1b4c13883610be6 0x103e29f818f0826) (w 0x58449889b30765 0x17a4309441f893e 0xfc64a45ef8856 0x2f0c0bf800b01fa)) (q (w 0x18f45f785e90c2e 0x14fc4d482a50c76 0x2d741d9842b0cba 0x278201fc2270612) (w 0x3f641f843f019a 0x5844dd89bd06fd 0x31c22a800c82ff 0x89e17381b6801b))) (q (q (w 0x92614e84e30491 0x18ec5cc8b0708f5 0xdfe32d86b70d72 0x1fcc49d8a0508d1) (w 0x1a0c3d6890d163e 0xaf427185c88c27 0x1f0231ec7d10b93 0x1bfc3b3465d98ba)) (q (w 0x89c4f9417782ee 0x1b4e02d80950a46 0x90c03981530dcd 0x131c3dc87890ba6) (w 0x1bfe20c868304ca 0x1bfa382c4251101 0x196c06a87050da6 0x131c41246d38f8a)))))) (q (q (q (q (q (w 0x1a0c02d86d31016 0x1cc37346d38e0a 0x1b4c31e40738486 0x242c68b42438cba) (w 0x177c40182a10bfa 0x11a2150c65b084a 0x11a619b868309c2 0x15e436c8a1b0d99)) (q (w 0x161446981b7018e 0x35c6678a0508d2 0xa8412587cd066e 0x16c3e482a180b6) (w 0x1ca19bc65d0486 0x1ec43c284190ba6 0x197413283371016 0x50c0a5813700b6))) (q (q (w 0x9243e840738486 0x16c32e81010297 0x166c1d9407380e6 0x17ac283894b05ce) (w 0x226c46c816704d6 0x28433b85ab01aa 0x279440182ad163e 0x254410840a18202)) (q (w 0x1cc2d589e50142 0x386c3d440738cba 0x2861da84190c26 0x2843f58e1b0f61) (w 0x1f2420c84ff0766 0x131c6c740a180b6 0x9cc15086830e0a 0x12cc06a80a10afe)))) (q (q (q (w 0x286039805b0cc6 0x284039841b0c79 0x1b0429189208143 0xf2c46c823b03e6) (w 0x200c20c83b30bd6 0x27942d58677163e 0x202a0f9c4ff0cb6 0x84455281f30b66)) (q (w 0x2844f285ab12a2 0x1ce33180730966 0x22ba050c4b91aad 0xba41098a9515da) (w 0x2f7c50988e508c6 0x441258af5057a 0x1f1a0f9c5b312de 0x217c2f0407380e6))) (q (q (w 0x7f411687170e1e 0x34d44918a1308c6 0x1f0a108c149057a 0x3484578407380e6) (w 0xc7c17486d90426 0x84e4b782bd1426 0xbe2039c0730f95 0x56c3c142439446)) (q (w 0x92662e893682b7 0x12ec3e880830431 0x20e32d853f0926 0x2a6416585d31231) (w 0x34404187a50f1e 0x196c039824901aa 0x20e03988c70f92 0x10642f38c790d39))))) (q (q (q (q (w 0x74415388ce8433 0xc1410c85fd0766 0x86639587e30832 0x15ec0c081bd1ac5) (w 0x1f42135c53f0926 0x339a139c2ad0432 0x1a0c03987ad04d6 0x2212135c08301aa)) (q (w 0x89c1bf417782ee 0xa8629f88c70926 0x4dc64b82270b21 0x31c150878f0426) (w 0x35c124826b01a2 0x354039853f118e 0x231c3e440838106 0x231c04187c8844f))) (q (q (w 0x22843e187c700e6 0x1f4428187cc80e7 0x1ce03989368107 0x862124c27b0fe9) (w 0x17cc517426b858a 0x1ce03987c68543 0xa9e14e89510fe5 0x19dc20c85d30555)) (q (w 0x12a415387f50557 0x1fa43f880d50f5a 0xa9e62e865b00e6 0x52a155c65b0555) (w 0x18320a5c10108ce 0x35c57880db1132 0x28ac60182b5018e 0xaac0a5880509c6)))) (q (q (q (w 0x99424b83810cc6 0xa9c03986dd0496 0x36c578414b8f96 0x150c2f38c86854f) (w 0x106448683b30d3a 0x1e94155ce1b1b96 0x1ea42e480d10f2a 0x1f2c3e180d50836)) (q (w 0x99414942c58296 0x52c16282938cc6 0x184405d810a8297 0x14fc2188b550ada) (w 0x2ee039814b091e 0xb92085c41918f1 0x14fc5aa810b0692 0x2ee05d89368297))) (q (q (w 0xc0433781771a39 0x28ec18f81fd019a 0x5de15e81491426 0x1f2205dc0bb0f8d) (w 0xefc48042c580b6 0xe9c1a586091082 0x35c3e48aa50876 0xb143e585ad0702)) (q (w 0x2ec11380bb00e6 0x154460140738f86 0x175c69f40bb9426 0x1ce03987c68597) (w 0x92c37180bb0349 0x2fc205dc96f0022 0xbe62b9802706e2 0x1e4219bc14309b5))))))) (q (q (q (q (q (w 0x344039834b9142 0x31743c840738f8e 0xe9e0c882e086e3 0x36c1b08c170d6d) (w 0x337471c841305ce 0xd841a843bf8cb6 0x196c23f847d0c76 0x11a652f80ee86a3)) (q (w 0x12ce71c80db06a1 0x36aa25cc15315c1 0x85a263c26308aa 0x1c3210bc2b50cde) (w 0x136e06386c708e6 0x9c411c82e70541 0x1f40544239831e 0xd8431d820e8153))) (q (q (w 0x83e29f884d0472 0x83a11cc04d035d 0x123c29f835101b6 0xaac3d4420f8b6a) (w 0x1f243e882718f82 0xaae2da80728543 0x9c63e880d504e1 0x1afa1a8caa50f92)) (q (w 0xc043b2820105c2 0x18240b482071432 0x115c6b6829d02ea 0x138c06b80c7128a) (w 0x28643044207857a 0x1a8c10342e19806 0x81e3e5835100e6 0x90a281c5b50589)))) (q (q (q (w 0x35b430c81691a9e 0x9840d645078d1e 0x85c28382c713e2 0x81c27180c701ae) (w 0x16d41a880730d46 0x2f92103c7cb00e6 0x63c01281ad02d2 0x92c06b8a8d1c72)) (q (w 0xbfa1a8c20700e6 0xaac1a84507818e 0x2fe43968a6086a3 0xaf4125829d0c12) (w 0x138c1f68bf88af3 0x2a9404187c887db 0x23fc14d85068107 0xd4415580831c62))) (q (q (w 0x15ee039820701ae 0x634366872905f9 0x70c0b481ad018e 0x1cc06b857b038a) (w 0xd4415586a3040e 0x94068889c86a3 0x28aa2bdc0c701ae 0x6c40d585bf04c2)) (q (w 0x1cb417f89690af6 0x35c1258217018e 0x15c0a685608357 0x119c0d543898712) (w 0x140c1a8820700e6 0x13b458641ab80e6 0x1f2a103c68f0d1a 0x1cac3e841ab8356))))) (q (q (q (q (w 0x231c3e481ab05ce 0x264434743518356 0x19a41a882bd0646 0x1adc33e83b30856) (w 0xb9c5ae853f0cb6 0x80462843518356 0xd4411381aa89db 0x8f41c0803e86a3)) (q (w 0x198c3fa8805002a 0x1c8c0e3403f80e6 0xed434685db0eca 0x27241e981f6838f) (w 0x18a43f987e90ec2 0x9520fbc5e90c72 0x1fe212ac79707f6 0x16400a88010ec2))) (q (q (w 0x59c0fb81b504aa 0x90c10081ad0362 0x1a8c0e382ad0536 0x19a431d86390c52) (w 0x2d7435b867d0766 0x196c29f8921007e 0x231c3e482e70e56 0x6b603981ab06a2)) (q (w 0x2f0c30b823d0995 0x13542b28b550926 0x90a0dac5e90856 0x6d4347829b09da) (w 0x1a8c33181ad0aee 0xecc33485f300e6 0xfc5ae86b70cfa 0x196c29f89210d72)))) (q (q (w 0x231c3e482e70e56 0xa5a0d6c1ab06a2 0x1a2c26a85650926 0x10ac1da8663161a) (w 0x1f4418982650102 0x17cc334867d0766 0x1cac29f86b90d6e 0x1f240398b5d0cb6)) (q (w 0x6d617382e905da 0x124c40086fd06fd 0x19f41d9854b1636 0x2d7429f865b0d6e) (w 0x1cc1328663052a 0xe3c8c70f92 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(3,8117549285463603519621),(6,15089905077788655353929),(7,802216581217963559589350285382),(10,1013416031312355400),(11,15369674953),(12,564563529583925776382690467982),(13,8301998720048258031644),(15,108313439412265),(16,123709286195287),(19,544991082396721159),(20,5756068751473296187416),(21,2535558722512700516656063845646340),(23,21460573363691889757585447),(24,7674638256168252833927),(25,9076770979996406718599),(28,123709488275657),(29,139102516093015),(30,74356907868128917591539879),(31,42374254090002318933179772942733017142),(32,139103321989175),(34,215423632130224621413174927364),(36,391835709717291015),(40,1787969185918369801),(45,66527433515093),(47,123709488275616),(48,7969700589106730516625),(49,8560262138234951311495),(51,110510717607976),(52,7969700589106730508421),(53,79723788017704),(54,4686017978110793146393),(56,110510113595432),(57,140201960611880),(59,1842020079102066713),(60,110511187370024),(61,7379346223155702169641),(62,7379382251952721133609),(63,1139534415010627648),(64,60479917973545),(65,1148486081411981376),(66,1463717709329129476),(70,74357239914028594380767382),(72,623988277988792413892524613776),(73,980468157966578024442530897949),(74,436900845800923153),(75,572010484828676103),(76,51682885181459),(77,138552693424252),(80,53882311630898),(81,571992890830880815),(82,1139534414273028249),(83,60453633577601448048566417),(84,34564106562010543295006309156171841577),(87,27447730182),(88,9334953287748799856712),(91,554003234286133321),(92,572025878662881305),(93,20771215915286340538450540155227045912),(94,5131989435056727867317190730629267),(95,38388006909196199044751433),(97,15089819498398605377561),(100,314466089639638480371205775385),(103,83568722632727),(110,572014330972020761),(112,38388006895683750626705463),(117,314474553374961560216091942956),(118,212944427136656475319624056836),(119,3173083187703512612868),(120,100615582834820),(122,571992889958408224),(125,1031445275377049796),(126,3468379741911031291929),(127,9076798001593970114713),(133,1148557008301695191),(134,17281992423875962987930555386316767248),(135,3099219652964190969862),(139,945858736622321811),(140,77077101647232625978974365),(141,16979533911),(142,139102986444973),(143,69827377684559),(147,69827377242141),(149,51131653275677),(150,345768926272266639111528692324196594950279),(151,76170444067899767403028620),(156,215421214204762384314189103108),(159,73752444949314399923814460),(160,136903493492919),(165,9408852905719019798652),(167,557140121031331022552951160860),(168,1013430876934242449),(173,123705863938064),(177,123709353992393),(181,3837377666631099293704),(186,562996687296536635),(187,311998672521564486079806242841),(188,631416523351537833451971452968),(189,125905692565544),(190,1148557009912316124),(191,8302007728899263537305),(192,9408852908468738785433),(193,14228357272),(205,96218475716648),(206,2361467000100808409132),(207,1135023664799686749),(208,74356907868130568066744454),(209,136352328237097),(210,232759024621528839717965201412),(211,32989040222253),(213,77077286096607278927437872),(214,5172539372081676308293576995242028),(218,5172571586026387318216743964827692),(219,47284704755767),(220,1121520016971981000),(221,3578997148809330630678),(222,76170628670472686065541273),(223,15637487656),(224,8560081975006121230376),(227,5172571586028933126544145770872887),(228,220455974060076),(237,35738289020960),(238,468429893160902701),(239,1121506268646277184),(240,69827377422381),(241,4686036001855420047430),(242,257522056241817263592953987113),(243,69825968087087),(245,1044947826982265005),(246,1819524076835168311),(247,9298113876332685008950),(248,76775349758127589429379113),(249,309521583406385560067586195488),(250,7822239228153448603702),(252,69825297080375),(257,69822679760943),(259,309521885748574968614087933996),(260,57181181763631),(261,69827377504303),(262,4161200135),(263,77077323003650208109617193),(264,309516445471665708691469049872),(265,309521582225712860811443191812),(266,16980295892),(267,68725986992187),(268,1148557008301646012),(269,16040190086),(270,122610378350624),(273,1783457341564592145),(275,123709420413013),(276,900825486711398464),(280,544996034628599849),(281,11879702568),(282,3837283095438514462745),(283,1139516820878729288),(284,3837251552646923583495),(285,125908041441320),(287,12483698833),(288,12953460776),(291,42208120900171373123555936700265005097),(292,1135013217291386920),(296,571990141984759834),(297,47832447107091),(298,68010268662567449263603736),(300,1031443076219510941),(301,15301812329),(303,9076811516241478590662),(307,1787976885721047049),(309,1148557008301646017),(312,1148536110801657910),(313,1148541614467022909),(314,69827377856541),(317,12953509928),(320,1144053407936053374),(321,68727731879981),(323,117112150016204),(324,557140120994437534405532057628),(326,16711360552),(327,105565331324969),(328,4686036001853272301576),(329,105563317805111),(330,136351656902697),(332,136352327991337),(334,563005485268770881),(336,1148486080472203292),(337,391853304319385625),(338,8191322755910046507155),(339,5571177949278194778116),(340,121504424476701),(341,140201960611945),(344,562985691509088288),(345,3837377666082014568477),(347,68725651234845),(351,292758717542432797),(352,314474552378742799696000426028),(354,117655865196629),(357,563005484933161025),(358,3837314620635906121735),(359,106115557081245),(360,314468204448057967143240802322),(361,68725651046429),(363,314474552969038610054706028588),(366,125908377215129),(367,138551351550127),(368,20771215915287851732650079484765421572),(369,4464566968984910635014),(370,138548935327868),(378,1139534415145738326),(379,1736856),(380,3635421659530673652638870077159089404004007961),(381,106115690905654),(383,17531453724441157293981700),(384,4648863265240792809516),(385,38388006958735794878496812),(386,139103322087612),(387,2408773159505620448431105152438176864378347652),(389,1148555360443310255),(391,900803496478842904),(392,309513120224685471118810726404),(402,1062975421241958576),(403,5111786265102341278108404900577458),(404,269901155288776984458814890028),(405,1139533865389334624),(406,70126147159862928817594504),(410,138552692973661),(411,436899197473005597),(412,27203967239142594794635270),(415,116558702772308),(416,138546988679233),(419,1031443075682607240),(420,1148541614467653789),(421,12952338456),(423,8449590689238487203973),(426,77078097811945002941087934),(428,123155772473377),(429,16712015912),(430,66498890031626630177816708),(433,436896997912944662),(436,391858252457369607),(438,65289853135174709732483113),(439,57180443779151),(440,12281249816),(441,240188780698889944900128882694),(442,16711360566),(444,76473745542069732555276440),(446,9371972920119111884841),(447,9408839395470833418430),(449,2140070035821533929497),(452,47854175469791558307225049707281842185),(457,1139536064412590180),(458,7859132714651801419830),(459,436900846203306001),(460,9335047914476721348704),(462,68726725287965),(463,572014334059143215),(467,544975690307805191),(468,47832917008403),(469,224306412503116),(471,405366852517306374),(476,38385793034159237124734982),(478,68727664648261),(479,9408839394913627332649),(480,631424381738327235462524411945),(482,572025878663061566),(484,990910679573209293),(486,4612172464368527089705),(487,9002984002601856123037),(490,116561654906905),(491,1013430877136019657),(493,1139547610023682263),(495,4612122915423689965597),(496,37782510959200007860224032),(497,1842042070945308704),(498,69827377619015),(499,38387896246746154290192452),(500,2398351474449486757892),(502,110016861721362977041907756),(503,968384434159108228),(504,77077323003651862679789721),(505,129756265242800),(508,25389729855890675002966039),(510,13423403151),(511,3099332257799154663448),(513,9076798001594171441305),(514,1013427027636887685),(517,9003056068993060839629),(519,77077323003596877836247081),(521,9408839333888450289705),(522,101553347930352102320373776),(524,140204712845519),(525,123155503390753),(526,534852666298923245296348700805),(527,9408852904619844051097),(529,40878264097695863098152565067800059912),(530,15638241320),(531,123709488177236),(534,1013428677172764817),(538,139096341798996),(544,139103322169428),(545,15052948535398095282194),(547,9408979018604690989262),(548,1139528365683712054),(551,35736879603729),(553,544991085953966121),(556,1148554809546907861),(557,69219305198682468769243342),(558,120960776315076),(560,138003206545604),(561,563003285842657312),(562,1139540462862532821),(564,31435687259158061925941252),(565,69827377741871),(566,79169199546393),(568,136901479104536),(569,8389361723),(570,67625804152854),(574,999917878962077846),(577,1013428127551529110),(586,139104932782281),(595,9003024536647970824339),(596,15638011944),(598,1148554809546711193),(600,1013431976714281105),(601,77077212327697060920221737),(603,2515258979331053215718157349814300),(604,8117490733720444018833),(605,9408942981560865054920),(606,29017651143494064922656795),(607,14757823148216879308818),(608,144128933447737351),(611,2109600881319706279480070364274727),(612,68010194893607202269691932),(613,116561118691392),(614,702629719711604764),(615,628947897159993720095716720790),(617,100066028355638),(621,37782326446697984313835524),(622,9335025395928023670917),(623,7933032307332046069895),(628,436891499951816733),(634,12839492374438441811996),(635,1148555358832697527),(636,54431664496665),(637,4464440867097980248089),(638,572025328839942191),(639,1148538315999994056),(640,140204176163038),(642,65289853135181856356442153),(643,25691813736845591783464964),(644,490949537008263176),(647,923344037020311688),(648,311997463743336845586716901420),(654,7248584745),(655,9002970490153102155909),(656,116560447602742),(666,88859885119344624823238662),(667,4649007398023202455628),(672,1148541614534811808),(675,1139534414206214216),(677,9408852905719288570009),(684,139648446742553),(691,68010194893611054184792209),(693,2109620688964945342841769636995108),(700,309514329408709981878199107625),(704,563007134804754477),(705,76473118393303623680966832),(707,1121502420288577590),(708,100065759912069),(711,1044961021927202980),(712,1148541614467678398),(713,68726725247013),(714,38385719310238285677346822),(715,572025876515356719),(716,1026904286045216792),(718,128108474212392),(724,57179302666287),(727,572024229865472047),(732,7084238830028674629696),(734,3837359656632313847816),(738,309511306356219118164832944153),(739,436899747228942415),(742,2555883222078204565504648649318404),(743,1121464482708127808),(744,572014334059339846),(750,65289853135172510507565097),(758,9335097462319832858797),(759,1071980420131061933),(760,138003474981060),(768,12483698728),(770,648554084496121881),(771,563003834994483255),(774,614083548896263715151391432854),(789,8449631224934608576665),(791,1121520017039089871),(793,572012681704579097),(799,990910129817329860),(800,1139534415212847257),(802,7969952819826344042629),(804,9003042551046614982789),(806,5152358512251300075353120095789191),(809,16711606312),(814,10268098600),(816,139104798736604),(818,8302025744948584390816),(822,2576175536109344584606522509172806),(826,1008923422640382048),(834,37782953708079925550268453),(836,26297272815874930273992708),(840,3542180230654153236496),(841,544991083470594086),(842,14647165200672710238212),(844,16710549528),(845,314474552747727227363162275884),(847,76473561164703735578198173),(848,9408884431467107180720),(850,1139534415481471191),(851,1135024212408213609),(858,9372085506265733644373),(860,140203706269886),(861,136904768676053),(862,77078097798420454123044934),(863,213856219611140),(865,26373988358),(866,76469022671121025300242473),(867,218254266122244),(868,9335174023512558469308),(869,213858904293420),(870,222652312633348),(871,1130522268155822230),(872,224851335888900),(874,138548935098453),(876,1819489987813892140),(877,69827377356839),(878,1278037),(879,563000536124137532),(880,3099179118368118587396),(882,3350805),(884,1013431426824708302),(885,139104663568468),(886,3219739),(889,3318043),(892,3318049),(893,77077323008161510292308168),(894,8449622213886123122834),(896,563005484933062697),(899,1787976884513071108),(900,216057927548972),(901,213861052039244),(902,217707194990636),(904,222105241501740),(905,224854020571180),(909,2662705),(910,3350833),(911,1026906485068472348),(915,9187586559574310420552),(918,68722832547881),(920,3252549),(921,3318085),(924,3318087),(925,15053106167432971141196),(926,222657145061452),(927,217709342736460),(928,292766964148019217),(929,9371648620262064889941),(930,118209782169747),(931,125907840344228),(933,3318097),(934,1139536614907035805),(935,122408425141372623522463769),(936,38386715538020300755378208),(938,468429891147628585),(940,140202833862860),(942,12028209428465325760518),(943,192965498683396),(945,9408965512754483560623),(950,20937592538597162213973322437239185426),(951,8043753310768690602117),(952,1148557007831867598),(954,138548934615101),(958,1139533859148005463),(960,123155772538976),(963,68723839221796),(981,3837364167929328427081),(1002,968384431541919879),(1003,51133398310982),(1004,468425493705203782),(1007,32946770778245046251143196),(1008,38388006891177951707627582),(1010,8265145769249046364316),(1032,37781182613454676386004996),(1038,1639378990081204265),(1057,69827377741886),(1058,136903627808964),(1059,68725181653069),(1060,572010484829003831),(1061,110511187443849),(1063,51682885574678),(1065,26642915334),(1066,139102919524565),(1067,8117549265122436939909),(1068,495453138514796551),(1069,4161200150),(1070,1148557009912430812),(1072,53332421566486),(1074,1067469668241670228),(1075,114912388505734),(1076,60480119676998),(1077,977347095474798616),(1078,69826370822199),(1080,1148557009576755388),(1081,1013427027301343385),(1082,1148541614467752086),(1083,118478567699903039603539974),(1084,1121517267924459716),(1085,1121531562716569813),(1087,563009333156831302),(1089,17281992426353354334483322461829537862),(1091,35737349390365),(1093,4685860351023786680344),(1096,16711360576),(1098,2875675),(1099,106113677860892),(1101,4026982436),(1103,1139529467276009619),(1104,12953264168),(1105,10268180520),(1106,9076770979996205965335),(1107,1013430875927609497),(1108,563005484933021737),(1109,436884902009708561),(1110,139103590645948),(1111,3320765255823988736044),(1113,391853303446970393),(1114,1139529467276443805),(1115,121510330744989),(1116,1098998720098902173),(1117,574473094970082794893887996036),(1120,972894631259349149),(1121,140200551833772),(1123,123703179010133),(1124,139102985756733),(1125,8301994186211859808392),(1126,69825498669118),(1129,3837377681477190885412),(1132,900805695502098460),(1133,9002993011450579665102),(1134,631425893670504620832362832028),(1135,118207768879236),(1137,68727664812061),(1138,563003284903239712),(1139,69827377725500),(1140,1121512861085384728),(1141,571992890495352870),(1142,69827377725505),(1145,8560262144832491298952),(1146,1121531562515243221),(1147,136905708183753),(1148,4685909891719199383593),(1149,68010268680586249578455185),(1154,572010484829143110),(1156,4161200166),(1159,6778552361),(1161,1139547609352544413),(1162,468429893160960051),(1163,69823350890534),(1166,819724955532361760),(1168,1148553159809417388),(1169,68723839205408),(1170,328784215422476295),(1173,83015275585544),(1174,40878264097695863098152565068404097049),(1176,1013428677710028960),(1177,69827377856604),(1178,2454421643461020131620471066214404),(1179,1245269),(1180,59927746158624),(1182,117106310848599),(1184,563007134804615245),(1185,328793011515498503),(1186,68725651431484),(1187,563000536661000252),(1188,105565935550637),(1189,1139538264443338916),(1190,71333560125763489279221905),(1191,7674552683927042113669),(1194,12818243606),(1195,391858252256043033),(1197,123314012683421475182051360),(1198,4685896380920854224951),(1200,1135007172124975158),(1202,16711688246),(1204,3691298838),(1205,4612140912229073756182),(1207,68723839262756),(1208,328785314934104086),(1209,62870636653085369849487502),(1210,38083524775852071021019158),(1211,454903697290608665),(1212,802216581217963555740656402436),(1214,572010485164728352),(1216,55531176271910),(1217,9076811514592278274198),(1219,999917329071923353),(1220,436896997912944672),(1222,864776898751234109),(1225,140202699579488),(1226,66498890031568349148184617),(1227,1098997070764351684),(1228,292766964349378585),(1229,563003286044237856),(1231,495453139454443542),(1232,1139528367697559616),(1233,16710697024),(1234,68727664697389),(1235,1787963140617740292),(1237,4685972943763988234284),(1238,563003285440143392),(1240,698236568946338024480699547666),(1242,1139548161053663293),(1243,1044947826982125741),(1247,57180443566087),(1249,1278104),(1250,139105000005820),(1251,47834259333142),(1253,3837359656632179826705),(1254,30226466282644251840389124),(1257,105563317510208),(1259,69827377872958),(1260,116556353568855),(1261,2109620692289712716710386317246500),(1263,14647106647829904506884),(1266,125357748330601),(1267,1013431976714764495),(1268,1148541614803321039),(1269,1139540462392541341),(1270,68727664427053),(1271,4612172464368527310884),(1272,2140020493476518051844),(1274,1787959290313760772),(1275,136905708314840),(1276,1139548158973821085),(1277,4685972947612547407904),(1278,1139547611432919241),(1279,3837170492802037260324),(1281,106113677393948),(1284,572010485097603104),(1285,1148557008100319422),(1286,495453138313469993),(1289,68723839180832),(1290,8191327264458147291289),(1293,468428241007689735),(1294,391843407506776071),(1295,106113677893648),(1296,139653010940109),(1298,4648867771589467684908),(1299,4649142512057860939817),(1300,1103499020117516429),(1302,30225359324858747822686214),(1304,69827176046639),(1305,69825296998447),(1306,869299194304897169),(1307,3542180230654153293840),(1308,3320778767723590647824),(1309,436884902009765913),(1310,572010485164662857),(1311,2361444477154332344336),(1313,4685909879624235933721),(1314,981902929958609095),(1316,9076798001594171465878),(1320,222852783928976735628062687248),(1321,9408852906269715611783),(1322,9408979023552426246357),(1323,68725651152941),(1325,68725651284027),(1326,3837359656632179695633),(1329,59380406231076),(1330,468428243692281929),(1332,1480737233094692327419541605974025),(1334,563001636575420442),(1335,468429892825489444),(1336,787368252881775604444546121774),(1337,69825297129531),(1338,468429892288659533),(1340,572025876515315741),(1342,4685927893472653942809),(1344,4464472393944773500953),(1347,572025876515348512),(1348,30239925542934),(1349,57177356419077),(1352,105559626096665),(1353,292768064666279959),(1355,900819989153259574),(1359,4021840617514677665836),(1360,9408839394920943370390),(1361,125352446599209),(1362,8322211925),(1363,1819489987478298665),(1365,3173159765939943784452),(1366,314465183056012789434441646124),(1367,13221273641),(1368,19647184611749197334495236),(1369,1148553159809441964),(1370,116004651442244),(1371,136904567431383),(1372,73752887684684622807498884),(1374,572025878461554743),(1375,4686036002406316826706),(1376,1824027674583752780),(1377,14942434723934132338750),(1378,1783495277937418316),(1380,436900846203641888),(1381,436895898267099168),(1383,136903963369685),(1384,563003284902903825),(1385,563003286043754525),(1390,8191327264457543311495),(1391,69827377872990),(1394,140204712829133),(1395,1148554810553598168),(1396,3837359659931050475552),(1399,468428243826499616),(1400,2140070034720545718276),(1401,57179302780975),(1402,35737819299887),(1403,454903697760395272),(1404,143617669132005410184198504452),(1405,57181181976655),(1406,7969898751338826875013),(1409,5172623582532897679568862473322534),(1410,68727664902209),(1413,119859250946199),(1414,4021840609816753848364),(1415,436900845800595473),(1421,1148541614467260563),(1422,454911396019626025),(1423,140204712960220),(1424,139105000005852),(1425,143617669132005410184198545412),(1426,123709689569486),(1427,572025878663061551),(1433,9076770979996407218326),(1436,1842020078028251140),(1437,140204444524760),(1439,123315045737117300424278060),(1441,563003285842878496),(1442,15053011587992103034956),(1446,1148541614467653792),(1449,9187491979583754051737),(1450,1013431976714756297),(1452,1148557008100319445),(1453,563017030140936269),(1454,140202833731774),(1456,1139540462862344349),(1459,8707908163812835532964),(1460,1139534415280120018),(1461,544758906216522944908151144581),(1462,9076770979996205965462),(1463,1121518367436087446),(1464,1148554810553467081),(1466,1139547610023633106),(1467,1098997070630109389),(1468,9408960992110882447510),(1469,140202632405182),(1470,436884902143926289),(1473,9408852910118341902540),(1474,9076798002144061571207),(1476,1139547610493419735),(1477,1121530463204942039),(1480,4686035998007800373303),(1481,1139528917520589001),(1482,1139528917520195737),(1483,614083548564177273733248106641),(1488,9408852908468806017232),(1491,8302007728900203028615),(1492,972865490711134217),(1493,571992890830938160),(1494,122601385541654),(1496,571992890495352854),(1497,1736729),(1500,16711688264),(1501,139652204838937),(1504,123159530176537),(1510,4612109407376003186714),(1516,572014330972094511),(1519,68723839320096),(1521,67076786675731),(1522,19647073935790005314174980),(1523,1013398437112578076),(1525,69823350890518),(1526,38386715538020300621275180),(1527,1148541614467506348),(1528,88859885105833825941127174),(1529,79171347292193),(1531,27448221702),(1535,69827377766429),(1536,68727664771117),(1537,68725651161133),(1540,1135037413527888044),(1541,1148557009576632508),(1542,125908511531209),(1544,27204004159657838140555282),(1548,572025879535558743),(1551,423386198426525721),(1553,1013427027637182621),(1562,468428242013986823),(1568,1139538264174731440),(1569,1013431976445812881),(1570,139103322169557),(1572,544758907139085352216846139549),(1573,8449622214436684710045),(1577,66527702065188),(1579,1837521980522930254),(1582,12282175528),(1583,6778445865),(1585,3837364160231941636103),(1586,468396903651024903),(1589,139103053717710),(1591,47833654960147),(1597,1013431976714739913),(1598,88520953921552),(1599,10846928735012546469897),(1601,3320805788221507256324),(1604,563017029335531597),(1607,139652338819167),(1609,85771571437601),(1612,8191327264454791602311),(1614,123709689569425),(1616,53332622811168),(1618,1121515609998917656),(1619,37782363340203724858834988),(1621,1026920778719633462),(1623,1144037465621504206),(1624,468428242215575559),(1629,563003286044024861),(1631,8523276335),(1632,999917878961954963),(1634,14228357145),(1636,29017651170518961356374044),(1638,105565801275548),(1639,55529699688493),(1642,2555799030972009993921715719315478),(1643,990909029500002437),(1644,47832917008409),(1646,4161200169),(1649,51682885427219),(1652,8302034749398522790045),(1659,229707773003489284),(1660,436884902143983641),(1662,55531042054185),(1664,3837251556495415607321),(1665,572004985794387993),(1667,69827377856572),(1669,495453139924344905),(1672,51682885574707),(1673,55529364144169),(1675,85768417058849),(1676,2140070038020691427353),(1678,8389091364),(1679,69827176439887),(1681,69825095983177),(1683,3837359658831538552840),(1684,31435797993689342836023328),(1685,69826370871355),(1689,8389492795),(1690,563003284097843225),(1693,1819524072808636460),(1696,990910679572619397),(1700,67627347935270),(1704,222105711386670),(1705,15089828510543649062916),(1706,123155503644757),(1711,68725584339004),(1714,123709890871453),(1715,3837314625581896466439),(1717,68726725025851),(1718,68725651243044),(1720,5756068766866458976280),(1721,3689691127350883926025),(1722,436899746759057433),(1723,1139536614907257008),(1726,57177826205701),(1729,2515276312909971341079932716826660),(1734,10470228053),(1735,125354526933077),(1737,69825297096763),(1742,125354795368533),(1746,122608030015634),(1747,243207575561093124),(1748,119990352163729177172918276),(1753,16712130686),(1754,3837359658831538847752),(1757,16710631448),(1758,1121501870599700534),(1759,1121501864626929688),(1760,69823350890537),(1761,9408979022452780179613),(1762,1139544860908699805),(1765,1148557005885464733),(1766,16711688232),(1767,423386199232012295),(1773,1139521219596877924),(1775,12952453160),(1779,77078356160943122526535734),(1782,1130507972356915350),(1783,4685909879624235933725),(1785,100066027806774),(1788,1148557009912398040),(1791,1144039658134380649),(1795,1026935627428962436),(1797,1031448024491663561),(1798,1031444175731146949),(1799,436884902144081945),(1800,391853301903335431),(1807,69825095983126),(1808,25389656046391433957097478),(1811,69822679736361),(1816,55529364185129),(1820,3691323414),(1822,15301271593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae42f9808100e5 0x71c46387c90a7e 0x6ac46381ad036a 0x14fc49041ad85ce) (w 0x74c3e481b58cb6 0x6ac46382ab035a 0x50c15041ab85ce 0xc7415e87cb0642)) (q (w 0x6b63e1805b0356 0x6b43e0827d126d 0x71e66e8072835b 0x7de48482170a0d) (w 0x6b60d581c70359 0x71e3fa83091009 0xce2100c2bd0639 0xaf43e8423d809a))) (q (q (w 0xa5e125872c8487 0x6b40d582730639 0x6ac100805b0f92 0x282c01f81b48403) (w 0x604265403f8a7e 0x14fc135810b16aa 0x6d40e3803e836b 0x14fc2a58288807f)) (q (w 0x71c0688254838f 0x14fc2c88b5d01aa 0x16c10087c904ab 0x2d341f8426b835a) (w 0x6f40e38be7029e 0xa520a7c53f0926 0x198c0a789d30612 0x53e06a8073036a)))) (q (q (q (w 0x1a8c17d82010f85 0x6b43e4840f04d6 0x16d40d5807300b6 0x2c6c37e41ab80e6) (w 0x282c10e8b1e835b 0x35402d82a0836b 0x6a41b2838c837b 0x5d468e83c3153e)) (q (w 0x357c1128d6b14b6 0x18646584175857a 0x5d4386820710a6 0x5d615e82250442) (w 0x158420a8409167d 0x1d941f6831b135a 0x1c4436587130e96 0x6ba0d4c4e314b6))) (q (q (w 0x98442989f1008e 0x28fc3b283ed01ae 0x295c063870d0d96 0x138c03984730356) (w 0x138c6a4868e808f 0x9846b981ae838f 0x16a430f8c8908ae 0x138c06385a51a92)) (q (w 0x7fc0e381ff03f6 0x1cc0d5804703f6 0x93419e8d82808f 0x5bc68987550c42) (w 0x8ac14e81a8838f 0x6f43e582250442 0x18920d4c1ab00e6 0x1a1c12e857308a6))))) (q (q (q (q (w 0x11c0b789ef1ada 0x9c43e584e300e6 0x16d402d87c90352 0x6d43e8404780e6) (w 0x6ac66e82e70632 0x38f403941a980e6 0x1f2c16281a9036b 0x317c04141a9808e)) (q (w 0x20e0d48073008e 0x7dc0fe85791449 0x138c52b80d7042e 0x1f2c03981ab0d46) (w 0x11e15580470106 0xaf445484550ea9 0x6a66f387f48107 0x1e2c0c084b105c9))) (q (q (w 0x1b520c0c53f163e 0xf040c0810b1aca 0x1cc115821f0cc6 0x6060238bef0356) (w 0x11c0c081ad0295 0x11c32d81a90f9a 0x52e02388c70f92 0x1eec1a48cfd1025)) (q (w 0x71c15682bb0432 0x52c0d580730442 0x11c46387c9008e 0x231c01f87c88297) (w 0x16d40a5403f808e 0x6d201fc073007e 0xfc023810b163e 0x11c46387c90fa2)))) (q (q (q (w 0x5d41a487ea807f 0x11c01f81ab1be6 0x3594258410b80e6 0x198c3c283c10f62) (w 0x14fc0d5821f00e6 0x6ac1158175008e 0x52e01f80d500e6 0xd243dc85e30649)) (q (w 0x3540858bef0296 0x42e02381ab043e 0x42c0398083007d 0x2c0a085c0730b6a) (w 0xba418a8365194e 0x63c207841305ce 0x14fc32d82250442 0x6ac039810b007e))) (q (q (w 0x42c10787c5008e 0x1cc2da8073008e 0x95201fc047044e 0xfc46387c9029e) (w 0x171201fc7c7008e 0x5bc2b540478442 0x5240238a3a8217 0x11fc06d8954808f)) (q (w 0xfc222865b06fe 0x53e1ff896e8297 0xd841c3892b1541 0x60602a8a6882eb) (w 0x1f020d4c733001d 0x7f447288af05d2 0x284c18f84630f8a 0x2fca0d5c2bd1246)))))) (q (q (q (q (q (w 0x1f440d58d17129e 0x3cc1bd800b07ba 0x11fc5c283fd10ce 0x111432d848d0806) (w 0x106c0f941ad807e 0x1e543cc87a5036b 0x6b601f8b59035a 0xb0c65d84eb07c1)) (q (w 0x1f0c0d687ca837b 0x108c0608180835b 0x75436c41c78812 0x354470783231136) (w 0x33457a80c10d9a 0x1fd440989430496 0x297410841f38292 0x239468e8d330afa))) (q (q (w 0x2a5c3f5830102ee 0x248c69a81fd1426 0x30410941f78292 0x5240f981f7019a) (w 0xfc5ac87cb0d46 0x2d6401f41ad835a 0x1542de41f38fa2 0xfc4c3879080ab)) (q (w 0x6f60a181bc83ef 0xe320fdc3530be1 0x12dc2b041ff80a2 0x6b60d687c28403) (w 0x122408c88c11489 0xb9c35e868e8233 0x13ac1648d17063e 0x300c15b8af0841f)))) (q (q (q (w 0x1fa412580d3018a 0x1f2c3d484eb041e 0x36c1b081190fa2 0x6b42448a4908f6) (w 0xfc5ac84450cb6 0x1e0c50f80a6841f 0x904450879100aa 0x23c099405586c2)) (q (w 0xecc585808f8a2e 0x1adc35c867d0bf6 0x121406d885b05ce 0xb543e087c500aa) (w 0x2acc0e6803f088a 0x12344e140558cb6 0xfc02a87c10296 0xb9c42d84d280ab))) (q (q (w 0x19f41f786b701e6 0x36c522811902f2 0x29244db847b007a 0x72c02a84a90912) (w 0x83c1208ab30f96 0xf601f84450cb6 0xf40d6801704b5 0xb3c4a64055807e)) (q (w 0x10dc18780cb11b2 0x16342c785fb0c56 0x178c0bd823b0c1e 0xfc2d589e50ca2) (w 0x196c55981cb0482 0x19f44aa86b6814f 0x11ec65580db148a 0x122400b8a4903d6))))) (q (q (q (q (w 0x196c02a8ab3014e 0xf401f85ab088a 0x464065871e807b 0x122400b847b0b32) (w 0x15601f84450cb6 0x71c29b80950421 0x111432d86a308ce 0xc8c18f81fd007e)) (q (w 0x239415e84631426 0x1f1401f89870f22 0x7cc01f89870836 0x2a7c699414b807a) (w 0x9ec3e14179838a 0x1f2c01e814b02f7 0x6b626a845c8297 0x1e04203803f0ac2))) (q (q (w 0x1c41d1843306b2 0x33040058119069a 0x12a42448b8508f6 0x261c222865b0296) (w 0x8a2038c03d007e 0x16b4053830f02ee 0x1a8c353867500aa 0x99401f898716b2)) (q (w 0x2ae201ec071007a 0x252445080558b12 0x1a841f984251812 0x27a4359867f0c02) (w 0x1bec25d83550bf6 0x21d401c8b59088a 0x1c632d825f090e 0x2ae4043806b0155)))) (q (q (q (w 0x261c300823b02ca 0x1c418688c30612 0xff41aa84bb00be 0x196c12f8a5310ce) (w 0x111437d89e90a1a 0xfc01e84870072 0x1ae3288648807b 0x13ec39f802b0d29)) (q (w 0x239423180c10812 0x25c4066892d02ea 0x114432d82bd0292 0xf42df803f088a) (w 0xefc3e040718f86 0x1f1401e85bf007a 0xf425984d2810f 0x216c43487f2814f))) (q (q (w 0x140435b85f305ce 0x3cc005851f0c52 0x36c1b08119014e 0x29245c2847b0b6a) (w 0x196c0438489002e 0x21e01f803d088a 0x261c0f980710f21 0x1c63e2803f010e)) (q (w 0x1ea409082d5011d 0xfc3c880cb039a 0x19f42fd83b3054a 0x2acc18484f70d72) (w 0xfc4c3865b00e2 0x14143d74071810e 0x14143d0408f8f72 0x23c0658797014f))))))) (q (q (q (q (q (q (w 0x23c23084f6811f 0x2c08c834d05ca 0x5c5c2847b1982 0x21c4c380710912) (w 0x2d6401e84450cb6 0x1cd2038c7cb007e 0x101c2b6408f8dca 0x1640848a81026e)) (q (w 0x2ac0fb80868157 0x21d406d8487007a 0xfc32d825f06c2 0x1c401c87c500e2) (w 0x2b9401f403d807e 0x15142a183b30fa2 0x383407d4071807a 0x2e5c3b788de810f))) (q (q (w 0x25463e87830f52 0x15142918663037a 0xfc246803d0a86 0x1f0c01e853f0f96) (w 0x6d43cf409580e2 0x1c43e080950f2e 0x6aa04ac03d0a7e 0xe0420d87cb1592)) (q (w 0x148c04a87c30202 0x256038803d0a7e 0x2b410d81bf0c29 0xd2c04a40ab8062) (w 0x3ee4c9803c81e7 0x287c04580ab0a1d 0x1ea43c1842f0482 0x3ec07980cb161e)))) (q (q (q (w 0x150c1d98523012a 0xdc404ac03d0a8a 0x7f42048a508157 0xc8c509855f1336) (w 0x1f0c15e841b1c1e 0x150c1d983b50a7e 0x2c3c08080710a8a 0x1f2c055803d0a46)) (q (w 0x25413d803d0a7e 0xaf45538322812b 0x1cf43b2881d0f86 0x150c1d983b50e16) (w 0x13642af84090a8a 0xf429180950ab6 0x1d8c16740ab80e2 0x2ddc62483d10c52))) (q (q (w 0x1ea4079c15508ba 0xfc222865b091a 0xe042a285430766 0x13542af840715a6) (w 0x3ee01e85230ab6 0x27403e81fb0615 0x56404580ad0062 0x1e3c3bf82450a1e)) (q (w 0x104426a80ab01f6 0x157c2ad8ad3080e 0xecc291865b007e 0xe0401e85450a86) (w 0x1f3203ec071012a 0x345c2ee8517010e 0xecc24687c3057a 0x2ac20d87968157))))) (q (q (q (q (w 0x145c1e480f28157 0x25145e68328815b 0x49414b82b30aae 0x1f0416484eb073a) (w 0x1234056827d0f52 0x148c01f84450cb6 0x15142a183b3076a 0x2542df8381007a)) (q (w 0x1f405587910626 0x2542df853f00e2 0xfc01e85450a86 0x1c401587cc80fb) (w 0x156c06084d5010e 0x148c01f8971019a 0x1f401e85430a8a 0x2a2015c0950b7e))) (q (q (w 0x22c28b803110ae 0x1e0c3d4842f048a 0xecc09b813d1522 0x1f4587802b0202) (w 0x150c2a28523007e 0x1f2c04a8381007a 0x1e62015c03d0a7e 0x23ca03ec7a51726)) (q (w 0x12343e284a900f2 0x15142a183b3007e 0x1e63c8802b007a 0x21e12c8505101d) (w 0x21c045cad30f61 0x15142a183b30a46 0xfc246802b007a 0x21e038802b0ff2)))) (q (q (q (w 0x1f3204ac2bd1319 0x123404382dd0a0a 0xb4a054c071007e 0x16e43d7816f09d6) (w 0x230401584510152 0x150c1d9848d010e 0x1c401f803d0a8a 0x1f400b80a6810f)) (q (w 0xecc01587990912 0xfc01e85450a86 0x21e03c80870f2e 0x111432d80ad0115) (w 0x15142a183b30a46 0xfc246802b007a 0x29e2ee87cc8117 0xb244b08c5f0f71))) (q (q (w 0xb74460827d014e 0x2b9403c80710116 0x150c1d98087091a 0x16d401f803d0a8a) (w 0x145c31f407180f2 0x1e842ee82c90f1e 0x122403e8079002e 0xac0388799068a)) (q (w 0xf42a285430766 0x1c603c85b5007e 0x44203cc02b0f89 0x1d4214839b08f2) (w 0x1e41a288c11926 0x150c1d9803f091a 0x1e4409b803d0a8a 0x6b42ad407180e2)))))) (q (q (q (q (q (w 0xecc1a284890a46 0xfc01e85450a86 0x1224460407980f2 0xecc09e87c50f52) (w 0x1c403c85450a86 0x1f2c015803d007e 0x2082015c03d0a7e 0xa43cd403d8e86)) (q (w 0x1c601587d28053 0x228c233888b0cb9 0xc8203cc0710f22 0x1cf45568d3b1466) (w 0x18841b58c6280fb 0x2fdc22a81d504c6 0x156c03e82b90646 0x28242af84090756))) (q (q (w 0x1e43e3407d9596 0xb6451a40799766 0x1f445ff87a8810f 0x29e17781b68117) (w 0x315a054c85917ed 0x2ae296855107c6 0x362fa800d18ad 0xc5c30e84c71a91)) (q (w 0x155400686b10d56 0x1d42006c0ab00fa 0x2ae293840d0aa6 0x2b61c5823d071d) (w 0xdac07f83391569 0x149c05580ad06c2 0x2ae51e80c70a46 0x1cfc55383a710a5)))) (q (q (q (w 0x214c37740ad8e7a 0x131418c8113074e 0x2b421e8671119a 0x1f45398557081a) (w 0x340638a3d0156 0x1f60b788d2801b 0x1c4091800d00f1 0x8c2006c7c10cbe)) (q (w 0x347c2fa83650c32 0x2b613e87c28157 0x1f1449b800d0f82 0x222c038400d8dba) (w 0x34079c46701a2 0x1ad4456883881f7 0x3fe41e88070d8a 0x21e3e180870f05))) (q (q (w 0x5a4368818d0471 0x138426b8bed18ae 0x13442986f68233 0x10245748391029a) (w 0x6dc22a89cb0232 0x3fc06b80d1018e 0x119c26a84e301f6 0x48c00680790056)) (q (w 0x1aa405483aa809b 0x2a651e85570a4e 0x136c408802d12d1 0x239c0f080bf0cda) (w 0x104419880a8817f 0x21c3e840a99396 0x119c0db82e70152 0x31c06b80bf00e2))))) (q (q (q (q (w 0x3cc0388e2700fa 0x1f140068079009a 0xf9a006c7c70dba 0x5b454f87330686) (w 0x207468e8d130ed2 0x7141268d33056a 0x13626c84e70cd6 0xd6c5c48499126d)) (q (w 0x17d4358407d8f9e 0x102c1d940878a5a 0x185c30786390bfe 0xd6c35d87c68153) (w 0x5f203ec7cf00fa 0x2fe20c885d088e 0x169a063c35b1711 0x2b3c3e340f3924a))) (q (q (w 0x1f3c07fc4d501f7 0x1f43e8811989c6 0x48648787cc80fb 0x49640f80bf1041) (w 0x18e44a5801f0b15 0x2abc43c401f9642 0x1f4448987c6827b 0x7420a5c1190f9e)) (q (w 0x333431c867b0bda 0x206c36485c11642 0x207a0acc495159e 0x1aea0acc159159e) (w 0xc4c0ac41658b82 0x1354567833e82b3 0x23a415d8e3082eb 0x5d4080813d0f66)))) (q (q (q (w 0x1f426a814b02b2 0x7a0a5c7cf0232 0x7e32385c10bbe 0x191c6e281cb1b1e) (w 0x243a0acc7d109aa 0x1f020acc15908aa 0x17041be81759b82 0x125405f8b89050a)) (q (w 0x1f440ac849909aa 0xa146e081f482b3 0x67c05f803d1b1a 0x1f3c0a5845102b2) (w 0xf626a807d0232 0x2c9403ec3d70371 0x52e3178b530233 0xecc2158b53126d))) (q (q (w 0x13543e5862f07b6 0x1f2a07fc0ff007a 0x18143c84159807a 0x1f41d9842d057a) (w 0x1f4424884d50c5e 0x13540a5815901fe 0xaf448e417d82b2 0x2e842b781370fa6)) (q (w 0x1f41d986530856 0x5640be84910c5e 0x3fe26a80ff0fa2 0x744301823f0bdd) (w 0x1a5c66682470cf6 0xecc2f2842b060a 0xf6c05f86470c5e 0x15944f3811882b3)))))))) (q (q (q (q (q (q (q (w 0x3ea08cc4910a7e 0x5f607f84d51b1a 0xcbc48781651059 0x59640c8879051a) (w 0xdd20c6c31302b1 0x15bc09b831f05de 0x18bc03e83b30856 0x5940c687750932)) (q (w 0x6345678820831b 0x46614681650232 0x13220b2c0d50f6d 0xecc3e8842b09de) (w 0x1354317807d02b2 0xa340b284990626 0x135407f817d0232 0x1fea01ec7cf007a))) (q (q (w 0x147443240ff9226 0x3fc5b089130baa 0x31c01e868309aa 0x3fc56787b281ff) (w 0x33f43e640ff89aa 0x173c06380ff0233 0x1704233803d0d06 0x32c3cd40ff9712)) (q (w 0x5942728d5482cb 0x3fe26a80ff159e 0x5963ff84e31009 0x1e7a0bec4e31aa9) (w 0x5943fd418d9782 0x6ae19a87ca82cb 0x206c53e827f03dd 0x195c4fb88190f36)))) (q (q (q (w 0x3fc01e81651b9a 0x26c0be84d5159e 0x26e26a8acf01fe 0x2a659085df0151) (w 0x206c53e827f0fd9 0x7c08c40ff994a 0x7c07f8dcd023a 0x173c3e1811d1b9a)) (q (w 0x2b3c01e84670d06 0x2b3c0d5809b09aa 0x2324718409b89aa 0x4f409240ff8a3a) (w 0x47400f883901a2 0x135434180bf100e 0x37344034119807a 0xf426a8119017e))) (q (q (w 0x370c56780288233 0x191c08c87970f4e 0x2b3a014c03d09aa 0xdac1d7411989aa) (w 0x46419a411d86ca 0x1f3c3e5809b0052 0x26e33c80a88053 0x116a054c0cd0685)) (q (w 0x1e6a08cc5390a7a 0x161c03f41259ae2 0x3314092413d8082 0x2b3c01e813d0fa2) (w 0xecc215856f02ba 0xa4248862f00fa 0xf43e184d50f9e 0x1f6249817e8053))))) (q (q (q (q (w 0x496014828d0f9d 0x17043f480ff1001 0x2b3c0b28b89050a 0xa2c24c84d5024a) (w 0x49601e80290f9e 0x1f4404a8e311b79 0x135455b81591002 0x4940a5828d0516)) (q (w 0x135401e80290f9e 0xad4163870c8053 0x15842068ac4807b 0x4964a186c70ab6) (w 0x6c209ec9f50079 0x15145bd414b947e 0x123c241808c82b3 0x31045228582811b))) (q (q (w 0x3b20aec48f0d4a 0x3b612580c501a6 0xd1c3a3806f03e1 0x124c5d341658b86) (w 0x30c46683aa82fb 0x6c2061c14905de 0x4620bfc18b03ce 0x4664c3853d0dd2)) (q (w 0x1f0a0d5c2bb1bdd 0x9ba0d6c7cf1b9a 0x215428a83b3114a 0x92c32b8837159e) (w 0x6d63e7848b088a 0x6de0c789771771 0x145471c88a50765 0x6dc3d280ff10aa)))) (q (q (q (w 0x122c2228657036a 0x3fe0d6818f0f9e 0x7920dac18f12ed 0x1e9c71882b5073e) (w 0x2ee407f87cd036a 0x6b43e785c10b56 0x1e84068881a81ff 0x3443198820836b)) (q (w 0x6e667e879a836f 0x6b407f81b5036e 0x3fe3e785c11772 0x3fe07f89650f9d) (w 0x208409281031c71 0x2ee406880cd0182 0x3fc4b287910d76 0x3fe3e781ad0052))) (q (q (w 0x4964168a7d1065 0x2b3c2b1805516dd 0x192c245844500be 0x1fc4092879e80ab) (w 0x2ecc02ac27f00aa 0x6e43d041258b82 0x2ee42e08055024a 0x49635d8bb280ab)) (q (w 0x1e6c55b8cfd0f41 0x15435d81250f3e 0x6b43e78bb901fe 0x10643b840558f86) (w 0x236c2c48b7881ff 0x13fc32584451572 0x122c4fb827f0916 0xbdc3e780550cae)))))) (q (q (q (q (q (w 0x56413b8b7880ab 0x15602a87c282b3 0x6d640a88ed1025 0x245a0dbc3411065) (w 0x290c3668d510326 0x1fd44a180cd0182 0x6d43e988ed0292 0x6d624580c70ca6)) (q (w 0x1f1c6ba840d0185 0x194c29082ef010e 0x6d45dd81b507aa 0x31c5c581b6810f) (w 0x30e1ad848b0c96 0x30c06384910319 0x23b45dd40c7810e 0x21c06180c70fa2))) (q (q (w 0x6ec3e240878f22 0xde432681a101b6 0xa404383130cae 0x1543e7848b0a9a) (w 0x31e01483408187 0x31a0c6cc650d99 0x25c2061c0550186 0x1ef41e78b6d01b6)) (q (w 0x192c06188150196 0x21c32b84450916 0x1540a480290f9e 0x244c3db40879766) (w 0xd040658c450f9e 0x30e04380550052 0x11443e7850d01f5 0x21c06188330ab2)))) (q (q (q (w 0x236a043c7911766 0x13fc1ad828f02b2 0x1114245864b0d76 0x1540438bb30626) (w 0x1f2a02ac7910f9e 0x172c09240878072 0x1563c887cf00aa 0x224414281750fa5)) (q (w 0x33f440040c3851a 0x3ee67e87f2818f 0xa2c4008aaf1089 0x1f340b78786824b) (w 0x5663e0824b0fa2 0x1aec07f835b024a 0x30c27f8b3b050a 0x31c3fd40ff8932))) (q (q (w 0x206a063c28b0ff2 0x23742f980811b3a 0xecc1e5851b1816 0x195c3238419017e) (w 0x1f42040c4ff1676 0xa2c04087cd0e02 0xa3459d80ff018e 0x1faa040c4990186)) (q (w 0x30c1468b3b01f6 0x3fc04087c70932 0x5643e14081850a 0x30c59d828d050a) (w 0x12641458081092a 0xa601487cf00aa 0x14bc421846b0339 0x3941258cd480ab))))) (q (q (q (q (w 0x2fe5f18af88103 0xeba061c1470981 0x38442af8d23081a 0x31e0a489890a56) (w 0x1a3207dcdcb10e1 0x3fe33588e70fbe 0x31ea092c2eb1561 0x1d0469d41598a1a)) (q (w 0x16c41684175863e 0x6d60a480c102de 0x1bac07dc51901f5 0xa7417041b788a2) (w 0x138c06b82bd128e 0x15bc29d8c9c8373 0xc404e41bf8ad2 0xb7c0f4808912e6))) (q (q (w 0x310a018c135025e 0x57c24f89310eb2 0x3c425380608113 0x100400c80070ca2) (w 0x23ec0ab83ad0762 0x2012003c873093e 0x20da00cc7a50516 0x1e9a030c7a505ba)) (q (w 0x333c457409d850a 0x139c165415f8496 0x7460ef8798838f 0x1f220efc3950f29) (w 0x224406741e58052 0x320a067c24b1512 0x7a627385510132 0x6e20f5c59313dd)))) (q (q (q (w 0x23941d541b98496 0x3941b18b4303df 0x6b468181e483e3 0x14645d68a5483e7) (w 0x39406583670f52 0x7cc3e987d103ca 0x20842578df883eb 0x36cc0fa41f7903e)) (q (w 0x404014838103ee 0x7d63e781f306b6 0x18d406588b50f79 0x20f440a84a111ee) (w 0x23dc3e241f78f9e 0x7dc107c65503f7 0x7cc0fa87c70f9e 0x250c05781f083eb))) (q (q (w 0x1f2c0d681e50292 0x71c1ee815e83e3 0x18d4176845f116e 0xac45a187bd1072) (w 0x128400b88f717be 0x20cc40a81490196 0x1f3c32581e5035a 0x1f3c0f8820f03e2)) (q (w 0x57e0f981f50f8e 0x70204dc09b1641 0x72c119819b030a 0x227c4fc80670016) (w 0x1f020c2c01709ba 0x340c3e9415f82be 0x794325849d15ce 0x1f1c0d687cf06b6))))))) (q (q (q (q (q (q (w 0x1f3c32987c102be 0x320c23b415f81a2 0x139c4cd80cd0182 0x323a0cdc52b12fa) (w 0x22cc3e041ad8052 0xb420e0c15f03ca 0x5c41c41c78182 0x2ee414741cb902a)) (q (w 0x57c08087cf0382 0x7c63e7827f0383 0x14644f582db003d 0x1f0a00fc5df0f9e) (w 0x49418f41f183e2 0x49615d8999019a 0x170400f887b0f6d 0x1f3c0e0865902be))) (q (q (w 0x37c07181250f9a 0x57c0f880c712e2 0x5bc0e3412583ca 0x7c40af85b7024a) (w 0x142c0a8846c824b 0x49409b87cb093a 0x7940f880c70f9e 0x37c07183b8824b)) (q (w 0x14c407f40df92e2 0x37c09d8c1f0a5e 0x114409287d1057a 0x57c0f880c706ce) (w 0x1f3c4d180c783ca 0x32615d80c881bf 0x27f4407801f0f61 0x1f3c0e0865902be)))) (q (q (q (w 0xeac2fa8c18824b 0x266c06684e71672 0x14ac0a4819b12fa 0x31c0da81248277) (w 0x7940af80df0192 0x37c0f2813b0fa2 0x19644fe87c48193 0x49606387cf0382)) (q (w 0x5c2e0887b1019 0x12842ee413b8e4e 0x16c406f82bd0f8a 0x1964063813b02be) (w 0x32409287d10382 0x7ba063cbb30f9e 0x3340dd80c99672 0x1ef400f883d1686))) (q (q (w 0x31c41c89890196 0x7940af81f10292 0x1ea400f87d081bf 0x6dc3dc401f82be) (w 0x7e0e0801f106e 0x6ec06689890191 0x2082064c1491686 0x7a06fc0c701be)) (q (w 0x57c0f880c90196 0x7e3e380df03ca 0x35440b58cf71a25 0x62c0c880cd0d9a) (w 0x16400f89810182 0x7940af85b703e2 0x20e447a8832803f 0x11643e640c99042))))) (q (q (q (q (w 0x196406380c90f96 0x3263e7801f0382 0x1f1a06fc2050b4d 0x56c0df40c98192) (w 0x143457b822b0f06 0x7c43e587a9093a 0x1f4c3e7815f00b2 0x31c06480cb0f8e)) (q (w 0x19640fd80d1003e 0x3443e387cf0382 0x31e1258e20803f 0xa43e4852b12b9) (w 0x1f3c00f8dba8193 0xa1406487c0824b 0x1f4c3e7801f0f22 0x7c3c840c9824a))) (q (q (w 0x57e1ba87ce82b7 0x56a0b5c54f1105 0x1f3a0c8c7cf051a 0x33e01487c9019e) (w 0x56c2528b3b0f99 0x1f02064c0c90f9e 0x56c14280c9163a 0x6443e780290f92)) (q (w 0x18440940c98f8e 0x18c40c2878e80c3 0x1e643d386670356 0x1f3c325835b051a) (w 0x61609287d1003e 0x66e14686530f29 0x6163e7801f030a 0x6140928abd0fa5)))) (q (q (q (w 0x32400f886b035a 0x1f1c00f87cf0336 0x2b9c325879a830b 0x1f3c1ad8185051a) (w 0x61600f80c910d6 0x1e944fe8659051d 0x1f3c5dc801f0f32 0x18c44da8e308337)) (q (w 0x172c33381ab8a3a 0x2ee40e880190b72 0x6600f886b0f9e 0x1f2406488f90395) (w 0x27f20d6c1850052 0x6b46e088150356 0x66c3e7864b0032 0x663e880c9030a))) (q (q (w 0x640c2815f0335 0x37043d340198192 0x16e20afc01f0f2e 0x1f3c5dc815f18be) (w 0x370471881ca82bf 0x36fa0afc15f057a 0xa140ef419b9772 0x6ac2d885dc8357)) (q (w 0x57c0cd82bd02b6 0x32443587cf0032 0x1f1200cc185003e 0x192c00c815f96e2) (w 0x7c064886b0f9e 0xdd40ad40198f8e 0x33c6e087d28193 0x33e0c887cf0192)))))) (q (q (q (q (q (w 0xa43e48b1d0f99 0x33c59d80c90322 0x1f3c00c87cb093a 0x6165ba87ce8193) (w 0x1f4415e866b027d 0x1e9c43d8635030a 0x192c146835b0f2e 0x2ee400f87cb093a)) (q (w 0x147409d413f8f9e 0x2da423286350baa 0x1f2c24e87d10a16 0x72a09dc13f0f9e) (w 0x4fc0c7824b11d6 0x4ec09282bd1c62 0x57c0648019027e 0x643e5849d0c96))) (q (q (w 0x1e5200cc7cf0192 0x641ba87990282 0x1f1c3e7801f0192 0x12ac3328b528033) (w 0xda434481248193 0x640c8843b01ae 0x1f3c34c80290f92 0x14ec06440d7803e)) (q (w 0x35940ab84ab0ad2 0x1fda064c1570a82 0xaf43e788e7013a 0x7c3e48aa509c6) (w 0x35c0dc80190052 0x6401487c9154a 0x1fac25687f2813b 0x49404e81b9050a)))) (q (q (q (w 0x56c3e580d70f9e 0x6401487c9154a 0x38c4429803c813b 0x27421d8b271b9e) (w 0x14ac00c8aa50322 0x1fa401487c90f96 0x7c06b8bb908e2 0x289c6df41258f9e)) (q (w 0x645528191024a 0x1f243e780d71772 0xa7404e8029003e 0x6455287cb013a) (w 0x32200fc0290f92 0x7c06786dd0956 0x663e7801902b6 0x216c08a89f50ddd))) (q (q (w 0x7e4179829f0a4e 0x32c44d80110ce6 0x2b0200fc24b0182 0x12c1c7402983c6) (w 0xec3da409d86d6 0x28944d340c98f76 0x92c2398c030e1a 0x35e17a87fc819f)) (q (w 0x169203fc07f103d 0x20a2017c5a3005e 0x311403f40d781ae 0x277c1c6412581ae) (w 0x25e209dc9cd0e7e 0x1a6a042c105010a 0x4ec31184731806 0x32c1338d531992))))) (q (q (q (q (w 0x78c39f83ab019a 0xd9c2d9811f1a46 0x1f42082c01918de 0x1c400c40418082) (w 0x1f2209fc7c90277 0x2aac1c6414180e2 0x34403f415b8212 0x616608868482bf)) (q (w 0x64616385d91a0d 0x15343e18a0300bd 0x34cc3ef84728337 0x6b605c87ca8357) (w 0xfdc635809b0c05 0x10942ef860f0c2e 0x2842ad409b8c9e 0x2bc36383ab158a))) (q (q (w 0x3345778d290182 0x16cc12585731436 0x77444d41b58032 0x216c1798af902e6) (w 0x6d406680c10206 0x92c2d98bd90ae6 0x1e404d87cd0032 0x1f0c3e487cb0482)) (q (w 0x26e35180190fa2 0x26e04d8ddf0f85 0x1041248c4502bd 0x4fc3e1809b0f92) (w 0x26e15a801e8083 0x2f640afc24b1a31 0x26c0f0824b0b66 0x17d425e41b58032)))) (q (q (q (w 0x11cc43682510786 0x3440af82b51a66 0x2f640f080cb036a 0x377c00c85b30496) (w 0xdac01440418082 0x1c440ce86cd1086 0xef411a40298b66 0x4720dac40d11ca)) (q (w 0x275c56f8af30a4e 0x16cc33581b50bee 0x6140bc41b78032 0x3474699847309b2) (w 0x27340ff4185849a 0x300426c811d0e7e 0x3340688d1f0322 0x16cc33581b50182))) (q (q (w 0x6dc0c280290032 0x30406680d11a3e 0x642d9866b036a 0x4fc02087c28053) (w 0x79c1788cf88083 0x290c4a183e8836b 0x6d40a480c1019a 0xd0a0dbc0190b66)) (q (w 0x349c0ad89350e66 0x383c0c082eb1a76 0x30406680d11476 0x6dc2d981b50292) (w 0x9c4bc41b98032 0x1ccc366805106d6 0xabc6a880518e1a 0x30406680d10372))))))))) (q (q (q (q (q (q (q (q (w 0x642d981b50292 0x16941c389fa8373 0x1b0c381819917e2 0x12e00c85b30096) (w 0x188402584690211 0x76c51d81d504c6 0x3340db81b90572 0x16cc0da81490182)) (q (w 0xfa4549404b8032 0x2f641778bb1041a 0x66606080cd0496 0x1b340dbc36b12f1) (w 0x60449a81b98e66 0xc8c27e82eb1a76 0x4520c0c5b3063e 0x29cc339829f0986))) (q (q (w 0x1c5c3768709049a 0x105a0ddc31d045a 0xe344bc83330ba2 0x1d2c366836b013a) (w 0x79c0dd409d8e66 0x41c04e8d3b063a 0x642d98181028a 0x30406580cd01a2)) (q (w 0x16cc0288710837f 0x79c27e832080a3 0x70600c85b300a2 0x29940ca875f0a65) (w 0x1ab430c86711a92 0x2746a885f70d62 0x7040a28107062e 0x642d981bf055e)))) (q (q (q (w 0x12c06080cd01a2 0x6fe15781c0832b 0x1aa41e384c50239 0x44c2d28385070e) (w 0x42427a8c7f17e2 0x3bc3ad87030dde 0x16cc05786c30d8e 0x32c06680d10032)) (q (w 0xdac079411d8182 0x18743108623023a 0x24e40ea81d904c6 0x16cc0cc81db0646) (w 0x6415c81c3038a 0x1f44220841a81e7 0x3440ca80f30f92 0x142025c0410096))) (q (q (w 0x34ea028c20b150e 0x51408381bb013a 0x34410585b300a2 0x30406580cd057a) (w 0x117a028c0190172 0x1114243845d1452 0x1ea409787c7013b 0x4dc18983810836)) (q (w 0x1440e98a130f92 0x239c26a80d10d06 0x10402580cb057a 0x92c57a8b228083) (w 0x106020813e8097 0x2012028c77d1061 0x14403f803b0492 0x213c2fa837281e7))))) (q (q (q (q (w 0x16cc29580971a16 0x47600c8d2318de 0x47408280f30031 0x6403685b300b6) (w 0x3ce22487f480db 0x4be00c81bf0301 0x314c3118085138d 0x24e419181d504c6)) (q (w 0x334637812f0572 0x16cc02d811d020a 0x1a42097c01906ce 0x213c1c6838f0a62) (w 0x4bc0a28103020e 0x16cc691806d023a 0x1db2036c01906ce 0x267c579843f14ca))) (q (q (w 0x336427c8957109e 0x31bc1b385b301ca 0x37c3b641078032 0x267c30f843f07d6) (w 0xd9c2d9884f138e 0x21da06fc01918de 0x37c07180850d86 0xd9c03680cd020e)) (q (w 0x10400c85b300b6 0x2a438d822e8083 0x56c20883a7004e 0x25c4693820101de) (w 0x16cc06e805902fe 0x52a036c0190156 0x12fc31240a993e2 0x6c42d0859f0d56)))) (q (q (q (w 0x1b0c0018717045e 0x19cc12680d106d6 0x334060817f0152 0xe00c85b300b2) (w 0x1afc38e822f074d 0x344c4bc872f0e6a 0xc54085531b26 0x1b40a380a9049a)) (q (w 0x32c06680d10052 0x37402c817f0182 0x6e2001c0190b66 0x16cc4f8871112ee) (w 0x33406880590032 0x4943e540298182 0xe00180d10fa2 0x1da435f8733036d))) (q (q (w 0x11cc689881d0eca 0xa41268003056a 0x5fc06080cd01a2 0xe00c85b300b2) (w 0x18744bc85a114e1 0x1b0c13187350e4a 0x6bc53181d7015e 0x5a42848d0118ca)) (q (w 0x3340688003038a 0x16cc02c817f01ba 0x225408a40038032 0xa7c2fa84c30a66) (w 0xbac3398d2b1c1e 0x1b6157824d14e6 0xa40b482251a01 0x16cc0bf800300da)))))) (q (q (q (q (q (w 0x30406580590032 0xe02080190282 0x51403f8ce90999 0x1dc02880cb026e) (w 0x14ac1d58105146e 0x148c203805b1a46 0xdbc15183b701fa 0x641b385b31502)) (q (w 0x3342e680848053 0xdbc1db802901be 0xd9c151805b1502 0x642d980410006) (w 0x69c5d540038f22 0xfe413640298572 0x10612582f31a3a 0x226c10680a7021d))) (q (q (w 0xaf41778beb14f2 0x22bc2a88a8680a3 0x19ac68f84d9155a 0x1b62b9858080b3) (w 0x78c08f80eb05ad 0x642d98d2306ce 0x186c3d5831080ef 0x27b40b887d90c32)) (q (w 0x26fc44d80e71806 0x642d983670496 0x1b1c0494085858e 0xea45ef831d018e) (w 0x25bc0088be5008a 0x16c12589bf15ea 0x11615e80190b66 0x16469d812b01fd)))) (q (q (q (w 0x348c473820b0e7a 0x16c1b3811f03c6 0x16615e80190b66 0x271c4a287d902d5) (w 0x16cc02d8367109e 0x5ac68840938032 0x43c5168d6d014f 0x642d9805b06ce)) (q (w 0xe2a054c093016a 0x31e20684e70dbe 0x37633589a51209 0x47c691812701fd) (w 0xaf400c85b300b6 0x21423a89ec81bf 0x1a4a042c3670496 0x19ac00c8a310db6))) (q (q (w 0x16fc026847281c7 0x2c9c388804d8032 0x39e00c85bf00b6 0x5e402b817f115d) (w 0x642df81e3021a 0x5bc68e869a81fb 0x78c39e80e701fa 0x16fc02d8d23023e)) (q (w 0x2d12073c3670032 0x16c586800f10fe 0x1c4c39a83670032 0xe3c1648388801f) (w 0x103427380c70716 0x16fc38886f9001e 0x6a207ec3670032 0x207454f876906de))))) (q (q (q (q (w 0x11cc69987d90fae 0xd9c00c85bf00b6 0x37402b810c820b 0x78c073806d0522) (w 0x16fc02d8d23023e 0xc72036c3670032 0x2da06ec22115e6 0x1f643b9868f0bf2)) (q (w 0x4140078713074a 0x1b41b380190b7e 0x344c19d8cf6801f 0x3e007890f1302) (w 0x208a036c6211229 0x1fc40c40b781ae 0x20e4015882481af 0x1f0411b87c281cf))) (q (q (w 0x35e06880d6820b 0x41e3ff827b0fe1 0x35444578ac1072d 0x4561498018821b) (w 0x1ea208ec0030f89 0x1f1c2228489116a 0x47608e80d10196 0x8da082c1050031)) (q (w 0x1f043e180190006 0x49e1898298824b 0x5cc0af8261003d 0x16b42b98a1b05c6) (w 0x7e00c824b0406 0x5c00c81410f9a 0x41600181050f8a 0x45400f82d91bb5)))) (q (q (q (w 0xc3e281050306 0x7e09280190282 0x7a082c0171049 0x12a00fc0190236) (w 0x2fac014831f055e 0x2bbc17c402985de 0x35440ba404b8ae6 0x5240668028822b)) (q (w 0x42408a805c8053 0x1b0c07786cd0dae 0x30400b8825004e 0xa40a481b5019a) (w 0x9e00c803b1016 0x202c01385ad0209 0x2022013c0190076 0x852014c80b154a))) (q (q (w 0x47400f8003004e 0xae4157815e804f 0x57a02ec24b15ea 0xc7c44d81d505d2) (w 0x2bd40a4805d0646 0x3ec415405d8496 0x3cc01d864f0192 0x32600c80cb00ba)) (q (w 0x324077c03f0501 0x7c00c811d004e 0x7c3318126804f 0x203200fc019004e) (w 0x35c04387f90a8e 0x231c01d807e804f 0x64013832b016e 0x7c22087ca804f))))))) (q (q (q (q (q (q (w 0x340c3e4407f81a2 0x126c2ce832c810f 0xa1c3ae8534816f 0x2da446087030e6e) (w 0x8c05b88250d86 0x227c20280670016 0x32c40b87b50936 0x6419580871016)) (q (w 0x34400c8435004e 0x8e001801f00fe 0x1d32033c6751031 0x206c0ae807f8466) (w 0x32c62288090f66 0x16ac001801f00ce 0x34400c80230b5a 0x6c03f8d7680cf))) (q (q (w 0x1f2401d80cb0052 0x16b4033832b0726 0xc00f80190046 0x8e058880a8037) (w 0xc4c33182990035 0xc00c801f004e 0x20cc01c88208037 0x1d62013c02b102a)) (q (w 0x20ac218856515ca 0x8c01d83990936 0x6401380ef0656 0x6455281408047) (w 0xc00f801b0046 0xac40a401b8fa2 0xfc410401f9016 0x92c101815e8047)))) (q (q (q (w 0x2d9a013c09b03c2 0x136422140298b3a 0x57c06780af0c0e 0x15cc2c082091436) (w 0xac60681cb1bfe 0x92c06680c10f92 0x114400c8027003e 0xfe01f8bba80cf)) (q (w 0x9e00c802700ce 0x23341d585d703d5 0xbc0ce87130606 0x32ac3f985730b5e) (w 0xbe33580191a3e 0xbc23984e70309 0x5c0bd87f30322 0x19ac68f80270182))) (q (q (w 0x1144001801b0f8a 0x9e00c81411766 0x16b42b98aef0309 0x59c2ea802901ce) (w 0x347469980c109ce 0xa600c802308e6 0x1c0c0bb85ad0095 0xa438887090e72)) (q (w 0x1740fe80b9003e 0x34469a8a3b1426 0xc01382bd0292 0x239a00fc0190036) (w 0x1b1c1d5803d09b2 0x2645ad80cd015e 0x25c68f8b270a56 0x139c39d40278cd6))))) (q (q (q (q (w 0x15440f484768053 0xdbc2af402f90c2 0x5c3e6404b8a52 0x171a033c7c500bb) (w 0x2ce4061407f95f6 0x256a043c0cd015e 0x2b4404380978052 0x187c61a8108810f)) (q (w 0x320c0578d531672 0x33427384d90052 0x19a04cc04b0182 0x15842928a391282) (w 0x12c04380990ab6 0x6406880270046 0x9c03380228097 0x6402585ad01a2))) (q (q (w 0x7ac2eb8c828097 0x30406680670a22 0x3002043c01908e6 0x1fc04340998506) (w 0x26403385ad0ae6 0x12c0818861005e 0x3440138023019a 0x7c001801b0032)) (q (w 0x202c0cd8808803f 0x109c3e5402f901a 0xc00f87c9005e 0x1f02017c0d10196) (w 0x1f2c025c7c3002a 0xbcc06680be80ff 0x336427c8cbf03c2 0x6403f866b0496)))) (q (q (q (w 0x13cc1d281aa80ff 0x2bc392875b05fa 0x33c05080d10d86 0x3344b481970326) (w 0x336407284f90196 0x12c08340878496 0xbc03f80870032 0xbe00f801b0006)) (q (w 0x12e00a8c230f59 0x3fc2b9806d0141 0x6415e87cd04b6 0x126c705845d065e) (w 0x284c69d406d89aa 0x14bc70f88430206 0x47c06580ff0e9e 0xaf44738d070786))) (q (q (w 0x1fe3e58019118e 0x14343e98b8302b1 0x21e3d481630936 0x231c01180cb0f8a) (w 0x7c03f87cb0032 0xbe001801b005e 0xc3e284270f91 0x1f22017c0d1005e)) (q (w 0xbc3e5407f8072 0x1fc3e2401f803e 0x1c42017cbb30006 0x38c0c88d1d031a) (w 0x64412816f0b76 0x1c442eb8ac280ff 0x38c1b68d1d033a 0x122433587cd02de)))))) (q (q (q (q (q (w 0x1f3204dc0191546 0x1fc3e5809b0322 0x30406681ad002e 0x25ac09e8e3080ff) (w 0x5c71387cd019a 0x6c00f8bb300fe 0xbe00187c5005e 0x347402a85d70d35)) (q (w 0x16ec282819106da 0x200202ac01902de 0x5600b87f3002a 0x239c065811f00d9) (w 0x153402a8015057a 0x5624d8019118e 0x389c0f082f30705 0x6200ac01519b2))) (q (q (w 0x1f1400a80558042 0xc00d801f005e 0x34746d4870c802b 0x20b40b780e30322) (w 0x34400c8819002e 0x1b601380c1019a 0x5403680271019 0x7c00d8003005e)) (q (w 0x9e00c8141002b 0x8c040804b0f85 0x32c1638019118e 0x126c2dd85050bba) (w 0x17400c88c70046 0x8e00c88c70046 0xf3445483c30215 0x9c01187c4805f)))) (q (q (q (w 0xc00d801f002a 0x642dd802e8047 0x11c416402f857a 0xc0178017057a) (w 0x8c013801f0036 0x29bc085404788a2 0x642dd816f1152 0x17602387c28097)) (q (w 0x6cc02486c70445 0x1e0c0298147019a 0x17417d8a350f96 0xab416380810f52) (w 0x32c0608d1d0096 0x7c00d816f0b76 0x8c00c8027002a 0x1f34001804708a2))) (q (q (w 0xfc00c4017802e 0xc00b87c48037 0x26aa001c0150036 0x1c445608adf14da) (w 0xe0018790802b 0x2a9402d843b157d 0x642dd8082802f 0x7e45080028037)) (q (w 0x17a011c65d0005 0x404076402782c2 0xfe177820d0006 0x98a023c0ad0005) (w 0x1260018101021e 0x692029c24b01d2 0x98c00880030202 0x13c1c8405d8496))))) (q (q (q (q (w 0xa4165404f8822 0x14a429287130e7a 0x53c02e82e90db2 0x2bd405d8ccf057a) (w 0xf7c12580030202 0x11202fc4510f86 0x1f140018101010a 0x6401d87d10f86)) (q (w 0x1163e480031142 0x183404c8a5b054d 0xc33181370252 0x1b600c80c504ca) (w 0xc8c5ef81d50271 0x4404380c500da 0xc251824b1136 0x17c3e587c3057a))) (q (q (w 0x6401d87d1008a 0x463e480031142 0x944bc808f01b1 0x262000c0b50002) (w 0x40548049014e 0x4041b38093018e 0x4401140258006 0x1fe40f080ea8023)) (q (w 0x8e00c8c190fd2 0x47c2ec8d23115d 0x29cc54b87eb004a 0x8c5c882bd160a) (w 0x14ac4718b2716b6 0x44335801908a2 0x1fe404280768047 0x9600181010fd2)))) (q (q (q (w 0x14c429781291991 0x239c421831f0786 0x11617782bd1a0e 0x24e202fc02508a2) (w 0x1fac683805901be 0x8c01282bd00be 0x6401d87d10022 0x1bcc4d84023803e)) (q (w 0x7b468f83030582 0x784671805d03f2 0x14ac33586af1832 0x64418188e6804b) (w 0x1fa41ca82bd14e6 0x238c60c8b5b004a 0x19ac22880030a56 0x114402287c280b3))) (q (q (w 0x44011838100b2 0x1f4400188a10f82 0xc62e80190076 0x1cc3e940118f92) (w 0x1fb2011c0190022 0x238c5ad8017004a 0x19ac00c80110a56 0x843e540178046)) (q (w 0x5e00c8011002e 0x6442480550655 0x5c3e880f31342 0x7c01180110032) (w 0x463e4800318ba 0x1f0200bc01900e2 0xc080801f80a2 0x4423380170f86)))))))) (q (q (q (q (q (w 0xc5ca87a88043 0x5c3e1803f0fa2 0x1f04010801108ce 0x6403c8010802f) (w 0x11146254011802e 0xc4508010802f 0xc9a008c00318ba 0x198c0d140218aea)) (q (w 0x32011c0110032 0xfba012c48d092e 0x32bc2688cd70e8a 0x6401589870a92) (w 0x3e42228b6d1666 0x1e0a01fc65f0006 0x4cc15680459156 0x22c008800300d2))) (q (q (w 0x117422f801d0c9e 0x152465784d106ba 0x64015803f1442 0x3e42228b6d130e) (w 0x1f0c011865f0006 0x133c1fa8306803b 0x19456e83771442 0x197c00c802b000a)) (q (w 0x43201fc00301f2 0x22ac65080518572 0x15600880f50f06 0x27c3e380d518f9) (w 0x44409b805500b3 0x13443a2800b00de 0x148c2a48a73096a 0x197c0158a1516da)))) (q (q (q (w 0xfc00c800301f2 0x1f3202ac023003a 0xbac1a7805114ea 0x1e0c5048b7d1156) (w 0x16400880f50f8e 0x212c0058111026e 0x15421c844b089a 0x8c00180f9007e)) (q (w 0x7400687c3003a 0x28a00ec7cb0032 0x4ea01fc0110442 0x640018025003a) (w 0x1f841758206803b 0x357c68388e70786 0xfc008866b0036 0x7600e87ca8037))) (q (q (w 0x3504703803100f5 0x2da40198b6d013a 0xe400b850d10e6 0x124c0888011088a) (w 0xeca00bc00302ae 0x55c24985670972 0x18b434f40258006 0x12040e681cf07b2)) (q (w 0x326401b8da50766 0x9403d800902fa 0x144c5b581350262 0x1a040b280208013) (w 0x4400c86630006 0x95c2268117014a 0x2340328afd0016 0x124c08889830056))))) (q (q (q (q (w 0x3e400b801902ae 0x74011865f0006 0xab400482428043 0x44432f89830022) (w 0xc0ab849301f2 0x1f44148801a8013 0x10c233854d0f8e 0x5c01080110012)) (q (w 0x124c07c81110cbe 0x74011800302ae 0x61c6f68b20802f 0x2bdc0d882e70f9a) (w 0x6e008822b063a 0x1f1400d81510f05 0x8400480170a26 0x8c07c81110086))) (q (q (w 0xc00e81570926 0x7c3e840098276 0x46200bc0030202 0x26543e680f91306) (w 0x35447387c709aa 0x5c32f87a90fa2 0xc00e84930eea 0x5e23380110012)) (q (w 0x1f1a00dc44f0021 0x5c3d48c4501aa 0x119c0a08009003a 0x62004c7c30032) (w 0x2400bc0110b6a 0x240aa87d48013 0x2c840cf401d8006 0x1b3c00e83590aba)))) (q (q (w 0x101c03182dd0a46 0x170c1d083f5195e 0x11f400c802b00ca 0xc24b837701ee) (w 0xcbc090401f8f96 0xc24b8011132e 0x3dc00f8b330c4e 0x86001849706ee)) (q (w 0x133c2ae8661033d 0x137c09b84070c16 0xd7c08887e50736 0x1f2c00e80211176) (w 0x28842918065000a 0x125c1bb80f708fa 0x7c00c802b0006 0xb)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2109618212177766551954836911480839),(1,152),(2,123159732363399),(3,37389000038988890808957666846859010193),(4,1761472),(6,7933054824775393542241),(7,37782141925221748405796905),(8,40),(10,2576175533993170903362774409510938),(11,105),(12,120),(13,4362313745),(17,1573046),(19,1013428127954116761),(20,1837537373954220110),(21,17114521721),(23,37782658497119402940964905),(29,139102516093015),(30,217711691407406),(32,38388006837117711668183064),(34,648571677017866281),(35,1499200),(36,3099323247850516832262),(37,37782658497119402940923945),(38,38388006895678251927560233),(39,3837359656632179630085),(41,3210111804183201153047),(45,66527433515093),(46,3468379745208492285980),(48,9298118348046676328472),(51,14295007304),(53,1031443076353794181),(59,4686035992509302628396),(62,1013428126611644569),(68,1148541614333042833),(72,623988277988792413892524613776),(73,37782621648668901130076182),(74,105563586273341),(75,123315045723607601053794336),(76,8389361709),(85,4686017983608754085929),(94,5131989435056727867317190730629267),(99,37782769222615993248432188),(110,3837238055043657490473),(112,38388006895683750626705463),(120,100615582834820),(126,170157800778025698366403941037340801441816),(133,257522056758416179546114457641),(150,345768926272266639111528692324196594950279),(160,8456708182),(188,4612136427873383317563),(191,572014330435149832),(208,74356907868130568066744454),(222,68725986828317),(228,220455974060076),(262,4161200135),(297,47832447107091),(314,69827377856541),(331,68723168092201),(340,121504424476701),(345,3837377666082014568477),(351,292758717542432797),(358,3837314620635906121735),(366,125908377215129),(383,17531453724441157293981700),(411,436899197473005597),(462,68726725287965),(469,224306412503116),(482,572025878663061566),(498,69827377619015),(526,534852666298923245296348700805),(527,9408852904619844051097),(569,8389361723),(595,9003024536647970824339),(628,436891499951816733),(642,65289853135181856356442153),(672,1148541614534811808),(714,38385719310238285677346822),(715,572025876515356719),(732,7084238830028674629696),(750,65289853135172510507565097),(800,1139534415212847257),(802,7969952819826344042629),(863,213856219611140),(867,218254266122244),(872,224851335888900),(878,1278037),(880,3099179118368118587396),(899,1787976884513071108),(902,217707194990636),(905,224854020571180),(920,3252549),(927,217709342736460),(938,468429891147628585),(1059,68725181653069),(1066,139102919524565),(1069,4161200150),(1072,53332421566486),(1081,1013427027301343385),(1091,35737349390365),(1099,106113677860892),(1107,1013430875927609497),(1108,563005484933021737),(1111,3320765255823988736044),(1114,1139529467276443805),(1116,1098998720098902173),(1125,8301994186211859808392),(1137,68727664812061),(1138,563003284903239712),(1139,69827377725500),(1156,4161200166),(1177,69827377856604),(1182,117106310848599),(1189,1139538264443338916),(1204,3691298838),(1210,38083524775852071021019158),(1220,436896997912944672),(1227,1098997070764351684),(1250,139105000005820),(1260,116556353568855),(1261,2109620692289712716710386317246500),(1279,3837170492802037260324),(1286,495453138313469993),(1293,468428241007689735),(1294,391843407506776071),(1298,4648867771589467684908),(1311,2361444477154332344336),(1347,572025876515348512),(1349,57177356419077),(1406,7969898751338826875013),(1414,4021840609816753848364),(1492,972865490711134217),(1535,69827377766429),(1553,1013427027637182621),(1579,1837521980522930254),(1583,6778445865),(1646,4161200169),(1649,51682885427219),(1673,55529364144169),(1679,69827176439887),(1715,3837314625581896466439),(1726,57177826205701),(1747,243207575561093124),(1754,3837359658831538847752),(1798,1031444175731146949),(1811,69822679736361),(1816,55529364185129),(1820,3691323414),(1822,15301271593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2505891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1f442ab88470029 0x347c4a586a918ae 0x18642b88a0d0226 0x1f1c50d802d0de2) (w 0x5a42ca81c90e26 0x33740d782f302ce 0x5fc1258e39031e 0x2c0598ba90022)) (q (w 0x1f0471c80db15fa 0x125c004812302aa 0x170c00182dd0022 0x7636e87c6802b) (w 0x5600182dd002a 0x1f0400fce3d0021 0x642338141002a 0x1ea2002c7cb000a))) (q (q (w 0x58403e88a70552 0x19ac0018009000a 0xc00286410fa2 0x6423381410012) (w 0x5613e8008800b 0x442da80050006 0x2f44e240058032 0x68400586310c6e)) (q (w 0x7c06d812d00d6 0x6401580111c72 0xc22288b50c82 0x86002800910aa) (w 0x36002800d0031 0x1f2c006848d0041 0x2400187d10c82 0xcbc6da8b0c8043)))) (q (q (q (w 0x4444cb89330086 0x1c4c06d86510052 0x13471c8c5f003e 0x2ffc44b87c50156) (w 0xa5c00280090006 0x114400c80111c4e 0x7c01387ca803f 0x7e01080090006)) (q (w 0x343e5807d0039 0x7a004c0090006 0x5040018009091a 0x263e0801908ce) (w 0x22006c2b30f51 0x1f12004c003002a 0x4400485bf000a 0x24f43e440058032))) (q (q (w 0x1b82004c0050032 0x188c127833b1ace 0x4040b78d130eaa 0x10200ac0110006) (w 0x12200ec0030202 0x7e125885b041a 0x382002c0050f91 0x9a4430847707ca)) (q (w 0x338c38686c71516 0x2ffc1e2852b003a 0x92c50e82971c4e 0xb743e2401d8022) (w 0x317c03340218006 0x13c51f40258022 0x25d438380131afa 0xa5c12582b5007a))))) (q (q (q (q (w 0x139c0bc40138022 0x2184512852908e6 0x4c029801f00ba 0x7e00e8011052e) (w 0x5344728989012d 0x7f437a81b100ae 0x24240b686d10d7e 0x7c0c489ff04a6)) (q (w 0x92c50e80030202 0x27fc009401f8022 0x92c008816f1c62 0x31c23785568027) (w 0x1dac4b485db0776 0x34c23986d105fe 0x13ac164839d018a 0xa5c0128013003e))) (q (q (w 0x74008824b143a 0x4e2288313000a 0x763e282dd0f99 0x1f1400e8c230019) (w 0x1dc18980110006 0x4400987cb052e 0x150420f400d800a 0xc24f81610fa6)) (q (w 0x8c00680130f96 0x12006c7c10012 0x3600c800d13b2 0x3c41a6841d0c89) (w 0x4e25180750222 0x1e2868421000d 0x1f2c00482bd0089 0x46d3401d8022)))) (q (q (q (w 0x37400782251afa 0x3413283670126 0xc08082bd00b6 0x8400c8011000a) (w 0x63e580090aee 0x440178013101d 0x64002805b001a 0x1f32009c00302a6)) (q (w 0x16c0008013002a 0x640028009057a 0x1e12000c7a9003a 0xc741158221001e) (w 0xd40e9827905ce 0x18d432188cb0122 0x117c078800b000e 0x129c45c83571c1a))) (q (q (w 0x340ab88730a1a 0x1401d80110626 0x127c00482bd0032 0x194400182dd0002) (w 0x127c28287cd0f52 0x2400880190006 0x11c00640018002 0x276a000c001000f)) (q (w 0x344c1d28621049a 0x184110816f0216 0xaec0a181bd110e 0x16c0018101066e) (w 0x14000803b0022 0x9f42dc400b8032 0xc00482c90096 0x4008805b001a)))))) (q (q (q (w 0x1f2c0058019000a 0x344c1a182cc8017 0x34c062824d0da2 0xeac39f88af0e62) (w 0x13a415f89890442 0xcdc15d8143110e 0x1f2c000801100b6 0x3e0058019000a)) (q (w 0xd9c07e818b0b4d 0x11cc04c800b0202 0x13ac45488e30c32 0x48c04a80030f96) (w 0xec40280110002 0x2e0078019000a 0xc005827d0019 0xafc5438b0c8017))) (q (w 0x239c2cb84f10252 0x1f4c164801104ea 0xc005849f0bba 0x400480110592) (w 0x400d87828013 0xc00580090112 0x1402d87c7000e 0x170032))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h26 h28 h44 h51 h58 h59 h64 h79 h92 h120 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2505891 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4071,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),(R u101 Z1999 101),Z2852⟩,⟨Z193,(R u92 Z1428 92),Z2220,(R Z3155 u117 117)⟩,⟨Z565,(R Z1579 u15 15),Z2359,Z3495⟩,⟨(R (R Z930 u81 81) u90 90),Z1818,(R (R Z2563 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4123,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1187,Z2046,(R u57 Z2927 57)⟩,⟨(R Z375 u136 136),(R u85 Z1475 85),Z2263,(R Z3210 u128 128)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2380,Z3602⟩,⟨(R (R Z988 u81 81) u115 115),Z1869,(R u51 Z2613 51),Z3932⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1226 120),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨(R u26 (R u10 Z462 10) 26),Z1515,(R u37 Z2290 37),Z3318⟩,⟨Z792,(R Z1735 u33 33),Z2416,Z3666⟩,⟨Z1038,(R u37 Z1912 37),(R u120 Z2684 120),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z172,(R u26 (R u10 Z1305 10) 26),(R Z2167 u74 74),(R Z3050 u115 115)⟩,⟨Z520,(R Z1549 u90 90),Z2340,Z3412⟩,⟨Z822,Z1765,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u21 Z1083 21),(R u37 Z1960 37),(R u120 Z2791 120),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z2016,(R u120 Z2889 120)⟩,⟨Z287,(R u92 Z1438 92),Z2251,Z3178⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1586,Z2366,Z3517⟩,⟨Z941,Z1831,Z2586,Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,Z2050,(R u121 Z2931 121)⟩,⟨Z401,(R u85 Z1490 85),Z2267,Z3231⟩,⟨(R u10 Z684 10),(R u92 Z1644 92),Z2387,Z3611⟩,⟨Z1001,(R u37 Z1879 37),(R (R (R u51 Z2619 51) u59 59) u179 179),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z149,Z1235,(R u121 Z2100 121),(R u121 Z2974 121)⟩,⟨(R u10 Z470 10),(R u26 Z1519 26),(R u101 Z2307 101),Z3322⟩,⟨Z796,Z1751,(R Z2432 u79 79),Z3692⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1932 101),Z2689,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z178,Z1358,Z2181,Z3105⟩,⟨Z532,Z1554,Z2344,Z3427⟩,⟨(R u26 Z894 26),Z1774,(R Z2484 u128 128),Z3816⟩,⟨(R u85 Z1104 85),(R u37 Z1971 37),(R u120 Z2795 120),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4111,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1158 85),Z2029,(R u120 Z2908 120)⟩,⟨(R Z296 u69 69),(R u92 (R Z1442 u90 90) 92),Z2255,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z613 u74 74),(R Z1600 u79 79),Z2370,Z3524⟩,⟨(R u51 Z946 51),(R (R Z1844 u44 44) u164 164),Z2591,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1213,(R u120 Z2054 120),(R u121 Z2935 121)⟩,⟨Z405,Z1504,Z2273,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z720 u74 74),Z1723,Z2399,Z3635⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1895 101),(R u51 Z2651 51),Z3949⟩⟩,⟨⟨Z156,(R u57 Z1248 57),Z2117,(R u121 Z2980 121)⟩,⟨(R u26 (R u10 Z475 10) 26),Z1530,(R u101 Z2317 101),Z3327⟩,⟨(R Z800 u15 15),Z1755,Z2439,Z3706⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),Z2693,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z183,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z541,Z1562,Z2349,Z3446⟩,⟨(R u26 Z900 26),(R Z1787 u33 33),Z2488,Z3823⟩,⟨(R u85 Z1109 85),(R Z1983 u167 167),(R Z2804 u117 117),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),Z2042,(R u57 Z2923 57)⟩,⟨Z336,(R u92 (R Z1446 u90 90) 92),Z2259,(R Z3206 u128 128)⟩,⟨Z651,Z1614,Z2374,Z3547⟩,⟨(R Z957 u17 17),Z1865,(R u51 Z2604 51),Z3928⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u120 Z1218 120),Z2064,(R u121 Z2939 121)⟩,⟨(R u10 (R u1 Z415 1) 10),(R u26 Z1511 26),(R u37 Z2281 37),(R Z3261 u128 128)⟩,⟨Z788,Z1727,Z2409,Z3649⟩,⟨Z1027,(R u37 Z1907 37),Z2661,Z3953⟩⟩,⟨⟨Z161,(R u121 Z1280 121),Z2144,(R u121 Z3029 121)⟩,⟨(R u10 Z481 10),Z1542,Z2332,Z3372⟩,⟨Z817,(R Z1759 u97 97),(R (R Z2457 u44 44) u176 176),Z3747⟩,⟨(R u21 Z1079 21),(R u101 Z1941 101),Z2771,Z4022⟩⟩,⟨⟨Z187,Z1393,Z2214,(R u121 Z3137 121)⟩,⟨Z548,Z1575,Z2354,Z3473⟩,⟨Z921,Z1809,Z2548,Z3868⟩,⟨Z1129,(R u101 Z1995 101),(R (R Z2830 u53 53) u56 56),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4076,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R (R Z2858 u115 115) u117 117)⟩,⟨(R Z272 u5 5),(R u92 Z1429 92),Z2221,Z3158⟩,⟨(R u10 Z566 10),Z1580,Z2361,Z3500⟩,⟨(R (R Z931 u81 81) u90 90),Z1819,(R (R Z2565 u58 58) u178 178),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,Z1188,(R u120 Z2047 120),(R u57 Z2928 57)⟩,⟨(R Z376 u136 136),(R u85 Z1478 85),Z2264,Z3211⟩,⟨Z671,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2382,Z3606⟩,⟨Z989,Z1870,(R (R (R u51 Z2615 51) u59 59) u179 179),Z3937⟩⟩,⟨⟨Z141,(R u120 Z1227 120),(R Z2086 u33 33),(R u121 Z2944 121)⟩,⟨(R u10 Z463 10),Z1516,(R u37 Z2291 37),Z3319⟩,⟨Z793,(R Z1737 u33 33),Z2420,Z3668⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),(R u120 Z2685 120),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z174,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R Z2168 u74 74),Z3052⟩,⟨Z521,(R Z1551 u90 90),Z2341,Z3418⟩,⟨Z823,Z1770,Z2465,Z3757⟩,⟨(R u21 Z1084 21),(R u37 Z1961 37),(R u120 Z2792 120),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4104,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1154 u151 151),Z2020,(R u120 Z2897 120)⟩,⟨Z288,(R u92 Z1439 92),Z2252,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u92 Z597 92),Z1588,Z2367,Z3519⟩,⟨(R u51 Z943 51),(R (R Z1839 u44 44) u164 164),Z2588,Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1199,(R u120 Z2051 120),(R u121 Z2932 121)⟩,⟨Z402,Z1496,Z2268,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z690 10),(R u92 Z1649 92),Z2388,Z3612⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2647,Z3943⟩⟩,⟨⟨Z150,(R u57 (R u26 Z1239 26) 57),(R u121 Z2102 121),(R u121 Z2975 121)⟩,⟨(R u26 (R u10 Z471 10) 26),Z1520,(R u101 Z2310 101),Z3323⟩,⟨Z797,Z1752,(R Z2434 u79 79),Z3694⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),(R u120 Z2690 120),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z179,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2183,(R u57 Z3106 57)⟩,⟨(R Z533 u15 15),Z1557,Z2345,Z3428⟩,⟨Z896,(R u51 Z1775 51),(R Z2485 u128 128),Z3817⟩,⟨(R u85 Z1106 85),(R u37 Z1972 37),Z2796,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4112,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1159 85),(R Z2032 u56 56),(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z297 u69 69),(R u92 (R Z1443 u90 90) 92),Z2256,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z639 u5 5) u15 15),Z1606,Z2371,Z3525⟩,⟨(R u51 Z954 51),Z1847,Z2592,Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1215 120),(R u120 Z2056 120),(R u121 Z2936 121)⟩,⟨Z406,(R u26 Z1506 26),Z2275,(R Z3258 u128 128)⟩,⟨(R Z722 u74 74),Z1724,(R Z2404 u15 15),Z3639⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u51 Z2655 51),Z3950⟩⟩,⟨⟨Z158,(R u57 Z1251 57),(R u10 Z2126 10),(R Z2998 u90 90)⟩,⟨(R u26 (R u10 Z476 10) 26),Z1536,Z2325,Z3328⟩,⟨Z814,Z1756,Z2444,Z3742⟩,⟨Z1076,(R u101 Z1938 101),(R Z2697 u115 115),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z184,(R u92 Z1368 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z542,Z1566,Z2351,Z3447⟩,⟨(R u26 Z901 26),Z1796,(R u57 (R u51 Z2490 51) 57),Z3825⟩,⟨(R u85 Z1111 85),(R u101 Z1985 101),Z2806,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R u120 Z2043 120),(R u57 Z2924 57)⟩,⟨(R (R Z347 u69 69) u79 79),(R u21 Z1449 21),Z2260,(R Z3207 u128 128)⟩,⟨Z654,Z1620,Z2375,Z3550⟩,⟨Z968,Z1866,(R u51 Z2606 51),Z3929⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1221 120),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨(R u65 Z443 65),(R u26 Z1512 26),(R u37 Z2284 37),(R Z3262 u128 128)⟩,⟨Z789,Z1728,Z2411,Z3661⟩,⟨(R u92 Z1029 92),(R u37 Z1908 37),Z2662,Z3959⟩⟩,⟨⟨Z163,(R (R Z1282 u81 81) u90 90),Z2164,(R u121 Z3037 121)⟩,⟨Z512,Z1546,Z2333,Z3375⟩,⟨Z818,(R Z1760 u97 97),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3749⟩,⟨(R u21 Z1080 21),Z1957,(R (R Z2776 u53 53) u56 56),Z4023⟩⟩,⟨⟨Z190,(R u92 Z1425 92),Z2217,(R u121 Z3138 121)⟩,⟨Z554,(R Z1576 u15 15),Z2355,Z3488⟩,⟨Z922,(R (R Z1814 u97 97) u115 115),Z2553,Z3871⟩,⟨(R u21 Z1130 21),(R u101 Z1996 101),(R u120 Z2840 120),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),Z2009,(R u120 Z2886 120)⟩,⟨Z284,(R u92 Z1430 92),Z2222,Z3166⟩,⟨(R u10 Z567 10),Z1583,Z2362,Z3501⟩,⟨(R (R Z934 u81 81) u90 90),Z1822,(R (R Z2567 u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4125,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1193,Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z377 u136 136),(R u85 Z1481 85),Z2265,Z3226⟩,⟨(R u10 Z672 10),(R u92 Z1637 92),Z2383,Z3608⟩,⟨Z992,(R u37 Z1873 37),(R (R (R u51 Z2616 51) u59 59) u179 179),Z3938⟩⟩,⟨⟨Z146,(R u120 Z1228 120),(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨(R u26 (R u10 Z465 10) 26),(R u26 Z1517 26),(R Z2299 u173 173),Z3320⟩,⟨Z794,Z1749,Z2425,Z3670⟩,⟨(R u21 Z1046 21),(R u37 Z1914 37),(R u120 Z2686 120),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z176,Z1341,(R Z2169 u74 74),(R u92 Z3088 92)⟩,⟨Z522,(R Z1552 u90 90),Z2342,Z3420⟩,⟨(R Z824 u79 79),(R u51 Z1771 51),(R Z2482 u128 128),Z3810⟩,⟨(R u21 Z1085 21),(R u37 Z1969 37),(R u120 Z2793 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4105,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1156 85),Z2022,(R (R u120 Z2906 120) u128 128)⟩,⟨Z291,(R u92 Z1440 92),Z2253,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u92 Z601 92),Z1592,Z2368,Z3521⟩,⟨Z944,(R (R Z1842 u44 44) u164 164),Z2589,Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u56 56),Z2052,(R u121 Z2933 121)⟩,⟨Z403,Z1500,Z2269,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z700,(R Z1656 u128 128),Z2390,Z3613⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1889 101),(R u51 Z2649 51),Z3945⟩⟩,⟨⟨Z151,(R u57 (R u26 Z1242 26) 57),(R u121 Z2106 121),(R u121 Z2977 121)⟩,⟨(R u26 (R u10 Z473 10) 26),Z1524,(R u101 Z2311 101),Z3325⟩,⟨(R Z798 u15 15),Z1753,Z2435,Z3696⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),(R u120 Z2691 120),(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨Z180,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2185,(R u57 Z3111 57)⟩,⟨(R Z534 u15 15),Z1558,Z2346,Z3443⟩,⟨(R u26 Z897 26),(R u51 Z1782 51),(R Z2486 u128 128),Z3820⟩,⟨(R u85 Z1107 85),(R u37 Z1973 37),Z2797,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4113,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),(R Z2034 u56 56),(R (R u120 Z2910 120) u128 128)⟩,⟨(R (R Z326 u5 5) u15 15),(R u92 (R Z1444 u90 90) 92),Z2257,Z3204⟩,⟨(R (R Z640 u5 5) u15 15),Z1608,Z2372,Z3545⟩,⟨(R u51 Z955 51),Z1854,Z2593,Z3924⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,(R u120 Z2057 120),(R u121 Z2937 121)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u26 Z1507 26),Z2276,(R Z3259 u128 128)⟩,⟨(R Z723 u74 74),Z1725,(R Z2406 u15 15),Z3641⟩,⟨(R u92 Z1017 92),Z1905,(R u51 Z2656 51),Z3951⟩⟩,⟨⟨Z159,(R u121 Z1274 121),(R u10 Z2135 10),(R u121 Z3026 121)⟩,⟨(R u26 (R u10 Z478 10) 26),Z1540,Z2329,Z3351⟩,⟨Z815,Z1757,Z2450,Z3743⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),Z2753,Z4018⟩⟩,⟨⟨Z185,(R u92 Z1370 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨Z546,Z1571,Z2352,Z3469⟩,⟨(R u26 Z903 26),Z1798,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3854⟩,⟨(R u85 Z1112 85),(R u101 Z1986 101),(R u51 Z2823 51),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,Z2044,(R u57 Z2925 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1452 21),Z2261,(R Z3208 u128 128)⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2377,Z3551⟩,⟨Z979,Z1867,(R u51 Z2607 51),Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1223 120),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨(R Z455 u74 74),(R u26 Z1513 26),(R u37 Z2285 37),Z3263⟩,⟨Z790,Z1729,Z2413,Z3663⟩,⟨(R u92 Z1032 92),(R u37 Z1910 37),Z2663,Z3960⟩⟩,⟨⟨Z164,(R u26 (R u10 Z1294 10) 26),(R Z2165 u74 74),(R u121 Z3038 121)⟩,⟨Z515,(R Z1547 u90 90),Z2335,Z3384⟩,⟨Z819,(R Z1761 u97 97),(R (R Z2459 u64 64) u176 176),Z3752⟩,⟨(R u21 Z1081 21),Z1958,(R (R Z2777 u53 53) u56 56),Z4024⟩⟩,⟨⟨Z191,(R u92 Z1426 92),Z2218,(R u121 Z3143 121)⟩,⟨Z558,(R Z1577 u15 15),Z2356,Z3489⟩,⟨Z925,(R (R Z1815 u97 97) u115 115),Z2560,Z3872⟩,⟨(R u21 Z1131 21),(R u101 Z1997 101),(R u120 Z2841 120),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1143 21),Z2011,(R u120 Z2888 120)⟩,⟨Z285,(R u92 Z1437 92),Z2250,Z3167⟩,⟨(R u10 Z576 10),Z1584,Z2365,Z3505⟩,⟨Z936,Z1825,Z2574,Z3908⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4130,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1194,(R u120 Z2049 120),(R u121 Z2930 121)⟩,⟨Z400,(R u85 Z1487 85),Z2266,Z3227⟩,⟨(R u10 Z683 10),(R u92 Z1638 92),Z2385,Z3610⟩,⟨Z995,(R u37 Z1875 37),(R (R (R u51 Z2618 51) u59 59) u179 179),Z3939⟩⟩,⟨⟨Z147,Z1229,(R u121 Z2096 121),(R u121 Z2973 121)⟩,⟨(R u26 (R u10 Z469 10) 26),(R u26 Z1518 26),(R u101 Z2304 101),Z3321⟩,⟨Z795,Z1750,(R Z2430 u79 79),Z3690⟩,⟨(R u21 Z1050 21),(R Z1931 u166 166),Z2687,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z177,Z1352,Z2170,(R Z3099 u128 128)⟩,⟨Z528,Z1553,Z2343,Z3424⟩,⟨Z883,(R u51 Z1773 51),Z2483,Z3813⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),(R u120 Z2794 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),Z2026,(R (R u120 Z2907 120) u128 128)⟩,⟨Z293,(R u92 (R Z1441 u90 90) 92),Z2254,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u92 Z610 92),Z1597,Z2369,Z3522⟩,⟨(R u51 Z945 51),(R (R Z1843 u44 44) u164 164),Z2590,Z3918⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1206 u56 56),(R u120 Z2053 120),(R u121 Z2934 121)⟩,⟨Z404,(R u26 Z1501 26),Z2271,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z719 u74 74),Z1712,Z2394,Z3632⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1891 101),(R u51 Z2650 51),Z3946⟩⟩,⟨⟨Z154,(R u57 (R u26 Z1245 26) 57),(R u121 Z2109 121),(R u121 Z2978 121)⟩,⟨(R u10 Z474 10),Z1529,(R u101 Z2313 101),Z3326⟩,⟨(R Z799 u15 15),Z1754,Z2437,Z3703⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),(R u120 Z2692 120),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z182,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2188,(R u57 Z3112 57)⟩,⟨(R Z538 u15 15),Z1560,Z2348,Z3445⟩,⟨(R u26 Z898 26),(R u51 Z1785 51),(R Z2487 u128 128),Z3821⟩,⟨(R u85 Z1108 85),(R u37 Z1974 37),Z2798,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1169 85),(R Z2035 u56 56),(R (R u120 Z2911 120) u128 128)⟩,⟨Z332,(R u92 Z1445 92),Z2258,(R Z3205 u128 128)⟩,⟨Z650,Z1609,Z2373,Z3546⟩,⟨(R u51 Z956 51),Z1855,(R u51 Z2600 51),Z3925⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1217 120),Z2059,(R u121 Z2938 121)⟩,⟨(R u10 (R u1 Z414 1) 10),Z1510,(R u37 Z2278 37),(R Z3260 u128 128)⟩,⟨Z777,Z1726,(R Z2408 u15 15),Z3644⟩,⟨(R u92 Z1026 92),(R u37 Z1906 37),(R u51 Z2657 51),Z3952⟩⟩,⟨⟨Z160,(R u121 Z1277 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨(R u26 (R u10 Z479 10) 26),Z1541,Z2330,Z3352⟩,⟨Z816,Z1758,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u21 Z1078 21),(R u101 Z1940 101),Z2770,Z4019⟩⟩,⟨⟨Z186,(R u92 Z1373 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨Z547,(R Z1574 u15 15),Z2353,Z3471⟩,⟨(R Z906 u17 17),Z1800,Z2541,Z3866⟩,⟨Z1128,(R u101 Z1987 101),(R u51 Z2824 51),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u120 Z2045 120),(R u57 Z2926 57)⟩,⟨Z353,(R Z1470 u157 157),Z2262,Z3209⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2379,Z3601⟩,⟨(R (R Z985 u81 81) u115 115),Z1868,(R u51 Z2610 51),Z3931⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1224 120),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨(R u10 Z460 10),Z1514,(R u37 Z2287 37),Z3317⟩,⟨Z791,(R Z1734 u33 33),Z2414,Z3665⟩,⟨(R u92 Z1035 92),(R u37 Z1911 37),Z2667,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z165,(R u26 (R u10 Z1296 10) 26),(R Z2166 u74 74),(R u121 Z3041 121)⟩,⟨Z516,(R Z1548 u90 90),Z2339,Z3385⟩,⟨Z821,(R Z1763 u97 97),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u21 Z1082 21),(R u37 Z1959 37),(R u120 Z2790 120),Z4025⟩⟩,⟨⟨Z192,(R u92 Z1427 92),Z2219,(R u121 Z3144 121)⟩,⟨(R Z559 u79 79),(R Z1578 u15 15),Z2358,Z3491⟩,⟨Z928,(R (R Z1817 u97 97) u115 115),(R (R Z2562 u58 58) u178 178),Z3895⟩,⟨(R u21 Z1133 21),(R u101 Z1998 101),(R u120 Z2842 120),Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
