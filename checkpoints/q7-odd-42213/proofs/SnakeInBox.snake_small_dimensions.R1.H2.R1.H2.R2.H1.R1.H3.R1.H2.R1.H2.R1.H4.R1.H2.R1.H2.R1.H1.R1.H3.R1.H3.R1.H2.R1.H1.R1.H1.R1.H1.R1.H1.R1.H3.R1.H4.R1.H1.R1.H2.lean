import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2298062 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 6375989319) (lf 141838207991812) (lf 141838207991812)) (node (lf 188423) (lf 69825498701903) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1720444884831944766) (lf 1368103) (lf 1368103)) (node (lf 499757) (lf 3440993) (lf 499757) (lf 499757))) (node (node (lf 13355901063) (lf 123709085556881) (lf 13355901063) (lf 13355901063)) (node (lf 6789122479188201341064) (lf 1585320401457348688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 828759099802157192) (lf 3514795) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 140200686117039) (lf 3359103) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 95117487743109) (lf 1540282755446358038) (lf 95117487743109) (lf 95117487743109)) (node (lf 8117414157133615890572) (lf 15973802150) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35737416622121) (lf 3522857) (lf 35737416622121) (lf 35737416622121)) (lf 13758963909)) (node (node (lf 1677893637) (lf 14967070875) (lf 1677893637) (lf 1677893637)) (node (lf 6509830161) (lf 1144045712428351662) (lf 6509830161) (lf 6509830161)) (node (lf 20669825044) (lf 3408193) (lf 20669825044) (lf 20669825044)) (lf 12101532530700077023240))) (node (node (node (lf 4630585349) (lf 14027448463) (lf 4630585349) (lf 4630585349)) (node (lf 118207768879239) (lf 6376054863) (lf 118207768879239) (lf 118207768879239)) (node (lf 6912548903) (lf 17114710238) (lf 6912548903) (lf 6912548903)) (node (lf 105565801365676) (lf 3539303) (lf 105565801365676) (lf 105565801365676))) (node (node (lf 40133852274697) (lf 15101206673) (lf 40133852274697) (lf 40133852274697)) (node (lf 7969822190145161560200) (lf 1585320401323032608) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1532077) (lf 3408153) (lf 1532077) (lf 1532077)) (node (lf 1441187619047702560) (lf 3506559) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 112710479093893) (lf 999917878962077846) (lf 112710479093893) (lf 112710479093893)) (node (lf 6375858199) (lf 1941709) (lf 6375858199) (lf 6375858199)) (node (lf 11879702697) (lf 3375413) (lf 11879702697) (lf 11879702697)) (lf 56630687899719)) (node (node (lf 172037) (lf 6510321741) (lf 172037) (lf 172037)) (node (lf 53328528777233) (lf 15973613744) (lf 53328528777233) (lf 53328528777233)) (node (lf 20804059158) (lf 3162443) (lf 20804059158) (lf 20804059158)) (lf 972891882211803272))) (node (node (node (lf 4630814725) (lf 53331750395977) (lf 4630814725) (lf 4630814725)) (node (lf 1261025489527685128) (lf 140202833862875) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 127004935774343) (lf 3187075) (lf 127004935774343) (lf 127004935774343)) (node (lf 532543) (lf 3482023) (lf 532543) (lf 532543))) (node (node (lf 110511187370119) (lf 6107619411) (lf 110511187370119) (lf 110511187370119)) (node (lf 119859250946194) (lf 1013431976714764448) (lf 119859250946194) (lf 119859250946194)) (node (lf 7315234853) (lf 3522841) (lf 7315234853) (lf 7315234853)) (node (lf 869299194305118368) (lf 1277980) (lf 869299194305118368) (lf 869299194305118368))) (node (node (lf 7674638256168252833928) (lf 123709622509721) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1318945) (lf 69826438291503) (lf 1318945) (lf 1318945)) (node (lf 106114751766673) (lf 3522869) (lf 106114751766673) (lf 106114751766673)) (lf 127008023060679)) (node (node (lf 1677910035) (lf 761885) (lf 1677910035) (lf 1677910035)) (node (lf 123705863938193) (lf 1040507) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819341499) (lf 3375445) (lf 12819341499) (lf 12819341499)) (lf 1794255))) (node (node (node (lf 1543626759) (lf 15101206735) (lf 1543626759) (lf 1543626759)) (node (lf 101715094446217) (lf 140202699612375) (lf 101715094446217) (lf 101715094446217)) (node (lf 10920940892388331929608) (lf 3326211) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 516143) (lf 3391869) (lf 516143) (lf 516143))) (node (node (lf 92919001391241) (lf 186923151409172) (lf 92919001391241) (lf 92919001391241)) (node (lf 85837127663781805736230924) (lf 15839297700) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243495) (lf 3490079) (lf 4228243495) (lf 4228243495)) (node (lf 1613893) (lf 1753174) (lf 1613893) (lf 1613893))) (node (node (lf 1946329107) (lf 6376104027) (lf 1946329107) (lf 1946329107)) (node (lf 2214797329) (lf 17114718415) (lf 2214797329) (lf 2214797329)) (node (lf 11879653521) (lf 3473719) (lf 11879653521) (lf 11879653521)) (lf 963883583378350214)) (node (node (lf 1677910023) (lf 121510666272924) (lf 1677910023) (lf 1677910023)) (node (lf 1351717) (lf 1711434935858593852) (lf 1351717) (lf 1351717)) (node (lf 499771) (lf 3408215) (lf 499771) (lf 499771)) (lf 14832771277)))) (node (node (node (node (lf 1106053) (lf 7449862223) (lf 1106053) (lf 1106053)) (node (lf 5838659591) (lf 6510338127) (lf 5838659591) (lf 5838659591)) (node (lf 3154452519) (lf 1720444884026638398) (lf 3154452519) (lf 3154452519)) (node (lf 499741) (lf 3490145) (lf 499741) (lf 499741))) (node (node (lf 13356032135) (lf 14027432081) (lf 13356032135) (lf 13356032135)) (node (lf 7969714099905612644488) (lf 12986944728738600452128) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 483375) (lf 3547567) (lf 483375) (lf 483375)) (node (lf 139650796044462) (lf 3383707) (lf 139650796044462) (lf 139650796044462))) (node (node (lf 95118293082253) (lf 1540278906820018198) (lf 95118293082253) (lf 95118293082253)) (node (lf 2214813719) (lf 57731273269289) (lf 2214813719) (lf 2214813719)) (node (lf 26941189333009) (lf 3162411) (lf 26941189333009) (lf 26941189333009)) (lf 13490495621)) (node (node (lf 204821) (lf 1810525) (lf 204821) (lf 204821)) (node (lf 6510092321) (lf 15973843152) (lf 6510092321) (lf 6510092321)) (node (lf 169328817504276) (lf 3178821) (lf 169328817504276) (lf 169328817504276)) (lf 12101532530700077006856))) (node (node (node (lf 4630618117) (lf 14966972615) (lf 4630618117) (lf 4630618117)) (node (lf 1253401) (lf 8523604055) (lf 1253401) (lf 1253401)) (node (lf 6912598055) (lf 17114710206) (lf 6912598055) (lf 6912598055)) (node (lf 103916332482716) (lf 3178861) (lf 103916332482716) (lf 103916332482716))) (node (node (lf 40134926016521) (lf 712787) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959660571) (lf 123709890961617) (lf 3959660571) (lf 3959660571)) (node (lf 1532079) (lf 3424537) (lf 1532079) (lf 1532079)) (node (lf 1441187618913386528) (lf 3539327) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 113261375774854) (lf 122060287959190) (lf 113261375774854) (lf 113261375774854)) (node (lf 10551960982613844508694) (lf 1941677) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 106114751783057) (lf 3391797) (lf 106114751783057) (lf 106114751783057)) (lf 47833655336967)) (node (node (lf 86321931657363) (lf 794717) (lf 86321931657363) (lf 86321931657363)) (node (lf 88521223381137) (lf 15839396016) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115288604825) (lf 3244363) (lf 106115288604825) (lf 106115288604825)) (lf 181425459019852))) (node (node (node (lf 13221568645) (lf 53331750363153) (lf 13221568645) (lf 13221568645)) (node (lf 1261025489527668744) (lf 123710025162959) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 126455515504774) (lf 3227907) (lf 126455515504774) (lf 126455515504774)) (node (lf 8523358271) (lf 3252619) (lf 8523358271) (lf 8523358271))) (node (node (lf 84122371432581) (lf 5839151123) (lf 84122371432581) (lf 84122371432581)) (node (lf 51129237069845) (lf 1013431976714698912) (lf 51129237069845) (lf 51129237069845)) (node (lf 7315234829) (lf 3244315) (lf 7315234829) (lf 7315234829)) (node (lf 869299194305052832) (lf 1376296) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 84672462880915) (lf 119311441666201) (lf 84672462880915) (lf 84672462880915)) (node (lf 2214830105) (lf 1648378493358686254) (lf 2214830105) (lf 2214830105)) (node (lf 12953460909) (lf 3359031) (lf 12953460909) (lf 12953460909)) (lf 127007083520135)) (node (node (lf 47830433718291) (lf 123709890977949) (lf 47830433718291) (lf 47830433718291)) (node (lf 123708011454621) (lf 1007675) (lf 123708011454621) (lf 123708011454621)) (node (lf 12685107355) (lf 3391829) (lf 12685107355) (lf 12685107355)) (lf 14631420108))) (node (node (node (lf 2617434119) (lf 123709085556937) (lf 2617434119) (lf 2617434119)) (node (lf 119307280490633) (lf 140202699579599) (lf 119307280490633) (lf 119307280490633)) (node (lf 828759099802173604) (lf 3350935) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8523341871) (lf 3416479) (lf 8523341871) (lf 8523341871))) (node (node (lf 110512261243017) (lf 186922480205844) (lf 110512261243017) (lf 110512261243017)) (node (lf 6936696433977169445004) (lf 1892455) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7449468943) (lf 3178789) (lf 7449468943) (lf 7449468943)) (node (lf 5167980613) (lf 1835104) (lf 5167980613) (lf 5167980613))) (node (node (lf 172051) (lf 6376087635) (lf 172051) (lf 172051)) (node (lf 4362346521) (lf 17114718383) (lf 4362346521) (lf 4362346521)) (node (lf 12953460881) (lf 3506487) (lf 12953460881) (lf 12953460881)) (lf 1035941177416278150)) (node (node (lf 5838675991) (lf 1826911) (lf 5838675991) (lf 5838675991)) (node (lf 3020234789) (lf 208914457788476) (lf 3020234789) (lf 3020234789)) (node (lf 4362575901) (lf 3490135) (lf 4362575901) (lf 4362575901)) (lf 15906513101)))) (node (node (node (node (lf 1204357) (lf 7449731087) (lf 1204357) (lf 1204357)) (node (lf 712727) (lf 8523620447) (lf 712727) (lf 712727)) (node (lf 56628003282983) (lf 14093884496544365527102) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557187741) (lf 3514795) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1122313) (lf 15101206729) (lf 1122313) (lf 1122313)) (node (lf 7969822190145161576596) (lf 1585320401457348640) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 163831125229612) (lf 3244301) (lf 163831125229612) (lf 163831125229612)) (node (lf 1581121) (lf 3408255) (lf 1581121) (lf 1581121))) (node (node (lf 112710479126669) (lf 1540282755446259734) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228128795) (lf 1941613) (lf 4228128795) (lf 4228128795)) (node (lf 35737416605737) (lf 3244331) (lf 35737416605737) (lf 35737416605737)) (lf 47834058006599)) (node (node (lf 1946329093) (lf 6510321755) (lf 1946329093) (lf 1946329093)) (node (lf 35736342732825) (lf 15973843120) (lf 35736342732825) (lf 35736342732825)) (node (lf 20804255782) (lf 3293509) (lf 20804255782) (lf 20804255782)) (lf 972891882211819716))) (node (node (node (lf 2483200005) (lf 1712209) (lf 2483200005) (lf 2483200005)) (node (lf 1261025489527685140) (lf 8523604047) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 6912532487) (lf 17114579134) (lf 6912532487) (lf 6912532487)) (node (lf 1564735) (lf 3309933) (lf 1564735) (lf 1564735))) (node (node (lf 40134926082057) (lf 745555) (lf 40134926082057) (lf 40134926082057)) (node (lf 10404369013426366930962) (lf 1013431976714764496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12483674284) (lf 3473689) (lf 12483674284) (lf 12483674284)) (node (lf 106115691421881) (lf 1179664) (lf 106115691421881) (lf 106115691421881))) (node (node (lf 6493974569610265067656) (lf 118761685827734) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 10551960982613844508686) (lf 15906480301) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12953460911) (lf 3424565) (lf 12953460911) (lf 12953460911)) (lf 56629748359175)) (node (node (lf 86321931657349) (lf 6510321693) (lf 86321931657349) (lf 86321931657349)) (node (lf 106113677893785) (lf 1007699) (lf 106113677893785) (lf 106113677893785)) (node (lf 12886417576) (lf 3293515) (lf 12886417576) (lf 12886417576)) (lf 1695949))) (node (node (node (lf 11074117765) (lf 123709085573321) (lf 11074117765) (lf 11074117765)) (node (lf 101715094462601) (lf 140202833862871) (lf 101715094462601) (lf 101715094462601)) (node (lf 1384489) (lf 3252619) (lf 1384489) (lf 1384489)) (node (lf 8523358271) (lf 3449251) (lf 8523358271) (lf 8523358271))) (node (node (lf 92919001325701) (lf 6241689621) (lf 92919001325701) (lf 92919001325701)) (node (lf 85837127663781805736280084) (lf 1013431976446263456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684992677) (lf 3490077) (lf 12684992677) (lf 12684992677)) (node (lf 869299194036617376) (lf 1572928) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 1220629) (lf 123709622395033) (lf 1220629) (lf 1220629)) (node (lf 2214830097) (lf 17114718439) (lf 2214830097) (lf 2214830097)) (node (lf 11879686289) (lf 3408183) (lf 11879686289) (lf 11879686289)) (lf 127008023109831)) (node (node (lf 204823) (lf 123709890863261) (lf 204823) (lf 204823)) (node (lf 106113677861009) (lf 208915397443676) (lf 106113677861009) (lf 106113677861009)) (node (lf 1548349) (lf 3490133) (lf 1548349) (lf 1548349)) (lf 6241755205))) (node (node (node (lf 9597689991) (lf 14027432137) (lf 9597689991) (lf 9597689991)) (node (lf 119309428007061) (lf 1008928926708973774) (lf 119309428007061) (lf 119309428007061)) (node (lf 792726454291169416) (lf 3416479) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1040447) (lf 3441021) (lf 1040447) (lf 1040447))) (node (node (lf 9887797121270329483268) (lf 186923151294484) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8117288054694580748428) (lf 13208337187768711561254) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16040452239) (lf 3309861) (lf 16040452239) (lf 16040452239)) (node (lf 4899512325) (lf 1884262) (lf 4899512325) (lf 4899512325))) (node (node (lf 1946361877) (lf 14967087323) (lf 1946361877) (lf 1946361877)) (node (lf 6509830169) (lf 16040714415) (lf 6509830169) (lf 6509830169)) (node (lf 20670021668) (lf 3522871) (lf 20670021668) (lf 20670021668)) (lf 1646665)) (node (node (lf 188435) (lf 6510338139) (lf 188435) (lf 188435)) (node (lf 2751766533) (lf 1720444884832075870) (lf 2751766533) (lf 2751766533)) (node (lf 532541) (lf 3318163) (lf 532541) (lf 532541)) (lf 14832738501)))) (node (node (node (node (lf 9798992004) (lf 14027448519) (lf 9798992004) (lf 9798992004)) (node (lf 118207768879251) (lf 6376087639) (lf 118207768879251) (lf 118207768879251)) (node (lf 2751782919) (lf 140203773386943) (lf 2751782919) (lf 2751782919)) (node (lf 106115557073053) (lf 3539297) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 40133852209157) (lf 14027399313) (lf 40133852209157) (lf 40133852209157)) (node (lf 7969822190145161576584) (lf 1585320401457250336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1433773) (lf 3375385) (lf 1433773) (lf 1433773)) (node (lf 1441187619047702576) (lf 3441023) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 95118293049477) (lf 122060287959238) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228079639) (lf 200118431744044) (lf 4228079639) (lf 4228079639)) (node (lf 106114751783081) (lf 3309867) (lf 106114751783081) (lf 106114751783081)) (lf 56630151028807)) (node (node (lf 237589) (lf 761947) (lf 237589) (lf 237589)) (node (lf 35736342732817) (lf 130857723101360) (lf 35736342732817) (lf 35736342732817)) (node (lf 20804255766) (lf 3457353) (lf 20804255766) (lf 20804255766)) (lf 972891882211819656))) (node (node (node (lf 4630683653) (lf 53331750412361) (lf 4630683653) (lf 4630683653)) (node (lf 1261021641035644936) (lf 123710025195735) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 127005338443943) (lf 3162371) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592315) (lf 3244399) (lf 4362592315) (lf 4362592315))) (node (node (lf 92919001325703) (lf 679955) (lf 92919001325703) (lf 92919001325703)) (node (lf 102814874558611) (lf 8302034753247350751392) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009381) (lf 3490073) (lf 4094009381) (lf 4094009381)) (node (lf 106115691389089) (lf 1245208) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 7674638256168252850316) (lf 123709622509769) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 10551960982613441822734) (lf 69826438291535) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 106114751766697) (lf 3506485) (lf 106114751766697) (lf 106114751766697)) (lf 118211393167559)) (node (node (lf 1237015) (lf 761933) (lf 1237015) (lf 1237015)) (node (lf 123705863938201) (lf 811091) (lf 123705863938201) (lf 123705863938201)) (node (lf 12416516248) (lf 3342667) (lf 12416516248) (lf 12416516248)) (lf 1794253))) (node (node (node (lf 1105927) (lf 14027448521) (lf 1105927) (lf 1105927)) (node (lf 119307280507017) (lf 140202833862863) (lf 119307280507017) (lf 119307280507017)) (node (lf 10920940888539839889416) (lf 3293443) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 516155) (lf 3187075) (lf 516155) (lf 516155))) (node (node (lf 110511187370117) (lf 186923151409220) (lf 110511187370117) (lf 110511187370117)) (node (lf 85837127663780156267462668) (lf 1013430876934635680) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15906218125) (lf 3359007) (lf 15906218125) (lf 15906218125)) (node (lf 869298094524989600) (lf 1638472) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 1677893651) (lf 119311374549144) (lf 1677893651) (lf 1677893651)) (node (lf 4362346525) (lf 16040911055) (lf 4362346525) (lf 4362346525)) (node (lf 12953460905) (lf 3424567) (lf 12953460905) (lf 12953460905)) (lf 118211393151111)) (node (node (lf 5838675991) (lf 123160135155916) (lf 5838675991) (lf 5838675991)) (node (lf 123708011454617) (lf 208915397312572) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362575931) (lf 3359063) (lf 4362575931) (lf 4362575931)) (lf 7315497029))) (node (node (node (lf 13355786375) (lf 15101206733) (lf 13355786375) (lf 13355786375)) (node (lf 119309428007049) (lf 1843297) (lf 119309428007049) (lf 119309428007049)) (node (lf 828759099802173576) (lf 3449251) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 140200686117051) (lf 3539325) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 86321394720901) (lf 1761367) (lf 86321394720901) (lf 86321394720901)) (node (lf 8117414157133615939724) (lf 15973802182) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450033) (lf 3457321) (lf 1450033) (lf 1450033)) (node (lf 1459208065542299652) (lf 2080894) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 1677893637) (lf 14832853147) (lf 1677893637) (lf 1677893637)) (node (lf 4362346513) (lf 140203773452495) (lf 4362346513) (lf 4362346513)) (node (lf 20670021652) (lf 3375425) (lf 20670021652) (lf 20670021652)) (lf 40136939708425)) (node (node (lf 5838659603) (lf 6510338135) (lf 5838659603) (lf 5838659603)) (node (lf 1315075283132653572) (lf 1720444884832075838) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 4362575901) (lf 3408225) (lf 4362575901) (lf 4362575901)) (lf 15906611405)))))
set_option maxRecDepth 65536 in
private def p2298062 : Prog := (q (q (q (q (q (q (q (q (w 0xa9419583950701 0xe0617883008657 0x8ac12043c1833a 0x67c0d0812c8787) (w 0xf16031815e833f 0xdda1e3c29b048d 0xe8c1a943c98746 0x59c1e5c32706a7)) (q (w 0x18c1e7c08d079b 0xf4e14283c087a3 0xdfc1eac39b0731 0x66c081816487af) (w 0xcec1a280ff024a 0xc3c1898311062a 0x1ec046419b8002 0x3040b980b0861f))) (q (q (w 0xf24193433b817a 0xc841ad816687b3 0x2140b343db86f6 0xf7e115823887bb) (w 0x9021d0c3a30741 0x8ac042828b07b6 0xa4c0e7824887b7 0xf8e02e815e87c3)) (q (w 0xdc61bb83a306e1 0xeca1bbc39b06c1 0xf961da816b82d6 0xd221f3c3950699) (w 0xe6c1b943e986a6 0xe0e1c2838287d7 0x9321f6c3770695 0xf941d743ef83a2)))) (q (q (q (w 0xfce11281e687e3 0xada1fac35306bd 0xc8419a43f7844a 0xd1c1be836c866b) (w 0xd2a1fcc12503d6 0xe141a743fb8736 0x94c1dc43fd86ea 0xe141ba43ff876e)) (q (w 0xd1e1a381248803 0x82c12e81fd03e5 0x6a20fec2b5056e 0xf9c1ce43f587ea) (w 0x100e0c9816487cf 0x64c1fac3f502c9 0x6a41bb8398880b 0x2a603680a886ef))) (q (q (w 0xd5a203c21d03d1 0x5941abc3a7072a 0xe4c18943958602 0xe9e0ca83808727) (w 0x7ac000839306d5 0xc741cc82f68727 0xc6618d83188813 0xa141d483830541)) (q (w 0xe141bd431b87a6 0x6fa205c35b06f7 0x7ac1b4831106c6 0x103617882f686c7) (w 0xbc4142819d0729 0xf5e1eb82a8872b 0x6a21bbc37705ed 0x103e0af83ed87da))))) (q (q (q (q (w 0x5a2208c40b0489 0x81c174440b8816 0xcc61918330840f 0xbdc209c2ed0471) (w 0xc7c190839d06ea 0x218fc34d069e 0x57a189c3150626 0x3e415c4315863e)) (q (w 0xcac04942b9858a 0x18c0be8314863f 0xc441c582c68643 0xd02188c1eb06d2) (w 0xc8c1ae432b8646 0xd3603181608683 0x492191c32306a1 0xdac0f54345868a))) (q (q (w 0xd7617682f686a3 0xc741b98399046e 0xd2c1cd8328863b 0x1d40ce83d08697) (w 0xd9e1c8836686d3 0xcfa1b5c3eb0651 0x90a19fc32d0722 0x8ac03d830f07b2)) (q (w 0xdce2058242861f 0x5821bac07502d1 0x6540d443918696 0xbc40c983768733) (w 0xe6e0be83f486ef 0xc521cec19d07b5 0x5721edc18300ce 0x5cc0c443ed87da)))) (q (q (q (w 0x6261f4815e82e7 0xb921edc27107b5 0x8e20fdc2e903f6 0xa3c12343f584e2) (w 0xf0c1b88238882b 0x6140c3812c86e3 0xb3c16883f8830b 0x86414982b4859f)) (q (w 0xa3c13982b085a3 0x106601b80a8882f 0x78a18cc3190001 0x8a4028441b8056) (w 0xfd603383f4883b 0x4ae093812b0315 0xfca1b8c22b06e1 0x93c1f041d383a6))) (q (q (w 0x618b800087c3 0x7aa092c3430249 0xdbc0f5431786da 0xcde1d1833683d7) (w 0xce2197c385065d 0xe5c0924339870a 0xd0e1be8364824b 0xc5a000c37d0001)) (q (w 0xc40e9431786fa 0xb2410f82e283a7 0x8cc0e5831285c7 0xab2122c241048a) (w 0xf721b2c2970432 0xdb60c881898312 0x8f20d0c1a10369 0x4b21b7c09306d6)))))) (q (q (q (q (q (w 0xc4a0a5c1510296 0x9f4152407180e2 0xa640f9426584ca 0xdf61a98166854b) (w 0x59a038c07900e1 0xbcc17b438580ea 0xb5417442f382ee 0xe8e0168092872f)) (q (w 0x5de0bb818f0351 0x5060a08145068d 0xc2a0a2c19f0619 0xc020c7c153033e) (w 0xb540fd43018742 0xf4a1f9c2d5031e 0xd041c4441f86ae 0x46419f80908713))) (q (q (w 0x54c0a6812c8123 0x5360e781f28233 0x7920e7c37d06bd 0xbf2009c1e70026) (w 0xd0c1c642fd85e2 0xa9a0dfc2c7037e 0xa6412342838506 0xcfe10a82b4854f)) (q (w 0x76a0c7c2d5031d 0x10241d2401f803e 0x9b40c1838105e2 0xdf61eb82fa8687) (w 0xbaa1c0c06706e1 0x9ec1e143d7844a 0x108e11282b48843 0x96612c825b0471)))) (q (q (q (w 0x57a12dc07b0485 0x93c15643fd87fa 0x8a41594425844a 0x10a616a8308884f) (w 0x57a024c0490675 0x82c126433b80ce 0x18c187420b8496 0x73e0e781a8861f)) (q (w 0xaca1c2c19d0709 0x84125442b81e6 0x75c1244021848e 0x10b60c1815e83af) (w 0x75a217c2950559 0x1bc0b341d78112 0x88c022805080df 0x10c610b82e88447))) (q (q (w 0x29a219c22503d1 0x1a418c44358062 0x9ac18e431980b6 0x10e603d8166886f) (w 0x4c417d443b86a6 0xf541fd818102ba 0xd6c1bd83c28263 0x6a221ec3dd010a)) (q (w 0x102c120443f81ae 0x110607b81b48817 0x10c2221c26b07bd 0x9541fb42d985b2) (w 0x10c6135831487ef 0xfbe129808707dd 0x95a0e9c25503a5 0xace15882b3044a))))) (q (q (q (q (w 0xf6604683d90785 0x902222c07b011d 0x84c18d407380e6 0x10560e88414888f) (w 0x112603b82870481 0x1a14ec25d0539 0x332225c06b00da 0x7aa00cc0cb0032)) (q (w 0x1ec1ec40cb8632 0x3dc12882b687b3 0x52c020804c889b 0x6ec1c9404d8066) (w 0x113e08481648297 0x23a049c0d90125 0x9ac190445180c6 0x93400f80a288a7))) (q (q (w 0x496092838a803f 0xc4a0a0c1410355 0xaa20d5c345020e 0x8a4173426984d2) (w 0x240ef836285cf 0x964121808f0402 0x8e411d81f50786 0x8940f240098456)) (q (w 0x6f40e2839283bf 0x66e07d819a83cb 0xfda0fac2d5057d 0x99c1a8434581de) (w 0x72c0f2435184de 0x20c18c41e58376 0x6ec0f281eb0486 0x108a0f2c05b0456)))) (q (q (q (w 0x20c12141eb84aa 0xc2e16a830a8487 0x90a160c2d50581 0x65c1fc41cb8396) (w 0xc660be82fa8487 0xd420a5c1bd0295 0x16c03483638626 0x3fa11bc23b046e)) (q (w 0x9d40f940ff825e 0x8ee14b8291025f 0xfac197837b0011 0x4ba004c35506b6) (w 0xa5c0f9412f84e6 0x72c11b42978522 0x8de10d81f28397 0xb1a197c34b0119))) (q (q (w 0x7940e54125824a 0xa2414383eb06f6 0xf7421e835506b6 0x5f4115836d0322) (w 0xbaa0f2c3b50397 0x6140db4287843a 0xe741df428981da 0x2b605680ce86db)) (q (w 0x106a067c0fd0335 0x240b4419b8426 0x33e06781608013 0xf120b7c11502dd) (w 0x57207fc34d01fe 0x4dc05f438b81f6 0x4de1fd815e817f 0x69e0ca81a706c2))))))) (q (q (q (q (q (q (w 0x11221c9c24f0829 0x3d402642318462 0xfde0168444809b 0xb7610b82dd05d1) (w 0x7ca06dc0db075d 0xaf210ac21b042a 0x3f40b0421b8712 0xe2622580a4857b)) (q (w 0x91220ac0f1084d 0x57a041c3130106 0xf721a5c08d0696 0xf760ce80850822) (w 0xa61d68029076d 0x68e09381290345 0xdcc0b482ef0435 0xa4614884288437))) (q (q (w 0xfda177c28b07b9 0x1fc04143738722 0x5ec21f407f848a 0x85c10e81f28107) (w 0x1ce1198072842f 0x7e4155825f04ed 0x87602880c10176 0x232119c2d7057d)) (q (w 0x40c0d5424580c6 0x6ae0fb82c68207 0x9c40af83e705f1 0xfd213bc18300ce) (w 0xcfa155c06707fa 0xafa163c24f0526 0xb0215fc2df03aa 0xe2a011c1f50046)))) (q (q (q (w 0xc041af42c18302 0x3cc0c281b085af 0xc06117823885bf 0x15e02b80610001) (w 0x912030c02d08a1 0xfec0ae424581ba 0xaae0c182aa82bb 0x5a2119c1d50465)) (q (w 0x5f41f6433f8212 0x4240e4821a8717 0x30412f80b08437 0x97e0bc81028163) (w 0x2f605e81730181 0x103a060c1d103bd 0xbfa072c0e500ba 0xe841b183a70406))) (q (q (w 0xd7c00680590036 0x6a41c5840f039e 0x64c178840506ee 0xb34143400d82fe) (w 0x7bc13a80488037 0x5ce03680a28093 0xa220bfc1850365 0xf7a0c9c0ed0342)) (q (w 0x76a0d0c3f706d6 0x762010c2a70042 0x5a2011c1f50046 0x9220e7c22f0206) (w 0x83c15041d9829a 0x56c17341db8502 0x7be107828283bf 0x3bc002806d0091))))) (q (q (q (q (w 0x12611582aa800b 0x132036c3db0761 0x93c060404d8252 0x80e161821a8183) (w 0x57200fc20b003d 0x6e411a83190572 0xe5a0dcc17d07aa 0x7040f9420b831e)) (q (w 0x30606082330726 0xf8a108c21104d1 0x4e4121421b8306 0x10e40b482410402) (w 0x1ec1a983c904b6 0x80616b83988273 0x7e615881f90569 0x10ca0b9c03702e5))) (q (q (w 0x42400441fd83fa 0x18c1ec400980f6 0x8b4117814a846b 0x10d20a5c23d0472) (w 0xc7a120c08904a6 0x9c0f14243805a 0x926033842c83c7 0x52a105c2250415)) (q (w 0xa6c15241db83b6 0x9a6135823884b7 0xe12140c0630861 0xcbc10d4283883e) (w 0x5e40af405d80ba 0xe141ab83c08437 0x6fe0fb81be850f 0x6a125c2990495)))) (q (q (q (w 0x97415b401b82a6 0x2c405d4153856a 0x11e0948047030e 0xada058c1b90639) (w 0x10241bc40bb8442 0x6e61f3840c8253 0x4e20fec22503f9 0xc9c07d826f04ce)) (q (w 0x8ac03083730342 0x57a09cc06300f6 0x2c418a415f82fa 0x97a058c26b02fa) (w 0x16e02d80690302 0x13a009c2150025 0x3c405d4069827a 0x3960bd80e48177))) (q (q (w 0x1d41c283cb00c1 0xad40778278827b 0x6860f881ed055a 0x17205dc2750175) (w 0xcf407f405d81a6 0xb2c0a240d38002 0x32e065814a81ff 0x9e013805f011d)) (q (w 0x860f882990041 0x6641a3421584a2 0x58a0cbc001032e 0x17c15e416381f6) (w 0x88607983b080bf 0x62603381830311 0x4bc20b8237056d 0xeda11bc2c7049e)))))) (q (q (q (q (q (w 0x644072425d8746 0x97e14c830881cb 0x40c0e780c702c9 0x2d4099800b0156) (w 0xd3c19a80670172 0x59a005c22f0676 0x5a2055c0c3018a 0xc92040c1070102)) (q (w 0x204099803d0626 0x6ec06a80ab016e 0xbe411e800b037a 0xd5415582ed045e) (w 0xcd41388067026e 0xc8c1cf834f0802 0x224051400b8676 0x7a2018c03104a6))) (q (q (w 0x9fc1dc403d842e 0x2ae14b82b480cf 0x7ca05ac14d078d 0xe741dc40b7851e) (w 0x30e074837c8173 0xeb2062c1210765 0x22400340c7888e 0xbc1d940d5810e)) (q (w 0x2e0c1800a805f 0x13402882090095 0xcc07a812702a2 0x9d410f844c8067) (w 0x8c0c78206809b 0x6ca011c1f505aa 0x1f406740e9833e 0xe540b3808100b6)))) (q (q (q (w 0xd040ce81a507ca 0x5e41e983ab0646 0x9040ed83b6819f 0xbdc00b83b9019e) (w 0xe0c076844b0886 0xea41d883eb07aa 0x6741e98343074a 0x9ac1788055050a)) (q (w 0x3b4120844a802f 0xf60e1803c819f 0xeca001c0030065 0x51c1d94033829e) (w 0x40e0ab83b281eb 0xeca090c1590765 0xe41d941338292 0xee01d83b28073))) (q (q (w 0xeca01ac0350765 0x4441d9410f821e 0x46e08d83b28223 0xeca08fc11f0765) (w 0x4540b6411d823a 0x51e0b58192822b 0x30e0c1826d0185 0x10720a4c17d06ed)) (q (w 0xfc078c12101e2 0x15c18080008243 0xedc1ff81d88003 0x15e0f881ed047e) (w 0x79a0a6c26b0631 0xa4c05b414f8076 0xb2408182ea816f 0x740274151843e))))) (q (q (q (q (w 0x2bc029401d80a2 0x2be0c8840e80a7 0xa0abc1c1080d 0xa6407f40038082) (w 0x8640d0404183e6 0x5ac07b81b681ff 0x5960b5844082b3 0x7ca0b3c0f302fd)) (q (w 0x40c1cb81fb0432 0x7ca0b4c2d50522 0x3dc1688417009a 0xadc0ff81f2809b) (w 0x3de12782c702a6 0xa540a2801b0081 0x10608182d907ae 0xd60178035000d))) (q (q (w 0x3fc07781f903e5 0x3fe14a8251042a 0x7ca054c0ed0151 0x93c13a8273016a) (w 0x9a205ac295084a 0x9ac1f583d506ba 0x6d407a82de82a7 0x1d412240f581e6)) (q (w 0x97c15f81f282d7 0x43c08f416d85aa 0x7ec0b6410f8266 0x5b6081813385aa) (w 0xc5a065c27d0195 0x5fe132821103de 0xbea092c1f70249 0x9ac1ea84370356)))) (q (q (q (w 0xbec00781be8343 0x9ac1ea8153086e 0x54e02a80bc801f 0x53421b82f30249) (w 0x4960be83d504d6 0x7ca0a6c0430439 0x6ae16a829105c6 0x2ba075c0eb0445)) (q (w 0x42420140af82fa 0x69e0be81a6836b 0x18c057c0db015d 0x49c05e40db875e) (w 0x7402780990096 0x69a025c0450446 0x69409f815502a6 0x740258388809f))) (q (q (w 0x760d28045009e 0x741d680df0401 0x87c178819501aa 0xa5405b83bf000a) (w 0x3bc0be827b0526 0x94407782b104a2 0x9ac1dd80db000b 0x3941d7401d84c6)) (q (w 0xd8a025c01d0762 0x33400c8303040a 0x2cc1af83370742 0x103c041805900ca) (w 0x5ec13d80d7032a 0xeb200cc01d0762 0x34407382af0452 0x9441318019001a)))))))) (q (q (q (q (q (q (q (w 0xec413583bb0096 0xa44010400d803a 0xd94112821f03e6 0x341df8251085e) (w 0x98c13583bb0096 0x660c08162801b 0x78a00ec26b0775 0x9c41d8404b837a)) (q (w 0xeb406c8368809f 0xebc131804f082a 0x2da02cc3bf003a 0x341da805902a2) (w 0x1d41e84059803a 0x59c1d6818d01b2 0x5140278127082a 0xebc1318059052a))) (q (q (w 0x341da8103003a 0xadc138822080b3 0x196131824f044a 0x4140a180710121) (w 0x7840e3835107f2 0xd9c00c821b0096 0x974194832d07f6 0x105410683ad01b2)) (q (w 0x18c01682630856 0x13c1378267075e 0x1941db80590586 0x12e00e800d076a) (w 0x6410d82cf05f9 0xca419383fb0742 0x9bc133806304ba 0x11403482e08033)))) (q (q (q (w 0x3641d681df02b6 0xefc10f82c90032 0x9ec1498295016e 0x13c07983bd0096) (w 0xed403283af00b2 0xefa00cc01d001a 0xebc11981ab027a 0x19402c8019076e)) (q (w 0x6600e800d076a 0xec4022c2510099 0xed400c801d04e2 0x44000400d801a) (w 0x43408e802506de 0x5841ba80f90202 0xfec1f58353068e 0x60419483270332))) (q (q (w 0xd2c04683cf02f2 0x1d406e8103001a 0xa0c1df816d077a 0x61dd83af00c6) (w 0xebc00084530769 0x5dc0a040018776 0x3ec18882f48023 0xaa4176820f069a)) (q (w 0xf541c3823904b2 0xcc40dd83fb07d6 0x974121836f0652 0x661db802d00c6) (w 0xbd411681bb0621 0xfac1ea8239047a 0x3406e8018803b 0x661d783bb0002))))) (q (q (q (q (w 0x8f417a805f037d 0x18c1fd83eb07aa 0xca403183eb0826 0x774140818102d6) (w 0xeec000800d0032 0xa40494001875e 0x1e41e64019875a 0x6f418680d3031a)) (q (w 0xfac11c823d045e 0xa6031832907f6 0x6c4030818d0799 0xb61d7816f00ea) (w 0xca40168175026d 0x1d41d8806101e6 0x2e1d780630016 0xa1c1aa828d0039))) (q (q (w 0xc540c082f1070a 0x3c200ec063076e 0x1d4021808f004a 0xa5407480290032) (w 0xc540ba801d077e 0x3403680f300c6 0xedc1da81030002 0xbc413b4019875e)) (q (w 0xec41628041077e 0x40c1eb80f701e6 0x41da8019044a 0x400583b48033) (w 0xcfa005c3b70032 0xef403a824907d2 0x2c00c83af0182 0x8da00cc3b10002)))) (q (q (q (w 0xed4005801901e6 0x3419040018002 0x15a000c001075e 0xbc089400b8536) (w 0xd200cc11b018a 0x7605380a500d6 0x21c06a80350151 0xfc06a401d803a)) (q (w 0xeb401c80510142 0x5c18d820d0426 0x40c07683b7001a 0x7200bc00100da) (w 0x76000806d01da 0x40c00b8147077d 0x1b4000808b07e2 0x4241ca4017876a))) (q (q (w 0x532012c017077a 0x3ac12d8145030e 0x27c04e80ed02b6 0x7340e380ca8053) (w 0x66c0f082a30376 0xd6c1f583670706 0xac161835506b2 0x65a016c0e10426)) (q (w 0xc8c08b82c101fa 0x1f415183870656 0x113c19f80810192 0xac10980e1005a) (w 0x64a015c1090586 0xac1d6815b0052 0xa60368001001a 0x7ca016c0470289)))))) (q (q (q (q (q (w 0x264075825b03ae 0x96c0a2402f8896 0x35404a800301d6 0x56c0c9802f003e) (w 0xa4010802b075a 0x3b400b8025077e 0x1b4000800d076a 0x492001c3b7077a)) (q (w 0xe6c1b0810b0262 0x5f407181910352 0x57407d81a0802f 0x7c1b08010803f) (w 0x460be80e3071a 0xef400bc00d002d 0x72001c3bb0006 0xed4000808b07e2))) (q (q (w 0xeec1ca83be803b 0xc129801d0212 0x55a00fc3bd0002 0x94c03680cf0132) (w 0xb6c09640218002 0x14c08c81fb0036 0x7cc0108031000e 0x774005824b02e6)) (q (w 0xed400080ed04a6 0x2e001806d003e 0xdc01e82990059 0x21c04480d50896) (w 0xed4076801f0016 0x4001825300da 0xef400b83ba8007 0x6e40af40038006)))) (q (q (q (w 0x34051805502fa 0x403680ef04a2 0xeb401c812101aa 0x74006814901be) (w 0x2e036800104a2 0xc00580ff077d 0xa00bc00100da 0x6e000806d008a)) (q (w 0x10341cf83410369 0xed407f817d077e 0xef400680170036 0x5e000806d0006) (w 0x1b400180450769 0x2c1df401b8002 0x1b40018017016a 0x35408a84188017))) (q (q (w 0x2c002812f07c2 0x3bc00b801b034a 0x1b4000800304a2 0x112c088811e8007) (w 0xe4063400b8136 0xefc076800d0142 0xed4081800b02da 0xc00e808b07e2)) (q (w 0xeb200bc00100da 0x61400a8213043a 0x25c08780c50636 0xefc005801701aa) (w 0xfc4076810302da 0x22c00683b5003a 0x2e001800100da 0x6440d480b106c1))))) (q (q (q (q (w 0x2c00ac17d01c6 0xbda005c3b70776 0xfac1ea814b00b6 0xbc4083820f074a) (w 0x5e1ca831b07a6 0x5c1df818f0265 0x2c1da8003001a 0x5fa006c3b70776)) (q (w 0xedc00880b106fe 0x3400583bb01c6 0x75414982468017 0x1141da8005025e) (w 0x1b4000800b04a2 0x1bc12640058006 0x7441e983ab0682 0xc12983bf033a))) (q (q (w 0x2e1dd8001000a 0x1a006c1d103e9 0x2c1c981d30026 0x94c1f781d1001a) (w 0x60008003000a 0x19a001c3bf0172 0xf2421040058002 0xf1409783490566)) (q (w 0x6cc0b3817505ba 0x1241d8810300f6 0x1e1d780010772 0x9fc1d780dd0469) (w 0xc3a005c0010772 0x41dc83b70392 0x2ec055400d875e 0x3641d6822904ae)))) (q (q (q (w 0x1741d880f3001a 0xebc03b82ef077e 0x7241da800b0776 0xef41db80010772) (w 0x48c09d80ac801b 0x1fc199838f05a6 0x9c1188073060a 0xc9c19c837b0756)) (q (w 0x71421d835b0682 0xbbc02e819d070a 0xefc14582f100ee 0xee400682bb02d2) (w 0x2c1dd83af0002 0xee2006c3b7076a 0xedc1d780010272 0x4bc215400d801a))) (q (q (w 0x1c17482d9060e 0xed407982250206 0xefc004800b0776 0x1741d88063073a) (w 0xebc00083b900ee 0xdb2003c3bd001a 0xee400680070416 0xed400583bb0002)) (q (w 0x1e1d78063015e 0xf0a004c103028d 0xefc178826b0252 0x2e00083b904fe) (w 0x241d8826d0701 0x41dc827f0016 0xef2005c3b5000e 0x41dc82030046))))))) (q (q (q (q (w 0xee41b6800d876e 0xb0400740118002 0x77419f835507f6 0xec2007c3bd0022) (w 0x6bc14e8261017e 0x10a4061819f035a 0x89c16283ad0616 0xb6417281f3041a)) (q (w 0xb540c783f3072e 0xee4007839d077e 0x3e008829f0002 0xee4084822b0815) (w 0x30c1d640138002 0x83411382c50762 0x63c1cb82e50326 0xef200bc00705aa))) (q (q (w 0x3c00180170026 0xed400580050022 0x404283b8800b 0x16c2054005800a) (w 0x8ac135808506e2 0xec4001800904fe 0xee41da80050306 0x1600a80070002)) (q (w 0x51c07a8033033d 0x68c0c5400986da 0x40c0ac816502e2 0xed400283bb000e) (w 0x2c0b480188017 0xf94095818b026a 0x40c0ac816502e2 0xed400283bb000e)))) (q (q (w 0xee41da83e50012 0x141dd80070002 0xee40e583b68013 0x7f2005c0090002) (w 0x6440c483b101de 0x954112803b029e 0x41dc80090016 0x3400283bb000e)) (q (w 0x41dc80850006 0xedc00083b903ca 0xd1411d81ea8003 0x4001806d01de) (w 0x380050776 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2298062 : (runProg 5 (evenMask 217) (s2298062,get4 s2298062 0) p2298062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h60 h64 h91 h114 h116 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u42 := (R (R (R Z4121 u60 60) u106 106) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2298062 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1969 37),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u27 (R u15 Z529 15) 27),Z2390,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,⟨Z936,(R (R Z3234 u59 59) u64 64),Z936,Z936⟩,⟨(R u62 (R u26 Z1518 26) 62),Z3760,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩⟩,⟨⟨(R u65 Z129 65),Z2052,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z612,(R (R Z2456 u44 44) u64 64),Z612,Z612⟩,⟨(R Z1041 u116 116),Z3337,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1588,Z3880,Z1588,Z1588⟩⟩,⟨⟨Z285,(R (R Z2193 u44 44) u59 59),Z285,Z285⟩,⟨Z723,(R (R (R Z2642 u113 113) u116 116) u123 123),Z723,Z723⟩,⟨Z1187,Z3515,Z1187,Z1187⟩,(R u114 Z1750 114)⟩,⟨⟨(R u42 Z474 42),(R u101 Z2317 101),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u15 Z786 15),(R Z2858 u117 117),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3615,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R Z1843 u44 44)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1988 101),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z547,(R u15 Z2400 15),Z547,Z547⟩,⟨(R u27 Z945 27),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1548 u90 90) u126 126),Z3792,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩⟩,⟨⟨Z159,(R u120 Z2057 120),Z159,Z159⟩,⟨Z617,(R (R Z2461 u44 44) u64 64),Z617,Z617⟩,⟨(R u85 Z1062 85),Z3433,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3885,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z291,(R Z2218 u105 105),Z291,Z291⟩,⟨(R u15 Z743 15),(R u120 (R u114 Z2791 114) 120),(R u15 Z743 15),(R u15 Z743 15)⟩,⟨(R u120 Z1215 120),Z3563,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z1773⟩,⟨⟨(R u42 (R u26 Z479 26) 42),(R u42 Z2340 42),(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,⟨Z792,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z792,Z792⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z3661,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩,(R Z1870 u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2022,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z590 u28 28) u44 44),Z2411,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z972,Z3318,Z972,Z972⟩,⟨(R u27 (R u15 Z1559 15) 27),Z3830,(R u27 (R u15 Z1559 15) 27),(R u27 (R u15 Z1559 15) 27)⟩⟩,⟨⟨Z176,(R u57 Z2076 57),Z176,Z176⟩,⟨(R (R Z670 u69 69) u79 79),(R Z2484 u128 128),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1083 21),Z3439,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R Z1655 u128 128),(R (R Z3958 u60 60) u124 124),(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩,⟨⟨Z405,Z2256,Z405,Z405⟩,⟨Z777,Z2824,Z777,Z777⟩,⟨Z1222,Z3570,Z1222,Z1222⟩,Z1799⟩,⟨⟨(R u27 Z515 27),(R u62 (R u42 Z2348 42) 62),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z818,(R u62 (R u57 Z3106 57) 62),Z818,Z818⟩,⟨(R u85 Z1475 85),Z3707,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u101 Z1895 101)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u120 Z2045 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z605,Z2420,Z605,Z605⟩,⟨(R Z1014 u28 28),Z3327,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z3874,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩⟩,⟨⟨Z184,(R (R (R u42 Z2140 42) u44 44) u58 58),Z184,Z184⟩,⟨Z697,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z697,Z697⟩,⟨(R u21 Z1140 21),Z3465,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1712,(R (R Z4130 u60 60) u124 124),Z1712,Z1712⟩⟩,⟨⟨(R u26 Z465 26),(R u37 Z2278 37),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u15 Z782 15),(R u120 Z2840 120),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u120 Z1227 120),Z3577,(R u120 Z1227 120),(R u120 Z1227 120)⟩,(R Z1813 u97 97)⟩,⟨⟨(R u27 Z520 27),(R (R Z2380 u106 106) u126 126),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z883,(R u62 (R Z3183 u58 58) 62),Z883,Z883⟩,⟨(R u62 (R u26 Z1507 26) 62),Z3718,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z1972 37),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z530 15),(R u15 Z2391 15),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u27 Z941 27),(R (R Z3236 u59 59) u64 64),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u62 (R u26 Z1519 26) 62),Z3762,(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z2053 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z613,(R Z2457 u44 44),Z613,Z613⟩,⟨(R u21 Z1050 21),Z3339,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z1605 u79 79) u91 91),Z3881,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩⟩,⟨⟨Z287,(R (R Z2194 u44 44) u59 59),Z287,Z287⟩,⟨(R u15 Z725 15),Z2657,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1188,Z3517,Z1188,Z1188⟩,(R u114 Z1754 114)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z2329,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u15 Z787 15),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z3632,(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R (R u26 Z1314 26) u28 28) u58 58)⟩,(R Z1844 u44 44)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u101 Z1995 101),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z565,(R u15 Z2401 15),Z565,Z565⟩,⟨(R u27 Z954 27),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1551 u90 90) u126 126),Z3810,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩⟩,⟨⟨Z160,(R u57 (R u42 Z2067 42) 57),Z160,Z160⟩,⟨(R u15 Z621 15),Z2472,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u85 Z1066 85),Z3434,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3886,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z2219 u105 105) u123 123),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨(R u15 Z747 15),(R u120 (R u114 Z2792 114) 120),(R u15 Z747 15),(R u15 Z747 15)⟩,⟨Z1216,Z3564,Z1216,Z1216⟩,Z1774⟩,⟨⟨Z486,(R u62 (R u42 Z2341 42) 62),Z486,Z486⟩,⟨Z814,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z814,Z814⟩,⟨Z1437,Z3665,Z1437,Z1437⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2029,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z591 u28 28) u44 44),Z2413,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z988 u81 81) u91 91),Z3321,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R u27 Z1560 27),Z3854,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨Z178,(R u57 Z2080 57),Z178,Z178⟩,⟨Z678,(R Z2485 u128 128),Z678,Z678⟩,⟨(R u21 Z1086 21),Z3445,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R Z1656 u128 128),(R (R Z4031 u60 60) u124 124),(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z2258,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u15 Z778 15),(R (R Z2829 u53 53) u56 56),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u120 Z1223 120),Z3572,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z1801⟩,⟨⟨Z516,Z2359,Z516,Z516⟩,⟨Z819,(R u62 (R u57 Z3112 57) 62),Z819,Z819⟩,⟨(R u85 Z1481 85),Z3708,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2048,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z606,Z2425,Z606,Z606⟩,⟨(R Z1037 u116 116),Z3328,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u27 Z1571 27),Z3875,(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨Z187,(R (R (R u42 Z2141 42) u44 44) u58 58),Z187,Z187⟩,⟨Z718,Z2594,Z718,Z718⟩,⟨(R u21 Z1145 21),Z3488,(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R u42 Z1723 42),(R (R Z4138 u60 60) u124 124),(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),(R u37 Z2287 37),(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,⟨(R u15 Z783 15),(R u120 Z2841 120),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u120 Z1228 120),Z3578,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z1814 u97 97)⟩,⟨⟨(R u27 Z522 27),Z2382,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u26 Z894 26),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u26 Z1512 26),Z3722,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 Z1974 37),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u15 Z2392 15),(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,⟨Z943,(R Z3237 u59 59),Z943,Z943⟩,⟨Z1529,Z3763,Z1529,Z1529⟩⟩,⟨⟨Z141,(R u120 Z2054 120),Z141,Z141⟩,⟨Z614,(R (R Z2458 u44 44) u64 64),Z614,Z614⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3375,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1606,Z3882,Z1606,Z1606⟩⟩,⟨⟨Z288,(R (R Z2195 u44 44) u59 59),Z288,Z288⟩,⟨(R u15 Z727 15),Z2753,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1193,Z3521,Z1193,Z1193⟩,Z1770⟩,⟨⟨(R u26 Z476 26),(R u42 Z2330 42),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z789,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z789,Z789⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z3639,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,(R Z1865 u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2011,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R u15 Z2402 15),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u27 Z956 27),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1553,Z3816,Z1553,Z1553⟩⟩,⟨⟨Z161,(R u57 (R u42 Z2070 42) 57),Z161,Z161⟩,⟨(R Z643 u5 5),(R Z2482 u128 128),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3436,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1633,(R (R Z3915 u60 60) u124 124),Z1633,Z1633⟩⟩,⟨⟨Z400,(R (R Z2220 u105 105) u123 123),Z400,Z400⟩,⟨(R u15 Z748 15),(R u120 Z2795 120),(R u15 Z748 15),(R u15 Z748 15)⟩,⟨(R u120 Z1217 120),Z3566,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z1775⟩,⟨⟨Z496,(R u62 Z2345 62),Z496,Z496⟩,⟨Z815,(R u57 Z2924 57),Z815,Z815⟩,⟨(R (R (R Z1442 u90 90) u91 91) u124 124),Z3668,(R (R (R Z1442 u90 90) u91 91) u124 124),(R (R (R Z1442 u90 90) u91 91) u124 124)⟩,(R u101 Z1889 101)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z599,Z2414,Z599,Z599⟩,⟨Z989,Z3322,Z989,Z989⟩,⟨(R u15 Z1563 15),Z3861,(R u15 Z1563 15),(R u15 Z1563 15)⟩⟩,⟨⟨Z181,(R u42 Z2135 42),Z181,Z181⟩,⟨Z694,(R Z2486 u128 128),Z694,Z694⟩,⟨(R u85 Z1107 85),Z3456,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1657 u128 128),(R (R Z4076 u60 60) u124 124),(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨Z459,Z2267,Z459,Z459⟩,⟨(R u15 Z779 15),(R u120 Z2837 120),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u120 Z1224 120),Z3574,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z1808⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z2370,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨Z820,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z820,Z820⟩,⟨Z1500,Z3713,Z1500,Z1500⟩,(R u37 Z1910 37)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u120 Z2049 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z607,(R Z2430 u79 79),Z607,Z607⟩,⟨(R Z1038 u116 116),Z3331,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z3876,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R u42 Z2143 42) u44 44) u58 58),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z719,(R Z2618 u59 59),Z719,Z719⟩,⟨(R u85 Z1171 85),Z3495,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u42 Z1727 42),(R (R Z4151 u60 60) u124 124),(R u42 Z1727 42),(R u42 Z1727 42)⟩⟩,⟨⟨(R u26 Z471 26),(R u101 Z2304 101),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u15 Z784 15),(R u120 Z2842 120),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z3579,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩,Z1818⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R u15 Z2386 15),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u26 Z897 26),(R (R Z3232 u59 59) u64 64),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u62 (R u26 Z1513 26) 62),Z3756,(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩,(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1985 101),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z542,(R u15 Z2395 15),Z542,Z542⟩,⟨(R u27 Z944 27),Z3257,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1540,Z3764,Z1540,Z1540⟩⟩,⟨⟨Z156,(R u120 Z2056 120),Z156,Z156⟩,⟨Z616,(R (R Z2460 u44 44) u64 64),Z616,Z616⟩,⟨(R u85 Z1060 85),Z3432,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3883,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨Z290,(R (R Z2217 u105 105) u123 123),Z290,Z290⟩,⟨(R u15 Z736 15),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1213,Z3524,Z1213,Z1213⟩,Z1771⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R u62 (R u42 Z2335 42) 62),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z791,(R (R u120 Z2909 120) u128 128),Z791,Z791⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z3656,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,(R Z1869 u116 116)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2016,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z589 u28 28) u44 44),Z2409,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z969,Z3317,Z969,Z969⟩,⟨(R u15 Z1556 15),Z3821,(R u15 Z1556 15),(R u15 Z1556 15)⟩⟩,⟨⟨Z175,(R u57 (R u42 Z2074 42) 57),Z175,Z175⟩,⟨Z650,Z2483,Z650,Z650⟩,⟨(R u21 Z1081 21),Z3437,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1638,(R (R Z3937 u60 60) u124 124),Z1638,Z1638⟩⟩,⟨⟨Z403,Z2254,Z403,Z403⟩,⟨(R u15 Z750 15),Z2823,(R u15 Z750 15),(R u15 Z750 15)⟩,⟨Z1219,Z3569,Z1219,Z1219⟩,Z1796⟩,⟨⟨Z512,(R u62 (R u42 Z2346 42) 62),Z512,Z512⟩,⟨Z816,(R u57 Z2926 57),Z816,Z816⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3670,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,(R u101 Z1891 101)⟩⟩,⟨⟨⟨Z88,(R u120 Z2043 120),Z88,Z88⟩,⟨Z600,Z2416,Z600,Z600⟩,⟨(R Z1013 u28 28),Z3325,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z3866,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩⟩,⟨⟨Z182,(R (R (R u42 Z2138 42) u44 44) u58 58),Z182,Z182⟩,⟨Z696,(R Z2487 u128 128),Z696,Z696⟩,⟨(R u85 Z1112 85),Z3460,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z1658 u128 128),(R (R Z4111 u60 60) u124 124),(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z2273 u106 106) u124 124),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u15 Z780 15),(R u120 Z2838 120),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u120 Z1226 120),Z3575,(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z1809⟩,⟨⟨(R u15 Z519 15),(R (R Z2376 u106 106) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z822,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z822,Z822⟩,⟨(R u62 Z1504 62),Z3716,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u37 Z1911 37)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u120 Z2051 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z611,Z2435,Z611,Z611⟩,⟨(R Z1040 u116 116),Z3333,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1583,Z3879,Z1583,Z1583⟩⟩,⟨⟨Z284,Z2170,Z284,Z284⟩,⟨Z721,(R (R (R Z2641 u113 113) u116 116) u123 123),Z721,Z721⟩,⟨Z1182,Z3512,Z1182,Z1182⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z4166 u60 60) u124 124),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨(R u26 Z473 26),(R u101 Z2311 101),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u15 Z785 15),Z2849,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z3614,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩,Z1822⟩,⟨⟨(R u15 Z525 15),(R u15 Z2389 15),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z3233 u59 59) u64 64),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u62 Z1516 62),Z3759,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u101 Z1939 101)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2298062 ok2298062)
