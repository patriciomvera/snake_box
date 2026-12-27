import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (lf 57349) (lf 62125695688721) (lf 8855446076609906966728) (lf 17114833147)) (node (lf 113811198713999) (lf 136901614297257) (lf 9298167940976811278492) (lf 3227941)) (node (lf 2214813719) (lf 17248526513) (lf 8781695141208057757862) (lf 2031736)) (node (lf 26940786663433) (lf 14631420108) (lf 140203907735759) (lf 26940786663433))) (node (node (lf 11074084997) (lf 16174686377) (lf 1761367) (lf 1153060609606910140)) (node (lf 14161191059) (lf 1548349) (lf 8523604055) (lf 3277117)) (node (lf 55528357437477) (lf 15369576645) (lf 132506789388457) (lf 126455112319016)) (node (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 62129655382064) (lf 8560118009301034107016))) (node (node (lf 10134610055) (lf 32988906012708) (lf 2040009) (lf 9445881518900173848766)) (node (lf 810733704834072708) (lf 12685058221) (lf 53332488618016) (lf 3178833)) (node (lf 125905692565637) (lf 12027736550504854511622) (lf 62129722466349) (lf 139650191573046)) (node (lf 12685025453) (lf 16040714439) (lf 67076786634802) (lf 12685025453))) (node (node (lf 110512261111943) (lf 30239925518358) (lf 68725987057693) (lf 17249050849)) (node (lf 119859250946194) (lf 8523341879) (lf 1062977070778040484) (lf 3219847)) (node (lf 100617059377319) (lf 40136872591368) (lf 1135039063399170220) (lf 126459138850916)) (node (lf 4228243471) (lf 62128917192777) (lf 17114783959) (lf 4228243471)))) (node (node (node (lf 1204357) (lf 11216124826914795126800) (lf 6107619411) (lf 17114816699)) (node (lf 7674638247921714299016) (lf 1116994424628740264) (lf 6510338139) (lf 3309863)) (node (lf 6375858209) (lf 1153025970829459632) (lf 132506789404901) (lf 98966515908636)) (node (lf 26391030841352) (lf 7315529805) (lf 140203773452463) (lf 26391030841352))) (node (node (lf 11074183301) (lf 3959857203) (lf 51682885648454) (lf 2089087)) (node (lf 12013756563) (lf 33538661785629) (lf 140202833862863) (lf 3293509)) (node (lf 29140078338053) (lf 13758931077) (lf 136905372803241) (lf 109963242962996)) (node (lf 1433773) (lf 7449747535) (lf 9445818464107210014928) (lf 1433773))) (node (node (lf 13355901063) (lf 32988905898004) (lf 4501428942933745877018) (lf 141304359002337)) (node (lf 47832446984211) (lf 16980091053) (lf 6913040483) (lf 3309923)) (node (lf 1026919682631049348) (lf 127008023109831) (lf 13429734148748914294828) (lf 136352864600136)) (node (lf 15906218149) (lf 16040714383) (lf 2023603) (lf 15906218149))) (node (node (lf 110512261177481) (lf 105015642742935) (lf 139103322218715) (lf 3162371)) (node (lf 33537319477269) (lf 12819292335) (lf 1892455) (lf 98965710602256)) (node (lf 127005875314855) (lf 110514274869385) (lf 62129856897103) (lf 131956831289446)) (node (lf 12819243183) (lf 101553901350691461298487312) (lf 16577650871) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 16174686383) (lf 1794259) (lf 68727732019261)) (node (lf 1204243) (lf 12819341499) (lf 69825498701903) (lf 3244331)) (node (lf 6509830161) (lf 1153024871049330848) (lf 136905372803303) (lf 126454307012636)) (node (lf 101716705222821) (lf 3984911095072614285324) (lf 1144046262788145326) (lf 101716705222821))) (node (node (lf 4764803079) (lf 12282405043) (lf 14967038151) (lf 69827176415294)) (node (lf 29139004465157) (lf 11658617006051033448476) (lf 1144036915530088654) (lf 3293511)) (node (lf 10773348923201055662084) (lf 47834058006599) (lf 9150666052579047833768) (lf 139650057355316)) (node (lf 1417261) (lf 7449862223) (lf 9445818464106941382832) (lf 1417261))) (node (node (lf 22541129293831) (lf 846777897163571348) (lf 16846119067) (lf 141304358904033)) (node (lf 47832446984199) (lf 139100905971869) (lf 1876069) (lf 3342701)) (node (lf 30239321546759) (lf 963883583378350214) (lf 132507057823917) (lf 136353804124246)) (node (lf 8707709976289488437388) (lf 62127843434569) (lf 1859795) (lf 8707709976289488437388))) (node (node (lf 24740957888517) (lf 9076626847213796245654) (lf 15101305037) (lf 3252619)) (node (lf 51131384569877) (lf 140200551833775) (lf 60480052543526) (lf 1474612)) (node (lf 127005338427527) (lf 15638012101) (lf 69826438291535) (lf 138554572243056)) (node (lf 16040452263) (lf 132505178595473) (lf 1153058410315186360) (lf 16040452263)))) (node (node (node (lf 4630683653) (lf 11879686289) (lf 14161584277) (lf 68727664771132)) (node (lf 3422740499) (lf 16845889723) (lf 6376087639) (lf 3178801)) (node (lf 15100813457) (lf 55530236715013) (lf 136904835915945) (lf 100066832859176)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 62129856716849) (lf 6789194545579406164104))) (node (node (lf 9597689991) (lf 12282388627) (lf 1761481) (lf 9445881521099734106334)) (node (lf 99516339626117) (lf 16980091067) (lf 53332622934096) (lf 3244363)) (node (lf 99517145063557) (lf 56629748359175) (lf 62129722662989) (lf 126456051843126)) (node (lf 4094009381) (lf 14966989007) (lf 1007667) (lf 4094009381))) (node (node (lf 9740061023700435124228) (lf 1499191) (lf 53332555816989) (lf 141304224751841)) (node (lf 117657878806662) (lf 69823216705591) (lf 55531914428452) (lf 3309935)) (node (lf 56628540137479) (lf 1646665) (lf 139104127590605) (lf 126458870415456)) (node (lf 7449485359) (lf 62127843418185) (lf 17114800375) (lf 7449485359))) (node (node (lf 112711552966797) (lf 101717107974313) (lf 139103322218653) (lf 3178761)) (node (lf 8117414157133615939732) (lf 17248542905) (lf 128108608413863) (lf 1835104)) (node (lf 1035927981531652230) (lf 181425459019852) (lf 13503584176538181550126) (lf 139654889193596)) (node (lf 8781505959783715618958) (lf 132505178579089) (lf 8389615675) (lf 8781505959783715618958))))) (node (node (node (node (lf 155655) (lf 62125695672361) (lf 8855446076609906933904) (lf 16980599003)) (node (lf 113261375774854) (lf 12416622761) (lf 1826911) (lf 3309861)) (node (lf 4228128795) (lf 17248493745) (lf 9076843046387410583718) (lf 2064508)) (node (lf 26940786647049) (lf 1679437) (lf 140203907735727) (lf 26940786647049))) (node (node (lf 13221568645) (lf 16174686353) (lf 52232641470487) (lf 1153060609606779068)) (node (lf 10403111059) (lf 33539064504349) (lf 8523604047) (lf 3350935)) (node (lf 29139809902597) (lf 13490495621) (lf 136904835899561) (lf 131952670539816)) (node (lf 385069) (lf 1695823) (lf 132507192107185) (lf 385069))) (node (node (lf 11208351879) (lf 32988906012692) (lf 136354475983048) (lf 9408965512754617893054)) (node (lf 1237015) (lf 12685058205) (lf 15101321377) (lf 3178845)) (node (lf 125906229436549) (lf 127007486189767) (lf 68726792429645) (lf 123158724870216)) (node (lf 15906250925) (lf 13893165199) (lf 2056439) (lf 15906250925))) (node (node (lf 92918464454789) (lf 34088551759894) (lf 68725718491165) (lf 17249018097)) (node (lf 1286173) (lf 8523341871) (lf 1044961022799544484) (lf 1179664)) (node (lf 96218610196615) (lf 43985364631560) (lf 1135037413527748780) (lf 131956697071716)) (node (lf 7449600047) (lf 53331750363153) (lf 17114783927) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 11879702697) (lf 5839151123) (lf 16846119099)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 53332690001999) (lf 3326247)) (node (lf 4228079639) (lf 1153025970829459616) (lf 136904835916005) (lf 100066027552796)) (node (lf 26391030824968) (lf 6241755205) (lf 131407143362735) (lf 26391030824968))) (node (node (lf 13221798021) (lf 3557187603) (lf 51682885648406) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 68723570810925) (lf 140202699612375) (lf 3342661)) (node (lf 55528894341157) (lf 15369543813) (lf 132506789159081) (lf 125356405981236)) (node (lf 1532077) (lf 6375989319) (lf 9445818464107210014896) (lf 1532077))) (node (node (lf 13356032135) (lf 103916265447573) (lf 14967087323) (lf 17249067261)) (node (lf 3691175943) (lf 16980091037) (lf 194620404039779) (lf 3342691)) (node (lf 1368103) (lf 118211393151111) (lf 13429788193594314162220) (lf 139651399532616)) (node (lf 12684992653) (lf 8781650092566125265038) (lf 2056419) (lf 12684992653))) (node (node (lf 900799099506311300) (lf 7010591510958326464662) (lf 16980353243) (lf 3187075)) (node (lf 51129505521685) (lf 17114325175) (lf 61029808365607) (lf 125353990062096)) (node (lf 127004935774343) (lf 13490512009) (lf 62129856897071) (lf 136354877866086)) (node (lf 16040468655) (lf 132505178595529) (lf 2039929) (lf 16040468655)))) (node (node (node (lf 2483101701) (lf 11879686313) (lf 1728659) (lf 68726792364093)) (node (lf 1543675923) (lf 12685107379) (lf 6510338127) (lf 3260715)) (node (lf 53328528777233) (lf 1613893) (lf 132506789404873) (lf 131951865233436)) (node (lf 101716168319113) (lf 14027432133) (lf 1144045712428351662) (lf 101716168319113))) (node (node (lf 2617434119) (lf 12550840499) (lf 14430036119) (lf 69826371108926)) (node (lf 1243008891726479364) (lf 11658900734477227884572) (lf 1843297) (lf 3342663)) (node (lf 99517413531813) (lf 56630151028807) (lf 9150666052578913616040) (lf 109963377180726)) (node (lf 3288703013) (lf 7449731087) (lf 9445818463007429755056) (lf 3288703013))) (node (node (lf 40134925950983) (lf 828761849185206420) (lf 9224371956933029675162) (lf 17249067249)) (node (lf 118209782145171) (lf 139100905906333) (lf 55531981545509) (lf 3211631)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 139104396091597) (lf 138552827412566)) (node (lf 1433647) (lf 62128917192783) (lf 1859763) (lf 1433647))) (node (node (lf 86321394720901) (lf 9076653869361651826838) (lf 16980386013) (lf 3293443)) (node (lf 2213753419977885646860) (lf 12819341497) (lf 56631426072614) (lf 1490998)) (node (lf 127005875298439) (lf 13490495625) (lf 69826438291503) (lf 139654083887216)) (node (lf 12819226767) (lf 132505178579145) (lf 2056315) (lf 12819226767)))) (node (node (node (lf 4630814725) (lf 16174686381) (lf 1810629) (lf 68726725247036)) (node (lf 5570224147) (lf 12550824091) (lf 8523604059) (lf 3211569)) (node (lf 123156108116112) (lf 1459208065542299652) (lf 128108608430249) (lf 109962437656616)) (node (lf 8560118009301034123428) (lf 13758931085) (lf 62129789829200) (lf 8560118009301034123428))) (node (node (lf 10134560903) (lf 837769598330101906) (lf 2040023) (lf 9445881521099734106302)) (node (lf 10537312389) (lf 103916399665309) (lf 53332622934048) (lf 3260747)) (node (lf 125906229469349) (lf 56630687948871) (lf 62129722662957) (lf 131953610063926)) (node (lf 7315234853) (lf 16040730831) (lf 811091) (lf 7315234853))) (node (node (lf 9740205138888510980100) (lf 34638307581975) (lf 68725718605853) (lf 17249050873)) (node (lf 6107144219) (lf 8523341883) (lf 59380406452260) (lf 3342703)) (node (lf 10846928735012546469894) (lf 44535120453641) (lf 139104127590573) (lf 131956428636256)) (node (lf 4228243495) (lf 44535388905489) (lf 16712130791) (lf 4228243495))) (node (node (lf 918828891648401540) (lf 136901614297269) (lf 16980353229) (lf 3211529)) (node (lf 8117414157133615939724) (lf 17248542897) (lf 131407143297191) (lf 1867876)) (node (lf 1384489) (lf 1695949) (lf 140203907735783) (lf 1384489)) (node (lf 1450033) (lf 132506252353737) (lf 8523833435) (lf 1450033))))) (node (node (node (node (lf 141838207991812) (lf 62125695639569) (lf 8855446076609772716176) (lf 16980598971)) (node (lf 26940249612297) (lf 16711622837) (lf 53332690034775) (lf 3211559)) (node (lf 4228128791) (lf 17248493729) (lf 9076870068535266164902) (lf 2080894)) (node (lf 26391030841380) (lf 5436448837) (lf 132507191861423) (lf 26391030841380))) (node (node (lf 11074117765) (lf 1466419) (lf 47834326425623) (lf 1139548160517701820)) (node (lf 12013723795) (lf 68723570860085) (lf 140202833862875) (lf 3178821)) (node (lf 55528894308389) (lf 125907571875973) (lf 128108474212521) (lf 138549740404776)) (node (lf 483373) (lf 5436465223) (lf 141303419363505) (lf 483373))) (node (node (lf 13355835527) (lf 29140413874196) (lf 1794139) (lf 141304359002361)) (node (lf 3691175955) (lf 16980091061) (lf 9445746397716005126304) (lf 3277149)) (node (lf 810742502202318980) (lf 113812943986823) (lf 68726792429613) (lf 126457259802696)) (node (lf 12684992677) (lf 16040845519) (lf 2023651) (lf 12684992677))) (node (node (lf 110510650499205) (lf 105015777091735) (lf 12839366271999406604316) (lf 17248952545)) (node (lf 18143888236565) (lf 12819325111) (lf 1062975421309026468) (lf 85771570872336)) (node (lf 127005338443943) (lf 43985364615176) (lf 1957999) (lf 136354743648356)) (node (lf 4058562945784431820814) (lf 62127843385361) (lf 16577781975) (lf 4058562945784431820814)))) (node (node (node (lf 9798992004) (lf 132503030849705) (lf 6107586579) (lf 1144052860663316666)) (node (lf 7674638256168252850312) (lf 4094124083) (lf 69825498701911) (lf 3162411)) (node (lf 1318945) (lf 1153025970829394080) (lf 128108608659657) (lf 117658213859356)) (node (lf 101716168335525) (lf 7315497029) (lf 140203773255855) (lf 101716168335525))) (node (node (lf 1543577607) (lf 3959873587) (lf 47834259308566) (lf 69827176546398)) (node (lf 1220629) (lf 68723570810909) (lf 140202699579599) (lf 3211591)) (node (lf 55528894275589) (lf 1026932878649892996) (lf 9150666052579048063176) (lf 126455917625396)) (node (lf 1532079) (lf 7449731143) (lf 8892402629997261095088) (lf 1532079))) (node (node (lf 7305658333200028598407) (lf 101716973625493) (lf 16846135515) (lf 141304358969585)) (node (lf 5838659591) (lf 103915996946589) (lf 15504023779) (lf 3178861)) (node (lf 30239724216359) (lf 127007486173319) (lf 139104396091621) (lf 123159664394326)) (node (lf 15906349229) (lf 1712209) (lf 2056403) (lf 15906349229))) (node (node (lf 900812293645844612) (lf 9076653869361651925158) (lf 14832853149) (lf 3195139)) (node (lf 33537319477261) (lf 17114325167) (lf 61029808136231) (lf 1277980)) (node (lf 100617059360903) (lf 128106595147913) (lf 69826572574799) (lf 139653412798566)) (node (lf 12819226791) (lf 132506252353743) (lf 17249018089) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 97318390276241) (lf 14430134419) (lf 68727664902236)) (node (lf 1812111379) (lf 12685107355) (lf 8523620447) (lf 3309867)) (node (lf 10805813393) (lf 55530505183301) (lf 132506789404841) (lf 139648446742556)) (node (lf 128105521160357) (lf 15906513101) (lf 1974385) (lf 128105521160357))) (node (node (lf 4764917767) (lf 12148170899) (lf 9076798001593970114710) (lf 141304358887615)) (node (lf 10537312403) (lf 12685107381) (lf 53332689952801) (lf 3162443)) (node (lf 95119098552453) (lf 56630687899719) (lf 1941613) (lf 117659958689846)) (node (lf 4094042157) (lf 4058707078566841466894) (lf 1007715) (lf 4094042157))) (node (node (lf 40134925950981) (lf 846776247694688404) (lf 1810525) (lf 17249067233)) (node (lf 118209782145159) (lf 1564735) (lf 59380406698052) (lf 3244399)) (node (lf 56627600613383) (lf 1035945575462789254) (lf 139104396091565) (lf 139652339056726)) (node (lf 3288719399) (lf 53331750412305) (lf 1728691) (lf 3288719399))) (node (node (lf 95118293082253) (lf 9076653868811560468630) (lf 15101304989) (lf 3326211)) (node (lf 6936696433977169445004) (lf 12819341489) (lf 60480052314150) (lf 1638472)) (node (lf 819750800968704134) (lf 8560226109437932765320) (lf 13503521126143398363182) (lf 138555109113976)) (node (lf 16040583343) (lf 132506252353741) (lf 8523849851) (lf 16040583343)))) (node (node (node (lf 9463472261) (lf 132503030833297) (lf 1810581) (lf 139104127525053)) (node (lf 10134659219) (lf 16845856923) (lf 69825364418639) (lf 3326257)) (node (lf 1351717) (lf 1459221259950268420) (lf 136905372803301) (lf 117659019165736)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 62129789829168) (lf 8560118005452542083208))) (node (node (lf 11208302727) (lf 1482805) (lf 1843401) (lf 9445881521099733975230)) (node (lf 12147990677) (lf 139100906021045) (lf 436900847076114464) (lf 3293515)) (node (lf 125905424130181) (lf 56630687883271) (lf 68727060930637) (lf 136351656640566)) (node (lf 7315365933) (lf 14027448463) (lf 811059) (lf 7315365933))) (node (node (lf 92918464454791) (lf 34088551858214) (lf 68725987057741) (lf 141304224686305)) (node (lf 102814874558611) (lf 4228309039) (lf 130307497435301) (lf 3252619)) (node (lf 10847144907794660253702) (lf 44535120437257) (lf 130307497500845) (lf 136354475212896)) (node (lf 3154436111) (lf 62128917192781) (lf 16712130743) (lf 3154436111))) (node (node (lf 918828892453707908) (lf 12416639145) (lf 14832738461) (lf 3178773)) (node (lf 8117414155484147122316) (lf 17248542881) (lf 9076870068535266394310) (lf 1884262)) (node (lf 26940786663461) (lf 1794253) (lf 132507192058063) (lf 26940786663461)) (node (lf 26941189333009) (lf 132505178546321) (lf 8523833403) (lf 26941189333009))))) (node (node (node (node (lf 1106053) (lf 11215841098488869093392) (lf 1728595) (lf 17114816731)) (node (lf 6493974569610265067656) (lf 16711622825) (lf 69825498701915) (lf 3227943)) (node (lf 6375612439) (lf 855787295642878112) (lf 9076870067985174806694) (lf 92369446043676)) (node (lf 22542538801160) (lf 6241787981) (lf 140203773452495) (lf 22542538801160))) (node (node (lf 13221601413) (lf 3691421747) (lf 52232641372183) (lf 1153060608667254972)) (node (lf 14161207443) (lf 68723570860061) (lf 140202833862871) (lf 3227973)) (node (lf 55528088969221) (lf 15369609413) (lf 136905372803273) (lf 139649252048936)) (node (lf 163831125229612) (lf 6376005711) (lf 132507057856721) (lf 163831125229612))) (node (node (lf 11208417415) (lf 270245118056103956) (lf 6376104027) (lf 141304359002353)) (node (lf 5838659603) (lf 12684992669) (lf 1859683) (lf 3318163)) (node (lf 1026915284316102788) (lf 127007083520135) (lf 68726792233005) (lf 131954818023496)) (node (lf 11611185293) (lf 14966972559) (lf 2023635) (lf 11611185293))) (node (node (lf 110512261111941) (lf 101717107859607) (lf 12839492372788972978204) (lf 9482770506747171700960)) (node (lf 33537319477275) (lf 17114325179) (lf 1062977070777794724) (lf 92368640737296)) (node (lf 100616656707719) (lf 13490512069) (lf 69826572574823) (lf 139653278580836)) (node (lf 11879702695) (lf 62128917192721) (lf 16577781943) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 11879702673) (lf 1761491) (lf 2072701)) (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 6510338135) (lf 3195179)) (node (lf 6509830173) (lf 1153025970560958624) (lf 128108608659625) (lf 125354795368476)) (node (lf 101716168335497) (lf 7315628109) (lf 1080995317645164718) (lf 101716168335497))) (node (node (lf 2617319431) (lf 3691405331) (lf 51682885550102) (lf 69827176546366)) (node (lf 29139004465171) (lf 68723570745373) (lf 1008928926708973774) (lf 3227975)) (node (lf 10773132750418941878276) (lf 1630279) (lf 8855486620552901755048) (lf 131953475846196)) (node (lf 12483674284) (lf 5302181903) (lf 9445818464107209818288) (lf 12483674284))) (node (node (lf 1122313) (lf 846777897163571364) (lf 14832853147) (lf 17249067257)) (node (lf 5838921751) (lf 139100905971885) (lf 15436906723) (lf 3309933)) (node (lf 56628003282983) (lf 127008023044231) (lf 132507057823949) (lf 126458199326806)) (node (lf 15906218125) (lf 53331750412361) (lf 2056371) (lf 15906218125))) (node (node (lf 42333143965709) (lf 9076653869361651925142) (lf 139103053766813) (lf 3227907)) (node (lf 51131384602653) (lf 140200551866551) (lf 60480052543558) (lf 1376296)) (node (lf 127005875364007) (lf 14027399365) (lf 69826572574767) (lf 136355548954736)) (node (lf 11745419407) (lf 123709085573265) (lf 16712016057) (lf 11745419407)))) (node (node (node (lf 2483200005) (lf 132503030833321) (lf 1728661) (lf 68727664902204)) (node (lf 5570207763) (lf 16845873339) (lf 69825364451415) (lf 3326251)) (node (lf 15100813469) (lf 42336097181701) (lf 136904835915977) (lf 98967321215016)) (node (lf 128105521160329) (lf 14027432077) (lf 62129856946257) (lf 128105521160329))) (node (node (lf 4765048839) (lf 12550856883) (lf 1843415) (lf 140204578824383)) (node (lf 12147925139) (lf 12685107357) (lf 53332555735073) (lf 3195211)) (node (lf 125905692598437) (lf 47833655336967) (lf 68727060930661) (lf 123157516910646)) (node (lf 7315267629) (lf 14027448519) (lf 1007699) (lf 7315267629))) (node (node (lf 40134926016521) (lf 846777897163456660) (lf 68725987057755) (lf 141304224751857)) (node (lf 100065692762246) (lf 4228341815) (lf 59380406698020) (lf 3285391)) (node (lf 56628540203047) (lf 1035945575865442438) (lf 132507057627309) (lf 125359358771296)) (node (lf 4228259887) (lf 53331750395977) (lf 1126035161941164210) (lf 4228259887))) (node (node (lf 112710479126669) (lf 12416639157) (lf 139103322218701) (lf 3350935)) (node (lf 8117288054694580748428) (lf 12819341473) (lf 131407277777063) (lf 1753174)) (node (lf 1035923583082487942) (lf 745551) (lf 13503584177088541343790) (lf 139654620758136)) (node (lf 16040452239) (lf 123709085556881) (lf 8389615707) (lf 16040452239)))) (node (node (node (lf 10000343173) (lf 11879653521) (lf 120960373522580) (lf 1153060609606910172)) (node (lf 12013707411) (lf 9224227824150620029082) (lf 6376054863) (lf 3178813)) (node (lf 29140078370853) (lf 125907840344261) (lf 132506789388489) (lf 125355600674856)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 62129789599792) (lf 8560118009301034123400))) (node (node (lf 13355786375) (lf 33538661720085) (lf 2040033) (lf 9445881521099197104318)) (node (lf 12147925125) (lf 139100906021021) (lf 53332622835744) (lf 3342667)) (node (lf 125906229502117) (lf 12027736546106405347334) (lf 68727060930605) (lf 138550679928886)) (node (lf 11879686309) (lf 14966972615) (lf 679987) (lf 11879686309))) (node (node (lf 110510650499207) (lf 34088551858198) (lf 53332555702301) (lf 17249050865)) (node (lf 119859250954395) (lf 69823216672815) (lf 1062977070778040516) (lf 3187075)) (node (lf 10847144912193109417990) (lf 43985364631620) (lf 1080994217999302828) (lf 139653010145376)) (node (lf 7449468967) (lf 53331750395921) (lf 17114783975) (lf 7449468967))) (node (node (lf 96216999387271) (lf 16711622839) (lf 16980353181) (lf 3227925)) (node (lf 8117414157133615890572) (lf 12685025441) (lf 9076870068535266394278) (lf 1966192)) (node (lf 22542605918217) (lf 1794255) (lf 132507192058031) (lf 22542605918217)) (node (lf 62125695688745) (lf 132506252353681) (lf 8255135803) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10a23bdc3350851 0x9ca3bec33b0916 0x9ba135c26b0b92 0x17d431842738462) (w 0x6ba3c0c2e10eff 0x18c23c1c2e705da 0xe6c03d47858b6e 0x13cc2de826080f7)) (q (w 0x1e2619a842e8f0f 0x13fa3c5c4950f01 0x18ba3c6c5c90ba6 0xa54070478f8ace) (w 0x97a07bc0f701fe 0x10aa14ac6310b72 0x89c12f47918b7e 0x187a3cac0cf0f27))) (q (q (w 0x17d430c47978c02 0x1c0c32587968f33 0x153437d479b8e0a 0x1e7e2e1861e8f3b) (w 0x1bd23d0c4c909dd 0x1e9638087a38882 0x1e9e300864b0c45 0x1ea6327865b0ef1)) (q (w 0x1c0c37f879d0f35 0x1e7637086b68f37 0x1e9a3d5c6010c45 0x1c0c38287ad858a) (w 0x1dd432587768f5f 0x9f437747a98f52 0x1c023d9c6f30f63 0x18b23dac6ef050e)))) (q (q (q (w 0x1ee621487b78b6e 0x18823ddc2830ddd 0x19243d547bd8c02 0x1efe10981ae8f57) (w 0x7760f081dd04b9 0x189a0f0c2270489 0x1b1c35e47c18a9a 0x1f0e0d383790d2a)) (q (w 0x9423e2c16704e1 0x323e3c0b7046a 0xecc3dc47c9816e 0xb1431143af875e) (w 0x69c33b86968767 0x1f2e2f1826e8d2f 0x188a3e6c5bd09b1 0x18140d747cf85a2))) (q (q (w 0x1f4e0df81ae8fa3 0x1f560b485e70a09 0x6ba3ebc16104d5 0x14dc37d42ef85de) (w 0x1f6e29a86268fb3 0x69a3eec5fb0c61 0x159c31946958d2a 0x155410b85b28fbf)) (q (w 0x1f8e3c2842a8fc3 0x67a3f2c5e904e1 0x18623f3c52b0442 0x90a3f4c461055a) (w 0x2fc3e447eb844e 0x1fb609282408f93 0x1bec3f7c32109c5 0x9223f8c11d024a))))) (q (q (q (q (w 0x16e430c47f3815a 0x1fde24684288feb 0x12343fcc3e1097d 0x1ff624784288ff7) (w 0x15d41bc879d0da5 0x1ffe113825c8f3b 0x982400c6010c71 0x1bcc401c227019e)) (q (w 0x52c142827f0de2 0x201e3c586f2900b 0xb8c0d3480982de 0x15c371480b85b6) (w 0x1a4436e866e901b 0x334405880f800a 0x10a421786310136 0x340d7800f0362))) (q (q (w 0xcbc1378239046e 0x18c406182d5091a 0xcbc0bd8175085e 0x1c0c2fa848d0096) (w 0x138c0e485609017 0x5a4403481189be 0x1c0c404880b0dde 0x176c40285f10cb6)) (q (w 0x201e21d86f709f2 0x612404c2cf035d 0x115420f480b824a 0x202615e88089027) (w 0x204240ac45d0971 0x14dc2d048178656 0x206e1f0835e9033 0x1ae240ec2270481)))) (q (q (q (w 0x16d426b481f8dba 0x201c32787049043 0x10ec37b88050be2 0x137a402c4f90bb6) (w 0xb4c0d748078ab2 0x19dc33a42bf857e 0x2ae11a80aa85a7 0x6ba33ac2370bad)) (q (w 0xb941854677846e 0x16c40e185a89047 0x209e30481ae904b 0x982414c3e106c5) (w 0xf9c25f482b844e 0x19c43378004905b 0x7b40f383088cdf 0x16c41ca85628ce3))) (q (q (w 0xe3430a482f8b56 0x5bc33b826e9063 0x20d6118824e9067 0x69a41bc165035d) (w 0x14d430a480f901e 0x1a4634881a69073 0x135241dc5bd04b9 0x1ae41bc483d8b6a)) (q (w 0x20fe15a81ae8d73 0xaee16682bb035d 0x190a420c5370c35 0x173c12a48438906) (w 0x211e2ae84e0908b 0x942424c02904a1 0x2a411d484b838a 0x213613d88348153)))))) (q (q (q (q (q (w 0x18c2427c27b04e5 0x19a400248518b72 0x30c21746698cd6 0x210e2f988428cd7) (w 0x138a429c6010c75 0x16fc21648558656 0x216603a808a90af 0x12e242dc7f50485)) (q (w 0x16fc3fb485d891a 0x21862fa87e890bf 0x1dfa10ec21d0115 0x2b420f4863892a) (w 0x1c9a433c24310cb 0x175a434c71d091a 0x12fa435c4130472 0xe5c200486d821a))) (q (q (w 0x12ea437c08d010e 0x14dc30a4871821e 0xa7414d85d690e7 0x14fc1558616853b) (w 0x21de067842e90eb 0x20fa43cc5b70851 0x15bc316483f8582 0x21f621f86f890f7)) (q (w 0x9ec2f8487f900a 0x220e2de84d69103 0xe542d54885848a 0x16ec27748878b62) (w 0x20fa445c42d1113 0x2236187830b041e 0xc2c18882190f05 0x173c0df824e911f)))) (q (q (q (w 0x18b2448c1c30c42 0x133428148938ace 0x36244ac5db0a16 0x3fa004c009000e) (w 0x16240d7489780ea 0x8c4424884c9133 0xbac253863c9093 0xb1c0d7484d8bd2)) (q (w 0x132427842b7856e 0x8cc0a3824e9137 0x45c188489d8356 0x1240258270913f) (w 0x228e08e82569143 0x1f0a452c3c10b21 0x13ca453c5710ae6 0x133427f48a98b76))) (q (q (w 0x22b60a984f49157 0xc3a457c4a10f01 0xba415b48b18422 0x208a459c30f0622) (w 0x86c10881af056e 0x16d427748239166 0x22de2fa862c916b 0x141a45cc5370c2d)) (q (w 0x22f62b288bb865e 0x9b245fc2d50efd 0x13de175863b09ee 0xb94174821b035d) (w 0x9b2460c30b0622 0x22a421648c382de 0x231e17281ae918b 0x9b2464c4730c4d))))) (q (q (q (q (w 0x1362465c5e305d6 0x8412b48cd8626 0x195442648cf803e 0x9a40238174909b) (w 0x1534310426983da 0x234e250877e91a3 0x140a3e9c1e90fa5 0x8cc3e948d5807e)) (q (w 0x1f4e188825104ae 0x18ea46bc567116d 0x174c12748d98b96 0x23762e9825291b7) (w 0x16c246fc1eb0c75 0x121fdc51f07f6 0x17d430a42d385a6 0x238e02b836491c3))) (q (q (w 0x239615082d50615 0x20fa473c17304e1 0xcd421648e985d2 0x23b619a84f491d7) (w 0x94a177c2f105dd 0x7c413648ef8286 0x230e2f388c291e3 0x94a479c5e704e5)) (q (w 0xb54135484b9096 0x159c2ce48f58296 0x228e15088a291ef 0x168247cc2d504d9) (w 0x9407f48fb87ca 0x23fe26484f291fb 0x17cc3124901866a 0x81437f49038a6a)))) (q (q (q (w 0x178c13949058dc6 0x209c31d490785d6 0xf402180869213 0x242e023826c8087) (w 0x24362a7831f09bd 0x6ba487c1eb104d 0x214a488c2c90572 0x18ea489c91103d6)) (q (w 0x133427e49158b9e 0x24662fa862e922f 0x190431e8583104d 0xde440f86a69237) (w 0xb0410d8310903f 0x187c2e584e4923b 0xb143e9830a923f 0x18fc2e186408fa7))) (q (q (w 0x940e381468c7f 0x1ee013807a8c83 0x2a2427c5dd109d 0x177444040a98536) (w 0x220613b89068537 0x2242424c27b1091 0x179c4194891859e 0xebe24e83ae9067)) (q (w 0x244a483c46110e1 0x178c27b43018602 0x19ce339800489ef 0x69a002c66d0009) (w 0x1a3c0d3466d8d1a 0x69e34981a68d1b 0xde2347c6b506f1 0x1aec1bc46938d6e))))))) (q (q (q (q (q (q (w 0x1ade35e83788d6b 0x132a1bcc6bf06f1 0x1b2426546bb8d96 0x19b636f866c8997) (w 0x12347c6df0d1d 0x1b8434640058dc2 0x1a4e37086928d1b 0x1a0233fc6dd0cfd)) (q (w 0x1b7434346818dba 0x1a9e36e86a68d0f 0x69a357c6dd0d5d 0x1b5c35a41a78dae) (w 0x1aa636386a88d6b 0x19ca358c6c70d61 0x1b1c35b46738d8e 0x1a2e351868a8d6f))) (q (q (w 0x9aa34ec6a30d39 0xbd418046a39066 0xc06092888485eb 0x90235ec12509b5) (w 0x203a35fc1250f9a 0x48c363c22b0452 0x902364c2490486 0x179c28146cb9106)) (q (w 0x188a36ec1690daf 0x1b862af86df839a 0x1f2a3e6c2e10f29 0xcd4396483385de) (w 0xcdc33748838e52 0x2216215842f0816 0xc5403783db0721 0x1ada037c54308c6)))) (q (q (q (w 0x1cb21edc49f0932 0x94a396c72f0ace 0x1b8430f49138272 0x243e0e0890e8dc3) (w 0x244417a82ed061d 0x83c10c88c685eb 0xc3a463c3110616 0x2444107892185d2)) (q (w 0xc4c20f4923918e 0xbd617a830a924b 0x249e45c85b90fd9 0x8cc494c029049d) (w 0x7a40d7889d913a 0x1f4c188830b1122 0x135c2da86148fa7 0x24ae1f083649123))) (q (q (w 0x157a496c3dd0981 0x93c1ce892f8392 0x170c2e486210c46 0x188c0e187d09263) (w 0x55440747d18c4e 0x180431e4933829e 0x1f4e16287d2926b 0x94401481c9028d)) (q (w 0x189c31185cf049e 0x4740a58184926f 0x8cc44e82509273 0x86410781ae913b) (w 0x24f616a83069277 0xde23eec4870fb9 0x226a49fc3d307ba 0x122425d494182a6))))) (q (q (q (q (w 0x97a4a2c4591287 0x121c25d4947845e 0x252e2f089349293 0x97a4a6c2771069) (w 0x13c0c5494f8b7e 0x254e302862292a3 0x1f24a4c4591291 0x54c27949558736)) (q (w 0xb8424a863292af 0x256e235838092b3 0x2576264856709dd 0x972481c9030c59) (w 0x544130495f8b72 0x258e325893492c3 0x204a4b2c2db0c61 0x14dc26a4813815a))) (q (q (w 0x25a62fa88b892cf 0x199a158c69f0561 0x25ae188830705d6 0xcb24b6c5f7127d) (w 0x3fc20f839b004e 0x8b42e0439b817a 0x25c62fc861892df 0x17843214973854e)) (q (w 0x15ac0a784f092eb 0x75c0ec862e92ef 0x25ee32587bc92f3 0x25f634786cd0a95) (w 0x75c0ea895f12f1 0x25fe336869892bf 0x6426d49818412 0x1b0634786c09307)))) (q (q (q (w 0x6418d82d30d55 0x8c413b8250930b 0xc24160891a930f 0x2626329827705d6) (w 0x13ca4c5c1d704b9 0x75444d498d806a 0x132426b498f83b2 0xeac1d884ee9323)) (q (w 0x265616289869327 0xc6a4c6c0331319 0x15ec2d84997870a 0x260e09389829333) (w 0x20d24cdc3cf0d71 0x136a4cec277058a 0x9ca4cfc38b071e 0x9dc13649a184ee))) (q (q (w 0x9542e786229347 0x1b424d3c2c5134b 0x197c3b946d18d2e 0x194c3bc49a98c96) (w 0x18fa3b8c9a90ee2 0x103c20f49a98af6 0x12fc1d4862c9357 0x6d430b49ad8922)) (q (w 0xac00649af8a8a 0x151441089ae9363 0x26ce2aa8146935f 0x26824dac017030d) (w 0x2f420f49a18bd2 0xb5431849b7881e 0x1b5636a85749373 0x1ef24ddc5fd0c5d)))))) (q (q (q (q (q (w 0xb3e16789bd8aaa 0x26fe35b86cf0a91 0x10d24e0c6db0ae9 0x13fa134c64304d2) (w 0xb3a4e1c57f02de 0x86c48d49c58c8e 0x194c2f182eb1312 0x271e1e784be9313)) (q (w 0x18924e4c5cb0c85 0x1e0c48d49cb8c0a 0x1e0c484491b8ca6 0x2426329821b0422) (w 0x261a4e6c4c909b1 0x221a4e7c2c3017a 0x15ec48485130af6 0x159431649d18ca6))) (q (q (w 0x2756302862093a7 0x6bc40485550c41 0x276624a84ba93af 0x12ea4edc4550975) (w 0x121c35b49dd88c2 0x19143de49df8922 0x278e2bc859c93c3 0x13024f2c483097d)) (q (w 0x8440d743df87be 0xb3c3c149e78436 0x27a61118310859f 0x18524f5c38509a9) (w 0x7c40ba49ed8bee 0x9424f7c50309fa 0x7d42c749299252 0x18324a5c94b1002)))) (q (q (q (w 0x5f42ce49f1889a 0x3fa44dc4d71136 0x160c31d49f380ee 0x154c23d879693eb) (w 0x19042ea825493ef 0x24a44d9824e93f3 0x26ce2e185c90c42 0x226e26485671135)) (q (w 0x12fa4fdc3bb0b21 0x27f61e7835f0756 0x13ba4c9c993097d 0x264c4ffc3a9074a) (w 0x280636985769327 0x1862501c493097d 0x21fc27f4a058b6e 0x38243fc5d909fa))) (q (q (w 0xc840a34a078146 0x282e26e841e9413 0x22c046801d00f9 0x2836061826a803b) (w 0xd5a507c5670b35 0x14dc2ce4a11877e 0x28562f188529427 0x187a50bc65d0c3d)) (q (w 0x178c17a4a198a9a 0x279c49042f585d6 0x230646082b91222 0x2422473c5e711cd) (w 0x2352484c5df0af6 0x153c2d948d5807a 0x287629a84d49437 0x244418485a312f5))))) (q (q (q (q (w 0xbd22d1c8530b06 0x192c42942f58c96 0x230632f88c0943f 0x13ba510c3e70981) (w 0xc2a511c5690666 0x24c2512c91d0f06 0xc8c50449319366 0x94c42581468647)) (q (w 0x28261e180829367 0x1dea513c219060d 0x9ac0a588a99152 0x28a63c482d50186) (w 0x1382515c3350efe 0x17c2516c551027e 0x14dc4704a2f8bb6 0x176c28885f09463))) (q (q (w 0x13f440284fe9467 0x28d624784be900b 0x17c251bc4cd09c1 0x133426f4a398a3a) (w 0x26c420f4a3b8a16 0x23c60fa88f0947b 0x213a51fc1731129 0x213e11885dd1216)) (q (w 0x232a485c6571471 0x5bc2c48915922a 0x290e02381769483 0x2916165847f0f4d) (w 0x2012523c1fb0b39 0x29262ed850b099a 0x292e2ed850b0be1 0xcc41d7c3af0769)))) (q (q (q (w 0x1e7c48543b58ada 0x13244b3479f8a9a 0x51c467808892cf 0x176449a41f383e6) (w 0x293e327863c949b 0x248a528c1e702ed 0x13342eb49238232 0x94411a89b094a7)) (q (w 0x17024d8c41f04ae 0x4444164a55844e 0x2966247887094af 0x13f252dc0a301ad) (w 0x15ec31c4a5d8686 0x12a431f4a5f8bbe 0x2732531c58114c3 0x7240a24a65824a))) (q (q (w 0x29a6165862694cf 0x1892535c2cb0c45 0xb243104a6d88fe 0x139a537c55b0c02) (w 0xa141284a718642 0x29363228a4c94e7 0x138253ac56509dd 0x15740a24a778a9a)) (q (w 0x29e61e6835e8abb 0x16ca53dc4750989 0x15344ea4a7d8442 0x29fe26684e293ab) (w 0x18fa540c6610765 0x1582541c3b90776 0x11542604a85839a 0x2a2603b808e950f)))))))) (q (q (q (q (q (q (q (w 0x16c2545c2850be1 0x2b43f54a8d87d6 0x2a462c285aa951f 0x9d2541ca830b5d) (w 0x299c26f4a9385aa 0x672533c5d109c6 0x19743e04a9582d2 0x1534323861e952f)) (q (w 0x77c2bb4a998c02 0x2a7632b85f09537 0x2a7e23986490f2d 0x2a72550c16904e1) (w 0x1a1c0af4aa38a22 0x2a9e3c88260954b 0x9b23dfc20b0f7d 0x177c27e4aa98bce))) (q (q (w 0xe3c22383789557 0x19d62f38674955b 0x2abe2bd85df0a09 0x2ac616c82df0f85) (w 0x714559c02b0289 0x2ad627081c589be 0x15343e0861f0b96 0x77c0ad4ab78cae)) (q (w 0x1b720adc4ef09e6 0xe2c1af4ab9899a 0x2aee29e83d90c2a 0x2af6165865f0c4d) (w 0x272e0d782bf1395 0x2afe20980b70155 0x97a50ac2ef1429 0xa440d74ac18f22)))) (q (q (q (w 0x2b0e311861f039a 0x185c00b82d31559 0x2ab612086190486 0x1862363c6c70485) (w 0x44425f4ac58556 0x143c55c4ac787c6 0x3444b081309573 0x1a5434886730d02)) (q (w 0x2b2e0dd861a9593 0x2b360fb83c90b1d 0x2b2e1558acb0481 0x34413080370859) (w 0x2b461d2833e959f 0x1f12489c0bf1225 0x11c44047c581aa 0x194c31d4ad39196))) (q (q (w 0x2b5e29b889095ab 0x362466c8cd083d 0x9b414f81670146 0x9e41188912853f) (w 0x2b66241842a9227 0x9b2455c16f1155 0x2b6e2f3816f05d2 0x10aa56ec53509ad)) (q (w 0x177c42947b78f6e 0xe341af4adf8af6 0x2b8e241863e95c3 0x19342f84ae58aca) (w 0x2ba62e6843495cf 0x12344494aeb8c86 0x12343164aed8bea 0x193c5454aef8bea))))) (q (q (q (q (w 0x2bce23084c095e3 0x2bd6329857b105d 0x247441f87831161 0xf041a848b1944a) (w 0x166a57bc4ff144b 0xc8420f4af98aca 0x2a362c08a8c95f7 0x9b257ec39509bd)) (q (w 0xa843ed4aff846e 0xe7c0e7855e8fb7 0x2c0e20d8a3a9603 0x2442582c5cd083d) (w 0xe1c2334b078b06 0xe942db87f69613 0x179c45549ad935a 0x10bc45e87b69157))) (q (q (w 0x9ac13680c30ba6 0x157a45ec48d0bce 0xfd42d94b0b8386 0x9ec42745538aa6) (w 0x29be3258a6e909f 0x2bc256fc64715bd 0x176c4024af18bb2 0x293e2ec8a4e900b)) (q (w 0x1f123cfc6570f3d 0x177c4e847c58bd2 0x252e2f0894a93a3 0xb3a458c6531161) (w 0x179c52042cf8ca6 0x248e33089229483 0x9a24d7c1b3135d 0x12741da42698bc2)))) (q (q (q (w 0x168e32585a2876b 0x100e202837b0805 0x101628085c50a09 0x2ada178c2f11481) (w 0xf441da45018a3a 0x141609281e0876b 0x282a4cec1331339 0x188c31389a50b9a)) (q (w 0x2f4168847f1417 0x16c42c283809483 0xcb40ca819106de 0xac1cc81470abe) (w 0x72420f8251035e 0x17342e786050c06 0xb443e789a50c4e 0x1bd2015c47f017a))) (q (q (w 0x2c0407f4191901a 0x24c4c6880e832b 0x91412081d70516 0x89c3ff8261030a) (w 0x6d412047cf82a6 0x54c11387cf030a 0x1f3c00882448f9f 0x13240a98187044e)) (q (w 0x1a9c18d47cf824a 0x912407c6b9101b 0x192440049a5825a 0x177414085f0956f) (w 0x2c360a982609603 0x2a9a587c1531201 0x14a45804b1182a6 0xa2c146825c9627)))))) (q (q (q (q (q (w 0x20ee41d84f0962b 0x13ba0ebc1d903ae 0x2c5e26484ef866a 0x10a41af84071249) (w 0x1f241b3841e9633 0x324117826086cf 0x2c7623089d89637 0x11841f181130981)) (q (w 0x2c8608787f8963f 0x2c8e24a848f0ea9 0x10aa592c4610c35 0x1012593c4d70b76) (w 0x14dc4c84b298b12 0x2cb659184ba9657 0x12843f1c2e10fc5 0x208445c4b2f819e))) (q (q (w 0x14dc26d48218a6e 0x43c08886e49663 0x177c44c85068dcb 0x7540ef859e9133) (w 0xe3429d87c29667 0x98a59ac4d909ae 0x18b259bc2e1019e 0xcfa59cc5fb092e)) (q (w 0x174420f46b38d66 0x12fc1c384ba9677 0x2cfe22584ae967b 0x1bda5a0c3cf0f85) (w 0x2d163808b438876 0x2d1e3e1831509a9 0x572589c6571625 0x1b125a4c6730d12)))) (q (q (q (w 0x1b1658486b58d6a 0x10aa584c33909e5 0x1e341384b4b819a 0x5a428784fe969b) (w 0x6fc2d64b4f899a 0x19a433c4b518392 0x4c433986828cf3 0x17c42ec87408d07)) (q (w 0xf842cf4b539602 0x2d5e169837896ab 0x93c46782350019 0x227e15b889e919f) (w 0xe025acc4730df1 0x287c5adc44b078a 0x25ec3d6839d1236 0x27164e282cf058a))) (q (q (w 0x264408e841d04a9 0x2b7c37e89c50b92 0x25ec29a87ad059e 0xe02167c6fb058a) (w 0x287c49a85870896 0x1eb41ce864b0bbe 0x24d24e2c2c512f6 0xe743258a1f16b6)) (q (w 0x2b7e162897b0f5a 0x180432588d1059d 0x45418642cf858a 0x1bfc29a8a4696b7) (w 0x16f42138260948f 0x54c27884f50976 0xc2418687bb021a 0x159423986f9148e))))) (q (q (q (q (w 0xb144bd84550c96 0x178437b85e30de6 0x1bf456f82cf0f5a 0x21c437642cf938a) (w 0x1be4523ca45138b 0x120c22583810952 0x115432582cf0c7e 0xb144bd87ad073a)) (q (w 0x43c52286ec859f 0x11542478a4695bf 0x291e3d68b590f5a 0x200422584ad0701) (w 0x291c37b4b598bc2 0x1eb41ce864b16b2 0x95a523c2c512f6 0x25ec0e487ad083a))) (q (q (w 0x2d661678783058a 0xe042c389410df9 0x15945ac87bb08d6 0x1bcc53786fb148e) (w 0xe7416782eb0f06 0xb3e16287ad12f6 0xb5417587950de5 0x291e3c486f49283)) (q (w 0x287a5acc1250489 0x840cd4b07960e 0x173c30f4b5d833e 0x73c0e680fe96bf) (w 0x1a3c361846496c3 0x90c00b868296c7 0x70c18646838482 0x5042734b65839a)))) (q (q (q (w 0x18b41d3859a96cf 0x9e441a4b698ada 0x2dae1a78502906b 0x2db624584850d71) (w 0x9ac41981610ced 0x2dc6177864296df 0x1e3a550c5e71541 0x52c45d478f8bea)) (q (w 0x2dd60a584fe96e7 0xd425bbc5e7169d 0x2b40f04b79807e 0x2df628484fe96f7) (w 0x2dfe27f804b09f9 0x2e0635c86af067d 0x2e0e113815304b9 0x20aa5c2c53f0f85))) (q (q (w 0x176431d4b8782a6 0x290c1374b898c9e 0x177c31d4a4384da 0x1ace16986b29717) (w 0x2e3613a832f0cd5 0x137a5c7c5e70a0e 0x1702559c4e11566 0xcac2724b918816)) (q (w 0x2e56064842a9727 0x9725cbc5df143d 0x6f426b4b9990a2 0x78c3e14b9b8372) (w 0x2e7e3c2877a973b 0x16a454c3351151 0x344462405b8cf2 0x54c4544679867a))))))) (q (q (q (q (q (q (w 0x2e863408690918b 0x33c3c4412f825e 0x17262e4824e9747 0x1b6a506c2d51419) (w 0x12c1a94ba58d2e 0x2ea62b587c2974f 0x14dc5d5c1251321 0x2ebe2fa8616975b)) (q (w 0x229a5d8c6730d11 0x4741244bb388ae 0x2ede19a895c976b 0x2ee63bd85bb09dd) (w 0x13625ddc3e110b9 0x19bc5dec1270632 0x2f060a988ec977f 0x13925e1c04506a5))) (q (q (w 0xa40a24bc5823a 0x28ae2468a2a978f 0x18b25e4c2290481 0x10a25e5c4910ae2) (w 0x2f3619a8409092e 0x23fa1f4c6c107d1 0x19ba360c155067a 0x18525e7c69102a2)) (q (w 0x185a5e8c5f7088e 0x1f0c5e9c5f9054a 0x2f5e2b7869097ab 0xd425ecc1b50f85) (w 0x6dc2cd4bdb8092 0xc541af4bdd8b3e 0x2f86346868497bf 0x14f430a83870b35)))) (q (q (q (w 0x2f865f0815c97c7 0x29a25f2cbe30f85 0x139a23cc66108f2 0x16ba1b4c36d06d2) (w 0x16d4278436d87fe 0x2fa62b3889317cf 0x12fa5f5c6e5097d 0x115c3e14bed821e)) (q (w 0xf7e22e83de97df 0x2ca5f8c0d10cdd 0x19e233ec6690cfa 0x78c278467982b2) (w 0x6f42d04bf383b6 0x2fde1f084b897eb 0xcfc01880370311 0x2fee1d688b697f3))) (q (q (w 0x10a25fec49d0852 0x151430b4ad195a2 0x62c0ea815e97ff 0xdc0c34c01830e) (w 0xb1433089369807 0x18942f9862c980b 0x30262fc8616980f 0x69e15981a70d41)) (q (w 0x8b434a46a1836a 0x303625283809817 0x303e19d814f0f85 0x1c12552caa50d21) (w 0x1bc43818c11859e 0x2fa447a87de9827 0x30560b9850291eb 0x305e17282e9035d))))) (q (q (q (q (w 0x444da4c1984de 0x4400b818a936b 0x2abe2898aae9837 0x166a60ec6851801) (w 0x259260fc3a5075a 0x6dc0c549658bfa 0x1bc44ca86f29843 0x17f414586309847)) (q (w 0x15ec2668aaa984b 0x1adc2654c278a12 0x30a62f182748997 0x214a615c2cb0e15) (w 0x1a42616c5e305d6 0x139a617c20303fe 0x2f22618c54d0a3e 0x24443d34bc9854a))) (q (q (w 0x16e430a4c338e06 0x2abe55786fc986b 0x1f041508bb5123d 0xc4601491f8a9a) (w 0xcc0168186976b 0x2af2016cbb5085a 0xbac4b14bb58a9a 0x19843af4c038bc6)) (q (w 0xaa41244c378c96 0x3242164c39823e 0x30f62bd8b8a9877 0x2df261fc14f09e9) (w 0x2df62ef84cd0af6 0x31062f182eb0c79 0x310e19b805306c1 0x2ada622c5cb09bd)))) (q (q (q (w 0x137a623c5df0b12 0x3244a34c498a12 0x312e2ad8144928f 0x1bca624c4cd1891) (w 0x7fc2d04c4d84ee 0x25ba627c59b0af2 0x228c30d496f8bf2 0x76c48c48a39122)) (q (w 0x19b41584c5183be 0x314e4c486f28563 0x1d6a62ac2d70f85 0x228a62bc6550ca6) (w 0xb043c148a38a6e 0x4dc2a884e098b3 0x15442734c5b8a42 0x1efa62ec521026e))) (q (q (w 0x317e188830b05ca 0xae448887bf1241 0x8dc14f492198be 0xa7e2f18b6f035e) (w 0x9020adc98d02b5 0x143c53f498d8b72 0x317e4c6861894ff 0x161c56184770701)) (q (w 0x177c55b89350b12 0x10b223bc6490c02 0x1dc2af4ab7866e 0x318607f862500ea) (w 0x2ada631c5650c7d 0x85c0d74c6581a2 0x263c3e14c67841a 0x31a66018702931f)))))) (q (q (q (q (q (w 0x33455b4c6b8de6 0x1c94601871898db 0x20d609d88348e4b 0xc241058213053d) (w 0xf14257429f85d6 0x2dba637c93510a6 0x17dc2244b6f85de 0x31ce2b5859e98e3)) (q (w 0x31d655085d30db9 0x76c0ae4c778a36 0x1c0a63ccb1b128e 0x5a45544c7b9846) (w 0x31fe2e9826c98fb 0x522640cc67033d 0x320e0cc819f0a42 0x2d3a642c56f0c5d))) (q (q (w 0x2d3e2f38ab9114a 0x2a841b582371901 0x31de295816918ee 0x208a640c1bb0481) (w 0x15bc2ce48238cca 0x31d628a8c74990f 0x2864290854d1889 0x2d740a4819a988b)) (q (w 0xe1e1c3835e9913 0x2bde28c8af70a05 0xac24ecc10f13b1 0x32360f18c8b837a) (w 0x67a647c2d511a5 0x85c63b8c9196f2 0x7d445283c1035e 0x9ac28c878d0dba)))) (q (q (q (w 0x177413882370ba6 0x324e28c8a2e98ef 0x67a64ac57f09fd 0x16ba64bc20d02c6) (w 0xe241af4c998b0a 0x32762ad81ae9937 0x21ca64fc115060d 0xe642b0483d907a)) (q (w 0x25e46434ca189c2 0x328e0d9859c990f 0x95c1198133035d 0x55c2784ca584a2) (w 0x2e12654c56b194f 0xb2c3844b858a7a 0x32b60ef862e9957 0x139a5a4cb331691))) (q (q (w 0x20ba657c54f063e 0x32c615b82c70b06 0x1e341e08c671921 0x5a45508c75046e) (w 0x32462b2840498eb 0x138a57bc16915ed 0x18d43c64cb38b8a 0x32d60b48aa104d6)) (q (w 0x143c54a4cb78a32 0x24f6150893c952b 0x152265cc93f0971 0xbec57f46d18da2) (w 0xf045bc42fb8f7e 0x2b4656884b88f7f 0xdd257bc5dd15ed 0x2c025bcc04f065e))))) (q (q (q (q (w 0xdac0cf4cbb8a46 0x2d5a1b5c1690dba 0x324219ec33d0676 0x2e840984c91865e) (w 0x1984246875c9743 0x69a65ec60f0f52 0x180414f4cbf8372 0x11a4561429f84fa)) (q (w 0x180449a8477188e 0x11de08e84e288d3 0x28ba0f4c1e90fa1 0x145e37a86fd0a2e) (w 0x311e31385350d79 0x23d621580c311e9 0x17c451785dd0e71 0x33061f188e2945f))) (q (q (w 0x18ea537ca6f0f05 0x1c4448887830b12 0x330e30082c90596 0x180431d83c51269) (w 0x1fdc59c833c998b 0x27be51289ee998f 0x196c14282c51261 0x9b43388a429263)) (q (w 0x289661c86c88ce3 0xc02521c5a30a5d 0x163a3edc2490fb6 0x15543c14cc983e2) (w 0x89447c88509997 0x33362be85b091f3 0x312e26f8c4b09c5 0x333e192814309c5)))) (q (q (q (w 0x31ba5cbc589172d 0x29bc3d389350896 0x162427f49358bbe 0xc9409e8a7e99a3) (w 0x267460b8aa8864b 0x29fe141823102d2 0x24441648783172d 0x26764ce8c16972f)) (q (w 0x3222669c03b00d5 0x279a644c27d02c2 0x20dc66849d593aa 0x201a41bc5df035e) (w 0xfac6664807863e 0x20142bf81ae999b 0x15fe2aa85cb0c0a 0x189c668c555035d))) (q (q (w 0x188c2e586051386 0x2d362f38b4c99ab 0x234252ec57d14b9 0x15342e185c5156a) (w 0x189255ac51d0cae 0x3242237c60308de 0x142451b4c918296 0x335e2c78852946f)) (q (w 0x2aca66cc6051939 0x57a66dc61f0b96 0x33643134bb19762 0x335a66cc2bf0c46) (w 0x14c4144cd7998a 0x337e2c488aa99bb 0x9025d4c5691751 0x9c4aa4ce1823e))))))))) (q (q (q (q (q (q (q (q (w 0x255628f8cae804f 0x270a2a9c65d0aa5 0x144c52e49c38bce 0x2dc62f18b7094bb) (w 0x32da411c1171045 0x9f44904caf8502 0x32de3258cc29243 0x15fa52bc49514ad)) (q (w 0xc0c17d457f8a22 0xdae28d836a85f7 0x31e20ebc15703ad 0x192c14f40038006) (w 0x31d628a8c74853f 0x32c2234c5df08d1 0x325c2af4c798ca6 0xe64196837306e2))) (q (q (w 0x7240a38233035e 0x107c26e89b1000e 0x9442e786250baa 0xb4405e825708fe) (w 0xae520802a85a3 0x31e21b9c64908d1 0x176c55144698596 0x149e2938a9c89bb)) (q (w 0x26c61ec805516ad 0x188c313860519a1 0x2e0a54ec2bf1483 0x2c2c1884aa385aa) (w 0x173c13a4b0b8c42 0xf045ed4b578b86 0x2f6e5bb8ab918ea 0x26c61af89b106c1)))) (q (q (q (w 0x227263acba50af1 0x161c43f42bd857a 0x18ca43fc4cd0a16 0x12343fb8b991922) (w 0x17142e9826e98f3 0x13340e28a36992f 0x9d416a8632838b 0x140c20285d30aca)) (q (w 0x1fdc215832f0186 0x6ba658c48d0bce 0x188a404c80912a6 0x8dc41b49538b96) (w 0x5a41778aa90ba6 0x2d3e0fa8b4e906f 0x57a3edc1250fb5 0x33460c58cc3805e))) (q (q (w 0x14062a68b030a01 0x14242a681c5152d 0x11ac23d83809607 0x33961758cc499c7) (w 0x120c2468c030e09 0x1b8c16588c699cf 0x43408781110dda 0x29a623f8a6899d3)) (q (w 0x12fa675cb970f4d 0xf846738ced99d2 0x10fc28b86ff0df2 0x1bcc13f865b09ba) (w 0xa447e451789d2 0x143419087ef1896 0x1f42677c4cd08fe 0x1c023e8c30d041e))))) (q (q (q (q (w 0x144c66a45178a2e 0x1b7c3cb4cf18bce 0xb4c49f46df8c02 0xf4c35987f70812) (w 0xc32359c48d097e 0x33ce1658a9d0422 0x24fa67ac9ad097d 0x2b4625c8ad10812)) (q (w 0x1bea67bc22504e9 0xc0437d4cf9824a 0x1bbc31387c10a6a 0x305c0b78cf699f7) (w 0xa8416489110486 0x5bc0d74cf78bce 0x1bec13a855b19fb 0x14d4318830105aa))) (q (q (w 0x189c2e785f30c0a 0x33fe2f386ef0c46 0x340629a8597180d 0x16fc115802d0d65) (w 0x1fc46258245001e 0x1bec26683210a1a 0x1fe437a8d010602 0x1c1467f865f0dfe)) (q (w 0x12ec25f845519d6 0x13a43778cf719ce 0x43c376400f8de2 0x33ec625c47f0fe3) (w 0x339c6258cfe99f7 0x33946714cff99ee 0x179c67f87050f4e 0x78c3364cff99ee)))) (q (q (q (w 0xacc4288c070d3e 0x91429a853b184a 0x183c09283010492 0x1bec67784429a07) (w 0x12cc21080e31a06 0x30c67b8ce70dde 0x1fc4382810d0de2 0x197c32586ff1896)) (q (w 0x1bc4061800f19fe 0x3e37985170bd6 0x1edc3c28c251739 0x11541d28ceb0e0a) (w 0x102425d8b3d097e 0x2d5437a45178856 0xc34286856503f6 0x99437f85030a0e))) (q (q (w 0x33a467d8cff04ce 0x99608684cd0bce 0x1a4428688850de9 0x30942b281e309fa) (w 0x192c38287b70f0a 0x1bec266851704ca 0x47c09181250542 0x1e4419782450486)) (q (w 0x339c007842b085e 0x1bc437786f30bce 0x1974323875e801f 0x145e0918c0084cb) (w 0x2e7603980bb01fd 0x3006266850d0fdd 0x7a618581e90621 0x5bc2c584a1171d)))))) (q (q (q (q (q (w 0x156460b81af0702 0x180c18086fb0ab6 0x188c29a85cf0c0a 0x1bbc37888c912a6) (w 0x11cc67587050cc2 0x2adc37a4c4b8df2 0x74c2df8a25087a 0x244412186ed0186)) (q (w 0x312c15082cb19ee 0x1bc437786f30df2 0x32bc63b400f801e 0x1b72512c1690502) (w 0x2ade28c8af70092 0x24422bfc57f0c45 0x8845ed82c91912 0x179c13e843d19aa))) (q (q (w 0x324a57bc66108e6 0x2e325edc2870cb6 0xb542b284050f1a 0x32c42db87850c5a) (w 0x2dda5c6c5e7091a 0xf641c84b4f969e 0x11221c8c539062a 0x312e24b84090bf6)) (q (w 0x31de15182a90d29 0x1362658cb97053d 0x8a412144d9802a 0x141c2e98aa899ab) (w 0x1e14197856505aa 0x179c215842f0f6e 0x5a467dc4a119ef 0x1084658870504fa)))) (q (q (q (w 0x159445d842899ff 0x174c25086330f0a 0x30c135827105aa 0x9f4658870519fe) (w 0x1bcc0b485e70842 0x32443db400f801e 0xa1e1438c929923 0x1c14649c7cd0de1)) (q (w 0x32c6007847319d6 0x338a649cc93001d 0x33fe4a08ceb198a 0x1bc464987050bbe) (w 0x15bc59981e49927 0x19b416f81dd12be 0x1fe407782b30d3e 0x123461283e11776))) (q (q (w 0x12343c28c788567 0x98401b842e8d3f 0x1a1c0014bbb81a2 0xb7c34a86910ce6) (w 0x1414377851b0d3e 0x300437d89a51776 0x123461282b30dea 0x197c32586ff0e0a)) (q (w 0x4743f581b91926 0x183c65886f903c2 0x3c378822709d2 0xe0463385528007) (w 0x181430184ff0afa 0x3e28a85c30b96 0x173c2f989d3171d 0xace2f989b90b96))))) (q (q (q (q (w 0x2ddc19785650f71 0x49436545539572 0x1b2e0618cf68d3f 0x2e323dcc3270701) (w 0x274e28a89b982d2 0x1edc44283ad0da9 0x12413546d5885e 0x7a608b81e898cf)) (q (w 0x1f4260ec0051839 0x3fc5b0807b182e 0x11e43118b050596 0x11fc1658661022e) (w 0x272c0b782b280f7 0x33bc03a819518c2 0x1e1223cc11501fe 0x1b543db842b03c6))) (q (q (w 0x49408f8ac88dab 0xb2c33081e89397 0x188c0b2800e83d3 0x11cc32f82cb153a) (w 0x14645128b00801f 0xb2c2bf8abc944b 0x272a2bfc65708fe 0xb543ca49cb844e)) (q (w 0x3c14481e8953b 0xdf4257400f80f6 0x102421541e986f6 0x2d8621e86f49593) (w 0x16842cf854117ad 0x150635c8c2f07b2 0x2f5e33780cd1109 0x5a42a982b30dc1)))) (q (q (q (w 0x1ae42a083830dde 0x612159c6ff076a 0x1a8c3d98c2f023e 0x1a4434281b102be) (w 0x15bc00280c305aa 0x2ce4636842b0c62 0x2f5c15984090bf6 0x1ec37680b1015e)) (q (w 0x1f344b286f30cc2 0x1bc400180ad09d2 0x2d8437f84a108e6 0x19f400b824080f7) (w 0x3e239800e8567 0x9a2a9c51515ed 0x104450b841f0aaa 0x2341e384b10c06))) (q (q (w 0x46411184c5011e 0x11cc027819107fe 0x33460e40278cba 0x1bec09280270daa) (w 0x9642a986ef1606 0x11cc05684e90842 0x1c1403d85950942 0xc37680af0162)) (q (w 0x1b52013c3590de2 0x13a401386f3019e 0x1c1403d85950942 0x1bc400186ed0162) (w 0x1be403d800f16c2 0x3e3828003015a 0x12cc21083590885 0x1ee28d89b8804f))))))) (q (q (q (q (q (q (w 0xc457d8cf9030d 0x10ac2178407006e 0x49460086fa806f 0x102c5ca44b1823a) (w 0x11fc16584788aa7 0xda23cc003015a 0x12ec3598455019a 0x1bb405880af021e)) (q (w 0x1bbc52b86e308f2 0xc05684e900f6 0x1bd437f848d0de2 0xde382800f004e) (w 0xdc03dc7cd0de5 0x266a01bc6f10e0a 0x11e659e84bf1292 0x11ac23d8ccd0701))) (q (q (w 0x24440c28cf103f6 0x1bbc25885130cbe 0x2e340a5816f0de2 0x274c01386f50a26) (w 0x1c14007803700f6 0x9fc676400f8de2 0x1be41f0848d0cb6 0x3c38286ff087e)) (q (w 0xde5978704804f 0x3c3d180270de6 0x1ee13f84dc804f 0x1fb2289c00f004e) (w 0x5343ff46b381d2 0x1acc23c499b85be 0x123436a80d10cde 0x1bec05780b1044e)))) (q (q (q (w 0x1bb43da8bdb0a02 0x1e9428986f30afe 0x13a4013859509ba 0x10fc37c85eb0de2) (w 0xe3828003001e 0x33fa007c45f0f85 0x1bc4013c5df0c96 0x3444b044dd8006)) (q (w 0x1ace15086be8a27 0x1afc36ac0ad1249 0x1a5c4e049618fb6 0x2bc05886729373) (w 0x89c3f649c198ee 0x187417f8c9893a7 0x178c6724af79222 0x269605889a49607))) (q (q (w 0x7a4637846b0dc1 0x18042f18c0305d6 0x9241158984972b 0x318616e8be0983b) (w 0x11ac3d34bbb9776 0x160c2c089110702 0x25ec665830898db 0x22a657188a898f3)) (q (w 0x2c1c571c5e30de5 0x31ba649c2c90f06 0x11ac2aa878315c6 0x108464987a712f6) (w 0x2a0c2574ae38966 0x12be31f846b0c3a 0x7162a685090389 0x10a230ec0cf1621))))) (q (q (q (q (w 0x1fac5714a838b76 0x171c1b7841f015a 0x160c58384af0b62 0x12cc21089110f06) (w 0x14ac1b7c2c90542 0x108437f84430442 0x2a341c04ae38966 0x110c110852b151b)) (q (w 0x11ac25984210dfe 0x2b8e57187a708f6 0xdc420f8a8f1925 0x2c1c1b784af0b8e) (w 0x24443c189e70b06 0x108415082c90572 0x88c08d436f8966 0x178c1448c790616))) (q (q (w 0x11ac2aa878318de 0x8f41b787a712f6 0x12cc2108443148a 0x1af21b7cae30dfe) (w 0xf5c5ef43718daa 0x101c2dd88cc895f 0x233616286f08dab 0xc22547c60f1825)) (q (w 0x2c1a141c2210506 0x175a571c2c90f06 0x15544f04b078822 0x27862ec8ae30f06) (w 0xee42aa81c10b5d 0x33c52386fc8773 0x1f40444a478de6 0x8e400480d90076)))) (q (q (q (w 0xbd4465826b0236 0x291c52681e904fe 0x7c40f584410802 0x33ac36f8cd7159a) (w 0x331424181e908d6 0x10845268b8918de 0x176452286010966 0x7ae1f386ea80fb)) (q (w 0xbac3798a9d00f9 0x15641c0407d80fa 0x293629a89908dd7 0x1bbc0a98b370e09) (w 0x177437985db0dfa 0x2cde3e687049623 0x24025d5cbab0df5 0x2bda5efc26d0296))) (q (q (w 0x11ac23d838107e2 0x264429a8bdf16be 0xbde460812505ee 0xe041f88a750b5d) (w 0x1554313846b08f6 0xcd417b8309182e 0x149c08d86f50446 0x1bcc264827f1182)) (q (w 0x2cdc37784b30df6 0x1ec37e42f79622 0x1ee59b82f70de6 0x1bcc60b827f0ce1) (w 0x2af431185550b9e 0x1ec23f857f0596 0x234203dcb11166e 0x140452342f78b96)))))) (q (q (q (q (q (w 0x2ad4485844104fe 0x1ee2108b2300f6 0x29aa280c1d51301 0x106c26f452788fe) (w 0x1ee220dc54d0f3e 0x15fe50c8c450c06 0x54c13085bf11d5 0x1e7e49786208ce3)) (q (w 0x15542d381f30235 0x173c320862113ae 0x10741848a7304ae 0xaf449b8a8b13ce) (w 0xa1401587d31262 0x171420d41f3858a 0x7cc28e890b057b 0x173c3cf41f3850a))) (q (q (w 0x11ec20e8a7304ae 0x106e1628285126e 0x14d420f83130d79 0x144c4e045a78b9a) (w 0x1e7e113899b03c2 0x17342de8add142d 0x49423989610fda 0x23242d386228fa7)) (q (w 0x1f6c05687d30542 0x2b448f45a788e6 0xf142d747d3883e 0x13945e3841e9217) (w 0x16bc2c28910923f 0x24be15c89e707da 0xae448889e71931 0x28541dc88009263)))) (q (q (q (w 0x297a1dcc5810bc6 0x33c3f149d7894a 0x30145978c4c8fc7 0x24445204a1588e6) (w 0x291e671857e9483 0x29ae1108a911221 0x1bd2548c2ed14c1 0x320a55ac6fd162e)) (q (w 0x1f5c295800919a6 0x248c60b8c8902c2 0x248e0d4822104fa 0x12a431f8a9d0de5) (w 0x1c143d585810772 0x24944d843b98de2 0x22b458d80ad0ad2 0x89c0a985130fd6))) (q (q (w 0x15945dc4925866a 0x54c4014a9d8906 0x2af6572888a9007 0x1bf2572cbab0ddd) (w 0x14d45728027804e 0x18a43078c13153e 0x18a4307879a95cb 0x9a3cdc47309a2)) (q (w 0x1bbc63586f5124a 0x11cc3d582a10c1e 0x18a4307879b1826 0x104421e84a5088a) (w 0x2a42013ca9f0dd6 0x11cc3078c330b1a 0x5c41a685068f37 0x159450f434d8b16))))) (q (q (q (q (w 0x107c4c285c7162e 0x1fac33c80ad015e 0x31ac2618920924b 0x1352490c60f0de6) (w 0x2484492c4c9124a 0x1bb467587830dfa 0x18a430786fb1826 0xa8429a8a450dbe)) (q (w 0x1b841cc83830f56 0x1b7e54f860108e6 0x18fc2b280cf1115 0x1bd417686fd066a) (w 0x183c619837318d6 0x1b7c37584a5087a 0x318a1b9c473153e 0x10ba3d5c88b05aa))) (q (q (w 0x1a8460d49218906 0x1e7c61285530cfa 0x89c289848d1336 0x1d8600187608d43) (w 0x1e7e2f584210885 0x130250fc4551389 0x2a461eb845f88be 0x12ec4c28455188d)) (q (w 0x137437e4a9f967a 0xdbe2f5836e95ef 0x26143594b118b2a 0x10ac0168093153e) (w 0x11543ed80ad0daa 0x1ace0928b3d0976 0x1b565478b110e09 0x89c28286a10fd9)))) (q (q (q (w 0x1bb2350c1250c1e 0x1bcc174810f19e6 0x27124c2c10d1482 0x261454fc45508fe) (w 0x1a841ac848d0d66 0xb1462689368d43 0x123425d84550de2 0x1bc405e86ec8d67)) (q (w 0x1acc307810f18f6 0x1b5459786ef0d42 0x12343f146a18f3e 0x1be435086fa8d67) (w 0x24c419a8a788d43 0xc4c19087b90e96 0xb140e2891f0eda 0x172c2e686030592))) (q (q (w 0x153454c8a190f82 0x115424784ba8dab 0x1c524c2c6d50e97 0x11fc5888a99821e) (w 0x1b5654789850daa 0x24c41e683f117d5 0x15343e987b914d2 0x28643e086030b9a)) (q (w 0x29e23e9c6d5091a 0xc4c2d787291106 0x336c48f89e70a3e 0x153416282c9038a) (w 0x18142e685cb0f82 0x18b42b287d31432 0x1b542468a190be6 0x11ac4988380838b)))))))) (q (q (q (q (q (q (q (w 0x27542d7472988f6 0x23442f9862d0aca 0x12e41e6854d0e52 0x1b5424681c508aa) (w 0x207a0e2c6f90d42 0x12ec25f899708b2 0x4b439284830ff2 0x2644492899309aa)) (q (w 0x33ac38387210992 0x1c9c38b82cb0f06 0xa84307871f0e46 0x157c1cc83830a6a) (w 0x1a7c37d46a1839a 0x1c7e29a86d58542 0x1c1a350c6a1151e 0x1c22394c2cb021e))) (q (q (w 0x1c7c3e9c2cb021e 0x612350c6a10e52 0x264438fc18b1986 0x259434b81210406) (w 0x1adc1bc86890fc6 0x244438481d31292 0x1b54397872b0596 0x14d425f89ad0dde)) (q (w 0x12340e6855f0706 0x43c38746a18d42 0x1f4c150869f0596 0x1a7e29a86a10e52) (w 0x1d9c39389610e61 0x224c00187208d43 0xc39646d58e46 0xa844b086fa8e13)))) (q (q (q (w 0x123431686d50e12 0x187c2e685f30d42 0xb14150869f0f2e 0x120c438461f838a) (w 0x1a7e176858d0c7e 0x20649d80810039 0x43408983cd0dce 0x1a7c43484bb0972)) (q (w 0x1c1c15c82c91222 0x11fc22a842119c6 0x163431f469f88f6 0x1a8616489110f06) (w 0x16f411481d31669 0x1dcc09287ed1222 0xe0435087670e62 0x123424584850542))) (q (q (w 0x24ec00e46d58906 0x43435083c70dca 0xe0454c82c90572 0x21440828790803b) (w 0x20448843c78fda 0x1ba4040c2c90572 0xae61e6872f07ce 0xf1c3b1808103d5)) (q (w 0xf3400e83810572 0x1b5425d84b9021a 0x11ec34f82c50542 0x187c22a847f08d6) (w 0x115452c401d838a 0x20652287a70e0e 0x304c0f5c3710fb5 0x188c3b385350b9a))))) (q (q (q (q (w 0xae630787a70c4e 0x157c5b282eb0511 0x43430087bd1616 0x17ac24784bb1532) (w 0xae423d847f08aa 0x1d8215ccc110dde 0x123431487631126 0x1c221b8c6230be6)) (q (w 0x14d4314837103d6 0x123431685cd0c4e 0x31320f5c6230be6 0x110a1b8c48d0fc6) (w 0x269c20f81c90646 0x7ac1b889368647 0x71400e82b90dde 0x7415c848d153e))) (q (q (w 0x49c4cb401d838a 0x1fdc2dd84d709aa 0x1ae435386af17f2 0x2cf43fc89490b32) (w 0x7ae44d848d097e 0x1c642e388650fd5 0x107a15ccc2d10a6 0x81c20881b30fe6)) (q (w 0x15942c6859d0702 0x24fc190869d0572 0x1fe422c83e70e36 0x74c53784bb097e) (w 0x6ce3cb85590a6a 0x9040578ca30d05 0x89c3f586790aca 0x6cc24187250c7e)))) (q (q (q (w 0x1c8434f87970a6a 0x29bc5cb87070e2e 0x1c9c48882cb058a 0xa84268860f0e46) (w 0xae60e286fe8367 0x1fac28980b105a5 0x1bcc1b8c553044e 0x16742b28c2d127e)) (q (w 0x1e5c29a84bf0542 0x24fa1e3c4bb08b2 0x2b457d437186e2 0x1f0c11486f50486) (w 0x1bcc58186eb0822 0x7fc10187970542 0x2cf415083c706e2 0x116425f83d30ff2))) (q (q (w 0x19f21e3ca8f0976 0x1fac12085130246 0x32ac1508553044e 0x11141c08b031856) (w 0x12ec30783c70d8a 0x156425f83d3167a 0xf1e38282c50f2e 0x144c0a98b1b0cf9)) (q (w 0x177c3884445844e 0x111226ac2cb196e 0x11160a987eb136a 0xf1a2afc2c51955) (w 0x740d982b9091e 0x111426a41b3838a 0x120c3508380878f 0x108425d8b230976)))))) (q (q (q (q (q (w 0x6cc22a846b08f6 0x1a52222c7290367 0x16d42ff8b8317e6 0xdc4204844915a2) (w 0x39407584b907c2 0xb4c339811f0fd6 0x48c2a980050d5a 0x39611385130482)) (q (w 0x18fa1b8c2a1078d 0x15940ec85791546 0x12d436c859b0b42 0x39433984830916) (w 0x48c28987eb015e 0xa841e382270482 0x10a2072c7970a6a 0x16fc3c886c9006a))) (q (q (w 0x16841218c3903b2 0x271425b80eb0b36 0x2712075c7970a6a 0x30b42b2859b096e) (w 0x14d415080eb1856 0x39424782cb0f2e 0x3ae087855e81cb 0xb2c54c40e581ca)) (q (w 0x43c1b840e581ca 0x338c5818c2a86e3 0x2a640758371021e 0xae40d980e508fe) (w 0x20439340e5888a 0x1c4425a861c8103 0x33140fd85df0b42 0x2c0c537870b061a)))) (q (q (q (w 0x1ef429a810f19c6 0x434300862308fe 0x123c30e876881d7 0xe0458189350e76) (w 0x15640e280810842 0x188c235801d0f7a 0x188a0d9c0e50c02 0xae607286010e96)) (q (w 0x39404080eb0365 0x20638282b9003a 0x2bc2df8b4b0cdd 0x47c61c82410162) (w 0x25240e986b90f86 0xb2c15087131222 0x16a072c48d167a 0x61405880af005e))) (q (q (w 0x47c1018c390316 0x26b459e89490f86 0x20b43fc8965097e 0x24440e986ed091a) (w 0x26b44b280e50596 0x1bbc378848d097e 0xb2c3f8402f858a 0xbe0e28081005e)) (q (w 0x16e44985b711e9 0x39644985b70ef5 0x1bf2075c1731551 0x6ce31185f31126) (w 0x12343148003153e 0x341a683808573 0xc8c05b80bf069b 0x170c2e686031012))))) (q (q (q (q (w 0x254c0d9855b0ab2 0x17ac21086270c46 0x71437f82b9091a 0x287c00e8081005e) (w 0x71437f82b90056 0x1be40178081091a 0x23d421287b6803b 0x29b2017c56712ba)) (q (w 0x3fc0ca8641108a 0x20616880bd060a 0x2f5a0cac3dd08bd 0x3fa0d9c885018e) (w 0x119a15cc39b13f2 0x197c00e43238d6a 0x1afa1e3c4b306e3 0x111609287ed183a))) (q (q (w 0x117e210864b1645 0x303a233c16f1651 0x1f7c29d84450516 0x226c4ae86c117d2) (w 0x1bf459e87f91292 0xc37f8705021e 0x80c3e144b5847a 0x18b42ce85fd03fe)) (q (w 0x11544d68d0103d6 0x2cf425d84bf1292 0x2a3c37882c5021e 0x1bec37f864b096a) (w 0x12d6325870483d7 0x1e820f5c45f03d5 0x7225bc5690676 0x1bfa26ac4b3096a)))) (q (q (q (w 0x11fc040453b878e 0x240c44d40818596 0x20400186fd0ace 0x192c376847f0596) (w 0x1bbc0f584d50a76 0x1bec1e384b3003a 0x206259801d08be 0x7ae31681e30ae9)) (q (w 0x23dc60d81bd01e5 0x331c34a820300e2 0x16dc2fe80c70216 0x1f7c44987b7029e) (w 0xf4c35b856717d2 0x1c625d8459097e 0x10a421580351701 0x61412d86f2806b))) (q (q (w 0x1374126811d11e6 0x1bd437e8afb1802 0x16645fc842f0186 0x101c3c2862d05aa) (w 0x1a4c01a86ad0b6e 0xf841e984b500e2 0x12fc37f845508b2 0x1bfa038c45f0976)) (q (w 0xf1c079c4bf07c2 0x4744a883748217 0x1bf41908c010a1a 0x1bfc44985990dea) (w 0x2ce4214832f0216 0x33d436284090bf6 0x12ec25f83cd096a 0x1bbc1e380710c1e))))))) (q (q (q (q (q (q (w 0x117c259801d0102 0x2cf2038c4b3003a 0x12cc00e807108be 0x139c266853080e3) (w 0xc4c29a811d09ca 0x15c47185a10316 0x110a040c359040a 0x12cc3cf410b8bd6)) (q (w 0x4143db43c786b2 0xc37e85670fbe 0x1f8c37686f3139e 0x192c087853b09aa) (w 0x2c8c03884b3003a 0x12cc00e84210c96 0x16ec0ad842e80e3 0x2c42082c77b066a))) (q (q (w 0xb8c319415b8cbe 0xace15987ea88bf 0x10243438bcb0d71 0x12d63bd81050b6e) (w 0x1faa26ac65f14f9 0x2a1c2bf453b8162 0x13542d583cd0776 0x1534290865f0442)) (q (w 0x157e0648bf089ab 0x240434981df1401 0x5418e4575962e 0x2db22bcc36306be) (w 0x30ea2c6c5790d4e 0x16433d80050816 0x19e41af8363002a 0x2bc3f54005866a)))) (q (q (q (w 0x17fe2e5850680b3 0x18a4307877106dd 0xcf4154853a86df 0x1bf422c83a50f86) (w 0x154c25f82dd05ae 0x123c3ca8877138a 0x8f426e819501c6 0x102419140e386de)) (q (w 0x12ec59e842b074a 0x123c0678877097e 0xc8a071c60f01c6 0x2b7c071433d871e) (w 0x38e314860f1826 0x1c12159c2270565 0x2bea071c0e30d66 0x8e400486f50182))) (q (q (w 0x10444788b6f0ff2 0xb2448886ff172a 0x56c6378853167e 0x2c0c14f8c13021a) (w 0x192c52282cf05d6 0x18a460185e305ea 0x1c425984210c1e 0x1f8464440c199ce)) (q (w 0x197c110852b1482 0x16c37f415b89aa 0x12d437a815b053f 0x12ec59e83cd08aa) (w 0x8f400186fd097e 0x1ecc060870519ce 0x38c379807102f6 0x1bd43f386fe82b7))))) (q (q (q (q (w 0x30c01d8789005e 0x3437d816704d6 0x244c05b86fd106a 0x308c53f82c5133a) (w 0x3043828ce70de2 0x1bcc038817b0f66 0x230414f402f81c6 0x56c001810d0dfa)) (q (w 0x304382802f047a 0x1c40bd87b319ce 0xdd2001c0e30de6 0xa0a017c5250642) (w 0x1c6162899d0cbe 0x137a060c5250fdd 0x1bca071c3950726 0x63413a415b965e))) (q (q (w 0xa7e2e985c5192e 0x1bbc37d85a70de1 0x28543d742f58cbe 0x714239860f05ea) (w 0x2c3c37d41c58cbe 0x1bbc37982f58dfa 0x1ee448f436f8dea 0x197446482c9125e)) (q (w 0x285c2e686030b96 0xdc423981c50a9a 0x153432e88c9058a 0x3920e2c371038a) (w 0x7461b83718942 0x1d643ad80030e86 0x1bea00ec1c50006 0x2b9438286ff176e)))) (q (q (q (w 0x740e28af70dea 0x9e3cd8026896b 0x9c37f83710e09 0x71425a8af70dea) (w 0x9e00e8661003a 0xb1449b827706dd 0x46418644b588e6 0x18bc0fd890505aa)) (q (w 0x1bbc3d7856711ee 0x14d42f9860f0dfe 0x11cc54082c51192 0x1bf40e2801d004e) (w 0x1be200ec01d0cc2 0x7421e80278006 0x2504606863e803b 0x11cc1dc870513ee))) (q (q (w 0x248c3798b2f0de2 0x7162398a410842 0x714038815b0f5d 0x183c37a8b170aca) (w 0x10f437d865f08e6 0x2ad20e2c027003a 0x1b7c3828567087a 0x71437d86ff0cc2)) (q (w 0x23aa0e2c01d004e 0x29ac2bf43b9929e 0x15342908473152e 0x291c535897a89ab) (w 0x153429084d50ebe 0x1e6c1b9426584ca 0x30dc13280270e0a 0xe00e81c50006)))))) (q (q (q (q (q (w 0x96e445825b09e9 0xa132c65f09a9 0x128402d437385c2 0xdcc3d986ff0de6) (w 0x9c132800302f6 0x1f7a1b9c01d038a 0x9941b986ff0942 0xc0e2801d004e)) (q (w 0x7626e80038dfa 0x9c23987ad006d 0x313460241c5803a 0x9c00e8473038a) (w 0x1ebc53f815a838b 0x9c23980030c1e 0x19f20adc1c5003a 0xb1450541c58126))) (q (q (w 0x56c013801d08e6 0x6ba132c0270cc2 0x180c2ac855b069a 0x2a0431385c30c0a) (w 0x2dc05f8661058a 0x7423984cd04ca 0xe001815b004e 0x39200ec1431725)) (q (w 0x1d243b5876f197a 0x196c32f860f0f52 0x1bbc17a86f4804f 0x1ec4f085a282b7) (w 0x9fc2ee85f10a5e 0xbd6001870084cb 0x176463689e110a5 0x9c17a807d13ee)))) (q (q (q (w 0x290c2f8407d8006 0x1cdc2ec82eb04fe 0xc013807d0eba 0x1234072407d82b6) (w 0xd3639d874101cb 0xd342ee827f0be1 0x9c17a807b0a5e 0x1be403e815b0006)) (q (w 0x9fc2978a2e869b 0x1dac3ac873900f6 0xc013807d069a 0x994399407b82b6) (w 0x9c03d87490e86 0x1ee378815b0006 0x1f63bb8bb70edd 0xc0adc43f0e01))) (q (q (w 0xbd203dc07b04cb 0xdba1a6c07b03e6 0xbd4297807b0536 0x9e0018027069a) (w 0x1ee01384b500f5 0x1d243b2807d0ed5 0x1ec32c865d0c92 0x1372013c003004e)) (q (w 0x137203dc65703e6 0xbd403d865b0836 0x9e17a843f004e 0x14641408caf16a5) (w 0x1f605f88ee80f7 0x2f3a0f9c57d122d 0x116c33e429b829a 0x138217ac66f0d72))))) (q (q (q (q (w 0xe9c541434d898e 0x22841a8436f93fe 0x140c138857d0866 0x12c0ba437389fe) (w 0x9d220dc4ff09fa 0x129462044738096 0x135621b86f6896b 0x1ac0cf426584ca)) (q (w 0xf042d7453b96ba 0x13840e38ab28ab3 0x133467e85068aff 0x169e1718c848b47) (w 0x170e248856d0c65 0x2aaa1aac43306a9 0x2df230fc5870692 0x3382025cc270096))) (q (q (w 0x237442a46338556 0x115c1bc46418286 0x2061f280808c93 0x13da1f2c50b09c5) (w 0x7040d788270526 0xbac178830f0616 0x1a8c0fa8b4c8383 0x2e12149c1a902de)) (q (w 0x25cc30c84f78bee 0x17e427b465988c2 0x19765d4859a89ef 0x198608b82b70615) (w 0x22a233dc09d01b1 0x1a7619a84f50aca 0xe1a34fc54d146d 0xeac3e143878716)))) (q (q (q (w 0x56419c84f48d43 0x12e408484c08d67 0x1ad61a984348213 0x222a360c3b706a5) (w 0x1b162b3878f141a 0x81a364c331085d 0xb644dd46d592fe 0x1b9e22b89ec8dbf)) (q (w 0x1642374c53511c1 0x1bae28184fd03e2 0x1c1e118883f14e5 0x18fc187890f0615) (w 0xf9c10285a08e13 0xaac095898c8e17 0x321c3e1471190ea 0x118c22d82a7055e))) (q (q (w 0xf8424284b88e27 0x1c662db842c8e2f 0xd242eb84510701 0x9dc477471b899a) (w 0x104c14e47218462 0x181c5834723957e 0x1c9e57e88108e4b 0x1a5c5c282af0c2d)) (q (w 0x8c413b8ad28e53 0x2da438988b88e57 0x1c4e29b85f511c2 0x1ada396c7f50fd9) (w 0x1174260472f8662 0xd240f943d787ae 0x23c1de808683e7 0x9fc3318a38877b)))))))))) (q (q (q (q (q (w 0x153c26f47318bba 0x1cde10782b68e67 0x3d233bc6771831 0x382051c09d0146) (w 0x1ce607f844f889e 0xdd239dc2a50535 0x186a02fc34700be 0xc723a0c2af0a7e)) (q (w 0x13341f24385870a 0x1d261628a8487cb 0x27e014809f0019 0x12061bd837f0901) (w 0x33120fbc1f70105 0x22945a6474b94de 0x27a2149c4330526 0x2364402475d822a))) (q (q (w 0x8b414d47618bb2 0x1d9660f8b808ec7 0x16823b3c3e10b35 0x12343bf47698406) (w 0x22cc39b88c68edf 0xfce1f98a1a8e6f 0x1dc6108891113a9 0x7da0f9c5e503e5)) (q (w 0x4f406041f78792 0x309c02583508183 0x1dde2f1891a8ee7 0x190a3c2c65314bd) (w 0x444260479794ea 0x1e7e35385788f37 0x1d2a3b8c65f0ee1 0x1a8a3a5c64b0bc2)))) (q (q (q (w 0x88c5ad46a3944e 0x7ce28481f28f4f 0xd7a0f5c1eb0c61 0x12441e7862d075a) (w 0x191e32389f68f53 0xd7c1b280310681 0x185464688b68683 0x17d43bf87990516)) (q (w 0x1ebe2f0891a8f5b 0x17843d78ae31379 0x34c13847af8cbe 0x29023dbc5e90472) (w 0xd1401747bd8cbe 0x2d420f434580c2 0xdb23e9c3210826 0x1f0a1b6c2230cca))) (q (q (w 0x125459047df8912 0x136e0dc84da8fc3 0x26aa3f1cbf30c5d 0x194c4d447f38656) (w 0x2b0c0fa88008feb 0x280a402c6010c7a 0x7d42c843cf879e 0x190c2e7826c9013)) (q (w 0xe941b7481f8bc6 0x102420589b086df 0x30940f18ba4905b 0x125c59c877f03d6) (w 0x5418d41eb8bea 0x179c1a38c14802b 0x94413380aa8637 0x7d413a40ab8462))))) (q (q (q (w 0x99e2f3816f1156 0x34c1c0890d06a1 0x13fc13a83c1114a 0xa64305800b0dae) (w 0x8c420985d7104e 0x6ac0d685e7099a 0x182c05b80aa8c17 0x104c2eb829d052e)) (q (w 0x2ae11884cd0bce 0x73414bc0b704a9 0x5bc0d7813f09c2 0xa760558231099a) (w 0x18dc27085511011 0x9c42eb81af049a 0x274050826704ea 0x1b5c1e080ab0462))) (q (q (w 0x179c266829d09fe 0x13840e682548143 0x180c1c0424d827e 0x27c41b3460b900e) (w 0x29c1a885d70c16 0x6bc66f826701a6 0x13fc1e080a1049a 0x2c055829d0dae)) (w 0x28611884cd0bce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979533911),(2,31133049948873632766033936),(4,14362534021),(7,240188478467435059386320781341),(10,1459208065542299657),(14,1062975421308903557),(19,1139536063473451095),(21,140754468380829),(22,391858250309730311),(23,8449545644995675234440),(26,252568181091784311385539313736),(27,17046364215),(33,6494006103054195196039),(37,1148550411634647175),(44,270246217769000979),(45,55617339782623201728381015),(47,70126220870269782511984775),(55,4612140924325849178129),(56,1139543209158287529),(61,631424684191034964569100369974),(62,1031425481885761669),(64,614090803484090946724127121425),(79,98417364869254),(80,8560329707621518319763),(81,6936696433976968110220),(84,100067639189659),(96,1031448572972048517),(113,1044961022799651021),(114,4685981958111478079561),(117,8523251547150365376647),(121,1080917243191697440),(123,66498963579883003948712076),(130,88859848194340627136561192),(132,53332488618047),(133,123159665246329),(151,17531343052985563626119172),(173,1843320),(200,109960826789897),(202,508960089374457885),(211,4575067281746162974748),(217,1787980734951661572),(224,77380661344279578172383392),(226,126113435359428612),(235,56628540219439),(238,30239925592079),(240,30240126828564),(244,123160269340877),(245,2576175538527269983786079416197164),(249,1085494519158989007),(251,16040190086),(270,72845455256526777146785932),(294,70126147164347284642439316),(301,4058747614811174461495),(306,2072801),(307,70126220964835477874401430),(308,5172633490890096238072543470485671),(309,855785096552431766),(313,9076653869361651949718),(321,9445818437715709305001),(323,140754200354985),(329,5152326320672602172008432993231014),(330,572008833883758614),(331,846776247694688403),(333,17531453724441157293981700),(335,8375677594009993519254),(344,2250764014361342476316),(345,2213857015963588902918),(347,12685000861),(348,4624934143703094195728004704084116),(349,103915996954781),(350,76473745681695617339662520),(351,139100905914525),(359,17114833077),(360,139100570427549),(361,224851335888900),(375,140200551833772),(376,9445881510650212442287),(378,309513120224685469469543284740),(379,9445872508951536099516),(381,9482734440012236267686),(384,486444288650321940),(397,8560329705973458854023),(401,4575211414528572620828),(402,1040457421494231173),(414,4575283473772683313180),(416,98531217821736868141146180),(418,8449545648294411444359),(422,1062977070777532515),(426,1035937878813892742),(436,8707894637619850805385),(437,69823804916390844010201257),(438,1085498367919530129),(439,56630687965263),(440,572019281995948105),(441,40878649505574645177692573188757012646),(444,224306412503116),(450,1459221260285812740),(451,51132458672198),(456,4169419074803425943564),(461,564567156582745544208336289949),(471,38387453479846891496267846),(473,1153060609606779061),(474,572019280922140745),(476,3800421132488084480022),(478,7637744768020833730696),(483,66526963753033),(487,53331616145440),(491,563003284903239712),(493,222657480679500),(495,563003284902903825),(498,1121523316177797284),(500,33853465129440271045066768),(505,77380144830940816575373488),(509,77380144857962415681773744),(513,1080987069898621072),(514,1071984270166769830),(525,609138438975003871658447847592),(546,30528181174660752589791238),(551,121508518387858),(559,69826371108911),(563,9408884439712303341743),(564,77077913376036608451936413),(567,1139540462795194525),(569,74356280566225577106915463),(571,1044961022799544357),(572,119688342051743856322674717),(576,1135030266232430748),(599,454916893846347846),(600,1040442018398281765),(602,9445881521098324664503),(603,508963389520404559),(613,3763586205431351590988),(618,1843286),(620,454917440850173957),(621,486444289657118765),(622,139103724535895),(631,495452590436966473),(635,4612240023311276949550),(640,4132331908230315040784),(642,454893802491289620),(649,391843407506776071),(651,727939572700690847966047551493),(659,140754468946077),(669,574464631308591724591334948998),(672,980486898678163469707078221865),(681,51682885427219),(684,77380144848943670346965168),(686,71637304344289428509073540),(687,1787976884513071108),(698,2555860939762476901350322098241609),(700,11953940563712092479558),(703,71335183677961894102368397),(710,247617327813474940895273492550),(721,609138438938101360918879723692),(723,69827176570927),(737,572019281593229374),(740,1112492474403037348),(767,9261373541367915528358),(782,463922444504588329),(783,9408884439714182652111),(793,562979093835259945),(799,1153061708313116862),(800,8560320675683117465733),(803,140204713058509),(804,15053106167432971141196),(812,309519165997576282116484087837),(814,279807093676060184251115978796),(816,9445746380121402884253),(820,213856219611140),(821,83019436843078),(822,213858904293420),(823,218254266122244),(824,3800421132487614603286),(825,222652312633348),(826,9224412492627606724791),(827,9076626847213527859350),(828,56630687752199),(829,117657878831238),(830,126112335646474244),(831,3252501),(832,3252517),(833,247606143699950350403966746630),(835,3252519),(837,3350823),(838,216057927548972),(839,213861052039244),(840,217707194990636),(841,216060075294796),(842,222105241501740),(843,224854020571180),(846,77380661150554418940813350),(847,1139543212379906212),(848,28715308972093318854197292),(849,571985729063081916551474102417),(851,3252549),(852,3318085),(855,3252551),(856,3318087),(857,495452588758982663),(858,4990042282019698233650276585357446),(859,222657145061452),(860,217709342736460),(861,224307217989731),(862,486444289657053225),(863,454900949786730537),(864,1035942826683719814),(866,3732416503301393357200823033716806),(867,18135842856281024290144260),(868,423386199030833174),(869,571983915489803971482922762327),(872,33853944789819433645621292),(874,2140043014223769698320),(875,8560329705973257527462),(878,8560329705973257527465),(879,69826370822199),(880,77380587633869427754893516),(882,85771571437601),(883,68726725288027),(884,130300651741276),(885,628947897750361596845895565510),(899,1121496924677324948),(900,77380661425339424065388704),(901,508966138030661649),(904,563012082606710829),(905,572025879736918045),(907,4169401060405856100425),(908,67625804152854),(909,4990044760015396988735327860834459),(911,88859811120687052333850660),(912,1031424932129702021),(913,9076816000597370257555),(914,1148553160078090418),(915,76171182117838041390915780),(916,8295815049779761416236850053759005),(917,140200014946439),(918,4612140932571314167849),(919,14942268071505056833607),(920,136905372770487),(921,8892375604550803497156),(923,9445561728686779244689),(924,465521675725580317569332691084),(925,2535452245765937192140834678652932),(928,563012082002665501),(932,1080994216388567221),(933,1148557008570081487),(942,9445818436615929045137),(944,633902378322665666335762530401),(945,16624611785777595736539140),(946,279807093639166693904405291014),(947,508967238280945737),(948,508966136889843753),(951,572025878663061566),(952,139104396026033),(953,77077913371533560258347208),(955,1148550411030290604),(957,463922444504809545),(958,463924093772251215),(959,69827377741886),(960,69827377741879),(961,17114325164),(962,1148555360108077278),(963,463909248217432086),(964,463922444504735766),(965,69827377766455),(966,1071984270166614182),(967,572025879736934462),(968,51682885394454),(969,34088551882774),(970,47832917008437),(971,631424986976067842364865790022),(972,69827377725500),(973,53332488618001),(974,33854018585810625662386222),(975,14647165198473687015494),(976,60480052568134),(977,2039880),(978,983112),(979,9445818437715709108369),(980,4686022487208381456452),(981,633902377325933420680353144854),(982,4686035996358868369436),(983,1148557009375445207),(984,12416639016),(985,12415582248),(986,12416122920),(987,968375087236694163),(988,125908712800453),(989,12416622632),(990,139104395952302),(991,1076477972109123721),(992,9445872508951536042172),(993,3320765255823988736044),(994,7932928714643804070023),(995,103366442524819),(996,12147925126),(997,9408695262688423854230),(998,69824827285557),(999,463926290647785513),(1000,77380587498733948458238097),(1001,1031445274437066899),(1002,8781695141206178586793),(1003,7010591510958125162646),(1004,125352715100269),(1005,77380587498685011130130452),(1006,69825498669118),(1007,29319956358351318570876972),(1008,572019281593180189),(1009,4686022494356817854511),(1010,7932928714643804045462),(1011,8892235968219517862024),(1012,563017030140600349),(1013,32989040254996),(1014,454896551270432809),(1015,1044961022799585444),(1016,10469777441),(1017,1031445275376517253),(1018,1148550411634589886),(1019,572010484829143110),(1020,508960090515644448),(1021,4685981954812271992864),(1022,53332153090118),(1023,34088551882790),(1024,9445881522749001547998),(1025,463918594066391081),(1026,9445881522749001416924),(1028,1144046262788145343),(1029,454892702644117542),(1030,1787970838340345860),(1031,3320765255824928448516),(1032,76171182117838041390874820),(1033,115461875015701),(1034,563003286044147789),(1035,76171182117838041390874757),(1036,563012082606932016),(1037,508960089106333764),(1038,32989040255012),(1039,77077802650515278864507046),(1040,563012082606768164),(1041,1085491217603944605),(1042,9445818464106941382829),(1043,140204578291884),(1044,508960089106333704),(1045,30240126844950),(1046,2292127711867563191954186176897030),(1047,633901471333153050184327233708),(1048,563017029805252677),(1049,9408668240540568223894),(1050,1031427681043259561),(1051,77077581330115492394139817),(1052,130300517498972),(1053,495452588020785190),(1054,4612194984565687418948),(1055,12685058222),(1056,563012082607030332),(1057,9408947493954839863391),(1059,8560320698774472466596),(1060,1121499673590669445),(1061,828761849185280148),(1062,1148555359034204343),(1063,1121500773102297223),(1064,69825297104947),(1066,1044961022799282309),(1067,47833453846550),(1068,62870636653085369849487502),(1069,563000534983155732),(1070,572010485164728400),(1071,572010484829044787),(1072,572025878662783005),(1073,69827377766462),(1075,8117513256110117003314),(1077,1126035161940942995),(1078,88517196365904),(1079,4868332964281059952614886513688712),(1081,563017031214735452),(1082,563017031214342189),(1083,51682885550135),(1084,67626274054214),(1085,572024230469419055),(1086,2039904),(1087,1148554809681158351),(1088,140200014946454),(1091,9445818464106941358256),(1092,60480052420678),(1093,495452589698629654),(1094,9445588750835708592273),(1095,9445881487010712256657),(1096,563009333827960868),(1097,572024230469492830),(1098,1121523316177813670),(1099,66497856833787026402869393),(1100,77077544414117043620905126),(1102,8412562077158187901096),(1103,9445746376822331130013),(1104,9076694401758298259591),(1105,55617266090229096805867612),(1106,1144046262788087982),(1107,38387490413869084560539692),(1110,495452588557656105),(1111,69827377684535),(1112,1148550408480137376),(1114,67627347927110),(1115,69827377872990),(1117,9076870067985174544455),(1118,571985728915503451014106456151),(1119,105011884302430),(1121,8523251547150365376687),(1122,3800452665382795665449),(1123,9445579743636588069009),(1125,1148519072331612326),(1126,16980090932),(1127,6936804533563036868742),(1129,69827377684542),(1130,9076843046387410083975),(1131,572025879736934494),(1133,1022420481855627428),(1135,77380661420849018577494191),(1136,69827377856604),(1138,1153022670414536765),(1139,8523224525002509566087),(1140,105016045527221),(1141,463918595878494230),(1142,495452589698654246),(1144,9076874545743393079471),(1148,74355727132368819156926515),(1149,508966136420106257),(1150,66497856797758229383905413),(1151,56631627399206),(1152,463926292795432998),(1153,76472675504764283819761758),(1154,131951059410985),(1155,68725987065885),(1156,140203907670193),(1157,77380144848951916751347888),(1160,16980091054),(1162,633902378211985178800606863526),(1164,69827377872958),(1165,1148553161084747948),(1166,9445818434416704594080),(1168,122601385541654),(1171,4612194980714644938793),(1172,846777897163571333),(1173,508960089106317320),(1174,508960090381459488),(1177,31131979875570177766735876),(1179,633901773084911518939671339176),(1180,91820294275113),(1182,828759099197349949),(1183,1837530776884428881),(1184,140200551047221),(1185,53332488708128),(1186,53332421115933),(1187,47832917008403),(1188,572010485097168925),(1189,633902378470248625024578281678),(1190,103366375415972),(1194,1085493418036633764),(1195,463924642386993193),(1196,69826371133495),(1197,139103053660364),(1199,69822679752751),(1201,1148557009710989502),(1202,8523595835),(1203,563012082741321796),(1204,572025879736918076),(1205,5111781310923520660451726948958368),(1206,15053106181727964635217),(1207,563003834994483255),(1208,68725651243067),(1209,68725651234845),(1210,9408965508355497582782),(1211,508963389318750249),(1212,69827176046639),(1214,37480832969667857997201452),(1216,4132331908230449299472),(1217,486444287844851717),(1219,103366375415956),(1220,1148550411030290613),(1221,247725470584791078),(1223,255046176790498861839869681708),(1224,59380540940324),(1226,139100503318676),(1228,77380661380308928101482672),(1229,571987392802971689),(1231,55531578957860),(1232,968378385771700374),(1233,9076653868811761893542),(1234,454892702778236933),(1237,120960709066900),(1239,68726255132717),(1240,2292135137996457148764911801876486),(1241,68915560935102388437680260),(1242,22542538678277),(1243,990910128676315293),(1244,33854018585804027250196524),(1247,33853944789827131569438764),(1248,2250741493063529701382),(1249,8892375605650314944687),(1250,85768417296476),(1251,436900846203641888),(1252,9408947493957323702462),(1253,1764713253186938012756388855562244),(1254,56631627382820),(1255,12282405021),(1256,1148550411634450633),(1257,454896551404675113),(1259,77380661420846272550281435),(1260,69825498677277),(1261,121502545199136),(1262,563003286043754525),(1263,1824027674583752780),(1265,906210194089666827543604756526),(1266,122602056712224),(1267,16174760113),(1269,486444291670548557),(1270,68726725247067),(1271,40878608940755437874414784485063458950),(1273,66498484090639526938181777),(1274,77380661420849022000152751),(1277,1144046262788169902),(1278,436892599463739424),(1281,53331683303456),(1282,68725651431484),(1283,119859250946199),(1284,109413085077638),(1287,572019282331623504),(1288,1035950524204638342),(1289,563012083211083824),(1292,9445872513900143747292),(1294,130298906689604),(1296,508960090381090833),(1297,508963389319012425),(1298,9187518997881305768086),(1300,455617246613719975830416310335),(1301,455617247499303311754627047497),(1302,8892375604550803300525),(1304,572025879736918108),(1305,1153058409979633848),(1306,53332153073696),(1308,9445854497302611009720),(1309,1121526065091354820),(1310,8117513239073593114758),(1311,9187519006128649724039),(1314,17114833053),(1316,1121527164602982497),(1317,1153058409308528824),(1318,130299040931876),(1319,1148555360644874430),(1320,1035925232349929606),(1321,9224480049372071608498),(1322,549493036112338997),(1323,69826572460049),(1324,53332488675357),(1325,100065961238662),(1326,9076883578784056991945),(1327,9445881521099398504670),(1328,9445881514501254799550),(1329,9445881516150522241214),(1330,463926291520200745),(1331,70126147096801536703266948),(1332,140754468831389),(1334,1139548160517439645),(1336,1062977070777835684),(1339,9335137996365948010660),(1341,9445746397715199426717),(1347,121502545084448),(1348,62871706577752443885592712),(1349,1153058410315186357),(1350,633902378027490731860252238000),(1352,436891499951816733),(1353,9076622340864584368191),(1354,69823915520293541906776200),(1357,13503584177088541343783),(1358,1076482913400971337),(1360,8523224525002509721750),(1362,30829748465705265861550086),(1363,423386197419933718),(1364,8523251547150365376678),(1366,2535603286540910613948541442342918),(1367,9408924955616275120230),(1368,38386715538020300621275180),(1369,71335183677961894102401192),(1371,616563963369094323335022846103),(1372,1040457421293019305),(1373,4612235519709502054470),(1374,633902376145341804362129260566),(1375,99516138307731),(1376,423386197889835030),(1378,563017029805056045),(1379,53332622778385),(1380,51683154124822),(1381,563000534513369133),(1382,131957436235919),(1383,391858251249369095),(1386,9408965512754819350718),(1387,563012082607030308),(1388,122601385639958),(1389,1040432681274720431),(1390,130298906689572),(1391,140204711878689),(1392,490936345016475718),(1395,9408961009155191931064),(1396,9261373532570748764310),(1397,631423777755100336306609701014),(1398,4686036006804967399511),(1399,572025879535558743),(1400,140204444549301),(1401,563003285104230429),(1402,631425591254555267487008948396),(1403,139100301344855),(1404,131399223705680),(1405,1031445275041407124),(1407,9076653871010986516646),(1408,1153058409375260841),(1410,138003474841748),(1412,463924642588180487),(1414,463901001544704022),(1415,3800484190580187258921),(1417,1139547611097129129),(1418,33539064520742),(1420,66496380738436621734060102),(1421,47832447107091),(1422,572025878662610973),(1423,563003284634443793),(1426,563009333559263261),(1427,3984951635166512840726),(1429,563012082741321764),(1430,1144031959606591520),(1431,8523538487),(1432,563012082606833700),(1433,62127776063527),(1437,124809335308436),(1438,53332622811168),(1440,240187571441019956135555612716),(1441,2039894),(1442,983126),(1443,2190750330704319398414422263578668),(1444,279805279438555332391464910852),(1446,71939646596753318401589398),(1447,76775645023141754001875113),(1448,8892402627796626940069),(1450,508967237542551600),(1451,1130507972356915350),(1452,454892702778335252),(1454,8560118009301034123397),(1456,1843272),(1457,3542193746400837730332),(1458,1153051809486839968),(1459,8707908163811694452869),(1460,572024230469533775),(1461,74357498236005668642668679),(1464,9408965508355497320620),(1465,9076870067985173766183),(1466,9076870068535266394151),(1467,1071983720276615337),(1468,8560226109437797523465),(1469,81917307691044),(1470,1148550411634647206),(1471,9076870068535266394247),(1473,463904850171043881),(1474,37783101318059662709833774),(1475,463901001746030614),(1476,1148555360645005502),(1477,9445881521099197178046),(1478,70126220757660545743331415),(1479,4827785482278566801817606686490711),(1480,549493036447842323),(1484,572008833883758630),(1485,55531914371117),(1486,8117414157133615865989),(1487,4685936917166730846270),(1488,30225285519868054475153412),(1489,463922444504735799),(1491,1035941177416278183),(1494,4612194981816908029993),(1495,69827377856572),(1496,30829600855720029130375172),(1497,2576175538225075449395465706487852),(1498,1139543212245614749),(1500,495452590168531017),(1501,16949563708181030193928527322701692967),(1502,454917443333464069),(1503,119989614280447733327347718),(1504,4058747614811375722537),(1505,1035941177416278159),(1506,1062975421309026341),(1508,68723436593188),(1509,572024229798355023),(1510,572013783632502857),(1512,68726725271643),(1513,68726724976693),(1514,309517654139239919536151314476),(1516,27203708975711765798461486),(1517,139104932913321),(1518,62129789599789),(1519,4989943235330579381096770515427401),(1520,30829748429675369062522886),(1521,563017031214809165),(1522,2535603291982257528956823393386540),(1523,67627347927078),(1526,53332622835741),(1527,309514329703916443748513726508),(1529,56631426015279),(1530,508950742452011053),(1531,508960090515800137),(1533,572025878461669447),(1534,572025877991931983),(1535,563017030409093165),(1536,127008962584740),(1537,140204712902839),(1539,76473265944723366846775390),(1540,68726724984891),(1541,1819484489450373164),(1545,8456732724),(1546,74357498236005667501957255),(1547,12819292332),(1548,9076626847213796294806),(1549,26391030702085),(1551,62129655373895),(1552,490917101146767368),(1555,1148550411634647238),(1556,9408695262138332397718),(1559,1783487578738401321),(1560,9335137994714801275044),(1562,68726725247027),(1564,238715522013962260),(1566,9445881521099398504638),(1567,495452588557590569),(1568,1153061709118423223),(1569,391853304319385607),(1572,1085497268072390852),(1573,572007736318550042),(1574,12416622646),(1575,906210194089666827543739220009),(1576,69827377356839),(1577,1148550411030274102),(1578,27203708975712865108738092),(1579,141304357847136),(1580,140200551882933),(1581,1085493419445690537),(1582,1085493417432424617),(1583,563000534983155748),(1584,252558810735946541210676813830),(1585,1153061707239112815),(1586,391858252457369607),(1587,7342659926432953974919),(1588,140202632208508),(1592,4612109407376003186714),(1593,508963388110798895),(1594,38085258954455229361668140),(1595,1819487788119474205),(1597,81372182396980),(1598,8523251547150365376681),(1599,9076820505846466666662),(1600,490925348289396781),(1602,572024230469156911),(1605,4021664959535279095836),(1607,105011884302423),(1608,574473998380395573308752715798),(1610,74357830281905344559308966),(1611,1022421581367271574),(1613,490934695480574020),(1614,1139541013222080686),(1615,7010609525906457469073),(1616,623994323909329235073576566948),(1618,6936804533563708219540),(1619,495452590436704303),(1620,508963389318815791),(1622,572024227046481959),(1625,1112516666678870180),(1626,636378257774015576790543966358),(1628,15053052124237509918810),(1629,1153058409173934249),(1631,4575067281746162917404),(1632,436889300593090577),(1636,1080995317645164711),(1639,8560320698774204096645),(1640,727939572700668332718904631332),(1642,32989308690452),(1644,9445872502353861918877),(1646,4169401049959085973511),(1647,9408884439714383716527),(1649,16980353230),(1652,9445872477612366635041),(1653,140204712976604),(1660,125347882672165),(1661,69822255308813959751720982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10443dc87330701 0x12413a82990bae 0x6bc11884fb06a2 0x179c26689c3145a) (w 0x50c00640a78afa 0x215400640ab82e6 0x2ae0b980ab0533 0x133405080a70a06)) (q (w 0x50c14c40a78bce 0x2ac27f4299801a 0x2ae2f380a1099a 0x4fc126841909c5) (w 0x229431b82ef0bae 0x1b5c024826704ea 0x8c4266829902e6 0x93605585e70142))) (q (q (w 0x29c18d8ccf0019 0x28426680ab049a 0x13340508298814f 0x179c1a78c148143) (w 0x133405380a10157 0x228406c82708143 0x29e11885e704ee 0x29c3e388e91551)) (q (w 0x28427c823104ee 0x11341ce83808143 0x37a00ec7f3003a 0x1144193841f08fa) (w 0x34c55f87230e36 0x1f242eb801d001a 0x2841a78349081e 0x7611884cd0bce)))) (q (q (q (w 0xad441f88f10b45 0x179c13b89871096 0x28605b801d0462 0x29e306837f0b21) (w 0x305c41f813f1299 0x5cc28381f501b3 0x268c00e84cd0bce 0x762f381730462)) (q (w 0x37e2c387250701 0x7400680bf0e41 0x354473401d8142 0x4fe24789068143) (w 0xf92126c7b909bd 0x13343dc824d0aba 0xa2c64542678a16 0xa662df8c6484e3))) (q (q (w 0xa7647f8a9b0f41 0x12ec25f84571681 0x16d43cb4367967a 0xc5c64d44198be6) (w 0x1a541c3867311c2 0x97218bc573114e 0x108c116896f09d6 0x251c1dc8497062e)) (q (w 0xee633c83350efe 0x154c3bd8409062d 0x19e41dc82d90c56 0xe245704317866a) (w 0x22da1dcc38711c2 0xd52211c77f03c6 0x2fc32043558092 0x114630384b4889b))))) (q (q (q (q (w 0x3621f9c51f07e5 0x123c4e240d985d2 0xae605e82b8896b 0x2021b9c5e706e5) (w 0xc94006408182f6 0x9f463e43258472 0x181c4eb44eb982e 0x14d45d744f98ca2)) (q (w 0x15761778afe89f7 0x17022d1ca8d0e09 0x6ec40e44cb8996 0x2382305c2ab175e) (w 0x17d45c2872908ca 0x119634786c306f2 0x1ad2315c6631515 0x18de2f4800b01a6))) (q (q (w 0x190613b8c1704d9 0x26e235ac98b0309 0x229c0f185970752 0x165e3bf88b70972) (w 0xa36146828b04bd 0x22da361c3ab17f5 0x138a1d3c3a9074e 0x316c0d743a99676)) (q (w 0x1c6e64b87d70daf 0x1b5e2e982370dad 0x1c6a15fc2bf14d9 0x28d238dc26f046e) (w 0x13d2390c3e70222 0x90a27ac1db03c6 0x1c8e113825f11ca 0xdca375c3510dd5)))) (q (q (q (w 0x1d821b5c16906d6 0xb4a1b9c64d0af6 0x27040f0464d8246 0x194c4cc4725903a) (w 0x12345148b9e8e53 0x8c43f24733866a 0xa5617082948f2f 0x158a3ebc47f136d)) (q (w 0x2eba0e7c1cf073e 0x1eb21cfc5451736 0x312c25d879901ce 0x108a073c48d08ae) (w 0xf9c3cd47ad891a 0x300449c84fe87cf 0x2cc23cdc50d099a 0x215c12f47e58626))) (q (q (w 0x21162de8956900f 0x2ae2429c87f0ee5 0x18a412c807b0866 0x163c413864280f7) (w 0x2384138861890af 0x1d410e42718bea 0x1ac0118b66843b 0x2a5410a81c306d2)) (q (w 0x12441b81370336 0x70e0b48ab90a1e 0x19d210ac65508a1 0x18521b4c1af104e) (w 0xe2622e84b90712 0xba228c41315f5 0x2b1a017c3fd00d2 0x14fc3b44675892a)))))) (q (q (q (q (q (w 0x2160428206906f 0x81e1e9848b0971 0x1b520bcc03d02f1 0x1b562cd859f036e) (w 0x279a432c3c31785 0x8841628771113a 0x21a63e089368ee3 0x106a35ac14d0d69)) (q (w 0x177c2bd84cd0a12 0x21c641f86f08837 0x20c2293cb050a4d 0x6440748318716) (w 0x177c303863c9107 0x8b416c828e910b 0xa64289428f8bfa 0x2a840e18b4e8533))) (q (q (w 0x1d8a0e1c1691552 0x2ff401a42d9845e 0x2d40064035891a 0xa843f647638176) (w 0x227608e8b7a9137 0x182c3bf83891561 0x257c0f248a18bea 0x22ae15289709153)) (q (w 0x1bc22ffc5ff0c85 0x8ac5c848b384ee 0x2306069800c9173 0x262437848c981aa) (w 0x9f613e87e691a3 0xb1c39cc73901e9 0x23764e786f091b3 0x155416489db0c4d)))) (q (q (q (w 0xb1443442c98cbe 0x1c632f827700e2 0xaac5d781bb0491 0xb6c17187c28377) (w 0x1bc44e786ec858b 0x23841c485968aab 0x1e6415782a701ce 0x1bda073c4610bea)) (q (w 0x125407382af8872 0x24f43cc45558aaa 0x155437a45978efe 0x15565b086f90e06) (w 0xc24141890914a1 0x7a403288c08507 0x147c0e785630112 0x46c1fe85b10b5e))) (q (q (w 0xbfc2c181ef00cb 0xa0c16182c1107e 0x2624440872b1196 0x1d7c1758c571162) (w 0x2202044c23104ee 0x194c458898900ca 0x279c16082c304ee 0x7c40f7816d056a)) (q (w 0x151c3464065907e 0xeb42bb86d30d26 0x16d42fb84f109e6 0x118430d861912e6) (w 0x1943bc87150eda 0x20fc60b81d31186 0x22411882770296 0x19616082c30542))))) (q (q (q (q (w 0x11842f48a590ea9 0x232c3bc87150c82 0x9dc16182c100ca 0x232a032c0890462) (w 0xbac329872b0506 0x1bfc2aa80650e0a 0x8c413b86f516c2 0x107403840658de2)) (q (w 0x1bfc3788065132a 0x1bd400182ae80cb 0xc3411186e280e3 0x1bd2044c10d0222) (w 0xc37b416d8872 0x27341c68014839f 0x11745d940159322 0x198c327859083d3))) (q (q (w 0x133465083e483df 0x2a2a0f8c1450a16 0xdaa13bc4dd0cb6 0xa0465d85a50dae) (w 0xa0e266850b1386 0xad60b98c67147d 0xe0217fcab71449 0x29c303887f04ce)) (q (w 0x6a426685db10d6 0x29e00e81f10356 0x10021b5c5611565 0x337c1b4438d8776) (w 0xbfc03d8292875b 0x133414081691572 0x29c006407b8a16 0x22941bd8a3f102e)))) (q (q (q (w 0x196c28584cd03de 0x29e13f8a4b0c9e 0x7d444a82b506a1 0x1104053816f0b16) (w 0x1baa053c27f0876 0x7240a2837b000e 0x176c51d83e51022 0x21aa0f7c50b099a)) (q (w 0x341bf81ab0c1a 0xcac0b9835106d6 0x7bc27f84fd064e 0x13342ed8441014e) (w 0x196c398801d0a16 0x10ec13f8a4b0c9e 0x7be2528884814f 0xc92053c0a70de5))) (q (q (w 0xa0c03d81c30636 0x1bcc053828116ee 0xbfa03dc4cd0a16 0x29e2e986dd0866) (w 0x176c65a863504da 0x146458081690502 0x9b4053826a8387 0x14640b482810bb6)) (q (w 0x5a42ed82fa814f 0x22a141c5191602 0x3292149c1c705fa 0xa4c0d781490522) (w 0xec035800d013a 0xa0c5ae819b033e 0xf244fd8b0102d2 0x1b742e98aa11012))))))) (q (q (q (q (q (q (w 0x70c05381f5114a 0xa0428c807b0882 0x14ec14984ea80d7 0x5a414082830336) (w 0xf0c1db80a71602 0x110428c843306a2 0x1f545a6878d0092 0x1464140816900d6)) (q (w 0x193c143406b8de6 0x29e1cb838c813b 0x1c1a0e1c99f16c5 0x193c39582f10cf6) (w 0x1bca0fac27b1102 0x2b6c41f428384fe 0x1ada143c2311092 0x1a5422e8457076a))) (q (q (w 0xf842fa887b0972 0x17c443681c08523 0xa9414887050c9e 0x2d0c24789270556) (w 0x9c38185db07c2 0x28d20e0c6f51686 0xa0c0e04291821a 0x1bfc03d806b0de6)) (q (w 0x1bbc220807b0df6 0x22fc42741c180d6 0x2dc382800d091a 0x8c414387031366) (w 0x1bc437b8441004e 0x10ec0e086f103ea 0x1bcc035807b0506 0x1ee22780f480d7)))) (q (q (q (w 0x1ae21f806b0df1 0x28ca05bc2bb01fd 0x3d6379806b04fe 0x7062be83490809) (w 0x1ae035866301e9 0x3d62ed85110c55 0x2b220fac235052d 0xab45924283890a)) (q (w 0xa4e29b883c850f 0x3460688337085d 0x1c14246878100d5 0x1c0c2468780852f) (w 0x1bdc04e8bdb0e0a 0x10fc37c806b0876 0xad62f587b4813b 0x15bc2b6887517a9))) (q (q (w 0x12e422b845d15de 0x14dc24685f507c2 0x97c16c82628577 0xbee2c38a6085b3) (w 0x1cea17fcb9b168d 0x3164446431b8556 0x2cbc0354325911e 0x37c1be8266866f)) (q (w 0x2bc40f881ab0476 0x183c19b870510fe 0x29244f780070016 0x1334210809d10fa) (w 0x1ac12c850b06b2 0x9da06fc5950bb6 0x214c01b41f18bb6 0x7c438180df0dfe))))) (q (q (q (q (w 0x10841ac806b0a16 0x1c144a0837280d7 0x37e378887d066e 0x193c4a08af90ec1) (w 0xf8429b82bb0e0a 0x1c0c43e80df0dfe 0x1bec3788359004e 0xc2a06fc09d00d6)) (q (w 0xa8414b89410522 0x17b437f83e1124e 0x1bc406f85110bde 0x9c38186ef10fa) (w 0x1ac37d809d06b2 0xc9448285a081bf 0x1bfc29b83e1050a 0x1bfc1f0829083e3))) (q (q (w 0x1bb416182b884cf 0x7c213bc45508c2 0x1c120f8c2670c9e 0x99c13b81f110ba) (w 0x37c07a86ff07c2 0x1ac37d80270e06 0x21f41ac809d0dde 0x19f2035c7a31686)) (q (w 0x1914402409d88c2 0x3d614286f081bf 0x7c62c384ad1001 0x1bc2133c0bd0de1) (w 0x338c675427795e2 0xaac6408616850b 0xae608884bc852f 0x1ae215dc2c30de1)))) (q (q (q (w 0x2b3c33786830a86 0x16dc2fb80af0162 0x2b2c30c87eb0c36 0x21e2161c227055a) (w 0xab41618619074a 0x16bc2f988388617 0x88c54443378c72 0x41c3c94351822a)) (q (w 0xdae25c84c10212 0x24a4378437387c2 0xdfe2048a5486fb 0x1b021c6c7bb0de1) (w 0x1d442c8087007e 0x2b44d5439790ca 0xf0e230885a874b 0xa5a11ac2350de1))) (q (q (w 0x2f405b43c98b7e 0x15bc4bc859e816f 0x11941f08836817b 0xf641b243e58f86) (w 0x264216444f9062 0x19bc27a882d0996 0x2f8c509835b06ba 0x25e464280bd0a82)) (q (w 0x14c1da85f50ade 0x1aec45c409980aa 0x1da415886970d7a 0x2f8c1ec84630ace) (w 0x15041f2866f1062 0x2645c28baf11c2 0x15402983b50bea 0x20dc0d986908133)))))) (q (q (q (q (q (w 0x125c214842306b6 0x26602a80990812 0x1bc20f2c1dd03c9 0x4cc37842cd859a) (w 0x8ee11e823a8267 0x1bc2127c24f0de1 0x9cc378425384a6 0x94612886f084e7)) (q (w 0x1bc213dc27b0de1 0x95437842c18582 0x95e12b86f084ab 0x1bc205cc0b90de1) (w 0x2fc378424b8496 0x4e609c86f0817f 0x1bc213cc2790de1 0x8cc37842318462))) (q (q (w 0x4ee09d86f08467 0xa220a1c1430de1 0x8f40a24289847a 0x52611e8148828b) (w 0x1bc2054c23d0151 0x2204378435b923a 0xf9642586f086bb 0x1bc2242c8db0de1)) (q (w 0x26dc37844979342 0x12f64a686f0894b 0x1bc21cdc39b0de1 0xecc37844cb9162) (w 0x137611e8a668767 0x1bc2015c02b0de1 0xb3c37844eb919e 0x13f62e486f0859f)))) (q (q (q (w 0x1bc227fc8a30de1 0x314c378450b989a 0x146641a86f08a23 0x2bda168c2d10de1) (w 0x1134378453b847a 0x8f611e857e889b 0x1bc22aac7490de1 0x1cac37845638f8e)) (q (w 0x7600e86f08aef 0x1bc206cc0d90de1 0x1f4378457d8f92 0x15fe32086f080fb) (w 0x1bc22c5c7970de1 0x7d437845918fae 0x16963b886f083eb 0x1bc2192c3250de1))) (q (q (w 0x126c16240b7816e 0xb7434a42c58946 0x2022e4c67305ae 0xd8a2edc5950bd6) (w 0x9222f6c18916e6 0x11f41c045ef823e 0x25e45ec460d88da 0x2da42ce8bd10516)) (q (w 0x2f8c45b8919175e 0x9a4202462b8bea 0x161c3ea85cb0ba2 0x9a61a484ad0c3e) (w 0x12e2161c4610585 0x1184161848b0616 0x182411985d68587 0x8dc64e82be8617))))) (q (q (q (q (w 0x4ac59542bf8b9e 0x2a9c648842e880b 0x1906422825c8c6b 0xa4c4b9801b025d) (w 0x2462097c5371122 0x12ac31c42939562 0x2eba322c5e10c0e 0x47c1558185036e)) (q (w 0x19060a98640836f 0x190416a8c631159 0x1b060d588d88d07 0x1b5e0a880cb04c1) (w 0x137a36ec11f1841 0xc7e18f854f0a3e 0xc221c7c38f0a91 0x1d422a4c6530422))) (q (q (w 0x218438646eb9686 0x77c0f187fe8de3 0x17e429b8ba083c7 0x1c1e30c8acb0c36) (w 0x1c360ff81e30b3d 0xe3a38ac31d1255 0x6945e48bd3024a 0x1cae2f987e8871f)) (q (w 0x1b1a39dc2a11039 0x47c09185bd12ee 0x31ca363c2490486 0xab41e1474983fe) (w 0x3e22c800e8787 0x137400683eb0689 0x147c19084130702 0xfae08886e2868b)))) (q (q (q (w 0x28d437b445987fa 0x116621c83cd08b2 0xe020e7c1cf0e05 0x2d457d44dd8822) (w 0x116437c476188da 0x194c2d84459887a 0x88432983f28ed3 0x52c181826c87e7)) (q (w 0xf0427985ad0b52 0x8460b8375065e 0x131c2e985c516ce 0x16a628f832109be) (w 0xdd401e803b04e9 0x12602484728b5b 0x11ce2ca835900c9 0xdd23b6c43d0df1))) (q (q (w 0x2cbc1574347868e 0x1de600187028ee3 0x54c0c38b7909e5 0x147c22c86ef0dfa) (w 0x2c545ec47818642 0x185c0c2845d08ae 0x54c3be86b50c2a 0x14d437786fd0e06)) (q (w 0x16d42dd84c709be 0x147c19087810b7a 0x1da23bec0030eda 0xdd4027818903f6) (w 0x255c278832f0aca 0x1bbc38286fd02a6 0x1df408e87ef098e 0x1dc422c851f0642)))))))) (q (q (q (q (q (q (q (w 0x2df40f38728809f 0x147c02787050836 0x13e12c877108b2 0x1bda0f3c5c51391) (w 0x2b52027c439009e 0x106e2c085cb0b8a 0xc840278c5d0f05 0x115459d441b8836)) (q (w 0xdd4030800c89e3 0x10bc59d832f0176 0x4fc376846d0ec2 0x116428f83210e06) (w 0x123c2e88003009e 0xe04067876d055e 0x106e15789550836 0x123c25d86530111))) (q (q (w 0x2cec22a82410542 0x4ec11381e1015a 0x1db43c1841b023a 0xabc027832118ba) (w 0xd12044c7710e0a 0x11b42d143458822 0x2b4110865315f6 0x1c0c16181e10dda)) (q (w 0x474382813b068a 0x2243f7831f0182 0x13c0bd82af0006 0x13e3b6851f0ee2) (w 0x168a044c44b0eed 0x18a4044865307e6 0x8841908c5d0a3e 0x12ec08685968183)))) (q (q (q (w 0x8840608705091a 0x1bcc00187030f66 0x13c3b684390dee 0xe02060c17b08aa) (w 0x194c044863b0b02 0x1c0c47087051282 0x14d42a886f30dee 0x30c43f784e70b96)) (q (w 0x147c1908cb312aa 0x22622a804f0872 0x15942c08aef0e09 0x16a4374870487e7) (w 0xd0c1df86fd0eee 0x2d440a2802106ea 0x11f4236838107e6 0x1c0c62f82ad0dda))) (q (q (w 0x10e428f83210dee 0x30422a876d08b2 0xd640388089023a 0x1bca044c04f0de6) (w 0xd64032804f809e 0x79a044c0890b2a 0x16ca060ca110b02 0x154427381bf0ca6)) (q (w 0x6fe22c851f0642 0xdd2024c0490b59 0x58403081f9008a 0x6bc0a28583041a) (w 0x1242e982370fde 0x178c22c851f0642 0x11602781bf05de 0x1c6c0c6809f04e9))))) (q (q (q (q (w 0x6fc17785e3028a 0x10e4022867b009e 0x3060608356813f 0x5dc0c6c65313e9) (w 0x9d40608375031e 0x1fbc2e585d3192e 0xc84022867b013e 0x178c22c84390a3e)) (q (w 0x11602781bf05de 0x7c3f780c106e9 0xc8402280070052 0xbbc22c84390a3e) (w 0xeb2022c04f037e 0x147c0df8045099a 0x1bb2022c417009e 0x306381809f93ba))) (q (q (w 0x1bdc197885f0489 0xbc37280c0831f 0x2d437b848d031e 0x153408e8439015a) (w 0x5143b680450e0a 0xa419084df0aa2 0xa4006851f0fde 0x9f2017c51f0fde)) (q (w 0x514017816700c2 0x1fbc26f80290aa2 0xbe027851f0642 0x30c5a8829f0289) (w 0x18c43c8856505aa 0x16e4157848d0c5a 0x13c22c851f048a 0xa408e802f015a)))) (q (q (q (w 0xa63b680450e0a 0x18c400682d50091 0x2b41e186ed016a 0x147c2fa85d30b8a) (w 0x1c0c017804f08b2 0x123419080291862 0x1c143b684390dee 0xf0c376402f808a)) (q (w 0x1db4381802f0176 0xc840148c31015a 0x7a461f86968053 0x115c22e82ab06f2) (w 0x1c745e988e1175e 0x1c143fb87530e9e 0xcbc50883c116e2 0x2974003802106ea))) (q (q (w 0x14d42a685510746 0x101c26e8345027a 0x137c18f85c70b9a 0xa459d8afb0fde) (w 0x116421c851f0642 0x11cc02780890eda 0xbbc31d4007809e 0xbe1ac87a48053)) (q (w 0x22cc1354007800e 0x232424b404581b2 0x13e246805a8093 0x15a419d88890851) (w 0x1234073405b8916 0x3063288a628113 0x27ca073c49512c9 0x4545ce418f88fa)))))) (q (q (q (q (q (w 0x37a0dfc47f0596 0x1ab41a040df8bb2 0x2f45998be683f3 0x128c1bc40bd8ace) (w 0x7545f3420d8936 0x34c21a41d592f2 0x1e4a13ac5e9082a 0x7e2019c7ff0066)) (q (w 0x287431241f98d26 0x136a13ec5f30b6a 0x15941e5429f837a 0xc7e0198be0855f) (w 0x1ffa1a1c2d70f29 0x3ea1a2c2df195a 0xfa43cf435781c2 0x12741d743a38d72))) (q (q (w 0xde21d6c3a70ae2 0x252454889df138e 0x1bd21d7c6950d2e 0x1bfc2e68afb0fc2) (w 0x276c48887bd0c4a 0x99437c8495021e 0x38417e80f8877f 0x1bb423f846f19b2)) (q (w 0xbac38282e5077e 0x305c2ad82e91222 0x1d41f587f88787 0xbf437a86ff01fe) (w 0x11fc5348afb0f7a 0xefc1e186ed0826 0x1be424a82e91222 0x156c175870504ca)))) (q (q (q (w 0x14c411e43bf982e 0x1f1405080fb0872 0x3407085cb0dee 0x2d453682bf0006) (w 0x1c0423780bb08fe 0xbe432d82fd0cbe 0x364174891105ca 0x29a41df8c170ab6)) (q (w 0x189a05acc170ab6 0x1bda070c55b083a 0x1bfc00187e102da 0x38432d865f0e02) (w 0x305c1df80b50dda 0xba448882eb0e0a 0x5b205ac2650df2 0x1bfc23f86ed0fc2))) (q (q (w 0x9f2070c0030dee 0x18c425c8323062a 0xf843f087dd0b86 0x1bdc07084390dea) (w 0x1bfc24a860f0006 0x196c32f870101c3 0x1be4174891105aa 0x1bec175870504ca)) (q (w 0x2c4c37f423d816a 0x1be45a180270ff6 0x382013c35904ca 0x125401387010592) (w 0x9e37d82650df2 0x33a401380710f49 0x9e13286f90e0a 0x17cc2da8add0c41))))) (q (q (q (q (w 0x22cc3d981250c62 0x1be424a8259004e 0x8f437d870504ca 0xbac16a8911016a) (w 0x1be2013cc1705d2 0x125437b8071886e 0x1c1416a877f0942 0x9e013870305d6)) (q (w 0x1f7a05ac5190ddd 0x2c22070c367079e 0x8ac09186c71266 0x90c12485bd0452) (w 0x6860d086ee847b 0x12215fc2bb04ad 0x4ec37740d981b2 0x199410883108277))) (q (q (w 0xb2611a82528423 0xc22172c5cf04a1 0xba63c181af11be 0xbe622a87e5083d) (w 0x118430d82070cb1 0x12741d38b1885fb 0x193c3848a4e8647 0x6760ce86ee86cf)) (q (w 0x26c21dfc7e70ddd 0x20ac1e88385084a 0x19a418d870d0d4a 0x144c09181251396) (w 0xa94204840b044e 0x113c39783608637 0x19f434a80550032 0xa9418d81e10d6a)))) (q (q (q (w 0x16dc20584090566 0xace11386330a26 0xf642e085f70d6d 0xd9459886bb0662) (w 0x26d400c815306c2 0xf64627431b80aa 0x17d42fb86110d6e 0x21cc5e881c286c3)) (q (w 0xd842e086bb0a6e 0x154c21688eb0756 0x1b6c18d866f0abe 0x2f2434886950d2e) (w 0x144c0f086b5103a 0x16c20e1c2270c66 0x15ec3b98909076e 0xc6e2848653184e))) (q (q (w 0x12b430f85cb0f09 0x33c55343618702 0x9142de8b9a86cb 0x7421c2ccbf034e) (w 0x334440543ab8436 0x14dc50743c3824a 0x14f450743cb87c2 0x71600b81c487d3)) (q (w 0xb3403a80a30e71 0xcc419140a38356 0xc8e0018734859b 0x149a1f9c5e91525) (w 0x14ac377441188fe 0x7c62ef81f08827 0x15221a8c3f906a1 0xbb40c6441785da))))))) (q (q (q (q (q (q (w 0x106e08a8736831b 0x18da212c2310afd 0x178c0144415882a 0x7560ec81d48053) (w 0x272a0ecc33b0759 0xddc0f5433b8246 0xdde29486ee83d7 0x1bba109c2130ddd)) (q (w 0x4d43774217842e 0x4ce09986ee826b 0x1bba105c20b0ddd 0x884377421f843e) (w 0xeb629186ee8443 0x1bba216c5210ddd 0x1494377444b8a1e 0x116628a86ee889f))) (q (q (w 0x1bba237c51b0ddd 0x1a437742818502 0x18e03186ee80d3 0x1bba02ec05d0ddd) (w 0x4e4377406180c2 0x9e613c86ee8273 0x1bba0cbc1970ddd 0x58c377416182c2)) (q (w 0x5960b286ee82c7 0x1bba0b5c16b0ddd 0x4dc377416982d2 0x4f609e86ee826f) (w 0x1bba033c0670ddd 0x59c37741938326 0x66e0cd86ee82cf 0x1bba0ccc1990ddd)))) (q (q (q (w 0x5ec0ba419f833e 0x5de0bd817682eb 0x5120a3c17b028d 0x5ec299414582f6) (w 0x125e0bd853088e7 0x1b224dc17b0a5d 0x5ec144406d82f6 0xa26005835682f7)) (q (w 0x2eba040c5950101 0x250a1abc2ab0dba 0x4ec27144a388ae 0x138c0e4814489b7) (w 0x8840cf44dd89be 0x140e0b485028a1f 0x1f8a271c89d09c5 0x178c48a45158ae6))) (q (q (w 0x25c04e8a048a33 0x2760f18ca6812f 0x146e62f88130491 0x185c22a85b910cd) (w 0x47427285350c36 0x1234462451b8a36 0x5d60f681748a3f 0x9aa0f6c5e70a05)) (q (w 0x135a281c1690f62 0x9242de85218c26 0x26bc2804523848a 0xada280c18b030e) (w 0x1ec4187452582c2 0xb2294c2210a4f 0xb612084450b7e 0x32222c5d915cd))))) (q (q (q (q (w 0x64e01081930f6e 0x305a287c7b10a1d 0x1ec40ce8aa9026a 0x14be1c683088a57) (w 0x232a298c06b0df9 0x139a299c1690f62 0x16ca2a4c54f064e 0x153e1108665085a)) (q (w 0x86010801f0751 0xe604780390115 0xe840e380250289 0x99c15f402589ca) (w 0xafe00f806c828b 0x1bcc32a80370ded 0xe8659d84e4806f 0x5cc0d780dd0019))) (q (q (w 0x26428b40dd82de 0x30c67d40998002 0x2643d8816904d6 0x1bcc37a86fd0366) (w 0x21d416a86910d0e 0x17d446988d70846 0x1de425089650f9a 0x402a85168133)) (q (w 0x9aa1d4c6870366 0x149a272c16701aa 0x4f442a451785d6 0x122293c44b099a) (w 0x8dc295404985d6 0x84c1058149035e 0x11bc0b4819f033a 0x9ac0b081ae8293)))) (q (q (q (w 0x67641982ef046e 0x67a295c2170341 0x202a2adc16908b2 0x77e0ff8a1303be) (w 0x6600d801903c1 0xcea0e1c2b30385 0x157e0f087eb054a 0xde22bfc2a519a9)) (q (w 0x2e1429e8bc90c9a 0x20dc63a859a8b2f 0x310c353831c8b53 0x14f42cb86b90002) (w 0x178c2ae40018a6e 0x11161bb84448abb 0x1e8445b8bf30d41 0x17d426488a70c5e))) (q (q (w 0x151409584d68b2f 0xede1db85588b5b 0xedc1f8890b0869 0x61c0288980876f) (w 0x1c94057829b1016 0x2d6435a82a90546 0x89c4d289d3024a 0x48c4da81e080a3)) (q (w 0x54c5c186330b92 0xa6e06280cb044e 0x157433b804702ed 0x105c11089e70436) (w 0x26aa0bbc2eb0612 0x58421243f18f72 0x5da20bc2c110e2 0x4cc3c141778f62)))))) (q (q (q (q (q (w 0xbac3d884e4884b 0x157624783648ab3 0x14662c181610a31 0xe34297842504ad) (w 0x173c20e8622884b 0x23341c68257049e 0x11640b28c94883b 0x7c60f8828482cb)) (q (w 0x29da142c1531075 0x85c2d942f785ee 0x6ba10bc42d0aa2 0xc3430485890426) (w 0xc922a8c63d0c7e 0x4dc42343258232 0x18241c08589035e 0x133431e88850c7e))) (q (q (w 0xbec0f78380826f 0x84c261830e83df 0x173c11b81af0c7a 0x177c3d8853305e2) (w 0x2f0437a42f185d6 0xfb41c045bf8dfa 0x11641108729110e 0x16ba2e2c57b09f2)) (q (w 0x92a2e3c3f50aae 0x130c187830d02f6 0xfd42d78399083e 0x18241c089e708e2) (w 0x1fd461e82fb0b9a 0x92e2e2857b09f2 0x14bc25e8133182d 0x21a1fac221082e)))) (q (q (q (w 0x167c0fd808d014e 0x162a043c565159a 0x23613c816701aa 0x14b2053c1b517e9) (w 0x59e0cc819f0276 0x1e1a13cc14b11d9 0x56619c80cb02b2 0xbac0bb8519056d)) (q (w 0x194c3d986f30dda 0x13e613287028987 0x2d54413856512e9 0xc1c0fd82130416) (w 0x4c00881e0860f 0x1a42008c0191256 0x55c337867d0afe 0x1e4c3ff81b1018a))) (q (q (w 0x1972009c2d50f06 0x6622b845d0c26 0x14aa1e9c3d31405 0x87c64f45198266) (w 0x14ac292819e8a57 0x67e3d8821f00d2 0x1a610f80690341 0x14963728a210dc5)) (q (w 0x45c187820b0cc1 0xa8c02c866e8a5b 0x6544a287c30d72 0x46a02cc10f07a6) (w 0x20bc2d883fb07fa 0x194c26588710b06 0x65616082bb119a 0xef40e883950801))))) (q (q (q (q (w 0x2d22047c075011e 0xd820e8c01107c2 0xa8e2bd86530c8a 0xd8629985cf1099) (w 0x19e03080670019 0x15ec22c88870545 0x4da151c2210ca6 0x2ba431e41378896)) (q (w 0x1a0c16a80c3065e 0xe562f08b83170e 0x79219cc33919b9 0x5340f181ff05ba) (w 0x41c13141e5844e 0x30d21fdc4b90212 0x2ccc12f822d170a 0x4242448493020e))) (q (q (w 0x952083c4b907f6 0x1a4205cc0b911fa 0x42616c82d705ba 0x81447d85db0fb1) (w 0x8b61eb80e0840b 0x20aa16cc45d1259 0x1fac40e81c502fe 0x16842b286130bda)) (q (w 0x20a20bfc3e116aa 0x184c0c187c3183e 0x18cc3f581e10afe 0x60e22e8457044e) (w 0x4240c086a70e29 0x60c33e80c51056 0x16426884cd02fe 0x89c31986d70022)))) (q (q (q (w 0xf841b5845d03ca 0x5fe14d8b868213 0xcfc1b58613183d 0xacc357893f103a) (w 0x10ac34886970676 0xa0c5c388770aa6 0x123c0f28343027e 0x89c3198513019e)) (q (w 0xc340be873a8303 0x1e5406782d51056 0x24c130417d83f6 0x30c5754183845e) (w 0x19041318565065e 0x7162f08153050a 0x12e5be804b02e9 0x18520bac2270c65))) (q (q (w 0xb2117c619037a 0x18c006402d824a 0x11c21a426180ba 0x192c4a5429b974e) (w 0xdca19dc7030567 0x1bd437f86f908aa 0x18043a5864b0dc2 0xcec379870306f6)) (q (w 0x1fac2bf80188677 0x10641898875074a 0x11541f085e11036 0xb5c5ee8696867f) (w 0x20ac3c9815709da 0xccc21a83790186 0x1184009833f065e 0x5641b5845d08ae))))))))) (q (q (q (q (q (q (q (q (w 0xf84008840f0bc2 0x1bd437f86f90dfa 0x4e21b833b0de6 0x16b45118bd3131d) (w 0x1bec26485371032 0x118437680bb0fe6 0xf8422a845d08ae 0xadc0b0881e82b3)) (q (w 0xc1c3768063010e 0xf9c086810f0dc6 0x105400681590982 0x1c0c2ac87b105d6) (w 0x1be41f086fd1806 0x21e00986f50dfe 0x25d42e7835504dd 0xef2183c5e10782))) (q (q (w 0x1bb410f806300e6 0xf9c086810f0dc6 0x9d400681590982 0x1be41f08087060e) (w 0x1bd42ac87b105d6 0x1bf460187030dfe 0x215a009c4370026 0x21e109820b0f06)) (q (w 0xd4c5d3803f02cd 0xa6c01d8166807f 0x1bea105c03f086a 0xa8408e813b1042) (w 0x8d611a856304a6 0x10d4105857d01ae 0x17842f58087007e 0xe343148c13081e)))) (q (q (q (w 0x100c157403f8dfe 0x59c0fd821f16aa 0x10d402380410076 0x103c2f085eb0696) (w 0x13fc37d4047871a 0x120437687f308c2 0x8d40068139028a 0x1be401f80470afa)) (q (w 0x1bfc37a838d059e 0xfe31480131826 0x8c420b837d0091 0x4c1c68437007e) (w 0xec43740138bc2 0x29411d403b8082 0xb9c1e085d7086a 0x192c4b18801099e))) (q (q (w 0x103c2f086010e96 0x4e21c8012807f 0x114a020c64b03e1 0x1334529824d0152) (w 0x14d429b86fb0896 0xcc0d88be0808f 0x190c16a87830ffe 0x2f4c2cd856503c6)) (q (w 0x11c22a836a8093 0x13a420785e10092 0x11e21c86f507c2 0x112c3dc84e31355) (w 0x1fe404283628093 0x1a341d88c1f0d36 0x2f4c2cd81e318ea 0x2161f085371032))))) (q (q (q (q (w 0x112c126839d0091 0x21d41c080850df6 0x11c2e585f30c0e 0x10438184e90c52) (w 0x1bfc00984390dea 0xb540a585fe808f 0x10d406187931056 0x103c2f085870692)) (q (w 0x21e1948b048093 0x4c3798049008d 0x32023c4370df2 0x10d4614834f0472) (w 0x2960b485e11192 0x1bfc38188410df5 0x46c4b582a101af 0x8c4d584550c1a))) (q (q (w 0x4d40cc8261003e 0x161c2c483690426 0x1edc40f85d30a4e 0x1ec40208533014a) (w 0x5a420785eb05d6 0x11c1b080470026 0x1f9437d401f8026 0x183408e813b1356)) (q (w 0x1bfc1c6814504ce 0x118408784c0808f 0x29637f83e10dda 0x7c37a86291826) (w 0x1e0c32141358872 0x11c09982e50b0e 0x4d40a282bb04ce 0x18a41c68c130df2)))) (q (q (q (w 0x4e00f80130bc2 0x4a00fc16b16d5 0xf3410b4013886e 0x1a9c14e86fb0af2) (w 0x128c35b86b90db2 0x165431483d7079e 0x4441cb86e2826b 0xcbc37e8135021a)) (q (w 0x3f20b3c6530442 0x155c03c83ab113a 0x16041c08a0708fa 0xb5431e863f0c0e) (w 0x59c21a80c30f26 0xb1c38186f30dea 0x6ac32987af081e 0x3f600985e11236))) (q (q (w 0x4d6376810f0269 0x1bb408782d701c1 0x181c2c083810706 0xb540ed863d0c7e) (w 0x10d406187931056 0x1bd437e8135065e 0x103c07e87030de6 0x246c0d886530f5e)) (q (w 0x1be421c80130bc2 0x4d6151801281fb 0xa6c0cc40fd81fa 0x3431c805d0b02) (w 0x93c08d80bf0b9e 0xd6c2b18425028a 0x246c1c682c10266 0x103c2f082210ca6)))))) (q (q (q (q (q (w 0x4d407e80130872 0x4d605d87f281fb 0x4c0b3c7af0e05 0x130c3958c4082d7) (w 0x2f4a0d5c2590ca6 0x5aa0edc1a5137e 0x3f400985e10356 0x194c28b416b8df2)) (q (w 0x4c151816a8357 0x10dc00980fd11a2 0x1c0c01f82b28027 0x3f60bf86fc807f) (w 0xfe01f80130de6 0x10601f80410e05 0x2442b28b7f0019 0x19f42cd8b9d098e))) (q (q (w 0x14dc08a82a109ae 0x1bb449381250a0a 0x16422a84730df6 0x17ac36b836b0212) (w 0x1c340088175044e 0x178410286e307c2 0x10437a80130872 0x1bfc01f84390de6)) (q (w 0x106634803f8df2 0x25c29a834d0b81 0x2f4c152811d0246 0x2f242bf85f90452) (w 0x15e420c8aba80b3 0x2e1457c81e6812f 0x1fcc23e8489102e 0x8b408786ed0176)))) (q (q (q (w 0x56425c83e10c1e 0xcbc19984351192 0x16434b86ab012e 0x2eb419c87490df6) (w 0x17842f584970dfa 0x1bd41f08837081e 0x133428d40978026 0xc4c29b86130df6)) (q (w 0x1abc3698341189e 0x128c1e986b90d26 0x13a41f082d90982 0xc4c3b189aa8177) (w 0xd3c1a4881b0c1a 0x103c2f08435065e 0xa840d6807a82b3 0x1fcc195851b06d2))) (q (q (w 0x2e7203dc40f099a 0x119c13482b70c1a 0x1b04219807b08e6 0x2324069876300e6) (w 0x1bb4371815901aa 0x2ec086810f0222 0x108420786290bd6 0xbac04b86f50026)) (q (w 0x10e437f803f0082 0x1060b3803f8df2 0x2b423e83931355 0x155c28286ed0b5e) (w 0x17cc1c086fb0fd2 0x1e1402486450096 0x86c37e857b0fea 0x1bcc329891b072a))))) (q (q (q (q (w 0x10401f80130bc2 0x2f240fe87c28093 0x4741e784a30316 0xeac08681910dc6) (w 0xb1c03c830d0f4e 0x6c432987e90dda 0x1bd42ab83830436 0x17cc30385810702)) (q (w 0x246c1758c410c7e 0x4c2f080410ca6 0x1be421c8049007e 0xfc3148c12807f) (w 0x1f0c16b81c48083 0x1d44fe87830093 0x45425280ff0626 0x118437682bb04ce))) (q (q (w 0x1fe4260844708aa 0x20dc10286e305b2 0x1ce00983e10e92 0x206c3c183330091) (w 0x129407f831300ea 0x41c22a845708ba 0x4c1f08749106e 0x1b8c13382bb021a)) (q (w 0x1fc40398013040a 0x27f40fc404980e6 0x118437684a50626 0x1fe4260844708aa) (w 0x1ce1f0842105b2 0x10d444c817114b5 0x206c185832f035e 0x3fc18984cd00ea)))) (q (q (q (w 0x115407c84a50736 0xf8420785e1020e 0x1b8c15d8267021a 0x12403986fd040a) (w 0x1cc3f880130de6 0x10437986ff0092 0x10d2024c6f5007e 0x1b8c19781150146)) (q (w 0x12941898cc106be 0x103c2f084c108aa 0x2822039c2670026 0x1d410e84350072) (w 0xf8c37181150146 0x103c1338073079a 0x178448d821b0352 0x15ec14286fc80e7))) (q (q (w 0xf3416e83370aca 0x11844b984c101c2 0x194c1eb80730dda 0x178448d821b0362) (w 0xeda009c0130a22 0x11b40fa83810392 0x2dc36080a3031e 0x1b8c376807504ce)) (q (w 0x4c0868111021e 0x86c0d48653081e 0xfc2f0891b0582 0x4e37a80490082) (w 0x96428888dd0149 0xfc02084390026 0x10dc37c84390dea 0x1bfc56f87f88027))))))) (q (q (q (q (q (q (w 0x120c37c87030c8e 0x12b42558381094e 0x294c37d403f8026 0x2a430480850dfa) (w 0x3ec14482ab0032 0x2b415b87eb0afe 0x10c02680f700fe 0xf84314800b00ba)) (q (w 0x1a42005c21f08aa 0x74c0598bd30cfe 0x24429b87110fd6 0x3dc37d82a1056e) (w 0xe0403b83f1031e 0x1bb400984ad0956 0x2c1a786fc8083 0x15fc01d82ab0032))) (q (q (w 0x10405687630fd6 0x1bb410f80770022 0x44408784550dc6 0xf843fc8107021a) (w 0x178437986f90dfe 0xe042538483081e 0xd6400984ad0956 0x65c187400b807e)) (q (w 0x7dc04185b105da 0xd4408a80390116 0x2b1c37183f900ee 0x27a01dc6530442) (w 0xe0401d87f10906 0x4c24184ad0956 0x1be2005c00b007e 0x2c020c013094e)))) (q (q (q (w 0xadc0b087b68017 0x1b8c03b852b01ee 0x1fe43d8810d0222 0xe04241860d0ec6) (w 0x156400984ad0956 0x10e00582eb0dfe 0x120c02189070dd9 0x129c37c803f0026)) (q (w 0x277426140438026 0xa8c0d58041021a 0x2c12c80430442 0xfc00984830bc2) (w 0x43c02386ec8017 0xfc24186ff0ff2 0x1060058013095a 0x12ec230803b0dd9))) (q (q (w 0x120c02084cb021a 0x12b42558381007e 0x1be4005838d0026 0x3ca005c013094e) (w 0x1c0a01dc0130906 0x3f201fc03b15be 0x8f2020c6ff0212 0x15fc1f088370032)) (q (w 0x141c3098af88033 0x1bf426681730a36 0x10c402086f30032 0x1ee41f880ad0ec6) (w 0x1834255840f0bc2 0xfc01d810f0dda 0x1bfc1f084b9095a 0x6600984830016))))) (q (q (q (q (w 0x148c15080ad031d 0x6437d8125124e 0xf8456384b90dc6 0x43408786ff0dda) (w 0xe04241803f0076 0x2c00984ad0956 0x99c15d818e8033 0x43408786e30dda)) (q (w 0x304c37f87f9040a 0x6400584830c52 0x4c25684ab0702 0xe0432387028033) (w 0x6400984ad0956 0xafc043818c8077 0x22c01c808300da 0xd4408a8077007f))) (q (q (w 0x115437686e30446 0x12ec4ee83cd07c6 0xe0424185e1097e 0xd6400984ad0956) (w 0xee01d800b0032 0xd4403b847d007d 0x1b8c37683f90446 0xec0868ac7021e)) (q (w 0x2c1ac84830bc2 0x12b425583810032 0x4c25386f90026 0x277c3fc400b82da) (w 0x78465f87ea8027 0x197c16587a68033 0x9c29583ea8077 0x1c0a01fc7b30de6)))) (q (q (q (w 0x10615082cb0f32 0x1ac435d84d30681 0x1a2434585c1048a 0x7440ae809b0126) (w 0x89c2fe86df0ace 0x58448840439666 0x15945ba8b98808f 0x12624a895905c2)) (q (w 0x2142026c9030ecd 0x22d202ec22507e6 0x1ce5e585710666 0x1de453845f0f85) (w 0x1e60298155030d 0x1ee3818bb50df5 0x1c0c37180270075 0x15bc0ff8b548077))) (q (q (w 0x1aa418e87a880ff 0x1fb43678123137e 0x2f4c152838f1792 0x11742fa81a50452) (w 0x38c1c0408388ae 0x16cc2d585cb0b0a 0x21e22584e0810b 0xe02048c3ad0be1)) (q (w 0x2d1204bc3ef07ee 0x1534042409b8842 0xaac2f740859432 0x173c664863a813f) (w 0x212051c7cb04d6 0x2ccc45440858c06 0xc22052c2df03ba 0x11e3d8826b008e)))))) (q (q (q (q (q (w 0x2a615282ab0d21 0xe404581f706d9 0xc3c60b81cb039a 0x19941ff8119118e) (w 0x32c062866e8073 0x53c0ea81888117 0xad432780908167 0x277c49f83e88123)) (q (w 0x5e40d040b7890e 0x2cbc3a840bb8336 0x9e436240c58136 0x22da065c3350ace) (w 0x203a070c56d093a 0x162415b401b8036 0x195408b85510c7e 0x19c0a440e38bbe))) (q (q (w 0x19e29982390f62 0x21a079c2831971 0x31fc0f64087899a 0x179c3d8816908b2) (w 0x229c1558bfe81ef 0x3ee2fa8aef01ce 0x3f63c182f3112d 0x69a084c4270b19)) (q (w 0x84c3c14115814e 0x126406d8c708247 0x316062873c81b7 0x15820a4c2650ee9) (w 0x5560d084e10426 0x56612089c10489 0x1d520aec0e50de9 0xdc43ac41678de2)))) (q (q (q (w 0x1d6c3a1875f02d7 0x59e0b3875282e3 0x26c37b80e50a75 0x5743a341798dfe) (w 0x1bdc0bc806b0e8a 0x5c438287010136 0x1c04035809b0dee 0x5c6072870482bb)) (q (w 0x59c37e86ff0dea 0x574380806b0136 0x1d34035816a82bb 0x5743ad87430ebe) (w 0x37a0aec7010136 0xf844f283e1150e 0x37e0ae87010dfe 0x37a0b3c66b0145))) (q (q (w 0x1be437a86ed021e 0x2fdc29e810881bf 0x35c0488b0d0c36 0x1c0c15684611082) (w 0x1bf41f082270bb2 0x2d140ae870100d6 0x35e37986ff01be 0x31045c483c502cd)) (q (w 0x1c0a084cbdf0b9e 0xd9a0b3c3e115e6 0x11841758bf70906 0x59c086870304fe) (w 0x35c380815d0dfe 0x163c01440d781be 0x1bd406b86ec8053 0x1764035810881af))))) (q (q (q (q (w 0x9fc175864f066a 0xbc06b86f881bf 0x96c3c7402f82b6 0x123c37c40d78ace) (w 0x1bca084c09b0dd6 0x24437d80df1746 0x1bf407287050bb2 0x1bac08487a500d6)) (q (w 0x37e380809b0df2 0x9fc20d8ac70dc5 0x1ac37e88030de6 0x394382864f091e) (w 0xbc37a806b0dfa 0x37c04d86f90dd6 0x1bfc38084410e02 0x242017c701087e))) (q (q (w 0xa042f840918bb2 0x172c53b40df8bba 0x21450c41099432 0x160441282ee810b) (w 0xaf451c415d8182 0x198c06f86f282cf 0x26c37587050f9a 0x37e380802f06ee)) (q (w 0xc220b5cbbd1265 0x89411b89e71136 0x9c39886fb17be 0x1bcc33185dd04fe) (w 0x1bac3808531005e 0x1c0429888030136 0x37c0bcc09b0dd6 0x5fe3da844481bf)))) (q (q (q (w 0x37a0c4c7ab100d 0x5e4380802f02fe 0x1bd400386fa805f 0xbe01787a481bf) (w 0x16f426384770481 0x112c266804882f3 0x1be438286fb0bca 0xd642f584430dfa)) (q (w 0xa3c5f0417f805e 0xd1433e8183012a 0x24ac40d827d0062 0xb2c23f841f0626) (w 0x1bdc20787e10dda 0x4ac4b487790e06 0x1bfc37c870502fe 0x20741218017015a))) (q (q (w 0x1302018c02f044e 0x12204ac0f101d2 0x112c3bc86f70bca 0x1bf437d878b099a) (w 0x12601786f90e0a 0x277a009ca910025 0x3bc0768bf70722 0x78c05240138026)) (q (w 0x4c63b40a5844e 0x115c5b486b68027 0x28c429b869508ba 0x10a076c5f5054a) (w 0xa3458a85c30066 0x3b43bc81a70516 0x29c02480a50026 0x1bfc37c870507c2)))))))) (q (q (q (q (q (q (w 0x2d52018c02f0062 0x301a019c1e303ae 0x1c0c4ef847f0596 0x2bc4b485390dda) (w 0x89c40e82430262 0x4c1c240438a6a 0x89c122813101da 0x4e34886810022)) (q (w 0x69a024c0b711ad 0x440218013012a 0x1a4434086950b36 0x12436f83e117ba) (w 0x1a4434a86970cde 0xcc5ee86b30dbe 0x1c141f080110ace 0x4e01886ff0df2))) (q (q (w 0xc62b684910c59 0x1bb420d81bf0ccd 0x232452b87e10dc6 0x9c28188bd0dee) (w 0x1be437f85eb0f66 0x1bcc0b4802f0e0a 0x1b52009c6fd0026 0x2f42b38a5701ce)) (q (w 0x1be438283e10026 0x12543fc40138dfe 0x170c04585408067 0xb8407382950fba) (w 0x1bcc0088043892a 0x1b404781ae8023 0x294c0b781730c0a 0x924112805d023a)))) (q (q (q (w 0x232420785e50486 0x22ea024c24919f2 0x1d440d84cd01ba 0x3fc07c8313065a) (w 0x12405689ab031e 0x1341818565022a 0xb2c46486a30fa2 0x1b8c3768455037e)) (q (w 0x1f84073802717ee 0x434008849514ae 0x14ec37b85e50066 0x1fc1f083590e06) (w 0x1bfc00986f90e0a 0x20545f740118dfa 0xc424a80e717ee 0xf8400885f510ea))) (q (q (w 0x4c37c870500fe 0x17ec19e40118dfe 0x12543f0889317ee 0x442b3876700e6) (w 0xc637c86ff0e0a 0x1bec4ef80590d29 0xc41e583e911ae 0xce42b3849717ba)) (q (w 0xf8403f801109d2 0x4c37f86f90e0a 0x4601783590bd6 0x4e19a8abd0f11) (w 0x42a018c4570e2d 0xbc1ac80110016 0xce13287528023 0xa2024c65505e1))))) (q (q (q (q (w 0x86410784a9104e 0xa604b830d14f6 0x229c3e184f51231 0x7645e683b90376) (w 0x42026c57f066a 0xd6404c805989aa 0x318202ec6ff005e 0x120c3ca882b01a2)) (q (w 0x1bb44a080e3019e 0x1fac15682a50556 0x2c02486f70de6 0x1bf4017805d0e0a) (w 0x10aa036c01109f2 0x107c2418407019e 0xbec2ef8327026e 0x2b6203ac1ef08e2))) (q (q (w 0x16dc31e807f819e 0x1fa045c6550be6 0x1bb426b80e30b76 0x22c30b82ad047e) (w 0x250403a86fb0a6e 0x177c02486550de6 0x2b402c805d0e0a 0x1bfc00884f900da)) (q (w 0x13e400840498dfa 0x2f8c43a82c480bb 0x17446b85f50f1e 0x1bdc00587050ace) (w 0x1b602486ff005e 0x35c37987b30195 0x12437f8779066a 0x4a03ac06d005e)))) (q (q (q (w 0x195403fc941019e 0x1c1403680490022 0x12a4620408b80ea 0x30c3e580a30b9e) (w 0x443d986550026 0x1b4024802709d2 0x1d438286f30bc6 0x8fc0e140498116)) (q (w 0xf6c0d9406d855a 0x1c8c0be83831836 0xb5401b811903de 0x7943ca86910d2a) (w 0x5ec0ba80cf0686 0x108400885eb0de6 0x26438282050dc6 0x1bfc02486fd06b2))) (q (q (w 0xbc02c853b0e06 0x209c2b28b8a806f 0x9429a8b650b3a 0x77c37d84cd064e) (w 0x15fc617869103a6 0x30bc2ce4075813e 0x14d45c58bd30aca 0x13341938025160a)) (q (w 0x249c0ef80a8804b 0x1d405680250df6 0x11c426284830752 0x46410a81ef012e) (w 0x81437180110caa 0x1bf41ac80990e0a 0x9c12c86ff0092 0x14ec381802f006e)))))) (q (q (q (q (q (w 0x1b4556402580b2 0x16d42dd855f0ef6 0x255c27a8b1b0ad2 0x2e0c14c81530b7e) (w 0xd6400884b3044e 0x1bfc02e84e90092 0xde0128059066a 0x222c27a80930001)) (q (w 0x1342b3878f0c56 0x13619a83b5179a 0x195408c82150051 0x9c15082ad0dda) (w 0x600086168053 0x120c24c849f0832 0x15a4000406d866a 0x1dec5dc85b70812))) (q (q (w 0x53c476400180da 0x4c06380010ad6 0x1c142f180290caa 0xdc3798027009a) (w 0x1bec02c80810dc6 0x94274805d175a 0x12437f80110bd6 0x174c0504001805e)) (q (w 0x143c0cd81930156 0x5a422c82210f62 0x960b48b8c8023 0xa61558545175d) (w 0x164a01bc0831155 0x16cc1dd8ce3010a 0x126216854d0b56 0x11a026c42d05ed)))) (q (q (q (w 0xb8c48c4047982e 0xc8c39f40598ae6 0x277c4e386b680bb 0x43c036ca911292) (w 0xe0200cc0190d2a 0x11ec235814b0382 0x74c16f87bd04ba 0x1d4073801880eb)) (q (w 0x1bcc11384590e06 0x4008800b0e0a 0x2c382878b005e 0x1bdc00886f3005e) (w 0x1bdc03880010dfa 0x1fac0dc81e08033 0x4437980190107 0x6637b86fd0002))) (q (q (w 0x216126846b0f79 0x7cc266854d02ca 0x972045c5e508b2 0x39c11382e1063e) (w 0x1c0c27c86f900ea 0x1c14379822708b2 0x437e80110016 0x2c382878b005e)) (q (w 0x1bdc00886f3005e 0x1bdc03880010dfa 0x1bb4189841080eb 0x4ac40e82a9053e) (w 0x1c0c32f808b0df6 0x1bcc00587050c16 0x1d401780010022 0x6405686f70dfa))))) (q (q (q (q (w 0x14ec45787028023 0x1efc3c640198022 0x9c2ad8aa901ee 0x116437987b302d2) (w 0x1bf421080190442 0x6600883590002 0xf345b282910df1 0x25042d58af50b8a)) (q (w 0x15ec18d86530e52 0x1084110853b08b2 0x441ac80010dfa 0x4400c87048023) (w 0x402486fa8023 0x1da00cc01109d2 0x1f742b884ed095e 0xb844ac84950ffe))) (q (q (w 0x197c110801901ce 0x4437c80010e06 0x1bdc005870509f2 0x74c1d74019805e) (w 0xb2c48880e70dda 0x1ecc0138ce90612 0x197c37c80190de6 0x2c382870309f2)) (q (w 0x4110802f0dee 0x2c3c587048033 0x1bdc038802f0dee 0x10401f40758032) (w 0xb8c45b822d03d2 0x1bb40738863092a 0x44005870510c2 0x6403a8071005e)))) (q (w 0x16144ad40198dee 0x152408485ab1222 0x1bec216854d009a 0x197c110811d0256) (w 0x3f8002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16106725429),(1,16979533911),(2,31133049948873632766033936),(3,16175112393),(4,14362534021),(5,17114521721),(7,29319882571365127322697757),(8,56079992397864),(9,77380661150554418940813334),(10,11953954086055577944073),(12,387349703685406760),(13,3320765255824928448549),(14,127008962437172),(15,74357498236005668642414632),(16,8560320695475333308549),(18,70126220757639103253241896),(19,1564855),(20,572025878931218477),(21,140754468184116),(22,30528587021051370249035817),(23,983093),(24,4612194978517702336585),(25,123709420437590),(26,2576175535504770962805170025103432),(27,314474553042857108797015892009),(28,8892344054611514359953),(29,1085468126047338512),(31,9334381293209909526565),(33,38387564173814434376261636),(34,1031424931123085364),(35,77380587332093064590311464),(36,633902076238798224967381418024),(37,77077913371533558714646569),(39,55617339782623201728405591),(40,4132525566313430851613),(44,69827377815599),(45,508963389251969103),(46,963870384137904182),(47,70126220870269782511984775),(48,110510113611816),(49,79723788017704),(50,100612830724148),(51,77077544423125891940786216),(52,8560194574892410216488),(53,2040039),(54,14942434710188626018333),(55,4612140924325849178129),(56,1761376),(57,572013784035090505),(60,463910896545333255),(61,1085488467012452452),(62,1031425481684066356),(63,77380660758732454326886453),(64,9150616447001911697425),(65,30240126902292),(66,626470506366942364320440893614),(67,1062976521021718568),(68,4686035998007800266781),(70,968374534258720808),(72,140204444524584),(77,1761400),(78,463924641380343855),(79,562979093499682836),(84,1783494176009527342),(89,572013780679335944),(90,1031427681042202664),(92,66497856856305024539598900),(93,574473698252265859756737200168),(94,572019281995890735),(95,10000310324),(96,1148550411231813822),(98,136351656697976),(108,1031442524449833012),(109,4612100399626724196381),(111,16174055496),(112,572025879736803407),(114,4685981958111478079561),(115,8523620411),(117,8523251547150365376647),(118,2576175538829464572208891725987884),(121,123314603001753681254866966),(122,16711622708),(125,2576175535807150023188263989772341),(126,631415918003112234862741979281),(130,88859848194340627136561192),(131,37783101264017566827208737),(145,140200551784488),(151,2535581005434108679326955175477277),(153,95118829191208),(154,1031445275376590981),(156,90718635196456),(157,125905154768936),(158,125905155432488),(159,68725987008541),(161,125905155432500),(162,101166076895284),(163,1026915284114505769),(164,136354542354552),(170,41875550220003123967808211619362701352),(172,1955580077085764591622),(173,1843320),(174,633902378027490735708811419831),(176,100617059360808),(177,96218475716648),(179,77380587629366378151846072),(181,2089338282685433766908243275472914),(182,1761352),(184,9371454952833704190025),(186,562980193548214313),(187,633902378211998711589989965864),(188,8560320682274683584565),(189,1116994424627699753),(192,37783101264014816370401321),(196,633902377325933420680353079318),(199,7564011834922329342097),(200,109960826789897),(202,631422266376370299248861118516),(204,6789194543930004275240),(205,8560118009300832780328),(206,9408668240540165390376),(207,70125113984550668424323112),(208,8560118009300698333224),(211,4575067281746162974748),(219,4686035973815725793318),(231,14362312825),(236,572025879065714767),(237,309518863434048459936100737077),(239,4612194980714175127593),(244,314474553005990655443782287404),(245,314474553042879636692636508204),(247,9445881510652964077758),(249,1085494519158989007),(258,4612231016109605986321),(259,508960090381541455),(262,224308895670348),(264,8892344056810604716192),(272,16174686248),(278,37782510860102123085201440),(279,68727664771117),(280,12282388532),(281,12550823988),(293,633902378285785688437067071670),(296,846777896961998900),(297,828760198978109492),(298,846774597487591476),(299,846777896022474804),(307,10537312308),(309,855785096552431766),(312,38388006873148707509223452),(313,9076653869361651695668),(315,140204444549172),(317,136901614297140),(321,53332421566486),(323,563009333559205917),(328,88517196308560),(329,314474552969038610054706028588),(331,563017027187785773),(332,391853303446970375),(344,2250764014361342476316),(346,16711622696),(348,436900847076114449),(349,12684861492),(353,37782510923150869070675997),(356,828752501322965044),(358,66496380887076300628025417),(360,139100570230836),(361,224851335888900),(364,563012082338471968),(372,633902378359595159087924838572),(378,309513120224685469469543284740),(380,63474066329025932306391076),(381,9445881510652964102334),(382,37783101264014816705888285),(383,2190750330704319398414422465003566),(384,486444288650321940),(395,314474553005990649944881946668),(397,9408924972111030304968),(402,9445881507351677247540),(417,47832715681845),(419,70126220870269782511911047),(427,4686035973815725793288),(430,140200014692404),(434,51682885427238),(436,77077544414123640489361580),(439,56630687965263),(443,136905372803112),(444,224306412503116),(446,846777896961876020),(447,4501446956782230888501),(451,51132458672198),(452,563017030140936269),(454,12415565864),(461,564567156582745544206926979124),(463,572025878931587117),(464,8707894648065009942676),(465,2271877492634384599543997157392400),(467,69827377635407),(468,982955222269371850474635305001),(473,1153060609606778932),(476,572025877320769606),(479,8892235968219316289576),(481,727939574434689301094127222825),(483,66526963753033),(484,563017029201076269),(487,53331616145440),(495,563003284902903825),(498,828760199582089268),(506,9445840983751056064552),(514,4612194981816908029997),(520,1153060605982384276),(521,132506789158952),(523,1107989424463314984),(526,1153060603834040360),(529,69827377741871),(534,132506789388328),(549,128108608659496),(550,1044961019980455988),(551,128108474212392),(552,1031445274436993171),(562,2576175538829280073252304631316526),(564,77077913376036608451936413),(567,128108608430120),(572,119688342051743856322674717),(578,1022420481855488052),(589,8855486620552901754921),(593,68725987041312),(600,1040442018398281765),(602,85768417280087),(603,508963389520404559),(606,103366375276596),(620,454917440850173957),(621,8560320698773867495464),(622,70126147164355527891656745),(626,7932955736791659372584),(629,6936804524215376068660),(631,495452590436966473),(632,124807724302429),(635,4612240023311276949550),(636,1843324),(637,130300651741244),(638,1112492474402897972),(639,55616048501530842670792756),(640,309518863470797812551794163720),(645,12415582260),(650,572024229798363183),(652,72846340749789057327202344),(655,38387195238940657974698025),(656,4612140935872063709220),(657,4612140933120600080404),(658,702640714291093596),(659,127008962027560),(660,9445818437715373588520),(662,9445746380121402744872),(663,9445588753034395418664),(664,2039910),(679,8892393618949245894696),(681,51682885427219),(682,1080994216388567092),(686,53332152868902),(689,103366442246196),(698,2555860939762476901350322098241609),(699,140200014569524),(700,11953940563712092479558),(702,10000318516),(703,68723436593172),(712,1139528916379344948),(715,314474552710833739215743172652),(721,633898146455017629239802724478),(722,1139543209225363508),(723,69827176570927),(724,20937876514619975096159613612529664041),(726,563005485335617581),(738,9445881516150925041704),(739,77380144857960215316136109),(773,572025875844210733),(774,14832746653),(782,463922444504588329),(793,562979093835259945),(794,70126220505419381507285014),(799,1153061708313116862),(800,463909248687333417),(804,15053106167432971141196),(820,213856219611140),(822,213858904293420),(823,218254266122244),(824,3800421132487614603286),(825,222652312633348),(826,69825498521617),(828,56630687752199),(838,216057927548972),(839,213861052039244),(840,217707194990636),(841,216060075294796),(842,222105241501740),(843,224854020571180),(846,77380661150554418940813350),(847,1139543212379906212),(851,3252549),(859,222657145061452),(860,217709342736460),(862,486444289657053225),(863,454900949786730537),(865,69827377619015),(868,423386199030833174),(869,571983915489803971482922762327),(872,33853944789819433645621292),(874,34156213048129349400985616),(879,69826370822199),(883,68726725288027),(899,20771479574223626224264158461368246276),(901,508966138030661649),(904,563012082606710829),(905,572025879736918045),(908,67625804152854),(911,88859811120687052333850660),(912,62128917241873),(915,76171182117838041390915780),(918,4612140932571314167849),(920,136905372770487),(921,55617339782617703767531593),(928,563012082002665501),(942,9445818436615929045137),(946,279807093639166693904405291014),(951,572025878663061566),(953,77077913371533560258347208),(956,8322490455),(957,463922444504809545),(961,17114325164),(964,463922444504735766),(965,69827377766455),(970,47832917008437),(973,74357719596936201484238889),(974,33854018585810625662386222),(977,2039880),(978,983112),(979,9445818437715709108369),(980,4686022487208381456452),(982,572025878663061551),(984,12416639016),(985,12415582248),(990,139104395952302),(992,9445872508951536042172),(993,3320765255823988736044),(997,9408695262688423854230),(999,463926290647785513),(1001,1031445274437066899),(1005,77380587498685011130130452),(1006,69825498669118),(1008,572019281593180189),(1013,32989040254996),(1015,1044961022799585444),(1019,572010484829143110),(1020,508960090515644448),(1022,53332153090118),(1027,391851654649405462),(1029,454892702644117542),(1030,1787970838340345860),(1031,3320765255824928448516),(1032,76171182117838041390874820),(1036,563012082606932016),(1038,32989040255012),(1041,1085491217603944605),(1047,633901471333153050184327233708),(1048,68727664648261),(1051,563012081197359145),(1057,9408947493954839863391),(1066,1044961022799282309),(1070,572010485164728400),(1072,572025878662783005),(1073,69827377766462),(1080,12685000756),(1081,563017031214735452),(1082,563017031214342189),(1083,51682885550135),(1086,2039904),(1089,3320765255824928448533),(1096,563009333827960868),(1103,9445746376822331130013),(1104,314474552489441285133971152949),(1109,68725651234869),(1111,69827377684535),(1113,12416639028),(1115,69827377872990),(1122,3800452665382795665449),(1124,118209782145156),(1125,1148519072331612326),(1126,16980090932),(1129,69827377684542),(1130,9076843046387410083975),(1131,572025879736934494),(1134,12282208308),(1136,69827377856604),(1139,8523224525002509566087),(1141,463918595878494230),(1142,495452589698654246),(1148,74355727132368819156926515),(1149,508966136420106257),(1152,463926292795432998),(1156,140203907670193),(1160,16980091054),(1168,122601385541654),(1171,4612194980714644938793),(1173,508960089106317320),(1184,140200551047221),(1196,69826371133495),(1197,139103053660364),(1202,8523595835),(1203,563012082741321796),(1206,15053106181727964635217),(1209,68725651234845),(1211,508963389318750249),(1212,69827176046639),(1214,37480832969667857997201452),(1216,4132331908230449299472),(1217,486444287844851717),(1224,59380540940324),(1229,571987392802971689),(1231,55531578957860),(1237,120960709066900),(1239,68726255132717),(1244,33854018585804027250196524),(1249,8892375605650314944687),(1256,1148550411634450633),(1257,454896551404675113),(1260,69825498677277),(1265,906210194089666827543604756526),(1269,486444291670548557),(1270,68726725247067),(1301,455617247499303311754627047497),(1310,8117513239073593114758),(1314,17114833053),(1318,130299040931876),(1324,53332488675357),(1327,9445881521099398504670),(1330,463926291520200745),(1332,140754468831389),(1336,1062977070777835684),(1358,1076482913400971337),(1362,30829748465705265861550086),(1363,423386197419933718),(1367,9408924955616275120230),(1376,423386197889835030),(1378,563017029805056045),(1379,53332622778385),(1381,563000534513369133),(1387,563012082607030308),(1389,1040432681274720431),(1398,4686036006804967399511),(1399,572025879535558743),(1415,3800484190580187258921),(1422,572025878662610973),(1423,563003284634443793),(1427,3984951635166512840726),(1430,1144031959606591520),(1431,8523538487),(1432,563012082606833700),(1438,53332622811168),(1441,2039894),(1451,1130507972356915350),(1456,1843272),(1465,9076870067985173766183),(1479,4827785482278566801817606686490711),(1484,572008833883758630),(1487,4685936917166730846270),(1494,4612194981816908029993),(1495,69827377856572),(1496,30829600855720029130375172),(1501,16949563708181030193928527322701692967),(1503,119989614280447733327347718),(1506,1062975421309026341),(1508,68723436593188),(1510,572013783632502857),(1513,68726724976693),(1518,62129789599789),(1519,4989943235330579381096770515427401),(1522,2535603291982257528956823393386540),(1526,53332622835741),(1531,508960090515800137),(1536,127008962584740),(1540,68726724984891),(1541,1819484489450373164),(1545,8456732724),(1548,9076626847213796294806),(1564,238715522013962260),(1566,9445881521099398504638),(1568,1153061709118423223),(1572,1085497268072390852),(1576,69827377356839),(1578,27203708975712865108738092),(1579,141304357847136),(1583,563000534983155748),(1595,1819487788119474205),(1597,81372182396980),(1607,105011884302423),(1620,508963389318815791),(1647,9408884439714383716527),(1652,9445872477612366635041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6f402489910df5 0x442748001103a 0x6401786f70016 0x6640568a3c8083) (w 0x23e40318455048e 0x125408d81610976 0x3415082cb1222 0x1394674830901a6)) (q (w 0x9c2f480470a52 0xfc02086f30f66 0x13e432f86f9081e 0x1bdc00587050e06) (w 0x88400c81b1005e 0x8e460c403f8002 0x16b2020c5e901a6 0x13ec27340478992))) (q (q (w 0x10b409e81a10046 0x10400680470df6 0x1bcc3d9802709ca 0x88401f82ab0c16) (w 0x2c38280110002 0x640d8802f0dee 0x76418b82928033 0x8e5e683350772)) (q (w 0x1a1401184a10209 0x7641dc8bcd0d26 0x4400c8779066a 0x1fc00c4023805e) (w 0xfe00086530022 0x52c31d856511d9 0x30c3e5826b0b9e 0x1ecc01385e30026)))) (q (q (q (w 0x1c14329803f0de6 0x4400c80010046 0x1be41e6854e8047 0x14d435287330af2) (w 0x1a3c37987b30df6 0xa41dc8bcd175e 0xcd400081d90c16 0x443bc80230556)) (q (w 0x1dea01fc019005e 0x16dc17a84ef0762 0xa5c09483870b6a 0x20c40e80c91596) (w 0xaac19a82270cf2 0x1bcc3d9819c8083 0x1e0c00980c30082 0x6c401f87050ca6))) (q (q (w 0x443bc80010046 0x1fda008c019005e 0x1bea00cc5f50792 0x20744e9811d0d3e) (w 0x212011c0110002 0x1334284854d1386 0x2764376403f83e6 0x26ac208804188aa)) (q (w 0x1afc1248313015a 0x1bcc01f86fb024a 0x197c00587050046 0x8e01780110002) (w 0x31243e0832712b5 0x69a01fc1f30a9a 0x16544cd805101ce 0x13e437c80110002))))) (q (q (q (q (w 0x13622a89d88093 0x3a40e9806d18ed 0x13432f87db0f7a 0xfc37d800b0e0a) (w 0xbc00880230542 0xea028c0010cbe 0x1bcc02886ed0cea 0xa8401f86fb0092)) (q (w 0x13e432f86f90046 0xbc00587050002 0x1ea44dc403f8e06 0x137417188b70626) (w 0x4d40738863092a 0x7cc26685090c1a 0x1bb42fa80010b2a 0x4437e803f10c2))) (q (q (w 0x126017800b0e0a 0x17d44bc8c511015 0xf0c563898080a3 0x1443468685092a) (w 0x1bec0928bc90f16 0x1c1400085950092 0x1bf401f80110016 0x276201fc071005e)) (q (w 0x1ef40e980e7001e 0x197c53486ed009a 0xfc03980010a9a 0xbc37b800b0e0a) (w 0x14541158158801f 0x1b342fd86ed0cd2 0x14d42a5897d14d2 0x1e44c883150632)))) (q (q (q (w 0x1bec0928a650992 0x197c37c8073001e 0x1c14000859509f2 0xfc01780110016) (w 0x202a007c7030dee 0x1b442dd840d02d6 0x1adc0f488e10892 0x22dc1c481031302)) (q (w 0x12541168ac70d2a 0x1cc01b805910c6 0xfc00880010b2a 0x2c382800f0bea) (w 0x1bdc038802f0dee 0x1d7401d817a801f 0x62c37680570322 0x8c15081b50552))) (q (q (w 0x17ac21b86f90cbe 0xbc37b800106b2 0x1c0c008800f023e 0x125408784788047) (w 0x30e405880af0cde 0x1c14007811f00f2 0x1bdc01780110016 0x29a4526807a8077)) (q (w 0x1be401d86ed08fe 0x47c00084f90cbe 0x1bf43818011001e 0x15c445b40238046) (w 0x1a2410682f502be 0x185c33982d30a8e 0x14c02a822b158a 0x18cc0db85f50556)))))) (q (q (q (q (q (w 0x8c04f835702ea 0x2c382800f0346 0x3e01780110dee 0xb8c16d83a90d21) (w 0x1de446984a1115e 0x8e0178011001e 0xee01783c7001d 0xe040b785c706d1)) (q (w 0x1be412580c1171e 0x17342e786070076 0x18fc31d84830b96 0x15ec32989411212) (w 0x3c00085eb0bbe 0x1545d8403b805e 0x5d40db822b00a6 0x8c14b81a306ae))) (q (q (w 0x1de401d87050bea 0x1bf40178011001e 0xbec0ae804a8047 0x19443b9850907da) (w 0x1eb401b86948077 0x15c05987c2806f 0xfe1dc83a303b6 0xfc0928bc90b2d)) (q (w 0x7641dc86b7006e 0x18ea01bc335179a 0x178c5ab8c41153a 0x1a740a581530de6) (w 0x194c4a080130186 0x8c008800f0002 0x6402b83a28027 0xee401b804706ae)))) (q (q (q (w 0x6619a8bcd03b2 0x8c00c80130e09 0x1654008800f0ef2 0x1d32000c02f0002) (w 0x27ac2cd400f8066 0x1f4c00640118a72 0xc00740138a4e 0x662278a70801f)) (q (w 0x62011c45d0c91 0xdbc25f4019823a 0x77c07640338916 0xde2fa8875124e) (w 0x115408e85350741 0xfe4558bc917a6 0x21d2023c38b1019 0xb2024c6330b72))) (q (q (w 0xb6092872d133e 0x12e37b800102d9 0x1360008b610df1 0x9437980cf0c69) (w 0x1bd4209804d091a 0x168a029c04b0002 0x25044e88c3d0c0e 0x14c38286530442)) (q (w 0x437a84130096 0x44425180fa80a7 0xe24376819f0dc6 0x1de42fa8861004e) (w 0x437a841301be 0x123401780530dfa 0x228202bc04d0096 0x76426486f306fe))))) (q (q (q (q (w 0x1de406f80570bea 0x14c37e8001091a 0x15e017804b009a 0x1bb42d98535050d) (w 0x5dc1488469079a 0x194c11087b1061e 0x14c20985e3004e 0x437a8007009a)) (q (w 0xbc02b87050ef2 0xcc3e140598096 0x4341a184a307be 0x11a43d3830d0dc6) (w 0x1bb432982211282 0x16437982c3013a 0x1c3bc84c90b5a 0x13402b870501be))) (q (q (w 0x1bd420980530dfa 0xce017804b0002 0x1bb40098061068d 0x1c9c29a839d050e) (w 0x133419084df1022 0x11bc307804d0066 0x1c12009c0010dea 0x1bd4237802500ce)) (q (w 0x134009804b0002 0xd945dd8794804b 0x943798227091e 0x1bec29b871117a6) (w 0x13401986ff0026 0x210a009c4e90096 0x4441884b90aca 0x4b4407845d07ba)))) (q (q (q (w 0x14dc4b384d70dce 0x178c01380010992 0x317c29a80188023 0x661568461050e) (w 0x1bb40cf87210dc5 0x4437d844f0032 0x16c00086f5004e 0x4c37e8aed0e0a)) (q (w 0x12c01986ff009a 0x11741ee81068023 0x2f4c37387c305b2 0x132420285371952) (w 0x1c1a00cc6ff00b6 0x5c65487ef09e2 0x20740bc80ad023a 0xc8422782270fd6))) (q (q (w 0x6437d80010dea 0x1bf402680110de6 0xcc37f804b0026 0x13b42db8be4802f) (w 0x21dc141842b02ae 0xa94067848f06ca 0x4437980170556 0x1bfc00986fd00b6)) (q (w 0x1de4025804d0066 0x822008c02f0096 0x26e438f83a70572 0x1a34342866d0d32) (w 0x4945e4802900a2 0x440268495116e 0x4c2dd85208027 0xaac09281eb006a))))))) (q (q (q (q (q (q (w 0x12341c48001005a 0x1de42fa804d0022 0x2cb2009c02f0096 0x540f485010222) (w 0x2bbc05486a70026 0x2f2421086290f5a 0x13401682ab024a 0x12c3bc80010022)) (q (w 0x220c35e4013805e 0x12fc309852307aa 0x4441ef84a30976 0x194c3d386e3091e) (w 0x96401380130e0a 0x1bb415081250dfe 0x44026802d055a 0xbc02587790002))) (q (q (w 0x194c48483088027 0x1bf445787051282 0x4c379817b0f9e 0x42f5802d0542) (w 0x4402587790dfe 0x437f80df005e 0x1e6c2cc885c8027 0x1bec34b85650046)) (q (w 0xdc07087ad15de 0x12c45e48049009a 0x4400980010dea 0x56017804b0ef2) (w 0x2a41808983008d 0x14dc59881df15ae 0x12c3bc8001124e 0x5e008802f0026)))) (q (q (q (w 0xdd4203832f0ff9 0x5041ce802106d2 0x204426f84dd0e4e 0x13341908c0119be) (w 0x1c1400b86fb0a1a 0x1bd42f384b1002a 0x183c02685950002 0x12c3bc80110026)) (q (w 0x2b401f4015805e 0x12c19087790afe 0x5e00086f5005e 0x3cc20481010891) (w 0x123c25d86970f86 0x1f0c01189ec8033 0x166c0ff83dd0d2e 0x13402d80490b3a))) (q (q (w 0x4c5d686fb002e 0x44017804b0ef2 0x18544b684b88043 0x842b586970046) (w 0x1bec00b805b0092 0x4c00a86fd175a 0x123c008802f0ef2 0x62010c04d0096)) (q (w 0x14f434b84f70046 0x131c5e281848033 0x640ff8977029e 0xc8400b80210a6a) (w 0x1bf45d6805b0df6 0x13400086f5002a 0x12c3bc80130092 0x1bca000c02f0022))))) (q (q (q (q (w 0x443bc80010302 0xbc009804b009a 0x15145e687c28003 0xb343ce401183b2) (w 0x1b2009c45508ae 0xb2400640158226 0x17a420b80b4802f 0x63c07e81ee8033)) (q (w 0x197c20e402188ea 0x1b52011c0010276 0x1b7c5ee8695002a 0x561f08567017a) (w 0x5437e844b003d 0x121427e857d0dda 0xe3437c825705a2 0x8c37f84f9119a))) (q (q (w 0x1bd400587050276 0x1c0c00186f70872 0x6437940158002 0x1c0c00186f7002a) (w 0x2fc06c40158002 0xac02087c08033 0x2c382865f119a 0x154021401f8002)) (q (w 0x2fb2011c3131256 0x8c2c886ed092a 0x1c1400f86ff07c2 0x31ea00fc0010016) (w 0x1c0c00f86f30032 0x56000801502da 0x73c00a84f90df1 0x10ec00cc701002b)))) (q (q (q (w 0x147407a8166803f 0x1e92011c0010cae 0x8c37f802581ca 0x1bdc03586fd002a) (w 0x1c0c00c843f0df2 0x560008c13003e 0x22200cc46113b1 0x2354275401f8002)) (q (w 0xe642aa815509fa 0x1334225808709b6 0xa616a86408047 0x10dc00a878b0df1) (w 0x99c009402d8dee 0x2bbc1c486ed04e2 0x12343b780890f5a 0xb2009c0010bea))) (q (q (w 0x5a016c015115e 0x66c0d0803d0afa 0x10b400bc221089a 0x8a017c0010276) (w 0xbc09d80150c1e 0x123c46240238002 0x11741988c548067 0x2fdc2178ac1029a)) (q (w 0xc4067848f154e 0x16a2018c3e1106e 0x98a01ac5a103fe 0x215201bc80716e6) (w 0x149201ec0010286 0x51403486ed08c2 0x37c22786ff071a 0x4ec00a84d10dea)))))) (q (q (q (q (q (w 0x2c7c002403f8002 0x1bfc37e86ed07c2 0xe340178023028a 0x1bdc00a86f9007e) (w 0x1c0401687050016 0x622002c0010276 0x1bf406783351242 0x2d841c680230caa)) (q (w 0x1c1400586f7000a 0x160008701005a 0x2c37b81530ab9 0x5443b240238e0a) (w 0x123c2ae8283085e 0x1144006402f819e 0x1c2c371805f0afa 0x137c4088535073a))) (q (q (w 0x1334286803d0e4e 0xc8437f80230dfa 0x183c26886f501be 0x1c0401686f9000a) (w 0x1bf2011c001002a 0x2c37b80330636 0x1bfa019c3590e0a 0x1be401180330062)) (q (w 0x1c1400586f7002a 0x8e0028701005a 0x54c19a80290d39 0x1bdc01d86510dfa) (w 0x33c338402986b2 0xce00586f70063 0x46413382bb0041 0x860008655064a)))) (q (q (q (w 0x20c424f849918a9 0xd7c38c842f05ba 0xd201dc0cf100e 0xd629e846312e6) (w 0x98c12f814d1815 0xb5c16e8696807b 0xf61bc86b7007a 0xfe204845b01b5)) (q (w 0xec19880350079 0x278a01ac0cf106e 0x1b4c0d182030a7e 0xf641e88693007a) (w 0xd6067803f006a 0xcc37e80210dda 0xa437f80810dc6 0x1bdc002802316c2))) (q (q (w 0x5438087050016 0x118425a4005805a 0x1bb400586f70043 0x41c681448047) (w 0xb623188e08053 0x195419240338a7a 0x4285403b8002 0x9c4648272807b)) (q (w 0x8c42f4803d00fa 0x1400086f70de6 0x10e00286f28083 0x1bb2023c00111b9) (w 0x54010c0470042 0x5602080430df2 0x13cc2dd84a10ef5 0xd7402287050296))))) (q (q (q (q (w 0x400e86fd066a 0x232c2508704808b 0x16ec279814b0a16 0x114061878911d6) (w 0x545b086fd066a 0x14021801d0462 0x5a002c0010082 0x409d842d071a)) (q (w 0x169c16d8464802b 0xcc2fa88d3007e 0x765a18004802f 0x5428f82770e09) (w 0x74003851d0dea 0x1e00080050a62 0x110437a809102e1 0x1200ac0050a62))) (q (q (w 0x5401880338f46 0x7429880070dfe 0x21f40024007800a 0x1cc4003c6f3000e) (w 0x52c34e4015800a 0x9c382826d0c9e 0x177429886ff01ca 0xcc002827b0462)) (q (w 0x1c00a801d0002 0x94a002c00510fa 0x412840078002 0x7600080f4802b) (w 0x952018c0011165 0x412b40338002 0x10e00082668083 0x8ca022c0010461)))) (q (q (q (w 0x446640498002 0x136000838c8097 0xd72028c00110e1 0x41f240538002) (w 0x15e00084bc80ab 0xdf202cc0010735 0x41d9405b8002 0xae000802a80bf)) (q (w 0x13fa031c00104ed 0x460940678002 0x1b60008c7a80d3 0x158a038c0010561) (w 0x42bb40738002 0x1de000857c80eb 0x1692032c00100c9 0x416840798002))) (q (q (w 0x1f6000827a80f7 0x4ba03fc0010575 0x409c40818002 0x21600081328107) (w 0x652043c0010a5d 0x428c40898002 0x23e00083f48117 0x105a046c0010119)) (q (w 0x405c40918002 0x5603f80148003 0x45c29681230621 0x32049c65500fe) (w 0x1c0a02dc07300b6 0x1ec37980958f16 0xefa04bc04d008e 0x115402f4099809a)))))))) (q (q (q (q (q (q (w 0x197c31889d90be6 0x10e437a87f90dfe 0x1bb424a82e1021e 0x10202fc6f3012e) (w 0x1dc006c00d0106 0x23402f404180e6 0x134381804b0082 0x1840b1809880bf)) (q (w 0x1bb400c805e8107 0x21405d4019812e 0x36039800c80bf 0x1be200ac0430029) (w 0x10e402c40198032 0x1ec015847f060a 0x254002807f081e 0xf3c3ce402b8dda))) (q (q (w 0x10e437a8b3d0fc2 0x1f745cc8153029a 0x125408782e112b2 0x2c74036402b8056) (w 0x1bb408780d500ee 0x17a4013804704de 0xac379803d008a 0x6637b86f90032)) (q (w 0x2140248083035d 0xa403f8015001a 0x2e7a006c04d0086 0x1540a3402b85aa) (w 0x1b63bc870080ab 0x6202ec05d0e79 0x28ac009406d80da 0x62009c6f300ca)))) (q (q (q (w 0xf40094073965e 0x4e00c806d00e6 0x12c03c802b0611 0x198c298801d091a) (w 0x20bc0d4805e8057 0x1594587822106ee 0x964015870315de 0x1bec298801d00d6)) (q (w 0x2f7a015c0050cc6 0x1bcc02285dd004e 0x14c437f86fb0056 0x6400287a3003a) (w 0x110424d40138026 0x239c0b986ca803b 0x9e0188045091a 0x16c013804f0ed5))) (q (q (w 0xc4381804b0006 0x1084039805d008a 0x14c2013c0130032 0x4c01385eb004a) (w 0x22bc37940138032 0x7c3768047004b 0x4e37c80130032 0x1ae4090899f045d)) (q (w 0x1437d40198d22 0x1bdc21b8012803f 0x1fc108889e804f 0x8840268665022e) (w 0x12e01888228057 0x2ebc37e806f0021 0xe415085e70dc6 0x1bcc1848b61011e))))) (q (q (q (q (w 0x22bc4b2842305aa 0x88437684a111a6 0x7c3bc86650056 0x1c0402680270026) (w 0x3e00787028023 0x4a015c4210966 0xac00940398292 0x150c016402b804e)) (q (w 0xac0128026805b 0x13241cf8596804b 0x49c26c8186809f 0xe7c34a8673154a) (w 0x10bc2dd840b019a 0x13c3ce86c30852 0x108c4b288b7007e 0x9c01682590942))) (q (q (w 0x9402586ed003e 0x4601580110026 0x401981c7028d 0x6002804301fe) (w 0x1a008c0110e01 0x42003c00500aa 0x4637f8013087e 0x42ea843d00b1)) (q (w 0x38400b4001822e 0x4425980470e1e 0x9401580270026 0x11c3764017800a) (w 0x5c0128713005b 0x31400bc02b0022 0x4e21f8012804b 0x11d40004025804a)))) (q (q (q (w 0xe2000c00500fe 0x244020402b802e 0x9c25088d68067 0x3aa008c0110056) (w 0x2b6c028805b191e 0xac01280450062 0x5c008876b004e 0x2c38240118026)) (q (w 0x1c12009c0110dee 0x6c4c840178022 0x6e29b8967096e 0x21c030808b0f05) (w 0x1bd420980890082 0x961108653009a 0x5a006c00d0885 0x2c9a012c6ff004a))) (q (q (w 0xa4067811d091e 0x1bec37985370046 0x8e00280030e06 0x175408e82f900cd) (w 0x13400a80290086 0x5c0118012804f 0x110a011c701004a 0xd6425980170016)) (q (w 0x173c04282e88057 0x13400a807f0052 0x8c01587008053 0x15d424f87888047) (w 0x24c006875a8057 0xaa006c04d002e 0x1bf4067803f00de 0x1bec37986ed0dc6)))))) (q (q (q (q (q (w 0xec2e280050022 0x13400586f70df2 0x3437f801718ae 0x1bdc00180250e06) (w 0x1c0401180170016 0x963a08080801b 0x24c38180270ead 0x140268017148a)) (q (w 0x2d8401186f8804f 0xe61538c088057 0xe43e1849f0d91 0x804012845b019e) (w 0x1b8c47d806f135e 0x1bcc37c86ed0076 0x134009801f0a6e 0x2c0158027001e))) (q (q (w 0x1c040068023002e 0x178c03a8032801b 0x3600b800d0f62 0xad400a80490051) (w 0x3e006864f0bb2 0x3421d8a590ded 0x1a400786ed08c2 0x10fc37c80170022)) (q (w 0xcbc557400d801a 0x1574217861d0296 0x3400980cf091e 0x5c37f87010dea) (w 0x1943d186f30df2 0x2efc00c400f96c2 0xb5c19885b70b76 0x2b04217842b0aa6)))) (q (q (q (w 0x33c247814d0506 0x1c0c00682990aba 0x1be437b80158006 0x1437d86f30016) (w 0x54c4808b428033 0x1bec00c87010a62 0x3400b800f0de6 0x843814019800a)) (q (w 0x2c37c86f70006 0x2f7a00fc019002e 0x1f42988b4305d6 0x3c37d801f0e02) (w 0x5c00c85e3008a 0x1dc0034019800a 0x1e02980750012 0x18fc2e582d5006d))) (q (q (w 0x262bd85df14be 0x4e37b80130135 0x33c56084830011 0x2c3c37e824b05aa) (w 0x56c00686510bd6 0x5c37d86f30026 0xc40034009800a 0x11421f87010016)) (q (w 0x6400780170012 0xba003c6ff001a 0x14dc37c86e70036 0x2c37b80030e06) (w 0x1bcc37d8007002e 0x26002800d0e02 0x80c0ff85f900e1 0x117440c88730c36))))) (q (q (q (q (w 0x1c0c29b800907ba 0x1bec00386f90006 0x1c0400b800b0dee 0x1c0c09f8005001a) (w 0x5c00586f70006 0x15a004c6f90e02 0x224430d811d0542 0x14dc004802d08c2)) (q (w 0x1c37c80030e06 0x5c00586f70df6 0x1bea004c0050e02 0x2c37b86f9002a) (w 0x1400480170e02 0x81c2da82fe801f 0x118401c82fd10e6 0x7fc00786f3005a))) (q (q (w 0x1b9c00483e11032 0xc38185370df2 0x1c0400b800b0dee 0x1400686fb000e) (w 0x1bb2007cb610013 0x2c3c01a800d0002 0x240018703001e 0x1c00b800b0dee)) (q (w 0x4400686fb0e02 0xec3714001800a 0x10f437a8205007a 0xc38180090002) (w 0x5c380800b0dee 0x18a000c00d000e 0x1ac0038595003a 0x5c00680050002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h52 h58 h59 h64 h76 h79 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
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
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1192,Z2058,(R u121 Z3132 121)⟩,⟨Z336,Z1429,Z2379,Z3491⟩,⟨(R u15 Z725 15),(R u96 Z1647 96),Z2643,(R (R Z3937 u12 12) u76 76)⟩,⟨Z995,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2840,Z995⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1226 96),Z2170,(R Z3206 u122 122)⟩,⟨(R u65 Z441 65),Z1500,(R u15 Z2401 15),Z3602⟩,⟨Z896,(R u106 Z1752 106),Z2686,Z4027⟩,⟨Z1041,Z1957,(R (R (R Z2885 u52 52) u64 64) u184 184),Z1041⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 (R u106 Z2263 106) 108),Z3262⟩,⟨(R Z506 u76 76),(R u96 Z1537 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨Z928,(R Z1791 u33 33),Z2769,Z4064⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1104 85)⟩⟩,⟨⟨Z177,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2345,(R u96 Z3306 96)⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1572 15),(R Z2589 u122 122),Z3868⟩,⟨Z967,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2803 u117 117),Z4141⟩,⟨(R u21 Z1143 21),Z2028,(R u121 Z3037 121),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1206 u32 32),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨Z402,(R Z1444 u76 76),(R u15 Z2386 15),Z3505⟩,⟨(R u15 Z734 15),(R u96 Z1654 96),Z2674,Z3944⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2850,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u65 Z449 65),Z1517,Z2416,Z3639⟩,⟨Z900,(R u106 Z1756 106),Z2691,Z4038⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),Z2906,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3293⟩,⟨Z528,(R u96 Z1541 96),(R u57 Z2490 57),Z3773⟩,⟨(R Z934 u81 81),Z1808,(R Z2776 u53 53),Z4111⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R u121 Z2938 121),(R u85 Z1109 85)⟩⟩,⟨⟨Z186,Z1384,Z2358,Z3317⟩,⟨Z683,(R u96 Z1584 96),Z2594,Z3901⟩,⟨Z971,Z1848,Z2812,Z4150⟩,⟨(R u85 Z1157 85),Z2035,(R u121 Z3041 121),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1217 96),(R u121 (R u106 Z2096 106) 121),Z3167⟩,⟨Z406,(R u85 Z1475 85),Z2390,Z3521⟩,⟨(R u15 Z786 15),(R u96 Z1658 96),Z2678,Z3954⟩,⟨Z1026,(R Z1931 u166 166),(R Z2856 u117 117),Z1026⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1265 121),(R u108 Z2201 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z476,(R Z1521 u32 32),(R Z2434 u79 79),Z3649⟩,⟨(R Z906 u17 17),Z1770,Z2698,Z4049⟩,⟨Z1076,(R u37 Z1972 37),Z2910,Z1076⟩⟩,⟨⟨Z147,(R Z1337 u122 122),(R u101 Z2322 101),Z3298⟩,⟨Z532,Z1545,Z2541,Z3817⟩,⟨Z944,(R Z1813 u97 97),Z2792,Z4130⟩,⟨Z1128,Z2017,(R u121 Z2942 121),Z1128⟩⟩,⟨⟨Z264,Z1391,(R u106 Z2366 106),Z3322⟩,⟨Z690,Z1597,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3923 u12 12) u76 76)⟩,⟨Z981,(R u108 Z1858 108),Z2823,Z4163⟩,⟨(R u85 Z1168 85),Z2047,(R Z3100 u122 122),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1222 96),(R u106 Z2152 106),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R u85 Z1488 85),(R u15 Z2395 15),Z3545⟩,⟨(R u96 Z823 96),Z1728,Z2682,Z4018⟩,⟨Z1036,(R u101 Z1937 101),Z2869,Z1036⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1277 121),(R u108 (R u106 Z2251 106) 108),Z3258⟩,⟨Z502,(R u96 Z1530 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨Z923,Z1775,Z2765,Z4058⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u57 Z2925 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z162 u12 12),Z1341,Z2333,Z3302⟩,⟨(R (R Z560 u76 76) u79 79),Z1566,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3824⟩,⟨Z956,Z1818,Z2796,Z4134⟩,⟨(R u21 Z1133 21),Z2023,(R u121 Z3026 121),(R u21 Z1133 21)⟩⟩,⟨⟨Z293,Z1422,Z2371,Z3351⟩,⟨Z720,(R u96 Z1639 96),Z2630,(R (R Z3931 u12 12) u76 76)⟩,⟨(R Z988 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2832 u53 53),Z4167⟩,⟨Z1180,Z2053,(R u57 Z3112 57),Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1195,Z2062,(R u121 Z3137 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u96 Z1431 96),Z2382,Z3495⟩,⟨(R u15 Z727 15),(R u96 Z1650 96),Z2644,(R (R Z3938 u12 12) u76 76)⟩,⟨Z1001,Z1905,Z2841,Z1001⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1228 96),Z2183,(R Z3207 u122 122)⟩,⟨(R u65 Z443 65),Z1506,(R u15 Z2402 15),Z3613⟩,⟨Z897,(R u106 Z1753 106),Z2688,Z4030⟩,⟨(R u21 Z1044 21),Z1958,Z2889,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 (R Z2274 u76 76) 108),Z3263⟩,⟨Z512,(R u96 Z1538 96),(R u108 Z2468 108),Z3742⟩,⟨Z929,Z1797,Z2770,Z4105⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),(R u121 Z2935 121),(R u85 Z1106 85)⟩⟩,⟨⟨Z179,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2349,(R u96 Z3308 96)⟩,⟨Z671,(R u15 Z1573 15),(R Z2591 u122 122),(R (R Z3895 u12 12) u76 76)⟩,⟨Z968,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2804 u117 117),Z4144⟩,⟨(R u21 Z1144 21),Z2029,(R u121 Z3038 121),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1213 96),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨Z403,(R u21 Z1449 21),Z2387,Z3506⟩,⟨(R u15 Z736 15),(R u96 Z1655 96),Z2675,Z3945⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2851,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨Z455,Z1518,Z2420,Z3641⟩,⟨Z901,(R u106 Z1758 106),Z2692,Z4042⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),Z2907,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1326,(R u101 Z2304 101),(R u96 Z3294 96)⟩,⟨(R u15 Z529 15),(R u96 Z1542 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3774⟩,⟨Z936,Z1809,(R Z2777 u53 53),Z4113⟩,⟨(R u85 Z1110 85),Z2009,(R u121 Z2939 121),(R u85 Z1110 85)⟩⟩,⟨⟨(R Z189 u76 76),Z1388,(R u106 Z2361 106),Z3318⟩,⟨Z684,(R u96 Z1586 96),Z2607,Z3910⟩,⟨Z972,(R u108 Z1853 108),Z2813,Z4151⟩,⟨(R u85 Z1159 85),Z2043,Z3052,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1219 96),(R u121 (R u106 Z2100 106) 121),Z3178⟩,⟨(R u1 Z408 1),(R u85 Z1478 85),(R u15 Z2391 15),Z3522⟩,⟨Z792,Z1712,Z2679,Z3957⟩,⟨Z1029,(R u101 Z1932 101),(R Z2858 u117 117),Z1029⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1268 121),(R u108 Z2205 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z481 u12 12) u42 42),(R Z1524 u32 32),Z2435,Z3651⟩,⟨Z920,Z1771,Z2699,Z4053⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),Z2911,(R u21 Z1077 21)⟩⟩,⟨⟨Z151,(R Z1338 u122 122),Z2325,(R u96 Z3299 96)⟩,⟨Z554,Z1546,Z2551,Z3820⟩,⟨Z945,(R Z1814 u97 97),Z2793,Z4131⟩,⟨Z1129,Z2019,(R u121 Z2943 121),Z1129⟩⟩,⟨⟨Z284,Z1392,(R u106 Z2367 106),Z3325⟩,⟨(R Z692 u142 142),(R u96 Z1633 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3924 u12 12) u76 76)⟩,⟨Z982,(R u108 Z1859 108),Z2824,Z4164⟩,⟨(R u85 Z1169 85),Z2049,Z3105,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1223 96),(R u108 (R u106 Z2154 106) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R u85 Z1490 85),(R u15 Z2398 15),Z3546⟩,⟨(R (R Z825 u76 76) u79 79),(R (R Z1734 u33 33) u42 42),Z2683,Z4022⟩,⟨Z1037,(R u101 Z1938 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z1037⟩⟩,⟨⟨(R u65 Z116 65),(R Z1282 u81 81),(R u108 (R u106 Z2252 106) 108),Z3259⟩,⟨(R u106 Z503 106),Z1532,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨Z924,Z1782,Z2766,Z4061⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),(R u57 Z2926 57),(R u21 Z1083 21)⟩⟩,⟨⟨(R Z163 u12 12),Z1358,Z2339,(R u96 Z3303 96)⟩,⟨(R u15 Z622 15),(R u15 Z1569 15),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3825⟩,⟨(R Z957 u17 17),Z1825,Z2797,Z4137⟩,⟨(R u21 Z1140 21),Z2024,(R u121 Z3027 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1424,(R u106 Z2372 106),Z3352⟩,⟨Z721,(R u96 Z1641 96),Z2639,(R (R Z3932 u12 12) u76 76)⟩,⟨Z989,(R u101 Z1889 101),Z2837,Z989⟩,⟨Z1182,Z2054,(R u57 Z3117 57),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1201,Z2063,(R u121 Z3138 121)⟩,⟨Z370,(R u96 Z1433 96),Z2383,Z3500⟩,⟨(R u15 Z730 15),(R u96 Z1651 96),Z2645,(R (R Z3939 u12 12) u76 76)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1906 37),Z2842,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),Z1235,Z2185,(R Z3209 u122 122)⟩,⟨(R u65 Z446 65),Z1507,Z2411,Z3632⟩,⟨Z898,Z1754,Z2689,Z4032⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),Z2894,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3291⟩,⟨(R u15 Z524 15),(R u96 Z1539 96),Z2485,Z3746⟩,⟨(R Z930 u81 81),Z1798,Z2771,Z4107⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),(R u121 Z2936 121),(R u85 Z1107 85)⟩⟩,⟨⟨Z180,Z1373,(R Z2351 u42 42),(R u96 Z3310 96)⟩,⟨Z672,(R u96 Z1580 96),(R Z2592 u122 122),Z3896⟩,⟨Z969,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2806,Z4145⟩,⟨(R Z1154 u151 151),Z2030,(R u121 Z3039 121),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1215,(R u57 Z2083 57),(R Z3155 u117 117)⟩,⟨Z404,(R u21 Z1452 21),Z2388,Z3517⟩,⟨Z777,(R u96 Z1656 96),Z2676,Z3951⟩,⟨Z1017,(R u37 Z1911 37),Z2852,Z1017⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1248 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z459,Z1519,Z2425,Z3644⟩,⟨Z903,(R Z1761 u97 97),Z2694,Z4043⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),Z2908,(R u85 Z1066 85)⟩⟩,⟨⟨Z139,Z1328,(R u101 Z2310 101),Z3295⟩,⟨(R u15 Z530 15),Z1543,(R u121 Z2516 121),Z3810⟩,⟨Z941,Z1810,Z2790,Z4124⟩,⟨(R u85 Z1111 85),Z2011,(R u121 Z2940 121),(R u85 Z1111 85)⟩⟩,⟨⟨(R Z191 u76 76),Z1389,(R u106 Z2362 106),Z3319⟩,⟨Z685,(R u96 Z1588 96),Z2613,(R (R Z3918 u12 12) u76 76)⟩,⟨Z979,Z1854,Z2814,Z4153⟩,⟨(R u85 Z1166 85),Z2045,(R u108 Z3095 108),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1220,(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z411 1),(R u85 Z1481 85),(R u15 Z2392 15),Z3524⟩,⟨(R u96 Z817 96),Z1724,Z2680,Z3960⟩,⟨Z1030,(R u101 Z1934 101),Z2859,Z1030⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1271 121),Z2222,Z3246⟩,⟨(R u106 Z492 106),(R u96 Z1527 96),Z2444,Z3661⟩,⟨Z921,Z1773,Z2753,Z4055⟩,⟨(R u21 Z1078 21),(R Z1983 u167 167),(R u57 Z2923 57),(R u21 Z1078 21)⟩⟩,⟨⟨Z157,(R Z1339 u122 122),Z2329,(R u96 Z3300 96)⟩,⟨Z558,Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3821⟩,⟨Z946,(R Z1815 u97 97),Z2794,Z4132⟩,⟨(R u21 Z1130 21),Z2020,(R u121 Z2944 121),(R u21 Z1130 21)⟩⟩,⟨⟨Z287,Z1393,(R u106 Z2368 106),Z3327⟩,⟨Z718,(R u96 Z1634 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z983 u81 81),Z1867,(R Z2829 u53 53),Z4165⟩,⟨(R u85 Z1170 85),Z2051,(R u57 Z3106 57),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1224,(R u108 (R u106 Z2156 106) 108),Z3204⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),Z2399,Z3551⟩,⟨Z883,(R (R Z1737 u33 33) u42 42),Z2684,Z4024⟩,⟨Z1039,(R u101 Z1939 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z1039⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u108 (R u106 Z2260 106) 108),Z3260⟩,⟨(R u106 Z504 106),Z1533,(R (R Z2459 u64 64) u176 176),Z3668⟩,⟨Z925,Z1785,Z2767,Z4062⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),(R u57 Z2927 57),(R u21 Z1085 21)⟩⟩,⟨⟨Z173,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,Z3304⟩,⟨Z650,(R u15 Z1570 15),Z2586,Z3854⟩,⟨(R Z959 u17 17),Z1831,Z2798,Z4138⟩,⟨(R u21 Z1141 21),Z2025,(R u121 Z3029 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1425 96),(R u106 Z2373 106),Z3412⟩,⟨Z722,(R u96 Z1642 96),Z2641,(R (R Z3933 u12 12) u76 76)⟩,⟨Z990,(R u101 Z1891 101),Z2838,Z990⟩,⟨Z1188,Z2056,(R u57 Z3118 57),Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1203 u32 32),Z2064,(R u121 Z3143 121)⟩,⟨Z400,(R u96 Z1438 96),Z2385,Z3501⟩,⟨(R u15 Z731 15),(R u96 Z1653 96),Z2646,Z3943⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z2849,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1239 57),Z2188,(R Z3210 u122 122)⟩,⟨(R u65 Z447 65),Z1510,Z2414,Z3635⟩,⟨Z899,(R u106 Z1755 106),Z2690,Z4033⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),Z2897,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1313 u58 58) u154 154),(R u37 Z2278 37),Z3292⟩,⟨(R u15 Z525 15),(R u96 Z1540 96),Z2488,Z3756⟩,⟨(R Z932 u81 81),Z1801,Z2773,Z4110⟩,⟨(R u85 Z1108 85),(R u101 Z1999 101),(R u121 Z2937 121),(R u85 Z1108 85)⟩⟩,⟨⟨Z183,Z1375,(R Z2354 u42 42),Z3311⟩,⟨Z674,(R u96 Z1583 96),(R Z2593 u122 122),Z3900⟩,⟨Z970,(R u108 Z1846 108),Z2811,Z4147⟩,⟨(R u85 Z1156 85),Z2031,(R u121 Z3040 121),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1216 96),(R u121 (R u106 Z2093 106) 121),Z3158⟩,⟨Z405,(R Z1470 u157 157),(R u15 Z2389 15),Z3519⟩,⟨(R u15 Z781 15),(R u96 Z1657 96),Z2677,Z3953⟩,⟨Z1023,(R u37 Z1913 37),(R Z2855 u117 117),Z1023⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z465,Z1520,(R Z2430 u79 79),Z3645⟩,⟨(R Z904 u17 17),Z1765,Z2696,Z4046⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),Z2909,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z141,(R Z1336 u122 122),(R u101 Z2311 101),(R u96 Z3297 96)⟩,⟨(R u15 Z531 15),Z1544,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3816⟩,⟨Z943,Z1811,Z2791,Z4126⟩,⟨(R u85 Z1112 85),Z2016,(R u121 Z2941 121),(R u85 Z1112 85)⟩⟩,⟨⟨Z262,Z1390,Z2365,Z3321⟩,⟨Z687,Z1592,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3922 u12 12) u76 76)⟩,⟨Z980,(R u108 Z1855 108),Z2815,Z4162⟩,⟨(R u85 Z1167 85),Z2046,(R u108 Z3098 108),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1221,(R u108 (R u106 Z2147 106) 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z415 1),(R u85 Z1482 85),Z2394,Z3525⟩,⟨(R u96 Z819 96),Z1725,Z2681,Z4017⟩,⟨Z1035,(R u101 Z1935 101),Z2862,Z1035⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1274 121),(R u108 (R u106 Z2250 106) 108),Z3252⟩,⟨(R u106 Z495 106),(R u96 Z1529 96),Z2450,Z3663⟩,⟨Z922,Z1774,Z2764,Z4056⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R u57 Z2924 57),(R u21 Z1080 21)⟩⟩,⟨⟨Z160,(R Z1340 u122 122),Z2332,Z3301⟩,⟨(R (R Z559 u76 76) u79 79),(R u15 Z1565 15),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3823⟩,⟨Z954,(R Z1817 u97 97),Z2795,Z4133⟩,⟨(R u21 Z1131 21),Z2022,(R (R u121 Z2945 121) u122 122),(R u21 Z1131 21)⟩⟩,⟨⟨Z288,(R u96 Z1421 96),Z2369,Z3328⟩,⟨Z719,(R u96 Z1635 96),Z2627,(R (R Z3930 u12 12) u76 76)⟩,⟨(R Z985 u81 81),(R u37 Z1879 37),(R Z2830 u53 53),Z4166⟩,⟨(R u85 Z1171 85),Z2052,(R u57 Z3111 57),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1225 96),(R (R u106 Z2168 106) u122 122),(R Z3205 u122 122)⟩,⟨(R u65 Z440 65),Z1496,(R u15 Z2400 15),Z3598⟩,⟨Z894,Z1750,Z2685,Z4026⟩,⟨Z1040,(R u101 Z1941 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z1040⟩⟩,⟨⟨(R u65 Z118 65),Z1305,(R u108 (R u106 Z2261 106) 108),Z3261⟩,⟨(R u106 Z505 106),Z1536,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨Z927,(R Z1788 u33 33),Z2768,Z4063⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),(R u57 Z2928 57),(R u85 Z1103 85)⟩⟩,⟨⟨Z174,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2344,(R u96 Z3305 96)⟩,⟨(R (R Z668 u69 69) u79 79),Z1571,(R Z2588 u122 122),Z3866⟩,⟨(R Z962 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2802 u117 117),Z4140⟩,⟨(R u21 Z1142 21),Z2026,(R u121 Z3036 121),(R u21 Z1142 21)⟩⟩,⟨⟨Z332,(R u96 Z1427 96),(R u106 Z2374 106),Z3415⟩,⟨Z723,(R u96 Z1646 96),Z2642,(R (R Z3936 u12 12) u76 76)⟩,⟨Z992,(R u101 Z1895 101),Z2839,Z992⟩,⟨Z1189,Z2057,(R u57 Z3124 57),Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
