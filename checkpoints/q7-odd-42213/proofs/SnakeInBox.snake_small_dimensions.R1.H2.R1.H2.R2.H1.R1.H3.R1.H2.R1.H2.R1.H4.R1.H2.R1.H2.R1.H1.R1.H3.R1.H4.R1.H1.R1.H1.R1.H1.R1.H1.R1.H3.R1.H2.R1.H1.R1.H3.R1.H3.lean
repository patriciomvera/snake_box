import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2756146 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (lf 86440483642843358226989070) (lf 12953575611) (lf 8707908163813707907236)) (node (node (lf 92918464454791) (lf 15771828248) (lf 92918464454791) (lf 92918464454791)) (lf 125906229502117) (lf 118211393167559) (lf 15906480301)) (node (node (lf 801725406134829203) (lf 126455917625396) (lf 801725406134829203) (lf 801725406134829203)) (lf 15906218125) (lf 15906480269) (lf 8389500989)) (node (lf 100615985488007) (lf 170428463505430) (lf 16711885013) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (lf 18144022470673) (lf 4362592317) (lf 1044962122311188646)) (node (node (lf 7379454313395251101828) (lf 136349911810076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96218610196615) (lf 40136939708425) (lf 16040960209)) (node (node (lf 83418980732527781374738436) (lf 116561118134336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452239) (lf 44535388905489) (lf 25770819704)) (node (lf 1261025489527668744) (lf 12819325083) (lf 68725718605909) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3211649) (lf 2617319431) (lf 2617319431)) (lf 12953329823) (lf 1613893) (lf 128108608659625)) (node (node (lf 918820095555379332) (lf 11274616867) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 2007219)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702673) (lf 696339) (lf 3547567)) (node (lf 50029859676187) (lf 106115557187765) (lf 16980353229) (lf 3342661))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (lf 55528357437477) (lf 125908377247941) (lf 893035)) (node (node (lf 82209907429036952849072136) (lf 13087604776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288703013) (lf 1679437) (lf 2039929)) (node (node (lf 47832447049751) (lf 14362173526) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 14497276102) (lf 3490077)) (node (lf 103914654638235) (lf 7084401006900703232156) (lf 14497218720) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 105014166282395) (lf 106115691307167) (lf 1892455)) (node (node (lf 110512261111943) (lf 10469269532) (lf 110512261111943) (lf 110512261111943)) (lf 1026915284316102788) (lf 118210990497927) (lf 9298226494919463764140)) (node (node (lf 46730922074131) (lf 105565330604086) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 6376005711) (lf 139105067180221)) (node (lf 6715326495144419672198) (lf 105015642742935) (lf 136903762026649) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 35736342749201) (lf 106115691421857) (lf 66527500755045)) (node (node (lf 24740957921293) (lf 98966650126366) (lf 24740957921293) (lf 24740957921293)) (lf 127004935774343) (lf 12101424440460528091144) (lf 16040730801)) (node (node (lf 99516339626131) (lf 12885778496) (lf 99516339626131) (lf 99516339626131)) (lf 26941189333009) (lf 1712335) (lf 3187075)) (node (lf 119307280507017) (lf 1548349) (lf 51132995575837) (lf 3277119))) (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (lf 106113677893777) (lf 46734143692805) (lf 128108608430249)) (node (node (lf 43433863667727) (lf 1597475) (lf 43433863667727) (lf 43433863667727)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 137455329886386)) (node (node (lf 17044108140563) (lf 13422649416) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 1744981) (lf 3244301)) (node (lf 120407194837147) (lf 139100906021045) (lf 139103053717661) (lf 3424585))) (node (node (node (lf 22541666164743) (lf 10200834072) (lf 22541666164743) (lf 22541666164743)) (lf 55528894341157) (lf 7822338331541218279556) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 125355600674856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009381) (lf 7315497029) (lf 16712106216)) (node (node (lf 87421443301523) (lf 126459138850916) (lf 87421443301523) (lf 87421443301523)) (lf 169328347742228) (lf 14430027926) (lf 3227941)) (node (lf 103914654638229) (lf 9298010295745849426076) (lf 1876069) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 7010483411371519295630) (lf 12819325111) (lf 13208364209916567142438)) (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (lf 56628003282983) (lf 127007486173319) (lf 16040911055)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 14027448519) (lf 1139548160517701820)) (node (lf 7896026205551422750854) (lf 104465886920854) (lf 136903761928345) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 35736342700049) (lf 106115624304816) (lf 66527500754985)) (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (lf 819750800968704134) (lf 12101532530700077006856) (lf 130857723298000)) (node (node (lf 117108525703317) (lf 13423370312) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 1712333) (lf 3260675)) (node (lf 720660063086346376) (lf 35738221977645) (lf 16980353243) (lf 3440961))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 10805780625) (lf 11953868503918762827780) (lf 136904835899593)) (node (node (lf 113810124972175) (lf 15301640227) (lf 113810124972175) (lf 113810124972175)) (lf 876591) (lf 1679555) (lf 16712114357)) (node (node (lf 30238650343447) (lf 125358553464916) (lf 30238650343447) (lf 30238650343447)) (lf 11879653521) (lf 990910679573102740) (lf 3277079)) (node (lf 981886983952629915) (lf 139101174472885) (lf 52232641437727) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 105563317338136) (lf 22541666164741) (lf 22541666164741)) (lf 88255274414894044026257412) (lf 1630279) (lf 68726792429613)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 14832771277) (lf 2072827)) (node (node (lf 100615985504407) (lf 138553766936676) (lf 100615985504407) (lf 100615985504407)) (lf 846776247694688404) (lf 119311441764505) (lf 3375401)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 1603340847951945764) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (lf 855771900802154638) (lf 12819292319) (lf 128108608413863)) (node (node (lf 110512261177481) (lf 117658213859356) (lf 110512261177481) (lf 110512261177481)) (lf 56628540203047) (lf 8486466154191170060422) (lf 16040714415)) (node (node (lf 46732801155093) (lf 136351656640566) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 16040714383) (lf 2048190)) (node (lf 10330320810210796666888) (lf 12819341499) (lf 16846135515) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 106113677910169) (lf 106115489988768) (lf 57731139051561)) (node (node (lf 112710479126669) (lf 126454441230366) (lf 112710479126669) (lf 112710479126669)) (lf 57727112241161) (lf 119310502125705) (lf 130857454665904)) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (lf 97318524493969) (lf 14027399313) (lf 3391749)) (node (lf 972865490711117960) (lf 33538661785629) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (lf 303139) (lf 112713432342661) (lf 16712016041)) (node (node (lf 927837191354310790) (lf 16912449571) (lf 927837191354310790) (lf 927837191354310790)) (lf 1925293) (lf 1794255) (lf 16443547861)) (node (node (lf 47832447000599) (lf 136353669906516) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 1761367) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 103915996946589) (lf 14564335777) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 99517145063557) (lf 56629748359175) (lf 15906676941)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (lf 11611185293) (lf 15906480325) (lf 2056379)) (node (node (lf 118209782161559) (lf 16643981419) (lf 118209782161559) (lf 118209782161559)) (lf 9002857884217955877012) (lf 136903762043081) (lf 3522857)) (node (lf 18144022454295) (lf 34638307647519) (lf 130307766132933) (lf 3424613))))) (node (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (lf 86441664369572614550798358) (lf 106115691372719) (lf 9003056068993060733092)) (node (node (lf 110510650499207) (lf 136349643374616) (lf 110510650499207) (lf 110510650499207)) (lf 125905692565637) (lf 127007486189767) (lf 139104127590573)) (node (node (lf 1220629) (lf 12080472116) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 8389369917)) (node (lf 118208171532423) (lf 170427993604118) (lf 14564368537) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (lf 35736342749213) (lf 35738356162593) (lf 1071984270166769830)) (node (node (lf 7379454317793297612932) (lf 138548935098396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127005338443943) (lf 57729259986953) (lf 16040960177)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715618958) (lf 1513254010252525584) (lf 25770819648)) (node (lf 88520954929301) (lf 16845889723) (lf 51133398294557) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3244417) (lf 4764803079) (lf 4764803079)) (lf 88521223381137) (lf 46734412161093) (lf 16712016103)) (node (node (lf 918828892453707908) (lf 12080021539) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318121824421) (lf 7969930299079227113608) (lf 2056419)) (node (node (lf 7822230218758660702340) (lf 117661166649416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766697) (lf 745559) (lf 3358983)) (node (lf 10404368998033204142098) (lf 106115557187741) (lf 14832738461) (lf 3342663))) (node (node (node (lf 13745036271623) (lf 138548129792016) (lf 13745036271623) (lf 13745036271623)) (lf 29139809902597) (lf 117111747289221) (lf 909419)) (node (node (lf 97317584773257) (lf 109962437656616) (lf 97317584773257) (lf 97317584773257)) (lf 4094042157) (lf 5436448837) (lf 25233924200)) (node (node (lf 47832446984199) (lf 15772336214) (lf 47832446984199) (lf 47832446984199)) (lf 33538661720085) (lf 14497276054) (lf 3522845)) (node (lf 86322065875085) (lf 9298023808194401697964) (lf 120960776274080) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 105014166282391) (lf 12953575599) (lf 1612349146718330950)) (node (node (lf 84122371432581) (lf 92369446043676) (lf 84122371432581) (lf 84122371432581)) (lf 1026919682631049348) (lf 127007083520135) (lf 1957999)) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 7449747535) (lf 1139548161054703836)) (node (lf 7895918115861830975622) (lf 104465887019174) (lf 16711885001) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 18143888220177) (lf 106115691323553) (lf 57731273498697)) (node (node (lf 42333143965709) (lf 100066161770526) (lf 42333143965709) (lf 42333143965709)) (lf 100617059360903) (lf 99135754491495030974873608) (lf 15906709713)) (node (node (lf 117110136283283) (lf 15772155968) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 14027448465) (lf 3195139)) (node (lf 88520954912905) (lf 68723839311931) (lf 68725718556701) (lf 3350935))) (node (node (node (lf 79187223900077411688054791) (lf 9663963152) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10805813393) (lf 55530236715013) (lf 16712016101)) (node (node (lf 96216999387271) (lf 13422362659) (lf 96216999387271) (lf 96216999387271)) (lf 1044928033423917192) (lf 8560262142083443753096) (lf 16980582645)) (node (node (lf 30238247673875) (lf 136352864600136) (lf 30238247673875) (lf 30238247673875)) (lf 12953460909) (lf 1531274456545656852) (lf 3326221)) (node (lf 120407060603027) (lf 139100906021021) (lf 139103053652125) (lf 3457353))) (node (node (node (lf 40133852209159) (lf 92369177608216) (lf 40133852209159) (lf 40133852209159)) (lf 55528894275589) (lf 8412634141899923931268) (lf 2056427)) (node (node (lf 7674638256168252850316) (lf 126455112319016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234853) (lf 7315628109) (lf 16712106200)) (node (node (lf 100615582834835) (lf 15301697636) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136010772) (lf 14564384981) (lf 3309861)) (node (lf 103914386137229) (lf 9298023808193998979228) (lf 59930430971973) (lf 3539285)))) (node (node (node (node (lf 106662426886276) (lf 3162479) (lf 106662426886276) (lf 106662426886276)) (lf 720663361889681550) (lf 12819325087) (lf 1612349146650951718)) (node (node (lf 110511187370117) (lf 13087506460) (lf 110511187370117) (lf 110511187370117)) (lf 30239321546759) (lf 127008023044231) (lf 16040911023)) (node (node (lf 46731190542357) (lf 125356540198966) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 16040730831) (lf 1139544861982818492)) (node (lf 1253401) (lf 855784546461073558) (lf 9150562459341049888920) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (lf 88521357631641) (lf 106115624304800) (lf 57731273269289)) (node (node (lf 95117487743109) (lf 116558836432926) (lf 95117487743109) (lf 95117487743109)) (lf 1035923583082487942) (lf 119310502125765) (lf 130857723297968)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 11215841098488869093392) (lf 14027432081) (lf 3293443)) (node (lf 972865490711134356) (lf 35738221977629) (lf 14832853149) (lf 3473729))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 12953329817) (lf 11953940565911115702276) (lf 136904835899561)) (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 10994736881380318609442) (lf 1794253) (lf 16980549861)) (node (node (lf 47830836387863) (lf 126458065109076) (lf 47830836387863) (lf 47830836387863)) (lf 12953460881) (lf 1098999269854716052) (lf 3375385)) (node (lf 981886983818403986) (lf 106115557073053) (lf 14832836817) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 99517413531813) (lf 56630151028807) (lf 13429720636300764741676)) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (lf 11879686285) (lf 15906513101) (lf 16980599003)) (node (node (lf 118208171548823) (lf 15435915366) (lf 118208171548823) (lf 118208171548823)) (lf 1098981675319574692) (lf 14564384969) (lf 3408169)) (node (lf 8117414155484147122316) (lf 35738356211743) (lf 1603338648727093284) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 855771350710796430) (lf 12819226783) (lf 131407143297191)) (node (node (lf 110512261243017) (lf 125354795368476) (lf 110512261243017) (lf 110512261243017)) (lf 56628540137479) (lf 8486466157489704943750) (lf 16040911055)) (node (node (lf 29139004465157) (lf 138550679928886) (lf 29139004465157) (lf 29139004465157)) (lf 11745419407) (lf 1071971074416623758) (lf 1949886)) (node (lf 1261025489527685140) (lf 12685107379) (lf 14832853147) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 10805829785) (lf 1614019) (lf 66527500509225)) (node (node (lf 112711552868493) (lf 10604077086) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331929636) (lf 128106595147913) (lf 129757943038128)) (node (node (lf 117110136348821) (lf 1597547) (lf 117110136348821) (lf 117110136348821)) (lf 11879702697) (lf 1712273) (lf 3416479)) (node (lf 1269787) (lf 68723570810925) (lf 14832804045) (lf 3178821))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 319523) (lf 125908377215173) (lf 15638012073)) (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 1532079) (lf 1925327) (lf 16443547829)) (node (node (lf 30238650327059) (lf 138552693194836) (lf 30238650327059) (lf 30238650327059)) (lf 12148170899) (lf 6376054855) (lf 3522841)) (node (lf 85837127663780156267462668) (lf 139100905971885) (lf 14765719760) (lf 3391821))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 125906229469349) (lf 56630687948871) (lf 15906676909)) (node (node (lf 10403094675) (lf 116560312827956) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 13758931085) (lf 16846119099)) (node (node (lf 100615985488019) (lf 16644923512) (lf 100615985488019) (lf 100615985488019)) (lf 1098981675319459988) (lf 119311441666201) (lf 3162411)) (node (lf 34636831121435) (lf 11732417495893935505438) (lf 128108474179749) (lf 3457381))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3457383) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 86441664369572614550765582) (lf 106115691372703) (lf 9003074083391570215076)) (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 125906229436549) (lf 113812943986823) (lf 130307497500845)) (node (node (lf 15944596496403) (lf 136351522422836) (lf 15944596496403) (lf 15944596496403)) (lf 3288719399) (lf 1695823) (lf 68726792364093)) (node (lf 118209782210711) (lf 1396149973036613654) (lf 136903762026697) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (lf 18144022437905) (lf 4362575905) (lf 1071983720075411622)) (node (node (lf 1155085) (lf 10603487262) (lf 1155085) (lf 1155085)) (lf 100616656707719) (lf 44535120437257) (lf 16040927441)) (node (node (lf 99516071190675) (lf 125357211287616) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 14027448521) (lf 25770786880)) (node (lf 88520954929289) (lf 16845856923) (lf 68725718605853) (lf 3522875))) (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 106113677893785) (lf 55530505183301) (lf 15638257865)) (node (node (lf 17043571204103) (lf 12214255651) (lf 17043571204103) (lf 17043571204103)) (lf 792726454291169416) (lf 8560226109437932765320) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 125357748158536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318390276241) (lf 712723) (lf 3383707)) (node (lf 87421711769747) (lf 139101174472891) (lf 16980353181) (lf 3375433))) (node (node (node (lf 22541129293831) (lf 85772107743256) (lf 22541129293831) (lf 22541129293831)) (lf 55528894308389) (lf 125907840311429) (lf 1941739)) (node (node (lf 6493974569610265067656) (lf 116559507521576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702989) (lf 6241787981) (lf 136905641238745)) (node (node (lf 84023517438318590189256710) (lf 136353804124246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 169328817643556) (lf 118761685827734) (lf 3490079)) (node (lf 103914386186389) (lf 9298023808194401697948) (lf 15504023779) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 105014166282383) (lf 12953575583) (lf 1612349146718330918)) (node (node (lf 92918464454789) (lf 98966515908636) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 127008023109831) (lf 1648378493627121710)) (node (node (lf 46732801122323) (lf 109963377180726) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 7449731143) (lf 1139548161054703804)) (node (lf 7896026205551489900690) (lf 104465887019158) (lf 14564270233) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 35736342732825) (lf 106115557105825) (lf 57731273498665)) (node (node (lf 9887797121270329483268) (lf 105563719991326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 12101532526851584983048) (lf 15906709681)) (node (node (lf 86321931657349) (lf 136352327729216) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 14027432137) (lf 3227907)) (node (lf 119307817394325) (lf 33539064504349) (lf 68725718491165) (lf 3375425))) (node (node (node (lf 9597689991) (lf 92368640737296) (lf 9597689991) (lf 9597689991)) (lf 12953329821) (lf 55531042086981) (lf 15638241481)) (node (node (lf 113809185431687) (lf 14227767331) (lf 113809185431687) (lf 113809185431687)) (lf 1044931881915957384) (lf 1486246157188972620) (lf 16712114405)) (node (node (lf 47830433718291) (lf 138551887888456) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 121510330671253) (lf 3457297)) (node (lf 120409073885339) (lf 106115557138605) (lf 9298154428528259072156) (lf 3490121))) (node (node (node (lf 40134925950983) (lf 98966247473176) (lf 40134925950983) (lf 40134925950983)) (lf 88253503491431971867082756) (lf 8412670170696942895236) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 11275165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234829) (lf 100344827939109294114897932) (lf 136905574121688)) (node (node (lf 118207768879251) (lf 15772450916) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 119311441764553) (lf 3227943)) (node (lf 6936696433977169445004) (lf 1564735) (lf 59930162274341) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 855771900802187414) (lf 105015642808479) (lf 131407277777095)) (node (node (lf 110512261111941) (lf 109961632350236) (lf 110512261111941) (lf 110512261111941)) (lf 56628540153895) (lf 7896134315035445444742) (lf 1958095)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 11879702671) (lf 16040714439) (lf 2048238)) (node (lf 18143619768341) (lf 4228358203) (lf 1794139) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 106113677910173) (lf 869299194305052832) (lf 66527500738633)) (node (node (lf 112709673787525) (lf 117658348077086) (lf 112709673787525) (lf 112709673787525)) (lf 1035927981531652230) (lf 128106595147973) (lf 1071986469257216176)) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (lf 11215908654132681342992) (lf 14027432081) (lf 3326211)) (node (lf 972861642219094152) (lf 68723839311925) (lf 139103053766869) (lf 3506497))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 12953329809) (lf 117111747322053) (lf 128108474212521)) (node (node (lf 783713206245908614) (lf 1925155) (lf 783713206245908614) (lf 783713206245908614)) (lf 1433773) (lf 1925325) (lf 16980549845)) (node (node (lf 30238247673863) (lf 14227955796) (lf 30238247673863) (lf 30238247673863)) (lf 7084346957107568115856) (lf 1098997070629994644) (lf 3408153)) (node (lf 981886983952621714) (lf 139101174472877) (lf 14832836769) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 109961363914776) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552453) (lf 56630687899719) (lf 13429788191944845393964)) (node (node (lf 172051) (lf 105565196386356) (lf 172051) (lf 172051)) (lf 15906250925) (lf 14027432077) (lf 16980598971)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 1098981675319574676) (lf 16711885015) (lf 3424553)) (node (lf 8117414157133615890572) (lf 35738356146207) (lf 1603340847750348836) (lf 3375461)))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 1318945) (lf 7084410014100092207262) (lf 1071984270166999238)) (node (node (lf 6198790635083801870468) (lf 126454307012636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 88858040197222780681601030) (lf 1646665) (lf 16040911023)) (node (node (lf 46732801187861) (lf 13087801408) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 1712209) (lf 16779165886)) (node (lf 1261021641035644936) (lf 12685107355) (lf 137453719216282) (lf 3506487))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 106113677910161) (lf 1630403) (lf 15638257893)) (node (node (lf 112711552966797) (lf 136350046027806) (lf 112711552966797) (lf 112711552966797)) (lf 10920940888539839889416) (lf 114912455598217) (lf 2056437)) (node (node (lf 117110136283269) (lf 16644595832) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783057) (lf 712789) (lf 3514795)) (node (lf 17044376608787) (lf 68723570810909) (lf 16980353237) (lf 3227973))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 1351717) (lf 117111478853765) (lf 136904835670185)) (node (node (lf 9346855575561) (lf 100066832859176) (lf 9346855575561) (lf 9346855575561)) (lf 128655344124076) (lf 1794243) (lf 16443416757)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 1540282755446259734) (lf 3244315)) (node (lf 85837127663781805736230924) (lf 139100905971869) (lf 14765719712) (lf 3539277))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130181) (lf 56630687883271) (lf 16980484301)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 12684992653) (lf 15906611405) (lf 2072701)) (node (node (lf 118208171532435) (lf 16912449643) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 136903762043033) (lf 3244331)) (node (lf 17044242358287) (lf 106115691405495) (lf 9003074085041039229124) (lf 3506533))))) (node (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (lf 88521357615255) (lf 12953575607) (lf 9003074085041038983332)) (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 810742502202318980) (lf 127008023060679) (lf 139104127393965)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 5436465223) (lf 1711436585126035516)) (node (lf 118209782145159) (lf 105015642841239) (lf 119311307448473) (lf 3211569))) (node (node (node (lf 78582687194285503361908741) (lf 3449251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35736342749209) (lf 11806208975238779502624) (lf 1908841)) (node (node (lf 15944059559941) (lf 92369580261406) (lf 15944059559941) (lf 15944059559941)) (lf 127005875314855) (lf 12101532530700077023300) (lf 16040927409)) (node (node (lf 117108257235091) (lf 126456722931776) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 14027448521) (lf 3162371)) (node (lf 119307817394327) (lf 9224227824150620029082) (lf 68725718556749) (lf 3277117))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 10805813401) (lf 55531042054213) (lf 15638257833)) (node (node (lf 25840603766799) (lf 12885426211) (lf 25840603766799) (lf 25840603766799)) (lf 1044931881915957412) (lf 8560262138234951729288) (lf 1859763)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 745491) (lf 3457287)) (node (lf 102815008792731) (lf 103916399665309) (lf 139103053717709) (lf 3408201))) (node (node (node (lf 40133315338247) (lf 86871619387416) (lf 40133315338247) (lf 40133315338247)) (lf 55528088969221) (lf 125908377182341) (lf 1958123)) (node (node (lf 7674566190327676371080) (lf 117659019165736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315267629) (lf 7315529805) (lf 136905574121688)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 169328817643540) (lf 118761685827734) (lf 3178789)) (node (lf 103914386186381) (lf 9298023808194401632412) (lf 1053968771944571074) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (lf 105014031999119) (lf 105015911309471) (lf 1612345848116068390)) (node (node (lf 110510650499205) (lf 100066027552796) (lf 110510650499205) (lf 110510650499205)) (lf 30239724216359) (lf 118211393151111) (lf 1958119)) (node (node (lf 15944596496389) (lf 116560447045686) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 7449862223) (lf 1139548161054572732)) (node (lf 7896026205551489900678) (lf 100617260679318) (lf 16711884953) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 35736342732817) (lf 869299194305052832) (lf 66527500755017)) (node (node (lf 9887797121271134814221) (lf 13087522846) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 127005875298439) (lf 12101532530700077023240) (lf 15906513073)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 14027432137) (lf 3252619)) (node (lf 119307280490633) (lf 68723570860085) (lf 14832853205) (lf 3408193))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (lf 106113677861009) (lf 55531042021381) (lf 15638241449)) (node (node (lf 96217938927759) (lf 14362001443) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915941000) (lf 1695949) (lf 16712114389)) (node (node (lf 17044108140551) (lf 117661971955796) (lf 17044108140551) (lf 17044108140551)) (lf 12953460905) (lf 1098999269854716100) (lf 3277077)) (node (lf 837756402579759250) (lf 106115557138589) (lf 52232909938719) (lf 3539273))) (node (node (node (lf 40133315338245) (lf 100065759117336) (lf 40133315338245) (lf 40133315338245)) (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 136350717116456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686309) (lf 14027432133) (lf 16712007896)) (node (node (lf 87421443301511) (lf 136354743648356) (lf 87421443301511) (lf 87421443301511)) (lf 103915996881045) (lf 136903762043093) (lf 3309863)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 1603340847951945796) (lf 3473751)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (lf 855771900802187406) (lf 12819292335) (lf 131407277777063)) (node (node (lf 92919001391241) (lf 116558702215196) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613383) (lf 8486430125394151096454) (lf 1958063)) (node (node (lf 46730922074117) (lf 12214689846) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 13893165199) (lf 16779165886)) (node (lf 10330320810210796666888) (lf 1414164371881811994) (lf 778331) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 10805829789) (lf 106115624206496) (lf 66527500738601)) (node (node (lf 95118293082253) (lf 125354929586206) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 110514274869385) (lf 130857723101360)) (node (node (lf 117110136316053) (lf 15302418532) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783081) (lf 1712329) (lf 3350935)) (node (lf 972865490711134344) (lf 68723839311901) (lf 121510733455517) (lf 3522881))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (lf 7084274890716363292816) (lf 125907840344261) (lf 16712016073)) (node (node (lf 927837190414786694) (lf 16643981347) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532077) (lf 1695939) (lf 16980549813)) (node (node (lf 47830433718279) (lf 15772319828) (lf 47830433718279) (lf 47830433718279)) (lf 12282405043) (lf 1098999269653250196) (lf 3473689)) (node (lf 1286173) (lf 139101174472861) (lf 14832771233) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 116558433779736) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 47833655336967) (lf 16980484325)) (node (node (lf 1812127763) (lf 13087703092) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 14832738501) (lf 2056411)) (node (node (lf 118207768879239) (lf 138553901154406) (lf 118207768879239) (lf 118207768879239)) (lf 1098977826827436180) (lf 14564384921) (lf 3457321)) (node (lf 1302559) (lf 34638576148511) (lf 13134568226422339960868) (lf 3391845)))) (node (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (lf 18144022470681) (lf 1581121) (lf 1071984270166999206)) (node (node (lf 7379382255801213173892) (lf 10469859356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100617059377319) (lf 44535120453701) (lf 16040960233)) (node (node (lf 46732801122309) (lf 109964048269376) (lf 46732801122309) (lf 46732801122309)) (lf 16040583343) (lf 44535523123217) (lf 8389599297)) (node (lf 1261025489527685128) (lf 16845873339) (lf 1810525) (lf 3522871))) (node (node (node (lf 1543577607) (lf 3178881) (lf 1543577607) (lf 1543577607)) (lf 10805829777) (lf 1859779) (lf 128108608659657)) (node (node (lf 774704907479523460) (lf 138549069316126) (lf 774704907479523460) (lf 774704907479523460)) (lf 10920940892388331929608) (lf 119310502109321) (lf 2007267)) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460911) (lf 745557) (lf 3522821)) (node (lf 32437673631771) (lf 95509714830349899919622172) (lf 14832803997) (lf 3260741))) (node (node (node (lf 13356032135) (lf 15771762704) (lf 13356032135) (lf 13356032135)) (lf 29140078370853) (lf 125907571875973) (lf 9150634525732254580904)) (node (node (lf 44533509398541) (lf 105564391079976) (lf 44533509398541) (lf 44533509398541)) (lf 1417261) (lf 1053962173398220994) (lf 9298276040562678857908)) (node (node (lf 30238650327047) (lf 126458199326806) (lf 30238650327047) (lf 30238650327047)) (lf 12282388627) (lf 119311441649815) (lf 3391773)) (node (lf 88521223397525) (lf 139100905906333) (lf 14765654176) (lf 3178833))) (node (node (node (lf 84122371432583) (lf 10201423896) (lf 84122371432583) (lf 84122371432583)) (lf 99517413499013) (lf 12027736550504854511622) (lf 16980484269)) (node (node (lf 12013723795) (lf 125356405981236) (lf 12013723795) (lf 12013723795)) (lf 15906349229) (lf 14832738445) (lf 8389501021)) (node (node (lf 118209782145171) (lf 138555109113976) (lf 118209782145171) (lf 118209782145171)) (lf 170428463505446) (lf 14564368585) (lf 3260715)) (node (lf 34636696870935) (lf 106115691405471) (lf 9003074085041039229092) (lf 3539301))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdc61b886c106f5 0x260609c827f07b2 0xdc24c1c3570719 0x7b24c2c13904f2) (w 0xb724c3c2f705f2 0x1fda4c4c4010816 0x1fb42ae498b906e 0x26360cf87530e8a)) (q (w 0x1c4638986bd0e21 0x1fb2389c11906cd 0x20f43cb47ed907a 0xe044c8c753131f) (w 0x4644cac19b1327 0x20d641b8834932f 0x180630086bf0c0d 0x11aa303c6c70c3d))) (q (q (w 0x153c2a986770072 0x266636a86f30e16 0x77e0ef80fb039d 0xe024cdc6d50aa5) (w 0x1bc4385499d82c2 0x158a4d0c6d5133f 0x12042b349a382e6 0x4f422e8554934b)) (q (w 0x26a60888366934f 0xd740e949ab8766 0x1b2c4cf49ad86be 0x256c33b8950935f) (w 0x1b4436b897e9363 0x24bc12088be9367 0x26de11d81b6936b 0x26e61ff840905b9)))) (q (q (q (w 0x26ee2c7858d1295 0x26ec441858b10e9 0x1d7e41b875e937b 0x154a4dfc6f10e1d) (w 0x90449649c1826e 0x20c43e949c3917a 0x271e29b85da938b 0x26fa4e4c58311c9)) (q (w 0x27361e889cb8dae 0x1b9a4e7c6cb0dcd 0xf6c38749d18d9e 0x106c16e49d38de2) (w 0x16342c1894093ab 0x1e3e413878e93af 0x250a4ecc56311f9 0x1c624edc5770b1a))) (q (q (w 0x20743f749dd881a 0x263c3c547ef900a 0x1c5a4f0c37f13bf 0x197437749e38d1e) (w 0x279e20c838c93cb 0x1f924f4c6270c19 0x19dc2fe49eb906e 0x27be243856493db)) (q (w 0x153a4f8c6cb0dd5 0x1bc438649f388aa 0x27de244856693eb 0x1eb24e0c6dd1381) (w 0x1e3c1b649f9931e 0x1bba4fdc4270f62 0x9cc16e49fd8cae 0x223409b889693ff))))) (q (q (q (q (w 0x280e1a182dc9403 0x1542502c9571311 0xd3c21c4a0788aa 0x282e3cb837e9413) (w 0x241a506c5370bc5 0x1c42507c6d10d96 0x1cf43b04a118cee 0x1b2c36a89588e7b)) (q (w 0x256c09b89068ec3 0x1b5c36a88fa9427 0x1e043f887d6942b 0xe3a50bc2d3099a) (w 0x1b4447c4a19854a 0xd6c1ba4a1b9296 0xd3c2184a1d8256 0x28862448012943f))) (q (q (w 0x1c3a511c27306e1 0xf443874a258daa 0x1e0a514c6d7144f 0xda23c1c2d30e6e) (w 0x20dc41149e193c2 0x1b5c3874a2b8f1a 0x4c447d4a2d87ba 0x1322500ca01025e)) (q (w 0xb72517c4c709de 0x20dc3c64a3185de 0x24f649e80129467 0x172c51ac67d0e21) (w 0x1fec40e87e68b97 0x17243788a2c946f 0x28ee14f83909473 0x1fa251ec41105b9)))) (q (q (q (w 0x94c47a47e98fe6 0x288621e8a20947f 0x248a520c2531241 0x19b43884a4384a6) (w 0x20964138824948b 0x8ec523c5bd0bb9 0x292e41e88009493 0x19dc3584a4d8fea)) (q (w 0x2936526860e949f 0x842528c6f30b39 0x8e40d84a5381f6 0x295e2e085da94ab) (w 0x26fa3c0c78105a5 0x178252cc6d50b7a 0x17145164a5b8476 0x297e27c86b094bb))) (q (q (w 0x10da0e5c1cb0b39 0xd1c35d4a61869e 0x22bc0094a638cfe 0x196c1a782cc915f) (w 0x1e3e3c7883894cb 0x10ba533c8271071 0x1dca534c3190622 0x6e2535c78d106e)) (q (w 0x209c3d84a6d825a 0x116c3014a6f8eea 0x1bee37d86c894e3 0x29ce36785850dd9) (w 0x271626689c51029 0x1c523e4c8270f91 0x1ec4224a758de2 0x29e640f872c94ef)))))) (q (q (q (q (q (w 0xb7253dc0050efa 0x209c3ba4a7d87b6 0x29f61e48a7c8eeb 0x13340028a790fa9) (w 0x27fe4ff837694f3 0x1ba253fc35706ed 0x20dc3e34a818d9e 0x16e42ce4a838fca)) (q (w 0x2e40734a858392 0xf2c1ef82dc950f 0x2a2613285f28797 0x40239ac7370e69) (w 0x1fdc2f7473786b6 0xd7436447f78e76 0x2a3613282ba9517 0x1b22547c35d05b9))) (q (q (w 0x18e42f94a918de6 0xff42194a9384ca 0x2a5e36586e8952b 0x2a664928447123d) (w 0x10d254dc6cd0dcd 0x1a0426f4a9d8752 0x10f435c86b30a22 0x1ae417a86b0953f)) (q (w 0x2a8e35e87149543 0x15bc3734aa58dd2 0x2a843444aa78d9e 0x1be416e4aa98d62) (w 0x2ab628886b89557 0x1f32557c3250d71 0x1d043ad47cd8fe6 0x10dc1e989b88eb7)))) (q (q (q (w 0x2232558c2350872 0x1b443744ab38226 0x1cbc3968004956b 0x1cbe3a28a0a8e5b) (w 0x1ba2505c6cd0bf9 0xc442184ab78d9a 0x13cc3444ab98632 0x12b255dc6b30d72)) (q (w 0x23fa55ec07d0c72 0x243255fc8f9088e 0xe32560c913088e 0xdca561c2ad151e) (w 0x1d043bc4ac586ae 0x1e7e3a0879e8ef3 0xda2563c2a305b9 0x1d043ca4ac98232))) (q (q (w 0x113c22489448e83 0x29ee53d82d28f2b 0xb4a565c2811589 0x1f4256477d8efa) (w 0x2b3e10e81a0959b 0xb723eac7d50999 0xf1c16e4ad18782 0x24ac4488ad387b2)) (q (w 0x1b141cf89fe95ab 0x7242ce49ff8cd6 0x17fa56cc6f715af 0x20dc3aa4adb8cee) (w 0x262c3e3478d8f1a 0x2b7e089889495bb 0xdd2570c98b0ee5 0x20743e54ae385ee))))) (q (q (q (q (w 0x2aca572c7570f97 0x2b940d04ab38232 0x1cec3f2854a95cf 0x1f403c884c8e77) (w 0x2ba634185fe8fcb 0x1d524c8c991033d 0x1c9c0024aeb93d6 0x9944b847278e52)) (q (w 0x1dda394c6cd141e 0x2bb63ab8777903a 0x2aaa577c4070e2d 0x9645644aab8cd6) (w 0x2bce03b885a95e3 0x10ba57ac155033d 0x40c0cd4af7847a 0x2bee1f9838495f3))) (q (q (w 0x22aa57ec6f10e2d 0x1e341b44aff82a6 0x12a622084a89603 0x119c3014b038aae) (w 0xbfc1cf83e6960b 0x2c2608a81a0960f 0x2c2e13286390579 0x1d163a287970705)) (q (w 0x67a3cbc0b701d5 0x54c4584ae595ca 0x2c3e1a680ea961b 0x1b22588c1030aad) (w 0x104c38e4b1386be 0x27462c489d0962b 0x39258bc83d0ee1 0xe741f14b198636)))) (q (q (q (w 0x2c5637c8b149637 0x1bb206bc31b01ad 0xf3456846ed8da2 0x2c7617b83e695a3) (w 0xf961f282d707d5 0xd9a1f5c58f0ddd 0x18645524b1f93be 0x13cc3594aa58c36)) (q (w 0xc6c06c4b218d72 0x2c9657681a09647 0x2b42593c07d057d 0x2ca621b8433067a) (w 0x1baa595c113111d 0x192c3744b2d8b02 0x2cc62ba86ea965f 0x1c3436282ef06e5))) (q (q (w 0xcfc21b4b3385ea 0x2cde29c84c2966b 0x2ce60df81c1142d 0xc0a59dcaeb0331) (w 0x2cb259ec34b0d3e 0x190c3744b3f8d9e 0x24003818a9683 0x2a0e54184b09687)) (q (w 0x1fe25a2c6d11661 0x5fc49e4a6794ce 0x10e41778370968f 0x2d2e20387189693) (w 0x2d3603e807710ad 0xb725a7c1531165 0x6621e1c3c307a6 0xd2c16e4b518eb6))))))) (q (q (q (q (q (q (w 0x7d42d981d496a7 0xd2c21c4b5583da 0xd64144837296af 0x93421c4b5985ae) (w 0x17402f838e96b7 0x3e401b893c96bb 0x2d7e1ab8375158a 0x27f25b0c5370995)) (q (w 0x190c3774b638b16 0x2d9e2f2861e96cb 0x74a5b4c3190565 0x1440db4b6b8b36) (w 0xe345ae8b6896db 0x15960bc8565071e 0x4745b4c3bd06d5 0x10e420183c296df))) (q (q (w 0xf0c54a4b71886e 0x2dc41a5833f05ba 0x2dc619f8ad0952b 0x178a5abc3cd16ad) (w 0x2dd62e08b738a5a 0x1ff23fcc8270ff1 0x7040ec48278fe6 0x10e41a589b88383)) (q (w 0x20744024b778866 0x2de629485e0900b 0x20025bdc5b30bb9 0x195c4a04801962e) (w 0xc440ba82b2962f 0x29b25bec38b071a 0x31c53d4b7f8126 0x8140df81bd018a)))) (q (q (q (w 0x1892102c2210406 0x1a2c38a4b8188e2 0x1c5c30b838a9707 0x1e445b74617880e) (w 0xa340a3838e96df 0x1fee40e87fa970b 0x2e1e0db802b0365 0xddc1ba83991639)) (q (w 0x2e262c78b64963b 0xdd25c5c311086d 0x100c5a94b8d8d8a 0x2d4e219843907fa) (w 0xe9a5c7c3fd05b9 0x101c1c54b91838e 0x2e562b585629727 0x2e5e015802d06e1))) (q (q (w 0x2e6631d8631128d 0xc641c4805b0561 0x2e7633b870c9737 0x257a5cfc577036d) (w 0x2e8e4a98ba18a7a 0x1882518c3131461 0xd645184ba580a6 0xdee21c837506f6)) (q (w 0x180a5d3c1370aa9 0x1b0c38b4ba9805e 0x2cd64c48b349757 0x2eb635f86c706e5) (w 0x2ebe2f2868f0c49 0xdda5d8c68f0e29 0x2e9a5d9c6bf0d8e 0x14dc35c4ba78dba))))) (q (q (q (q (w 0x1cd40024bb58c9a 0x7740548b388e6b 0x1812054c22103b2 0x1ec2584bb785ea) (w 0x2eee1f684329773 0x2ef62018b8b0715 0xe3a577c6bd15dd 0x100c5684bbf855e)) (q (w 0x18425e0c439086e 0x33c10c4bc388ea 0x1a5c34782b2978b 0x28f25e3c7170716) (w 0xb6c1f34a3d882e 0x1b6c14283769793 0x2f3618e838a9797 0x2f3e37884170e2e))) (q (q (w 0xd5c4c18319071d 0x2f4e37a82dd17a3 0x642571cae306ed 0x1b220c8c009000e) (w 0x1ee43db4bd5873e 0x2f5e18883908f6f 0x3ba5ecca3d1305 0x11d43074bdb8a76)) (q (w 0x2f7e17d871097bb 0x29f25f0c4071305 0x1c5a5e7c357179e 0x1b443754be39556) (w 0x14dc32284c897cb 0x2cee59d854a97cf 0x2fa6028805701c9 0x6643ac88270be5)))) (q (q (q (w 0x340c64827843e 0x26e421b418d831e 0x1c0a0418f8482 0x16c1c54beb801a) (w 0x2fbe2de855297db 0xb725f8c3171555 0xfa25f9c3d5078a 0x1c5a5fac2d505b6)) (q (w 0x179430e4bf78d8a 0x100c5eb843697f3 0x2fee19f8bf297af 0x17725fec02f0aa9) (w 0x122c5f34bff8b3e 0x1c6434b8aaa8917 0xedc44e4c018e36 0xfb438c4c0392ee))) (q (q (w 0xd5c0b889e6980b 0x2c544ea8c00980f 0x2dc45a949d58d1e 0x1b0c3024b719782) (w 0xb7420987189783 0x19943864c099556 0x10cc1ba837b0d8a 0x111c4b8437b87a2)) (q (w 0xbe41444c0b929a 0x15c5914c0d8066 0x35e02b80d69647 0x125a24dc43d0935) (w 0x10fc2f34497887a 0x125621e84948bcf 0x11a2237c43b08dd 0x10ec23544698876)))))) (q (q (q (q (q (w 0x11b621d846c88d7 0x12624d2c5731349 0x19943444499887a 0x303e3688ac48d13) (w 0x29fa394c6cb0e51 0x1c245834a7f8da2 0x30462b88ba6960f 0x19ca33ac6610ce9)) (q (w 0x96c14e46738cc2 0x9b612c826c853b 0x9ba346c6630d19 0x964138426f84b2) (w 0x274e36b89d284e3 0x29c2609c57313ed 0x1b4c5744a718db2 0x2c1636c8b0495d3))) (q (q (w 0x2bea60ac62b17b9 0xf6c5994c1782c2 0xb6616c8a9e9667 0x26624ffc6bd13fd) (w 0x44c413499989ba 0x1cce3998004904f 0x12395c72b0009 0x1ce401340058e62)) (q (w 0x9e39f80268e63 0x12a39cc7430095 0x1dec169404b8e8e 0xb4e3bf82d28e7f) (w 0xe5a3a1c7a1072d 0x1e941cb47478f46 0x1dee3e884cc872f 0x13323bfc7d30999)))) (q (q (q (w 0x1f6426647a18fae 0x1e8e3ed84ec899b 0x1ce2276c7dd09d9 0x20f43a14739907a) (w 0x1cc641b87308e87 0x1e8a3a3c8370e8d 0x20743a647a3906e 0x12e40e804a8e9b)) (q (w 0x1d923acc7f30eb1 0x1ee43b147658fe6 0x9e3dc80268ec7 0x204a1cbc7b9072d) (w 0x20bc39f47a5905e 0x1dee417877a8e7f 0x1caa3dcc8311019 0x20c43bf472b9062))) (q (q (w 0x1da640f87688eff 0x1ef23b6c81f0ed9 0x205c3df47bd903e 0x1640b80048f7f) (w 0x1cca169c81705a5 0x1fc43d047338fe2 0x1d2e3d5874a8f43 0x4a26bc4d70025)) (q (w 0x2324009443b8876 0x1f4649d80128f57 0x4a21ec43d0025 0x1344009443f887e) (w 0x137626e801289a3 0x4a3e9c8e10025 0x24c400947d7926e 0x1f6e49980128fb3))))) (q (q (q (q (w 0x4a3eec91d0025 0x24d400947f1927e 0x203648580128fe7 0x4a409c9390025) (w 0x23dc009481790e6 0x207e42a8012903b 0x137a009c8930025 0x2c26f40118022)) (q (w 0x3e00784de8017 0xe4226fc6d71665 0x134c4cc482f9586 0x20de13283689063) (w 0xfcc4ce89f9084d 0x215613285f6907b 0x2fba439c26506c9 0x21c24548938daa))) (q (q (w 0xecc1da88a29193 0x18ec31b894491c3 0x193422d84ca91ef 0x28cc439490b8a6e) (w 0x3c008893c923b 0x17c2498c97b0016 0x117c26549339316 0x10ea49ac64d0a6e)) (q (w 0x24f249bc17502d6 0x267249cc17502d6 0xa9c310493b87e6 0xd6433d83e6927f) (w 0x2ecc1b883770bfe 0x25ee327827b0db6 0x266633c85310d61 0xdd24fcc2ff0e1d)))) (q (q (q (w 0x1b1437c8ae307ce 0x28ae5158366953f 0x2b0e13d835b06ed 0x285a599ca3d0719) (w 0x17cc33082e709d2 0x11d44804c198be2 0x1a3c3594c1b91f2 0xc7c20e4c1d8c8e)) (q (w 0x307e3788a750e32 0x111405585210f45 0x1e822d6c66f0b5a 0xdda3d1c5d10b9e) (w 0x308e1ab8c2184f2 0x309648986351219 0x309e4a886351281 0x176a54fc6bd153d))) (q (q (w 0x18d447f4c298a52 0x18d44a64c2b91f2 0xecc41e4c2d92e2 0x19ec1518aaa907b) (w 0x1a3c60e87170c3e 0x187a617c64f0bca 0x2fc2618c68f054e 0x10cc38c871b05e2)) (q (w 0x10da5f8c40d086e 0x2fcc5fd8c338816 0xcf41a48b8e97f7 0x10ca5c7c4390866) (w 0x2fa41c74bfb97f6 0x30d601b837297d3 0xb745accb5906b2 0x10e421984df0626)))))))) (q (q (q (q (q (q (q (w 0x1eec2284c3786f6 0xdc460681f49873 0x150429f8a789877 0x30f6089854a94f3) (w 0x152a573cae70961 0x31060d08c3f95d6 0x1baa621ca3306cd 0x29ea622c6cf0ade)) (q (w 0x1c62623c291052e 0x1b5c61b4c498de2 0xbec1444c3787a2 0x1b141b98375006e) (w 0xaea01bc7110e1e 0x2d641ba4c4b851a 0xcf416e4b5986b2 0x52c39643498692))) (q (q (w 0x3de07b81c2989b 0x18320e1c10f0341 0xd645c84c4f852a 0x96c12c82ba98a3) (w 0x2a163798a8498a7 0x7141ad817d0201 0x143a841c58252 0x52c1c0416782ce)) (q (w 0x101c20688aa98ab 0x4240a4819a98af 0x316e4c7838098b3 0x1c3a4cac1511329) (w 0x10346244c5d8dea 0x13e401d846a98bf 0x318e14a860e98c3 0x1cca632c4810ac1)))) (q (q (q (w 0x443ee4c67820a 0x12c2634c00b001e 0xe0a635c07d088e 0x103421a4c6d8526) (w 0x9642f888d098df 0x31360aa8c4c98e3 0xe02639c1851159 0xb4c3d44c7582a2)) (q (w 0x11aa1fdc39507f6 0x7d42ab84fb006a 0x269a3d4c6dd0276 0x60c49e49a78dba) (w 0x61c5a34c7782fa 0x31e633f89f4968f 0x312263dc67f1311 0x8d46374c7d8832))) (q (q (w 0x1dec405867498ff 0x1cfc3c24c818cc2 0x1dec3ef4335866a 0x114439a87c08f0b) (w 0xd5c1ba47df8046 0x32163478a749907 0x101c21883cd1801 0x3226183837e990f)) (q (w 0x322e12d82590579 0x3236337844d0fed 0x183a647c23d18dd 0xc143064c91808e) (w 0x1fec41443058612 0x29e2649c6e30be2 0x182a226c54b089a 0x101c2184c958a1e))))) (q (q (q (q (w 0x32460228c90992f 0x1fdc64cc8230dc5 0x1d6441586e29937 0x67c3ad882c993b) (w 0x1a3c57e4c9f8dc6 0x19963328c7a9943 0xaf263dc68f0d71 0x20943714ca380fa)) (q (w 0x32961ab838e904b 0x329e3bb88290dc5 0x1c3a654c3570715 0xf44655c3790d8a) (w 0x13ac2f74cad8dae 0x32ae36b8caa995f 0x256a658c68f0e35 0x121c30e4cb38dba))) (q (q (w 0x12ba65ac68f0c8a 0xec21d4cb780fa 0x32ee03e81a09973 0xaf257ac06915e9) (w 0x3c3eb4cbd8042 0xb0265fc00b0022 0x32ca660c26700e2 0x1d640cd4cb38dae)) (q (w 0x68457682c09987 0x331e3e6882a998b 0xb72664c68f0c45 0x6141c94ccb867e) (w 0x24ae4958c68999b 0x1fda634cc9d0341 0xafa667c4e309ce 0x19842f74cd1994e)))) (q (q (q (w 0x33560a8838299a7 0x20a266bc69514e9 0x336e3718cd9900a 0x31e636b83db18f1) (w 0x19ca66ec0110879 0x1e02407c7a1101e 0x187a66fc3270656 0x3002670c693055a)) (q (w 0x321e2038c870696 0x44005800f0fe5 0x2624600496392c6 0x3396201843099c7) (w 0x2eaa673c4870ad1 0x3324673861d1736 0x130a5d5c4870d1e 0x28f438c4ce788aa))) (q (q (w 0xafa674c6f118f2 0x1f2c2584ceb9002 0x26245f14ced8eae 0xaf25f1c34b067e) (w 0xa54677c5f315c2 0xf3c09d8c8299e3 0xa5415e4cf38dba 0x2eae3228baa99eb)) (q (w 0xe1267bc6c506e5 0xd4c57b49919322 0x313c286860e95ef 0x2c82286c2950c5a) (w 0x2f8c67cc6450d1e 0x265445e4cfb8d1e 0x33fe24384c899fb 0x279a680c52f1261)))))) (q (q (q (q (q (w 0x13dc2354d03830a 0x4ac682c5530aaa 0x1bd43864d078012 0x29d418f8c089a13) (w 0x340a685cc791892 0x1bc43644d0386ae 0x29d43338ce89a1b 0x344634986229a1f)) (q (w 0xb7453e867f0e19 0x158402e81889a27 0x11042564d158ac6 0x34660078cb89a2f) (w 0x187268dc00b08d5 0x202268ec7150d86 0x106c6004d1f8f3e 0x348e1ec8ad31a43))) (q (q (w 0xafc537ca6f084d 0x322c57085f29a4b 0x5444c84ae184b2 0x33ac3074d2787e6) (w 0x65a675c62d052a 0x2bb40cf4d298eb2 0xe3a695c2bf15db 0x44c4ca4d2d8566)) (q (w 0x332e1a58cca9a5f 0x199e333866b0e29 0xdda335cc791311 0x1a7438d4d318d8a) (w 0xf3456889891a67 0x34de23885689a6b 0xd4c21c4d39828e 0x12042448cdc9a77)))) (q (q (q (w 0xde460681ec99bb 0x34fe095843c9a7b 0x131a6a0c4590995 0xac2517ca2f08de) (w 0x350e310861d063a 0x13022f3c6690bcd 0x1302334c4c9005e 0x4ac2aa4d4588de)) (q (w 0x30d661a83749a8f 0x1b9a6a4c68b0c19 0x61c2b34d4b8cae 0x1d6c4044d4d8912) (w 0x354634a8aa89a9f 0x354e33e85c71341 0x355609d8ad306e9 0xde2539c65714e5))) (q (q (w 0x54445a4d578a9a 0x11fe3e1847e9ab3 0x17ba3e1c4731929 0xe02222c4450cde) (w 0x356e0a88c9587e6 0xe0a6aec4f908d5 0x1ccc6268d5f8536 0x182a6b0c7810efa)) (q (w 0x1a326b1c50b0a0e 0x105c1c54815902a 0x3b401480ea9acb 0x35a614f838a9acf) (w 0x30c26b5c2eb04d9 0x54457d4c318c8e 0x113c08b854a95f7 0x1874552861e9adb))))) (q (q (q (q (w 0x35be28a8496954b 0x3f40ea46158c2a 0x35ce2be86ea9ae3 0x3ac07680290185) (w 0x35d629285e08187 0x2d226bbc6cf0aa9 0xdea5a4c989079a 0x163c4f8437b8dae)) (q (w 0x1b4c33b870a9af3 0x2826bec6f31af7 0x6cc0db8145001a 0x101c5fd4b87970e) (w 0x35fe2c786ea97f7 0x2f8a6c0c67b1311 0x111c2564d838d1e 0x361e2bb89a29b0b))) (q (q (w 0x1aea5d2c0511749 0x1b343754d898cf2 0x6d26c6c58f1b17 0x158a6c7c38f00a2) (w 0x1a8c4fa4d9182f2 0x2bf434b8bf30862 0x365633f87109b27 0x17c18e861b0565)) (q (w 0x366604581b89b2f 0x10ca328c6511535 0x23aa6cdcb571312 0x18726cec8e30c5e) (w 0x2b8c1444d9f8d1e 0x1b741ba4da186ee 0x19ec14085fe9b47 0x369e2f285fe9b4b)))) (q (q (q (w 0x30525e6c31f1799 0x260a6d4c38b051a 0x364a5f6c35717da 0x111c61e466b8cd6) (w 0x1a745fb8b92987b 0x16c1594dab855a 0x2e4c1c68bcd1b5b 0xe426d7c40715de)) (q (w 0x1b345974db1851a 0xf5c2e489be965f 0x36d61758c809b67 0x36de2ae87ef0c15) (w 0x1f526dcc6570dd1 0x11042a74dbb8ed2 0x1c6c18b83c29b7b 0x2ac411a840d0866))) (q (q (w 0x1c645e68aaa862f 0x10c2558ca3d0e36 0x116c2a74dbf867e 0x182a6e1c57f1b83) (w 0xc441594dc59496 0x37263e284ae9b8f 0x1aea6e5c5bd0e21 0xf645654dcd8a6e)) (q (w 0x373e29285da9597 0x15cc6e8c5370bc1 0x375612d837e9ba7 0x10e421983a11461) (w 0x37664c788209baf 0xd9c661ccc30f25 0x153c01c85529bb7 0x377e61f819a9bbb))))))) (q (q (q (q (q (q (w 0x1c626f0c2530bb9 0x91c2ee43a18742 0x379632b86149bc7 0x32e2536c09114d9) (w 0x379e1b8837506b6 0x1ba26f4c1110335 0x1a5c38d4deb8c4e 0x1c6c19082189bdb)) (q (w 0x27062c189c09bdf 0x1b8a6f8c21f1329 0x15cc2ed4df39042 0x14ec2ef4df58a6e) (w 0x37e62bb85629bef 0x18726fdc0931269 0xdc26fec69b0906 0x1a5438d4dff84f6))) (q (q (w 0x2e763698b9c9c03 0x6ca701cdd706e1 0x4741b34e0584a6 0x382636d8ac29c0f) (w 0x350a705c5830365 0xa1a706c4870bca 0xf5c3884e0f85f6 0x384e34d86249c23)) (q (w 0x177270ac5770bb9 0x155270bc2530b06 0x14dc3344e1988b6 0x1b546d94e1b890e) (w 0x35163348d449b67 0x1b4c37883d50e19 0x1bc452e4e1d8d06 0x38862e289be9c3f)))) (q (q (q (w 0x1ffa711c52b0bc1 0x13dc2aa4e258e82 0x1b3c3754e278aa6 0xe82715c5891c53) (w 0xfb421b43a1874a 0x201c3e68abc874b 0x38b63e684ac900f 0x1542717c24d0bbd)) (q (w 0x8fc2f04e318b76 0x158402e85629c67 0x38de24785669c6b 0x1c4a71cc57513e1) (w 0x15d43774e3b876a 0x38fe2ba86e69c7b 0x17946cf4e418d96 0x391611b85dc9c87))) (q (q (w 0x1ba435f868f1549 0x19643744aa58c86 0x11aa724c6d11c8f 0x67a725c6770cfa) (w 0x1b6470c4e4d80f2 0x393e24785689c33 0x10d2728c3bd06cd 0x18ec3714e538d46)) (q (w 0x395e2df85dc9cab 0x10d272cc5bb0bb9 0xf445044e5b8d52 0x1b4c33b899e9cbb) (w 0x397e31b86e2933f 0x10da684c6771a11 0xc4c35b4e619312 0x38de0bb8e369cc7))))) (q (q (q (q (w 0x7c24fbc17713ed 0x1772732c2470b8a 0x1672733c2470b8a 0x14c42ed4e698dee) (w 0x144e289871a9cd7 0x1782241c4830981 0x19643774e6d84a6 0x39c63e487b09cdf)) (q (w 0x27f2739c3b506c9 0x1bc45ce4e758af2 0x39e605c80ee9cef 0x1ae273dc69515f9) (w 0x116c2604e7d8a4e 0x39fe24085270c9a 0x197a740c6990d65 0x1a5435c4e83856e))) (q (q (w 0x3a1e24b85609d0b 0x3a2609b85710aa5 0x3862745c6f11695 0x21c0db4e8d824e) (w 0x5d46c74e8f82ea 0x3a4633d86009b1f 0x1a324f6c6d313d9 0x1b1438c4e93861a)) (q (w 0xe4274ac41913ce 0x1b542a74e97880e 0x16f44d04e998b7a 0x3a76153838e9d37) (w 0x3a7e09b86dd06ed 0x3a8601780390369 0xdda751c31f05b9 0x3732752c3570db6)))) (q (q (q (w 0xa1a753c67b068e 0xa343094ea985f2 0x3ab633d85fe9d57 0x3542757c4190725) (w 0x1f6a6a8c4cf0a52 0x255c007800b0022 0x31462098c5092af 0x3ac609281330fb5)) (q (w 0x3ace091812d0fb5 0x3ad62e180b903dd 0x3ade13d835906e5 0xb32501c3371405) (w 0x126a75cc2a30676 0x1304265851500a6 0xe42a6846e9d77 0x3af601d82868a9b))) (q (q (w 0xdbc16783110595 0xc3414e4ebf94fa 0x24fa760c60b0c1e 0x9046374ec38bca) (w 0x3b161208bf098df 0x2c0078011102d 0x4ac39b4ec79102 0x29462d88a509d93)) (q (w 0xb72765ca3d15f9 0x1c3c38582ff0732 0x37a610f8de89d9b 0x6e26e0c6d91b81) (w 0x159a767c09b0b0e 0x3b0a768c1790aee 0x16ec4f94ec38c82 0x58c636826e93e7)))))) (q (q (q (q (q (w 0x1e043be87330ed2 0xb5416d83e29da7 0x3b561ad87aa87c7 0x1eaa739c2591ce5) (w 0x3b5e04280911586 0x157276ccc9d0335 0x1fbe23a8c150fde 0x233276dc1331795)) (q (w 0x2cfc4678edd8a7a 0x3b863688edf9662 0x35fa6b4c4031ad1 0x96c5ee4ee38da2) (w 0x3b962bd88ca97bb 0x328e12c825b1945 0x308636e813d1841 0x964773c4470be5))) (q (q (w 0x3bae38f88d69dd3 0x235a776c6170565 0x4cc3d54eef8dc6 0xac1654ef1824a) (w 0x100c51d4ef384f2 0x2d9e1568b669477 0x2ed26b2c2ad1ac9 0x2d4a77acd830d1e)) (q (w 0x9440764b5384a6 0x19dc4684ef78a76 0x3bee2f988d09df3 0x235438f8b53118d) (w 0x3bf603b81a096a7 0x235438f8ce911b1 0x231a674cee111ae 0x2e72674cce9190e)))) (q (q (q (w 0xb740428b590746 0x137c1898177036e 0xdec21c84331de2 0x1b5c46a83d104a6) (w 0x3c0633e89f49dff 0x2342781cd7311ad 0x18dc46588d31c1a 0x189c460863b0c62)) (q (w 0x9ec33b8da69c1b 0x18d431788d111a6 0x307a782c6270dae 0x132c0b98de70792) (w 0x232c04d8537036a 0x1b5c3138e0d1e0a 0x33a477f8e351de2 0x37541f68c489c1b))) (q (q (w 0x3c1e4c78df29dff 0x33a44628e0d1dfe 0x1e6c402860c9c1b 0x1b5c7068f029e13) (w 0x3c0e77488cc9c1b 0x51c0b089b71149 0x1b8c6ec8382936f 0x2f72786c25b1e17)) (q (w 0x191c46588d319b6 0x322a787c6270cb6 0x20b44db877900c2 0x3c4646086e31e1a) (w 0x383446786271e1e 0x27c446b8ce9118a 0x383478888ce9e1f 0x27c446b8ce9118a))))) (q (q (q (q (w 0x8ec77881b29e23 0x5844db88a5010a 0x26de67488c5028e 0x235c6748f0d1189) (w 0x233c78889b713e2 0x3bc46f349b79c1a 0x3ae446484cb14fa 0x232c46985370136)) (q (w 0x1b5c46a86350c52 0x26dc78789f111ae 0x2eb404d8ebe9c1b 0x3c142ff88cb1766) (w 0x9ec36b88d50cee 0x27c446b8e0d11a2 0x379a706c9b71e1e 0x3bc42fe869314fa))) (q (q (w 0x179446486770d62 0x232c46988d10a6e 0x230431d86310c6e 0x235478789b71c1a) (w 0x26de4f888d70dae 0x2c00780110f55 0x233c2c18edc9c1b 0x22924dbc9b70aee)) (q (w 0x44c0cd81511a16 0x1bc452e8889045a 0x3bfc3ce875911aa 0x33a446289b710d2) (w 0x14dc2de85da9d7f 0x3afc4668f0f8afe 0x3c1431d88c09d7f 0x1b8c75f88cb1e0b)))) (q (q (q (w 0x231477f898f1042 0x9045dd4ebf99d2 0x5443cf88a51baa 0x23143718f0d105a) (w 0xf444db886919d2 0x232a5ddcebf118e 0x3c465dd8f051e1e 0x19fc2188ea30d71)) (q (w 0x18dc4608a030a6e 0x3c14465862711aa 0x1bd41e887111776 0x3afc46386d7144e) (w 0x231c1e887111df2 0xcfc6e64a279d7e 0x1bd42ff828105ba 0x235433b870d0d86))) (q (q (w 0x3afc46383d10dae 0x2eec78288cb0c4e 0xfb44ca88a49d47 0x2824218821d0482) (w 0x234431b88c1069e 0x171444481131d46 0x2eec78888cd144e 0x231475f88c707a2)) (q (w 0x26de4db886919d2 0x235a513c1590705 0x26de36b89b71dbe 0x234a5ddc1591e19) (w 0x1b446b94ea38c62 0x3b7e345871a9d7f 0x10da77cc4f908d1 0x24cc3b94f0584a6))))))))) (q (q (q (q (q (q (q (q (w 0x289e12d8a269267 0x34de3458d370c25 0x1c6a788cd490e35 0x3baa69bc25b1a6e) (w 0x3c4e4db88d91dc2 0x1ec0d8824f1095 0xe0c645814700c2 0x231c12d879f0ef2)) (q (w 0x93e67488c51e26 0x235469a82531b35 0x3b5a69acf13118e 0x3adc16e4ed79de2) (w 0xa8c33d8f1595a2 0x179413d82c70bfe 0x2344460834f0db6 0x235431386350c76))) (q (q (w 0x3c4c4638ee111ae 0xb1c1518f149e2f 0x231c46a834f0cf6 0x1b6c13d85ff1e26) (w 0x2304320c6410bca 0x1b8c41687791946 0x235c78b8d3510d2 0x2e5c76a4f159dc2)) (q (w 0xaa41518ad106e6 0x231c46a82c7059e 0x10c44634ed59e26 0x33c04f4f199e26) (w 0x3ae4311832300a6 0x3c6456882a30d26 0xd3c3238ed504f2 0x234477488cd0dba)))) (q (q (q (w 0x328c1f688c11e2a 0x1de44c588a51baa 0x20b441181510f3e 0x127478b86e31e1a) (w 0x21a478988c711aa 0x231477088d71a6a 0xa8c688432399d2 0x34d60a385689a23)) (q (w 0x18745d682731575 0x19046888ad10d1e 0x121c4db88d5069e 0x232c3248f13118e) (w 0x32d44654d118646 0x1845704eb98646 0x14dc2608be70882 0x179446886370ae6))) (q (q (w 0x344446086451d72 0x235c19188cb090e 0x2eec46243239dc2 0x2f9e77088d719d2) (w 0x1840db85871db9 0x1de44528c8b0472 0x3c34416814702c2 0x235c67488c50dc6)) (q (w 0x231c5f388691dc2 0xc8c46788c11e26 0x262c09b8f029a23 0x1b8c4168823049e) (w 0x2f9c4348d111196 0x3b8446b88c10c6e 0x17944688323119e 0x9cc3478aba9a23))))) (q (q (q (q (w 0x34441a786471daa 0x26dc46a86bf0bca 0x2aa2688cf13118e 0x23543478cf90a6e) (w 0x3c4c463834f136e 0xe92320c6410c8e 0x1e7c4528dd50472 0x3c34434882d02c2)) (q (w 0x232c78b8be70dc6 0x33a4462834f0c82 0x3c4c4638ee111ae 0x3b721d2c323119e) (w 0x20b41278641826e 0x3c5c5f386e310d2 0xc8c4678ee111ae 0x12e40438d4299f3))) (q (q (w 0x8e432081b30362 0x5840ac88a510d2 0x20b43cf8383028e 0x231c67488c504b6) (w 0x344419188cf1e26 0x230467c88cb0c8a 0x3bd44684323874a 0x3b8446b88d51cbe)) (q (w 0x33e44658f13118e 0xc8e19183a51182 0xe9636d83c11d6d 0x3b5a67cc22b0341) (w 0x294a688c6db010a 0xac0d087ab043a 0x1eaa529c0610206 0x1b6c5618bb31752)))) (q (q (q (w 0x193c16382cf00a2 0x231c46a83a51406 0x294a561c27b1e26 0x54441688a50eb6) (w 0x33a44628f0d0dc6 0x235c01587ab01f2 0x19b43834a539dc2 0x1d5422088350c02)) (q (w 0x212c11581a11882 0x294c31788cb0132 0xdcc44483a90b56 0xd6c09588cd0252) (w 0x2b0c081802b0f56 0xad443483190636 0xb1c03080511a22 0xe94501864f059e))) (q (q (w 0x235c67488d504f6 0x231c4db88d91dc2 0x1b6c19188d31e26 0x10bc11e884a8f57) (w 0x314c645832500ee 0x54441688a50ef2 0x3c4c4638f0d0dc6 0x234c3188ce9118a)) (q (w 0x10be77088d70646 0x1dc425823d1789 0x2b4445287791916 0x10bc0a38151105a) (w 0x231c46a8f0d0dc6 0x18c467488c51e26 0x3b8446b832311a6 0x2292217c7ab1182)))))) (q (q (q (q (q (w 0x23140b0864114aa 0x51c78988c719d2 0x6d41278ee48c83 0x18c43bc8c8b00c2) (w 0x3b8446b832311a6 0x212e2bd89f6849f 0x16ac2a584a11196 0x3bc409788cd1112)) (q (w 0x233c1278103026e 0x322c30780610c82 0x20843bc89eb1496 0x1b8c0a3882d1046) (w 0x26dc46c825b1e1a 0x23043188ce9118a 0x235c19188d30f56 0x3c1c6ea424f9dc2))) (q (q (w 0x93c434842f07da 0x23043188ce9118a 0x235c19188d30f56 0x51c69b424f9dc2) (w 0x292c6ea838307da 0x96c41688210f3e 0x23443148be7119e 0x3b8446b832311a6)) (q (w 0x1b8c1278ce9118a 0x234c12788d10c52 0x93e77088d70646 0x366c5ab8b3515a1) (w 0x21a446a82530647 0x93e78988c7049e 0x2222217c9c50d19 0x40c098836b077a)))) (q (q (q (w 0x190612788c304b2 0x17cc2f8866f08a1 0x235a3d5c2590002 0x26de313863713a2) (w 0x1eac4db8ecf1181 0xda4090874f0f7e 0xef44638889048a 0x9640018001076a)) (q (w 0x64c4c5824f1186 0x232c4668a330c82 0x161c70c88d106ca 0x93c46182591196) (w 0x64668a330c82 0x1252001c40714c1 0x2302090c61f0a2a 0x1d3e786863b1412))) (q (q (w 0x235c3a781471c15 0x1d3e46382451c56 0x23145a98e2b11ad 0xea41de88890e9e) (w 0x19040008e7306ca 0x230c51988cd04b2 0x192c6384001849e 0xd9437486270e02)) (q (w 0x230c4c58a3304b2 0x230a320c6cf049e 0x314a3a7c24f1ce6 0x196c4608431064a) (w 0x1b8c4168779080e 0xea43a788c70c4e 0x96412788c306ca 0x15fc70c47ab9466))))) (q (q (q (q (w 0x1efc3808c708f7f 0xda41b281031316 0x93c46182591466 0x29924dbc8cd1196) (w 0x2304153893f0972 0x2344314863711a6 0x155c2a886bf0db2 0x24fc35f8552938b)) (q (w 0xa9c53284b7097e 0x18a431b88d31182 0x16fc4e2845b11a2 0x40c3a788c7136e) (w 0x28cc1b481111112 0x1eac12788c304b2 0x233432088d71196 0x125225fc00110d2))) (q (q (w 0x187c1668691174a 0x17941538ec3069e 0x18ec46988d11182 0x1274313862f0c6a) (w 0x7c46eb82ca8f57 0x1104256824d00c2 0x1b64761855708e2 0x48449f49b7854e)) (q (w 0x155c16686bf174a 0x23442f98441069e 0x127412c88d5136e 0x16fc15388d70f56) (w 0x2f7446088d30c8e 0x1de452587cd1946 0x1b8c41688211056 0x262c2ac84bf0f56)))) (q (q (q (w 0xea4081874f118e 0xda4088888906ca 0x28cc466864111ae 0x230c000886904b2) (w 0x110477d4121849e 0x9642c28d771c32 0x328c72388c0897f 0x235c36784bf1196)) (q (w 0xe0c3cd87771776 0x37aa25fc25b02b2 0x360460e45858d9e 0x234c468834f185e) (w 0x161446b862f0c6a 0x2a0446b458591aa 0x189c2c288c10c76 0x16fc12685e28b0b))) (q (q (w 0x232c320c5370afe 0x44444484bf0b0a 0x48446283690206 0x4434874f118e) (w 0x233412788c304b2 0x39f2000c98b1466 0x9d416741218d2a 0x161629b8a5a897f)) (q (w 0x187c29482a90929 0x1a3c6c186b90c3a 0x23442f2871f118e 0x18ec31a88d31182) (w 0x156446a88cb0c5e 0x116c46847ab8c4e 0x1a3c4698ebb0c52 0x3a8c46049b78c4e))))))) (q (q (q (q (q (q (w 0x26dc35c834f1b06 0x156446a871f118e 0x1eac29b8627119a 0x1b8c46687ab0afe) (w 0x234a3d5c0011046 0x29cc4658bdd1682 0x235c36780011006 0x2332000c8cd0f56)) (q (w 0x189c3d588d71502 0x16342c240018002 0x1eae1ae838a8b0b 0x2832000c53d0001) (w 0xea421849b78b1a 0x232c77488d0938b 0xfb419289c493a3 0x1d046ea8c5306ca))) (q (q (w 0x230c12c879f0ef2 0x171438749c5849e 0xd9408e83a91112 0x93c461825906d2) (w 0x28365198c9893ef 0x2922529c5c90e1d 0x233400088d90b06 0xe0c0b088a50a7a)) (q (w 0x1a5c5f948a584b6 0x229645288689493 0x295636a858317dd 0x1e6451983690206) (w 0x14f44668259114a 0x93c461800111b2 0x378446348a590d2 0x295409888890766)))) (q (q (q (w 0x16f42c1824f1186 0xbfc51e8c489587 0x1b5446a89bf1342 0x446c8b358b7a) (w 0x2294462853d119a 0x2d4e2bf85e2914b 0x2cd44624ba58a6e 0xd943c5898f144e)) (q (w 0x9642de89bf0752 0x236429e88cd0daa 0x229412788c30002 0x471e88ce8003) (w 0x3ba4712874e914b 0x233431386571196 0x236436688d10d9e 0x3ba23a7c8a50d96))) (q (q (w 0x15d446748a58c72 0x195c4e84a278002 0x289c37386270c96 0x27463a787910ff6) (w 0x27445788d7310d1 0x230c3a78001119e 0x3114466474f849e 0x4467874f13a3)) (q (w 0x289e32c8e3c8e9f 0x2b8259ac001119e 0x232c223863900fa 0x15f42bc88d110d2) (w 0x233c37486ef0d9a 0x15e659a88c10002 0x2b861278af11185 0x15f46b986c10ac9))))) (q (q (q (q (w 0x27144628ae110d2 0x232c45287ff0e82 0x192c32b864311a2 0x446785790c4e) (w 0x2cd4460874f118e 0x159600088cf13a2 0xda408e8e671111 0x230c36a88cd04b2)) (q (w 0x23547064579849e 0x235c31a8ee88c87 0x1594777474f8aca 0x18a465a88d2914b) (w 0x235c00088cf114a 0x208c3a788cb0aca 0x15e43c88a330ff6 0x233436988d10d7e))) (q (q (w 0x5b44f745798daa 0x5e41c188c4914b 0x4467825b028e 0x42b188ce9183) (w 0x22246b88e64938b 0x27dc08e86f50de6 0x40c1d48ac3119a 0x1e64519836906ca)) (q (w 0x15e44e281731182 0x230c00088cf04b2 0x44678577049e 0x230601d84688af3) (w 0xea446686d514a5 0x230c12c836515e2 0xf2c6ca49c5849e 0x17146248417147a)))) (q (q (q (w 0x277c4e249d191aa 0x274446286f11dfe 0x1aea4e2c57910d2 0x232a4e8c67d0a62) (w 0x3734309860d0946 0xc94347867f11a6 0xecc11681a113f6 0x23145a58a3d118e)) (q (w 0x1c541f6868b13c2 0x292c46a825b1892 0xda43c987590f16 0x21a44e288890222) (w 0x96412788c30af2 0x14ec2f044a38de2 0x2fba4fbc251138b 0x2334529c6d50ad6))) (q (q (w 0x9641b48af10206 0x93c4618001119e 0x235c506857910d2 0x128e25186270aca) (w 0x23622bcc3d70b95 0x159477544a38946 0x1a3c24b45658946 0x235e2b08e350e2a)) (q (w 0x2de429886430dee 0x15dc46ccdd30bc2 0x233c2b288c704a6 0x23644674a0d8002) (w 0xfb44f048d98002 0x96c5a58719118a 0x2b0e12788c304b2 0x1a3c2ff89e911a5)))))) (q (q (q (q (q (w 0x10d438d82f70d16 0x338c33d834b04b6 0x2b862b288c711aa 0xfb420389e11189) (w 0x2b0c35e86c315c2 0x292c3fd874f11a2 0x464578878b0f22 0x232c46c856b119a)) (q (w 0x233c12c825b1ba6 0x21a42b288c70002 0x612788c3141a 0x2784088824d1111) (w 0x96c1f68407118a 0x1d3e12788c304b2 0x1e2c35d8a4b13d1 0x190c1b285310d02))) (q (q (w 0x1a3c34a83bd11a6 0x338c38d88890d16 0x230c12c825b049a 0x1be466586f7049e) (w 0x21a4000874f0e32 0x231c46a84a3141a 0x13dc2a640018aca 0x96636589f4849f)) (q (w 0x370212dc1371d61 0x161c74644a38ada 0x159636e8e888a9b 0x242a321c57b1149) (w 0x1634464474f8afe 0x2226314860e90d3 0x3242452c6290c19 0xd4c64748c38c52)))) (q (q (q (w 0x231e36d8aca918b 0x3422464c6d91b85 0x16346fd48cb8da6 0x233e1258eb4919b) (w 0x3ada468c56d1cfd 0x16d441848d38db6 0x20f6111883c9063 0x324a46ac6f1153d)) (q (w 0x1b7468348d98c52 0x27862b98dce9217 0x31aa26dc4db1aa1 0x1b746aa49e98c72) (w 0xde36b8036941b 0x344a54fc2451529 0x18b46784ac38dae 0x2b863168c4e9597))) (q (q (w 0x36aa26ac4d519f5 0x1b5c3354af1882e 0x131c01c8a2e8cd7 0x18c431b8968945f) (w 0x40878c66966b 0x2eee0088d189753 0x21d25e2cb991b39 0x242253bcb4d14ee)) (q (w 0x1a6c38a4bdd98e6 0x28ac3714be78d7a 0x3cc6488a7a97df 0xda41b28307072a) (w 0x1d041bf83830576 0x414a879f0ef2 0xaec171836481e7 0xa543bc874101e6))))) (q (q (q (q (w 0x3cc00c836881e7 0x29e422840f38e82 0x427487d50f7a 0x1c9c29f8c3885c7) (w 0x128427482e30a8e 0x3cc3ff85f30be2 0x10c57086630a1a 0xa54316860f057a)) (q (w 0x9ac1b442e38002 0x12861a686ba860f 0x7d4004823703a9 0x7ce606828903e6) (w 0x151e37985b91459 0x1b2253dc659152d 0x14742574c398bce 0xda471285f2989f))) (q (q (w 0x177c29b859298a7 0xc243064c678bba 0xec2fd846a8613 0x11d430545fb9c4e) (w 0x31c60ac819c98d7 0x1704639c96d197d 0x3b346004c8b8b62 0x1c2c53a869705fe)) (q (w 0x25b466b8c8b137e 0x15fc2ed496d8de2 0x15dc4fb4c8b8a6e 0x324e020829c991f) (w 0x328e00680070289 0x32fe60a8d1f0705 0x9c2674c13d1a7d 0x4cc6cc42718ece)))) (q (q (q (w 0x5b409281b299e3 0x1fbe0a387ee99f7 0x341e2c182530371 0x155a684c34f0589) (w 0x4440f4d1188d6 0x217e42f800f0016 0x344e29885c30bbd 0x59268cc56b1d31)) (q (w 0x5961c0837f008a 0x34de0958e091215 0xe1269fc4870ac1 0x8fc1094d4382c2) (w 0x14cc295800a8427 0x355635f85569aa3 0x54c6bbc227033d 0x81600082049b03))) (q (q (w 0x2a259cc0011671 0x462340a98002 0x30660008c18988f 0x12393c0010e4d) (w 0x439540058002 0x29e60008a788e57 0x1cb239ac0010e69 0x4399472d8002)) (q (w 0x1e0600087808e67 0x1df23c1c0010f05 0x439f477d8002 0xb4e00082d28e7f) (w 0x59a226c0010899 0x450b41678002 0x337e0008cde942f 0x1f7a19ac0010669)))))))) (q (q (q (q (q (q (q (w 0x41fd47df8002 0x31360008c4c87f7 0x3b4a6b0c0011ac1 0x15c44b240018002) (w 0x162443c4d999106 0x24f22b7cd990ade 0x1e02091c123025a 0x99447345898e66)) (q (w 0x1ccc3b54d9992ba 0x1b347234d9b84de 0x1df43b6829c9b3b 0x1db639a84cc853b) (w 0x338a5adc3c316b5 0x2b82440cc791102 0x26744334cd999b2 0xfb4203840d10de))) (q (q (w 0x370e0bf85629b57 0xb1a524ca4915f9 0x225a6eac2cd005a 0x37ae08c8dd78222) (w 0x37ee12985770bc5 0xd941b380211b35 0xbfc17a84349c13 0x383614186009c17)) (q (w 0x389616a82db07c1 0xaa615484930c41 0xe441c6829f151d 0x2a3e51e871c8927) (w 0x1db2732c3b31c0d 0xac261476d8886 0xe9a733c45d0aa2 0xe02739c6c30d8e)))) (q (q (q (w 0x1d041b44e7d82b2 0x3a263718e7f905a 0x2672746c0530929 0x18f430f4ea39e0e) (w 0x3ad613282c09d63 0xa5475bcf0706fd 0x3e40dc4eb98c62 0xa541bf4ec3836e)) (q (w 0x3b4e11281a09d9f 0x3b5614a81510709 0x67276bc225033d 0xa5415f4edd8232) (w 0xe2c6d6838c9dc3 0x3b9609a8d069b5b 0x3ba63c987591bd1 0x178a775c1350371))) (q (q (w 0x29ac1b24eef84aa 0x11a2778c2650582 0x3af42fe4ef58072 0x49c0d94ebd8bfe) (w 0x2db602d8b6c9df7 0x39f277fc5bf0bbd 0x3772781c82d0f3e 0x152a786c5bd0daa)) (q (w 0x9e4165436386c6 0x1b041c54f138122 0x3c5e2238a889e2b 0x15a278cc4190e31) (w 0x1f41604f1b830a 0x2a34400860c9e3b 0x1dbe399876e9e3f 0x4646214ec19d82))))) (q (q (q (q (w 0x17bc56e84a69e43 0x3c8e4ef836495bb 0x3c8a02cc059092d 0x111c6204f2384ca) (w 0x3c9e1f68e7c9e4b 0x35ae2f98d6b0bdd 0x202a794c76b04d9 0x1ccc66f480b8e7e)) (q (w 0x98419582c09e57 0xcae3c2852284c3 0x1e16133844f0be5 0x12c2796c11917dd) (w 0xa4c3964f2f80fa 0x55c39a4f318efa 0x1041c14f33829a 0x17147084f3582b2))) (q (q (w 0x12ec25b86009c23 0x12ee29d86b6896f 0xb3c16286470569 0xc2c187860c9e6f) (w 0x5940028750861f 0x596327828a800b 0xaf23a8c4490a95 0x3b62079c26501e6)) (q (w 0xaca79cc22702a6 0x106410c80570636 0x37da18dc2371d5e 0x106438d4f3b847e) (w 0x22fc79fc68f1e7b 0xf4401b4f419236 0x16cc2e1892a9e87 0x3d1e02d8b929e8b)))) (q (q (q (w 0x30341268e0303d9 0x199c2f483cf06e2 0x3d261e884389c07 0x10ca7a5c71f1251) (w 0x31f44834f4d880e 0xdb27a7c8f31152 0x1e9a7a8c2650766 0x2072169c3bf05a6)) (q (w 0x204433a43bf8022 0x2c00783be8ceb 0x219470f8884877f 0x16346f147a790da) (w 0x2f663338bd89023 0x191470fc5370981 0x30ee1ec8c3a9ea7 0x23fa7aac24b1bed))) (q (q (w 0x22127abc907133e 0xe32440c86d1102 0x199c5e94f59880e 0xff420182dc97a7) (w 0x32f27adc667071a 0x841604cbd8032 0x37dc42b40198032 0x3d7e194877c9ebb)) (q (w 0x18127b0c2531e91 0x18f47214f638d06 0x223c1eb89089c87 0x3b2e3338eca9ecb) (w 0x1f5251ec6671479 0x3d7a7b3c5a70b42 0x17144cf432d865a 0x3da61d783649ebf)))))) (q (q (q (q (q (w 0x3dae08f826306d1 0x39827b6c2530871 0x16346e84e618cce 0x20462e288109edf) (w 0x3aa630280331d51 0x3dc64898e8b1249 0x3dba7b9c4e90ce5 0x1a3c7584f75848e)) (q (w 0xa543084eb18bca 0x3de60ba87f09eef 0x16c42e08cd7077d 0x17f21dfc6671eae) (w 0x1a7453a4f578d86 0x17f27beca7d1ef7 0x3df44934f7f8c7a 0x199c36b89cd137e))) (q (q (w 0x3dfe2f28f7e9efb 0xb724c4c6671311 0x199c4dc42dd8cce 0x20be333882e9373) (w 0xf2a55dc6671575 0x199c56943cb8cce 0x2b463338ad095a7 0x2aa21e1c6670785)) (q (w 0x199c5bb4aa98cce 0x275633389d496ef 0x28c25b8c66716e1 0x199c0c74a318cce) (w 0x2fce3338bf2831f 0x302253ec66714f9 0x199c5e74c098cce 0x2ca63338b28979f)))) (q (q (q (w 0x2a599c6671665 0x199c61b400b8cce 0x2e3e3338b8e986f 0x3a1a4c6670691) (w 0x199c008400f8cce 0x342e3338d0a8023 0x2b0a5f1c66717c5 0x199c6714ac38cce)) (q (w 0x348e3338d2299c7 0x283268dc6671a35 0x199c5a44a0d8cce 0x19ae333866a9693) (w 0x332a6c9c6671b25 0x199c1914ccb8cce 0x360e3338d828647 0x2a525fdc66717f5))) (q (q (w 0x199c66e4a958cce 0x2ac63338ab099bb 0x2a7a18bc667062d 0x199c7664a9f8cce) (w 0x280e3338a029d9b 0x2eea6a8c6671aa1 0x199c2494bbb8cce 0x2d6e3338b5a8927)) (q (w 0x2b1a547c667151d 0x199c5244ac78cce 0x29260b487f08ccf 0x3e06129824110cd) (w 0xd5c2038bbd1b59 0x10dc3628b7c977b 0x2c40e4b7d9696 0x223c60388869f07))))) (q (q (q (q (w 0x3e1e1f887809f0b 0x3e2600580111019 0x274c7c5ca3d0e31 0x37dc4284f8d8de2) (w 0x3e4600887f09f1f 0x204a7c9c69b14e9 0x3e560058011001e 0x31247cbc41b1811)) (q (w 0x9544e24f9993a6 0x3e763238cc89f37 0x10dc21983370785 0x26227cfc24d080e) (w 0x10dc21c8fa1879a 0x2b444c484329f47 0x3e8e7d183370686 0x10dc21c83d31311))) (q (q (w 0x196c5b04fa5869e 0x1a5c5da4fa78136 0x31fc34b83c29f53 0x19ec4c44c7f8e36) (w 0x440078f829f57 0x193c13b8eac9f07 0x193c13b8e909d5b 0x3ebe51e8c009f5b)) (q (w 0x1f4e00580110fa5 0xf144c48a03086d 0x94c7d8ca0907aa 0x38861eb8e209f67) (w 0x29f47dac41b1bd9 0x3ee61ac8c1e9f6f 0x177c38886a114e9 0x3ef608c886e9f77)))) (q (q (q (w 0x3e46005800f1f21 0x3efe34a8f970e35 0x3a4e3058e931111 0x29727e0c231108d) (w 0x3e9a7e1c3dd171a 0x106c6f74fa78b1a 0x219408e886c9bdf 0xf2c3884fc59566)) (q (w 0x3f2632d8dcc9f8f 0x21c27ddc3cb1f75 0x231c61d4fcb8e3e 0x28f45698a22918f) (w 0x1c7c47a4a23882e 0xcec1a382dc9877 0x3f3e0a98de89f9b 0x3f4611b824d1159))) (q (q (w 0x22aa7e9c6c51695 0x87c76c4fd58482 0x91c4484fd782a6 0x9ec5624fd984a6) (w 0x103c16e4fdb8db6 0xc94213440f882a 0x3f763608d92882b 0x126c7efc5150e29)) (q (w 0x124e51e84929fc3 0x1a847e3c6971f8d 0x17c30d849a9fc7 0x3f3434b86b68c37) (w 0x1c3427883c914fa 0x1b5c378867d0e16 0x4400780129fcb 0x2cac4374fe78016))))))) (q (q (q (q (q (q (w 0x3f560a98fd49657 0x1c3a34ec69d15f9 0x1bc47f4c6d714fa 0x4a409c88169fd7) (w 0xd5c50c4fed90ca 0x14dc32d86b89433 0x3de67bc891a9fdf 0x3fc61d8826906c9)) (q (w 0x3eea7f9ca3d1891 0x3eea6f7c5c51bde 0xd0c21b4f7b9ef6 0x37bc4454ff5880e) (w 0x3dea6f7c8f1114e 0x3c3e94f7b8b8a 0x3e260078f888fa7 0xec601283b11b35))) (q (q (w 0x33946cdc3fd05b9 0x191c49f4ce58862 0x3a727fbce9d0d8e 0x11242564ff986ae) (w 0x196c75d8fee9ff7 0x2e345144ffd869e 0x366a5c6c6d707a2 0x59416644038806)) (q (w 0x11243b64165858a 0x42408b87348edb 0x3ffe29485de9b37 0x1626086811f0b11) (w 0x193c33b86d31ead 0xba41374f579af6 0x400e6658434a003 0x6ca802c24d1529)))) (q (q (q (w 0x24f2803c1710476 0x220a804c18102f6 0x2792805c8a10226 0x105c76649e58b16) (w 0xb141788a3ca01b 0x1164261500f8716 0x24e45ec50118a5a 0x1dbe3b78c92a027)) (q (w 0x324e1ab8d6915a1 0x13126b4ce8d0599 0x9dc5744e8d8936 0x405e349861ea02b) (w 0x24c280cc5b31261 0x314280dc52b0a66 0x2aaa628c2dd1556 0x14ec2f1501d9542))) (q (q (w 0x13ce27985dea03f 0x24f2810c6990d6d 0x1a0c16e502380a2 0x2ba657482dca04b) (w 0x409e7d38fe508dd 0x29f44698bad15d1 0x195416582cf0622 0xdc232ac27b0136)) (q (w 0x163c73748d39f6e 0x24404287f095d3 0x4bc5698370a053 0xf444698c1ea057) (w 0x1332469c3710792 0xe477c502d9b36 0xb7277cc6030bfe 0xdd41b8835904e6))))) (q (q (q (q (w 0x63c17b8438a05f 0x170c00850318482 0x72449850338b66 0x40de29d884ea06b) (w 0x3b32676cced033d 0x40e66248a75063e 0x962690cd211811 0x37143f1503b8cfe)) (q (w 0x40fe5d88974a07b 0x4062750c1911d41 0xcec5da50198b86 0x115c30050418d2e) (w 0x104c7e650438cf2 0x37fc5d68ef8a08b 0x411e37f85ee9bff 0xf0c1e986971575))) (q (q (w 0x213c03c84aea093 0x412e2ef8df70a3a 0x405a826c079109d 0x1bd4827c2dd158e) (w 0x17047c150518d86 0x3f346b450538b62 0x3fdc1ae86070a2a 0x672303c2a71d3a)) (q (w 0x5bc5244d6980d6 0x3a7611888609493 0x10f27fbccc306d9 0xc4415a505596ba) (w 0x2a6e3298a9aa0af 0x126a339c80b0ce5 0x14a4498480b8242 0x416e1128860a0b3)))) (q (q (q (w 0x374282ec52f0d75 0x89c0cd505f8b16 0x89c1f98996a0c3 0x419633d86baa0c7) (w 0x28227d2c24d1f49 0xf0c21c4a098786 0x9145045067848a 0x102c19b84369413)) (q (w 0x12e41664a099412 0x282225cc2a7127e 0x8dc82f493f848a 0x41a606880ec9413) (w 0x41ae1a2833905b9 0x2b2281ad0350429 0xec608c83670762 0x41b62d885c11261))) (q (q (w 0x3e1a837c67f05b9 0xf2c4df4f8787de 0x41ce80b82dca0e3 0x2a7283acecd0e31) (w 0xba4169507787da 0xd3c33f8ce485a7 0x33962c785e085d3 0x1c3a830c15320c1)) (q (w 0x1a2c53a50798796 0x41f60038468a0f7 0xb8a2c8c59113f9 0x1ffc3fa87791496) (w 0x262283fc2650be2 0x26246244e1d9c3a 0x420e3538be2a103 0xf4461b85d5006d)))))) (q (q (q (q (q (w 0x10cc26f89b8a10b 0x26e421a44df9e92 0x421e07c838e9e93 0x36b2844c5b10fa5) (w 0x3b2a845c38b1572 0xf7e1e583df0d2e 0x1312846c74106d9 0x189c54b446f88de)) (q (w 0x423e3c6819c952f 0x332a848c241114d 0x1aca5c8c4351722 0x360c3478ca10cca) (w 0x24f284ac6272127 0xa143015097810e 0x1a2c359509988be 0x2eec29386baa137))) (q (q (w 0x17f43798ccb08ae 0x1a4c5f94bbb8bfe 0x2b6e3698adaa13b 0x2eea84fca030599) (w 0x1b4c5ce88cb0d86 0x18dc46d4bbb8cee 0x5ac41750a191fe 0x1e14171482f8806)) (q (w 0x1e6c4c58777100a 0x422a851c2650f32 0x2f5a7eec4071fba 0x2a211cc23902e2) (w 0x424a054c1dd0156 0x101445e40ab8c8a 0xf544c4869ca14b 0x9944b7469d97e6)))) (q (q (q (w 0x42a6369896ea14f 0x27a5ddc64d1775 0x10d2855cdd5009e 0x3c3ec50ad843a) (w 0x3f52857c0110016 0x40043894fd582b2 0x1e341b650019592 0x232e4658ccaa163)) (q (w 0x425a6ffc27b1bfd 0x7342ce50978126 0x428c76750b38d7a 0x42de31685f0a16b) (w 0x1ada85cc69f1d95 0x19fc85c4415882a 0x2b7285dc2592173 0x2b7628e866d08e2))) (q (q (w 0x369a7afcf5f12dd 0x8c46624da78c7a 0x1bd48124cc580ee 0x42f6034819ea04b) (w 0xf2c38790250e21 0x42fe1cc83e0a04b 0x4092860c2f70c09 0x97c1b250258b8a)) (q (w 0x431603682bea187 0x34fa759c1311d65 0xd5c61050c78ae6 0x432e2b88d90a193) (w 0x3c3276dc3571db5 0x19348214f0d8ad6 0x2a263168a88a087 0x37f284cc6db2131))))) (q (q (q (q (w 0x18c47704dfd8c8a 0x3c5e31c8f169dc3 0x4092628cad318a1 0xefc48350258da6) (w 0x3ee61ab8fb8877f 0x418a25cc6490971 0x1b6c6ff506382a2 0xc2614c83089bff)) (q (w 0x3f5a78fc62d1e3d 0x17147dd50cd8222 0x41fe316907e9f77 0xb8a303c6470c0d) (w 0x18ac63542e384ca 0x428e31690a2a19f 0x31c2824c3d72091 0x171401b4c7180fa))) (q (q (w 0x1cec401403787ba 0x1c4437a906e8e77 0x11a430050d18e1e 0x8c403c81a0a1a7) (w 0x435e19d86baa1ab 0x4366525877705c5 0x1a5409090450e35 0x436e68f860ea08b)) (q (w 0x1d4a86ec22d0335 0x3a847d347458e8a 0x72410a5027a04e 0x43864fb8860a1bf) (w 0x195481350e38662 0x1b5c1e48b588cab 0x3b6c5719012a04f 0xbec0f9501386ae)))) (q (q (q (w 0x151c3888cab0dea 0x7ce2e28a5d07ba 0x222a1eecadf10e9 0x177a56fc86b0226) (w 0x47447c4cab846e 0x94c61b50e5912a 0x21f4089889c986f 0x43a647b88e2a1cf)) (q (w 0x2cd4474862911d5 0x43a431a88e8a1d7 0xb6482750e991ee 0x18a4480504f9f9a) (w 0x18a443e50ed91fe 0x317416e50ef90f6 0x251a62ec6d714fa 0x25a2878c6350c52))) (q (q (w 0x43ce87889450c5e 0x195287ac011115d 0x328a32ac58d0b0a 0x28cc41b50f7848e) (w 0x5346618368a1f3 0x330e2388d16829b 0x43ee2da85c70fa5 0x268287ec69d137d)) (q (w 0x27e636a86f113f2 0x255a87fc0d10431 0x29c2880c5b10b82 0x212231fc5e50c7e) (w 0xbec1454a7180ee 0x24c2145c2c71baa 0xb72881c5b50b8e 0x3b3465051058626)))))))))) (q (q (q (q (q (q (q (w 0x442629b8a62a20f 0x442e2f2827d1609 0x44362de85c5112d 0x443e1d683b90f01) (w 0x2122888c4ef08d5 0x14e4265511380f2 0x445e2258c52a22b 0x41e636a85c920f1)) (q (w 0xb027e8cfd11121 0x99478e51198662 0x3c008843a9e3b 0x155a88dc46708c2) (w 0x55c85e4d1b9a36 0x17243798ad6a17b 0x99412f80008b93 0x2b5e1188e4c8003))) (q (q (w 0x2bfa88ec3df0b95 0x171c7c14aff82b2 0x32c07245c78b6a 0x58e0b18c6c8197) (w 0x1cca523c583148d 0x3a62636c10b0236 0x29ac1b64e9988d6 0x31b6636910e94d7)) (q (w 0xc1a791cf231339 0x46c17143078236 0x28cc3bb8805106e 0xd9a887c7990f36) (w 0x2624333511f8f1a 0xa54785512187aa 0x10c2892c6312247 0x364a332c9f50cca)))) (q (q (q (w 0xd3c7d886650852 0x433444746658daa 0x19b422085ee9b27 0x44960ac9124a24f) (w 0x44a637886d520e9 0x1812895c27306e5 0x104c7004d579aae 0x218403c894a8827)) (q (w 0x448481d8988a25b 0x44be6ae8556a077 0x44c633f82f10d6d 0x44ce0b0815910cd) (w 0x44d616a82d70839 0x1de43a08cbd106d 0x99483f90b70ffe 0x1fba65ec2950c5a))) (q (q (w 0x1fbe1c5838d051a 0x21ca83fc74110e5 0x1e7c3a08ecf0842 0x30544008b0a8843) (w 0x44485881a09617 0x2b9425750b18766 0x3d5c379911a95cb 0x436c1c151379af6)) (q (w 0x13e627c8550a1b7 0x26fa7eed1211fb9 0x44e636a85bd2242 0x291a89dc6771d35) (w 0x110442a513d84a6 0xea46e5866d0aae 0x1b5487c8103123a 0x1b8c411898b0b7a))))) (q (q (q (q (w 0x3a8a8a0c637227f 0x6346f788dd07e6 0x75c1ef85c903c2 0xe7441883e10b06) (w 0x1bf446f8e691916 0x25b20c6c5bd0ab2 0x63636a818d227e 0x1c240c68bb121d5)) (q (w 0x45043e9418d8cfe 0x19f40c68cd718e6 0x3c0a0c6d1391d36 0x21b447988a907e6) (w 0x160c1ef8ad90dc6 0x322c1ce883107c2 0x27e466b8f831cd2 0x63485088f51aa6))) (q (q (w 0x24620c6c5bd2272 0x25d47128cbd07be 0x3a6c3368bb12252 0x241447785bd0de2) (w 0x63689c818d12de 0x26fa2e4c07d1b01 0x267c2de86d5031a 0xa5460a418d8b7a)) (q (w 0x6342de8f428e13 0x263c76a897492db 0x295609b8a549bdf 0x73c004812b225d) (w 0x3b1c7a1ce691916 0x354c74d8f9919ae 0x28e436a8a55204e 0x1f4a52ac18d0b7a)))) (q (q (q (w 0x3a6c7cc8cd71e86 0x16f451c86d51aa6 0x155c63088d29e87 0x16f436a88930afe) (w 0x18dc76c48d39d36 0x24ac7f38c73045a 0x3e6466b81cf1cd2 0x4ac6a985bd1472)) (q (w 0x318681388d30206 0x2bfa7c6c5bd1f19 0x3d0c7c68c611f32 0x16f436a89bf0792) (w 0x25b64b6818d14aa 0x24c409581cf1cd1 0x342c7c68cd711a6 0x317416d8a391aa6))) (q (q (w 0x17ca469c5bd13a6 0x295631c82670896 0x44ec0c6896d11a5 0x234e5f990d0831b) (w 0x292c2ae8b851829 0x38024b6c4750fda 0x19940c64b85881a 0x31860ac8dda8ccb)) (q (w 0x40547e68e8105b9 0x193c33b86c30dea 0x1a64205871a9d03 0x39361158e4c9e87) (w 0x1b8c87986f1220d 0x40c1b38a331046 0x29641d48e251336 0x1b542c18a47048e)))))) (q (q (q (q (q (w 0x3ed443350158b7a 0xe743cf82dd1276 0x3b1c3718e69105a 0x354c4df89f90c6a) (w 0x4054438887b10ea 0x16f464585bd0daa 0xf841ce8e68a02b 0x354c4df89f91f06)) (q (w 0x1b544368a47048e 0x3e2280ad0150b7a 0x68c6a989f90926 0x160c52388311336) (w 0x27e47f9499b8b7a 0x266a813c5bd10de 0x16f480a90271916 0x1c6c3cf8f269337))) (q (q (w 0xb743718697105a 0x39a45d8839d21e6 0x40c31a8bee9e4f 0x3c9c68d8c73215e) (w 0x7848254f278752 0xe743e68c1b07c2 0x1b8c734882b1762 0x3c9c61588f91f06)) (q (w 0x1bc46a989bf13f2 0x1cca793c5bd0daa 0x3cd608381151e6a 0x3c9e2de8c8b1e4d) (w 0x3e3c3ad80791b01 0x20b44558f65121a 0x3ed40eb83df03c2 0x43cc16e83e10dc6)))) (q (q (q (w 0x1bc47348bb1073a 0x16f44fc86d5137e 0x441ef813e9ecb 0x1b547c4800b1a36) (w 0x1b546a989bf1eca 0x322c4cd81930b7a 0x266e2de899b1e4e 0x73c004812b1a21)) (q (w 0x3ce440b4d119cd2 0x4dc31a8103115e 0x2c68d800f0022 0x34444958c73215e) (w 0x28e436a8d531f32 0x16f44e98c5d05b6 0x346c34b8fee9a37 0x16f44e98c5d0676))) (q (q (w 0x3cd43c0499b9336 0x3b640cf83f107de 0x1e7c0ac8e7d1fe2 0x1b8c41687410eb6) (w 0x1b546ee8e9893a7 0x335c4cd4d1b8b7a 0xa2c35585de9337 0xa2e1ce83e103c2)) (q (w 0xc641458a391a21 0xcec34b8fb50e36 0x24c47349129073a 0x354c74d89bf13f2) (w 0x6344cd85bd0daa 0x335c2de8c8b0cca 0x35ec74091368517 0x6360c685bd0516))))) (q (q (q (q (w 0x11d4145c15921b5 0x9ec67b4665852a 0x3b7a4cdc3d11452 0x3c0c6e28a3987da) (w 0x15fc6e74cf79042 0x373e07c813e9a23 0x3a062bf852d0bb5 0x1c2258fcb1f1cf9)) (q (w 0x31c2210c4211012 0x9948584b019602 0x42e474d4e99845a 0x1b5488d854e9e4f) (w 0x2cfc0c64f358b7a 0x3ce681d8c48831b 0x2ec44a94f6592b2 0x3fc617f8fae9f1f))) (q (q (w 0x4404378870f0e16 0x41ec867501599ae 0x1b8c4108a4b1f1e 0x18d40c6853d0de2) (w 0x6344a8894112b2 0x440481c4f8f8a7a 0x409e36586f119ae 0x3e3e7c7853d031a)) (q (w 0x2562332c6330cc9 0x3d0c5f9504b965e 0x1b4c4cf89f52202 0x63429e8f8f0cee) (w 0xc4c56190bea0f7 0x1c6c35b91310732 0x171488085290d2a 0x26c4378899f13ea)))) (q (q (q (w 0x14f40c686fd20f6 0x27d67c786d30bd2 0x3ce3bc829501e5 0x292c079866b11f5) (w 0x255472f882d1042 0x254c47289510c6e 0x63429e89f50156 0x19ac7ee890e8cd7)) (q (w 0x14f40c689f50156 0x2ae29e818d1eca 0x199e70e86671775 0x1142055c9f50156) (w 0x1eec54490b709d2 0x5343c887270ff6 0x444034807106da 0xea41ef88971d32))) (q (q (w 0x27d424e853d031a 0x3a2c487445184ca 0xecc1f98f2289d3 0x204452d88971166) (w 0x14dc472849d13ae 0x63429e80ab1242 0x41fc416466b93ea 0x21dc4e98e5f084a)) (q (w 0x2ac49089550cd6 0x63429e88e50c6e 0xa547838c168cd7 0x104c56147bb8c6e) (w 0x22cc7cc8fb52202 0x23ec64289530f76 0x248447286f10cd6 0x14f40c689510156))))))) (q (q (w 0x104c5b189588827 0x104e29e818d13ea 0x14dc24e89d70bb5 0x1eee66b91010cd7) (w 0x89c46c84511489 0x22cc4fa87bb10ee 0x99466b910118fa 0x2ac4909015142a)) (w 0x25444728413121e 0x55c53d031a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,106115154387104),(2,6287759921559154397826974975311876),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,10920940892388331790341),(19,130868728892618215167950853),(27,1139536062198382749),(37,128450951049373550557331463),(44,1035941177416278159),(84,386578382959305064947376266618520136220689),(85,9335079414379171340375),(97,515044718053547161499015979150),(101,53199193144125146398785671),(107,113260906021007),(121,8783169755489673232327282944024617),(123,10404368998033204142103),(144,127557242003632),(145,9150292209824074612856),(166,26296092093637178211598355),(177,1396163716931985415),(178,54408155911284314405404804),(179,25993897505195122300600324),(198,16980287575),(199,106114684649631),(200,963870386419851397),(224,703177750965524787600768081940),(225,10330320812410021150725),(226,968373436358566035),(229,1126020867819806867),(239,837758051981418645),(249,9335079421529151479956),(258,47522051017480196892684665266186100740),(265,716157013214765198),(284,869295345141801113),(295,125359158239381),(300,139104932954300),(301,815235655193903188),(304,89464348029149190027550728),(310,10773132750418941878276),(311,10773348923201055662084),(312,14315123789751604518916),(325,31435871731111196889497625),(334,262460819745340580137078677510),(340,8560329705974398263431),(361,307041168638452088749129244700),(364,8781695134059420057773),(366,12483674284),(369,886454532439467932373360123908),(372,9335119960524209971369),(386,1612345848115896367),(387,1387164214124322821),(388,13208337187765825708079),(391,1612345848116011055),(395,12953313437),(397,69519986937905258561773718),(401,12953493664),(405,3911115112128344326160),(406,14610298719827592028177),(410,32038895664264827462058000),(420,106115355779217),(433,102762089250996398223433765),(440,103366241058964),(445,1139516820744831124),(459,1950092727538901018),(464,1532059),(466,1031430430090764457),(472,51177306289150289321057407986439438342),(479,98964368818228),(481,106115557081245),(485,139100905914525),(494,7379400274594278998037),(495,139100905988253),(497,1135012671898681519),(498,1135012671898681500),(501,16712007833),(509,32038895686789422668677150),(513,106115691372716),(519,105015642783903),(521,1139536061325303863),(522,792353564936710433623025090592),(528,255046176679795873351960272937),(535,4095654615407280095278),(541,108311694327940),(542,109411205955716),(543,124804368744580),(546,13134644787616005333065),(550,6896281739058667973788143892611076),(564,954875284611965060),(565,1026932878649892996),(566,1026937276696404100),(567,4706083592785844875715963922743428),(575,15053002578593220976646),(577,70126220906302428560302276),(581,1040450274668380295),(585,100616858050710),(586,963883583378350214),(587,1035941177416278150),(588,1035945575462789254),(589,1035945575865442438),(592,1062977069368320145),(593,1031445275377049801),(596,12101951365465422479368),(603,8707894637619850805385),(604,69823804988457783896965289),(605,130857722839185),(607,8560081978854747472005),(614,1837526928123871308),(616,112709740839044),(618,127007351972033),(619,113809252466820),(621,138554036224207),(622,120406322233476),(623,9334921799391356649631),(628,1139527266909978678),(630,130567973429475023482552332),(633,130306893521056),(636,8744747601617900642452),(646,13208332683068297371689),(649,14027448510),(675,139102919237789),(678,1031441426146336915),(690,990910129817165977),(695,977398225181523992),(700,139101979811997),(706,13490184345),(708,262468980142228457770855866374),(712,16711753881),(726,126035128835749417312296977),(739,9335047913926496256052),(740,84628017435291377369079833),(741,139101979771037),(755,15436906723),(765,604185167070210942827740045460),(768,1062977070777794724),(771,8523359642337515217046),(778,1076488417469587590),(779,9224421502574499651762),(781,1076477972511776935),(799,1040457422299799716),(800,117111478821021),(801,1040449724912705683),(808,136904567357641),(810,626462345232076612605461209241),(818,3800421132487614603289),(819,139103590490305),(820,8560262142083443769477),(821,120959769190484),(825,32947139744644019507281964),(826,1837536825003573292),(836,1135037413527748780),(838,201218077605934),(846,139103724642493),(886,136904768684213),(893,1099002568590713010),(900,108202661339699891323461673),(904,139104060407996),(905,1387155418501259289),(915,213856219611140),(916,1121531005711491109),(917,216055242866692),(918,218254266122244),(919,227053312335910),(920,126033025614159698469126149),(921,222652312633348),(922,224851335888900),(923,815236205016940691),(924,124824173590529663033212935),(925,1616842849465696276),(926,3514653),(927,1751958533056086060),(928,3547445),(929,1860020734991491098),(930,154485075001366),(931,1878035133500973082),(933,3350797),(934,3481873),(935,125908377215112),(936,12544200348022356475909),(940,3514649),(941,3547417),(943,3416349),(944,139104663568468),(945,3547421),(946,3514655),(948,3252517),(950,262470492295739760873408970758),(951,133711428365661814103054794756),(954,3449129),(955,3481897),(956,3547433),(957,1751958535203831884),(958,1783483730447679532),(959,1769972933713313868),(960,1819512527466643500),(961,1842030525603495980),(962,13134550210373489074181),(966,2531609),(967,3121461),(970,1026930671908069381),(971,62870636653085369849487502),(975,3547447),(976,1824016129241759820),(977,14942340133497879494687),(978,3187055),(979,684615316571127832),(980,564567156693426008650593599645),(981,104466155495590),(987,3547457),(988,3219821),(990,3252549),(991,125908377215124),(993,13208337187768510308425),(996,3449161),(997,3481929),(998,3514697),(1000,80273342496875),(1001,981897982156013608),(1002,1783483732595425356),(1003,1026900988382969956),(1004,900800198816596040),(1005,954843394345042004),(1006,864771401797632064),(1007,25390246441303524251942918),(1010,756683907134595081),(1012,3514709),(1014,3383639),(1015,470472529852196690280275697737),(1016,1134987379439861884),(1017,963850593599782998),(1019,1878060425221546052),(1020,3449189),(1021,3481957),(1024,2941225),(1026,3481959),(1027,108504818881517118028062745),(1029,70126184003803233058685062),(1030,819735405523927094),(1031,32947139744651717431099436),(1033,1035908187637710950),(1034,215511728767022),(1035,684627416702812184),(1038,810728206269186100),(1039,657604719426961424),(1042,28253823080),(1043,17282012679044234912215606724978196488),(1047,8523265057398753271955),(1048,1139531116745236680),(1050,3416445),(1051,1387164214124421140),(1054,26296534901074886576562205),(1061,118210990121095),(1066,107598382910851808959569961),(1071,981897982155816976),(1076,127007083143303),(1081,1387164214594281513),(1088,869278299288141848),(1092,13208413748962578186278),(1097,139102718173332),(1106,13208413752811003355174),(1111,711649014467035166),(1120,954875284611965093),(1121,13208413748962577801223),(1122,106115489849489),(1123,544748932320315260028465684628),(1124,125908847075529),(1125,1139536612759666865),(1126,125907571515525),(1127,923324245609709713),(1128,1031442526463713481),(1129,1139544860908855470),(1130,1130509071734243476),(1131,1126018668528517320),(1132,544994935452770340),(1136,1134992872366907445),(1147,1026930674324283433),(1157,8412688192242479177875),(1166,1878056573977665577),(1173,981897982156210240),(1176,1117012568181407864),(1177,1337628469937086500),(1178,1031443075413639301),(1179,887309742174822532),(1180,9150409303414520447096),(1181,1396163717603188767),(1182,1116972980930379896),(1183,106114214764697),(1195,981901280825409620),(1201,981902380337037398),(1206,1022593787373476292885285101641),(1213,76170776109298042581254292),(1216,99517413433477),(1217,104465887043734),(1218,846776247090651269),(1219,6383316631413488566420),(1220,12953575596),(1221,3416421),(1222,28412966809682178847457288),(1223,3383607),(1224,18740379517029239962648584),(1225,154485544902678),(1226,2287643980713756401684),(1227,25691961310803128658108438),(1228,130857454837965),(1229,76473561133178539461746857),(1230,1396163717401862175),(1231,16980418780),(1232,139104060408021),(1233,118761685508249),(1234,118211393167510),(1235,972894630990749829),(1236,1387141674135953433),(1237,1387144422915022873),(1238,981885336094474395),(1239,139104932954332),(1240,1067469668241670228),(1241,134702322122872),(1242,1134995625105424414),(1243,120959769247897),(1244,106115691282591),(1245,119307280253000),(1246,119305065267224),(1247,139104597278908),(1248,120960574726297),(1249,1116981226327506974),(1250,14496825489),(1251,14765719753),(1252,977373488384475176),(1253,139102986404021),(1254,139102986444981),(1255,139104932921560),(1256,139103791849648),(1257,20106723629186896413065619802423558169),(1258,15503556767),(1259,119307279958088),(1260,972876485625561140),(1261,119307279974472),(1262,16778797215),(1263,2548021),(1264,120960709157065),(1265,16779108542),(1266,16711753897),(1267,100617260621974),(1268,99135643833552435346219033),(1269,3416405),(1270,1139538264443338948),(1271,1040450275608436886),(1272,16980582616),(1273,1098997070630068425),(1274,16980181079),(1275,14496768145),(1276,139102986608813),(1277,160950945671151468505186172948),(1278,16711876809),(1279,9261116804849248575636),(1280,689132662241525788),(1281,106115355779241),(1282,954869236693827668),(1283,8117540287063462060180),(1284,136902687842461),(1285,9187541525778134745284),(1286,959366238379032733),(1287,136905640345652),(1288,139103590645948),(1289,9297848145814540156980),(1290,139104663273524),(1291,32039854985043497118449708),(1292,824258248953741447),(1293,1103491867922202676),(1294,1098995419684708499),(1295,106115624304809),(1296,968384434159108228),(1297,7047480494406002516116),(1298,1139548159443902652),(1299,16711868585),(1300,1139548159443738805),(1301,207261968801812),(1302,1139548159443640477),(1303,574473094970082794893888102536),(1304,105015844151461),(1305,3416373),(1306,139102986543292),(1307,2924885),(1308,909375),(1309,869295345141883030),(1310,12819292332),(1311,810736453880905780),(1312,954851641956925504),(1313,963858841211682880),(1315,139102516412569),(1316,9297875169613139968124),(1317,3383655),(1318,1607842248488697894),(1319,1139541563179573456),(1320,16980336794),(1321,139102651064468),(1322,1603336997580382213),(1323,139102718132429),(1324,16980287676),(1325,118761215746201),(1326,139104999612573),(1327,1071984268623323333),(1328,106115624149152),(1329,1139538263033618601),(1330,905329639316308104),(1331,3121509),(1332,869298093920936096),(1333,1337602078234935316),(1334,7969754636151019479173),(1335,10957658747848140128288),(1336,5829819668180561502217),(1337,16711852233),(1338,2072814),(1339,900803498021822473),(1340,3911092592480805240836),(1341,16980582569),(1342,139100905971886),(1343,1121496924677243028),(1344,16712007893),(1345,12581147876616525348872),(1346,139102919057565),(1347,62871706505693199774892168),(1348,13134545706772720951337),(1349,1126034062429348023),(1350,89464348029142593159110694),(1351,137454926880940),(1352,1139544861311721650),(1353,13134536684180303421481),(1354,106115154313373),(1355,16980582505),(1356,8412616123095850721344),(1357,136904567357609),(1358,869299193499615293),(1359,106115154288793),(1360,130857454665901),(1361,2007278),(1362,2040039),(1363,136904768676053),(1364,9298230997419579539660),(1365,16845750444),(1366,1071984268556165296),(1367,130857454665777),(1368,12282380460),(1369,810733700538114069),(1370,16712007861),(1371,16712007909),(1372,106115489980583),(1373,9298230997419579277484),(1374,99135643779503741924089881),(1375,8412616116498780954676),(1376,8412616117598292582454),(1378,1098981675453816996),(1379,1040433780048076967),(1380,1387155418031357977),(1381,31133566403654604560826376),(1382,99135754459968184181399577),(1383,1261096408027660296),(1384,106115557138606),(1385,103915996954781),(1386,7084401004151520624668),(1387,10330505479785952755729),(1388,120960977199261),(1389,1139538264443338916),(1390,71636566447463096423882820),(1391,6198808653876867432469),(1392,13208364209366676987945),(1393,1098977826827509908),(1394,257515709381291294091886379016),(1395,257515709381282286892631621640),(1396,16711491737),(1397,2793753),(1398,1337586683192983560),(1399,134706147893431),(1400,127006546518191),(1401,7895855029175781105673),(1402,10330424401798990340103),(1403,869299194304913553),(1404,1261089811427696662),(1405,11437274089914821238809),(1406,16980492478),(1407,819741999438700567),(1408,215423631761244696245591810068),(1409,6653234531235698222985584287727624),(1410,8560320698775009263749),(1411,1130533811484336284),(1412,10330415389651463372805),(1413,255046176679795866753950859272),(1414,7379409246058533036055),(1415,7674624745369370738828),(1416,1098999269653250069),(1417,1126034062429315219),(1418,15973441695),(1419,1121524414547656776),(1420,53199193175658590463164552),(1421,9298023808193998979227),(1422,623995531359238162279860240532),(1423,26296424243129542303227924),(1424,130857454641328),(1425,113260906135695),(1426,1337586683192967176),(1427,89464347903039054343880729),(1428,869299193835159697),(1429,6715317487940734992405),(1430,16712106197),(1431,2040037),(1432,16712106199),(1433,100617260728470),(1434,1035953266741813289),(1435,7969898772232433442952),(1436,262466865186095392525568417819),(1437,227806659411078104409348145160),(1438,72241914774010535626440844),(1439,2040021),(1440,16712106215),(1441,963857191877664901),(1442,16711868597),(1443,9150553435095270719608),(1444,869299743590973588),(1445,16778797239),(1446,900799093062967305),(1447,7822131103828367581207),(1448,15975024496765919461384),(1449,990909029970157728),(1450,465521675725584822268471689356),(1451,106115020202144),(1452,9003038032051945513128),(1453,106114684666013),(1454,109413689344135),(1455,614092010897345138692159750264),(1456,1044953874296242312),(1457,2040009),(1458,16711999704),(1459,8781695141208258961583),(1460,11363757328497979400212),(1461,995397782700515474),(1462,972869339471618183),(1463,15643401971191922327581),(1464,106115154485408),(1465,990910679036272800),(1466,1139529466739499168),(1467,106115489857695),(1468,14497210528),(1469,120411020066973),(1470,69520355926838175222464665),(1471,7969898751339095335045),(1472,1071983720075149383),(1473,2048111),(1474,13893116063),(1475,35893456252259126297394106196317880464),(1476,16711999641),(1477,869299193432563872),(1478,1139531664957284500),(1479,869298094457749649),(1480,619028357324096065914090545309),(1481,106115154460838),(1482,14430150806),(1483,103366240837765),(1484,1035937873579024425),(1485,105014636109975),(1486,139105000005820),(1487,968361891083763848),(1488,126458199326805),(1489,126458200227942),(1490,120960574890144),(1491,972894630655205529),(1492,1823973793681547270),(1493,127008023060648),(1494,124807187701924),(1495,127008962560166),(1496,2048231),(1497,124806717800596),(1498,130857253281968),(1499,73752924623199418436657316),(1500,99135754491495030840434705),(1501,1139536613296578748),(1502,8486371569251938271392),(1503,1040432131183132807),(1504,9261364533069014925476),(1505,108202919607636519171989542),(1506,1035937876733272169),(1507,9224227821401236897926),(1508,9298023808193663434908),(1509,1031423832416747653),(1510,131403921899695),(1511,139100905988277),(1512,100617462079638),(1513,9335183005420965167254),(1514,1099002566577447090),(1515,869295345141809302),(1516,100617462055062),(1517,792721505079361672),(1518,7932964725840985636894),(1519,1139531664621674661),(1520,106115154485398),(1521,15973490865),(1522,16711876789),(1523,16443564239),(1524,453139858071396603970599354503),(1525,954848893111279751),(1526,104465887043719),(1527,544992733543440404),(1528,12953321631),(1529,139101174472878),(1530,1135011022027219100),(1531,15973466291),(1532,1071984270167023814),(1533,139101174423712),(1534,9002984002597694808197),(1535,14496825437),(1536,1556652),(1537,9298194926832661831741),(1538,2048063),(1539,100617461948569),(1540,11678351519),(1541,9298185943824139460677),(1542,125355601207437),(1543,1121499673590669476),(1544,968391031027835033),(1545,118210990096519),(1546,13208332683068834390054),(1547,11437373174605322436639),(1548,7220795340956863740537714917097508),(1549,8486403092793753395252),(1550,129757875667113),(1551,1139516271324741790),(1552,959366238378991749),(1553,9002835366219214913669),(1554,8412616117600708796470),(1555,8412670170691841892436),(1556,14765719759),(1557,8412616116501197168692),(1558,9298185943824139755625),(1559,1040457420756091049),(1560,127008761110697),(1561,106114684674208),(1562,1098981675319574661),(1563,9335079428127093751961),(1564,1126034062698119346),(1565,864790092891234356),(1566,102762421323924269040902169),(1567,1265562078530797588),(1568,27808430103891370167140360),(1569,229252201357332),(1570,16711868629),(1571,262474420308376188456381071364),(1572,2072766),(1573,10921224649951651635236),(1574,1787959290313760772),(1575,12102005421855090458632),(1576,815247201609703581),(1577,3837377668280903565332),(1578,1396149973036507155),(1579,106115690315806),(1580,10330559504839942021139),(1581,227053312335894),(1582,1139531664151920812),(1583,16980123807),(1584,26296350433634148407255060),(1585,13208337187766832390185),(1586,118761685901513),(1587,9150575970139931672728),(1588,4464580457792821952520),(1589,13208364209916567281737),(1590,32038784961280736659415046),(1591,106115489988767),(1592,84628017435285879810891796),(1593,1026940575633997924),(1594,1396149973036556313),(1595,9150553421901131186296),(1596,16980025517),(1597,127558852673712),(1598,16980041887),(1599,869299193499607197),(1600,4575283472122610548780),(1601,1098981675453816980),(1602,2072807),(1603,12953510069),(1604,1396146124343336998),(1605,14765695177),(1606,15385147564608570695757),(1607,14429659281),(1608,1612345848115683335),(1609,869298644213735593),(1610,1396151622303997974),(1611,106115490046128),(1612,27918278760),(1613,544994935519879236),(1614,18858582120),(1615,4464580457792821968904),(1616,16980435134),(1617,954862087519248519),(1618,100617462005910),(1619,19932323944),(1620,104465887043750),(1621,120960239001757),(1622,9335043399330074755220),(1623,13134550210374026240068),(1624,1892542),(1625,134702322122836),(1626,127008761372873),(1627,99135754491495030974652441),(1628,108312969494662),(1629,10330505466592283009044),(1630,3984960646211910934569),(1631,31133566489232894025056278),(1632,89464348029139843910148101),(1633,12101960436988187844616),(1634,257511174986999933356833144849),(1635,3088713),(1636,127558852591782),(1637,12953534641),(1638,7932955736241568268447),(1639,1878058225996800077),(1640,4464580466589988864008),(1641,1603340298196131908),(1642,1396146123605008409),(1643,2072783),(1644,13909340484167639949353),(1645,24093073512),(1646,8043748802220925706372),(1647,14905446628855839596585),(1648,1044962122311065775),(1649,1581228),(1650,136903157612697),(1651,65289853509026811628535944),(1652,959376134184804486),(1653,31133566412661804285370376),(1654,257515709381282286892631638024),(1655,31435797858550565071781896),(1656,7969808679346279424133),(1657,959372835784401053),(1658,89464348038150891455676424),(1659,113945095885364726375833625),(1660,10330307299411780313096),(1661,7969961813278951940243),(1662,614066016482921225308273319956),(1663,70126220906306276918108296),(1664,9150566960191495544952),(1665,118209782390943),(1666,73752887684684622135984260),(1667,959372833770864776),(1668,869287647956467848),(1669,16980025503),(1670,139104597328050),(1671,16980041909),(1672,120960574939337),(1673,13758627997),(1674,7969961813828573528210),(1675,12101951378659562012680),(1676,139102651064516),(1677,9335079440773625249992),(1678,130857454854342),(1679,2941239),(1680,1409183),(1681,103915996831901),(1682,2109531549725444853037173026586632),(1683,19647073881740212246355976),(1684,15827450544176243048456),(1685,257506036793998641153001570312),(1686,69519986937908557700579462),(1687,25691961310791583718940697),(1688,1130537659036631188),(1689,15503704239),(1690,14430027799),(1691,7969952816526467080339),(1692,14428987415),(1693,106115489857681),(1694,40546078726349731936860903593536077972),(1695,127008090284233),(1696,70125667467949770584162437),(1697,11437373172956054994975),(1698,574473094970082798742581878982),(1699,9002984002600916394131),(1700,1612420065218322470),(1701,136905573990601),(1702,972895730502393991),(1703,2941209),(1704,119860794368133),(1705,16980287693),(1706,1022438075987951764),(1707,40546241087151246373718810008516706468),(1708,7895918079571503816727),(1709,1396151622303997977),(1710,1067478469435760772),(1711,1396172513024851975),(1712,51509735027116656698609248628595900420),(1713,1612345848116158543),(1714,127005875388591),(1715,7674638256168252850309),(1716,10330505457795518857223),(1717,881501563393400291938766487556),(1718,12544240884268098854917),(1719,1076486768202145926),(1720,981886983952621719),(1721,136905573982361),(1722,118761148981408),(1723,10330469432297236119560),(1724,16980582553),(1725,139105000005852),(1726,139103590645979),(1727,16712106137),(1728,10330568530181138620424),(1729,15503728817),(1730,99135754586077220420763656),(1731,14429708441),(1732,1044961021591658672),(1733,16711983320),(1734,16711983257),(1735,7969817696441138839687),(1736,118761685704857),(1737,3691784821730704413756890334617625),(1738,139102986404013),(1739,131404995559591),(1740,8412679160296561352741),(1741,1842018978516606982),(1742,16711983273),(1743,127558852821190),(1744,73752887527039391577047172),(1745,959370086871089300),(1746,9003056068993060610221),(1747,1099008066954502308),(1748,886422498857074000056566865993),(1749,11437850625441566220312),(1750,8486358058452854882472),(1751,9039940530147129966760),(1752,104465886789671),(1753,139102516682909),(1754,4575283472122610548773),(1755,33249297426092078395867158),(1756,16712106185),(1757,1319612970976264268),(1758,1098999269854715973),(1759,106115624304815),(1760,1031445275444158665),(1761,118761685704851),(1762,1860047126223708230),(1763,1035925232349929606),(1764,15200585535083281694728),(1765,139104060350652),(1766,129757942980784),(1767,6641530511650326749316),(1768,14497161376),(1769,14430052512),(1770,1044931881915957381),(1771,7822122094977765023765),(1772,3088695),(1773,2213847997219260776468),(1774,1098999269854716037),(1775,27808430103891370167156756),(1776,120960776151193),(1777,120960775856281),(1778,1121527714492768390),(1779,9002898420463094104198),(1780,10330415389101976133654),(1781,954848886466486293),(1782,1556655),(1783,8377249254085287559378848803184665),(1784,2287643980163866370068),(1785,27649843304),(1786,14765711561),(1787,14765260945),(1788,14429659286),(1789,990910129481719961),(1790,127008761307337),(1791,70126147101307335890870441),(1792,1695934),(1793,7121258456353955020901),(1794,972883632652992660),(1795,1387155418501259293),(1796,762601289559132618884565319686),(1797,1067459227310989472),(1798,8707908163811694452869),(1799,1067452079008948356),(1800,139104060186781),(1801,1040455772629680294),(1802,120960708771993),(1803,120960574824601),(1804,1031443076219478164),(1805,8560329700476840386693),(1806,139103590424767),(1807,1044953874296258756),(1808,139104597057693),(1809,118761148645521),(1810,864795044384989340),(1811,1098997070630068372),(1812,16711876821),(1813,16711852185),(1814,15827774829740914409480),(1815,120960239280285),(1816,972894631259308180),(1817,118761215746193),(1818,14497276039),(1819,972895730904801415),(1820,16980582615),(1821,11363757346092111798297),(1822,16712007895),(1823,136905574121687),(1824,139104932921559),(1825,15504023750),(1826,120960775872669),(1827,16712106153),(1828,16711590057),(1829,1139541011276013700),(1830,10330505459994743455761),(1831,118211392749703),(1832,1387177408263856148),(1833,8818611126460476784800),(1834,206716306792489),(1835,118761551298717),(1836,118761551667360),(1837,8818485025670910410912),(1838,1139516820744904864),(1839,206716307021865),(1840,106114684649632),(1841,1071986467646464175),(1842,1387155418836803613),(1843,66498890031625530464845957),(1844,14765744282),(1845,14765719757),(1846,118761216024729),(1847,16711876777),(1848,2695489),(1849,1022421581635739802),(1850,16711868617),(1851,16980418748),(1852,62871706577752443885592712),(1853,16980238526),(1854,1396163717401862169),(1855,207261498900500),(1856,120960574922953),(1857,9150634525732254580777),(1858,127557309161648),(1859,8486475169637231820934),(1860,544992733073539092),(1861,16980123831),(1862,4706088545150464936051577227116678),(1863,7969898763983680381063),(1864,1044961020786090148),(1865,906280312082334367367880622150),(1866,12282224790),(1867,106115154362518),(1868,30527775260712291088408584),(1869,16980476117),(1870,9150233644881338966041),(1871,959366238378950809),(1872,65289890352962715876794501),(1873,4464580488031875031071),(1874,1031424932129833108),(1875,1044961021121634473),(1876,604186074244249544311061151885),(1877,1612380483202375750),(1878,1099004218327802025),(1879,824256599485046934),(1880,15504023718),(1881,707149264137011284),(1882,89464348029142593159110664),(1883,544992733677674534),(1884,544992183921860649),(1885,591805464962424588981524570308),(1886,604186074354943536044875022504),(1887,136903627546777),(1888,7261360160767892013333686882713604),(1889,972865490711109768),(1890,1581215),(1891,981897982155882520),(1892,959366236768223379),(1893,139104194322604),(1894,9335178535359059845294),(1895,1396172513494884393),(1896,118210789040281),(1897,10330316306611035054088),(1898,93695551328666361425813529),(1899,10330316306611169271816),(1900,4464580457792821968916),(1901,1031424932129742981),(1902,10330559516384411435016),(1903,1556591),(1904,89464975227449398050234376),(1905,16711590041),(1906,959372833770766469),(1907,13134550210373489336356),(1908,11400326545377130127382),(1909,7969952794534355206277),(1910,5071179339308647699668153648078982),(1911,990910679237533841),(1912,31435797822528365793714184),(1913,8560104494653659848837),(1914,954875284611965077),(1915,792717656788680840),(1916,604184865318429938479321612437),(1917,7969952794534355320979),(1918,10330361346455935025169),(1919,117111948312733),(1920,139104597156028),(1921,1697904892435685401),(1922,106115624206489),(1923,20871848040),(1924,1400679964231917606),(1925,544992733207773206),(1926,139102651064453),(1927,16980287689),(1928,1612393127183441958),(1929,8560104494653659881605),(1930,134702926586022),(1931,13134536690777708732457),(1932,16778715295),(1933,118210789040287),(1934,732891939054826197901231071257),(1935,33249260523574189116170278),(1936,1878047777884643353),(1938,250091696365773224897927086088),(1939,139103859024055),(1940,14905203422929881440260),(1941,262462935513112367475948830724),(1942,4464580486932229169177),(1943,99135754491495030840434713),(1944,2150079035656061487387155575750660),(1945,1842020078028251140),(1946,9335083945472965648590),(1947,55012618830098828113281158),(1948,16980582593),(1949,14765252753),(1950,15973408927),(1951,15503646879),(1952,1135034108012314654),(1953,13893116079),(1954,995408780232728640),(1955,869295345343062151),(1956,7121289985950399856799),(1957,105561505865835),(1958,106115490046112),(1959,810716106271916062),(1960,93091014645392451370721300),(1961,1040450274668888260),(1962,14765236369),(1963,1139536614571671721),(1964,106115154460822),(1965,869295345343234198),(1966,990901879922294800),(1967,1139547055703654500),(1968,1139516820744962201),(1969,76473561133181838197891236),(1971,14610384314611744284750),(1972,1387177408666705956),(1973,1387155418031398917),(1974,106115489988761),(1975,13490192537),(1976,1139536056761712694),(1977,1639370194458026028),(1978,13490167961),(1979,108202919607636518030991401),(1980,76167972019532010070442038),(1981,139103724372125),(1982,1139531664151330880),(1983,1099008066954502340),(1984,106113676853272),(1985,981897982156111924),(1986,6678424000340991131676),(1987,14905446628856175190060),(1988,981897982156128310),(1989,16778715308),(1990,139102516601013),(1992,1135026966690889852),(1993,16980435151),(1994,1035947774888738918),(1995,12819202207),(1996,139102986346655),(1997,14497095825),(1998,127006881947814),(1999,106115154387101),(2000,106115691421877),(2001,106115020169376),(2002,12953395357),(2003,110514073313433),(2004,125907571703983),(2005,130307497402559),(2006,125907236135081),(2007,1499308),(2008,139101174309024),(2009,139101174309017),(2010,1433759),(2011,139100905971871),(2012,1139516270989172894),(2013,139099899166877),(2014,6715299436706505596949),(2015,13892944031),(2016,5756032705080064180249),(2017,1139544858291314836),(2018,810733705034899477),(2019,1139542113203749021),(2020,129755862401193),(2021,864774699728445464),(2022,12483698857),(2023,10330568523584068886553),(2024,864779643436384284),(2025,12953510067),(2026,7121262956100593066007),(2027,36573843357940076079423508),(2028,88520954216476),(2029,1031427681043259561),(2031,16778911943),(2032,1126026365042745478),(2033,1139542112129917085),(2034,139101979713705),(2035,981897982155915292),(2036,1139548159443640494),(2037,139102986346670),(2038,6678405983748827086872),(2039,130855374028969),(2040,15906349239),(2041,16980041900),(2042,869295345007665312),(2043,18135842811238431282348052),(2044,1040432131384615062),(2045,99135754514013029111234565),(2046,569517707961677439213285941417),(2047,14765645984),(2048,762659319474357767117593583620),(2049,869299194305134752),(2050,12953510045),(2051,972878135497531540),(2052,9150409306713055330424),(2053,9150287705672744869909),(2054,9335178535359059845303),(2055,57128497286855859746668680),(2056,7969916788280344510597),(2057,614092012409978152736477315192),(2058,1139544860371902548),(2059,1044962122311000230),(2060,1117014217448464504),(2061,1117012568382251128),(2062,1130534363924660398),(2063,120960775880849),(2064,1062963875161702575),(2065,9150337241971252297848),(2066,139103590269085),(2067,139104932757588),(2068,9297920205609078169724),(2069,815247201072816281),(2070,262470492295739762519723646982),(2071,9002857884217687482516),(2072,106114684592287),(2073,121509860581523),(2074,5030547674664027125569636388749432),(2075,114911045124112),(2076,139105000128732),(2077,139104932602047),(2078,1535787953053032518),(2079,137455597453414),(2080,125907571695785),(2081,125907840344228),(2082,1044948926493696159),(2083,13134644787616005464132),(2084,8560316177031829520541),(2085,125908309442644),(2086,6641476425017444212745),(2087,589329584920792354773838282921),(2088,9335183032362355490985),(2089,1139532215585505332),(2090,896316943107244164),(2091,1035927981732978822),(2092,1117012568382734456),(2093,9150233644879191466009),(2094,1062977069167222960),(2095,16711753888),(2096,10330568530181138620436),(2097,3136239256746529644569),(2098,1044961021591421101),(2099,869291496783978649),(2100,62871780364728738858016904),(2101,102266461036689),(2102,1139547059999326328),(2103,139104127238318),(2104,1139544860908699805),(2105,8560329705972452130982),(2106,1139548161054572718),(2107,869291495843684413),(2108,1139548158973821085),(2110,954875284611965063),(2112,16980123820),(2113,15637946545),(2114,9335079441322038698152),(2115,824256599484965011),(2116,9335047910078071242792),(2117,69520355926840925008314536),(2118,1950091627557322772),(2119,1391626030229389320),(2120,869287097864093726),(2121,139103792062657),(2122,139103724642409),(2123,9150490368207477612664),(2124,8560320698774204096645),(2125,129757942775919),(2126,1139542112867983549),(2127,8560158547195238596744),(2129,93997782959226897801060393),(2130,9150454360303662465054),(2131,9150611947249232846885),(2132,1139547061609234532),(2133,4706014257261873500687430625394825),(2134,869299194305052705),(2135,981897982156275784),(2136,19647000085756718019190792),(2137,1103502869683200157),(2138,257522661737839316826474324009),(2139,13134568225872583925796),(2141,1139547610560299191),(2142,10330568516987066195975),(2144,73753182891143743202107565),(2145,1387141674136084521),(2146,89464347903039054343880711),(2147,15503909065),(2148,959367338091946117),(2149,118211795673241),(2150,36573843357952170841579545),(2151,13208364209366677250121),(2153,584377824689800799288105926788),(2154,10330505479785952739345),(2155,1062977069368336553),(2156,1052373858783932617113202925572),(2158,10330469431197724491796),(2159,8080529676185585819798),(2160,1117011465112322064),(2161,74961370498663569405911081),(2162,7379508363184359145493),(2163,8486204919017993052181),(2164,1026930677478531177),(2165,1035953269896061033),(2166,8486529193585601749044),(2167,8486529178192438960152),(2168,1035937873579024485),(2169,1035953272043544681),(2170,65894058146376852752597022),(2171,7822230223706731487367),(2172,1878056573507805204),(2173,9335047913926496157736),(2174,1139544861647274177),(2175,7637807818416556523665),(2176,1139532215988371540),(2177,9335169515514951745656),(2178,105015844151468),(2180,1139538262563856553),(2181,8560329707623531487365),(2182,139103052660764),(2183,93997782959210404992327709),(2184,1026935627428962436),(2185,5829819685772747546633),(2186,8560262138234817093768),(2187,31435797881075160144052229),(2188,89464347867006408698503176),(2189,1031444175731146949),(2190,139101979730077),(2191,154485410668564),(2192,16980123837),(2193,4464580496827498176534),(2194,4464575984431777783833),(2195,1603411772693086309),(2197,9002857884217955950761),(2198,9150485859658302169097),(2201,711652309847171095),(2202,864796144030818462),(2206,139102516682905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756146,get4 s2756146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c228caa11479 0x2ac4a986451942 0x104c48789f50a6e 0x2562055c18d0a7a) (w 0x27d405587611b72 0x4402055c18d0a7a 0x14dc32686b10d2a 0x17a437e89b1133e)) (q (w 0x63429e80ab0827 0x281438c40ab93ea 0x196c29b8a630de2 0x274c10e8c668f77) (w 0x25542ac866b10ee 0x22ca335c6e112a2 0x19ac4904811907a 0x14f44fa80ab0f76))) (q (q (w 0xc94408466b831a 0x44048868121208a 0x1eec490865b0cd6 0x63429e89f50156) (w 0x19ac7f9890e8cd7 0x14dc531818d0a7a 0x19ae05589f50cb6 0x18426284411ad5)) (q (w 0x11f4393819f0ece 0x4143ad898b08e2 0x20b44118cf7021e 0x56411686e31db2) (w 0x225c487865510ee 0x23ec50a8a5d202a 0x32144a986290cd6 0x14dc32d87bb1242)))) (q (q (q (w 0x2ac15b89f50ab2 0x1bc40c6853d12a2 0x43e1298f6e820b 0x14f408289e512b1) (w 0x104c05589f5031a 0x2ae29e818d13ea 0x974082c07b2231 0x3ac17e80c2831b)) (q (w 0xf541e88ebc8827 0x19dc6bd8a110d86 0x147419286b68cab 0xd061a082dc8cd7) (w 0x3cca3ddc0d1042d 0x1c40e1481180e2 0x1c60388b088387 0x1a323efc7df106d))) (q (q (w 0x182c307881b0522 0x156e2a2855b0e6a 0x25ca4d8c21d086d 0x20524f2c663219e) (w 0x433c60a877f061a 0x74229481593ca 0x33da4f2c4af094e 0x41c39a49f588ea)) (q (w 0x18a44924a05822a 0x18bc47c4a45924e 0xff43d54a5d9202 0x11d45664a63a13e) (w 0x2b3684888de9587 0x67c2298f330f81 0x13020e1c22d0386 0x33da029c4cb00a6))))) (q (q (q (q (w 0x44476c4ebd9836 0x139e2738c809e47 0x55e0ab847d0ab9 0x3b0623a85451d81) (w 0x3cce0a9821f033d 0x187430f805f0929 0x29f45ef8c5c9ecb 0x32a61538ca897bf)) (q (w 0x3e3e41b8c6d10e5 0x1cc2760ca4b1d81 0x112c08d80a700de 0x2c64162473184d6) (w 0x2c413c902b0672 0x1582121c0970486 0xb6416e43398ae6 0x1bdc37c8ce10c3a))) (q (q (w 0x1a3c6c187170d86 0x101c6584b19880e 0x25f2670c973122e 0x3384494871f190a) (w 0x4421e4ce192e6 0x3d6436086ea9fbb 0x18e42238c529fe7 0x33844bc501584ca)) (q (w 0x28f2670c973154a 0xe2c4768dd5068e 0x182c14682b90c4e 0x1d6c525819f0c26) (w 0xae6331882d1042 0x23b4558910912f9 0x1b8c31386310e3e 0x24d215cc6c10572)))) (q (q (q (w 0x1c342f382f7096e 0x28f41c3867f1a1a 0xae438f871912fa 0x18245a58929044e) (w 0x1f442b08471028e 0x61445d8dc31c6a 0x196c25f42b98ac6 0x2ac46cb8343012a)) (q (w 0x3d2c2038b930e36 0xae436286f112fa 0x370c71a87d10ac2 0x18bc66d860a8573) (w 0x158423882b91292 0x1dba15cc9170cc6 0x3b640cf811700fa 0x89c62c8569028e))) (q (q (w 0x11c423c8f1b1176 0x1d6c525860b0c1a 0xb44371882d1042 0xb4631789170cc6) (w 0x8747918ad11205 0x280c7fa889f192e 0xb540a38dad1f4a 0x1b1437c8ab1071a)) (q (w 0xb4449484071696 0x15cc4aa89490c5e 0x182448b82b90ad6 0xb4609e8bca8573) (w 0xae667082b912c1 0x1c542b08e351bc9 0x15d437586ef0d7a 0x2ad45e790ba870f)))))) (q (q (q (q (q (w 0xae41c38978896f 0x443e842b992c2 0x1582306c00f0016 0xae443f46138ad6) (w 0x198e3658d728573 0xae43b7c1791bf1 0x334a15cc961122e 0x1a445fc489f888e)) (q (w 0xb0e161843091db 0x18362d885c10c19 0x125249ac28f1e61 0xe3c348855f16ba) (w 0xe0a310c61f0c42 0x41c08a8935189a 0x187402f82b08d23 0x1e3c3834bcb8c3e))) (q (q (w 0x4742d583670f1f 0xf046654bcf877a 0x63e5ab8b77031e 0x73a5bbc3191715) (w 0x81c07e839d03c2 0x20c629b8830840f 0x273a4e3c5b1138d 0x2e2e365870b0d56)) (q (w 0x16c42ee82090e31 0x16c4379859d0de6 0x31360a88ed897f3 0x235a62cce35092d) (w 0x271c66dc6f309b2 0x4741d98bee99c3 0x35ec64d895c9b2f 0x23f436b870b0cda)))) (q (q (q (w 0x257431a84471b2e 0x338449189431132 0x1bcc6f082471af6 0x271c29e85b10bba) (w 0x95c7f18a7499c3 0x14ec6708bf90bba 0x1f1a6eac5b10bb6 0xba4253886b21f2)) (q (w 0x81c0c484710e22 0x158c2b08e3501fa 0x21b45288635088e 0x147443a887910f6) (w 0x271c29e8bf90bb6 0x1bcc5148fc51af6 0x16c42ee8dd5049a 0x1abc21842e999c2))) (q (q (w 0x6240e7871107fa 0x158c71a80fd040e 0x9345fc85db14a2 0x2b9a5fcc5b10bba) (w 0x250c03c8635088e 0xba45fc885b12ba 0x3754514824d1f8a 0x8743798d7b0a76)) (q (w 0x16c42ed851d0bba 0xba64e38ce10a7a 0x271c46b8b8b12c9 0x1bcc26c853d05d2) (w 0x253a174c5b10bb6 0x176c41888d78156 0x14dc66d82e90b62 0x12ba174c5b10bb6))))) (q (q (q (q (w 0x1d6c3e6819f1a72 0x1b8c418c82d1056 0x14dc633894100f2 0x1b84174851d0bb2) (w 0x21dc42c82250b62 0x5240a78734938f 0x14840cf8b09099a 0x250403c88310a3e)) (q (w 0x21dc11289550b26 0x243a573c82d0eb6 0x15cc4a789d31f16 0x255437086e315ce) (w 0x1c4433f8877044a 0x177c12681e11242 0xba42ca8951138e 0x1bcc2d88a2d11f6))) (q (q (w 0x1bcc2d88d7b10b2 0x16c44598f5514a2 0x35ec4a849c7950a 0x35ec61349d38c52) (w 0x2ac4a78573145b 0x1bcc2d882e9138e 0x41ac06584dc938f 0x1e4473846710b6)) (q (w 0x12c4797895d00c2 0x20ac4c587cd0bde 0x257c31786e31046 0x155c28e84411ef6) (w 0x7940f3866d0bbe 0x167483c839d03c2 0x250c43c870f0e16 0x2ac36a857f0ad6)))) (q (q (q (w 0x16c437981cb138e 0x35ec6ae40cb85d2 0x2407d81cb8aae 0x1c3c1ce870b039e) (w 0x102438c40fb8daa 0xbfc16e83e101f6 0x1c3c385859d073a 0x1bcc4a786d50afe)) (q (w 0x2ac06582e90b62 0x16c47db870e81f7 0x4ac0e541e18de6 0x16740f081cf0012) (w 0xf24055894f0afe 0x3ec659870f0e16 0xba42d886f30dfa 0x1d041b340fb8196))) (q (q (w 0x78641681110397 0xc7c76686e3142a 0x7965168c4914ea 0xea41d98a150e1d) (w 0x54479141e583ca 0x277448788b303cf 0x248451488fb1696 0x21620f2ca2d03ca)) (q (w 0x87411585df0a76 0x15ac43b889703ca 0x1bcc06580fb0ae6 0x235a065c2e90b62) (w 0xba406585830aee 0x3ee1d98f2c8197 0x21220f2c22b18d1 0xe4a1e4c231044e))))))) (q (q (q (q (q (q (w 0x1dc63443e180be 0x271e1ea8d948813 0x23f21eac3d50e21 0x1d82516c8fb0a7a) (w 0x31a2528c9650a7a 0x1e44a04ae78c62 0x111c2f74b0990b2 0x2fe603c8c689717)) (q (w 0x2572633c5150d6d 0x15cc6324cdb987a 0x1c4433685ee99c3 0x238a6f2c98b1bab) (w 0x31a46fcc7e514ee 0x3cc62b98d749d9b 0x25727a5c0771dad 0x3dee47389650c6e))) (q (q (w 0x3e2e4b1853d12ad 0x2860a280a10371 0x5b40508b790015 0x15dc1298b8702ee) (w 0x2862d885c50b82 0x2e1e288800f092d 0x38527dbcf070709 0x14c47c14e1584a6)) (q (w 0x94c05085dc9feb 0x10f42b040a18aee 0x35440078011208b 0x16c42e085770a56) (w 0x41ae2bb8e6c9aa3 0x38542a48d510141 0x388c0504d51a0d6 0x15dc12985bd2202)))) (q (q (q (w 0x232a050ce151aa2 0x2847b08c3707a2 0x30de2988dfa8143 0xce2050cfb30141) (w 0x2dd4798800b19ba 0x94c2bb82e90142 0x2dd61208dd28143 0x2b626a8c0070311)) (q (w 0x123430e45b78b6e 0x5fc21d4dfb8d36 0xef44d44e15830e 0xa6c23e828a9353) (w 0x41e61a680ee88fb 0x66c0d0803f0899 0x954076403f9ada 0x390c02f8eb0889b))) (q (q (w 0x446c2dd854ea0f7 0x424636c90af20ff 0x414284fc3bb2185 0x1b0471350518c8e) (w 0xa145d98b04a143 0x42ee1ce83e6a173 0x67c02080430c1d 0xe6c30b40439186)) (q (w 0x10cc17882dd1556 0xe6e2038af1086e 0x2f1c16083ed14dd 0x254435e86c104ca) (w 0x8a41988b2f0dd6 0x22c4a0863310b2 0x6e45bf88e500c2 0x22cc552895314da))))) (q (q (q (q (w 0x3acc0b587db02e2 0x256c1da8175112e 0x3b8c47d858f13e2 0xb0230bc897048e) (w 0x29b6198807b14de 0x94404580b320f1 0x28f453688590a76 0x1b041328bc707da)) (q (w 0x23943138b170d7a 0x1f6c73786ef0dd6 0x23ec1d9816b02ea 0x22cc30b82231dc6) (w 0x163c597895102e2 0x185e1ae8cca82e3 0xc537cdad086e 0x2bc62038f4d17ea))) (q (q (w 0x2a9477186fd1482 0x29060b88921153e 0x256c4f881a717f5 0x5c60b889211482) (w 0xacc6c790f716d9 0x1b041c6838f0632 0x69e2c78ae90dd6 0x5c67718aa502e2)) (q (w 0x1e2c5258b83219d 0x3f4c49083b510e6 0x1b143608e4711ca 0x21ca520d02712b6) (w 0x2e0c6e24a9f8f16 0x136c59182cc96ff 0x14ec125865901da 0x2c2444b88e506a2)))) (q (q (q (w 0x36046f4806100fa 0x2dfc3a98f191166 0x11d44a8862b093a 0x2e0e0b88877204e) (w 0x143c2ad8115222d 0x1fb45258dc50aba 0x9945858297153e 0x1af472388e500fa)) (q (w 0x5c443b83b51706 0x409c4ad84750c56 0x2c245a8429792a2 0x44410e82551012) (w 0xa3444b8af1182a 0xa5c4908b93200a 0x254424e83611482 0x409c304817110ee))) (q (q (w 0x11142cb8814852f 0x1d4c284898b1496 0x26340cf8ae50eaa 0x142623a862b0c12) (w 0x1064287cfb51b59 0x248428482271166 0x391c472807d190e 0xa5c47d83570da2)) (q (w 0x5c443b902712b6 0xe3214bc60912a2 0x3a54459455b8d8a 0x21dc14b814702a6) (w 0xf0c219429782e2 0x254a4c6c24d0b2f 0xa5e14b8a41954a 0x26aa54fcf150dd5)))))) (q (q (q (q (q (w 0x44486e87551466 0x2bc6568902e9357 0x282a5a8c0ab11f9 0x192c36686031c1e) (w 0xa54187837e9707 0x15dc2f0430f8f3e 0x383e38f87dc9bd3 0x3a566b18473094d)) (q (w 0x16086811f0009 0x43614d84790c21 0x15a2759c6310dc5 0x1c6c34a8f15892e) (w 0x409e28884969fa7 0x40525b9c5bb16e5 0x43643c8502f8232 0x16fc2a850798f16))) (q (q (w 0x409c12085e0a17f 0x430e2b185610312 0x1772868c4f10bb9 0x61475750d98b5e) (w 0x3bf61188efca1b7 0x430c28a84070e35 0x167c6ea50c3892e 0x158287bc3a90a96)) (q (w 0x5cc2b351078aea 0x1b5c68651098aee 0x45c3994d0d86ae 0x1b642aa51178212) (w 0xb0c56251198ad6 0xb0e1ab8c930716 0x153a76ec07d1db9 0x156c5a551298ad6)))) (q (q (q (w 0x153a897c4070ab7 0x2eda898c6cf0b7e 0x160c85f4bb785de 0x1be4827861ca17f) (w 0x1a3c32386c30dee 0x2ac4bf504f9762 0x44e636e8556a26f 0x3bba89dc2a50589)) (q (w 0x395443a4eef8a76 0x450609a8554a27f 0x3d1e1ab8f4717c1 0x450e09281330fe5) (w 0x1fca50cc1751431 0x368a8a2c16b02ea 0x111c4a74da3826e 0x1fca4edc58313b6))) (q (q (w 0x399203fc08b00fe 0x41c395408b9466 0x16cc6ba89568e57 0x451e2c585c30b7e) (w 0x3b028a4c98b1dcd 0x662760c07300d6 0x2bb4160514b8ea6 0x23b624688ec8583)) (q (w 0x1552576c64b154d 0x8b485845fb8bf6 0x453614a8382a163 0x1ac14d8745033d) (w 0x3d6c1ae82dca29f 0xda40a88ee89eb7 0x16ec5c34ee98222 0x45462ee85e10b5e))))) (q (q (q (q (w 0x33d28a9c5150acd 0x1f464f4cf580fa 0x455e2468560a2ab 0x351a8acc07d18d1) (w 0x3f40f64d478dba 0x4445b4515b81f2 0x45762cd81d496d3 0x7d289cc5af2271)) (q (w 0x332a0f7c1ef1636 0x443c1c14b1b96b2 0x138c229510f852a 0x457e28e85e288a7) (w 0x37528b0c26518a5 0x37564c58f210752 0xb1a376c57d0dd9 0x121c7a95163869e))) (q (q (w 0x117622e91409ea7 0x18b454482951499 0x29342259078949b 0x4c485f4a4d90e6) (w 0x2d4e2df8b528263 0x154a854c6cb2151 0x1a0482e50bf8b7e 0x19e432786baa0bb)) (q (w 0x3374240800aa283 0x38c62308e3099bb 0x3628b2c5af1f05 0x158447e43218642) (w 0x23ec38a853d0c2a 0x163c6bf8b3f0d7a 0xfac32b83eb000e 0x459e37b87148c2b)))) (q (q (q (w 0x20728b4c251203d 0x158c71a916b82da 0x23ea30ac6150b1e 0x185447e853d1c56) (w 0x45b605589068c2b 0x23f28b5c17722d5 0xb728b6cc4522da 0x38e4516516f863e)) (q (w 0x4fa8b6c90722da 0x373c6825171800e 0x45d61248d3aa2e7 0x201e31988070c1d) (w 0x20727fac5291fe9 0x1baa8bbc18702fe 0x182a8bcc7150d7a 0x38d46b7517b88e2))) (q (q (w 0x2d948bec5611adf 0x22a28bcc57522f2 0x45fe1f6840d1daa 0x23ea8c0c5751b15) (w 0x45ba8c1cb3f0a7a 0xe6435d86b905fe 0x46160c28b94a2df 0x17745bc8e5922c9)) (q (w 0x11e425651878ad6 0x462e03d8ee0a313 0x21b44278fc50811 0x8741298255049a) (w 0x10046658b5a8813 0x463e1e18434a31b 0x330201cc03908d9 0x1782499c2671266)))))))) (q (q (q (q (q (q (q (w 0x185c21851918a26 0x91461990668c2f 0x30ce1c38904848b 0x2bd40aa82930e89) (w 0x27660a389d8a0cf 0x30cc47e91831209 0x464e2868a789867 0x426a8cac3c31119)) (q (w 0x15d45b2509b8cda 0x46663138b18a32f 0x37a620f8a3f1bd1 0x466e29e88fd0a6e) (w 0xd4c480918b109d 0x462e61983251b06 0x14f447e85311bd1 0x2b8484d8b8aa33b))) (q (q (w 0x23e415b89010cbe 0x18f4359509b8bd2 0x34d41c2519f8d1e 0x1adc1f686f7170e) (w 0x184269ac71b0e2a 0x34d43458f0b1a72 0x19ec8cf8901052a 0x3fd2308c8f90c76)) (q (w 0x426c5d88de90dee 0x4674671861111fe 0x1de44c58a4b2316 0x20b441188210f3e) (w 0x466c47c863b0dc6 0x23f461986e111e6 0x5e42ad46118a7a 0x14f447e8611080e)))) (q (q (q (w 0x13dc860865e8ab7 0x374c21a86118d76 0x1a0420485310bbe 0x1b0c37b86951f06) (w 0x3ebc5a5871b0d7a 0x18c429e88fd080e 0x30cc48086e1056e 0x45fc20484369a6b)) (q (w 0x1e7c3188d3511e6 0x156c4368eb3105a 0x338a204cc331202 0x10e2204c4090696) (w 0x327c10e821f232a 0x103447988a902a2 0x338c38d82d5080e 0x2eac47c863b00fa))) (q (q (w 0x21b42048d830d1e 0x23f461982b70ab6 0x14bc6c444098a7a 0xcfc5f988ca8ab7) (w 0x34d651f91869197 0x128c46889f322c9 0x15ac86390ed0db2 0x1b6483f8f828947)) (q (w 0x158c07c855291a3 0x442c40e88d10b5e 0x455c36c88db0552 0x2974615863b0bca) (w 0x189c2b584a311f2 0x128e33c8f7e8553 0x31642b0481da236 0x31665c3856691a3))))) (q (q (q (q (w 0x1cb2190c5190641 0x28b228cc07300d6 0x11aa6c4c5770b06 0x154c27784bd0db2) (w 0x15c42b044bd8aa2 0x41fe2bd8d909bd3 0x426e721907b0929 0x241a615ca5d1856)) (q (w 0x413c46d50c18e3e 0x45962d78ff4a217 0x45fe2a089350705 0x16667fa85991761) (w 0x462e23c84730ed9 0x46562b08e35204d 0x166629b85990ba6 0x23f429e916511f5))) (q (q (w 0x14442b045998b32 0x357e6488d5ea2cb 0x39ea5ddcbf31775 0x33c209519b9c3a) (w 0x38ca209c33d047a 0x3134454519d8a72 0x15cc82985daa33f 0x2d4666b8b510a6e)) (q (w 0x41c438890b320dd 0xf2c2e58f830b72 0x23b631e88ec8b97 0x414c1748ff50bb5) (w 0x16642ee4d899b12 0x45c53c506f8bc2 0xd7c0bf838ea0e3 0x12ee1a984baa167)))) (q (q (q (w 0x33aa5fec13517f9 0x185448251a18662 0x185438f8d348c2b 0x377466b85c68c2b) (w 0x15c430a89070daa 0x171e2b8856322d6 0x3e0a30ac64f0d69 0x348b846b58b76)) (q (w 0x12c403c90369a6b 0x45ae10e9186a06f 0x21b447c807915c9 0x14dc427851d08e2) (w 0x41bc0a385db04aa 0x171c2b585630c26 0x171e8b58c330552 0x1b54572c6f12071))) (q (q (w 0x1ad62d786b49867 0x311448250398b8e 0x21dc0f08896a2d7 0x15dc1d483cb0dc6) (w 0x14c433e85db0e22 0x274c5728957142a 0x29d4880831f0196 0x1bc44a78c4919ae)) (q (w 0x78638f895b0156 0xd601a84fb08d1 0x3f3227dc1150e55 0x1cae35c87150df2) (w 0x274e0ba816b0fb5 0x28561cc82f12209 0x71c1c980d70421 0x3aa428141c786ba)))))) (q (q (q (q (q (w 0x672108c6790db2 0x44444c4df99bf2 0x213a754c8fd10f2 0x393608888f91c9a) (w 0xa342888aaf057d 0x41ec758868f092a 0x2052557c63d1c86 0x2d428148158c12)) (q (w 0x53c39640b588c6 0x3e44c141498292 0x1b241cf83a31906 0xe8e36d83570bca) (w 0x17941568da505b9 0x421a156c3a30db6 0xde2641c2ad06ae 0x1b6c14085ff05fe))) (q (q (w 0xe8c1568c8320e6 0xb72156c3570bca 0x3be433d837917aa 0x1b6c14290990bfe) (w 0x18745b382af087a 0xab41ab85e50c3e 0x1b6c6d243a38d1e 0x180c582843a8bff)) (q (w 0x1874157843d050a 0xab436d85e50c3e 0x367a156c68f0746 0x2b3c2ef43a3887a) (w 0xab2252c51d094a 0x89c44342ad8c7a 0x2c160ba8bbe959f 0x2d9e1ab8ae31665)))) (q (q (q (w 0x21dc5dfc53d10f1 0x239429e88e697ab 0x1b6c1408f629907 0x1b6488d85fc9b3f) (w 0x3be629e89649b4b 0x12447094f6392b2 0x4d426b42af855e 0x16ec3e94491824e)) (q (w 0xd745184e138b5e 0x388e12a8e22a0e7 0x137e12083d109bd 0xf5267cc11119f1) (w 0x413c46f43d58d0e 0x1d9c2a087268d0f 0x152a843c06b00e6 0x16ec4985071a0e2))) (q (q (w 0x1b2c52850998b5e 0x44062de910094a3 0x2872882c1792289 0xf348954a1d8dba) (w 0x43fe11f90fea257 0x3d52740c5bb1d01 0x4f485c51458b8a 0x27ce2bf89f2a173)) (q (w 0x44c28b8c6f71695 0x19342ad51318b02 0x276e2bb89da8ab7 0x266a7a9c5731ea5) (w 0x18d46c2499b8dae 0x2b0e3198ac29b0b 0x404a8b7ca1522dd 0x18cc67a50138db6))))) (q (q (q (q (w 0x4586316916099eb 0x355a662c3311989 0x41c0a64d578db6 0x37e60c98df8829b) (w 0x453a079c62d01e5 0x1f4760514f82aa 0x2a611080a89d83 0x3b3224cd0c30931)) (q (w 0x18a40214ecd8326 0x253431789768087 0x25dc3148970a187 0x468e29b8c7aa30f) (w 0x4696486862f1229 0x469e4428119120d 0x9ec1d28ac722c5 0x4192563c5e50bfe))) (q (q (w 0x115c25151638696 0x128e21e8e4288af 0x46a6008800f0016 0x38ba8d5c6f71761) (w 0x28f43d551ad8b66 0x25c431b88f08f57 0x237c31b8924a35f 0x46bc38f8c7b1b06)) (q (w 0x297c55451b18c4e 0x46c47d3868f14bf 0x31ea7d3c5370c4e 0xc4430f51b19b06) (w 0x31ca188c6c31556 0x14c485791a90c6a 0x1a3c8d58aa10a52 0xbc167461f8c4e)))) (q (q (q (w 0x9dc35d853108d2 0x43cc1a3867b1f5a 0x187e313861f178a 0x146a7d6c71f123d) (w 0x18bc44e51a98a52 0x18ec47851b3912a 0xd3c87451b5929a 0x254c31888e4a36f)) (q (w 0x2f2616a8bc8a373 0x46ee4ae853d12a1 0x46f605e86810a05 0x3c528dfc2e10be1) (w 0xe2a8e0c00d02fe 0x3405151c38806 0x14f449151c58012 0x322415d51c79242))) (q (q (w 0xe561ca83809913 0x2e728e4c13306e1 0x1b4c33b91cb9782 0x16fc2c08e44a39b) (w 0x14ac29990ae9c8b 0x47462d98de2a39f 0x23e20d3cb89034d 0x14f44a04b899dc6)) (q (w 0x42ba8eacb3f23a7 0x43442f051d79c02 0x4766125901ea1a3 0x257a80fc5c5203d) (w 0x125c88351db8156 0x133c2ba852d1c6a 0x15d42e285daa3bb 0x30a47ca51dfa3b6))))))) (q (q (q (q (q (q (w 0x17148ef91dd23c3 0x47768ed857505d2 0x38d42b0852d092d 0x39aa24bc4cf0bb6) (w 0x171417491e10b8a 0x14c47ff8f948a5b 0x2a1654291df8b8a 0x43542238dd50ea9)) (q (w 0x35ec08c896921e6 0x477c37985471202 0x15dc43e85df128e 0x476c2b9856b12a6) (w 0x21748ee89750a5a 0x43ca8efc5c5228a 0x24540a88c9f1422 0x477c4938e8b07ae))) (q (q (w 0x177c54288b9044a 0x21f44a380790b8a 0x14b48ed85730aee 0x451442e91dd12ea) (w 0x409433b90d6950b 0x409631390f3178a 0x46448086d71f85 0x409410e8bf90206)) (q (w 0x254c2bb887d0bb2 0x251c8a2885d0ad6 0x25d48ed852d0ae6 0xb72296ca8523ba) (w 0x2a16363835d1d5a 0x437a5fcc0ab1145 0x14f44b342338466 0x160c2bb8fc392b6)))) (q (q (q (w 0x283e50786eaa04b 0x1e4a86bc5311f21 0xfb44ca4d299a52 0x4776622895aa1bf) (w 0x1f5453c85192311 0x146629f85411d2a 0x256c29e8a2712cd 0x23c2513c8f10d9e)) (q (w 0x218a513ca271c8e 0x18e475a51df80f2 0x1ddc625838a9d6b 0x27ec3c8891b07da) (w 0xcc44708f51107a 0x228c431892f023a 0x874123825104a6 0x1bbc3528ce49897))) (q (q (w 0x163c37586bd0e2a 0x8ec62588be99cb 0x1ca44b8862719ca 0x1bac6c686ef0d82) (w 0x259c2c78a0f144e 0x2cfc4ad4729870e 0x13dc6a247298e52 0x4541714c4b8982)) (q (w 0x1ddc3cc8a33106e 0x33961c1879b100a 0x35162ba85811f85 0x289c4a6902f141d) (w 0x25c46a28729110a 0x1ca4714895a8e53 0x2d8c6a28d8b1a8a 0x1d9c07a87268e53))))) (q (q (q (q (w 0x262c2f980211ad6 0x7242d9859c8043 0x7262d788c881eb 0x259a464ccf70dc5) (w 0x284c3f8853d02ee 0x283e8128ec30372 0x20b43cf8c951ef1 0x24ec4b34a13828e)) (q (w 0x284c0b5816d1236 0x1e7c507823b117e 0x33ec7e14a0f905a 0x26c0d290291a6e) (w 0x1a9c38b4a13a04a 0xbc450a83e7073e 0x9e41b88f13058a 0xb3a513c41f0266))) (q (q (w 0x1eb421383250c8e 0x2f241c282b5131e 0x289c1b8828d0752 0xfcc099800704f2) (w 0x1eb2513c92f1236 0xea464ac42718b6 0xaea67dc3f306e2 0x1a2c14a8ae11002)) (q (w 0x23545d8871512ee 0x9741428971235e 0x289c478833119f6 0x14f44b381791236) (w 0x944431821d028e 0x94c497823b117e 0x409409981b9048e 0x409411d81b8850b)))) (q (q (q (w 0x12fe04a84be8577 0x12e615384b90c41 0x30ba13ec27d059d 0x18861a78c1d1f56) (w 0x1c62400c44f20f1 0x1440724a278dee 0x39602b834d016e 0x3076611816b1ef1)) (q (w 0x30be29e8cb31c8d 0x461a60ecc1d1235 0x1b8a67dcc2d1f4e 0x25ec5098cfb141e) (w 0x30bc4bf8361125e 0x32cc60e837d0322 0x341a0c8c5590a7a 0x3f3479b497b9426))) (q (q (w 0x30841b883591792 0x29240b7809104f2 0x30741be897b0322 0x64629e8cb312b6) (w 0x1cdc50e8ae32175 0x40940da473786b6 0x64465987372052 0x381239bc53d12b6)) (q (w 0x6460c88737204a 0x126a27fc4ff01d5 0x2ff452447378c8a 0xd94636836892f7) (w 0x283e65a896686d3 0x3e42524c5372369 0x29240e4857f0906 0x256c36c845b08ae)))))) (q (q (q (q (q (w 0x46d48d786270a7a 0x283c478863112ee 0x46d431889770bca 0x1fc222bc8f1235e) (w 0x2702241c17702da 0x6446d04a0f8b5e 0x15444b38463217e 0x16ec8508e310aca)) (q (w 0x15962c186dd026e 0x1a22524c31306a9 0x292435b86b90bf2 0x27dc38d91350aaa) (w 0xdf429485830d2a 0x15947c886dd026e 0x2f1a2fcc1f7141e 0x2d9c1ab8175163a))) (q (q (w 0x235436e85f91236 0x17e64e085bf026e 0x8ec15d897b0365 0xaee2c186dd026e) (w 0x17e41298b492321 0x15947c88583026e 0xaee15d88bf141e 0x2f244ff8fdf0ac1)) (q (w 0x17e60c8896704a6 0x17e40d98a130371 0x259c6088e371bce 0x27042df82bb0322) (w 0x160c50785651f22 0x34c20c8c6dd026e 0xa140da42bb8d7a 0x6444ad90290fe2)))) (q (q (q (w 0x17e60b685628acb 0x256c29e89670aca 0x14f44b385770322 0x6d22b2c19112b6) (w 0x15940bb80850aee 0x6444ad853d12ce 0x25fc32c86ec8acb 0x256c29e89670aca)) (q (w 0x38d44b345658322 0x4cc09287f10a7a 0x6444ad8565035a 0x14fc2a0876c835b) (w 0x40a40d68b9e8ddb 0x159409981250906 0x6444ad853d12ce 0x1596376854a835b))) (q (q (w 0x435a2fcc5770bf1 0x25dc2f08b792356 0x24bc1f98385052a 0x14f44b3857711e2) (w 0x1b8c416879f0646 0x5cc0bc88bf1236 0x259c0d68457028e 0x158c0c8895b0a7a)) (q (w 0x256c29e89670aee 0x3afc4bf41738322 0x14f44b38173035b 0x259a0b9c19112b6) (w 0x6444ad853d035a 0x120c0d28284835b 0x6444ad853d12ce 0x15dc2b181ad02e6))))) (q (q (q (q (w 0x6444ad853d12ce 0x64608e916082e7 0x87411683231245 0x31042d48a78835b) (w 0x11e42398267035a 0x1f440381131596 0xa1614a844712c2 0x19ae15f866b0961)) (q (w 0x2b2c12e82bb0e29 0x1462376c44700fa 0x1fa44f4854b09ca 0x1fd43fe8a4b0f9a) (w 0x13ac53c476d888e 0x19aa275c4470a96 0x1fac3f387790f96 0x1db45c5866d09d6))) (q (q (w 0x11cc37682670206 0x201c47e8acb08f2 0x163c43c902f00fa 0x257414a8961088e) (w 0x13ac5c5466b965e 0xdc44f5898b0206 0x11e45708ad31006 0x201c34586971132)) (q (w 0x258414a866b050a 0x99c12e84470c66 0x182432f826511fa 0xa1615b849d0bd2) (w 0x6b62d581ad1881 0x4a420b8bed0fe5 0x6b444c8ad30272 0x303c25b810312ce)))) (q (q (q (w 0x111c142891114fe 0x197c13288fd04ba 0x127403e85e90c12 0x32042f74285856e) (w 0x9844f48abd0a0e 0x168c4c587770f96 0x31043aa87570b52 0x4214491822d0342)) (q (w 0x111c31c85e912ce 0xadc81788fd00fa 0x168e0c788b4896f 0x1f422381ad096d) (w 0x10e20d6d02f11fa 0x9341e78b591996 0xa1437444b78bd2 0x23f436886390be6))) (q (q (w 0x15240c98593205e 0x2af44f48507093a 0x1d2c0574285888e 0x1de46608cc505ca) (w 0x14fc01385a7099a 0x1db43f482670a96 0x141c14287ff0ffa 0x111c31c89e9157a)) (q (w 0x2d044af81d700fa 0x40bc47e86d112c2 0x12742a481930b26 0x32448c98166804f) (w 0x6743c282270a82 0x262c6468a4b0342 0x1f3c3e387c50eb6 0x25845a0895f004e))))))))) (q (q (q (q (q (q (q (q (w 0x23f4368807d0c72 0x15240c98593205e 0x12dc4914027893a 0x40bc47e86d1004e) (w 0x15240c98593056e 0xdc4b34027893a 0x40bc47e85e9004e 0x6b444c4027856e)) (q (w 0x1e1453c4027804e 0x2af48338507006f 0x16a44c587cb13d2 0x68462087550eae) (w 0x1f42238639045a 0x59e823854a815f 0x23f408182b71c05 0x248c08988990232))) (q (q (w 0xe2c1468cee835b 0x2b8c12e8b43081e 0xd5c53f8b671b42 0xa1636885e9056e) (w 0xb9666f8935164d 0x3da0cac1950701 0x6540cf81510a7e 0x1d74089875b0f3e)) (q (w 0x3e1c08b81090e5a 0x18e403e877904c2 0x3e1c1728397222e 0x1f43bc826112c2) (w 0x445c08b81090c72 0xa1438f896481ef 0x18e407b81959222 0x23f403e8193088e)))) (q (q (q (w 0x65207bc103205e 0x445c07b83ab05ca 0x23f40c9844712c2 0x1f43bc8261205e) (w 0x45c08481030c72 0xe142118b2681ef 0x24440aa8af50526 0x3dc38f8965050a)) (q (w 0x64c22386390206 0x1e7c81788fd00fa 0x216a07bc7790eb6 0x68477e821d138a) (w 0x1d6c03e80f7004e 0x216c80f889881ef 0x68477e821d045a 0x259c3ad807d004e))) (q (q (w 0x7cc44c419581ee 0x654081811304c3 0x23f415b80f712ce 0x23f207bc5e9205e) (w 0x40c08c811304c2 0x152a0cac5e9056e 0x208c10e89eb17fe 0x27c44b28e5f18d2)) (q (w 0x9c03e84470c72 0x59a0cac967032a 0x18e407b87eb0ffe 0x27a20b3c195088e) (w 0x1b4425b4261a2be 0x1f3441586e312ca 0x16ac44c824d04c2 0x18e415b854b0b3e))))) (q (q (q (q (w 0x40bc47e8195088e 0x9e0b38923004e 0xde31c8445006d 0x2dc448881510b45) (w 0x1d6c0d0819d043a 0x59c49180270fd6 0x9e81788fd00fa 0x2af42838047006d)) (q (w 0x3dc3e787ff13d2 0x6542238961035a 0x11e4222902c806f 0x59e6cd847e808f) (w 0x148c11883311a55 0x124222877f0fc2 0x14fc283804702ce 0x1f3c3ff89e9157a))) (q (q (w 0x9c0d6803701ee 0x18e44b0807d032a 0xa9c5314027888e 0x66c40881a0806f) (w 0xc04280868881ef 0x2064749880e82cf 0x1c7c48241958f42 0x98611288a8835b)) (q (w 0x36b2142c4630aa1 0x110456142e5979a 0xd061a683408603 0x2cc2207c5151551) (w 0x16cc7c186951546 0x460c47e85750bb6 0x13648b585cc8847 0x176c8b686fd0dc2)))) (q (q (q (w 0x108c8c188fd0aea 0x38d48cb8e868847 0x118e8c188fd0aea 0x118a211c42316c6) (w 0x108e5b18423099e 0x108c29b852908c5 0x117c04a84ca8847 0x11fe04a8d4088c7)) (q (w 0x32da250c67b0941 0x9045d244b78c76 0x148e3608a848a03 0x68403990871ad5) (w 0x6b621181ac8b47 0x241a335c63d1631 0x23d4376c71f190a 0x108c4828cb1080e))) (q (q (w 0x262c03e85a28e97 0x20b44118c690eb6 0x23ec55f86e30226 0x30cc4cf888d044e) (w 0x414c1df85cb10da 0x23e452e86971b12 0x3d3c5a88a7519ae 0x1d2c1be871f120e)) (q (w 0xc0a3aec423120a 0x19ec30a476d806a 0x1dfe2c1906e8c2b 0x11c460d861311f9) (w 0x28ec291838c8f0b 0x9f604a827c8a47 0x23f429e87bf11f5 0x43c29191771b9e)))))) (q (q (q (q (q (w 0x2974753840304fa 0x23d47cf834f0c4e 0x18c446d90ed0eba 0x108c482874b1202) (w 0x148e81c88fa821f 0x102447d8e010d69 0x23d4203800311b6 0x196c24c47a18eba)) (q (w 0x38d42b086bb11b6 0x28b427e84091b86 0x1a5435a8f8311f6 0x17547d7871b0696) (w 0x101c3a587a104a6 0x1d7447a91711fea 0x2afc39d88a48f43 0x3ab42b9828d11fe))) (q (q (w 0x1b1455585db1726 0x2d2c34586bd0d86 0x28b47e285ab0e36 0x101c3a5890111f6) (w 0x94c3d091711fea 0xd3c64b8bf5111a 0x9342118905120e 0x1efe3ae88f51d16)) (q (w 0x3e0c3e28d170a05 0x1a2c34a80791b8a 0x23e43c282ff05fa 0x24046458faf0e36) (w 0x3fd408784070e96 0x325c12a884f22e2 0x21b43d087bf069e 0x1d2e3ae88f504a6)))) (q (q (q (w 0x23f43dfc153193d 0x102403b88fb0b8e 0x22a4427874b11b6 0x94c120825510da) (w 0x1d7447a810f043a 0x177c3d08423120a 0x23d48b88ff50f42 0x34e4307410f8eba)) (q (w 0xfc439f474b8706 0xd3c3238c7a87e3 0x23f42bb906e8e7f 0x1d763bf88fb0a7a) (w 0x1c7c4838cd71b11 0x1dfe47a8423120a 0x1e862118c3b1209 0x1f863478a75120e))) (q (q (w 0x1a2c1df8cd91cbd 0x24040d6890714ea 0x108c48288db0fc2 0x6b647a810f11e6) (w 0x2afc2d1c22d0b45 0x23e447d888d1566 0x30cc2e585e90c52 0x241c1df8b5120a6)) (q (w 0x21b4211890511ea 0x1a5c0d682b70efe 0x262c416875b0d2a 0x14415a41ad9046) (w 0x9dc16382cf0b97 0x6b23bfc3470c9e 0xefa0d6c9010f42 0x241437186290e3e))))) (q (q (q (q (w 0x240447a81ad0846 0x6b453a90c0835b 0x6b6211890511ea 0x19b435b851d206d) (w 0x23e447f8abf1716 0x23d437681ac877f 0x3af20d6c423120a 0x23cc211890514ba)) (q (w 0x12c2376c901021e 0x147427587a180e6 0x65408686bb008e 0x14fc74a868b0cda) (w 0x240c55f83bf1716 0x23e4222810f11e6 0x241452e890111fe 0xb7c26d85230846))) (q (q (w 0x1bf40d68ce30696 0x20c44ee8260808f 0x3fd442786f700f2 0x6560d6851d0a76) (w 0x338c1a59065008d 0x38bc4464047835a 0x2afc838859f0b56 0x182c3c2847311f6)) (q (w 0x43448188ff088a 0x241452e810f11e6 0x43648088f90846 0x2234670875b1c99) (w 0x95435a882d1db2 0x1b8c4ec821d049a 0xaa42b5906f0b8e 0x98621189050ab2)))) (q (q (q (w 0x189c1f68f030dc5 0x1a545f186b90e36 0x24140d685990d6a 0xaa608788f30846) (w 0x954313904d193d 0x2f8c35c88f9043a 0x14a434a8d110bbe 0x13ae2118905035a)) (q (w 0x23e4376807d2215 0x5641548c9f1916 0x1b8c0d6826111fa 0x108c482810f11e6) (w 0x1adc3408e608a47 0x46ac3478ff51f06 0x8745d286ed1b06 0xaa427586e30a46))) (q (q (w 0x23f40ac8423120a 0x43c47981ad04c2 0x108c61589048a47 0xaa427585231916) (w 0x43c47988fd02b2 0x312a130c1ad04c2 0x196c753868b22f6 0x14f447e85731fde)) (q (w 0x16640d6834f11f6 0x11c327810c8553 0x1a2c34a9053120e 0x208c4c589eb0b32) (w 0x292c154882b0f9a 0x413c48086e31042 0x241429e88fd19c6 0x23ec20488db0846))))))) (q (q (q (q (q (q (w 0xefa023c261035a 0x1f3415480470c2a 0x2084415898b1496 0xd3c67186e31046) (w 0x108c482904f1202 0x98447d840911b6 0x43b2023c599035a 0x338c313861f1d4e)) (q (w 0x108c482904f035a 0x874120919e821b 0x65471785df1566 0x1b8c0238df511f2) (w 0x102447e88db021a 0x6b413088fb0a7a 0x43c4798423120a 0x4362989140808f))) (q (q (w 0x43e2b281551ad1 0x6b420f8a3f0eb9 0x327a023c04710da 0x1620cac079044a) (w 0x232c58d40598a2e 0xf447b08e5d035b 0x6b2130c2530dae 0x6b61a783d10dae)) (q (w 0xa3c3cf87791911 0x16ec5c289628553 0x16ec5bc8962877f 0x19b465e44099c2e) (w 0x108e4cf89a112ba 0x10dc5f186a71d75 0x35d47c544eb880e 0x16f45d2451785d2)))) (q (q (q (w 0x103463a88b48a47 0x17042ee459987da 0x15242c982e91f16 0xea45f745c78dc2) (w 0x26fc75480470c2b 0x440436a8db3139a 0x336a2e3c5c7129e 0x144c4f588991c3a)) (q (w 0x1784411859f0b8a 0x253c2c986e30bba 0x171c7a18bf314b2 0x144e4a186e110f2) (w 0x2fcc21983ed06fd 0x16c42e089631e86 0x24447d988e7052a 0x111c42a45c79d16))) (q (q (w 0x11c353c66d12ba 0x31247be87111c3a 0x1a7452c894f0b62 0x1b4c35346b592be) (w 0x273487e8711008e 0x262c35a8f8b0b82 0x3e4c47386e31046 0x257c34e8a59129e)) (q (w 0x189c32286471286 0x1a7620f895f2126 0x3c5c2e3899f12b9 0x20b4411879f1316) (w 0x239c023894f1d66 0x144c7d98261148e 0x1a32130c69d1286 0x292c2868ae1061e))))) (q (q (q (q (w 0x239c759882d1042 0x984333895d1f62 0x98634e8e8b1222 0x239c4a190411775) (w 0x18a4318862f12ba 0x20fc3d2869d04c2 0x98637e841f0e46 0x1ac4187c69512c5)) (q (w 0x19dc29b85b10b82 0x18bc4ae89431af6 0x144e37886270c52 0x293c2d885c1061d) (w 0x14dc3788d7b0c9a 0x44c116803e8b8f 0x258c2c6850510f2 0x17142e088990a2e))) (q (q (w 0x253c4b0859f0b62 0x171c4ae85df0a46 0x20b4411875b13d6 0xfe28985370dc6) (w 0x3a54134853f1901 0x111c5c58ee71b12 0x1c2c4a785930dae 0x14c433e8d530bc6)) (q (w 0x1bc437e896309c2 0x9a64c5895d1286 0x11c7f1808b1131 0x19b438586d714ea) (w 0x9a406585df1716 0x250c37886e11ffe 0x292c411898b007e 0x1b8c41587cd1042)))) (q (q (q (w 0x258a01fc51312ba 0x16c42e0826999ae 0x1ada01fc03f0a2f 0x14a438d8523942a) (w 0x16c42e089630d2a 0x1bc46bd8677173a 0x19f429187108b8f 0x3e4c4b185310b82)) (q (w 0x257c65091ab0d1e 0x98449185c7007e 0x9861918046807f 0x4122291c5310bbd) (w 0x226438d84350d4a 0x29e2333c9a90b32 0x17cc74a894f04d6 0x199c43c89db0b06))) (q (q (w 0x292c3e684451abe 0x20ac3cf87411316 0x1b8c41688231042 0x25847d1834f008e) (w 0x248c8b889110bba 0x18a401f89670e3e 0x250c4ae91ab12be 0x3ffc4b185df0a6e)) (q (w 0xc1421746678a46 0xafc2228ae10a1a 0x20843bc898b1496 0xa5403d882d1046) (w 0x250c33388e71d66 0x244442d85370c52 0x45c46fb85df12be 0x3ffc4b185952356)))))) (q (q (q (q (q (w 0x1c7c49189610a46 0xc164ae803f12ce 0x239c7598cc71771 0x4741de8a2a885f) (w 0x10bc7d180470dc6 0x253c4af8899088e 0x18d42d791ab0b66 0x14ec4a1896310b6)) (q (w 0x147429b852909e2 0x17842c18878885f 0x14362df88991352 0x24fc2f08fef0b25) (w 0xd3c4b185cd0d2a 0x1a3608e8e508ccf 0x22642e185b30ccd 0x1d04286894f0d1a))) (q (q (w 0x11c31486e3105a 0x1b8439f8fa312be 0x1c6a286c967085e 0x258c34a8f43231a) (w 0x3a22333c5c30b66 0x199e3338899023a 0x101c43c8ee91221 0x1a542f0871b0b06)) (q (w 0xefc4b18899116a 0x253c2dd85af0b7e 0x3dec2178d990cce 0x248c4ae83050a1a) (w 0x1b8401f89670e3e 0x259c38f892304c2 0x2f8c0904305807e 0x166478843bf8d2a)))) (q (q (q (w 0x20843cf8a4b052a 0x257c7598631105a 0x10be29b864d2362 0x10d45e783c31131) (w 0x11c6e689890cda 0x3e8c1a790411d4e 0x10be326842f11ce 0xea43cf85990869)) (q (w 0x4643718bef105a 0xd3c4af80470c5e 0x22d2286c6211f46 0x10dc1f6840d1daa) (w 0x2abc4af8ee1064a 0x1b8c416879f0ef2 0x1434473863b00fa 0x258a217c42f1286))) (q (q (w 0x8ce5c282331a26 0x57c3be8f6b0e59 0x22d41fb83f902b6 0x427c0a388990466) (w 0x1d0476783830d1a 0x3acc14a882d0f3e 0x8ce191804712c2 0x8cc191ccb112bd)) (q (w 0x2f2a119c42f10f2 0x10be34785e50c7a 0x102c2178eb912bd 0xdf415b823307da) (w 0x102c3bf89888467 0x8cc473862114c2 0x89445a423386fa 0x1be403b89dd18d2))))) (q (q (q (q (w 0x14361a98ccb10b6 0x46428686150869 0x257c3188b7d10f2 0xc335804711ce) (w 0x8cc4888b71080e 0x16663188bee8467 0x258c6aa85310421 0x3aa42df8fff2236)) (q (w 0x2a742cc42118206 0x18c443c82110a1a 0x45c4023895f16fa 0x8464738b710cd6) (w 0x335444c83171169 0x143643c89111352 0xc941a98af31dc1 0x1a9e2d78de08ccf))) (q (q (w 0x8cc4a785830812 0x259c38f8923060a 0x2b440234409807e 0x199c28684350d6b) (w 0xa543cf87790e82 0x8447598911105a 0x21e4119894f11ce 0x2fba108ccb112be)) (q (w 0x72475489430c5e 0x10d44b183a90786 0x3e8c1a78047021a 0x253c34b86950422) (w 0x1c6c658895f0466 0x3b546ec8eb2821b 0x2444473842f12be 0x18bc0ca885a8423)))) (q (q (q (w 0x257c35d89430a76 0x844310864f1d4e 0x22d4665867b02a2 0x103420089891222) (w 0x4341f6840b080e 0x248c182840910f2 0xfe01f89670e3e 0x1a72086c5b11af9)) (q (w 0x44c76c82118a26 0x5441268899043a 0x94c43c8241116a 0x8ce7458911007e) (w 0x250c03b8fef11cd 0x258c34c8195193e 0x28a438886f30cfa 0x8740f3804707a2))) (q (q (w 0x95442d824d1132 0x21e412088b502a2 0x3a2c488803f04a6 0x16f436a88d3067e) (w 0x79e1088233129e 0x84629b86452361 0xfb420389951221 0x290c43c8241116a)) (q (w 0x8ce01f821d083e 0xa0403b8f7b193d 0x1b74578837111ce 0x253c11981031d52) (w 0x262448881511a5e 0xfb4214840b080e 0x290c43c821d0dc2 0x22d41268899083e)))))))) (q (q (q (q (q (q (w 0xfc12a885b0482 0x1c6c2d7830e8467 0x652182cc8b1d02 0xc14187c9430c5e) (w 0x93444c8113129e 0x544119825510b6 0x290c43c8241116a 0xc3a182c03f083e)) (q (w 0xe94023430f82a2 0x3a9c82089a905ba 0x1d54473895d1466 0x66c31386310c52) (w 0x93444c821d1db2 0x216c187830502a2 0x21e412088b504aa 0x259c01f841f1486))) (q (q (w 0x14dc7fe430583ce 0x51c5f08ea8867f 0x1dc3188c9f18d2 0x325a1d2c87911ce) (w 0xe941a78fc91fe2 0x93420f8a43043a 0x244401f825510b6 0x3aa46344409860a)) (q (w 0xe941a78c971926 0x10244a1862f00f2 0x93410e83051222 0x216c20f8a4310f2) (w 0x8cc191803f04aa 0x1c4450a87188467 0x259c37885c10cfa 0xc1611989230e3e)))) (q (q (q (w 0x16c438886a314e9 0xc146248269142a 0x8cc491871f12ce 0xc1628b89ca84d3) (w 0xc8e2d885c112c5 0x31e47cb8f991c02 0x109c41287b0874b 0x144c10e83050752)) (q (w 0xfcc01f8c8512be 0x1c7c4b383a5116a 0x326a182c2331246 0x250c3368409888e) (w 0x258c34a8fef0d6e 0x171c4ae85b10bae 0xfc642895f0a26 0x8cc491871f12ce))) (q (q (w 0x10244a1442984d2 0x1c2c34b866d1fde 0x257437884291fd6 0x32144af85130b8e) (w 0x259c7f286d704d2 0x102611989230e3e 0xe046af815b0e65 0xb84012826d0ed6)) (q (w 0x262c52585f10bde 0x20b441188210f3e 0x253c74d866d0dc6 0x171c4ae82b70812) (w 0xfcc642895f0a26 0x1c7c4b383a5116a 0x11c18282331246 0x21e47838afa82b7))))) (q (q (q (q (w 0xcc414a885b04a2 0x144c182815b11ce 0x22d401f8c8512be 0x1c7c4b38047074a) (w 0x24420adc2331246 0x11c63c815b1f5e 0x8cc491871f12ce 0x335c1918ae482b7)) (q (w 0x257c2898bee860b 0x248c38f8967190a 0x56c08e83a90466 0x19fc38883cb1132) (w 0x253c66b83231f5e 0x1c7c4b383050daa 0x365a182c2331246 0x259c642895f0a26))) (q (q (w 0x56c11989230e3e 0x21e483188b48647 0xc8c44c8247046e 0x56c01f82331246) (w 0x1b542de90748647 0xc144888323129e 0x248c38f89670de2 0xc3c42d43058466)) (q (w 0x92c7f78879116a 0x38944738247046e 0x253c2de8a590846 0x1a5c76589110646) (w 0x56c1b0830505aa 0x259c642895f04d2 0xfc11989230e3e 0x56e1e88046807f)))) (q (q (q (w 0x1c6a134c027129d 0x1ca44bf4305863a 0xc8e03b8c9e861f 0xe962f2863d0bfd) (w 0xb721e5c56b21b1 0x16ec14243d1873e 0x102646a8046850b 0x6a636e81a917f9)) (q (w 0x1b04577831d1dd9 0x2a7c37781750d7a 0x108e2038ff30dd6 0x108a214c6e11375) (w 0x108e21486ef0cb2 0x6441b5879520f1 0x99444a90e5077a 0x286c122894d1282))) (q (q (w 0x420c4f886d10d9e 0x2514211890d0dd6 0x251c32c864b11c6 0x10a43708b650dde) (w 0x20048b041918b22 0x3dcc2a54423906e 0x2bf472982588853 0x339212cd03b2242)) (q (w 0x1af45c8450d852a 0x1e3467c45138d82 0x38a44a045179352 0x175e5fa8a6e8b8f) (w 0x1b8443a89bd13f9 0x199e29e89428c43 0x39bc471469d8aea 0x362c4a389450846)))))) (q (q (q (q (q (w 0x250408c869d16ca 0x171a34ec62120be 0x98434e85490b02 0x98434e8a730322) (w 0x2a942eb45c78322 0x2a547a68003080e 0x171c82f890d04b2 0x65a12cc26106c2)) (q (w 0xc6415a45c7844a 0x26a453d894c8baf 0x1ba435e89dc8d3b 0x4440cd81511162) (w 0x1a8e32c87930eb2 0x19b42f58d490d65 0x16ac2a5828d0e0e 0x12e44a089471726))) (q (q (w 0x391c35f86c10d9e 0x25341de86a3121a 0x292c3f4883b14f6 0x1a743c587930e82) (w 0x1964377834f043a 0x36744a244b98222 0x93444a44b98972 0x199c4a044b98972)) (q (w 0x24322f5c5810aea 0x250408c84231b5e 0x251437586c10d9e 0x2d9437789470c96) (w 0x96425c88e30bd6 0x12e6552895e84b3 0x221212ccb6304b1 0x96431045eb8156)))) (q (q (q (w 0x195c55a42598322 0x9648ea80470c43 0x18845a289428ccf 0x96612c80470cce) (w 0xb4a310c24d1cad 0xe0c1c083950616 0xc2e2dd8a0685a7 0x13021cac58d026e)) (q (w 0x192401b4667890a 0x11fc25f86888c93 0xd3c32d8dcd04fa 0x422a13ec5371d16) (w 0x13f4344447f8c2e 0x19142438668897f 0x278430985cc890f 0x1c6c36282e48c2f))) (q (q (w 0x121c13e84071696 0x185a13ec5370ae6 0xb9626784d90902 0x12060238ab31bad) (w 0x417230bc53d169d 0x84424d46698696 0xb42678537098a 0x2542262c459000e)) (q (w 0x3dec29e88e50c6e 0x1a7631384c52086 0x20b41de82652119 0x1b8c44b88e512a2) (w 0x1a8e1b084810a7a 0x1a8c32684c52085 0x3a32262c69d007e 0x1c32d80950c92))))) (q (q (q (w 0x1312324c459099e 0x3f0c29b8649200a 0x4042262ce8b04fa 0x16340498b610e6e) (w 0x116622c84cf000e 0x23944598f4b10b1 0x2f82324c53d0c2e 0x11c5b882411686)) (q (w 0x9f422c8bd5098a 0x399c26a849a88b3 0x133c22c857f0b76 0x9f613e80070a6e) (w 0x101c8b88e010015 0x131608c8e7e88b3 0x9f612c827d08b1 0x116644c853d112d))) (q (w 0x3e2a34ec64d1b99 0x1bb620391711c02 0x22bc3ad8fcf008d 0x9548ce882d177a) (w 0x204c0c9809d1d66 0xe47 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,106115154387104),(2,51509329334359951176778211917119528966),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,10920940892388331790341),(16,1032473428561865705878389432326),(19,64681257979041852273532953),(26,116561655931021),(27,8560329687830308921480),(28,1026937276696404117),(31,14362288214),(33,886449697400281292996817920007),(35,1474612),(37,128450951049373550557331463),(41,8560262142083443753095),(44,126457260597391),(56,10330415394599735599109),(63,7895895594564756512854),(69,1878047778220187677),(80,139102650900633),(84,47189744013587044060959016371315965969),(85,2072663),(87,17614319677991976107735326040065777684),(90,71334740884036637108084869),(97,515044718053547161499015979150),(101,139102918746196),(107,113260906021007),(114,6383325638612743233671),(121,1072164276793168497290850508841),(122,137453651615901),(123,123622995624112820179902484),(125,36573843348951570133000217),(130,89464347903048400192700433),(134,16980418779),(135,56497869158019043824780073479331586068),(144,127557242003632),(145,9150292209824074612856),(152,117111142981785),(164,1787946096174227460),(166,3209972179399069605907),(171,12618036868861837647879),(173,139101174472756),(177,1396163716931985415),(178,54408155911284314405404804),(179,138554371768461),(184,1121512867729973332),(185,138550613057660),(198,89466598545441380863647761),(199,106115020095647),(200,136902150922312),(202,36573843294889681027776529),(211,9187433412445754040470),(212,7859128211055597133957),(214,139101174407345),(224,703177750965524787600768081940),(225,381132868066176022943822644798071767244808),(226,968373436358566035),(227,4178646852091206847815849136537744),(228,125908779966665),(229,238048294379540),(239,837758051981418645),(240,954829648368926785),(242,36573843096727998553006088),(243,1139528366421909590),(247,5111711971772587458231506138464396),(249,9335079421529151479956),(258,47522051017480196892684665266186100740),(259,103914654621847),(264,15503794369),(265,716157013214765198),(281,117660697174102),(284,869295345141801113),(289,6678482549341814923397),(290,106114684526745),(295,125359158239381),(300,16711688264),(301,815235655193903188),(304,12953321524),(308,64685353223780759960363033),(310,10773132750418941878276),(311,10773348923201055662084),(312,14315123789751604518916),(318,7416460412973562667080),(322,972894631258914949),(325,31435871731111196889497625),(331,75264044941172009836642377),(334,262460819745340580137078677510),(340,15975348772433442447396),(342,127008962437301),(343,1040455772629557383),(348,7181353014),(349,138000857333908),(352,257506036793989633953746829320),(353,9002880407164230738089),(360,1031441424804364421),(361,6287854018300656283510747156414486),(364,8781695134059420057773),(366,12483674284),(369,886454532439467932373360123908),(370,1135025317490532508),(372,16980336856),(384,99139185689483229163495449),(386,12752117927),(387,1387164214124322821),(388,13208337187765825708079),(389,972894631259349140),(391,16912449656),(392,9261337509272361509036),(395,12953313437),(397,69519986937905258561773718),(400,131402243891334),(401,36573843150775042707734545),(405,3911115112128344326160),(406,14610298719827592028177),(410,32038895664264827462058000),(412,14430052550),(415,69521204585161854402699433),(416,12483698833),(420,106115355779217),(433,102762089250996398223433765),(436,93091199058786144311549958),(440,103366241058964),(445,1139516820744831124),(451,2040023),(458,959379434062127257),(459,1950092727538901018),(461,1049465719723843744),(464,1532059),(465,8560329705969767465092),(466,127008962420909),(472,51177306289150289321057407986439438342),(479,127557242003649),(481,106115557081245),(484,711647910324084761),(485,120410953392288),(488,138001394286764),(490,1139531665762689197),(494,7379400274594278998037),(495,139100905988253),(496,7342659925882862485639),(497,1135012671898681519),(498,1135012671898681500),(501,16712007833),(504,117571946960034927953240108),(509,32038895686789422668677150),(513,106115691372716),(516,1130509070056456244),(519,76170886951906917381406919),(521,515044718680813029445344657553),(522,792353564936710433623025090592),(528,255046176679795873351960272937),(529,31133566480215799031472148),(532,901323111316264702221071253524),(535,1040457420219203752),(541,108311694327940),(542,109411205955716),(543,124804368744580),(546,13134644787616005333065),(550,7674714826158011170952),(552,1071984268623208631),(553,11953940565911451246596),(555,1134999473396588649),(556,117661972529180),(558,9002984002601251709061),(561,70126147119326133319180421),(564,954875284611965060),(565,1026932878649892996),(566,1026937276696404100),(567,4706083592785844875715963922743428),(574,3837386685925652897799),(575,8486371573100698853544),(576,954862087518232597),(577,9298127371192272715900),(579,8523368657784785150085),(581,1040450274668380295),(584,959380530352267398),(585,100616858050710),(586,963883583378350214),(587,1035948875071545549),(588,569517707445128068351772475526),(589,1035945575865442438),(592,1044961021591396497),(593,1040457417802956932),(594,84632924305248181054283796),(596,12101951365465422479368),(603,99136381680793537099407385),(604,136903559790678),(605,130857722978449),(606,66498890031626076663390340),(607,1135037413527888044),(610,1697903792319922201),(614,1837526928123871308),(616,112709740839044),(618,127007351972033),(619,113809252466820),(621,138554036224207),(622,120406322233476),(623,139101174407327),(627,4575283472122811891756),(628,1139527266909978678),(629,4665489063622061582035238432202912),(630,130567973429475023482552332),(633,130306893521056),(636,8744747601617900642452),(637,1769943792292634630),(639,66800826302577616448790670),(640,990909029500330143),(644,2535556246633138598848614415646728),(646,31133566345106709893292054),(647,8486358058452854833311),(649,74053827750395782869803165),(651,4611924725152235003912),(652,487338849928804001878566061850291517726724),(657,14765629600),(662,139103657238630),(675,139102919237789),(678,1031441426146336915),(685,125907840344240),(690,841831266642862133021270769670),(695,977398225181523992),(700,139101979811997),(706,13490184345),(708,262468980142228457770855866374),(712,16711753881),(715,869299193365397661),(716,4464575969588236591124),(721,32521533676514632084014564002419611156809597001748),(726,126035128835749417312296977),(731,120410818732189),(739,84625951183758698876117000),(740,84628017435291377369079833),(741,1035927981531652233),(747,1035932929870848134),(755,15436906723),(757,83571205922840),(764,14429659283),(765,73753072152125359231639700),(767,1044961022799421613),(768,1062977070777794724),(771,8523359642337515217046),(774,139103053660267),(776,22655996390807990230796910899851603521706275479720),(777,14430150854),(778,851246857006260244),(779,954849988259815447),(781,1076477972511776935),(783,954873083776147561),(784,118761551569053),(799,1040457422299799716),(800,117111478821021),(801,1040449724912705683),(804,84632629549202903560544281),(808,136904567357641),(810,76473561146694287958220968),(817,139104932782233),(818,3800421132487614603289),(819,70125667467950870096281735),(820,1044947826982265005),(821,127008962519223),(825,32947139744644019507281964),(826,1837536825003573292),(835,127006478434344),(836,1135037413527748780),(838,1387177410411536413),(840,65969227100264401992948442496267132949),(846,129757741654192),(849,37887298166701082450972132101925019673),(851,986407079945707673),(858,106115557081140),(886,963886882181619895),(893,1099002568590713010),(900,108202661339699891323461673),(904,139104060407996),(905,1387155418501259289),(913,1410057546347960038900944697567729812227276971478045925401),(915,213856219611140),(916,16913473660),(917,130857454665897),(918,218254266122244),(919,227053312335910),(920,126034243265919892595023877),(921,222652312633348),(922,224851335888900),(924,124824173590529663033212935),(925,1616842849465696276),(926,3514653),(928,3547445),(929,1860020734991491098),(930,154485075001366),(931,1878035133500973082),(933,108210298805166112460169254),(934,3481873),(935,125908377215112),(936,12544200348022356475909),(940,3514649),(941,3547417),(943,3416349),(944,139104663568468),(945,3547421),(946,3514655),(948,3252517),(950,584371778990724007074964283556),(951,14429905049),(954,3449129),(955,3481897),(956,3547433),(957,1751958535203831884),(958,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(966,2531609),(967,1391681011582730300),(971,62870636653085369849487502),(975,3547447),(976,99135754491495030840303621),(977,14942340133497879494687),(979,684615316571127832),(980,564567156693426008650593599645),(981,102816619528358),(987,3547457),(988,3219821),(989,7637807818416556556433),(990,3252549),(991,36573843357940625969455112),(993,13208337187768510308425),(996,3449161),(997,3481929),(998,3514697),(1000,80273342496875),(1001,981897982156013608),(1002,1783483732595425356),(1003,1026900988382969956),(1004,900800198816596040),(1005,954843394345042004),(1006,864771401797632064),(1007,51177326569086128772667878758819184646),(1010,756683907134595081),(1012,3514709),(1014,3383639),(1015,470472529852196690280275697737),(1016,1134987379439861884),(1017,963850593599782998),(1019,1878060425221546052),(1020,3449189),(1021,3481957),(1026,3481959),(1029,70126184003803233058685062),(1030,819735405523927094),(1033,1035908187637710950),(1034,886396201694835028218805321801),(1035,684627416702812184),(1038,73752998423698609201070285),(1039,657604719426961424),(1043,17282012679044234912215606724978196488),(1047,8523265057398753271955),(1048,933471773221264109028178599944),(1050,3416445),(1051,1387164214124421140),(1054,26296534901074886576562205),(1061,118210990121095),(1071,981897982155816976),(1076,127007083143303),(1081,1387164214594281513),(1088,869278299288141848),(1092,13208413748962578186278),(1097,139102718173332),(1103,13134563722822712729673),(1106,13208413752811003355174),(1111,711649014467035166),(1120,954875284611965093),(1121,13208413748962577801223),(1122,106115489849489),(1123,544748932320315260028465684628),(1124,36573843430028459194638361),(1125,139103590424753),(1126,125907571515525),(1127,923324245609709713),(1128,1035946675981107400),(1131,139102583947348),(1132,544994935452770340),(1136,1134992872366907445),(1142,127008962699471),(1147,1026930674324283433),(1157,8412688192242479177875),(1166,1878056573977665577),(1173,981897982156210240),(1176,1117012568181407864),(1177,32644834507252272698957829),(1178,262460819782225059435908317188),(1179,887309742174822532),(1180,9150409303414520447096),(1181,1396163717603188767),(1182,1116972980930379896),(1195,981901280825409620),(1206,1022593787373476292885285101641),(1216,99517413433477),(1217,104465887043734),(1218,846776247090651269),(1219,6383316631413488566420),(1220,12953575596),(1221,3416421),(1222,106115624190109),(1223,3383607),(1224,18740379517029239962648584),(1225,154485544902678),(1226,2287643980713756401684),(1227,25691961310803128658108438),(1228,130857454837965),(1229,9335083946570933510313),(1230,1396163717401862175),(1231,16980418780),(1233,118761685508249),(1234,118211393167510),(1235,972894630990749829),(1236,1387177408263856153),(1237,292763114783580182),(1238,981885336094474395),(1239,139104932954332),(1240,106115624206369),(1241,134702322122872),(1242,1134995625105424414),(1243,120959769247897),(1244,106115691282591),(1249,1116981226327506974),(1251,139102986444973),(1252,977373488384475176),(1255,139104932921560),(1256,139103791849648),(1257,7822243730107432730708),(1258,15503556767),(1259,119307279958088),(1262,16778797215),(1263,2548021),(1265,16779108542),(1266,6653432566578965862614287772098630),(1267,100617260621974),(1268,99135643833552435346219033),(1269,3416405),(1270,1139538264443338948),(1271,1040450275608436886),(1272,16980582616),(1273,134154714456265),(1274,113945095885364726577160217),(1275,14496768145),(1276,139102986608813),(1277,160950945671151468505186172948),(1280,689132662241525788),(1281,106115355779241),(1282,1842001386330562566),(1284,136902687842461),(1285,9187541525778134745284),(1286,959366238379032733),(1287,120410818912409),(1288,139103590645948),(1290,12819341489),(1291,32039854985043497118449708),(1292,824258248953766023),(1294,117110606307475),(1295,106115624304809),(1296,968384434159108228),(1297,7047480494406002516116),(1298,1139548159443902652),(1299,1794238),(1300,1139548159443738805),(1303,574473094970082794893888102536),(1304,105015844151461),(1305,3416373),(1306,139102986543292),(1307,2924885),(1308,909375),(1310,12819292332),(1312,136903425572948),(1313,963858841211682880),(1314,8486529200182671515712),(1315,139102516412569),(1317,3383655),(1318,255046176163273525740431646761),(1320,139104664338552),(1321,139102651064468),(1322,1603336997580382213),(1323,139102718132429),(1324,16980287676),(1325,118761215746201),(1327,9298230997419579539653),(1328,106115624149152),(1330,905329639316308104),(1331,3121509),(1332,869298093920936096),(1333,1337602078234935316),(1334,2109551357672841624852033526038545),(1336,5829819668180561502217),(1337,16711852233),(1338,2072814),(1339,900803498021822473),(1340,3911092592480805240836),(1341,16980582569),(1342,139100905971886),(1343,1121496924677243028),(1344,16712007893),(1345,12581147876616525348872),(1347,62871706505693199774892168),(1348,13134545706772720951337),(1349,1126034062429348023),(1350,89464348029142593159110694),(1351,137454926880940),(1352,1139544861311721650),(1353,13134536684180303421481),(1354,106115154313373),(1355,16980582505),(1356,8412616123095850721344),(1357,136904567357609),(1360,130857454665901),(1361,2007278),(1362,2040039),(1363,136904768676053),(1365,16845750444),(1366,1071984268556165296),(1368,12282380460),(1370,16712007861),(1371,16712007909),(1372,106115489980583),(1373,9298230997419579277484),(1374,99135643779503741924089881),(1376,8412616117598292582454),(1377,99135717629532080812924953),(1378,1098981675453816996),(1379,8560329707622189408425),(1380,1387155418031357977),(1381,31133566403654604560826376),(1382,756693252379574302),(1383,5829873724570430832665),(1385,103915996954781),(1386,7084401004151520624668),(1387,10330505479785952755729),(1388,120960977199261),(1389,1139538264443338916),(1390,71636566447463096423882820),(1391,6198808653876867432469),(1392,13208364209366676987945),(1393,1098977826827509908),(1394,16980541660),(1395,36573806257286895288614920),(1396,16711491737),(1397,2793753),(1398,136904567349461),(1399,134706147893431),(1403,869299194304913553),(1404,1261089811427696662),(1405,11437274089914821238809),(1406,16980492478),(1407,819741999438700567),(1408,215423631761244696245591810068),(1409,6653234531235698222985584287727624),(1410,1040432131183157383),(1411,1130533811484336284),(1412,7822320286348798533641),(1413,255046176679795866753950859272),(1414,7379409246058533036055),(1415,7674624745369370738828),(1416,1098999269653250069),(1417,1126034062429315219),(1418,15973441695),(1419,1121524414547656776),(1420,127558852550839),(1422,623995531359238162279860240532),(1423,26296424243129542303227924),(1424,130857454641328),(1425,113260906135695),(1426,1337586683192967176),(1427,89464347903039054343880729),(1428,869299193835159697),(1429,6715317487940734992405),(1430,16712106197),(1431,2040037),(1432,16712106199),(1433,100617260728470),(1434,1035953266741813289),(1435,7969898772232433442952),(1436,262466865186095392525568417819),(1437,227806659411078104409348145160),(1438,72241914774010535626440844),(1439,2040021),(1441,963857191877664901),(1442,16711868597),(1443,9150553435095270719608),(1445,16778797239),(1446,900799093062967305),(1449,959381083329396893),(1450,465521675725584822268471689356),(1451,106115020202144),(1453,106114684666013),(1454,109413689344135),(1455,614092010897345138692159750264),(1456,1044953874296242312),(1457,2040009),(1459,1098978926540275860),(1460,11363757328497979400217),(1461,995397782700515474),(1462,972869339471618183),(1463,15643401971191922327581),(1464,106115154485408),(1465,972894631259349152),(1466,118210990448799),(1467,106114617499808),(1468,14497210528),(1469,120411020066973),(1470,69520355926838175222464665),(1471,1860124092037652550),(1472,1071983720075149383),(1473,75264081897717705106325636),(1474,13893116063),(1475,8486484173537817460935),(1476,1121506268646277172),(1477,13134568226422340100169),(1478,1139531664957284500),(1479,869298094457749649),(1481,106115154460838),(1482,14430150806),(1483,103366240837765),(1484,1035937873579024425),(1485,105014636109975),(1487,968361891083763848),(1488,126458199326805),(1489,126458200227942),(1491,972894630655205529),(1492,1823973793681547270),(1493,127008023060648),(1494,124807187701924),(1495,127008962560166),(1496,2048231),(1497,124806717800596),(1498,130857253281968),(1499,9003042556542897758381),(1503,117657945415704),(1504,9261364533069014925476),(1505,108202919607636519171989542),(1506,1035937876733272169),(1507,9224227821401236897926),(1508,1135012671898640540),(1512,100617462079638),(1513,9335183005420965167254),(1514,117661972496408),(1515,869295345141809302),(1516,100617462055062),(1517,792721505079361672),(1518,7932964725840985636894),(1519,1139531664151920805),(1520,106115154485398),(1521,15973490865),(1522,16711876789),(1523,16443564239),(1524,453139858071396603970599354503),(1525,954848893111279751),(1527,544992733543440404),(1528,12953321631),(1529,139101174472878),(1530,1135011022027219100),(1531,15973466291),(1532,85770229178396),(1533,139101174423712),(1536,1556652),(1537,9298194926832661831741),(1538,2048063),(1539,100617461948569),(1540,11678351519),(1541,9298185943824139460677),(1542,125355601207437),(1543,1121499673590669476),(1544,968391031027835033),(1545,118210990096519),(1546,13208332683068834390054),(1547,11437373174605322436639),(1548,7220795340956863740537714917097508),(1551,1139516271324741790),(1553,9002835366219214913669),(1554,8412616117600708796470),(1555,8412670170691841892436),(1556,14765719759),(1558,9298185943824139755625),(1560,127008761110697),(1561,16980345045),(1562,1098981675319574661),(1563,990910129280393369),(1564,1126034062698119346),(1566,102762421323924269040902169),(1567,1265562078530797588),(1568,27808430103891370167140360),(1569,229252201357332),(1570,16711868629),(1571,262474420308376188456381071364),(1572,2072766),(1573,574473095154568256077478568134),(1574,36573843213825437893599252),(1575,12102005421855090458632),(1576,815247201609703581),(1577,3837377668280903565332),(1578,1396149973036507155),(1579,106115690315806),(1580,569518312498405752418686533782),(1581,227053312335894),(1582,1139531664151920812),(1583,16980123807),(1584,26296350433634148407255060),(1585,13208337187766832390185),(1586,118761685901513),(1587,1062963875161890992),(1588,4464580457792821952520),(1589,13208364209916567281737),(1591,106115489988767),(1592,84628017435285879810891796),(1593,1026940575633997924),(1594,1396149973036556313),(1595,9150553421901131186296),(1597,127558852673712),(1598,16980041887),(1599,869299193499607197),(1601,117661972627496),(1603,12953510069),(1605,14765695177),(1606,15385147564608570695757),(1607,14429659281),(1608,1612345848115683335),(1610,19647332235249081506856982),(1612,27918278760),(1614,18858582120),(1615,4464580457792821968904),(1616,16980435134),(1617,954862087519248519),(1618,100617462005910),(1619,19932323944),(1620,1040435979809628329),(1621,120960239001757),(1622,9335043399330074755220),(1623,13134550210374026240068),(1624,1892542),(1626,127008761372873),(1627,99135754491495030974652441),(1628,108312969494662),(1629,10330505466592283009044),(1630,3984960646211910934569),(1631,31133566489232894025056278),(1633,12101960436988187844616),(1636,127558852591782),(1637,12953534641),(1638,7932955736241568268447),(1639,1878058225996800077),(1640,4464580466589988864008),(1641,1603340298196131908),(1643,2072783),(1646,981902929958609095),(1649,1581228),(1651,65289853509026811628535944),(1652,959376134184804486),(1653,31133566412661804285370376),(1654,257515709381282286892631638024),(1656,7969808679346279424133),(1657,959372835784401053),(1658,89464311009554755215458329),(1659,113945095885364726375833625),(1660,10330415388002196004872),(1662,614066016482921225308273319956),(1663,70126220906306276918108296),(1664,9150566960191495544952),(1665,118209782390943),(1666,73752887684684622135984260),(1668,869287647956467848),(1669,16980025503),(1670,139103389016245),(1671,16980041909),(1673,13758627997),(1674,7969961813828573528210),(1676,139102651064516),(1677,9335079440773625249992),(1678,130857454854342),(1679,2941239),(1680,1409183),(1681,103915996831901),(1682,2109531549725444853037173026586632),(1683,19647073881740212246355976),(1684,11400231966485950660616),(1685,257506036793998641153001570312),(1686,69519986937908557700579462),(1689,15503704239),(1690,810733705035423879),(1692,14428987415),(1693,106115489857681),(1694,40546078726349731936860903593536077972),(1695,127008090284233),(1697,11437373172956054994975),(1699,972894630655205523),(1701,136905573990601),(1702,972895730502393991),(1703,2941209),(1704,6715326495144419672197),(1705,16980287693),(1706,1022438075987951764),(1707,4787215711312250152694669966196900),(1708,7895918079571503816727),(1709,1396151622303997977),(1710,1067478469435760772),(1711,13209264929842041118727),(1712,51509735027116656698609248628595900420),(1713,1612345848116158543),(1714,127005875388591),(1715,7674638256168252850309),(1717,881501563393400291938766487556),(1718,12544240884268098854917),(1719,8818579613909146730695),(1720,981886983952621719),(1721,136905573982361),(1723,10330469432297236119560),(1724,16980582553),(1725,139105000005852),(1727,16712106137),(1728,10330568530181138620424),(1729,15503728817),(1730,99136381775375726545518600),(1731,14429708441),(1733,16711983320),(1734,16711983257),(1735,7969817696441138839687),(1736,118761685704857),(1737,3691784821730704413756890334617625),(1738,139102986404013),(1740,8412679160296561352741),(1741,1842018978516606982),(1742,16711983273),(1743,9335083949869669720237),(1745,959370086871089305),(1746,71335183677961896652873934),(1747,1099008066954502308),(1748,886422498857074000056566865993),(1749,11437850625441566220312),(1752,104465886789671),(1754,4575283472122610548773),(1755,33249297426092078395867158),(1756,16712106185),(1757,1319612970976264268),(1758,1098999269854715973),(1759,106115624304815),(1760,1031445275444158665),(1761,118761685704851),(1762,1860047126223708230),(1763,1035925232349929606),(1764,15200585535083281694728),(1765,139104060350652),(1766,129757942980784),(1767,6641530511650326749316),(1768,14497161376),(1769,14430052512),(1770,8458391268877382425687335111139353),(1773,2213847997219260776468),(1774,1098999269854716037),(1775,27808430103891370167156756),(1776,120960776151193),(1777,120960775856281),(1778,126039851738221667590905924),(1780,118211795796121),(1781,954848886466486293),(1782,1556655),(1783,8377249254085287559378848803184665),(1784,2287643980163866370068),(1785,27649843304),(1786,14765711561),(1787,14765260945),(1788,84632186827337429963423764),(1789,1044962122311327951),(1790,127008761307337),(1791,70126147101307335890870441),(1792,1695934),(1795,1387155418501259293),(1796,762601289559132618884565319686),(1797,1067459227310989472),(1798,8707908163811694452869),(1799,7084207323526202368121),(1800,139104060186781),(1801,995412629463040040),(1802,968382234062151812),(1803,120960574824601),(1804,1031443076219478164),(1805,8560329700476840386693),(1807,1044953874296258756),(1808,139104597057693),(1809,118761148915857),(1811,1098997070630068372),(1813,16711852185),(1814,15827774829740914409480),(1815,120960239280285),(1816,1031443076219510932),(1817,118761215746193),(1818,14497276039),(1820,16980582615),(1821,11363757346092111798297),(1822,16712007895),(1823,136905574121687),(1824,139104932921559),(1825,15504023750),(1826,136903493148829),(1827,16712106153),(1828,16711590057),(1829,1139541011276013700),(1831,118211392749703),(1834,206716306792489),(1835,118761551298717),(1836,118761551667360),(1837,8818485025670910410912),(1838,1139516820744904864),(1839,206716307021865),(1840,106114684649632),(1841,1071986467646464175),(1842,1387155418836803613),(1844,14765744282),(1845,14765719757),(1846,118761216024729),(1847,16711876777),(1848,2695489),(1849,1022421581635739802),(1850,16711868617),(1851,16980418748),(1852,62871706577752443885592712),(1853,16980238526),(1854,1396163717401862169),(1856,14295867593),(1857,9150634525732254580777),(1858,127557309161648),(1860,544992733073539092),(1861,16980123831),(1863,7969898763983680381063),(1864,1044961020786090148),(1865,906280312082334367367880622150),(1866,108210962388052655999623236),(1867,106115154362518),(1868,30527775260712291088408584),(1870,9150233644881338966041),(1871,959366238378950809),(1872,65289890352962715876794501),(1873,4464580488031875031071),(1874,1031424932129833108),(1877,1612380483202375750),(1879,824256599485046934),(1880,15504023718),(1881,206716307038249),(1882,89464237222577361335427080),(1883,544992733677674534),(1885,591805464962424588981524570308),(1887,136903627546777),(1888,1022569908321455219912766332937),(1889,972865490711109768),(1890,1581215),(1891,981897982155882520),(1892,959366236768223379),(1894,495226795911783210345002377236),(1895,1396172513494884393),(1896,118210789040281),(1897,10330316306611035054088),(1898,93695551328666361425813529),(1899,10330316306611169271816),(1900,4464580457792821968916),(1901,1031424932129742981),(1902,84627943648308485461057558),(1903,1556591),(1904,89464975227449398050234376),(1905,16711590041),(1906,959372833770766469),(1907,13134550210373489336356),(1909,7969952794534355206277),(1911,120960776151185),(1912,31435797822528365793714184),(1913,8560104494653659848837),(1914,954875284611965077),(1915,792717656788680840),(1916,136353804124245),(1917,7969952794534355320979),(1919,117111948312733),(1920,139104597156028),(1922,106115624206489),(1923,20871848040),(1924,1400679964231917606),(1925,544992733207773206),(1926,139102651064453),(1927,16980287689),(1930,8486470661089399062662),(1931,13134536690777708732457),(1932,16778715295),(1933,118210789040287),(1934,732891939054826197901231071257),(1935,33249260523574189116170278),(1936,1878047777884643353),(1937,36573843204818238504640534),(1938,250091696365773224897927086088),(1939,139103859024055),(1940,14905203422929881440260),(1941,262462935513112367475948830724),(1942,4464580486932229169177),(1943,99135754491495030840434713),(1944,118211393167520),(1945,10330568511489306730504),(1946,9335083945472965648590),(1948,16980582593),(1949,14765252753),(1950,15973408927),(1951,15503646879),(1952,1135034108012314654),(1953,13893116079),(1954,995408780232728640),(1955,106115154485383),(1956,7121289985950399856799),(1957,10330361345906179227665),(1958,106115490046112),(1960,93091014645392451370721300),(1961,127008023060676),(1962,14765236369),(1963,1139536614571671721),(1964,106115154460822),(1965,869295345074798742),(1966,990901879922294800),(1967,1139547055703654500),(1969,136353804877944),(1970,71939646596776410226475208),(1971,14610384314611744284750),(1972,1387177408666705956),(1974,106115489988761),(1975,13490192537),(1976,1139536056761712694),(1978,13490167961),(1979,108202919607636518030991401),(1983,1099008066954502340),(1984,106113676853272),(1986,6678424000340991131676),(1987,14905446628856175190060),(1988,981897982156128310),(1989,981902380739707084),(1990,139102516601013),(1991,762603104460495055972089438214),(1992,1135026966690889852),(1994,1035947774888738918),(1997,14497095825),(1998,127006881947814),(2000,106115691421877),(2002,12953395357),(2004,125907571703983),(2006,900825486979965000),(2007,1499308),(2010,1433759),(2011,4464580474287509782550),(2012,1139516270989172894),(2013,139099899166877),(2014,6715299436706505596949),(2015,13892944031),(2016,5756032705080064180249),(2017,138552828133500),(2018,810733705034899477),(2019,1139542113203749021),(2021,864774699728445464),(2023,10330568523584068886553),(2024,864779643436384284),(2025,8486470657790193090694),(2026,7121262956100593066007),(2027,36573843357940076079423508),(2028,88520954216476),(2029,1031427681043259561),(2030,8043708269824144621700),(2031,16778911943),(2032,1126026365042745478),(2035,981897982155915292),(2036,1139548159443640494),(2037,139102986346670),(2038,6678405983748827086872),(2043,18135842811238431282348052),(2044,1040432131384615062),(2045,99135754514013029111234565),(2047,14765645984),(2048,762659319474357767117593583620),(2049,869299194305134752),(2050,12953510045),(2051,972878135497531540),(2052,9150409306713055330424),(2053,9150287705672744869909),(2054,9335178535359059845303),(2055,57128497286855859746668680),(2057,74961850249151015686406264),(2058,3726625148993387438100),(2059,1044962122311000230),(2060,1117014217448464504),(2061,1117012568382251128),(2062,1130534363924660398),(2064,1062963875161702575),(2065,9150337241971252297848),(2067,1035942826683719814),(2069,815247201072816281),(2071,3726625148993387438105),(2072,106114684592287),(2073,121509860581523),(2074,5030547674664027125569636388749432),(2078,1535787953053032518),(2079,137455597453414),(2081,125907840344228),(2082,972895726811005060),(2085,125908309442644),(2087,1892521),(2088,1139548709937578153),(2090,896316943107244164),(2091,1035927981732978822),(2092,1117012568382734456),(2093,9150233644879191466009),(2096,10330568530181138620436),(2097,3136239256746529644569),(2099,247720521641435143),(2100,62871780364728738858016904),(2101,118211460210841),(2102,1139547059999326328),(2104,6896281736338326593711902633959430),(2105,860288146155643045),(2107,869291495843684413),(2108,93393320049403090404974596),(2109,15504023687),(2110,954875284611965063),(2111,118210990366873),(2112,16980123820),(2113,15637946545),(2114,9335079441322038698152),(2115,1319601424962887689),(2116,9335047910078071242792),(2119,1391626030229389320),(2120,69219046926248288942882888),(2122,139103724642409),(2123,9150490368207477612664),(2124,1117014217918627960),(2125,1040457422366949576),(2126,1139542112867983549),(2127,1387177408263987241),(2129,93997782959226897801060393),(2130,9150454360303662465054),(2131,9150611947249232846885),(2132,139104663568484),(2133,4706014257261873500687430625394825),(2134,869299194305052705),(2135,981897982156275784),(2136,2398315440155648008200),(2137,118209782268051),(2138,257522661737839316826474324009),(2139,13134568225872583925796),(2140,1044961021927006341),(2142,10330568516987066195975),(2145,9298194951023394496617),(2146,89464347903039054343880711),(2147,15503909065),(2148,959367338091946117),(2149,118211795673241),(2150,36573843357952170841579545),(2151,13208364209366677250121),(2152,14497194144),(2153,584377824689800799288105926788),(2154,10330505479785952739345),(2155,1135026966892232828),(2156,120411020501152),(2157,968374537145335967),(2158,10330469431197724491796),(2159,7046903951730820718612),(2160,1117011465112322064),(2161,74961370498663569405911081),(2163,8486204919017993052181),(2164,1026930677478531177),(2165,1035953269896061033),(2167,8486529178192438960152),(2168,1035937873579024485),(2169,1035953272043544681),(2170,65894058146376852752597022),(2171,7221379694595104197815075921698836),(2172,1878056573507805204),(2173,9335047913926496157736),(2175,932349587141869713),(2176,139103053660244),(2177,9335169515514951745656),(2178,824242854582845526),(2179,16711868614),(2180,118210788843673),(2182,139103052660764),(2183,31133566345106709893324822),(2184,1026935627428962436),(2185,5829819685772747546633),(2186,8560262138234817093768),(2187,1824004580007124998),(2188,1031442526463623316),(2189,1031444175731146949),(2190,139101979730077),(2191,154485410668564),(2192,16980123837),(2193,4464580496827498176534),(2194,4464575984431777783833),(2195,1603411772693086309),(2196,1098999269787607236),(2197,9002880402216092803241),(2198,9150485859658302169097),(2199,12953510038),(2200,136903493451933),(2201,711652309847171095),(2202,864796144030818462),(2203,136347764326487),(2204,986405429537317012),(2205,6752301057431852613767),(2206,139102516682905),(2207,13872852346926061133848),(2208,1031438677635891369),(2209,7896021699202881994838),(2210,16979828881),(2211,9187473954736662880340),(2212,15385052987366054633508),(2213,15200261245670118293512),(2214,1396172513025007638),(2215,3800358072195683131399),(2216,8486475168537317531808),(2217,1076479072627450006),(2218,36573843294895179055702038),(2219,127008090284239),(2220,36573843294895179055702036),(2221,6936696433976968110220),(2222,995397782834733202),(2225,1044961021591560365),(2226,118761685917903),(2227,1949915),(2228,120960775823505),(2231,127557309030589),(2232,14698422455),(2233,40546078795684046355109896260674576516),(2234,106115489833105),(2236,16711868616),(2237,1612398075388428391),(2238,1076486769276018888),(2239,6287809446112160068887518296326148),(2240,16711983319),(2242,118211795673247),(2243,9298194966416557285481),(2244,99135754595077822269685767),(2245,262474421489152474352848510994),(2247,7121298993149788815517),(2250,1035946675981131976),(2252,127006546518121),(2253,139103590539457),(2254,118760745984145),(2256,255046176052570540550318596104),(2257,127558852616368),(2258,8486403093895547002934),(2259,9297969744653746610197),(2260,130855776862350),(2261,1892571),(2262,120410483466397),(2264,127558852673729),(2265,8486403079601895841820),(2267,8412616123651780976745),(2268,8486457129394494054484),(2269,125358688600164),(2270,8117504253867792375965),(2271,13134568226422339805229),(2272,8486470661089399333011),(2273,869295345343234214),(2274,900812294652584073),(2275,117661972824128),(2276,846776246755074181),(2277,76473561164708684857049252),(2278,1139536612960993444),(2279,981899631154831432),(2280,120411020042393),(2281,116561655029832),(2283,981896882376130632),(2284,120960775856273),(2285,139103657705574),(2286,1135044009724444756),(2287,9297807599670575439881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756146 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8c763825316f9 0x10f419f84c30fa6 0x447f382110876 0x101c8b88e01001e) (w 0x2dc4023433f8a6e 0x14402783908987 0x19042bf833e8e47 0xcfe13e803f0dda)) (q (w 0x5fc70a843d0981 0x18c476c46ed830e 0x1cfe2b990448e6f 0x38d23aec5731b85) (w 0x1d7439f477f8ae6 0xcfe13e833f0efe 0x13423c2c1871825 0x1e162b987851b86))) (q (q (w 0x2e8a185c57f0615 0x1e5607c830b0422 0x8445d1857f19cd 0x1e54268805d009e) (w 0x3d1c0c547958a6e 0x140412980f91b9e 0x19042dd8b730616 0x321c02345018afe)) (q (w 0x239c7a5885a8f4b 0x1132324c649116a 0x14f4119444d86a6 0x20ac37191b90fc3) (w 0x192630486490eb2 0x13c5ea844d14ca 0x5d40c0805b00aa 0xfa02ac1470a6e)))) (q (q (q (w 0x11c87581818d46 0xd4c4678b710ab6 0x3a2c7e1864904aa 0x19a467146a38c12) (w 0x3e45ea86a30cb6 0x13440b5817b01fa 0x14040a3879500aa 0x196c334849280ab)) (q (w 0x11c80281808927 0x156c7458fc317c2 0x3c7a280c55b21d6 0xe4c473895d051a) (w 0x1a2c1ae86172086 0x2f8c6658649050e 0x140419283530696 0x2f8402384071746))) (q (q (w 0x156e26a80550926 0x26dc27b84d509d5 0x156c5ea82530b1a 0x20bc15944eb8a6e) (w 0x10dc1c884d10696 0x124c2c68e8f0472 0x60211cc241080a 0xa1c82190eb038e)) (q (w 0x14041a9834b1996 0x11c11c8bd50422 0x13ac202824116e2 0x133c7458fc30926) (w 0xc74577418180aa 0x13541c989f30566 0x4fc69a835f0926 0xc2c129840717c2))))) (q (q (q (q (w 0x6042bf864116e6 0x9f419f878500aa 0x2f1453b8c9e80ab 0xb0a0c0c87511c6) (w 0xd5c36e912b0806 0x450487990cd008e 0x22540a98181069e 0x94c126825510ea)) (q (w 0x250c2ef8531043a 0x60645885bb0a62 0x35744118b1121f1 0x23dc57786b70dc6) (w 0x1a3c6c188e3128a 0x2dc402380032136 0xe2dd8531099e 0x238c53b9199193d))) (q (q (w 0xa9c85541c790ea 0xd3c3238607006e 0x95443a8153038e 0x604001821d04a6) (w 0x177a001c9431162 0x14c400180378482 0xdc0c040038b76 0x60602a85bb0a62)) (q (w 0x71a11cc5bb0a45 0x22c45a181530c0e 0x94c120825510ea 0xc0c08239043a) (w 0x475a001c0551286 0xc2038181a2e2 0xf2c857400380aa 0x71e2b58b791cb2)))) (q (q (q (w 0x184a11cd171215d 0x455c6e1827d8932 0x94c2b58e350472 0x16ec2ed41c7838e) (w 0x15ac0e385310473 0x602001c0550006 0x15412684071a26 0x3ebc30f8bee8303)) (q (w 0x1e94745894d077a 0x25040c0889507ba 0x250c3b780550006 0x15400189410a7a) (w 0x1561cd8b188007 0x11a0c0c407086d 0x5cc44241c799e6 0x287c6c18dc68587))) (q (q (w 0x79a19fcb930862 0x12047fb41e78156 0x5c443b439b86c2 0xd9c0838e088927) (w 0x1356232800a8933 0x2502275c07d2161 0x17143884297852e 0x1d542cf8de489ef)) (q (w 0x250a280c1a11882 0x25745ea894f205e 0x40bc48f45239906 0x31022adc9251242) (w 0x16ac303c113045a 0x192655a80468c2f 0x253a2adc55b10e1 0x16cc0054297852e)))))) (q (q (q (q (q (w 0x1fec54946a38b86 0x25123c2c26516de 0x1bb44f7479594e6 0x200624e82588ddb) (w 0xde2403c2ff0d11 0x26a2407c35b0256 0x2b6445648118e82 0x20961da83669033)) (q (w 0x12417c3eb10f1 0x161c0837f008a 0x21da41fcbe5008d 0x24aa1f5c3eb1502) (w 0x1a6c38d484f8a62 0x3f647a285dc90ab 0x58c7c7486d9122 0x9943cf87410552))) (q (q (w 0x34ec7d08b2882c7 0x238c22388e4911b 0x33c20d82169153 0x106e0ac8d58842f) (w 0x233e49183b71131 0x1c5436285fb06f1 0x2be08980ae91a7 0x35da134c26912b9)) (q (w 0x89c4c848d582a2 0x23ce1f9899491b7 0x247acb09033d 0x1a4458082630a8a) (w 0x263c1c1828f0efa 0x423c4d4400182b2 0x87c6ed42638222 0x22cc348c3bd051f)))) (q (q (q (w 0x12061b08481112e 0x2342000d09f0001 0x23de35e85611fbe 0x176c2f082470b99) (w 0x158a47cc4d9099e 0x8b47e048fb82fa 0xfbe1f783f091fb 0x28921f8c2f51c19)) (q (w 0xf3c02348ffa1f6 0x15d447b8e3e879f 0x1b9447b4901954a 0x240412c849d154a) (w 0x11a372c259093a 0x2cfc641488d911a 0x240e22288149203 0x1b9648086e51661))) (q (q (w 0x436472c8b790fa5 0x241e20f8acd120b 0x24fe14083cd06e5 0x1dae399876b2001) (w 0x113e227826b18a5 0x25162b0851514e9 0x239c4a2912111fd 0x197a47fc6f10156)) (q (w 0x123416c86b70cf6 0xd4c73c49458a22 0x2c645e242498492 0x30d402349638c4e) (w 0x268635e855492f7 0x313a4dbc1530329 0x384c47585df08ea 0x2b342068b851962))))) (q (q (q (q (w 0x20ac3e689b7114e 0x15ac473841f0dc6 0x1f9442686e511de 0x1f962a489c910d6) (w 0x3ac421783191961 0x10be5e290e912c6 0x229c0f68f331115 0x100420682ff03aa)) (q (w 0x1af42ab488b9312 0x380438b8e1312c7 0x28c015802f1116 0x3ac03091c5009a) (w 0x12ec31e816701de 0x21ac8d5868f2362 0x95429d80ab1392 0x1d6c47187e506a6))) (q (q (w 0x239c21786e3105a 0x1b9447785490ad6 0x380470985de9117 0x11d467b88dd080e) (w 0x14ec12a888b11d6 0x21ac21786e30fca 0x23bc2b589c911ce 0x1f962a488e30dca)) (q (w 0x2f14445c1510329 0x241c8b891ab11ba 0x94c4358f9b109a 0x23bc47187e5120a) (w 0x10bc4db48eb8dca 0x3e6c426890711ce 0x1f94482825310d6 0x10be37288ef11c6)))) (q (q (q (w 0x189c5e2868f05b1 0x338c0a3834b032a 0x23ac2178b950ac2 0x2134482825310d6) (w 0x23bc3f289071f36 0x31a2217c8e30dca 0x237464380470232 0x238c03c82251116)) (q (w 0x23bc4728ce30c3e 0x1f4a3f2c42f0dca 0x382c35e86c30c22 0x2d2c7008cb1086a) (w 0x338c1a59171080e 0x9543728df70a76 0x238e1f68c748c23 0x1b8c416879f086e))) (q (q (w 0x213412a861111ba 0x338c30f834b0fca 0x184621786e511de 0x18444538acd17e1) (w 0x46ac8ca4611883e 0x41ac5bc85310fa6 0x1844435857704a6 0x10bc472853d11ce)) (q (w 0x41ac4828c82885f 0x10bc29b82530b1a 0x1f962bf85e08c23 0x239429e8dd311cd) (w 0x43aa426c5370fca 0x3134671862722c6 0x237429b821115be 0x1844435849d0006))))))) (q (q (q (q (q (q (w 0x93420f8acd043a 0x1b94477842f109a 0x37d41728e128c23 0x189c1f68ea2914f) (w 0x322a1dfc3bf1c02 0x229c47383bf1c26 0x1844472857f11fe 0x23744268acd049a)) (q (w 0x107c217849d0006 0x28a1dfc6e511de 0x468a217c0ed1ace 0x4ec02346118c8a) (w 0x1b961c389008277 0x295a3a1c1bf0e85 0x335c3e9884d8a62 0x23bc38f88f105d2))) (q (q (w 0xefc46f47d38dca 0x37523e9c7d3077f 0x3fa447480471152 0x229e37888e5133e) (w 0x208c45385c12111 0x335c3478bc50dc6 0x15cc53a8c49063e 0x1f4c2b5857710d6)) (q (w 0xefa3e9c6e511de 0x1f4c47343bf8e3e 0x23bc1df88f10156 0x398c38b43bf8dca) (w 0x4bc02346e58d2e 0x1c5e4c18046825f 0x11a3e9c4d911a1 0x40cc0a1435b86b6)))) (q (q (q (w 0x2f020a1c5bf0d46 0x1b6440e486b8d7a 0x160c09a8284903b 0x229e20c8a26850b) (w 0x11a454d16520d5 0x9fc02343d987b2 0x9ce139804684ff 0x11a1b9c373008d)) (q (w 0x2604023437786ee 0xdd61ba804691bb 0x11a1e0c3c1008d 0x4dc02343cd879a) (w 0xde61bc8046826f 0x11a1b8c371008d 0xd8409f48df930a 0x4e609c8046827f))) (q (q (w 0x11a0a2c3610289 0x49402341298252 0x4ae0958046824b 0x11a099c133008d) (w 0x1b44023413d827a 0x1b5e36b80468da3 0x11a36fc3610dbd 0x1b6c02346dd8dba)) (q (w 0x9e613c80468db7 0xfa21abc357008d 0xd6402343e986c2 0xf1e1e3804686b3) (w 0x11a13dc27b008d 0xd8414342818502 0xf961b083e4850f 0x11a1b7c36f008d))))) (q (q (q (q (w 0x26cc02343db87b6 0x23ae562804691d3 0x11a477cc0f008d 0x2b4c02348f195aa) (w 0x240653f804691ff 0x11a482cb57008d 0x2e5c023490797c2 0x260e60380469303)) (q (w 0x11a4c2cba7008d 0x2b8c02349b39822 0x26ee58e8046936f 0x11a4deca7d008d) (w 0x2f6402349bf96be 0x27165e880469383 0x11a4e4cbad008d 0xd845fa49cb9766))) (q (q (w 0x7160e28046939b 0x11a1bdc37b008d 0x342c02349d99a1e 0x1ea63d4804693b7) (w 0x11a485c90b008d 0x348c02349a7934e 0x27be656804693c3 0x11a4feca0d008d)) (q (w 0x340c02349ff9a7a 0x28365148046940f 0x11a509cebf008d 0x3bcc023425b84b6) (w 0x289674f80469437 0x11a1f1c36107c5 0x3a940234a299d92 0x151e2a380469457)))) (q (q (q (w 0x11a516ccf1008d 0xd846514a3b99d2 0x29268648046947f 0x11a527cedb008d) (w 0x32940234a5d97a6 0x29967dc804694c7 0x11a537c3611f89 0x3fe40234a7d9fda)) (q (w 0x5961b0816494ff 0x11a542cc51008d 0x39740234a939fb6 0x231e4638046953b) (w 0x11a511ca23008d 0x2e340234a9f9f0a 0x2abe84280469553 0x11a559d02b008d))) (q (q (w 0x37fc02341f383e6 0x2afe8098046956b 0x11a562cf8d008d 0x266c0234acd9b46) (w 0x2b466ab80469337 0x11a569cc5d008d 0x32a40234ad5a256 0x2b7e5ef804695b3)) (q (w 0x11a571cfeb008d 0x42e402342438486 0x63e0c7804695df 0x11a578c3611705) (w 0xd846e74af39dc6 0x7be1b081ee95eb 0x11a580d139008d 0x2d140234a199432)))))) (q (q (q (q (q (w 0x2c466a380469613 0x45ca50eca1d008d 0x3d1c0234b1986c2 0x2c7668680469637) (w 0x11a156c2ad008d 0xd848d344df89be 0x2b1e56380469653 0x11a5a0cb67008d)) (q (w 0x17fc0234b439c92 0x2d161b08d348bff 0x11a168c2d1008d 0x283c0234b499b3e) (w 0x69e1b081a6941f 0x11a0b9c173008d 0x472402342bb8576 0x2d466118046969f))) (q (q (w 0x11a161c2c3008d 0x203c0234b57a286 0x6a60d48046901f 0x11a0d6c1ad008d) (w 0xe940234395872a 0x234e4698046874b 0x50a023c93f008d 0x6c564414386c2)) (q (w 0xd8601f89648037 0x1f4a49fca4112b1 0x2f5c2cb4a418aee 0x97e12f836c8b2f) (w 0x18025acc07919f1 0x13be33c86bb09de 0x30f25afcb2f12b9 0x19b42cf8b8b146e)))) (q (q (q (w 0x2d7a387c70d0e1e 0x16ac3c987e9187a 0x28de4a789671352 0x2a5422387851131) (w 0x257432c88e704b2 0x35fc41f84930d9a 0x25942c7882f167e 0x107c0c98a430466)) (q (w 0x43d2249ce8b12ce 0x22d25afc00f0016 0x24fa5b2c8b30a7a 0xd643644b679742) (w 0xea41bc4b6f8df2 0x2b625b8c70704ba 0x15cc67f4ad99446 0xd641e3837896e7))) (q (q (w 0x1d9c0de8726878f 0x2e0e12688a096fb 0x178a5c6c59b03a1 0x15cc80c8b7b1a02) (w 0x104c35a4b919e62 0x2e5e830892c8827 0x1cca5ceccbb1295 0x3d525d0c935218a)) (q (w 0x299c3834ba58b66 0x15b46324a678bde 0x2e9e0c485628adb 0x17d25d6c5731a29) (w 0x17d641a898b16e2 0x16ec2d7856d0021 0x2c39f4b719916 0x16ec5b8856d001e))))) (q (q (q (q (w 0x115a2b6cc8b0b5e 0x115e313918708c6 0x344a231c5730ac5 0x284c46b4b71846e) (w 0x2ee632589ce9767 0x19b44d78cd72201 0x163c5dc8951197a 0x2ecc4ac8ae911ca)) (q (w 0x1e7c1bf49af92b2 0xb9c8df4bb3905a 0x22cc57f869085cf 0x253c14b88971bd6) (w 0xfac2ba8b5b13ba 0x1af479c895b05aa 0x2d0c6ce8e6f1c8e 0x96424e834f0cb2))) (q (q (w 0x1af438c898912b2 0x29521f5c9591c8e 0x21cc3c890790ff6 0x420c1228897077a) (w 0x15f44f886ef12b6 0x2a944a982591426 0x5442868b08848b 0x21da348caa512a6)) (q (w 0xfaa122c691048a 0x2cbc4a846918dc2 0x1a4447282451773 0x1a461ad8bac848b) (w 0x372c7868e4b1a31 0x1a8c12b48e58ada 0x1adc2ed85e10682 0x123449586810a62)))) (q (q (q (w 0xb5c36186250abe 0x3ebc5d8871b1736 0x61434791ab209e 0x157e0bf81870fba) (w 0x2e6e2dd85af1255 0x2eca292c52511f1 0x3b7c7bb4bad852a 0x20845d68a4b07da)) (q (w 0xce42388c62975b 0x18c437188211496 0x2eee35a84309767 0x5e449e835f1eb1) (w 0x6c40288e96977b 0x342a481d7028a 0x51454a88a0828b 0x5160bc8bbd04a6))) (q (q (w 0xf4e16b83d316a9 0xa41e984030b2d 0x240fb81230362 0x2fec4e64029800e) (w 0x100c7ad839114d2 0x3d34178818087a7 0x5140bc802907a6 0x14f448c896504a6)) (q (w 0x5160ff837e8053 0x7c0df893522fe 0x4740ee81d905da 0x150470387930e7a) (w 0x7e40fd8380803f 0xa4c0af83828303 0x2b4396874882bf 0x6040ed815f05da)))))))) (q (q (q (q (q (q (q (w 0x7c22484430442 0x1e642a087070a96 0x1cf42d5811d1886 0x1d0441d87930fd2) (w 0x5141c1401f9c0e 0x41ac2788de0815b 0x6067b48c18828b 0x25742118ae911cd)) (q (w 0x163c552895f1b16 0x2d5c4a784931222 0x290c0dc8103026a 0x76e003858f1246) (w 0x253c0fcc4470f09 0x2d8c57989431c56 0x91c44c8d7912ce 0x2ba4473858f0372))) (q (q (w 0x226427b896683f7 0x7fe1d483b3076a 0x7ee0fd8d8d12b9 0x3c5c176cb631285) (w 0x25747a887910ff6 0x2d5c44c894f1b1a 0x7ec081812d026a 0x1c0ed8ae911ce)) (q (w 0x1af43608bc6825b 0x8a45368d7f07da 0x259c45a8d99076a 0x35e480389011246) (w 0xac003858f0926 0x2403f885b005a 0x24c4a186331b1a 0x257c096809111ce)))) (q (q (q (w 0x111c565407f954a 0x38ac41f894f1b32 0x2a944af807f1222 0x24447380610b1e) (w 0x36344ae80931286 0x74544407f825a 0x41e43bb87fb057a 0x19b40ff88730f22)) (q (w 0x763168295197a 0x24448828e2b034d 0x257c4738d99003a 0x2ba44ae807f154a) (w 0x764b28af312ca 0x19c41fb83f90b11 0x428c85a815f0846 0x22d457488e7197a))) (q (q (w 0x1af44b3894f13ba 0x1bac4f8883f167e 0x124c41789110c4e 0x25844ae801d1246) (w 0x163c552895f0326 0x764b28d8d12ca 0x20dc544802305c5 0x1fe01f801c8047)) (q (w 0x11fa049c12f0371 0x262438d412d943e 0x3e9451b889882bf 0x21e45a18e470d9e) (w 0x2cfc13441a79e72 0x2cbc0d388e703b7 0x21e401f896504b2 0x25920d3c92300fe))))) (q (q (q (q (w 0x9040c741fb8466 0x7fe2df88e0831f 0xb8e44783bd1235 0x132c26080870879) (w 0x161c22e864d0a6e 0x21e22d86d90a9a 0xf4e326845b1c3d 0x18fc6fe802d1fb9)) (q (w 0x14dc395402d8bca 0x178407186b887f3 0x3aec04383f9013a 0xb422d864d0a6e) (w 0xf4c3a781c90b76 0xb40158e18805b 0x3862016c56d0e9e 0x153c043802d168a))) (q (q (w 0x199a016c45b0db2 0x370204ec00f0a4e 0x387a016c02d0b7e 0xb4588864d087a) (w 0x14bc02940e388b6 0x269c22d80e3013a 0x2442016c64d005a 0xb2029caff0836)) (q (w 0x2ac01f402d8392 0x24ac40c8890813b 0xb62bf802c81c7 0x18020e4c05d07c1) (w 0xdda1e9c67b0502 0x3ac44ba43e18256 0x25921fcc28d052a 0x3d5c32a445b8156)))) (q (q (q (w 0xcf406784fe88bb 0x33e11e86b50826 0x3de07b90bd1409 0xde211ec6f12019) (w 0xde213fc3d904fe 0x46486a433d8502 0x2c409c81f48827 0x124e170836488ff)) (q (w 0x130635a8e5b0bbd 0x2342002c1190009 0x125c5c344f78aea 0x13da24bc5610bb6) (w 0x3eba26ccaa509b2 0x110c6dd44f78502 0x152c012826f0a7e 0x208c4f58119098a))) (q (q (w 0xdfc0228380804b 0x9be0818378808b 0x110e2e28fc714e9 0xd8e4f583632291) (w 0x230c08b91171e51 0x152a08bcad721aa 0x179c5b744ff8e0a 0x276c36b868f183e)) (q (w 0x168a293ca7513b2 0x1f4486452f8226 0x153610f8c69189a 0x1b5c34182812395) (w 0x43a2c4c15b1372 0x2b044b58c730a0a 0x167c2e085b10b12 0x3a2c2208f3b15ee)))))) (q (q (q (q (q (w 0x16260ad8447093a 0x165e766822b10ad 0xb4a2d1c5c11469 0x2fbc416821f0f3e) (w 0x5443718e89189a 0x3c005904485a7 0x335c52b863f8022 0x199e2b982e90a6e)) (q (w 0xba47a189f31261 0x3d8c52c857f17e6 0x199c0f3880114a2 0x14f43f0801c8d83) (w 0x1cae0048d508e0b 0x15a20f3c0a103cd 0x43dc703472d891a 0x1d26223886514de))) (q (q (w 0x29e23a7c6651281 0x9ac1b18cd3195e 0x9ae411898b088e 0x1524624861f1311) (w 0x189c72043638d82 0x1e141b1894a8f0b 0xd8e360853d1286 0x424485791b713a1)) (q (w 0x2ac4a1856b05d2 0x2cfc4a547858c4e 0xd8c4a047858f0a 0xd8e66b86c10f0a) (w 0x4254879810d1f29 0x335c360834f13a2 0x18ec1df862f0c4e 0x41441df410d86c6)))) (q (q (q (w 0x18ac31c870b12ea 0x24c44b78d5d07aa 0x15ac55382e91e6a 0x16f436a8d191e1a) (w 0x2a947ca43d58c4e 0x1bcc81f46d59262 0x43431586d509b2 0x27443608cd706c6)) (q (w 0x25ba3c2c627069e 0xefa400d0a91c7e 0x189c40086390f0a 0x11a23c2c10d06c6) (w 0x117437989d109aa 0x19dc836870b1196 0x189c3c286d32302 0x335c1b1810d07aa))) (q (q (w 0x16c436a43638d82 0xefc32a86330b82 0x2a5c22d43d58c4e 0x69a086c10d06c6) (w 0x3d8a1b1c41f0156 0x271c840445d948e 0x195666b906d09ab 0x197a1b1c3631c72)) (q (w 0x10b44e886b7213a 0x19f438885310bc6 0x29bc43b47858b82 0x1c441d483671bd6) (w 0x1d042e0867d0af2 0xd8c08686e3105a 0x32e06589568af3 0x262c4588b8b116d))))) (q (q (q (q (w 0x227c4b548199046 0x2064169882f9292 0x1bf43888a110cda 0x208c4c586c1083e) (w 0x1d0438983a90232 0xd8c08686e3105a 0x18341698b5e9033 0x107c37e88190b62)) (q (w 0x4641b1810d19ae 0x111c8e687d685a7 0x2c008800f0882 0x167c2d8854b215e) (w 0x177c3578f488c1b 0x90430689c70e22 0x2b241d4825d05a6 0x335c36087130232))) (q (q (w 0x208c4f5882d0e82 0xb4e1b1810d0dc6 0x1d24708866d1715 0x16c43798d7b10f6) (w 0x1b0416988751d8e 0x27ac416874119ae 0x43437188231316 0x335c2bc80cb06c6)) (q (w 0x32e1b181e706c6 0x39641eb8011027d 0x15ac47283cb1126 0x592086d13d1e1a) (w 0xb7404f86b7063a 0x346c3c291111aba 0xf141eb842d168a 0x224c1748f351dde)))) (q (q (q (w 0x3c342b588e5021a 0x271c89e82331a32 0x1b8406585bd0156 0x32e66b86c106c6) (w 0x4362e084f30e21 0x1c141bd813711ad 0x59606580a104a6 0xefc3138ab5184d)) (q (w 0xdea0f3c9410c76 0x67c0ce821d0206 0x21dc4a083bf00fa 0x87412a88f48467) (w 0x327443b8233153a 0x2c244ac81e702ca 0x1b04065815b11ae 0x54426f88b283cf))) (q (q (w 0x32c0b2887703ce 0x160405581fa83cf 0x239433e8a111a36 0x16f40ad8dcb0d82) (w 0x125a0f3c1e70196 0x111c28041fba2ae 0x8ce4b788831296 0x1c440fd867d0c7d)) (q (w 0xba4065815b0d82 0x3c0088ba683f7 0x1b5c0ad837485a7 0x444c458436386b6) (w 0xd8c07c856286f7 0x123c2b043638196 0x1704169836309ae 0xdf40b282e903f6))))))) (q (q (q (q (q (q (w 0x26042eb8d0886c7 0x19dc32f8a1f04f2 0x12340d686b90d6e 0x1c395856722a6) (w 0xdf4169852906c6 0x2c240b2815b0d82 0x7ec2e082e90196 0x147c53c41ad98be)) (q (w 0x152c033806f09ca 0x1f343f48d85094e 0x21ec22385f70ffa 0x7ee43a887f108a) (w 0x7ec6348c4d06f5 0x544223882683f7 0x22f44a5912d12de 0x11c40fd88831142))) (q (q (w 0x3e416685690c4e 0x27c0a0825d1572 0x25ec1b98a0315a6 0x1b1437a866d15aa) (w 0x1c444cd810317d6 0x9042ea8aa9141a 0x2a7410e824d04aa 0x2c242a486d702b6)) (q (w 0x1b040b281e70196 0x402c1194141835a 0x402a0fdc21d049a 0x15a2169c10303e6) (w 0x4e4498851118ee 0x7cc2a3810d0bbe 0x8ac45e88a10b8a 0x7ec1698233044a)))) (q (q (q (w 0x252c441807d02b6 0x28420fdc3bf1612 0x41b2119c0cb02b6 0x21840fd82332336) (w 0x5940f381411612 0xf520fdc6c10196 0x18e4400897511da 0x252c1df86270c66)) (q (w 0x30c06982dc8467 0x1db45a440c3899e 0x1bd41a480c30502 0x1b5c0ad870d0d86) (w 0x26e46f888bc8187 0x30c341843307da 0x177c2e288a12016 0x79c2a4815b0a56))) (q (q (w 0x7ec12a81651106 0x1b5c58481410466 0x2842061c6c10196 0x2c240ad80c320da) (w 0x6b40658aaf0196 0x74c10940c38282 0x3b421791c5009e 0x3461ff80d10692)) (q (w 0x1fdc29f84e70961 0x44c08740d3888e 0x1d6c069887b1136 0x1f3441189eb105a) (w 0x2252069c6e31056 0x3b643a83dd0b2e 0x29dc4dc82df01a6 0x167c1df86fd01a2))))) (q (q (q (q (w 0x6b42e985d50b62 0x262c41785c50a0a 0x43a40b286e31046 0x1b040f380c30282) (w 0x159439690e681a3 0xdfc0a382950526 0x2252069c5050702 0x21d41ee88b10a9a)) (q (w 0xdf41f680d101a6 0x1e7c2e2859f077e 0x262c41789eb105a 0x43a40b286e31046) (w 0x1b040f380c30282 0x34e5d0878081a3 0x3468cd80d11891 0x27ac42f85890a95))) (q (q (w 0x208c1158b5f0eb6 0x44c634854d105a 0x3f9c03e863b0dc6 0x16c40688ec7215e) (w 0xdf42cf85c50b82 0xefc36081650196 0x3460f380c30282 0x284433e8b8b18e5)) (q (w 0x1c443368a0d0de6 0x262c06580d102b6 0x18ec0f386e31046 0x43e0618141077e) (w 0x1ae40c4872d0cbd 0x1a6400480070482 0xa247ff85291996 0x27bc56f867705f6)))) (q (q (q (w 0x594360837d0206 0x1bd40ad87111612 0x50406580d1141a 0x3b3444041ad821e) (w 0x6b47ff821d04aa 0x59437e863b021e 0x30c0a083bf0d82 0x3b2087c0cb01a2)) (q (w 0x3a0d6c24d04aa 0x4342ef85690a22 0x4a46fc87d9028e 0x3b40f981030272) (w 0x1b8c416875b10ea 0x473c2ef40eda1d2 0x56c87481ad01da 0x43c33b8a0d0de6))) (q (q (w 0x50406180d10e22 0x594065815b0d82 0x56c73b40c383ce 0x1e441340d18196) (w 0xdcc12a825d10b6 0x1c3c1df86c5153a 0x46ec13484470c56 0x2d94029845901a2)) (q (w 0x2a944af84df1c42 0x2f543f089431ec6 0x79c2a4853d0186 0x32c0ad86d702ca) (w 0xd82061c37d0d82 0x1462065ca7b0156 0x68461e80730b52 0x1d6c52587cd0fd2)))))) (q (q (q (q (q (w 0x18ac3ff87f50ffa 0x2592068c113088e 0x9aa076c0ab167e 0x111c7908ac91d2a) (w 0x20ac3e687411046 0x292c416879f1abe 0x1246c2410d9042 0x19945b340418082)) (q (w 0x3d8c5ea8269154a 0x12606583bf01da 0x124065c0ab0039 0x11d47bb4049813a) (w 0x3b61fb899c813b 0x43e1ab8a230715 0x1f5419587bd13c9 0x18bc01688748283))) (q (q (w 0xefa0b2c60921de 0x101c7e541ad9526 0x7ce3158b8a83cf 0x52e0a581550e4d) (w 0x7ee487853d1221 0x1b9c2c58b2f0a45 0x7436586491502 0x250a109ca7b0dc2)) (q (w 0x84c325865703b6 0x7443c8a7b077e 0x2c9467a41db8dc2 0x29ec1df421380fa) (w 0x9ae08c8dda8467 0xefa144c1db06c1 0x2b1c3eb4293859e 0x18ec31a8813077e)))) (q (q (q (w 0x982167c6270c5e 0xd3c1df42d384a6 0x9ee13d83be8657 0xd26092835b06ed) (w 0x318a1a7c57b0ac1 0x5dc49e43639a3e 0xd641d3417782da 0xe9e4c585f286f7)) (q (w 0xdd635e86c506e9 0x1f621e2ca9b077d 0x2141df42cf859e 0xf5632c83be810b) (w 0x7621ebcae9077d 0x7a056c73d015a 0x127447b401f877a 0x15f46b98aa50322))) (q (q (w 0xf76370853d003a 0x3ca1ffc5c3186d 0x15f44d140f39496 0xf7433191dc885f) (w 0x123c7158fc2891f 0x11ae750846a892f 0x125c370848f0195 0x1b841ee83ea8197)) (q (w 0xaa419a80d287d7 0x1d403d83af0ef2 0x2c2c526880902ba 0x18ac23a8709197e) (w 0x32f43388265052a 0x91421788b280eb 0x5c448786e1003a 0x1d41df40d387ba))))) (q (q (q (q (w 0x32c169841f07d6 0x243c370893f12aa 0xf74069819102e2 0x3ad203ac3dd1772) (w 0x1d2065c26514d6 0x19ec35b40759c56 0x1e4c4c780ac81a7 0xb2c1df40ad8f16)) (q (w 0x64653083be82bb 0x1a3c84d8d831559 0x2ec2122c63d1c86 0xe42165cdfb0d86) (w 0x5e44e043dd830e 0x10be1a5830287d7 0x22a2247c9890869 0x3c6445a44978aee))) (q (q (w 0xa7c47f44df844e 0x22e2272c3570716 0x220a273c87d1306 0x1b7459644f38e3e) (w 0x21e429e887709e6 0x1c5c63e82c3030a 0xc1415944f38832 0x34b2182c3570726)) (q (w 0xc161ab8305082e 0x220c47782ef17d1 0x28f40f383d9016e 0x2a1c007450186ae) (w 0xdec0e68e010a76 0x23fc0728aab05ba 0xe4c02880570556 0x21941ab83050a02)))) (q (q (q (w 0x7362df8f5481cb 0x21e40e6853d10ed 0x21140728865030e 0x219c11187a70452) (w 0x2d52155c21d09e6 0xb5c1ec80b722b6 0x14041ab8ab08a03 0x87407282ab14fa)) (q (w 0x211411188650f4e 0x39627988670452 0xb7440b80fd06f5 0xa7c28088df06ea) (w 0x288c087871709ca 0x44ea087c86514fa 0xe2c51e834504e6 0x39408782a50102))) (q (q (w 0x219c1118229108a 0x20610e835709e6 0x2264072c179173d 0x22d2087c8970a7a) (w 0x88c459853d01ca 0x9cc5128ab3021e 0x25c10e835705aa 0x43e29e88b281cb)) (q (w 0x88c45a88af1492 0x27040b583eb1432 0xaae040898301ca 0x3bda121c24308b1) (w 0x25c26b83511646 0xd145248242868b 0x27041c5816b0556 0xd5c0728a3d07d6))))))))) (q (q (q (q (q (q (q (q (w 0x3960408a191306 0x5e41c484e508b1 0x2445a781b1201e 0xd5c09982791492) (w 0x8a44574243843a 0x1b7422c42ab903e 0x15dc38b8b411446 0xaac0b581250366)) (q (w 0x28644c1821d0486 0x8bc11188488487 0x2044c180e50486 0x3b442c18b6481cb) (w 0x298c159805f16da 0x43a121c983138a 0x22bc51682ab8b06 0x5e40ba816b116a))) (q (q (w 0x8bc11188490486 0x3940408983043a 0x1841988cd0868b 0x20fc0dc8849117a) (w 0xe2c14682ab145a 0x237445b8a3d0c5a 0x5ac45a88af149e 0x90c097817902ea)) (q (w 0x260c1ab84e7110e 0x4c44e94243877e 0x5ac0ba8013126e 0x28b40d488588557) (w 0x6a650081b90556 0x14f442d8a2d0fe5 0x5ac0ba81790352 0x2040bc807e8353)))) (q (q (q (w 0x254451e8da880ff 0x208452788dd1496 0x14f475989d70556 0x160c22c83571746) (w 0x14f44ac42ab82f2 0x163c03f82ab06f7 0x8a41df81a90b06 0x87407283450486)) (q (w 0x3b4422c407f8102 0x17c0d8812f026e 0x271453182b300a2 0x204072834500fe) (w 0x106438b407f843a 0x1fc1168227110e 0x14ac0668b0e8103 0x2dc2d985c3001e))) (q (q (w 0xc1438b8a3d1eaa 0x8741ab831b0792 0x22ba066c08100fe 0x288c15288dd0252) (w 0x1c5c4f3838f1382 0x89c1ab8081019a 0x1af4475408180fe 0xa7c54282730e32)) (q (w 0x10641ab84e50716 0x10641ab850e819b 0x9c4a140cd819a 0x22d40e6810e804f) (w 0x3d5470086a281cb 0x22bc09c8501147a 0xf24072817f030e 0x1fc1138081019a))))) (q (q (q (q (w 0x74c3dd40cd843a 0x11642dd85af1fce 0x2dac10b40e585ae 0x394604410f85b6) (w 0x5ec79d8419021e 0x33447e8887030a 0x1fc113822d0102 0x20679f807f843a)) (q (w 0xdd46b882d7151d 0x2acc47f8c0d03da 0xab41ab812f1aca 0x18943618714819b) (w 0x3340c5805b00ba 0x1fc10e868f2356 0x286c5a8405d8102 0x3e7432386bf20aa))) (q (q (w 0x17415383571862 0x261c1b8405d80fe 0x33620b8a3d11fe 0x1af4819869b0e39) (w 0x23fa072c9ff03e2 0x334072810f9a66 0x17407c80fd15b2 0x1fc156821d06ae)) (q (w 0x8b4111886680bb 0x3345678864819b 0x11642c181a881cb 0x39410e82230452) (w 0x28b207cc08100ba 0x14f442488b30b06 0x2a7c45a88af045e 0x3e40bdc0e5043a)))) (q (q (q (w 0x1740728b0502d6 0x20403f835706fa 0x1a6c37c871c80bb 0x11fc0f686a322ba) (w 0x79c058c10f0162 0x205c3d38a7d108a 0x87411382291106 0x61c0bf807f154a)) (q (w 0x1740bc80e5019a 0x28f405840cd8102 0x22bc1e481390a02 0x61c07280cd10ce) (w 0x20402e817902fe 0x39202ec07f043a 0x2d7a040c07f1e7e 0x344c1a68569128a))) (q (q (w 0x1a3c5528faf1756 0x3bfc45940b1a356 0x14ec05888b50a7a 0x3cfc53f82270792) (w 0x2c610e807f00ba 0x220c3d381e71961 0x75c03f8aa50162 0x2f9c81940818102)) (q (w 0x2d044c385b303aa 0x29fc0978ab3118e 0x270416b89c51306 0x1164111817a8163) (w 0x6cc08086dd0aee 0x2c144c1837d1682 0x17404080b106ae 0x22ba066c21d00fe)))))) (q (q (q (q (q (w 0x4cc09280130446 0x3348d581d081cb 0x270416b80b101ca 0x1740408983160a) (w 0x17610e835700fe 0x220a03fc539239d 0x220a040c8bd044e 0x31d2058c8a1045a)) (q (w 0x16040fd40cd9e0e 0x9148d240e58aea 0x73442840f9984a 0x54c8668195111e) (w 0x15fc07c8911121a 0x24640fd858310de 0x16bc70b40e581ca 0x5ee32789ec821f))) (q (q (w 0x6a674580c31019 0x34620d8c0ab0fe1 0x6c43f987f10876 0x74632d83be8363) (w 0x3e2c21e8339215d 0x6c426b84d109ba 0xefc0bd87d683ab 0x10ec21f863b0c6a)) (q (w 0x8b47dd801283cf 0x205c08c8ed9043a 0x41140a386970aee 0x3e2c21e856914ea) (w 0x1f6c26b84d109ba 0x1f740ea81e70362 0x2bc20f3c7f10352 0x40bc119417b82f6)))) (q (q (q (w 0x5ec3eb8663102e 0x10fc0ea81e71262 0x6c47c587db0876 0x135c26887f109ba) (w 0x6c605581da82f7 0x11320eac6dd101d 0x133c40e41e78a76 0x11e36d804683db)) (q (w 0x5120f8c5350491 0x102c6df41458aee 0x8ce1ab91c2842f 0x113a121c6610ce5) (w 0xf3c067411f823e 0x9263148e92819f 0xdd211ac2350a25 0x1b1435e89b707a2))) (q (q (w 0xb6e1a183be8557 0xefa182c347077d 0x9cc1df427584ea 0xc6e19b83be84e7) (w 0xefa19bc653077d 0x193c1df43438cba 0xd1e32383be868b 0xefa1a8c351077d)) (q (w 0x25c1df433b8676 0x26604c83be812f 0xefa04dc09b077d 0x2341df40918122) (w 0x22604483be811b 0xefa13cc279077d 0xa841df429f853e 0xa8e15183be8543))))) (q (q (q (q (w 0xefa153c2a7077d 0x2541df427784ee 0xa9615283be812b 0xefa163c2c7077d) (w 0xb341df42c5858a 0xb2616483be859b 0xaca158c2b70561 0xadc14342b3856e)) (q (w 0xd5615b8354850f 0x234a051c2b70145 0x30c29342b78dba 0x20321bac7f102f6) (w 0x10fc1ba83bf963a 0x1fc21bac7f102f6 0xfcc1bf41a98352 0xdfc4ed88ae86ff))) (q (q (w 0x1b8c416879f052a 0x204c1a281a90fba 0x189c325893d1efe 0x10fc21d86770bfa) (w 0xdd40bd87f10dae 0x1fc40bd843f077e 0x87426187dc82f7 0x1f476e8c9f00ba)) (q (w 0x1d6c0a39105102e 0x24f43ed86e3105a 0x156421e85690fb2 0x189c32683450c96) (w 0x10f40c485688353 0x6a682281a90aee 0x34821bac71f02f5 0x33d412e86050cf6)))) (q (q (q (w 0xdd449e437f902e 0x4a1e4c64b077f 0x1f6c0bd868d062e 0x1b6c169837e87a3) (w 0x20341e487dd07a2 0x6a41a2843b087e 0x1b8c41687410ef2 0x24f4313863d1026)) (q (w 0x3c6c32687d90c96 0x153a0d4c1a9087a 0x44642b5813f0286 0x15ac82241438db2) (w 0xfec75b41a98352 0x1b6c3ed8e3b0e26 0xb8418486030db2 0xa5467a8ee104ba))) (q (q (w 0x1f421d843f0fa2 0x292c41687410ef2 0xc260bd86e31042 0x205c1848f1b1019) (w 0x442445781a9087a 0x387a184c8af087a 0xf263ec837f8ae6 0x10ec25188130612)) (q (w 0x180a184c1a9087a 0x8d21e8c6db04f6 0x180c300867b1372 0xed412e80130fba) (w 0x2fbc74483a9077a 0x205c0a187db0232 0x10fc18483d12212 0x135c21e817b0876))))))) (q (q (q (q (q (q (w 0x204a0a1c8af0352 0x1f6431782359c86 0x6a421e843b06fe 0x2adc49e41438286) (w 0x50e0d481430613 0x15a42b085770311 0x1c7c49e43eb9f5e 0x1b6c0bd8e3f07f7)) (q (w 0x8cc406444d8352 0xa345d7881319ea 0x9742ff843d057a 0x10ec21f86db0c06) (w 0xb4c40b807d0352 0x24f2226c44d0fba 0x390c32488131d66 0x10f422687771052))) (q (q (w 0xbec143444d8352 0x1b345058603089f 0x7dc21e83ea88ff 0x97426287da89cb) (w 0x137433d86011b4a 0x11fc49e8eb309ae 0x50c272843f0876 0x4112226c1a9089a)) (q (w 0x113440b847f8aee 0x180c22785fc889b 0x10f42268234889f 0x113619582cc846b) (w 0x10ec1f582771d21 0x50c0fb81a9087a 0x50c31d82348287 0x6a421e843b0792)))) (q (q (q (w 0x6a60d483088287 0x6a211ac2d31c1d 0x7441bf41438286 0x6a621d843d0fb2) (w 0x95407588c501b1 0x1f740b388070d2e 0x1bf438f86bb0d72 0x14ec26b84d102f6)) (q (w 0x5960b288768613 0xdfe04d81d1098d 0xf261a286d90c05 0x1fcc60a8545188d) (w 0x3da440686712196 0x99452a802311b2 0x262c3ec817b0fa2 0x4b6203812c8047))) (q (q (w 0xfa21f5cbf70715 0x94c21c84370732 0x1c7c3ee832b0262 0x10fc21d83c904ee) (w 0xdfa1e4c17b0dfa 0xcac707437f8b0e 0x101c40643e982f6 0x22ba263c3ed1d46)) (q (w 0x1fca263c4c7081a 0x94c21b84c70c26 0x18d41f483750fba 0x1f5c21e837f0fb2) (w 0x41121bfc43b0792 0x1f621e4c7f30ae2 0x18dc31d87d7005a 0x131e707817a87d3))))) (q (q (q (q (w 0x15541de810306cd 0x1d0409885830026 0x10ec36c86e3105a 0x13961bf83e902f6) (w 0x8c40680551025 0x208c3bc874102c6 0x1f4424e86e3105a 0x1f5c1e4837f07d2)) (q (w 0x4c263825309ca 0x4532011c43b0262 0x844457881302c2 0xc29b880d14b6) (w 0xf242c180230fb2 0x292c4c7837f098e 0x15618c82b08047 0xdfc1f480231be5))) (q (q (w 0x4c61ab8acc8047 0x8e0bd80230469 0x3e2a0b1c34507a1 0x134426e84d708fe) (w 0x14f43ed40238046 0x8d6011893d1c56 0x10f411a91070039 0x1f62011c023127a)) (q (w 0x1b8c49e42359cea 0x8d65198823046a 0x96449e84c50dc5 0x8d41b683b50fba) (w 0x5ec3168265205e 0x8d601188170232 0x8d41bfc1430fad 0x40bc65a87d8846b)))) (q (q (q (w 0x205c11a8813087e 0x6a211ac37f0046 0x1b8c1bfc7d70c6a 0xe8a1e4c2350286) (w 0x13fc79043a3887e 0x27ac08c844703e6 0x13fc79643d19316 0x27ac08c84c50bda)) (q (w 0x111c0d4447f9046 0x208c4c5847f0bde 0x205c0bd837f0792 0x50c3eb82350046) (w 0x8d41ea8e3c8287 0x1f6a0a1c143127a 0xe8a11ac143188a 0x8d41df437f868e))) (q (q (w 0x188457a89a0846b 0x8c21d85631762 0x1f740a187db0ad6 0x15b413e43a3846a) (w 0x8d43ee83a30ad6 0x50e01181430fb6 0x207a11ac9dd115d 0x8ac31785e100fe)) (q (w 0x20346308bef043a 0x24f45d88b4b1026 0x2cfc08883bd0b5e 0x4fc00985511342) (w 0x205c21d817b0c42 0x1fe0a187f30046 0x1f643eb826509d5 0x1b9c539864b07aa)))))) (q (q (q (q (q (w 0x4c38f893d0d9e 0x1f74011881702f6 0xfec21d913100fe 0x1fe0bd807f0fba) (w 0xfb42028e7d1019 0x50c3f98023102e 0xc9478e832a827f 0x18d41b383a9086a)) (q (w 0x1d043bc8023102e 0x181213ec79f027e 0xd2c22782870d5a 0x1aac01b43a38656) (w 0xdb412e86030c0a 0x1b641d184350752 0x1d0409f827d0fae 0x90421f843b0f3e))) (q (q (w 0x160449e83750fba 0x4fe03f857f0fb2 0x18bc2068cb11025 0x1f7409f882d0dc6) (w 0x1f642c0893d06ea 0x1f5a09fc07f0afe 0x18bc31a8813048a 0x9f60a187d90dc6)) (q (w 0x1ae435b83450d11 0x79c0778321016e 0x207c0f8832b0a76 0x874112806100fa) (w 0x3f3c0cd819d0026 0x54c13e882d0eb6 0xdd43ee813f115e 0x50c3f9817b0dfa)))) (q (q (q (w 0x160449e857f0fb2 0x4fe011881700fe 0x54c0ca8f55103d 0x50c3f98023102e) (w 0x1f643eb82350c6a 0x4c21d810312c6 0x8c40b813f0222 0x1fc2bf8581127a)) (q (w 0x65436c8556832b 0x383c09f81030876 0x1fc2c0893d02f6 0x9f4408882c827f) (w 0x16fc009871f0fba 0x15fc2c0893d027e 0x5ec011881700fe 0x4fe29e87f280ff))) (q (q (w 0x1fe03f87db0286 0x1bba0a1c3d50dd1 0x2cfc3ed419587aa 0x1e943ee41e78a7a) (w 0x79e0f3893c83e3 0x1fc3688b310fe5 0xb3a0f3c93d03ce 0x327c38f87dd0e7e)) (q (w 0x5ec03f8023102e 0x118c7e9423583ce 0x8d40a3871b0d1e 0xdd40f3423587da) (w 0x10346588fd284fb 0x22bc13e87dd16ea 0x205c4c8814702a2 0x1f6a11ac2350046))))) (q (q (q (q (w 0x51c5ca8021088e 0x31a464f87d71046 0xa6c31781630dc6 0x205c21f843b052a) (w 0x8d40f3807f0046 0x1a3c21e86248043 0xa3421f80211026 0xa540d44021846a)) (q (w 0x843ec8f531026 0x7c2010c43b046a 0x79c03f817b0e3e 0x840f8c80d0353) (w 0x8d639f87d88043 0x207c12a89051cc1 0x8d403e80790656 0x5ec010871f0fba))) (q (q (w 0x79c03f8023102e 0x207c1e791748043 0x205c10f82250026 0x22ba009c07f0046) (w 0x1fc0108013031e 0x4e0bd81e71c1e 0xdfc4094021827e 0x1f6c0f383e90c52)) (q (w 0x1f0c40a413f8042 0x1fb40ac855d0a86 0x20520c7ca4b08ea 0x12bc6b18a4b0a86) (w 0x11140c78ec1046b 0x292c411898b08ea 0xdfc409882b0f9a 0x205c09f86e31042)))) (q (q (q (w 0x4c3f9817b0046 0xc707418f83ce 0x11c42bf8e1e84fb 0x74401087db0876) (w 0x204c67b818f0fb2 0x205c09f86e306fe 0x79c00987f30046 0xb3c13e880c859f)) (q (w 0x63e0f3817b031e 0x3bc34781670d6d 0x8c37e80a31d06 0x1f7412a853b0dc2) (w 0x1f940f3817b0e3e 0x332c29d82550612 0x843ed86dd16de 0x1c7c3ee807f087e))) (q (q (w 0x79c0bd87d7031e 0x31bc1e68c008147 0x207c7a588af081a 0x10fc5b78ccb0146) (w 0x1fc01087db0dba 0x4fc371882d0eb6 0x7c40ac87d7031e 0x8c40b80130fe6)) (q (w 0x79c0bd871f0fba 0x2b8451c83848147 0x204a09fc159052a 0x6a440686650946) (w 0x28c01681630fb2 0x4c3f980210fb6 0x10fc011881700fe 0x92c5ed40218876)))))))) (q (q (q (q (q (q (w 0x15fc59b40a386a2 0xc1413b82c882f7 0x6a629b8b72831f 0x3fea0f3c08b1145) (w 0x1f3441687410036 0x44c0f2401b9056 0x7c636e837883cb 0x187431282b1068d)) (q (w 0x9f65d8868f0d86 0x9fa158c3d906f1 0x9fe36286bd0272 0x18042b484b30ac5) (w 0xb3e300845f18ee 0x706450900b0381 0xb72184c3050525 0x13221bac3050676))) (q (q (w 0x299a1bfc09b03a2 0x2e4a1d1c5ab088e 0x15d461443bf854e 0x19e423086008793) (w 0x1aec1958fac87d3 0x14c40f686791732 0x134c4a180ab129a 0x16ec23086d92252)) (q (w 0x1aea1fdc6270afe 0x1c7c493843b8656 0x7b433c91db2186 0x1b6489484d30a62) (w 0x189c2bf85bb08c2 0xfee1fd863b0c5e 0x1aea0f6c4d303d9 0x435421ec86106a2)))) (q (q (q (w 0xed41b687930eb2 0x40c2988883125a 0x1c2c4bf843b087f 0x9ec6d286c31aaa) (w 0x14c41f4867904ba 0x252c0f689750c66 0x134c267862707f6 0x160c2dd84610db2)) (q (w 0x1aea1fdc5810afe 0x57a21dc32b068a 0x57e23a8dc50d16 0x10ee29886790875) (w 0xcc14381c7017d 0x78c7399002889f 0xc405f824d03d6 0x100c22786051aaa))) (q (q (w 0x353c30540318db2 0x23ac3458b59017f 0xbe417e86b71142 0x140c018834b017a) (w 0x11d41fd88610a62 0x220c21d86651232 0x25d42bf894b0b06 0x118436c912912ca)) (q (w 0xc633c85810b76 0x2d141c989cd0565 0xd4c2618af5086a 0x1b6430286c71aaa) (w 0x78e12a8e8b0b06 0x100c0f182870985 0x2d428180b90176 0x19e401882550a66))))) (q (q (q (q (w 0x259421d86651232 0x16ec23086d92252 0x15fc4a585831106 0x502018c58112ea) (w 0x77425785a51ac6 0x1d7c52587cb076e 0x1d543a9875712fe 0x40c1b781a10b46)) (q (w 0x1f423a897909c2 0x17a42a482870aae 0x220c018892d07f6 0x25d42bf894b0b06) (w 0x118436c912912ca 0x5020f1c5810b76 0x150c63584af0a16 0x1d4c3ab8a4b0f96))) (q (q (w 0x18146aa81030342 0x2ec05888a103c6 0x2d428180a50172 0xfec2f4854909c2) (w 0x25944ba847512f2 0x16ec23086d92252 0x252c03e8031125a 0x16042c188830afe)) (q (w 0x2d633c853301b6 0xbe412b886b1e31 0x140c2ef8faf017a 0x246405a85310cf2) (w 0x25d42c188830cca 0x118436c912912ca 0xc42bf894b0b76 0x10fc4bf40b58b02)))) (q (q (q (w 0x355412e827b0e16 0xd146d286010d86 0x160c26984cf0cf2 0x252c2dd84610db2) (w 0x2d401885810afe 0x3bc02680ea8063 0xc60f68030809b 0x140c17c8033050d)) (q (w 0xce29886790c0a 0x8205ac0911dc9 0x36e76181b702ea 0x21d20dbc16b1df5) (w 0x21401041e3961a 0x16ec76341eb81b6 0xa941ee41ed8b5e 0x5bc0b48020850f))) (q (q (w 0x5be354916682d3 0xbe63c5898f1ab5 0x26ec5e482b30715 0xb4c1ab81311b1e) (w 0x2bd2098c6dd026e 0x564286436f9bba 0xfee233855487bb 0x36a21fc4671365)) (q (w 0x9e41b840db9dd6 0x415c0ae444f8266 0xcdc374447f8526 0x41cc16643378d9a) (w 0xb72166c391071e 0x28f41ae8391053e 0x9ec515435d9666 0x12ce18d82dc8947)))))) (q (q (q (q (q (w 0x572261c3af06cd 0xa9404482cd859a 0xdb6847836c898b 0x319a263c67b19c5) (w 0x19419a44d18a22 0x42c49a8a8d057a 0xaa41dc83ad06d2 0x1de44398265106e)) (q (w 0xcfa032c741060e 0xaa620383571636 0xf3435a829f0465 0x26f427886e48467) (w 0x1bc433e8f010e16 0x1a5c8b342bd8dae 0x22b40898c4c860f 0x5b40be890910e2))) (q (q (w 0x243a0bec5631b86 0xb2219ac9532246 0x3a546da433f84ea 0x3c521b4c1f30be6) (w 0x20820bcd07f02f2 0x2622079c82d01e6 0x19ec23743ad84e6 0x28842b48ce3009e)) (q (w 0x1a8434f800d000e 0xa1e2038286800f 0x2240e882a50899 0xb7413982928113) (w 0xb0a150c2a100a2 0x3cc3cf8a4b027e 0x25f472f882d1042 0x1a548b286b881e7)))) (q (q (q (w 0x262413982c68773 0x1ad40968431056a 0x5444cb444d8656 0x1a5c14f83ea88df) (w 0x461c01690c287d7 0x135e4fa86e289a7 0xeb621883ad06e1 0x158a10bc9cd042d)) (q (w 0x1ada241c5710906 0x1376340830309ea 0x13961a382a3202d 0x2c00780110025) (w 0x3752009c5c10b62 0x139e489886f1582 0xe040a3917b0ad1 0x20843cf8a4b09ce))) (q (q (w 0x139e371882d1046 0x14b443e80fb1139 0x43cc055803f09ce 0x7860f0895281f7) (w 0x110c3888a6f0c29 0xfb407d8faf0cfe 0x267c879868b1892 0x15dc53a869715c6)) (q (w 0x37d43788bb111a2 0x2ac01f8cd70026 0x3ee3788bb103c2 0x17f456d89d11181) (w 0x35ec1cf86c306ea 0xd1436986771422 0x1ec1988ee08887 0x1acc56e86b889cf))))) (q (q (q (q (w 0xa8c349833b0c46 0x15dc2b042a3868e 0x30c7b844eb891a 0x30c27444f1924a) (w 0x36547d740c39242 0x3cb448483a909d3 0x249c43886e3021a 0x2ec44cf90f3123e)) (q (w 0x23442bb84d50de2 0x37d44cf8ae309e2 0xc7c66b8bb10026 0xfc62486f114ea) (w 0x3ee07d80c30156 0x1ac435b8e8306e9 0x6746488564863f 0x20843ad89eb1496))) (q (q (w 0x1f4759882d1046 0x13442b044d58c5e 0x446c6a98d1a89e3 0x34642b685bd1852) (w 0x3ec279c56b05d2 0x435a07dc0ab007e 0x15dc52085db1852 0x3d5473288a289eb)) (q (w 0x1d0459490d510c6 0x2214371882d0eb6 0x1aea27fc71f01f6 0x14061a2867b060a) (w 0x348448d8d5b117d 0x3ec38f85011f5e 0x1e411888308a17 0x143628e853b10c6)))) (q (q (q (w 0x9747d783570561 0x218c27381051236 0x40c08988a31eaa 0x1c7c36d850b22b2) (w 0x1b8c41687790f3e 0x139e07d85df043a 0x45c4518f5510c5 0x1d6c07d871f0a5e)) (q (w 0xbac4108a4b105a 0x208c4c58ee703e6 0x333c33a41178dc6 0x45c8ac89e91b36) (w 0x7cc773804305d6 0x87427389711816 0x3ec38f894d0bbe 0x208c4c5882d0eb6))) (q (q (w 0x20ac3e688211496 0x13fc371850d0dc6 0x253486184f5110a 0x3ec38f81e112ee) (w 0x176c614884e822f 0x22b2273c5771482 0x3ebc690890902a2 0x8740cd91590a02)) (q (w 0x14a407144f58bbe 0x1e45ac81a1044a 0x13d4298853b10a6 0x208c3ad83d1124a) (w 0x24bc08c86e3105a 0x71c62f01f6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,562197647966791730944219014152751562432537),(1,106115153993800),(2,767548819398283230912360726549),(3,591806975566278765160168956039),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,139103053734094),(12,10920940892388331790341),(13,933438224828762001422367793157),(14,117658012811350),(15,2535563669437154442784435897360413),(16,9798992004),(17,84122438516868),(18,513163423616188120063032123494243206758425),(19,64684910501922991736430617),(20,614076595801589187450920935455),(22,15369674953),(24,1031443625975324792),(25,604183958513357737618859008041),(26,116561655931021),(27,120960239280287),(28,1026937276696404117),(31,14362288214),(32,99136381775375726545264647),(33,886449697400281292996817920007),(34,170428463505415),(35,1031430429486719028),(36,1139536064412196919),(37,128450951049373550557331463),(38,7674638256168252833927),(41,963870386418819095),(42,860287595594170409),(44,126457260597391),(46,100609676443681),(50,8782545833105299634731302571548701),(56,10330415394599735599109),(58,16711688345),(63,80273342496821),(64,9150296712871999447073),(66,84121834545192),(67,125908377215129),(68,905329640255578152),(69,1878047778220187677),(70,79723788017704),(72,84121834528808),(73,7969714102104837128244),(74,110510113595432),(75,84122371432488),(76,110510650499112),(77,110511187370024),(78,886398317425758365056938467369),(80,139102650900633),(81,707144865486536744),(84,47189744013587044060959016371315965969),(85,2072663),(86,6267492366631511278192207864242196),(87,2150185507567379895963784917000217),(88,9150287705672744706081),(90,959372833770741800),(95,1265571975410802758),(97,139102448681024),(101,250085953045702788528489005064),(102,4464580474287509725209),(103,66800826248541567678816308),(104,7241082702925541322193140550180889),(105,1071982619355644077),(107,113260906021007),(109,7969952807179208827016),(113,4462605518352259534761778045427737),(114,65592121789851967680847903),(118,1396163717200535583),(121,623959260964815704184081276969),(122,137453651615901),(123,123622995624119417853706265),(124,64684910916306936429092918),(125,2072697),(130,89464347903048400192700433),(134,7646725943238417589150987523104793),(135,120410819010713),(139,69521352163624091288281153),(143,468429892288421893),(144,127557242003632),(145,9150292209824074612856),(146,84122639949876),(148,86321663205428),(149,117107988783156),(150,126456790745271),(151,86321931657268),(152,5111736737828145618171040608190505),(153,84122639835188),(155,117108257234996),(156,86321663090740),(157,117108525670452),(158,117107988668468),(159,886458763679836601167791857689),(160,446468079780833628190824606195619478421520),(161,16712106024),(162,118211258884249),(164,1787946096174227460),(165,1751930493294796804),(166,3209972179399069605907),(171,12618036868861837647879),(173,139101174472756),(174,1044926384022028328),(175,124828712093099231600631881),(177,1031448572635545640),(178,5608355191693888880664),(179,138554371768461),(180,87421443301508),(183,14698553521),(184,1121512867729973332),(185,138548733771828),(187,9150553418602596302968),(188,8486470661088258236550),(189,7859218307790176133256),(190,35893517079670921251581289402527383581),(192,484613268308812813746280110157809817337892),(198,89466598545441380863647761),(199,8560320669634796781608),(200,106115624075304),(202,16711876648),(211,14362001472),(212,1044962121573015688),(214,1031427681042202664),(216,16980582614),(219,7969952807179208827027),(224,386601978054487695099226113023435073650719),(225,381132868066176022943822644798071767244808),(226,968361341596360756),(227,959372835784204340),(228,896320791733747847),(229,238048294379540),(230,14295474321),(232,15638011944),(234,959370085729984564),(237,139104932773974),(239,837758051981418645),(240,1035944470648619073),(241,7379409281793667956759),(242,36573843348931777044553736),(243,126039814556467958372638773),(245,65288746488181015947804712),(246,995412629462908952),(247,5111711971772292256281481385705525),(248,7859159749997756579892),(249,13134568225872584286281),(252,37782658488106155097006109),(253,117661972742198),(255,9298154425769613828149),(258,47522051017480196892684665266186100740),(259,103914654621847),(264,15503794369),(265,255037713018322819097787834388),(267,1135013220714774581),(281,869298644212678696),(282,562205959759089589286293044229650571116552),(284,118761551691981),(286,1139544860908839095),(289,4021840609816753848364),(290,1040457422366900417),(292,110629920908487532063866950),(295,125359158239381),(300,16711688264),(301,689132665597231156),(303,11363464594522804396052),(304,12953321524),(305,4611924725152235044872),(308,68916667879307815548166169),(309,3136216737647471829014),(310,10773132750418941878276),(311,9002857882567747993621),(312,14315123789751604518916),(313,95118829191208),(314,95118829854760),(315,125905692565544),(316,90718635196456),(317,125905154768936),(318,1040440377788973190),(319,1130498624762978356),(320,125905692565556),(322,117111746928773),(323,968380035038765096),(324,16980295766),(325,31435871731111196889497625),(327,18135842788718783878053908),(329,1044931881580167208),(331,75264044950195159594098772),(334,262460819745340580137078677510),(335,100617059360808),(336,70124560519169264784408616),(337,69821922911600524665585704),(338,100616522227752),(339,127005875298344),(340,106115490046004),(341,138000387440692),(342,127008962437172),(343,1040455772629557383),(344,73751042816595526283329588),(345,1035923583015108649),(347,589329886598786379528346435636),(348,7181353014),(349,137999716352052),(350,16980222004),(352,257506036793989633953746829320),(353,138546787024920),(354,792724804889280552),(355,1044931881714614312),(356,8560081975006121230376),(357,127558852731087),(358,8560113500202573299752),(359,5030621959530304079447353623568504),(360,1031441424602669108),(361,12953264180),(364,8781695134059420057773),(365,106114751766568),(366,12483674284),(369,9297978754047796494389),(370,1135025317490532508),(371,1603338648726937645),(372,16980336856),(374,136903559659592),(380,1391648022676627481),(384,99139185689483229163495449),(386,11879686184),(387,1794223),(388,1044930232312725544),(389,117111747322004),(391,16912449656),(392,9261337509272361509036),(395,12953313437),(397,106114751782952),(399,614090199279714842849350058170),(400,131402243891334),(401,36573843150775042707734545),(405,12953460776),(406,14610298719827592028177),(410,569516497854874337365287313430),(411,16711983144),(412,14430052550),(413,11879702568),(414,73752924452052736723288116),(415,70124191570776442023223336),(416,12483698833),(417,136904835670056),(418,15638241320),(419,15638257704),(420,1098968479300739124),(423,118210990489753),(424,11879456808),(426,7084346957107567919145),(427,12282388532),(428,12550823988),(429,12013690932),(430,100616857894952),(432,16644751446),(433,11474343244838134538281),(436,3992318007128340062201930750295545948561547332),(438,18135842811234582790307848),(439,4949452702198146425574575519735861),(440,103365100077108),(441,1098981675118133300),(442,12483698728),(443,1098976176620339252),(444,9002857882567748780084),(445,136353669906519),(447,7969930299079226761256),(451,2040023),(458,959379434061897780),(459,1950092727538901018),(461,524933726977814206513796030486),(464,1532059),(465,309517654655852341340592898077),(466,127008962355252),(467,1878058225996693540),(470,7121289985948788359208),(472,51177306289150289321057407986439438342),(476,1044953875235856560),(479,1040437629077045288),(480,106115557187636),(481,106115557081245),(482,136904567357480),(483,9002853371271070253108),(484,136903963369679),(485,120410953392288),(486,106115557072948),(487,106115556941876),(488,1032479775496354295908254785561),(489,1044961020786090036),(490,16712015912),(491,16711360552),(492,103915459944500),(493,139100905906228),(494,31133566489222998286213145),(495,139100905988253),(496,9002970472558433034292),(497,1135012671898640437),(498,1135012671898484789),(500,1044961021927202980),(501,104465886994472),(503,14352044306644888641580),(504,8560320682279919001733),(508,9150616450848994435111),(509,9003042551046480232581),(511,968386632779800729),(513,106115691372716),(516,1130509070056456244),(519,76170886951906917381406919),(521,84627943648315083336130577),(522,792353564936710433623025090592),(525,963857185367072791),(528,255046176679795873351960272937),(529,31133566480215799031472148),(532,901323111316264702221071253524),(535,8707732500884695056524),(541,125907840278568),(542,74962108724259270552780816),(543,8449577176787116400692),(545,9335083946572208734248),(546,13134644787616005333065),(550,70126183909212793113837608),(551,846760851511083048),(552,1071984268623208631),(553,11953940565911451246596),(555,5111736737827961231782450476032105),(556,117661972529180),(557,139104865665144),(558,9335169511663103844472),(561,14430052502),(564,954875284611965060),(565,4624924244414610662731703643259033),(566,1026937276696404100),(567,25691961310803128658157593),(574,3837386685925652897799),(575,70126183859667699789512744),(576,524934334982823161543476322326),(577,9298127404177755766908),(579,8523368657784785150085),(581,1040450274668380295),(583,869298093988085920),(584,959380530352267398),(585,1387141674136117293),(586,963883583378350214),(587,118211393101977),(588,762601289559132618884565377030),(589,1035945575865442438),(592,1044961021591396497),(593,1031424929914322984),(594,84632924305248181054283796),(596,12101951365465422479368),(601,869296994543566888),(603,99136381680793537099407385),(604,136903559790678),(605,130857722978449),(606,66498890031626076663390340),(607,1135037413527888044),(608,72241435158665718756802612),(609,1387177408666705940),(610,8560194574341714796584),(611,15906676929),(614,1837526928123871308),(616,129756265242800),(617,9298194958170220077161),(618,20106723626708296177672306732099117076),(619,36573843430028459395964953),(620,136903896260808),(621,138554036224207),(622,8781573520375263109284),(623,75565759756583886278369305),(626,127008761045032),(627,69521352163617493681905728),(628,139102986404023),(629,127008023109785),(630,130567973429475023482552332),(631,1044961021390094500),(632,1062968273745338544),(633,16980304085),(634,381154304565475576188455565245970053799956),(635,125906363654196),(636,8744747601617900642452),(637,1769943792292634630),(640,125908041441320),(644,2535556246633138598848614415646728),(646,7647092407343953683299324924534809),(651,4611924725152235003912),(658,9298131907231251767449),(685,564564738362135384879714967593),(687,69823399047488273917337664),(690,841831266642862133021270769670),(694,14430150857),(695,977398225181523992),(706,13490184345),(712,16711753881),(716,4464575969588236591124),(726,126035128835749417312296977),(731,120410818732189),(739,84625951183758698876117000),(740,84628017435291377369079833),(741,1035927981531652233),(755,15436906723),(757,83571205922840),(762,69290958628983419735787968008634794036),(764,14429659283),(765,73753072152125359231639700),(767,1044961022799355956),(768,1062977070777794724),(771,27808430103909512377475080),(776,15503794352),(777,14430150854),(779,37782068115730203068801032),(781,1076477972511776935),(783,954873083776147561),(784,118761551569053),(800,117111478821021),(801,1040449724912705683),(804,16712007732),(808,136904567357641),(810,139104865493112),(818,3800421132487614603289),(819,16980304073),(820,1044947826982265005),(821,127008962519223),(835,127006478434344),(836,1135037413527748780),(838,1387177410411536413),(840,64987179215157498456768564),(846,129757741654192),(851,986407079945707673),(858,106115557081140),(872,16712114228),(874,981897982155620454),(875,16980549684),(877,16443547700),(878,16443416628),(879,9298276040562678857781),(886,574474001664461020513143545988),(893,1099002568590713010),(900,108202661339699891323461673),(913,104465886683271),(915,213856219611140),(916,16913473660),(917,819742003801809029),(919,227053312335910),(920,126034243265919892595023877),(921,222652312633348),(922,224851335888900),(923,36573806257286895288631316),(924,124824173590529663033212935),(925,1616842849465696276),(926,3514653),(928,3547445),(929,15237289861050295115805),(930,154485075001366),(931,1878035133500973082),(933,108210298805166112460169254),(934,3481873),(935,524947026748403106550892535833),(936,12544200348022356475909),(940,3514649),(941,3547417),(942,118210990366867),(943,3416349),(944,139104663568468),(945,3547421),(946,3514655),(948,3252517),(949,6247229771624200768471146594091012),(950,584371778990724007074964283556),(951,14429905049),(954,3449129),(955,3481897),(956,3547433),(957,1751958535203831884),(958,1783483730447679532),(959,14430052487),(960,1819512527466643500),(961,1842030525603495980),(966,2531609),(967,1391681011582730300),(970,1121521665835827272),(971,62870636653085369849487502),(975,3547447),(976,99135754491495030840303621),(977,14942340133497879494687),(978,12953509940),(980,564567156693426008649184288820),(981,102816619528358),(987,3547457),(988,3219821),(991,36573843357940625969455112),(996,3449161),(997,3481929),(998,3514697),(1001,1035948325315731656),(1007,51177326569086128772667878758819184646),(1012,3514709),(1014,3383639),(1015,470472529852196690280275697737),(1019,1878060425221546052),(1020,3449189),(1021,3481957),(1026,3481959),(1027,1135037413527748797),(1029,70126184003803233058685062),(1034,886396201694835028218805321801),(1042,1387177409069359124),(1048,933471773221264109028178599944),(1050,3416445),(1054,26296534901074886576562205),(1055,16711876660),(1061,118210990121095),(1062,16980312269),(1066,15503843518),(1076,127007083143303),(1077,1130533264211607716),(1078,7969921286929149067292),(1081,1387164214594281513),(1092,13208413748962578186278),(1093,36573843294902875569987601),(1094,106113610686516),(1097,139102718173332),(1106,13208413752811003355174),(1107,14698340511),(1122,106115489849489),(1124,36573843430028459194638361),(1126,125907571515525),(1127,7896071240446439505981),(1128,1035946675981107400),(1130,10330469445491778330632),(1133,160950945486616464427092983816),(1134,95118292983860),(1136,1134992872366907445),(1137,1396220891536547865),(1138,139102651064508),(1140,134698496884788),(1141,1098981675453677620),(1142,127008962699471),(1144,7084401000295847854108),(1145,2398324445156013711380),(1147,1103508367040241864),(1148,9298131907231318925465),(1149,118761685508243),(1151,103915527053364),(1153,59490173658710331000255532482721071177),(1154,106114483224628),(1155,106115154231348),(1157,8412688192242478899252),(1166,1878056573977665577),(1173,981897982156210240),(1176,1117012568181407864),(1177,32644834507252272698957829),(1180,9150409303414520447096),(1181,1396163717603188767),(1182,1116972980930379896),(1183,116556286443604),(1206,1022593787373476292885285101641),(1213,1098981675117879348),(1216,103363288014900),(1218,972894630654976052),(1220,12953575596),(1221,3416421),(1222,106115624190109),(1223,3383607),(1225,154485544902678),(1226,2287643980713756401684),(1228,130857454837965),(1231,16980418780),(1232,1130522268021588116),(1234,118211393167510),(1235,972894630990356532),(1236,1387177408263856153),(1237,292763114783580182),(1238,981885336094474395),(1239,76472380199229268748304439),(1240,106115624206369),(1242,1134995625105424414),(1243,1098976177224319028),(1245,623995531359238160629116338228),(1246,139100905914420),(1247,614092010897345122198344368180),(1248,100616857894964),(1249,1116981226327506974),(1252,124807187562548),(1253,124805576818740),(1254,1135011021691519029),(1255,139104932921560),(1258,15503556767),(1259,119307279958088),(1260,16980041780),(1261,16979845172),(1263,2548021),(1264,103914520420404),(1265,16779108542),(1268,99135643833552435346219033),(1269,3416405),(1274,113945095885364726577160217),(1275,14496768145),(1276,139102986608813),(1277,160950945671151468505186172948),(1278,959364588843016244),(1283,118209782210612),(1284,136902687842461),(1287,120410818682932),(1289,136903627317300),(1290,12819341489),(1291,32039854985043497118449708),(1294,117110606028852),(1296,968384434159108228),(1299,1794238),(1300,959351393092788276),(1303,574473094970082794893888102536),(1304,105015844151461),(1305,3416373),(1308,909375),(1309,959376132037197876),(1310,12819292332),(1311,954848892909838389),(1312,1035948325248499865),(1314,8486529200182671515712),(1317,3383655),(1319,1031424930250530868),(1321,139102651064468),(1325,118761215746201),(1326,9335183005420361007156),(1327,9298230997419579539653),(1329,100616455241780),(1330,1139516270854783028),(1331,37782916828106975731023932),(1334,2109551357672841624852033526038545),(1335,702645110458195989),(1336,5829819668180561502217),(1337,16711852233),(1339,900803498021822473),(1340,3911092592480805240836),(1344,16712007893),(1345,12581147876616525348872),(1346,783720903834050612),(1348,13134545706772720951337),(1349,1126034062429348023),(1350,89464348029142593159110694),(1352,1139544861311721650),(1356,8412616123095850721344),(1360,130857454665901),(1361,2007278),(1362,2040039),(1365,16845750444),(1368,12282380460),(1369,783716505653289012),(1373,9298230997419579277484),(1374,99135643779503741924089881),(1375,74961850249135622187843636),(1377,99135717629532080812924953),(1378,139102516600884),(1384,4787215711312250152694669764755508),(1387,10330505479785952755729),(1392,13208364209366676987945),(1394,16980541660),(1395,36573806257286895288614920),(1397,2793753),(1398,136904567349461),(1399,1044961021926613044),(1401,16711360564),(1403,869299194304913553),(1404,1261089811427696662),(1405,11437274089914821238809),(1406,16980492478),(1407,819741999438700567),(1408,986405429537046580),(1409,6653234531235698222985584287727624),(1411,1130533811484336284),(1417,1126034062429315219),(1418,15973441695),(1419,1121524414547656776),(1420,40546078795684046355001807670527164469),(1421,106115154108468),(1423,26296424243129542303227924),(1424,130857454641328),(1425,113260906135695),(1427,89464347903039054343880729),(1428,9297843628468399939605),(1429,6715317487940734992405),(1431,2040037),(1434,1035953266741813289),(1436,262466865186095392525568417819),(1437,227806659411078104409348145160),(1438,72241914774010535626440844),(1439,2040021),(1443,9150553435095270719608),(1445,16778797239),(1446,900799093062967305),(1449,959381083329396893),(1452,10330505473189151449105),(1453,106114684666013),(1454,109413689344135),(1456,1044953874296242312),(1457,2040009),(1460,11363757328497979400217),(1463,134155586723892),(1464,13758619805),(1466,118210990448799),(1467,106114617499808),(1468,14497210528),(1469,120411020066973),(1470,10809931654726976323588),(1471,1860124092037652550),(1472,1071983720075149383),(1473,1116998821265473564),(1474,13893116063),(1476,1121506268646277172),(1478,995397782834741403),(1479,869298094457749649),(1480,9150553444991479554168),(1481,106115154460838),(1482,14430150806),(1483,693321382484719265042930016276),(1484,1035937873579024425),(1485,995412629463236672),(1486,693321382779867144933582512148),(1489,126458200227942),(1490,14698127505),(1492,1823973793681547270),(1494,13909313462567795351593),(1496,2048231),(1497,7933005241747574808617),(1498,130857253281968),(1499,9003042556542897758381),(1501,869299193499729972),(1503,117657945415704),(1505,108202919607636519171989542),(1508,1135012671898640540),(1514,117661972496408),(1518,7932964725840985636894),(1521,15973490865),(1523,16443564239),(1525,954848893111279751),(1527,544992733543440404),(1532,85770229178396),(1536,1556652),(1537,9298194926832661831741),(1538,2048063),(1540,11678351519),(1541,9298185943824139460677),(1546,13208332683068834390054),(1547,11437373174605322436639),(1556,14765719759),(1558,9298185943824139755625),(1561,16980345045),(1564,1126034062698119346),(1566,102762421323924269040902169),(1567,1265562078530797588),(1568,27808430103891370167140360),(1569,229252201357332),(1571,262474420308376188456381071364),(1573,574473095154568256077478568134),(1574,36573843213825437893599252),(1578,1396149973036507155),(1579,106115690315806),(1580,569518312498405752418686533782),(1581,227053312335894),(1584,26296350433634148407255060),(1585,13208337187766832390185),(1588,4464580457792821952520),(1589,13208364209916567281737),(1591,106115489988767),(1592,84628017435285879810891796),(1594,1396149973036556313),(1595,9150553421901131186296),(1597,127558852673712),(1599,869299193499607197),(1605,14765695177),(1606,15385147564608570695757),(1607,14429659281),(1610,19647332235249081506856982),(1612,27918278760),(1614,18858582120),(1615,4464580457792821968904),(1616,16980435134),(1619,19932323944),(1621,120960239001757),(1624,1892542),(1627,99135754491495030974652441),(1628,108312969494662),(1631,31133566489232894025056278),(1633,12101960436988187844616),(1636,127558852591782),(1637,12953534641),(1638,7932955736241568268447),(1639,1878058225996800077),(1643,2072783),(1646,981902929958609095),(1649,1581228),(1653,31133566412661804285370376),(1654,257515709381282286892631638024),(1658,89464311009554755215458329),(1659,113945095885364726375833625),(1662,614066016482921225308273319956),(1666,73752887684684622135984260),(1673,13758627997),(1674,7969961813828573528210),(1678,130857454854342),(1680,1409183),(1682,2109531549725444853037173026586632),(1683,19647073881740212246355976),(1684,11400231966485950660616),(1685,257506036793998641153001570312),(1692,14428987415),(1695,127008090284233),(1697,11437373172956054994975),(1701,136905573990601),(1702,972895730502393991),(1705,16980287693),(1709,1396151622303997977),(1711,13209264929842041118727),(1712,51509735027116656698609248628595900420),(1713,1612345848116158543),(1717,881501563393400291938766487556),(1718,12544240884268098854917),(1719,8818579613909146730695),(1728,10330568530181138620424),(1729,15503728817),(1730,99136381775375726545518600),(1731,14429708441),(1733,16711983320),(1734,16711983257),(1736,118761685704857),(1737,3691784821730704413756890334617625),(1747,1099008066954502308),(1749,11437850625441566220312),(1752,104465886789671),(1755,33249297426092078395867158),(1756,16712106185),(1758,1098999269854715973),(1761,118761685704851),(1762,1860047126223708230),(1764,15200585535083281694728),(1766,129757942980784),(1768,14497161376),(1769,14430052512),(1773,2213847997219260776468),(1775,27808430103891370167156756),(1777,120960775856281),(1780,118211795796121),(1781,954848886466486293),(1782,1556655),(1783,8377249254085287559378848803184665),(1786,14765711561),(1787,14765260945),(1789,1044962122311327951),(1792,1695934),(1796,762601289559132618884565319686),(1805,8560329700476840386693),(1809,118761148915857),(1811,1098997070630068372),(1814,15827774829740914409480),(1815,120960239280285),(1816,1031443076219510932),(1817,118761215746193),(1818,14497276039),(1821,11363757346092111798297),(1823,136905574121687),(1825,15504023750),(1826,136903493148829),(1831,118211392749703),(1834,206716306792489),(1835,118761551298717),(1836,118761551667360),(1842,1387155418836803613),(1844,14765744282),(1845,14765719757),(1846,118761216024729),(1848,2695489),(1850,16711868617),(1851,16980418748),(1853,16980238526),(1854,1396163717401862169),(1856,14295867593),(1857,9150634525732254580777),(1858,127557309161648),(1860,544992733073539092),(1866,108210962388052655999623236),(1868,30527775260712291088408584),(1870,9150233644881338966041),(1873,4464580488031875031071),(1877,1612380483202375750),(1879,824256599485046934),(1880,15504023718),(1881,206716307038249),(1882,89464237222577361335427080),(1883,544992733677674534),(1885,591805464962424588981524570308),(1888,1022569908321455219912766332937),(1890,1581215),(1895,1396172513494884393),(1897,10330316306611035054088),(1898,93695551328666361425813529),(1899,10330316306611169271816),(1900,4464580457792821968916),(1902,84627943648308485461057558),(1912,31435797822528365793714184),(1914,954875284611965077),(1916,136353804124245),(1919,117111948312733),(1922,106115624206489),(1924,1400679964231917606),(1925,544992733207773206),(1927,16980287689),(1932,16778715295),(1933,118210789040287),(1936,1878047777884643353),(1937,36573843204818238504640534),(1938,250091696365773224897927086088),(1939,139103859024055),(1941,262462935513112367475948830724),(1942,4464580486932229169177),(1943,99135754491495030840434713),(1945,10330568511489306730504),(1949,14765252753),(1950,15973408927),(1951,15503646879),(1952,1135034108012314654),(1953,13893116079),(1954,995408780232728640),(1957,10330361345906179227665),(1960,93091014645392451370721300),(1962,14765236369),(1966,990901879922294800),(1967,1139547055703654500),(1969,136353804877944),(1970,71939646596776410226475208),(1971,14610384314611744284750),(1974,106115489988761),(1975,13490192537),(1978,13490167961),(1984,106113676853272),(1987,14905446628856175190060),(1988,981897982156128310),(1989,981902380739707084),(1992,1135026966690889852),(1994,1035947774888738918),(2004,125907571703983),(2007,1499308),(2010,1433759),(2011,4464580474287509782550),(2014,6715299436706505596949),(2015,13892944031),(2017,138552828133500),(2023,10330568523584068886553),(2024,864779643436384284),(2025,8486470657790193090694),(2026,7121262956100593066007),(2027,36573843357940076079423508),(2028,88520954216476),(2031,16778911943),(2032,1126026365042745478),(2047,14765645984),(2050,12953510045),(2051,972878135497531540),(2052,9150409306713055330424),(2053,9150287705672744869909),(2058,3726625148993387438100),(2060,1117014217448464504),(2061,1117012568382251128),(2062,1130534363924660398),(2064,1062963875161702575),(2065,9150337241971252297848),(2067,1035942826683719814),(2071,3726625148993387438105),(2072,106114684592287),(2074,5030547674664027125569636388749432),(2078,1535787953053032518),(2079,137455597453414),(2081,125907840344228),(2085,125908309442644),(2092,1117012568382734456),(2093,9150233644879191466009),(2096,10330568530181138620436),(2097,3136239256746529644569),(2099,247720521641435143),(2100,62871780364728738858016904),(2101,118211460210841),(2102,1139547059999326328),(2104,6896281736338326593711902633959430),(2107,869291495843684413),(2109,15504023687),(2110,954875284611965063),(2111,118210990366873),(2115,1319601424962887689),(2123,9150490368207477612664),(2124,1117014217918627960),(2125,1040457422366949576),(2130,9150454360303662465054),(2131,9150611947249232846885),(2134,869299194305052705),(2136,2398315440155648008200),(2137,118209782268051),(2139,13134568225872583925796),(2145,9298194951023394496617),(2147,15503909065),(2149,118211795673241),(2150,36573843357952170841579545),(2151,13208364209366677250121),(2152,14497194144),(2153,584377824689800799288105926788),(2156,120411020501152),(2157,968374537145335967),(2158,10330469431197724491796),(2159,7046903951730820718612),(2160,1117011465112322064),(2161,74961370498663569405911081),(2163,8486204919017993052181),(2168,1035937873579024485),(2169,1035953272043544681),(2175,932349587141869713),(2177,9335169515514951745656),(2182,139103052660764),(2183,31133566345106709893324822),(2184,1026935627428962436),(2186,8560262138234817093768),(2189,1031444175731146949),(2190,139101979730077),(2191,154485410668564),(2193,4464580496827498176534),(2194,4464575984431777783833),(2195,1603411772693086309),(2198,9150485859658302169097),(2199,12953510038),(2201,711652309847171095),(2202,864796144030818462),(2203,136347764326487),(2207,13872852346926061133848),(2210,16979828881),(2211,9187473954736662880340),(2212,15385052987366054633508),(2213,15200261245670118293512),(2214,1396172513025007638),(2215,3800358072195683131399),(2216,8486475168537317531808),(2218,36573843294895179055702038),(2219,127008090284239),(2220,36573843294895179055702036),(2225,1044961021591560365),(2227,1949915),(2228,120960775823505),(2231,127557309030589),(2232,14698422455),(2236,16711868616),(2237,1612398075388428391),(2238,1076486769276018888),(2240,16711983319),(2242,118211795673247),(2243,9298194966416557285481),(2244,99135754595077822269685767),(2245,262474421489152474352848510994),(2247,7121298993149788815517),(2254,118760745984145),(2256,255046176052570540550318596104),(2258,8486403093895547002934),(2260,130855776862350),(2261,1892571),(2262,120410483466397),(2265,8486403079601895841820),(2270,8117504253867792375965),(2272,8486470661089399333011),(2275,117661972824128),(2280,120411020042393),(2281,116561655029832),(2284,120960775856273),(2287,9297807599670575439881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756146 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c158c4f70561 0x214c44589091f5e 0x44c4488fd11eaa 0x20b43ad84f50206) (w 0x13d62ef86db0dc6 0x17bc74a86ff20e1 0x323452587cd0086 0x20ac3ad89eb1316)) (q (w 0x1b8c41688231042 0x87427a8a99124a 0x3ec49789290bbe 0x247c43880e30c5e) (w 0xc0c0f288f08087 0x248414083d3006a 0x41c20f2c91f00f2 0x182c37f847908e6))) (q (q (w 0x262c6468a4b0bde 0x12c43e387c513d6 0xb740f28a99124a 0x1a5c35286a10742) (w 0x5bc03c8e690d16 0x14ec495885322ce 0x10c28e85290a62 0x18bc273887101c6)) (q (w 0x24a448f892f124e 0x10e07d81171242 0x91c2e18b791f21 0x2904371882303ce) (w 0x1c7c861857702e6 0x1ac1d840e381f6 0x10942238c6922b2 0x2ca45f7854b0a82)))) (q (q (q (w 0x208c4f5882d0e82 0x1c7c07d88850dc6 0x218c1a882c8822f 0x2354445828d00c2) (w 0x348448d88bf15f6 0xd1413d85011f5e 0x1d2a0b7c71f01f6 0x292c416879f052a)) (q (w 0x228a0f2c6e31042 0x40c089837911fe 0xd5c27b82d518d2 0x79448d8faf00ba) (w 0x1c7c36d816f00fa 0x20b43ad879f01f6 0x421c136416f8dc6 0xda46678f2f0962))) (q (q (w 0x1fdc6b6853f05d6 0x25344b88c0b2292 0x5ba136c98b13d6 0x1f3408b826d0a1a) (w 0x208c410882b1496 0x430c07188850dc6 0x1c7c0f08977129a 0x38e021859f01f6)) (q (w 0x234408bc52911f1 0x9b607d857702df 0x3d1428284d50049 0xef41dd83d11122) (w 0x4643718bef1046 0x9631789290b3e 0x300448488e31159 0xbae2808faf1a42))))) (q (q (q (q (w 0x242467a825d0575 0xac47d742bb90e2 0x1c5408186c50576 0x3d14282869509aa) (w 0x9436d89290b3e 0x9607d892f10e2 0x13546b18473196d 0xbac01288910226)) (q (w 0x1de43cf89290b3e 0x1f344108a4b105a 0x21c431786e31056 0x10423c8888804b) (w 0x24946468e9520e2 0x247c31789291532 0x3d142e6404193d6 0x174c29485310fa6))) (q (q (w 0x292c3e68041004a 0x1b8c41188211056 0x249c317826d10e2 0x38c490891f125e) (w 0x9607d80430b3e 0xdfc37184571441 0x25dc0f385991046 0x5cc451811d11c2)) (q (w 0x233442580208083 0x32e40bc847e8087 0xdfc04d848916c2 0x17e429b857303a2) (w 0x1c7c02081e081c7 0x15cc2fc82470a6e 0x10607d80251ba6 0x474211907f1211)))) (q (q (q (w 0x5e62fc8043124a 0x79e6318471069d 0x9b6099877f0041 0x51c1c284091809) (w 0x79c404879f0ac6 0x91c2b98909052a 0x374c7ec817904da 0x24844938d910bf2)) (q (w 0x10c0718041148a 0x942b985f90a4a 0x117c010404181f6 0x3ebc6a68dc307a6) (w 0x16cc66e833882f3 0x118a0f3cdf50b86 0x87476c826d828e 0x79c45181131ba6))) (q (q (w 0x22fa158c0fb110a 0x3484600891b21be 0x18c48c385011f5e 0x79c45181130562) (w 0x1c7c0f08977110a 0x946e9821d0a6e 0x3d120f0c04101f6 0xef40a38891134a)) (q (w 0xac608c8bef1db2 0x300448490df1159 0x29142808faf1a42 0x14dc08c82b10c62) (w 0x24bc6fa8dd3043a 0x2422158c92701f6 0x1e7c1758bb302f2 0x15cc32686e3105a)))))) (q (q (q (q (q (w 0x40f20bcc8710a6e 0x110452f854b0d16 0x5f4010809516c2 0x11c424488910226) (w 0x74426d8c4b1e8a 0x374c10e85370ae6 0x248407d8df50b3e 0x214c125889082fb)) (q (w 0x2f7476c8f4b0226 0x20b43ad8463028e 0x5e40be8bb31d66 0x24844388dd3043a) (w 0x45bc137899482f3 0x242434888ad07da 0x1b6c7d78d211802 0x18c4522827b0a02))) (q (q (w 0x21c415881790c4e 0x1040f08921124e 0x9429b8dd3043a 0x3f0c38f91c6804b) (w 0x1342012c0fb004a 0x15541898467097e 0x68c020d135083a 0x1be410590cb0906)) (q (w 0x7c20bcc5150e2a 0x134451d85fb160e 0x22141a08f230d72 0x430c451817904ae) (w 0x14440a388f71c6a 0x2e54700820b043a 0x1b1461485bf16f2 0x184c28a87150df2)))) (q (q (q (w 0x942b6856b11a2 0x104010417981f6 0x38d42fc90cb0346 0x2e54700820b1852) (w 0x1c5437c856b16f2 0xada020c6130a2a 0x1ae42688a3b160e 0x95c43883411e46)) (q (w 0x249c448862f0082 0x1be40bc871f123e 0x87438a820b0b7e 0x144428a8e011852) (w 0x234447b8b79028e 0x15b45ca86131c6a 0x5e601280fb0ad6 0x176c28e8dbd094d))) (q (q (w 0xc940698fae82fb 0x22fc75184271236 0x1a541178a5b07da 0x3e445fc85291c02) (w 0x16bc2dd85bf03fe 0x160c4fb886302fa 0x20b43db897708ea 0xfc371882b0f9a)) (q (w 0x3ec0bc871f02e6 0xe5a0f0c0250db2 0x22fc1978783037e 0x92452d84271036) (w 0x2fe42828529045e 0x16ec2df81ff1f22 0xfb4551817d0b5e 0x160c4fb871b10c6))))) (q (q (q (q (w 0x1edc23a897d004a 0xc3441587cd105a 0x25c4867868b182a 0x1b8c4108a4b03c2) (w 0x5e401f81732186 0x3ec38f8977129a 0x1f3c08181ca83c3 0x15420bec17d0aa6)) (q (w 0x73c0ef80092222 0xef40be86d90742 0x24ac50786f70b3a 0x21b4123823b0a62) (w 0x160c61485dd0bb6 0x2607d892f123e 0x2edc41584411c59 0x34c3618e5500f6))) (q (q (w 0x24247d787150a02 0xfc23a8aa31d46 0x214c493862f02f2 0x296c45683ed13ee) (w 0x240a0bec0250b06 0x292c4b687f90b9e 0x19b438388331072 0x104438a831f0d8a)) (q (w 0x1b841de8ea31212 0x24941f6891f0c5e 0xd5c4dd41cb924e 0x72c4c2813708d6) (w 0x296c55188ad02fa 0x14a470086951122 0x2e6c2dd85bf0a0a 0x942c180090b3e)))) (q (q (q (w 0xfc23a80fb125e 0x247c493862f02f2 0x1f04229400983c2 0x12dc56180f700e2) (w 0x11d42ef8501043a 0x477c25740718bd2 0x2fe207bc51d0a76 0x2b0c2df84e30386)) (q (w 0x1404038807d096e 0x1f3448d8faf01ee 0x20b441589f50eb6 0x11d401285490dc6) (w 0x1c7c4bb8179007e 0xfa07bc5e901f6 0x1c7c4bb817909ae 0x380488d417d81f6))) (q (q (w 0x229c20c8f1910d6 0x140429d88628387 0x22fc3df807d00f2 0xa0433d81c300ba) (w 0x5e401f80251f5e 0x3de07b80fb0e3e 0x36043458f3d117d 0x1d6c5258ec1219e)) (q (w 0x25c4371882d1042 0x25dc0bc803f01ee 0x1c7c07d817d1236 0x1c7c4a690c30bd6) (w 0x5e401f800901f6 0x12bc03c885281ef 0x3ebc038851d0a76 0x27d43ad87cd1212))))))) (q (q (q (q (q (q (w 0x1524371882d1056 0x11d40048871004a 0x249c3178179007e 0x2422038c0f7123e) (w 0x45520bec62f09ae 0x72e2ef8501043a 0x1bdc03c8b7f1b91 0x14c429d892b10a6)) (q (w 0x54c0e5851d0a52 0x1c414081c3115a 0x19ec3178475004a 0x249c438817d1f5e) (w 0x5e401f8009123e 0x4334568407181ee 0x28c417886c30d8a 0x10640698715115a))) (q (q (w 0x14a470086951122 0x19ec0388b9b0b7e 0x3ebc16b862f004a 0x247c493887102fa) (w 0x3dc0bc803f0012 0x1f34222823480e3 0x20ac4c58a4b1d82 0x18bc23a88231042)) (q (w 0x1c449286e30397 0x24bc0be837d0c5e 0x3dc48f892710e2 0x3ec0bc803f0012) (w 0x3ec0ff891c8013 0x155489386b680e3 0x418412b8103069a 0x22fc03882c302e6)))) (q (q (q (w 0x3ebc20c875b1316 0x3acc48d882d1046 0x25dc0bc803f01e6 0x14dc2f0897109a6) (w 0x2a8c70085bf0afe 0x3e4426d81d10d2a 0x3a0438f8c8b0b5e 0x3ec0048025005a)) (q (w 0x3ce1de891c80e3 0x4c448482951a85 0x249c2bf8585115a 0x74470083ed0b7e) (w 0x3de0168b9b09b6 0x155433684410be9 0x3f5c1a681030d6e 0x10641ab88ad04ae))) (q (q (w 0x21c409f89091f5e 0x1e7c52580f301ee 0x3acc41688231042 0x29144978179007e) (w 0x14dc2f08927124a 0x2244700859f0afe 0x74434a8aa30b7e 0x1c46458b9b09b6)) (q (w 0x3ec0048025005a 0x9618a83548013 0x18f447689991f21 0x187416c8aaa80e3) (w 0x1a3c1a382a306ea 0x344a079c6f90d86 0x45c4518f91048e 0x256c594811d0aee))))) (q (q (q (q (w 0x3de4ad90151f86 0x228c0a88b71117d 0x1c7c4be80af193e 0xde2057c07d01f6) (w 0xbcc17885030072 0x1a0435b8a310073 0x874057891b1f5e 0x1b14551871b0bbe)) (q (w 0x3cc07b82c30df2 0x25c45d88c0b185a 0x256c7e1868f00e2 0x1c7c00491ab129a) (w 0x228a057c0fb0a62 0x2bc2cf85c30c0e 0x3cc07b82c300fa 0x1c46058971185a))) (q (q (w 0x256c7e18bb10d1e 0x248d5871f129a 0x83c20e40af81f6 0x46a42b483190712) (w 0x2bc7c8848d0c4a 0x2ec438d86c30df2 0x2434791ab1f86 0x4072057c71f01f6)) (q (w 0x1c424a85110632 0x18f483d8e431d62 0x1a3c38d8bb12356 0x5640a98f4080e3) (w 0x3d941a3807d193e 0x15ac10e8885007e 0x14c42ed85df0b06 0x1a3c8d58f910b76)))) (q (q (q (w 0x2ec436180af129a 0x3ce07d80090e3e 0x17c207bc56b22ad 0x218c1a086b70cda) (w 0x1be43478265020a 0x1de429489711762 0x1b8c411898b105a 0x3cc03884db068e)) (q (w 0x1c7c07d894d0012 0x31c408189b6820b 0x22fc79f8fbf1236 0x414161807d1b02) (w 0xfc371882d0eb6 0x3cc26d834701ee 0x1a3c55180af129a 0x1c7c0388bb10d8a))) (q (q (w 0x1c461680fb0012 0x1c638f800901f6 0x184455083110e29 0x1c4057c5370c8a) (w 0x2662038c0090d1e 0x5447e840f38c7a 0x18ec8ac8c9f0226 0xe2082c07d043a)) (q (w 0x3ebc34086b705de 0x21c42ad81051212 0x247c2ed85df0aee 0x1b1455186871242) (w 0x14c403891c71762 0xe6004868f01e6 0x1f2c1468b811b09 0x152c65387e7057e)))))) (q (q (q (q (q (w 0xde4429810300f6 0xc9450a8a310682 0x13f444886b703f2 0x249401c859f1e8a) (w 0x24ac29880f31532 0x1c6c490892f2356 0x1a1c31d868f1546 0x1be436286c3123e)) (q (w 0x3ec00480711762 0x15c2af827c8073 0x18948d485690632 0x1b0c01c848d09d6) (w 0x1a3c8e38bb10e36 0x22b201cc0710012 0x5640a989091e7e 0xfc02bc07d193e))) (q (q (w 0x160c2b5821d10e2 0x24ac29885db0bbe 0x18ec01c91ab1736 0x1c448f80090d0e) (w 0x87402b8870820b 0x18ec6148fff0b06 0x44e550831080af 0xada09fc68f18f6)) (q (w 0x10740328bc9026e 0x1a3c38d89291212 0x18ec371882d0df2 0xfc02b85bf1122) (w 0x249448f868701ee 0x245d8813f0c7a 0x4142948a5b00e2 0x5ce01c858301f6)))) (q (q (q (w 0x3542aa8cc32351 0x5cc15784170922 0x296c4fb885300f6 0x1a3c551871b0b06) (w 0x1f342948bb10d86 0x1a1c31d86e31056 0x247c0048039020a 0x40c15540d580e2)) (q (w 0x3ed4484806518e2 0x1f479988ad1e7e 0x18f449280d510e2 0x15c2df8891027e) (w 0xfc371882d0eb6 0x18ec082852901ee 0x24a40048bb10d0e 0x2bc01c8071123e))) (q (q (w 0x27a004c0090d1e 0x31344da402b8056 0x2fbc1d48435043a 0x256c442891b1652) (w 0xe6004841f01f6 0x15e8918d391759 0x256c4428b290e6d 0x1c0c2b2406592ee)) (q (w 0x22fa038c11906ce 0x2be442891b019a 0x221206ac6ff03e5 0x2232082c95b1e5a) (w 0x1194435417384aa 0x1c520bcc6850506 0x145451d8f430556 0x15ac30988d11c6a))))) (q (q (q (q (w 0x184c6b7871a82fb 0x3c1401c41e18ad6 0x290462c40398012 0x51c2bb906b028a) (w 0xfb42068381015e 0x1b8c416879f0072 0x3ec7e190c31236 0x1fa01cc0090656)) (q (w 0x2be0058011001e 0x1f346af8e9514f1 0x2084415879f1496 0x1b8c223811f105a) (w 0x21dc43e886f10f6 0xf4464c411f90fe 0x7fe48789151226 0x225c44e83d11135))) (q (q (w 0x8d61268d12841f 0x208c3a089a9041e 0x10ec08f86e3105a 0x23442bb80af09c2) (w 0xe400487190dee 0x33dc43b420f9c02 0x7ec29e84750dc6 0x3c14107803f1746)) (q (w 0x338a107c0090656 0x83e004820f0c3e 0xef418180bd1129 0x2fbc340825d0752) (w 0x1bdc30f80af1d12 0x21d408c871919c6 0x3804782820f1282 0x2f601c80090656)))) (q (q (q (w 0x83e24b8a41015d 0x459c2b4868b22f5 0x21ec33681f28493 0x14a434a85010d6e) (w 0xe040a38249015e 0x20843cf898b1496 0x21bc371882d1046 0xfb4195887710fa)) (q (w 0x83c05e89890c3e 0xea421741f38012 0x180441180351886 0xd1413b867b0dc6) (w 0x7fe4878fbd03fe 0x130c239801b1ac1 0x22e400280710532 0x31d462a88bb1166))) (q (q (w 0x1e7c3a089eb008a 0x3adc371882d1046 0xe410781f303fe 0x187c16f840d07da) (w 0x156400480bd1312 0x22e408688b6800b 0x20b43cf8c751166 0x10ec08f81ff0dc6)) (q (w 0xe400284e1028a 0x262430f840d07da 0x22ca002c009017a 0xfc0fd853d1d46) (w 0xe606688748037 0xe4022c145041d 0x6c002890d1162 0xfb44c4840d0c3e)))))))) (q (q (q (q (q (q (q (w 0x1662002c009017a 0xb541a58b5b05c6 0x243c7de891519c6 0x2ba01cc00901f6) (w 0x1c670087190dee 0xe0443e81511171 0xfb42068ecf017b 0x1b8c416879f00e2)) (q (w 0x2e64004820f0072 0x2d6c4324071800a 0x221443b8ccb0d1a 0x2272066c00901f6) (w 0x4364bb887d1352 0x20b43a0823500ae 0x1c40a280390dc6 0x145cc800901f6))) (q (q (w 0x47e23a8bac80e3 0x7ec29e86e31282 0x2e64038803f1746 0x37b45dd4005800a) (w 0xb144c0809e80e3 0x2d6c1b88beb056a 0x102c13983cd02e6 0x2419582d31312)) (q (w 0x141958071000a 0x7947c4409f8012 0x380438c86f71f2a 0x14741128830828b) (w 0x7ce5d291ad10a2 0x1a5435c80d31d05 0x87c8ac41ff8a52 0x7cc595888f041f)))) (q (q (q (w 0x315c03e8eb31f12 0x243c437890d122a 0x5144c4834b03fe 0x2400282d31732) (w 0xe120f9c6e1013e 0x1e7c14a8bad1a72 0x1e7c05e8249905a 0xfb420686e3105a)) (q (w 0x14169814503e6 0x2f604f8b990012 0x87410f8c570869 0x338c8ac834b079a) (w 0x21bc4868b2b111e 0x2e6400282d3121e 0x2405e8235013e 0x1ad48569158828b))) (q (q (w 0x254c43e90e71996 0x1c6402b86f9128e 0x2416986e31bda 0x83c44e40579732) (w 0x251c4a9887d21ce 0xfb420682491172 0x8d40a286e300ae 0xb4c04f8b99017a)) (q (w 0x232202bc009000a 0x250443b84750c5e 0xfc5d181fb0a7a 0x2400282d300ae) (w 0x34c58c817c800b 0x1a5424b842b0e56 0x45444c4840d204e 0x23dc71a88d10c42))))) (q (q (q (q (w 0x15ac5ca861303c2 0x2ba02bc0050012 0x94c72c810f16f2 0x371204fc58305a6) (w 0x11d438d80bd8d16 0x1b8c410890d122a 0x3712087c057007e 0x463a0a2c87508ea)) (q (w 0x26a444a81f3849a 0x3ec0a289f5129a 0x1d0441080090656 0x1c6c3458ded105a) (w 0x5140f9810c828b 0x2419580fb1bda 0x1b8c087882d0e82 0x1404f8057007e))) (q (q (w 0x8ac7ae410f8012 0x5640888ddb043a 0x5161de81650c5e 0x1e410e8df710b9) (w 0x56408882631bb6 0xef40a2894710fa 0x16bc6f681f32366 0x43cc8d2843b015e)) (q (w 0x1524700810f09a6 0x27c02b803f0656 0x43e07d8009000a 0x3948668621111d) (w 0x1e7c6d58e7d18ae 0xfc00286e3105a 0x39600483ed00ae 0x8043d180c70f01)))) (q (q (q (w 0x1c0c11284ed0406 0x22c442b83af0e02 0x59431784991292 0x217403c8ed6818f) (w 0x5164a3887d1172 0x80403180dd018d 0x22c442b8225033e 0x6ec0a281650c5e)) (q (w 0x1d643b285af1cd2 0x1e7c05784411466 0x14ec30087990f3a 0x19ec1c0851d0a52) (w 0x44cc21d82770a02 0x3e426990f321e2 0x103416f80e50c4e 0x152408783ed1312))) (q (q (w 0x3ec0048005013e 0x1c2031c057007e 0x1c600480630656 0x11d403c8b7f2295) (w 0x243448a885115fe 0xb1a063d1a510de 0x2cf438a40dd8542 0x1bc25640c18182)) (q (w 0x151426687350896 0x36dc3e285cf0ba2 0x211443d847516fe 0x21fc43e887510ce) (w 0x1a2c31391331db2 0xd1406084e109ba 0x1b1401e80c701ba 0x874081813d0042)))))) (q (q (q (q (q (w 0x5cc1d681d506e6 0xf34139890516b6 0x2624200840d0816 0x27c03186dd00e2) (w 0xfc00280090656 0x1a9c057406380ae 0x1be2c182531cb2 0x46b40a08b59111d)) (q (w 0x2dfa038c9170b2a 0x2bc2dd80330d86 0x1b6428e8d6300e2 0x244c257844109c6) (w 0x72c03e84751586 0x246c437890d122a 0x20b43ad854901f6 0x20ac3e688211496))) (q (q (w 0x24002806f0dc6 0x15c0318b99007e 0x21f404e887480e3 0x16dc1fb88b8813b) (w 0x25cc4a3810d0002 0x2748928e7d12ee 0x1e7c07d871b0d16 0x2084525882d0e82)) (q (w 0x24700806f0dc6 0x3b4000409d9732 0x25cc4a3887d1172 0xdc899914d12ee) (w 0x27405785bb0a62 0x20843cf874100e2 0x380403786e3105a 0xfc002800901f6)))) (q (q (q (w 0x60318b9900ae 0x3941a581ff00dd 0x2437080011312 0x60318b99000a) (w 0x16bc58081030949 0x150c0a040718882 0xdc4558aff1e96 0x358c0388f890b76)) (q (w 0x2b0c25b84e30a3a 0x72c3ad8a4b0f9a 0x11d441688211056 0x21bc48689151d66) (w 0x152407d89171236 0xb4c0318b99000a 0x15c01f80090002 0x21d408f913e80e3))) (q (q (w 0x448a04ecb9910fa 0x87426040c782b2 0x16bc64f8ded0e36 0x31c4a38f9500fa) (w 0x2740ac8e011732 0x10d2072c00905a6 0x87c1a9889d079e 0x222c64f885d043a)) (q (w 0x31c4a388b900fa 0x3942dd8531006e 0x3804038809d02b2 0xb4c0318b99000a) (w 0x15c01f80090002 0x39614a8fb6818f 0x3e52076c5af0bbd 0x3ccc076889d046a))))) (q (q (q (q (w 0x51403e82550a76 0x327407289471172 0x7fc038809d2266 0xfb44c4840d0696) (w 0x2e6400082d3018e 0x1402b803f00c6 0x82000c0090dc2 0x16008800f0016)) (q (w 0x31ec590800b8a52 0x1a3c8d583470656 0x466588000801f 0x9f4312805b0ad1) (w 0x15e5d886c30d1e 0x18e29886810d6d 0x15e02b848d000a 0x102c30f834b0036))) (q (q (w 0x441f68989081a 0x434791ab0012 0xbec36283728023 0x39b200dc6b71762) (w 0x2bfc64f40718b06 0x9543cf8a771b56 0x1b8c21c882d043a 0xfc313880700e2)) (q (w 0x3dc63d86b701a6 0x46ac07d80af0a52 0xd2c206800f0d1e 0x40088cb11312) (w 0xf3400d40118012 0x14008852917ce 0x32c44c4834b00c6 0x2400091ab0d1e)))) (q (q (q (w 0x1be45bf88208003 0x332c72a862f08ea 0x10dc01f8ba30656 0x14c4001825320d6) (w 0x45c42038e01000a 0x1cea008c0090002 0x219453788a50b56 0x6e43b887d10f6)) (q (w 0x110400d8deb1db1 0x4142ea828d0a06 0x1a2c468838b028e 0x1b147e9868105fa) (w 0x2d2c1438faf0e36 0x10ec87980110a62 0x45c42038e01000a 0xea407d80090002))) (q (q (w 0x433443b401b843a 0xfc22c853d1166 0x43cc0f982410036 0x10ec1f58431086e) (w 0x45c42038e01000a 0x6e00880090002 0x1fc0c381c90ad1 0x1a0435d8e8302f2)) (q (w 0x2d2c8e086c51f5e 0x101c70080050a62 0x2f435b4071a2e2 0x20840e589510cf2) (w 0x14f472a847510ee 0x1c401f8fc31746 0x3ec370801b1732 0x14298800306fa))))))) (q (q (q (q (q (q (w 0x48b884071c02 0x3eba008c0110012 0x4008801b8696 0x19e474140118012) (w 0x332c34b8b210d6e 0xaa41e082330d6a 0x12b40338734813b 0x17443e28731099a)) (q (w 0x1fbc6e288030b9e 0x3e0443d84751786 0x21fc43e8865108a 0x327c03c8846815f) (w 0x62c07880af1e46 0x51c02d828d0882 0xbf41c68b930a06 0x338c362868b0d02))) (q (q (w 0x13840018b4b0e36 0x38040028531006e 0x101c802803f22e2 0x10ec0048255043a) (w 0x380400285bb00de 0x43cc0049171080e 0x78421d8431086e 0x14298809d0022)) (q (w 0x101c37091711c02 0xca02dc0090002 0x1b0c35e85bb08c2 0x1a0474186ba8067) (w 0x2745a58ce30066 0x101c70080050a62 0x274008805b22e2 0x45c470080050a62)))) (q (q (q (w 0x2400084070dc2 0x32c400480010036 0x60048001080e 0x12008ce590009) (w 0x6e86890d916f2 0x7aa02dc56b0482 0x160c12981b7016a 0x2de41e5801080df)) (q (w 0xffc00240118ad6 0x2be1298b7916f6 0x263c164828d0705 0x26a4131878b00c2) (w 0x14f47b78876816b 0x2f60008dd3007e 0x2f4063c57f1ba1 0x46b47c540bd8002))) (q (q (w 0x241e1848f0cd2 0x14dc35c86970242 0x2d2069c0011ba6 0x34c22c84812062) (w 0xcac00181fb02b2 0x2407d895b03a2 0xfc05e853d093a 0x7ea05ac0011ba6)) (q (w 0xc069cba3224a 0x2f406380b50422 0x12740048dd3007e 0xad416340b58002) (w 0x338c33482fb000e 0x1ae434b8dcd0422 0x2f60e885370656 0x2f54029853d0901))))) (q (q (q (q (w 0xc05e803f1f86 0x934000849d01f6 0x2405a82530482 0x142d78c8a81cb) (w 0x48435c8ebb08aa 0x14dc10881d10656 0x394078c56d0afe 0xe2072c0010012)) (q (w 0x84407280b504a6 0x24000849d0006 0x22fc0a880648073 0xa540564065910a) (w 0x21f40668a6f077a 0x93443b886710ca 0x24120825300ca 0x19607d80b5043a))) (q (q (w 0x189c6348c4d14e1 0x1b2407f8188815b 0x1bdc2b186df0bce 0x373400385cd0cf6) (w 0x37ac05686691542 0xd2c2cf803900ca 0x15cc67185db05ae 0x14dc12a8241043a)) (q (w 0x127400182170422 0x1b8407282530002 0x3ec00480b5049a 0xfc0698bd4800f) (w 0x12741088003000e 0x2405a82530002 0x364c455400781ca 0x443c43d403990de)))) (q (q (q (w 0x2272032c86510fa 0x44cc03291251e46 0xb40018b350072 0x1c2b6803f0422) (w 0x874000849d01ca 0x2d41298241049a 0x2fac22640078012 0x1a5c35a8b5b075a)) (q (w 0x744195800f0d72 0x1c16980010a6e 0x1dc57340398012 0x243c5958851122a) (w 0x18c40f2406590de 0x954032887d015b 0x34fc6e9821d049a 0x424e80030ae6))) (q (q (w 0x2400382d30072 0x254c8738c4c816b 0x1945ba80ad1172 0x374c10e824d04aa) (w 0x127400185731a7e 0x1c16980390002 0x189c032c0b50012 0x2cd48b18ce2815b)) (q (w 0x15cc69f853700ca 0x2b400480390002 0x254c318833480cb 0x7ec29e81590422) (w 0xc032803f17aa 0xb4c000849d0072 0x113201cc009000e 0x1a2416b827301ba)))))) (q (q (q (q (q (w 0x3c34b8ebb08aa 0x14dc35c802d0afe 0x15b40e8832b1b9a 0x400380fb0072) (w 0x3f5419140658012 0x1c169886f10a2 0x874032856d007e 0x2424e800304aa)) (q (w 0x3c2a001c0010072 0xb4c2b6803f2266 0xa540048241000e 0x401c80c70006) (w 0x7b464540ad80ca 0x1b1406040b58d2a 0x201c4d382fb06e6 0x15fc6458e81097e))) (q (q (w 0x31c12a824d0dba 0x1c07d86b7005a 0x401c85370012 0x2624550800917c6) (w 0xb4c29b80b50e36 0x240008039000e 0x1dc056885c816b 0xc89980b5193e)) (q (w 0xfc00382d3166a 0x90410e80650ada 0x31c016800904aa 0x2410880010072) (w 0x24403f40018002 0xbec1494003810a 0xd7c001400785ea 0xe613988ea8013)))) (q (q (q (w 0xfe152818714c5 0xe636b83db0071 0x3482032d17d0e35 0x8203fc34507a6) (w 0xcec06e82930122 0xd140978ab3078e 0x2b613d86db0692 0x4a05ac84d0009)) (q (w 0x306572801399ae 0x45c12390d10009 0x12066c5771482 0x3a12069ce01144e) (w 0x9ec27780050a52 0x1a5435b40dd868a 0x3d637b80f481cb 0x10d437c82db0965))) (q (q (w 0x19ec86940f98e32 0x142dc84e881f7 0x3fe66b911d07be 0x15cc29b88f901c5) (w 0xc22009cdf50026 0x91c04940e384e6 0xe2450a82c48127 0x57402f847e820b)) (q (w 0x10dc18d898c821b 0x2ed455d410f849a 0xf340ad86b50d2e 0x37ec2988004823f) (w 0x46ac5d886c3027e 0x459c16580048243 0x459c00241418d1e 0xefa0a2ccd7057a))))) (q (q (q (q (w 0x2c840a0415b86ae 0x506195868f068e 0x275468e837505b1 0x46ac1a3868f162a) (w 0x45340a3856282cb 0x6de2a08c468317 0x6ee37b91570009 0x72636d83d90679)) (q (w 0x1d420e5c3590df5 0xfbc13840198032 0x1844322811283cb 0x44e29b868f13c6) (w 0x156758907b00a9 0x2d666b82e90169 0x26f2021c5f90085 0x51673b81450d2e))) (q (q (w 0xb5434791ab00ad 0x7ae33d869c80af 0x1c6c203805719c5 0x7fc00240578d1e) (w 0x79c1258ba51a26 0x3cc00241ed869a 0x1c2079c68f2356 0x14c404e8faf0696)) (q (w 0x45c42038e01000a 0x2760c18e4e80e3 0x335c61985b50009 0x340e941839aa6) (w 0x1cac58c400d8436 0x12fc17f91351eda 0xdd41dc84d1068a 0x82c38a85bf0df2)))) (q (q (q (w 0x23dc0f086951852 0x2e542b6818311a2 0x60e00886130ad6 0x3a20e9c3470241) (w 0x95c58c80b3011a 0x101c86583750a02 0x60c2088a3d0832 0x78447b8011172a)) (q (w 0x184c71a902700b2 0x74c4688c290b7e 0xfea046c56b0ada 0x4d401141838db2) (w 0x15c409b8e268047 0x1db430041358dba 0x786182867b04ee 0x294c00881e911c9))) (q (q (w 0x7ee6fa84d883d3 0xf240fd8e6b0009 0x7ea100c57503f7 0x2ec20fdc5750b3e) (w 0x6ee46885310376 0x167c101cc290bb6 0x7ec4ac856b0ada 0x104c8a28860841f)) (q (w 0x2dc400242179106 0x3d410dc2371ffe 0xed479042418b3e 0x418c48c80ff12fe) (w 0x252c43084130eaa 0x22f444181e71eaa 0x7ec2cf820f0482 0x83e2bb8de281ff))))))))) (q (q (q (q (q (q (q (w 0x1d5207fc59f01fe 0x15cc4ac8b9d0116 0x220c08880b10ad6 0x22e0fd80ff1142) (w 0x21341748c290009 0x25642b682028483 0x22c120897f0b56 0x167c0fd80ff1142)) (q (w 0x80e04689588117 0x2284120897f0b56 0x22c2cf81fb01fe 0x52442187208117) (w 0x21840398f3b117a 0x1d5486e84130342 0x25644a585ab1e42 0xecc045856b0ae6))) (q (q (w 0x228444181110162 0x22e2cf81fb01fe 0x6ea07fc36f0aa5 0x6ee2ed8c290a6e) (w 0x22e2cf808b0aee 0x9060d083d10ea9 0x1bba124c3bb04bd 0x2d1c1ae425f8686)) (q (w 0x9c622487a084df 0x10c207fc0ff0ac5 0x73c103818907fa 0x2e5471a859d01fa) (w 0x14c449880ff0d7a 0x16c00885db1852 0x22842d589590ad6 0xcac32a897f0b3e)))) (q (q (q (w 0x11ba07ec08b125a 0x246445e83ed044a 0x401418b81f310c2 0x3f416a89591eaa) (w 0x220c2cf8ce3011a 0x3f6045892d0656 0x25642f185ab1705 0x167c2b685730a6e)) (q (w 0x6ea07fc65512fe 0x22842d589590ad6 0x24b432a897f0b3e 0x52469541cf8116) (w 0x3d9c50b82910652 0x130c13884af08e6 0x1d5c51987cb0492 0x22f41128b9d0eaa))) (q (q (w 0x3d5428e8861062e 0x1f44bc859f1c5e 0x169c2d088830232 0x73c126801112b2) (w 0x3f4319865512fe 0x22c49680ff1296 0x23b407941f392ea 0x444ac902f12de)) (q (w 0x7cc4a58883049a 0x24b407f80fd039e 0x3f62cf82010116 0x256207fc09102ed) (w 0x25fc12985ab0022 0x22c49680fd0142 0x22842bb80ae839f 0x3f4045892d039e))))) (q (q (q (q (w 0x14fc8c5408b83f6 0x25419f40af8a82 0x73e47988bc81fb 0x7ce32684c70d75) (w 0x5240fe832d01c1 0x6fc03b80a7032e 0x426480d85e2814f 0x9542b58e230796)) (q (w 0x444694836681c3 0x44b47694149877a 0x5544c941fb90c2 0x112407c876b07da) (w 0x152c1d48541088e 0x1d5451989eb1886 0x186466640f98232 0x16478d41559e36))) (q (q (w 0x3b741f6899280b3 0x220c48c81510866 0x7f41d48c4283fb 0x228476e824d0eaa) (w 0x25e448c801f02a2 0x220c08c865512fe 0x7f603b85c6803f 0x28a0a4c1510291)) (q (w 0x54405b819d00c2 0x1e3a051c8bd03f6 0xb7c4ac8c3d0852 0x2104671808d0f72) (w 0x26a43c987e90e4a 0x25fc0458111077a 0x7ee441892d0caa 0xc5c07c80a319c5)))) (q (q (q (w 0x93400889590232 0x220c04581fb1142 0x12ea051c94b125a 0xbfc02680eb0642) (w 0x10dc202840305fa 0x3ae29d8255171e 0x25bc0cc8aeb1879 0x3f4c4ac843b028e)) (q (w 0xa1c203808d01a6 0x2184896822b03a6 0x4014450811101d6 0x22c4a580a31232) (w 0x28e496832b1106 0x24b4051856d0179 0xa4c65c8b60817b 0x3e60e88021012a))) (q (q (w 0x15cc05e80890eba 0x226496832b0146 0x87412681491141 0x220c02d8011117a) (w 0x28e496865512fe 0x256400f8ec51179 0x1f449689190146 0x29a00fc8830112)) (q (w 0x1cf40ec81dd01be 0x1e443c9874d0eb2 0x1f413280cb16d2 0x1c2051c3bd0222) (w 0x2284051896f0cd6 0x22f410e824d10c2 0x22c02d801101c2 0x19544bf888312f2)))))) (q (q (q (q (q (w 0x252c00f8089125a 0x55417b84ee80b7 0x26b402c82dd000a 0x8644e6839d0b36) (w 0x23142ef90ff042a 0x22f429d8353080a 0x51c10e821f10c2 0x1d5476e8b9d16b2)) (q (w 0x25fc0eb83bd1886 0x46400f892d0caa 0x16c4ac902f12de 0x16604488831296) (w 0x7a02dc3171141 0x164450894b200a 0x277c8a6401f925a 0x7ca02cc1510d1a))) (q (q (w 0x16448c8faf0696 0x25fc44190c712ea 0x256429b80890caa 0x7c5ba88bd0ada) (w 0x51c0fe4059925a 0x374c12a88610ac6 0x9945b487930eb2 0x25fc450805912de)) (q (w 0x22f42b980890caa 0x256408c892d16ea 0x166441801f0ada 0x7c02c824d1721) (w 0x104c21e401f925a 0x3c8483687550a52 0x19dc27989590886 0xd144a58883003e)))) (q (q (q (w 0x246483188bc80b3 0x25640f08faf1a42 0xd1402c83e5011a 0x22841d9841f1106) (w 0x1d047324059803e 0x220c4a58c3d0fd6 0x228402c896f0406 0x110a02cc01f0116)) (q (w 0x6ea038c5c503d2 0x4062044c56b0b7e 0x3d541a886b90d2a 0x1d5420988610a76) (w 0x2244ac81191886 0xd14038897f076a 0x1644a58883003e 0x111c61f821680e3))) (q (q (w 0x22c0f489590232 0x392051c01f1106 0x18ac53390190cda 0x25d429d8f5506a2) (w 0x1d5420981d310c2 0x2244ac84471e42 0x25bc051897f076a 0x7c045805900e2)) (q (w 0x2e7202cc94b1106 0x4441d98071a23e 0x16400f88a10162 0x40bc7af40a39106) (w 0x252c44181e912b2 0x7b2053c0a300b2 0x3024430800511da 0x8c468980f51f6a))))) (q (q (q (q (w 0x1c44b7821d0102 0x2244ac8119205e 0x28c053897f076a 0x220c00f894b00b2) (w 0x2092038c66700b3 0x348448c88bd05f2 0x14dc4bf85011f5e 0x15b44ac811900e2)) (q (w 0x28e02c801f1106 0x23ec053c30501f1 0x356c45e8fb51812 0x2464412878b131e) (w 0x6ec625848912fe 0x14dc0e885730146 0x15b44ac811900e2 0x2f602c801f1106))) (q (q (w 0x2f47d78dc3014d 0x28c0dd8c4b0912 0x15b42b9853703a2 0x9b48a640a380b2) (w 0x7c412878b131e 0x220c2b689590232 0x25d4038897f0146 0xfc2053c059218e)) (q (w 0x370c0f5802108be 0x29c48c8faf1a9a 0x29e02c85730c9a 0x18405ec34d01d1) (w 0x6140cb825701b2 0xb540528563028e 0x1cf47d78d4d03ba 0x108c3c989190eb2)))) (q (q (q (w 0x34fc4b789751ea2 0x1c46e982e5014e 0x228405883b30a6e 0x256408c85730116) (w 0x28c44180590ada 0x1640f3801f083e 0x1660938002803f 0x1164968045003d)) (q (w 0x5040fc80f312dd 0x2de40088959008a 0x15dc050825312fe 0x252c450801f125a) (w 0x7c2bb80b4808b 0x15dc046816f00e3 0x104468408b803e 0x11420f807111ee))) (q (q (w 0x62a020c01f0aee 0x2564732878b131e 0x7c2bb808b0082 0x1064ba80451142) (w 0x7c020876f1231 0x25ba038c1d30083 0x18f403d83311de2 0x323c09088610c4e)) (q (w 0x1141d980710082 0x106450801f1296 0x25bc211907f1231 0x7c4ba80130086) (w 0x1042b68959023a 0x121c49e40139142 0x14dc009864310d2 0x4e00f80410af6))))))) (q (q (q (q (q (q (w 0x15dc1078b792031 0x4e00f8013048e 0x2fa00fca830a95 0x10662081a1093e) (w 0x1d5c3e580af196d 0x7e020807d003e 0x682020c5bb0009 0x243a00fc07d003e)) (q (w 0x26488a404582e2 0xb1c2e5829280e3 0x25a481789528117 0x243c8178912811b) (w 0x39d48bc80128143 0x8ac0cc40138026 0xa3a051c861225a 0xc471840a58222))) (q (q (w 0x4c89b89648063 0x54c1da8dda814f 0x24b2057c01312ca 0x41dc1b340b58caa) (w 0x1d543a98a3318b6 0x14a465540bf833a 0x37e89682628197 0x37c070d0991e75)) (q (w 0x31fc45040df9106 0x220c332832b01be 0x2e144a5801312ca 0x14c401b40df881a) (w 0x229c4988b852132 0x25fc5c280df1232 0xde4968975016a 0x252c03e826300b5)))) (q (q (q (w 0x2ac4bf800f1106 0x24b401b801312ca 0x25640098ef8806f 0x9144b74037806e) (w 0x1f428b405b84ca 0x218487f80e081bf 0x25fc44188a101be 0x40d206fc94b0caa)) (q (w 0x37c2df80cb046a 0x51c0fb89c30322 0xdc0ac8919080a 0x24b400989651106) (w 0xdea01bc0131ec6 0x25944e180cb818e 0xde01b81f70026 0x42dc0ab866f0fbd))) (q (q (w 0x28cc4c587ed1512 0x37e13287550ea6 0x2c0a052c3bd0149 0x1d5c08186d90f96) (w 0x14240cf80bf12de 0x3bfc7aa851d225a 0x9344a584750b7e 0x25940a980a51142)) (q (w 0x25fc01b88bd0026 0xdec49688830caa 0x3bfa05fc01312ca 0x54c05288a1049a) (w 0x19544bf801312ca 0x894430853b125a 0xdc45e8883017e 0x3842c985e081c3))))) (q (q (q (q (w 0x2fc11288610a76 0x54c05288a1049a 0x25fc4418037117a 0x4c4b2892d0caa) (w 0x1a2c7558b92817f 0x101c5a5871b0d8a 0x44405187531496 0x246480280eb1142)) (q (w 0x54c4ba8475017e 0x4c4b28037117a 0xcac051c94b1106 0x2fe496800f125a) (w 0x32c46c1840b16b5 0x199405289751142 0xdc45e81531232 0x25fc441801312ca))) (q (q (w 0x2fc4a5892d0caa 0x28e051892c81c3 0x21840af87531e95 0x18cc05183530696) (w 0x22f40a9892d12ea 0x220c0098965006e 0xdb2051c0bf1296 0x54c08883bd00b6)) (q (w 0x4c4b28037117a 0x1f4496865512fe 0x28c441894b017e 0x384802892c80b7) (w 0xdea02dc05b1142 0x54c05288a10c82 0x4c4b28037117a 0x24b432a897f1106)))) (q (q (q (w 0x433c4b7403780b6 0x1c6c298868b0a02 0x3ebc20c897501a6 0x252c3a98a4b02ca) (w 0x22840888c611232 0x220c00980b112ca 0x16e01b80a7076a 0x3ebc20c80bb01a5)) (q (w 0x8fc29d835101de 0x2d640d0886100c2 0x318448c894b00b6 0x2c44b288a10222) (w 0x29c1da88830026 0x2bc45e405b806e 0x2c4088805b0147 0xdc05388831142))) (q (q (w 0x16fc2db821a80b7 0x5641358959014b 0x220c00989651232 0x2be01b80a7076a) (w 0x2ee20c8b7101a5 0x164a05fc05b015e 0x8dc71980e19dfe 0x8c443080e58a76)) (q (w 0xdc4418013017e 0x147425440bf80b6 0x140433d82770c02 0x11d4284896f068a) (w 0x46ac16c8cc881d7 0x25d41a382a70d1e 0x24647d7830501d6 0x1d5c4c787cb1276)))))) (q (q (q (q (q (w 0x54c4a58d810ea6 0x4c4b280371106 0x3842f040eb814e 0x3ac896853b0496) (w 0x16c05f88bd0102 0x16e01b88830026 0x25d405fc30110d5 0x3cfc78c87cb0cf6)) (q (w 0x97448c87571f5e 0x42c463081a112de 0x228405881111d32 0x29c1da801312ca) (w 0x252c02d807d006e 0x3a7405740e19106 0x4c07080bb01ca 0x26aa057c0371106))) (q (q (w 0x2bc44188bd02a6 0x3860098965006e 0x2bc04080a31105 0x24c2051c0a7006e) (w 0x1c6401980e58dee 0x3ad41f6896f1c02 0x3d544308331084e 0x28c08c89590b7e)) (q (w 0x1ddc3da80e11142 0x2042e487570eb2 0x16c03e80af117a 0x220c009894b12ca) (w 0xce01b80a7076a 0xcc0098f0f1ec5 0x3a640e884da80b7 0xb4645896f2132)))) (q (q (q (w 0x4c4b2853d12b2 0x28e4418033006e 0x74418280071b99 0x2e5c45e40a79f5e) (w 0x1e4c2bf8759233a 0x25bc29e8f5112b2 0x1dc430834d03d6 0x3ebc0518061014e)) (q (w 0x4c4b28c611232 0xdc1d98033083e 0x2c402d88830222 0x322a01bc0371142) (w 0xdc1bd805b8b7e 0xce00989650066 0xb3201bc1d100e1 0xd1c153838f0012))) (q (q (w 0x8e09380228013 0x27e42f38a8b05b9 0x2bf48818697133e 0x1c63788ca11cf6) (w 0x1c411e8cd72205 0xdea038c5490ec2 0xcc0098965013e 0x4162057c92d0147)) (q (w 0x296c070ce5921b2 0xcc075c23b0b06 0x12e146804a81df 0xb2423b80c500ce) (w 0x19e2f483451c12 0xb1c23b80c50095 0x12e2f483451c12 0x16b435e8815207d))))) (q (q (q (q (w 0x12c4a5896f1a0a 0x218410285cf0ba2 0x25e40308091012e 0xfcc01985831296) (w 0x1e6c402832502c2 0x42c081879d0eca 0xb8412e88250236 0x24ec3cc8a3306ca)) (q (w 0x20f41d980ab12fe 0x246405780ef117a 0x25d2025c01312ca 0xd1c146896f197e) (w 0x218414982c500ce 0x1e6c0b0803304a2 0x1e64519836504ba 0x2bc00989651276))) (q (q (w 0x3842f040679232 0x42c170804b00ce 0x25fc519882506ca 0x20f40558799064a) (w 0xecc07788bd1276 0x2464057801312ca 0x12e01985831296 0x2284033c2471cad)) (q (w 0xcc2c1804b012f 0xad483e86008097 0xd140c782770cf6 0x2594025837a818b) (w 0xcc2c2804b8026 0xb2428a861a81c3 0x2ac192825d14be 0x28cc1d9883d06ca)))) (q (q (q (w 0x2d4a055c93b0f32 0xb405588a1048e 0x26c29b84cb06fe 0xcc025858d03a2) (w 0x246405780e1117a 0x25941bd801312ca 0x16406d404b8026 0x1662c1823b200e)) (q (w 0x25640c880292149 0xdf4019825300de 0x1d0c14e40298096 0x292c635860f061a) (w 0xb1412e836b0f16 0xb3416f83050c4e 0x11d41c883ed06ba 0x8c4ba803d054a))) (q (w 0x25e40da80090206 0x22f41be801312ca 0x91c45083b300b2 0xcc025858301b6) (w 0x11c029125a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,689131016530862120),(2,14631420108),(3,1067480666646577192),(4,8523220004908327936040),(5,14631444684),(6,539799287967762448274496274567),(7,15503728680),(8,14430150816),(9,14429388853),(12,6896752157180290783000830541111301),(13,14497259680),(14,117658012811350),(15,149741855825782716295497441554986657062932),(16,9798992004),(17,614082640320078872991303639080),(18,7084346956006177234985),(19,64684910501922991736430617),(21,7379382258550462029958),(22,15369674953),(24,1031441426414731384),(25,136349643374645),(26,116561655931021),(27,972888033585143848),(28,1139511322648936488),(31,968374534258720808),(32,121510666346702),(33,125908511432857),(34,1121512865716142134),(35,1031430429486719028),(36,1139536064412196919),(37,1116992771199508520),(38,7674638256168252833927),(41,963870386418819095),(42,1040457420823248937),(43,127008022995120),(44,7859137221553520287784),(45,14295834781),(46,100609676443681),(49,130855642464429),(50,1035946675981058238),(51,118761551274137),(56,1139547059462267000),(58,16711688345),(63,1031432077478101032),(64,9150296712871999447073),(66,84121834545192),(67,125908377215129),(68,14430150813),(69,70126183859674299409661992),(70,569521334664871854867128590361),(72,84121834528808),(73,972863841443577908),(74,110510113595432),(75,9150557955187706626076),(76,110510650499112),(77,110511187370024),(78,118211392823431),(79,14295769241),(80,564564737697516615993705963545),(81,136352394838069),(82,14295490717),(83,110513200627752),(84,47189744013587044060959016371315965969),(86,1031410636598706216),(88,9150287705672744706081),(90,139104864895040),(93,12282224797),(94,7674624737122832187528),(95,54503439296368982955200902276212662297),(96,16980541655),(97,139102448681024),(98,38219950075563806831830499833867730984),(99,14295834784),(101,1117003219244875863),(102,76170813106386025940492441),(103,66800826248541567678816308),(104,7241082702925541322193140550180889),(105,1671358),(106,107599010095646717134938185),(107,113260906021007),(110,1031444173246857256),(111,3133424858692872222477285408565547810955665426),(113,1044930230432989224),(114,1130539859737935992),(117,1117009816247804024),(118,120410819133600),(120,117111478820904),(121,15504023758),(122,14698143901),(123,127008023158991),(125,574473397053927716613052989572),(126,70125113921494776686878760),(127,74961333605192469249458216),(130,57733181580107307199561768),(134,70126183936238790938525736),(135,106115624050728),(137,15503794366),(139,1135025867581939865),(143,8560194579841890517044),(145,9150292209824074612856),(146,84122639949876),(148,86321663205428),(149,117107988783156),(150,126456790745271),(151,86321931657268),(152,5111736737828145618171040608190505),(153,84122639835188),(154,968391031631585332),(155,117108257234996),(156,86321663090740),(157,117108525670452),(158,117107988668468),(159,138004280434896),(161,16712106024),(162,16980418612),(165,1751930493294796804),(166,3209972179399069605907),(173,1040437629076013096),(174,1044926384022028328),(175,124828712093099231600631881),(177,1031448572635545640),(179,138554371768461),(180,87421443301508),(183,76170813110891275640963225),(185,12953198644),(187,9150553418602596302968),(188,1130529414310109317),(189,7859218307790176133256),(190,8486470664937690112052),(192,484613268308812813746280110157809817337892),(193,1031443076219043973),(198,89466598545441380863647761),(202,16711876648),(211,14362001472),(212,1044962121573015688),(214,1031427681042202664),(216,16980582614),(219,262474421304563420480881876996),(221,14765719767),(224,386601978054487695099226113023435073650719),(225,8707894644215846830239),(226,968361341596360756),(227,959372835784204340),(228,8449410521610939695156),(229,1099002568590712884),(230,14295474321),(231,614066016482934736107155431444),(232,15638011944),(234,959370085729984564),(237,139104932773974),(239,837758051981418645),(240,70126147101307335890804776),(241,7379409281793667956759),(242,2150183025642303247210969714434052),(243,14430052509),(245,125907571703981),(246,74961887286749953403265065),(247,5111711971772292256281481385705525),(248,7859159749997756579892),(252,37782658488106155097006109),(254,84626320145663420233056273),(255,74961887250736001066573865),(264,15503794369),(265,255037713018322819097787834388),(281,869298644212678696),(284,118761551691981),(288,20771276772418066938952621419057545224),(289,4021840609816753848364),(295,125359158239381),(300,16711688264),(301,689132665597231156),(303,136903694819368),(304,12953321524),(308,68916667879307815548166169),(311,74961333740312002607120424),(313,95118829191208),(314,95118829854760),(316,90718635196456),(317,125905154768936),(319,1130498624762978356),(320,125905692565556),(322,117111746928773),(324,16980295766),(325,31435871731111196889497625),(329,1044931881580167208),(331,75264044950195159594098772),(335,100617059360808),(338,100616522227752),(339,127005875298344),(342,127008962437172),(343,1040455772629557383),(345,1035923583015108649),(347,589329886598786379528346435636),(348,7181353014),(350,16980222004),(352,257506036793989633953746829320),(353,138546787024920),(354,792724804889280552),(355,1044931881714614312),(356,8560081975006121230376),(359,5030621959530304079447353623568504),(360,1031441424602669108),(361,12953264180),(365,106114751766568),(366,12483674284),(370,1135025317490532508),(371,1603338648726937645),(374,136903559659592),(386,11879686184),(387,1794223),(389,117111747322004),(391,16912449656),(395,12953313437),(400,131402243891334),(405,12953460776),(411,16711983144),(412,14430052550),(416,12483698833),(418,15638241320),(419,15638257704),(420,1098968479300739124),(424,11879456808),(427,12282388532),(428,12550823988),(429,12013690932),(430,100616857894952),(432,16644751446),(433,11474343244838134538281),(440,103365100077108),(441,1098981675118133300),(442,12483698728),(443,1098976176620339252),(444,9002857882567748780084),(445,136353669906519),(447,7969930299079226761256),(451,2040023),(458,959379434061897780),(461,524933726977814206513796030486),(465,309517654655852341340592898077),(466,127008962355252),(467,1878058225996693540),(482,136904567357480),(483,9002853371271070253108),(486,106115557072948),(487,106115556941876),(488,1032479775496354295908254785561),(489,1044961020786090036),(490,16712015912),(491,16711360552),(492,103915459944500),(494,31133566489222998286213145),(496,9002970472558433034292),(497,1135012671898640437),(500,1044961021927202980),(508,9150616450848994435111),(516,1130509070056456244),(519,76170886951906917381406919),(521,84627943648315083336130577),(522,792353564936710433623025090592),(525,963857185367072791),(528,255046176679795873351960272937),(535,8707732500884695056524),(543,8449577176787116400692),(545,9335083946572208734248),(551,846760851511083048),(552,1071984268623208631),(557,139104865665144),(558,9335169511663103844472),(561,14430052502),(564,954875284611965060),(566,1026937276696404100),(574,3837386685925652897799),(575,70126183859667699789512744),(581,1040450274668380295),(585,1387141674136117293),(589,1035945575865442438),(592,1044961021591396497),(593,1031424929914322984),(604,136903559790678),(606,66498890031626076663390340),(607,1135037413527888044),(610,8560194574341714796584),(616,129756265242800),(621,138554036224207),(623,75565759756583886278369305),(626,127008761045032),(631,1044961021390094500),(632,1062968273745338544),(636,8744747601617900642452),(637,1769943792292634630),(640,125908041441320),(644,2535556246633138598848614415646728),(694,14430150857),(695,977398225181523992),(706,13490184345),(712,16711753881),(740,84628017435291377369079833),(755,15436906723),(767,1044961022799355956),(777,14430150854),(779,37782068115730203068801032),(800,117111478821021),(804,16712007732),(808,136904567357641),(818,3800421132487614603289),(836,1135037413527748780),(858,106115557081140),(872,16712114228),(874,981897982155620454),(875,16980549684),(877,16443547700),(878,16443416628),(886,574474001664461020513143545988),(900,108202661339699891323461673),(913,104465886683271),(915,213856219611140),(916,16913473660),(919,227053312335910),(921,222652312633348),(924,124824173590529663033212935),(926,3514653),(930,154485075001366),(931,1878035133500973082),(935,524947026748403106550892535833),(940,3514649),(943,3416349),(945,3547421),(948,3252517),(951,14429905049),(954,3449129),(955,3481897),(957,1751958535203831884),(958,1783483730447679532),(966,2531609),(967,1391681011582730300),(970,1121521665835827272),(971,62870636653085369849487502),(975,3547447),(978,12953509940),(980,564567156693426008649184288820),(981,102816619528358),(996,3449161),(997,3481929),(1001,1035948325315731656),(1019,1878060425221546052),(1021,3481957),(1026,3481959),(1027,1135037413527748797),(1029,70126184003803233058685062),(1050,3416445),(1054,26296534901074886576562205),(1055,16711876660),(1066,15503843518),(1077,1130533264211607716),(1081,1387164214594281513),(1097,139102718173332),(1107,14698340511),(1127,7896071240446439505981),(1128,1035946675981107400),(1130,10330469445491778330632),(1133,160950945486616464427092983816),(1134,95118292983860),(1140,134698496884788),(1141,1098981675453677620),(1142,127008962699471),(1149,118761685508243),(1151,103915527053364),(1155,106115154231348),(1157,8412688192242478899252),(1166,1878056573977665577),(1176,1117012568181407864),(1177,32644834507252272698957829),(1180,9150409303414520447096),(1181,1396163717603188767),(1182,1116972980930379896),(1183,116556286443604),(1213,1098981675117879348),(1218,972894630654976052),(1220,12953575596),(1221,3416421),(1223,3383607),(1226,2287643980713756401684),(1232,1130522268021588116),(1235,972894630990356532),(1237,292763114783580182),(1239,76472380199229268748304439),(1240,106115624206369),(1243,1098976177224319028),(1246,139100905914420),(1247,614092010897345122198344368180),(1248,100616857894964),(1249,1116981226327506974),(1252,124807187562548),(1253,124805576818740),(1255,139104932921560),(1259,119307279958088),(1260,16980041780),(1261,16979845172),(1263,2548021),(1264,103914520420404),(1268,99135643833552435346219033),(1269,3416405),(1275,14496768145),(1277,160950945671151468505186172948),(1278,959364588843016244),(1283,118209782210612),(1284,136902687842461),(1287,120410818682932),(1289,136903627317300),(1290,12819341489),(1294,117110606028852),(1296,968384434159108228),(1300,959351393092788276),(1303,574473094970082794893888102536),(1305,3416373),(1308,909375),(1309,959376132037197876),(1310,12819292332),(1311,954848892909838389),(1312,1035948325248499865),(1317,3383655),(1319,1031424930250530868),(1326,9335183005420361007156),(1327,9298230997419579539653),(1329,100616455241780),(1330,1139516270854783028),(1334,2109551357672841624852033526038545),(1337,16711852233),(1339,900803498021822473),(1340,3911092592480805240836),(1344,16712007893),(1346,783720903834050612),(1350,89464348029142593159110694),(1352,1139544861311721650),(1360,130857454665901),(1361,2007278),(1362,2040039),(1368,12282380460),(1374,99135643779503741924089881),(1375,74961850249135622187843636),(1378,139102516600884),(1387,10330505479785952755729),(1392,13208364209366676987945),(1398,136904567349461),(1399,1044961021926613044),(1401,16711360564),(1403,869299194304913553),(1404,1261089811427696662),(1417,1126034062429315219),(1419,1121524414547656776),(1421,106115154108468),(1423,26296424243129542303227924),(1425,113260906135695),(1427,89464347903039054343880729),(1431,2040037),(1436,262466865186095392525568417819),(1437,227806659411078104409348145160),(1439,2040021),(1443,9150553435095270719608),(1445,16778797239),(1446,900799093062967305),(1453,106114684666013),(1454,109413689344135),(1456,1044953874296242312),(1457,2040009),(1463,134155586723892),(1464,13758619805),(1466,118210990448799),(1467,106114617499808),(1468,14497210528),(1470,10809931654726976323588),(1471,1860124092037652550),(1472,1071983720075149383),(1476,1121506268646277172),(1478,995397782834741403),(1482,14430150806),(1486,693321382779867144933582512148),(1489,126458200227942),(1490,14698127505),(1492,1823973793681547270),(1496,2048231),(1499,9003042556542897758381),(1503,117657945415704),(1536,1556652),(1537,9298194926832661831741),(1540,11678351519),(1546,13208332683068834390054),(1547,11437373174605322436639),(1556,14765719759),(1564,1126034062698119346),(1566,102762421323924269040902169),(1568,27808430103891370167140360),(1571,262474420308376188456381071364),(1573,574473095154568256077478568134),(1581,227053312335894),(1584,26296350433634148407255060),(1591,106115489988767),(1595,9150553421901131186296),(1605,14765695177),(1606,15385147564608570695757),(1607,14429659281),(1610,19647332235249081506856982),(1624,1892542),(1643,2072783),(1649,1581228),(1653,31133566412661804285370376),(1654,257515709381282286892631638024),(1658,89464311009554755215458329),(1662,614066016482921225308273319956),(1666,73752887684684622135984260),(1673,13758627997),(1674,7969961813828573528210),(1680,1409183),(1682,2109531549725444853037173026586632),(1683,19647073881740212246355976),(1695,127008090284233),(1701,136905573990601),(1702,972895730502393991),(1709,1396151622303997977),(1713,1612345848116158543),(1717,881501563393400291938766487556),(1728,10330568530181138620424),(1731,14429708441),(1733,16711983320),(1734,16711983257),(1747,1099008066954502308),(1752,104465886789671),(1756,16712106185),(1761,118761685704851),(1769,14430052512),(1773,2213847997219260776468),(1775,27808430103891370167156756),(1780,118211795796121),(1781,954848886466486293),(1783,8377249254085287559378848803184665),(1786,14765711561),(1787,14765260945),(1792,1695934),(1796,762601289559132618884565319686),(1805,8560329700476840386693),(1817,118761215746193),(1818,14497276039),(1821,11363757346092111798297),(1823,136905574121687),(1826,136903493148829),(1836,118761551667360),(1844,14765744282),(1848,2695489),(1854,1396163717401862169),(1856,14295867593),(1857,9150634525732254580777),(1868,30527775260712291088408584),(1879,824256599485046934),(1882,89464237222577361335427080),(1890,1581215),(1898,93695551328666361425813529),(1914,954875284611965077),(1916,136353804124245),(1924,1400679964231917606),(1932,16778715295),(1938,250091696365773224897927086088),(1939,139103859024055),(1941,262462935513112367475948830724),(1945,10330568511489306730504),(1949,14765252753),(1951,15503646879),(1957,10330361345906179227665),(1960,93091014645392451370721300),(1962,14765236369),(1969,136353804877944),(1975,13490192537),(1978,13490167961),(1987,14905446628856175190060),(2004,125907571703983),(2007,1499308),(2010,1433759),(2017,138552828133500),(2023,10330568523584068886553),(2031,16778911943),(2032,1126026365042745478),(2047,14765645984),(2050,12953510045),(2052,9150409306713055330424),(2053,9150287705672744869909),(2060,1117014217448464504),(2064,1062963875161702575),(2065,9150337241971252297848),(2067,1035942826683719814),(2081,125907840344228),(2085,125908309442644),(2093,9150233644879191466009),(2096,10330568530181138620436),(2097,3136239256746529644569),(2099,247720521641435143),(2100,62871780364728738858016904),(2104,6896281736338326593711902633959430),(2123,9150490368207477612664),(2124,1117014217918627960),(2125,1040457422366949576),(2131,9150611947249232846885),(2137,118209782268051),(2147,15503909065),(2157,968374537145335967),(2160,1117011465112322064),(2161,74961370498663569405911081),(2182,139103052660764),(2189,1031444175731146949),(2198,9150485859658302169097),(2199,12953510038),(2202,864796144030818462),(2211,9187473954736662880340),(2215,3800358072195683131399),(2219,127008090284239),(2228,120960775823505),(2231,127557309030589),(2240,16711983319),(2242,118211795673247),(2244,99135754595077822269685767),(2256,255046176052570540550318596104),(2260,130855776862350),(2261,1892571),(2270,8117504253867792375965),(2272,8486470661089399333011),(2275,117661972824128),(2280,120411020042393),(2281,116561655029832),(2284,120960775856273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756146 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2470080e50e31 0x3ebc1828275058a 0x252c0118939050a 0x176a011c0330096) (w 0xd7416b8b8d097a 0xd7c08081b3048e 0xc048812702d6 0x12c2c180590046)) (q (w 0x4c4b2837b0066 0x8e27780fa8007 0xd7426283051015 0x74402580130012) (w 0xc2c6853706fe 0x380424d40098066 0xec0ae82a70712 0xdfc004893902ea))) (q (q (w 0x14dc04d81d116c2 0x4c02580030b1a 0x438c41e40038066 0x160c001801312ca) (w 0x27c49680eb117a 0xcc2c180970066 0x4c4b2837b1232 0x1e5c02680d88013)) (q (w 0x7bc1f182f1016e 0x160c1bd402983ea 0xee019801312ca 0xf675a891d0ee5) (w 0x39a42a981df0bb9 0x3ebc29882d71262 0xf44b786d90bb6 0xecc004803301d6)))) (q (q (q (w 0xcc44a5807b1142 0x30a4051892d0006 0x259401d837b007b 0x16f47b1403b8026) (w 0x90c59c87468097 0x12ac15f85210522 0x20d43e487750e0e 0x1ebc3d882650882)) (q (w 0x29b43618e83176e 0x2a8416f81ff084e 0x3ebc1f687151546 0x14142948e010d2a) (w 0x25e40759099117a 0x11d41d980090066 0x252c03d863312ca 0x24b411780030662))) (q (q (w 0x25fc2cf88a10146 0x4c4ba803b0096 0xee009896506f6 0x27da025c0711ec5) (w 0x21841bd80598b06 0xcc4b2803b00df 0x160c01e403b8026 0x429c536403d8066)) (q (w 0xfb409f86270c7a 0xc2948e011762 0x22f411183b31296 0x24b4004803b1e7e) (w 0xf2038c8a10146 0x25bc0fc89592132 0x252c001807101e6 0x24025897f1142))))) (q (q (q (q (w 0x2594037803b0026 0x109a01dc0330026 0x18cc1f684af1ce2 0x1bdc4ba871908ea) (w 0x344c28e89312356 0xcc41148fff0bbe 0x252c001896500f6 0x4c22e897f076a)) (q (w 0x2ec45e9005125a 0xcc01d82470012 0xd0459187aa807b 0x6bc02680e7069a) (w 0x24c405c80290246 0x218429d8ba522d2 0x11748028fff007a 0x2ec0098033048e))) (q (q (w 0xdea004c0090076 0x2400989650b7e 0x2d44bf40098076 0x24b412980ca8053) (w 0x4c4b28919107a 0x126a01dc0090066 0x45c51f84c901e6 0x14dc2c6802d0c9a)) (q (w 0x1ddc6d88a8c807b 0x27ec3c8862707da 0x93c1328f5116c2 0x40c0d1803d12de) (w 0x94c49683b30006 0x176c009804b1142 0xcc004858d0a6e 0x2594016837a807b)))) (q (q (q (w 0xe9a026c0090026 0x109c4d087af0882 0x136c1f687150c4e 0x176c84c8e010d2a) (w 0x182a037c96f0a6e 0x25d4345847b0c5a 0x1cf4089871b0152 0x1e4c1f683f51496)) (q (w 0x4747a889fb0f16 0x25bc132806f12b2 0x25944bc803d009a 0xec02583b30442) (w 0xc129892d0662 0x4c4508585117a 0x163429b85db0b3e 0x40201ec0330012))) (q (q (w 0x425c0d281ab06be 0x176c16b8b8d007a 0xec29b858d1f5e 0xc129892d0662) (w 0xcc0048585117a 0xcc0048f6f1142 0xcc004858d21c2 0xe01980091eea)) (q (w 0x2643b80751241 0x97a00ec01d10f1 0x76c4b340338b16 0xf637580028077) (w 0x262420582db16b5 0x11602288768097 0x1362c5865112a1 0x69a025c04b021d)))))) (q (q (q (q (q (w 0x160401e406f8026 0x4c001894f0d9e 0x167c336878e807b 0xc1429d8f3b0d76) (w 0x104c7da8c0910b6 0x418c3c988b50eb2 0x1bc1da83d51c76 0xc009803d0076)) (q (w 0xd7400386ba80e3 0x216c0a3853b06a2 0x1d5403080790336 0x257426f83d10482) (w 0x24440a18b2f0d7a 0x464552895f00e2 0xec01e806f07aa 0xc17680030026))) (q (q (w 0x2cbc13440078026 0xc01e8549000e 0xc00982ed0026 0x1ca459f80c2800f) (w 0xfb44d8403b8006 0x248201ecb1f18c2 0x1be12c891f14e6 0xf2038cb2f052d)) (q (w 0x12c6f58897077a 0xcc2c08071121e 0x1c00981950656 0x2a0449040338006) (w 0xc1ea803b0066 0xcca019c0070a7a 0x2b5c7048c150532 0x1d4c3c58805084e)))) (q (q (q (w 0x39f462d879b0f5a 0xee8a781591f0e 0x2a0422189ab2219 0xc1ea80130092) (w 0x127400381590066 0xc1ea8a80807b 0x1e2c249842680eb 0x300204bcc5b0f5a)) (q (w 0xec16f809707da 0x41c27d87330f0e 0x5648a78ddb022a 0x1201dc955076a) (w 0xd445d286b90d2a 0x22cc42c8b710a76 0x225c01d82270462 0x1ca403a89531356))) (q (q (w 0x2a9401983d5007a 0xee00381590006 0x4c01ec1b10e51 0x17c7f040978006) (w 0x18419284c90592 0xd946c0842704ba 0x263c51987590f5a 0x356c1f987990f3a)) (q (w 0x1b9c50486bd1166 0xf540098ddb1bd6 0xed40038159154a 0x14dc001858b0066) (w 0xec04b80751282 0x178c8a3889680bf 0x14dc02f821d045a 0xec03a89410b16))))) (q (q (q (q (w 0x243a019c0030066 0xa5a019c03300ea 0x1ba419b86cf0b16 0xf5400980330dde) (w 0xce003853d0006 0x23201dc5810035 0xc5528b2f167e 0x2cfc050405f8066)) (q (w 0xc02f8665165e 0x251a02fc033000e 0xc02f8aa516c6 0x236597879480eb) (w 0x2341ee8db91219 0xc02f80070d9e 0x474a03ac0750066 0xc02f807516c6))) (q (q (w 0x29cc4a3405f800e 0x53406f819e80eb 0x2cfc001409784ca 0x127459f8070813f) (w 0x1c6001805f0026 0x1a037c00300de 0x1142037c06f0a7a 0x1c2050ce010d2a)) (q (w 0x254a038c0070a7a 0x3a6203acaa500ea 0x391411f8895169a 0x1c403780330076) (w 0x3d42051c00314e6 0x2a60888fcf0f1a 0x1d547a591d910ad 0x2a444a85bf123a)))) (q (q (q (w 0xed405188b103c6 0x16045408f270e52 0x1c0c9808d14e6 0x17c038806f0066) (w 0x262c0c0408d8006 0x17442e783271466 0x360404b82c10eaa 0x89c0a9862d04ca)) (q (w 0x216412585e0812f 0x89c1cd809700ee 0x3c641da88b302a6 0x273c13286bd1f86) (w 0x162c29b804d0dce 0x1d40468b171282 0x17c01980070026 0x14f4038806f0006))) (q (q (w 0x277c49d4007800e 0x10846c589508067 0x2a944a980450012 0xf5c2c78013003a) (w 0x17e001800710ee 0x161443980331165 0xed402f8941009a 0x1141eb89af0e52)) (q (w 0x27c4a9800910ee 0x1c00e8003154a 0x1c00e853d0026 0x14f400e40038026) (w 0x2614f838a800f 0xa009c40d0e35 0xa244b340038002 0x2e298800a8067))))))) (q (q (q (q (q (q (w 0x116002880709e1 0x14a442a80a100a9 0x1ae2026d09b0c7a 0x16bc02040558656) (w 0x7440168c8b09b6 0x3a0470080048083 0x2ec202fc8a70832 0x26c0d4406f827e)) (q (w 0x14a40374071868e 0x8ec00d407581e6 0x1b48c4401b8b06 0x3964076800480db) (w 0xc509408d96f2 0x27e0018144812f 0xb74050c0030395 0x23b427281632236))) (q (q (w 0xc36d85e5074a 0x4576897e8147 0x2ae09e81828153 0x25fc22d809f0151) (w 0x220a054cb2f0002 0x17fc1f340af8002 0xd640018345015a 0x4dc4e5837106ee)) (q (w 0x9ec05486fd0db6 0x2d6000892c815b 0x2b205bc58300cd 0x158a056c00305a6) (w 0x15bc21f80b982ee 0x25d2061c003003a 0x18cc69240cb809a 0xedc03d8331052a)))) (q (q (q (w 0x2284430821d12ea 0x2dc4fb8b79009a 0x160c50780311262 0x252c09b80a907e6) (w 0x1564169892d010e 0x3ac45e40318006 0x2b400080c30062 0xd6c1f04031815e)) (q (w 0x2a600180aa810f 0x24f4813916f03a9 0x28c0698e350c26 0xb413d834507d2) (w 0x44b2856b0152 0xc04340a38006 0xa4c81182c6810f 0x21c1a2832b15de))) (q (q (w 0x24b400186db04f6 0x2b61f680d28157 0xe7410e8af903e1 0x42646fb8e6906b2) (w 0x1a5c34a80dd05ba 0xd4429d85010d72 0x316c3a98ad710c2 0xb405181591296)) (q (w 0x9ec1f480ad0062 0x28e0018001068a 0x2aa056c07512e9 0x21a051c0010146) (w 0x1e6c3bb8cf504ba 0xa5470083ed070a 0x23440a38c770312 0x1b6c3048b951c6a))))) (q (q (q (q (w 0x28c018819306fa 0x15ac054802d1296 0x2ae001800112ca 0x154c71a8a3b0ac1) (w 0x2ac4ba91572132 0x436d89650ad6 0x156402640ab8006 0xc4055866512ea)) (q (w 0x4016894b0146 0x13600181728063 0xb1c0ae8a150e45 0x82051c345054a) (w 0x2e54054817f030e 0x4dc55f40a98ad6 0xc00080311232 0x24f2055c0011106))) (q (q (w 0x6b404382d10146 0x24641ab86db04f6 0x30e00180010062 0xc448c80a912c9) (w 0x1f2c05f40a98002 0x17243a9875716fe 0x22f205fc4750c66 0xa0433d80bf0386)) (q (w 0x2a405580c31f5e 0xab44ba802d1296 0xc00080311232 0x3ccc0af8752817f) (w 0xb444839009117a 0x24b40e380471142 0x1f431980a9017e 0xd5c016894b0186)))) (q (q (q (w 0xc448c82ad12ea 0xb600180ab0002 0xc016864b0c91 0x84048847e805b) (w 0x21e416989228063 0x1b1c0e440478006 0x25fa054c0030bfe 0x1c52055c003028a)) (q (w 0xc32440bf8d2a 0x20c04780208187 0xb46c68876811f 0x37e000895881b7) (w 0xf6206dc02d01b6 0xc1b940e18006 0x39e001837681cb 0xf32075c00311b9))) (q (q (w 0xc1bc40ed8006 0x3ce001837081df 0x49207cc0030275 0xc09540fb8006) (w 0x41e00181328203 0x1b42085c0030279 0xc36b410f8006 0x44e00186dc8223)) (q (w 0xd5a08ac0030db5 0xc1ac41178006 0x46e00182808233 0x23aa08ec00311d1) (w 0xc47f41218006 0x49600186b48247 0x26da093c0031309 0xc4de412b8006)))))) (q (q (q (q (q (w 0x4ee00189be8267 0x71209ec0031391 0xc204413f8006 0x51600189da8283) (w 0x242a0a4c0030f51 0xc3d2414d8006 0x55e00189a682ab 0x27f20aec00313c1)) (q (w 0xc130415f8006 0x596001897a82c7 0x28a20b5c003140d 0xc52741718006) (w 0x5d60018a5c82e7 0x29920bbc00314c5 0xc54241818006 0x61600189d88307))) (q (q (w 0x20fa0c3c0031589 0xc57941898006 0x63e0018a1c8317 0x35aa0c8c0031635) (w 0xc15641958006 0x6760018b888333 0xe520d0c0030585 0xc1d241a38006)) (q (w 0x6a60018a0e834b 0x96a094c0030251 0xc15b41ab8006 0x4be001812e835f) (w 0xf3a09bc003026d 0xc09c41c38006 0x33e00180ce8273 0x2dba0e2c003078d)))) (q (q (q (w 0xc1e941c78006 0x74e001827a8397 0x9e20eac00305a5 0xc02e41d78006) (w 0x76e00189c080bb 0xd220efc00304e5 0xc15e41e38006 0x37600180dc83d3)) (q (w 0x128a0d6c0030359 0xc22741ef8006 0x24e001809283e3 0xe208fc003023d) (w 0xc07140398006 0x4c6001813081c7 0xfa03fc00300fd 0xc119403f8006))) (q (q (w 0x7d6001827e83e7 0x5f20adc00302b5 0xc0e4417d8006 0x79600181e48393) (w 0x2ba001c0030269 0x27c0d04135a302 0xe641cf8718813f 0xa4c1ba811901ca)) (q (w 0x4540f18031010a 0xc61a281d30c12 0xd1408a8e3f015d 0x36c0188bbf0062) (w 0x1ec1db8d248063 0x22841f68331045e 0x323c066806510c2 0x4496894b0c66))))) (q (q (q (q (w 0xb404b85770086 0x75414a86fd0c12 0x21614a872e8087 0x10c003c001000d) (w 0xc606d809f0062 0x36c0188bbf026a 0x25d431e80748063 0x10e0008d8d0062)) (q (w 0x10c43e8aa5015d 0x5740f040318062 0x10e1a2802d1a42 0xdd416e830701b9) (w 0x74c08a80a9038a 0x40c4ca4075868a 0x22f4040807507e6 0x46040c981e70086))) (q (q (w 0x82c1f68cfc8087 0x410c6e9846301a6 0xbc0624075a302 0x3ed4182802309de) (w 0x74c0168d2100fe 0x2c403a81cf068a 0x44ac80432016 0xc40c9802d0c12)) (q (w 0x1b52011c1d32302 0x369c16e86790142 0x17940d288ed09ca 0xbe0e9811512ea) (w 0x8e8c080230002 0x2aa021c1390041 0x1fe8c080758002 0x348408d867b059d)))) (q (q (q (w 0x1a479540978c9a 0x109c00b81bf037a 0x1eb40ee81d9032e 0x1e744c7875f0eb2) (w 0x5441f98ed50f32 0x167c1db8097117a 0x25d4450900b0162 0x64c86381e71bea)) (q (w 0x46044bc802d12b2 0x11a409e8604802f 0x2dc408d867b01d6 0xb408a8d2102ba) (w 0x22f40408d2680d3 0x794042409f8326 0x2163a984490426 0x2e7404281a512e9))) (q (q (w 0x228480580b10c2e 0x27c690806905be 0xfe400b894b00fa 0x1fc000895912f2) (w 0xb42f491810046 0x3d8a00bc0310326 0x8e0168fc30362 0x60a034c74f129d)) (q (w 0x3ea416e407f9f6a 0x21629b850106ea 0x27e0168b631ec5 0x28601683371ec5) (w 0x25944a586650195 0x106c46d88b48157 0x72c77a80a8818b 0x2a60168b7100fe)))))))) (q (q (q (q (q (q (q (w 0x22640e584410c2d 0x253c7da80a91812 0xfcc06240a9805a 0x1f414a80a9116a) (w 0x192c552894312be 0xb429e80688153 0x2ac55280a91746 0x401180a1013e)) (q (w 0x5e018802d002e 0x154045831d058d 0x17642b040238656 0x1445bb8537204e) (w 0xb1c149808b0046 0x24b4017832b0c12 0x5c0e983450002 0x33c79d402fa302))) (q (q (w 0x3b52028c53b15ee 0x1c541f6868b1e12 0x22f443586330e32 0x7ac63780351296) (w 0x19ec076842f12ea 0x338c08d81a50696 0xbc000892d07f2 0x5c018802d2302)) (q (w 0x2594332894a805f 0x15601691c6806b 0x284332825906f5 0x69c018800100aa) (w 0x156016802f002e 0x127432682590159 0x28459780aa8117 0x402a91c70116)))) (q (q (q (w 0xc40168017005e 0xbe2ba83c4802f 0x5c0008b2f1231 0x21d40ce894a802f) (w 0x1561c389588063 0x6ca045c4b912c9 0x4bc123809301fe 0x28c0d540938aee)) (q (w 0x6b40e9802d10ee 0x8204fc01703de 0x74c08a817303c6 0x5c01f80af002e) (w 0x1e04f8007005e 0xd1400080c312b1 0x14ec015402f805a 0xb5c28080e3010a))) (q (q (w 0x7bc01f83451f5e 0x3be40038193002e 0x1e19b802f0002 0xae01680012095) (w 0x14dc6e984a104ad 0x3ebc3b781e70c9a 0x16ac00f402f802e 0x1adc80588a10d16)) (q (w 0xcc4430853b03da 0x156415c805d064a 0x3ebc33d807506fa 0x18cc3b788830056) (w 0x66400089751296 0x402a00fc007002e 0x5c08b81030392 0xeac00c81b6810b))))) (q (q (q (q (w 0x1ed459384270e06 0x1d5c3ac89eb0eee 0x7c5ce86330eaa 0x156415c805d1296) (w 0x6644ba807506fa 0x21416f8883000e 0x400b876f1f5e 0x25c01740198056)) (q (w 0xa345a38392805f 0x34c38c8b2702f2 0x18cc3ab83ed0eee 0x252c00f8b9d0032) (w 0x3ebc4418085005e 0x107c00381170ede 0x6644ba802b00ba 0x1e5978001002e))) (q (q (w 0x37c00cc53d06c1 0x1e5978007005a 0x7e49081d510ed 0xae05a81d5015d) (w 0x1c05a8155002d 0x42c0104007965e 0x75c07340178202 0x28ba016c1130216)) (q (w 0x6d407d81071442 0x1c2bd81d10136 0x42c0eb80f2805f 0x75c01040758042) (w 0x1d60c78074810b 0x82021c1290085 0xcca04bc1f5013a 0xd8c1c2409d85ce)))) (q (q (q (w 0x158c2b0814708e2 0x1214010409f852a 0x28e20780048143 0x212054c00112dd) (w 0xbc244810d02da 0x14dc1bf81d10136 0x5a2017c5770ada 0x2160d981b90122)) (q (w 0x3452017c071005d 0x30e2038c007029a 0x5fc8598175054e 0xfc01c81650042) (w 0xe60038111022e 0x15cc3228e1b0dd9 0x323483840918a6e 0x141c833809b93d6))) (q (q (w 0x1f2c2ef84ad0b3e 0x33b43aa87570a3a 0x2ae223807d033e 0x256480585ab1e49) (w 0x2cea056c8a10326 0x256480585ab088e 0x21205ac8a10326 0x21611d8583026e)) (q (w 0x70c32085bf0291 0x4082061c007049a 0x1c092842d100e 0x68c051837e818b) (w 0x15fc0e885370352 0x75444140a3800e 0x7cc03a40cb925a 0x2a600380a880eb)))))) (q (q (q (q (q (w 0x33600381f11a09 0x7a400281811521 0x179c20f811119ae 0x514003897f0c12) (w 0x12067c00112fe 0xc6f481411fbe 0xbc520816f026e 0x220c4b280930aee)) (q (w 0x1bf4304841f0002 0x15b44b24003819e 0x40f38964805f 0xc840b380e88127) (w 0xdc1a88a5f0d76 0x14dc0e882570132 0xad407e4037800e 0x34847da8a21060a))) (q (q (w 0x374c244803711f6 0x74429b81bb1896 0xbc04980070ae6 0x33c37e8609083e) (w 0x44b280030326 0x136c02281ae805f 0x184c28a84cf06ea 0x1c2b58e35002e)) (q (w 0x15ac0e388d10fa6 0x1bf430485e70226 0x44b2802f019e 0x35404d4037800e) (w 0x1d5414d851f1316 0x1e456b8d2719da 0x89c0a884470c56 0x44d434486b6808b)))) (q (q (q (w 0x344c80c80d30d2a 0x92c29d83511eaa 0x107c0fb804510c2 0x24644bc86fd0152) (w 0xbc4a58003019e 0x1c000803701be 0x1404b80be808b 0x4fc07a8b7100fe)) (q (w 0x2594022807f917a 0x52c3b340458002 0x16ac0398ddf032a 0x2c4056900b01a2) (w 0x37c22380451142 0xbc4a5862b006e 0x64c00089791232 0xe05480cf0006))) (q (q (w 0x201c17f84bf09f1 0x42642ed402f800e 0x28a01bc00b0d2a 0x444180cf0dfa) (w 0x1ce29e80de808b 0x1ca022c003008a 0x44418003016e 0x2c01b84148127)) (q (w 0xfcc1118c5b0f5a 0x33445e802f02c2 0x4dc2c181a9010a 0x220c48c86fd0226) (w 0x11404988a1076e 0x1cc06780030002 0x1bf4020402f8006 0xde0018073019e))))) (q (q (q (q (w 0x2ea421387890139 0x21840e688a1076e 0x1d4c3fa8ad70336 0x89c1f98c5b0f5a) (w 0x14f406f847d019e 0x11d4145829902b2 0x252c3158003005e 0x448c80a9006e)) (q (w 0x8c403c85088083 0x64c05280b0808b 0x4264030906880e7 0xd4479d8509047e) (w 0x11443080730a76 0x14f406f8041117a 0xbc0ac80371296 0x33c00180011232))) (q (q (w 0x50458940038152 0x105c004402f8042 0x5c0174009822e 0x414090402f8226) (w 0xe2c0278a3d03be 0x57c01782a5071e 0x2408b8113005a 0xde0998038805f)) (q (w 0x4001876f1105 0x77c0eb826e8073 0x10c09180f28083 0xc1426891c08087) (w 0x18ac1d1866d0ad2 0x840ed84631296 0x22841db896f168e 0x25fc01f80410086)))) (q (q (q (w 0x37c0048361006e 0x179c0018001005e 0x116003841f0c12 0xc0228095014d) (w 0x53c035873880c3 0x1dec39380c908e6 0x6fc3b387690efa 0x7040ec8195037a)) (q (w 0x1f9c33787630ff6 0x30f41d187eb0fc6 0x1844a5862b088e 0x5dc0ed828d05be) (w 0x22f44b7897900ba 0xe40c9900b02d6 0x10c45085ab076e 0xdc4bf803f0082))) (q (q (w 0xbc06f800906c2 0x18242f380030002 0x1c0228015083e 0x7645be819480e7) (w 0x1f9c03587630ff6 0x111c61e80b50fd6 0x51c030894b0c56 0x16ac022801500e6)) (q (w 0x10c450900b076e 0x25fc01c81930082 0x5ac01f88bd006e 0x37c004805d06c2) (w 0x18242f38003005e 0x1c000896f083e 0xc01780df0a7a 0x1c20f86090bce))))))) (q (q (q (q (q (q (w 0x46ac005806e8007 0x40018975068e 0x8402781048007 0x45c089808701ca) (w 0x5608781428013 0x3c449640038006 0x14244b240378006 0xdc4a5912d02fa)) (q (w 0x8744e1897502a2 0x58c0268029001e 0x25bc065892d1232 0x1c06f80030002) (w 0x28f40ef8008806f 0xb4153838b071e 0x64403a4009822e 0xdc00485e7005e))) (q (q (w 0x2622004c00701be 0x47c011843103be 0x3c19581d10a6e 0x3e0018001125a) (w 0x3c4a5912d0169 0x25bc0b189c302a2 0x218411580291232 0x12c45080cb009a)) (q (w 0x15240008003125a 0x4b2004c0070012 0x24b4004815b03e6 0xe00a80030002) (w 0x37c43b85911281 0x1adc012851a8013 0x44d40938689096a 0x1614700869509b6)))) (q (q (q (w 0x1429b81d500b2 0x1c00181a90346 0x4c2007c1371126 0x224c26d800f0c8a) (w 0x401881a3000a 0x4dc4eb81a900ce 0x2ba007c0070006 0x3c43a857f1a96)) (q (w 0x24b2004c0090226 0x56539800f82aa 0x282011c56d06c1 0x8248d4817102ae) (w 0x380434a820b041a 0x29cc2bf8c8b2132 0x2fc84c4025818e 0xb653981411916))) (q (q (w 0x20c3a9848b1bdd 0xb4081801720c2 0x9445e825707e6 0x16c01180011232) (w 0x240c98a73018e 0x8e001841f0afe 0x10ac35b82fb01e5 0x380434a80c51312)) (q (w 0x29cc1858c8b2132 0x7f2012c0c70a6e 0x94081802d8e8a 0x9544ba8861052a) (w 0x24b40ac86fd0422 0x448c89c30052 0x8c0d38a73018e 0x8e001856d0012))))) (q (q (q (q (w 0x1adc17d82ff01dd 0x3ebc84c834d0d2a 0x2cfc08b81131916 0x93c64540258a6e) (w 0x2d740bd402f800e 0x9400b8083005e 0x16c02f82570002 0x45c0048193018e)) (q (w 0x52004c41f0046 0x2601180090002 0x2459f80011295 0x37c5b189408013) (w 0x62474140098012 0x16bc00280f709b6 0x15bc06081bb0b76 0xc0898001003a))) (q (q (w 0x62c43b4015800e 0xedc64a402381be 0xcc40b083f31142 0x218445e821d048e) (w 0x2c046891912fe 0x62c02c801b1126 0xc09b81a90b06 0x211453b91a08037)) (q (w 0x305c433803b047e 0x1c2423a88090f3e 0x220c552887d052a 0x400d887b10de) (w 0x2424e8023002a 0x3eba00ac0070006 0x44c08b81370256 0x540118b3f015e)))) (q (q (q (w 0x1c6c1f68c5a802b 0x2cfc015401b8d1e 0x34a00ac015003e 0x4403885bb0416) (w 0x7e5ca856b0376 0xa5403e82271a4d 0x28e421340238006 0x1ddc52587b315c2)) (q (w 0x216c1988b270ee2 0xec467821d047e 0xa5401188b51c8a 0x22c4ae80330c56) (w 0x7c20f89651222 0x1c001849d0326 0x6e00d87528047 0x25d40408025833e))) (q (q (w 0x19940ac807d0326 0x263c49d402b8006 0x2a9445c8d810ea6 0xc332807d0056) (w 0x25d405880248057 0x8e2012c1590326 0xfb438d80d30d4a 0x1d6419887b5084e)) (q (w 0x87411f819f10ba 0x1604373803b1806 0xac0528025154a 0x1f40ac86650092) (w 0x9600380030226 0x8c0128b3f1231 0x64c24e8001003e 0x1941f6809e8047)))))) (q (q (q (q (q (w 0x1a4552862b0aea 0x449f8951121e 0x2424e802301be 0x8e0038003002a) (w 0x42641a680f703fd 0x46140dd801104ae 0x2cfc0448faf0ad6 0x3415940118006)) (q (w 0x10644538eaf01ae 0x3cec16a82d70176 0x54c84c8faf117a 0x3a0c28484db028e) (w 0x45c03e849d12ea 0x2cfc4b78187061e 0x2182006c0070006 0x3847aa80ef031a))) (q (q (w 0x18e408980f90b7e 0x96003800312de 0xbfc157801701dd 0x18c35b800505f6) (w 0x22841db8427064a 0x45c5d886c3004a 0xc3c59f811300ba 0x46ac005868f030e)) (q (w 0x1ed465883ed147a 0x36043ab87590eee 0x25940068f3f117a 0x127459f80010022) (w 0x2400a807d0326 0xc011805d083e 0x37c1c38296801b 0x1274011800d0023)))) (q (q (q (w 0x25d2006c0070012 0x127459f8919006a 0x6c79940178006 0x56406188bd1142) (w 0x1a3c48c892d0026 0x69c0008017154a 0x1f40c9849d003e 0x15403440138006)) (q (w 0x4c000893f121e 0x3400a8009093a 0x400740138006 0x340098011167e) (w 0x260038009093a 0x23c05e400d8a92 0x436c12b80d90166 0xb9416a8dd30566))) (q (q (w 0x61404881e71f5e 0x843b781170a6e 0xc2b98d4d1b86 0x474400585e0801f) (w 0x302008c577048e 0x4e000897f023a 0x7d423685c32379 0x3406987190a62)) (q (w 0xfcc04f4015800e 0x18b42c288bd002f 0x15cc69f897512de 0x6e00380030002) (w 0x5e001862d002d 0xcc467584710671 0x22f4719886100ee 0x25d400d8883002e))))) (q (q (q (q (w 0x14dc0078d3f1232 0x42b9896f125a 0x3ba007c0070006 0x1be4083913507ce) (w 0x2e438d8aa30d8a 0xa544ba868f1762 0x1ec412e8775057e 0x7dc1f9842714da)) (q (w 0x246437e896f0c72 0x3c4a5807b0aee 0x323c430822f0662 0x24b400888a1076e) (w 0x1c00180130002 0x446c388bc8023 0x1b0c5c040118002 0x1f2c3478bb1157a))) (q (q (w 0xa3414a875712ea 0x111c1138d2711aa 0xc03e800112de 0x228403f80070012) (w 0x44441807d0c2e 0x252c223892d1232 0x4c000896f001e 0x4600380030012)) (q (w 0x4243b98c47164d 0x1c0462087f71266 0x18e422387030756 0x5e004800300fa) (w 0x27a40368d6314f1 0x99c5258c8d0f92 0x29b43d687af0f62 0x21841988017084e)))) (q (q (q (w 0x111c4bc897503da 0x1f405682df0c72 0x24009800112de 0x5e003800d0006) (w 0x123480c91bd0009 0x7d42368b470ad2 0x5c8d58bb10016 0x1f4056801507da)) (q (w 0x1743b78faf1106 0x25bc49680130022 0x34000800f1296 0x22002c003000e) (w 0x14f4004400b8032 0x16002800a801f 0x36e4013400b870e 0x43c370801d12ba))) (q (q (w 0x2400180050016 0x16004853d000e 0x754002400b883e 0x54401688608023) (w 0x374c80588bd04aa 0x2bc4b281e716ea 0x127412c8001052a 0x4400480050006)) (q (w 0x25d2009c0090a7a 0x96400980010422 0x11a009c005093a 0x2c0578387001e) (w 0x7b482d400f8022 0xd2c0a880570156 0x3c18b8ce3117a 0x252c31c89790052))))))))) (q (q (q (w 0x93405480130002 0x2c00280090006 0x22f420680508023 0x2b4115821f10c2) (w 0x1f401480111142 0x4c000894b001e 0xc00680050152 0x3600480190016)) (q (w 0x341c3853d034d 0x4ea004c00b0012 0x2d2c55886bd01da 0x24640c8912f022e) (w 0x600480050002 0xe1c000400d954a 0x4401e80008023 0x244c02985088027))) (q (w 0x58c10e8155122a 0x9640d3807d1d8a 0x24008800f0026 0x4002800d000e) (w 0xb0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h64 h81 h92 h111 h112 h120 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u105 := (R u41 Z2064 41)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2756146 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,Z745,(R u127 Z1583 127),Z2590⟩,⟨⟨Z173,Z3935,Z173,Z173⟩,Z927,Z1796,(R u120 Z2795 120)⟩,⟨⟨(R Z455 u105 105),Z4043,(R Z455 u105 105),(R Z455 u105 105)⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u64 Z3173 64)⟩,⟨Z555,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u112 Z2261 112),Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,Z779,(R u64 Z1610 64),(R Z2644 u123 123)⟩,⟨⟨Z190,Z3958,Z190,Z190⟩,Z968,Z1822,(R u120 Z2888 120)⟩,⟨⟨Z481,Z4068,Z481,Z481⟩,(R u85 Z1171 85),Z2024,(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1487 85),Z2335,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3888,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u112 Z813 112),Z1712,Z2677⟩,⟨⟨(R Z295 u69 69),Z3981,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1015 u28 28),Z1865,(R u121 Z2934 121)⟩,⟨⟨Z507,Z4103,Z507,Z507⟩,(R u120 Z1218 120),(R u57 (R u41 Z2074 41) 57),Z3339⟩,⟨Z622,Z1527,(R u112 Z2369 112),Z3641⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,Z896,Z1755,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z378,Z4021,Z378,Z378⟩,(R u21 Z1077 21),Z1905,Z3052⟩,⟨⟨Z531,Z4127,Z531,Z531⟩,Z1288,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3456⟩,⟨Z700,Z1547,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z753,Z1587,Z2594⟩,⟨⟨Z177,Z3941,Z177,Z177⟩,(R Z932 u81 81),Z1800,Z2804⟩,⟨⟨Z463,Z4050,Z463,Z463⟩,(R u21 Z1133 21),(R u37 Z1960 37),Z3193⟩,⟨Z559,Z1384,Z2265,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,Z785,Z1635,Z2649⟩,⟨⟨Z261,Z3964,Z261,Z261⟩,Z972,(R Z1840 u44 44),(R u120 Z2895 120)⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,Z1188,(R u120 (R u112 Z2045 112) 120),Z3318⟩,⟨Z600,Z1500,Z2347,Z3610⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3897,(R u1 Z104 1),(R u1 Z104 1)⟩,Z817,Z1727,Z2683⟩,⟨⟨Z320,Z3990,Z320,Z320⟩,Z1038,Z1869,(R (R u121 (R Z2945 u105 105) 121) u123 123)⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,Z1222,Z2117,Z3375⟩,⟨Z648,Z1533,Z2374,Z3654⟩⟩,⟨⟨⟨Z149,Z3920,Z149,Z149⟩,Z901,Z1760,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,Z4026,Z402,Z402⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z539,Z4141,Z539,Z539⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3491⟩,⟨Z709,Z1551,Z2541,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,Z771,(R u127 Z1592 127),(R Z2619 u59 59)⟩,⟨⟨Z181,Z3946,Z181,Z181⟩,Z943,Z1810,(R u120 Z2838 120)⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R Z3208 u128 128)⟩,⟨Z564,(R (R Z1392 u92 92) u123 123),Z2269,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z794,(R (R Z1654 u92 92) u128 128),Z2656⟩,⟨⟨Z284,Z3969,Z284,Z284⟩,(R Z983 u81 81),(R Z1844 u44 44),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z498,Z4080,Z498,Z498⟩,Z1199,(R u120 (R u112 Z2051 112) 120),Z3323⟩,⟨(R Z612 u92 92),Z1511,(R u112 Z2358 112),Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u112 Z821 112),(R Z1734 u33 33),Z2687⟩,⟨⟨Z335,Z4001,Z335,Z335⟩,(R u21 Z1052 21),(R u101 Z1890 101),(R u121 Z2976 121)⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,(R u120 Z1227 120),(R Z2165 u105 105),Z3427⟩,⟨(R Z668 u69 69),Z1539,Z2400,Z3661⟩⟩,⟨⟨⟨Z155,Z3925,Z155,Z155⟩,Z908,Z1765,Z2771⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z544,Z4146,Z544,Z544⟩,(R Z1335 u92 92),Z2253,Z3508⟩,⟨Z720,Z1558,(R (R Z2563 u49 49) u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z775 u111 111),(R u127 Z1598 127),Z2630⟩,⟨⟨Z186,Z3951,Z186,Z186⟩,Z954,Z1815,(R u120 Z2842 120)⟩,⟨⟨Z475,Z4062,Z475,Z475⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨(R Z587 u44 44),(R u85 Z1475 85),(R u101 Z2310 101),Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,Z809,(R (R Z1658 u92 92) u128 128),Z2663⟩,⟨⟨Z288,Z3974,Z288,Z288⟩,Z999,Z1853,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z502,Z4090,Z502,Z502⟩,Z1214,(R u112 Z2055 112),Z3330⟩,⟨(R Z617 u92 92),Z1517,Z2365,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3907,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R u1 Z836 1) 21),Z1751,(R u120 Z2691 120)⟩,⟨⟨(R Z352 u69 69),Z4013,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u121 Z2980 121)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,(R u121 Z1268 121),Z2170,Z3437⟩,⟨Z694,Z1543,(R u112 Z2479 112),Z3670⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,Z923,Z1775,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z548,Z4156,Z548,Z548⟩,Z1339,Z2257,Z3515⟩,⟨Z725,Z1570,Z2579,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,Z747,Z1584,Z2591⟩,⟨⟨Z174,Z3937,Z174,Z174⟩,Z928,Z1797,Z2797⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,Z1128,Z1957,(R u64 Z3174 64)⟩,⟨Z556,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u112 Z2262 112),Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,Z780,Z1614,(R Z2645 u123 123)⟩,⟨⟨Z191,Z3959,Z191,Z191⟩,Z969,Z1828,(R u120 Z2889 120)⟩,⟨⟨Z486,Z4069,Z486,Z486⟩,Z1180,(R (R Z2035 u48 48) u56 56),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨Z592,(R u85 Z1488 85),Z2336,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3889,(R u1 Z92 1),(R u1 Z92 1)⟩,Z814,Z1723,(R u120 Z2678 120)⟩,⟨⟨(R Z298 u69 69),Z3983,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1016,Z1866,(R u121 Z2939 121)⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,Z1219,(R u57 (R u41 Z2076 41) 57),Z3340⟩,⟨(R Z640 u5 5),Z1529,(R u112 Z2370 112),Z3651⟩⟩,⟨⟨⟨Z146,Z3916,Z146,Z146⟩,Z897,Z1756,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z396,Z4022,Z396,Z396⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,Z1305,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3458⟩,⟨Z702,Z1548,(R (R u112 Z2487 112) u128 128),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,Z756,(R u127 Z1588 127),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z178,Z3943,Z178,Z178⟩,(R Z934 u81 81),Z1801,Z2806⟩,⟨⟨Z465,Z4052,Z465,Z465⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R Z3205 u128 128)⟩,⟨Z560,(R (R Z1389 u92 92) u123 123),(R u112 Z2266 112),Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,Z788,Z1640,Z2650⟩,⟨⟨Z262,Z3965,Z262,Z262⟩,Z979,Z1841,(R u120 Z2897 120)⟩,⟨⟨Z495,Z4074,Z495,Z495⟩,Z1193,(R u112 Z2046 112),Z3319⟩,⟨Z602,Z1504,Z2348,Z3613⟩⟩,⟨⟨⟨Z113,Z3898,Z113,Z113⟩,(R u112 Z818 112),Z1728,(R u120 Z2684 120)⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,(R Z1039 u92 92),Z1870,(R u121 Z2973 121)⟩,⟨⟨Z515,Z4111,Z515,Z515⟩,(R u120 Z1223 120),(R (R Z2143 u44 44) u58 58),Z3380⟩,⟨Z651,Z1536,Z2375,Z3656⟩⟩,⟨⟨⟨Z150,Z3922,Z150,Z150⟩,Z903,Z1761,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z403,Z4027,Z403,Z403⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,(R (R Z1313 u25 25) u58 58),(R u112 Z2250 112),Z3495⟩,⟨Z714,Z1552,Z2553,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3818,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z772 u111 111),(R u127 Z1595 127),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z182,Z3948,Z182,Z182⟩,Z944,Z1811,(R u120 Z2839 120)⟩,⟨⟨Z472,Z4057,Z472,Z472⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R Z3210 u128 128)⟩,⟨Z565,(R Z1393 u123 123),Z2273,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,Z804,(R (R Z1655 u92 92) u128 128),Z2657⟩,⟨⟨Z285,Z3970,Z285,Z285⟩,(R Z985 u81 81),Z1846,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,(R Z1205 u56 56),(R u112 Z2052 112),Z3325⟩,⟨(R Z614 u92 92),Z1512,(R u112 Z2359 112),Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u112 Z822 112),(R Z1737 u33 33),Z2688⟩,⟨⟨Z336,Z4003,Z336,Z336⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u121 Z2977 121)⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,(R u120 Z1228 120),(R Z2166 u105 105),Z3432⟩,⟨(R Z669 u69 69),Z1540,(R u112 Z2472 112),Z3663⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,Z920,Z1771,(R Z2776 u56 56)⟩,⟨⟨(R u1 Z408 1),Z4034,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R u121 Z3137 121)⟩,⟨⟨Z545,Z4148,Z545,Z545⟩,(R Z1336 u92 92),(R u112 Z2254 112),Z3509⟩,⟨Z722,Z1559,(R (R Z2565 u49 49) u58 58),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z776 u111 111),(R u127 Z1599 127),Z2639⟩,⟨⟨Z187,Z3953,Z187,Z187⟩,Z956,Z1817,(R u127 Z2849 127)⟩,⟨⟨Z476,Z4063,Z476,Z476⟩,(R u85 Z1167 85),(R Z2009 u111 111),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1478 85),(R u101 Z2311 101),Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u112 Z810 112),(R u101 (R u65 Z1692 65) 101),Z2667⟩,⟨⟨Z289,Z3975,Z289,Z289⟩,(R Z1011 u28 28),Z1854,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z504,Z4093,Z504,Z504⟩,(R u120 Z1215 120),(R u120 (R u112 Z2057 112) 120),Z3331⟩,⟨Z618,Z1518,(R u112 Z2366 112),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R u1 Z842 1) 21),Z1752,(R u120 Z2692 120)⟩,⟨⟨Z353,Z4017,Z353,Z353⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u121 Z2981 121)⟩,⟨⟨Z524,Z4122,Z524,Z524⟩,(R u121 Z1271 121),(R u41 Z2181 41),Z3439⟩,⟨Z696,Z1544,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3672⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,Z924,Z1782,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z437 65),Z4039,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨⟨Z550,Z4157,Z550,Z550⟩,(R Z1340 u92 92),Z2258,Z3517⟩,⟨Z727,(R Z1577 u63 63),Z2583,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3789,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z749,Z1585,Z2592⟩,⟨⟨Z175,Z3938,Z175,Z175⟩,Z929,Z1798,Z2798⟩,⟨⟨Z460,Z4047,Z460,Z460⟩,(R u21 Z1130 21),Z1958,Z3178⟩,⟨Z557,(R (R Z1366 u28 28) u59 59),Z2263,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,Z782,(R u64 Z1622 64),(R Z2646 u123 123)⟩,⟨⟨Z247,Z3961,Z247,Z247⟩,Z970,Z1831,(R u120 Z2891 120)⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,Z1182,(R u112 Z2042 112),(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64)⟩,⟨Z596,(R u85 Z1493 85),Z2339,Z3596⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,Z815,Z1724,(R u120 Z2679 120)⟩,⟨⟨Z305,Z3985,Z305,Z305⟩,(R Z1036 u92 92),Z1867,(R u121 Z2941 121)⟩,⟨⟨Z510,Z4106,Z510,Z510⟩,Z1220,(R u57 (R u41 Z2080 41) 57),Z3341⟩,⟨Z645,Z1530,(R u112 Z2371 112),Z3652⟩⟩,⟨⟨⟨Z147,Z3918,Z147,Z147⟩,Z898,Z1757,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z400,Z4023,Z400,Z400⟩,(R u21 Z1079 21),(R u37 Z1907 37),Z3092⟩,⟨⟨Z534,Z4130,Z534,Z534⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2220 u105 105) u123 123),Z3465⟩,⟨Z703,Z1549,(R u121 Z2516 121),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z758,(R u127 Z1589 127),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z179,Z3944,Z179,Z179⟩,Z936,Z1808,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z469,Z4053,Z469,Z469⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R Z3206 u128 128)⟩,⟨Z561,(R (R Z1390 u92 92) u123 123),(R u112 Z2267 112),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,Z789,Z1646,Z2651⟩,⟨⟨(R Z270 u5 5),Z3966,(R Z270 u5 5),(R Z270 u5 5)⟩,Z980,(R Z1842 u44 44),(R u120 Z2898 120)⟩,⟨⟨Z496,Z4076,Z496,Z496⟩,Z1194,(R u112 Z2048 112),Z3321⟩,⟨Z604,Z1506,Z2349,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3900,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u112 Z819 112),Z1729,(R u120 Z2685 120)⟩,⟨⟨Z333,Z3995,Z333,Z333⟩,(R Z1040 u92 92),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2974 121)⟩,⟨⟨Z516,Z4112,Z516,Z516⟩,(R u120 Z1224 120),Z2161,Z3395⟩,⟨Z654,Z1537,Z2380,Z3658⟩⟩,⟨⟨⟨Z151,Z3923,Z151,Z151⟩,Z904,Z1762,Z2753⟩,⟨⟨Z404,Z4028,Z404,Z404⟩,(R u21 Z1086 21),Z1931,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z542,Z4143,Z542,Z542⟩,(R (R Z1314 u28 28) u58 58),Z2251,Z3501⟩,⟨Z718,Z1553,Z2560,Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,(R Z773 u111 111),Z1596,Z2626⟩,⟨⟨Z183,Z3949,Z183,Z183⟩,Z945,Z1813,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z473,Z4058,Z473,Z473⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨Z566,(R u21 Z1449 21),Z2276,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,Z806,(R Z1656 u128 128),Z2661⟩,⟨⟨Z286,Z3971,Z286,Z286⟩,(R Z988 u81 81),Z1847,(R u120 Z2908 120)⟩,⟨⟨Z500,Z4084,Z500,Z500⟩,(R Z1206 u56 56),(R u120 Z2053 120),Z3327⟩,⟨(R Z615 u92 92),Z1513,Z2361,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u112 Z823 112),Z1749,Z2689⟩,⟨⟨(R Z347 u69 69),Z4006,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u121 Z2978 121)⟩,⟨⟨Z520,Z4118,Z520,Z520⟩,Z1229,(R Z2167 u105 105),Z3433⟩,⟨(R Z670 u69 69),Z1541,(R u112 Z2474 112),Z3665⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,Z921,Z1773,(R Z2777 u56 56)⟩,⟨⟨(R u41 (R u1 Z415 1) 41),Z4035,(R u41 (R u1 Z415 1) 41),(R u41 (R u1 Z415 1) 41)⟩,(R u85 Z1106 85),(R u101 Z1935 101),(R u121 Z3138 121)⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,(R Z1337 u92 92),(R u112 Z2255 112),Z3510⟩,⟨Z723,Z1561,(R (R Z2566 u49 49) u58 58),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,Z777,Z1600,(R Z2641 u123 123)⟩,⟨⟨Z188,Z3954,Z188,Z188⟩,Z957,Z1818,(R u127 Z2850 127)⟩,⟨⟨Z478,Z4066,Z478,Z478⟩,(R u85 Z1168 85),Z2011,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1481 85),(R (R Z2325 u105 105) u111 111),Z3578⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z811,(R u101 (R u65 Z1698 65) 101),(R u120 Z2674 120)⟩,⟨⟨Z293,Z3978,Z293,Z293⟩,(R Z1013 u28 28),Z1857,(R u121 Z2931 121)⟩,⟨⟨Z505,Z4098,Z505,Z505⟩,Z1216,(R u57 (R u41 Z2067 41) 57),Z3337⟩,⟨Z619,Z1519,(R u112 Z2367 112),Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,Z883,Z1753,Z2693⟩,⟨⟨Z354,Z4018,Z354,Z354⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1898 101),(R u121 Z2982 121)⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3445⟩,⟨Z697,Z1545,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3679⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,Z925,Z1785,(R u120 Z2793 120)⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1110 85),(R u101 Z1939 101),Z3158⟩,⟨⟨Z551,Z4158,Z551,Z551⟩,Z1341,Z2259,Z3521⟩,⟨Z735,Z1580,Z2588,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,Z751,(R u127 Z1586 127),Z2593⟩,⟨⟨Z176,Z3940,Z176,Z176⟩,(R Z930 u81 81),Z1799,Z2799⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R (R Z3183 u58 58) u61 61)⟩,⟨Z558,Z1379,Z2264,Z3546⟩⟩,⟨⟨⟨Z61,Z3861,Z61,Z61⟩,Z783,(R Z1627 u28 28),Z2647⟩,⟨⟨Z258,Z3963,Z258,Z258⟩,Z971,(R Z1839 u44 44),(R u120 Z2892 120)⟩,⟨⟨Z489,Z4072,Z489,Z489⟩,Z1187,(R u120 Z2043 120),Z3317⟩,⟨Z598,Z1496,Z2346,Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u112 Z816 112),Z1726,(R u120 Z2680 120)⟩,⟨⟨Z308,Z3987,Z308,Z308⟩,(R Z1037 u92 92),Z1868,(R u121 Z2943 121)⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R u120 Z1221 120),(R u57 (R u41 Z2083 41) 57),Z3345⟩,⟨Z647,Z1532,Z2372,Z3653⟩⟩,⟨⟨⟨Z148,Z3919,Z148,Z148⟩,Z899,Z1758,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z401,Z4024,Z401,Z401⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨Z705,Z1550,(R Z2537 u81 81),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,Z767,Z1591,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z180,Z3945,Z180,Z180⟩,Z941,Z1809,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z470,Z4054,Z470,Z470⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R Z3207 u128 128)⟩,⟨Z563,(R (R Z1391 u92 92) u123 123),(R u112 Z2268 112),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z791,(R Z1653 u92 92),Z2655⟩,⟨⟨(R Z271 u5 5),Z3968,(R Z271 u5 5),(R Z271 u5 5)⟩,Z982,(R Z1843 u44 44),(R u120 Z2901 120)⟩,⟨⟨Z497,Z4077,Z497,Z497⟩,Z1196,(R u120 Z2049 120),Z3322⟩,⟨Z606,Z1507,(R u112 Z2356 112),Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,Z820,Z1732,(R u120 Z2686 120)⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,(R Z1041 u92 92),(R u101 Z1889 101),(R u121 Z2975 121)⟩,⟨⟨Z517,Z4114,Z517,Z517⟩,(R u120 Z1226 120),(R Z2164 u105 105),Z3417⟩,⟨(R Z665 u69 69),Z1538,Z2395,Z3660⟩⟩,⟨⟨⟨Z154,Z3924,Z154,Z154⟩,Z906,Z1763,Z2770⟩,⟨⟨Z405,Z4031,Z405,Z405⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z543,Z4145,Z543,Z543⟩,Z1331,Z2252,Z3505⟩,⟨Z719,Z1554,(R (R Z2562 u49 49) u58 58),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z774 u111 111),(R u127 Z1597 127),Z2627⟩,⟨⟨Z184,Z3950,Z184,Z184⟩,Z946,Z1814,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z474,Z4059,Z474,Z474⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R Z586 u28 28),(R (R Z1470 u25 25) u61 61),(R u41 (R u37 Z2287 37) 41),Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u112 Z807 112),(R (R Z1657 u92 92) u128 128),Z2662⟩,⟨⟨Z287,Z3973,Z287,Z287⟩,Z989,Z1848,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,Z1213,(R u120 (R u112 Z2054 112) 120),Z3328⟩,⟨(R Z616 u92 92),Z1516,Z2362,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,Z824,Z1750,(R u120 Z2690 120)⟩,⟨⟨(R Z349 u69 69),Z4011,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u121 Z2979 121)⟩,⟨⟨Z521,Z4119,Z521,Z521⟩,(R u121 Z1265 121),(R Z2168 u105 105),Z3436⟩,⟨Z671,Z1542,(R u112 Z2476 112),Z3668⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,Z922,Z1774,(R u120 Z2790 120)⟩,⟨⟨(R u1 Z417 1),Z4037,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z547,Z4152,Z547,Z547⟩,(R Z1338 u92 92),(R u112 Z2256 112),Z3512⟩,⟨Z724,Z1565,(R Z2567 u58 58),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,Z778,Z1606,(R Z2642 u123 123)⟩,⟨⟨Z189,Z3955,Z189,Z189⟩,Z967,Z1819,(R u120 Z2886 120)⟩,⟨⟨Z479,Z4067,Z479,Z479⟩,(R u85 Z1170 85),Z2018,(R u64 Z3277 64)⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1482 85),Z2329,Z3579⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3887,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u112 Z812 112),(R u101 (R u65 Z1704 65) 101),Z2676⟩,⟨⟨(R Z294 u69 69),Z3979,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1014 u28 28),Z1859,(R u121 Z2932 121)⟩,⟨⟨Z506,Z4100,Z506,Z506⟩,(R u120 Z1217 120),(R u57 (R u41 Z2070 41) 57),Z3338⟩,⟨Z621,Z1524,(R u112 Z2368 112),Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3913,(R u65 Z130 65),(R u65 Z130 65)⟩,Z894,Z1754,Z2697⟩,⟨⟨Z369,Z4019,Z369,Z369⟩,Z1076,(R u101 (R Z1904 u69 69) 101),Z2998⟩,⟨⟨Z529,Z4126,Z529,Z529⟩,(R u121 Z1277 121),Z2205,Z3452⟩,⟨Z698,Z1546,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3689⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,Z926,(R Z1791 u33 33),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z446 65),Z4042,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u64 Z3172 64)⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u112 Z2260 112),Z3522⟩,⟨Z736,Z1582,Z2589,Z3783⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
