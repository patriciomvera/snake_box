import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (lf 105014031999119) (lf 860289795624386718) (lf 62129454243941)) (node (node (lf 79790579942186610048679940) (lf 15771861020) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 819750800968704134) (lf 1679437) (lf 2056419)) (node (node (lf 29138736029715) (lf 12214689846) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 1810581) (lf 3260675)) (node (lf 153933305774088) (lf 101717107974313) (lf 12913148743045081579550) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (lf 1008894837821505688) (lf 6778626117) (lf 8121098345)) (node (node (lf 112709673787525) (lf 10604118046) (lf 112709673787525) (lf 112709673787525)) (lf 128104984289445) (lf 15906480269) (lf 141303956185273)) (node (node (lf 99516071190661) (lf 1925315) (lf 99516071190661) (lf 99516071190661)) (lf 7583703085) (lf 1761433) (lf 3277079)) (node (lf 120407194820755) (lf 4228358203) (lf 53332690051153) (lf 3490121))) (node (node (node (lf 2617319431) (lf 15771762704) (lf 2617319431) (lf 2617319431)) (lf 125905692598437) (lf 127008023109831) (lf 1958123)) (node (node (lf 113810124955783) (lf 16912449571) (lf 113810124955783) (lf 113810124955783)) (lf 1532079) (lf 16040845519) (lf 139105067180221)) (node (node (lf 47830433718279) (lf 126458870415456) (lf 47830433718279) (lf 47830433718279)) (lf 12550824083) (lf 9224371956933029675162) (lf 3326245)) (node (lf 88521223397525) (lf 4094074925) (lf 1876069) (lf 3244381))) (node (node (node (lf 13356032135) (lf 10201423896) (lf 13356032135) (lf 13356032135)) (lf 30239724199943) (lf 1477237857080344584) (lf 1135037413930401964)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 123709085556881) (lf 16846282943)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 34638307581975) (lf 16980386013) (lf 3391789)) (node (lf 52231030431767) (lf 1135011022429913260) (lf 1612349146718330950) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (lf 8191075032088930599054) (lf 21475344444) (lf 66528037642343)) (node (node (lf 84122371432581) (lf 10603487262) (lf 84122371432581) (lf 84122371432581)) (lf 1035927981531652230) (lf 6241755205) (lf 1859763)) (node (node (lf 29138736029701) (lf 138550679928886) (lf 29138736029701) (lf 29138736029701)) (lf 11745419407) (lf 52232641372183) (lf 3482023)) (node (lf 12416458905) (lf 136901614297257) (lf 15101321423) (lf 3473729))) (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 13758931077) (lf 136904835916005)) (node (node (lf 112711552835717) (lf 12080021539) (lf 112711552835717) (lf 112711552835717)) (lf 6789194545579406164104) (lf 6376005711) (lf 2072827)) (node (node (lf 10537312389) (lf 16644595832) (lf 10537312389) (lf 10537312389)) (lf 7583703057) (lf 1843353) (lf 3473689)) (node (lf 981886983952629915) (lf 12685107355) (lf 193520556802128) (lf 3244363))) (node (node (node (lf 2617434119) (lf 85772107743256) (lf 2617434119) (lf 2617434119)) (lf 99517413499013) (lf 1035945575865442498) (lf 68727060930661)) (node (node (lf 44533509398537) (lf 13087604776) (lf 44533509398537) (lf 44533509398537)) (lf 1417261) (lf 1712209) (lf 139104127525053)) (node (node (lf 47830836371463) (lf 136354475212896) (lf 47830836371463) (lf 47830836371463)) (lf 1387141674136010772) (lf 68725718605853) (lf 3326247)) (node (lf 103914386186381) (lf 8389107757) (lf 125909316706469) (lf 3211615))) (node (node (node (lf 1140924423) (lf 138548666662936) (lf 1140924423) (lf 1140924423)) (lf 88859811084653856798556166) (lf 745549) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 123159329734800) (lf 140753462083774)) (node (node (lf 100615985488007) (lf 16644923512) (lf 100615985488007) (lf 100615985488007)) (lf 170427993604118) (lf 14832738461) (lf 3391797)) (node (lf 10551960982613777367054) (lf 4228341791) (lf 131407277777095) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (lf 8191210140077751713934) (lf 1597507) (lf 66527500754985)) (node (node (lf 684626317392527492) (lf 10603749406) (lf 684626317392527492) (lf 684626317392527492)) (lf 10920940892388331929636) (lf 14027432133) (lf 991333)) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (lf 16040452239) (lf 1540282755446259734) (lf 3211529)) (node (lf 50029859676187) (lf 136901614280857) (lf 122610245099679) (lf 3178821))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 1630279) (lf 136355080093924)) (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (lf 8560118009301034123400) (lf 7449862223) (lf 2056379)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 97318457409704) (lf 6376104027) (lf 3391773)) (node (lf 15944730714125) (lf 16845889723) (lf 15101304993) (lf 3391821))) (node (node (node (lf 10134560903) (lf 98966247473176) (lf 10134560903) (lf 10134560903)) (lf 1026915284316102788) (lf 5436399685) (lf 68727060930605)) (node (node (lf 114908697043081) (lf 126455112319016) (lf 114908697043081) (lf 114908697043081)) (lf 7315267629) (lf 6510223437) (lf 1139548160517701820)) (node (node (lf 87421443301523) (lf 15772450916) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447573) (lf 12839366271999406604316) (lf 3506473)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 1140924421) (lf 98966515908636) (lf 1140924421) (lf 1140924421)) (lf 127005338443943) (lf 1679555) (lf 16040714415)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 14698602707) (lf 17249018081)) (node (node (lf 6715326495144419672198) (lf 16912449648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091735) (lf 1826911) (lf 3359031)) (node (lf 122606352326811) (lf 11732412989545260630046) (lf 127008828350631) (lf 3260783)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (lf 88521357598865) (lf 1630403) (lf 62129454227497)) (node (node (lf 1155085) (lf 125354929586206) (lf 1155085) (lf 1155085)) (lf 97318121824421) (lf 14832738501) (lf 827445)) (node (node (lf 12147925139) (lf 15436636262) (lf 12147925139) (lf 12147925139)) (lf 62125695688745) (lf 122609976533143) (lf 3457297)) (node (lf 120407194837147) (lf 1116994424628740248) (lf 14967038111) (lf 3375433))) (node (node (node (lf 7231862348606289805445) (lf 117657408552976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274414891845003001860) (lf 5839052807) (lf 1925227)) (node (node (lf 113809185431687) (lf 876579) (lf 113809185431687) (lf 113809185431687)) (lf 10994736881380318609442) (lf 14027448463) (lf 1711436585126035516)) (node (node (lf 17044108140551) (lf 14362214486) (lf 17044108140551) (lf 17044108140551)) (lf 12550840499) (lf 16846135515) (lf 3522847)) (node (lf 51131384569869) (lf 1548349) (lf 17248821409) (lf 3473751))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 5436383241) (lf 139104127590573)) (node (node (lf 7674638247921714299016) (lf 136350717116456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 90673421238059478307602444) (lf 6510223377) (lf 17248936159)) (node (node (lf 100615985504407) (lf 15435915366) (lf 100615985504407) (lf 100615985504407)) (lf 828761849185206420) (lf 16980353243) (lf 3244331)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 1062975421309026468) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360903) (lf 1925327) (lf 13577312605488510992432)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 1728709) (lf 3187075)) (node (lf 13745439023113) (lf 855785096552530070) (lf 53332690001951) (lf 3522871)) (node (lf 122606352326799) (lf 105015642808479) (lf 1044962122311188646) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (lf 122606218043535) (lf 4228358193) (lf 66527500755045)) (node (node (lf 84122371432583) (lf 10469900316) (lf 84122371432583) (lf 84122371432583)) (lf 1035927981531660455) (lf 5436448837) (lf 2056403)) (node (node (lf 29139004465171) (lf 15772074038) (lf 29139004465171) (lf 29139004465171)) (lf 11879702671) (lf 1613973) (lf 3293443)) (node (lf 10805780631) (lf 101717107974297) (lf 15101321435) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 1008894837687255184) (lf 6778560517) (lf 66528037642281)) (node (node (lf 95118293082253) (lf 136350046027806) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 8707854109071898083468) (lf 17249018041)) (node (node (lf 10268876933) (lf 917571) (lf 10268876933) (lf 10268876933)) (lf 3288670225) (lf 16711950551) (lf 3375385)) (node (lf 120409073901723) (lf 4228341787) (lf 1585320401457348688) (lf 3539273))) (node (node (node (lf 4764803079) (lf 9664593936) (lf 4764803079) (lf 4764803079)) (lf 99517145063557) (lf 118211393151111) (lf 1925347)) (node (node (lf 113811198828687) (lf 98967321215016) (lf 113811198828687) (lf 113811198828687)) (lf 1925295) (lf 14966972559) (lf 141304224653533)) (node (node (lf 47832447000599) (lf 15033262176) (lf 47832447000599) (lf 47832447000599)) (lf 837769598330101906) (lf 1810525) (lf 3211559)) (node (lf 88521223397517) (lf 4094074909) (lf 59930162274341) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 15771828248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 1477237857751449608) (lf 1957999)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 11611185293) (lf 123159329751244) (lf 140754267521246)) (node (node (lf 100615985488019) (lf 917611) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036613654) (lf 15101304989) (lf 3178801)) (node (lf 10551960965571011592206) (lf 1135011022429847708) (lf 1612349146718330918) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 8191210140627843104918) (lf 175926021685296) (lf 7584161895)) (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 7315497029) (lf 1728691)) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 188022797295686) (lf 3514795)) (node (lf 12416393353) (lf 136901614297241) (lf 123710025097375) (lf 3506497))) (node (node (node (lf 11074084997) (lf 85771570872336) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 125907840311429) (lf 128108608659625)) (node (node (lf 112711552966797) (lf 12214255651) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123428) (lf 7449747535) (lf 16980599003)) (node (node (lf 12147990677) (lf 16912449603) (lf 12147990677) (lf 12147990677)) (lf 91882494582086001678942224) (lf 2039961) (lf 3490073)) (node (lf 981886983818403986) (lf 16845873339) (lf 15101321437) (lf 3260747))) (node (node (node (lf 4764917767) (lf 86871619387416) (lf 4764917767) (lf 4764917767)) (lf 125906229502117) (lf 963883583311200390) (lf 62129722662989)) (node (node (lf 10035389090457605750792) (lf 117659019165736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288703013) (lf 6510223439) (lf 1153060609606910172)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 101716973740197) (lf 68725987057741) (lf 3375401)) (node (lf 121506572230797) (lf 8389107741) (lf 130307766132933) (lf 3244383))) (node (node (node (lf 22541666164743) (lf 86871887822876) (lf 22541666164743) (lf 22541666164743)) (lf 88859811120685952352403462) (lf 745551) (lf 16040911055)) (node (node (lf 10403094675) (lf 12080472116) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 1761491) (lf 137454927200446)) (node (node (lf 118208171532423) (lf 16912449643) (lf 118208171532423) (lf 118208171532423)) (lf 1396149973036613654) (lf 16980353181) (lf 3424565)) (node (lf 88521357615255) (lf 4228309039) (lf 131407277777063) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 88521357631641) (lf 565315) (lf 7047274537)) (node (node (lf 756688309476966532) (lf 13087522846) (lf 756688309476966532) (lf 756688309476966532)) (lf 10920940888539839889416) (lf 14832771277) (lf 991285)) (node (node (lf 10268876947) (lf 15301640259) (lf 10268876947) (lf 10268876947)) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3293453)) (node (lf 10404369013426501148690) (lf 136901614182553) (lf 14967070879) (lf 3227973))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (lf 29140078338053) (lf 5839118407) (lf 1117020816129425576)) (node (node (lf 9961593105863934074886) (lf 15033172003) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560118009301034107016) (lf 14027448519) (lf 16846119099)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 97318457376912) (lf 6241869851) (lf 3490077)) (node (lf 51131384569883) (lf 12550824091) (lf 123709890896033) (lf 3457357))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 1026919682631049348) (lf 4765294601) (lf 68726792233005)) (node (node (lf 114910844559501) (lf 11275165736) (lf 114910844559501) (lf 114910844559501)) (lf 4094009381) (lf 7583965261) (lf 1153060608667254972)) (node (node (lf 100615582834835) (lf 15301738596) (lf 100615582834835) (lf 100615582834835)) (lf 101716973625493) (lf 12839492372788972978204) (lf 3522857)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 1062977070778040516) (lf 3375457))) (node (node (node (lf 22541666164741) (lf 100066027552796) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 1794253) (lf 1076488969238724782)) (node (node (lf 12013723795) (lf 138550545711156) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 14430134419) (lf 141304224751841)) (node (node (lf 7895918115861830975622) (lf 138555109113976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107859607) (lf 53332690034775) (lf 3424567)) (node (lf 88521357582479) (lf 105015911309471) (lf 131407143297191) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (lf 123705863954577) (lf 1728707) (lf 8121032805)) (node (node (lf 9887652997286160605188) (lf 126454441230366) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 101716168335525) (lf 15906480325) (lf 2039929)) (node (node (lf 86321931657349) (lf 876611) (lf 86321931657349) (lf 86321931657349)) (lf 7583703087) (lf 999917328870719638) (lf 3522833)) (node (lf 120407060603027) (lf 1116994424628641944) (lf 14966972575) (lf 3408201))) (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 88255274414894044026257412) (lf 6912794631) (lf 893035)) (node (node (lf 96217938927759) (lf 1925155) (lf 96217938927759) (lf 96217938927759)) (lf 1433773) (lf 14966972615) (lf 141304224768221)) (node (node (lf 30238650343447) (lf 136353804124246) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 14967070875) (lf 3178789)) (node (lf 10478020865789331144716) (lf 4094124085) (lf 9445746397716005126304) (lf 3490135))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 30239321546759) (lf 7046995977) (lf 130307497500845)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686309) (lf 7583965201) (lf 17248936127)) (node (node (lf 118208171548823) (lf 15772467302) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 14832853149) (lf 3260715)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 1062977070777794724) (lf 3490145))) (node (node (node (lf 1677860873) (lf 125354795368476) (lf 1677860873) (lf 1677860873)) (lf 127005875364007) (lf 1794243) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 1728661) (lf 3195139)) (node (lf 153933305790484) (lf 828762948696850582) (lf 53332689936415) (lf 3277117)) (node (lf 87421577519247) (lf 12819292335) (lf 1071984270166769830) (lf 3408241))))) (node (node (node (node (node (lf 548871) (lf 3539313) (lf 548871) (lf 548871)) (lf 122608365592727) (lf 175926021685296) (lf 7047274597)) (node (node (lf 92918464454791) (lf 136349911810076) (lf 92918464454791) (lf 92918464454791)) (lf 1035923583082487942) (lf 6241787981) (lf 2056371)) (node (node (lf 15944596496389) (lf 12214730806) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 120960373522580) (lf 3326211)) (node (lf 12416393367) (lf 136901614297269) (lf 123710025195679) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 303139) (lf 11953940561512599404548) (lf 7584161833)) (node (node (lf 112710479126669) (lf 138549069316126) (lf 112710479126669) (lf 112710479126669)) (lf 128105521225897) (lf 1695823) (lf 16712016057)) (node (node (lf 12147957909) (lf 1597552) (lf 12147957909) (lf 12147957909)) (lf 7583703081) (lf 16711868569) (lf 3408153)) (node (lf 837756402579759250) (lf 12819341499) (lf 193520556818524) (lf 3162443))) (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 125906229469349) (lf 127007486173319) (lf 2056427)) (node (node (lf 927837191354310790) (lf 100066832859176) (lf 927837191354310790) (lf 927837191354310790)) (lf 1925307) (lf 16040714383) (lf 141304224653501)) (node (node (lf 47830836371475) (lf 15772418144) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 68725987057755) (lf 3227943)) (node (lf 86322065875085) (lf 8389107765) (lf 13134568226422339960868) (lf 3293533))) (node (node (node (lf 1122313) (lf 10201464856) (lf 1122313) (lf 1122313)) (lf 56628540137479) (lf 1477237857751433224) (lf 62129856897103)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 114912791199888) (lf 140754267521214)) (node (node (lf 118208171532435) (lf 1925232) (lf 118208171532435) (lf 118208171532435)) (lf 170428463505446) (lf 139103322218653) (lf 3211569)) (node (lf 10551960982613777399830) (lf 1564735) (lf 1612345848116068390) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 8191210140627843104910) (lf 21475344432) (lf 62129454243881)) (node (node (lf 92919001325701) (lf 98966650126366) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663433) (lf 7315628109) (lf 137454121795762)) (node (node (lf 10182836931262867980292) (lf 14362894422) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226767) (lf 188022797295638) (lf 3547567)) (node (lf 6789122479188201341064) (lf 101716973658265) (lf 15101321375) (lf 3522881))) (node (node (node (lf 13221568645) (lf 86871082516496) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 15369543813) (lf 136904835915945)) (node (node (lf 918828891648401540) (lf 548899) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 6375989319) (lf 16980598971)) (node (node (lf 12147925125) (lf 16913031292) (lf 12147925125) (lf 12147925125)) (lf 97318524493969) (lf 136354475983000) (lf 3522841)) (node (lf 981886983952621714) (lf 12819325107) (lf 15101321425) (lf 3293515))) (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 125906229436549) (lf 1035941177349128326) (lf 62129722662957)) (node (node (lf 10035389090457605734408) (lf 123156577386536) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4094042157) (lf 7583965263) (lf 1153060609606910140)) (node (node (lf 47832446984199) (lf 126459138850916) (lf 47832446984199) (lf 47832446984199)) (lf 103915996995749) (lf 53332555702301) (lf 3424553)) (node (lf 103914654638229) (lf 68723570745373) (lf 130307766132901) (lf 3277151))) (node (node (node (lf 1677795335) (lf 10469269532) (lf 1677795335) (lf 1677795335)) (lf 100617059377319) (lf 12175328519692063703106) (lf 16040911023)) (node (node (lf 12013707411) (lf 15772057652) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 1794259) (lf 17249050873)) (node (node (lf 118209782210711) (lf 16913358972) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036613654) (lf 139103053652125) (lf 3506485)) (node (lf 88521357615247) (lf 4228309023) (lf 128108608413863) (lf 3162479)))) (node (node (node (node (lf 106662426886276) (lf 3187075) (lf 106662426886276) (lf 106662426886276)) (lf 88521357631633) (lf 581699) (lf 66528037642341)) (node (node (lf 756688309946753158) (lf 117658348077086) (lf 756688309946753158) (lf 756688309946753158)) (lf 10920940892388331929608) (lf 15906513101) (lf 1024101)) (node (node (lf 99516339626131) (lf 15302418532) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 14967038151) (lf 3293455)) (node (lf 87421711769747) (lf 833265998702641304) (lf 14967038159) (lf 3293509))) (node (node (node (lf 11074183301) (lf 9664225296) (lf 11074183301) (lf 11074183301)) (lf 88253503491431971867082756) (lf 6912860231) (lf 128108541542568)) (node (node (lf 87420906365063) (lf 15301640227) (lf 87420906365063) (lf 87420906365063)) (lf 385069) (lf 14966989007) (lf 2072701)) (node (node (lf 30238247673875) (lf 14362173526) (lf 30238247673875) (lf 30238247673875)) (lf 97318323159184) (lf 14967087323) (lf 3522845)) (node (lf 51129237020685) (lf 16845856923) (lf 17248821457) (lf 3359063))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 5436399625) (lf 110016824868412175078228012)) (node (node (lf 6493974569610265067656) (lf 15771959336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234853) (lf 62128917192781) (lf 17249034479)) (node (node (lf 118207768879251) (lf 136354743648356) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571364) (lf 15101305051) (lf 3162411)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 1062977070778040484) (lf 3408225))) (node (node (node (lf 1677795333) (lf 13087506460) (lf 1677795333) (lf 1677795333)) (lf 127005875314855) (lf 1695939) (lf 62129856716849)) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (lf 3288719375) (lf 14698569875) (lf 141304157634784)) (node (lf 7896026202252887867526) (lf 105015642742935) (lf 53332690034719) (lf 3473719)) (node (lf 105014166282391) (lf 12819325111) (lf 1071984270166999238) (lf 3309935)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 88521223381137) (lf 1859779) (lf 66527500738601)) (node (node (lf 86321394720901) (lf 10604077086) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222823) (lf 13758931085) (lf 25233924200)) (node (node (lf 99516339658901) (lf 1925187) (lf 99516339658901) (lf 99516339658901)) (lf 3288703017) (lf 1843415) (lf 3227925)) (node (lf 120409073885339) (lf 1116994424494424216) (lf 8265145767599913156766) (lf 3424585))) (node (node (node (lf 1006706695) (lf 125353990062096) (lf 1006706695) (lf 1006706695)) (lf 99517413531813) (lf 56630687948871) (lf 909419)) (node (node (lf 113810124972175) (lf 917539) (lf 113810124972175) (lf 113810124972175)) (lf 1532077) (lf 16040714439) (lf 141304224768189)) (node (node (lf 47830836387863) (lf 138552827412566) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 14698569883) (lf 3227941)) (node (lf 10478164998020038606868) (lf 4094124061) (lf 15504023779) (lf 3539287))) (node (node (node (lf 11208417415) (lf 125354526933016) (lf 11208417415) (lf 11208417415)) (lf 56628540153895) (lf 1477237857751449668) (lf 139104127393965)) (node (node (lf 7674638256168252850312) (lf 100067638165556) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685025453) (lf 62128917192721) (lf 17248805055)) (node (node (lf 100615582834823) (lf 15435956326) (lf 100615582834823) (lf 100615582834823)) (lf 846777897163456660) (lf 139103053766813) (lf 3309867)) (node (lf 1302559) (lf 139100905906333) (lf 1892455) (lf 3514795))) (node (node (node (lf 2751602697) (lf 126454307012636) (lf 2751602697) (lf 2751602697)) (lf 127005338427527) (lf 1925339) (lf 13577312605488242360368)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 14161584277) (lf 3227907)) (node (lf 1261021641035644936) (lf 855785096552431766) (lf 52232909938719) (lf 3211583)) (node (lf 105014032031895) (lf 12819292319) (lf 1071983720075411622) (lf 3441009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7010483411371519295630) (lf 175926021685296) (lf 57731273498665)) (node (node (lf 92919001325703) (lf 138548935098396) (lf 92919001325703) (lf 92919001325703)) (lf 1035927981128999046) (lf 5436448781) (lf 1859795)) (node (node (lf 29139004497941) (lf 136351656640566) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 1761367) (lf 3350935)) (node (lf 10268876937) (lf 101717107875993) (lf 15101321431) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (lf 319523) (lf 15369609413) (lf 8121032745)) (node (node (lf 112711552868493) (lf 11274616867) (lf 112711552868493) (lf 112711552868493)) (lf 128105521160329) (lf 5436465223) (lf 140754200363192)) (node (node (lf 99516339626117) (lf 16643981379) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 2040033) (lf 3424537)) (node (lf 981871590655615122) (lf 12685107379) (lf 193520556818512) (lf 3195211))) (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 125905424130181) (lf 127008023044231) (lf 1941613)) (node (node (lf 1187857) (lf 11274838056) (lf 1187857) (lf 1187857)) (lf 128655344124076) (lf 8781650092566125265038) (lf 141304224522429)) (node (node (lf 47832446984211) (lf 15033303136) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 53332555816989) (lf 3309863)) (node (lf 103914386186389) (lf 4094009373) (lf 130307497681093) (lf 3342685))) (node (node (node (lf 13745036271623) (lf 136349643374616) (lf 13745036271623) (lf 13745036271623)) (lf 88858040197222780681601030) (lf 647245) (lf 62129856897071)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 12684992653) (lf 123159329751184) (lf 140754267390142)) (node (node (lf 118209782145171) (lf 16643981419) (lf 118209782145171) (lf 118209782145171)) (lf 170428463505430) (lf 16980353229) (lf 3375413)) (node (lf 10551960982613777399822) (lf 4228341815) (lf 13208364209916567142438) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 8191210140627843072142) (lf 21475328048) (lf 8121032807)) (node (node (lf 92919001391241) (lf 100066161770526) (lf 92919001391241) (lf 92919001391241)) (lf 10920688686960707141640) (lf 100344827939109294114897932) (lf 1024121)) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 188022327394326) (lf 3383707)) (node (lf 1269787) (lf 136901614280873) (lf 14967070935) (lf 3547567))) (node (node (node (lf 10000375941) (lf 9663963152) (lf 10000375941) (lf 10000375941)) (lf 29139809902597) (lf 1026932878448541828) (lf 136904835899561)) (node (node (lf 918828892453707908) (lf 1597475) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118005452542083208) (lf 7449731143) (lf 2056411)) (node (node (lf 6641530511650192507012) (lf 123159664394326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318390276241) (lf 1794139) (lf 3293467)) (node (lf 1286173) (lf 12819325083) (lf 15101305041) (lf 3342667))) (node (node (node (lf 9597689991) (lf 92369177608216) (lf 9597689991) (lf 9597689991)) (lf 810742502202318980) (lf 1035945575395639430) (lf 68727060930637)) (node (node (lf 97316511015053) (lf 125355600674856) (lf 97316511015053) (lf 97316511015053)) (lf 3288702989) (lf 62128917192783) (lf 1153060609606779068)) (node (node (lf 84023517546408279781031942) (lf 15301697636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103916265447589) (lf 68725987057693) (lf 3457321)) (node (lf 103914386137229) (lf 95509714816837451367415836) (lf 128108474179749) (lf 3293535))) (node (node (node (lf 2751537159) (lf 92369446043676) (lf 2751537159) (lf 2751537159)) (lf 96218610196615) (lf 1695949) (lf 131407143362735)) (node (node (lf 14161191059) (lf 12080513076) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 1728659) (lf 17249050849)) (node (node (lf 118209782145159) (lf 16643981424) (lf 118209782145159) (lf 118209782145159)) (lf 105015777091751) (lf 9298167940976811278492) (lf 3522869)) (node (lf 105014166282395) (lf 4228243487) (lf 131407143526599) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 123705863954589) (lf 1614019) (lf 7584161893)) (node (node (lf 756688309946753156) (lf 123155906297886) (lf 756688309946753156) (lf 756688309946753156)) (lf 10920940892388331913224) (lf 14027432077) (lf 1024053)) (node (node (lf 10537312403) (lf 15435874371) (lf 10537312403) (lf 10537312403)) (lf 3288719401) (lf 14430036119) (lf 3326223)) (node (lf 102815008792731) (lf 1116994424628740264) (lf 122609976598687) (lf 3342661))) (node (node (node (lf 13221798021) (lf 13087408144) (lf 13221798021) (lf 13221798021)) (lf 88255274378863047984037892) (lf 6912925767) (lf 136355080093864)) (node (node (lf 96216999387271) (lf 15435874339) (lf 96216999387271) (lf 96216999387271)) (lf 876589) (lf 16040730831) (lf 68726792364093)) (node (node (lf 47830433718291) (lf 15772336214) (lf 47830433718291) (lf 47830433718291)) (lf 12282405043) (lf 14832853203) (lf 3490079)) (node (lf 51131384569877) (lf 9224227824150620029082) (lf 15101206689) (lf 3424599))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (lf 30239724216359) (lf 7047012361) (lf 139104127590605)) (node (node (lf 7674566190327676371080) (lf 11275206696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315365933) (lf 7584096337) (lf 17249034431)) (node (node (lf 87421443301511) (lf 138553766936676) (lf 87421443301511) (lf 87421443301511)) (lf 846777897163571348) (lf 139103322218715) (lf 3195179)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 1044961022799544484) (lf 3440993))) (node (node (node (lf 2751537157) (lf 117658213859356) (lf 2751537157) (lf 2751537157)) (lf 127004935774343) (lf 1794255) (lf 13577312605488510992464)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 1810643) (lf 3162371)) (node (lf 1253401) (lf 855785096552530086) (lf 53332690001999) (lf 3506487)) (node (lf 122606352326807) (lf 12819325087) (lf 1071984270166999206) (lf 3342703)))) (node (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 123705863938193) (lf 1613893) (lf 7047258153)) (node (node (lf 95117487743109) (lf 15771877406) (lf 95117487743109) (lf 95117487743109)) (lf 101716168335497) (lf 15906611405) (lf 17249018089)) (node (node (lf 10537345173) (lf 1597547) (lf 10537345173) (lf 10537345173)) (lf 3288702993) (lf 2040023) (lf 3277077)) (node (lf 102815008776339) (lf 1531963) (lf 1843297) (lf 3457353))) (node (node (node (lf 1543577607) (lf 9664552976) (lf 1543577607) (lf 1543577607)) (lf 95119098552453) (lf 56630687883271) (lf 1941739)) (node (node (lf 96217938911367) (lf 16643981347) (lf 96217938911367) (lf 96217938911367)) (lf 1925293) (lf 13893165199) (lf 139105067180253)) (node (node (lf 30238247673863) (lf 125359358771296) (lf 30238247673863) (lf 30238247673863)) (lf 12282388627) (lf 16846119067) (lf 3309861)) (node (lf 10478164998020038557708) (lf 8389107771) (lf 1053968771944571074) (lf 3178845))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 56627600613383) (lf 1477224662940811272) (lf 1067481769849749676)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 123709085573265) (lf 16846282975)) (node (node (lf 118207768879239) (lf 136354877866086) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 15101305037) (lf 3326251)) (node (lf 52228882915351) (lf 851282596235411612) (lf 61029808136231) (lf 3539297))) (node (node (node (lf 2751668233) (lf 10469859356) (lf 2751668233) (lf 2751668233)) (lf 127005875298439) (lf 1053962173398220994) (lf 13577312604388730732592)) (node (node (lf 15944596496403) (lf 126456051843126) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 1810629) (lf 3252619)) (node (lf 153933305790472) (lf 855784546461073558) (lf 52232641437727) (lf 3277119)) (node (lf 122606218076311) (lf 12819226783) (lf 1908841) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x142a4bac3ed0811 0x15ac4424977886e 0xee41e186d112f3 0x1c9c40687d692f7) (w 0x25fe19b837892fb 0x2606093824306b9 0x14423f0c81d0fc1 0x5fc391870f0f6a)) (q (w 0x14424c2c5791307 0x209c3da49878af2 0x262e28887991313 0x1ee438487e50bc9) (w 0x263641387708e13 0x26461b3898f8e46 0x207440d499382f6 0x1a4cbc7d5132b))) (q (q (w 0x17da4ccc06b00e6 0x50c0bd499b8d12 0x91411e865e933b 0x1a2c27e849b06b6) (w 0x76c1d481ac933f 0x262439149a183a6 0xd9a4d2c50d1347 0x1aa436549a78296)) (q (w 0x65408a81d09353 0x5440ab80149357 0x26be0a5850e935b 0x26a24c3c13d130d) (w 0x23c447989b18dda 0x1cc640e87309367 0x1e9a4dac81d0f09 0x1aa436749b7902e)))) (q (q (q (w 0x26ee41387d29373 0x1bbc35483d90d9d 0x1dae406876a937b 0x26fe3f288010f71) (w 0xde24e0c3fd06f9 0x26ec3da49c387fa 0x17e24e3c50b138b 0x1f743ed49c984ea)) (q (w 0x169c4e6c78b1397 0x1b324e8c40b139f 0xcdc4e149d38d52 0x9144a882c693ab) (w 0x1bbc4dc49d7847a 0x276e4c6878293b3 0xb1a4eec213040d 0x49443849df847a))) (q (q (w 0x278e109820893c3 0x1b424f2c4a10da1 0x230a4f3c5430c8e 0x209c3fc49e9824a) (w 0x49446e49eb8fc6 0x27be09288f093db 0x23ba399c70b0e65 0x1f4c2d349f1824a)) (q (w 0x1d743e887ac93e7 0xd5a4fac2b908da 0x27e608c89f78676 0x1d7a4fdc1190029) (w 0xdf23afc2b90e0e 0xf6c36749fd84e6 0x28061f2840c93ff 0xd5a4f0c11f13c1))))) (q (q (q (q (w 0x27342064a03866e 0xe1c46e4a058b4e 0xe0c4624a079186 0xb1a503ca07071a) (w 0x20743b44a0985b6 0x24a649480149417 0x28362b586a913fd 0xdf2507c2750bf5)) (q (w 0xfd41634a1184da 0x285637686a69427 0x202a50bc38f0d4d 0x28663c3880b901a) (w 0xdea50dc8270fc5 0x1aac2a04a1d8d16 0x1d763ae82b8943f 0xac2510c56113b1))) (q (q (w 0x15944ff4a2384ee 0x13d40cd8540944b 0x55444980148337 0x22520aac15b02be) (w 0x5560aa890d135a 0x10220afc54f037d 0x4b44fd489393b6 0x27ee18a840e935b)) (q (w 0x21721b1c9db06c5 0xe144294a278d2a 0xe4446e4a2990a2 0x21a2514ca290716) (w 0x1e0c2044a2b8d2e 0x206e4da881a945b 0x26d63a6880d0f0d 0x1ef2517c49b0cc1)))) (q (q (q (w 0x144e3bc85130e1a 0x2172518c69710a1 0xf943754a338d32 0x28de3b88365146b) (w 0x1eda51cc41f08b9 0x1ed428547b7901a 0x20343ce4a3b8e1e 0x118c51fc7d7147b)) (q (w 0x28c2521c5a71483 0xc1c4348281071e 0x1b8c37486a906de 0x291e35486e2948b) (w 0x29123b9c80d0ee5 0x1f44144a458d46 0x1d6440386fc9493 0xb943304a4b800e))) (q (q (w 0xaca526c5d30bae 0x293e33082df05ca 0x1412528c3d9058d 0xd641ae868b0d8e) (w 0x294e406874c8d8f 0x294252ac5430a09 0x1b5c1bc4a5187a6 0x1dc252bc33f0d1a)) (q (w 0xdb42d389bb9376 0xd621b6c3ed0af2 0x1dc41b449df93be 0x10b45264a598e1e) (w 0x15e44c5845c94b7 0x213c098884b0c4a 0x135c13a8a5702c6 0x17541228a309317)))))) (q (q (q (q (q (w 0x1894032884f149e 0x21a43cc845d08be 0x218c526841f10ca 0xb1c3588a36949f) (w 0x28c251bc8630482 0x175433082e906ba 0x21a412a8271146e 0x135c527870f10c6)) (q (w 0x1d441484a3190ca 0x1e842ea870b0452 0xc9415d845d0cc2 0x28c442782810c4a) (w 0x13e400a898b10a6 0x293452d841f0a06 0x18412a84310832 0x218c2f885f30bda))) (q (q (w 0xd624c5c86509ae 0x262c5134a31866e 0x291435386ed10d2 0x2164225846f0976) (w 0x17b403084190a3e 0x15742a0498b8be6 0xce41634a378332 0x293e32b85d4948b)) (q (w 0xb1a52ec3b906ad 0x1c1252fc3d507ba 0xcec07d47058e0e 0x175c16f8a2e8e0f) (w 0xe3c12285d50566 0xfcc17082c6945f 0xcdc4bf835906ae 0x298e08a801494c3)))) (q (q (q (w 0x1acc532c33d0d19 0x1f743dd4a6789e2 0x27da535c77714d3 0xcf416349f7822a) (w 0x29be26b85a694db 0x1694538c9cd0811 0x29d64e385a494e7 0x169253bc4d70b51)) (q (w 0x14543744a79938a 0xe3c34b88e294f7 0x1ba4183836f0502 0x147c353844b0976) (w 0x36253ec0610832 0xf2c41988710146 0x1e0c0bf840900f6 0xdac3b8870f0e46))) (q (q (w 0xa7c34b88dd0286 0xb1c140838f053a 0x1ac41f2830706de 0x12cc25d86e30dd2) (w 0x10642258479097e 0x29f4283806104aa 0x1eec287429d8d4e 0xa7e1b587770e16)) (q (w 0xda23b8c21501b9 0x29f63dd870b0eee 0x262c2f685f30539 0x29fe35882c6853b) (w 0x1d44540c3250529 0x135c23187a10e16 0x2a1603f8a838c4a 0x169a543c8cb1272))))) (q (q (q (q (w 0x26124e3c4d7138e 0x1f743d04985827a 0x118c544c7510f43 0x1c343964a8b852a) (w 0x5fa546c1810e5b 0x1bf40034a8f8262 0x65c1054a918dfe 0x2a56098817a9527)) (q (w 0x2a5e13d8a6d06f1 0x1d4a54cc33706a9 0x1c343bc47538e1a 0x2a6e19d80148ef3) (w 0xb1a54ec3571302 0x18942314a9f84e2 0x2a8e03f8aa189ae 0xae23b7c70d0edd))) (q (q (w 0xe145184a4b9496 0x2a9e51f85a8954b 0x2aa603f8a8311dd 0x2aae35883410d19) (w 0xae2556c4d708b9 0x1fc23047598eb2 0x2ac630f8952955f 0xb1a3d4c7a908d9)) (q (w 0x2a74559c3d707a2 0x90c54d4a9d871e 0x277a54dc35d06ae 0x277e32286850756) (w 0x2ad626b807f11ad 0x1f643ffc8010ffd 0x2ae62d4867f156f 0x25c255dc6ed12ad)))) (q (q (q (w 0x6642a04abd8dda 0x2b063578593157f 0x1da63b4881d0e49 0x1e3433f870d1009) (w 0x2b0e01a83568e1b 0xd5a562c02b0125 0x20043cf4ac785c2 0xd0a564c7290f3f)) (q (w 0x2b240c04acb81ee 0x2b3e04e81da959b 0x2a62568ca851189 0x1e1c2064ad3870a) (w 0x1fc03d883095ab 0x1fc5668aa095af 0x6044be85a8959b 0x1bfc37e899895b3))) (q (q (w 0x1bfe1c2897e8dfb 0xdaa4ccc6590ba9 0x263c0bf4adb8276 0x1bdc003498f86d6) (w 0x29f428746f78df2 0x242453ec1430df3 0xd5c01a8a6295bb 0xcdc1c28ab315a6)) (q (w 0x2b7e07a868c94c7 0x1ca4570c8010e9d 0x26744d1850e95c7 0x3a452b4ae58286) (w 0xd5c01a801501de 0x295e19b838515a6 0x298a53fc64514fd 0x2a741404a6384f6))))))) (q (q (q (q (q (q (w 0x2b9e09f817e953b 0x1e1c393c80d0e4d 0xdaa575c17b15d3 0x1aa43724aed87da) (w 0x2bc61f2836a95df 0x112a579c13d111d 0x2bde28f8af58832 0x2be61d482e907bd)) (q (w 0x220a57dc0750301 0x12ec5234afd820e 0x18428f84190896 0x8540ed4aff8be6) (w 0x1a6447e4b018146 0x1bb457f4b0391ba 0x1414016801495ff 0xd64159868b0676))) (q (q (w 0x26b454d823d05ba 0x90c2778014960b 0x29144d683590d1a 0x11e454e856f160a) (w 0x147c225846f08ee 0x9c41c78a9b13be 0x26b42f885ed04ea 0x1baa522c41900c2)) (q (w 0x2a6e16383ab074a 0xcdc552835705c2 0x23542f980610502 0x222c3b88830953b) (w 0x1ddc0bf8aed00f6 0x1eec387870b0e46 0xf8c28781430f6a 0x26b42188359158a)))) (q (q (q (w 0x1dc646281430832 0x1dc43ddc6850dd5 0x112c25d84b3097e 0xd5a3b8c8cb0832) (w 0xbfc13d87710f76 0x2a7415d82c1060e 0x95428f844b0976 0x1844d6898b0be6)) (q (w 0x2bfc2cf8a450832 0x291446d829d0d46 0x175a3b8c59f15fe 0x1ed428747bb885a) (w 0x2a7603f817e8f6b 0x50c3da870f0e46 0x262c12a8431150e 0x1dc42cf8aff148a))) (q (q (w 0x24142188ad08e1f 0x29144c582550e1e 0x147c13d859f15fe 0x1dc6574817e8e1f) (w 0x2b4603f8a87881e 0x2a6a147c9b5051d 0x147c22584790976 0xcdc552835705c2)) (q (w 0x29143878281070a 0x1842cf8419135a 0x143a387caff0be6 0x50c3da49ad8262) (w 0xba41d583e29537 0x1c2c3ed8a76960b 0x2c1e1fe86ea8e17 0x752584c6971211))))) (q (q (q (q (w 0x18457a4b0b832a 0x2c3e05180da961b 0x2c22586c51f1619 0x29f449e4b1195fe) (w 0x10c434b851f1627 0x2c4457f898b04aa 0x2c5603f89829623 0x2c5e28889c50b4d)) (q (w 0x5ea564cac902fd 0x2a1455e4b198202 0x236c4c582550862 0x2a1657f8b1104ea) (w 0x2a1258dc69912ad 0xcfc3464a858d2e 0x65407d4b1d89de 0x230a590c117163f))) (q (q (w 0x10c412a8a851552 0x1baa542c70f1316 0x29fc1638aa987ee 0x21c410a80d70146) (w 0x16a42bc854f111a 0x20cc47784d7162e 0x1f4c0bf806500f6 0x50c3da88270e46)) (q (w 0x2c4447188f311ba 0x10c4542827504e2 0x1c3c57f898b0be6 0x12fc25984bb08f2) (w 0x95456e470f8882 0xdbc37447b5927a 0x1c3c14e86a70f6a 0x17b421884bb0882)))) (q (q (q (w 0xa7657f898b0be6 0x3f4387ca8d0fbd 0x18414e8af68f6b 0x262e34a88e6853b) (w 0x16a214ec52b0539 0x2a362068a85939a 0x2c5a1b6c14b06d9 0x22406b4add89ae)) (q (w 0x35424b84e295ef 0x209c3a54aff81ba 0x2c8e0cc81d49623 0x1a32075c0eb0411) (w 0x168a1dac3b50766 0x26dc3e445a3938a 0x2bda3e4c58108da 0xea41f049b7813a))) (q (q (w 0xa041fa86ea964b 0x2aa21fac2c10d62 0xca42054aa98d62 0x1f743c5840e8817) (w 0x2c9e2d487db8fb6 0xf8a594c323081d 0x295c1fa8b2b85c2 0x10645318275154a)) (q (w 0xfd62f985f100c2 0x112a2f8c3930d4d 0x29ec374844b8976 0xa02531c41914af) (w 0xc1c353838b0726 0x295a531c06114c6 0x18420c8281060e 0x2cb634b88e494f7)))))) (q (q (q (q (q (w 0x2c4c4844b2f8a4e 0x9543548b2f10d2 0xd8c2064b138862 0x2c4c22586e286c7) (w 0x17b414e8a7b142e 0x147c03084190be6 0x112c1b78a568897 0x1a9c2f980610832)) (q (w 0xe14353436f8bda 0x17b4531836e8897 0x126c2ea436f8be6 0x298e323867894af) (w 0x2cb253dc6470ba9 0x25140be80fd07ea 0x1ca425d86ed1296 0x2a6c47d874f1002))) (q (q (w 0x1fc14a874b104e 0x24bc4a38625064a 0x10c4295885b0882 0xdbc378829d04aa) (w 0x23941e2840e87eb 0x4f444b83fd0dfe 0x2a6c47d83f50262 0x1d2c40688270f0e)) (q (w 0x1fc31282950e9a 0x10c412a8441125e 0x251c19286ed1296 0xdbc378852b10b6) (w 0x103a1facb0d053a 0xf2c207474d95d6 0x23343768a448e9f 0xa741b786f107ea)))) (q (q (q (w 0x1bc4376894b165a 0x3121b7c29d06de 0x2b8c0c043f58612 0x209e03f8625052a) (w 0x1894522c07f0529 0x2bae26d84629537 0x372586c0c30419 0x16f42fc4b138176)) (q (w 0x5ca597c629165b 0x76a0b9c00b0012 0x19b41634b318146 0xcdc5618ad29667) (w 0x2cd62c686e69587 0xaf419c825106a9 0x17c030837a966f 0x19e44f585e09673))) (q (q (w 0x2cf62de85f69677 0x179a406c80d0ff9 0x20043f24b3f8cc6 0x1f8e58887e28fcb) (w 0xdea588c4310bf9 0x2caa5a0c2550262 0x2cae1ac8357074a 0x19fc3cec80d0f39)) (q (w 0x136c5a1c465101b 0x9ec1bb4b4580fa 0x2d264c48808968f 0x65c1db4b4b8a1a) (w 0xa4015835c969b 0x2d460cb81d4969f 0x28225a9c4371271 0x1542fc4a098602))))) (q (q (q (q (w 0x2d5e34086e496ab 0x11925acc68906a9 0x136c2324b5b883e 0x2d7e344835896bb) (w 0x1a5b0c4a1015d 0x1f423247058e0a 0x188c30e895296c7 0x24140a588a096cb)) (q (w 0x2da605d820e96cf 0xf8a509c3fb1425 0x9341ac4b6b8582 0x2dbe185837696db) (w 0x2dc635483fb0dca 0xcdc4bf830706f5 0x2b1e563835896e7 0x210a5bac6630dd5))) (q (q (w 0x1e325bbc3250646 0x136c33f478d8f1e 0x2dee509897e96f3 0x17925bec03103b5) (w 0xb6c1984b7f886e 0xcdc5b88a509703 0x2e1602e83769707 0x20a25c3c62910b9)) (q (w 0x17f44af4b8989b6 0x1ce63c787389717 0x10325c6ca190819 0x5644e14b8f8f1a) (w 0x1a042ec4b91866e 0xb1c1fb86e69727 0x1641fa4b9594fe 0xfd6320867280b3)))) (q (q (q (w 0x1132224c4190891 0x10742df444d8832 0x10be20b842e8b7f 0x197a227c419089d) (w 0x18fc330465f8c7e 0x19ce1d98aca8cc3 0x2e42565c6c11609 0x18ec32a4b058706)) (q (w 0x99e11382668cab 0x9a2135c22704d5 0x104c2124269844e 0x8d61128234884b) (w 0x8da334c63d0cd1 0x89411d4237844a 0x8e611282388477 0x26da561c3851585))) (q (q (w 0x18145bf49b7843a 0x2bb60a58aec9723 0x2d124cfc63f133d 0x2dcc5304b45864e) (w 0x1c0e381800694c3 0x1a37dc6fb000d 0x1d5415c40078e02 0x1d563ab82b88e03)) (q (w 0xb6215cc75b0571 0x1e9423642d98ec2 0x1d6e3d3846c8eaf 0x11b23b0c7ab08d9) (w 0x1ebc23647a58f5a 0x1e9e3d8848e88db 0xb62247c7b3091d 0x20743d342d9903a)))))))) (q (q (q (q (q (q (q (w 0x1c6640087188f4f 0x1caa247c801091d 0x1f7439b472b8fba 0x1cd63c787348e6f) (w 0x1fb238dc78f0e35 0x2054380478f902a 0x1d5e40a87568e03 0x1d5237dc8170df5)) (q (w 0x205c3ad4755902e 0x1c76403871c8eb7 0x1d1239ec8070e79 0x201c3c94745900e) (w 0x1eae3f987f08f27 0xae2003c7f3000d 0x1fcc3b042b98fe6 0x1c4e3e887128ec3))) (q (q (w 0x1cba38ac7d10e29 0x1f443ca472f8fa2 0x1eb63e887c48f2b 0x1c0a3d7c7d10f9d) (w 0x1f443d247038fa2 0x1c5e3c087168f4b 0x1d223a0c7810e81 0x248400a47498f02)) (q (w 0x11d623a80148f03 0x5220dc41b0029 0x22bc00a4417882e 0x1ece48f80148f63) (w 0x52208c4110029 0x107400a44198832 0x11c62388014883b 0x5223dc47b0029)))) (q (q (q (w 0x245400a47c59192 0x1f4649680148f9f 0x523eec9250029 0x23dc00a47ed921a) (w 0x1fce48c80148fe3 0x52400c8570029 0x238400a48079222 0x205e41b8014902b)) (q (w 0x11fa00ac8750029 0x3423f40138026 0x46008847e801b 0x2d1223fca9706f9) (w 0x18bc517481d8c4a 0x440098928906f 0x105a42bc969001a 0x24a243ac15d02a6))) (q (q (w 0x269a457c15d02a6 0x1de41b348c987da 0x23de17486ce91c3 0xf8c1ab490d8cbe) (w 0x244634286b1158e 0x2456122833b06b1 0x102248cca1306f1 0x19245bc491f9432)) (q (w 0x10dc47449218652 0x1b9c1878400924b 0x1e92496c6a9148e 0xd622bfc57f0afa) (w 0x2a5e19b8a2f8486 0x180e301861512b9 0x2d161e283cb10e1 0x287650e82730835))))) (q (q (q (q (w 0x255a486c90d0d95 0x239a5bcc68f0d22 0x17da5cbc6910d26 0x4ec4514b9984ea) (w 0x2e76323897a9737 0x3525cfc3b9081d 0xd525d0c301061a 0x2cdc19c8ba3806a)) (q (w 0x2e9626b8464966f 0xa5a553caa708c9 0x2ae43ef85c30ea6 0x1fc1928a77154e) (w 0x1a5449e4aa789ae 0x2ea62b8851a974f 0x96612c825f1495 0x19e2525c6a90dcd))) (q (q (w 0x2eb63238bab8cc6 0xd5c01a82e504a1 0x1b4c367868506aa 0xce459b8356975f) (w 0x2ec609a8a90966f 0x11b25d9c25d0bc5 0x1b425dac4cf09aa 0x4140c04bb78d0a)) (q (w 0x16a44f3867e9773 0x2ef62ba85a49777 0xa525a6c3391699 0x103a5dfc17f06c2) (w 0x18f433c4bc1864a 0x8941484bc38c76 0x13c451b4bc5844e 0x2012278c6ab0b22)))) (q (q (q (w 0x59407d4a378e5a 0x65419d8bc789e6 0x1cb45df4bc9822a 0x1c3904bbf8ea6) (w 0x1fac32a414f829e 0x4d41b347218f4a 0x188c30c89549797 0x2f3e2cc8a4a979b)) (q (w 0x215a5e8c49f0cbd 0x198c33e4bd38b1e 0x3f4114835a97ab 0x2f6635686ce97af) (w 0xf3e1e782b90ef5 0xa5a3bdc0b5041d 0x294c393818117ae 0x1e003871e97af))) (q (q (w 0x5ea38fc49d015d 0x1d625edc13501fe 0xf9c1f58bbf0dfa 0x1e3420783c7081a) (w 0x1cb45ed8753178a 0x2f6e12e85e48dfb 0x1aa45eec4d71775 0x203c3ff88111396)) (q (w 0x24c25efcbcd0d3a 0x127c3674be18d22 0x127c2ac885697c7 0x2f9635489d30d9e) (w 0x1414323841f1685 0x2d0e2b5812b0da2 0x1bf649389670df9 0x1bf43ef88051775)))))) (q (q (q (q (q (w 0x1fc26b8b43110a 0x1bf62758bcd0d52 0x2f5c3eb87fd1775 0xcdc354807f09ae) (w 0x24ec5e686fd120e 0x3fc38146fd97be 0xa5c2e1867e9687 0x1fc26b846517af)) (q (w 0x204c3c6840e97bf 0xee45e68be78d3a 0x2f345ef4be98dfa 0x294c51e87ff12aa) (w 0x2fa420787870f12 0x35237ec6fd0772 0x13542d44be98146 0x18ec31e867697d7))) (q (q (w 0x2fbe258867697db 0xd9a5d8c13f1761 0xa340bf4bf18276 0x2fce39c81e4851b) (w 0x230237ec3250df9 0x2fde45a8bf58d2a 0x141424e8033085d 0x2de25fcc12b03b6)) (q (w 0x5ac4944bfb8dfa 0x1a544aa4bfd82ca 0x1bf45fd897317ff 0x2fee07e81808dfb) (w 0xd741ad83370735 0x300e1fe8a4a9803 0x3016320830b14a1 0x301e0b781670fa1)))) (q (q (q (w 0x302611382250525 0x3002003c0070219 0x12c2f24c0b8452 0x12b425885e0981b) (w 0x304603f8180981f 0x204a606c0491819 0x16644524c138e5a 0x305e03f8292982b)) (q (w 0x2a443e180ff0aa5 0x7a260cc7a90ec2 0x1a7217ac2f305ea 0x13ac2824c139826) (w 0x307603f84629837 0x105a60fc0e3000d 0xfa42044c21806e 0x13642324c23877e))) (q (q (w 0x2b9e0358ae6984b 0x1bf4613c69112a5 0x4c00887ce9853 0x1bd43734c2b801a) (w 0x30be20f8c1a985b 0x1a72618c12d0fa1 0xa5a619cae1101e 0x204261ac18115c6)) (q (w 0x4ac2824c378f42 0x286434e4c3989d6 0x30ee1dc8be69433 0xe261ec13b06d1) (w 0x9541bf4c3f8932 0x25f40bf4c418262 0xc5c18e875c9887 0x3400887ec988b))))) (q (q (q (q (w 0x1192623c9370026 0xfc251fc5a7147e 0x26d414a477f8efe 0x312e1f58c49881a) (w 0x146a626c6810dd5 0x31462188c4f89d6 0x306a520ca410b51 0x1f7c20f872d17f6)) (q (w 0x10225fdc5a7147e 0x25ba629c7270f0e 0x60237ecc290dfa 0x157442b4c2995d2) (w 0x1ab43684c558ada 0x31664e585a898af 0x119262dc7e30529 0x118262ec7290f3e))) (q (q (w 0x26341b34c5f8846 0x318e570829698c3 0xe1454c8ac304a1 0x319e28f86fc98cb) (w 0x2202634c41f08c1 0x34217488187b6 0x31b63bc87e898d7 0x1792637c5310b01)) (q (w 0x316e303825d18b6 0x2ac2638c6ed13a5 0x2b8c0bf4ab18c4a 0x4c4639c29515c7) (w 0xcdc1bb897f04aa 0x31de3768a4a98eb 0x294c51e87ff17bd 0x10325efc7870f12)))) (q (q (q (w 0x169c3ef878d177e 0x12f43754c79864a 0x31f625984e298f7 0xd6263fc54f0b49) (w 0x10c428d4c818d0a 0x169a642c1311907 0x32260c08c8792fa 0x322e095812d0029)) (q (w 0x259400980110fb9 0x323e6308782991b 0x1f3a648c1190831 0x4646454c938d2a) (w 0x17d418582809917 0x1a544b64c958bf2 0x2b563938ad4992f 0xd5a2dfc6430b7d))) (q (q (w 0xc3c1fa4ba39746 0x2f8e5f18c709933 0x254c64dc69512e1 0x327e32f8c70993b) (w 0x24c2650c0a503b5 0x2efc4024ba7974e 0x31d432488f90cfe 0xf9437686a3127a)) (q (w 0x20145ea86e89947 0x23e463c8bbf0ae2 0x10341f28ca30896 0x24e426b832517be) (w 0x24c430f807f0dfa 0x2efc47c4bd598ce 0x19fc1f2880518ea 0xc945ef8649081a))))))) (q (q (q (q (q (q (w 0x1a8449c893d09ae 0x1a8630f807f0dda 0x31925dfc3ff0dc9 0x24f2632c3851706) (w 0x103c1dc86951372 0xc945538bdf0a86 0x1bf45ea86a11272 0x1a8663389310c3e)) (q (w 0xd5a37ec3f9168d 0x24c2553c12b1566 0x2d406a4bd58d2a 0x1b341728ad297bf) (w 0x1bb43548b8318ca 0x4ec44a4c65870a 0x309603d8c2498cf 0x132c22e84ad0b4d))) (q (q (w 0x328e036817e98eb 0x329609d83ed06cd 0x169a653c49b085d 0xfb40f44c0f981e) (w 0x98c1b241e98276 0x9941b44ca987d6 0x1d743ac87031762 0x12ac25385e09957)) (q (w 0x104c22e44ab981e 0xc7c2074c0f882a 0x32b62bd85a6863f 0x17da657c26d06ed) (w 0x32ce2fa8cb186de 0x32d62f484bd0899 0x17c25d851915e9 0x6b607881ac8a33)))) (q (q (q (w 0x169a65bc9cb1021 0x4c41be4cb989b2 0x130c02b80c49977 0x32f62b8850a80af) (w 0x2d5265fc7ff0cf9 0x27142864b5580a6 0x235a661c5a51983 0x25da662c8cf0c2a)) (q (w 0x137433f4cc79312 0xca426e8ab89993 0x199421a85e09997 0x19f455b85a8999b) (w 0x33465638250999f 0x179a669c6590da1 0x1a4c4614cd593d6 0x336631088d699af))) (q (q (w 0xa762fa829d0bed 0x175266dc5790b4d 0x2240c64cdd8b7a 0x16f42e94cdf8236) (w 0x338e3238ce18c52 0x1f125b7c30f16dd 0x1f12672c16302d2 0x2cba673c12d0232)) (q (w 0x2e1437f4ce984fe 0x2e0c3674b85866e 0xa12675c6a90dda 0xc5433c4ced80ba) (w 0x18a42de829c99df 0x33ce31486a699e3 0x33d628889bf0bc1 0x1ba43738b6f14fd))))) (q (q (q (q (w 0x26242874cf79426 0x33ee17f828499f3 0x74a67ec5610da5 0x330a0ffc1f703fe) (w 0xd9267fc5450ae6 0x50c2874d01844e 0x5fc03d88349a07 0x34164c68808906b)) (q (w 0x3082683c5bd0d19 0x34261ae83570676 0x1412685c10702f5 0xfb42064d099a12) (w 0x343e34b88de9a1b 0x340a688c52b10a9 0x23843de4d13882a 0x1ba4188820e91c3))) (q (q (w 0x52c2bc8cc29a2b 0x10543108aac9a2f 0x346640887a10826 0x346468dc6210d39) (w 0x347634988de9a33 0x1a7268fcd191245 0x34866818b499692 0x248a691c6a90dd5)) (q (w 0x30c1074d258c42 0xe34122835c9a4f 0x34ae61b84609a53 0x34b634785611255) (w 0x104c20a862708c1 0x34bc61b869c9a5f 0x349a61bc07f0c4e 0x16343744d278b16)))) (q (q (q (w 0x34c62b586d09a5f 0x2024699c9891a05 0x34de2b386ce9a6b 0x289269cc73d046d) (w 0x147c4854d3b8d52 0x34fe34c88de9a7b 0x350628789a302f5 0x350e10c808f0319)) (q (w 0x10226a2c52b124d 0xc8c2064c8f991e 0x352633185e09a8f 0x269a6a5c78312e9) (w 0x269e1f6814b0a26 0x2ab26a6c49b0cbd 0x1dda6a7c413082a 0xfb40f287378e6e))) (q (q (w 0x146a6a8c13b194a 0x196c1274d5382d6 0x15c41648b949aab 0xf9c58b88910eaa) (w 0x2a8c13487431192 0x2474336892309ae 0x1774002891b115a 0xd9c17c87b90f3e)) (q (w 0x105468187bd0ef2 0x1a0465940058286 0x355e31786a69237 0x20d26acc07b02fd) (w 0x326437348358436 0x1de44644c998dc6 0x97437c4d5b8f7a 0x34466898d109abb)))))) (q (q (q (q (q (w 0x2c61f280b1041d 0x243a221c4430a35 0x1de46524d5f8a52 0x13246928c0e9ac3) (w 0x20d42c685ba9a4b 0x329449588910dde 0x1de40a1868f1a5a 0x105468187bd0e5a)) (q (w 0x340c3dc879f1a4a 0x23d420a851d1216 0x20d42948854906b 0x34961758660906b) (w 0x1502696c5bd0bad 0x19f26b1c5830d5e 0x19826b2c32909b6 0x44c2084d6785d2))) (q (q (w 0x35ae51e87869ad3 0x20d641a8527124d 0x17fc41a8d4f121d 0x34444854d4f8f3e) (w 0x353c3dc88f50a3e 0x344c2f888549a9f 0x17c647a8d4f1312 0xe4c42a800514f9)) (q (w 0x244c48b8cf10d4e 0x1e6460786170c16 0x23d420a84d70be2 0x166a78835121e) (w 0x303c3cc89891a21 0x1446384d70c4a 0x1641a890f11ea 0x34f22f8c3250cf9)))) (q (q (q (w 0x1ffc33d4005800a 0x23d668888f4981f 0x244c2de88371a1d 0x185c0328917118e) (w 0x117422f860b0c4a 0x135c47a87b90f3e 0x247420a86ed1256 0x1441a890f0826)) (q (w 0x286c2f240059a7a 0x343e0918d6891eb 0x231a002c0051245 0x17fc34e4d11986e) (w 0x34f62b885a69a27 0x1b8a6a7c691124d 0x347c4874d69897a 0x1449388351a3f))) (q (q (w 0x20d62bc85a4800b 0x224266ec24519b9 0x35b60028579160a 0xaba6b7c3c30811) (w 0xcdc5b64d7184ea 0x1434988df0246 0x35d6500837e9ae7 0x54c20881851ae5)) (q (w 0x10466a2800502ba 0x1448e8a1308fd 0x248c68c8d5e9ae7 0x34766b68d1c9a33) (w 0x33846b982e50bad 0x3464493838b0c52 0x10462de8411000a 0x10545a48d1d0a15))))) (q (q (q (q (w 0x1484487890b0c1e 0x351420889170a52 0x244c2958d4e8823 0x1bbc4d444118822) (w 0xdea68ec5611693 0x4941ac4d4f84ea 0x2e3e1f28b8e9abf 0xe0c0928ac716f5)) (q (w 0x247434988df066e 0x34fa6a2cd45000a 0x244c68c8927154a 0x21d46108d0f085a) (w 0x146a2815d02a6 0x4441ac44118822 0x198c5774875848a 0x343e2c386e29843))) (q (q (w 0xdfa68cc74504d5 0x9544488d3f87fa 0x143c2f28131027a 0x1a7440489891436) (w 0x104442a84150c1e 0x1a4c46f83371216 0x9d46884d45800a 0x3446002841110aa)) (q (w 0x30de2088c3710a9 0x91454c86fd14a1 0x244c61b88c70702 0x247434786911256) (w 0x245c34988df066e 0xd5a37ec0051a8a 0x30dc52888c70702 0x34442de85f70cda)))) (q (q (q (w 0x1a3c348892b1226 0x5ec34e80fd0bfe 0x1ef44c4872d1012 0x1bf4448813d0a1e) (w 0x237c19b8d45122e 0x247420a890b0d26 0x1bf62088855000a 0x1bf637e851d1a3d)) (q (w 0x22461c082451461 0x2d32688c5030bad 0xce41aa4b4d87ee 0xdc1274d1f848a) (w 0x179417d8266806f 0x16f44e44d458bc2 0xe1409583589adb 0x17345694d73866e))) (q (q (w 0x112c3548b830d9a 0x33363058ccc9aef 0x315e1638a5f18ad 0x3400880131001) (w 0x4643834d7990c6 0x3a40754d7b89de 0x35f61d781aa81d7 0x35fe307862112b9)) (q (w 0xd9a6c0ca1315dd 0x36164c68d838286 0xba46c3c3a5058d 0x23ba6c4c6cf0d96) (w 0x25945288a5f15fa 0x25940068c8c95fb 0x362e2b4855b191b 0x17626becd7d0411))))))))) (q (q (q (q (q (q (q (q (w 0x18ac6b64d8d8cb6 0xc4426283f49adb 0x17943f18bc49b1f 0x22dc45e8437064a) (w 0x1f8e11385ff0c52 0x22a26c8c2190319 0x23c4534d938d2e 0x36561948325105e)) (q (w 0x21c04689150f61 0x365e34a88b4922b 0x10dc5c889bf0a21 0x2f161928bc4937f) (w 0x2b0c1ab80e90f61 0x2e141bb826d14a2 0xe1419b88bb0dfe 0x18b44df88b69587))) (q (q (w 0x4845b64d99844e 0xcdc0ae81530f62 0x284c11e8c649b37 0x22ec1fd8a5106aa) (w 0x2a6a6cec385066e 0x2134206878714a6 0x229c0928325044e 0xd546ce8245117a)) (q (w 0xf941fd8a5106ae 0x36761c283371176 0xe1445d86ed1aed 0x367456188bb18ca) (w 0x314e629817a9587 0x21b41e580fd0262 0xf9456188c10256 0x365a6bbc385170a)))) (q (q (q (w 0x4b43d84d9d8c5e 0xdda6bbc0e91aee 0xeac5324d9f9426 0x9ec3d882c701ea) (w 0x2e141bb824d0b7a 0x184c1f288b5116e 0x1e2c14984090c3e 0x5fc394872b15c2)) (q (w 0x89445d822700fe 0xcdc1ab83b9158e 0x4c46bb8385154a 0xcdc45d8d9e81eb) (w 0x16fc56f4d9f870a 0x9b413a87b113be 0x22441218d9f00ba 0x2b1c1ab80f5114e))) (q (q (w 0xcdc1c28d77154a 0x1fc21b898481eb 0x277e26b8a40930b 0x1bfc55981191655) (w 0x3d45618b731176 0xaca56fc385066e 0x2b7c3d880291b3a 0x2cac1bd88c104e6)) (q (w 0xb7456183371566 0x1bfc1d282c705c2 0x22ec1c280f516e6 0x10dc47a878295bf) (w 0x147c45884090c26 0x1ec413f88b7044e 0x2b7c4538119025a 0x22ec1dc8ab31656))))) (q (q (q (q (w 0xcdc1bd8b731586 0x3d437f83e5070a 0x22ec1258b7a91eb 0xe1419b88f506aa) (w 0x2b0c4608d9701ea 0x23d6295884c81eb 0x89c5bf40f581ea 0x8941138c169587)) (q (w 0x28be0968a2e95bf 0x3d45bfc68f117d 0x365e34888b49aef 0xca41548085105d) (w 0x1ec45f3826f062a 0xd5408c83b914a2 0x1a4445a82451122 0x22fc19b88bb145e))) (q (q (w 0x35dc46085ff01ea 0x18ca6cec8bd0702 0x2dec1bd824b04fe 0xd5408887b102ba) (w 0xcdc45d8ba306ae 0x18ca6cfc38301ea 0x284c6cd837704f6 0x367c1ec8a5116f6)) (q (w 0xcdc45d884d0706 0x36746bb88c101ea 0x204c3a98ade8c67 0x229c2ff8d778d3a) (w 0x3d445f86331b3a 0xe040908a968c67 0x36764488d96952f 0x367e08881210f61)))) (q (q (q (w 0x4646d0ca2f0f61 0xe0419b837b04e6 0x90c01482ae9b47 0xabc11e8a128053) (w 0xdd401487b100a2 0x3a41c086331176 0xddc02e8da08053 0xcdc6d180e90052)) (q (w 0x3d445f8d9d0702 0x18ce6cd8d968053 0x2cf26cbc5710a19 0x1a4445f4b3d84f6) (w 0x3676609817a9b37 0x22fc0148627114d 0x29742044da181ea 0xcdc4bf83e5024a))) (q (q (w 0x22fc34e88130f1a 0x18cc1c18da101ea 0x18ce07a88bf0706 0x213252ec5e3116d) (w 0x3d445f86331aee 0xa66d08029114e 0x292a07ac6231789 0x18ce68083e50b0e)) (q (w 0x35de3ba87e50bc5 0x22f26d0c68b06b1 0x50c4584da38c42 0x18ce113863306d2) (w 0x20246d2cda30d39 0x1bbc3198da7931a 0xa44558529109a 0x18cc29388be8c67)))))) (q (q (q (q (q (w 0x36a60a183688c67 0x1fa463b877915e1 0x366445b85711722 0x2bc611386a70c5a) (w 0x50c5788d571169 0x2bc61c780291156 0x2bc46ccc51f1161 0x92c4cc4af191ea)) (q (w 0x1ddc3958a9c9b57 0x21346cc814306d2 0x22ac11386a70722 0x36b657888a70052) (w 0xda43ba8ae1182d 0x229c11282270286 0x22ac6d685ff15e2 0x2bba112c8f50052))) (q (q (w 0x178c680866307ca 0x1d2c45b898d1436 0x1fc3508c090c52 0x22ac1138525109a) (w 0x229c31988b30052 0x22c46d685ff15e2 0xa2c1cd4225844a 0x22241f28bce8a4b)) (q (w 0x23d61138c3d1a02 0xa445588b11b4e 0x2bc611288bf109a 0x2bc40a18da706d1) (w 0x22ac11288bf109a 0x22f2578c2270052 0x2f3e409875301ea 0x2bc41c688a71b4a)))) (q (q (q (w 0x2b0a578c225117e 0x369445f4ac39436 0x368c45f4c09844a 0x30226d1c225182f) (w 0x2f3e11288bf179e 0x350a6cdc2251b35 0xaa4417826f1b3e 0x2f9c18a8d950652)) (q (w 0x2bc445d83b914a2 0x89c1b48131117a 0x366c45a82451b46 0xfb44448bcf114e) (w 0x302440987791a02 0xa44558225117e 0x2bc40928d2895e3 0x366c45a8bcf114e))) (q (q (w 0x50c47a88b095e3 0x21346d3822706d2 0x22fc01488ab15e2 0xee43684225844a) (w 0x2f9c2a1864711eb 0xca426e85a90cfe 0x1a342f7851a95e3 0x22f45e288a68bdf)) (q (w 0x202434e88bf071e 0x2f3e3ba898d15c2 0x166428d80610551 0x6043d888b100ca) (w 0x4b408c868b0286 0xd741aa884d01fa 0x229c44482450432 0x3d441783ed0262))))) (q (q (q (q (w 0x1ffc5788d0106d2 0x1de439687531396 0x204c408880f0d52 0x89c348869d116a) (w 0x18cc45980291156 0x302437688be9813 0x1ffc5ee4c09844a 0x1a74408880f1396)) (q (w 0x22cc35486ed117e 0x302418a82250c66 0x22c42cc820e9813 0x21343d88143016a) (w 0xd74092812d0232 0x229c4178889048a 0x2bc41f283ed0262 0x1ffc680836901ea))) (q (q (w 0x203c3bc87531396 0x1a7445a88131022 0x1aa437688bf0d22 0xa445582271812) (w 0x1ec611286331166 0x89c331866d14b9 0x14c42a687c894bb 0x19d42d385a90a12)) (q (w 0x22dc2f185e50956 0x2ec52e831304e2 0x10241b4888907ca 0x272c453882f12ea) (w 0xca43c687791436 0x20244088315064a 0x22fc34e8be71026 0x22e445682270dda)))) (q (q (q (w 0xee452883db10da 0xa445588bb0f62 0x1ec611286331166 0x29dc33b8a5113cd) (w 0x1bac3318a5d09ae 0x21340a188b10b32 0x1ffc07a88a7071a 0x203c3a98a1b1396)) (q (w 0x222440988091022 0x1bb445f83ed0d3a 0x34041b483e50d52 0x22ec11387b1179e) (w 0x18cc45980291156 0x305a07ac8bd044a 0x3d611280f50dda 0x1a0c28d422597ee))) (q (q (w 0x10c45d446338dd6 0x1bc435347b18262 0x22b607a8bf4905f 0x20da45cc2271b51) (w 0x5fc07e806516be 0x22e43bb872b02f6 0x9141c780f51176 0x22ac28f88b10286)) (q (w 0x14ac42680298052 0x19f2456c8ad116a 0x1d4c40289e789ae 0x22b44538325178a) (w 0x1d2a5e7c5271166 0x22b44538bc51586 0x8923a5c51f1162 0x198c3a588b719e2))))))) (q (q (q (q (q (q (w 0x89629388b3179e 0x20dc42681871229 0x22d41c780290b7a 0x182c30b88a7116e) (w 0x89407a88bb0c4a 0x153c2d44029917a 0x8961c68d42830f 0x3d4460802916fd)) (q (w 0x3d626c85a88053 0x17dc3a5c4bd15e9 0x22c60148d92915b 0x272248ac6630ced) (w 0x189445e4ac3915a 0x26b621889ac96ff 0x2f1625082eb0cbd 0x115c2b88a5d0dc5))) (q (q (w 0x1b3c52f8a7d0a1a 0x41c436856b0d52 0x1cac534817b02fe 0x50c3ba87770fca) (w 0x22a445d82271172 0x89e45888c10052 0x22f445b84371545 0x1b943678a5f0cda)) (q (w 0x222443683fd0ad6 0x5fc0c0813d020e 0x22a445d872b0f42 0x2304354807f0052) (w 0x2dfc56f44579162 0x22d222bc4570ea2 0x115c453486d8d32 0x213411388ab0712)))) (q (q (q (w 0x149c45986a70a56 0x115e3418504844f 0x213601486991151 0x22c446086ed044d) (w 0x22a4317886c844f 0x89a436c2270052 0x213445a42278fc6 0x89e43688a7044e)) (q (w 0x2c4a3f1c56b0d9d 0x12142a9484d865a 0x222634988be90db 0x366401488a9044e) (w 0xa601488a91112 0x15a113c41110a9 0x128469240578406 0x21561c28b848823))) (q (q (w 0x248243ac38d10e9 0x1aa448848898c2e 0x22a63548be2914f 0x33aa390c63b0e41) (w 0x2404b48ab870a 0xaec19a4095812a 0x11bc27340978666 0xcec43a433389d2)) (q (w 0x139e3038bb2866b 0x2d0a274c6ed1151 0x292243ac029020a 0x2f140ed48a980fe) (w 0x22ce3778a469163 0x1b4a45ac3890d4d 0x268c68148b78936 0x22ee09b850e9173))))) (q (q (q (q (w 0x26940bd48bd886e 0x23061d08364917f 0x178217bc2f70bc5 0x28ec4044911886e) (w 0x268e0a1817c9243 0x1a324d2c9511855 0x4dc2864a3b8d52 0x21c13982ae9493)) (q (w 0x29f6682836694bb 0x324256fc4370a1d 0x84c0d54b43825a 0xda25bfc20f0422) (w 0xbec3344b85828e 0x2f3e39d823a9767 0x2f8e0928cd11abd 0x186e310861b12a5))) (q (q (w 0x17ea5fac44900c5 0x1b543464bf78cda 0x302633686ea8dab 0x2cca60bc9c50a21) (w 0x30ae2fe8b338c82 0x19f2648c6ed148d 0x1c82668c2f105f6 0x33ae33b867d05a2)) (q (w 0x361a586c3ff1619 0x74c0ea830d05ce 0x1432680c20b13c6 0x300a2bec13d0afa) (w 0x1a1c2824d058dde 0x350e09e817e9a4b 0x361e2d384850b49 0x1bda12cc02904b1)))) (q (q (q (w 0xa437d46f78052 0x1c1601487048df7 0x1c0a548c0291521 0xa43ae47038052) (w 0x1d7e014875e8ebb 0x1c023acc0290eb1 0xa43aa47018052 0xae601482b88eab)) (q (w 0x27d20a7c029029d 0xa462249f58052 0xf3e01483ce988b 0x1a60cc0291831) (w 0xa460f40078052 0x2ec60148bb0983f 0x24ea014c0291955 0x2162655c8670a42))) (q (q (w 0x32ac6c9c51f0a56 0x365629588649957 0x3666381874704d1 0x21b43b0c7610f85) (w 0x79402281e68f87 0x21b6381875c808b 0xdea6cdc1490a19 0x13644234d9f9336)) (q (w 0x369664889089b47 0x4c0068011100d 0x1c142364da7928a 0x103c1f38c449b53) (w 0x10cc22e4dad8812 0x7c40ed4daf8996 0x126445b41f183b2 0x22de34286ca8933)))))) (q (q (q (q (q (w 0x76a5c4cb8910c9 0x17ea6d8c2eb05d2 0x14f40d54db3953e 0x1efc2a840f981f2) (w 0x4f445f453d8eae 0xaec16083de8aa3 0x36de1c08a989b6b 0x36e613b84470bf1)) (q (w 0x36ee2bb85730f51 0xdf41bc826d14d9 0xe0c5b64a6d8712 0x284c3754dbd8242) (w 0xd9c4ed89749b7f 0x4b428249db87da 0x2c4612a8b109b83 0x370e31f86450d99))) (q (q (w 0x190460e8b111535 0x2a2414b4dc58c86 0x372602a8af49b8f 0x175227dc4fb0d19) (w 0x1842fa4dcb8c56 0x190c3208dcd8bee 0x354e2238d529b9f 0x37460a9815d0f01)) (q (w 0x27d256dc25d15b5 0x33b41bc4dd38ca2 0x10dc22e4ced86ee 0x147c20f89371bab) (w 0x190c31f862f0ba6 0x1914275868c9baf 0x37126ecc3370c86 0x20143fe8753147a)))) (q (q (q (w 0x1fc5ad4dc58cfe 0x18fc32286ca96b7 0x175401b85d29bb7 0xde321863f057e) (w 0x14326eec11b0319 0x4843c04ddf828e 0x1a3c4b64de18222 0x1bac1fe889e9bc7)) (q (w 0x190432285710af2 0xde01b89509bcb 0x1a726f3c69311d9 0x30cc14b4b8d971a) (w 0xcdc1c18be29867 0x37a61f286e497c7 0x25a46f5c69112a1 0xb0c15f83309bdb))) (q (q (w 0x2e365c689689bdf 0x37bc316862b1bd9 0x25444eb85d49bdb 0x190c31f82c50586) (w 0x190c3208b9893af 0x1a444eb88ec9733 0x37ce6f78df18d26 0x19046f6829d12d2)) (q (w 0x28d26f6c643128a 0x37aa51ac6410c8a 0x37ae6f78df30c56 0x373c2fa852315e9) (w 0x19046f589690c5a 0x37b46f7864308f2 0xe1c0ac837c8a47 0x37b621b8cf89bd7))))) (q (q (q (q (w 0x1baa6f7c3eb13e9 0x90c3c04df38b32 0x37cc44f478182a2 0x190432283e507da) (w 0x19043228d0e9be7 0x285c2b583de9a1f 0xafc63886ed0d96 0xb1631f82c50c8a)) (q (w 0xf14476869513ad 0x375a6fac2c512da 0x1a544a884d70c16 0x37d42078787147a) (w 0x25b4291895b062a 0x37c44b48965058a 0x148e2938944858b 0xb166f88969058a))) (q (q (w 0x1d7a6ebc52712d1 0x31226fac3bb0782 0x1a644764c4980fe 0x37e61e489f49bef) (w 0x143a6fdc3151401 0x37ea6fec43f029a 0xb141984dfb8f1a 0xcc2162c2c3057e)) (q (w 0x37fe16182bf0516 0x37ee34e8dfb1025 0x37ec32086450dc9 0x25b26fdc2c50bfe) (w 0x31c433f8e018c92 0x27443ec83b90ffe 0xf942b884d70b4e 0x254437286e312ca)))) (q (q (q (w 0x23546fd89690c5e 0x18fc32086451bfe 0x37fe16285ff062a 0x18bc3768e0112a1) (w 0x17fc18a8b8c9c03 0x325c4a84b8d858a 0xcc45c6862f0dda 0xb0c15f82c51bfe)) (q (w 0x19fc7008968971b 0x1f6440587ff0d3a 0x17fc26b85a70fae 0x202c2b886ea9017) (w 0x259418a86410c8a 0xb0c1988b8d07ca 0xafe1628dff057e 0x25a2162c58d0dd5))) (q (q (w 0x251437886ef1bc6 0x37a2405cdfb057e 0x375a5c6c6410c8a 0xafe15f89451016) (w 0xa5a405c5611bb5 0xf9465d4dd780fe 0x376e3af87f69977 0x27d26f4c0610899)) (q (w 0xd1c2074dfb8cce 0x37fe2958862868f 0x3806321863f0ba9 0xe2401b844b1bed) (w 0x29cc4a240378896 0x1b942b885ab07ca 0xee43208c910b57 0x18fc36585431b86)))))))) (q (q (q (q (q (q (q (w 0x373c1404df78c8a 0x37dc4b64dcf8bee 0xb0c3208dce9bef 0x224c6c142c38c86) (w 0x373e34b88ec9127 0x3122701cdf7071e 0x373c1c88863064a 0xb0c4ad825d0c1a)) (q (w 0x37dc5c68e0311aa 0x1a9c4b280371206 0xb0e0928356806f 0x325c1c8c6ed006d) (w 0x1fc6e38c1c971b 0x147c49b84d7086e 0x1834192852b10c6 0x275c70088d50452))) (q (q (w 0x32cc4ad8b8d12a2 0x25144b286430c82 0x25b46e780370de2 0x1c0c3a340378722) (w 0x150c53b43919a8a 0x19042d58c98971b 0xee401b862d08f2 0x18fc36585431b86)) (q (w 0x18bc4a88c970c8a 0x27ac48845ab806e 0x235434f85aa93d7 0x2e7c36845ab806e) (w 0x281264bc5a50a86 0x2bbc64883e50ae2 0x19246e24a058dda 0xa2c2ff85c10c6a)))) (q (q (q (w 0x1d4c11482969b87 0x169c20f87df0bb2 0x28fe321863f147e 0x1ffc60e85df13cd) (w 0x10343c38789147a 0x15c437583e51892 0x2544314895b147e 0x1914502896d1b86)) (q (w 0xc9401b85ff0c82 0x16ac03f896509ae 0x193432589f4806f 0xde01b8dfe8b57) (w 0x350a326ccc70ff1 0x103a4a8c40d15d2 0xdc2914a059852 0x148e3878a76806f))) (q (q (w 0x1a387c05b0899 0x1a3c4b44a3f804a 0x9460f4c29806e 0x1c143cb84249b87) (w 0x8b418e82969b8b 0xcfc0b18b20845b 0x12242d44b2189de 0x379a6e3c4d108ca)) (q (w 0x1bec3b249d793ae 0x373e195807500da 0x18fc32285610da1 0x1e344a2840f0772) (w 0x25a4311869d1026 0x259446a8325006e 0x37de01b89691bc6 0x19fa6ffc07f08c9))))) (q (q (q (q (w 0xff41624e01864a 0x50c09e8903113e 0xb1632086450a1a 0x325a701c54311e9) (w 0x204c3c6863f0c8a 0x188c34e88111396 0xdc4b48df711aa 0x1bd43724c9792ca)) (q (w 0x37dc2cf86410c8a 0x325e64b83e5006e 0x16942d385451769 0x4dc0a087049bef) (w 0x1e3464b840c9c0b 0x2354311869d1026 0x325e4b2803712d2 0x325c51ac5711469))) (q (q (w 0x1a74409878d081a 0xdc4b488d50c46 0x259446a832512ca 0xdc3498968992f) (w 0x2e644ad4e0791da 0xdc4b485ff0c12 0x37c24adcc9712ca 0x10c42854b999a26)) (q (w 0x20244c482c49a27 0x25a44318c971732 0x1bbc68742c5806e 0x25b44a282c5126e) (w 0x37cc49b42c59852 0x30a619084069733 0xb4433b4d0f8792 0x272c5374df18cfa)))) (q (q (q (w 0x259434e8e099022 0x256c01b8969058a 0x25a45a5869c92b7 0x2d2e4318143006e) (w 0x325c2ff861513ad 0x275e01b896912ca 0x240c4eb8b4b1731 0x380c204495b92b6)) (q (w 0xb1431f86450b4a 0x204c3c6895b12da 0x25a434e88111396 0x25a434789d7006e) (w 0x123433b42c5806e 0x2d2e210845c92b7 0x25144b686ef1015 0x50c02083689017))) (q (q (w 0x18e460c8a769733 0x15dc4b28863123a 0x325e00d82c50ae6 0x150c2a688810da1) (w 0x18fc32284d50b52 0x5fc5cc8c969c07 0x3794481814302f6 0x204c3968779058a)) (q (w 0x1a7440889cb1c06 0x202c431803712d2 0x1b42162c96512da 0x37cc20483b9171a) (w 0x240c4b2863f0c8a 0x1e3416289371bb2 0x1a7440889cb1026 0x202c4b6803712d2)))))) (q (q (q (q (q (w 0xdc4b486211c0e 0xdc4b4868f12ca 0x202e4a28529058b 0x379a431ca19080d) (w 0xf94375859d160a 0x11f423c86410c8a 0x141c01b8969058a 0x259223cc80b0b3e)) (q (w 0x204c3c6840d064a 0x235401b89690d3a 0x13bc50e447988f2 0x191454b8dd10d1a) (w 0xcdc16283870c86 0xdc4b48de708f2 0x11f60468ddc88f3 0x1b442a18a350b49))) (q (q (w 0x18fc3228be70772 0x25a434e88111396 0x1034192880b006e 0x1a74409878d064a) (w 0x19064b2803712d2 0x27d436885471101 0x169c2d284cf0a86 0x247431f86390c8a)) (q (w 0x27d2321c80b1c06 0x190c440c5770ae6 0x1024179832107ce 0x1e3448e863917ce) (w 0x20444e58e031026 0x25a423c89030d3a 0xd7231cc80b006e 0x2d46f082250f02)))) (q (q (q (w 0x150c2d484c901ba 0x23c31c83b90da2 0x2354420838d0432 0x18fc322864115e2) (w 0x272c47682c5057e 0x227c40787ff1022 0x1a7440987791192 0xdc4b484791206)) (q (w 0x25a44b28de31016 0x5345484225806e 0x25a43498224857f 0x247c34e4037806e) (w 0x24dc29082c4844b 0xb5c33f4037806e 0xde4eb8036858b 0xb5e25884a90cf9))) (q (q (w 0x258223cc58d1a09 0x18e64a0887d1a76 0xa4c14b82f104d5 0x1e603c82968c7f) (w 0x258a320c2b504d5 0xca433f46438cee 0x23cc23c88e48c8b 0xa423c0c8dd111a)) (q (w 0xc945e1480b8476 0x227e68c87589083 0x23564828b051141 0xa5a476c27f0bf1) (w 0x2422481c01b0046 0x289248ec8690706 0x1aa447d88730dde 0x129c2578676923f))))) (q (q (q (q (w 0x8ac1e08348895f 0x251605a8062926f 0x23f449f84791131 0xfa41f7875892cb) (w 0x11b43a4826a92d3 0x292a4b6c433086e 0x1b2c48286591426 0x22824ebc0370d52)) (q (w 0x122c33f4a199806 0x143a245cbb508da 0xee45dd4a1d828e 0x54c0ae87d0946b) (w 0xcdc5b68ac716f6 0x21a44ab8909123a 0x22ca54bc03711e6 0x51c1b348b38cda))) (q (q (w 0x341632c824e992f 0xb1a69dc1b70811 0xdc52d42c7806e 0x11fe01b847e94b7) (w 0x20da530c03714c1 0xdc52f4837806e 0x2ace01b8ab294bf 0x2822526c0371499)) (q (w 0xdc5094a09806e 0x294601b8a509427 0x2e0a5cac0371729 0xdc5bd4b83806e) (w 0x246601b891896f7 0x42006c0370019 0xdc0094011806e 0x31ae01b8c6a8027)))) (q (q (q (w 0x3192553c037154d 0xdc4554c65806e 0x33de01b8cf69157 0x36026c4c0371b11) (w 0xdc62b4d81806e 0x340601b8d0098af 0x36fa536c03714d9 0xdc6d94dbf806e)) (q (w 0xde01b8a9e9b67 0x19fa54fc2d50475 0xc6633b86690632 0x20526e8c1510fa1) (w 0x5a41be4dd9801a 0xcdc1c183569bbb 0xfac3ae4de191f6 0x37965b78dbe9bc7))) (q (q (w 0x1b442508db10cbd 0x4c3f84de783b6 0x4c3e84df3801a 0xf6c3548de69c07) (w 0x382e08e82131c0f 0x1172706c4310a1d 0x3762254c4ad0952 0x1f126ecc0130022)) (q (w 0xb1a707c00d0026 0xce44964e1187fe 0x3046be820e9c27 0x30346a240c182ae) (w 0x351604e8038981b 0x380a696c62b1a59 0x1d726bec00d0022 0x21ba701c3bb0782))))))) (q (q (q (q (q (q (w 0x10e42874e158796 0x38661ff8a4a9c2f 0x345270dcd8f041d 0xffc3744d1587fe) (w 0x37963548de49c3b 0x1b4405180a50cbd 0xffc6044e1f83b6 0x388668a8b949813)) (q (w 0x20aa711c14d1c2d 0x20b2712c2130432 0x3896712886b043a 0x34b2713c3bf0449) (w 0x284c6574e29848a 0x297c19680d4995f 0x2740e981db03f6 0x38b605d80d49c57))) (q (q (w 0x38be3778a5f1371 0x3622033c06702fd 0x5744fe4e3187f6 0x38ce0cb82c693fb) (w 0x297c0ed81d50146 0xfd423b8b7e9c6b 0x1cec11b4b7f9b1e 0x358e6b180129c6f)) (q (w 0x222a0a4c1491c2d 0x385e46d88c508f2 0xb1a6dbc2451b6d 0x387a1f9c3f907e6) (w 0xd5c1ae8685048a 0x13042ce4e1f87b6 0x277271cca4b15de 0x340452f86dd0176)))) (q (q (q (w 0x18a71dc21303aa 0x5271ec26f017e 0x5600680130022 0x24fa71fc2e10da5) (w 0x3402720c8e51122 0x29443674d01832a 0x20f419a88169c87 0x205e043808f011a)) (q (w 0x39162c9859b1b4d 0xd92723c33f1a9d 0x39263348bb307d6 0x37ca707c0111c1d) (w 0x2d441634df38022 0xbe41344b5194be 0x39365c28c971c97 0x8f4056868513c9))) (q (q (w 0xd740ed83571c3e 0x9cc6ee49819302 0x34060a88d0093cb 0x377613780870551) (w 0x201a3a4c74904d1 0xaba70fc16302d2 0x23ea727c2770c56 0x28445284e419c82)) (q (w 0xfcc54982c69ca3 0x395617282c69ca7 0x24a272bc48508b9 0x17e272cc16902c6) (w 0x396e31688ad915a 0x228a72ecab70cf9 0x2dea72fcb050af2 0x363c1064e61915e))))) (q (q (q (q (w 0x399637689b89cc7 0x1a9a733cdc90561 0x1f944884e698c5a 0x9044cc4e6b8f72) (w 0x5440ab89289cdb 0x137c27088569cdf 0xb1c53f8b4c89c3 0x1c263848d02969b)) (q (w 0x16ea738c58b10ad 0x163448686cb092a 0x215a739c6a90dde 0x2b7c4af4e758b26) (w 0x39e632c82c69cef 0x347c5ac8999058d 0xabc15982ff14a2 0xd7470c8a509a3f))) (q (q (w 0x2b9621b8ae49c33 0x32ca73dc9c515bd 0x1f4273ec62d0cda 0x226273fc08d010e) (w 0xd72740c7cf02a2 0x24b2741c11d1566 0x38661ae83d31c32 0x327a742c78d1009)) (q (w 0x91468f4c9f89d2 0x2b7c4e28a769a3f 0x3a261f283669d0f 0xb1a745c6ed142d) (w 0xd5c1ae8339047a 0x340a747cab31d1b 0x98c2f14e918862 0x193c6e945e38cce)))) (q (q (q (w 0x374e5aa8e5a8c9f 0x1ff403d8a3d16b9 0x3a56742840c9d27 0x1ec1948ad502fd) (w 0x3a5e18d840c95ab 0x1baa4ddc9bb14ed 0x215c2cd8e998ce2 0x5fa74dc68b1582)) (q (w 0x26247484c5d98ba 0x3a760a189929d23 0x1c8a74fc79f08c5 0x162442b4ea19bda) (w 0xce41634ea38b06 0x39d62cd8e749d4b 0x31dc1f288e115bd 0x3a9e036817c91c3))) (q (q (w 0x1baa6e8c1571ba1 0x36a2754c20f1b1e 0x1dac3fe4eab8872 0x3ab613a8e5a8ed7) (w 0x266a757caa9058d 0x9d46a7837d0db6 0x39ae73589769a9f 0x353a59ccb390831)) (q (w 0xf9c6f74eb18c5a 0x11f6109847c9bdf 0x3ace0b181690fa1 0x168e26b85a312ed) (w 0x338a75ac1570fb9 0x16a2671c677083e 0x34e44b44eb789ba 0x2a4e1fb8a929a73)))))) (q (q (q (q (q (w 0x281275cca9112d1 0xdfa75dc07b0652 0x54c1bd4ebd87f2 0x26be6ad89ae9d7f) (w 0x39a26adc19903a5 0x15e42a84ec18712 0x3b163a28dba9d87 0x10f621f843d1b51)) (q (w 0x215a6d4c3290819 0xb1a763c6d10cae 0x36a2764c32f065a 0x103a765c4dd139e) (w 0xfac4364ecd8642 0x2bd42fe486d87ce 0x33261948cc89d9f 0x2bba6f1c3e71bc5))) (q (q (w 0x38ba768c66d07fe 0x19644e94e2f8aca 0x3b5600e83489da7 0x15e445185711805) (w 0x3b6626c84629daf 0x5ea76dc3b914e5 0x166c6f94edd827a 0x10c44c34edf8b26)) (q (w 0x3b8e52f86ce9dc3 0x2ade33b8ab70b4d 0x17d412a84310df1 0x130452546f98bee) (w 0x3b9635486e50983 0x279a3a5c74b1929 0x9545974ee78ffe 0x14d46ec4ee98862)))) (q (q (q (w 0x29447698b949dd7 0xb1a769ca4b07fe 0x34142eb4eed817e 0x185c4b74d058ba6) (w 0x2d946624eef92aa 0x331633685f696cb 0x3bc6468862312b9 0xd226bbcd7706d1)) (q (w 0x18244a647698ed2 0xdc6624ef392a6 0xe5450a4cc5858e 0x3bde73a8c029deb) (w 0x384277cc009049d 0x15944ec4e1187ee 0x3bf63368d809df7 0x222a77fc3f515dd))) (q (q (w 0x15c42bc8f019806 0x35c18183309e07 0xfcc23f433181be 0x15c42bc8a1888ff) (w 0x164c2cd8c8c9433 0x1ab473c4f059806 0x3c1e7228c029cf3 0x3c2632b856d0d95)) (q (w 0x1b3a785c5931c1d 0x31dc77284e91dd6 0x103420783e50772 0x1ac0bf4eeb8d52) (w 0x3c3e03f8c889e1b 0x297c3678e790da5 0x39e67728efe8da7 0x3af277fc4d71e1d))))) (q (q (q (q (w 0x1fc5024ebd84f6 0x196471f8998940b 0x2f0c4f589589c7f 0xc6c70149eb8c7a) (w 0x3c4e6c287229e23 0x6c4818a891749 0x15962b286d29513 0x25a278ac66d1679)) (q (w 0x34661f683ef1a32 0x2c1a6fdc6651bf5 0x386e1fe81591c36 0x2b3a4e7c9cf081d) (w 0x14243a64acf8236 0x135c1928acd1e1e 0x2fc1888ece9e2f 0xcc38f4ecf8186))) (q (q (w 0x36f619b8dbc8e3f 0x29724fec38713f9 0x166c5864a5d870e 0x21063118840961b) (w 0x3ac25a6cab31699 0x11e47834eb18712 0x384e19b8e129e0f 0x3792060c00f0181)) (q (w 0x18ec3274de58576 0x16ae31d85aa8c9f 0x37ea21ec4150879 0xc247674dfb8c7a) (w 0xbde13182f69d9f 0x39324c0c3db1301 0x10e44b640038006 0x39363428e9a92db)))) (q (q (q (w 0x329a245c4130915 0x14142e88d090012 0xd5c34286d10d16 0xf6c095835d0ad6) (w 0x244630289109a13 0x3402060c4770181 0x10544b6410f821e 0x25b61ff8e4c882b)) (q (w 0x38aa245cbc30915 0x1fc61a4bc3842a 0x292c4598d889a03 0x268e03f89a29c57) (w 0x2e0c509865918e1 0x1bb45b88ced18ca 0x1c8a676c337070a 0x3b4c4964e4d94b2))) (q (q (w 0x3c663a98a449d37 0x17543ff8bad0bed 0x209c114872904aa 0x18a42de8d010302) (w 0x3406192862500fe 0x257278dcb8f0fbd 0x214a78ec6250c26 0x60278fc3930712)) (q (w 0x1e0c2024f2180f6 0x3c8e3388856880b 0x39c2792c68506fd 0x26c2474e718b0a) (w 0x123e60888d88137 0x2da61f98b691ca5 0x3bda608c2551ae9 0x294269bc6a91a6e)))))))))) (q (q (q (q (q (q (w 0x394e4ec89bd1dfa 0xd544e98b371ca9 0x2cde1c18b711706 0x19a25b8c60d0521) (w 0x37b44af4ddb9bb6 0x3c9e0cc820a9cab 0x169a59bc337166d 0x1bb474d4cc19982)) (q (w 0x2d3473a8e1c9d37 0x13745428da89e53 0x166c1ff8e98950b 0x3cae6f1840c9d33) (w 0xcdc6de8ac71cc1 0x28043754e618706 0x18a43358cb29e5b 0x10dc3844f2f8b7a))) (q (q (w 0x137c2dd4f3184ba 0x10346c2878289bf 0x3cd65cc817e9e67 0x1e1c79bc98d0e4e) (w 0xc6c3af4f398f06 0x29447464f3b8642 0x182430888d69e7b 0x233431189469e7f)) (q (w 0x33663138cd89e83 0x5641c3868906f1 0x29445ec82c69e87 0x180e3018ef297b3) (w 0x3232779c33d1989 0x1a644aa4f458b06 0x239a7a4c8f11e8f 0x23927a5c8c30c3e)))) (q (q (q (w 0x21427a6c8f10a4e 0x13bc58f4f4f9466 0x3d4634c88ce963f 0x3d4e03f82311869) (w 0x3d5e30c8f55864a 0x22627acc69912a5 0x3c3c2b885791806 0x3d5e7ab8f5b89ae)) (q (w 0x1bb44aa8bcd1ea5 0x3d4e7ac83251eae 0x19dc2b386471351 0x3b942c986631c1e) (w 0x222c1fe8c030dca 0x1f6439687ff1dba 0x3c027aec6a90fbe 0x3d742d38cdb0ae2))) (q (q (w 0x135c30b8f018dda 0x3d4c46c88cf11ae 0x1ca43318cbe9ea7 0x10c40c082550bf6) (w 0x2b3403f84d7104e 0x23bc4618f4b064a 0x3bec4424cbf9ea6 0x251a7a5c3b90786)) (q (w 0x3d764b78f538a4e 0x1a644aa8527127d 0x3d8629388cc9ebf 0x32fe65f8f5f1e99) (w 0x3d643768f551eb5 0x3c027aacf470bfe 0x3d5446c88d709ae 0x1aa45dd4f018bfe))))) (q (q (q (q (w 0x1ca439687ff0fbe 0x135c78b81810772 0x23bc461832500fe 0x13a2780c5ff1e02) (w 0x21e47688f0714be 0x3d7a783c6ed112e 0x32fc7808f4d1e02 0x27d2581cb031e9e)) (q (w 0x151c502839f062e 0x38fc44183b9058e 0x132c2a186d30d9e 0x286478785a51b0e) (w 0x24dc55e86a91e2a 0x1c943968a0b0fbe 0x258c482807f0302 0x18a42de86b51246))) (q (q (w 0x2b3477488268da7 0x1b4e3698cbf864a 0x3d72634c43118d1 0x1b4e58186d31a02) (w 0x1052680c4ed14c9 0x371c7878cd10a62 0x2b3426b882714ee 0x1f7c4b783250c4a)) (q (w 0x1ca4396879f0ffe 0x10564b3807f0302 0x1cac3c58f4b081d 0x25244b78325091e) (w 0x383a20ac6d3082a 0x383a247c5590ace 0x38fc32b82c71a02 0x3cbc376848f0d96)))) (q (q (q (w 0x231431486a91e2a 0x2c0c2de841511b2 0x239465f88ee882b 0x105447888c30a4e) (w 0x15c463b44159606 0x10342d386d387ca 0x200c65fc78d1396 0x135c331867d100a)) (q (w 0x33c4192862519a3 0x213c293885b10ca 0x1056581841510ce 0x5ea581ce5d0b4d) (w 0x4f42d3897d92fa 0x304c0c04d018af2 0x3ba603f86271cbb 0x26a2780c69311b9))) (q (q (w 0x105247bc6a911ee 0x3c3e20a8cd71dd2 0x212278bc6270d39 0x1a4c42847e38fc6) (w 0x3d3613d82c69e97 0x3d3e2ac85671af1 0x105620a8f0f1e95 0x3c3e2048f110819)) (q (w 0x3c4604e812903b5 0x17627aac0bd041d 0x3b5a7adc657084e 0x17c4e44f5d9d82) (w 0x1dfa756c62d1d5a 0x34dc45142b98572 0x1dfe7ae8ec10aa2 0x34de2ac856710ad)))))) (q (q (q (w 0x228c1f98ef306fd 0x350413a8131027a 0x18ac6b68e6d0862 0x1dfc37689550b7a) (w 0x3bda779c4150d32 0x255445185bd1eb6 0x3d7476086990aa2 0xb1a2a8c3490452)) (q (w 0xddc1d28ef78602 0xaac75682dd0d12 0x9d431683891d62 0x25542de8dca9ebf) (w 0x15443628f5f0d32 0x3bcc1dc83490452 0x21322a8c4150a0e 0xba416383df042a))) (q (w 0x21141bf833d116e 0x103c20480c907ca 0x150c264877f0772 0x169c45180650262) (w 0x3b740c0817b0b4a 0x32613a8f5d1d82 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1491011),(3,19949194611137382822494212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(20,421967749342159459622661945971799740268548),(27,1040433780048076967),(34,10551960982613777399815),(43,122607224676495),(44,113260906135695),(51,1261021641035620359),(60,89464347790445215033270289),(74,92369178460297),(75,11879645328),(77,578524555094182224912445523076310490021892),(88,8191075032088661450767),(96,67103020661321796974485639),(100,263426904241524084568240306246571062686295870381694996),(117,8191075032088595030158),(122,193520556802065),(124,116010960257179),(135,67103500276667713489936531),(164,188022327074823),(167,212945636025492529259076435972),(170,689133764974657566),(175,85838345315539249942134796),(185,963857191877664901),(195,1585335794821365789),(205,9224371956933029240979),(214,981886983952621719),(244,10551960978765486694414),(248,67405731857672160349945996),(255,67405731727066671241920652),(274,66527433310268),(275,548888),(278,10920940921525658525704),(282,10773132750418941878276),(283,10773348923201055662084),(284,10773348927599102173188),(285,10773348927599370608644),(300,2150190453584585897409895756611588),(307,10846928735012546469894),(308,10847144907794660253702),(309,10847144912193109417990),(326,10330397380201695879190),(327,11843025890646184722440),(334,9187550532977523703905),(335,3210048754887929675798),(348,32038858770779428822024222),(351,119989097627488584571437060),(353,846777897163571353),(354,111225344837124888237309997),(355,12483674284),(363,13577312602189103489072),(364,126034501461787381667758092),(378,10551960975468025602070),(379,13208337187765825708079),(396,7464832940408710983637451789680681),(399,175925887344657),(408,62870489056614781230874760),(409,15034097808),(410,1031423831812808851),(419,1441181021038223381),(433,279253416688271382),(438,3579060207451390656543),(439,136904701436071),(456,59485062437010571816014483202435497988),(474,124258908332187),(487,307041168527758110209454997532),(505,105015642783903),(506,131407076245678),(514,226503556562992),(517,1441214007326769169),(520,16913375373),(522,626467481986069718775355588628),(523,108311694327940),(524,109411205955716),(525,116008275722372),(526,124804368744580),(530,1459221259950268420),(535,125358017388676),(542,262474421489161483201370275844),(545,8191322758109539254407),(548,126458200178887),(549,1153058409375260853),(550,126457663250566),(551,126458200121478),(555,138003474841748),(566,15053020595190753755202),(568,112709740839044),(570,113809252466820),(572,139103321907359),(573,120406322233476),(574,55616823417928518548504709),(575,8523224525002106986646),(581,8276134276314787336632057165553712),(583,1139532215585407016),(588,1153060606586691772),(596,1477237858758156356),(597,13209454081026391023695),(599,13577312604388730724423),(608,1153060608868475070),(623,77379554490089513927573649),(624,9150598490336890331256),(627,13208364209366676987945),(628,139104932700348),(632,1139531116677685405),(637,137454121533589),(649,1400671166997774358),(652,14966907031),(657,4169401060401426366472),(658,1116994424628510761),(670,262472305979671133941301526556),(680,28136727877338812075809156189497830545672359845908),(690,9445872502354197463197),(702,1540281106178498585),(703,122407650373614628820762655),(721,4169428084752600760407),(725,279807395833728110513388732462),(735,15436906723),(753,13208377720715449131055),(759,619042261483807790925434208406),(760,13577312605488242360361),(769,126459139006569),(781,15301812329),(793,8781650096413811916950),(796,77379738772829882695811100),(799,6004321182859828938078344638955526),(800,10847144912193042309126),(801,13577299093590050144336),(802,13577312604388730732561),(806,202866808307799),(807,309519165997544756919495245870),(810,13429788191944442740780),(815,130307430383788),(816,138554371571884),(820,1648378493358686254),(825,100067639189659),(848,8412530502476195242009),(867,77682818845547915690410132),(873,139104931799103),(874,1157556511042060466),(891,1751936540138848260),(892,71939646596776401702412310),(893,1769950938648330244),(894,991299),(895,1121500773102297238),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,7748447747163028619411),(900,31435871731111196889497625),(901,235852828254300),(902,11843318661460032880688),(903,126457663250575),(905,3318029),(906,3318031),(907,3350799),(908,3481873),(909,3547409),(910,3252501),(911,108313439338637),(912,307042076661112988414421516332),(915,3449113),(917,3514649),(918,3547417),(919,3318043),(920,3416349),(921,3514653),(922,3547421),(923,2547999),(924,3547423),(926,3252517),(928,3350821),(930,3252519),(932,15089896044747857125382),(933,591805464999363113123472277638),(934,270242367599198228),(935,175930249445405),(937,3547433),(938,1769972931565568044),(939,14352044320389790793794),(940,1783483730447679532),(941,14499618272979467206722),(942,1819512527466643500),(943,1842030525603495980),(944,12876304794493026664514),(948,1265544484197007380),(949,3023157),(951,3547445),(952,176473294159880),(953,3449143),(956,3547447),(957,67102393472023290447011975),(960,6641386365669414961182),(966,3547457),(967,3187055),(969,3252549),(970,3318085),(974,3023177),(975,3481929),(976,3514697),(978,14942340130748496445506),(979,126034501605920164077404172),(980,14610298737421724516418),(981,3285359),(982,3318109),(983,3318111),(984,968389374981496855),(985,80273342496875),(986,194073801728008),(987,3449175),(989,1044961022799282309),(993,2515281262251981717995589676318748),(994,756685010740740136),(996,262472003637517751443241058334),(999,1026900988382969956),(1000,1134987379439861884),(1005,23689920560),(1006,80273342496880),(1008,3416421),(1009,77380587633840835350724632),(1010,3481959),(1014,963850593599782998),(1016,819735405523927094),(1017,1035908187637710950),(1023,3481969),(1024,684627416702812184),(1027,1008886589873487968),(1029,49187358565167906820731697376048496644),(1030,12138466566639385706544),(1034,810728206269186100),(1035,6678482547141717557264),(1037,3121473),(1038,508966136084504593),(1043,4169180355983011160084),(1047,136904768757944),(1050,1585320401323089951),(1051,76171514145718916993065096),(1056,1657391190910001193),(1062,62870599741582824055120008),(1066,1121500773102297223),(1067,1117012568181407864),(1073,544992733677715504),(1078,262463237929061735117369688068),(1082,14942159953224739758086),(1088,2150175607069896720337866884235308),(1092,1657393389933207569),(1096,1031424932129874068),(1097,391847256468676633),(1103,262474118076966323544475885574),(1107,1130504673687732372),(1108,83572547723273),(1109,1139547609687842997),(1110,8560329705974331129990),(1111,9150409303414520447096),(1112,71637267518359673010102420),(1113,1139537714419056815),(1114,1153058409375260841),(1116,1265559328744988697),(1117,1540278906014343187),(1118,1540287703248216083),(1119,423386195406536724),(1120,1396149423549374502),(1124,170430141227039),(1130,815235652710219806),(1136,76473745569029750620872726),(1142,8560329705973257527431),(1146,1139548160517701693),(1147,140754468700333),(1153,10920940892388331790341),(1158,9445872513899271258316),(1160,1612349146651205719),(1162,13577880060690827116624),(1164,828762948696899734),(1165,1130540411641463015),(1166,9297992278594801811480),(1167,9334872255941459755036),(1168,207264250781766),(1170,1035926876180766772),(1172,1116972980930379896),(1174,9445872498503289585822),(1179,1387137825308483604),(1186,59847953106111429574983815),(1192,3210012718392718598152),(1197,111225344864159682288812109),(1202,9335079376994097872926),(1204,1783483730783207455),(1206,614084757932705243579309858936),(1210,175925887426591),(1211,188023401332823),(1212,1139547059998621724),(1213,76473782579684608089497653),(1214,194065480204308),(1215,855785096552554646),(1216,626464157587698287280706003092),(1217,3468379737509561810952),(1218,3800466176179530096665),(1219,12618009843414641926169),(1220,3383639),(1221,125356406186036),(1222,3383607),(1223,2287643984011888607240),(1224,154485544902678),(1225,279253415144636436),(1226,3416445),(1227,3121505),(1228,9335097462319832473764),(1229,1071984270166614182),(1230,1261055728110739476),(1231,8744707058774215925929),(1232,544759509646406076895413289100),(1233,10330568524684251570196),(1234,1026940575633997924),(1235,423386198426705951),(1236,140754468831452),(1237,56826191963905616159858828),(1238,188029844250711),(1239,47833453879327),(1240,139104932954332),(1241,8707854093673298853940),(1242,2629929),(1243,7674552683927042113669),(1244,140754468700348),(1245,170981642215516),(1246,1139534415548293293),(1247,3800484194429417340950),(1248,828762947891486870),(1249,828762948696793238),(1250,2892119),(1251,508960090515759174),(1252,8560329705973257527465),(1253,3514721),(1254,2892097),(1255,436900846270644272),(1256,3579091732649252192304),(1257,140754468831420),(1258,828762948898119830),(1259,77380587539283939437707318),(1260,139103322210492),(1261,32989040074774),(1262,57429843203460139597349006),(1263,4169432588352093732872),(1264,84122639171612),(1265,67101249760377172994998414),(1266,7010591510957722427527),(1267,13577312605488242499632),(1268,756688860037414952),(1269,8486011239495138730032),(1270,819739254820618292),(1271,1116976830227611700),(1272,84122639663156),(1273,226505905651792),(1274,262470492037476332793191841836),(1275,846777897163399315),(1276,103366442524819),(1277,21476286524),(1278,855784545856987271),(1279,9445872513898734067869),(1280,21476401200),(1281,846777897297813652),(1282,270242368672964628),(1283,833250047327371304),(1284,105015844151461),(1285,3416373),(1286,140754468380829),(1287,8781695141206178586793),(1288,7010591510958125162646),(1289,12819292332),(1290,139104932921528),(1291,1153058409375244457),(1292,77380587332057875184607319),(1293,3383655),(1294,1540278906014588947),(1295,9335052421375286984858),(1296,16980385980),(1297,70126220762169645747732615),(1298,9445872513899069612189),(1299,125354527137816),(1300,1121498015665127448),(1301,138548666081304),(1302,27649359932),(1303,828761849185247365),(1304,828762948898160788),(1305,125354526547992),(1306,61151627840759837453125275979012874288),(1307,3023129),(1308,1477288986652835910),(1309,139103389237426),(1310,3449161),(1311,20856405592772658119983110),(1312,3837359667078345834504),(1313,3837359668177857462280),(1314,10920940892388331929625),(1315,140754468847838),(1316,1540282755445891091),(1317,140754468716734),(1318,9298203974172413624516),(1319,9335097462319832735908),(1320,139100905971886),(1321,3449129),(1322,115461875466333),(1323,8560320698774472663204),(1324,227052842434582),(1325,9298203974172413624453),(1326,8560113501852780404871),(1327,139100905914525),(1328,6789226077373397647508),(1329,13577871053491706593328),(1330,1126024165750956215),(1331,1017933926738911415),(1332,3514711),(1333,2810167),(1334,9187334333253415149718),(1335,193521630584926),(1336,23689936956),(1337,436900847075967036),(1338,436900847076171846),(1339,193521630584924),(1340,188572754493532),(1341,1044961022799282285),(1342,207262103035926),(1343,16845750444),(1344,10920981455571303841800),(1345,4169401048307872350216),(1346,508960090381336593),(1347,270242367599198216),(1348,279805884528780543951089344517),(1349,31435023104310517017395208),(1350,436899746759032880),(1351,153941761531912),(1352,1787965337157812228),(1353,8191196629828961018006),(1354,153941761531924),(1355,76167787430468789033402392),(1356,846777897297813668),(1357,10920981424784978264089),(1358,153934379556886),(1359,10773389486384832880644),(1360,12101573072442370629640),(1361,12101573072442370629657),(1362,1121496924677243028),(1363,828761849185288349),(1364,130856783405215),(1365,124258908332179),(1366,12101573076292473503812),(1367,12101532525202183102489),(1368,15301681193),(1369,103915996954781),(1370,756658069148213257),(1371,34156213174255431157792848),(1372,34156139369260889183748144),(1373,1157562008733712484),(1374,141303955292272),(1375,75566055071195379098968221),(1376,990912328638914717),(1377,574474002033391384641664237702),(1378,756695457309204614),(1379,828761849185280148),(1380,180871340670984),(1381,138004615635100),(1382,4169401048307872243732),(1383,66497856775238581711151237),(1384,270242368672964630),(1385,1121499673590669476),(1386,508940844431228945),(1387,92368640614409),(1388,3579082725447514095624),(1389,93695551328666361425813529),(1390,4169401061505099153430),(1391,188023401275414),(1392,3481897),(1393,163279154626568),(1394,463918594066161684),(1395,1261038134985170951),(1396,2629913),(1397,12101573076290661130248),(1398,1396163716931960863),(1399,140754468847806),(1400,7464798320405253631385951831597073),(1401,6715326459403781218327),(1402,117661570228358),(1403,62870046267194771252543621),(1404,1067457027616506011),(1405,153933305774085),(1406,9334903777291634155541),(1407,67707446749699107198189704),(1408,66497856833786476647055505),(1409,34156213156237184156172336),(1410,100617461948569),(1411,1126030763625996447),(1412,138550679355445),(1413,66497856775239681491239059),(1414,932341340871843994),(1415,62870636653085369849487502),(1416,1071983720074371111),(1417,62870636662092569238446216),(1418,3468379737510635577366),(1419,3579091736498750930966),(1420,1261037034399776787),(1421,138553766936629),(1422,137454121574547),(1423,6567757048903082606739),(1424,100615985537171),(1425,66499000599473590939918484),(1426,1135011022027194523),(1427,436899746759016496),(1428,175925887311889),(1429,76169374120719644240347284),(1430,1044962122512515238),(1431,1121523316177813670),(1432,66497856833787026402869393),(1433,131407143190700),(1434,1153058958661370015),(1435,77380587534758896716808345),(1436,7342632904285098229892),(1437,34156213174255431560249392),(1438,8781695141208258961583),(1439,13208945174268497936422),(1440,828762948695810071),(1441,109413554888838),(1442,98966516506685),(1443,8523251547150365376687),(1444,139104060448988),(1445,12101532542245418934342),(1446,815247201609703581),(1447,846777897163235461),(1448,626464157218722868461999202452),(1449,117655261208647),(1450,1044962122310688903),(1451,140753462124734),(1452,1022420481855627428),(1453,12101951378660031537177),(1454,12101573076290526912520),(1455,1022418282630906004),(1456,1067447680156934276),(1457,12101532530699741241361),(1458,125355600846953),(1459,819742001116930071),(1460,549700692145356836058130727057),(1461,1135011021691650204),(1462,8449437547608159715461),(1463,1076461478293684399),(1464,89464680079540369936924708),(1465,828762948898250902),(1466,137453853196399),(1467,9664077865),(1468,16913301625),(1469,828762948898226326),(1470,66497856797758229383905413),(1471,39715351877986009869311789911239737490),(1472,97318457376933),(1473,9445872480361213518005),(1474,1396163716931960851),(1475,9187528014424328405016),(1476,83572548050968),(1477,74962182484208473156288614),(1478,193528878473313),(1479,29059702832),(1480,1612345298226176038),(1481,1130533264211607716),(1482,1153043562075881631),(1483,15302295673),(1484,11437373169105750794247),(1485,9150296695275450998807),(1486,76473782579620835676889141),(1487,21476384816),(1488,7047444454062500708488),(1489,846777897163571333),(1490,12101573076292473487368),(1491,138553767673942),(1492,968389381894357087),(1493,13577880060690827116592),(1494,13577880128860883583024),(1495,633901773084911518939671339176),(1496,14647012062339038109700),(1497,1648378493358686247),(1498,123314603042287727034376258),(1499,1139540462862303411),(1500,1261023840260128773),(1501,61151627840759840220177423281523654704),(1502,1585320401323122719),(1503,1153058959533662367),(1504,175929444237353),(1505,42041297915282561720822145164371886213),(1506,15906668685),(1507,7932901679850289528979),(1508,968373436358566035),(1509,1396149973036507155),(1510,1117018059497611305),(1511,14315123789751604518916),(1512,130307430523052),(1513,9150589481488167305336),(1514,125358687887446),(1515,61150491679154695724429164440912732168),(1516,9445872497403442348204),(1517,13208337187766832390185),(1518,7464798320405253933127126865420336),(1519,53198639737299335484866695),(1520,125358687854678),(1521,8412539555860442194052),(1522,9445872512798282973304),(1523,66527433293872),(1524,53199119357155448965939336),(1525,1585329197751697485),(1526,1657386792460812368),(1527,111225344855152483168288847),(1528,1396149973036556313),(1529,15975303740284385574934),(1530,569517103203430547493825347719),(1531,1044962120431952038),(1532,68916889231285583149793437),(1533,544758600885731275451612209160),(1534,9150553421901131186296),(1535,136354743689336),(1536,74960337607122626161082516),(1537,1153060607727427743),(1538,1139542110049312935),(1539,9298127387684947132540),(1540,1126026915335233695),(1541,74960337607122625355743269),(1542,886453928013460628651850924055),(1543,15680241429891399680048),(1544,11806740463772523429927),(1545,18858582120),(1546,1135029716073283614),(1547,1589822351347335190),(1548,168797668150216573936684183442075429158916),(1549,120960709066900),(1550,12101532530699875459097),(1551,19949194611138482535448580),(1552,140754468454511),(1553,175930249535519),(1554,12101532540045589946385),(1555,15301812336),(1556,1441214007326769197),(1557,8523413684433733386406),(1558,9298285049410932687038),(1559,120960708673605),(1560,9297974246605583335548),(1561,4464580466589988847624),(1562,31433842382078812268691464),(1563,8120721449),(1564,990910128676315293),(1565,103911969849392),(1566,1396146123605008409),(1567,66800715437450194964250757),(1568,855784546460033047),(1569,194065480204296),(1570,1819512527466668073),(1571,981902380337037398),(1572,3837202016899514548249),(1573,31434100668027089981849608),(1574,130857119236286),(1575,122060220711062),(1576,122060220317767),(1577,279256163923705876),(1578,9335169515514481582200),(1579,9335115471767049961629),(1580,235851754471504),(1581,31133566412661804285370376),(1582,3837283092686849622024),(1583,12101532542244747280389),(1584,227053312335894),(1585,15680200863405396230152),(1586,9335174022960856342696),(1587,7895918079571503816727),(1588,1477290092405784584),(1589,1026940575633998021),(1590,2941239),(1591,12913148744694349021214),(1592,139104932954300),(1593,31433842382079911780335624),(1594,12987985065750416711748),(1595,139104932839614),(1596,2292169806060729590862042806558728),(1597,1126021966526472382),(1598,123159329734855),(1599,1585335794821480477),(1600,1130504673687797908),(1601,999917328870326343),(1602,999917328869679127),(1603,154487894032464),(1604,3579091732646768836616),(1605,99515802632220),(1606,119860593524848),(1607,34088887443478),(1608,139104932970718),(1609,1026900988382969981),(1610,70126220951332925597876358),(1611,1396163717401862163),(1612,1153058958997176526),(1613,16912351333),(1614,16913301616),(1615,1139547610224754860),(1616,66498484090639526938181777),(1617,153933305790471),(1618,170427993546777),(1619,130307430326404),(1620,170431214968879),(1621,8053768216),(1622,1585320400517718047),(1623,6789226075725204127913),(1624,9187550532977523704007),(1625,1121527164670107874),(1626,131407277514886),(1627,3088737),(1628,193520556818449),(1629,828762947890700311),(1630,188031454339142),(1631,130882048419246452389838896),(1632,436900846740570134),(1633,436900847076171798),(1634,8560329705972452130985),(1635,227056064118871),(1636,13577312604388730871825),(1637,4169450606599229636625),(1638,196820165517391),(1639,34156213156237184021954608),(1640,76473745645596442985504816),(1641,9335178527112722612397),(1642,13614192579538177277990),(1643,98967321780264),(1644,11275280489),(1645,1585320400987488287),(1646,8707908164913420738729),(1647,55616491367525793297211525),(1648,1121526065091354820),(1649,7464543298107294035887320063410245),(1650,6752265023136403062824),(1651,815243901531111464),(1652,9187519006128649724039),(1653,500916249433740747871160036878566971506754),(1654,9335174024060367970472),(1655,13577600837514064396392),(1656,1121527164602982497),(1657,1153058409308528824),(1658,33249297426092078395867158),(1659,9445732866023918813356),(1660,227054990180374),(1661,1035925232349929606),(1662,1153060608667295932),(1663,563003285842878486),(1664,3579060207449779937300),(1665,1540278906014588953),(1666,626467786025566774630070681732),(1667,1126026915805282482),(1668,139100570427549),(1669,1261037034668236822),(1670,175925551824927),(1671,1441220607819104301),(1672,1044961022799282325),(1673,188029843783767),(1674,9445732861074572828822),(1675,436899747228737567),(1676,32040297639329678275895302),(1677,25233924209),(1678,16980476129),(1679,76473118411300978417803400),(1680,4464580488032411901977),(1681,139104194642110),(1682,124809335308436),(1683,68009715161149554038136982),(1684,8449455562006065258644),(1685,1697914238821498888),(1686,1040457421158686884),(1687,1153052361591603359),(1688,1139548160517439645),(1689,1860034479557894169),(1690,1697904892972556313),(1691,1139547059999326328),(1692,262473513798478917671705632772),(1693,1441203012210237461),(1694,193529012559952),(1695,824256599485046934),(1696,391851652166107156),(1697,1261055726500126728),(1698,59243416400319521383055493),(1699,175926021529617),(1700,1612420065218322502),(1701,226503422304287),(1702,130307430326444),(1703,77682044239922806981468310),(1704,423368603623178265),(1705,8523395679382683246727),(1706,71637304344289428509073540),(1707,1153058409173942441),(1708,153933305790481),(1709,66499000473372251483439244),(1710,3800421130838347161622),(1711,828761849185206425),(1712,238047958655001),(1713,68010194866584508416868499),(1714,1657386792662138897),(1715,138554371571901),(1716,1153058958460182727),(1717,2695489),(1718,1040457421293019305),(1719,175926021627933),(1720,70126220762173494038659208),(1721,1121496924677243037),(1722,11806740463773598007344),(1723,4058752127205888016406),(1724,981897982155882520),(1725,99516138307731),(1726,1135026966690889852),(1727,15436030057),(1728,1153060608801169580),(1729,1396163717401862169),(1730,1860034479021023257),(1731,193520556818509),(1732,9445872513898734149806),(1733,121509860581488),(1734,8449626711987856973988),(1735,16040902799),(1736,55616454456021597966966920),(1737,16710811672),(1738,16711024664),(1739,188031454339094),(1740,252559716987521837668862312452),(1741,1540282755445940231),(1742,544992731194376212),(1743,71939646596753318401589398),(1744,950360688592978068),(1745,1134986279256858705),(1746,9187550527476676395062),(1747,1008926177124515936),(1748,175929444253713),(1749,9335097462319832539309),(1750,14906410421716219519017),(1751,12101532540046865457220),(1752,8744747577974843482260),(1753,71939646596761015184359593),(1754,103915929854108),(1755,1031427681043259561),(1756,8560329705974398263431),(1757,119687567288493311217205314),(1758,1031424932129742981),(1759,1126030763625996460),(1760,990907379897245829),(1761,20856405592772658254225414),(1762,30225949706249592599789572),(1763,12987985065750416695304),(1764,117661570228361),(1766,1071984270166999175),(1767,18610530701354691351287750754771795977),(1768,9297875169613139968124),(1769,616564265785070718620582330505),(1770,12101532543345400348740),(1771,10920940892388331913241),(1772,981897982156111924),(1773,33551602663459632861003820),(1774,55617081744409742328144007),(1775,1540282755446136851),(1776,67706782689426603701436470),(1777,1819512527802261548),(1778,9335052401581661503663),(1779,626473226154834526316784754836),(1780,126457663250599),(1781,7010586999661312336025),(1782,227056064061462),(1783,262470492037476332793527459884),(1784,13577312605488242360365),(1785,981897982156128310),(1786,1842030525804879918),(1787,1010265462141191375150966882370),(1788,2535563670948496279326199804018734),(1789,279808000370424893023302664236),(1790,1540287703248461831),(1791,12101532530699741241369),(1792,13577312604388730732585),(1793,1819512527668027438),(1794,15089828501747556081668),(1795,76472970796814341418229908),(1796,207265525932126),(1797,76472970796814341351121049),(1798,188029843726358),(1799,981897982156013608),(1800,12819202207),(1801,9445872498502954016926),(1802,756690507694317608),(1803,8301791506080041599006),(1804,633901772863388457169835032724),(1805,75566350228087963141791897),(1806,1153052361390153887),(1807,8264965591174996852832),(1808,9445732859425305387158),(1809,188022327271431),(1810,725163654659670032),(1811,563016480854622267),(1812,1040457421158785193),(1813,77380587633864479751258332),(1814,53199193144132843315757192),(1815,139103321833629),(1816,9445872513898734149815),(1817,783720903834050715),(1818,626464157218668824716580651153),(1819,14315123785353289572356),(1820,77380587516763741875585182),(1821,42706581358961824169520340541511991441),(1822,59848285192545700758487175),(1823,77380587552798587014054061),(1824,67706081564503874487107636),(1825,9445872513898734067886),(1826,1008928925768999008),(1827,8523224525001905586323),(1828,13504412838869617721399),(1829,10847144917140509089798),(1830,154485075001366),(1831,69823915520285844989608071),(1832,626455090828532136795864113302),(1833,77380587548292787960471733),(1834,15238127624043568488470),(1835,12101532537847171039300),(1836,9150409306713055330424),(1837,75264155684703894810968198),(1838,544992731194359816),(1839,614073574520206457037761798231),(1840,74961850249151015686406264),(1841,72241804224151581202047130),(1842,139104932823228),(1843,574468863360720706075104714918),(1844,1153058409308160169),(1845,495453140528382039),(1846,9335097462319832473769),(1847,9150301217023463555192),(1848,9150598493085333971064),(1849,9335079445721896976543),(1850,1117015316825890936),(1851,12618689965576812158998),(1852,1153060608264356014),(1853,194070715228182),(1854,1121523315976298665),(1855,9297920205609078169724),(1856,68914417101837637952241694),(1857,6789217066326187810969),(1858,3023169),(1859,4169428084752466501654),(1860,170437120548886),(1861,1139547610493132969),(1862,6936804533563708219540),(1863,6789217066326523355284),(1864,1860096053349900313),(1865,13614206090334710210577),(1866,24763678768),(1867,175929444253743),(1868,137452846440607),(1869,76473745600620375599136949),(1870,391847256132886548),(1871,1914087021606387720),(1872,154488296628246),(1873,1117016417612955768),(1874,99517816225964),(1875,1261021641035644935),(1876,75566350228091811432489110),(1877,2150158273491163044394182490865668),(1878,75264155684703895750516887),(1879,1071978768783212703),(1880,9482747977199800098966),(1881,9297983259302731743356),(1882,5866753749205551972464),(1883,1585329197751697425),(1884,262463237929012188374643032068),(1885,508939744919584785),(1886,8523220018653901873302),(1887,6789226075724599992467),(1888,1153058409308151977),(1889,436896994691325972),(1890,89162190343223924555874370),(1891,5132068674705365723200650558799992),(1892,102266461036689),(1893,508960090515554321),(1894,175929444237357),(1895,8523413693229088104591),(1896,1153060608331341983),(1897,9445872502353996193951),(1898,11363464594521126412293),(1899,633901773822614611312606175319),(1900,12101532540045724098568),(1901,851233662195957822),(1902,1261055726500126740),(1903,1004414879304769590),(1904,12618469216075332706329),(1905,9445872513898734010525),(1906,140754468593854),(1907,15680241429891131383856),(1908,66523205148692),(1909,96723511441683680269336624),(1910,837764099362381959),(1911,136354743648361),(1912,1035920281392980070),(1914,76473745614109183845925016),(1915,105015844151468),(1916,810742502202318983),(1917,139103321948317),(1918,9445872503450890526892),(1919,4169401061502011777044),(1920,100067638714422),(1921,633901771424470315091435905064),(1922,9445872488607483420784),(1923,626472924034078098747182792732),(1924,9445872513899338244253),(1925,8228175710559159967784),(1926,1261030437330010119),(1927,14906410425567597281333),(1928,8117414157133615865989),(1929,1265559328208117785),(1930,1044962122512392367),(1931,25233924137),(1932,15975348768584749072409),(1933,23690993712),(1934,15435898921),(1935,1121498023382663192),(1936,153933305774097),(1937,9150661540731338219640),(1938,1130507972356915350),(1939,67103463518288104782012566),(1940,5192910948732926531045456912556152),(1941,14906410421715883917356),(1942,1441289335685759024),(1943,136904701681871),(1944,3837386685925653028889),(1945,391847256133074969),(1946,93702081588658444217532423),(1947,127254679916888010556358663),(1948,11843201538727361036295),(1949,1842034377115516977),(1950,9334881263145949929620),(1951,92367097765991),(1952,1008898683628757088),(1953,8375677594009993470105),(1954,1013432525530955888),(1955,136354743648309),(1956,136354744139896),(1957,98966248038424),(1958,1040433780786299047),(1959,1139532215585275928),(1960,125355600289832),(1961,16711024736),(1962,67103020796430335752716433),(1963,348491185187250194393668951054879616606228),(1964,15301738549),(1965,1139536614974398628),(1968,136900472733736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3242968a951d61 0x282c39589cb0f0a 0x105428385510eda 0x18b41c48a148193) (w 0x105406489490aa3 0x3242a888f08193 0x19ac6f940c9882a 0x1b3c76f85591b4a)) (q (w 0x154635486b509d2 0x1cfc1908699046d 0x1d43c68703081e 0x135c2d38c890fbe) (w 0x159c6f9477f8692 0x292c3358d890ab2 0x22de35486b51b4a 0x1dfc30b876b0ced))) (q (q (w 0x241447e866309ae 0x3624323865715de 0x15c476f85670d96 0x1aa476883b9116e) (w 0x50444780050aa2 0x2374145813d026e 0x169c26b89048aa3 0x223a3b5c8b70ae2)) (q (w 0x9c47688bf71dc2 0x1cb44c487df0ed6 0x18b42a8817b0e46 0x32448388fb0dda) (w 0x1bcc76040c9882a 0x4f423c88a28aa3 0x15c445f45518aa2 0x1dfe13a8ac28ed7)))) (q (q (q (w 0xf94354876b0dcd 0x154451083b918a6 0x1dae74f87288aa3 0x22de790807b09b6) (w 0x241a2a8c6ef0aa1 0x105406485510a4e 0x15642b380148193 0xab254ac56b0aa3)) (q (w 0x22c5e14ac385be 0x16f412387ba9787 0x1a4440a88e71b4b 0x2e5a6e5c16902c6) (w 0x1a2419e8cc51cda 0x3b0c4468dcb1a7e 0x32413a869311ca 0x10644e44dcb882a))) (q (q (w 0x38346b64df3883a 0x1a4439188e71312 0x11e4446813d1dba 0x23dc77e4e0d8d26) (w 0x3a7e2b086ef1c5e 0x372c20a8e0d0191 0xef41e3875c9b97 0x10543158b969c1b)) (q (w 0x10ba6e5c0c91b96 0x16347154edf8922 0x3c02715c6a90dde 0x3d2c064c0c91b96) (w 0x18b478f8a149b97 0x10540648dcb10ce 0x204468d88ee8193 0x324349899d0e56))))) (q (q (q (q (w 0x372e08b8814882b 0x322585c1171615 0x38ac4514ee1933a 0x365e6cb8c769de7) (w 0xf041a482cb081d 0x3c7e2b88a6e9e03 0x9a4026c04d1a05 0x259c78087590e8a)) (q (w 0x1c94505828b0bba 0xf9c395878b1312 0x26341b48d8307d6 0x10540a18ee10e46) (w 0x360c1f28d970192 0x3b84391898d1312 0x832134c0c90286 0x12dc25a83131c66))) (q (q (w 0x3b861f688929c67 0xf945258f1f11dd 0x1cb43ef86ed1d3a 0x23c429388e502f6) (w 0x1054064814304d2 0x1ddc39589a284d3 0x232477949a391b2 0x11924d1c9a30ac2)) (q (w 0x135c25685730916 0x1fc5668eff0c4a 0xfac3af896f064a 0x1ffc49b8d8307ce) (w 0x1ca4505898d0f3e 0x25240bd87250e46 0x50c4b388d91346 0x360c1f28d96926f)))) (q (q (q (w 0x50c391898d1312 0x24dc0a189a382f6 0x24de20a82690192 0x1cac376878b1dd5) (w 0x50c477832502f6 0x24dc461841511e2 0x3802134c0c904d2 0x1a4c433441589ae)) (q (w 0x365e134893790a2 0x1d6438187450005 0xee41e187e29d3b 0x19ac7a78d888fc7) (w 0x31dc648884b07fe 0x1bb435485710af2 0x1b3c1d38d069dd7 0x34b466284ff09f2))) (q (q (w 0x1a6442e85bd1332 0x1bb43f183490452 0x3b8a779c62d0d52 0x135c4324ee38ad6) (w 0x3c7e3b689cb0b4e 0x3bcc34c8b871de9 0x3bac428835f1e3e 0x365c064852710b6)) (q (w 0x1a4c4a440c984d2 0x2e1e6898d6c84d3 0x14b2689c6931109 0xd1c14b4d978a0e) (w 0x440098416868f 0x1412779c42d084e 0x3463580130836 0x167c6cb4c6b8022)))))) (q (q (q (q (q (w 0x3c7e03f8d429deb 0x119423184211d55 0x3c8602185109d57 0x3d3e03684391305) (w 0x10927aec59f0a59 0x382468d4f5f8f22 0x3d8e77a88e49c13 0x2afa786c1411e19)) (q (w 0x3d962b586ab09da 0x3ac63168eb11169 0x1cac570878b068d 0x1fc312817f0e52) (w 0x107c40e4f67864a 0x21e423c886a9ed3 0x344c74f852c9ed7 0x3db606481070a0e))) (q (q (w 0x19b437283e50449 0x38bc37783b91edf 0x23ec31086a91df6 0x41c7b6890710e6) (w 0x3a7c4824f6d8192 0x21ca7b8c883128e 0x3db47b84f6b9ed6 0x21aa7b6c0c9020e)) (q (w 0x19b47174f719c56 0xee444983e515de 0x344c1348efb0dde 0x344e7b680c9020e) (w 0x38be3548ed11dc5 0x3b8a531c2fd14c5 0x1aa42b588f71dfa 0x23ec6b088969df7)))) (q (q (q (w 0x2ec1ff83129dfb 0x38d43368271065a 0x19ac7794f6d842a 0x344e77a8d129ee7) (w 0x352a579c14315e5 0x1d4c1a34f758772 0x14242d343478f1a 0xd1c3d187df1546)) (q (w 0x1fc26b83251ece 0x220c4378f678c4a 0x7747838efb020e 0x1bb47608527020e) (w 0x3dde77d88789e0f 0x1fc26b8c8702fd 0x21ac437813d0af2 0x3ddc0838efb1106))) (q (q (w 0x149c0838ec11e0e 0x38bc43c4c878dda 0x1f4c6cc8a589e0f 0x224c7a785a707d6) (w 0x1b3c5ca83b90ae2 0x3d3e0a186a911ee 0x3dde335859b1921 0x135c2a88f671e9d)) (q (w 0x41c2ee888310e6 0x3b4400281010212 0x149c3768f071c5e 0x15466438f77020e) (w 0x135c2d38d610fbd 0x21cc43585791106 0x3b8447d4d6190f2 0x11cc2ce4f07912e))))) (q (q (q (q (w 0x19b47714f4f88de 0x3de635486ed19e2 0x24b47838f4f121a 0x15ac36783b907aa) (w 0x1bb464385511ac2 0x41c28385270d52 0x38aa1eacd130192 0x198c58345518ac2)) (q (w 0xf542a88f62990f 0x346c65b8a769a27 0x38ae2b38dd89ac3 0x21c42b88f2110e9) (w 0xc8474f86e70eba 0x23741f283e907de 0x25d4204840f1a86 0x20243c6872d1312))) (q (q (w 0x237c4758d1b1026 0xee4377813d0d52 0x324477856113b2 0xf54689888d11e2) (w 0x15e470488f09d3f 0x344c4468e9f11ca 0x19da689c3d511de 0x195c3ff88e70c2e)) (q (w 0x198c2d38dd90fb2 0x2e5457785710b26 0x26cc47b8d890c8e 0x3a7e26b86a90d6a) (w 0x3a7c715c5591c55 0x1a6c7bb8ed111de 0x2a744614e9f8dda 0xee44ba88dd1d82)))) (q (q (q (w 0x1e3437686a90d9e 0x192c3d34f078e5a 0x185c75587a908a6 0x79447381b10322) (w 0x4141f28f2f1522 0x21c471c8dd901fe 0x150c2b585590ace 0x1f5c39c8a3d1e0e)) (q (w 0x10e421987df0faa 0x141c26b8b170b4e 0x4f437688df11d6 0x239474f888d0af2) (w 0xf540648d130a4e 0x35a0c8c3d511de 0x2a420d8c033005a 0x85471a41e59b36))) (q (q (w 0x24de0c889368f4f 0x2a2631280251511 0x273a689c54d13e9 0x21946cdc4d7064a) (w 0x1aa4760884f0fc6 0x3d3c4964e358dda 0x3de4160890d1d3f 0x1aa42b58e2f1dc6)) (q (w 0x5342864e2f8dda 0xc843ac8a911d57 0x102420783e707d6 0x1f7c3e9878d1312) (w 0x212408581030b4e 0x89c28387e31c5e 0x38d442986a910c2 0x219426b88511dd6))))))) (q (q (q (q (q (q (w 0x1bb4064852710b6 0x9a2064c191126e 0x20c20c8c0c90a52 0x391a134c3250652) (w 0x18a3f1c38702a6 0x24de22285fd098a 0x64447285290191 0x38be05a80d68323)) (q (w 0x646064852b0321 0xee41e189790d9d 0x8de010823692f3 0x2d2a71ac68b06ed) (w 0x69c1db4b4b89a2 0xede4c688c8834f 0x2112723ca9d10cd 0x13b43464ec180f6))) (q (q (w 0x35460728d509e0f 0x3c860a581431095 0x10024e2c9c5130d 0xd0a7b1c2bb057a) (w 0x3de6346850501da 0x3dee35483ff1b11 0xde412a8131137d 0x1dac0c049bf86ee)) (q (w 0x41c3b481808ed7 0x2b2423147698786 0x357621b8d5c9593 0x139a7bec52b109d) (w 0xf94331836b18da 0x139e12e8c771922 0x2e42636cf4f1219 0x1a4449f4f7f84ba)))) (q (q (q (w 0x3e0e789817e9f03 0x2e427c2c14300fe 0x262450d85111682 0x1a4c4724b41886e) (w 0x15642b38da69723 0x3e26488885e9f0f 0x33d27c5c44f098d 0x9743844f8d886e)) (q (w 0x3e461c08b829f1f 0x3e4e455869911c9 0x268e0a181071345 0x3e0a3b4c2310ed1) (w 0x239463288fb0286 0x24fc466807f0ed2 0xd9c2b885129f2b 0x10dc3468e991c26))) (q (q (w 0x13dc4a085bf1e7a 0x23941c78e690a02 0x3e5435481431346 0x15ac43c8ee507ca) (w 0xee420245139f0e 0x22a414b4405931a 0x3c4c76e49a396ee 0x182c4684e1387da)) (q (w 0x17ea789cf1d11ae 0x5fc12a87231d22 0x3cc24c7c143131e 0x1e946224e918c26) (w 0x3e5e7068dac9f2b 0x13447ccc54d0b51 0xfac18b840c9f37 0x21ca7cbcf971f3b))))) (q (q (q (q (w 0x3c1c71c4f9f9806 0x1f4a7d0c6a9066e 0x41460c4fa3876e 0x3e9e33886e89f4b) (w 0xc947d4c69311dd 0x36c0fb8d3e9f57 0x360460180bb180a 0xfa4462888b066e)) (q (w 0x1e944fa84a11bc6 0x1aa44d48547121a 0x29441908269099e 0x231c46988d710de) (w 0xf6450682f3062a 0xc9461341f78992 0x169c6c381f71f5b 0x102440889cb0b4a))) (q (q (w 0x1a74409878d081e 0x7de1dc8b9716ca 0x243446284811bdd 0x222c19086a91806) (w 0x3eb446388d311ae 0x15c42bb85730af2 0x1e34207840903ee 0xee45b2869d1026)) (q (w 0x27d41f388c483ef 0x222c19084d51806 0xbcc46388d311ae 0x32347d38a509bdf) (w 0x15cc6f783251f56 0x16a41f285710aee 0x1e3420784090b4a 0x272c41a83b91026)))) (q (q (q (w 0x3e9e5b2869d1022 0x3e9a7d5c3e51dc9 0x7dc2a185590ace 0x3e9e34888ce83ef) (w 0x272c2d285431371 0x19e24dcc69d1022 0x3eb639089f505fa 0x15c44e98bad0dd1)) (q (w 0xc9420683e51372 0x1ffc409878d184e 0x3e9c5b2869d101e 0x2eb67048c269373) (w 0x235a0fbc1f71371 0x1a6c29649b99c12 0x36b41f488d49f5f 0x151c26587a513ea))) (q (q (w 0x272c2d285a71b0e 0xc7440988110f1a 0x33645f382250d3a 0x2834528888305de) (w 0x248c1dc869311de 0x32327d8c8d712c6 0x15642b38a731f56 0x3dec3734a738a86)) (q (w 0x19c470e4fab8d52 0x323434988ef14a2 0x22847d585590ace 0x38767d885710af2) (w 0x1cb452c828d081d 0x50c40988090f1a 0x16f433686f8851b 0x1a742ff8f3f1de2)))))) (q (q (q (q (q (w 0x1412146c143051a 0xd447d084ed0b8e 0x284c5c18f051c72 0x3ea4528828d120a) (w 0x141c47b89a90cae 0xee470e886511ae 0xa361dc8a7303ee 0x198c79f825d1aed)) (q (w 0xffc76886e912ba 0x24140a18fa914a2 0x15c42bc8a191142 0x235c70e8865051a) (w 0x1b9418385f6851b 0x3cfc77885bd0cda 0x272c7cc46f98bfe 0x37bc1f3881113ea))) (q (q (w 0x2f9c112869d0642 0x294443782ef0df2 0x300c4628cd7141a 0x15dc2b985791116) (w 0x234c3548e090ae2 0xa341dc81f7118e 0xc943118be68df3 0xa341dc86f91353)) (q (w 0x1a4c76988ee851b 0x20d42d288a10ae2 0x150c34e88111396 0xa3466c86a90d9e) (w 0x2e3436741f783ee 0x1a7440889cb0d52 0x105632384148df3 0x33640fb828d0df1)))) (q (q (q (w 0xa36092850483ef 0x3d0446683251875 0x1b9237cc1f7128e 0x1ffc33c86631402) (w 0x1aa4409880f0f1a 0x3d04466869d064a 0x1be44e98647128e 0x4946f041f783ee)) (q (w 0x10241908de28df3 0xc6c5dd4a59881e 0x1e9452c83b91c1a 0x3e6c2bb857314e7) (w 0x234c46384d71c12 0x383453186d099af 0x298e5f3840d0772 0x4140c080190375))) (q (q (w 0x2eea00cc7350e5a 0x298c1dc87a509aa 0x13547cc4a6397ce 0x15ac0958e069bc3) (w 0x14340a281e49bdf 0x7963b08552828b 0x2e923b0c0830319 0x379a70ec0770846)) (q (w 0x1cc7024de78ad6 0x1ce0398bb89c73 0x23ba5dcc84112c5 0xc7420748d591aa) (w 0x151c5314ed3878e 0x272c409878d0a86 0x1a7440787ff1022 0x16942b98fac94c7))))) (q (q (q (q (w 0xef45dd84cf14c6 0x26a420683b9078e 0x1aa4489894f0d6a 0x3e9c3488953064a) (w 0x20444e588130f1a 0x2d9434e880f0ffe 0x47c10e8de694c7 0x239c1e087549de3)) (q (w 0x8541f88def0efa 0x15f428688990286 0x253c35a85a503ca 0xfc61d0887b1226) (w 0x380c10a8def11cd 0x15cc2bc87a51132 0xbf4778885d07e2 0x34c426786470cf2))) (q (q (w 0x26a420683b91776 0x1e341928913129e 0x20f440489891026 0x254c40787ff15e2) (w 0x1aa434e88111396 0x2d947d38a6310f6 0x12342d443f18d22 0x1ffc1f884d51c02)) (q (w 0x1a74408880f1396 0x3e9c3488b6512a6 0x117403b842487e3 0x1c823bec4d71542) (w 0x10dc18c8669056a 0x1d6c3c887ef0efa 0x135c675863d0eae 0x20443d08c37056b)))) (q (q (q (w 0xc6634e880f0ffe 0x17642ed85bd0c6d 0xa5c20f86470452 0xc9c03e8b630cfe) (w 0x298e37b87908efb 0x23bc4f883831461 0x331c31f8229045e 0x1d1c0a2800100ee)) (q (w 0x235c4b187a50f52 0x5dc1138989120a 0x38242a384cb0af2 0x15e41db883519b6) (w 0x3e6c40488130ea6 0x634e88111396 0x1e947cb869311a9 0x1e3446b8963028b))) (q (q (w 0x3e6c0bb82271026 0x132c2d285471c12 0x1a7440889cb0b4e 0x2c1c66b88c49543) (w 0x222c26b8ceb0cc6 0x1e342e086b511ae 0x1ffc40889cb1026 0x5dc113869d101e)) (q (w 0x5125b1c3f10d52 0x1ad45b183191772 0x204c3c683f10b82 0x5dc113880f0ffe) (w 0x1a7440889cb1f36 0x2a842b985770ae2 0x151c2d240018002 0x9fc03141458ae6)))))))) (q (q (q (q (q (q (q (w 0x1f7464680830172 0x2c744d0809d014a 0x4c410e811f16ce 0x26dc13e87dc8633) (w 0xb0476781951856 0xc643d38e3b0576 0x10c44ae81310b7a 0x14bc28589770a1a)) (q (w 0x136426587c31086 0x16942d38d870992 0x20244c485070d6a 0x5dc11388111396) (w 0x47c2b589630d52 0x3ad410743199106 0x1e9c1ff80bb136e 0x43c26484d91086))) (q (q (w 0x30244ae450b8426 0x117442184370f4e 0x7946e3848900fa 0x15e4450850b0b52) (w 0xc642b885770ae6 0x258c441856b023e 0x7dc35a86a911ae 0x272c3d083f10b3e)) (q (w 0x5dc113869d1022 0x142e70483198002 0x47c3d38c0911a1 0x21bc418888b086e) (w 0x12342448e0108ba 0x33aa4dbc5430d52 0x16a44db81e50c7a 0x5dc11386b509ae)))) (q (q (q (w 0x15c42bb85730af2 0xc643548af10a16 0x272c3d083f10b82 0x1a7440787ff1022) (w 0xcdc51d40018002 0xfc634d8ef48633 0x3062000ccd90002 0x151c5da450b8a9a)) (q (w 0x21324dbc5a70b4a 0xe3479e4aa18432 0x2d9647789f116c7 0x228410c884d0d26) (w 0xfac74b4b67811e 0x33ae52c8e0d19af 0x2d9c4214e3b8f4a 0x382426484d9076e))) (q (q (w 0x272c40480010b4e 0x26025b3c69d1022 0x18ac68f4981871a 0x21c443e808f071a) (w 0x2e1c4ae482b9056 0x2624704890512ee 0x2eb4000869d1012 0x342443d4b6796ce)) (q (w 0xafe0a382be970f 0x190e31d863d0c85 0x2d8a5d6c4d71eb1 0x29625b1c88d024a) (w 0x3e6c3d28e979c1a 0xe3468482ef10d6 0x223444e88a116c6 0x29ca75ac177044e))))) (q (q (q (q (w 0x2e1a539c4d71f36 0x239c4a98a73071a 0x43548691129e 0x15cc2bb8177044e) (w 0x272c409878d16ce 0x1a7440787ff1022 0x3dec3744b878d26 0x117400f84249d9f)) (q (w 0x32dc34e4ef188c6 0x1b1c21b8a38996f 0xe346048e1912ba 0x23bc4f88b65048a) (w 0x3db449249f18d52 0x10dc41589811066 0x794712848908ba 0x89c35a8a7313c2))) (q (q (w 0x16a42a186a902ee 0x1e844f88af117da 0x272c75a880f0ffe 0x1a74409878d1022) (w 0x15c41af8b870d26 0x2d9c2bb85730af2 0x2a82415c6a90002 0x23bc5b28843102e)) (q (w 0x20ac26484d709b2 0x20443c689cb1d6a 0x1704349869d1026 0x15cc2bb8001170e) (w 0x379240bcb670af2 0x223c4468b63066e 0x23f2415c28b140e 0x2e5c58289818d22)))) (q (q (q (w 0x15e440b86931056 0x27860008b670ae2 0x15c400086931055 0x20ae40b8b670af2) (w 0x10b41828ddd0fe1 0x38641ff86c70dd6 0x27b412283351e7a 0xa2c50386a911ba)) (q (w 0x2c7419e8b7e8d8f 0x3d0c1bc8a1104ea 0xff40ac8b071bd6 0x20ac3498a070d8e) (w 0x15c4000828b0d52 0x1b1e4f0881716ce 0x2043888a1d0df5 0x37f422e8463003e))) (q (q (w 0x296200fc227086e 0x38ea040c7a51c06 0x50c68547119bc2 0x19dc24681e4902f) (w 0x169c22a85109057 0xfc24f0cf9b1b76 0x3b8c43846c78d8e 0x272c41585a893db)) (q (w 0x20ae40787ff1022 0x29424f8c69110b9 0xcdc1c083d9195e 0x28461c08d08940f) (w 0x174a50ec0c910bd 0x28e627184950922 0x1a4c539c62111dd 0xedc4044aa18d8e)))))) (q (q (q (q (q (w 0x2d9630d86c696c7 0x1a325b3cd7f0d8d 0x33141e98339133e 0x2e1e2ea899f8d52) (w 0x2d9c71485bd1b56 0x17fc0008b65048a 0x2172000caa10d8e 0x213c429885f1efe)) (q (w 0x2a860008f808d8f 0x2e42557c437155d 0x10dc5ed4b658002 0x2d9c5cf86f896cf) (w 0x1e34192800110b6 0x1a744048a1b1026 0x2d9c0bb852c96cf 0x2504466894716ca))) (q (q (w 0x1a6c66c80010a0e 0x2e4610d85ba96cf 0x3e2433189bd1b01 0x25925edc85d0d8e) (w 0x3cc403f8d430d22 0x2f6c34e88130e5a 0x14a434e88091436 0x33640008b971f4e)) (q (w 0x3d2a4b2cb670ac2 0x4f467c4bdb8a52 0x202435a8d351c2e 0x11e44504bed886e) (w 0x8bc6e24caf920a 0x2a6c14b878104be 0x350c2418caf064a 0x3cc403f8aaf183a)))) (q (q (q (w 0x10dc45e8bed186e 0x1cb42e080010d6a 0x20244c488130ea6 0x2f6c34e88110f42) (w 0x8be66c8b6712ca 0x21925edc529109d 0x2e7c4ec4caf8a52 0xc94409878d0ac2)) (q (w 0x1a745ed8caf1a17 0x32be702879697b7 0x34d6039817f084a 0x30746a184831ed6) (w 0x30dc798807f155e 0x1cb43d08bdb17da 0x10dc34e88131022 0x8bc50685c10002))) (q (q (w 0x1bbc5b38cd912ca 0x14a442f422f96ce 0x2f6e43a8e0c92cb 0x25745f6cd0b0d39) (w 0x33645b3822f11a2 0x2b062768ac0845f 0x2a825b3c16906fd 0x20026e2c9f10a52)) (q (w 0x1d462f4de5825a 0x37ae012846098bf 0x385e0bd88751d2d 0xe426fec1431bfa) (w 0x23f21c8c437117a 0x3e4443d82ef1bfa 0x1a4c4738a0d17b2 0x347437789d905d2))))) (q (q (q (q (w 0x244c4a789530ac2 0x8bc0008691127e 0x2624409872d0f1a 0x3714301869d1012) (w 0x201c1828ddc8c07 0x14142c9842d0dd6 0xffc74c8f871b4e 0x204c3c68975112e)) (q (w 0xee4342868b0d3a 0x3d6c72083591e7a 0x4941c68b5f06ba 0x216c4728335048a) (w 0x180c30786930b82 0x14a4403c001045e 0x13245c88b889227 0x163437486630cee))) (q (q (w 0x1ffc4ba884b07fe 0x346c409880f0f1a 0x191c5ec83b910ca 0x347437789d9137a) (w 0x36da5c8c8510ac2 0x2e444298dc5940e 0x1a4c403891310a2 0x201e301822f0c1e)) (q (w 0x23ec489c4371a41 0x434988e51b8a 0x16247a24d218c1e 0x347437789d70cae) (w 0x50c56f49d78ac2 0x4f456f4dc59312 0x1bec43a8afa9bfb 0x103237dc7430e8e)))) (q (q (q (w 0x1bec133831b05f2 0x247a70cc72d0f1a 0x394248fcf6b1422 0xe041dc840907ca) (w 0x2cfc7674a119b6e 0x2bcc70c86ef0b1a 0x50448f8a11000a 0x37f43c08ded0262)) (q (w 0x10dc45e8dc513ae 0x158414580010d6a 0x2624409878d1a42 0x1a4c34e88091436) (w 0x35fc403822f0c06 0x180c4b289408c07 0x3cd470b47818002 0x23fc1778143100f))) (q (q (w 0x23a431c8f9114a2 0x1ad437789d90d26 0x25742b08959122e 0x1e3411780011282) (w 0x1a74409872d0ef2 0x8be6bf87810c06 0x64203cc32700f1 0x14120c8c22f0002)) (q (w 0xb94341865f0932 0x12662a8888a864f 0x41457387031b59 0x2ee47b8817b01fe) (w 0x180e2b089750932 0x158430183b913b1 0x1ffc409872d0f1a 0x50c684869d101e))))))) (q (q (q (q (q (q (w 0x18e61928b9e8c07 0x1e0646286ef1ca5 0x4c44508ebd15f9 0x103c774817f064a) (w 0x247e1dc8f1f00fe 0x259643a8afb0e05 0x275e4278d0b10c9 0x275c76e8ee90931)) (q (w 0x1a74409872d045e 0x284613f8b668933 0x2bee156834f0561 0x1aa43778f6f14a1) (w 0x158411789d90772 0x1d72550cb971542 0x186c5504afd92ca 0x23343138c3a9543))) (q (q (w 0x30247574b3f8002 0x196433c86631c8a 0x2cfc36886470cae 0xc9435488c9112e) (w 0x1de4550822f128e 0x1a7440787ff1026 0x2cfe00088cd0c4e 0x2c745b9815d0835)) (q (w 0xe0c35e8a510d1a 0x23ec37c8dbd066e 0x2d9459f86bd8b7a 0x41178aa103ee) (w 0x225c7228f2c8df3 0x251c192866b1192 0x1be42b38f870d76 0x7dc1178aa10d7a)))) (q (q (q (w 0x204c3bc878d16ca 0x446686270d3a 0x18fc5288c0a8003 0x4c40a086fb1d7a) (w 0x1a6c774817f01fe 0x204c3a9872d0bba 0xcdc03f86270d3a 0x141c000852c83ef)) (q (w 0x2e1c71440018d36 0x18ac7368b65048a 0x8bc55085bd0002 0x18fe21685d88003) (w 0xd1466c86031721 0x1a6c1af839b000a 0x40c8822f0a52 0x1aee5e088648c07))) (q (q (w 0x14a43c088130f1a 0x158466c869d0322 0x223a35ec22f0002 0x247a2a8c22f0aa2) (w 0x1af478f8551066e 0x204c3c6872d0f02 0x8bc2b08cd90d3a 0x40c883b90c06)) (q (w 0x18fe126863e8aa3 0x8ba35ec9d70d39 0x1f7237cc5610f02 0x220c1bf8b0b02d2) (w 0xcdc0fb83f30436 0xc9412a89051142 0x1fc6a182970526 0x1be461b89a30d7a))))) (q (q (q (q (w 0x1a74409872d0ea6 0x3364114824b049a 0x1a6c30185511802 0x40c885290ac2) (w 0x12620fbc22f1542 0x7dc07e852919b2 0xc1415640018002 0xb1c5aa899b03ef)) (q (w 0xcec19c8417006e 0x38a4736899e8933 0x18ac2de82450baa 0x8bc55080010322) (w 0x64618a874c8003 0x3d22117c6991299 0x3d222a8c0010a56 0x18d450a46038002))) (q (q (w 0x1544301835f072a 0x262450d83908c07 0x1b403a87d30723 0x3c0c21b8a430b4e) (w 0x231430288d709ae 0x1af646788c7109e 0x25e44b78ed71b35 0x290a37cc001120e)) (q (w 0x1fc3098437175a 0x23267b38acc8f03 0xe5451987811432 0x10dc35e86f9142a) (w 0x3d9c7ab46bd8d52 0x257446888ff10be 0x180c2a886350d7a 0x21e42b58f928d7b)))) (q (q (q (w 0x23ec42d807f0ed2 0x1af449f88cd1292 0x1af630185510002 0x219a37cc0011e8d) (w 0x23244b747698dda 0x10dc3b486ed11b2 0x8bc35e85510002 0x8bc3768948845f)) (q (w 0x300a117c0010d7a 0x135c52185710dda 0x1fc4c2888d11de 0x230c49288dd0c0e) (w 0x23a4473885111ca 0x1544301822f11e2 0x149c7a3422f8002 0x219a301c0010aa3))) (q (q (w 0x180c11746bd8a4e 0x180c29388f08c07 0x2362117c001045e 0xf9451646039efa) (w 0x1da61dc89bf1682 0x1de47cb8b850e05 0x1fa403b806f0f1a 0x241c12e8f7f18b6)) (q (w 0x249c21b8325166e 0x25bc46c895512ce 0x1be5068001110a 0x3e3c5218ed7120d) (w 0x135c037886700fe 0x44a488d912de 0x32fc3f3406f886e 0x1b1c26b83250fd2)))))) (q (q (q (q (q (w 0x4301886510b6 0x18d4117844b0a56 0x2c5c2b888e08c07 0x235c46284d70286) (w 0x142a363c437119a 0x290454485770ae6 0x135c566825f1486 0x241443983251506)) (q (w 0x1fc7c788fb1202 0x112c00286030d8e 0x2834789863500de 0x1be21b822f0d6a) (w 0x4941c1876906ad 0x180e19b800112aa 0xa4422e85c31c01 0x286c3a987a10ff2))) (q (q (w 0x9747bf87e90fce 0x180a148c325086e 0x241a2e1c0011cbe 0xff462042918522) (w 0x1fc4518a831592 0xcdc2e18867130a 0x23644b784d70522 0x10dc117894912aa)) (q (w 0x1bc3768f130002 0xa463c58e3a80df 0x15dc2b9872b0842 0x50c63c817f18ba) (w 0x257422584d711fe 0x21f442f807f0c6a 0x257c1178a0d0a56 0x25044ac89170002)))) (q (q (q (w 0x1bc468894d0c3e 0x4037895f0dda 0x1e0c3918e1680df 0x4f42b88f8c8843) (w 0x36044518a4b0cc6 0x241c4de84791426 0x181c29488671e62 0x44aa88d912be)) (q (w 0x149c117806f0ac2 0x1be03786ef00de 0x292c33185711605 0x19a2117c6a90dca) (w 0x1b443fb8d37094a 0xef432382fd0ebe 0x38042f883b9078e 0x1e343ff840d081e))) (q (q (w 0xc944b387df0fb2 0x2a6c43345c38d52 0x383448382f9160a 0x1d4c206840f0e22) (w 0x29445dd88050f1a 0x15cc45187a51812 0x378466d85710aee 0x249c2ee85c30b4e)) (q (w 0x1aa419284d712ce 0x84c29645c38002 0x200c4e58cdb1146 0xf6c69886471c02) (w 0x255430f85071bde 0x1aa4000894909ae 0x180c2e188848c07 0x23644aa861f1292))))) (q (q (q (q (w 0x170e000896f0002 0x23c2301cfa319b5 0x403785c30df2 0xc945eb8ba48b87) (w 0x1ffc3cf8ae109ae 0x1b3c2ac8c8c8c0f 0x3ddc7688a5109d2 0xad2363c6a91142)) (q (w 0x181c2d384ad0ae6 0x371c36384d71546 0xedc3cf87ff0fbe 0x5fc39187290e5a) (w 0x1fc55886b50286 0x8bc3c48a00856b 0x23f426b83250c0e 0x2ac400282b5120a))) (q (q (w 0x8ba15acc6500fe 0xc9477585a71e36 0x2ac415a886509ae 0xedc445422f8192) (w 0x123c53b8f770fa6 0x3b445ec42b58a86 0x243436783d31d3e 0x231415a848f91ee)) (q (w 0x8bc46b8c650d52 0x123a117c0c90a0e 0x8bc2e142b58d52 0x144c47d422f80de) (w 0x8bc42d8c65056a 0x1bc2e185070192 0x8bc29585c2845f 0xad629580c8845f)))) (q (q (q (w 0x8be2e186ed045d 0xd444ec448f8a4e 0x3002289c0c90ac2 0x158467e86cf064e) (w 0x50437d826a864f 0x294c393817f1536 0x103c17780ff0f0e 0xc9c1dc8a51140a)) (q (w 0x144c1cd832506be 0x25bc493822f0bba 0x221446c886700fe 0x403780c9141a) (w 0x11fc483426b891e 0x5fc45181310286 0x103c3c387271e3e 0x2ebc1dc83d9064a))) (q (q (w 0x324433807f04d6 0x2364117856100de 0x14a4247800112de 0x304454d406f845e) (w 0x1ca43958ae10f16 0x1bbc037426b864a 0x12f41fa406f845e 0x3c9428d830b0be6)) (q (w 0x8be37386e90d06 0x190a193c62112c5 0x24d223fc96309ae 0xc9433c45138a3e) (w 0x5bc09687b28b87 0xf6454c464382ce 0x2464347824b12d6 0x190e19b89350c86))))))))) (q (q (q (q (q (q (q (q (w 0xe044308ee911a5 0x190e07e86430706 0x1a7440787ff1771 0xc9c321889111a6) (w 0x1a4c4754327929e 0x24042898967064e 0xc9e28989670d22 0x197a289c12d16d9)) (q (w 0x31c427485cd05ca 0x190e2258b8315a6 0x2cea32fc1e102f5 0x238a363c3250c1a) (w 0x1a5c46d46f98a3e 0x1e0631289e68ed3 0x27ca3d9c33706f5 0xfb44a848e1998e))) (q (q (w 0x192430c8678922f 0x2546742867a923f 0x25e635584731219 0x1e840bf8c8508c5) (w 0x267e40988110e5a 0x428e869311c5 0x268e2ab86ab13fe 0x15024dec6211271)) (q (w 0x13b436786cb15f2 0x275e4d185570d56 0x1396239847709c9 0x1b41368e1711f1) (w 0x198c465817f0626 0x19dc7008131062a 0x1cb43ff820f081e 0x204c40783e50f1a)))) (q (q (q (w 0x2ec49c8d1b044a 0xee42dd84c909ca 0x242c36586470d9e 0x155c4de82ef126a) (w 0xca449c44e58d56 0x1a74409878d081e 0xee4272821b1072 0x155c4de86cf14a2)) (q (w 0x171c51d44e58d56 0x46407b8505194e 0x150427281a50016 0x443b885909da) (w 0x275c36786cb07a6 0x14744d185570d56 0x1841bf41a58a52 0xaa42e6825280c3))) (q (q (w 0x3d342fe42538562 0x6e406644e58b7a 0x5c600481708373 0x2b022abc07f1885) (w 0x182c6ea45bb8ab6 0x9dc56186608b9b 0x268e57a8dc91a6e 0xecc5f286d90a81)) (q (w 0xb7c3308cc5074e 0x109c2e889a3055a 0x1abc3468055088e 0x9dc2fb8ef309da) (w 0x228a4d1c5bd0c56 0x15042b88e75134e 0x14d469b8c2c937b 0x241c4de86af0aaa))))) (q (q (q (q (w 0x331419e83b3075a 0x24ec4d185d50482 0x10c4213862b088e 0x13b42de86af0d1a) (w 0x13fc2a043ad9de6 0x24a457a80f70b1e 0x13b4357868d075a 0x18ac6d285bd1de6)) (q (w 0xeb628b844e81ef 0xece33584410be9 0x113e0b78167082d 0x15560bf801b02f5) (w 0x10fe132843f0e11 0x268e19b8e5906fd 0x1c9c5e585550e09 0x26f63c18787131a))) (q (q (w 0x1040f4873715d9 0x5fc003803d807a 0x384c3918d510aaa 0x7a60a18579076e) (w 0x1b4239bc69712e5 0x18a42fa49d78d52 0x2d7c3dd49d98b7a 0xea41f149f3849a)) (q (w 0x27fe2a2846c8753 0x1df250cc68f0fa1 0x16140d2477d89b6 0x161631485d6834b) (w 0x28b63068cd50f01 0x2b72519ccc70fa5 0x37ec33b4aa1886e 0x2b0e750817e9583)))) (q (q (q (w 0x2b0a569c4371191 0x3f45304ac38262 0x29860bf81810262 0x2b761c4862d1ae1) (w 0xabc52e808d1be5 0x29763f1838704ea 0x2bb60838ea102f5 0x238a57cc6a11195)) (q (w 0x1a5c40a4b378002 0x2cfe34c88149677 0x395a5a0c6ed1cf1 0xf2c1124b658912) (w 0x1b4432b88b096cf 0x131431948b18ada 0x179a319c20f097e 0x146a5b9c2650876))) (q (q (w 0x3a544f34b85889a 0x1ba469186f4970f 0x2e7e5f789f49723 0x103a5d6c6af1931) (w 0x1040be4baf8652 0x29641e48de282fb 0x38240988ba89773 0x105c60d80fd1b3a)) (q (w 0x272c5c6841b0832 0x14746d3869d1022 0x2ea623d847108ea 0x20045d4851f10ad) (w 0x11ec23884750a42 0x147c31089289753 0x15c47044ba99752 0x2f663168df297af)))))) (q (q (q (q (q (w 0x1f325f2c62f1925 0x28c0e847ab8f56 0x15142bb89f48f9b 0x322c2824bef8a96) (w 0x2862605c5430a9e 0x1f1250cc9290002 0x18943f989a51c52 0x105c23d860b0c2e)) (q (w 0xda2608c47108ea 0x369c0a18c0b1376 0x285441788010fa2 0x18b43f882550a56) (w 0x105c20e8bd91cb6 0x2ea4623838f0836 0x20be23d847108ea 0x105c20e8a4d1925))) (q (q (w 0x1f445f287d108e2 0x29363178a4c9377 0x1aa437685711931 0x26ec2938da71542) (w 0x200441787f30286 0x11d45d48c470a56 0x26924ddc47b08e2 0x29040328695106e)) (q (w 0x28ec3e88c0b09ae 0x20bc3f98437083a 0x311c20b841b1822 0x11ec23884751752) (w 0x20be4dd87f1066e 0x11d441785271b4d 0x1ca2417c47b08e2 0x18a43e7817f0c0e)))) (q (q (q (w 0x10743f88c950286 0x1f1403f8c110832 0x311c2958801105e 0x11d42938da71752) (w 0x94241bc47b08e2 0x2b1c1608b6f09ca 0x546458d73154e 0x14124ddc337070a)) (q (w 0x302c2b78a770f6a 0xc643e881af0d6a 0x106420e88371376 0x200441787c500fe) (w 0x369c20b841b0a56 0x11ec23884750a4e 0x1f446058a768adf 0x1fc43cf8ced0fb2))) (q (q (w 0x1fcc21b8f8f08c6 0x149c6d384d70ade 0x105c295880100fe 0x11d45d48c470836) (w 0x1f14608847b08e2 0x1f3c59f856f905e 0x105c23886b5149a 0x150c2d147b5883a)) (q (w 0x32646ab8571121a 0x149c6d386a90dda 0x311c2b782b50fe6 0x11ec23884751752) (w 0x1aa41608f78905f 0x360c2b583e51682 0x1ef45768779002a 0xe243f88d030286))))) (q (q (q (q (w 0x10742958801105e 0x10dc40a841b082e 0x1ed43e882b50fe6 0x11d45d48c470ade) (w 0x2cea00ac47b08e2 0x232440047b58ade 0x18a43f984370a56 0x1ed43e8806f1a0a)) (q (w 0x543e285271b4e 0x105c20e856f102a 0x11c423a8ba9188e 0x158c282401588f6) (w 0x311c00a8a18883b 0x11ec23a84711752 0x1a3429f8012802b 0x60223ac5bd0882))) (q (q (w 0x300223dc17f1b86 0x2244126863f1ace 0x2b2c2ec456f8b7a 0x13b476347b5869e) (w 0xd3c69b85050d06 0xed21a9c0c906a6 0xd4a3e2cd7b09de 0xb1c272866f1de6)) (q (w 0xd4a356c6ad0d56 0x17f42fc85cf0cd6 0x1ab458e892904fe 0xe6c125824d0b7a) (w 0xfcc4d14353848a 0x1ca41928c628d5b 0x17fc78f896f00fe 0x17c509837e8fe3)))) (q (q (q (w 0x1ab445187f10bf2 0x8a4126892904fe 0x3c1a356c3370b7a 0x3dc2eb47f38d5e) (w 0x16f41cc877f088a 0x26bc49d40f782ee 0x3dc1c089070862 0x1116312896e81ef)) (q (w 0x1fc394879f08c2 0x23642eb8f1f083e 0x10c449d85bd01ee 0x2ecc54f867881ef) (w 0x118439f87f5004e 0x1e7c3ff857f148a 0x134c4c184cd15c2 0x1fc5648729064a))) (q (q (w 0x3c7c4b787f1068a 0x17fc31588d9073a 0x1704493896701ee 0x24ec09e81770bba) (w 0x1cb470b40f78862 0x1c9c723439d8f1a 0x25bc192840f0f0e 0x1d1c320823a89a7)) (q (w 0x4dc37b87030e76 0x5fc02480230286 0x1fc52282970302 0x21a2011c3250c4a) (w 0x1906000823b8d1e 0x1bde1e48c451e55 0x1dfe0a9815d0fd9 0x2006043808d0fd9))))))) (q (q (q (q (q (q (w 0x206e35c881b1781 0xf9c5f7482f8796 0x10242d485a705e6 0x3b146ef4837881e) (w 0x259474b49a38006 0xe424ddc135135f 0x288a1c8c07500da 0x15dc3d24a19810a)) (q (w 0x293657182969447 0x10cc4c14a9f8286 0x152c2d44acb8aee 0x352268c4d11677) (w 0x2dc259fc0df0972 0x15e45504b71864a 0x15dc2658b1697b3 0x994726817e97cb))) (q (q (w 0x1240bf426580da 0x1fc4cf4bef80da 0x15a42ad800c9803 0x114469e899e9817) (w 0x114640889cb08a6 0xf361e686510d71 0xcaa608c8751f2d 0x1c0c3b2814100ce)) (q (w 0x1024179875d0eaa 0x189c6eb4067881e 0x43e109810e8ecb 0x2c960e98b2503b5) (w 0x1612241c4830849 0x164477945858b7a 0x30ee2168d448b23 0x27662de8cb113b1)))) (q (q (q (w 0x3b601a80ed0831 0x23c240dcb451035 0x1a3c4794b458d1e 0x141c621cb371883) (w 0x318e2ab85a698b7 0x3125d6c4771759 0xffc4f643118622 0x1e0c3e98c770e22)) (q (w 0x33e42b88573111a 0x50c5508bd917ca 0x14ac4728851086e 0x1aa447588df0a4e) (w 0x23a24f6c8f30dda 0x27b647989ed056a 0x4c40a18a6d11b9 0x23a4492860519ea))) (q (q (w 0x14ac24788510192 0x15c43318e2b11ee 0x1bb463b8aef1dca 0x239c28f88e311e6) (w 0x23746998d4a891f 0x3dec50983b9111a 0x321635488f70d9e 0x166c2d289c51119)) (q (w 0x1c2c3f349c58ae2 0x3244331891111de 0x32142a18e2b138a 0x214406488e9124a) (w 0x1bb4293852b11ca 0x239c479851f11c6 0x1f4c41a448f891e 0x27b447749c59b0a))))) (q (q (q (q (w 0x3b6a4f6c51f11c6 0x19644468c710af2 0x3b941f28a1307fa 0x150c2b08e2b11ca) (w 0x4f45504c858dda 0x160c2c988e5111a 0x31dc77285711bb2 0x23dc47786571426)) (q (w 0x14ac4288c851366 0xad447489ed11ba 0x1a6c28f88e3091e 0x2302247c8f30dda) (w 0x2409749b39b32 0x29145f7847a825f 0x237c428807f1bfe 0x230c19284d70c4a))) (q (q (w 0x28f440287530e5a 0x262c247447b8ffa 0x27b626d8c5c9317 0x7425abcb570539) (w 0x25f42d44c85832e 0x2aae5558cc492fb 0x2a8c03f84511749 0x13ac46188110f42)) (q (w 0x23944778a731a36 0x114629088510a3a 0x1502551cbd711dd 0x1abc3468b1d0ce6) (w 0x9042eb84ff1de6 0xecc31585bd1556 0x2a8c31585bd09d6 0x369440a851d11ca)))) (q (q (q (w 0x114431585bd1b72 0x2a8e0988c4e88a3 0xc42555c16d0a35 0x1b45484311898a) (w 0x324e4cf8c8b80ea 0x1baa658ccb70b51 0xe445204cb79cc6 0x138a65fc5a90fa6)) (q (w 0x149c663c47308ee 0x14746634b45968a 0x23cc24788f1166e 0x65c5044b37968a) (w 0x278e10989e3041e 0xdea5a2c3ed0449 0x372a663c33f02ce 0x67c5e34cd58252))) (q (q (w 0x2afe2ad8abe978f 0x356a097c00f025d 0xb342064ced8ab6 0x33f62168c1a99eb) (w 0x29f65398a7d0d39 0x103420783ef1bf1 0x38244774d059846 0x23942b8851f11e2)) (q (w 0xc3c5234d0b8b0e 0x348635486e71b12 0x12c446e871103c9 0x191c32e86771426) (w 0xf9411283b90da2 0x12042a188eb11be 0x272c409878d0d52 0x1a7440787ff1022)))))) (q (q (q (q (q (w 0x23cc704853109ae 0x197a32ec48f11e2 0x348e29887c91832 0x17bc2f980ed0559) (w 0x36d409783f5196a 0x8540e3820a81db 0x3674098851b01da 0x107c4468c1b01fa)) (q (w 0x89469184a90af6 0x191c18a89d70772 0x1bac33186770cfa 0x1d403688c30cba) (w 0x267c419806500fe 0x237c26b8af11c12 0x150c275850711d6 0x1aa4240846f1a16))) (q (q (w 0x1e84409872d11de 0x203c3ff88111396 0x148442888f30d3a 0x239424788f114e6) (w 0x150c4798d210dde 0x197c44640ed9a16 0x306c06a80fd042a 0x8942288ef31b1e)) (q (w 0x19dc32486b711ce 0x1ba435886631d92 0x1cb4239846f0dce 0x382440787ff1026) (w 0x29403f88c300ca 0x135c4cf807b1066 0x13ac477869d1a16 0x1484428854314e6)))) (q (q (q (w 0x71e076854f10e2 0x343c35b831b173d 0xf94112840d1c4e 0x1ffc26b8e09038e) (w 0x1a74409880f0f1a 0x237c47286f50a8a 0x23bc35a848111d6 0x14744788a7301da)) (q (w 0xfb453e40ed8a3e 0x5ac0b7888d11ba 0x245437141c78262 0x23bc47286f509ae) (w 0x114635a88ef0c92 0x23c22f7c4cb1959 0x71c47845f38d22 0xc3406241c78a3e))) (q (q (w 0x198c01986eb01b2 0x239c228882b1836 0x237c66a8ba919fa 0x203c3ff81af11d6) (w 0x66c59b852f08ee 0x3b240328e090af6 0x1ec419807f1186 0x147447284d7133e)) (q (w 0x23c453988ef1a36 0x21442dd888d0a3e 0x342c2a0819d0a42 0x3720cdc4eb0a86) (w 0x146c02d80d90386 0x230c764819b038e 0x19403d807f1066 0x147447284d7133e))))) (q (q (q (q (w 0x13ac2a08b37033a 0x14844288d1b14e6 0x342c28f88f111de 0x71c221405b8a86) (w 0x2e5a0cdcd0b09d6 0x1c0708ba919fa 0x6bc46f81311b3a 0x135c4cf806d00ea)) (q (w 0x29cc27588ef1a36 0x3764472819b19aa 0x147c47880ed00b6 0x148442885431a16) (w 0x79435a86f48337 0x10c425e8b650dc6 0x3824298819b0a36 0x13ac47588df11ca))) (q (q (w 0x20443d081af14e6 0x147c47888ef1a36 0x16c6ec84a51a16 0x310202dc51d01da) (w 0x147c478805b0d52 0x324c0998d9c80b7 0x141c3d487c91832 0x1a744cf806d00ea)) (q (w 0x3640f680de8337 0x68c4eb83df05ce 0x19dc18a85410c8e 0xb5c6ec84e3111a) (w 0x66c252857b0962 0x2bc44cf883300ca 0x1ffc47784d71c12 0x204440786a91396)))) (q (q (q (w 0x151c2a6869d11e6 0x23ac46f88e50a9e 0x147c4788a7309d6 0x21c407685431a16) (w 0x1474290885100b6 0x3b664587a880b7 0xebc77b419b81fe 0x68e28a86ea833b)) (q (w 0x36406e821d015d 0x236c1c988688387 0xe9416e8ef6838f 0x189c3be8864861b) (w 0x219a228c867109e 0x2f8a32ec8590c82 0xfb454b89090b82 0x20ae092834502ee))) (q (q (w 0x12ee57a84bb18f5 0x20ce09981391d71 0x1cb4207817f063a 0x3c5c11288130f1a) (w 0x4e4548431d8c4e 0xfa438049158266 0xdcc3834a7387de 0xdfa53ec33706ae)) (q (w 0x9ec59e8b37861e 0x2e5e0b38af4967b 0x17e42fb837f097a 0x13bc34683b1001e) (w 0x29f21d8c5bd066e 0xed41d583b10232 0xcdc2de84ef0d1a 0xed608c835a8763)))))))) (q (q (q (q (q (q (w 0xb1c12585d505d2 0xec419b85bd04f6 0xdfc370868c94fb 0x17dc19b80e901de) (w 0xd6a077c5bd14fa 0x2e7e12585d505d2 0x2e7c1638b971679 0x17e42fb84bd01de)) (q (w 0x16f400783b114fa 0x1a3c49e40ef866e 0x175c3dd84168763 0x9fc20c824d14fb) (w 0x3bc2de85f70bea 0x2cf600a87dc8beb 0x29f653e8b97849a 0x92c5cf84fd0bad))) (q (q (w 0xdfc3708a130d1a 0x29f413f85f900be 0x17d407783370b7a 0x189c6958f1681df) (w 0x111c47644fd80fe 0x23b634789708beb 0xe25cfc65b1425 0x11444144be3824e)) (q (w 0x31ee6b385d888a3 0x2f02502c3251409 0x324e03f87718ee2 0x2ce265acad702fd) (w 0xcdc6de83831d7e 0xd3c1ed8c7a9673 0x23643f888a298f7 0x18ac314893b10ce)))) (q (q (q (w 0x216427e893a8fe3 0x3dc45144fd9196 0x58c20c40f790ce 0x92c1f9837f00be) (w 0x23b2685c337049a 0x34ae4b78d238002 0x34ce49c80ef0c52 0x202269ec2bb1425)) (q (w 0x17fc07b869d19f2 0xddc59c84310c52 0x3bc2f6837f0262 0x86c2964d43866e) (w 0x10b463d81ab041a 0x25c6a181630832 0x11bc23b84bf0626 0xd3c28c805f15ea))) (q (q (w 0xb0469e837706fe 0x18ac31483370b7a 0x3bc2f68b390bd2 0x10640b18d42812f) (w 0x17c57a846f0ade 0xddc1bf8351069e 0x17b459c8629066e 0x17a6077809714a2)) (q (w 0x1fc2038d6b08c1 0x101e431886711b2 0x236446d8b6710dd 0x176420f8407064a) (w 0xe94163824b05d2 0x2acc52885e907ca 0x17fc2de83b9012e 0x2ce4218862b0c52))))) (q (q (q (q (w 0x25e69980ef0bda 0xe96000868f11b5 0x18ac314832511b2 0xcc2203cd3301de) (w 0x26244d645e9815e 0x3bc2ff869d1012 0x1a74409878d1aea 0x3bc2f685ff066e)) (q (w 0x342c3f84407880e 0x3bc2f68b390452 0x3964135818090c7 0xd6c07b80fd025a) (w 0x236403f88631532 0xcdc04b840710ce 0x17b459c862b0c52 0x19e204bcd3301de))) (q (q (w 0x1e44323878f1766 0x9c26684830bb2 0x2a6c6eb8c1d0452 0x203c3a987a10ffe) (w 0x107c34e88131022 0x216449d84fd064a 0x17742e080971196 0x18ac31485ff0b7a)) (q (w 0x3bc2f68b390862 0x127c00640979a66 0x3de67e863f0a72 0x17642b48d0b0351) (w 0x14fc2138b9f0a0a 0x35ec3e2837f08ea 0x1a3407b841902ce 0x111c22084eb1686)))) (q (q (q (w 0xcdc2de85ed012e 0x16640d4409781de 0x13ac21385050ad2 0x165400940f78a7e) (w 0x1f1428d853f01ee 0x1a3404b81671af6 0x3de2de833709d6 0x359a135cba90fb9)) (q (w 0x18fc1ad86bf093e 0x17f2203ccfd049a 0x5bc13f851b0dbe 0x101e096840688eb) (w 0x101c135811901ed 0x16f4275868d08ea 0xd6a07bc097066e 0x2cda135c24b07b2))) (q (q (w 0xcdc16384e504f6 0x9a45f34407812e 0x2a6c4da874e88eb 0x219c46c8973110a) (w 0x210a23ac26908ea 0x1e3423a88d71652 0x11d44b744fd9026 0x16e406f84fd0d3a)) (q (w 0x1ba412a86f50b6a 0xff469f866b0b36 0x24c2ec81a91de6 0xba41eb82dd05ce) (w 0x9ac1ad83830772 0x14fc203824b158e 0x17fc19b8d7b0f8a 0x2c077862b0c52)))))) (q (q (q (w 0x16f458e8119001e 0x101e3968cb48353 0x228c5e08ae91e3d 0x1a7449d88d912de) (w 0x2162203c4071026 0x101c32e44758c82 0xb1c5b784e4880f 0x27e456384fd8756)) (q (w 0x2c7408c8097066e 0xdcc61545398b7a 0x2c741d581a9012e 0x358a29fc5390b7a) (w 0x109c25b82210b66 0xb9c3da80d901aa 0x13bc29f83d705ba 0x2c04980f1163a))) (q (w 0x14e41b985fd0622 0x101c00780970b7a 0x6a4098815302c6 0x17fc314862b01ee) (w 0xf181de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,93702598165064096694992915),(2,1491011),(3,19949194611137382822494212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496881),(12,15975150599754777567237),(15,56831149707677812535844767440579002384),(17,49187115198536189941796345828755185689),(20,421967749342159459622661945971799740268548),(27,1040433780048076967),(30,28412966742127634680979463),(34,10551960982613777399815),(38,12617964789824101752839),(43,122607224676495),(44,113260906135695),(45,118209580343348),(48,7342659925882862485639),(51,29233155003409967067571155160699942528771351003140),(55,139103523110999),(57,1261030437598470149),(60,89464680084040120937947153),(64,53171412006152339592386521243599675438),(74,92369178460297),(75,1040457421360128181),(77,578524555094182224912445523076310490021892),(88,8191075032088661450767),(96,67103020661321796974485639),(100,1139537711398584407),(117,8191075032088595030158),(118,262470492037476332790977019913),(119,1044962122512392373),(120,69823915542811540848795708),(122,193520556802065),(123,1040457422433870005),(124,116010960257179),(135,8191345248066774179987),(151,810733705035423879),(162,1585320401255981085),(164,188022327074823),(167,212945636025492529259076435972),(170,689133764974657566),(175,85838345315539249942134796),(184,6715326495144419672197),(185,963857191877664901),(190,10330352335408188260359),(195,1585335794821365789),(200,797170121071312916),(205,2150158270771006118225883240243209),(206,105015240130715),(209,1126030763156365502),(210,9445872500154771431545),(211,5071142200200959281524266887250066),(212,8523427186985942565011),(214,981886983952621719),(216,7674732831760427630725),(220,673467491848306707434458718216),(225,4219246330294658315468693994274948),(227,9298280511169976664088),(242,307041169708493860410606764060),(244,240186664193158335813529075737),(248,67405731857672160349945996),(251,72241877799447149084442760),(255,67405731727066671241920652),(274,66527433310268),(275,548888),(278,10920940921525658525704),(279,9445732883066818846870),(282,10773132750418941878276),(283,10773348923201055662093),(284,10773348927599102173188),(285,138548666638360),(297,4807386692408058821700975837905028),(300,2150190453584585897409895756611588),(306,463900999866826759),(307,10846928735012546469894),(308,92368641335345),(309,9335083925129450070164),(326,990907379897245849),(327,11843025890646184722440),(328,8681151116851648422435048407883805),(334,9187550532977523703905),(335,3210048754887929675798),(346,1139547610426015831),(348,32038858770779428822024222),(351,14647106643980540108804),(353,846777897163571353),(354,111225344837124888237309997),(355,12483674284),(363,13577312602189103489072),(364,126034501461787381667758092),(378,10551960975468025602070),(379,13208337187765825708079),(390,12819341489),(396,1139534964633034933),(398,2454434025279670439510751378997252),(399,175925887344657),(403,7181353014),(408,62870489056614781230874760),(409,15034097808),(410,1031423831812808851),(419,130870057134768111030018056),(425,344406966077662712247177874311206113574999),(433,279253416688271382),(438,3579060207451390656543),(439,136904701436071),(456,8376892688969361130000185414590473),(462,71946757446607021893549752472572182534),(466,92367097618472),(468,1135011021490192539),(470,126457193095302),(472,138552827387990),(473,1044962122311327951),(474,846776247694688403),(475,227054990057503),(486,14020088508101261893661),(487,307041168527758110209454997532),(490,76473081297118850762317849),(504,83571004678231),(505,105015642783903),(506,131407076245678),(514,170986742202416),(515,5030567470823142687464607877398550),(517,1441214007326769169),(520,16913375373),(522,13577871053491303882793),(523,108311694327940),(524,109411205955716),(525,116008275722372),(526,1013425378033901716),(528,68457533957671617727177258939336278022),(530,1459221259950268420),(535,125358017388676),(542,262474421489161483201370275844),(543,3837386685925652897799),(545,8191322758109539254407),(546,136347495768105),(548,126458200178887),(549,1153058409375260853),(550,126457663250566),(551,968382234062151812),(552,7464738912279247193432725010907160),(555,138003474841748),(566,15053020595190753755202),(568,112709740839044),(570,117657945710616),(572,139103321907359),(573,913654156853283919227102068764),(574,55616823417928518548504709),(575,202317321011297),(577,1459221260285812740),(581,8276134276314787336632057165553712),(583,136901278269492),(588,38552297673989447882213834889935224964),(596,1477237858758156356),(597,13209454081026391023695),(599,13577312604388730724423),(605,1126017567943016582),(608,1153060608868475070),(616,193522435891277),(617,9150269673678022451222),(623,77379554490089513927573649),(624,9150598490336890331256),(626,71939609694265668510605484),(627,626472923701491724782770921494),(628,139104932700348),(632,1139531116677685405),(637,137454121533589),(638,5091456808033028056969969627709612),(645,1382790498151249048521751127997607798269591556),(649,1031425481885761669),(652,14966907031),(657,4169401060401426366472),(658,1116994424628510761),(670,262472305979671133941301526556),(680,125359426043957),(682,153933305790469),(683,194066553970710),(690,9445872502354197463197),(695,41875712476804072290849526162107039877),(702,1540281106178498585),(703,122407650373614628820762655),(706,1121523316177797284),(712,8449613206687204286623),(721,4169428084752600760407),(725,279807395833728110513388732462),(733,14698143901),(735,15436906723),(737,13577312605488510992425),(742,12101573075742046683204),(753,13208377720715449131055),(756,4219246329085584953432720050028676),(759,193520556695583),(760,13577312605488242360361),(761,136351522267188),(762,8560329705974398378119),(769,436896997979906079),(771,128452537766644901264826376),(781,15301812329),(793,67103316020913201512439958),(796,175934544945193),(799,1062975421308903557),(801,9445872513346562351285),(802,13577312604388730732561),(806,202866808307799),(807,309519165997544756919495245870),(810,13429788191944442740780),(815,10330604557878645956628),(816,138554371571884),(820,1648378493358686254),(825,100067639189659),(848,8412530502476195242009),(854,2765606863577695725177638461138947642359095321),(861,1441235447669137432),(862,123705259655192),(867,4169459615997910106153),(873,139104931799103),(874,1157556511042060466),(891,1000352270420319865979355455529),(892,136901277958196),(893,89168609670513698986409990),(894,991299),(895,1121500773102297238),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,7748447747163028619411),(900,31435871731111196889497625),(901,235852828254300),(902,11843318661460032880688),(903,126457663250575),(904,58492522465415955934092620724577951773),(905,3318029),(906,3318031),(907,3350799),(908,3481873),(909,3547409),(910,3252501),(911,108313439338637),(912,307042076661112988414421516332),(915,3449113),(917,3514649),(918,3547417),(919,3318043),(920,3416349),(921,3514653),(922,3547421),(923,138555109081141),(924,3547423),(926,3252517),(928,3350821),(930,3252519),(932,15089896044747857125382),(933,591805464999363113123472277638),(934,270242367599198228),(935,175930249445405),(937,3547433),(938,1769972931565568044),(939,14352044320389790793794),(940,1783483730447679532),(941,14499618272979467206722),(942,1819512527466643500),(943,1842030525603495980),(944,55616491349509745386070151),(946,10921017453581997211673),(948,138549739823144),(949,3837283093786361233416),(951,3547445),(952,4169234399177667166216),(953,3449143),(956,3547447),(957,67102393472023290447011975),(958,61151141169391593008600861846190497809),(959,7896030706402270937174),(960,13577312605487772336169),(966,3547457),(969,3252549),(970,3318085),(974,3023177),(975,3481929),(976,3514697),(978,14942340130748496445506),(979,76472675441731484377055377),(980,14610298737421724516418),(981,3006815),(982,3318109),(983,3318111),(984,968389374981496855),(985,828762948898177174),(986,621515119063244966279559684252),(987,3449175),(989,1044961022799282309),(993,2515281262251981717995589676318748),(996,262472003637517751443241058334),(998,56825896815999337094086801),(999,1026900988382969956),(1000,1134987379439861884),(1005,23689920560),(1008,3416421),(1009,1040432130579177619),(1010,3481959),(1014,963850593599782998),(1016,576949882222642595888683221028),(1017,15168397490),(1023,3481969),(1024,7895967656007152246870),(1027,3568541228425153693567262598823283845790638102),(1029,49187358565167906820731697376048496644),(1030,12138466566639385706544),(1034,810728206269186100),(1035,10330568524685056909337),(1037,54407417829821393318674473),(1038,508966136084504593),(1043,4169180355983011160084),(1045,623976489891964352604800540703),(1047,4612194984565083021341),(1049,262463237929012188375112933380),(1050,1585320401323089951),(1051,479170744280076426255796122605866929545260),(1056,1657391190910001193),(1062,62870599741582824055120008),(1066,1121500773102297223),(1067,1117012568181407864),(1078,262463237929061735117369688068),(1082,14942159953224739758086),(1088,2150175607069896720337866884235308),(1092,1657393389933207569),(1096,1031424932129874068),(1097,391847256468676633),(1103,262474118076966323544475885574),(1107,1130504673687732372),(1108,83572547723273),(1109,1139547609687842997),(1110,8560329705974331129990),(1111,9150409303414520447096),(1112,76473782386003438518640788),(1113,1139537714419056815),(1114,1153058409375260841),(1115,4169432573504190054417),(1116,1265559328744988697),(1117,1540278906014343187),(1118,1540287703248216083),(1119,423386195406536724),(1120,1396149423549374502),(1124,34155733464315227883773977),(1130,689112319263146014),(1136,463924094242054224),(1142,16912425072),(1146,1139548160517701693),(1147,140754468700333),(1153,10920940892388331790341),(1158,9445872513899271258316),(1160,1612349146651205719),(1161,4464580496829645774873),(1162,14647012049144898576388),(1163,3209981193195327004680),(1164,828762948696899734),(1165,1130540411641463015),(1166,9297992278594801811480),(1167,111225787599531549271654441),(1168,207264250781766),(1170,1035926876180766772),(1172,1116972980930379896),(1174,9445872498503289585822),(1179,69823804943402543954854023),(1186,59847953106111429574983815),(1192,11843318662559812943920),(1197,111225344864159682288812109),(1202,122414069709916001290829830),(1204,1783483730783207455),(1206,614084757932705243579309858936),(1210,175925887426591),(1211,188023401332823),(1212,1153060608130384091),(1213,76473782579684608089497653),(1214,3579082725447514112020),(1215,855785096552554646),(1216,125356540370998),(1217,3468379737509561810952),(1218,3800466176179530096665),(1219,12618009843414641926169),(1220,3383639),(1221,136904499953716),(1222,3383607),(1223,589329584920166268654061821960),(1224,154485544902678),(1225,279253415144636436),(1226,3416445),(1227,3121505),(1228,9335097462319832473764),(1229,1071984270166614182),(1230,1261055728110739476),(1231,933473892937211103989964414984),(1232,544759509646406076895413289100),(1233,465557787682868470582723969438175038078995),(1234,1026940575633997924),(1235,423386198426705951),(1236,66528037273641),(1237,56826191963905616159858828),(1239,435607954930828453738943761955108021223430),(1240,139104932954332),(1241,421967083977700032731452289480930111832068),(1243,1010265461698437987236542169117),(1244,756671264362053672),(1245,435607954930828453738943761955108021264390),(1246,1012731970867714610003559235590),(1247,470472832268456805746699124823),(1248,828762947891486870),(1249,828762948696793238),(1250,29319845718411576177057817),(1251,508960090515759174),(1252,8560329705973257527465),(1253,3514721),(1254,2892097),(1255,436900846270644272),(1256,3579091732649252192304),(1257,140754468831420),(1258,828762948898119830),(1259,139104060407996),(1260,1121527164670107877),(1261,32989040074774),(1262,57429843203460139597349006),(1263,4169432588352093732872),(1264,65803926046316848081207774373524717577),(1265,549698878498368492383027511438),(1266,7010591510957722427527),(1267,13577312605488242499632),(1268,756688860037414952),(1269,8486011239495138730032),(1270,34155991633139125805260808),(1271,1116976830227611700),(1272,125354527105048),(1273,8560320675683117465733),(1274,262470492037476332793191841836),(1275,846777897163399315),(1276,103366442524819),(1277,21476286524),(1278,855784545856987271),(1279,1010196854899879905402200621122),(1280,21476401200),(1281,846777897297813652),(1282,508939745993367572),(1283,1139514621855965353),(1284,105015844151461),(1285,3416373),(1286,140754468380829),(1287,8781695141206178586793),(1288,8523251546600273862791),(1289,12819292332),(1290,139104932921528),(1291,1153058409375244457),(1292,70126220762169645747806343),(1293,3383655),(1294,9334863232799689334808),(1295,9335052421375286984858),(1296,16980385980),(1297,1002763471934474052089535889474),(1298,9445872513899069612189),(1299,125354527137816),(1300,1121498015665127448),(1301,138548666081304),(1302,279807698139001511263657599014),(1303,828761849185247365),(1304,828762948898160788),(1305,194070715285591),(1306,61151627840759837453125275979012874288),(1307,3023129),(1308,8560320698775747829966),(1309,139103389237426),(1310,3449161),(1311,20856405592772658119983110),(1312,3837359667078345834504),(1313,3837359668177857462280),(1314,10920940892388331929625),(1315,140754468847838),(1316,1540282755445891091),(1317,140754468716734),(1318,31433842382078812268707848),(1319,9335097462319832735908),(1320,139100905971886),(1321,3449129),(1322,115461875466333),(1323,8560320698774472663204),(1324,14906410425567597264951),(1325,9298203974172413624453),(1326,8560329682331811217561),(1327,139100905914525),(1328,84631596599101415626055688),(1329,1463706163987136516),(1330,1126024165750956215),(1331,1017933926738911415),(1332,3514711),(1333,2810167),(1334,9187334333253415149718),(1335,193521630584926),(1336,23689936956),(1337,1751958533391613983),(1338,436900847076171846),(1339,193521630584924),(1340,188572754493532),(1341,1044961022799282285),(1342,8560320698772861632646),(1343,16845750444),(1344,10920981455571303841800),(1345,4169401048307872350216),(1346,508960090381336593),(1347,270242367599198216),(1348,4169401036213244305413),(1349,31435023104310517017395208),(1350,436899746759032880),(1351,153941761531912),(1352,1787965337157812228),(1353,8191196629828961018006),(1354,139103053660188),(1355,76167787430468789033402392),(1356,846777897297813668),(1357,10920981424784978264089),(1358,153934379556886),(1359,257517824337293758796136652808),(1360,4169428084752600719382),(1361,122060220710935),(1362,1121496924677243028),(1363,828761849185288349),(1364,130856783405215),(1365,8191322758108935544991),(1366,12101573076292473503812),(1367,99135754595085518851350553),(1368,15301681193),(1369,103915996954781),(1370,756658069148213257),(1371,34156213174255431157792848),(1372,34156139369260889183748144),(1373,1157562008733712484),(1374,141303955292272),(1375,9224371956382669463709),(1376,500914421643819640010504582637496452988972),(1377,680100174420451336),(1378,756695457309204614),(1379,828761849185280148),(1380,3837283093786361249800),(1381,3579060206899621445640),(1382,4169401048307872243732),(1383,66497856775238581711151237),(1384,270242368672964630),(1385,34155954870289454520934425),(1386,508940844431228945),(1387,92368640614409),(1388,3579082725447514095624),(1389,93695551328666361425813529),(1390,9187518980837935972488),(1391,188023401275414),(1392,3481897),(1393,163279154626568),(1394,463918594066161684),(1395,1261038134985170951),(1396,2629913),(1397,12101573076290661130248),(1398,3800421121490753363990),(1399,140754468847806),(1400,7464798320405253631385951831597073),(1401,819741999438700567),(1402,117661570228358),(1403,62870046267194771252543621),(1404,68916667739741308687400985),(1405,70124671222156655263531144),(1406,46525129951315658936051423037645537286),(1407,67707446749699107198189704),(1408,66497856833786476647055505),(1409,34156213156237184156172336),(1410,100617461948569),(1411,1126030763625996447),(1412,138550679355445),(1413,8117414157133750182035),(1414,932341340871843994),(1415,62870636653085369849487502),(1416,1071983720074371111),(1417,62870636662092569238446216),(1418,3468379737510635577366),(1419,3579091736498750930966),(1420,1261037034399776787),(1421,138553766936629),(1422,137454121574547),(1423,6567757048903082606739),(1424,100615985537171),(1425,66499000599473590939918484),(1426,623988277361513036796581281932),(1427,436899746759016496),(1428,175925887311889),(1429,76169374120719644240347284),(1430,1044962122512515238),(1431,1121523316177813670),(1432,66497856833787026402869393),(1433,131407143190700),(1434,1153058958661370015),(1437,1585335794821365837),(1438,9798992004),(1439,7637744768020833730696),(1440,1139547610358988974),(1441,109413554888838),(1442,544992733543456799),(1443,8523251547150365376687),(1444,139104060448988),(1445,12101532542246559785030),(1446,815247201609703581),(1447,846777897163235461),(1448,626464157218722868461999202452),(1449,117655261208647),(1450,1044962122310688903),(1451,77380440005869244704604257),(1452,1022420481855627428),(1453,12101951378660031537177),(1454,12101573076290526912520),(1455,1022418282630906004),(1456,1067447680156934276),(1457,207263780757535),(1458,1477237858623922246),(1460,549700692145356836058130727057),(1461,1135011021691650204),(1462,8449437547608159715461),(1463,1076461478293684399),(1464,10920981455021548027940),(1465,13208364209916567019527),(1466,137453853196399),(1467,9664077865),(1468,16913301625),(1469,828762948898226326),(1470,66497856797758229383905413),(1471,39715351877986009869311789911239737490),(1472,97318457376933),(1473,9445872480361213518005),(1474,69521425950599287017750662),(1475,4169459613798484131888),(1476,83572548050968),(1477,74962182484208473156288614),(1478,193528878473313),(1479,29059702832),(1480,1117023564505792702),(1481,1130533264211607716),(1482,1153043562075881631),(1483,1031423831544316038),(1484,11437373169105750794247),(1485,9150296695275450998807),(1486,76473782579620835676889141),(1488,7047444454062500708488),(1489,846777897163571333),(1490,12101573076292473487368),(1491,138553767673942),(1493,13577880060690827116592),(1494,140752925212891),(1495,175929444237329),(1496,14647012062339038109700),(1497,1648378493358686247),(1498,123314603042287727034376258),(1499,1139540462862303411),(1500,122113314260296803700695095),(1501,61151627840759840220177423281523654704),(1502,1585320401323122719),(1503,1153058959533662367),(1504,175929444237353),(1505,5131994374424140835061297017135237),(1506,15906668685),(1507,7932942222692631871635),(1508,968373436358566035),(1509,1396149973036507155),(1510,1117018059497611305),(1511,14315123789751604518916),(1512,130307430523052),(1513,9150589481488167305336),(1514,125358687887446),(1515,122603667595361),(1516,4169428084752130498582),(1517,262463237855234218180017823750),(1518,7464798320405253933127126865420336),(1519,53198639737299335484866695),(1520,125358687854678),(1521,59244043621148172366184581),(1522,436896997912920086),(1523,66527433293872),(1524,53199119357155448965939336),(1525,1585329197751697485),(1526,9335065877741229113385),(1527,153934245339143),(1528,1396149973036556313),(1529,15975303740284385574934),(1530,569517103203430547493825347719),(1531,1044962120431952038),(1532,68916889231285583149793437),(1533,544758600885731275451612209160),(1534,9150553421901131186296),(1535,136354743689336),(1536,933473892937211103989964546073),(1537,1153060607727427743),(1538,1139542110049312935),(1539,9298127387684947132540),(1540,1126026915335233695),(1541,121509860581509),(1542,886453928013460628651850924055),(1543,15680241429891399680048),(1544,6490633536406168386434417777876998),(1545,18858582120),(1546,1135029716073283614),(1547,1589822351347335190),(1548,168797668150216573936684183442075429158916),(1549,120960709066900),(1551,19949194611138482535448580),(1552,140754468454511),(1553,175930249535519),(1554,12101532540045589946385),(1555,15301812336),(1556,1441214007326769197),(1557,8523413684433733386406),(1558,9298285049410932687038),(1559,120960708673605),(1560,9297974246605583335548),(1561,4464580466589988847624),(1562,31433842382078812268691464),(1563,8120721449),(1564,990910128676315293),(1565,69217054412140212074381445),(1566,1396146123605008409),(1567,66800715437450194964250757),(1568,138550545686580),(1569,117659824758836),(1570,1819512527466668073),(1571,981902380337037398),(1572,3837202016899514548249),(1573,31434100668027089981849608),(1574,130857119236286),(1575,122060220711062),(1576,122060220317767),(1577,279256163923705876),(1578,9335169515514481582200),(1579,9335115471767049961629),(1580,235851754471504),(1581,98964167385140),(1582,3837283092686849622024),(1583,12101532542244747419653),(1584,227053312335894),(1585,3579091732647842619414),(1586,9335174022960856342696),(1587,7895918079571503816727),(1588,1477290092405784584),(1589,8412706209390170570900),(1590,5192923331760982481090457103941790),(1591,12913148744694349021214),(1592,139104932954300),(1593,31433842382079911780335624),(1594,12987985065750416711748),(1595,139104932839614),(1596,2292169806060729590862042806558728),(1598,123159329734855),(1599,1585335794821480477),(1600,1130504673687797908),(1601,999917328870326343),(1602,56826413324834500674486412),(1603,1126021964915531887),(1604,3579091732646768836616),(1605,1787965337627672585),(1606,119860593524848),(1607,34088887443478),(1608,139104932970718),(1609,508939745993367574),(1610,70126220951332925597876358),(1611,1396163717401862163),(1612,1153058958997176526),(1613,16912351333),(1614,16913301616),(1615,1139547610224754860),(1616,66498484090639526938181777),(1617,153933305790471),(1618,170427993546777),(1619,130307430326404),(1620,170431214968879),(1621,8053768216),(1622,1585320400517718047),(1623,11990775497364351410180),(1624,544992736026787920),(1625,1121527164670107874),(1626,1261100264304353302),(1627,75566350228091811432489114),(1628,193520556818449),(1629,828762947890700311),(1630,188031454339142),(1631,141574580417177670411156385259221000978457),(1632,436900846740570134),(1633,436900847076171798),(1634,8560329705972452130985),(1635,968375087236694163),(1636,13577312604388730871825),(1637,4169450606599229636625),(1638,196820165517391),(1639,34156213156237184021954608),(1640,76473745645596442985504816),(1641,9335178527112722612397),(1642,810734254589788212),(1643,175929444196399),(1644,11275280489),(1645,1585320400987488287),(1646,8707908164913420738729),(1647,55616491367525793297211525),(1648,1121526065091354820),(1649,7464543298107294035887320063410245),(1650,6752265023136403062824),(1651,815243901531111464),(1652,9187519006128649724039),(1653,14906410425567597223965),(1654,8080394567646874599564),(1655,13577600837514064396392),(1656,1121527164602982497),(1657,1153058409308528824),(1658,175926021693485),(1659,9445732866023918813356),(1660,227054990180374),(1661,1035925232349929606),(1662,1031445275376517253),(1663,563003285842878486),(1664,3579060207449779937300),(1665,1540278906014588953),(1666,6490680590218210865775342847918111),(1667,1126026915805282482),(1668,139100570427549),(1670,175925551824927),(1671,1441220607819104301),(1672,1044961022799282325),(1673,17614238568165740544017971682778382365),(1674,9445732861074572828822),(1675,436899747228737567),(1676,32040297639329678275895302),(1677,25233924209),(1678,16980476129),(1679,76473118411300978417803400),(1680,140754468716764),(1681,8121090135),(1682,124809335308436),(1683,68009715161149554038136982),(1684,8449455562006065258644),(1685,16643915863),(1686,1040457421158686884),(1687,1153052361591603359),(1688,1139548160517439645),(1690,46525008308856959690852429910967001096),(1691,1139547059999326328),(1692,262473513798478917671705632772),(1693,1441203012210237461),(1695,824256599485046934),(1696,391851652166107156),(1699,175926021529617),(1700,1612420065218322502),(1702,130307430326444),(1703,77682044239922806981468310),(1704,3468235600881009205267),(1705,8523395679382683246727),(1706,71637304344289428509073540),(1707,1153058409173942441),(1708,153933305790481),(1710,463918594066292758),(1711,828761849185206425),(1712,66528037576796),(1714,1657386792662138897),(1715,138554371571901),(1716,1153058958460182727),(1717,2695489),(1718,1040457421293019305),(1719,175926021627933),(1721,1121496924677243037),(1723,4058752127205888016406),(1724,981897982155882520),(1726,1135026966690889852),(1727,15436030057),(1728,1153060608801169580),(1729,1396163717401862169),(1730,1860034479021023257),(1731,193520556818509),(1732,9445872513898734149806),(1733,121509860581488),(1734,8449626711987856973988),(1735,16040902799),(1736,55616454456021597966966920),(1737,16710811672),(1738,16711024664),(1739,136354475475031),(1740,252559716987521837668862312452),(1741,508960090515537961),(1742,544992731194376212),(1743,71939646596753318401589398),(1744,950360688592978068),(1745,1134986279256858705),(1746,1044962122512277637),(1747,1008926177124515936),(1748,175929444253713),(1749,9335097462319832539309),(1750,14906410421716219519017),(1751,12101532540046865457220),(1752,8744747577974843482260),(1753,71939646596761015184359593),(1754,103915929854108),(1755,1031427681043259561),(1756,8560329705974398263431),(1757,119687567288493311217205314),(1758,1031424932129742981),(1759,1126030763625996460),(1760,990907379897245829),(1762,1860043276791767065),(1763,12987985065750416695304),(1766,1071984270166999175),(1767,18610530701354691351287750754771795977),(1768,9297875169613139968124),(1769,616564265785070718620582330505),(1771,10920940892388331913241),(1773,33551602663459632861003820),(1774,55617081744409742328144007),(1775,1540282755446136851),(1776,1585329197751574557),(1777,1819512527802261548),(1778,6678405983749633261592),(1779,76473782489586229948162196),(1780,126457663250599),(1781,12101532525199028715525),(1783,1139536062198317213),(1784,13577312605488242360365),(1786,1842030525804879918),(1787,1010265462141191375150966882370),(1788,2535563670948496279326199804018734),(1789,279808000370424893023302664236),(1791,12101532530699741241369),(1792,13577312604388730732585),(1793,1819512527668027438),(1794,15089828501747556081668),(1795,76472970796814341418229908),(1796,66528037576798),(1797,76472970796814341351121049),(1798,1819512527667970077),(1799,981897982156013608),(1800,12819202207),(1801,391843406231576596),(1802,756690507694317608),(1803,435607954930828453738943761955108021256198),(1805,75566350228087963141791897),(1806,99136086640990143778201605),(1807,8264965591174996852832),(1808,9445732859425305387158),(1809,188022327271431),(1812,1040457421158785193),(1814,53199193144132843315757192),(1815,62870046294216368882516103),(1816,9445872513898734149815),(1817,34730280319139297086324911542025560206),(1818,950363987329343654),(1819,14315123785353289572356),(1820,123615875086324775648419849),(1821,6490650879657268016648745268994077),(1822,59848285192545700758487175),(1823,77380587552798587014054061),(1825,9445872513898734067886),(1828,13504412838869617721399),(1829,10847144917140509089798),(1830,154485075001366),(1831,69823915520285844989608071),(1834,15238127624043568488470),(1836,9150409306713055330424),(1837,75264155684703894810968198),(1838,544992731194359816),(1840,74961850249151015686406264),(1842,139104932823228),(1843,574468863360720706075104714918),(1844,1153058409308160169),(1845,495453140528382039),(1847,9150301217023463555192),(1848,9150598493085333971064),(1849,9335079445721896976543),(1850,1117015316825890936),(1851,12618689965576812158998),(1852,1153060608264356014),(1853,194070715228182),(1854,1121523315976298665),(1855,9297920205609078169724),(1856,68914417101837637952241694),(1857,6789217066326187810969),(1859,4169428084752466501654),(1860,170437120548886),(1861,1139547610493132969),(1862,6936804533563708219540),(1863,6789217066326523355284),(1864,463918594066292761),(1865,13614206090334710210577),(1867,122113314206249756458860573),(1868,137452846440607),(1869,76473745600620375599136949),(1870,36997716954740925359774937684648262051865944965124),(1873,1117016417612955768),(1874,99517816225964),(1875,1261021641035644935),(1876,75566350228091811432489110),(1877,1540282755446136839),(1878,75264155684703895750516887),(1880,1121523313090568342),(1881,9297983259302731743356),(1883,1585329197751697425),(1885,508939744919584785),(1888,1116971880478351369),(1889,436896994691325972),(1892,102266461036689),(1893,508960090515554321),(1894,175929444237357),(1897,175924880678941),(1898,11363464594521126412293),(1900,12101532540045724098568),(1902,1261055726500126740),(1903,125358352932996),(1904,391846156621307929),(1905,1153060609606402205),(1906,140754468593854),(1907,15680241429891131383856),(1908,66523205148692),(1910,837764099362381959),(1911,136354743648361),(1912,99143871166988698312605766),(1913,125908712800453),(1916,810742502202318983),(1917,1153060608331407517),(1918,15975889274215164805145),(1919,4169401061502011777044),(1920,1441321209106374676),(1924,9445872513899338244253),(1925,8228175710559159967784),(1926,1261055727171215367),(1927,14906410425567597281333),(1928,8117414157133615865989),(1929,15436415081),(1930,1044962122512392367),(1931,25233924137),(1932,15975348768584749072409),(1934,15435898921),(1935,1261055727171264537),(1936,711652309847171095),(1937,9150661540731338219640),(1938,1130507972356915350),(1939,67103463518288104782012566),(1940,5192910948732926531045456912556152),(1943,136904701681871),(1945,391847256133074969),(1947,127254679916888010556358663),(1948,11843201538727361036295),(1949,1842034377115516977),(1950,9334881263145949929620),(1955,136354743648309),(1959,1008928926440464542),(1960,125355600289832),(1961,16711024736),(1962,67103020796430335752716433),(1964,15301738549),(1965,1139536614974398628),(1966,136353804386401),(1967,1747451636101980164),(1968,136900472733736),(1969,105015575683230),(1970,1139532766213562525),(1972,887271256247050257),(1977,1076487319904272581),(1978,226512079347743),(1981,1153060607593275551),(1982,136900472274968),(1983,13208332683068834242601),(1985,3210012722240606617608),(1986,391847256133017625),(1989,589328980125787105439928926342),(1990,4058752127208505663510),(1994,262470492037476332793191866409),(1995,14906410421715883859997),(1997,193520556679197),(1998,175925551816745),(1999,77380587507724103134396444),(2002,168797668150216573936684183444274720972806),(2007,123159664853113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157c2b185af0bd1 0x92c282852d0b62 0x101c078835b0b9e 0x3dc31485ff066e) (w 0x24c0b1813109de 0x3c31581a902a6 0x3c608c800b01de 0x1ffc1988cb508a1)) (q (w 0x2bc39687530f42 0x16bc4098811101e 0x1a742d8855f0ac6 0x92c3f885050a5a) (w 0xee41ad82290b9e 0x18a42ff833701e2 0x58c09884ef01ee 0x18ac0d481530126))) (q (q (w 0x46400580ef001e 0x2be3588c2a8127 0x9fc2fe86af1ee5 0xba43da863f082e) (w 0x16f4125835b07ae 0x3c60498097066e 0xcdc3468097015d 0x2e5c1ad40af8b7a)) (q (w 0x17ac13f84e50756 0x25c07780f1015e 0x16f419b868d0126 0x25c59984e4815f) (w 0x2b1c27e835681e3 0xcdc2de868d015e 0x159c36840af812e 0x434788a482a7)))) (q (q (q (w 0x21d476e41a9912a 0x232c43781490eba 0x526207832511a6 0xc4649c8f1f11ad) (w 0x103c1f782cb0292 0x204c396878d044a 0x52634e88091312 0x1e340a486bb109d)) (q (w 0xf4437e869d1026 0xe7c114835b0772 0xb2e19287648293 0xb2c198c3a51195) (w 0x204c39687530622 0xcdc0a484750d3a 0x3dc077862b0bfe 0x52607b81a901e2))) (q (q (w 0x8a41ad83b909a5 0x23643f888a3027a 0xcdc0a4893b10ce 0x3dc077862b0c52) (w 0x294c39380228293 0xf44442874f0f0e 0x17742e086ad06b6 0xc944938337068a)) (q (w 0x18a44b7862b11b2 0xd4c7ad41a981de 0x24ec43381a912e6 0x25c07786290b7a) (w 0x6a6078809301ee 0x1a3c4b8802311b5 0xd142ee85c10dfa 0x1a7440987530e5a))))) (q (q (q (q (w 0x2a0449c40238002 0x2a0443242cb9196 0x9541658023109e 0x128401c806506fe) (w 0x1d4c07b862b049a 0x106c31f869d1026 0x2bc04983371422 0x3bc2ff84270b7a)) (q (w 0x3de1258d8c8047 0xdfc508815d0291 0x3dc19b827f1426 0x21920aec5bd084e) (w 0x1ffc0bf884f0b86 0x204c40786630e5a 0x4c41b9869d0bfa 0xfcc01c802300ca))) (q (q (w 0x52432384a10352 0x36f4126863f16da 0xcdc057815d0836 0x25c077862b0bfe) (w 0x16f421380f70126 0x28441a881a68047 0xcdc3588a1306ee 0x11c413f8c2b04fe)) (q (w 0x25c011812d0256 0x109c07b84730126 0x1fcc00840238b7a 0x9fc2fe80af8cd6) (w 0x16f419b8023012e 0x19641e980f0812f 0x93431f856f06b6 0x25c59e812d1b7a)))) (q (q (q (w 0x18a419b85bd0046 0x2462011c09301de 0x2932049c337158e 0x3bcc2e940978452) (w 0x3c634b893c81df 0x236207bc69712e1 0x16120a4ccd9088a 0x16f477980ef1aaa)) (q (w 0x1274670415d8c52 0xcf450441a78942 0x9fe08c8de48353 0xb2e08981231251) (w 0xc4634086b11989 0x1d821a9c62913b1 0xcec00a437382ae 0xf4e1ae824d06ae))) (q (q (w 0x2a44086817d06d5 0xda2086c71d1762 0x34820bec3671c96 0x108c22e436b8dde) (w 0xa7e0a1829e880f 0x369220bc1970419 0x17c1d644458c56 0x11460b0877e875b)) (q (w 0x2f1a23ac12b19a9 0x49413f43418682 0x127610e8ace84ff 0x2afa250c12d13e5) (w 0x1bb432144d389da 0x13f62cd863289cb 0x2aba29cc1291875 0x8545b4453f8c26)))))) (q (q (q (q (q (w 0x16be30f8e1c8adf 0x2f922d8c6a91161 0x12143e145b38866 0x12e625c8e328b6b) (w 0x9922dcc07b13d9 0x1fc1c84265827e 0x170e30f86068723 0x34d218ec07f0639)) (q (w 0xa2c3be44138826 0x35c18180c48b9f 0x183c4b040c581be 0x17a61e4831e8607) (w 0x2cf22f5c62112e1 0x6640ca85ed801a 0x18ce31388da8c0f 0x36fa320c2bb16d5))) (q (q (w 0xaf615e82c107ea 0x190e00781671709 0x23f232ec3a106cd 0x322c3ac46ad8d2a) (w 0x1afe69285d68d77 0x34c236fc247085a 0xc3410646fd94be 0x3ae075819503a2)) (q (w 0x236a2abc55714ed 0x120c230471d8002 0x15dc0f2448388c6 0xee464747618ae6) (w 0x1dfe53184828efb 0x23ca3c7c3850125 0x1ed63498b79048a 0x1f0e479824d16f1)))) (q (q (q (w 0x80c16e82e701a9 0x258425d8c2d1856 0xd9c6ae825507ca 0x357c342833906d2) (w 0x634098815b127a 0xee459488470432 0x1a6c3e18b5f06ba 0x1de43c6859f11b6)) (q (w 0x4841a280091026 0x211c1dc8b288243 0x236c0908089169e 0x1c1a090c8130f1a) (w 0x1f440cb84f502a2 0x2f405a82c71afa 0x294051811d0176 0x7241ff89dc823b))) (q (q (w 0x10c449042e78176 0x30543e8893d128a 0x81c10781950ae2 0xb9c06a8ba105fe) (w 0x8646e88ab30176 0xd3c01c42e7914a 0x124c24881db05ce 0x1b8a173c8a50432)) (q (w 0x278c186835b0d0a 0x12d425b86f5041e 0x277225dc2191afa 0x12ec0cc81d1061a) (w 0x1a6c0c6839705ce 0x35c06a859f06be 0x47c34e88a50432 0x35f41248c3e85cf))))) (q (q (q (q (w 0x1f440cb8199058e 0x2acc4d581d103b6 0x12ee34988f28493 0x2f405d82190492) (w 0x12ea124c8a5016a 0x1f440ca81d11566 0x2ec10c82490112 0x3252124c8a5016a)) (q (w 0x66465b44bb95ea 0x164c37344f58d5e 0x1ac63947c38d5e 0x38ea035c25f0282) (w 0x15cc409854d0f1a 0x382434e8cb10aee 0x22445bc47c589ae 0x14a44a587c51212))) (q (q (w 0x25cc495896b0bd6 0x17ae295888712e2 0x1c1c4fc8ac70751 0x32c21d4c4ef0676) (w 0x1c6c1918b290372 0x204c4238da30f1a 0x18cc3e8869d0106 0x221c2f583a911b6)) (q (w 0x371c3b041b980ca 0x25ac6d185a71962 0x20444e587a11256 0x8921d4c6330d3a) (w 0xee40ca88a51056 0x1f4427789f70e0e 0x19431983a90106 0x2de20dcc1b9035e)))) (q (q (q (w 0x6e60dc8e7f066a 0x1c1e3198b630d39 0x288a3b0c5291295 0x32c42d385310a9a) (w 0x1f1634e88111396 0xc5c265814513e9 0x3e6c20683bd0f8a 0x1e342048ed31f2e)) (q (w 0x3c5c40889cb1026 0x18cc12482e6828b 0x198c37a86e88493 0x25cc319897113ce) (w 0x25c2173c3e50b3e 0x203c3ff82e7064a 0xb9e4b988db1e2e 0x70c18384b31289))) (q (q (w 0x6741638d7d0fa2 0x83c1d78199032a 0x274051811d0412 0x211c4438249014a) (w 0x25ac1738d47028a 0x62c0c281251256 0x1c1c45286330312 0x148449e8177123a)) (q (w 0x1d8478b88130f1a 0x14ac4b9838d11b6 0x14ec2cd8d7c8313 0x28c08e8e1113ba) (w 0x221c12480a5013a 0x25ac6a38145108e 0x62c0c281251256 0x247438388a50c66))))))) (q (q (q (q (q (q (w 0x1e34290893d02ee 0x236c3b08f171026 0x6242958973071a 0x6760528248823b) (w 0x1694265854713e9 0x70e7cb87c51da6 0x674423807d0751 0x35f424081c3110e)) (q (w 0xfac1f3859b0b26 0x272c0c48571023a 0x204c40888a50f1a 0x236c3198f170e0e) (w 0x24741c681850316 0x4940bb892b12d6 0x24f429589730ec2 0x6e40c6411d8a42))) (q (q (w 0x4841098dd10313 0x236c3838f17114a 0x474290893d024a 0x62e29589730ec2) (w 0x1d84092847d0311 0x148449e852b12e6 0xa320c4c213023a 0x67651784290d16)) (q (w 0x22940ea83b71ee9 0x60e0c18dd1035a 0x8743e98cb9108d 0x22940c683b70af2) (w 0x6740c181890372 0x15a40c58e8f0582 0x474290893d024a 0x11cc29589730ec2)))) (q (q (q (w 0x70c76988808307 0xfac1f3878d1396 0x3c5c0a288131022 0x221c2f588db0c66) (w 0x24ac4b584810306 0x1d84290893d024a 0x368a0a2c52b12e6 0x3e5c0c687c50432)) (q (w 0x4846e8878d0372 0x1c1c78b88a51026 0x221c2f588db0c66 0x24f4092892b12d6) (w 0x25cc3b0811d0a42 0x3a646be41218a56 0x374451786850b76 0x24f41db88a50312))) (q (q (w 0x62c74781450a42 0x51608e8121024a 0x34b41ac84a10931 0x1ed42ff83030b7a) (w 0x514404869d16f2 0x4840c58e8f0576 0x4742958973024a 0x5dc3488a96823b)) (q (w 0x4742958973068a 0x8641b9411d824a 0x21d409a8d9c8243 0x60e2b58c38828b) (w 0x6260bd8e390301 0x15cc2368bb51675 0x17ca0c5cdf70aee 0x4f43b8419d891e))))) (q (q (q (q (w 0x67634a819c835b 0x6e6438854f1035 0x6e470081af08f5 0x1dc20dcc4d70516) (w 0x135c0dc8ccf0d6e 0xd4c378866311ca 0x189419288e719e6 0x123c0bb88ef033a)) (q (w 0x50c74888e900fe 0x5dc145839511ba 0x6760ce88e68373 0x62a0e1c3bf191d) (w 0x984124c9cb137a 0xc6c20683630f16 0x9243c542618286 0x155408642498286))) (q (q (w 0x1f7c3bc872d192e 0x1d643af83cb0316 0x50c0e18d0f0812 0x237c24788dd04c2) (w 0x3cdc124410d91d6 0x23ac08687830f0e 0x23740a1848f11be 0xb9e0a18f38821b)) (q (w 0x5fc0208043053d 0x1060a189910286 0x8a45978c690b09 0x294c14a8dd704aa) (w 0x2ae2021c07f147a 0x5fc35c845b0806 0x1f7c3ea872d132a 0x26a14fc4d714ee)))) (q (q (q (w 0x1ae438987a50792 0x1e341ce89951772 0x29dc3ef87d50fb2 0xfac1f3864f09ae) (w 0x5fc03685551ab2 0x153c4d180068137 0x1554036809b0a96 0x1c9c3b9817b02fe)) (q (w 0x16cc46f88eb0f6e 0x2394247814319fe 0x152c3d2409b8a4e 0x1e1c3eb8bb914ee) (w 0xf2c2a78b26862f 0x15e460b883486e7 0xea67568eb0873b 0x22ec003445b91ba))) (q (q (w 0xa7c229806d0a9e 0x26c0bd855502fe 0xc5c32787b70e4e 0x16cc67f83e707d6) (w 0xd7c0a181b9021a 0x239424788df11d6 0x10c3fe409b8a4e 0x135c67886630be2)) (q (w 0x6740dcc625064a 0x23bc04d845b1186 0x238c2ee885111ca 0x35b204dc51f0a4e) (w 0x67214fceb10a2e 0x26e295809b0b7a 0x67626584331485 0x1f4a219c57314e9)))))) (q (q (q (q (q (w 0x1b7c40a43918722 0x153c4388b2108ea 0x32fc31789e50a86 0x135c24788df1186) (w 0x2374305852711ca 0x1ac5448c1e88a7 0xc945668ac906e6 0x1ae30584d700fe)) (q (w 0x223446e83fd08a5 0x239403589c70af2 0x114e46f848f0a4e 0x5ec18a8373000d) (w 0x1edc39382b1117a 0x95418b806500ea 0x10fc384810d1592 0x23ac229835f0286))) (q (q (w 0x15cc2bb860b09ae 0x1ac461862f138e 0x237c247852711ca 0xc5c3db8d0288a7) (w 0x114c1c488dd021a 0x15dc2b9806b1186 0x123c46f88eb138e 0x2144477852711ca)) (q (w 0x26c474852b124a 0x1baa035c6f91316 0x32f4375409b9e4a 0x29fc532410d8d06) (w 0x132c2d34453858e 0x16c6b088ee88b7 0x239403588f111c6 0x16e03588f118b6)))) (q (q (q (w 0xdae620856106d5 0x39605980e503c5 0x23c402d858706d5 0x95404d405b80d6) (w 0x26e2f085e50cc6 0x78e28885550879 0x1ac478805b1885 0x1ae09e851080b7)) (q (w 0x268a1b5c3eb0e01 0x10f615f870515be 0xa22175c2eb16c1 0x4fc753447b80a6) (w 0x5e432e875888fb 0x1c3a247cbcb1916 0x12d40604499897e 0x37406a849709c6))) (q (q (w 0x25fa041c0b50106 0x311a060cdbd08a2 0x24ea228c5830b12 0x1a6402d44a18d22) (w 0x132e08c8c30897f 0x2a72014c1350051 0x1abc373453b9826 0x16962bc8c628b07)) (q (w 0x17ae5ac8d1106b9 0x17c60ee81571d01 0x1f3c27683a701f5 0x2ec05a89a5058e) (w 0xb1a07dc207017a 0x2ec4d284d30756 0x29405180bd0406 0xeae2cd89a48407))))) (q (q (q (q (w 0x17ce10684d38b76 0x2740e780fb0406 0x2940e482150146 0x4347895681f7) (w 0x28c70880fa8393 0x34606884c681f7 0x156c0e58b0d1349 0xc4c06984c6839f)) (q (w 0x7f402f805d0ce2 0x73c58587cf0022 0x27407d82150176 0x342069c199014a) (w 0x12cc06e40d180aa 0xc3c18080d100c6 0x44069820f060e 0x2c2c0ea87cf0332))) (q (q (w 0x2740528215039e 0x2c8a068c0bb01f6 0x14ac42e40d38ab6 0x29426980d0839f) (w 0x38442cd820c81a3 0x28c06882c7032e 0x3ec06989a5017a 0x17ca068c0a5042a)) (q (w 0x2d40e280a5042a 0x27406881170f9e 0x255a068c0a31c22 0x2acc52f805b0d2e) (w 0x2ec08b81d101f7 0x7160ca80d1042a 0x36c24984b51349 0x7440e9830d0a6a)))) (q (q (q (w 0x8540e28209022e 0x29da0e2c19501a2 0x1947c141fd94e2 0x3ac47e893101aa) (w 0x8140b1816510ba 0x71409885f10402 0x3ae068821507ca 0x26920e2c5350755)) (q (w 0x71410680bd0b76 0x3a40e98569042a 0x3ac0ca80d1042a 0x81c05d80fa838b) (w 0x3ac0ca8215038a 0x3ac08b81d081d7 0x3460688215032a 0x2f4a075c09d01b1))) (q (q (w 0x229c02d40fb8b2a 0x74e2c78bac838b 0x45e09481171679 0x25c2101c51f1195) (w 0x33ec71642058002 0x59c59e4207850a 0x1441be420982de 0x474434405380a6)) (q (w 0xeae0008932860f 0x24c2269c001125d 0x140c2c245f18002 0x18ce584805a8be7) (w 0x91415a85f3048a 0x16a15ac8f90be6 0x109c33045f38d2e 0x18a42de85850baa)))))))) (q (q (q (q (q (q (q (w 0xe3c0dc88c48c9f 0x3244828853142a 0x18a4295851f11f2 0x1bc60dc89048dbf) (w 0x1b7c37cc52711f5 0x1c1e02f820e8dbf 0x18ca387c951081d 0xba432746338dbe)) (q (w 0x18cc1228e8d0baa 0x16f435182b51cfa 0xad628f86df0c52 0x242415a8a170be5) (w 0x214a15ac6290dbe 0x231437c852b0de2 0x338c5d242b5856a 0xa7433184d70c4a))) (q (q (w 0x17ca319c6290b7a 0x6e446545f38046 0x16f42fa89390c9f 0x10c446445f58c52) (w 0x8c02d8ce90bea 0x35e22fac8db12e2 0x14ac43446df82ba 0x4a389c5f30de3)) (q (w 0x2c743578f2f02ba 0x17d20aec0230b7a 0x1c4c0ae8b3d0d2e 0x16f4011805b0752) (w 0x1a8c373415d8a3e 0x1a5c0dc88da8beb 0x2e241e2870e8e27 0x198c13487130de2)))) (q (q (q (w 0x16141238647053a 0x3384295802300b6 0x5742de86290856 0x2ddc1478b2884d3) (w 0x235c42183c51152 0x91c114826912e2 0x954011805b0b0a 0x2bd42fc842b0a56)) (q (w 0x16f4314800908de 0x270a134c15d0a3e 0x1640f981f90bea 0x1a2c13480df01b2) (w 0x114c53f8a131702 0x147c57a85f904f6 0x161432d82470056 0x69c2158a3919c2))) (q (q (w 0x167c31485bd08de 0x138a015c15d0012 0xac52d4059896e 0xae0ae86290b7a) (w 0xea20aecf1508a5 0x24e432785bd053e 0x8c01580c910b2 0xae15a852b0a3e)) (q (w 0x252a0f9c5931e4d 0xac2f981f98a4e 0x149c4974269856a 0x9a429580c904f7) (w 0xad401580230a3e 0x1acc29b8d068057 0xa3e34b81f884d3 0x1a244e485170751))))) (q (q (q (q (w 0x353c36d8377053f 0x18b445a82750712 0xddc14f837c856b 0xa7e31682750712) (w 0xea616e82e10555 0x2b74155832f0121 0x24613a83890c5a 0x2282215c61713bd)) (q (w 0x226229bc939073a 0x14dc2158931073a 0xb6c1588065051e 0x1f8c28285430122) (w 0x9d41c48419085e 0x2bd423784310c5a 0x5cc11f8a5c8123 0x2b1c048805a85b7))) (q (q (w 0xff416d841901d2 0x1a1c0988dbf142a 0x146402f85170d02 0x283c2fb8d9f1336) (w 0xe2413a829f056a 0x1442048c62d0056 0x9c45fb40e994f2 0x3c445858014853f)) (q (w 0xad601586ac802b 0x32216dc0911212 0x23e21cec62d1d16 0xb6c295839d0a3e) (w 0xca438740918122 0x16624b805885b7 0x242428f806f11f1 0xad6048802b056a)))) (q (q (q (w 0x1d7a1cec41f14a9 0x1a6449844198792 0x125e1fd8b46885f 0x365446b86a1128d) (w 0x14dc0378c9a8a6f 0xac4a984bf12a6 0x169a25fc5270122 0x170c52685090fb2)) (q (w 0x8c426b807f1192 0x1a5c1928957127a 0x8c4064842e8463 0xe2c25f853780b6) (w 0xac55882b5070a 0x1a5c06488688be7 0xe2c2f988590beb 0x3d4415a838500b6))) (q (q (w 0xe1402d80910056 0x6240c5438b856a 0x11042cb851a8313 0xe2e28f838a8be7) (w 0x233c327c69511b5 0x1b6e2838d928d67 0x2932350c6a100b5 0x1692389c07f064a)) (q (w 0x5dc29b45a5827a 0x2ac41a2851f097e 0x1a640e745378056 0x366a0e7c02b0a6e) (w 0x73c7a845378af2 0x193a0e7c0910056 0x1d8646588cf00de 0x1dce19284d706e5)))))) (q (q (q (q (q (w 0x2a9c3dac69510f6 0x1f163b08337092e 0x170c452872914c1 0xc1c26b807f0b4a) (w 0x31943b087c512ae 0x73c02d8c65174e 0x244015838b0a3e 0x24fa0e7c4bf056a)) (q (w 0x1bc4a542b58d2a 0x24428f892f056a 0xae0e785270056 0xed2048c325123d) (w 0x15cc28641cf8676 0xed61e58c928717 0x4ac7478b5f1cf9 0x109c6b385ea897f))) (q (q (w 0x1d862de85d50b0a 0xa7c74c832d1ccd 0x8f4747831104e2 0x1f1631684bf0256) (w 0x1f123e7c91b0dd5 0x135c16d47c5871e 0x15a45928215108e 0x35f4323865b0822)) (q (w 0xd4c79780ef0cc6 0x25c434c89570b7a 0x18b477088a50b76 0xac34b888701fa) (w 0x5dc1a283d5020e 0xda402380ca85b7 0x1ca4381898d0e32 0x2b546ac8de30e46)))) (q (q (q (w 0x135c1af800500f6 0x85401d8014808f 0xfb46f188a50e06 0xd4e4b5835f000a) (w 0x25ac1a98047108d 0x19ac2cd87ce808f 0x25c42b4804686a7 0x22942dd83531afa)) (q (w 0x50c79983e507da 0x5dc1a283d50056 0x211c10a8ca0808f 0x25c46be83290ad2) (w 0x7623e7c5bb06a6 0x15a405581db03de 0x85405e8be883df 0x35f44b88329108e))) (q (q (w 0x16ec3e78e1103de 0x129c2da47cf862a 0x15e44d38cdb0afa 0x1943e788a51a2e) (w 0x1cac53489cb02fe 0x11c2018d830eee 0x1416d83b90782 0x3f40a1862d06be)) (q (w 0x221c4b581090202 0xf54083802b0d2e 0x5f2023c177068a 0x25ac3aa8743009a) (w 0xd141ea828b0bba 0xfac1b4898902ee 0x1c8c4c68d8307ce 0x1a5c015814302f6))))) (q (q (q (q (w 0x1cac505878b1e02 0x50c023817b0e4a 0x136419540478056 0x1d7c41b87630316) (w 0x1f7c1af80050e02 0x10241f383eb0e5a 0x1d82026c72b0f16 0xcae4a782db848a)) (q (w 0xa2c015804d0d2a 0x1d34026c38f0c5a 0x100e015814302f6 0x62c3af83eb04c1) (w 0x39f2253c35f000a 0x4ac74783570d12 0x21fc25345b5871e 0xf2c1df85b51106))) (q (q (w 0x18b474584030772 0x50c0bd872d0fbe 0x1f1444144038056 0xb3c450884302be) (w 0xf2418f874d0642 0x1cc41db878b0806 0x5ec39287230e56 0x57e01581430a0e)) (q (w 0x1e2c35c82d1081d 0xf24392872b132a 0x1ae44cb8f9a859f 0x5fc64587a90ca6) (w 0xadc2a780ff059e 0x2ba46ac42d18792 0x1f14450431f8bd2 0x220c18f81e91086)))) (q (q (q (w 0xd7c00285b305a2 0xac0a18cff0a0e 0x268c38242d180b6 0x272c35c818b0a96) (w 0x6c4c68989132a 0x1e0c3c2878b05ce 0xc84328840f150e 0x177415b83c905a2)) (q (w 0x50c145835f000a 0xf9c253401b8056 0x1e2c17382491396 0x70a15bc35f000a) (w 0x123c20441c387ce 0xadc1af800504c2 0x1f7c3bc872d02fe 0x9860a181c3094e))) (q (q (w 0x9841f58e9d1bc5 0x1cb40bf85551732 0x1425387df0ef2 0xade0a181c306be) (w 0x10c426b8571162d 0x19b414f83110dd6 0x21fc25f8e8f047a 0xac0a1862d01fe)) (q (w 0x2a1a168c0fd071e 0x1d42aa83b9009a 0x1443f80070b6a 0x3a2c015814306be) (w 0xc7e02d801b0c5a 0xf2c53b89970d71 0xadc31d831f0a9e 0x1774015828b0036))))))) (q (q (q (q (q (q (w 0x2b2430b832a863f 0x135c18f806d0872 0xadc0a183e505a2 0x18b4745838f0036) (w 0x1774015828b00b6 0x153c1e581fc85a3 0x21fc3e2889c863f 0x2b5441f831f03d2)) (q (w 0x50c283835f000a 0xadc168805b0056 0x6c015828b0bba 0x152c2b880e885a3) (w 0xc444fa86eb0862 0xbbc336829f07fe 0x1425f8e8f047a 0x33fc1c7862d06be))) (q (q (w 0xd5a074c02b0286 0x3a2c73e86410d12 0x19a195c38f0c5a 0xd7c002840f009a) (w 0xac0a181c30516 0x27840bf404d92c6 0x262439389cb1522 0x1e0c3c3878b05ce)) (q (w 0xf2c08280ff009a 0xac0a1835f000a 0x3a4450404d92c6 0x16cc02681e91106) (w 0x6c0e182d112c6 0xd7c002815f01fa 0x18b4745802b0286 0x3024452401b80b6)))) (q (q (q (w 0x10c458b85710af2 0x3a3c11e829f0622 0xac0a184bf0256 0x3a2c1c7897109ae) (w 0xee452c404d8c5a 0xcac43a8e8d00cf 0x5ec0bf80fd00da 0xd7c002878d0e5a)) (q (w 0x10f2074c38f0056 0xb9c4c687270aaa 0x38ec23687830f0e 0x169c7cd85471b76) (w 0x3a43de87df14ee 0x16cc26b804d110e 0x3a2c00d896b12e2 0xd7c002804700b6))) (q (q (w 0xac0a1862d0516 0x13619489ce8037 0x289a074c1871091 0x33c4513415f9c52) (w 0x21743238cdc853f 0xee42a786950d72 0x140c7478e8d1092 0x18b414f866d02be)) (q (w 0x2224414415f871e 0x212c12287c510ba 0x272c0748cdb097e 0x57c41088230ffe) (w 0x135c34b805b071e 0x216c28f88590a0e 0x1bb418340e98a4e 0x3a64328e6901d2))))) (q (q (q (q (w 0x216407485f500b5 0x3246c940e98a3e 0x57c34b81c682bf 0xa2c1c7805b0726) (w 0x57c29580e882bf 0x347c19a880081d3 0xb1c0fb85f682bf 0x149c42d41c7806e)) (q (w 0xa7e34a889883ef 0x1ba0fbc52b03ed 0x16ec36f42d18c52 0x241b9884b1092) (w 0x19ac25d84d70a6e 0xac1af8345078a 0x3a4427832510b2 0x7dc67886290b7a))) (q (q (w 0x196c2dd8d788623 0x19b45a6824b0baa 0x180c424884b0cd6 0x216401584d706e6) (w 0x16f4074884f064a 0x16c0fb8cf10c52 0x14ac4328a270622 0x19b475286d48623)) (q (w 0x100e52b85848727 0xac1af874b1965 0x123e26b86028873 0x35e2188c6db0621) (w 0xb1c274833904d2 0xe546d58a511c86 0x1aa43768a150cda 0x16f43148cf11e5e)))) (q (q (q (w 0xd7c295885d10d2 0xc440fb80e90056 0x9a613e8c2a83ef 0x21da13ec6ed1a41) (w 0x1bc65543958ad6 0x3a434d852b10d2 0x3a60fb85c10622 0x7de05d83ff0419)) (q (w 0x7dc5a68ab30f99 0x2d3208ac115032a 0x7460fb81d10146 0x106a188c14318cd) (w 0xad40fc4537801a 0x17d670a88da8bd3 0x103c5e089631889 0x234c52c88d68c07))) (q (q (w 0x1a544a946038c06 0xf5c1e882688c77 0x7c437342699566 0xadc46d41f183de) (w 0x194e46988cb11ae 0x233c498807f131d 0x1b6e192874e8dab 0x24ba2f6c0110bd9)) (q (w 0xa7c45246df95f2 0x1fc1928916853f 0x1c064668947112e 0x1172009c0130bd9) (w 0x1fec3cd84cd095e 0x1b7c0dc8938895f 0x185c46746df81d2 0x5fa3a5cab111ae)))))) (q (q (q (q (q (w 0x16f420147558276 0x1ad42f444038c52 0x1f0c6d345e98a4e 0x8a41f28a4f1dca) (w 0x10c3c38a4d081a 0x1fc31283250b7a 0x1a94466806f0e02 0x50c02d838f0d46)) (q (w 0x3a4293851f125e 0x17aa021cf530056 0x293454382290772 0xb4403f8625064a) (w 0x24bc0a188cd00de 0x10c7a9802b0a3e 0x10e074852700b6 0x16c021862d1d15))) (q (q (w 0xb4659782b48087 0xacc3b0c2450569 0x954726817f00ca 0x24bc0a1805b05a2) (w 0x3a4316802b0a3e 0xb4602181f90a4e 0xee41e585b510f1 0x7e43b084be8b6b)) (q (w 0x12fe02d85270086 0x1e143928ca31c2d 0xb423b1c35f000a 0xe4c1d482dd06de) (w 0x1d845af8da11966 0x285c25f832b1d1a 0x149c02181f90c5a 0x64450c42d180b6)))) (q (q (q (w 0x46475d8b3d1076 0x16d416880fd025a 0x24bc0a1805b0c5a 0xac07485270a3e) (w 0x64602181f91ea6 0x36841eb83931965 0xb46353835d16be 0x233403f87711ea5)) (q (w 0x147c49781430322 0xcae29380e90056 0xcac1dc809706b9 0xc941da88790256) (w 0x644466807f0c4a 0x147c497814300b6 0x3d4c01580e90a4e 0xaa04bc04303f2))) (q (q (w 0x1894074807f153e 0x2ac0f84191864a 0x19b46d38b4d0ad2 0x17e42fb84bd0b76) (w 0x1a245718a9b04aa 0x644114835b0d0a 0x1c0435286a30772 0x21e4095832500fe)) (q (w 0x25c1c788cd076a 0x147c49781431ea6 0x10c0fc802b01d2 0x1fc3b8805b0a4e) (w 0x3d4c04b838f119a 0x149c28f892f0286 0x10e02d80e90056 0x1a0c28685710dcd))))) (q (q (q (q (w 0x25e01580e90286 0x327453b839d1749 0x26243cf87df012e 0x5fc39187290e5a) (w 0x17fc679802b0286 0x2ae07480430d4e 0x62c2a5843d1b75 0xd7c00285a90b4e)) (q (w 0x180a0c8c989131a 0x1fc35941f18f4a 0x2ae0748cf30156 0x198c19086510cf5) (w 0x2d5c46b8ab50ca6 0x5ec54e817f11b6 0x10c2ee87230ff2 0xac07481430a0e))) (q (q (w 0xb2415b817a8657 0x222c3ef8b4d0e5a 0x234c46d81e90322 0x1403f807500da) (w 0x50c0d7805b06be 0x1d2c23242b789ae 0x14142c1841f1de6 0x29dc2d385430ae2)) (q (w 0x1ca4396879f0fbe 0x177426b82b702fe 0x16c506812b0286 0x1f0c7798c9c856f) (w 0x362c0f485051142 0x2d5c336866b056e 0xac0d7835f000a 0x1a941958989012e)))) (q (q (q (w 0x3a4506812b0156 0x343a04bc05b0086 0xd7c00284a7062e 0x1f7c395878b0e4e) (w 0x189446940ab8e5a 0x1ca43ff80ab08fe 0xc843ed81908157 0x194c469806d0792)) (q (w 0x5ec54e817f0aaa 0x16cc28384d70156 0x6460a181c319fe 0x12043d286f71b59) (w 0x16ec3958c8d0f16 0x235c4508a9d06a6 0x7a40e1819112c6 0xd7c00285dd19fe))) (q (q (w 0x34240a185b3035e 0x1a8c02180e90056 0xade02d80970d3e 0x236c4b886250e25) (w 0x50c1688229056e 0x342434f812b0056 0x3a402d80970d46 0x12041e481f0856f)) (q (w 0xd4c2dd85ed0ca6 0x33fc003888b01c2 0x236c03681e90386 0x2a740bf855511a6) (w 0xadc3c1872302f6 0x1a7c35185b31a12 0xd7c00285dd012e 0xac0a181af00b6))))))))) (q (q (q (q (q (q (q (q (w 0x25e02180e90a0e 0x7c668486a31419 0x10c15bc01b01d1 0x7c402d4097812e) (w 0x16c28f86de85a3 0x25c10180430b3e 0x6e60dc80e88407 0x3a3a18bc12b1d1d)) (q (w 0xe3c195c12b0cda 0x16a1a9c20300b6 0x68c5d3436f8256 0xd5c1608db307b6) (w 0x1a241b78e8f158e 0x10c1a9829d0d02 0x18b402d838f012e 0xcac67840978406))) (q (q (w 0x80c02d838f0086 0xc3c18b4097812e 0x1c9c3aa829e8407 0x1024032878707fe) (w 0xc041dc83db15f6 0x1a24747835704e2 0x80c678829d06de 0x3a4015862d071e)) (q (w 0x25c1f2804300b6 0x263c03f864e8407 0x147c0f88af90daa 0xf94021805b19e2) (w 0xac0748203012e 0x16ec0f78012853b 0x7a414f41ef9c22 0x7c457c866b03de)))) (q (q (q (w 0x10c002851f0256 0xd7c0748203035e 0x25c1878ab30056 0x69c0ec41e980b6) (w 0xebc68380af09ee 0x10e40f784010672 0xac1af851f0256 0x16c1878ab30406)) (q (w 0x1b8433581e90b7a 0x129a0d3c29d012e 0x70c12487d31a1e 0x235c46d80410322) (w 0x2be40a18f8511a6 0x69c314851f03e2 0x10c02d80050bba 0x3a4101809707ca))) (q (q (w 0x14da020c02b06be 0x38ec44340118022 0x371c03787b50ae6 0x18943198c6308fe) (w 0x2b2c1af800509ae 0x1ca43ff879f00fe 0x1cb43ef872b0f16 0x3a40a18041153a)) (q (w 0x1e9204bc0430056 0x220c7cb8f9b0716 0x1e2c3ef809712c6 0x1c8c395872d1312) (w 0x1403f8a9d1596 0x50c021804106be 0x235a04bc02b01d2 0x234c1af80050e22))))) (q (q (q (q (w 0x1cb43ef872b0f16 0xc645817f0323 0xd7c00285dd131a 0xac07481430086) (w 0xe3a2804110de 0x26740bf80ff1915 0x143d480030e46 0xac074814306be)) (q (w 0xe020886f11a6 0x69e2b985471985 0x3fc03686fb02f9 0x1de4396899d02fe) (w 0x69c0018f9b0fbe 0x50c04b886f0b66 0xac1af80050bba 0xe02180e90082))) (q (q (w 0x2be446581b91271 0x10c02d80e90006 0x34ec0bd40038a3e 0xb6a020c7830e46) (w 0x25e316805b071e 0x6c04b851f174d 0xc3168e8b01d2 0x4a001c04300b6)) (q (w 0x1bb427486cf0a6a 0xbec5c3401b8d52 0xf54217404385e2 0xc0748177068a) (w 0x348432b8450812f 0xa020f4c6f31362 0x7be597829b1df2 0x1b0c25e866f19e6)))) (q (q (q (w 0x33842c28c470cb2 0xd7c27f85590ace 0x149c4978cf10056 0x5dc001834507aa) (w 0x7ba0f8c09701d2 0xac1af84bd0cde 0x12ea0f7c003068a 0x80e2de8009088a)) (q (w 0x6c32b83a7015d 0x38fc16389b11a42 0x341a057c6290b7a 0x311a124c4ed0d56) (w 0xd0c12480ef0cae 0x396c00780af0582 0x7bc101824f0536 0xac1af8cf31c7e))) (q (q (w 0x5dc001834507aa 0x1bb431485bd01d2 0x25c293892f19e2 0x5dc001834507aa) (w 0x25a057c1f101d2 0x6e446541ef9e5e 0x5dc001834507aa 0xe9c00d420381d2)) (q (w 0xdc6e981c6849f 0x19cc50f8203049e 0x13e40f78c470492 0x2bc20185851332) (w 0x149c497893903e2 0xd7c04b85bd0c52 0xc1a283d50056 0x4a015c0e902ee)))))) (q (q (q (q (q (w 0xaa01bc55d0ada 0x159c009402b8a3e 0x1a5c00140978ab2 0xc28f80f0815f) (w 0x1d5c7af41c78056 0x7c607e8d2483df 0xac05781b903f1 0x6e402388da8373)) (q (w 0x7e407481c70006 0x7e2023c02b015e 0x71c01580af056e 0x6e411888da8373) (w 0x7e402389570c2e 0x141c0158003015e 0xac4b880e9038e 0x3262001c0030d2e))) (q (q (w 0xe3c02d402b9ad2 0x2be12e8b70808f 0x27a2074c3e706d5 0x81c1bb41b98d2e) (w 0x33941f98ac5013a 0x2a940498ac702d2 0x337a0e3c3370006 0x71a101c21502b2)) (q (w 0x2b5c76c41c7842a 0x17414342079062 0x27a44ce884e8463 0x245458c424981fa) (w 0x15ec23687a90e0a 0xa062cd8f0a849f 0x3d52143cba300b5 0x1a4c02d429b8b36)))) (q (q (q (w 0x39214fcd09053b 0x322c48a817b05ea 0x16a072c07500da 0x107c0368c39049e) (w 0x3bc422e846318be 0x150c409872d0b42 0x93e40887a116ca 0x6040bf80251229)) (q (w 0x1e4412780e508c2 0x1d5c3d48d050e2e 0x1cb43c681e508da 0x1e845b288130e72) (w 0xa72072c1af1022 0x2ad422e424f9686 0x306c20f829d88c2 0x1e842188543049e))) (q (q (w 0xc46c869d1022 0x5dc2cf852d088e 0x33b4635424f8006 0x27460d8cfd0852) (w 0x235a15bc2151816 0x236412782db9ac2 0x39416d424f8006 0x17bc3d08207018e)) (q (w 0x231c46988111396 0x262421889871196 0x1d6a072c69d1012 0x99c43787431f36) (w 0x17845f782fb01ca 0x26e42ba8ca50bca 0x10c446988c70bde 0x1cb43bc824f11a2))))) (q (q (q (q (w 0x272c4048a1b1026 0x1f22072c69d1022 0xaec2b742679f36 0x342428b87a70736) (w 0x99c437856b0256 0x12ac02d871d1196 0x1a6c46988c70d26 0x20444e588091436)) (q (w 0x15c446d888b0d3a 0x5dc22c85a90a62 0x1e84103824f11a2 0x20444e580e50862) (w 0x135c46b40e58d3a 0x10c40728463040f 0xa7434e88110f42 0x10c434e88110f42))) (q (q (w 0x5ea072c68f1372 0xdba127c14304c2 0x98635a85f5078a 0x2314098838513a9) (w 0x3b744ce817b1116 0x99e46587870e4e 0x27d43ef857718fd 0x9240d3872d059e)) (q (w 0x2154462814307ce 0x102420783e505e6 0x213c437854f04ce 0x9844f4812b19ce) (w 0x232c46988c701fa 0x81c2d3429d80b6 0x50c3c788c4840f 0x29240f142cf8262)))) (q (q (q (w 0x1f7c3e9872d1312 0xb3c67f88d3040e 0x234402d8481053a 0x23420f1c8cb0006) (w 0x2312103c003086e 0xfd452c86411406 0x10241f286eb11ae 0xc46985f5114e)) (q (w 0x76c03388c485b7 0x2b5c0528215038e 0x234c26b860b1592 0x15a40bb800311a2) (w 0x1e9423782db11ae 0x33fc46988c70aee 0x81c2bc888b059e 0x120414e81e30ae2))) (q (q (w 0x147c465805b11b6 0x2ee41e4824e80cf 0x1e9446b86030156 0x33fc46988c70aee) (w 0xe1446281c303c6 0x120414e82cf00ce 0x147c465805b11b6 0x22f407640679efa)) (q (w 0xb3c67f817f0b66 0x1e1c4c487271efa 0x16c14e80670f06 0x120446d88d3118e) (w 0xc468851f1196 0x2ae2bb845a80cf 0x19e46d869700cd 0x232a076c1b911b5))))))) (q (q (q (q (q (q (w 0x9220dcc0fd1d86 0xf9437f88c50322 0x99c23381918812 0x984465805b053a) (w 0x222c2dd886f0a5e 0x6e634b80fd0372 0x70610881c1041d 0x11a443782670321)) (q (w 0x1a5c02d829d0256 0x232c0dc8e0f094a 0xa720c8c0fd04c2 0x1a5c0df85a9090e) (w 0x1cc407e82610a9e 0x21bc39687df0e4a 0x4ae34b805b0256 0x4ac0bd81310321))) (q (q (w 0x3b4427851f01fa 0x16a076c06711b6 0x2a8446b412b8676 0x14ac42782cf0323) (w 0x15e400188d100b6 0x8c20dcc88b0d2e 0x27405184b919ca 0xc5414d80d501ba)) (q (w 0x1e34204840f07ca 0x19464588bd0f7a 0x2f400188d1118e 0x78e7898ac8838f) (w 0xc4688437038e 0x10dc56b81e2838f 0x147c465800311a2 0x78c10a81c683c7)))) (q (q (q (w 0x16ec70781910b42 0x213c16785b30f52 0x231c34b805b0a56 0x19c00188d111a6) (w 0x3b428f88cb0372 0x153c437854b0a8a 0x2c040f1406791b6 0xbbc0c88b4d0b42)) (q (w 0x213c16785b313ea 0xf241df805b0a56 0x231c03383b9078a 0x6e400188d111a6) (w 0x150c076851f1196 0x153c437854b0a8a 0x3a1c468406791b6 0x1da402d82cf0006))) (q (q (w 0x3b4033852b109e 0x19e46b851f1196 0x3c02076c00112d5 0xf5c02d4191820e) (w 0x71e11e805a8373 0x16a0f1c35500b5 0x25fc02d420786b2 0x8f61ab805a8463)) (q (w 0x16a124c38500b5 0xd6c02d4125824a 0x9861ae805a849f 0x16a093c12700b5) (w 0x46402d41118222 0x99e1a8805a8233 0x16a096c12d00b5 0x90c02d429d871a))))) (q (q (q (q (w 0xb3e1c0805a8487 0x16a16dc38300b5 0xd141ef42f1866e 0xbee1a5805a85eb) (w 0x16a180c34d00b5 0xf4402d430f8672 0x916122805a862f 0x16a125c24b00b5)) (q (w 0xd141cc424d849a 0xcde1a283968657 0x16a19cc34507c1 0xf6c02d433b869e) (w 0xd2e1ec805a8687 0x16a1a6ca9900b5 0x2a9402d434f9566 0xd4e1a2867286a3))) (q (q (w 0x16a1aac44b00b5 0x2b1c02d4357960a 0xd6e595805a86b3 0x16a1aeca5100b5) (w 0x2dec02d436b9706 0xe0e5af805a8703 0x16a1c2cbc900b5 0x2fe402d438b9872)) (q (w 0xe3e602805a871b 0x16a1c9caa700b5 0x215402d4397944a 0xe6e455805a8733) (w 0x16a1cecd2900b5 0x224402d43a79abe 0xebe518805a8753 0x16a19ac33500b5)))) (q (q (q (w 0x283402d43d19ae6 0xf665a1805a87af 0x36d21edcdc100b5 0x2d3402d43df868a) (w 0x10066db805a87c3 0x16a201ce0700b5 0x3a0c02d44399c16 0x1116684805a887b)) (q (w 0x16a225ce9b00b5 0x3ca402d44519cc2 0xf561a283d488b3 0x16a22dcf3d00b5) (w 0xd1450e4469940e 0x129e6f7805a890f 0x16a25cc63f00b5 0x139402d44bb94c2))) (q (q (w 0x1396721805a897f 0x322129c34504a5 0xb0c02d40c9868a 0x13de1a28b248587) (w 0x16a146c28d00b5 0xc6402d44f993f2 0x24e049805a8633 0x16a28bcbe300b5)) (q (w 0x9ac02d453794fa 0x9fe13f805a84d7 0x16a097c345025d 0x144c02d434587a6) (w 0x8e011805a87a7 0x16a289c7b300b5 0x320402d411d823a 0x60e0c1805a8ab3)))))) (q (q (q (q (q (w 0x16a2aecda100b5 0xc1c02d40c18182 0x15b62f5805a860f 0x16a0e7c1cf00b5) (w 0x57c02d44cb8996 0x45608a805a82bf 0x16a0e8c1d100b5 0x2c44231405b84d2)) (q (w 0x15a40094269852a 0x101400d42958ab6 0xc942738adb0b12 0xfb400189391266) (w 0x139e3318dbe880b 0x156e358830f0d19 0xf861a78b3107c1 0x215c05a819508e1))) (q (q (w 0x13d414d820f0416 0x93a238c3fd1cb2 0x175a18bc30f062e 0x127c2ec44f58706) (w 0x109c34583010a0a 0x10661df84188603 0x7460e881f7069d 0x2c606580b10819)) (q (w 0x32e29a849310ad 0x5fc0368cd71c2d 0x29dc3ef878d0e5a 0x19ac5c844938286) (w 0x31841f28e77093f 0x1f4c69b859b1312 0x150c4b784d70b52 0x1a3c26545359292)))) (q (q (q (w 0x16d64f888668b0b 0x24f22f5c69512e5 0x1a822f6c94b0a3a 0xf0c64745f58046) (w 0xf0c1ca893c8bef 0x14ac49d4395878a 0x18a60748e368c07 0x1b3401b8e9914bd)) (q (w 0x2e1a316c6a90d96 0x138c06246338652 0x2744d0847708e6 0x2c004811b0406) (w 0xee463840c5843a 0x36042b886591b36 0x2f7208dc6ed1922 0x272c3ff8939064a))) (q (q (w 0x189c78b8811101e 0xe7451088cb125e 0x1aa43488931024a 0x80e301868f127a) (w 0x150c31fc42d07b5 0x2d140c68cb102aa 0x17fc2ae880109ae 0x232c0af8245066a)) (q (w 0x24e409286031352 0x80c1dc8529125e 0x1a443478931127a 0x4ac58f415f8c06) (w 0x23e41f280c08407 0x189c3018b45044a 0xc8c03e8c328183 0x1fb409088390c4e))))) (q (q (q (q (w 0x98427c8229049a 0x23e2327c603024a 0x9541f2837d02be 0x63403282930812) (w 0x1d4c59488390432 0x189c78b88130f1a 0x494114824d02aa 0x225432783b90c06)) (q (w 0x57e5f3860282ab 0x1fb409088390646 0xa4e3018627112a 0x12e41ed86c90761) (w 0x81c0958293085a 0xee40aa83830aba 0x225409286030c9e 0xba4364866082ab))) (q (q (w 0x157421684b907b6 0x9141c182070602 0xc546ee835c8527 0x183c347815f127a) (w 0xa4c3f68e4f1266 0xe7419a83b91002 0x180c0aa88cb048a 0x183c1124155824a)) (q (w 0xfb43f68e4f1266 0x23e41dc82931002 0xea4122839d066a 0x57e0aa8603024a) (w 0x232c0aa80c10c05 0x24e2060c3b902be 0x204c3c6840d064a 0xbc447c83ed1e2e)))) (q (q (q (w 0x57c46580c1047a 0x306301812502aa 0x134a0aac5471a25 0x1a3c4a5415f8ac2) (w 0x2bcc18888f88527 0x13bc27680108603 0xc4626982928023 0x2582030c05f00c1)) (q (w 0x195c39b43358d1e 0x6ec0108348873b 0x38c21d4c7311416 0x12fa1d8c6a90dba) (w 0xf946b784ed8492 0x193e00088d918ee 0x222c327848f1189 0x13a417a839a8c9f))) (q (q (w 0xa0415d82c10ace 0x1c7446c8c771682 0xc46583fd0d6a 0x232c35a871d11b2) (w 0xcc628e83308737 0x3282125c24b049d 0xdc414f44e98ad2 0x1bac1f28367118a)) (q (w 0x79424686770cc6 0x3f4282841f0952 0x1e843ff81311b3a 0x203c298851b0ef2) (w 0x3942b888131022 0x382426b8d1b1ac2 0x234c35488d719b2 0xcc446684eb118e)))))))) (q (q (q (q (q (q (w 0x1484427856b035e 0xe94465868f11b6 0x141420f84a8853f 0x5ec07e8c1906e3) (w 0x267c098807500da 0x15c439687a1189e 0x20442a1854d0a8e 0x358470480e51026)) (q (w 0x235c66c84d71a36 0x232c27588c711a6 0xa7c437868f074a 0x213a072c331119a) (w 0xe9446580e50a42 0x39428f88d881cb 0xfb40a585f6853f 0x39429388d88663))) (q (q (w 0x1e34601864e874b 0x29dc24987df118a 0x150c46b852b109e 0x231c46986ed1a42) (w 0x2334033829f1196 0x124e07288d9074a 0x193e072852b11b1 0x21bc329c56b04f9)) (q (w 0xe9446680670926 0x3d821d2c0e511b2 0x15c4445813d1542 0x236400188d1074a) (w 0x124e14f88cb01ca 0x124c1cd8f090501 0x39446c86a90dda 0xa7c465806f074a)))) (q (q (q (w 0xa0607288d91efa 0x124c2c68aa11199 0x2314327884f0286 0x236400188d10502) (w 0x15c414f88cb01ca 0x3d82140c8d7074a 0x39446c828100ce 0x396266867680cf)) (q (w 0x146a140ccf50449 0x93a0b3c4f302ce 0x2c0b8429f81fa 0xe6e2c584de82e3) (w 0x22ca1d2c52712dd 0x37144af850d0ae2 0x124e0a187831312 0x228c422821b1ce5))) (q (q (w 0x149c2498975175e 0x1af41d2835d0ac2 0xe9651083b90002 0x1282249c13512c9) (w 0x14a41d289310a4e 0xe943498551074b 0x195c7518d20874b 0x12862b086ef1a3a)) (q (w 0xe9226fc5291291 0x168422f44a18942 0x9c010801d037e 0xd247cd8dbb057e) (w 0x282c51e89cb12ee 0x1e1c3c589890e62 0x323c20487830f0a 0xafa00ec4370786))))) (q (q (q (q (w 0x15cc6dd89f50466 0x3e6c055850f12ee 0x262450589cb0692 0xf0c3c187850f16) (w 0x741f383eb086e 0x1794305896e8043 0x262421b850f06c2 0x249c4b3801d1436)) (q (w 0x27d42a384328467 0x1f4c7808f9b0156 0xf9c01082330ece 0x249c21b801d07d6) (w 0x15cc2d3401d92ce 0x1e0c3e980ab0e22 0x864041402189ae 0xc5419488450107))) (q (q (w 0xb5432a423392de 0x1fac3fa8e490e1e 0x2ac2d485470f4a 0x282c4e583491f36) (w 0x8cc20787850f16 0x25bc26b8021131a 0x249c35a85c1003a 0x24a41e180fd12ce)) (q (w 0xcc445181230226 0x252408f888513de 0x27bc7a385070942 0x19c192896e803b) (w 0x102420783e513fa 0x198c0a489e685ab 0x8cc1fe8b0713fa 0x336c2d388a30ae2)))) (q (q (q (w 0x272c354896f09ae 0x47c3c4878b0ffe 0x7448381131252 0x24a416a89490246) (w 0x47c44283c30226 0x48c00e890713de 0x12cc71e401d8a52 0x1414277841b0022)) (q (w 0x2740528edf1cde 0x23c196884d01aa 0x15ac3d380bb00de 0x1a0c604895e8293) (w 0x10b403385051aba 0x2740a48bc303fe 0x4c400e856b0f4e 0x8640ac89071cde))) (q (q (w 0x11cc27181b08293 0x3e40d5850508ee 0x8640fb40f98582 0xc1417f8b8a8363) (w 0x25bc69280d51542 0x146473a84290142 0x7407c81b10ae2 0x39bc04481510262)) (q (w 0x52410c85291292 0x241c09885350176 0x14d207cc52902b2 0x4428241518a52) (w 0x28604f80a10e3e 0xf942cd849f1ca9 0x6142ae85f70042 0x1c7c01880a10a0a)))))) (q (q (q (w 0x4c44b38927013e 0x25240ac89071cde 0x3b22050c96f110a 0x6c65c081859552) (w 0xe4216818500dd 0x35425a84b70362 0x22410c80bd15ee 0x7ec02b8a1e830b)) (q (w 0x10a400684e315ee 0xfd2006c2190a0a 0x6c415082990bf2 0x1e0472540579702) (w 0xc841b48e230ffe 0x17744c689890f12 0xfd40108e3b1bc6 0xbd455485f70cc6))) (q (q (w 0x12540a9835d05c2 0xe44b7805701be 0x12043d287470852 0x22140d38967124e) (w 0x3302010c9490b66 0x1a1c00880210ae2 0x61457a800d0d06 0x5444b784d70142)) (w 0x14a44a4814901f2 0x4c400e82190112 0x241c28381571cde 0xd82b2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,2040039),(2,1491011),(3,19949194611137382822494212),(6,626472619145972275313273405527),(8,14161658060),(9,14631420108),(10,544750442702763470776028938353),(12,15975150599754777567237),(13,1139547609889358012),(15,56831149707677812535844767440579002384),(17,127008962437172),(20,421967749342159459622661945971799740309508),(21,1153058958997176519),(27,139103053660317),(30,28412966742127634680979463),(32,15200535985588822810646),(33,4169432588350080278567),(34,10551960982613777399815),(35,136901614182452),(38,4169401061504629309457),(41,855785096552194183),(44,131406673617037),(45,69823804902882792161992756),(48,896320791733747847),(51,1376296),(53,12617996332615759814681),(55,139103523110999),(57,1261030437598470149),(60,89464680084040120937947153),(64,53171412006152339592386521243599675438),(65,67706339868491292473434247),(72,13577366650333441073193),(73,828762946817654836),(74,92369178460297),(75,16980353230),(77,886432170521907877958759800902),(85,193520556761167),(87,10920981455022487576612),(88,53174637196502568512741222653192445960),(96,8449572657244570042420),(98,4543804500452599660038323503693957),(100,1139537709519003701),(101,9150589484786903531640),(104,68914638489795267929342052),(105,8080520668986331078804),(114,13577312605488510992463),(116,1751958533391704108),(117,62870636581019528467644549),(118,68177841971287),(119,8707908163813708087502),(120,138552827101237),(122,193520556802065),(123,16912351285),(125,1117015317564457080),(134,12618644919139875610694),(135,8191345248066774179987),(136,84122639949876),(138,67101286662874168533590068),(139,10537312390),(140,10000425012),(141,626472924292355033778394767401),(142,138548733771828),(144,6789117975588439728263),(146,10268876852),(147,86321663090740),(149,12013690932),(150,10000310324),(151,702645114753835061),(162,8214675502402940111637174663929862),(167,212945636025492529259076435972),(170,2150175606465101724096830399414301),(174,70126220964859119521947820),(175,1139532216121892960),(179,999917328065290387),(184,819742003801809029),(185,963857191877664901),(190,93702598165046503502168070),(193,1139528916379344948),(195,1585335794821365789),(196,479164098140114835557433659434000065962004),(197,1010265462141191375150966825026),(200,11807303344999421419545),(205,2150158270771006118225883240243209),(206,3837359668178327298056),(209,1126030763156365502),(210,9445872500154771431545),(211,436899197472710678),(212,860288146155643045),(214,34155364407820619358609416),(220,103915459944500),(224,67102393467518591308046478),(225,68723436609558),(226,1130504672009945140),(227,95119098552372),(228,125352446558295),(231,103365100068916),(232,549693740342265192475662622772),(233,140752925188311),(241,846777896962129972),(242,307041169708493860410606764060),(244,76473745600622027148542038),(247,262473514794756239832709087236),(248,124809335308309),(249,8080529676185585819798),(252,138555176222816),(254,508960090381336636),(257,5866771763054439981108),(258,68177842012247),(259,828760198978109492),(260,118209782145156),(274,66527433310268),(275,548888),(278,10920940921525658525704),(279,9445732883066818846870),(280,855785096552300596),(282,10773132750418941878276),(283,10773348923201055662093),(284,10773348927599102173188),(285,138548666638360),(286,846777896961998900),(289,92919806599220),(290,125905424130100),(292,136901614297140),(293,8449455560357066211380),(294,125905155432500),(295,846774597487591476),(297,4807386691198985414621306823934005),(300,2150190453584585897409895756611588),(304,846777896022474804),(306,56628540022791),(307,103916265185332),(308,54504352009753514187822073206347735048),(309,9335083923479846879284),(317,136903559741526),(318,139104932839644),(319,81922609283096),(320,1441218408191868973),(323,846777896961876020),(326,990907379897016372),(327,138555175993397),(328,8681151116851648422435048407883805),(329,138553498476640),(330,14832746653),(333,7637807818416556523665),(334,101716168220724),(335,846774597486805013),(346,125359358976096),(347,64987363579003348823711877),(348,32038858770779428822024222),(350,9224407986828687663287),(351,14647106643980540108804),(353,846777896962039860),(354,111225344837124888237309997),(355,12483674284),(357,1116976830227726456),(359,101717107875892),(360,139104932306996),(363,13577312602189103489072),(364,126034501461787381667758092),(365,101717107744820),(371,1445703312832929799),(373,130302598029444),(376,12282388532),(378,851282595698409525),(379,13208337187765825708079),(381,101716839407668),(384,963870386418819095),(385,1135033558257049705),(387,138546787024920),(390,12819341489),(391,12550823988),(392,123159664599136),(395,842263300809064500),(396,1139534964633034804),(398,299613528476522270448089767940),(399,563012082338349085),(403,7181353014),(405,1116994424628510773),(408,391843407708020765),(409,15034097808),(410,138553901129830),(411,1116994424628641845),(412,1135011022429847605),(413,103916265316404),(416,968376734893375635),(417,139100905775156),(418,69217939977452939333476404),(419,130870057134768111030018056),(421,139100905906228),(422,846777897297674292),(423,103915527053364),(424,1121496923536261172),(425,100067571884085),(426,1153058409375260724),(427,100615985504308),(428,828760199582089268),(429,76169374120717993496444980),(430,139100905914420),(433,279253416688271382),(437,9445872480361213517876),(438,3579060207451390656543),(439,10537312308),(440,99140034721629317116977231),(441,563003285104361501),(448,828762948294066228),(449,1022418281489924148),(450,968361341596360756),(453,990910128676118580),(454,68916889231285581740482612),(455,1139542110049198132),(456,874017103607209583076580728841),(457,828760199649271860),(458,995413171164913717),(459,9445872513899069415476),(460,1121500773101920308),(461,77379554481075164693127313),(462,9150652539579464089653),(466,1139536065151549495),(467,828760198978150452),(468,126032730542820661523546117),(469,1139537163924217958),(470,15436669079),(471,828762947757178932),(472,1139533316036747447),(473,1044962122311327951),(474,4612194947727215501334),(475,227054990057503),(486,14020088508101261893661),(487,307041168527758110209454997532),(488,1121496923536334900),(489,1031425481684066356),(490,9335092916379678318617),(491,140754468184116),(492,109411407282228),(493,990907379896852532),(495,103915594154037),(496,544746211462394819574118883380),(504,83571004678231),(505,105015642783903),(506,131407076245678),(512,1031427681043161140),(513,76472970796802796344737844),(514,344407132109430560218469254832075298775062),(515,12101532542245418876933),(517,1441214007326769169),(520,16913375373),(521,5679322303327265587248514809929736),(522,13577871053491303882793),(523,67102393593621030745907342),(524,1842040974185308206),(525,116008275722372),(526,1013425378033901716),(528,68457533957671617727177258939336278022),(530,1459221259950268420),(533,4169419077553211621384),(535,125358687567925),(537,436899747497435206),(540,76472970796802246588964916),(542,6789185535630768283700),(543,3837386685925652897799),(545,8191322758109539254407),(546,139100570230836),(548,126458200178887),(549,76473745600620375599136820),(550,126457663250566),(551,968382234062151812),(552,74961850249135622187843636),(553,1017928976788996268),(555,138003474841748),(556,5192910948732926490505913306120244),(557,9334881259297323515956),(564,1139514621855866932),(566,15053020595190753755202),(568,41210733373241923646846000325643501688),(570,86321663098932),(572,139103321907359),(573,1035927981531652233),(574,1261038133911388167),(575,202317321011297),(577,99143871166988697640960004),(579,9334737104521325355032),(581,8276134276314787336632057165553712),(583,508960090045734943),(585,1002816059063748978364282757126),(587,1040432681274720431),(588,15436669071),(590,8117414155484079988869),(595,1139536060789006388),(596,1477237858758156356),(597,13209454081026391023695),(599,15348200035464847679556),(604,1062975421308510260),(605,84631596599089313817501704),(607,1139547607271923764),(608,1153060608868475070),(613,1134989028707237940),(616,193522435891277),(617,1139533865389334624),(623,136349710483552),(624,9150598490336890331256),(626,9445872513898734010420),(627,1126021964915638383),(628,7564011834922329342097),(630,139104932519988),(632,1139531116677685405),(634,70126147029240944149037108),(635,623988277066311086771828523061),(636,103366442246196),(637,137454121533589),(638,7933032301282316247190),(645,1382790498151249048521751127997607798269591556),(649,828762947891413044),(651,59243416400315122732539956),(652,14966907031),(657,4169401060401426366472),(658,1116994424628510761),(667,8560320698770512724020),(668,8449347462419258081413),(669,544992732268142614),(670,262472305979671133941301526556),(671,12101528030948404568089),(682,153933305790469),(683,4169401060402500149270),(684,1130504672546816052),(685,124258908332084),(686,950360687451996212),(690,9445872502354197463197),(694,8560320677882342178868),(695,67102135271649454511538321),(702,1540281106178498585),(703,122407650373614628820762655),(705,140752388317374),(706,1134989028707213364),(712,8449613206687204286623),(721,4169428084752600760407),(722,3579060207450451075097),(725,279807395833728110513388732462),(727,12101573074643205824517),(728,9334975842585475784852),(729,53332153065494),(730,136354743910424),(732,4169432572404678443025),(733,14698143901),(735,15436906723),(737,15680241424942858838024),(742,12101573075742046683204),(743,7464738912279247193402485219074065),(753,13208377720715449131055),(756,136904499503200),(757,138555109081189),(758,138546787385430),(759,193520556695583),(760,1139536064412590180),(761,8523364151436311257238),(762,69822218027972258880102425),(769,117658012811350),(771,7600977380114030616710),(781,15301812329),(788,262473513798528459466831339524),(790,1153060608666755229),(793,4169459613798484131857),(796,175934544945193),(797,15301845104),(799,1031445275040849972),(800,138551150108828),(801,69521425950599287018021011),(802,13577312604388730732561),(806,202866808307799),(809,139104932839581),(814,1396149423549374486),(815,10330604557878645956628),(816,138554371571884),(820,1648378493358686254),(848,8412152194057900466201),(854,125356540403766),(861,262463237744553761984097697801),(863,8560320695475333529748),(867,4169459615997910106153),(873,139104931799103),(877,1441220607818932253),(888,138555176222744),(892,136901412257846),(893,89168609670513698986409990),(894,1139548160517324957),(897,1823994134176776196),(898,1842008532686258180),(899,67102725648525156399825031),(900,31435871731111196889497625),(901,235852828254300),(902,11843318661460032880688),(904,58492522465415955934092620724577951773),(906,3318031),(908,3481873),(909,3547409),(911,108313439338637),(912,307042076661112988414421516332),(915,3449113),(917,3514649),(918,3547417),(919,3318043),(921,3514653),(922,3547421),(923,138555109081141),(924,3547423),(926,3252517),(928,3350821),(930,3252519),(932,15089896044747857125382),(934,270242367599198228),(935,175930249445405),(937,3547433),(938,1261038134314082312),(940,1783483730447679532),(941,14499618272979467206722),(942,1819512527466643500),(943,1842030525603495980),(945,1030000268750797968886900924438),(946,10921017453581997211673),(949,3837283093786361233416),(951,3547445),(953,563012082338177053),(956,3547447),(957,67102393472023290447011975),(958,103908010024982),(959,6652887871751647589935397692555268),(960,13577312605487772336169),(966,3547457),(969,3252549),(970,3318085),(974,3023177),(975,3481929),(976,3514697),(978,14942340130748496445506),(979,76472675441731484377055377),(980,14610298737421724516418),(981,3006815),(982,3318109),(983,3318111),(984,968389374981496855),(987,3449175),(989,1044961022799282309),(993,140752186753183),(996,262472003637517751443241058334),(1008,3416421),(1010,3481959),(1023,3481969),(1027,3568541228425153693567262598823283845790638102),(1029,49187358565167906820731697376048496644),(1030,12138466566639385706544),(1035,10330568524685056909337),(1038,508966136084504593),(1043,4169180355983011160084),(1047,4612194984565083021341),(1049,262463237929012188375112933380),(1056,1657391190910001193),(1067,1117012568181407864),(1078,262463237929061735117369688068),(1082,14942159953224739758086),(1092,1657393389933207569),(1097,391847256468676633),(1103,262474118076966323544475885574),(1110,8560329705974331129990),(1111,9150409303414520447096),(1113,1139537714419056815),(1115,4169432573504190054417),(1116,1265559328744988697),(1118,1540287703248216083),(1119,423386195406536724),(1120,1396149423549374502),(1130,689112319263146014),(1136,463924094242054224),(1142,16912425072),(1146,1139548160517701693),(1147,140754468700333),(1153,10920940892388331790341),(1158,9445872513899271258316),(1160,1612349146651205719),(1161,4464580496829645774873),(1162,14647012049144898576388),(1163,3209981193195327004680),(1164,828762948696899734),(1172,1116972980930379896),(1174,9445872498503289585822),(1179,69823804943402543954854023),(1186,59847953106111429574983815),(1197,111225344864159682288812109),(1202,122414069709916001290829830),(1204,1783483730783207455),(1206,614084757932705243579309858936),(1210,175925887426591),(1211,188023401332823),(1212,1153060608130384091),(1213,76473782579684608089497653),(1214,3579082725447514112020),(1216,125356540370998),(1217,3468379737509561810952),(1218,3800466176179530096665),(1219,12618009843414641926169),(1220,3383639),(1222,3383607),(1224,154485544902678),(1225,279253415144636436),(1226,3416445),(1228,9335097462319832473764),(1230,1261055728110739476),(1231,933473892937211103989964414984),(1236,66528037273641),(1239,435607954930828453738943761955108021223430),(1240,139104932954332),(1241,421967083977700032731452289480930111832068),(1243,1010265461698437987236542169117),(1245,435607954930828453738943761955108021264390),(1246,1012731970867714610003559235590),(1247,470472832268456805746699124823),(1248,828762947891486870),(1249,828762948696793238),(1250,29319845718411576177057817),(1253,3514721),(1254,2892097),(1256,3579091732649252192304),(1257,140754468831420),(1259,139104060407996),(1261,32989040074774),(1263,4169432588352093732872),(1269,8486011239495138730032),(1270,34155991633139125805260808),(1271,1116976830227611700),(1274,262470492037476332793191841836),(1277,21476286524),(1279,1010196854899879905402200621122),(1280,21476401200),(1282,508939745993367572),(1284,105015844151461),(1285,3416373),(1289,12819292332),(1290,139104932921528),(1293,3383655),(1295,9335052421375286984858),(1296,16980385980),(1299,125354527137816),(1300,1121498015665127448),(1301,138548666081304),(1302,279807698139001511263657599014),(1305,194070715285591),(1306,61151627840759837453125275979012874288),(1307,3023129),(1309,139103389237426),(1310,3449161),(1311,20856405592772658119983110),(1312,3837359667078345834504),(1313,3837359668177857462280),(1314,10920940892388331929625),(1315,140754468847838),(1317,140754468716734),(1318,31433842382078812268707848),(1319,9335097462319832735908),(1321,3449129),(1324,14906410425567597264951),(1327,139100905914525),(1331,1017933926738911415),(1333,2810167),(1334,9187334333253415149718),(1335,193521630584926),(1336,23689936956),(1337,1751958533391613983),(1339,193521630584924),(1341,1044961022799282285),(1345,4169401048307872350216),(1346,508960090381336593),(1347,270242367599198216),(1348,4169401036213244305413),(1349,31435023104310517017395208),(1350,436899746759032880),(1351,153941761531912),(1352,1787965337157812228),(1353,8191196629828961018006),(1354,139103053660188),(1358,153934379556886),(1360,4169428084752600719382),(1361,122060220710935),(1365,8191322758108935544991),(1366,12101573076292473503812),(1371,34156213174255431157792848),(1372,34156139369260889183748144),(1373,1157562008733712484),(1374,141303955292272),(1376,500914421643819640010504582637496452988972),(1377,680100174420451336),(1380,3837283093786361249800),(1381,3579060206899621445640),(1382,4169401048307872243732),(1384,270242368672964630),(1385,34155954870289454520934425),(1388,3579082725447514095624),(1391,188023401275414),(1392,3481897),(1394,463918594066161684),(1395,1261038134985170951),(1396,2629913),(1397,12101573076290661130248),(1398,3800421121490753363990),(1399,140754468847806),(1400,7464798320405253631385951831597073),(1401,819741999438700567),(1406,46525129951315658936051423037645537286),(1407,67707446749699107198189704),(1409,34156213156237184156172336),(1411,1126030763625996447),(1415,62870636653085369849487502),(1417,62870636662092569238446216),(1418,3468379737510635577366),(1419,3579091736498750930966),(1421,138553766936629),(1422,137454121574547),(1424,100615985537171),(1428,175925887311889),(1430,1044962122512515238),(1434,1153058958661370015),(1438,9798992004),(1439,7637744768020833730696),(1440,1139547610358988974),(1442,544992733543456799),(1444,139104060448988),(1445,12101532542246559785030),(1448,626464157218722868461999202452),(1449,117655261208647),(1450,1044962122310688903),(1453,12101951378660031537177),(1454,12101573076290526912520),(1458,1477237858623922246),(1463,1076461478293684399),(1465,13208364209916567019527),(1466,137453853196399),(1468,16913301625),(1470,66497856797758229383905413),(1471,39715351877986009869311789911239737490),(1475,4169459613798484131888),(1478,193528878473313),(1479,29059702832),(1480,1117023564505792702),(1481,1130533264211607716),(1482,1153043562075881631),(1485,9150296695275450998807),(1486,76473782579620835676889141),(1490,12101573076292473487368),(1493,13577880060690827116592),(1495,175929444237329),(1496,14647012062339038109700),(1497,1648378493358686247),(1499,1139540462862303411),(1501,61151627840759840220177423281523654704),(1502,1585320401323122719),(1503,1153058959533662367),(1504,175929444237353),(1506,15906668685),(1509,1396149973036507155),(1510,1117018059497611305),(1511,14315123789751604518916),(1512,130307430523052),(1514,125358687887446),(1515,122603667595361),(1516,4169428084752130498582),(1517,262463237855234218180017823750),(1518,7464798320405253933127126865420336),(1519,53198639737299335484866695),(1520,125358687854678),(1523,66527433293872),(1525,1585329197751697485),(1526,9335065877741229113385),(1527,153934245339143),(1528,1396149973036556313),(1529,15975303740284385574934),(1530,569517103203430547493825347719),(1533,544758600885731275451612209160),(1534,9150553421901131186296),(1535,136354743689336),(1536,933473892937211103989964546073),(1537,1153060607727427743),(1539,9298127387684947132540),(1540,1126026915335233695),(1542,886453928013460628651850924055),(1543,15680241429891399680048),(1544,6490633536406168386434417777876998),(1548,168797668150216573936684183442075429158916),(1549,120960709066900),(1551,19949194611138482535448580),(1552,140754468454511),(1553,175930249535519),(1554,12101532540045589946385),(1555,15301812336),(1556,1441214007326769197),(1557,8523413684433733386406),(1559,120960708673605),(1562,31433842382078812268691464),(1563,8120721449),(1566,1396146123605008409),(1570,1819512527466668073),(1572,3837202016899514548249),(1573,31434100668027089981849608),(1574,130857119236286),(1575,122060220711062),(1576,122060220317767),(1577,279256163923705876),(1578,9335169515514481582200),(1579,9335115471767049961629),(1580,235851754471504),(1582,3837283092686849622024),(1584,227053312335894),(1585,3579091732647842619414),(1590,5192923331760982481090457103941790),(1591,12913148744694349021214),(1593,31433842382079911780335624),(1594,12987985065750416711748),(1595,139104932839614),(1596,2292169806060729590862042806558728),(1598,123159329734855),(1601,999917328870326343),(1602,56826413324834500674486412),(1603,1126021964915531887),(1604,3579091732646768836616),(1605,1787965337627672585),(1607,34088887443478),(1608,139104932970718),(1612,1153058958997176526),(1615,1139547610224754860),(1616,66498484090639526938181777),(1618,170427993546777),(1619,130307430326404),(1620,170431214968879),(1621,8053768216),(1622,1585320400517718047),(1623,11990775497364351410180),(1624,544992736026787920),(1629,828762947890700311),(1635,968375087236694163),(1636,13577312604388730871825),(1637,4169450606599229636625),(1638,196820165517391),(1639,34156213156237184021954608),(1640,76473745645596442985504816),(1641,9335178527112722612397),(1645,1585320400987488287),(1647,55616491367525793297211525),(1653,14906410425567597223965),(1655,13577600837514064396392),(1659,9445732866023918813356),(1660,227054990180374),(1662,1031445275376517253),(1663,563003285842878486),(1664,3579060207449779937300),(1665,1540278906014588953),(1666,6490680590218210865775342847918111),(1667,1126026915805282482),(1670,175925551824927),(1674,9445732861074572828822),(1676,32040297639329678275895302),(1677,25233924209),(1680,140754468716764),(1681,8121090135),(1682,124809335308436),(1683,68009715161149554038136982),(1685,16643915863),(1687,1153052361591603359),(1688,1139548160517439645),(1691,1139547059999326328),(1692,262473513798478917671705632772),(1693,1441203012210237461),(1695,824256599485046934),(1696,391851652166107156),(1699,175926021529617),(1700,1612420065218322502),(1702,130307430326444),(1704,3468235600881009205267),(1705,8523395679382683246727),(1707,1153058409173942441),(1708,153933305790481),(1710,463918594066292758),(1712,66528037576796),(1714,1657386792662138897),(1715,138554371571901),(1717,2695489),(1719,175926021627933),(1723,4058752127205888016406),(1727,15436030057),(1728,1153060608801169580),(1729,1396163717401862169),(1730,1860034479021023257),(1731,193520556818509),(1732,9445872513898734149806),(1735,16040902799),(1736,55616454456021597966966920),(1737,16710811672),(1738,16711024664),(1739,136354475475031),(1740,252559716987521837668862312452),(1741,508960090515537961),(1742,544992731194376212),(1748,175929444253713),(1751,12101532540046865457220),(1752,8744747577974843482260),(1756,8560329705974398263431),(1757,119687567288493311217205314),(1762,1860043276791767065),(1763,12987985065750416695304),(1766,1071984270166999175),(1767,18610530701354691351287750754771795977),(1771,10920940892388331913241),(1773,33551602663459632861003820),(1775,1540282755446136851),(1776,1585329197751574557),(1777,1819512527802261548),(1779,76473782489586229948162196),(1780,126457663250599),(1781,12101532525199028715525),(1784,13577312605488242360365),(1786,1842030525804879918),(1788,2535563670948496279326199804018734),(1789,279808000370424893023302664236),(1791,12101532530699741241369),(1792,13577312604388730732585),(1793,1819512527668027438),(1794,15089828501747556081668),(1796,66528037576798),(1798,1819512527667970077),(1800,12819202207),(1801,391843406231576596),(1803,435607954930828453738943761955108021256198),(1805,75566350228087963141791897),(1807,8264965591174996852832),(1808,9445732859425305387158),(1814,53199193144132843315757192),(1815,62870046294216368882516103),(1818,950363987329343654),(1821,6490650879657268016648745268994077),(1828,13504412838869617721399),(1838,544992731194359816),(1842,139104932823228),(1845,495453140528382039),(1847,9150301217023463555192),(1848,9150598493085333971064),(1850,1117015316825890936),(1852,1153060608264356014),(1853,194070715228182),(1860,170437120548886),(1864,463918594066292761),(1865,13614206090334710210577),(1867,122113314206249756458860573),(1868,137452846440607),(1873,1117016417612955768),(1876,75566350228091811432489110),(1877,1540282755446136839),(1881,9297983259302731743356),(1883,1585329197751697425),(1885,508939744919584785),(1888,1116971880478351369),(1893,508960090515554321),(1894,175929444237357),(1897,175924880678941),(1898,11363464594521126412293),(1903,125358352932996),(1904,391846156621307929),(1905,1153060609606402205),(1906,140754468593854),(1907,15680241429891131383856),(1908,66523205148692),(1910,837764099362381959),(1911,136354743648361),(1912,99143871166988698312605766),(1913,125908712800453),(1917,1153060608331407517),(1918,15975889274215164805145),(1919,4169401061502011777044),(1920,1441321209106374676),(1924,9445872513899338244253),(1926,1261055727171215367),(1927,14906410425567597281333),(1930,1044962122512392367),(1931,25233924137),(1932,15975348768584749072409),(1934,15435898921),(1936,711652309847171095),(1937,9150661540731338219640),(1949,1842034377115516977),(1955,136354743648309),(1959,1008928926440464542),(1961,16711024736),(1962,67103020796430335752716433),(1964,15301738549),(1965,1139536614974398628),(1966,136353804386401),(1969,105015575683230),(1970,1139532766213562525),(1972,887271256247050257),(1981,1153060607593275551),(1983,13208332683068834242601),(1989,589328980125787105439928926342),(1990,4058752127208505663510),(1994,262470492037476332793191866409),(1995,14906410421715883859997),(1997,193520556679197),(1998,175925551816745),(1999,77380587507724103134396444),(2002,168797668150216573936684183444274720972806),(2007,123159664853113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa473c83df0d9d 0x86047806e803b 0x15e6c08a130981 0x1b3a037cdb900cd) (w 0xada044c6cd17a2 0x3449d40a18252 0x82448c400d82b6 0x11a41a68287038e)) (q (w 0x100403340f985e2 0x546074873a8293 0x2164033842f0d41 0x46a0a9c69b0c06) (w 0xc499860d19a2 0x54c49c8067064a 0x177c77387288237 0x1fc56688270302))) (q (q (w 0x9ea0a9c3250c1a 0xc04202411b8236 0x7a42c68931112a 0x1a6c301885904fa) (w 0x158408d88f900ce 0x31243698c7882b7 0x180c42c84d700fe 0x974192860d0d36)) (q (w 0x23e403380031266 0x24e40ad892f0236 0x4c78482f48237 0x1f0c15d82c10036) (w 0xc5a08ee518ee 0x18b20adc6ed0d52 0x135c17a8ab70c8e 0x24cc3058b35125e)))) (q (q (q (w 0x198c16082bb1272 0xc5a086a90dca 0x3b9463b801b0ae2 0x14c12941858dda) (w 0x2dbc0b980f3167a 0x23e44d88a6d0712 0x225417a83ed006e 0xc14185801b030a)) (q (w 0x1b9463b82bb0582 0xc1f28b411dca 0x1aa408d869b0c06 0x149c2ce40f38dda) (w 0x3b9408d8d5712f2 0x323a0b9c6ed18ee 0x5cc1c488f90602 0x6c17a83b9006e))) (q (q (w 0x3b9463b82bb0582 0x1bb408d80031682 0x1a6c301885901e6 0x3cc3be801a806f) (w 0x1a6c30188590602 0x29bc497401b91f2 0x24e42b8801b0b12 0xc041b387771396)) (q (w 0x1a6c301885901e6 0x1584497401b91f2 0x6c13e854314ee 0xc041b387771396) (w 0x2164079893911f2 0x29c200dc69b0c06 0x150c4978a77072a 0xfec0b9cd890a4e))))) (q (q (q (q (w 0x1aa449c80370036 0x5ca00dc0f30dda 0x24e400d818507fe 0x6e07986ed0d52) (w 0x26c401bc647156d 0x31dc04b86630ae2 0x1aa477280f38dca 0x135c00189330c16)) (q (w 0x355c1d2892f1272 0x11c25f88f90dda 0x116a0b9c11b0036 0x7f20c2c4e50a02) (w 0x3d3c1dc890d0a86 0xb041ff8c9f125a 0x5cc1f281850576 0x355c47c83a5125e))) (q (q (w 0x1bb400d8047097e 0x6e08d89390d52 0x3d5208dc4db0c89 0xacc03341738432) (w 0x6c61228066830b 0x446088812b040d 0x7a64948e6f0ef5 0x19a0fbc6850479)) (q (w 0x9745454087810e 0x7fe157806683f7 0x5860b082db0701 0x8ce305862112bd) (w 0x226211ec68f060d 0x182430a889b0046 0xf941048230848b 0xc941dc840d050e)))) (q (q (q (w 0x1e3407c80671352 0xbc4122869d1026 0x3e428f88a281f3 0x1a7478c881281f3) (w 0xa7a118c3250c46 0x4c4104817b049a 0xf94118825506fe 0x204c3c6872d081a)) (q (w 0x188c4d4869d0772 0x19c45183250d42 0x225c07c82cf0492 0x229417885070a3a) (w 0x427688a281f3 0x228445280f9112a 0x3ba4082831c81f3 0x91600088f88463))) (q (q (w 0x94e2c785950025 0x141214ccb930da1 0xa7e07e8107152a 0x32a150c17707a9) (w 0x87466f40cb896a 0x2e00580d0855f 0x3262068c21b0735 0x13cc32142b38006)) (q (w 0xb5631e8dda856f 0x5217ac6051cd5 0x15dc0ce4015842a 0xc760018b90833b) (w 0x112a1c0c10b0751 0x1374026439589da 0x10e17c8042809b 0xf820e8c21503a1)))))) (q (q (q (q (q (w 0xcbc033439b842a 0x8fe11f8066865f 0x19a0e3c1c700cd 0x18ac03343a98c5e) (w 0xe261c4806687ab 0x19a196c32d00cd 0x23c03342a5854a 0x2360468066811f)) (q (w 0x19a045c08b00cd 0x90c0334085810a 0xe1e1c380668487 0x19a167c2cf00cd) (w 0x9b403342a7854e 0x9be137806684db 0x19a138c27100cd 0x9d4033427784ee))) (q (q (w 0x906120806684eb 0x19a123c24700cd 0x9cc03342a38546 0xa7614e806684e7) (w 0x19a023c04700cd 0xaa403342ab8556 0xac615880668553 0xa0a033c2ad00cd)) (q (w 0xa2c14242838516 0x9461458250850b 0x18da04ac28b0129 0xa2c31a42ad8516) (w 0xa2e145833687c3 0x313a19bc5451779 0x6c42eb44018b32 0xa261448066880b)))) (q (q (q (w 0x10be17882db0585 0x21ec44c800b1079 0x1076277841c8017 0x37a225c6fb1819) (w 0x116e04f832f0116 0x11a61ff866d0639 0x11de4b3800312b1 0x25244b7841513ad)) (q (w 0xd94025886c882b 0x4a4282436986d2 0x11bc62a84eb0852 0x18846918938893f) (w 0x1cdc0d844a18a3a 0x174c2eb86250cae 0x109c2ff85bd12de 0x25ba259c5270942))) (q (q (w 0x149c25084b30466 0x21147608aea8943 0x1d4c11480788967 0x12cc15687a30bb6) (w 0x7c461a4079908a 0x25bc156832501de 0x1fc213847308de 0x14a443384a10452)) (q (w 0x176a0f8c5270abe 0x149c21381f1055a 0x1c9c209853e83e3 0x1fc3a78787147a) (w 0x97c013877e8827 0x294c45e8a45052e 0x14fc03f84370f6e 0x11c4094845684bf))))) (q (q (q (q (w 0x19e4331858d160e 0x97a238c21f12de 0x15fc3ae425f947a 0x308c4c183c9096b) (w 0x199c451813d035a 0x1e1c3fe867908e2 0xc94209888504be 0x191c32b896f12e6)) (q (w 0x12842e0848103e2 0x1fc21b892712ce 0x14a44338e91120e 0x109c28e893b12be) (w 0x46a0d6c5270abe 0x257c21b80790c8e 0x1ff44b788451276 0x6b4422832304be))) (q (q (w 0x219c49384a10b82 0x147449d895f0a52 0x2bf203cc527084e 0x504190831b0746) (w 0x5ec0dd840f0812 0x1ccc3c28885117a 0x282c05289890e56 0xd2442287670eda)) (q (w 0x219c4938967116e 0x2eba04cc099086e 0x50642284b31ad6 0x2640838885014a) (w 0x219c11481b1078a 0x26742254099886e 0x286c39388bd02f6 0x10dc3c187871312)))) (q (q (q (w 0x241c1678378835b 0x350434481310286 0xec0d6840907ca 0x10dc4938119167a) (w 0x221434b83cb01fa 0xbc45b8845014a 0x2642ec8d2501fa 0x10dc29488670942)) (q (w 0x25bc03c893b12be 0x25cc2af84270a3a 0x2c4451402f8a4e 0x4c409e878d0e36) (w 0x12cc1948ac90f46 0x16b427088451d82 0xba04cc4c90b6e 0x25bc04c84a31692))) (q (q (w 0x14a4433895f086e 0x157c213851d1276 0xbe23985270942 0x522058c4b50571) (w 0x6b61cf83e30d2e 0x6b415c80b100d5 0xc8418d8dc5120e 0x1e344c4874f0812)) (q (w 0x249c4b388251032 0x25cc44283cb086e 0xf8c0a4890680d7 0x25cc1cf83e70d2e) (w 0x19dc3ce8ef08163 0x1d746fd84cd0f2a 0xc8418d80b113ea 0x259c2e0874f0812))))))) (q (q (q (q (q (q (w 0x25cc44283cb124e 0x39633280e48163 0x322c0c081050905 0x22f407287a90f26) (w 0x262451e87270ffe 0x2c43c187870f12 0x10dc49389670b82 0x1ac35c8549110a)) (q (w 0x1ae4b988850796 0x2fc4c180d91d81 0xfb420d85311146 0x145c35c8143191e) (w 0xa9c15283b9120e 0x1a2c2ae824f059e 0x141420e82c7080a 0x6c41b783171a4a))) (q (q (w 0x219c28e893b0d2e 0x15ba058c5270a52 0x228c48385710262 0x340c4bb8adf0966) (w 0x207c4c48a3d0afa 0x14a443380b11032 0x149c28e893b086e 0x6046f584828163)) (q (w 0x3943d487931916 0x262451e87ff117a 0x206440f88210e5a 0x3bc20d6c437104a) (w 0x1c143d48797099a 0x6ee03a806d1916 0x1a5c1dc836f03b5 0x133429e81f18d72)))) (q (q (q (w 0x12cc10f81bb08c6 0x6bc49389670b3e 0x14f410f81f08377 0x167c08d80e5108a) (w 0x7c60d7892712ce 0x262451e88bd0375 0x6b40f887f90ffa 0x259c2e0806b0162)) (q (w 0x10dc2948867124e 0x149c4b9851d1276 0x191c32b84110cb6 0x11cc2408099005e) (w 0x10dc29488670942 0x25bc03c893b12be 0x157c213851d0a4e 0x1ae1398376805f))) (q (q (w 0xf54077839d0809 0xbc23985bd08de 0x1cda03cc4270a4e 0x221204cc8670542) (w 0x9844b9836f076a 0x2a1c11483b91eb6 0x241c2928143149a 0x1fc19280990046)) (q (w 0x147449d84a100f2 0x25bc2de852910ce 0x36a017c527005e 0x21a2027c0df009e) (w 0xf0461440798002 0x293c1208c568163 0xc5415440db8cae 0x16f412387ba835b))))) (q (q (q (q (w 0x6a415841bb87aa 0xb1a0d4c37d06f6 0x284c19e837d04da 0x9cc59e41f19232) (w 0xa864e189c1067e 0x6540cb8eed1679 0xeba152c20b041e 0x141c18842a78362)) (q (w 0x2cf215cc52b1292 0x21c04682a30222 0x7c428088f68223 0x21e457681310dda) (w 0x250415c885b0252 0x3492151c4ed0006 0x10b435385db0d86 0x24fc12383a90f76))) (q (q (w 0xa8e27682a30d32 0x9f2188ce1f0541 0x2bb443c856b18da 0xea41888897027a) (w 0x216c50a86a90dda 0x141c00189410572 0x2f7a151c2a309da 0xcbc0518311810a)) (q (w 0x2c842b78b3d073b 0x6a40ff439f842a 0xddc18682aa8353 0xa8e1c482a2878b) (w 0x313a209c8bd1915 0x154033441b889a 0x25847488908883b 0x196412085d48897)))) (q (q (q (w 0x21c0468b3c8483 0x3c0469c8d6e88c7 0x12860e3834c88e3 0xaa2251c243040d) (w 0x3c3a25ac273010a 0x130641984bf8e06 0x144a264c43116c9 0x5be167827302de)) (q (w 0x1286167834b0941 0x22226ec2b9125d 0x2261b584a10292 0x16641fe816d045d) (w 0xb3c3548088845f 0x13ce79d846c8113 0xb34162450d9a0a 0x27d425685e0858b))) (q (q (w 0x198c33b8df1091a 0xf941f383eb0dd6 0x14c42b8835f000a 0x13f40f98012859b) (w 0xa6780802883e7 0x4a27ec29d0181 0x13c06e80a50172 0x87c10b882c809f)) (q (w 0x1c60388b5c8173 0x15142a586b71581 0x143e2678cac843f 0xd9419782550551) (w 0xd721b2c3e51c22 0x8241bb828704da 0xb3c25089191426 0x1aa41cb44a185e2)))))) (q (q (q (q (q (w 0xdd418682a8872f 0x6b612a81ac86eb 0x2cfc176849509c5 0x216a176c0a301be) (w 0xcbc176449589ba 0x14d634b88868a2f 0x373229ecb750ced 0xcbc06f45518cda)) (q (w 0x13ca2afc2150146 0xfa4298857b0a96 0x8947048cb117ce 0x6a22b7c4d70c42) (w 0x2cb4456805500be 0x6a613a85bd07aa 0x31ba266c4cd08d9 0x15f625886690f56))) (q (q (w 0x11d623a856b0f4d 0xffc05d832d0625 0x385a138c66d04e2 0x359a2bfc7591762) (w 0x139c33b45898936 0x139e35486470cb2 0x1bac1bf830b0509 0x874650406180c2)) (q (w 0x162e32b8b488617 0x49e0938b7d049d 0xe5a0dcc1b90495 0xee45ee424b8dde) (w 0x16762a58bea872f 0x16b637186850371 0x7422dbc3251a19 0x2f9a0ccc5930332)))) (q (q (q (w 0x202a0e8c325072e 0x240c17e82f90122 0x6241e487410832 0xc942068be70316) (w 0x204c3a9872d0f1a 0x203c3ff88111396 0x24fa048c6230d3a 0x184430e89410046)) (q (w 0x3a60748bce8313 0x62e5098e11111d 0x5ea17ec1311d11 0x110a014cca90052) (w 0x297c00a816b82d6 0x15ac35484eb1d32 0x3064331895a872f 0x1ad41f2865f0dd6))) (q (q (w 0x110e2b885310d52 0x245428d84c90f51 0x17462744c98262 0x10c42e3853700ce) (w 0x35342e585d101c2 0x306460d800716ca 0x13240bd80fd1a76 0x19dc33186eb1ec6)) (q (w 0xee418a89d70c8e 0x17bc2218225081a 0x1aa435a8005111e 0x14c42a18507064e) (w 0x1e84409872d0f1a 0x203c3ff88111396 0x267c03a806d00ca 0x346c2758e090ae2))))) (q (q (q (q (w 0x110e47d890509ae 0x19dc2468ccd0f91 0x35fc00284c98cc6 0x26022c9c53109ae) (w 0x1bac0c5834b19a6 0x1ffc22181dd0b26 0x203c2a185711436 0x346c6b08e091012)) (q (w 0x23ec19388ff10a6 0x35fc2908507120a 0x23020c5c6930d52 0x7941e78b650bbe) (w 0x191c07286770e22 0x10341dc831b13ae 0x14c416682250502 0x1ad47048cb10a86))) (q (q (w 0x204c3bc878d0d52 0x272c3d088091436 0x1a7440787ff1022 0x219442f80e589ae) (w 0x1d145d8817c859b 0x1bac3318df10eb2 0xf3e1f283e707d6 0x1c0c18d89b30eb9)) (q (w 0x2f2c112840d0502 0x267c0368075079e 0x1aa427584d701ca 0x1ffc40987790f1a) (w 0x4a1e7c69d101e 0x16ec698849b0ce2 0x60c1b783430736 0x12ac3e445938d52)))) (q (q (q (w 0x210c2c988831f36 0x267c2a1853100f6 0x13ac28385a71962 0x272c4048a1b000a) (w 0x203c3ff847f1022 0x22844ae8d7f0d3a 0x164e2b585928957 0x10c422a8a8f189d)) (q (w 0x198c25585e108ab 0x1cb435483e50dd6 0x32944ae88091436 0x35fc34e88130ef2) (w 0x174603d8dce8957 0x39742308bdb147d 0x4fc28d84310ba2 0xa0417b83670262))) (q (q (w 0x12ac5e58225081a 0x13ac16683cf12ba 0x1bd40c58693000a 0x204c3bc878d0d36) (w 0x20443d088091436 0x1a7440787ff08fe 0x1782166cd7f0a42 0x329445043678cea)) (q (w 0x169c26b846190ca 0x62c16685710b32 0x204c3bc869b0dea 0x148434e88111396) (w 0x15fc43c42cd9afe 0x1bac33185931be2 0x1aa41f283e707d6 0x12ae2cc89471286)))))))) (q (q (q (q (q (q (q (w 0x8541cb8ef30805 0x60c1b7856b0b76 0x1c0c18d8e9710f2 0x20ec2558bcb081a) (w 0x267c03d806d00ea 0x1cb43bc878d09d6 0x250c40787ff1026 0x385a201c599128e)) (q (w 0x2dcc2f3887906c2 0xfac37586630b26 0x251c4a186a907ca 0xd9c20644ab8b32) (w 0x136c22a883b0956 0x202450d872d0806 0x329444b8599128e 0x1a74409878d0ef2))) (q (q (w 0xb344a0885b06cf 0x1a4c6bf8521000a 0xb3634d86f50316 0x11fc002869301c9) (w 0x35fc34e880f0ffe 0x1484429885f10ca 0x31d420f838a81cb 0x38441978b0e8807)) (q (w 0x1b9c37180bd096e 0x22c59e44ab9932 0x39411d4593810a 0xb1410f40e58a42) (w 0x31d43e4856f1846 0x21cc349838b083e 0x62c48484d10a9e 0x1e34002850711fe)))) (q (q (q (w 0x20444e587a11026 0x150c40787ff08fe 0x135c7048d610a62 0x21aa0c5cd7f0d3a) (w 0x13442a787c90806 0x272c3d08507114a 0x1ba211dc5310a86 0x15c429883e50992)) (q (w 0xefc23385528807 0x1f2c3ac8e9718de 0x322c381831b0f82 0x2f2c112840d0502) (w 0x1d40368e090a62 0x204c3bc878d194a 0x100c19a42818d3a 0x329434983cf0502))) (q (q (w 0x38242b8899f0316 0x13ac2838d6109ae 0x204c3bc82cd000a 0x1ffc23f88091436) (w 0x3946bf869d101e 0x259417b8e0c8317 0x2f2c112840d16e6 0xf5c1f286631106)) (q (w 0x1de43c68a4b148e 0x202450d88130e5a 0x166434988ed0d3a 0x62c4ae890508c2) (w 0x1de4166800501ca 0x203c3ff847f1026 0x3966bf85210d3a 0x1434983670525))))) (q (q (q (q (w 0x148442d88fb1282 0x145a072c0e51afe 0xffc708834f038e 0x8246418b648317) (w 0x13ac0d7812903ca 0xa06283835f064e 0x3aa166c6930941 0x164c104864719de)) (q (w 0x19c40b3851b0dfa 0x198c35484eb097a 0x29418280d881d7 0xadc00983f50b26) (w 0x392075cd8f01d6 0x16141ac4167859a 0xbc4167816f19ee 0x1a6c0b386f50d26))) (q (q (w 0x308c286416781ca 0xb345eb88ec85ef 0x13020b3c0e502ce 0xb3414941338266) (w 0xc42072c16701ca 0x2840098b3d014a 0x37a402e851a82cf 0x307c22a8dea80bb)) (q (w 0x13ac0bf8e5d133e 0x20443d088130e5a 0x59e10a8166859b 0x82417882cf0945) (w 0x39628e80e4866b 0xd9e24c87070899 0x2ab21dfc2470a71 0xf6621883d9185e)))) (q (q (q (w 0x3be009865701dd 0x25c6838353143e 0x2cf21a9c5bd0d52 0x146c1bf8447067e) (w 0x21a2201c2750412 0x1243a444a3944e 0x19a432e88c10fee 0x275c323867705aa)) (q (w 0x17bc1dc82c50636 0x135c4258b451a1a 0x204c3bc878d10b6 0x203c3ff88111396) (w 0x1f22162c8651a36 0x378420f85310952 0x212460d8e091962 0x11a46a9847504fe))) (q (q (w 0x2bc441482c503ba 0x203c3d089cb0ffe 0x214c26b8d1b1022 0x25c42d886510c2) (w 0x13ac28386a90a42 0x1434980e50bba 0x146a11ec693047a 0x11043bc831d05fa)) (q (w 0x1a7411e88130cd6 0x394275852110a6 0x11fc1e78442847b 0x272c002869314ee) (w 0x1a7440787ff1022 0x1a744098efd047a 0x118448242c5847a 0x1de40bb82c505fb)))))) (q (q (q (q (q (w 0xb1611e869d1026 0x19fc33b831b0af9 0xf3e53b8e0909ae 0xd040e781c7058d) (w 0x7b406c43418232 0x272c1e741ed88b6 0x1a7440787ff1022 0x110c08d883a8887)) (q (w 0x110e34e880f0ffe 0x110c4218c25128d 0x138c16f854103da 0xb420f8d4d0026) (w 0x6ec1ed84290066 0x275c3238341167a 0x7742348d5306ba 0x17742758507058a))) (q (q (w 0x20443d0869301ca 0x25c354823d0d3a 0x24242ce82f68067 0x14c411d8ca50a1e) (w 0x1e340028a771c12 0x20444e588130ef2 0x3bf423f82fd0d3a 0x1ffc409877902ee)) (q (w 0x2cf211dc69d101e 0x12a40b2841f07b6 0x12341ec87c90a36 0x38241e785430a62) (w 0x1a4c2ee850714ee 0x77440889cb0f42 0x1ffc23f84eb1aa6 0xbde072869d101e)))) (q (q (q (w 0xa4a17ec9bb1c2d 0x1a4c11d800505ee 0xce01988ed047a 0x22c04f832f01a9) (w 0x5942638b3d0666 0x5ac0fa82011c22 0x22e220851b0cd6 0x8f434982c50475)) (q (w 0xcc335831d0116 0xcd2019c4eb01ca 0x331c2898b3d025a 0x22e13a82cf02de) (w 0x341c095806f1679 0xecc2eb8ef30d5e 0x186c0dd81b10b7a 0x22c28e80330bfe))) (q (q (w 0xce27580e50d26 0x1134108800f0355 0x2592037c499075a 0x90c603408b828a) (w 0xbc42658093040e 0x300206ac16f059e 0x241442980e589ae 0x744432414589d6)) (q (w 0x1a4c18386a90a42 0x1ffc40889cb0c4e 0x6ae0198f17101e 0x3ba45738c110599) (w 0x204c396878d0c4e 0x514019807f1e2e 0x1a4c23f81ab02ee 0x203c3ff8627000a))))) (q (q (q (q (w 0x28d20a2c0331e2e 0x203c4d489cb0ffe 0x3c5c26b83251022 0x189c18388650d52) (w 0x9ac509809a8357 0x5fc07e84550262 0x25c44ae8ee91802 0x2024072872d1436)) (q (w 0x1fc2fa8f171026 0x13ac28381ab0d42 0xcc31382f10a42 0x26e3478693028a) (w 0x2f9c20683ef0831 0x17bc23687a5188a 0x1e3431383371846 0x20444e584d11026))) (q (q (w 0x22c7cb40e59e2e 0x2914222825b10f2 0x250c34d83250a4a 0x1d4c396878d121e) (w 0x216c47d8d1b1026 0xcc4a386270a42 0x26c149809b0d26 0x2fbc68c814e8117)) (q (w 0x38c1d082d304b2 0x29143b2840d1206 0xc947748bc102fe 0xd7c4878943128e) (w 0x204c3a9872d0f1a 0x216c03f81890d3a 0xcc349808b0a42 0xce28e809b0a0e)))) (q (q (q (w 0x15c447d8e091209 0xc2a045c0330b0e 0x48c59e409b823e 0x62670488a0828b) (w 0x6ae42d8e0910c9 0x8920e8cef31835 0x306c30d849b11ea 0x26440bd80fd03a2)) (q (w 0x159c354813b07da 0xcc2ca858f0026 0x7d40c4889683eb 0xcc2cc85870ae2) (w 0x15c4290808b0356 0x25c2045c0330b0e 0x15c4045894b1c12 0x352045c0330b0e))) (q (q (w 0x1a3c349808b0942 0x382407288a08117 0x203c3ff847f186e 0x74206ac6270d3a) (w 0x35407e89710ace 0x6ac3508ee91c12 0x15c428386930a42 0x163c00985990b0e)) (q (w 0x35604580330b2a 0x161c06a852110b5 0x96444f41898066 0x240c1d082d305f2) (w 0x2f045228765081a 0x251c7748627064a 0x5fc071813b0272 0x225c48789431dd2))))))) (q (q (q (q (q (q (w 0x1cb43c6807f0b32 0x62434e88130ea6 0x161c06a808b0c4e 0x384415240338066) (w 0x3c02045c09d0146 0x215a06ac78d0ede 0x16642788c0901b6 0x38e2de83b30d52)) (q (w 0x36c1638a670025 0x16f41d982411e2a 0x3b0426c8bfa81b7 0x26f47874189908a) (w 0x1eb43e3813b07da 0x211418a81668357 0x25520b3c633170e 0xf940e0869903a2))) (q (q (w 0x106c24c800f02ce 0x4c24f8bfd189e 0x6ac45185990b76 0x259c4af866504ca) (w 0x1484433896f124e 0x2734787400f894a 0x306a0b3c3ed0a1e 0x45c24f8657194e)) (q (w 0x11a46a980130dfa 0x59c45185990b76 0x13ac4b3859f001e 0x1eb425286a912de) (w 0x29cc6fa8ecc801f 0x1f7c3c68f0f07de 0x1e746b241678a1e 0x10c41cf88450966)))) (q (q (q (w 0x2c1c0b68aab0cc6 0x1aa4275800f120e 0x16ec009849f0b32 0x1f1c3d681671146) (w 0x1484433896f0f7e 0x8ca007c4a512ce 0x3c2ff8eef01c6 0x1f1c3d681671146)) (q (w 0x150c0f285530f7e 0x249c4b381af0d6a 0x1e0c25f400f92de 0x2fc44c9898d0202) (w 0xd4a071c3ed0276 0xf540b3c5bd0766 0x1b403a80e28357 0x249c4b3813b18ba))) (q (q (w 0x3a4c08d40e392de 0x16ec0098397108a 0x148443380e31146 0x8ca071c0fb12de) (w 0x38c2ff8eef02ce 0x3ec4b784eb06be 0x33f42278c4e81c7 0x2d9414084311836)) (q (w 0x25ea08dc4670a86 0x1e34401840909ce 0x1ad408d87a30f42 0x3ec354896f124e) (w 0x200c29e41678902 0x46c0b387a107ca 0x1aa44b789270d6a 0x3d1c24080fb091a))))) (q (q (q (q (w 0x122424680e3120e 0x25bc26b800f0902 0x3bbc06d82328237 0x38c483811b0bfe) (w 0x3c2408489091a 0x3e4b784d70a86 0x2141888a0906c9 0x29420d8ea91526)) (q (w 0x854050801317fa 0x32944518599072e 0x148443389070656 0x2bfa050c6a912de) (w 0x73419680b7010a 0x7444eb86fd022e 0x167c2378f470cae 0x12dc07540b78d52))) (q (q (w 0x1c5418d80b281b7 0x3c3c206804503ce 0x228c06d86eb07ca 0x2dc07d8013072e) (w 0x1e3435489670142 0x1ffc3ef87390ef2 0x25bc26b85a70fb2 0x14844338189018e)) (q (w 0xc6c16a8036808b 0x103405883bb12f6 0x1f7c3c686a90812 0x45c3d340378b4e) (w 0x13ac2cc82711aa6 0x1a2428a85fc8163 0x100c10486d906fe 0x19ac18e40b384ea)))) (q (q (q (w 0x127c07d8013016f 0xfb44838efb0166 0xdc1f280b11146 0x167c0c480450bba) (w 0x135c290886709d6 0xecc077403792de 0x17fc77782330b7a 0x14bc2988533006e)) (q (w 0x25bc2a1800f08d6 0xf9c014400f8a3e 0x35bc419817a8053 0x1d43c6872d01aa) (w 0x169c64488a30fbe 0x249c4b385710b32 0x4ec4ed4037820e 0x1dbc2388348808b))) (q (q (w 0x32243ef80750f1a 0x31e08383c30b4e 0x314c3a683e909e5 0x10241c0878481b7) (w 0x36c0f0891503be 0x1704063857b0f52 0xf0c49389671e8e 0x1022063c10709ae)) (q (w 0x1de4396876f0052 0x32243ef80750f1a 0xa608383c30b4e 0x35dc2c982470359) (w 0x4c40b28bfd0e9a 0xd2206dc1070786 0x35400c84090c52 0x63c3d1878d0ede)))))) (q (q (q (q (q (w 0x74420f8a1f155a 0x36c20d812f1836 0x1f2425684b1094a 0x249c4b3895f0052) (w 0xf0c0838ebb108a 0x3d1c2e084d7006e 0x22144b780c71146 0x241c27585071956)) (q (w 0xdc0d585210656 0x22144b78f4709ae 0x6627585071956 0x11cc1758c7d01b1) (w 0x1bc2c9800913ae 0xadc20d83df065a 0x5b424c83f5057a 0x1aa458384bd07fa))) (q (q (w 0xa40dd80b28053 0x3d1c00c8aab07fa 0xdc69080c71146 0x32ac0838ebb108a) (w 0x22141e1859f0a0e 0x664b784d709d6 0xdc1d9815d06a5 0x16f44b784d709d6)) (q (w 0x8cc77785bd0482 0x17fc44285071956 0x15342a3801912de 0x147c0078543110a) (w 0x661ea85d4801f 0x1a9a007c00f0e6d 0x147c00740298752 0xde2cb8590801f)))) (q (q (q (w 0x169c037c3470fbd 0xc9426b807f1dfe 0x15c4059c96f0c4a 0x20346ff40c7801e) (w 0xc940f28489091a 0x16842ba857b0c4a 0x259c00780b312de 0x211206dc697124e)) (q (w 0x1e9c60d86471ed2 0x25bc23481170dfa 0x13ac6a9859f0d52 0x257c06380db1146) (w 0x1a5c4b9800f0a86 0x1e8c5ad40c7910a 0x54c07e83471836 0x2cc4b785a1064a))) (q (q (w 0x3c309807f0a86 0x2f044b740b3818e 0x1fc0c0872b0f16 0x3c05981070786) (w 0x2ce2838caa801f 0x1664234400f801e 0x1f643ff8414818f 0x167c6cd85a70772)) (q (w 0x36e4b784d70c4a 0x2a4c52f8cd3058d 0x3a071c6a908d2 0xbfc141400f8a3e) (w 0x2cf401a82ec81d7 0x75c18881950b26 0xf7415d82150f4e 0x252201ac0a3065e))))) (q (q (q (q (w 0x147c00780ef8a3a 0x2ce0bb80b2801f 0x2cf207dc32d1c59 0x109208dc11719fa) (w 0x2ec40bf4027804e 0x1e7c134412f9916 0x596394815d95c2 0x211476084d915b1)) (q (w 0x1e3439689ae82cf 0x1f7c1f5813f026a 0x135c53b81fd12fa 0x259c00783c3020e) (w 0x6264b78867124e 0x1d43818de31e1d 0x3540c0847d026a 0x1cb43c684d712fa))) (q (q (w 0xda209aca770fbe 0x2ebc22f83610782 0x21147608a851ab2 0x1cb43bc878d09ae) (w 0x29dc3eb8a3d0fbe 0x25bc09a81010212 0x2820c7c967124e 0x2862b584f10162)) (q (w 0x2842b58c2f031d 0x329445180fd06be 0x4d453b87df0ef2 0x259c493894912de) (w 0x6244428737001e 0x1aea050c94910ce 0x60417983a301ce 0x6440de840f12fa)))) (q (q (q (w 0x2c61e181070812 0x7cc1cf849f0de9 0xff42cc8215045e 0x39c09988a281cf) (w 0x604098803f00ea 0x22140b3897d01aa 0x1cb43b787350162 0x135c53b87df0f1a)) (q (w 0x259c493894912de 0x6ec59e403f801e 0x277c59089550466 0x4e402588a30856) (w 0x12e01d806d02fe 0x53c0738d591089 0x249c28381dd02da 0x380c76640d5920e))) (q (q (w 0x35445183ef12d2 0x12c3818a911e1e 0x241c01f81090202 0x1dbc39a80b1110a) (w 0x29dc3ef878d0e5a 0x249c4a4896f09ae 0x219c050800f12ce 0x12e03f8522807f)) (q (w 0x1fc53b862500dd 0xfc4b783250096 0x147400788671292 0xabc494400f8166) (w 0x3214163403f8242 0x572025c0fb14be 0x3d466787d90cc6 0xc9431284d700fa))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc39a80b080df 0x2c632c8e108143 0x198c3c68a0115dd 0x2ce2d48ccf0fbe) (w 0x2582007c51f001d 0x253206ac0030d2e 0x612073c60b0c2e 0x119207ac2ab08f6)) (q (w 0x1d4c51e8297004e 0x40633e88050ffa 0x62084c00f1eb9 0x2644af40198b7a) (w 0x26da04cc00f1276 0x322c7028dbb1466 0x153409b876b00ea 0x10dc26b810715da))) (q (q (w 0x162c2dd8f228267 0x2bb41d288850aca 0x34bc007893b0286 0x1bbc2b088f71c22) (w 0x28841dc8ee11146 0x26439b800f1276 0x4244a4890710ce 0x3c7c6893a8133)) (q (w 0x3484331813d0ae2 0x8cc47b8d811146 0x1bbc23c856112be 0x25bc007893b0192) (w 0x264084894910ce 0x1c3420740998e6e 0x4260988a4c8193 0x349a09ac5191855)))) (q (q (q (w 0x22bc0c6414f87f2 0x20c165818c82bb 0x118c0c64167811e 0x195c32c80ac82db) (w 0x10dc3098a42815b 0x43c24e81e88313 0x26e14a809a831f 0x5b2089c1130289)) (q (w 0xe1c0ac82131642 0x29ec33d4145823e 0x257c72483d50b7a 0x1e4c3f780270b9a) (w 0x8a46dd875b12aa 0x272c1a48f9b0d32 0x26345058a3d0ffe 0x1e143c387890f16))) (q (q (w 0x249c194840f0f06 0x15cc48383c312ce 0x1364007893b0aee 0x3340348a90804f) (w 0x3adc7cd81b51b76 0x1e243c587191396 0x9c20781030216 0x259c493896f0652)) (q (w 0x13641e1800f1276 0x83c1978e10804f 0x1a610c80b50106 0x20e4af81bb1e8d) (w 0x138a066c2191d51 0x8fc59f80390852 0x40e197845b013e 0x17740818e110199))))) (q (q (q (q (w 0x1aa404782190106 0x211400680690226 0x167c0d78571004e 0x29c06f40838132) (w 0x215c7798edf065e 0x67c0d08505058e 0x83c1058d370176 0x13bc047821902e6)) (q (w 0x42c76a845e814f 0x36ec2828a91083e 0x272c2d48f9b0a86 0x1e1c3c58a0b147a) (w 0x10240a685090f0a 0x13bc05383e5191e 0x44c041892901c2 0x249c4b784d700d2))) (q (q (w 0xf0c0d7859f12ce 0x211404c800d0ae2 0x3c49d8907004e 0x151c0df40278e6e) (w 0x1cf41a482370326 0x1d6408586990702 0xfac1f383210e06 0x103c6ef8eab0e5e)) (q (w 0x1cd44c48a590812 0x1f543e9878d0ede 0xf0c26b85a70fbe 0x259c493802712de) (w 0x3c49d890703ba 0x8ac0578e48804f 0x3e6c3ad87210fde 0x294c3ff89cb0f02)))) (q (q (q (w 0x1e2c1b980c9131a 0x18943c187870f12 0x135c5e08699064a 0x15cc2bb896f0786) (w 0x24ec4838967124e 0x25ba034c027001e 0x9c03480839b36 0x2dfc58340278786)) (q (w 0xde419f833d0d0a 0x2704136827507fa 0xe2034c159070e 0x39d405481230852) (w 0x7c4046823f00d2 0x1a60ac83870542 0x25cc3c086a9190d 0xc943c483730ffe))) (q (q (w 0x1a44b784d71782 0x23604c83c3004e 0x1a404685710105 0x9e1e18099004e) (w 0x25bc11981a91ddd 0x198c1f28b90811b 0x114a053cd650816 0xaa434488af047e)) (q (w 0x19b41bb837d1c6a 0x2c0c4af831504ea 0x1aa4375866312ee 0x15e439b84d7070e) (w 0x211404787d31312 0x1ffc1c3808d014e 0x336c3ef878d0fb2 0xcc4483896f09ae)))))) (q (q (q (q (q (w 0x24ec1e180271146 0x2a604c859f001e 0xe413a842d0c61 0x8fc04f82a9030a) (w 0xcbc04783870246 0x24ec2bc89768073 0x34dc5db409f9312 0xb941708929126e)) (q (w 0xdec1548689067e 0x284c1978039115e 0x29c422808f0152 0x1ffc3ef878d0786) (w 0x1a544b982750fb2 0x27c4af81a912aa 0x135c66d87d3011a 0x228c1988907070e))) (q (q (w 0x3c49d8099004e 0x2c0a01cc96f0b3e 0x17f41548663062a 0x14646158463047e) (w 0x1a2419e833f115e 0x9d42bc837706fa 0xe1c046809f12be 0x135c66d87d30132)) (q (w 0x228c198890712de 0xe4007893b004e 0x36417182a88153 0xc5442284c3011e) (w 0x27442058d370196 0x2a41f28a130762 0x255434a89730072 0x27c4af82750352)))) (q (q (q (w 0x336c3ef87d30f1a 0x15e41e1896f09ae 0x228c1988907070e 0x264007893b004e) (w 0x9c45185790106 0x9e007893b0786 0x211442b800d0535 0x103c3d283290902)) (q (w 0x84c4b3892714b2 0x173405b895e8073 0x794240848910ae 0x1e2c51e89cb0b52) (w 0x167c4b389270f0e 0x15cc2b8896f09ae 0x19c47c540838aee 0x2d4400481bb0186))) (q (q (w 0x36c405688570666 0x76c6f385b1031e 0x20c01c83b912f6 0x15dc2b982130b3e) (w 0x15c47b2856b0d6a 0x24ec4b7848f1146 0x2214007811f0d52 0x1bf201cc099004e)) (q (w 0xe470883ff1b62 0x84c2b586a9023e 0x24ec4b7848f1146 0x2640138885001e) (w 0x12a01cc9070e6e 0x3401a811f0116 0x20e04782130ad6 0x379c38180170159))))) (q (q (q (q (w 0xf044bd8de303b6 0x21140268ecb0772 0x228c1098967124e 0x3aac6ef896f091e) (w 0x47c354856b1276 0x2640138885001e 0x39d4052804a809b 0x1340478083006a)) (q (w 0x84c2cf856b023e 0x25bc483848f1146 0x9c442800f1276 0x262439b80390132) (w 0x25bc26b85a70fa6 0x2e7466440358072 0x1aa44b7859f014e 0x23c062815c8073))) (q (q (w 0x4d2025c387043a 0xdf415d82c10d12 0x191c1d886fd06ee 0x12c4228cc90072) (w 0x1ffc04f895f04ea 0x1f7c3e987d90f1a 0x47c0a288a319b6 0x167c49d856b0d52)) (q (w 0x25bc26b8027110a 0xd404c8387011a 0x6a45ff4039801e 0x336c3e9809f12be) (w 0xe44b980691146 0x24ec04c8035070e 0xd64b784d7001e 0x20455c84891039)))) (q (q (q (w 0x351c4bd83eb0c8e 0x135c4b389271652 0x1aa44b78625064a 0x15ac06d85770ae6) (w 0x24ec01a8027110a 0x173c4aa4039801e 0x28f452987ff0b86 0x1f401c87870f12)) (q (w 0xe64b780350c4a 0xe4422800d007d 0x15ac06d8571021e 0x2640138885023e) (w 0x241c24788a30516 0x3c49d896f006a 0x38c52f8de68073 0x84c0ac8e1b08d2))) (q (q (w 0x167c2b885791146 0x36c08f86a90ad6 0x24ec04c856b0072 0xd40138885001e) (w 0x14a404c40278e6e 0x7ea013c0271292 0x2bb201ac613086e 0x1cb405040398286)) (q (w 0xa8a01fc7df0f1a 0x12e08383c3140a 0xfe099803f14ed 0x22e440b404d8c16) (w 0xf940ad889a80d3 0x50c4c98331129a 0xc24381070d32 0x262451e801e8103))))))) (q (q (q (q (q (q (w 0x1f4c3eb83250652 0x150c03485a9199e 0x135c648827d0cc6 0x238200fc60b086e) (w 0x135c040801f0ae2 0x214c02688fe803f 0xc26b801f1202 0xe4482401f800a)) (q (w 0xc00f895d10ca 0x7e00780270036 0xff400e8ee5012d 0x41c680889b009b) (w 0x3c00d8003090e 0x20b2034c0270dda 0xc54194806501ba 0x88425b8ccf13be))) (q (q (w 0xacc33184c50a86 0x15e4648827d1806 0x135c35486ed0ae2 0x1a421b860b11c2) (w 0x3c013801b09ae 0x25c00e4069803e 0x134450401d8b36 0x25744328aed027a)) (q (w 0x1bb4001801f00d2 0x7e00780270036 0x15c43e98b8d04f9 0x13621b8aa119f2) (w 0x21ac7cf83fd0039 0x1340a1813d10e6 0x21f442488830dda 0x9c007801b0006)))) (q (q (q (w 0x76013852b003e 0x250200fc5711b35 0x23ea01cc0030072 0x251c43c80390096) (w 0x3c00d801d092a 0x3c078401d804e 0x24ac4b5803e8073 0x28ac34b860b09ae)) (q (w 0xe440c3403f81aa 0x3da025c54f1482 0x7401c8027007e 0x7429a80270a56) (w 0x9c00e828e8073 0x180c42c401d8072 0x7429380268073 0xfe00d893c803b))) (q (q (w 0xe2444d8ee111fd 0x17fc0738a1502b6 0xf945778663156e 0x169c3ef878d0812) (w 0x26c41dc85710c8e 0x135c3768e6504fa 0x14ac42f40698006 0x25842b580690103)) (q (w 0x19a034c0031282 0x308455b4083865a 0x15c4323830107fe 0x9f44d8804d1dc6) (w 0x182c26b86a90dda 0xfc00e856b00d2 0x7c2046c00f004e 0x1bb447b804d0262))))) (q (q (q (q (w 0xfc00e856b00d2 0x9c0468389001e 0x1f946a48aee811b 0x144444b87b91c22) (w 0xee42b881431dc2 0x399413e88f711f6 0xa8c21b860b0dda 0x74034856b011a)) (q (w 0x2360078027007e 0x3ec3748059009d 0x2e547088015065a 0x23e10a85bb0672) (w 0x4c08b84910a09 0x157c1978b3f0622 0x1a0c358808f0146 0x23e10a85bb0956))) (q (q (w 0x3ec02780590625 0x384420b82c7065a 0x8541ce80b5042a 0xce40678416809f) (w 0x7fc15882e109ee 0x224c34f86a307ca 0x13c08b80150772 0x16ec4238215011e)) (q (w 0x9542b8806500f6 0x1c245508ac9114a 0xc4848143091e 0x1a426b860b086e) (w 0x7e400e800f007e 0xe7a00ac027011a 0x40c27b40599d66 0x85402c8129013a)))) (q (q (q (w 0x15c4032807b108e 0x2f645508ac9114a 0xfc034860b086e 0x7e426b801d001e) (w 0x16600a8027011a 0x1a2c282842d1635 0x229415089c30252 0xe2402c8131027a)) (q (w 0x74007803f002a 0x2cfa00ac08d004e 0xf9418a820d0396 0x122c2cd80bd042a) (w 0x1c0c38288a51e1e 0x211c45e8987155a 0x1e344c48a3d0ffe 0x194036807500f6))) (q (q (w 0x1f7c3e987d70fb2 0x29dc4ef8433094a 0x182c00a8543052a 0x24ac4b581f9086e) (w 0xfc00e8069011a 0x194a00ac00f004e 0x135c47040598ae2 0xfc034805900eb)) (q (w 0x5424a8027003a 0x9c00a86f1001e 0x9f41dc801e802b 0x9c00e856b1cca) (w 0x2b4c4b0401f802a 0x9c01f8003003e 0x2eaa00fc015001e 0x33e43238d810ff2)))))) (q (q (q (q (q (w 0x23ec37689b111ee 0x250430684371d22 0x3c01f83250006 0x16601381f90ad6) (w 0x191c57786630d8d 0x10dc37689b107fa 0x7e42b580031282 0x50c09e88fb112e)) (q (w 0xfc00e801f00b2 0x7e00a8027001e 0x16601380030101 0x15c4323864d0cfd) (w 0x183426b827d1362 0xfc00e856b00b2 0x125400a8325004e 0x7c378800f003e))) (q (q (w 0xbd44a94015804e 0xf94577815b0cc6 0x15c402288931142 0x2af4732827d0772) (w 0x7e4b8800312ba 0x9b445f8e35053d 0x15c41d880571a9a 0x26c447b80291dc6)) (q (w 0xe2455e86a904fa 0x25c42b5801f120a 0x2af447b81f080af 0x24141c480570262) (w 0x25c400e856b003e 0x9c00a800f007e 0x15c45a98b1480af 0x15ac001895d04fa)))) (q (q (q (w 0x9c01f801d12e2 0x15e02b8015001e 0x22841fe815b1eb1 0x7c4828057027a) (w 0xfc00a89710ad6 0x365400e800f004e 0x9c2938027002a 0x5603d8ac8801f)) (q (w 0x3e3498697001d 0xdda00ec3ab12c1 0x32bc241401f84da 0x354c59e402782f2) (w 0x16601988f880af 0x24ba034c0331279 0xcc485407b8066 0x23612289088103))) (q (q (w 0x24e2047c0331261 0x5ac59e40998066 0x13ac7798cfd006e 0x27e0768934813b) (w 0x27fa050c32d1625 0x1a4404740a38a96 0x34c2748012814b 0x3c1a18d30814f)) (q (w 0x14c416b85808153 0x3e5c7048cb10f5e 0x191c35480a910ee 0x1e343ff8d0d1c02) (w 0x135c34e8813101e 0x449c83250c4e 0x2de29484dc815b 0x30416d808d015a))))) (q (q (q (q (w 0x474000809f09fa 0xaa2060c00f0a42 0xe3c18285d50222 0x39d452586eb0d8a) (w 0xd2c14e81b11c22 0x257a061c00f06ba 0x2a8412a84311856 0x52c2bc836d162e)) (q (w 0xc3c26b80c31146 0x241c26f800f0696 0x15647ad852b12de 0xebc10382610706) (w 0x3c09281b1053a 0x3473a808a8187 0x15ac1a184e903b6 0x360078219024a))) (q (q (w 0x2ae41e383bd02a9 0x12e473740c58192 0x384405d8c4d041e 0x15c44eb834b06ba) (w 0x32e007821901b6 0x103476980e9015d 0x16a43ef878d0ea6 0x31432380cb0a86)) (q (w 0x199c422800d110a 0x1dc03e86630cca 0x10dc12e8035145a 0x259c0bb82270b82) (w 0x228c26b83250c4a 0x241c4b780c3091e 0x36007812508a2 0xc742ad866b0021)))) (q (q (q (w 0x334c32b8e11058e 0x15c4234835d13ae 0x16f4354859f01b6 0x2e3c18e40af801e) (w 0x16a473a866b0fbe 0x2bc2a18567012e 0x123c451800d12be 0xc9426b8451120e)) (q (w 0x167c061812512de 0x2dc295800f0c06 0x3c08e85210182 0x270c1e98eb2801b) (w 0x244a04bc00f05e2 0x167c7d740af8c12 0x341f88068816f 0x2d5403340c18bda))) (q (q (w 0xb7c0e7853704ee 0x101424d86611ace 0x742de83d50032 0x21a40d88971015e) (w 0x3c0608507001a 0x25c4311853a815f 0x21a40608143015e 0x9cc65d40af801a)) (q (w 0x3f426584091b3a 0xb3c0a482a70772 0xc0c34e88130f1a 0x141c057808d0046) (w 0x3c00688690182 0x5fc01280268187 0x1fc29f8ee9086e 0x20443d088130e5a)))))))) (q (q (q (q (w 0x7418180c30d3a 0x141c057808d0046 0x3443485c10182 0x2162012c00f1256) (w 0x9400080278066 0x1b0468340af801a 0x306007812b039e 0xa9c1e981191679)) (q (w 0x3c17882cf02de 0x4c06888388187 0x162c1dc81a5175e 0x24bc0af8a210dde) (w 0x1e346528895016e 0x24e468d88130ef2 0x2bc012800d0002 0x32ec6ce40b78066))) (q (q (w 0x3f4136860f044a 0xa9c00e83b906ba 0x23401182cf0292 0x940578033016e) (w 0x2740c1401d801e 0x73c278856b06de 0xdc02b40af801e 0x88a01bc4eb085a)) (q (w 0xcc296405781b2 0x2de2cf800d0d36 0xf1c1f580730afd 0x2b9c20688770742) (w 0x149419284451352 0x1cb43c6890b0d36 0x2164311869d1026 0x1ce007835f0002)))) (q (q (q (w 0x24bc49c862317d9 0xcc0128001016e 0x147c4b9401d803a 0x746554025803a) (w 0x147c4b740b78a0e 0x211403280828197 0x4ec2dc826f18ba 0x107c2e588a3058e)) (q (w 0xc5c054811b19a6 0x15ac1b78183015e 0x73c061851f120e 0x29da041c00f0362) (w 0x272c3c1817b1a76 0x32943bb898d0e56 0x274a057c13b07da 0x1002058ca4b0162))) (q (w 0x24a402e8305083a 0x3a6437585cb17fa 0xb1c7088c1b19fa 0x6c427586590d86) (w 0x17600786a90a3e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979533911),(1,2040039),(2,1491011),(3,19949194611137382822494212),(5,8412377381734373883920),(6,15369183356),(7,53),(8,14161658060),(9,14631420108),(10,3837283093786361249809),(12,1062976521021718568),(13,139104932773974),(14,15368945785),(15,7010591510958326538280),(16,9335079406134445023319),(17,127008962437172),(18,138553834791036),(19,83571004588056),(20,1153058409173942312),(21,1153058958997176519),(23,125909182554232),(25,1761401),(26,31133049948863736691630088),(27,8523427204579202424978),(28,117655797940248),(30,28412966742127634680979463),(31,136903559970902),(32,15200535985588822810646),(33,508963939007455271),(34,32989040074777),(35,136901613223976),(37,170158465513742811478866841605804564652057),(38,76473745078137391908839446),(39,37222887116701688528852281249259118632),(41,855785096552194183),(43,4543774787472993510439074770550920),(44,100063679004726),(45,69823804902882792161992756),(46,23478191416521146038624081188792843480681507913768),(48,5071171920433714529451068477325353),(51,8560081975006121230376),(52,138546787590230),(53,7010591510958326210600),(55,69823804520026241937776657),(56,12101573076290526912517),(57,626462343018106997851940118569),(58,508963389252026455),(60,684615321202122776),(61,123153423269974),(64,8120877123),(65,2821384588034557328788643244560474443606196249),(66,79723788034088),(67,84121834545192),(68,1153060605109108776),(69,67101286662874168734916749),(70,963870384137904182),(71,125352446558294),(72,20771641885507841358019212489225740313),(73,828762946817654836),(74,83572548509737),(75,9298190438631633838204),(76,8121090134),(77,7600981899656576573585),(78,567043036956531768878223753362),(79,117656066662507),(80,62870599701049876713373736),(81,123315045764145496264917058),(82,15301812310),(83,62266616406588479379767441),(84,139105000063133),(85,193520556761167),(86,76472453842082678526369833),(87,4169401040060863979545),(88,9445872502353996251295),(89,633901768841637914395745583152),(91,125908510801944),(92,1013398437380734992),(96,76473302887773655725801619),(97,125908511285288),(98,153825576576400220684380904013669725487133),(99,1040454673654735007),(100,4169450606598088523824),(101,14429388912),(114,37783396452457890665799711),(115,126459138941033),(117,1035927981732978729),(119,136353871233120),(121,42540427933792314681414537126156705872),(122,574473698252265859756737200168),(124,6752219967892031258649),(125,52896408282395678191190056),(128,53836026013952549895164877313862344712),(132,45640786829414907450171400),(134,12618644919139875610694),(138,67101286662874168533590068),(140,10000425012),(144,6789117975588439728263),(146,10268876852),(147,66497856856305024539598900),(149,12013690932),(150,10000310324),(151,119996218070701036592578564),(160,614061785242782284627743047705),(164,1031427681042202664),(167,68009715129624356646543510),(168,1319612969164136492),(169,4169428084749043441684),(170,2150175606465101724096830399414301),(176,968374536742576180),(178,5699946427908623709624526084317192),(179,2765597328194372433745873148963486484619264040),(181,8191322758109539328135),(184,819742003801809029),(190,93702598165046503502168070),(193,1139528916379344948),(194,8560118009300698333224),(195,1585335794821365789),(196,31133418946813199999377416),(197,4543732692675880746574667596595240),(204,8080390062947131596852),(205,2150158270771006118225883240243209),(206,468427693399597064),(209,1126030763156365502),(211,436899197472710678),(216,125905154768936),(220,8449410521610939695156),(221,127008962027560),(225,68723436609558),(226,1130504672009945140),(227,95118829191208),(228,125352446558295),(231,103365100068916),(232,8449599697538193670292),(233,140752925188311),(241,846777896962129972),(246,34563498022873369502708616679178412072),(247,262473514794756239832709087236),(251,1130506872912248884),(252,138555176222816),(255,8560118003803140194344),(257,5866771763054439981108),(258,68177842012247),(259,828760198978109492),(271,4103507276490550193379988303330092996650025004),(278,10920940921525658525704),(279,140751918260383),(280,299613528476522270448089800729),(281,136354877808745),(282,10773132750418941878276),(284,10773348927599102173188),(289,90718635196456),(292,136901614297140),(293,139103321694260),(294,125905155432500),(295,846774597487591476),(296,1026915284114505769),(297,14967038156),(303,8539151965799054203319869654769689),(304,846777896022474804),(306,56628540022791),(307,103916265185332),(309,9335083923479846879284),(311,96218475716648),(313,100616522227752),(314,127005875298344),(315,127004801294376),(317,136903559741526),(319,81922609283096),(321,1035927981531652137),(322,1035923583015108649),(323,846777896961876020),(324,4706088535477877643378293350645800),(326,990907379897016372),(328,8681151116851648422435048407883805),(330,14832746653),(332,76473265985273360310304932),(334,101715093651496),(338,549702807765541161659186462852),(339,8449437548705657290792),(340,6789194543930004275240),(341,8560118009300832780328),(342,136355080093737),(346,125359358976096),(348,123155570753623),(351,14647106643980540108804),(353,846777896962039860),(355,12483674284),(359,101717106917416),(360,139104932306996),(362,4095636594410358423596),(364,126034501461787381667758092),(365,101717107744820),(371,1445703312832929799),(373,130302598029444),(376,12282388532),(381,101716839407668),(382,53174799185892145231804658441785647110),(387,138546787024920),(390,12819341489),(391,12550823988),(396,1139534964633034804),(399,563012082338349085),(403,7181353014),(406,97318524297256),(411,1585335794821455903),(413,103916265316404),(417,139100905775156),(418,69217939977452939333476404),(421,139100905906228),(422,846777897297674292),(423,103915527053364),(424,1121496923536261172),(426,1153058409375260724),(427,100615985504308),(428,828760199582089268),(429,76169374120717993496444980),(430,139100905914420),(433,279253416688271382),(435,69521425910060841983803551),(437,9445872480361213517876),(439,10537312308),(440,99140034721629317116977231),(441,563003285104361501),(442,472950223541218124266982146088),(449,1022418281489924148),(450,968361341596360756),(453,990910128676118580),(454,68916889231285581740482612),(455,1139542110049198132),(457,828760199649271860),(458,9335174023513229443124),(460,1121500773101920308),(461,66497340261900917880791092),(466,1139536065151549495),(467,828760198978150452),(468,136904835899432),(473,1044962122311327951),(474,4612194947727215501334),(475,227054990057503),(479,8449315930624192716840),(482,574461306762619314506298589224),(486,14020088508101261893661),(488,1121496923536334900),(489,1031425481684066356),(490,128108608659496),(491,140754468184116),(496,128108541542441),(505,105015642783903),(506,131407076245678),(512,118210788843670),(514,8560320698773867495464),(515,12101532542245418876933),(520,16913375373),(521,119998505633616957727252489),(524,1842040974185308206),(525,8486502191234995634310),(528,68457533957671617727177258939336278022),(535,103366375186484),(540,76472970796802246588964916),(542,6789185535630768283700),(543,3837386685925652897799),(546,139100570230836),(548,126458200178887),(549,76170812957718852141391897),(552,74961850249135622187843636),(555,138003474841748),(556,5192910948732926490505913306120244),(564,1040454674124497055),(566,15053020595190753755202),(571,8053940326),(572,139103321907359),(574,1261038133911388167),(583,508960090045734943),(585,1002816059063748978364282757126),(586,123159664394264),(587,1040432681274720431),(588,15436669071),(593,138553767165976),(595,1139536060789006388),(599,15348200035464847679556),(602,55617340003327623834951720),(604,1062975421308510260),(605,84631596599089313817501704),(613,1134989028707237940),(614,123314603042283878139658306),(616,193522435891277),(617,1139533865389334624),(622,123159664861280),(624,9150598490336890331256),(626,9445872513898734010420),(628,7564011834922329342097),(630,139104932519988),(633,279806488733480985624857493553),(634,70126147029240944149037108),(636,103366442246196),(637,137454121533589),(638,8449572640197643239464),(645,1382790498151249048521751127997607798269591556),(647,1585329197751590943),(658,1116994424628510761),(667,8560320698770512724020),(668,8449347462419258081413),(680,1044962122311000199),(682,153933305790469),(683,4169401060402500149270),(684,1130504672546816052),(685,124258908332084),(686,950360687451996212),(694,8560320677882342178868),(705,140752388317374),(708,138554371514557),(709,1139536614907412685),(713,80274080735272),(721,4169428084752600760407),(722,3579060207450451075097),(725,279807395833728110513388732462),(726,633897239649990451178790617140),(727,12101573074643205824517),(729,53332153065494),(730,136354743910424),(731,1441214006856851487),(733,14698143901),(735,15436906723),(737,15680241424942858838024),(742,12101573075742046683204),(753,13208377720715449131055),(756,136904499503200),(757,138555109081189),(759,193520556695583),(760,1139536064412590180),(761,8523364151436311257238),(771,7600977380114030616710),(796,175934544945193),(797,15301845104),(799,1031445275040849972),(800,138551150108828),(816,138554371571884),(820,1648378493358686254),(848,8412152194057900466201),(854,125356540403766),(863,8560320695475333529748),(877,1441220607818932253),(892,136901412257846),(897,1823994134176776196),(898,1842008532686258180),(900,31435871731111196889497625),(901,235852828254300),(911,108313439338637),(915,3449113),(917,3514649),(918,3547417),(934,270242367599198228),(938,1261038134314082312),(940,1783483730447679532),(942,1819512527466643500),(943,1842030525603495980),(945,1030000268750797968886900924438),(953,563012082338177053),(956,3547447),(966,3547457),(969,3252549),(975,3481929),(978,14942340130748496445506),(980,14610298737421724516418),(983,3318111),(984,968389374981496855),(996,262472003637517751443241058334),(1008,3416421),(1023,3481969),(1027,3568541228425153693567262598823283845790638102),(1043,4169180355983011160084),(1047,4612194984565083021341),(1056,1657391190910001193),(1082,14942159953224739758086),(1092,1657393389933207569),(1113,1139537714419056815),(1130,689112319263146014),(1160,1612349146651205719),(1163,3209981193195327004680),(1172,1116972980930379896),(1186,59847953106111429574983815),(1206,614084757932705243579309858936),(1210,175925887426591),(1214,3579082725447514112020),(1218,3800466176179530096665),(1220,3383639),(1222,3383607),(1226,3416445),(1228,9335097462319832473764),(1230,1261055728110739476),(1236,66528037273641),(1243,1010265461698437987236542169117),(1247,470472832268456805746699124823),(1249,828762948696793238),(1250,29319845718411576177057817),(1253,3514721),(1259,139104060407996),(1263,4169432588352093732872),(1269,8486011239495138730032),(1270,34155991633139125805260808),(1271,1116976830227611700),(1274,262470492037476332793191841836),(1277,21476286524),(1282,508939745993367572),(1289,12819292332),(1290,139104932921528),(1293,3383655),(1295,9335052421375286984858),(1296,16980385980),(1299,125354527137816),(1300,1121498015665127448),(1302,279807698139001511263657599014),(1307,3023129),(1309,139103389237426),(1310,3449161),(1312,3837359667078345834504),(1318,31433842382078812268707848),(1333,2810167),(1339,193521630584924),(1345,4169401048307872350216),(1348,4169401036213244305413),(1350,436899746759032880),(1358,153934379556886),(1360,4169428084752600719382),(1361,122060220710935),(1373,1157562008733712484),(1377,680100174420451336),(1380,3837283093786361249800),(1381,3579060206899621445640),(1382,4169401048307872243732),(1384,270242368672964630),(1388,3579082725447514095624),(1392,3481897),(1394,463918594066161684),(1396,2629913),(1401,819741999438700567),(1422,137454121574547),(1424,100615985537171),(1438,9798992004),(1439,7637744768020833730696),(1445,12101532542246559785030),(1449,117655261208647),(1468,16913301625),(1475,4169459613798484131888),(1485,9150296695275450998807),(1490,12101573076292473487368),(1497,1648378493358686247),(1501,61151627840759840220177423281523654704),(1503,1153058959533662367),(1504,175929444237353),(1506,15906668685),(1510,1117018059497611305),(1514,125358687887446),(1516,4169428084752130498582),(1517,262463237855234218180017823750),(1520,125358687854678),(1527,153934245339143),(1529,15975303740284385574934),(1530,569517103203430547493825347719),(1534,9150553421901131186296),(1535,136354743689336),(1540,1126026915335233695),(1543,15680241429891399680048),(1549,120960709066900),(1551,19949194611138482535448580),(1553,175930249535519),(1555,15301812336),(1566,1396146123605008409),(1573,31434100668027089981849608),(1574,130857119236286),(1576,122060220317767),(1580,235851754471504),(1582,3837283092686849622024),(1584,227053312335894),(1585,3579091732647842619414),(1591,12913148744694349021214),(1593,31433842382079911780335624),(1595,139104932839614),(1596,2292169806060729590862042806558728),(1598,123159329734855),(1607,34088887443478),(1615,1139547610224754860),(1618,170427993546777),(1619,130307430326404),(1620,170431214968879),(1621,8053768216),(1637,4169450606599229636625),(1638,196820165517391),(1641,9335178527112722612397),(1653,14906410425567597223965),(1660,227054990180374),(1662,1031445275376517253),(1663,563003285842878486),(1670,175925551824927),(1674,9445732861074572828822),(1681,8121090135),(1683,68009715161149554038136982),(1685,16643915863),(1691,1139547059999326328),(1693,1441203012210237461),(1695,824256599485046934),(1702,130307430326444),(1704,3468235600881009205267),(1705,8523395679382683246727),(1708,153933305790481),(1710,463918594066292758),(1715,138554371571901),(1729,1396163717401862169),(1730,1860034479021023257),(1731,193520556818509),(1735,16040902799),(1736,55616454456021597966966920),(1737,16710811672),(1738,16711024664),(1739,136354475475031),(1740,252559716987521837668862312452),(1741,508960090515537961),(1748,175929444253713),(1751,12101532540046865457220),(1757,119687567288493311217205314),(1763,12987985065750416695304),(1771,10920940892388331913241),(1776,1585329197751574557),(1777,1819512527802261548),(1788,2535563670948496279326199804018734),(1794,15089828501747556081668),(1800,12819202207),(1801,391843406231576596),(1808,9445732859425305387158),(1815,62870046294216368882516103),(1821,6490650879657268016648745268994077),(1847,9150301217023463555192),(1848,9150598493085333971064),(1850,1117015316825890936),(1853,194070715228182),(1864,463918594066292761),(1868,137452846440607),(1873,1117016417612955768),(1876,75566350228091811432489110),(1885,508939744919584785),(1888,1116971880478351369),(1911,136354743648361),(1913,125908712800453),(1926,1261055727171215367),(1934,15435898921),(1936,711652309847171095),(1961,16711024736),(1965,1139536614974398628),(1966,136353804386401),(1969,105015575683230),(1981,1153060607593275551),(1983,13208332683068834242601),(1994,262470492037476332793191866409),(1997,193520556679197),(1998,175925551816745),(2002,168797668150216573936684183444274720972806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1742ec84ff13ad 0x94c05788a30162 0x93c344830f1eb6 0x6c40e780c3120e) (w 0x1aa41198083110a 0x3c28f80cb09ae 0xfd4182805680bb 0x126402a8c7d06ce)) (q (w 0x195c1758e110346 0x5ac14c8cd30802 0x1664281850117fa 0x4b449480af1146) (w 0x73c041888500ba 0x241c0d884eb001a 0x1aa426b859f0186 0x9405b80cb0466))) (q (q (w 0x176007801d0a3e 0x3aa420d805500ad 0x1c7c5fe84e30802 0x74460d8cfd08e6) (w 0x363c28f801d001a 0x15e2cc8e110dd6 0x24a415480851089 0x46409682671d76)) (q (w 0xe3c182805701fa 0x384474c86eb1a6e 0x221405788a30b32 0xee41a1834b06ba) (w 0x30c48381b100ba 0x1aa405b80cb0b3e 0x3c012851f003a 0xb1c2a8892880af)))) (q (q (q (w 0x6ec2ad89990182 0x15c2de83d50032 0x6c401284eb003a 0x147c077800f0a3e) (w 0x171c18c4057803a 0x11140c180a90a4a 0x17600786a909d6 0x31e454187b118e5)) (q (w 0x1894192807f04ba 0x150c385408389ae 0x17246eb85050ea2 0x21631283250452) (w 0x15c409880610a35 0x93c1dc8d9b15a2 0x28ec1358a13010a 0x3f4041890705e2))) (q (q (w 0xc94275895f02a6 0x2932030c00f0d52 0xd1411484471546 0x552042c00f04c2) (w 0xef41e384ad04ae 0x2814566882715b2 0x135c03f8c79064a 0x31c5cd40b18c4a)) (q (w 0xee41ae80c195a2 0x15c405880fd010a 0x8c483852518f2 0x135c02e888500c2) (w 0x167c4b783250c4a 0x249c4b38025001a 0x2dc02b801d00fe 0x147c00e80ef001e))))) (q (q (q (q (w 0x1cac2a68290804b 0x15e0a1899d12fa 0x176012800d1eb9 0x10dc21f8cf90841) (w 0x22cc0a1895f0466 0x25bc75182ef120e 0x162c1ae8089110a 0x158451086ef0496)) (q (w 0x249c4b3805d1292 0x9449d800d10ce 0x186007801d12e6 0x15cc08280490a15) (w 0x54c54189df1592 0x67426b84370312 0x257a024c07f0c4a 0x2f04459878704be))) (q (q (w 0x162c1dc835d1d46 0x25bc19286251442 0x18402e89490ac2 0x3443389270b82) (w 0x744b980251276 0x9cc265401d801e 0xbc40a482a7078a 0x3c1d480470362)) (q (w 0x95403281fe80bb 0x182c21b87091592 0xc4b0897109ae 0xea402381b103f2) (w 0x174484800f0286 0x344348025007e 0x25c452405d803a 0xfc22589850492)))) (q (q (q (w 0x7e40068869004a 0x17400e800312c2 0xea450a405d801e 0x2260078061808e) (w 0x198c2a18f7b0dc9 0x123c516884b0166 0x1834192843709ae 0x13b4429825d10ca)) (q (w 0x22424a86ed0d52 0xfc001800d10be 0x17400e8527004a 0x3a44030400d801e) (w 0x1244394061801e 0x1448089050093 0x22437684ed07ae 0xfc02e800d00c2))) (q (q (w 0x186007801d004a 0x3a44014c0470051 0x18437684ed11f6 0xfc02e800d0a4e) (w 0x186007801d004a 0xe52014c00f0051 0x226c2b88c7707ee 0x50c01485a518c6)) (q (w 0x1bb427684d711fe 0x34030894112ba 0xc01f805d0a4e 0x360078025003a) (w 0x3c101401d8d1e 0x3c1268538804b 0x642c485d68053 0x6c400686b507aa)))))) (q (q (q (q (q (w 0xa54146405d801e 0x16ec21e8e991de6 0x3c09285590aba 0x39bc10c816680c3) (w 0xba419484b9108a 0x22141f1837305ba 0x123c26b88a300c2 0x1374187801d12de)) (q (w 0xe9c1c1826109fa 0x6c42908529053a 0x3c092800d0d6a 0x115c3368bbe80c3) (w 0x29c7798295069e 0x1032044c00f0b76 0x361c61180ab1f2a 0x15e467f87830fa6))) (q (q (w 0xd7c00284dd076e 0x14a41f6814b0a0e 0xd204bc00d12ce 0x2c626c807d0646) (w 0x13a4059cc7d1289 0x22c1a782831c5e 0x1afa05bc00f1a2a 0x26c21385690676)) (q (w 0x2cf405b8e750b36 0xa47378025031a 0xd4156884500ca 0x4941af85dd0162) (w 0x221410986b50dea 0x141c26e84d706e6 0x3c4b78325001a 0x2ecc6258668806b)))) (q (q (q (w 0x1e943c987f50202 0x6742a585450f52 0xd7c002807d00de 0x1be26b83250c4a) (w 0x166c33585ad08b1 0x1bc422808908de 0x84c01a895f0b7a 0xc9426b8373110a)) (q (w 0x170426e86f512de 0x259c092800d0d6a 0x3c04b88a30a0e 0x18400e8cab0a52) (w 0xd400e8866806b 0xe6c2c980a0806b 0x16341b78563022a 0x16a030c00f0436))) (q (q (w 0x83c0fb817500be 0xe6c1ff80bb1812 0x16341b78563022a 0x2f6202dc00f0436) (w 0x464103405f8296 0x98c6fc406f8256 0x30f44ba83370bde 0x1f6268835f000a)) (q (w 0x502044c01d12dd 0x6e41dc8e21042a 0x10c40158685049e 0x4ec45185990802) (w 0x1bd401a81b10262 0x8cc1b7800d0d6a 0xae007801d0112 0x1ffc4e5821f14ed))))) (q (q (q (q (w 0x1143ba87770792 0x135c1af8005194a 0x2d40c5820e808b 0x228c2cc821517fa) (w 0xefc0708929008a 0x1940368ec1000e 0x140bf817b0aaa 0xac0e1823306be)) (q (w 0x25240448035110a 0x3c00e895f001a 0xe2c1c2809c808b 0x29dc03e85431146) (w 0x1cb44c6878b0fbe 0x70c02287230e56 0x259c4af81d30056 0x1ad437a80351292))) (q (q (w 0x22141b78089001a 0x160a015c00f003a 0x94c33080371ec6 0x101424d81cf1de6) (w 0xf5400c83b300ba 0x6c400686b50b7a 0x99417e4037801e 0xfac3ef878d0e5a)) (q (w 0x257c015831f030e 0x1435a86f5006e 0x3401a896706be 0x744a4808909ae) (w 0xae00e893b0a3a 0xd401581771b2d 0x116007806e806f 0x1d646c18a6b0825)))) (q (q (q (w 0x323c39183c902fe 0x70c1af800518c2 0x3b044f6406f8286 0x17641cd841f108a) (w 0x93c208868912da 0x25bc00686b503b6 0x18203ec00f06de 0x1f41dc814109c2)) (q (w 0xfb445185bb042e 0x22142b1802f00de 0x50c4b381b1001a 0x10dc3848263006e) (w 0x25bc119802b006a 0xde007801d12be 0xf3432881b505b1 0x1cfc3ae82390642))) (q (q (w 0x2654572810510ea 0x98c01b83cb0ec6 0x257c21f84370e12 0xd7c00285c10466) (w 0x740e1896f12ce 0xd40158143001a 0x198c6074037801e 0x17ec39484db0652)) (q (w 0x164c02a817f108a 0x14dc13b806700ca 0x126c33081cf05be 0x6402e84050c8e) (w 0x1ad401b85bd07aa 0xd40a181b1001a 0x3c00e896f0056 0xee4060834e8033))))))) (q (q (q (q (q (q (w 0x15c4041895f010a 0xd7c1928c790a4a 0xdbc275807f02ee 0x135c00c8625006a) (w 0x221428e894912de 0x228a015c00f003a 0x5fc3aa81310802 0x277c3ef84310e5a)) (q (w 0x153c4b7862514ee 0xd400c807f001a 0x3bc00e893b0056 0x3d72015c01d1276) (w 0xac01bc50702ee 0x19ac0b24055806a 0x211400984db1ab2 0x245c451805b0b76))) (q (q (w 0x5dc1af83250a4a 0x257c0a1850700fe 0xbc4b786251d22 0x257c2de80551292) (w 0x6401a802b1d22 0x153c53b4055803a 0x22141da896e80bb 0x74015814300aa)) (q (w 0x6601a800d0032 0x14a015ce7b00b9 0xb3c15581ff061a 0x18a01ac00f04e6) (w 0x2fc22480a7012a 0x65c163814f04f2 0x85c2b1836f03aa 0x1142029c00f02d2)))) (q (q (q (w 0x219c00c8907024a 0x12d202ac00f003a 0x25bc0a0806b061a 0x24a421b80350bfe) (w 0x1141e9893b0772 0x6c416780c30292 0x241c011895f05e2 0x3c02a801d0032)) (q (w 0x3c09c8c1e80bb 0x151421a81ee80c3 0x155c5648c5d0a96 0xdcc11788a300c2) (w 0x54c26b86f51512 0x1ad42e08089064a 0x1fc4938967001a 0x8c4af805d0c26))) (q (q (w 0x241c49d851d1292 0x3c00e80550032 0x18401b805480c3 0x14c0938928806f) (w 0x85c590856305e2 0x4431f4053801e 0x85c2b18d27054a 0xd3c561800f005e)) (q (w 0xbc1f98e7100a6 0x257c178836f0372 0x17403f81770046 0x241c02a80610a0e) (w 0x7401b89490032 0x4f45264011801e 0x4412788a30452 0x1b6c1dc888506de))))) (q (q (q (q (w 0xc9412f87871782 0x249c00685c112de 0x174309807f05e2 0x64483802312be) (w 0x3c02a801d00c2 0x4200ccd930023 0x10ec60f401d8a3e 0x2a0c1b98c731512)) (q (w 0x1752011c4d702a6 0x13d41c184271ace 0xbe007800d0d6a 0x19041b9831501e9) (w 0xbc1b78877006f 0xea42b6893909ae 0x3435a81b1008e 0x44293892f0006))) (q (q (w 0x8a029c00f003a 0x1fc3098939064a 0x149c497805304ba 0x3400e88f91266) (w 0x6400280110006 0xdc424401d801e 0x219401784d706de 0xc00686b5092a)) (q (w 0x15b4295801d0a0e 0x149c02383a90362 0x27ea011c00f0022 0x190439580f50f16) (w 0xbc07e836f02f6 0xc00686b50286 0x15b401183b9003a 0x4402383a90362)))) (q (q (q (w 0x12c4394037801e 0x24141b7860b09ae 0x23fc47d8437005e 0x15b42938023006e) (w 0x340d880470752 0x44001801d000a 0x3ac0594023801e 0xc0458b3f01ae)) (q (w 0xbe05e82150b36 0xde43287731091 0x36ec240802f0025 0x9459e80a30b46) (w 0xafc382836f0b76 0x1dc33288490052 0x2a0c516837300ca 0x3c846ca832509ae))) (q (q (w 0x20a4098814d028e 0x10dc12e80b11aba 0x149c430885f092a 0x141c002800d0a56) (w 0x8c0088003003a 0x8c7488025801e 0x10640644029803a 0x1adc12b85a10146)) (q (w 0x2b442d98c7318f2 0x3c7403f855709ae 0x257419285271282 0x940a1802908ee) (w 0x74002869b001a 0x9601180110006 0x44012852b10a5 0x2b2470280a28053)))))) (q (q (q (q (q (w 0x135c0ce8a411512 0xc9403f843702a6 0x14006802f8c1a 0x23fc4808023003a) (w 0x241401480110006 0x4401286f9004a 0x11401a8b3c803b 0xbc41e981b10292)) (q (w 0xea400780110492 0xe6459e40238022 0x24c1148108804b 0x54c07e83510053) (w 0x147c4998939064a 0x92403f80031e3a 0x7400c80230022 0x58c0124019801e))) (q (q (w 0x92417883fd1386 0x26144504025801e 0x2f64425403592ba 0xdbc04980250262) (w 0xc432885f006e 0x6401182f107a6 0x74008852b0492 0xd201bc00f001a)) (q (w 0xa2022c003004a 0x3c12483d106de 0xa4012886a8053 0xc9426b85a506e6) (w 0x3401b807f008a 0x8c78e82f107a6 0x7412480190006 0x9ec00cc00f0022)))) (q (q (q (w 0x21e201bc0110a3e 0x1fc09e8029076a 0x149c0128495112e 0x640068f53064a) (w 0x8c28f80031e3a 0x7412482f107a6 0x3600780370022 0x81a008c00f03c5)) (q (w 0x3c1274019801e 0x8e0078260803b 0x462012c00f06dd 0x3c1334037801e) (w 0x12e007812c808b 0xbc2029c00f0469 0x3c17d4055801e 0x186007830e80bb))) (q (q (w 0x27ba031c00f0685 0x3c1a64067801e 0x1be0078a2880d7 0xd5203bc00f069d) (w 0x3c1ab407d801e 0x21600783588107 0xd72044c00f06b5 0x3c1b5408b801e)) (q (w 0x25e00781c4812b 0x1a04dc00f0719 0x3c3504007801e 0x2860078392813b) (w 0xa1a051c00f0731 0x3c46a40b1801e 0x2d600784388167 0x12ea05bc00f094d))))) (q (q (q (q (w 0x3c27640bb801e 0x30600784e4817b 0xb0a061c00f05a1 0x3c27c40cb801e) (w 0x24e0078092819b 0x60a067c00f04fd 0x3c18340d1801e 0x356007844481a7)) (q (w 0x92206bc00f05b5 0x3c09240d9801e 0x376007811481b7 0xa72023c00f008d) (w 0x3c07c40df801e 0x38e007824281c3 0xb3a074c00f02c1 0x3c0e340eb801e))) (q (q (w 0x3be007842e81db 0x242078c00f024d 0x3c0cc4091801e 0x3e007824a81eb) (w 0xbf207bce911275 0x25ca07cc7830e46 0x1ec4a4410183f2 0x40e42d82b900f7)) (q (w 0x41e2db8ae90ea9 0xe2084c6410509 0x14842da410b97c2 0x42e006810b001a) (w 0x2ffa087c68f17fd 0x2c459e4111801a 0x12c59e40b1819a 0x38c00c4037806e)))) (q (q (q (w 0x364442241138096 0x38c011411580ca 0x3340678b3d022f 0x2cf40258116819f) (w 0x45e0718b3c8097 0x2de2025c0cd0095 0x14ac51340cd8002 0x1e44334119801a)) (q (w 0x46e046890680f3 0x8a08ec20512dd 0x17c44ab411f81da 0x2552091c00d12aa) (w 0x2f6c4ce41258d1e 0x323c21f872304c6 0x10dc3028c610e12 0x1a2c04d41278286))) (q (q (w 0x7417182508137 0x3401281db01e2 0x1dc04d80a081e3 0x424058409b801a) (w 0x15400180a306ee 0x11f417e40a381b2 0x11c06f88668163 0x25540e4808e8213)) (q (w 0x1a444b74129801a 0x1a44094412b8252 0x228c02f8102825b 0x46c294810b0002) (w 0x4ac085850700f2 0x3a645fa405f81a6 0x3b416380bf04de 0x8c0ab808700c2)))))))) (q (q (q (q (q (q (q (w 0x12e06f804b0196 0x3ec0c280311cdd 0x211410c802102ce 0x35429483150652) (w 0x86006800101be 0x107c2a1810d0a09 0x24442e685a90cc6 0x262450d8a3d1396)) (q (w 0x135c3c187870f16 0x842078031886e 0x12c1dc808b07fe 0x25c081811d0c62) (w 0x37c033852901aa 0x42c28380790002 0x34c09485dd00be 0x5c46284021801a))) (q (q (w 0x107c653857108ba 0x272c06880a90b4e 0x1dd43bb88850f3e 0x5dc4518ca5015e) (w 0x25bc26b86a9120e 0xb7c144404b801a 0x3534004802d0576 0x344054805d194e)) (q (w 0x169a02ec00d01aa 0x1cb43ef8a7718de 0x135c2f18ccd05fa 0x2c202fcceb0f5e) (w 0x1fa43bc872d1952 0x994675887500be 0x37842a387c880bf 0x272c6668a770b4e)))) (q (q (q (w 0x17c3c1878b1436 0x12c0ee805d110a 0x18c403d860109ae 0x13ac28e868d12de) (w 0x4a400285dd0b7e 0x25cc35489670042 0x34096893b120e 0x384c3c18d3a80bb)) (q (w 0x17e1f689c5076e 0x1c8c6a88555000d 0x15e402f83b71c26 0x135402b405f8286) (w 0x19e6758e3b10ea 0x21e0068215016d 0x15c1f280fd0061 0x21c442812700ce))) (q (q (w 0x135c2b98015108a 0x16cc451811d1542 0x10dc21f894900be 0x141c0a183a50c0a) (w 0x259c483897300ba 0x4a40028021025a 0x860948695001a 0x17659e80971639)) (q (w 0x3ac02a83fb003d 0x17601b805c803f 0x284c076837500d5 0x9cc1bd837700a2) (w 0x15408980a100ba 0x8400fc01f01d6 0x8600685dd0b7e 0x34066800d0149))))) (q (q (q (q (w 0x181a035ccab00bb 0x2402581eb0be6 0x2f14653849b03b2 0x15ac06880a900c6) (w 0x844af86a9016e 0x1ec01284eb00d6 0x17449d8eef0a3a 0x1744aa85eb001a)) (q (w 0x2fcc3ef4009801a 0x5540d9850f0af6 0x3fc396812e8097 0x29dc4be87df020a) (w 0xef418d87590096 0x135c4ba8d0d078e 0x3662025c3ed0276 0x15545f7804301fe))) (q (q (w 0x26343938c3d02f6 0x4ec02587830f0e 0x14c0a88da88087 0x287c0f685c5108a) (w 0xb400984e30fc2 0x12bc16482df002e 0x3534653849b094a 0x38ec3238bc5083e)) (q (w 0x15342a386d10a0a 0x22c35489550a86 0x13ac6a98037018e 0x1ec02188a30b32) (w 0x22144b98eef0a3a 0x241c035896f0012 0x844af800512ce 0x4e006805d1276)))) (q (q (q (w 0x25f40bf806d10e9 0x5c09f8492802f 0x4c53b87df0e5a 0x241c4b3800519d6) (w 0x135c0358009110a 0x25bc49d851d00f6 0xdc43e4401380ba 0x29dc2d385430a8e)) (q (w 0x1e2c51e89cb1f36 0x354c01b80130f0e 0x135c02188a30b32 0x14275851d00f6) (w 0x844af890712ce 0x3bbc004888512de 0x3402e893b00d6 0x17aa004c05d0222))) (q (q (w 0x174084895501aa 0x28f46d74013801a 0x1c0c05584230fae 0x51c0a68ceb1c76) (w 0x1c1200bc5470a9a 0x169c2368509080e 0x1e2c51e89cb0156 0x15342a380170f0e)) (q (w 0x5e0a3814d09ae 0x108c5d280710229 0x1e3451e8ceb0e06 0x5c2d487df0fae) (w 0x135c098814d028e 0x259c4aa848f1146 0xec0be402d801a 0x15c4604808b019e)))))) (q (q (q (q (q (w 0x1d1c4c689cb0b4e 0x38ec3d287830f16 0x22c09080ce8077 0x39d46658c09108a) (w 0x2554240854d0c96 0x36c084802112be 0xea021c00d10ce 0x257c01685b3034e)) (q (w 0x228c02184d70042 0x144b38907091e 0x25c4aa869512e6 0x2214084886701b6) (w 0x25bc0048eef0026 0x1d52009c00d00ba 0x17c1db8723007a 0x361402040218af2))) (q (q (w 0x1cb4403402d8286 0x50c3ef878d0ef2 0xf61738fa48077 0x13cc71d83c70e9a) (w 0x169c4db84cf0ebe 0xb41f583e70076 0xb62a68143034e 0x15dc71d803d00ad)) (q (w 0x69c2a6802d0b42 0x365c004402d8286 0x4e00981770b3e 0x356201dc3a50bd5) (w 0xea01ec889146e 0x4c4a480090a0e 0x3402e8955120e 0x4e2df801e8013)))) (q (q (q (w 0x14401b401f801a 0x3b4008801906ea 0x9d41bd83771426 0x240758055003e) (w 0x327a008c52b0013 0x7e0068047023e 0x1aa41ff8e9901e5 0x140400f40378dda)) (q (w 0x7e01b808b0182 0x32ac26b848f1096 0x149c35486ed10b6 0xc42f86010d36) (w 0x34004885d10ca 0x3400888530946 0x50c016897c8023 0x5fc5a5819a805b))) (q (q (w 0x69c391879902f6 0x2d4c0a18cf90b66 0x147c4a388830036 0x25c4302852701aa) (w 0x254c482895d12c6 0xde00680050006 0x18416e832d058d 0x11c00c80230552)) (q (w 0x13c06e8b3c8033 0x19c44380f5042a 0x3b40718e110062 0x25ac4ab859f0032) (w 0x123c45285b3087e 0x1403a85730ae2 0x1c2412a8ac900ca 0x258421b8015108e))))) (q (q (q (q (w 0xfc0a1800301ce 0xdc26b89090a3e 0x340088009008e 0x9401688868047) (w 0x147c01f802301fa 0x135c002890912d6 0x240238011006e 0x23fc010889a8047)) (q (w 0x140018af3009a 0x1bb428f801b003e 0x39c26b80230d52 0xc0238011006e) (w 0x3e200dc00d0012 0x10fc0938cf907d6 0x250c43c8143086e 0x24bc47d8941127e))) (q (q (w 0x7e428f85270186 0xc01b80e70036 0x240238011000a 0x3431d401b801a) (w 0x8e28f8008803f 0x340118bd50035 0x6402781168047 0x954005883d00ca)) (q (w 0x1c2400a8ac90ae2 0x226421b80750b76 0xc073859f129a 0x340d7814309ae) (w 0x5634a801a8017 0x2400f86950015 0x6c01180050042 0xac43d400b8022)))) (q (q (q (w 0xc00a800d129a 0x440a1801b0012 0x44012800a8023 0x1ab400d801f0046) (w 0x242f4800d0036 0x4a005c00d0036 0x3400580090006 0x29a005cf9d0013)) (q (w 0x2c4fa401180ee 0x1e2c3ef822d1b8e 0x1cb430f8ae10f3e 0x11dc4a687290e56) (w 0x2a7456581c319fe 0x27403f81431d22 0x24ba005c00d0012 0x3a4404e40138a3e))) (q (q (w 0x32aa00ac00d0012 0x19b400840198132 0x348c00c40118cd6 0x6c295896e8037) (w 0xc695401b90ca 0x6c04e801512ba 0x560068009128e 0xc4b780e50239)) (q (w 0x15e450989bf12ba 0x36c06b80b3010a 0x258c49188650032 0x24482805512a6) (w 0x346134019801a 0xd456189c28037 0x25bc00180d912ba 0x241402a809d0036))))))) (q (q (q (q (q (q (w 0x251c00a801900fe 0x313200ac00d0012 0x309c4b7401987fe 0x5600680150a4e) (w 0x5dc019807316f1 0x1a7440787ff1082 0x6e004800d0c46 0x23ec046809100b1)) (q (w 0x203c3ff88410036 0x1401986230d3a 0xc4a6401b8012 0x245e686190c1a) (w 0x16ac062401f801a 0x1e2c31c801c8043 0x5fc526872b0452 0x760048325003e))) (q (q (w 0x2552011ca2100d1 0x2b2015c00d011e 0x32ac0048033013e 0x164483402d81a6) (w 0x15ac05a402d805a 0x5c62c4031801a 0x7c7bf8d5d0fce 0x1c0a01ac00909ae)) (q (w 0x1f5c6f18a3d0b5e 0x51c0a685a9151a 0x135c192801f002e 0x95c16a40178012) (w 0xc9400f8b8706c6 0xfac01040378012 0x5c2d981a7006e 0xc9400f83bd078e)))) (q (q (q (w 0x5e004803509ae 0x1ffc4e5808b1775 0x15c43c4878b08d2 0x257c00b8d9b1782) (w 0x135c192801f006a 0x123c45189670d52 0xc4010c8850012 0x46c091848f1146)) (q (w 0xb4283800100f2 0x34c00280150206 0x217c01a8848805b 0xe4037885d10c2) (w 0x147c50a852b092a 0xc34d80c307c2 0x1400a80d3005a 0x82016c009001a))) (q (q (w 0x25cc483809d01aa 0x149400d894912aa 0x340048177000a 0x3404e80128037) (w 0x5c43e40138012 0x50c4a0894d15a2 0x7c19289eb1d22 0x23fa00bc00d0012)) (q (w 0x30c00b88fb0092 0xc009844b13d6 0x7c002802d0036 0x4e0048015064a) (w 0x9c4d483b901dd 0x21407440178012 0x219c49d80db01ae 0x257a00bc055002e))))) (q (q (q (q (w 0x22c098849717b2 0x20c07780931146 0x403c80db01ae 0x34c05e8103002e) (w 0x60098055002a 0x24006809d00f5 0x6dc4938006802f 0x29dc34881371512)) (q (w 0x2f04786817f0302 0x170c3c487290fb2 0x2403f8015064a 0x252c2698948800f) (w 0x5c2838123000e 0x1ca405d80e0800f 0x1fc26b85c30b4a 0x2f44a540178012))) (q (q (w 0x1a9c01f8abb002e 0xc06c851f07c2 0x540098001000e 0x43c000c009001a) (w 0x408c8007801a 0x2c01788fe8027 0xc9400f809d13d6 0xad40068009000a)) (q (w 0x16006869b0006 0x28c36b84fb0111 0x15406c807d0052 0xc2df83e1000a) (w 0x1ad4009807f000e 0x54192801f0002 0x46a000c00d0012 0x1474001c00d074a)))) (q (q (q (w 0x1a54015400581a6 0x40928004800f 0x6404d400b801a 0x163410d856300b6) (w 0x1434a800a8027 0xe9403440058002 0x2e0068033011a 0x2c00bc51d1275)) (q (w 0x4600880128017 0x141c0018b790201 0xe006859f0016 0x2e4008400b800e) (w 0x228c4428845004a 0x41c4af83b5007a 0x255448380f70286 0xc00585070d1e))) (q (q (w 0x140bb807f0a4a 0x340048001002a 0x35c03c88588007 0x1bbc28e8a21012a) (w 0xc000810f01a6 0x8c443b4005801a 0x11e400783b901c2 0xcc03480810046)) (q (w 0x5c004835f064e 0x140018001000e 0x4f4022801c800f 0x1bbc51080e1012a) (w 0x48c348897308f2 0x24283807f00aa 0x3c418480768017 0x163410b8d3f041e)))))) (q (q (w 0x4c409e88a307fa 0x1540128563003a 0x3814266400f8012 0x4140648549090a) (w 0xf2c41783b5140a 0x249c324800f110a 0x2c096896712aa 0xc002807f000e)) (q (w 0x400a8325003e 0x2001c00d0012 0x30a4e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h64 h81 h106 h108 h120 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,Z767,(R Z1600 u96 96),Z2648⟩,⟨⟨Z162,Z3956,Z162,Z162⟩,(R Z983 u81 81),Z1905,(R u121 Z2939 121)⟩,⟨⟨Z462,Z4059,Z462,Z462⟩,(R u85 Z1157 85),(R u108 (R u106 Z2156 106) 108),Z3323⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1422,(R Z2408 u63 63),Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z826 u96 96),(R u36 Z1724 36),(R u36 Z2664 36)⟩,⟨⟨Z286,(R Z3977 u120 120),Z286,Z286⟩,Z1028,(R u101 Z1941 101),Z3096⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,(R u32 Z1197 32),(R u108 (R u106 Z2253 106) 108),Z3427⟩,⟨Z657,(R u21 Z1449 21),Z2437,Z3658⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3913,(R u1 Z91 1),(R u1 Z91 1)⟩,Z922,Z1808,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z344,Z4013,Z344,Z344⟩,(R u85 Z1066 85),(R u101 Z1998 101),Z3193⟩,⟨⟨Z521,Z4134,Z521,Z521⟩,(R u121 Z1280 121),Z2325,Z3496⟩,⟨Z698,(R u32 Z1511 32),Z2541,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3934,(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,(R (R u36 Z1842 36) u44 44),(R Z2803 u120 120)⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,(R u85 Z1107 85),Z2052,(R u127 Z3252 127)⟩,⟨⟨Z548,Z4152,Z548,Z548⟩,Z1358,(R u106 Z2367 106),Z3528⟩,⟨Z743,(R Z1548 u96 96),(R (R Z2615 u49 49) u59 59),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,Z772,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2652⟩,⟨⟨Z178,Z3961,Z178,Z178⟩,(R Z988 u81 81),(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨⟨Z473,Z4063,Z473,Z473⟩,(R u85 Z1167 85),Z2188,Z3335⟩,⟨(R u108 Z610 108),Z1429,(R u127 Z2416 127),Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,(R u106 Z1756 106),Z2675⟩,⟨⟨Z292,Z3983,Z292,Z292⟩,Z1036,(R u37 Z1960 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u106 Z503 106),Z4098,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u32 Z1202 32),(R u108 (R u106 Z2262 106) 108),Z3436⟩,⟨(R Z668 u69 69),(R u85 Z1481 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3918,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,(R Z1812 u100 100),Z2764⟩,⟨⟨Z372,Z4021,Z372,Z372⟩,Z1076,Z2011,Z3204⟩,⟨⟨Z530,Z4138,Z530,Z530⟩,(R (R Z1309 u25 25) u28 28),Z2339,Z3506⟩,⟨Z705,(R u32 Z1515 32),Z2577,Z3752⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3938,(R u36 Z148 36),(R u36 Z148 36)⟩,Z959,(R u37 Z1875 37),(R Z2832 u63 63)⟩,⟨⟨(R u65 Z434 65),Z4043,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),(R (R Z2063 u100 100) u120 120),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z555,Z4157,Z555,Z555⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u106 Z2373 106),Z3564⟩,⟨(R Z749 u16 16),(R u32 Z1556 32),Z2626,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,Z776,Z1659,Z2656⟩,⟨⟨(R Z189 u100 100),Z3967,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1011 u28 28),(R u101 Z1932 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3352⟩,⟨Z622,Z1436,Z2421,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,Z898,Z1765,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z300,Z3997,Z300,Z300⟩,Z1040,(R u37 Z1972 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2278 37),Z3452⟩,⟨Z676,(R u85 Z1488 85),(R u108 Z2474 108),Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3923,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z932 u81 81),(R u36 Z1819 36),Z2768⟩,⟨⟨Z392,Z4027,Z392,Z392⟩,(R u21 Z1080 21),(R u36 Z2022 36),(R Z3209 u122 122)⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,Z1326,(R Z2351 u42 42),Z3514⟩,⟨Z718,Z1532,Z2586,Z3756⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3944,(R u36 Z154 36),(R u36 Z154 36)⟩,Z969,(R u101 Z1890 101),(R u127 Z2852 127)⟩,⟨⟨(R u65 Z443 65),Z4047,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R u127 Z3296 127)⟩,⟨⟨Z559,(R Z4163 u120 120),Z559,Z559⟩,Z1373,Z2382,Z3572⟩,⟨Z754,(R Z1579 u63 63),Z2636,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,Z808,(R u101 (R u65 Z1698 65) 101),Z2660⟩,⟨⟨Z247,Z3973,Z247,Z247⟩,Z1016,(R u101 Z1936 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u106 Z495 106),Z4090,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1189,Z2214,Z3395⟩,⟨Z648,(R Z1443 u96 96),(R u127 Z2427 127),Z3652⟩⟩,⟨⟨⟨Z87,Z3908,Z87,Z87⟩,Z907,(R u36 Z1774 36),Z2700⟩,⟨⟨Z333,Z4005,Z333,Z333⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z517,(R Z4129 u120 120),Z517,Z517⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3467⟩,⟨Z691,Z1500,(R u108 Z2480 108),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,Z943,(R u36 Z1831 36),Z2797⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,Z1102,(R u36 Z2029 36),(R u127 Z3245 127)⟩,⟨⟨Z544,Z4148,Z544,Z544⟩,(R Z1338 u122 122),(R u106 Z2361 106),Z3521⟩,⟨Z722,Z1544,(R Z2592 u122 122),Z3761⟩⟩,⟨⟨⟨Z158,Z3952,Z158,Z158⟩,Z979,(R u101 Z1896 101),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1140 21),(R u108 (R u106 Z2145 106) 108),Z3318⟩,⟨Z567,(R Z1390 u123 123),Z2389,Z3579⟩,⟨Z759,Z1596,(R Z2644 u123 123),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,Z768,(R u32 Z1608 32),Z2649⟩,⟨⟨Z172,(R Z3957 u120 120),Z172,Z172⟩,(R Z984 u81 81),(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨⟨Z465,Z4060,Z465,Z465⟩,(R u85 Z1158 85),(R u108 (R u106 Z2158 106) 108),Z3325⟩,⟨(R u108 Z598 108),Z1423,(R u127 Z2411 127),Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z829 u96 96),(R u36 Z1728 36),Z2665⟩,⟨⟨Z287,Z3978,Z287,Z287⟩,Z1031,Z1957,(R u108 Z3097 108)⟩,⟨⟨(R u106 Z500 106),(R Z4095 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u32 Z1199 32),(R u108 Z2255 108),Z3432⟩,⟨Z660,(R u21 Z1461 21),(R (R Z2456 u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3914 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,Z923,Z1809,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z346,Z4017,Z346,Z346⟩,(R u85 Z1068 85),(R u101 Z1999 101),Z3198⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,(R Z1282 u81 81),Z2329,Z3500⟩,⟨Z699,(R u32 Z1512 32),Z2560,Z3746⟩⟩,⟨⟨⟨Z139,Z3935,Z139,Z139⟩,Z954,(R (R u36 Z1843 36) u44 44),Z2806⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1108 85),(R (R Z2058 u100 100) u120 120),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z550,(R Z4154 u120 120),Z550,Z550⟩,(R (R Z1362 u25 25) u28 28),(R u106 Z2368 106),Z3545⟩,⟨(R Z746 u16 16),(R Z1550 u96 96),(R (R Z2616 u49 49) u59 59),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z773,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u36 Z2653 36)⟩,⟨⟨Z179,Z3963,Z179,Z179⟩,Z989,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3337⟩,⟨(R u108 Z611 108),Z1430,Z2417,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,Z1757,Z2677⟩,⟨⟨Z293,Z3985,Z293,Z293⟩,Z1037,(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨⟨(R u106 Z504 106),Z4099,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1205,(R u108 (R u106 Z2265 106) 108),Z3437⟩,⟨(R Z669 u69 69),(R u85 Z1482 85),(R u108 Z2462 108),Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3919,(R u1 Z103 1),(R u1 Z103 1)⟩,Z927,(R Z1813 u100 100),Z2765⟩,⟨⟨(R Z378 u16 16),Z4024,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1077 21),(R u36 Z2016 36),(R Z3205 u122 122)⟩,⟨⟨Z531,Z4139,Z531,Z531⟩,Z1316,Z2343,Z3508⟩,⟨Z706,(R u32 Z1516 32),Z2579,Z3753⟩⟩,⟨⟨⟨Z149,Z3940,Z149,Z149⟩,Z962,(R u37 Z1879 37),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z437 65),Z4044,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),(R u121 (R u106 Z2093 106) 121),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2374 106),Z3566⟩,⟨Z751,(R u32 Z1558 32),Z2627,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,Z804,(R u37 (R u1 Z1666 1) 37),(R u36 Z2657 36)⟩,⟨⟨(R Z191 u100 100),Z3968,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1013 u28 28),(R u101 Z1933 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u106 Z489 106),Z4087,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1180,(R (R Z2196 u41 41) u59 59),Z3378⟩,⟨(R Z644 u5 5),Z1440,(R u127 Z2424 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,Z900,(R u36 Z1770 36),(R Z2695 u120 120)⟩,⟨⟨(R Z323 u5 5),Z3999,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1041,(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨⟨Z513,Z4126,Z513,Z513⟩,(R (R Z1233 u96 96) u120 120),(R u37 Z2285 37),Z3456⟩,⟨Z681,(R u85 Z1490 85),Z2476,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3924,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z934 u81 81),(R u36 Z1822 36),Z2773⟩,⟨⟨Z395,Z4028,Z395,Z395⟩,(R u21 Z1081 21),(R u36 Z2023 36),(R Z3210 u122 122)⟩,⟨⟨Z541,(R Z4144 u120 120),Z541,Z541⟩,Z1328,(R Z2354 u42 42),Z3515⟩,⟨Z719,Z1533,(R Z2588 u122 122),Z3758⟩⟩,⟨⟨⟨Z155,Z3945,Z155,Z155⟩,Z970,(R u101 Z1891 101),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z446 65),Z4048,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1131 21),(R u121 Z2106 121),Z3302⟩,⟨⟨Z560,Z4165,Z560,Z560⟩,Z1375,Z2383,Z3575⟩,⟨Z755,Z1591,Z2639,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,Z812,(R u101 (R u65 Z1703 65) 101),(R u36 Z2661 36)⟩,⟨⟨(R Z268 u5 5),Z3974,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1017,(R u101 Z1937 101),Z3052⟩,⟨⟨Z496,Z4091,Z496,Z496⟩,(R u32 Z1191 32),(R Z2222 u123 123),Z3399⟩,⟨Z651,(R Z1445 u96 96),(R u127 Z2428 127),Z3653⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z908,(R u36 Z1775 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,(R u85 Z1060 85),(R u101 Z1995 101),Z3187⟩,⟨⟨Z518,Z4130,Z518,Z518⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3488⟩,⟨(R Z692 u16 16),(R u32 Z1501 32),Z2485,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,Z944,(R u36 Z1834 36),Z2798⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,(R u85 Z1103 85),(R u36 Z2030 36),(R u127 Z3246 127)⟩,⟨⟨Z545,Z4149,Z545,Z545⟩,(R Z1339 u122 122),(R u106 Z2362 106),Z3522⟩,⟨Z723,Z1545,(R Z2593 u122 122),Z3762⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3953,(R u36 Z159 36),(R u36 Z159 36)⟩,Z980,(R u101 Z1898 101),(R Z2883 u64 64)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R u21 Z1142 21),(R u108 (R u106 Z2147 106) 108),Z3319⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1391 u123 123),Z2391,Z3602⟩,⟨Z761,(R u127 Z1597 127),(R Z2645 u123 123),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3832,(R u1 Z11 1),(R u1 Z11 1)⟩,Z769,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u36 Z2650 36)⟩,⟨⟨Z173,Z3958,Z173,Z173⟩,(R Z985 u81 81),(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨⟨Z470,(R Z4061 u120 120),Z470,Z470⟩,(R u85 Z1159 85),(R (R u106 Z2168 106) u122 122),Z3327⟩,⟨(R u108 Z601 108),Z1424,Z2412,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z836 1) 21),(R Z1737 u42 42),(R u36 Z2666 36)⟩,⟨⟨Z288,Z3979,Z288,Z288⟩,Z1033,Z1958,(R u108 Z3098 108)⟩,⟨⟨(R u106 Z501 106),(R Z4096 u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u32 Z1200 32),(R u108 Z2259 108),Z3433⟩,⟨(R Z665 u69 69),(R u85 Z1475 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3915,(R u1 Z99 1),(R u1 Z99 1)⟩,Z924,Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z352 u69 69),Z4018,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1073 85),(R u101 Z2000 101),Z3199⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,Z1288,Z2332,Z3501⟩,⟨Z702,(R u32 Z1513 32),(R Z2564 u49 49),Z3747⟩⟩,⟨⟨⟨Z141,(R Z3936 u120 120),Z141,Z141⟩,Z956,(R (R u36 Z1844 36) u44 44),Z2812⟩,⟨⟨(R u1 Z411 1),Z4041,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1109 85),(R (R Z2060 u100 100) u120 120),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z551,(R Z4155 u120 120),Z551,Z551⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2371,Z3546⟩,⟨(R Z747 u16 16),Z1553,(R (R Z2618 u49 49) u59 59),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z774,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2654⟩,⟨⟨Z181,Z3964,Z181,Z181⟩,Z995,(R u37 Z1913 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z484 u42 42),Z4084,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1169 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3339⟩,⟨Z612,Z1434,(R u127 Z2418 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3897,(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,(R u106 Z1758 106),Z2682⟩,⟨⟨(R Z296 u69 69),Z3989,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1038,(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨⟨(R u106 Z505 106),Z4100,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1214,(R u108 (R Z2274 u100 100) 108),Z3439⟩,⟨(R Z670 u69 69),(R u85 Z1484 85),(R u108 Z2466 108),Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,Z929,(R Z1814 u100 100),Z2766⟩,⟨⟨(R Z379 u16 16),Z4025,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1078 21),(R u36 Z2017 36),(R Z3206 u122 122)⟩,⟨⟨Z532,Z4141,Z532,Z532⟩,Z1319,Z2344,Z3510⟩,⟨Z709,Z1520,Z2580,Z3754⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3941,(R u36 Z150 36),(R u36 Z150 36)⟩,Z967,(R u37 (R Z1888 u5 5) 37),(R u127 Z2850 127)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1128,(R u121 (R u106 Z2096 106) 121),(R u127 Z3291 127)⟩,⟨⟨Z557,Z4159,Z557,Z557⟩,(R (R Z1367 u25 25) u59 59),Z2375,Z3569⟩,⟨Z752,(R u32 Z1559 32),Z2630,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3866,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z805,(R u37 (R u1 Z1672 1) 37),Z2658⟩,⟨⟨(R Z192 u100 100),Z3971,(R Z192 u100 100),(R Z192 u100 100)⟩,(R Z1014 u28 28),(R u101 Z1934 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z491,Z4088,Z491,Z491⟩,Z1182,(R u108 Z2201 108),Z3388⟩,⟨Z645,(R Z1441 u96 96),(R u127 Z2425 127),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3904,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,(R u36 Z1771 36),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z331,Z4001,Z331,Z331⟩,(R u21 Z1044 21),(R u101 Z1986 101),Z3158⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,(R (R Z1234 u96 96) u120 120),(R u101 Z2304 101),Z3458⟩,⟨Z689,(R u85 Z1493 85),(R u108 Z2478 108),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,(R u36 Z1825 36),Z2778⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,(R u21 Z1083 21),Z2025,(R u127 Z3239 127)⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,(R Z1336 u122 122),(R u106 Z2356 106),Z3517⟩,⟨Z720,Z1536,(R Z2589 u122 122),Z3759⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3948,(R u36 Z156 36),(R u36 Z156 36)⟩,Z971,(R u101 Z1894 101),Z2869⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1132 21),(R u121 Z2109 121),(R (R Z3316 u96 96) u120 120)⟩,⟨Z562,Z1384,Z2386,Z3577⟩,⟨Z756,(R u127 Z1592 127),(R Z2641 u123 123),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,Z814,(R u101 (R u65 Z1704 65) 101),Z2662⟩,⟨⟨Z284,Z3975,Z284,Z284⟩,Z1020,(R u101 Z1938 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z497,Z4092,Z497,Z497⟩,(R u32 Z1193 32),(R u108 (R u106 Z2250 106) 108),Z3415⟩,⟨Z654,(R Z1446 u96 96),Z2430,Z3654⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3910,(R u1 Z89 1),(R u1 Z89 1)⟩,Z920,Z1782,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z335,(R Z4009 u120 120),Z335,Z335⟩,(R u85 Z1062 85),(R u101 Z1996 101),Z3188⟩,⟨⟨Z519,Z4131,Z519,Z519⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z3491⟩,⟨(R Z694 u16 16),(R u32 Z1503 32),(R u121 Z2516 121),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,Z945,(R (R u36 Z1839 36) u44 44),Z2799⟩,⟨⟨Z404,Z4034,Z404,Z404⟩,(R u85 Z1104 85),Z2031,(R u127 Z3247 127)⟩,⟨⟨Z546,(R Z4150 u120 120),Z546,Z546⟩,(R Z1340 u122 122),Z2365,Z3524⟩,⟨Z724,Z1546,Z2594,Z3763⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3954,(R u36 Z160 36),(R u36 Z160 36)⟩,Z981,(R u101 Z1901 101),(R Z2884 u64 64)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,(R u21 Z1144 21),(R u106 Z2152 106),Z3321⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1392 u123 123),Z2395,Z3608⟩,⟨Z762,(R u127 Z1598 127),(R Z2646 u123 123),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z771,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2651⟩,⟨⟨Z175,Z3959,Z175,Z175⟩,(R Z986 u81 81),(R u37 Z1909 37),(R u121 Z2942 121)⟩,⟨⟨Z471,Z4062,Z471,Z471⟩,(R u85 Z1166 85),Z2170,Z3328⟩,⟨(R u108 Z606 108),Z1428,(R u127 Z2414 127),Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z842 1) 21),(R u106 Z1755 106),(R u36 Z2667 36)⟩,⟨⟨Z289,Z3981,Z289,Z289⟩,Z1035,(R u37 Z1959 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z502,Z4097,Z502,Z502⟩,Z1201,(R u108 (R u106 Z2261 106) 108),Z3434⟩,⟨(R Z666 u69 69),(R u85 Z1478 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3916,(R u1 Z100 1),(R u1 Z100 1)⟩,Z925,Z1811,Z2753⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2009,Z3200⟩,⟨⟨Z528,(R Z4137 u120 120),Z528,Z528⟩,Z1305,Z2333,Z3505⟩,⟨Z703,(R u32 Z1514 32),Z2573,Z3749⟩⟩,⟨⟨⟨Z146,Z3937,Z146,Z146⟩,Z957,(R u37 Z1873 37),Z2813⟩,⟨⟨(R u1 Z417 1),Z4042,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1110 85),(R (R Z2062 u100 100) u120 120),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2372 106),Z3563⟩,⟨(R Z748 u16 16),(R u32 Z1554 32),(R Z2619 u59 59),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,Z775,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u36 Z2655 36)⟩,⟨⟨Z184,Z3965,Z184,Z184⟩,(R Z1010 u28 28),Z1931,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z486,Z4085,Z486,Z486⟩,(R u85 Z1170 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3341⟩,⟨Z618,Z1435,(R u127 Z2420 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3898,(R u65 Z66 65),(R u65 Z66 65)⟩,Z897,(R Z1761 u100 100),Z2688⟩,⟨⟨(R Z298 u69 69),Z3990,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1039,(R u37 Z1970 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,Z1220,Z2276,Z3447⟩,⟨Z671,(R u85 Z1487 85),(R u108 Z2472 108),Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3922,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z930 u81 81),(R Z1815 u100 100),Z2767⟩,⟨⟨Z382,Z4026,Z382,Z382⟩,(R u21 Z1079 21),Z2019,(R Z3207 u122 122)⟩,⟨⟨Z538,Z4142,Z538,Z538⟩,Z1325,Z2345,Z3512⟩,⟨Z714,Z1525,Z2583,Z3755⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3943,(R u36 Z151 36),(R u36 Z151 36)⟩,Z968,(R u101 Z1889 101),Z2851⟩,⟨⟨(R u65 Z441 65),(R Z4046 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,(R u121 (R u106 Z2100 106) 121),(R u127 Z3293 127)⟩,⟨⟨Z558,(R Z4162 u120 120),Z558,Z558⟩,Z1372,Z2379,Z3570⟩,⟨Z753,(R u32 Z1561 32),Z2632,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z807,(R u101 (R u65 Z1692 65) 101),(R u36 Z2659 36)⟩,⟨⟨(R Z193 u100 100),Z3972,(R Z193 u100 100),(R Z193 u100 100)⟩,(R Z1015 u28 28),(R u101 Z1935 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u106 Z492 106),Z4089,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u32 Z1187 32),(R u108 Z2205 108),Z3390⟩,⟨Z647,(R Z1442 u96 96),Z2426,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3905,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,(R u36 Z1773 36),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z332,Z4003,Z332,Z332⟩,(R u21 Z1048 21),(R u101 Z1987 101),Z3178⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,(R u121 Z1265 121),(R u101 Z2307 101),Z3465⟩,⟨Z690,Z1496,(R u108 Z2479 108),Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3927,(R u65 Z125 65),(R u65 Z125 65)⟩,Z941,(R u36 Z1828 36),Z2796⟩,⟨⟨Z401,(R Z4030 u120 120),Z401,Z401⟩,(R u21 Z1085 21),(R u36 Z2028 36),(R u127 Z3241 127)⟩,⟨⟨Z543,Z4146,Z543,Z543⟩,(R Z1337 u122 122),Z2358,Z3519⟩,⟨Z721,Z1543,(R Z2591 u122 122),Z3760⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3951,(R u36 Z157 36),(R u36 Z157 36)⟩,Z972,(R u101 Z1895 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1133 21),(R u108 (R u106 Z2144 106) 108),Z3317⟩,⟨Z565,(R Z1389 u123 123),Z2387,Z3578⟩,⟨Z757,(R u127 Z1595 127),(R Z2642 u123 123),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,Z818,Z1712,(R u36 Z2663 36)⟩,⟨⟨Z285,Z3976,Z285,Z285⟩,Z1023,(R u101 Z1939 101),(R u108 Z3095 108)⟩,⟨⟨(R u106 Z498 106),Z4093,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u32 Z1196 32),(R u108 (R u106 Z2252 106) 108),Z3417⟩,⟨Z656,Z1447,Z2435,Z3656⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3912,(R u1 Z90 1),(R u1 Z90 1)⟩,Z921,Z1785,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z343,Z4011,Z343,Z343⟩,(R u85 Z1064 85),(R u101 Z1997 101),Z3192⟩,⟨⟨Z520,Z4133,Z520,Z520⟩,(R u121 Z1277 121),(R u101 Z2322 101),Z3495⟩,⟨(R Z697 u16 16),(R u32 Z1504 32),(R Z2537 u81 81),Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3933,(R u65 Z129 65),(R u65 Z129 65)⟩,Z946,(R (R u36 Z1840 36) u44 44),(R Z2802 u120 120)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,(R u85 Z1106 85),Z2046,(R u127 Z3251 127)⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,Z1341,(R u106 Z2366 106),Z3525⟩,⟨Z737,(R Z1547 u96 96),Z2613,Z3764⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3955,(R u36 Z161 36),(R u36 Z161 36)⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64)⟩,⟨⟨Z460,Z4058,Z460,Z460⟩,(R u85 Z1156 85),(R u108 (R u106 Z2154 106) 108),Z3322⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1393 u123 123),Z2400,Z3610⟩,⟨Z763,(R u127 Z1599 127),Z2647,Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
