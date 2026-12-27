import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2753632 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128457) (lf 1630345) (lf 893035)) (node (node (lf 918828892453732493) (lf 10201423896) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416622097) (lf 1843409) (lf 1859795)) (node (node (lf 47830433718279) (lf 15772057652) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184537) (lf 14967070931) (lf 1148553160883421374)) (node (node (lf 53330676293661) (lf 15772467302) (lf 53330676293661) (lf 53330676293661)) (lf 8523341871) (lf 1859683) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034107016) (lf 1925327) (lf 15906676909)) (node (node (lf 7674638256168252850316) (lf 10469859356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 1744981) (lf 17114783975)) (node (node (lf 1261021641035644936) (lf 14227767363) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 51132995575837) (lf 3490055)) (node (lf 1351843) (lf 106115691389105) (lf 130307766132901) (lf 3178821))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 15906480325) (lf 17114718383)) (node (node (lf 46732801122323) (lf 15033172003) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 1540278906820018198) (lf 17114816699)) (node (node (lf 33537319477269) (lf 17047249022) (lf 33537319477269) (lf 33537319477269)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3244315)) (node (lf 99517145063557) (lf 1728707) (lf 13208337187768711561254) (lf 3244369))) (node (node (node (lf 13745036271621) (lf 16644177936) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 14027448463) (lf 811091)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 9002857885867424645268) (lf 16711852185) (lf 9335178535360133824700)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 140202833862875) (lf 3162411)) (node (lf 6912532487) (lf 56630687948871) (lf 128108608659625) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 10920940888539839889416) (lf 1908873) (lf 1941739)) (node (node (lf 5301723143) (lf 139648178307096) (lf 5301723143) (lf 5301723143)) (lf 35737416572945) (lf 5839167571) (lf 16712114405)) (node (node (lf 188423) (lf 12885450816) (lf 188423) (lf 188423)) (lf 1116994424494424216) (lf 1810525) (lf 3195139)) (node (node (lf 53330676293649) (lf 2031723) (lf 53330676293649) (lf 53330676293649)) (lf 139650796044462) (lf 8634112179769926238370) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 1679437) (lf 139104127590605)) (node (node (lf 1812111379) (lf 11275624488) (lf 1812111379) (lf 1812111379)) (lf 12953460881) (lf 1531274456545771540) (lf 1121531563521933496)) (node (node (lf 6789122479188201341064) (lf 15033172035) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570860085) (lf 123709890977949) (lf 3178765)) (node (lf 1351717) (lf 869299194305118384) (lf 8707908163813707907236) (lf 3211591))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 29138736029701) (lf 1925283) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125460) (lf 1761493) (lf 68727731888189)) (node (node (lf 85837127663781805736230924) (lf 126458065109076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100906021045) (lf 6510338139) (lf 3359007)) (node (lf 125905692565637) (lf 46734412128261) (lf 9076870068535266394310) (lf 3391829))) (node (node (node (lf 9740061023700435124228) (lf 10200834072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 91277957943850287122137102) (lf 16040714383) (lf 2023669)) (node (node (lf 99516339626117) (lf 15771959336) (lf 99516339626117) (lf 99516339626117)) (lf 170428463464470) (lf 2039961) (lf 69826438225983)) (node (node (lf 6509830173) (lf 15033262176) (lf 6509830173) (lf 6509830173)) (lf 4362592303) (lf 140202699579599) (lf 3309867)) (node (lf 127004935774343) (lf 12027736546106338197510) (lf 16712016103) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 745551) (lf 1941613)) (node (node (lf 113261375774854) (lf 105563585773596) (lf 113261375774854) (lf 113261375774854)) (lf 11879702697) (lf 5839151123) (lf 16980549845)) (node (node (lf 83573018345606) (lf 123158187999296) (lf 83573018345606) (lf 83573018345606)) (lf 4094124059) (lf 68725718605909) (lf 3293443)) (node (node (lf 123708011454621) (lf 17047576702) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779502624) (lf 59930162520133) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 5436448781) (lf 69826438291535)) (node (node (lf 14161240211) (lf 12886237248) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 14832803989) (lf 8389615675)) (node (node (lf 6107144219) (lf 15436636262) (lf 6107144219) (lf 6107144219)) (lf 68723839311917) (lf 139103322218709) (lf 3178773)) (node (lf 55528894308389) (lf 869298094524989600) (lf 1892455) (lf 3162443))) (node (node (node (lf 11208302727) (lf 98965710602256) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 5436465167) (lf 130857723297968)) (node (node (lf 46731190509573) (lf 16912769148) (lf 46731190509573) (lf 46731190509573)) (lf 103916265447589) (lf 16711950551) (lf 14020088513050138345532)) (node (node (lf 8117414157133615939724) (lf 138552693194836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 69825498701903) (lf 3309861)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 9076870068535266164902) (lf 3539285))) (node (node (node (lf 11342520453) (lf 105563317338136) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 1513262256791076940) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 105565196386356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288703145) (lf 6241869851) (lf 14093884496544365527102)) (node (node (lf 4362346513) (lf 139653010145376) (lf 4362346513) (lf 4362346513)) (lf 69823350956079) (lf 1585320401457348688) (lf 3211569)) (node (lf 26940786663461) (lf 15503909063) (lf 15638241449) (lf 3539297)))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (lf 8560118009301034123428) (lf 1794253) (lf 13429720636300764741676)) (node (node (lf 44533509398537) (lf 117658213859356) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766697) (lf 14295916691) (lf 16443416757)) (node (node (lf 18143619768341) (lf 15772155968) (lf 18143619768341) (lf 18143619768341)) (lf 12819325107) (lf 53332555767837) (lf 3449251)) (node (lf 303139) (lf 1441187619047604256) (lf 13134568226422340206660) (lf 3473729))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 7315628109) (lf 17114718439)) (node (node (lf 29138736029715) (lf 14227767331) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 1761367) (lf 17114833147)) (node (node (lf 119859250946194) (lf 2031811) (lf 119859250946194) (lf 119859250946194)) (lf 68723570810909) (lf 121510330736797) (lf 3424537)) (node (lf 88253503491431971867082756) (lf 680003) (lf 57731273252903) (lf 3293515))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 7449731087) (lf 129757943038128)) (node (node (lf 83418980732527781374738436) (lf 105564391079976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9002857885867424759972) (lf 1843413) (lf 1139548161054703836)) (node (node (lf 6375858199) (lf 126458199326806) (lf 6375858199) (lf 6375858199)) (lf 103915996946589) (lf 6376087639) (lf 3408169)) (node (lf 2751782919) (lf 125908377247941) (lf 197919140266024) (lf 3473751))) (node (node (node (lf 24740957921293) (lf 117657945423896) (lf 24740957921293) (lf 24740957921293)) (lf 16040452239) (lf 14027448465) (lf 2023603)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280873) (lf 104576584825608357357961242) (lf 1148555360443678942)) (node (node (lf 35736342732825) (lf 16644866148) (lf 35736342732825) (lf 35736342732825)) (lf 8523341883) (lf 1585320401457250336) (lf 3424565)) (node (lf 57727649128487) (lf 8486466157489704943750) (lf 2040041) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 10920688686960707141640) (lf 1712325) (lf 909419)) (node (node (lf 918828892453707908) (lf 15771828248) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 1712273) (lf 1859763)) (node (node (lf 5838675991) (lf 16644472884) (lf 5838675991) (lf 5838675991)) (lf 136901614182553) (lf 14967070875) (lf 9408965512754617893054)) (node (node (lf 35736342700049) (lf 16644882534) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117051) (lf 6913040483) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 1794243) (lf 16980484301)) (node (node (lf 7674638256168252850312) (lf 16644276252) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 51132995510293) (lf 17114783959)) (node (node (lf 1261025489527685128) (lf 14228676692) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738222026805) (lf 68725718556701) (lf 3178761)) (node (lf 1368227) (lf 106115691389089) (lf 130307497435301) (lf 3227973))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (lf 4094009381) (lf 15906611405) (lf 16040714415)) (node (node (lf 15944596496389) (lf 15033720928) (lf 15944596496389) (lf 15944596496389)) (lf 33538661834773) (lf 1540282755446259734) (lf 16846119099)) (node (node (lf 51129505521685) (lf 117661971955796) (lf 51129505521685) (lf 51129505521685)) (lf 106115557187741) (lf 1826911) (lf 3326235)) (node (lf 125906229469349) (lf 1859779) (lf 128108608413863) (lf 3342673))) (node (node (node (lf 22541666164741) (lf 138548129792016) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 14966972615) (lf 811059)) (node (node (lf 99516339658901) (lf 125355600674856) (lf 99516339658901) (lf 99516339658901)) (lf 4228276263) (lf 2040033) (lf 1139544861982818492)) (node (node (lf 2214830105) (lf 139652339056726) (lf 2214830105) (lf 2214830105)) (lf 4362592315) (lf 140202833862871) (lf 3195179)) (node (lf 88859811084653856798556166) (lf 56630151012359) (lf 16712016103) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 1044949476048404616) (lf 1958123)) (node (node (lf 9961593105863934074886) (lf 10940022812) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11215841098488869093392) (lf 6107603027) (lf 16712114389)) (node (node (lf 5838659591) (lf 13087801408) (lf 5838659591) (lf 5838659591)) (lf 1116998273120665752) (lf 53332555817045) (lf 3227907)) (node (node (lf 106113677893785) (lf 2031851) (lf 106113677893785) (lf 106113677893785)) (lf 1581121) (lf 1876069) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 5436448837) (lf 139104127590573)) (node (node (lf 5570224147) (lf 12080021539) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 1531270608053633044) (lf 2056315)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 139103053766869) (lf 3326221)) (node (lf 29140078370853) (lf 869299194305118368) (lf 9003056068993060733092) (lf 3227975))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 5436465223) (lf 16040960209)) (node (node (lf 46730922074117) (lf 2031651) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 16711868629) (lf 1711436586065690716)) (node (node (lf 121506840682651) (lf 14227955796) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021021) (lf 53332690001999) (lf 3490079)) (node (lf 125906229436549) (lf 55531042021381) (lf 9076870068535266394278) (lf 3424597))) (node (node (node (lf 92918464454791) (lf 10939990040) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 8781650092566125265038) (lf 2056437)) (node (node (lf 117108525670533) (lf 16644374568) (lf 117108525670533) (lf 117108525670533)) (lf 170427658059798) (lf 1117015867253227672) (lf 1720444884832075870)) (node (node (lf 2214797329) (lf 15772418144) (lf 2214797329) (lf 2214797329)) (lf 532543) (lf 1008928926708973774) (lf 3326251)) (node (lf 783718705347707014) (lf 14430101703) (lf 136904835915945) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 26939175854089) (lf 10469531676) (lf 26939175854089) (lf 26939175854089)) (lf 106114751783057) (lf 6107586579) (lf 16980549813)) (node (node (lf 117657945956498) (lf 125357211287616) (lf 117657945956498) (lf 117657945956498)) (lf 8254890043) (lf 51133398294557) (lf 3326211)) (node (node (lf 106113677861009) (lf 16913465468) (lf 106113677861009) (lf 106113677861009)) (lf 1441187619047702576) (lf 55531981545509) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 6241755205) (lf 69826438291503)) (node (node (lf 7748434236364146507923) (lf 548899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 14295802005) (lf 8523833435)) (node (node (lf 6107127827) (lf 876611) (lf 6107127827) (lf 6107127827)) (lf 68723839311901) (lf 123709890863261) (lf 3277077)) (node (lf 55528088969221) (lf 1597507) (lf 57731273482279) (lf 3195211))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 6375989319) (lf 1071986469257216176)) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (lf 101716973625493) (lf 2040023) (lf 1711436585126035516)) (node (node (lf 8117414155484147122316) (lf 139652204838996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 6510338127) (lf 3211559)) (node (lf 1368103) (lf 15369674949) (lf 1908841) (lf 3359063))) (node (node (node (lf 10268844169) (lf 10201096216) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 1513254010252525584) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 12080144436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288703129) (lf 6376087635) (lf 1720444884026638398)) (node (node (lf 6509830161) (lf 126459138850916) (lf 6509830161) (lf 6509830161)) (lf 8523358271) (lf 12986944728738600452128) (lf 3244337)) (node (lf 22542605918217) (lf 14430036103) (lf 16712016101) (lf 3195235)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 1925325) (lf 13429788191944845393964)) (node (node (lf 82209907356971112272592904) (lf 123155772080156) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686313) (lf 14698602707) (lf 17114800375)) (node (node (lf 10330320810210796666888) (lf 16644571200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16845889723) (lf 68725987057741) (lf 3514795)) (node (lf 319523) (lf 1441187618913386528) (lf 13134568226422340206628) (lf 3506497))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 14832771277) (lf 16040911055)) (node (node (lf 46730922074131) (lf 14228414548) (lf 46730922074131) (lf 46730922074131)) (lf 12148170899) (lf 52232641372183) (lf 16980599003)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 95507501207548606221221916) (lf 139103053717661) (lf 3473689)) (node (lf 88255274378863047984037892) (lf 811075) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14027448519) (lf 1007715)) (node (node (lf 83418980840616371454885892) (lf 11274838056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 9002857885867424759956) (lf 16711950549) (lf 1139548161054703804)) (node (node (lf 10551960982613844508694) (lf 14362173526) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 139100905971885) (lf 69825364418639) (lf 3424553)) (node (lf 6912548903) (lf 125908377182341) (lf 15638257893) (lf 3490135))) (node (node (node (lf 9887797121270329483268) (lf 123155503644696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 1712333) (lf 2056419)) (node (node (lf 204823) (lf 125356405981236) (lf 204823) (lf 204823)) (lf 136901614280857) (lf 14967087323) (lf 1148555360443678910)) (node (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 516143) (lf 1585320401323032608) (lf 3473717)) (node (lf 57727112241161) (lf 14027382981) (lf 16712016041) (lf 3424613))))) (node (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 10920940892388331929636) (lf 1908945) (lf 876643)) (node (node (lf 1140973575) (lf 16644243480) (lf 1140973575) (lf 1140973575)) (lf 26941055115281) (lf 15101206673) (lf 9224480056518695862450)) (node (node (lf 188435) (lf 138550545711156) (lf 188435) (lf 188435)) (lf 864792845361676440) (lf 14698569883) (lf 3162371)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117039) (lf 106993846205060452603936802) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 1925339) (lf 16980484269)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460905) (lf 1531274456545771588) (lf 16577781975)) (node (node (lf 1261025489527668744) (lf 14362001475) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738222026781) (lf 105181121531399715726917660) (lf 3227913)) (node (lf 1466531) (lf 106115557171377) (lf 9003074085041039229124) (lf 3293509))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (lf 7315234853) (lf 14832738445) (lf 140203773452495)) (node (node (lf 29139004497941) (lf 15436374118) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 14967038151) (lf 2072701)) (node (node (lf 51131384602653) (lf 123159530176596) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472891) (lf 53332690034775) (lf 3490077)) (node (lf 125905424130181) (lf 1613893) (lf 127008828350631) (lf 3277139))) (node (node (node (lf 22541666230281) (lf 139647641436176) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 16040714439) (lf 679987)) (node (node (lf 117108525703317) (lf 126455112319016) (lf 117108525703317) (lf 117108525703317)) (lf 4228177943) (lf 1843353) (lf 2089087)) (node (node (lf 2214830097) (lf 125359358771296) (lf 2214830097) (lf 2214830097)) (lf 4362592315) (lf 140202833862863) (lf 3244331)) (node (lf 96218610196615) (lf 56630687883271) (lf 1908967) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 647245) (lf 1925347)) (node (node (lf 113809185431687) (lf 92369446043676) (lf 113809185431687) (lf 113809185431687)) (lf 11215908654132681342992) (lf 5704933395) (lf 16712114357)) (node (node (lf 712727) (lf 116561118134336) (lf 712727) (lf 712727)) (lf 4228358203) (lf 68725987057755) (lf 3252619)) (node (node (lf 106113677893777) (lf 16912449643) (lf 106113677893777) (lf 106113677893777)) (lf 35738356260913) (lf 59930430972003) (lf 3178813))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 5570256915) (lf 12080930868) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 1531274456545656852) (lf 8523849851)) (node (node (lf 1946378259) (lf 15301640259) (lf 1946378259) (lf 1946378259)) (lf 35738221977629) (lf 121510733455517) (lf 3293455)) (node (lf 55528357437477) (lf 869299194305052832) (lf 9003074083391570215076) (lf 3293511))) (node (node (node (lf 79187223900077411688054791) (lf 85771570872336) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906250925) (lf 6376005711) (lf 16040960177)) (node (node (lf 46732801155093) (lf 2031779) (lf 46732801155093) (lf 46732801155093)) (lf 11363464594523139899412) (lf 14430150809) (lf 1711436586065690684)) (node (node (lf 121506840682645) (lf 15772319828) (lf 121506840682645) (lf 121506840682645)) (lf 106115557138605) (lf 69825498701911) (lf 3522847)) (node (lf 6641602578041397330052) (lf 11953868503918561476612) (lf 8781695141208057757862) (lf 3473749))) (node (node (node (lf 9731907719) (lf 92369177608216) (lf 9731907719) (lf 9731907719)) (lf 12819243183) (lf 1712209) (lf 2007267)) (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 170428463366166) (lf 1794139) (lf 1720444884832075838)) (node (node (lf 4362346521) (lf 16644833376) (lf 4362346521) (lf 4362346521)) (lf 8523358271) (lf 1843297) (lf 3457327)) (node (lf 1035923583015338118) (lf 15503843527) (lf 16712016101) (lf 3490145)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160357) (lf 1695949) (lf 68726792429613)) (node (node (lf 44531361898505) (lf 13087506460) (lf 44531361898505) (lf 44531361898505)) (lf 12953460911) (lf 102157552558725185994768402) (lf 16443547861)) (node (node (lf 117657945956486) (lf 126456722931776) (lf 117657945956486) (lf 117657945956486)) (lf 12819341499) (lf 53332555767885) (lf 3350935)) (node (node (lf 123708011454617) (lf 17047683198) (lf 123708011454617) (lf 123708011454617)) (lf 1441187619047702560) (lf 57731139018789) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 1335363) (lf 1220629) (lf 1220629)) (lf 483379) (lf 121510330671253) (lf 8523833403)) (node (node (lf 10404369013426366930962) (lf 1597547) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33538661785629) (lf 139103322218653) (lf 3375385)) (node (lf 55528894341157) (lf 565315) (lf 61029942616135) (lf 3244363))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 7449731143) (lf 130857723101360)) (node (node (lf 46732801122309) (lf 17046986878) (lf 46732801122309) (lf 46732801122309)) (lf 103915996881045) (lf 1761433) (lf 139105067180253)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 8523620447) (lf 3309863)) (node (lf 3154452519) (lf 14295801989) (lf 57731273498665) (lf 3408215))) (node (node (node (lf 11342585993) (lf 13087473688) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 1712335) (lf 2023651)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 8255168603) (lf 14093884496544365527102)) (node (node (lf 6510092321) (lf 15301697636) (lf 6510092321) (lf 6510092321)) (lf 516155) (lf 1585320401457348640) (lf 3375413)) (node (lf 57727112241189) (lf 15503777927) (lf 136904835899561) (lf 3342691)))) (node (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 1695939) (lf 16980484325)) (node (node (lf 6493974569610265067656) (lf 125354795368476) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 14698569875) (lf 16712130791)) (node (node (lf 10330320810210796666888) (lf 138551351017536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824091) (lf 68725987057693) (lf 3547567)) (node (lf 417827) (lf 106115691421881) (lf 13134550210374361710628) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 15906513101) (lf 16040911023)) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 1540282755446358086) (lf 16980598971)) (node (node (lf 51129237069845) (lf 16913031292) (lf 51129237069845) (lf 51129237069845)) (lf 95509714830349899919622172) (lf 139103053652125) (lf 3490073)) (node (lf 99517413531813) (lf 1614019) (lf 13208364209916567371846) (lf 3178833))) (node (node (node (lf 13745036271623) (lf 126453501706256) (lf 13745036271623) (lf 13745036271623)) (lf 4228259887) (lf 14966989007) (lf 1007699)) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 9002839869819446395028) (lf 2040021) (lf 1139548161054572732)) (node (node (lf 10551960982613844508686) (lf 15772336214) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 139100905971869) (lf 6376054863) (lf 3457321)) (node (lf 56627600613383) (lf 8412670172895966150788) (lf 136904835916005) (lf 3539287))) (node (node (node (lf 9887797121271134789636) (lf 125354526933016) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416622121) (lf 15101206733) (lf 2056403)) (node (node (lf 5838675991) (lf 126455917625396) (lf 5838675991) (lf 5838675991)) (lf 106115288604825) (lf 14832853203) (lf 1148555360443547838)) (node (node (lf 35736342732817) (lf 139653278580836) (lf 35736342732817) (lf 35736342732817)) (lf 8523341871) (lf 15101304993) (lf 3506485)) (node (lf 26940786647049) (lf 1630405) (lf 1908905) (lf 3457381))))) (node (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (lf 89464347790445215167578120) (lf 1712265) (lf 1007723)) (node (node (lf 3154255887) (lf 138548666662936) (lf 3154255887) (lf 3154255887)) (lf 35737416605713) (lf 1728595) (lf 16980582645)) (node (node (lf 5838659603) (lf 139650057355316) (lf 5838659603) (lf 5838659603)) (lf 1116998273120764056) (lf 9224371956933029675162) (lf 3187075)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 105565935583406) (lf 15504023779) (lf 3473719))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (lf 876591) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 12544200348022960848916) (lf 16712130745)) (node (node (lf 10805780629) (lf 14362894422) (lf 10805780629) (lf 10805780629)) (lf 68723839311931) (lf 105181121517887267174711324) (lf 3326217)) (node (lf 1859747) (lf 106115557171361) (lf 9003074085041039229092) (lf 3342661))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 15906480269) (lf 140203773452463)) (node (node (lf 46731190542357) (lf 1335403) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 68727732019261)) (node (node (lf 51131384569877) (lf 125358553464916) (lf 51131384569877) (lf 51131384569877)) (lf 103916399665309) (lf 69825498701915) (lf 3522845)) (node (lf 125906229502117) (lf 55531042086981) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 9739988966106397196292) (lf 85772107743256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468943) (lf 16040845519) (lf 1666398938913718322)) (node (node (lf 117110136316053) (lf 11275165736) (lf 117110136316053) (lf 117110136316053)) (lf 170428463464486) (lf 16711950489) (lf 69827243532351)) (node (node (lf 4362346525) (lf 126458870415456) (lf 4362346525) (lf 4362346525)) (lf 69823350956091) (lf 140202699612375) (lf 3260715)) (node (lf 127005338443943) (lf 12027664488512300269574) (lf 15638257833) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (lf 101716168335525) (lf 745549) (lf 2056427)) (node (node (lf 113811198713999) (lf 98966515908636) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783081) (lf 6107619411) (lf 16980549861)) (node (node (lf 5838659591) (lf 117660629778496) (lf 5838659591) (lf 5838659591)) (lf 4094124083) (lf 53332555816989) (lf 3260675)) (node (node (lf 123705863938193) (lf 17046683755) (lf 123705863938193) (lf 123705863938193)) (lf 35738356260897) (lf 57731139264549) (lf 3277117))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 1925293) (lf 7315529805) (lf 1957999)) (node (node (lf 12013756563) (lf 12885426211) (lf 12013756563) (lf 12013756563)) (lf 434227) (lf 14832804037) (lf 8389615707)) (node (node (lf 3959660571) (lf 15435874371) (lf 3959660571) (lf 3959660571)) (lf 68723839311925) (lf 139103053766813) (lf 3457297)) (node (lf 29139809902597) (lf 869299194036617376) (lf 9003074085041038983332) (lf 3342663))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 7449747535) (lf 130857723298000)) (node (node (lf 29139004465157) (lf 16912449571) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 1843415) (lf 1711436586065559612)) (node (node (lf 6936696433977169445004) (lf 16644735060) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138589) (lf 6510338135) (lf 3178789)) (node (lf 8412490009117514285188) (lf 11953940561512599404548) (lf 9076843046387410583718) (lf 3490133))) (node (node (node (lf 11342520455) (lf 98966247473176) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 53331750395921) (lf 2007251)) (node (node (lf 117110136283269) (lf 139649252048936) (lf 117110136283269) (lf 117110136283269)) (lf 1396149972701069334) (lf 6376104027) (lf 1720444884831944766)) (node (node (lf 6509830169) (lf 138553498501216) (lf 6509830169) (lf 6509830169)) (lf 4362592303) (lf 53332690051105) (lf 3178801)) (node (lf 1384489) (lf 13893165191) (lf 1908965) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 1679555) (lf 68726792233005)) (node (node (lf 26939175837705) (lf 116558702215196) (lf 26939175837705) (lf 26939175837705)) (lf 11879702673) (lf 14698586323) (lf 16443547829)) (node (node (lf 1253401) (lf 12885778496) (lf 1253401) (lf 1253401)) (lf 16845873339) (lf 68725987057749) (lf 3416479)) (node (node (lf 1008894837687255184) (lf 139654889193596) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 11806208975238779502624) (lf 59930162274341) (lf 3440961))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 5167947789) (lf 13503584176538449985582)) (node (node (lf 15944596496403) (lf 1597603) (lf 15944596496403) (lf 15944596496403)) (lf 417811) (lf 9003002017000365523092) (lf 8255135803)) (node (node (lf 120409073885339) (lf 2031683) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810925) (lf 139103053717709) (lf 3408153)) (node (lf 55528894275589) (lf 581699) (lf 61029942616103) (lf 3260747))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 7449862223) (lf 130857454665904)) (node (node (lf 83417800140907063963435012) (lf 98967321215016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 6936804533563976614036) (lf 16711868569) (lf 139104127525053)) (node (node (lf 6375858209) (lf 125358687682646) (lf 6375858209) (lf 6375858209)) (lf 139101174472861) (lf 69825364451415) (lf 3375401)) (node (lf 56628003282983) (lf 15369543813) (lf 1621353597059760168) (lf 3424599))) (node (node (node (lf 11342651529) (lf 116558433779736) (lf 11342651529) (lf 11342651529)) (lf 16040583343) (lf 15101206735) (lf 2023635)) (node (node (lf 1677910035) (lf 117659824472116) (lf 1677910035) (lf 1677910035)) (lf 101716973658265) (lf 6376087579) (lf 140203773386943)) (node (node (lf 18143888220177) (lf 15772450916) (lf 18143888220177) (lf 18143888220177)) (lf 8523341883) (lf 12986944728738600452128) (lf 3391797)) (node (lf 26940786663433) (lf 127008023109831) (lf 15638241449) (lf 3375461)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 1794255) (lf 15906676941)) (node (node (lf 7674638247921714299016) (lf 126454307012636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 8043744303020015894674) (lf 16712130775)) (node (node (lf 1261025489527685140) (lf 139650862661696) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3383707)) (node (lf 811043) (lf 106115691421873) (lf 13134568224772871192612) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (lf 3288702989) (lf 14832738501) (lf 17114718415)) (node (node (lf 46731190509587) (lf 14362632278) (lf 46731190509587) (lf 46731190509587)) (lf 837768498751226002) (lf 1540282755446358038) (lf 17114816731)) (node (node (lf 51131384569883) (lf 17046683715) (lf 51131384569883) (lf 51131384569883)) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3522841)) (node (lf 125905692598437) (lf 1630403) (lf 13208364209916567371814) (lf 3211601))) (node (node (node (lf 22541666164743) (lf 15771762704) (lf 22541666164743) (lf 22541666164743)) (lf 3288719375) (lf 16040730831) (lf 1007667)) (node (node (lf 117108525670547) (lf 117659019165736) (lf 117108525670547) (lf 117108525670547)) (lf 9002857884217955877012) (lf 1745049) (lf 1139548160517701820)) (node (node (lf 10551960982613844475918) (lf 16644751446) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 139100905906333) (lf 8523604055) (lf 3522857)) (node (lf 6912598055) (lf 1630279) (lf 15638257893) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 126454038577176) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 14027432081) (lf 2056371)) (node (node (lf 1677910023) (lf 12080472116) (lf 1677910023) (lf 1677910023)) (lf 136902151184553) (lf 14832853147) (lf 1148555359906676926)) (node (node (lf 53328528777233) (lf 15435915366) (lf 53328528777233) (lf 53328528777233)) (lf 1040447) (lf 1013431976714698912) (lf 3522869)) (node (lf 57727112224777) (lf 1712327) (lf 16712016041) (lf 3506533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26660b3836b0729 0x266e1f0854b0979 0x267639c882d0fd5 0xb5e16b867105c1) (w 0x1bba338c0e90382 0x26861bf899f8d5a 0x12924d1c489097d 0x8da4d2c6cb0cba)) (q (w 0x1bba4d3c383070a 0x20dc3fc49a98cba 0x1c7c3e984c29357 0x26be09189ad8e6a) (w 0x1b7e371866b0dbd 0xb22371c54f0985 0x1f4a4d8c2af019a 0x21043c049b39082))) (q (q (w 0xba44dbc735136b 0x3344dcc2af023e 0x26f62aa89a09377 0x1fa44dfc8371069) (w 0x270e2ba86cb1383 0x16a62d4866d0b5d 0x8a41be81d505cd 0x1c343a787650376)) (q (w 0x4382870b0e0e 0x19e434185ca8377 0x1d3e081811e8b5f 0x109c041808d013d) (w 0x27164d98734811b 0x271e377865f05d1 0x1c6438d88450f12 0x12fa4e4c7d70fb6)))) (q (q (q (w 0xabc17449cb8cca 0x1b624e7c10d139b 0x12a24e8c6910d72 0x210441f49d38912) (w 0x12fa4ebc83313ab 0x1224086855f1392 0x276e06282c893b3 0x2362371c0fd0dc5)) (q (w 0x23ea4eec91b0606 0x264a4efc9050c3a 0x1b624f0c68d0d26 0xbcc46c49e38ce6) (w 0x137447a49e585ee 0x24324f4c90313cf 0x27b648d89eb89ba 0x13a44f7c4df129d))) (q (q (w 0x27ce26e887693e3 0x25b24f8c9f1110a 0x27de27489f589ca 0x27dc44284e310f5) (w 0x27ee35c86dc93f3 0x27f63e988410f8d 0x27724ffc8370f29 0x20c43d94a018602)) (q (w 0x280417e88ea9407 0x1a4c4fd49dd93ba 0x1f9a502c3511403 0x282641f8a079082) (w 0x208e38f88230ccd 0x282e17b82fb11d5 0x1f62506c82d0ef1 0x28464048a0f9042))))) (q (q (q (q (w 0x1f22509c9b50ee9 0x285e3f48a15906e 0x12f4503ca070fa5 0x1fb63f787ec9433) (w 0x27fc3bb4a1b8f36 0x287e3f48576943b 0x21b443882ff1109 0x20b43e549dd93ba)) (q (w 0x288e32e86ea9443 0x21c2512c83b0d9d 0x27964f2886d05e2 0x282c46b83031205) (w 0x129e24484a6944f 0x1bba514c6b90db5 0x21043c94a2b86da 0x28be4da8792945b))) (q (q (w 0x13de27b84f10ae5 0x8da518c67905b5 0x13a44814a338532 0x25344d38952946b) (w 0xa941d84a379176 0x28ee3c082e69473 0x258a51ec2af0595 0x241251fc69b0d3e)) (q (w 0x253a520c68d0d0e 0x1b7a521c90301ce 0x19fc36d4a458c3a 0x1d1638d8744948f) (w 0x29263438691129d 0x292e349869111e9 0x104c3b487e50f71 0x190411b4a4d8452)))) (q (q (q (w 0x1a4c3438902949f 0x294e15d82da94a3 0xa941d44a5581c2 0x1874320865094af) (w 0x296e1a886dc94b3 0x1c543b54a5d8d26 0x26a425e476b8452 0xd7434986dc94bf)) (q (w 0x298e35e823694c3 0x8da532c3610731 0x20dc3bb4a678492 0x233449c801494d3) (w 0x14f431186de9273 0x29b63f7877c94d7 0x29c61658a6f8f9e 0x13a44af4a738956))) (q (q (w 0x1f3253bc4d514eb 0x12ac53cc7fd1042 0x1ae45304a7b8b3a 0x1a441ae82da94fb) (w 0x28b441f4a7f81da 0x2a063f787ce945b 0x221a541c69b0d51 0xbe43544a858a2e)) (q (w 0x2a261528220950f 0x2a2e0d081a30439 0x200a546c6110dbd 0x1acc3774a8f9082) (w 0x2a4e33284aa9523 0x29823b4c7690451 0x11943244a958a6a 0xa640de8220952f)))))) (q (q (q (q (q (w 0x2a6e4d484be9533 0x17f411082530ca1 0x17f4152821e953b 0x62c1ab83b0953f) (w 0x2a8e51783949543 0x2a9638f878105d5 0x20e2506ca0d1071 0x18443294aa7905a)) (q (w 0x2aae4eb86cc9553 0x1b3c17389b51065 0xb9a556c6ad06da 0x1e4c1ca4aaf86da) (w 0xdb455182e69563 0x27fe4ff88349567 0x20dc3ac4ab5872a 0x16aa55bc2050eee))) (q (q (w 0x1b0c3424ab987a6 0x2aee33282c88d87 0x206255ec1750ae9 0x206631a84131406) (w 0x1c6c42287db14bd 0xb9c3c287890e32 0x1f5a501c36d0a9a 0x2afe4228a5f905a)) (q (w 0x197c3328a2b097a 0xe62501c54d1406 0x2b0e0ba8ac186e6 0x1e12562c6b90df1) (w 0xb9c3c2c845105a 0x20ac3854ac78dde 0x2b2e00087651593 0x1d6a566c35b046d)))) (q (q (q (w 0xd24566475b905a 0x2b3e1b9899e959b 0x104c0008ac90f69 0x2b4630886cc9593) (w 0x2b4e38b88350d9d 0xb1a56ac9c10d9d 0x20d43664ad7855e 0x2b6e41587b495b3)) (q (w 0x169256ec54d0979 0xabc17346298c52 0xd2c1af823695bf 0x2b8e0d8859c95c3) (w 0x1c4a572ca090ddd 0x19842cc47138e2a 0x1c5c3e487f9094a 0x1c7c41f89bc8e2b))) (q (q (w 0x68c0f547f99066 0x20ca573c059107f 0x1fbc3ed4ae99366 0x294a576c78915d7) (w 0x1aac3774a5381ba 0x2bc60d8820495df 0x12a2579c6bb0d09 0xb9a57ac51901a6)) (q (w 0x2bde0e982af06fe 0x2bda57cc6110c9d 0x12f43ed871b0f12 0x21dc24483df0a9a) (w 0x280c4384af789ba 0x21bc34686a905ea 0x74c34e83df15ee 0x18443284af78b86))))) (q (q (q (q (w 0x2bdc1f8887895f7 0x2bf635686ce95ef 0x1ab42aa837f158d 0x2bde57b888895ff) (w 0x2be24e0c9c10af5 0x131437c4af988da 0x1b3a581c66b1603 0x21bc38f832f1066)) (q (w 0x7bc17c878113ba 0xd8413881eb05ce 0x2c0c35484c50e02 0x1974332848910f2) (w 0x145c02c81d30346 0x2c1e1ff8656960b 0x1aa42e38b098422 0x2c1a585c5c30d3a))) (q (q (w 0x1640d181eb04d6 0x2c3e2e38b0b161b 0x1e2456f4b118b86 0xd8425e87db0e36) (w 0x2c4c58188789627 0x21dc58281d307be 0x150c346886f09ba 0x2c4433586f90df6)) (q (w 0x170c2e38af70d3a 0x15d450d8394960b 0x2c4c17c886e9623 0x9c443c81eb0912) (w 0x1be437d84c50a86 0xf7c34386b90d52 0x2c4e02c81d30346 0x2bdc5898b05110d)))) (q (q (q (w 0x170c34e84dd10ee 0x28642ba4af78b8e 0x23c447b81870912 0x1aa426282f905fe) (w 0x28662a1851707be 0x1c6c582c78905d9 0x122408184bd0fb6 0xd842a183df11ee)) (q (w 0x2c5633284a49627 0x286434683f11625 0x7ac2e181d30d3a 0x286602c81a304e2) (w 0x1c7c3c0836115bd 0x10041104b138f8e 0x243c4d382ff0532 0x26c4165832f0352))) (q (q (w 0xb9c3c0871f0eea 0x12a4332848912ba 0x3341b085171626 0x9c40f58a1907e2) (w 0x170c02c81d30346 0x286624484bc8803 0x1bec35f84c50ad5 0x15b434e84630802)) (q (w 0x1b3a200caf70b8e 0x28741ca4ab5956a 0x109a58bc2c91627 0x195c328845b0c4e) (w 0x8dc108845b877e 0x1b0413886a903d6 0x1c04307866b0d7e 0x68c34e84010df2))))))) (q (q (q (q (q (q (w 0x10062e385c300b2 0x193a313cad50ae9 0x15d256ac657049a 0xbfc1c34b19940e) (w 0x2c7626e89429637 0x1c02581cb030d51 0xc6c58044c5898a 0x9c40f582ff070e)) (q (w 0x68c58e8b03098a 0x2bb4261431b80b2 0x1a243168650898b 0xe1c11683190d0a) (w 0xc6613882ff0422 0x2c063278ad50c59 0xc64354868907fe 0x15ac20c84250a02))) (q (q (w 0x9c40f586f908c6 0x1aa218cc0590346 0xc6433586c11636 0x1640d1827103d6) (w 0xc6625c86c50ada 0x2c6e135821103d5 0x1bec33586a9160e 0x1a7402c81a30632)) (q (w 0xc662e285c70b86 0xc6a58ec6c1046d 0x170c34e84010632 0x27fc36643198b8e) (w 0x100657682ea8637 0x2c7e08182af0986 0x2c3256cc71715b1 0x2c24590c5c30b8e)))) (q (q (q (w 0x54a584c5c30b8e 0x1c7439f4b23816a 0x74c1578afe8e7f 0x68c13581ea95ff) (w 0x1a3457f88f4964b 0x170c34e86a90d16 0x2c24354868b12a6 0x2c9e18c85c30d3a)) (q (w 0x1b2c30883ff0c9d 0x170c35685170ff2 0x31c44747f98b8e 0x1a343fc89069653) (w 0x2cae236857a8ff3 0x20d438b86570fd2 0x2bec35681870d96 0xbfc108890711e2))) (q (q (w 0x1a743fc86a905f2 0x1fe628b85c70b86 0x20e2543c68d150d 0x1b2c2568afb9442) (w 0x169c2d58611078a 0x2cbe32e84a8965b 0x20e43e78b318d9e 0x1de43be87190e36)) (q (w 0x247c19789b10ef3 0x1c3438580008f9f 0x1c3638f8a3a8e17 0x170c2e382a5160d) (w 0x1fe40668aff0f9e 0x1f2c25447cf8a2e 0xb2441c86650e32 0x16923fcc7790d9e))))) (q (q (q (q (w 0x27f456e4a3b8d12 0x12a257fc4890952 0x1f241658b338cca 0x10f43164b358eee) (w 0x15d259bc6510cae 0xc843674b398aaa 0x2cf603281229677 0x1f2e3e58b1505cd)) (q (w 0xc6459387cf1641 0x1e043e5431995ee 0x20cc41c871f0e32 0x33419787f88e33) (w 0x1f2e3b5881e8f03 0x12b23e7c4350d95 0x1c743af4b15816a 0x1e2e38e878a8ebf))) (q (q (w 0x28f2590c1e7046d 0x1c743bf4a3d819a 0x1dfe56582288e3b 0x2cd2565c6110d95) (w 0xf142d54b27819a 0x1f2459384ad0352 0x1de41644b27819a 0x33459ac65f0ef3)) (q (w 0x8a23c0c781065e 0x2bec25447658eca 0x19743654b3f8d96 0x2d063e388330952) (w 0x104a5a1c65b0b31 0xd0411b47b58f6a 0xd641a38236968b 0x2d1e32e86ce86b3)))) (q (q (q (w 0x1c5c3e48835094a 0x2d2e30e85a69693 0x2d363bb88370e6d 0xb2a5a7c9ab0eb1) (w 0xdfc4dd4b51819a 0x2d560bd8b5381f6 0xafa594c0cd1651 0x197c51540af815e)) (q (w 0x2d660b78b5296af 0x169a5adc7970731 0x20dc5934b5d8c56 0x2d7e07d82ec964f) (w 0x1bba5b0c69d0d51 0x26dc0914b638cbe 0x2d9e50a873696cb 0x1c1638387050001))) (q (q (w 0x12a2383c37f16bd 0x24723e4c7170f92 0xbb45b082f506d6 0x13043ed871b0f12) (w 0x170c0e983df0206 0xfc44b08af70912 0x2da64d987748e37 0x12240818a3d0982)) (q (w 0x1d76410875c96d7 0xf7c5b54b6d8e76 0x1d3c4e284c096d7 0x61c5b7c4890206) (w 0x1c6c48280cd07be 0x2dc657b83f112c2 0x15bc4bd8b270fa9 0x2c7c5b781b10982)))))) (q (q (q (q (q (w 0x247417f88ed0206 0x74c1ef8b6b16e2 0x258424485c50b86 0x1c6c48280cd07e2) (w 0xf7c37145c595ee 0x170c2e28b608e37 0x2c9e28c85748b8b 0x13025b5c17b0ae9)) (q (w 0x5bc3a74b718802 0x1f4c38f873516e7 0x1714520871b019a 0x17161f88af712c2) (w 0x47a38fc60f1639 0x2c762548af796ce 0x12925bacb670951 0x3fc0914b77878a))) (q (q (w 0x171618c85c496f3 0x1e5c39cc82d0e71 0x2df61b582ec96f7 0x2dfe2a68b1915b9) (w 0x80a5c0c4891639 0x1ae437d42038352 0x2c6e0d18b1a9707 0x170c2e28687161d)) (q (w 0x2c3e2448adc8b8b 0x2c325c2c36105d9 0x2c362e185c703ce 0x2c340f586871615) (w 0xbaa585c0590346 0x1f9c2ba4b0d855e 0x2e261ed85aa970f 0x48a5c5c6650981)))) (q (q (q (w 0x2ad25bdc39b16f6 0x254255ac6ad06da 0x32409243198632 0x17145858318971b) (w 0x17165518ade8633 0x1b3a585c07f0141 0x1ddc41a82c90cbe 0x29b416447178e2e)) (q (w 0x137418c47778e7a 0x21043ab431989d2 0x29b61bf89d8906b 0x1de619c80d30ef1) (w 0xb1a5c7c0b50951 0x29e42544b139626 0x67c3e54b918b36 0x113c13286670c6a))) (q (q (w 0x180412383290586 0x1b3c2b886eb133e 0x1f9c42288270d96 0x210441687ef1066) (w 0x2bfc3e987d70fb6 0x145c3568489161e 0x2bb426047d38a9a 0x2d1257fc2ef0faf)) (q (w 0x1c643654b0f869a 0x2d1650982c88e33 0x2e4e1cc8a2f05d9 0x27e44aa8b1f11f1) (w 0x1a3437c854309c6 0x2c243548b030cd6 0x170c1ef869d03a6 0x25c22e1c3190b8e))))) (q (q (q (q (w 0xc642e185c789c6 0x31c0bc8b6e8b87 0x2c263af82049607 0x2e5619981790735) (w 0x28aa3bcc5230ef1 0x198c2cd4b978abe 0x19425cdc2cb1733 0x2d7a21ec657087a)) (q (w 0x2e7607d8b6596ca 0xebc1d58293161d 0x2e862f686a8973f 0x1b6c1d5862b134d) (w 0xb625d1c6b906a2 0x93436d867f0492 0x2e9e14a83ae974b 0x29325d4c5230951))) (q (q (w 0x21125d5c12f0262 0x178c354482d905a 0x173a5d7c69d175b 0x2ec634e85dd0b0e) (w 0x81a3fdcaa70ff5 0x92416b42078ebe 0x27f42544aa78762 0xd4c11b4bb39346)) (q (w 0xa7c1d84bb58686 0x2dd65ba811c976f 0x8b415c81cf05b1 0x18c43198a4c9773) (w 0x2eee33085c08c63 0x17024d0c55f1341 0x1f6c33187ef1016 0x2eda3edc4c115fe)))) (q (q (q (w 0x2bec3684aff869a 0x29e653c8598976f 0x2022403c82d100d 0x20d4401482d9042) (w 0x214043877e9007 0x56c0af812f025a 0x197c37a412d82ca 0x1ff641087fc825f)) (q (w 0x173a41ac0e305ad 0x13025dec1d307be 0x2eec2604bbf890e 0x2f0655f89a29777) (w 0x2f0e014802b05ad 0x15e138805703d5 0x25620f5c61d0db5 0x299a5e2c9490912))) (q (q (w 0x2f044d04a6784da 0x299a4d0c10d0abe 0xec416d82e10572 0x129457d86ca85c3) (w 0x2f0633d86fa94cf 0xb625d3c9a7174d 0x1be25e3c66d0d06 0x1a0c16e4bc98c72)) (q (w 0x9bc37d4bcb8cda 0x17bc2408656979b 0x20e2238082979f 0x172a389c7130001) (w 0xd841d54bd18d42 0x160c2df4bd38642 0x1e763cf879c97ab 0x157c5cb8abf097d)))))))) (q (q (q (q (q (q (q (w 0x1c7c37d4abf8d5a 0x202450789a297af 0x45400581129013 0xd541a282368227) (w 0x283e0698ba8822b 0x1d325d9c4891765 0x2aac4cf474d8f3e 0x2f6635686ec9557)) (q (w 0x1c7a5edc6ad172d 0x2f7638086fd0c82 0xf3c2098adb0f45 0x19fc30486da95b7) (w 0xd441d582db05c2 0x1bfc339870085c3 0xb412881ce8dff 0x15e0d180568e03))) (q (q (w 0xafa380c1a10e01 0x182c32442bf834a 0xfe61df83f88c93 0x127a2c4c3c30b11) (w 0xef41ee449f8782 0x7b60d181ec87bb 0x73a316c6090c59 0x6840e641cf8342)) (q (w 0x7460d081d0839b 0x2ba54bc60b152d 0x180430d40af863a 0x18663008618863b) (w 0x12520f1c19b03c5 0xed41e744958772 0xf9e1db83e6879f 0x6e21f4c3b707d1)))) (q (q (q (w 0x180c31b41b98332 0xf361da83cc8c37 0x161231ac6030c69 0xbc454c45858c0a) (w 0x2a6634a8ab88c6f 0x2e2255cc68f16b9 0x4345be4b5d8d2a 0x2e961ad8ba49713)) (q (w 0x116a54ec29b1539 0x8cc5dc445b845e 0x18c630186308467 0x2325d1c68f1745) (w 0x6640dd408d801e 0x1c4638880008377 0x2384c7090001 0x1c8402640018e1e))) (q (q (w 0x1c3e3b08228809b 0x8a2390c7630451 0x1db413442298ece 0x1d863d8841284d3) (w 0x104a3b1c7b30825 0x1ee420947678f6e 0x104e3dd84128edb 0x13e224ac7c50929)) (q (w 0x1fd42c244f98fbe 0x16163f985848f63 0x199a3d9c8250ccd 0x209c33347b79052) (w 0x1d2642087488ccf 0x1cba3d9c8370f65 0x2084134472f9042 0x1cf63f7873c84d3))))) (q (q (q (q (w 0x1323a5c7ef0e95 0x1fbc27c404d8fde 0x1d1e3cf874689f3 0x1d82387c82f0e1d) (w 0x20c43844761905e 0x1c8641887208e13 0x16123b1c8310ec5 0x20ac39245859062)) (q (w 0x1e7e41587a28e4b 0x20423d1c82b0f55 0x206c00047ab9056 0x8a640d82288003) (w 0x1cb23b3c81b0ecd 0x1f943d2472d8fca 0x1eb63f287ac8f4b 0x1db2388c7e50e21))) (q (q (w 0x1e443a1476d8fca 0x1c9e3c887268e87 0x52395c7910e55 0xf0400a441d883a) (w 0xef61de80148783 0x523c8c9350029 0xefc00a43b38766 0xf0e1e18014877f)) (q (w 0x5220bc4170029 0x248c00a44238846 0x1eee48580148f73 0x523e2c93d0029) (w 0x249c00a47df9282 0x1fbe49880148fcb 0x523f9c8750029 0x215400a47f59256)))) (q (q (q (w 0x5644a80149023 0x109a009c013084d 0x24213481b916e 0x3e00784268013) (w 0x1622213c8c91035 0x6940574589834e 0x1e464638790815f 0xf0a1d9c8b50765)) (q (w 0x67c3d843c3834e 0x16160cf85848f63 0x1eea3dcc8bb0f71 0x23443e247bb9162) (w 0x1f7e46a87de8f8b 0x1fba3f2c8bf0fc9 0x21ac3f947ef918a 0x1fd646187f48fe7))) (q (q (w 0x52408c84f1021 0x1a4c5d240159116 0x236001808c9037 0x73a410c1b11735) (w 0x4c49c48258056 0x209e4c58009001e 0x20a61b5810d05d1 0x2124415c78b05d1)) (q (w 0x187c23e864e905f 0x70c15d82dc9063 0x90421a8a4c906f 0x21062cd859d0c02) (w 0x2b1437e8277070d 0x15643b6484f8d72 0x179c2d748558aba 0x2d144e745af8c72)))))) (q (q (q (q (q (w 0x268a43ac36b055e 0x3ec17448959392 0x22de1c283ae916b 0xba2464c2570149) (w 0xbc16c490b855a 0x8ce11982b91247 0xeac40d826d046e 0xf3240dc2e10762)) (q (w 0x122c56449278f42 0x2d9c256492b891a 0x293249ac1251263 0x122c0d68263061a) (w 0x834105839b0732 0x28543ae87970952 0x49439b873b0e72 0x285454982c8927b))) (q (q (w 0x934531494194d2 0x1fe2126c6df0dba 0x7743bf47f9966a 0x1ae437e41d783ae) (w 0xd44349881a94c7 0x242e07d890a9037 0xb6c0178253039d 0x1b7c36e867f05b2)) (q (w 0xae411982da966b 0xa7414982368467 0xa7607b870a8527 0x492548c5471521) (w 0x76c5ea4b9b8186 0x2ee62a48574974b 0x1dfa5efc03101e5 0x15bc2544be1856a)))) (q (q (q (w 0x2ec07f871297c7 0x2f9609281230196 0x2f9e07b80bb023d 0x2f94031805f0e25) (w 0x28242ba4be597ce 0x142c2a38a9117d3 0x2fb615b82e897d7 0x151c2ba4bef81ee)) (q (w 0x1a8c5314bf18a16 0x2ee62858bb897e7 0x28544ea89a90951 0x26a62ba87e90fce) (w 0x119c5fac567104d 0x2fde3518b8317e6 0x12a45fcc66505d1 0x1cdc39a8a15136a))) (q (q (w 0x1b725fdc0fb023e 0x8a43c74bfd8d7a 0x4399433f867e 0x2ffe0ed85c08e67) (w 0x30061bf85550de5 0x209a601c4430db9 0x28a436e84430a56 0x4c3dd4c058d72)) (q (w 0xb9a603c009001e 0x7641754c098cbe 0x2400787de9817 0xde43774c0d9322) (w 0x2de602f8b78981f 0x48a14ec0ff0539 0x27544e34c1183ee 0x271e3f887e70f16))))) (q (q (q (q (w 0x2632609c5170af5 0x305630086070d9a 0xeb219dc78d0675 0x181c365478d86c2) (w 0x306635886ce982f 0x306e12e82610dd9 0x30761dc83b50949 0xc7260fc62f0ca9)) (q (w 0x308630087611026 0x97412d8c091835 0x308e387876e9813 0x1d843de428d851a) (w 0xddc1734c2588e6 0xc76120831c984f 0x1e9a613c2b5184d 0xed401183cd0e26))) (q (q (w 0x305e3008c169853 0x1c52615c23d0da5 0x3062616c613078e 0x2d0c3654c19864e) (w 0x36a5a1c6130856 0x5bc2ba40db8e66 0x30be02485c08e67 0x986130825b17a9)) (q (w 0x30c603180cb0249 0x12a425683c71255 0xd3c4524c33983a 0x11c6174c3586a2) (w 0x1dce3858772985f 0x195a61bc42b0799 0x103c2394c398c72 0x2dc2934c3b8822)))) (q (q (q (w 0x1d9c38587e30176 0x19fc36e4c3d8f6a 0x180c3754c3f85be 0x1ad43774c418c0e) (w 0x10e42cc4c4386ce 0x30fe3498c3e988b 0x18e42f283f10b91 0xe54188815c988f)) (q (w 0x2de4385876506ca 0x3126241840a8623 0x1baa625c6110db1 0x31362a88579089e) (w 0x15e2627c3670729 0xcc1de4c5188a2 0xc9c1b2839498a7 0x315631281ce86cb))) (q (q (w 0x82262bc0b505bd 0x2ac2544c598042 0x90461540ab8176 0x6cc031820c9857) (w 0x31761b7839898b7 0xe6262fc1f305d5 0x1cf408f4c6186d6 0x31963ae820a98c7)) (q (w 0x1742633cb6d0419 0x47a634c6a30c72 0x1409c4c6b81f6 0x4e638081cf02a6) (w 0x47a380c1a118a5 0x2464603415982b2 0x2ec38587c0980f 0x17c0328c3308e6))))))) (q (q (q (q (q (q (w 0x10bc38a4c53983a 0x165c36547158856 0x24ac3da84a509ea 0x82c05580470e16) (w 0x305c6298123041a 0x11e2268c1d1862 0x2192106c5510ddd 0x1cac3e144f58552)) (q (w 0x1ee218807b08e6 0xbaa218c6b50dd9 0x18fc562472b81f6 0xd6c3128a2898db) (w 0x8cc11b435b8d26 0x31c600983be98df 0x31ce215842f1349 0x2ee45bc8be71591))) (q (q (w 0x205430c4ac99862 0x207c31a4c758eda 0x2de45f3877e98ef 0x1e7439f83651862) (w 0x293263cc28304fa 0x2ee460c8c73089a 0x1fc441e857b0aea 0xa0c13e8c790fa2)) (q (w 0x184432c4c798a2e 0xcc43bf4c7b8d96 0x2de45f3836f18fb 0xe641cd83651862) (w 0x15d43f8879d0e7e 0xc9c6274c7f8a2e 0x9f41418768989f 0x258453e88989903)))) (q (q (q (w 0x1f9253ec5170a32 0x25740098009001e 0x1e4c4ea86ee9907 0x132463c894e990b) (w 0x321e49b89891196 0x293460c89ff06c9 0xe64198836f06cb 0x2b2439c87970736)) (q (w 0x20e460c87209593 0x314c2398a210f7e 0x17223dfc06300ca 0xfc431c84c70d02) (w 0x27fc62748398bca 0x13244a749ff9832 0x257a629c5171443 0x1c42644c91b190e))) (q (q (w 0x13243b4894f17ce 0x316c60c83690662 0x26fc1cc839b16f2 0x1fa43ce873f0ebe) (w 0x24dc4c488cb0fe2 0xd940ea872a98b7 0x1b4c32f86af0c2a 0x26ac4df8b430d9e)) (q (w 0xe6c3c98795136a 0x1e546304365889a 0x15ec2268ac9185a 0x6a46338b789593) (w 0x2ec06582d70e16 0x1d943df893d016a 0x1ce43ad80468f7f 0x1e543cb8a15137e))))) (q (q (q (q (w 0x103c3df83690732 0xcc4264894f1592 0x11341b28321064e 0x26244658c5b0af6) (w 0x32244af8c53126e 0x7bc185891b12f2 0x321c62d4047822e 0x25e40238c530aea)) (q (w 0x28aa023c91b12be 0x19ec381436597d2 0x31a441c85c900ae 0x15e1f886a50c72) (w 0xa2432c848310c1 0x1e2c176440f84f6 0x15d43f8836b01f6 0x31a402b81d30a86))) (q (q (w 0xf1c38c470387e2 0x13245268611129e 0x7e413e8283081e 0x1ab449b89891196) (w 0x151c2a889ff06da 0x17544c18703132a 0x2be2207c1ef0ba6 0x1bb4365857b0c5e)) (q (w 0x1e6c4ea89bf0fda 0x1c6635687930f2a 0x1c641cc840f06c9 0x1c0c4ca86ad06da) (w 0x174c2ea898318a6 0x25e44af81ef008e 0x1e741ca40479236 0xc94642839486cb)))) (q (q (q (w 0x1f841b386b50a4e 0x2932192c761149a 0x2b34637440f9886 0x195421d86d88e07) (w 0x15a413688270c46 0x190456286fb0ace 0x1a8c35c835b0e06 0x27844c9898b119a)) (q (w 0x1ce43cb83948e33 0x212439f8be48eb7 0x9f42078413064a 0x1e2c48543258506) (w 0x253c451884914fe 0xc94285850f1522 0x264c49b89891196 0x7bc38c899506da))) (q (q (w 0x103e1858718864b 0x116419f86b50de1 0xdcc5f38311072a 0x1fc43a6873f0f3a) (w 0xa0c13e87e713aa 0x24dc4c488cb0582 0xe6451686f288b3 0x116439f8c308a1f)) (q (w 0x2f9c18844598fe2 0x1e7439f874d1862 0x11441b986f31092 0xa0c22c8579089e) (w 0x24dc4c488cb04fa 0x253c28c8515064a 0x113c20943118992 0x1ce43f68be50af2)))))) (q (q (q (q (q (w 0xe6428787970f36 0x262446585150622 0x13244a78beb126e 0x1ad419f431186da) (w 0xe54515827d0506 0x31c3ce89d50732 0x15d44d487f10fce 0x1554264894f0622)) (q (w 0x232c160836d0616 0x11c20789951312 0x246c08b81ef12be 0x2e9440386f2808f) (w 0xc963a5815e8623 0x26d44ea8b5705d1 0x103e4d38bdc867f 0xa7c14a89a717ad))) (q (q (w 0x16745a7820888b3 0x18d2378c58303b6 0x22c37a872d103a 0x10c0ed81d50cbe) (w 0x27540af870705d2 0x48c39a8749136a 0x15a021c37f01f6 0xdec14640578bca)) (q (w 0x184460f408b86ea 0x20b42cd8719974a 0xbb43c187871356 0x76c2c181fd0116) (w 0x1afc21488268117 0x1bfc37e8a4d0c7e 0x232c1b0837506f6 0x2920fec9371312)))) (q (q (q (w 0x19fc12b82d90746 0x1be437f86550cd6 0x8145d281a90c5e 0x1cb63c3875d105a) (w 0x154c04581fd05da 0x218424180fb0a92 0x2624465805b00ca 0xa7c1a682390716)) (q (w 0x23344c58543081e 0x7f45b247bf83b6 0x1efc07d85490aa6 0x262c351840f0472) (w 0x15c4c181db119a 0x257c0f78543132a 0x265402b89830baa 0x7f62a1895f03de))) (q (q (w 0x10ac36587fb0b31 0x15540fe45538c26 0x17020fec04712f2 0x160c2ea8ba508aa) (w 0xdec3bf47bf83b6 0x1cac17682b5056e 0x22c39687fb81f6 0x17c03288610906)) (q (w 0x2624465805b00c6 0xd3411c838b126e 0x103c0ed85d5053e 0x22e07d88cd1316) (w 0x6a437e866b05bd 0x8241568361016a 0x1d7c39582ed0236 0x1cb607d878b0e7e))))) (q (q (q (q (w 0x18bc37f836116c9 0x22c396880d174a 0x1a8c207834d01f6 0x76c2ea88cd1316) (w 0x15e0f780571306 0x22e2f286390879 0x6b410282410b35 0x1e2c3af89ab0ff6)) (q (w 0x199a396c80d100a 0x1abc286813309f2 0x1d8c4c982b70926 0x19543d486230e12) (w 0x17043df862f07ce 0x2624465872d174a 0x76c2c18429126e 0x22c4c181338baa))) (q (q (w 0x17c03288610552 0x22a27cc47b00c6 0x132045c63908b2 0x6cc099808907c6) (w 0x1d7c105820904f6 0x3ec3df880d1016 0x6b43e5404d83b6 0x82415a837b0c36)) (q (w 0x1d7439582ed174a 0x1cd439d89b5151e 0x175402681db01f6 0x13e404589830246) (w 0x15a441380fb08f6 0x265435180570ace 0x262c4c488cb119a 0x7f4023895f12f2)))) (q (q (q (w 0x2a3c38c86ca809b 0x15d43f487e7137e 0x1da202bc6ad18a6 0x1c4430a837706fa) (w 0x1baa044c6cb0dde 0x275432b81338c5e 0x15d44c187e70bca 0x15e3568c5300ae)) (q (w 0xae4018803305bd 0x1894311823707ba 0x195c32c840b0c7a 0x28a1f1c5e507e2) (w 0x63411b8827011e 0x189431186bd0d76 0x146436f86dd1146 0xaa44c588cd0a12))) (q (q (w 0x17043d783e6811f 0x1cfc5478be50f7e 0x76c2c187f10fce 0x1c5440285c089f3) (w 0x1ebc2c18c2507ce 0x1efa1f3c7c31876 0x24dc4c488cb0e5a 0x30ca38ac1db0b06)) (q (w 0x2f9405d8737142a 0x15cc38a83e70e26 0x260c0ed808f09f2 0x264c4f0835107c6) (w 0x2334264894f00ae 0x24dc4c589891196 0x1344af81fd12f2 0xaa402f806300b6))))))))) (q (q (q (q (q (q (q (q (w 0x1944308483008e 0xc08884c680af 0x209c1ee849b000a 0x195c32c863b0882) (w 0x1a941f884c90816 0x15c2e985d51306 0x19443082a90906 0x11c4bc811700b6)) (q (w 0x314c2ba408f92be 0x48c4db87068223 0x2f9c618808887cf 0x1cfc4df89d516f2) (w 0x4443f887e90fce 0x262446586ad18a6 0x9cc11b4089926e 0x19ec35e85cf0b92))) (q (q (w 0x44636f86dd0c4a 0x14f42e4863b104d 0x131c45186810936 0x48c09280f5018e) (w 0xd845fd44c78d4a 0xae4451831f018e 0x209c11b852f09fe 0x188c36a863b0c7a)) (q (w 0x233432c86570c4a 0x13e628483511316 0x1af42e8864d0db5 0xa54105823703a6) (w 0x15ca38ac27b053e 0x1fac27c871988da 0x1cec39c875d0e2a 0xfc40888509098e)))) (q (q (q (w 0x262c46686a50bca 0x3ec1f3471586a2 0x1cb64c181db07cf 0x2244c989e10e2a) (w 0x1c564af84c9129e 0x17442358053107d 0x13fc311864d104e 0x1af415c831f0db6)) (q (w 0xa5438182370742 0x15cc23684f9053e 0x142426387390fd6 0x264c4f083510222) (w 0xfc4264894f0112 0x174c2ea89830d4a 0x23340f7808f0e2a 0x11c4af89791316))) (q (q (w 0xea2029c04d03fa 0x257a047c32106c2 0xd441f1446b8992 0x253c044899313c2) (w 0x15c2ea89830992 0x19443082a90906 0x25e44c588cd00b6 0x257c02381fd009a)) (q (w 0x11d423d882680af 0x17440e983e687c7 0x8dc35e86db0c9a 0xf8c27c829f052a) (w 0x27841a8811109f6 0x13244a780891326 0x233435285e507e2 0x25e402b872d1316))))) (q (q (q (q (w 0x257c02381fd00a6 0x1e144de4047809a 0x11a029c707009b 0x31e463f404782de) (w 0x22635e86da80af 0x1e2c1cc81f70e0d 0x2fa44cf41fd8f3a 0x131e226857487cf)) (q (w 0x1b6a27cc63d0ba1 0x13fe11b8acd0c4a 0x2de45f38c310e15 0x1c5635686268e07) (w 0x172a380c00f0e01 0x178c31c86f90cf6 0x1be433d85c88e5b 0x178c39686390632))) (q (q (w 0x1f2e3c5880c8e5b 0x1ed218dc31b0729 0x57a3fdc5510a8e 0x1ce43a487eb18a2) (w 0x1fae07d81230e6a 0x201e28c80c71351 0x10c39c828916b5 0x10e07d87eb0246)) (q (w 0x2e72386c70d0ead 0x4c60647eb86d6 0x18bc379480b9322 0xe6450d8574901b) (w 0x242e1ae8a6a9073 0x46e3c4873d0235 0x24f61058b6d0245 0x15ea4ffc5170ae9)))) (q (q (q (w 0xa5411b4a1b88de 0x68416c4a2b853e 0xd6c4d34a7f834a 0x2d0e33f82dc95f3) (w 0x3ca40fc81f0c35 0x26742bc4b4f829a 0x3bc00a4b57824a 0xaa41d8401581da)) (q (w 0xfac1f98c7096db 0x1e4c4da82e887e7 0x15d40fe87f0973b 0x10e1bf85550086) (w 0x7f61b58555067d 0xcfa00ac0e10029 0x9cc41f433f86da 0x2d6a5ebc5cf0b92))) (q (q (w 0x18342c44b5b8e72 0x2fa60ed80528b13 0xdb419f87930731 0x307e19086d2981b) (w 0x15d450bca170951 0x248e49182da9877 0x1f22621c1db0409 0x300c5144c51818e)) (q (w 0x316e3178bd49807 0x1baa633c4d3008d 0x31a62ba8a099412 0x1b2a637c6ad0dd5) (w 0x18fc5804c718ade 0x188c29b89d098ff 0x25642ea8ac893a3 0x15243cd872d0fda)))))) (q (q (q (q (q (w 0x15c63c83990a86 0x256c49288bd06d6 0x250c28b869b030e 0x319c4ab890f09ba) (w 0x15e6338961008e 0x7f460687351821 0x61c07d855500a6 0x15c4b18c67121e)) (q (w 0x2d6a02bcc6712c2 0x104c32b8be504f6 0x8dc22484750c86 0x1af435d86251906) (w 0x242c1ae8a610dbe 0x142c4b1889906da 0x250c53e85190a2a 0x22fc4ae850909ba))) (q (q (w 0x61c4ad8925117a 0x280427e86848a93 0x2b3464185890572 0x190431f863909fe) (w 0x120c32c86570c46 0x1a3413d828910b2 0x1ae434d88bf12ba 0xd842a1883894fb)) (q (w 0x320a41ccb83158a 0x2804601868509fa 0x13fc56685890572 0x20e4320863f0c72) (w 0x1a3434d86b914fa 0x258a41cc8bf12ba 0x15c2a488390086 0x319c4878187008e)))) (q (q (q (w 0x2562021c0470bf2 0x1aa434e8a3f17d2 0x10c17a8c670d1a 0x15e02385f9008e) (w 0x1b6c4918c5505b1 0x1aa22a4c6730cf2 0xd442a488398bf2 0x1a340f7805712c2)) (q (w 0x11c02182f518ce 0x11e1408c5c8087 0xe5408f832118ad 0x29f6130839880af) (w 0xba2564c6130b31 0x20525f2c0fb06d6 0x2fa630c83cf0f4a 0x1ffe3ff8a810949))) (q (q (w 0x184c2a985990cba 0xf1c4d245538856 0x300e4df8a150c26 0x57a263c4c70af5) (w 0xa2a608c0fb06d6 0x77c1734c239846 0x7841754c5586d2 0x1da43b28711053a)) (q (w 0x74c13d821e98af 0x9c0504c5d80b6 0x184c53340278146 0x311e3518c4694cf) (w 0x12b25bec0fb16f9 0x16fa633c3cb0196 0x170c2e54c798c5e 0x1a6c37285c90b87))))) (q (q (q (q (w 0x321e19786cc990b 0x15da593c181164d 0x38c16d457788de 0x322e3d988429913) (w 0x2a9a646c46307f1 0xb82553c9a7069a 0x187436c42e18d26 0x1162648c68f191f)) (q (w 0x1b4222cc6a10c72 0x187c32c4c938c26 0x325e32e84be992b 0x32662ba8a07097d) (w 0x4541d4864d1451 0x1b7a64dcb830c82 0x153c64c4c9d8c4a 0x2bfc4d383aa993f))) (q (q (w 0x328e32e8c989943 0x2f2c2d54ca58c4e 0x32a6236840a994f 0x32ae38287a1079d) (w 0x12da4e0c9c10da5 0x1a6416d4cad892e 0x18840e385a6995f 0x32ce0868bb29963)) (q (w 0x172a65ac0d31765 0x15e218cc5c90632 0x169a65bc1750a9e 0x161c51d4cb98b0e) (w 0x2be464d4cbb8bba 0x32f63448ba09937 0x14ec4fd4cbf8d36 0x15d2661c3571983)))) (q (q (q (w 0x161c18c4ae595ca 0x16f2662c69d0bba 0x2e822dec4c31422 0x278e344861d13c6) (w 0x298a508ca110b81 0xa541d44ba18d36 0x33262408658998f 0x12aa665c13f02b5)) (q (w 0x150c4d14ccd94f2 0x15142478c98999f 0x30ac1cd4cd18a1a 0x77c5f04c2b8662) (w 0x2f8617682e917de 0x13ce27784f30951 0x24b2669c1030981 0xbc451c4cd58b3e))) (q (q (w 0x1a242c386849473 0x336615782c899af 0xb24631cc630ef9 0x24c6498811e99b7) (w 0x307266ec17b0af5 0xabc4144c1d8a2e 0x3386062811e99bf 0x12b2671c187023d)) (q (w 0x2722672c0c70a32 0x334a673c54d06da 0x2c9a674c3b9076e 0x29bc1644b278a9a) (w 0x33b632086fe99d7 0x33be2a781691931 0x2cec16f4cf1821a 0x1216242857e9677))))))) (q (q (q (q (q (q (w 0x1914679c3ed0b91 0x1a845e44cf58d42 0x18fc2b286fe9793 0x7ae34781ea99ef) (w 0x73241bc697106d 0xd5c36f4cf984a6 0x33f61528aa099f7 0x2ffe1dd83b717fd)) (q (w 0xb5a67fc3570db9 0x12da680c1c305e2 0xd5436d45a38b46 0x18ac34786b91a07) (w 0x341e35c8a949a0b 0x2802684c82b0fb9 0x2c244004d0b8a12 0x248e17a89229613))) (q (q (w 0x2dba686c71d1001 0x271c2ba4d0f819a 0x34460c3836b01f6 0x2dba689c2fb05b5) (w 0x1dd41644d15818e 0xbd416d4d179046 0x346e15788b49a33 0x273a68ec7b30f05)) (q (w 0x28546724d1f8f16 0x2c0c4494d218f2a 0x1c744d888f306ba 0xc841db8ce90fba) (w 0x2e765ce83949607 0x1712689c68d1a25 0xd841d745c5865e 0x349615787b29a47)))) (q (q (q (w 0x346a693c4e3126d 0x6442bf4d1b86fe 0x34ae0b681229a53 0x56c696c74b0f11) (w 0x2f9607d8be506d6 0x1cb2697c2a70435 0x27f460e472d8d3a 0x1a1c490893b1432)) (q (w 0x12aa50cc3b70d16 0x34c61da83b9019a 0x19b4699c6391909 0x34de16885a69a6b) (w 0x1aac3d94d398db6 0x34f63468d189a77 0x195a69fc1db1405 0x15345674d41854e))) (q (q (w 0x351632683ac9a87 0x351e0ad8d2d05d1 0xe52680c34f1a01 0x352e1b58d4982da) (w 0xa4410c8271075d 0x22630e80889a9b 0x16aa6a7c26d0ca9 0x33ac2554d518b0e)) (q (w 0x330e3488cc29aa7 0x117622e845f0dfd 0x17426aac37f05d1 0xba21f8c6a507e2) (w 0xdfc37a4d5786da 0x24840c38d0e9ab3 0x23cc26e88731212 0x1aa4543830305fe))))) (q (q (q (q (w 0x343e6938929076e 0x21cc60e89fd19d1 0x24a427484dd1242 0x27f626989251a4e) (w 0x1a9e33c86a705b5 0x24fc60ec6b903d5 0x76c2ea8a03125a 0x349c49483b717fe)) (q (w 0x7ac3088cd4925b 0xeec1da86b91452 0x1a0c16f4a038d0e 0x18e45018c850352) (w 0x24b44978ce7127e 0x23cc3538d0f11b6 0x2d406689ab105a 0x2dbc58187d50fb2))) (q (q (w 0x2484081818719d2 0x1a1c27484dd10e6 0x24a41db89fd1276 0x134c49285f91a4e) (w 0x248469888f291b7 0x1a1c35484dd05ea 0x285446d89090bf2 0x134c4928ce90faa)) (q (w 0x24b44fe893a925b 0x2d4253492f8d36 0x296c1a78d190a12 0x34c467288f31126) (w 0x137433986791242 0x28644fe893b125a 0x2854497893f0a9a 0x24a41da8ce90faa)))) (q (q (q (w 0x242426989251a4e 0x13a443944a791b6 0x2d9c09044a7894e 0x1a3417a86a890e7) (w 0x236e1ae8a449127 0x24b635c835d03d5 0x1942497c4750cad 0x24da4fec65908be)) (q (w 0x22cc61144a7894e 0x74c10c48b39266 0x280e32186509267 0x15d250cc1810729) (w 0xfd42e44b038a9e 0x308e0ba839497ff 0x1a042d58cf90b49 0x1ae46474cd58cde))) (q (q (w 0x14246254c8f8d1e 0x1a1c3544c4b8b32 0x33e669a86a899d3 0x343e073869905b9) (w 0x31b268cc5e319d1 0x9440e64c6d8aca 0x12ce25985aa9a4f 0x2772698c32f0729)) (q (w 0x3343a74d358206 0x105423b8c7e9ab7 0x35764e582ea98ff 0x3c00480130f71) (w 0xae416c4d5f929a 0xa3c5194d618386 0x18f414886509467 0xf726b1c6df15c2)))))) (q (q (q (q (q (w 0x1722018c031096a 0x13bc20944b58d42 0x1a842e84d658872 0x1ab44e14d678c72) (w 0xcc0e64d698a2e 0x169c51d824f1ad7 0x187452286d90cf6 0x35be1ae88909adb)) (q (w 0x35c628b86ad18d1 0x35ce06080d50e25 0x1fca5a4c5171691 0x220c004800f0026) (w 0x40c4e582e89aeb 0x8da6bbc9b3136a 0x1b7436c8255062a 0x33860b18ce09af3))) (q (q (w 0x85e0178029042d 0x1b4a6bdc3370d9d 0x29a419b82c7048a 0x112c1f44245937e) (w 0xdb42a68a9a9afb 0x36062a789a29aff 0xbac6c1c78915d6 0x230445c88bd0206)) (q (w 0x21a427184dd09a6 0x36160ce819b05f6 0x1e246c3caeb1345 0x273c6c5c10d1b13) (w 0x15346c386669b1b 0x67e0cf819d0912 0x5d424485171931 0xf7c2614d878a9e)))) (q (q (q (w 0x36462f188929b1f 0x47a3adc75b023d 0x288c25f4d9382de 0x36562c38c469447) (w 0x28a26cbc0650249 0x138c4654d998c46 0x367608182ea9b37 0x12fa6cfc5fb0d51)) (q (w 0x10044d14da18802 0x137443488b90206 0x234c45e854d09d2 0x66c354869b0d3e) (w 0x137445c4401833a 0x23046c284009b47 0x22f2200c6931b36 0x71c55c4d8589a6))) (q (q (w 0x10062fc84009b37 0x2e0a6d2c10d05d5 0x36a631c8da78d42 0x1bb2200c4011195) (w 0x2d45964dab8f0a 0x36be3ea8cd29b5b 0x36760ce819b1b39 0x36c6356854d0dd5)) (q (w 0x15ec1e2805b1951 0x1fb41ef84a50246 0x1e245b88a150e7a 0x40c6ce81870f06) (w 0x145c244819d0336 0x13a443484dd1172 0x134c45e8401119e 0x66e2fc84e31182))))) (q (q (q (q (w 0x21a43568103033d 0x1a6c27488b911a6 0x22bc17a86a909ba 0x1a3420088cf0336) (w 0x138c46084d3117a 0x145c4e9419b8bf2 0x66e0cd88ca833b 0x2cda0cfc1e709f1)) (q (w 0xd046b044018c72 0x2c3a27cc2f10d2e 0x22be6508aff174e 0x22e634a83d3096d) (w 0x1fb445ec16f1605 0x233e31f892e9183 0x66451e8a131b39 0x2dda0ccc19b1156))) (q (q (w 0xc84546419b8a12 0x4a603b81289157 0x66443484e91195 0x21a629a86dc8333) (w 0x36920ccc1991b45 0x452469c775136a 0x664465492f8c82 0x149e21685268333)) (q (w 0x2b724e9c16f0af1 0x2a36626844b0cba 0x34ca57fc5e319f1 0x6646c24b038bc6) (w 0x1fe628b87f88333 0x194432c845f0c91 0x2dde1ab81ea88bf 0x232a5d3c35714d5)))) (q (q (q (w 0xeec3d841998332 0xeee1dd85848f63 0x28a2018c43f0061 0x1a6c44945858d0e) (w 0x2bfe3508afe9197 0x22218cc69d0631 0x1a3449140898d1e 0x328634e8cd69247)) (q (w 0x359252dc68d14b5 0x1a5c6b04ca98c02 0x1a9e33486a699af 0x300a0cfc5e7033d) (w 0x5b46084c038a3e 0x11e0b880469823 0x30120b8c42118fd 0x1a840454c058d22))) (q (q (w 0x152633485488117 0x2f9259ac6931669 0x1a246b64be582da 0x13fe34984fe98ff) (w 0x1bc2188c5d50621 0x147c2a946f18baa 0x201e0bd88068aa7 0x174267cc5e71ac5)) (q (w 0x2e922e6c5cd0cea 0x106c04545d18baa 0x2e9628f8c2c8117 0x31ca616c5ed18fd) (w 0x1a4c64d4c738a3e 0x23ac03a886098ff 0x23ac03789389937 0xc0058b4e9a67)))))))) (q (q (q (q (q (q (q (w 0x142c28a8412969f 0x2b8e2c18ae29ac3 0x168a6b1c53511b5 0x1b7436f8c3f0cfa) (w 0x168e076835d0a76 0x190c380c0130e01 0x85410984030cae 0x8dc0198441039e)) (q (w 0x68412984b705b6 0x19f433f86bd0d76 0x298461f86df0c1e 0x1a4429d80ed06ba) (w 0x29c617877e842b 0xb2c163825d061a 0x1c7456f82eb040a 0x76c157878b0ebe))) (q (q (w 0x8f4163467d8332 0x1d7c38e867d040a 0x81211ec1db055e 0x175413082650e1a) (w 0x1c42130c5d103b6 0xbac0118c2f014e 0x26ac4da82cb0b3a 0xabc3ac875714d2)) (q (w 0x17540d88583094e 0xb2a33ec19903b6 0xabc38e823d0036 0x12343db423d894e) (w 0xc7438883cd0d5e 0x166c420801f086a 0xfc11e88010b3a 0x204c33e8209040a)))) (q (q (q (w 0x129c3b4870f0f4a 0x76c2ea85c10f7e 0x6c415782610b06 0x9860cc85d10c06) (w 0x124e35b84930f6d 0x1ac41e6892b0f6d 0x10d43da8c210f3e 0x122c493467d8332)) (q (w 0x1adc24987b70e0a 0x10d412082610cfa 0x8f4400859d0b36 0x174430187bf094e) (w 0x1704104803f040a 0x6642c181db0baa 0x122e3d88822847b 0x822249c1b70595))) (q (q (w 0x32aa0eec1dd00be 0x40c5d9467d8332 0x214a35bc8710d63 0x190c0c28657052e) (w 0x189423a8237023e 0x1aec35e86df180e 0x2244530890b06ba 0x22c435b85090a32)) (q (w 0x268c3ee873f1232 0x40c27189110a9e 0x243c2fc84e910e2 0xc62386c9ed09a6) (w 0x2454603877f8c76 0xbac53081db0a5e 0x242c156867f0d06 0x102c56a88248f3f))))) (q (q (q (q (w 0x1ec623a83ed0c76 0x209635d852f14c1 0x76c3ee8065040d 0x268c42981a90baa) (w 0x9ec14b8c3f122a 0x2d418c854f0206 0x1c34488890f0cae 0x244c27184d308ea)) (q (w 0xbe446c8643148a 0x81e2fc82fb10e2 0x2cd4420c5fb19d1 0x189411b890d040e) (w 0x19cc33d86bd042a 0x22c45308a450dbe 0x1ada103c35d1232 0x2d407186b78a9e))) (q (q (w 0x1aa434f86a7121e 0x1a7e1ae86870bf2 0x142434f82fb0d6d 0x14d4488853b121a) (w 0x20944858c07040e 0x7ac33d85a68d6f 0x1adc021861d124f 0xd7434380b505a6)) (q (w 0xbec43882f911b2 0x244429d890d0d3e 0x301c10385090a6a 0x243a169c8251216) (w 0x100c32746b789a6 0x8dc51d86431843 0x2240f581c70cf6 0x2452617c35d0c3a)))) (q (q (q (w 0x193c3d8862f0ba2 0x11d448988d90daa 0x1ec42c486849957 0x73c002849f0d4e) (w 0xf1465586db0c4a 0x1e7c16f8c2f094a 0x1f643c58a15105a 0x40c4d187dd0faa)) (q (w 0x1adc25c854f0912 0x1a1c48c88b105a6 0x21c417c88d906ba 0x2434284869f05f6) (w 0x81c29a89110a76 0x17e4412890b180e 0x26d44d98d5c840f 0x1a7e25089ea85a7))) (q (q (w 0x81c44880c70e19 0x13a4438869f121a 0xb2c686859c840f 0x1c36240857e8d3f) (w 0x47c3cfc9c51345 0x1b3c57d8ba88f63 0x1dca458c65f0cca 0x1dce0cc828b1166)) (q (w 0xc3e186830f05cd 0x12fa459c2f71911 0x144425249c581f2 0x664389867d0826) (w 0x41c15b82ea93d7 0x147c3e784a495f7 0x31f23e7c9bf142a 0x12a425286cf0046)))))) (q (q (q (q (q (w 0x301e0cc89bf142a 0x664382873101ad 0xd4222808081af 0x153c4b14035895e) (w 0x281c26140818aaa 0x5a40b9884c888b 0x24009881082e7 0x35a42fc85f001e)) (q (w 0x40c503c107021e 0x11f4299857e985f 0xdfc08682ec98fb 0x3f42ac84be9913) (w 0x33a63d783e89957 0x6642ab855b1499 0x19b434084b69a1b 0x359607e8d2a9abb))) (q (q (w 0x35b62bc842d0ae9 0x2eaa096c1990259 0x6643184bab8332 0x75e0cc81d68c63) (w 0x2382c1990e09 0x66438440018332 0x24ae0cc892a8e13 0x1c2a389c1990e25)) (q (w 0x664388470b8332 0x1da60cc87688e23 0x1d923b5c1990ed5 0x66438747658332) (w 0x1c860cc87208e1f 0x30ca114c1990451 0x6645264c338332 0x32060cc8c80949b)))) (q (q (q (w 0x1c0a146c1990519 0x66461e47038332 0x36e0cc80da987b 0xa72614c1991851) (w 0x66462b429d8332 0x2f860cc8be098af 0x15aa0ccc1991ae5 0xdcc6a44d7389f6)) (q (w 0x2214266895e9a93 0x132c2708878899b 0x135c43b44cd899a 0x5d458b4d859286) (w 0x36761b9855516c6 0x78a6d1cd6d0825 0x1f8a6d9c7110eaa 0x1c4a6dac5270ece))) (q (q (w 0x2f40ad815d0082 0x57205ec0cf027a 0x66409a815b0082 0x1f8405e85270182) (w 0x113c20987610e86 0x180c2ba85791ada 0x1e6c3f687930e92 0x2f62f78a988083)) (q (w 0x293209ec7110ed1 0x35b40aecc25050e 0x13346c242878af2 0xe5425380408a4f) (w 0x2a4437786b51b3a 0xdcc3798175133e 0x33458b40418aaa 0x255c0d888de8e87))))) (q (q (q (q (w 0x1041b288488e93 0x194a020c17506e6 0x1c8a1b2c2530492 0x361603487e18e0a) (w 0x261a6cec69b1589 0x1ec26dbc69b0d3a 0x36ee0638db98206 0x4c004800f0fe9)) (q (w 0x11ec3274dbd92d6 0xb0c06b4dbf8c46 0x164405380490f66 0x12f44d180230282) (w 0x12a425286cf0d96 0x211450a89bf14be 0x1ab46b88db11086 0xb0e2a68489094e))) (q (q (w 0x112c6e0c7130825 0x8c1e380a70092 0x129425e89a30ae2 0x285452f87ed0952) (w 0x12244218845108e 0x14bc6ba4dc38a9a 0xd8c6404dc58a7a 0x1fca6e3c3950736)) (q (w 0x372616c8bc30576 0xe2c43689e514ad 0x13ec2338d7493cb 0x2814221840f1706) (w 0x2be41a886931452 0x372e1ad888310d6 0x372e6e5869b1109 0x16fa6e6c18d0759)))) (q (q (q (w 0x1e2c54782eb0cc6 0xdf46d58ade9b9f 0x14fa6d5c1df0c66 0x374636d86df0d76) (w 0xabc6e9c1b10595 0x24bc5c14dd593ba 0x375e03887f2925f 0x376610f802b0431)) (q (w 0x376e12b825502a9 0x36e2590c1a31641 0x15143da4ddd82da 0x28bc4cc4ddf8a96) (w 0x378628b8abc9333 0x378e34c80ef096d 0xba26c8c69d1b21 0x23a26f2c2af0206))) (q (q (w 0x176c2e54de7854a 0x18343058bfe9bd3 0xa9441f4bff8bca 0x8c430585e50b96) (w 0xfa25ffcbff0c1a 0xe223d1c7b50f46 0x8d41188bff0d42 0x37ae08687da97ff)) (q (w 0xb2a509ca130595 0x2ade15781db156e 0x262a6f6c1db15bd 0x76c5af4def89d2) (w 0x248c0e782d896bf 0xb9c6f682ad1202 0x76c1058757136a 0x162c1b088e9045e))))))) (q (q (q (q (q (q (w 0x2ada117c8e900ca 0x24044a681b1019a 0x23a4117868d0d16 0x9ec15482a510be) (w 0x10946f78d750742 0x2ffc4c0841b0842 0x379a117c39f1316 0x2ffc4c0822f0baa)) (q (w 0xe7e2018a3a845f 0x25dc491c5ed0c9e 0x1824305898b045e 0x182c491422f8c1a) (w 0x48a491c60d0c12 0xf14256494d82d6 0x248e491898a956f 0x25da5ffc73f0241))) (q (q (w 0x1a6c37d49239246 0x182c117898b12ef 0x91c130422f8c1e 0xabc6f682c706ee) (w 0x1d5c54789b514d2 0x6c43ac89ab0b36 0x26443acc5d50b06 0x310c49188e9045e)) (q (w 0x248c2ea827b0362 0x2c242cd4c4391d2 0x35d40218dbc9613 0x320c2c584d709a2) (w 0x134620d8421084a 0x23a42688c431201 0x2f52268c98b1246 0x2a3c16982ed0dd2)))) (q (q (q (w 0x1941058757136a 0x82e0ed85d50206 0x217c10584e91105 0x108420d827b0552) (w 0x264449188e9084a 0x3222105c4d1045e 0x82c4c5422f8f16 0x106e39e8ce08417)) (q (w 0x6c40ed87590409 0x82e152820a8843 0x17a418c84e312d5 0x82c4c0860d0c16) (w 0x109635086fa8417 0xb4a105c20b1315 0x40c26144d18206 0x1ba63898ce88c1b))) (q (q (w 0x169a42fc76b18ed 0x199466948e98352 0x35ac2d2490185d6 0x41c25f49238b4e) (w 0x310e19082de9303 0x31de2528023185d 0x15340c381031819 0x153467384c2981b)) (q (w 0x2b0e3ce8ac299d3 0x262a6f3cbf919a5 0x91c2cd4def89c6 0xaec16c4df18486) (w 0x183c1c386fa9be7 0x82c11a82310c16 0x2572118c98b0d36 0x13a44418c0d09a6))))) (q (q (q (q (w 0x82c48c896b04f6 0x262c11889911bde 0x8c650e83928417 0x75a11ac5d50841) (w 0x1e021c3c2b10566 0x1f8403344218a2e 0xf940878bba80cf 0x1f860c383988c1f)) (q (w 0xb62173c1db05cd 0x2f52441c6690cf2 0x3792401caf11006 0x182c32849199546) (w 0x1bca105c20b0c12 0xdb467389cb105e 0x2b1a304c54d0206 0x339c67489cb0b76))) (q (q (w 0x40c1b686090a9a 0x182639e874e8b77 0x15c2105c5f90415 0x1224252460b8a9a) (w 0x20be4e5882e92bb 0x40c567896b9392 0x6c4163499186da 0x2a8e1b08b5e943b)) (q (w 0x1832105c20b1315 0x1d440dc498b8a9a 0x1d4638788128373 0x204e0d983cb0b39) (w 0x2eee3b281d90e15 0x303607c81010e25 0x2daa698c1871a61 0xf44804b6b8a3a)))) (q (q (q (w 0x1c4a480c103007e 0x1c843a94def8096 0xd9c3b44df583c6 0x12243e74df786e2) (w 0x4344e588289bf3 0x146c50d4dfb8a9e 0x37ee4d98dfa9437 0x7c456f4dfd8f16)) (q (w 0x7843074dff8726 0x98c13285be8c1f 0x380e34785a69c03 0x381602f81010241) (w 0x1302703c10f0e25 0x3826606871307ca 0x1292705c35d10d1 0x1a2622c3c7188a))) (q (q (w 0x1f8c2924e0d8306 0x120427545258ece 0x180c6e047678816 0x1f8e0ed85d115f6) (w 0x1c326b7c3511add 0x1baa707c1910a6a 0xdb437646eb8d56 0xd7435c88a69c23)) (q (w 0x1d9a709ca451922 0x7c56d4e158bde 0x13cc260812108a6 0x12a425584331346) (w 0x8a43c74e178912 0x6d41674229867a 0xfc706433d8656 0x38361a883b08f1f)))))) (q (q (q (q (q (w 0x21bc4438dcb1111 0x38663898d609b97 0x208a62cc01b18b1 0x359a70dc6070c0a) (w 0x9fc3b24e1d8bca 0xbcc0ca8e0c84ff 0x303e35a8c0e9c1b 0x1bbc22a86b30825)) (q (w 0x6ac0dd46b38de6 0x1ed20ddc1b1055e 0x9fa70fc51f0a22 0x17bc2d4427f850a) (w 0x19c10442858c3a 0x1c2c3b2827f04b6 0x75c102825b894e 0x186c2e841d7894e))) (q (q (w 0x186e5bb888e8ba3 0xb5a710c35103d5 0xc545274e2385e6 0x93c33a8bdd158a) (w 0x17bc14285a50342 0x1ae40f5861d0d1e 0x153c4b74a4f8416 0x389e30e8cfa9c4b)) (q (w 0x122a016c02d1a4d 0xbac17481db0dce 0x349e31c84248917 0x37a2714c4350c31) (w 0x37a635085870c72 0x1692715c55d1c3d 0x1b9c4114e2d8cf6 0x38c62ed85a49c5f)))) (q (q (q (w 0x38bc5f6c10717d9 0x2a9c1d54e2f856e 0x2a9e10582f3032a 0x50e0a381430729) (w 0x269a0a3c5871c61 0x82c11b49a78416 0x236105808c846f 0x2b8259bc20b166d)) (q (w 0x82c1ac4ae18416 0x2c3e1058b0e86b3 0x2e8a5dac20b1769 0x82c5804ba38416) (w 0x45610581149603 0x2e7a566c20b1599 0x82c0044b9f8416 0x206e105881a8013))) (q (q (w 0xa4a126c20b0499 0x82c00742938416 0x4e1058012801f 0x13fa088c20b0221) (w 0x82c20744ff8416 0x31fe1058c7e881f 0x22ba515c20b1455 0x82c57c48af8416)) (q (w 0x1166105845895f3 0x35e21f9c20b07e5 0x82c5194d798416 0x33e61058cf89467) (w 0x1002380c20b0e01 0x82c59044018416 0x82e105892e9643 0x19c0fb8c2704fd))))) (q (q (q (q (w 0x281a033c4a70e16 0xda43b4427f894e 0xcee387833a925f 0x206a503c70b1c55) (w 0x18bc32b4c2794fe 0x18dc220862c9c57 0x12042fe86590816 0x64451c4e31854a)) (q (w 0xf7c2604e33869e 0xd344d34e319c62 0xeaa71ac3af0762 0xa3c14c8b0f134e) (w 0x1a5c6534e359c6a 0x269a71bc1c30be2 0xa644d34e398c42 0x20214cc3ab0762))) (q (q (w 0x35345874e3b8972 0x307c16f4d4d8386 0x16ac2d486830c22 0x29fc57c8a56983f) (w 0xeba52bc69306a2 0xd541a289a71466 0x14d44fd4af98532 0x12842b684ea9c7b)) (q (w 0x160c2cd4e3f8972 0x19e415c884e9c83 0x391634982db1c87 0x1b4a518c6691461) (w 0x197c1634e47865e 0x2fb46f784c09c93 0x104c1b5810d1712 0x392e2ae85591bdf)))) (q (q (q (w 0x3542653c5f7194d 0xcac3b44d518bc2 0x33447c4e4d8646 0x39243674e4f90f6) (w 0x17c430e85a89c93 0x6940d082dc9ca3 0x219c069886e9ca7 0x64471a4e559652)) (q (w 0xa9c2fe821e9caf 0x396e02e81229cb3 0x5ac1e5803f00d1 0x47c70b84c10242) (w 0x12ac70f872501fa 0xa6c11b4e5d8912 0x19fc7054e5f8522 0x372e6e588709cc3))) (q (q (w 0xfe423184650df1 0x2e0c233856a88c7 0x190432b446594c6 0x19641378acc9cc7) (w 0x188c23d8dbf0db6 0x70c6534e658d26 0x37407487f2994f 0x1bc2054e6790ce)) (q (w 0x299613d8a649cd3 0x39ae24085fd0cad 0x39b619581b5058d 0x104a737c26303c5) (w 0x2fc46b68c0d0896 0x153408c80cb0af2 0xc845684119876e 0x398416d4ad18b4e)))))))))) (q (q (q (q (q (w 0x14243088b909cc3 0x17dc51982209723 0x8da738c1c309f2 0x144440c4e738d7a) (w 0x2ec06587129ceb 0xb5c5e58ad09cef 0x37c41cb4ad18d2e 0x1bcc3198631050e)) (q (w 0x160c62242878b06 0x39821cbc9ab142a 0x306c1c94e6186ba 0x18743478e2c9cf3) (w 0x2eda716cc910be2 0x2ede50785230672 0x39ee45180c71109 0x25b273ec3c50815))) (q (q (w 0x31c4444e7f8a9e 0x4a44424e81914e 0x2afe2448abe8253 0x3a0e44d80c710f5) (w 0x1fb44d181190979 0x326208cc48915d6 0x91c19d4e8582ea 0x1b2c18682651d0f)) (q (w 0x145c4cf8c6f0d9e 0x10cc2924c6f8d5a 0x2c9c28c8a169d13 0x5c3884a178912) (w 0x3a362f58b609d17 0x39620dfc1bf1571 0x5046374e8f80ea 0x26fc42386cf159e)))) (q (q (q (w 0x268c64c87d515d6 0x12242a685171766 0x18f42e541418d5a 0x14a6294882698df) (w 0x874748c0dd1a65 0x3a4e33881ef05ae 0x17f43208291166d 0x31f40b885289d2b)) (q (w 0x1d3a63ec5fd0e1a 0x12242558b6796ce 0x35dc5d28e4a9d2f 0x1e5406589b51366) (w 0x12246a5875b0f26 0x392e0b6836b0206 0x77c04382690f31 0x293413d862f008e))) (q (q (w 0x18443098cc90c9e 0x1d9a043c48106d6 0x3a5c6998059078a 0x3a4c05a80dd03da) (w 0x7bc25c84a105ae 0x1662fe8671110a 0x1d940f080610e15 0x11c5c48bed1aca)) (q (w 0x20043ce878b0e7e 0x21c02c81a90b36 0xdac25389830b06 0x17f4272888502da) (w 0x2f2456a871e808f 0x63c43080470c72 0x150c2ae855918fa 0x395c48d86c50b16))))) (q (q (q (w 0x11e24085fd119a 0xe646b28c5d1711 0x1f743c987350f16 0xdac08189a31aee) (w 0x8ac74a405982da 0x162c2fe8059008e 0x233472b891b0d8a 0xc9c19884e5110a)) (q (w 0x13944428e4b0642 0x23342538e571236 0x2182023c9a1132a 0x4346c040598546) (w 0x9a65088cd2810f 0x25b23b3c54f1d09 0x22ba07ac0f51b0e 0x3d448d81130316))) (q (w 0x87a07ac4b9119a 0x3176148879983ca 0x12243b3c10d0ecd 0x5840b7812898fb) (w 0x153c5d98c99016a 0x25b428b80f5021a 0x26844ca8489008e 0x8f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,959366236432547868),(19,7674638256168252850309),(22,98967322140813),(24,125359158239381),(26,4482939936853616213817596201468037),(32,572010483352567861),(33,8412530502476195242009),(35,337590683901008618269925786733433280192597),(38,170982581968993),(41,572025878662660121),(43,435607957588009836677149819537653714067478),(44,1116998822339616784),(51,51510160965143253019698372704229965828),(61,2988723844902211919876),(64,139652338819167),(65,1067447680156934276),(67,188022998622293),(68,139103590383803),(69,1148544912331382946),(70,4422080338314117699579800034803847),(71,869295894963937341),(85,12544200348019135275027),(87,12081062043),(94,125909249728676),(107,163423802254450952530827460612),(109,207993875794555023565875363844),(136,5132058769976236350548959324242082),(137,14362542231),(138,1139516821281816738),(140,8701468188776658409987367395074069),(141,11474018942780788867080),(150,47522051017481406482645613344060481540),(151,14093884489946221756467),(153,1720506457818873950),(156,37887460549781589250162963966414004372),(158,262463237744553761983627837444),(160,314474552821496187610827489302),(161,11806335077677747380245),(163,1099008066954502340),(172,10330604557878713065492),(174,17614096561584327188230061121174118446),(184,9408974512256620175567),(185,85771571437601),(204,15089819494550180372486),(205,1531345382561980498),(206,12544348973408069525524),(207,1108012515215138985),(220,14905203422929881440260),(221,421971238626495623837709520239032994414596),(223,9335097462319832473769),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(235,3300654586388159879863221498903696558469988356),(238,89464348038143194538647559),(241,10847144907794660253702),(245,139105000005820),(246,126455515504774),(254,1860056471602470934),(257,10921215611965601529864),(259,1139547607808778304),(261,77078356160925530878091426),(262,14093884496543492988990),(266,1139536064345972893),(267,6789194545579406041221),(276,307041168638452088749129302044),(279,238052790951974),(280,1391648023146627120),(281,73752887558569537844977832),(282,4685936921012739637289),(283,102266259734690),(286,7261835529744121292993717613133828),(290,15385147558008279416877),(294,76473561092628549555568802),(301,3300654586387247149148136466597773983977881604),(304,108202661339683947062591529),(308,257522661627167870579594543129),(319,26296055164115835592810500),(322,139103590449316),(323,10547068280343140873966954129765406278885895295634748803073082599187890208),(326,32038895664264827462058000),(329,869296994543485073),(332,77076142290422958132576416),(334,1787965337627713540),(351,102266662445202),(353,2576175537922770207514964557209624),(361,1860038328989302806),(363,846777897163456660),(368,76471679362599595298521236),(371,1396172513494843433),(391,170428396429350),(392,38387453520386985663381545),(396,9187550532977523703905),(397,37783433354935644885319712),(398,1639378441399271473),(402,15827729787694776238094),(413,262462633392378466706752110620),(414,11363649248705133256724),(415,1860056471401144342),(428,851279847053607069),(429,140204712566957),(434,1071984268623061157),(451,2150190453584401461496005454520324),(459,126034354081518715711144013),(463,9187541525778134745297),(473,80273342496835),(477,216060880781411),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(486,1459212463857246212),(487,1459221259950268420),(494,1026937276964839556),(497,16644784337),(499,38388006895683750760792096),(500,1468229558850871302),(504,1071984270166909094),(505,8043748802220791185540),(508,1035945575865442438),(512,77078319204407881946759340),(519,9408947485158948569250),(521,15053020595190753755202),(523,923326993851793540),(525,1932073379146440726),(526,932334193106534532),(528,4612122914324849532953),(529,986377388634980484),(530,1148555359906750654),(531,119860593524899),(536,1720444884026376251),(542,130857454641328),(546,1589822351347335190),(556,1148544911525945506),(557,8781695134059420057773),(558,140201759989950),(559,9372008966515296960686),(561,77078245480481431196590214),(562,77078356160942575187574974),(565,16644743254),(578,1013431976714305681),(581,68629671273075783261677246669094461462),(585,11363649242107861958661),(586,14757800630218742456338),(591,981902380739747986),(595,67),(601,73753035317191154666340501),(602,9408911461862038323398),(610,1400671166997774358),(611,1585320401323024416),(614,14294892568),(616,1860038328989302809),(633,1531276106215890964),(634,1144020420103487504),(635,12986944727088527310875),(636,1031430430090764457),(639,9335178503470605254818),(647,38387453479834795660148768),(658,2515281263158786803703400460992540),(659,136894969708568),(660,9150598491985956929693),(676,76473671809121789301661864),(681,37782769240641937435402317),(699,106389051217826614702506001),(706,1148557009912430780),(708,15436906723),(721,9335151505514488570013),(724,1062977070777794724),(727,1148544910586355878),(733,38387896242242555199627289),(734,272378244514564324466885181462),(737,616568497283720817802066059390),(738,4611978786491584528416),(739,139654687866976),(742,1071984270166769830),(744,906280312266797303404293373993),(772,1932092071045439508),(773,12987079838376689066064),(774,1540282755446259737),(775,13209409045030117236743),(780,1639370194458083372),(781,76473782494092579695919132),(787,37783433305411993916112928),(788,76473561146694288360972484),(790,1135037413527748780),(792,314470321470415540720478142508),(794,1648378493358686254),(795,8560158544446727987336),(804,1144045712428351662),(819,1927607717301207090),(824,6936804533563372576901),(830,30225949706249592599789572),(847,257522057164172478927826354196),(851,1121532109519233172),(856,3468402264857574055956),(857,8276168942867201469388755357417534),(859,136902083264576),(865,74357940935341590908985522),(879,139104060407996),(881,1540284404713701401),(884,30830486412040401280090116),(885,1720513054888542302),(888,3800484180132679155720),(895,140203706269886),(896,981897982156251301),(897,119996218156275477900427289),(898,1751936540138848260),(899,170432825442329),(900,1769950938648330244),(901,1787965337157812228),(902,123709958095008),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,38388006895683750760775712),(907,15385147558008749203476),(908,12987449133546267705376),(909,1540340480477945881),(910,3547445),(911,1148555905367113890),(912,1769972931565568044),(914,3252489),(915,3350793),(917,170427658059801),(918,1148554809681100897),(919,3481873),(921,1585320401457348633),(924,3449113),(926,3514649),(927,3547417),(929,210469454010749894714980565017),(930,3514653),(931,3547421),(932,8412679160296561352741),(933,3514655),(934,3547423),(935,1261055726567235604),(936,1643872141999194156),(940,10957937993567776972841),(941,19647332235236435579551764),(942,3481897),(943,3547433),(944,14352044320389790793794),(945,14499618272979467206722),(946,1783483730447679532),(947,436899747228958785),(948,1819512527466643500),(949,1842030525603495980),(950,14942340130748496445506),(953,1176501089039917271056484411686916),(955,1265544484197122068),(956,562996686222671901),(959,9187523510829667967073),(960,4612100396326712680473),(962,3137847),(965,3547447),(966,869298093987987519),(967,653653801574235836525544808452),(968,80273342496875),(972,70124486732197370275102855),(974,3547457),(975,1265563178176782358),(977,262474119257666047147430658054),(978,3318085),(981,3252585),(982,3318087),(984,28412966877236173258014740),(985,1878068121400131634),(986,14610298737421724516418),(987,1945622115810689074),(988,954843394345042004),(989,864771401797632064),(991,1612345298226110505),(994,1134987379439861884),(996,1878051627853299732),(997,2941239),(999,15385147574503101579341),(1001,314474552673922235021151223861),(1003,1400667318371532822),(1005,257522661221316976362240917526),(1007,1143994578694602878),(1008,11806353092076257017881),(1009,3992255357787822697985852923646059699039682564),(1010,963850593599782998),(1013,292754868647698440),(1014,3514721),(1015,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1020,4612122914324513988628),(1021,119688342092277903713206338),(1022,3481957),(1023,1607835650211070020),(1025,272378244514577812723161440294),(1027,38386973864499874327928857),(1028,1616843949111681046),(1029,1144034165945630846),(1030,1720506457818644542),(1032,657604719426961424),(1033,107598235323386772274356229),(1036,274854729019115366590001463342),(1037,626466575771392427262316134560),(1039,1837537924649435182),(1040,881506399244266231986032812052),(1041,1860053722890649650),(1042,139102919237789),(1043,136354073264332),(1044,170430141308978),(1045,238048428572694),(1046,3481959),(1047,14131746243216962732054),(1048,1071984270032773325),(1050,6936804533563037032601),(1051,8449437547607555735699),(1052,136905708437688),(1055,95668787273862),(1056,1139547611432681641),(1063,9408979023552426016954),(1066,14942340133497879494722),(1071,33551602663459632861003820),(1076,9335178535359395365021),(1081,1535741218305245192),(1082,391848905736101908),(1089,1112492474403037348),(1097,1121531562716307637),(1098,4685896380921659506710),(1109,139102985756733),(1111,9408708773487171616928),(1112,37782326446705681365180436),(1113,73751411787513494880100505),(1114,170428463464473),(1115,9408708773486836179104),(1116,1031445275242807444),(1118,1585320401323089945),(1120,1932097572630618137),(1124,71636529450430094686429320),(1125,1148554809747972277),(1127,140203303493808),(1129,169880385372198),(1133,1139536614571548829),(1140,9003074085041039228965),(1152,12618969110132251762695),(1157,139101979713693),(1164,26296534932603932594405401),(1169,604186074354943536044875022504),(1171,76473561164710336339083428),(1173,262468981064678267941168398340),(1174,1148557008569802909),(1175,14905446628856175214636),(1176,27808430103891370167156756),(1177,8560118009301034106919),(1178,27808430103891370167140360),(1180,136349240836228),(1182,257506036793998641153001570312),(1184,15384967400829514850324),(1190,1261021641035620360),(1198,1531274456680013892),(1205,14130777969297078075414),(1211,1148555360645005502),(1216,1540282755446358035),(1221,12618144956902162350105),(1224,4686035996358532931609),(1228,170978420686877),(1229,12618036870511105556559),(1230,2892057),(1231,1720444885033271358),(1232,69827377684565),(1233,1540282755446382614),(1234,114860497212369227316109380),(1235,1148524020670759074),(1236,314466089898014508338383159316),(1237,3416421),(1238,1265563178176659478),(1239,28412966809682178847457288),(1240,1387155418501259289),(1241,3383639),(1242,3383607),(1243,2547993),(1244,2287634973514098982932),(1245,3136225744846726570006),(1246,210015244755041),(1247,3416445),(1248,37782916796576829731733536),(1249,37783433354953239219109920),(1250,12617996332616565071891),(1251,1589840493758890006),(1252,1544804497485185046),(1253,1540282755446104086),(1254,170428463489046),(1255,170430141284405),(1256,140204712829133),(1257,1585320401457250329),(1258,3383679),(1259,3137917),(1260,69824827531326),(1261,11363464594523139842073),(1262,101709120864280),(1263,1067452076055625780),(1264,16443154556),(1265,1139547610292125880),(1266,58337681405930113258029080),(1267,136901277941812),(1268,12080283700),(1269,3791296842547965798877896812522907600360095748),(1270,12885590080),(1271,16644251732),(1272,688152),(1273,136899398893592),(1274,16644251744),(1275,1253472),(1276,786456),(1277,1148557009576755388),(1278,129757943029936),(1279,12987070831177568526368),(1280,1148557007965880501),(1281,1062977069301235887),(1282,1148557007965921461),(1283,20771337604794015790831527163542421508),(1284,1589840495638331486),(1285,101716973527080),(1286,3121461),(1287,12544348966810663952413),(1288,12654934865557425012774),(1289,1400648624526098452),(1290,3416405),(1291,38386973832974677137661972),(1292,11806353092076257116189),(1293,12987070831176427241489),(1294,11363649245956354228265),(1295,15348127970173423058976),(1296,16644759636),(1297,115465033918161135642271766),(1298,1927609368179343420),(1299,101715093651496),(1300,1148557009576886460),(1301,106115355779234),(1302,3137857),(1303,2629943),(1304,1112492474403037332),(1305,869296994543542434),(1306,12080848948),(1307,7822288786995836600404),(1308,869298094323605664),(1309,9187541525778134745284),(1310,1387155418031357977),(1311,136905774579798),(1312,136905640345652),(1313,1116976830227316788),(1314,139103590645948),(1315,1139544861982556339),(1316,16980549716),(1317,139104663273524),(1318,262470492037476332793191841836),(1319,1148557008570138820),(1320,16980549684),(1321,9002857885867424587923),(1322,9002970478057333629075),(1323,9408978994412817653929),(1324,9408979015856314253487),(1325,9335178538107838931125),(1326,1139548159443738805),(1327,3449175),(1328,1139548159443640477),(1329,1148557009710989502),(1330,1441256895997812768),(1331,309521885785499995704404844612),(1332,3416373),(1333,139101979771037),(1334,8523538517),(1335,2793781),(1336,1535756613347213332),(1337,25692699239112873404039188),(1338,14362550358),(1339,1253462),(1340,12581165904211053658180),(1341,257522057164249056065618214932),(1342,7261894951168312449307894763348000),(1343,1098981675520925859),(1344,3514709),(1345,1148554810553598136),(1346,9297843613625530097688),(1347,1121531562716209321),(1348,8560158546095726952584),(1349,1044936279962443912),(1350,7748752081750438496603893685411872),(1351,3383655),(1352,1720444883154198590),(1353,1531270607113969684),(1354,1139548159779184797),(1355,1144045712428294318),(1356,1044961022799683748),(1357,115465033918152339079282710),(1358,1071957877995151496),(1359,869295894495019144),(1360,9334921797191997825177),(1361,1396220894757855257),(1362,227052506890262),(1363,631417429234187251788138356884),(1364,1071984268623085677),(1365,38388007008281438160666684),(1366,38388006873149807557754918),(1367,1396185707835703334),(1368,1855518784765788192),(1369,4685765761686709780512),(1370,4686035995257544867872),(1371,1531332181376016404),(1372,9335097462319832473764),(1373,1387154318989631508),(1374,1585320401457348673),(1375,4686035992510108016662),(1376,1441221704109391904),(1377,1950128464149880880),(1378,1148557009711120606),(1379,4686022485557972975654),(1380,107599010100150317097787460),(1381,1711498158918287452),(1382,1139514621721690274),(1383,1720444885033271361),(1384,7707890122783655567545856489922682),(1385,1878069772278267964),(1386,130857454665901),(1387,169328817643556),(1388,1878069772278399036),(1389,262473514794756239832709087236),(1390,12618144956902162448454),(1391,170428463489062),(1392,1139514621251829917),(1393,107598235332395619655786537),(1394,38387896215219308503482400),(1395,109413085282471),(1396,3121495),(1397,3514711),(1398,2810167),(1399,1720513054888411198),(1400,89464348029142593159110694),(1401,76473634987712128990462130),(1402,12544222866021097578525),(1403,1535745066797285396),(1404,77078355922229801415622816),(1405,170430141087763),(1406,1711437685778513980),(1407,140204444541112),(1408,9298230997419579539660),(1409,140204444541154),(1410,235299649404950),(1411,130857454592176),(1412,267426484283635801780595769380),(1413,62870636653085369849487502),(1414,170427859386390),(1415,869298644079460514),(1416,29319919527907518889558048),(1417,19647332235247982129479712),(1418,1531305793096949828),(1419,19647332235247982129446932),(1420,1544788004811014176),(1421,101716705206406),(1422,27808430166941764950343700),(1423,3468379737511440990233),(1424,1040433780048076967),(1425,8117414155484147056661),(1426,97318054715526),(1427,106390158035979087915786269),(1428,810733700538114069),(1429,1585381974309830688),(1430,40546159957512829663711936759556907028),(1431,1531291499445788692),(1432,114860497212360430753120276),(1433,1531274456545517588),(1434,76472970796818191319736488),(1435,9298230997419579277484),(1436,1585336894333091872),(1437,7707919818837267143798028155961436),(1438,10330361346455935041553),(1439,37783433354950489835978772),(1440,15200680126069894455316),(1441,9261364504478491115668),(1442,1400652473018236948),(1443,1711436584052219964),(1444,15385147560759206117436),(1445,9335151507164830122148),(1446,2531609),(1447,8154415732221512163463),(1448,11363577184513824161817),(1449,572003885477265433),(1450,4685909890618882236441),(1451,29319919473846178935898120),(1452,572010484694687769),(1453,1265547233580154912),(1454,8560320698775009263749),(1455,1396172513494769689),(1456,1121530463204991160),(1457,1720444882952634419),(1458,2287567419519688425480),(1459,1535775303836835860),(1460,2810165),(1461,12987070831177568067609),(1462,869298094524858513),(1463,3210116313278843133972),(1464,3210102802481169088534),(1465,1261061227816362004),(1466,227806659927586938473215590408),(1467,1139548160047718557),(1468,1261030437799796743),(1469,19647258394216945212899336),(1470,170428664692761),(1471,38386973855493775927328800),(1472,27808503967428858670661652),(1473,1148557009711120574),(1474,170437120409622),(1475,1855536379099578400),(1476,170430141308966),(1477,1540278906014556182),(1478,10330415389651463372805),(1479,1531305793096949842),(1480,4807478276998608022239750069190676),(1481,2398355979149968146454),(1482,11806479192864883712025),(1483,1720444884831887425),(1484,13134568226422339821604),(1485,10330320812410021150725),(1486,2398355985747843219478),(1487,58337681387915715420618897),(1488,1148557009912316094),(1489,631425893043112647148128452768),(1490,15385147564608570695757),(1491,139101979811997),(1492,12544348966810663755796),(1493,262466865186185465618499870747),(1494,1121531563521925304),(1495,136905574113464),(1496,1121523316177813670),(1497,3468402264857574031380),(1498,869298643609600157),(1499,37783433354946641343717405),(1500,1585320401255964704),(1501,2150098843603384418182525842767876),(1502,9076843046387409543207),(1503,1540347076876484630),(1504,1148553160883462334),(1505,846777897163235461),(1506,1035945576267300947),(1507,1022420481855627428),(1508,140204511650014),(1509,1022418282630906004),(1510,9408965512751396298927),(1511,130857253478576),(1512,9408911461862038323366),(1513,869295893890195517),(1514,13208364209916567396390),(1515,74357498236005667501834374),(1516,1720444885033402430),(1517,1720444885033214017),(1518,9408947485158747242658),(1519,7822306782151550607506),(1520,51509735027119074808493877274062405636),(1521,102762273763482478850613268),(1522,423374102456385561),(1523,1261054627055607827),(1524,4021840609817492029444),(1525,4685909893919564873760),(1526,170430141284371),(1527,170428463259667),(1528,12987079838376621940768),(1529,1148557008100319422),(1530,9408956492909435797708),(1531,9408979024651467980990),(1532,170429872848918),(1533,3394583749617892139028),(1534,1139544860908814523),(1535,1950072384023330824),(1536,210015244632161),(1537,1878069770868924493),(1538,9408979024651333779644),(1539,38091780385586974664184160368549709326000882597894),(1540,1720545490481061935),(1541,1396143375027191815),(1542,15089828501747556081668),(1543,210015244501051),(1544,1288081174836748302),(1545,12987070831176964505632),(1546,208924121587772),(1547,208915598762076),(1548,1711436584052072507),(1549,1720444884831576111),(1550,140204712960188),(1551,63143279282200191434042582162660630620),(1552,130857723297989),(1553,1441205211435089980),(1554,32039854998555396720312336),(1555,5132053813378936890857017356648608),(1556,3099395315889445421062),(1557,114859759342597481028755488),(1558,9335174023513095176360),(1559,26296571781038489540403204),(1560,10330559509787811454981),(1561,6896281739058667973788143892611076),(1562,869298644079050780),(1563,1459212464192790532),(1564,1148545463832150192),(1565,29319919527918515347783700),(1566,168797668150216573936684183442075429158916),(1567,9335043396581295685780),(1568,210015244607582),(1569,9002826357370357186621),(1570,881516070503235683983752314957),(1571,140203236540631),(1572,1044943978355630216),(1573,7221164292126739278796507256168516),(1574,115465402853049207104331808),(1575,11806488233050628382752),(1576,15384998935374231478297),(1577,1117010913477271645),(1578,1396172513696170031),(1579,421967749342159459622477478531062644752388),(1580,10920940888539839766533),(1581,13208945174268498190374),(1582,8560118008751278063751),(1583,11437206528223762104329),(1584,175926222913568),(1585,1391629878721429524),(1586,15680200863405396246536),(1587,12544240884268098854917),(1588,38387896273767753061204000),(1589,153933775577108),(1590,1148557009711014095),(1591,9076843046387410395302),(1592,114852565098906733662429217),(1593,14021056788617746849869),(1594,269902968788186869195566759980),(1595,56494056017969720086977076164397555733),(1596,13208945174268498165798),(1597,114856513089485460734951516),(1598,436899747228983361),(1599,77078356160925530475372706),(1600,14905446628855839596585),(1601,981902380337037398),(1602,9408961004756541432034),(1603,14020088513050138124341),(1604,170432825843750),(1605,1724945734069534770),(1606,1035950524204638342),(1607,140204712960220),(1608,139105000005852),(1609,114852565098902885036040252),(1610,1044961021591658672),(1611,1540298698834763798),(1612,29319919527919614859411478),(1613,136348636086288),(1614,139102986404013),(1615,3579082729299630096406),(1616,9224493560170953719986),(1617,37178048044889095121666070),(1618,309514329740872988338164072470),(1619,73752924488084832814178452),(1620,15053034108739421585474),(1621,1540281106178916377),(1622,9003002020299101733012),(1623,7859159753297432559764),(1624,9003056068993060610221),(1625,423388948346871828),(1626,28413151353713248545513494),(1627,1585320400987488321),(1628,9003074085041173471396),(1629,1121526065091354820),(1630,136905708314808),(1631,140204444524728),(1632,9408979022452310376605),(1633,1148557007496159389),(1634,1121527164602982497),(1635,869299194305118383),(1636,129757943177392),(1637,708130115659372115452030590998),(1638,267426484283635822124312592404),(1639,1540353673946374166),(1640,4612122917624860639254),(1641,1540278906820018201),(1642,70126147096801536703266948),(1643,8449455565305607004329),(1644,169328817643540),(1645,18135842874288826065534996),(1646,12986944727638283100185),(1647,170430141308981),(1648,1261037034668236822),(1649,10330613566177009647636),(1650,12544222866020157857817),(1651,12655038445049581412374),(1652,4685909891719535009814),(1653,1535760461839351828),(1654,140202632265903),(1655,3579082729299630071830),(1656,436899747228958749),(1657,9076870068535266394319),(1658,1148545463832297679),(1659,140202833731774),(1660,76473265994280557752893597),(1661,1139540462862344349),(1662,9334921797191528063129),(1663,9335178535359059861661),(1664,8449478080004202143892),(1665,9335178535360133603501),(1666,1148557008569901229),(1667,1148557008301367453),(1668,188570405322774),(1669,1148557005818339421),(1670,2576128491667288936085707345477676),(1671,7859141737249454194841),(1672,4685909895569302102041),(1673,9187325324955051303060),(1674,3210116313278843166745),(1675,36875853429412795251048468),(1676,1139547611433066680),(1677,170432825565209),(1678,1400686560898859058),(1679,238050106392629),(1680,11843246591219194896409),(1681,869295894964731967),(1682,1878068121400131637),(1683,140204511649982),(1684,8302034753246813757597),(1685,1261043631469543432),(1686,2547999),(1687,8560050449808729710728),(1688,96718677692073663508422681),(1689,1116972981131706408),(1690,833213764114645015),(1691,604186074354943536045479108789),(1692,5132068673496698212052297502367925),(1693,1878139039900123186),(1694,9187347846801680384148),(1695,38387195238940657773453353),(1696,1071984268623028369),(1697,14093884498192760496193),(1698,8818611126460476784800),(1699,3468267136524231065622),(1700,1441221704109490201),(1701,175926223011865),(1702,4706086062922824736949234568544416),(1703,1071986467646464175),(1704,9003051565391419875492),(1705,25692699239116721896177684),(1706,170432825540630),(1707,1396185707835703318),(1708,1720444884832075870),(1709,10330568541177731350553),(1710,1022438075987951764),(1711,981901280825409620),(1712,123314344747336099095494722),(1713,1139536614907093149),(1714,1261055728781828104),(1715,1148545463832068262),(1716,38388006945224996063715360),(1717,887308094182588581),(1718,1585320401457225760),(1719,1139514621720789020),(1720,38388006954232195318456352),(1721,1008928926910300366),(1722,981897982155882520),(1723,1860038328989499417),(1724,76473782561661418252648610),(1725,14020088513049064284205),(1726,1468229559052197894),(1727,115465033918153988346748950),(1728,1540284404713824278),(1729,1400672816265338902),(1730,19948751844240868136501252),(1731,4612122915425703436310),(1732,1400671166997897238),(1733,170980367065173),(1734,423386199433396277),(1735,1540340480276619286),(1736,136904701386933),(1737,1261061223655587860),(1738,140203236565207),(1739,10330361346455935025169),(1740,1148557009576632508),(1741,9335097462319832539309),(1742,1148557009912447198),(1743,1121531563521540265),(1744,3468379744108309430294),(1745,8276094660117651752209828521984032),(1746,170430141186086),(1747,1148557009174192318),(1748,140204712976574),(1749,572024229797994543),(1750,40546159957512829663820024801894563925),(1751,1873545279245434905),(1752,14093884498193632993367),(1753,252559716987521837668862312452),(1754,20605184100368234344513846969725632540),(1755,136905774579814),(1756,3468379745756368805908),(1757,3468379745756368838681),(1758,1008926177124515936),(1759,139104194724045),(1760,262470492037476332790507159556),(1761,63639366426696328461942222926344003650),(1762,9335047910074916995096),(1763,122113314174702019414401056),(1764,4949373464363045048728027246149656),(1765,5608377720134768689176),(1766,7121298999746992775313),(1767,130881457479341632779501590),(1768,626471413061271037147977580700),(1769,11363649242107862130708),(1770,93094113860532469279948820),(1771,6235684124330732601368),(1772,8560118009301034123397),(1773,8744747577974843482260),(1774,3468379745758583398420),(1775,119687567288493311217205314),(1776,12987070831177568526401),(1777,8117526774614708363397),(1778,1396163717401845785),(1779,103374594950228149008539670),(1780,140203236565158),(1781,31435871731117794966093862),(1782,1396172513494868009),(1783,465557787682838756999282112846964978098180),(1784,13134550210374361653293),(1785,9002857885867424645267),(1786,262474118076930293647676858374),(1787,14905541226988472623148),(1788,15385147574503235821645),(1789,1860157076916592705),(1790,1950285694312833089),(1791,792375319292019495444523851813),(1792,13208337187768711503919),(1793,9335115478367811158180),(1794,10330568516986596392967),(1795,15089828501747421822980),(1796,8296352310013454361379438493581316),(1797,9335178535359395307677),(1798,9335065917328211706009),(1799,1139534415682609309),(1800,1720444884832075841),(1801,9335083946570127753244),(1802,614087478384882889403713912968),(1803,465562775817001839479646700767038520082452),(1804,2150175606465360032561454028734468),(1805,227056332455986),(1806,140203236311206),(1807,119688268305299409180672066),(1808,1139548160047718581),(1809,7121289988698641997972),(1810,1135030259721953367),(1811,1139536614571647133),(1812,1639370194458026028),(1813,127557308907631),(1814,1139536614571671721),(1815,1022632168886658640546066219027),(1816,465548153254657563855501489616385835941910),(1817,1013416031178530973),(1818,77076142272406910355652768),(1819,8449491592453157101716),(1820,9408906956610593087650),(1821,139644487065687),(1822,9408979022453115682973),(1823,1116976276981866581),(1824,13134568226422474448932),(1825,9408979010356273127603),(1826,631425892784853728715792097428),(1827,14020088505352482988085),(1828,114859316620739711664037924),(1829,20771337627079354349607601373230628889),(1830,14905446628856040955950),(1831,8264952076524132671509),(1832,1139536612960837796),(1833,1098979476296196244),(1834,810733705034899477),(1836,828755251309977736),(1837,10330320810210796642311),(1838,31243389005768822371588743892567602172811402223636),(1839,102266461036706),(1840,76473561115144348937461908),(1841,1148545462288384175),(1842,9335178528760983363746),(1843,6678405983748827086872),(1844,8560226107788530884743),(1845,130856984641705),(1846,11363649248705133297709),(1847,10847144917140509089798),(1848,69218124444911820720062600),(1849,1139548706112372898),(1850,20771439044079435217917081348699865134),(1851,15089819494548301324294),(1852,945882908765622169971961856047),(1853,1116978479696093205),(1854,1044949476047913029),(1855,136354475008087),(1856,9371648634557662142485),(1857,8264843990133075779605),(1859,269902967459890680502558244892),(1860,2515281263158786803703399991230492),(1861,1824030971037630470),(1862,1121530463137497257),(1863,101166412513425),(1864,74960079244608755997900840),(1867,3210116312179331506196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753632,get4 s2753632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e407acaf71751 0x2ea40bc8b668253 0x228c2448e7b110a 0x2d9e2b689f715ef) (w 0x1f1c02d89b31c61 0x39ec4428ba916ea 0x38d40b08195021a 0x23342448b671236)) (q (w 0x26844ca86c50b16 0x2d9e02388a30a46 0x148c5b38cf112d9 0x11e24480471146) (w 0x228c73d81791639 0x31143594b67910a 0x196c3898a151356 0x2dfc37780d10fd2))) (q (q (w 0x2c9c5f5854d1b86 0x1464244836d142e 0x339c4d1465b8302 0x298445146ef8a9a) (w 0x1d6a718c5090a32 0x2214190835d1cf6 0x382c2848b669caf 0x27644ca86b913f6)) (q (w 0x1394442816d1cae 0x25b41b5810d0912 0x18d2742c99313c2 0x30046078267050e) (w 0x5d41b58a01132a 0x1db440e88a306ba 0x211c0af8cb708a2 0x1e743a689ab0fce)))) (q (q (q (w 0x142428c85150a16 0x1f743ea89b315d6 0x153c0ba89a31932 0x1224086836b1d0a) (w 0x39aa133c993094e 0x268c5758847101a 0xa944ca837f0abe 0x246c4b6810d14ae)) (q (w 0x38c44238aee850f 0x5844d18c9915d6 0xea451c854d06c2 0x122452b82a5132a) (w 0x5bc64c463586a2 0x2bbe4428489101b 0x264c14386351235 0x11c133810d050f))) (q (q (w 0x2d940c18c9a808f 0x8640e9836b00b6 0x7bc1ac82910442 0x14449c4267919a) (w 0x397c06e82210432 0x99c66b82d70ce2 0x23342f884e5110a 0x2bac70b42678386)) (q (w 0x1e0c3c48a150e7a 0x13941338af68c6b 0x99e086896d12f2 0x99c600c10d1b0d) (w 0x26844ca4267808e 0x303e46681951c6a 0x228a680c0e31a01 0x25b428b8d0119de))))) (q (q (q (q (w 0x39c2607c489181e 0x19c446681ef1a66 0x70c1a782d701ba 0x16b415d8bde9a03) (w 0xc8416b8bc705b2 0x128459f86cf0c22 0x16c73845ad8d2e 0x265471a816116ea)) (q (w 0x2a0441d85ad0d5a 0x228c73d85231752 0x70c46684891c66 0x2bba59fc88512f2) (w 0x2cfc4b685170a9e 0x246c0238979181e 0xba2133c10d04ce 0x297448d836d0c6a))) (q (q (w 0xab433f8995110a 0xb644fd80b501c6 0x1a5c29a835d05ae 0x17c42d34b3f92f2) (w 0x15b44fb4ba98c3a 0x2f7e15682d893ef 0x18d41b58e5705d2 0x228c4bc869702f2)) (q (w 0x8da607ce7b110a 0x3cc315821704e2 0xea433f82bb0db6 0x13e451982d705b2) (w 0x27dc607891b06a2 0x233425384a1167e 0x264c4bc81c30d2e 0x13e61ae8834842f)))) (q (q (q (w 0x13e4451851919dd 0x2d9a27cc1c30912 0x24b4315c8a30a32 0x25e424486ef132a) (w 0x340445148359326 0x246c2a78aef0a32 0x85c4b684f9106a 0x8da10bc99312f2)) (q (w 0x43410b44f99572 0x13e2023c04704ce 0x9ac5668cd7178e 0x17dc10bc21d0442) (w 0x1d6a133c1c300ee 0x367a27cc17906da 0x1a344b888358d36 0x2ae66db8d9e9467))) (q (q (w 0x266c209860f0e25 0x8dc15c88b295df 0x20d44cb48b386b2 0xb7433c86a8967f) (w 0x303e0e185f50d1a 0x167266bc83512f9 0x146467847ff8ffe 0x70c545821699df)) (q (w 0x2a2e2748046842f 0x20aa680c1d30439 0x1e3c669482b8cc6 0x1cf4575811f0242) (w 0xf1c3ff478f8206 0x1c2c2098e1f0fff 0x361e05d80cb1cee 0x3a5a5ffcbff0fb9)))))) (q (q (q (q (q (w 0x1c4a6cfc0c702f2 0xf9420989b51c5e 0x2c74277855b0e6a 0x5e46dc874f16de) (w 0x37ba717c1030912 0xf8428989b51366 0x1d3c5b78b1d0e6a 0x144e081848902f2)) (q (w 0x1f6a499c1a91265 0x10c26f7c3e503c2 0x10c635a82b51916 0x21fa35ac4e3008d) (w 0x301a645c68d1d1a 0x2b3c42189bf1832 0x101c31b4c078d5a 0x21c41528b370cae))) (q (q (w 0x18bc6458633180e 0x15341618107021e 0x17fc25384890282 0x221c28b887d008e) (w 0x301e35a8a8b10f6 0x1a3460388351111 0x3262603ca8b008e 0x2fc0c0865b021e)) (q (w 0x196e2a684890a32 0x2102645c69d1081 0x38d61ae8e339462 0x3a1605a865b10ce) (w 0x39a61f784751cd1 0x28c41ee8d751cce 0x17fc420890b104a 0x3a4e433835d0ce2)))) (q (q (q (w 0x12847428e95942e 0x5844d44e9990fa 0x279451c850906c2 0x19cc51886dd016a) (w 0x3a6443883511126 0x17fc34681ef0a9a 0x3a6634d8a8693cb 0x21ec60389e51112)) (q (w 0x11c2ff8a8b094e 0x6f411b49e58d6a 0x301e16d82d70572 0x1e245f74e9b86b2) (w 0x276274ec7130f1e 0x26844b749d986da 0x1f1403787989d3f 0x19c474d82bb051e))) (q (q (w 0x394c61a88a505b6 0x26123ccc0b5018e 0x3a3459b81d318b6 0x25ec2ff82a5153e) (w 0x294c3e2806f0c6e 0x146461a88a50ce2 0x50448e87991766 0x15344d187d9105a)) (q (w 0x1a3408189d91d3e 0x279435a80470bfe 0x2ae63468ab88c6f 0x293438583631bdd) (w 0x152c30a86131bbe 0x26cc5478aee98b7 0x1b4c4e088330aa6 0x154e2c185170912))))) (q (q (q (q (w 0xb5c52681a90ffd 0x154c19083270662 0x32642a58cd118b6 0x154e2c184890a2e) (w 0x37bc38881b91b0d 0x160c2a9822306d2 0x334406580bb016a 0x122428b8c990a96)) (q (w 0x7bc55c8103030e 0x279431b8a33094e 0x18dc66b80470d6a 0x28420dcc0470d1a) (w 0x30f470483e503c2 0x32c05d84891ac2 0x2cfa2a9c50b0a2a 0x11c31b868d0372))) (q (q (w 0x1ffe28b8b1c8373 0x6e4508c54f1b71 0x1ad431b8a33030e 0x20320dcc9e5008e) (w 0x2ae624484b90102 0x40c3468517106a 0x2cfc3cc891c967f 0x2eca3ccc5ff0d1a)) (q (w 0x1e6428b81031c76 0x18dc35a8a330372 0x1a3441a89e5008e 0x232c4cb4799808e) (w 0x18dc0dc8799123a 0x3a0a0dcc0470bfe 0x1bba31bc0b51c6a 0x18de31b87998206)))) (q (q (q (w 0x3332519cc8b12cd 0x38ba59fc3c70872 0x2cfc2928d9f0796 0x1b142448a330b06) (w 0x74c72c4a3392ca 0x1e2c42d82ed00ea 0x12a458e87d10306 0x22542ad85571466)) (q (w 0x129c244810306da 0x30f60c38db89467 0x18de31b8a330a9a 0x229c1ae8a31150d) (w 0x17fc74c80b5018e 0x18dc4b881871422 0x2e4231bc5ff1d32 0x1b6c52d81a9016a))) (q (q (w 0x19cc4418a310b06 0x3a34354835112ce 0x284634689651222 0x2d40638d6f1c65) (w 0x296c33986a89467 0x14241038a5b8d1a 0x28cc0818bb30bfe 0x142455c4a338a9a)) (q (w 0x28cc48f810314b6 0x6e474c86371422 0x2a2c24486b513ca 0x2b420dcc0470bfe) (w 0x28544df84a9016a 0x1ab42a6899f1086 0x18de28b848906da 0x21ec31b8cbf1111))))))) (q (q (q (q (q (q (w 0x138c0e185ff110e 0xbac1ac8bde8c6f 0x1bc10e81d303ca 0x226c06e80e90fea) (w 0x230c08186350252 0x2d4253848912de 0x279603a88628d6b 0x1bbc3ff8cbf132d)) (q (w 0x18dc35a81870206 0x162c2ff868d0912 0x303c05a84e30386 0x20ec06e85ac8c6f) (w 0x222454087f30d5a 0x232c254806f00e2 0x21ec43885171ce2 0x70c2ff886b110e))) (q (q (w 0x16b660780b509c6 0x226c291817716e9 0x1d43fa885b01ba 0x39c402d806f00e2) (w 0x25bc46189110206 0x1f120bbc0b50912 0x39c43388a5300de 0x234448e8c35114a)) (q (w 0x279235ac5170a32 0x247464c8e71030a 0x12240a0854d11a2 0x61443241418206) (w 0x39c402d807516ea 0x50465f88d5123e 0x16b40bb86b50206 0x138c60780b50c6e)))) (q (q (q (w 0x11c545868d0912 0x146458841418372 0xdb40be887b0a9a 0xc841a88e6710e2) (w 0x1fcc6e4884b106e 0x24420bbc1c31112 0xc841a8889b09f2 0x20dc16c80b501ba)) (q (w 0x25c43fa81030576 0x20dc1de417d8386 0x229a27cce53194e 0x40c37787df01ba) (w 0x1eea2d6c48919de 0x296c6b7889114a6 0x18de34685090a32 0x204235ac3511be5))) (q (q (w 0x6146b7884d14a6 0x1ad43ef47c582f6 0x1f1464c854d123e 0x13e42d686370206) (w 0x1d4271817702fa 0x85c74c806f00e2 0x17fc0dc81c30282 0x2a2c023868d0912)) (q (w 0x5060d48d00808f 0x28d20beca790949 0x138c48141b9808e 0x153c40644f9808e) (w 0x145c244886f0b5b 0x21bc08184f911f2 0x6e602389050372 0x11c31bca3510dd))))) (q (q (q (q (w 0x1f163438a828d6b 0x23c2406cc4b0949 0x1b74671888f06ae 0x16b428484a30a32) (w 0x19cc47e8583101a 0x1a1c24488411d1a 0x28543ee873f1206 0x15344d187d51356)) (q (w 0x1bbc478480d8206 0x203448348118206 0x6e447d85ff0f8a 0x1ad427c88f91206) (w 0x5ec64c480d808e 0x19cc4f1861b0a12 0x241c2a688110d52 0x40c40685f50f8a))) (q (q (w 0x1a1c27c88f90d6a 0x11c48184890372 0x12ac00e8872808f 0x39dc74e83cb14f6) (w 0x147c70f84130e4a 0x12240818def0b06 0xbc44ec891a8373 0x2c1227cc04705f2)) (q (w 0x34543c78e9d0096 0x104c292872702f2 0x12241e383cb0946 0x2d46dc45258206) (w 0x2f240c182df0a86 0xd6438f88610cda 0xa4415385af0b96 0x39ac56a82110426)))) (q (q (q (w 0xbc448d86a10c72 0x17f424082f9119a 0x32c30a8be08423 0x28544d584ab0b32) (w 0x334c3ee87d50f16 0x12246f781b907c2 0x16662c185110206 0x16641f084a316dd)) (q (w 0x260c0b6836b0372 0x7bc57b85110422 0x25e444282f11236 0x6e617c899512da) (w 0x2b3472f86411cd5 0x27844c989fb0692 0x25b446685090372 0x29f20dcc2f9132a))) (q (q (w 0x26d43b4882d0f26 0x32c5f087110f0e 0xc9c1988def0176 0x392c0b6836b17f6) (w 0x26544b682111306 0xbc448d81b916ce 0xbe44bc88850206 0x1ae470544a38912)) (q (w 0x2d9c25189e11326 0xbc448d84890372 0x26544b688850206 0x289c25384f905f2) (w 0x16b20dcc04703de 0x128e08184890a2e 0xbe40f78a27110a 0x1b2a27cc1b9008e)))))) (q (q (q (q (q (w 0x342c4ca45999076 0x13e44c9835d0dde 0xbc448d81b90c56 0x7bc51388850206) (w 0x16b4244804705f2 0x221408184890372 0x11c17c81ef144e 0x22140818abe8373)) (q (w 0x260c6f78a0689f3 0x122427c89950422 0xbc448d8af70206 0xbe444280cb0176) (w 0x34ba108c2f912da 0x13e60f788611936 0x385416f80711d21 0x1d6c1e283df0642))) (q (q (w 0x13e40c18e9716de 0x7bc25c84a10be2 0x2bdc0e186970206 0xba40e982ad110a) (w 0x129c108863505da 0xbc448d858b0206 0x246c1b582f9110a 0x15a108c2f905e2)) (q (w 0x74c15684f90306 0x1e2c3ce82ed05d2 0x17c41b580578e7e 0x70c34b88850206) (w 0x9ec64d821a89f3 0x7bc1ca83930306 0x48400f84aa8b5f 0x268c27c87dc8c57)))) (q (q (q (w 0xbc448d81030422 0x48a108c2f9110a 0x197c59d44f996b6 0x310c2d746b5855a) (w 0xbb417481d3055a 0x307a2d7c79d0f16 0x1f4441e84a5078a 0x17dc0e186970b5e)) (q (w 0x12a402b87d08b5f 0x40c24485af016a 0xbc448d81c30d2e 0x15e2fb82f9110a) (w 0x15a392c63f104d 0xbc448d821106d6 0x2d42d7405785f2 0x40c24481870ffe))) (q (q (w 0x315c37442118a2e 0x334c35a8c2b1202 0x1cfc4d9883b0246 0x1f1c540879d0f16) (w 0x27022d7c1030fa2 0x10ac21a86831886 0x12941e28adb0b56 0xd8c1b485f70b5e)) (q (w 0x2ec065854b0422 0x33443ff8c99016a 0x122402b81870a2e 0x40c178891b094e) (w 0x1a5c2c582f9110a 0x236c4c940578386 0x395c52242118a12 0x40c10888a302f2))))) (q (q (q (q (w 0x8462848993110a 0x12241088d6316cd 0x25b44c988850206 0x6e402b8e3f06d6) (w 0x289c17882f91236 0x23e202bc1ef008e 0x15c48181b989c6 0x2b1413b8d788423)) (q (w 0x2bbc0258db28b5f 0x26cc54782ed19a6 0x2ec0658793136a 0x2b843ad839504b2) (w 0x223c35c86dd0642 0x14542858a41120a 0x122428485170a32 0x241c0c388ad094e))) (q (q (w 0xbfc47882110dde 0x289c43781031206 0x1ad602b81ef008e 0x16b2393c6250b09) (w 0x40c10884890d6a 0x7bc0238a2710de 0xbfc478836b00ae 0x11e02380571206)) (q (w 0x2f3a02bc5330a51 0x16a2108c6410522 0x7aa294c61f07a2 0x1ae41088533959a) (w 0x190414886568423 0x233441288b307c6 0x1bfa35ac5fd06b6 0x397c320821f04e2)))) (q (q (q (w 0xbdc7228349159a 0x104c0428712843f 0x4c422883c7184a 0x56c0af84a50ae6) (w 0xdac3a68a150fce 0x268c3ee87d51366 0x2fc068821f0a86 0xe2c2538489016a)) (q (w 0x1dc35c8e31119a 0x2eca042c1810bfa 0x38c404281318a9e 0x21645189790d72) (w 0x2eca10fc5570a49 0x28c23c7c081016a 0x81c1a88a39024e 0x3122093c2f91082))) (q (q (w 0x107c0cb83f900ea 0x110c5a780310a7e 0x1b6c51881eb029a 0x296c33983510762) (w 0x17ec4208207054a 0xfe617c868d1d1a 0x2ed41a98641166d 0xe7e1cf8658901b)) (q (w 0x13042ad803f0f45 0x1cdc3ea81211346 0xdc473c48118912 0x219631785cc909b) (w 0x26cc39e8a811c2d 0x482439c7750efa 0x19d42d548918e6e 0x165c72348b38cd2)))))))) (q (q (q (q (q (q (q (w 0x29a44df8b49058e 0x165e1578517065e 0x268a46dc5170ecd 0x27662a68afd15d2) (w 0x39724f2c54f1579 0x34c50b4a0788a6 0x289e0e982ea9423 0x3632519c54f1bb9)) (q (w 0x29ee2a78a7986d6 0x50451e4a7d92de 0x18d443985e105d6 0xabc066893712f2) (w 0x147c2888a4c8283 0x1d463a886189517 0x275e57e89d71a85 0x246c4fc8c011325))) (q (q (w 0x1f4238809a9573 0xcf44308045007e 0x63c38587290f7a 0x1c3470f876115b6) (w 0xacc2a1855d0982 0xb3c16480251396 0x29a44a089b30e5e 0x1cec284851f0a22)) (q (w 0x47c58e87370e6a 0x122409488a302da 0x25b4066832f126e 0x2ae44c9804701fa) (w 0x246c55c84211236 0x348a03ec993008e 0x1e2c45182ef0316 0x268c5d987dd01a6)))) (q (q (q (w 0x145c2a782af021a 0x1dc54f81d313f2 0xe2c0f789dd054a 0x1f44c98047110a) (w 0x4a60b588608137 0x63e29181631639 0xc844d8433d9146 0x2bac4238d5888e3)) (q (w 0x1ca607e855f1346 0xeb2397c9950d5a 0x15c5da870d0dee 0x122419e8641119a) (w 0xcf607e82a5019a 0x5840c880f51145 0x1cbc46780fd067a 0x3342448e6b0c5e))) (q (q (w 0x128427585fd054a 0x45c03e89930972 0x347a03ec0470136 0x2ecc58e87d102ae) (w 0x3f406684890952 0x268c50384a88137 0x26cc39e8a8119a6 0x1f207ac7750efa)) (q (w 0x5b408f433d89c6 0x1d860818b1c8e5f 0x47c39a89b519bd 0x3343dec0fd02da) (w 0x40c24480f49283 0x5b41b589ba81eb 0x2ae61818afe940f 0x1aa255ec4e910f5))))) (q (q (q (q (w 0x2af255fc5f50d12 0x2af603e848911b6 0x2af406680f51361 0xcf402381ef065e) (w 0x13a44384abd894e 0x26c55e807d15a3 0x11c55e89110a2e 0xcf453e4abd867a)) (q (w 0x29f655e8047123a 0xa6255ecaff1111 0x2ed41d84299976a 0x26cc0434adb8316) (w 0x62c14c4ae98f8e 0xb0e28b82c28533 0x19b418c862f157a 0x17fc274887f1d1a))) (q (q (w 0xa3c1d74abd85fe 0x2a7214cc299070a 0x2bbe32b8b37080e 0x2e943d986af0825) (w 0x37bc1f087d50332 0xd842de89a31766 0x20341d4854f021a 0x145c253858b0912)) (q (w 0xb0c444886b0b06 0x24cc5ea42c3855e 0x1f1c38e8a8f059a 0x219c25483390fa2) (w 0x18bc15782c31caa 0xb0424482a515de 0x17fc55e85170b16 0xbfc02389f909d2)))) (q (q (q (w 0x862161c07d14fa 0x268a2dec1a10346 0x40c6f28d5b02ae 0x26cc3e8873f0f16) (w 0x1c744d846af8f8e 0xec40b08b529267 0x164468b4abd976a 0x226c19c8bb71aa6)) (q (w 0x25c435682af157a 0x3342448aff0c7a 0x138c2fd82a50b7a 0x5841d8459185fe) (w 0x345c39a83211ab6 0xabc06684891046 0x26c436484a89047 0x160c41180f50d5e))) (q (q (w 0x2bbc494859112ce 0x12242fd82a509c6 0x1f453e82ff03de 0x11c16180cd0b16) (w 0x145c35784a881eb 0xb0c06680f50b23 0xb3207ac0470912 0x13a443e42c38352)) (q (w 0x1abe2748888859b 0xbfc4d082cd197e 0x24a607a807d14fa 0xabc08186351aa9) (w 0x2bbe2718964957b 0x33407a84a71579 0x171a55ec0471252 0x1a243548af78d36)))))) (q (q (q (q (q (w 0xbfc55e8aef0bea 0x164407a807d14fa 0x11c2448929019a 0x1646274888681eb) (w 0x17d6081816f0f61 0x29f62a68929819a 0x24a214cc18b0531 0xcf44b78abd8a9e)) (q (w 0x11c07a84e9110e 0xf846e0407d80fa 0xf7c43240f587ca 0x219653d896c867b) (w 0x14bc25283e31cf9 0x36244144b058a12 0x268a59dc10d0a9e 0xa042874b4f9a12))) (q (q (w 0x7841f28b708a1f 0x2e461578d5696b7 0x8da5dbccfd1145 0x2bd45db4bdf8c4a) (w 0x12244d187d5142a 0x24be1b1892e976f 0x280a5f0c1451995 0x303e1a58ae11cbe)) (q (w 0x303c0448e5f13f9 0x11a60fc5f10c3a 0x2eda621c9f914f6 0xa644ca854d021a) (w 0x153c6594299919a 0x228c0698bb78a32 0x310c48d89dd0532 0x11c0f7888513f2)))) (q (q (q (w 0x157c6ee429980fa 0x15642ae8e889897 0xe3c49987dc98b7 0x3346dc89a3169e) (w 0x26c21c7c103055e 0xda4534876b0656 0x2c7439b8d6106c6 0x61c671854b1376)) (q (w 0x11c4a082989267 0x329e19a89b09917 0x316c24281291d2d 0x25b449b813b0322) (w 0x1da2094c5090a86 0xdd41bd8a69194e 0x14844dd873710aa 0x4a4451816319c2))) (q (q (w 0x33449b86c50136 0x90c114409b8206 0x28f41318145061a 0x1e2c38e82eb1362) (w 0x268c5d98b4f0fba 0xabc081809b1b72 0xa64066807d0d8a 0x4a6645891b008e)) (q (w 0x51628c817b1639 0x6141b080590759 0x153c6dc8b4f02c2 0x40c0a288a306ae) (w 0x322c48d8129055e 0x11c2448299019a 0x1f243c1405980fa 0x67c570811080fb))))) (q (q (q (q (w 0x8a60868b4e8253 0x47a14cc4e910fd 0x370c35944858e6a 0x1cbe07e872e8a43) (w 0x24ca3e4c54314f1 0xe3c06684a70912 0x2504621438f8206 0x6845d44855808e)) (q (w 0x2ea419082c29267 0x1c7433a867303d6 0x219c72a8af50fa2 0xabc160848916ee) (w 0x9dc08a42c38ce6 0x11b41d883af0cae 0xa9461d857102c2 0x146457a8a150fd2))) (q (q (w 0xb0424488671caa 0x15c62a6886b008e 0x2cc205806f1bad 0x9dc0a5814d152e) (w 0xea41d886570226 0x2ce1e282a508ea 0x14246e2861102fa 0x15c41ab86dd0db6)) (q (w 0x19e416182cd0b06 0x1aa444486730cee 0x13a443885ff0f8a 0x11c24484b90532) (w 0x1a1c0f789dd1d1a 0x17fc10e411393f2 0x28f40e9805b0352 0x1cfc38e82eb0242)))) (q (q (q (w 0x122425f87dd0f16 0x52e08182af019a 0x229c10ec5ff0f89 0x52c10e80808587) (w 0x18c437545718972 0x28f419082430dba 0x2bac38e88471362 0x142428585150fba)) (q (w 0x2d3c5d984bf06ee 0xabc06684890a9a 0x1b7438e84708a17 0x2ecc25f85090fba) (w 0x1f2375c0cd0912 0xd844dd8de50ade 0x1a6c37585430dfa 0x33434384890d72))) (q (q (w 0x211c099831880fb 0x19ec35585eb0267 0x12fc375891515d6 0x1f448f854d0a16) (w 0x129c2b882ff1a6a 0x2dde0f786870912 0x11c089855f0295 0x138c10e89708297)) (q (w 0x11c0898b770296 0x8762af86ea8297 0x2ddc621c4e31221 0x11c0a582ff0226) (w 0x52e274886c8227 0xf2c5bbca8f0479 0x1d64165869f0eea 0x316e15781b10b06))))))) (q (q (q (q (q (q (w 0x19a0ddc1af0375 0x1d64104823d0f96 0x76c15781b1046a 0x2d6e0878b5a80cf) (w 0x21a2645c26d0499 0xdfc5a74ca786ae 0x1534157810d1967 0x2dc2666c9f91997)) (q (w 0x172c2e481d307be 0xd842a1822899af 0x21fc32286fb158a 0xd5c4fd8dc50d36) (w 0x1ae434382c11caa 0x1d7c5bb4229855e 0x6c42cd88010fee 0x11925bbc2af0b06))) (q (q (w 0x21ac43e8d05134e 0x14bc35c88690d36 0x21a6343835713f6 0x184406a8b770451) (w 0x21a434383571452 0x8a625c82c11caa 0x363266fc5f90f89 0x21b267ec3610a86)) (q (w 0xc840f542298452 0x1c746ea82c910fa 0x82a680c2af0d72 0x12a428489fb073a) (w 0x1a1c2448d010fa2 0x337e66f869b10d6 0x333408988890452 0x269c32386fa8453)))) (q (q (q (w 0xd5c44f888b022a 0x8a2666c6b906aa 0x119c531422989d2 0x2b42680c6b90df6) (w 0x1a1c41c42298452 0x1522684c2f51073 0x34243398d0b83d6 0x13a443782f506a2)) (q (w 0x2cd2684c2290226 0x345e1a8881b0afa 0x23c268fc5090499 0x8a46848d23840e) (w 0x34c5388af48453 0x2cf60c28b3c94e3 0xeb41b0812f1169 0x195c317863d022a))) (q (q (w 0x2cf442882a90906 0x2bac3c5873f108e 0x22b408189a30fba 0x4ca097c5e90a9a) (w 0x268c33d86ab15d6 0x153434381030dd6 0x35ac14f86588267 0x161c51d85a70806)) (q (w 0x22d62f486870c3a 0x15341148929025d 0x4ce09988d69a13 0x44c11485e91a12) (w 0x34be0a2888e9a13 0x34262f488931a11 0x63439f8b3d10a1 0x36ec4d1888f0fba))))) (q (q (q (q (w 0x24a469ac1610206 0x17a444981331a12 0x4ce2a682290226 0x12ac0f9859311c5) (w 0x1c7450a8121147a 0x1f5457586670e7e 0x268c6d086ab0fba 0x122408182af0dd6)) (q (w 0xa4c1d64593819a 0x227c42e88c506ae 0x61428586bd06c2 0x1bac44a814502c2) (w 0x12240818db9094e 0x365a149c0cd0a9a 0x120c32c4667830a 0x225653e822890bb))) (q (q (w 0x38aa494c5f91125 0x21442df82a90906 0x1cd43318b3d0bf2 0x40c0ed82d31b42) (w 0x1f6441688d714fb 0x24a447e81031346 0x22542a68d098912 0x4ce11481130266)) (q (w 0xb0434388b50b25 0x20441e384aa9aa7 0x28f43be8a691502 0x259408188118362) (w 0xb0424484e3116a 0x355625385b1019a 0x18d453481b11479 0x40c6f28d578f06)))) (q (q (q (w 0x12244084d59819a 0x3552408c103019a 0x28f26a9cd530aae 0x21cc2c3861d11d2) (w 0x355627188e091d3 0x7cc0904d539aa6 0x36843ee8a3d0e7e 0x40c15789a310e6)) (q (w 0x268a6b7c0cd0912 0x74c5d84bff97fe 0x122c39a4d8787be 0x6ac0f9876b0242) (w 0xddc1be82eb147a 0xabc6ac863510e6 0x35bc06684890206 0x3344b38c5b0917))) (q (q (w 0x35546a984e3094e 0x363619082ce9aa7 0x17a4271889311f1 0x138c49488f89b93) (w 0x8a408981331aa6 0x169c1aa8d6a8267 0x29f26a9c1eb1476 0x122447e81031012)) (q (w 0xd4468548098a9a 0x19cc4048a7d85ea 0x4cc11481130d3a 0x2d42fa4809912a) (w 0x202446b83511a7a 0x8a4089854d112a 0x1ec2404c1330cf2 0x225607e855f02c6)))))) (q (q (q (q (q (w 0x8a434381030439 0x152210ec1330ce6 0x1ac2685c2f506a2 0x34f428480b50abe) (w 0x375647c835114ba 0x3752659c55f1965 0x8a433c867309c6 0x4ce10e88090266)) (q (w 0x1cf45408be31ab5 0x25f40d88a3d0efa 0x1224081859300fa 0x208210ec0cd0d0e) (w 0x1f443e6871d0ffa 0x17d62a785f49013 0x1f25f1cabd0451 0xd4469e4dd58206))) (q (q (w 0x375e33f86b9120e 0x269c02d846d1191 0x119409185730742 0x1f9c59e885102de) (w 0x14bc3ee89b30e7e 0x22b45948d35097e 0x12e417a89070a9e 0x1b6c081856d0912)) (q (w 0x375c34386dd0a12 0xe863438bad016a 0xe84089854f1a11 0x2326114813317c6) (w 0x23241ab83511651 0x142409848c98452 0x17d2098c68713f6 0x224a464c2291192)))) (q (q (q (w 0x24a446b4bad8be6 0x23260898be31192 0x1a6c55e8a7d120d 0x8a408988c90ce6) (w 0x298c2e348c98266 0x164e34385930a86 0x2ec40ab83df16dd 0x298c0e981db130e)) (q (w 0x35bc31a854305d6 0x35641b085930b16 0x4cc08182af094e 0x44c11480cd1192) (w 0x241c17a8d168b27 0x329a494c8d512e2 0xf943f14ca78d0e 0xf2c47e89b5151e))) (q (q (w 0x1cd42298559078e 0x2dbc6dc8e971b92 0x223c59481630e9e 0x129c47c88fb194e) (w 0x29fc63f4d098d72 0x24a468482f506a2 0x2eb448349298d0e 0x58c2a18dba9a13)) (q (w 0x329c4d3888f14c6 0x35be35c88f9115a 0x24a46848d05175a 0x232409982290226) (w 0x355c17545938b26 0x164a5d6c103055e 0x164e464813315ee 0x12a4284847113f5))))) (q (q (q (q (w 0x285453486870912 0x31c0b1811f0e6e 0x1ae407e8ca7111a 0x2e8c68b447191c2) (w 0x235c17a8a050afa 0x23bc45488e108e2 0x44c09988c90b26 0x184441041138452)) (q (w 0x1f5436f871d1356 0x2ecc25f85090fba 0x18bc18c41338912 0xb3c45588208453) (w 0x44c5f18c428b27 0x2eb2089c1131a46 0x76c6918821819a 0x2bac4238c409153))) (q (q (w 0x2202455c54d1346 0x13a4455898f1baa 0xbd463f48c98226 0x22ac4c788c911fe) (w 0x22ae0898917118e 0x44c27481031101 0x317c51e48ab9156 0x1cd43ba87830242)) (q (w 0x239c1578e1b0f66 0x334302860705fe 0x22ac27189689193 0xb9437a48ab8226) (w 0x201442184bf0b7e 0x2e3c68942e58faa 0x14241a88a150cf2 0x181469288ff14ba)))) (q (q (q (w 0x2e3e33984890c0e 0x28c444080b50be9 0x23fc1a88b8f05ea 0x12242a682e51a4a) (w 0x263c30286030c0e 0xb9634e897f0d36 0x25a427387291101 0x22ac34d898f05ca)) (q (w 0x44c3038603122e 0xb9631d85cc8227 0x144394c3dd0815 0x6ec16548ab8006) (w 0x175409788fc8377 0x22d2097c54d1a6a 0x224c34386a905fe 0x23f40ed8706916b))) (q (q (w 0x268c3ee878b116a 0x4bc47d81030a9a 0xc0443782ff11ae 0x174c44986870d52) (w 0x233a097c1131996 0x17546e2887f08b2 0x39541ab886913f6 0x372c435888919be)) (q (w 0x1a1c36284b910da 0x269a434c1130ba6 0x2af443448b58c4a 0x1aa417f8301025e) (w 0x44c2e988930d0e 0x31c66683a0971f 0x1aa448382ff11ae 0x174c44988fd0d0e))))))))) (q (q (q (q (q (q (q (q (w 0x333409843a18226 0x40c1d08db902f6 0x174c44989070a9e 0xaa442e41318226) (w 0x214409885d513be 0x268c3ee873f167a 0x2e3c46b81030a9e 0xbfc180812f10d2)) (q (w 0x1a1c36288930d52 0x2b44097c1130ba6 0x16542554131957a 0x1f5438e8a15147a) (w 0x122408189a30fba 0x4c46914301819a 0x155c408412f825e 0x4c66aa84a70602))) (q (q (w 0xe8609884a70915 0x2394471810311d1 0x6e406681310742 0x129c17f889313f2) (w 0x174c343812f0d52 0x17546aa41318226 0x129c24581b88743 0x4c44fc83a11aaa)) (q (w 0x4bc35482ff1126 0x4c608985d30d0e 0x28f4245cb4d0241 0x33441081b103f6) (w 0x129c17f81031252 0x174c343812f0d52 0x20462c581310226 0x11c6477847111ad)))) (q (q (q (w 0x208443981f51479 0x129c0fac0cd0206 0x4c4238881110a3 0x1aa444982ff13f2) (w 0x44c09785d30d0e 0x23ec6828d6e90d3 0x11c44088869120e 0x1aa417f889313f2)) (q (w 0x44c2e98687025e 0x4be0978c430262 0x742098c69d0531 0xea410c8dd906aa) (w 0x2d3c6d0836103a6 0x2cc25244718912 0xd5c36e85091b8a 0x122425c8af510ce))) (q (q (w 0x26cc08684be8167 0x22242a680b30f8e 0x19cc343848909d2 0x1a7434d86790cee) (w 0x17542e989dd0296 0x2ce09781130262 0x28d2408c3f910dd 0x52c0598811024e)) (q (w 0x12842b681310baa 0x27e409781130972 0xd541a88d6a8167 0x18740f58a3b0b4e) (w 0x19d4339868710fa 0x49e2e981ef09d2 0x4c630e82a5073d 0x52c274867510fa))))) (q (q (q (q (w 0x4bc08985d3024e 0xfe468540b38166 0x12842b6829311fa 0x36dc08b86870972) (w 0x138c4b341278d3a 0x4bc34e8127073f 0xc02093c58b0166 0xbfc47788d70abe)) (q (w 0x235a408c69b05ea 0x1a1c4778d0b0526 0x1bd2434c69d0d36 0xea41b087070b6e) (w 0x395469745b786ae 0x1224238865f0b6e 0x1f743c581170ba6 0x15344d18aeb108e))) (q (q (w 0x241c2c582a50206 0x15b4434857107f2 0x45c34d84b90942 0x49c2ea88110b16) (w 0x11c6089812f0166 0x16de180855f0b8d 0x296c51c857d07f1 0x16dc0dc857d86a2)) (q (w 0x175440884710742 0x174c25c84a1024e 0x45c097869b0226 0x388447e41278166) (w 0x36dc33986870526 0x1a744b9839f0d3a 0x23ec4ef8d528527 0x174c34386c503ea)))) (q (q (q (w 0xbd425386750ce6 0x34946d741f585fe 0xbac37385b90b66 0xabc37586351bca) (w 0x23bc46b8103019a 0x122417a82ff03ea 0x129c34d86730d0e 0x5ec6dd41f58526)) (q (w 0x6e4483861b0a9a 0x29f434d867311f6 0xe7e42881ef0ce6 0x16e41d5816116dd) (w 0x3794175832106c2 0xabc31a88730592 0xa4c25380cd0206 0x4bc059812703ea))) (q (q (w 0x388446b42938226 0x23ea1d0c67311c6 0x12841d081310afa 0x19d408985d30972) (w 0x7d41cf8293022e 0x4bc08980b3024e 0x49e12781cc8167 0x2442098c0b315a1)) (q (w 0x7d647884e30a16 0xa4e0f782070609 0xa4c46c82f903e9 0x1a6c48f84a70d0e) (w 0x40c08b869d122a 0x7d609780b30262 0x1a7448a84a71151 0x4be098812f0166)))))) (q (q (q (q (q (w 0x81c488857111e1 0x23640fa813109c6 0x2322059c0b3025e 0x224c097c8ff0206) (w 0x4c6244869d16c2 0x4be24482f5025d 0xfe4152882311fd 0x12e42ea88e709c6)) (q (w 0x13a444086050c0e 0x334a0fac9170942 0x1e0c3ea82eb0b72 0x40c24482af1a4a) (w 0x81c71088fe840f 0x1aa433981f512ea 0x2204098897f025e 0x181c302891709d2))) (q (q (w 0x1a1c08985d30166 0x1b6c3268cd68167 0x1da46f886bd0b02 0xeb438882c71456) (w 0x354060871d1356 0xd841bb837d03b2 0x368409987dd0faa 0x12242a689a3169e)) (q (w 0x28a2089c1b1055e 0x195a097cda9116a 0xf8c51581318c76 0x233435d86bd104e) (w 0x265408681128267 0x228c1ab818b025e 0xabc466848914e2 0x23ac17989030362)))) (q (q (q (w 0x221425389f900b2 0x33ec1b08d448227 0x209c2a6852f169e 0x335c31c863b132a) (w 0x7d65d383570912 0x209c1f1863b0c9d 0x62c08681f4840f 0xabc2448a711146)) (q (w 0x27d433682f31206 0xbcc48181b10226 0x44e02c88eb110a 0x1ae46d48cfd1791) (w 0x2cc2f2811283eb 0x340a089c0b31306 0x169c1e88d6b0266 0x161c347861d0b4a))) (q (q (w 0x13ec41342938bbe 0x45451489fb0886 0x298c6d38d010c8e 0x1a3c4668d05134e) (w 0xe860868cb2873f 0x25e41cf83f9932a 0x240c15789830226 0x44e059888505e6)) (q (w 0xfe21d0c2af0741 0xabc4c181130d42 0x2cc44282f31206 0x43c0ec8da08227) (w 0xe8422c899487f3 0xabc53888a31542 0x260c46688850912 0x16447581b10166))))) (q (q (q (q (w 0x195a238c1130166 0x28ac27f83a904ee 0x15cc33f846d0bca 0x26cc05a87e705b6) (w 0x233408689a31766 0x584284854f06a2 0xd4440d8233166a 0x1642388a511206)) (q (w 0x44c0598983119a 0xe7a238c9f90b16 0xb04149439f8d42 0x260c238897900b2) (w 0x38c17042938166 0xf446e840e38316 0x38c30e868f0b4a 0x177c149890306a2))) (q (q (w 0x44c46688850942 0x260c23889790b0e 0x2eca149c56d0166 0xeac05a826d1a3e) (w 0x240c1a88e0d05c2 0x23342af810d0742 0x6541cf89950d1e 0x25e4149888512da)) (q (w 0x44c059898308e2 0x103420885208227 0xa4e06a81990dd2 0x18e46d488b50ca1) (w 0xe844ca82e188b2 0x260c46681130ba6 0x122467741138166 0xbcc07184119146)))) (q (q (q (w 0x240c44289f9119a 0x932089c0b30226 0x84c1478d510336 0x1c020cdc68f075a) (w 0x1aec51583d113fa 0x2d2a126c5a70b4a 0x19ec126428f8d1e 0x187434781eb0112)) (q (w 0x11c63238da6849b 0x44a285c6470b95 0x19a089c0b31312 0x316c5ad8c590182) (w 0x240c3ac82af03b6 0x23ac442848905e6 0x1c62033c98900b2 0x26cc32b85218fce))) (q (q (w 0x4341c489a304ee 0x14241d4896d0a9a 0x2cd45158161032a 0x29444818233184e) (w 0x221437280670742 0x9344bc898900b2 0x204c11e4067919a 0x1e1c4d5875d105a)) (q (w 0xabc0d885830f06 0xabc0ed8da50ae3 0x221417989030afb 0x25e44c4805911d6) (w 0x186e466824d0b6f 0x15f4481854918fd 0x25e403389950c36 0x16447588cd049a))))))) (q (q (q (q (q (q (w 0x17bc2db40679312 0x15f4475454980ce 0x17bc4bc898900b2 0x1224678457d80ce) (w 0x228c0ca850912da 0x240c0718c27166a 0x17bc2a4857d14a2 0x164466888500ce)) (q (w 0x153c4fc40679312 0x25e2071c10d1b42 0x174c46685d5049a 0xa9455084108a93) (w 0x23ac4ee888513f2 0x2cc08980670a92 0xabc46982c880cf 0x38a208c0d303b6))) (q (q (w 0x23ac24481db055e 0x240c4c4811300b2 0x38e059806706a2 0xc84089841113b9) (w 0xd4448183571146 0x2962208c0b300ce 0x23342ea89791456 0x2edc4b6457d8ba6)) (q (w 0x15f44758af9032a 0x38c20883a1132a 0x45444283450226 0xd5c45180d3119a) (w 0x2cc03383511206 0x6442fa896c80cf 0x44e44a88a281c7 0x1cfc33340e381c6)))) (q (q (q (w 0x33407144118fa2 0xb040f7830881c7 0x19c08b80b30afb 0xeac1b08d588b6f) (w 0x38e49b898901c6 0xb864ca85e505c1 0x233403385b701c6 0x26a071c0b31306)) (q (w 0x66a2dbc9890a9a 0x5843ea8361142a 0x36e44d18b4f12f2 0x40c15785b70602) (w 0x16406688cd0912 0x16c0a0419b9312 0x40c2db830117fe 0x66c4c48059019a))) (q (q (w 0x26a0a0c0670166 0x25e4180809b8a9e 0x1640a08995073e 0x262403380e311d6) (w 0x13aa071c0b31306 0x17945d38133152a 0x12e42508e7b0267 0x4cc0894141822e)) (q (w 0x50408b84b90942 0x240c4c180b300ce 0x233417080b301c6 0xa1a071c0b31306) (w 0x2ca444a41138206 0x4ce1a883571146 0x50603380b301c6 0x4541aa89a708e1))))) (q (q (q (q (w 0x66c0a089948337 0x2cc4c188cd01c6 0x506347897881c7 0x240c143c1db1041) (w 0x2cc49b898900ce 0x268c11787dc85c3 0x8be0ed80670206 0x9321cfce0f1cf5)) (q (w 0x157c117424d8bde 0x39ec68384ea845f 0x1ac408b84b90942 0x39fa238ca050a12) (w 0x1f1a1cfc543073e 0x16de25487d11b9e 0xbb43c481630c11 0x16dc31786ff06c2))) (q (q (w 0x153c4b68d071146 0x12242388543073e 0x28142848549022e 0x8bc4ca81db0206) (w 0x8be03380b305c2 0x16cc3478d3b0db9 0x36844bc85090faa 0xabc1808bb31346)) (q (w 0x16406684890206 0x157c03380b31312 0x240c178811285c3 0x23ac03386c505c2) (w 0x502089c0b3045e 0x26c08186eb0602 0x295a04dc98900b2 0x1ae404d890305e2)))) (q (q (q (w 0x8bc4758113132a 0x44e07180b300ce 0xa1a099c13300cd 0x19c07189371312) (w 0x2cc08983511206 0x4ce059813281c7 0x4cc4ca86b90135 0x2cc1a8890300ce)) (q (w 0x2cc08980e311d6 0x26e07e8c9880cf 0x5843c640e38a12 0x181469288fe8227) (w 0x2d3416741338c0e 0x8be0448a2a8283 0x246a143c3ed05c9 0x142a033c0670166))) (q (q (w 0x2ce35082371642 0x4c2170c3d10c51 0xc145b0413188ea 0x37145fe42e589d2) (w 0x21ac31e863b046e 0x371433d877e8603 0x4421cfc6df0db6 0x1aec36a882707da)) (q (w 0x14bc1034471919a 0x42c14942078dbe 0x32645bf83730182 0x1b7428481751876) (w 0x122418083190cf6 0x153444084a70b62 0x21ec0338a1110ce 0xe7a085c4e909c6)))))) (q (q (q (q (q (w 0x2844433810b0c4a 0x13a4271886f10f6 0x14bc36e410b80ce 0x8dc41386bd0527) (w 0x29ac466863d0c76 0xe7e33984708603 0x1cc5828ac30fa1 0xfb413d826b0556)) (q (w 0xf8c4138657050e 0xc041cf86dd0a5e 0x81c535838b0c4a 0x122450888a314d6) (w 0x240c44289f900ce 0x31b443240738216 0x1b7427d8dbf104e 0x1ae45e486a10c72))) (q (q (w 0x1cc1728903132a 0x8da039c0670716 0xc6431e863b084e 0x189433d86bb0d7a) (w 0x38c36e410b8c46 0x19c0c384890216 0xc643178c6881c7 0x1b6c284867b0d56)) (q (w 0x15340c380e30dbe 0x393c62540e380ce 0x19c08b84e301c6 0x240c0668c4a81c7) (w 0xb92071c06701c6 0x2c72103c0670716 0x1b7428480fd02da 0x240c4ca80cd0d72)))) (q (q (q (w 0x122403980e3040e 0xb944bc407380ce 0x19c1c5807301c7 0x1cf439740738bca) (w 0x6c406682cf0efa 0x312c03342ab80ce 0x81e2f2820685cb 0x104180c9f51109)) (q (w 0x240c15581f5132a 0x38c1908067040e 0x1794033838b00e6 0xfd4138883e80e7) (w 0x18e46d484b50b96 0x19ac09b850681c7 0x18ec67941378cde 0x26541d08a5083eb))) (q (q (w 0x9ac32842078d0e 0x19b407182068557 0x1ce2f280730cd2 0x20a2071c4e90609) (w 0x81e2ea82af0ae2 0x17e43e28a350609 0x17542b88dec873f 0x17545bb447186da)) (q (w 0x38e07186a88a0f 0x3902285c4730ae5 0x190c32745498baa 0xaae13982aa8b67) (w 0x13a418287c51111 0x17e4033838b043a 0xe2c57b80e2843b 0x8742fc868700ce))))) (q (q (q (q (w 0x28b45b1421d8742 0x17d61b68ab3072a 0x241c2af8d8b1911 0x87447e81db073e) (w 0x87603980670716 0x240c4bc82071305 0x1ce0338073043a 0x100c103c2490cb1)) (q (w 0x169a10ec9230b4e 0x19d40f58923049e 0x17b430e868f0ce6 0x17b410e8a3a873f) (w 0x19c1c580e2843b 0x1cc2f6868f073e 0x248c10385a681c7 0x1b6c297867b07c6))) (q (q (w 0x17bc30e868f0dbe 0xf8c2d98826840f 0x19ec648853d0a5e 0x81c1af8ae11246) (w 0x17bc466861d0d1e 0x34c1968874840f 0x1cc03382071146 0xcf2039c0e31206)) (q (w 0x29ec03340e383a6 0x138c47088d7040f 0x1732039c07311d6 0xf7c557862f03a6) (w 0x275456e8b630de6 0x1f443e3878b1366 0x240a19ec36d0a9a 0x32e2103c96d040e)))) (q (q (q (w 0x13a46ba435f8bb6 0x12a44098e188c0b 0x26ac5f6899b0c1e 0x26d44d98a8f142a) (w 0x12241c987930f2a 0x2bb425f46078b06 0x186e02f81228c13 0x27e2314cd770e69)) (q (w 0x6ac163463b82da 0x191e12b81508357 0x2c60588505093d 0x14a2282c6871b31) (w 0x179414345298bde 0x19be2ea8ae2850f 0x296a2d1c6970b45 0x1a3c5d446a985ea))) (q (q (w 0x1b9e0d389328dab 0x24aa0fac5e503e9 0x123c65546eb8772 0x35e25380d68e0f) (w 0x1ba21dac3b50cf9 0xbc4738467d876e 0x9fe07e827e8dd3 0x301a133c2f704cd)) (q (w 0x178c08542f794fe 0x1c6629188b08217 0x3d23bfc3b70f45 0x3ec50340f5876e) (w 0xd625880348f47 0x3532258c5d51005 0xddc218480385e2 0x8f60d8823c8863)))))))) (q (q (q (q (q (w 0x872359c3b70d65 0x179c094421d8d12 0x1bae37589ea8253 0x294a3f1c7bf0fc5) (w 0x852408c69306ba 0x1a3c37342158b46 0x15c62ea85708b47 0x1aca2d6c0fd0b59)) (q (w 0xd5c40646b39882 0x203634e8d188dcf 0x44440dc5091639 0x40c4b883ed030e) (w 0x1abc41284e31016 0x19c34384891216 0xd742f488d50d3a 0x22240818145114e))) (q (q (w 0x1224271897109d2 0x208e4558b1a9043 0x11d41f688cf050e 0x1ae42f18bc90ad6) (w 0x1a1c36e84fb0a0a 0x359a282c6b91792 0x2b34138826d160e 0x2c0c6d481a70a0a)) (q (w 0x1284282c5e30c72 0x208440684e30972 0x19f41e48e969043 0x74c01b8afb0efe) (w 0xf7c4da8bb117ae 0x2dbc2a585450e6a 0x22240c38c3d0e9e 0x263c27184e912e2)))) (q (q (q (w 0x177434e85b100ce 0x161c58188210b0e 0x206c6bc43c99042 0xf261e480729037) (w 0x2a3c1f283cb0fc5 0x2dbc74b8397136a 0x61c2a287370e6a 0x17542448c3d19c6)) (q (w 0x1abc03385c70206 0x142470947e392fa 0x171c0c38b1d028a 0x1f8c03384890206) (w 0x129c4c388ef0d5e 0x208651980668fc7 0x367453182771035 0x231461e81870a86))) (q (q (w 0x19c343848912ce 0x206e08186b90d36 0x1cd453189b51709 0x19c61e8ce30a86) (w 0x18bc6ce48518206 0x122435885b70a86 0x144a2dbc1db0206 0x298444d8d9f0796)) (q (w 0x17542db8509167e 0x1ae403384890b06 0x1a6c0ed885112d2 0x367432085328a27) (w 0x230c35c86b10a86 0x14ce34d81db10a2 0x5e46dc8543109d 0x1b7453083491136))))) (q (q (q (q (w 0x144c4b285330a12 0x1a1c40d81db10a2 0x1a6c25380670716 0x1f1a289c4e30d72) (w 0x219a299c7d11bfa 0x16de284851914c2 0x19c24485330951 0x144c4fc86b90b6e)) (q (w 0x21b44108d548a27 0x1cc1e487e30a26 0xdac6f543c989d2 0x14ce225867c8a27) (w 0x4c2358c61d1a71 0x11d41f682871046 0x17a4412890b1b7a 0x1c023f1c80d09c6))) (q (q (w 0xd7c35d881b87a2 0x187435881f51976 0x17a434e8687197a 0x9bc11b48218b0e) (w 0x1812137c6590c9e 0x3584224890b104a 0x12ac43383cb0e26 0x22042448a170952)) (q (w 0x208443e460580ce 0xcf408781070c0a 0x138c274887b0dde 0x19c25384890bd2) (w 0xad41898ac6867b 0x6cc0d687110ed2 0x9ec30886071612 0x18bc31986570c9e)))) (q (q (q (w 0x1bbc08781070622 0x76c033836d0a9a 0x11d443d85d50b06 0x21fc440887d1aea) (w 0x17e4485882509d2 0x285c4fc410789c6 0x129c083831190ce 0xb9419e84e900ce)) (q (w 0x9ba083c0730792 0x9be33d84751b36 0x209436d80891aea 0x21ac343835d1216) (w 0xc4e30e85f909d2 0x19c27481070622 0x41e03983c905ca 0xf2408382e50295))) (q (q (w 0x28f447f8762820f 0x129c2ec8595101e 0x4a44504311878e 0x14241888855118e) (w 0x12240a28e97163a 0x15142a585b103de 0x61c5b783df187a 0x19c671873714d2)) (w 0x1298206 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,959366236432547868),(19,7674638256168252850309),(22,98967322140813),(24,125359158239381),(26,547233879010451197975512285317),(32,572010483352567861),(33,8412530502476195242009),(35,6235476935654773530676),(38,170982581968993),(41,572025878662660121),(43,1117016417478754461),(44,9150346227178059522133),(51,139094060081216),(57,1139509673046237269),(61,2988723844902211919876),(62,5172640921850265691746514195652630),(64,139652338819167),(65,1067447680156934276),(66,190836766530165752116707871095239238257729245104578582),(67,188022998622293),(68,139103590383803),(69,1148544912331382946),(70,4422080338314117699579800034803847),(71,869295894963937341),(77,29319919527919614859411481),(85,12544200348019135275027),(87,12081062043),(88,117661972979867),(89,631419546256495266526410383522),(94,125909249728676),(107,15717068780756244143063044),(109,207993875794555023565875363844),(113,1044962114592628775),(122,262474421489161483201370275844),(131,9335173989969064271892),(133,9335183041708607463521),(136,5132058769976236350548959324242082),(137,869298093987192865),(138,1139516821281816738),(140,8701468188776658409987367395074069),(141,11474018942780788867080),(147,851279296895164548),(148,2821379146009313584620188966832594677984862228),(150,47522051017481406482645613344060481540),(151,77078356151939222545596578),(152,127558852665520),(153,229260254863442),(155,9039904516195933970589),(156,37887460549781589250162963966414004372),(158,262463237744553761983627837444),(160,1265544484197007380),(161,11806335077677747380245),(162,29319587441458402151284756),(163,1099008066954502340),(165,136900472274968),(172,10330604557878713065492),(174,17614096561584327188230061121174118446),(184,9408974512256620175567),(185,85771571437601),(187,12756621794396488380232261203211294086308439578567168297181208),(190,267426484283635825972804730948),(199,37782068178760806374227988),(204,15089819494550180372486),(205,9408979015304142626978),(206,12544348973408069525524),(207,1108012515215138985),(213,11363464594523139973161),(220,136901278040116),(221,3457034754751937715054166334824410208079593478),(223,9335097462319832473769),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(235,3300654586388159879863221498903696558469988356),(238,89464348038143194538647559),(241,10847144907794660253702),(245,139105000005820),(246,126455515504774),(250,135255434215631),(254,1860056471602470934),(257,10921215611965601529864),(259,9335169517162003619925),(261,77078356160925530878091426),(262,14093884496543492988990),(264,77078356084381928794693794),(266,139102516584605),(267,76473118411300978417803400),(270,9187541524128665600168),(271,6378295560268980797804414578466098152178256822181809378099225),(276,9187523510829667180641),(279,9335083931727190958242),(280,1391648023146627120),(281,73752887558569537844977832),(282,4685936921012739637289),(283,102266259734690),(286,886454532439467931273647169540),(290,15385147558008279416877),(294,1139536612759666850),(301,3300654586387247149148136466597773983977881604),(304,108202661339683947062591529),(307,9335083925128846000281),(308,257522661627167870579594543129),(311,5132071146958777556108103080386722),(319,3209967671400791711748),(322,139103590449316),(323,15503843494),(326,32038895664264827462058000),(327,1139538264443338916),(329,9335178535358992711837),(332,136904633532440),(334,1787965337627713540),(341,129757942767783),(351,102266662445202),(353,76473745397929253295603740),(358,136904499298328),(361,1860038328989302806),(363,846777897163456660),(368,9335151507164830122189),(370,9334624506284169437204),(371,1396172513494843433),(379,73751411801025943365296276),(384,16643784728),(391,170428396429350),(393,9335174023510477742104),(396,9187550532977523703905),(397,37783433354935644885319712),(398,1639378441399271473),(402,15827729787694776238094),(413,262462633392378466706752110620),(415,1860056471401144342),(428,851279847053607069),(429,140204712566957),(431,1099008066954502308),(434,1071984268623061157),(451,2150190453584401461496005454520324),(455,32040113279997873970651161),(459,126034354081518715711144013),(463,9335174033409303806120),(464,69824827531317),(473,80273342496835),(474,3689691126247949647876),(477,216060880781411),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(486,1459212463857246212),(487,1459221259950268420),(494,1026937276964839556),(497,16644784337),(499,38388006895683750760792096),(500,1468229558850871302),(504,1071984270166909094),(505,8043748802220791185540),(508,3468379744108309454855),(512,77078319204407881946759340),(519,9408947485158948569250),(520,12581116329975435395089),(521,15053020595190753755202),(523,923326993851793540),(525,1932073379146440726),(526,932334193106534532),(528,4612122914324849532953),(529,986377388634980484),(530,1148555359906750654),(531,119860593524899),(536,572017632392921147),(542,130857454641328),(546,1589822351347335190),(556,1148544911525945506),(557,8781695134059420057773),(558,140201759989950),(559,9372008966515296960686),(561,77078245480481431196590214),(562,77078356160942575187574974),(565,16644743254),(568,38387195256953956435664937),(578,1855500640340590612),(581,1391626030229389320),(585,11363649242107861958661),(586,14757800630218742456338),(591,981902380739747986),(593,563003285574426649),(595,67),(600,33249260523574189116170278),(601,73753035317191154666340501),(602,9408911461862038323398),(610,1400671166997774358),(611,1585320401323024416),(614,14294892568),(616,1860038328989302809),(633,1531276106215890964),(634,1144020420103487504),(635,12986944727088527310875),(636,19647332181193240051105800),(639,9335178503470605254818),(642,42374274431837880764352452025673785525),(643,3984960646211776618500),(645,7140240105511707292688831318589456),(647,314470018906806646047871598609),(649,31435871731117794966118438),(656,15201058422391413899296),(658,760197116113141744529767091243146367104354819248562176025),(659,136894969708568),(660,15369609380),(665,3763500621640436334596),(676,13134568225872583925796),(681,11327819770384600176577520075467604650978518966293),(696,11474338740140002156585),(699,106389051217826614702506001),(702,1116994422614433833),(706,1148557009912430780),(708,15436906723),(712,138555176222744),(713,59156893421050835694568873673198174228),(715,126035128835760413234176053),(716,1927609368179474524),(721,139103590228131),(724,1062977070777794724),(726,436899747228958745),(727,5172640922157994983524606187921570),(729,1062977069368598703),(731,626473224420534288581149761560),(733,38387896242242555199627289),(734,1044936280432255139),(737,616568497283720817802066059390),(738,4611978786491584528416),(739,139654687866976),(742,1071984270166769830),(744,906280312266797303404293373993),(762,4685896368825353682976),(772,1400671166997872662),(773,12987079838376689066064),(774,1540282755446259737),(775,13209409045030117236743),(780,1639370194458083372),(781,10330361346455935041543),(787,37783433305411993916112928),(788,1265563178176593945),(789,841883854657747412419073966085),(790,1135037413527748780),(792,314470321470415540720478142508),(794,6308091860250353609142682482032660),(795,12080021528),(797,6442983457),(803,71636972226331059244212378),(804,1144045712428351662),(813,172881056776401581562080888890770243952661),(819,10330613552982870097937),(823,13134545706772720951337),(824,6936804533563372576901),(830,3763487110841554223108),(847,257522057164172478927826354196),(851,1121532109519233172),(852,9335174025162362724533),(855,139654687866904),(856,626473226745184402415436636341),(857,123324527485173324740878398),(858,631425893744318603880014520473),(859,136902083264576),(865,74357940935341590908985522),(874,1139536614974103716),(879,139104060407996),(881,1540284404713701401),(883,631419546145666184945985667229),(884,8449478080004202184840),(885,462804790350093481308189430282135533568004),(887,4685909891720541642774),(888,3800484180132679155720),(895,140203706269886),(896,981897982156251301),(897,119996218156275477900427289),(898,1751936540138848260),(899,188022595969049),(900,1769950938648330244),(901,1787965337157812228),(902,123709958095008),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,38388006895683750760775712),(907,15385147558008749203476),(908,4612068857384486019092),(909,1540340480477945881),(910,3547445),(911,1148555905367113890),(912,1769972931565568044),(914,1148554260462125260),(915,1148557009912037549),(916,574473094822490829554969542788),(917,170427658059801),(918,1148554809681100897),(919,1261055728781828116),(921,1585320401457348633),(924,3449113),(926,3514649),(927,3547417),(929,210469454010749894714980565017),(930,3514653),(931,3547421),(932,8412679160296561352741),(933,3514655),(934,3547423),(935,1261055726567235604),(936,32947139744644019507281964),(940,10957937993567776972841),(941,19647332235236435579551764),(942,3481897),(943,3547433),(944,27808503967456346931142676),(945,14499618272979467206722),(946,1783483730447679532),(947,436899747228958785),(948,1819512527466643500),(949,1842030525603495980),(950,14942340130748496445506),(953,1176501089039917271056484411686916),(955,1265544484197122068),(956,562996686222671901),(959,32040297760945562395926534),(960,4612100396326712680473),(962,3137847),(965,3547447),(966,869298093987987519),(967,628938222985889196022277251094),(968,80273342496875),(972,4685909891720541642777),(974,3547457),(975,1265563178176782358),(977,46733606690841),(978,3318085),(981,3252585),(982,3318087),(984,28412966877236173258014740),(985,1878068121400131634),(986,14610298737421724516418),(987,1945622115810689074),(988,954843394345042004),(989,864771401797632064),(990,391848905266110484),(991,1612345298226110505),(994,1148557009912398008),(996,1004350551364214837),(997,2941239),(999,15385147574503101579341),(1001,314474552673922235021151223861),(1003,1400667318371532822),(1005,257522661221316976362240917526),(1007,1143994578694602878),(1008,11806353092076257017881),(1009,626472924034096129094316171360),(1010,963850593599782998),(1013,292754868647698440),(1014,3514721),(1015,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1020,4612122914324513988628),(1021,119688342092277903713206338),(1022,3481957),(1023,309514329408786528776199782420),(1025,574473396352883877372050555040),(1027,38386973864499874327928857),(1028,103064911087296948547690516),(1029,1144034165945630846),(1030,139104932913336),(1032,1139511872942481555),(1033,107598235323386772274356229),(1036,274854729019115366590001463342),(1037,1031444175261311141),(1039,1837537924649435182),(1040,1139547610426417333),(1042,139102919237789),(1043,136354073264332),(1044,170430141308978),(1045,238050911698966),(1046,3481959),(1047,14131746243216962732054),(1048,1071984270032773325),(1050,1148554810553204905),(1051,8449437547607555735699),(1052,139104933036216),(1055,95668787273862),(1056,1139547611432681641),(1062,115464222261428487545389103),(1063,9408979023552426016954),(1064,5172640920943571327035541307990036),(1066,6235476935654773530689),(1070,129757942775953),(1071,33551602663459632861003820),(1089,1112492474403037348),(1096,1873511190358032392),(1097,1121531562716307637),(1111,9408708773487171616928),(1113,1112516666678870180),(1115,9408708773486836179104),(1116,1031445275242807444),(1118,1585320401323089945),(1120,1932097572630618137),(1125,1148554809747972277),(1127,140203303493808),(1133,4612122915425703575617),(1152,12618969110132251762695),(1157,139101979713693),(1164,26296534932603932594405401),(1169,604186074354943536044875022504),(1171,76473561164710336339083428),(1174,1148557008569802909),(1175,1819512527936544812),(1176,27808430103891370167156756),(1178,27808430103891370167140360),(1180,136349240836228),(1182,257506036793998641153001570312),(1184,391859901187923993),(1190,1261021641035620360),(1198,1531274456680013892),(1205,14130777969297078075414),(1211,1148555360645005502),(1216,1540282755446358035),(1221,12618144956902162350105),(1224,4686035996358532931609),(1228,170978420686877),(1229,12618036870511105556559),(1230,2892057),(1231,1720444885033271358),(1232,69827377684565),(1233,1540282755446382614),(1234,114860497212369227316109380),(1235,1148524020670759074),(1236,314466089898014508338383159316),(1237,3416421),(1238,1265563178176659478),(1239,28412966809682178847457288),(1240,1387155418501259289),(1241,3383639),(1242,3383607),(1243,2547993),(1244,2287634973514098982932),(1245,3136225744846726570006),(1246,210015244755041),(1247,3416445),(1248,37782916796576829731733536),(1249,37783433354953239219109920),(1250,12617996332616565071891),(1251,1589840493758890006),(1252,1544804497485185046),(1253,1540282755446104086),(1254,170428463489046),(1255,170430141284405),(1256,140204712829133),(1257,1585320401457250329),(1258,3383679),(1259,38388006895682650913644604),(1260,314474552489432276285918773270),(1261,11363464594523139842073),(1262,101709120864280),(1264,16443154556),(1265,1139547610292125880),(1266,1585320401323089985),(1267,136901277941812),(1268,12080283700),(1270,12885590080),(1271,16644251732),(1272,688152),(1273,136899398893592),(1274,16644251744),(1275,1843353),(1276,786456),(1277,1148557009576755388),(1279,12987070831177568526368),(1280,1148557007965880501),(1281,1062977069301235887),(1282,1148557007965921461),(1284,1589840495638331486),(1285,101716973527080),(1286,3121461),(1287,12544348966810663952413),(1289,1400648624526098452),(1290,3416405),(1292,11806353092076257116189),(1293,12987070831176427241489),(1294,11363649245956354228265),(1295,15348127970173423058976),(1296,16644759636),(1297,115465033918161135642271766),(1298,1927609368179343420),(1299,170435509895190),(1300,1148557009576886460),(1301,106115355779234),(1302,3137857),(1303,2629943),(1304,1112492474403037332),(1306,12080848948),(1307,7822288786995836600404),(1308,869298094323605664),(1309,9187541525778134745284),(1310,1387155418031357977),(1311,136905774579798),(1312,136905640345652),(1313,1116976830227316788),(1314,139103590645948),(1315,1139544861982556339),(1316,16980549716),(1317,139104663273524),(1318,262470492037476332793191841836),(1319,1148557008570138820),(1320,16980549684),(1321,9002857885867424587923),(1322,9002970478057333629075),(1326,1139548159443738805),(1327,3449175),(1328,1139548159443640477),(1329,1148557009710989502),(1330,1441256895997812768),(1331,309521885785499995704404844612),(1332,3416373),(1333,139101979771037),(1334,8523538517),(1335,2793781),(1337,25692699239112873404039188),(1338,14362550358),(1339,1253462),(1340,423386199433420853),(1341,436896998315532341),(1343,1098981675520925859),(1344,3514709),(1345,1148554810553598136),(1346,9297843613625530097688),(1347,1121531562716209321),(1348,8560158546095726952584),(1349,2535563671855448907461402672087084),(1350,7748752081750438496603893685411872),(1351,3383655),(1352,1720444883154198590),(1353,1531270607113969684),(1354,1139548159779184797),(1355,1144045712428294318),(1356,1044961022799683748),(1357,115465033918152339079282710),(1358,1071957877995151496),(1359,869295894495019144),(1361,1396220894757855257),(1362,227052506890262),(1363,631417429234187251788138356884),(1364,1071984268623085677),(1365,38388007008281438160666684),(1366,38388006873149807557754918),(1368,1855518784765788192),(1369,4685765761686709780512),(1370,4686035995257544867872),(1371,1531332181376016404),(1372,1148554809680666777),(1373,1387154318989631508),(1374,436896998315434009),(1375,1121531562514907305),(1376,1441221704109391904),(1378,1148557009711120606),(1379,4686022485557972975654),(1380,107599010100150317097787460),(1381,1711498158918287452),(1382,1139514621721690274),(1383,1720444885033271361),(1385,1878069772278267964),(1386,130857454665901),(1387,169328817643556),(1388,1878069772278399036),(1389,58337459990954185596313753),(1390,12618144956902162448454),(1391,170428463489062),(1392,1139514621251829917),(1394,38387896215219308503482400),(1395,109413085282471),(1396,187473242808405),(1397,3514711),(1398,2810167),(1399,136904499298400),(1400,89464348029142593159110694),(1401,76473634987712128990462130),(1402,12544222866021097578525),(1405,170430141087763),(1406,1711437685778513980),(1407,140204444541112),(1408,9298230997419579539660),(1409,140204444541154),(1413,62870636653085369849487502),(1414,170427859386390),(1415,869298644079460514),(1416,29319919527907518889558048),(1417,19647332235247982129479712),(1418,1531305793096949828),(1419,19647332235247982129446932),(1420,1544788004811014176),(1422,27808430166941764950343700),(1423,3468379737511440990233),(1425,8117414155484147056661),(1426,97318054715526),(1427,106390158035979087915786269),(1429,1585381974309830688),(1430,40546159957512829663711936759556907028),(1431,1531291499445788692),(1432,114860497212360430753120276),(1433,1531274456545517588),(1435,9298230997419579277484),(1436,1585336894333091872),(1437,436896998315532338),(1438,10330613552982870114321),(1440,15200680126069894455316),(1441,9261364504478491115668),(1442,1400652473018236948),(1443,1711436584052219964),(1444,15385147560759206117436),(1446,2531609),(1447,3468379745758382276630),(1448,11363577184513824161817),(1449,572003885477265433),(1450,4685909890618882236441),(1451,29319919473846178935898120),(1452,572010484694687769),(1454,8560320698775009263749),(1455,1396172513494769689),(1458,2287567419519688425480),(1459,614065413200738163195948572694),(1460,2810165),(1461,12987070831177568067609),(1462,869298094524858513),(1463,3210116313278843133972),(1464,3210102802481169088534),(1465,1261061227816362004),(1466,227806659927586938473215590408),(1468,1261030437799796743),(1469,19647258394216945212899336),(1470,170428664692761),(1471,38386973855493775927328800),(1472,27808503967428858670661652),(1473,1148557009711120574),(1475,1855536379099578400),(1476,170430141308966),(1477,1540278906014556182),(1478,10330415389651463372805),(1480,1396185707835727894),(1481,2398355979149968146454),(1482,11806479192864883712025),(1483,1720444884831887425),(1484,13134568226422339821604),(1485,10330320812410021150725),(1486,2398355985747843219478),(1487,58337681387915715420618897),(1488,1148557009912316094),(1490,15385147564608570695757),(1491,139101979811997),(1493,262466865186185465618499870747),(1495,136905574113464),(1496,1121523316177813670),(1497,3468402264857574031380),(1498,869298643609600157),(1500,1585320401255964704),(1501,2150098843603384418182525842767876),(1502,9076843046387409543207),(1503,1540347076876484630),(1504,1148553160883462334),(1505,846777897163235461),(1506,1035945576267300947),(1507,1022420481855627428),(1508,140204511650014),(1509,1022418282630906004),(1510,9408965512751396298927),(1511,130857253478576),(1512,9408911461862038323366),(1513,869295893890195517),(1514,13208364209916567396390),(1515,74357498236005667501834374),(1516,1720444885033402430),(1517,1720444885033214017),(1518,9408947485158747242658),(1519,1139541010336301218),(1520,86441664509200697686990870),(1522,423374102456385561),(1523,1261054627055607827),(1524,4021840609817492029444),(1525,4685909893919564873760),(1526,170430141284371),(1527,170428463259667),(1528,12987079838376621940768),(1529,1148557008100319422),(1530,9408956492909435797708),(1531,9408979024651467980990),(1532,170429872848918),(1533,3394583749617892139028),(1536,563003285574426689),(1537,1878069770868924493),(1538,9408979024651333779644),(1540,1720545490481061935),(1541,1396143375027191815),(1542,15089828501747556081668),(1543,626468995061981281459553714333),(1544,1288081174836748302),(1545,12987070831176964505632),(1546,208924121587772),(1547,208915598762076),(1548,1711436584052072507),(1549,1720444884831576111),(1550,140204712960188),(1551,9335083939422497161373),(1552,130857723297989),(1553,1441205211435089980),(1554,32039854998555396720312336),(1556,3099395315889445421062),(1557,114859759342597481028755488),(1558,9335174023513095176360),(1559,26296571781038489540403204),(1560,10330559509787811454981),(1561,6896281739058667973788143892611076),(1562,869298644079050780),(1563,1459212464192790532),(1564,1148545463832150192),(1565,29319919527918515347783700),(1567,9335043396581295685780),(1568,210015244607582),(1569,136902083346496),(1570,881516070503235683983752314957),(1571,140203236540631),(1572,1044943978355630216),(1574,115465402853049207104331808),(1575,11806488233050628382752),(1576,15384998935374231478297),(1577,1117010913477271645),(1578,1396172513696170031),(1579,421967749342159459622477478531062644752388),(1580,10920940888539839766533),(1582,8560118008751278063751),(1584,175926222913568),(1585,1391629878721429524),(1586,15680200863405396246536),(1587,12544240884268098854917),(1588,38387896273767753061204000),(1589,153933775577108),(1591,9076843046387410395302),(1592,114852565098906733662429217),(1593,14021056788617746849869),(1594,269902968788186869195566759980),(1595,56494056017969720086977076164397555733),(1596,13208945174268498165798),(1597,114856513089485460734951516),(1598,436899747228983361),(1599,77078356160925530475372706),(1600,14905446628855839596585),(1601,981902380337037398),(1602,9408961004756541432034),(1603,14020088513050138124341),(1604,170432825843750),(1605,76473561092630199561232546),(1606,1035950524204638342),(1607,140204712960220),(1608,139105000005852),(1609,114852565098902885036040252),(1610,1044961021591658672),(1611,1540298698834763798),(1612,29319919527919614859411478),(1613,136348636086288),(1614,139102986404013),(1615,3579082729299630096406),(1616,9224493560170953719986),(1617,37178048044889095121666070),(1618,309514329740872988338164072470),(1619,9335178538108174475421),(1620,15053034108739421585474),(1622,9003002020299101733012),(1623,7859159753297432559764),(1624,9003056068993060610221),(1626,28413151353713248545513494),(1627,1585320400987488321),(1629,1121526065091354820),(1631,140204444524728),(1632,9408979022452310376605),(1633,1148557007496159389),(1634,1121527164602982497),(1635,869299194305118383),(1636,129757943177392),(1639,1540353673946374166),(1640,4612122917624860639254),(1641,1540278906820018201),(1642,70126147096801536703266948),(1644,169328817643540),(1645,18135842874288826065534996),(1646,12986944727638283100185),(1648,1261037034668236822),(1649,10330613566177009647636),(1650,12544222866020157857817),(1651,12655038445049581412374),(1652,4685909891719535009814),(1653,1535760461839351828),(1654,140202632265903),(1656,436899747228958749),(1658,1148545463832297679),(1659,140202833731774),(1660,76473265994280557752893597),(1663,9335178535359059861661),(1664,1148557009710866622),(1670,2576128491667288936085707345477676),(1671,7859141737249454194841),(1672,4685909895569302102041),(1673,9187325324955051303060),(1674,3210116313278843166745),(1677,170432825565209),(1678,1400686560898859058),(1680,11843246591219194896409),(1682,1878068121400131637),(1683,140204511649982),(1684,8302034753246813757597),(1685,1261043631469543432),(1686,2547999),(1688,96718677692073663508422681),(1689,1116972981131706408),(1691,604186074354943536045479108789),(1694,9187347846801680384148),(1695,38387195238940657773453353),(1696,1071984268623028369),(1697,14093884498192760496193),(1698,8818611126460476784800),(1699,3468267136524231065622),(1700,1441221704109490201),(1701,175926223011865),(1703,1071986467646464175),(1709,10330568541177731350553),(1710,1022438075987951764),(1711,981901280825409620),(1712,123314344747336099095494722),(1713,1139536614907093149),(1714,1261055728781828104),(1716,38388006945224996063715360),(1717,887308094182588581),(1718,1585320401457225760),(1720,38388006954232195318456352),(1721,1008928926910300366),(1722,981897982155882520),(1723,1860038328989499417),(1724,76473782561661418252648610),(1725,14020088513049064284205),(1726,1468229559052197894),(1727,115465033918153988346748950),(1728,1540284404713824278),(1729,1400672816265338902),(1730,19948751844240868136501252),(1731,1121523316176773159),(1732,1400671166997897238),(1734,1387212592636002324),(1735,1540340480276619286),(1736,136904701386933),(1737,1261061223655587860),(1738,140203236565207),(1739,10330361346455935025169),(1740,1148557009576632508),(1741,9335097462319832539309),(1742,1148557009912447198),(1743,3210116312181546131481),(1744,3468379744108309430294),(1745,8276094660117651752209828521984032),(1746,170430141186086),(1748,140204712976574),(1749,572024229797994543),(1750,40546159957512829663820024801894563925),(1752,14093884498193632993367),(1753,252559716987521837668862312452),(1754,20605184100368234344513846969725632540),(1755,136905774579814),(1756,3468379745756368805908),(1758,1008926177124515936),(1760,262470492037476332790507159556),(1761,63639366426696328461942222926344003650),(1763,122113314174702019414401056),(1766,7121298999746992775313),(1767,130881457479341632779501590),(1768,626471413061271037147977580700),(1769,11363649242107862130708),(1772,8560118009301034123397),(1773,8744747577974843482260),(1774,3468379745758583398420),(1775,119687567288493311217205314),(1776,12987070831177568526401),(1777,8117526774614708363397),(1778,1396163717401845785),(1779,103374594950228149008539670),(1780,140203236565158),(1782,1396172513494868009),(1786,262474118076930293647676858374),(1787,14905541226988472623148),(1788,15385147574503235821645),(1789,1860157076916592705),(1791,792375319292019495444523851813),(1792,13208337187768711503919),(1793,9335115478367811158180),(1794,10330568516986596392967),(1795,15089828501747421822980),(1800,1720444884832075841),(1805,227056332455986),(1806,140203236311206),(1807,119688268305299409180672066),(1809,7121289988698641997972),(1810,1135030259721953367),(1811,1139536614571647133),(1812,1639370194458026028),(1814,1139536614571671721),(1816,76473782579654369976492117),(1819,8449491592453157101716),(1820,9408906956610593087650),(1822,9408979022453115682973),(1825,9408979010356273127603),(1827,14020088505352482988085),(1828,114859316620739711664037924),(1830,14905446628856040955950),(1831,8264952076524132671509),(1832,1139536612960837796),(1833,1098979476296196244),(1834,810733705034899477),(1837,10330320810210796642311),(1839,102266461036706),(1840,76473561115144348937461908),(1841,1148545462288384175),(1842,9335178528760983363746),(1844,1044948926158151815),(1846,11363649248705133297709),(1847,10847144917140509089798),(1849,1139548706112372898),(1850,20771439044079435217917081348699865134),(1851,15089819494548301324294),(1853,1116978479696093205),(1855,136354475008087),(1856,9371648634557662142485),(1857,8264843990133075779605),(1858,104090668365275346230218364700069810261863284152108408581788991509),(1859,269902967459890680502558244892),(1861,1824030971037630470),(1862,1121530463137497257),(1863,101166412513425),(1865,42041886251254011518308505423798566936),(1866,1551071832105782028244193238622515886372757573446702137364),(1868,1148554809747873961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c4be807d11f5 0xc4670d838e80fb 0x41c343812900f9 0x1e8c47c407d8d3a) (w 0x241a19ec0670253 0x173c0e988511282 0x1f45b7858707be 0x1a74033833d030e)) (q (w 0x21ea03ec1070bd6 0x1f419ec86f14f6 0x1f6083830300ce 0xc4624482af0621) (w 0x1a6c42885b9008d 0xc4448388ff11fa 0x61c6718b6f0e6a 0x19c094810300ce))) (q (q (w 0x19c181807d067a 0x25c203ec4e3020e 0x241c15784e31676 0x41c2ff807d0f8a) (w 0x1af45ef407d80ce 0x2b84094c6dd0dbe 0x11d432186568623 0x18dc1d0807c867b)) (q (w 0x298203ec07d05ca 0x51458e82c30a12 0x138c4b88a870ce6 0x40c0c38e9905f2) (w 0x3a6427189710912 0x41c03385ff00fa 0x1f42ff8e990d5e 0x39a46de4145820e)))) (q (q (q (w 0x19c441283dd0fea 0x87a161c35d1022 0x34546dc8b1d08a6 0xb0c44d81791b3e) (w 0x122425086c515de 0x25a41b684a703de 0x17fc42086731cca 0x1bbc17c84e31186)) (q (w 0x1b5210fc10300ce 0x210433a821f0386 0x13a474a421f85f2 0x5da161c2f90942) (w 0x99c03a806f00e2 0x1a1c16182170b46 0x15b417c85ff1d32 0x51410f89f900ce))) (q (q (w 0x8f203ec10700fa 0x273a083ca8f0eba 0x250403341458f0a 0x5de03e8903110a) (w 0x81a10fc67b0dc1 0x15b44fc426780fa 0x5dc08b82670587 0x99e0b6888482ef)) (q (w 0x1f4172ca6d1329 0xbdc62e8938871f 0xbde1ae867114a6 0x2eca1e4c7cb0b81) (w 0xe3c08686b91c62 0xe422cac07d02ee 0xbb44518be103f2 0x1e2c3a68a951766))))) (q (q (q (q (w 0x18ec3ee896d0f3a 0x1ae424484bf0b2a 0xe3c086806706d6 0x2ada0fcc07d02ee) (w 0x323c5278a150a12 0x17545c489790f06 0x150c5e4898303b6 0xe3c35c806703f2)) (q (w 0x122461d41f980fa 0xa0c0f8825a8b83 0xe445f681d9056a 0xdac31d8b891052) (w 0xc844bc83cb1bba 0x12ac2848a011922 0x1ae403389891766 0x1d7c3c5879d03f2))) (q (q (w 0x12fc3ea8a150fba 0x1f40bb838f021a 0x27e20f8c5950912 0x2e243c4873d0e9e) (w 0x260c0ed854f0c76 0x19c0f885431792 0x7c603e838f0d72 0x19c6ee85950601)) (q (w 0x14946cf41f980fa 0x25e4272888516ce 0x25b454a82111146 0x15642ae836b0a9e) (w 0x1224362810d03f2 0xe3c35c88cd126e 0x19c0f888eb02ee 0x1cd203ec07d1312)))) (q (q (q (w 0x6bc1654177954a 0xa1c592813083e3 0xc00481f98bca 0x96e61786ee8423) (w 0x31c06584a71016 0x7e4028840a8603 0x8441ee83ed050e 0x32c13f41f988ea)) (q (w 0x1844523427f818e 0xf74019817d05be 0x3192019c4a1078a 0x48c1b1873b1902) (w 0xcc205805b16ca 0x9a41ef83e50e22 0x76c2ea85830aa6 0x23bc4c7898712fa))) (q (q (w 0x11d40fc827f0dde 0x242c41283010892 0x122425086c506ba 0x129c1608687016a) (w 0x19c0c380cb0bf2 0x96c45340338176 0x96e06380cb094e 0x193c6cd8643046d)) (q (w 0x224137427f8cf6 0xcc18081eb0c3a 0x96c1ae890b104a 0xce2fc82c100ce) (w 0x6c0fc86f110fd 0x35c6ba83cb0366 0x128409d890b104a 0x21f443685f90582)))))) (q (q (q (q (q (w 0x19f420686b281af 0x17543f38b7f13aa 0x2c9c0c085190e26 0x35c43380d10cb6) (w 0x2204253848910fa 0x29c1b6854d10da 0x35e03386ef021e 0xc8420984291ba1)) (q (w 0x17d41f0871317d6 0x76c69f80d10302 0x1874189887f10ce 0x29c08780d71042) (w 0x22242a686ef06da 0x1284019888110da 0xce25380670d0e 0x2bac07a8557097d))) (q (q (w 0xbb43c18789072e 0x259c0ed85d50fb6 0x122425089650fc6 0x29e033836d12d2) (w 0x18740f5808904fd 0x20946de8475014e 0x2ec081835d1216 0x3a0c47089710196)) (q (w 0xce2fc803310f6 0x230c46a879910d5 0x2dc2019c0670066 0x22608182690cc6) (w 0xce03e803300e5 0x29e032818309f1 0xce17284e90065 0x48c06bc05b0815)))) (q (q (q (w 0x16002849e8367 0xab416f8685039e 0x11941b0854f169e 0x128425c835d104a) (w 0xd6c34d86930d72 0x3584622850a83f3 0x160c2ea87bf0f86 0x228444e889f1cee)) (q (w 0x61c0638b79167a 0x31c4454269894e 0x76c43f426f90d6 0x20b43f38b8904d2) (w 0x1e2c39f8a151356 0x1f743ea87d91366 0x7e459d854f1396 0x20e42828589021a))) (q (q (w 0x2d424484a10972 0x3082134c0670d36 0x9bc27f85a90c82 0x17b4496834905a2) (w 0x1ae430e81eb197e 0x1cc03e826904df 0xd2411942698066 0x1404002427f8d26)) (q (w 0xab416e8685039e 0x150c1b0810d169e 0x13fc320884f0df6 0x12e41ad880d0b12) (w 0x19c1c586b90942 0x2d43498e530d36 0xbec65f82fb04fe 0xcc039807d04d2))))) (q (q (q (q (w 0x162428282da800b 0x128425c81f90d06 0x2234137835d0d26 0x2d443680c70206) (w 0x14019807300fa 0x7e408b814a83f3 0x15244c14005800a 0x6a40e789ab0422)) (q (w 0xab44e582df0faa 0x184459d854f021a 0xd6c53588251452 0x25e4349807d016a) (w 0x1cc1ae806711d6 0x144a0a5c0050066 0x160c0be83c701ea 0x2f244c181db0baa))) (q (q (w 0x110c29f84ed09f6 0x12845008a290c22 0x1a4c03386b90912 0x1f405f80d11312) (w 0x2eaa0bec8a30a32 0x15cc14183c708a2 0xe440ad815f094a 0x1e743a68a150fce)) (q (w 0x272c3ee87d51366 0x2cec2a7836b021a 0x5f41908acd04b2 0x233449b89890912) (w 0x228c28c80670302 0xcc03989790296 0x1bfa0a5c00511d6 0x194429f826d09f6)))) (q (q (q (w 0x324430e85ef1cca 0x7ac5668641125a 0x2334250817d8d72 0xcc03980050296) (w 0x2d7c2828966800b 0x1f74156878b05b6 0x36742a189a3169e 0x36f4232863f06c2)) (q (w 0x40c1ae88251216 0x128425c887b1d06 0x13a434d8687016a 0x144b6807d11c2) (w 0x9ba0a5c03300e6 0x32120e7ccbf05f6 0x7e62c385dd0c8a 0x1f403981cf0295))) (q (q (w 0x16019800512da 0x30fc35e82530271 0x2a541ae88250dbe 0x182464440338a6a) (w 0x1209cc55f021a 0x2d4019414b89c6 0xce039800500fa 0x39ec039c9f70009)) (q (w 0xce0a5807d0066 0x39ec0668d631205 0x52c002807d110a 0x1e4a002c0730066) (w 0x1ce3f080339aee 0x26cc39c89010245 0x52e3c98797136a 0x4d4034809509ed))))))) (q (q (q (q (q (q (w 0x1c2c38287410e46 0x2e24608815b007a 0x1f9c3c5874d1aca 0x35dc15a87dd0e6a) (w 0x12241b58b3b097e 0x5d472a813b03de 0x32c727854f00ce 0x1447980fd0176)) (q (w 0x21ba034c07d019a 0x393c2a7806714f2 0x13a4271806900fa 0x16d46e186f280d3) (w 0x35d40c08b7f09da 0x3a4c2db82991d0a 0xcf42a6836d1102 0x3a0c740825b059a))) (q (q (w 0xd7456681c31cbe 0x1a9c73282dd0692 0x20e440686730cf2 0x394c16084890942) (w 0x1f405a868705f2 0x1a403385ff1d32 0xef2034c4a7000a 0x20dc10b83d700de)) (q (w 0x13a403441359c6e 0x56e103806989c6 0x128425c8a0b09d5 0x56c034800503de) (w 0x81e25084ea839f 0x43410386b50109 0x1a4c4b680670972 0x1642e981cf026a)))) (q (q (q (w 0x56c03488cd1312 0x21603e80b5000a 0x81e03487991109 0x1aca108c69305ed) (w 0x43c2528713078e 0x2dfc64c8a1513aa 0x60428c87e90fce 0x228c06880bf164e)) (q (w 0x81c03b836d0422 0x25e404289950a9a 0x2d424481cf026a 0x19c466893700fa) (w 0x262400280590ba6 0x1660ad806912da 0x1f4066888509ca 0x19e034890300d2))) (q (q (w 0x39ec1ae8e3d05c9 0x140f7807d1416 0x19c349805900d2 0x1f405a8e60800b) (w 0x14033869300b2 0x31c1618058800b 0x1f403480051146 0x2b34320864e800b)) (q (w 0x1ae40be81eb0902 0x10ac1da40598c3a 0xd7c127892280cf 0x116c05940698b0e) (w 0x14d467c40779cbe 0x2f4203ec5a30c3a 0x68c0d388d50c72 0x4c00483c2810b))))) (q (q (q (q (w 0x19b436e40b3801e 0xcb402040bf8cf6 0x56e0328860826b 0x6c453489ab0b25) (w 0x3e463182ca82fb 0x26b408f40f98566 0x73e27189448303 0x187410e4207929e)) (q (w 0x1a452242118b0e 0x81a034c5db0c3a 0x267408f421789ba 0x153c07e8579043b) (w 0x9a60cd89fa84b7 0x25b2137c4830cad 0x5a4433427f89b2 0xa66229867c850f))) (q (q (w 0xab62c385df1531 0xb0e1d58c8b0761 0x8646ec825303a1 0x14ac29b8826859b) (w 0x9b6136823685a3 0x27ec3558b971329 0x253c2988a490dba 0xbfc74642f7800a)) (q (w 0xc4e28488bc8603 0x36ca1a4c24f046d 0x38c511435b8922 0xd6a071c98b05a6) (w 0x35dc16984bf06fa 0xd6e08184a71366 0xcac167823b0735 0x26cc4ea80e2871f)))) (q (q (q (w 0x27b2071c54d0206 0x253a1eec0050f7a 0x15b418083ed84fe 0x25b2206c0051492) (w 0xd6a221c40d16e6 0x178402589790926 0x26cc07182d31316 0x110c39b873514d2)) (q (w 0x40c2d8896d0a9a 0xd6e20682af03de 0xd8408f89b71bc9 0xb444b68d0102f6) (w 0x330c13488a30a62 0x253c1ad89950d42 0x40c1ee8301119a 0x24621adc0051492))) (q (q (w 0x27a2206c36b02da 0x253a1adc00506b6 0x6ea221c00509b2 0x15341bb84bf0922) (w 0xabc17581d9094e 0x9a468082d08377 0xd840dd89950d42 0x29a44da89b31bca)) (q (w 0x292408187370e6a 0x144a788cd1312 0x23ac221896d1b26 0x110e1ee835b0206) (w 0x6ea097c19b025d 0x23720cdc54d1882 0x66c6bb41bb89ba 0x29a44da89b313aa)))))) (q (q (q (q (q (w 0x15345b987370e6a 0x13ec6af419b8206 0x34045d0858705c2 0x254c4a385e904d2) (w 0x37941b084dd1176 0x1cd453489b51ba6 0x85c0cd8d930e6e 0x1452481030376)) (q (w 0x110c34e82af06b6 0x66e00289e907ba 0x221210bc4291499 0x144f942e18336) (w 0xef20cdc19b05c2 0xf64213800f0026 0xa4416642e187b6 0xedc1dc84bc86b7))) (q (q (w 0xee601f867c876f 0xd6a1dec1010c35 0x1f41888cf903ce 0x40c6bf407d8bce) (w 0xb1c19082f686b7 0x23ac03489790362 0x21241ad896d00fa 0x1e243c58a6915d6)) (q (w 0x246c29d8b910f06 0x2924466894f1146 0x40c00282af018a 0x1a60cd83071206) (w 0x19cc35d81f5104d 0x14ec5d380bf0dba 0x29244a788a306ae 0x1a40cd8005018a)))) (q (q (q (w 0x15345c340699206 0xbde3f8857880fb 0x2e4467387851535 0x1a2183c54d06da) (w 0xa4c6af43d989ba 0xaa442e81310216 0xd5c0dd8b3d10ae 0x243439a8301174e)) (q (w 0x178c103830701c6 0x1a1c00283d9112e 0x40c0cd80c500d2 0xe541b38c808217) (w 0x144f341318736 0x2efa034c10b00d2 0x152c1dc410b87be 0x352a103c4bf0982))) (q (q (w 0x246c6bb83210f26 0x330c1b085430dba 0x1ae46d48bc90a76 0x1a434889951146) (w 0x144a7819b018a 0x15aa183c4dd0527 0x24321dcc4150832 0x38f46538321081a)) (q (w 0xf6635c8687000a 0x2434232852f04d1 0x12e46f2882906c2 0xf6e15780051176) (w 0x1b8c2bc803f0a65 0x1cf457587ed0246 0x5bc2a783db0f12 0x225c07e83d9128a))))) (q (q (q (q (w 0x16c4002830712a6 0x2e406480c500d2 0xa4c34e86870336 0x1426c88f48527) (w 0xcc1ca43078526 0x9a436e88f10642 0x1ae40028a4b115a 0xc1c47c854f02de)) (q (w 0xa4c4838da906c2 0x11433e426980d2 0x1d344d9815f0dc6 0x1f9c24880c30892) (w 0x16b4447856b0fe2 0x142429d852b117a 0x36a45e4836104d2 0xc1c47c816f0a9e))) (q (q (w 0x66c2d884b901fa 0x241c35c800511ea 0x12fa034c0690526 0x66e2ab80c3891e) (w 0x129c382873101b1 0x9a6248898081b3 0xc1e1be81d515bd 0x1a6034800513e1)) (q (w 0x273a1ecc10f1815 0xcb41ca8793136a 0xf76347835e87b7 0x2872118c2311439) (w 0x33c2494415855e 0x10660ed82d2819f 0x10a608f8b4d19b1 0x336a221c5e50109)))) (q (q (q (w 0xabc081817b018a 0x26cc4e582c888b7 0x47c39b873514d2 0x123e07e80c508cb) (w 0x2bc220cc10d0831 0x106c3c4449f84f6 0x4ba20dc10d1bca 0x20a2221c6e50886)) (q (w 0x12f6157810d098a 0x131615282f10751 0xb62275c1031679 0x37ea27bc2f1037a) (w 0x8b41c444f9936a 0x269c10543898456 0x1c9c4d3420b86aa 0x2f9227fc69b0416))) (q (q (w 0x2afa054c2b70152 0x31646e9450185fe 0x1524400875f0e3a 0xabc2ea81b10a0e) (w 0x504092450583b6 0x1a4429d8cfe8283 0x121616984848a0f 0xcb4062877719c5)) (q (w 0x19841e4450b855e 0x173a1e4cb7105d6 0x13e439a4513944e 0x69c58188c48a4b) (w 0x22433283c88a63 0x14ce2b08bc88793 0x10a2094c1150251 0x154e06285358206)))))))) (q (q (q (q (q (q (q (w 0x6fc72f8a03046d 0x17c430e867b0d7a 0x119607e8464837f 0x76c1e4c1030791) (w 0x15ae5a28de48ac3 0x2914616867b1a6d 0x17b430e8c9113c6 0x109e21383c08b27)) (q (w 0x16561b586290e5d 0x26d44d983df1bcd 0x48c0e987350b9a 0xa1a2dac10316ca) (w 0xe62143c575117a 0x20bc54d45b784fa 0x17861bf810d1392 0x17d627c87e713c9))) (q (q (w 0x16da1eac3d51bc5 0xd44491437186e2 0x3244522867b06aa 0x1fb44f245b78c3a) (w 0x18160bd874e8bff 0x22b2303c27b0f19 0x18c606460994fe 0xedc1348e068c37)) (q (w 0xede0318b9a84d3 0x15e2314c0631719 0x18de4ea89b3151a 0x1c2a31dc161075d) (w 0x12ec2894643807a 0x2e438944bb87be 0x1eb43aa45138192 0x17dc1e9840a8cb7)))) (q (q (q (w 0xaae1558a9e8bef 0x26cc16985b90985 0x198e0818b908b73 0x130a2f0c55f0bc1) (w 0x2712353c10107ca 0x1c3c3b746af8922 0xf944d746b38516 0x325a35ac10100be)) (q (w 0x153408185bb19ce 0x1bc62f089948b77 0x6dc3908323058d 0x39b40f18db30ea6) (w 0x2b7c5f682e9021e 0x43e157878b0e3a 0x12a20abc15702b1 0x33408f41599576))) (q (q (w 0x147419c862683c7 0x2eea387c17b0c4f 0x2b9c2e4472383aa 0xd0451547278b96) (w 0x34c6758a0e8e63 0x1d561aa8c9c8e83 0x1dbe47a800511ed 0x5f46e985091665)) (q (w 0x1dde39b8a69142a 0x2b123c2c0651299 0x7c256478d8d46 0x1fc439f80cb024a) (w 0x12d23d6c7e9142a 0x47a1fbc64507ee 0xf22322c1230036 0x2e221e4c1e107ca))))) (q (q (q (q (w 0xe401e8c111a5a 0x48c6f080db0f7b 0x1cd43f380a90c8a 0x40c2a784f90b2a) (w 0x48c04c85788f7f 0x40c6bb87350fce 0x191432181228f87 0x1e2c39f8bef05da)) (q (w 0x152c2098a1b0fe2 0xa043b2876b0f86 0xe541cc8331064e 0x3702321c10319a2) (w 0x19140918a1b007a 0x1fb45f782ed0a96 0x1e6c4da8d770e72 0x334432187930f2e))) (q (q (w 0xa8405246438206 0xec61947c38906 0xee633811f024a 0x1a742c385dd0b91) (w 0x6ae19b81aa8fb7 0x1f8e0e58bcb16b9 0x16aa405c2811849 0x147458848218bba)) (q (w 0x225a411c1670a9e 0x15aa414c857031a 0x148c5c0456b855e 0x20de2fd8a88905f) (w 0x265a428c04311bd 0x69c2e7485d8e5a 0xd3c07941a38346 0x16f615285bc81e7)))) (q (q (q (w 0x2332432c4dd0f71 0xf72434c86b09d2 0x123425443dd8c3a 0x69c0d080bc90e7) (w 0xd443498608817b 0xd3c69e4609915a 0x26ac5cc849290eb 0x1dea0dbc1b714d2)) (q (w 0x41e1578775020e 0x334a445ca2f0fc1 0xbcc687488f96d2 0x365a0d2c1a1034a) (w 0xcc449748958306 0xabc1978b9c913b 0x2ec06587109143 0x22ae0b781e29153))) (q (q (w 0x142428e8015096d 0x1dc25a40158d32 0x179c33d86bf0d82 0x130203bcbc90c72) (w 0x1a6465644b58cba 0x22b607d8b3c8d83 0x1c22073c0e7195d 0x223c4d847098172)) (q (w 0x334232488f8912 0x22d64df86d29163 0x231653489bf1c91 0x3e23a0c3390e81) (w 0x265a463c0b90362 0x234e00288c98a2e 0x117a46ac4dd12a5 0x8ae115824904a6)))))) (q (q (q (q (q (w 0x27246bc1db1619 0x48a04ec0a508c2 0x11860818ad7169a 0x22471c32f1625) (w 0x1a7a472c5390a5a 0xca439148e78b06 0x23c626c897091d3 0xa2a479c4530efd)) (q (w 0x1c443b881011cb6 0xe5412e87690e42 0x8cc51541018736 0xa2e0d888e68467) (w 0x1c8634485871041 0x1f6a1dac4370769 0x10de2c38db70b86 0x170e30f85f10cb1))) (q (q (w 0x31a238ac54d0e29 0xfac00447719946 0x2ef426143eb87e6 0xfce08189b309a2) (w 0x1dbe48284d30edd 0xadc57d84911a39 0x35dc3f388bc9043 0x239e13b8236917b)) (q (w 0x3c23b7c4dd0edd 0x6345b648f58006 0x195c12a88e691f3 0x2eca12ac3150cb2) (w 0x145c2e048e78a9a 0x1a6c5e083188b83 0x23ee5da83ac8633 0x23f641e8dcf1065)))) (q (q (q (w 0x2b6a47fc2b50e45 0xcea45bc18b116e 0x16b219dc37706fa 0x145c43788f70912) (w 0x21be4f48a3509a6 0x2ed41a9863d166d 0x241e4b5899e9203 0x21be481886f0edd)) (q (w 0x242e2a68103120d 0x6e6481886f0371 0x8ba437c47b1929 0x51a08ac295022a) (w 0x8742bd422f8c3e 0xcee1b6833a843b 0x51a321c1870c85 0x266c52649038c42))) (q (q (w 0x24a62aa89d29247 0x24ae24185fd1a81 0x1e32496c2a91b99 0x103a3c6c63f0ad2) (w 0xfbc2fb49338d46 0x37c25b45f780de 0x12de34a83d30932 0x23d2399c5550e65)) (q (w 0x16bc37e48f58016 0x253634885af8d72 0x2bd2313c6ad0c4d 0x1fc438e80d31576) (w 0x221a4b5c7e9142a 0x1c224bec8ed0606 0x153431b47098192 0xc54125826c8c6f))))) (q (q (q (q (w 0x21e406288988497 0xf3247bc8f704db 0x1274361497f803e 0x24341998896893b) (w 0x23440d083dc8d87 0x262e34b8cb09303 0x21e224dc49b15e5 0x237a4cec877000a)) (q (w 0x1c624d6c8dd000a 0x1692069c77901a6 0x12243a042e185c2 0xb8634a82e08ef3) (w 0x27164a7800512bd 0x240e34a83d31205 0x39ba186c30d1d0d 0x1c2a32dc3e90cb6))) (q (q (w 0xede1db89c9877a 0x380a21bc5dd086d 0x69c0d0861d0bde 0xba473782ea834f) (w 0xe4c12086cc93a7 0x1f5c17643938662 0xc023ebc4890206 0x16c421b49df8d0e)) (q (w 0x278e34c8a54886f 0x1f8a27bc34d09ed 0xbfc41b47e381de 0x21be2f7886e906f) (w 0x6fa4f3c5a3183d 0x1a242c941bf8b46 0x92e12582548b27 0xc32069c33901a5)))) (q (q (q (w 0x12c32d42558c02 0x168e301885e861b 0x16211ec2af0479 0x175414540598bde) (w 0x196e34786b08517 0x96a053c289014d 0x2e407c425b82de 0xa26081848481f3)) (q (w 0x36d2143c54f050d 0xccc411442d885a 0x89e113880a890b 0x442347c54f1179) (w 0x31c41741118346 0x576113815c8347 0x2412113c4811871 0xbaa358c887019a))) (q (q (w 0x8ba405c2af0c6a 0x9ac393422f87a2 0x14ca329c6530b96 0x233c6ba45338d7e) (w 0xf1406b47279112 0x208e22c8c3881af 0x19ec38f826b0b95 0x29b44cb426b8d42)) (q (w 0x20be2fd88928e3f 0x217e5ed8a2d1a91 0x276a04dc1870135 0xf5c2d548bd8672) (w 0x6c34f43d78bbe 0x2b5c1048107003e 0x160c15781db0eb2 0xfec329401b8362))))))) (q (q (q (q (q (q (w 0x161c35285c90386 0x1a5c2ed814706be 0x14440ed88f2803f 0xbac66984bf0a3e) (w 0x26d44d984a907b2 0x122439b8735142a 0x51e06682af0206 0x334c1afc8f3097d)) (q (w 0x32c44843fb8206 0x1dfc33e8df900c6 0x37e41c98a4c8bbf 0x1f743ea879d137e) (w 0x76c0ec85df19a6 0xbb42ad855703aa 0x40c244836d1322 0x371c44e839883ab))) (q (q (w 0xef43a788a91902 0x4822efc73f0f3a 0x1c8a329c0630196 0xad432f82e30726) (w 0x1c1c3da42e3856e 0x2e9439e8aeb0e06 0xbb234fc7830f12 0x129c1b682e905c6)) (q (w 0xba45e982c885c7 0x1e8c4a846a5855e 0x22761b089ba9123 0x29a46e980c90479) (w 0x1e1c416875d0f06 0x37fa3c3c2eb047b 0x12c2479c78b0f3a 0x1fc431b44b183b6)))) (q (q (q (w 0x1f0a31bc7350e7e 0x138c4c947c380fe 0x48c0c3891c9377 0xbb43b781fb1196) (w 0x1cd43ee878b1bca 0xd840818d771346 0x13a42a18319110e 0x26ec4b7872d0c72)) (q (w 0x276e2e988ed1326 0x26ec4b78d8305d9 0x221c1b581db0206 0x264c465891d09d2) (w 0x40c0ed880a93d3 0x27ae4dd8e249017 0x27a448286b11015 0x26142ea84e9110e))) (q (q (w 0x264c49d898d13b6 0x1c7e38f85d311da 0xf2c4d982691345 0x6646e98a730eea) (w 0x6c4157848907f2 0x4840f98a3c8333 0x36843ee873f0e3a 0x122408180cd1346)) (q (w 0xf2c0834269855e 0x27de274899293b7 0x24ec40589fd910e 0x1ac2500c1b1131a) (w 0x23b44c98a0109d2 0x28f44fe46b1920a 0x1ac4482878314d2 0xabc47681db1b4a))))) (q (q (q (q (w 0x153442e46b1920a 0x264c4dd896f0a86 0x2174134859090bb 0x264c48286b1130a) (w 0xbec5d746b191da 0x26144c986b113c2 0x27861dc8b00920b 0x2c0c39686390b0e)) (q (w 0x24743cc8483132e 0x1cfc27588631126 0x221c08189a30fba 0x12e42f1885d120a) (w 0x1ac447689bb12de 0x21764c989850d3a 0x338c09180bb040d 0x61c08184890ca6))) (q (q (w 0x27a409c8996920b 0x1ac44c984890be6 0x4e642e88ed03b6 0x204c2098afb0e25) (w 0x1cd44d58397136a 0x160c0ed84890e6e 0x1c4c700881e8be7 0x2a3c57d82ed0b7e)) (q (w 0x16fe2c181db136a 0x39dc254856f0e9d 0x1f1c3fb8c450826 0x15142f986530b7e) (w 0xf841e481030a9a 0x160c0ed84890112 0x166c18e82048113 0x380440b8769035a)))) (q (q (q (w 0x194c17687130e22 0x1fdc3c58397105a 0xadc15a87350eae 0xb4c3ee87d50fb2) (w 0x160c04489a31b42 0x40c1e4813912f6 0x25bc244893b131a 0x21740ed871f1376)) (q (w 0x2264c9859111da 0x32da09cc6390631 0x3346dc42058fce 0xc764a089fc8633) (w 0x6140e98e8f10c5 0x40c4f58db91b42 0xc7448e82ff055e 0x25bc24489fd019a))) (q (q (w 0xc7604489931376 0x5840bd8c350761 0xf1423a840a872f 0x9cc2558649152e) (w 0x16c54f86e9166e 0xf2615288d1023a 0x2d40638c351a79 0x1cfc50a83970792)) (q (w 0x40c4d187dd0faa 0x232c4cb854d0912 0x1a7415289bb12de 0xbe44c680470ba6) (w 0x2904417867909ee 0x264c18e876f0112 0x16421cbc9930b22 0x247441a89970f32)))))) (q (q (q (q (q (w 0x1dbc52082f9072e 0x25bc4c98089063a 0x199417340899376 0xc763358b4285cf) (w 0x1f821cbc2f3115d 0xdbe3b48c8106de 0xf2608f861b0249 0x111e12b84470c59)) (q (w 0x264227bc1871825 0xad45ce456f8a9a 0x40c0a54591864e 0x26cc5c582e88297) (w 0x22a43b445bf936a 0x5d42aa8ae48ba7 0x1c0c3b245f386e6 0x1ac628b895c8c37))) (q (q (w 0x11162a7844513c9 0x1a12381c36d1431 0x17ca057c0b1015e 0x14743df40b18a2e) (w 0x150c3964445888a 0x1c7e12a86ce8d0b 0x3372058c6ad0161 0x191407a474f8a3a)) (q (w 0x5bc37180fd0d5e 0x95c04147578a9e 0x306428f8e748107 0x1cc41d74225844a) (w 0x45411947318756 0x45615283510d26 0x8ce4b1808107cd 0xd341528803166d)))) (q (q (q (w 0xe5e1cb81b88d27 0x10a3b7cb0f0371 0x29dc1a8887903d6 0x12042f288228f7f) (w 0x19408d8aa28fc3 0x200e1a881b88237 0x204e2c385db1315 0x1a645e384b305ad)) (q (w 0x225c28b8c348967 0x208e28c8950903f 0x36240fc81f0a3a 0x2e7401081050212) (w 0xdac15788e3162e 0x15344e58b9c8043 0x31d206cc18719ce 0x267c3768c8708ae))) (q (q (w 0x1dd438e89d5107a 0x1c744798ad6820b 0x20be2b48bf48213 0x65a41ac2b711fd) (w 0x12c242ec3a9176a 0x1a4c51c44b18c5e 0x2d7c37a88e10c5e 0x1f74575878b108e)) (q (w 0x4342af86ad1346 0x25544b3896f128a 0xd3c51c88dc8d27 0x1e2c44b894916be) (w 0x2b94424851d0a2e 0x1bd60b786ad137a 0x218e4b0808912a1 0x1a4e34980810dea))))) (q (q (q (q (w 0x1bd61a881150761 0x2ecc05a88751d01 0x254c469810d0a9e 0x2ebc349896312e2) (w 0x1cc41b088af0d1a 0xbd437a88930cf2 0x27c44d088788d27 0x1bd443186931112)) (q (w 0x138c26984dd0bf2 0x3ca349c2f5115e 0x1c53f8e5309ba 0x1a3417a86930022) (w 0xa2a079c4e90372 0xa2e1578dd313b6 0x1a92146c0650519 0x145c25446938206))) (q (q (w 0x20dc13883488d4b 0xc541258407153e 0xa942de83af0762 0x2d4a138c5f905fe) (w 0x21644a18963030a 0x1cc63568aaa8693 0x21d651b816f1161 0xd5c002845b112d)) (q (w 0xd2443a873110c6 0x9dc04086510c22 0xc541b089a7046e 0x3ec08d43158642) (w 0x216446f895911ee 0xb040408aff0a9e 0x25ac2b9411b82e6 0x116e4a188990a2e)))) (q (q (q (w 0x116c458848f112d 0xd5443181730236 0x11b4241831506a6 0xebc1d883210496) (w 0x134c26e82710bf2 0x215c45688dc8237 0x1cd43c48aeb1346 0x3f40408d771bca)) (q (w 0xc561b083830692 0x189a1a4c0cd0ff1 0x215c44b854d030a 0x25221a9c3491286) (w 0x2bfc4bb89470962 0xd564a988dd197e 0x2f1446f828b12ad 0x1df454084a9033a))) (q (q (w 0xebe28b80cd19b2 0xeba208c4110339 0x23ba1d7ccbf15fe 0xebc4b184f50822) (w 0x218c1a98355019a 0xc841a28343062e 0x28ac15483150756 0x1374138811b04f6)) (q (w 0x1c74349411b89a6 0x2240ce87d10f16 0x22ec45f80cd000a 0x46e26e84d30236) (w 0x40c6f28157097d 0x1f4439f878b0912 0x3340ce87c71366 0xeb471c865882af))))))))) (q (q (q (q (q (q (q (q (w 0x25da18ac2a90906 0x188433d89a71a8a 0x24d41e285a90b56 0xc5442c818500ca) (w 0x9c446f88bf0bf2 0x38a425643158d12 0x1e0c4da8a151682 0x1dac14e881705d6)) (q (w 0x25640ed8dab0eca 0x258c3568b2d0b0e 0x1d240d78689062a 0x6ac19083290352) (w 0x17e466c8a3d1ba6 0x237c4ad8517019a 0x31ea18ac2af04e2 0x216432e82a90906))) (q (q (w 0x2a0441e86670952 0xc543be871d0e7a 0x17e428b815711be 0xc5606684a704e2) (w 0x82c5c18d450b09 0x258c51f831789fe 0x26d468d4343917e 0x9343a48a3d0eea)) (q (w 0x22621a2c005117e 0xd0c1a2835716aa 0x9c418a8863000a 0xd0e0ed8786862b) (w 0xc5a1a9c5e11285 0x26dc27543178d36 0xaa40ed885705d6 0x40c09c83ad1292)))) (q (q (q (w 0x53c03f885686ab 0x225c0958b3d016a 0x106c6a3873d023e 0x37943c4816f0a9e) (w 0x17e41aa8361134e 0xabc13888dd1176 0x120c731412b8206 0x2cf444b8857176a)) (q (w 0x1e24534873d117a 0x25240ed82eb0f06 0x4ac1d2839d0272 0xd4c4a9831710c6) (w 0x250c46e82af0206 0x9c42fc83151176 0x3cc27484dd0236 0xc1c187828c8237))) (q (q (w 0x6c10486010482 0x141411a8759047a 0x76c15781b10baa 0xabc11e8dec8037) (w 0x26c419b8c568257 0x1cdc39a8a69136a 0xdec1ba848d0796 0x2fec58e893103c6)) (q (w 0x334157816f01f6 0x134c08d414f8a2e 0xb4c39a84ea8237 0x24020f1c54d0206) (w 0x18e421b4209874a 0x8f614e87fa846b 0x9060d58a0d1af5 0x76c086854f1b41))))) (q (q (q (q (w 0x222411a828d90fe 0x134c43c84890742 0x3cc43e82af10da 0x27c4274811b04e2) (w 0xddc0eb43078236 0x1d64563882101aa 0x76c2c185d50516 0x36920ebc2af0362)) (q (w 0xc3e15781db0ae2 0x13ec281844702a1 0x1cb410487270ca2 0x18e4045845915fe) (w 0x1d04433830f10fe 0x21b42fc886b055e 0x2224244858b04e2 0x1154504860a82a3))) (q (q (w 0x75c3e983e91afa 0x66412083f90f5e 0x145c24484a7055e 0x218c0a8854d0d5a) (w 0x12842698879133a 0x9c4436830713e2 0x3cc274811b1102 0x21fc187887c8237)) (q (w 0x16c3e1885a82a3 0x103c6ad812102d6 0x1d042a181471136 0x40c244826912de) (w 0x255434d8317019a 0x25a44b8894511c2 0x9c427184d31186 0x46c26e89f9055e)))) (q (q (q (w 0xe844a2419981e6 0x138c26984dd12aa 0x3ce0cc80f30236 0x346a08dc5551351) (w 0x199458e404d809a 0xe9c1a289628333 0xa2c4ac880d025e 0x144d688bf12ae)) (q (w 0x1a1c26984a1019a 0x40c1a18948825f 0x250c4a382af0526 0x4bc26e82c111ba) (w 0xe9c41c412f89a6 0x4bc0d3839f049a 0x55c46e412f8582 0x1d820ebc8e111be))) (q (q (w 0x82606685170912 0x13ac414424182c2 0x1e24144873d018a 0x25240ed82eb0a9e) (w 0xabc0818953046a 0x13740b082410bc2 0x25a40a38d5a84e3 0x13740b08271128a)) (q (w 0x1c8c395427189c6 0x12a419481af091a 0x26d466c8a3d0356 0x1cdc39a8a69142a) (w 0x31ac06682af12b6 0x250c4aa80cd0a2e 0x134c43181d704e2 0x129c0b084dd09c6)))))) (q (q (q (q (q (w 0x1cdc0998146835f 0x5840668489023e 0x15aa138c0fd0582 0x225c062833906fe) (w 0x9c44a289530322 0x9041a9895284e3 0x6ba120c0f304e2 0x6be27480f3025e)) (q (w 0x18e41d1867b12ed 0x346c4b18aff1606 0x1dd414589b512b2 0x250c1578b51019a) (w 0x51a138c74912ae 0xabc2448d5b1c36 0x1f8409c8944828f 0x17e445d894912a6))) (q (q (w 0x356c0a387348517 0x25142758856828f 0x22f444b8191031a 0xc1e15787350eea) (w 0x76c14586e50481 0x26d46f282eb06c2 0xabc0818147060e 0x4bc431827102c2)) (q (w 0x134c07981af09d2 0x1d040c8888c828f 0x237446f848903ae 0x51c47684d3055e) (w 0x4be27480f3025e 0x4ba0a3c6310b45 0x2d4c4a1412f89ba 0x17020d7c5e102c2)))) (q (q (q (w 0x2a7431642418a9a 0x9c623d84070c96 0x6be26984dd035d 0xc03781d1106d) (w 0x117c20382aa83a3 0x3ca145c2a50cb2 0x144a941af835e 0xaae42087c5147e)) (q (w 0x258c4a9820912e1 0x17e4155886309c6 0x82626982ff09ba 0x102a183c06f03d9) (w 0x18b40e88c8d0882 0xc1c41b8253081e 0x9c4166865704e6 0x134c2fc85bd054a))) (q (q (w 0xbfc57f8cbf0d36 0x120c4d3885c83a3 0xb3607e889c84e3 0x18407a851b0ae5) (w 0x2d9458f80f90fce 0x252442b854f09a2 0x3f4166894b128a 0x53c4ac42cd86c2)) (q (w 0x256c4ab894312aa 0x7b400784ed059a 0x9c412783a9094e 0x2a7c41b81d30352) (w 0x120c23d84070c82 0x74432c865108da 0x82465f8aff119e 0x134c0d782ab10c6))))) (q (q (q (q (w 0xbfc15284dd0b7a 0x13a42fc812f09c6 0x4be16080f302c2 0x4342a78d8905dd) (w 0x93c1d48361055e 0x2a7c41b81d304e2 0x196432884070c82 0x17e443582c103a2)) (q (w 0x21dc271887b054a 0x1374269899d10f2 0x23c572414f85fe 0x22242a686ad0e2a) (w 0x26740448517029e 0x134c43d887710f2 0x138c17f82a509ba 0x12409e408f82c2))) (q (q (w 0x2b9419b832904ca 0x35c464c80c101aa 0x9045bf86ad0e2a 0x12628b84890a9a) (w 0x222465f8aff02a1 0x21e44ce80890092 0x137443b84d313f2 0x1264368881094e)) (q (w 0x64443d81390519 0x1224157874110ce 0x137443b808f10da 0x21e44ce80890bf2) (w 0x222426e887709a6 0x23c02483a30742 0x13a4079812f02c2 0x126274812f13e6)))) (q (q (q (w 0x4bc02484d310f1 0xc8469e404989d2 0x145c1208715016a 0x222433c8089011f) (w 0x21e443b899d13f2 0x134c26e88cb1126 0x157c3d8412f8bf2 0x53e0b082db016a)) (q (w 0x53c1a781a31135 0x584097808f01fa 0x224c33c868d09c6 0xbd426e88630bf2) (w 0x207c38a408f8972 0x12e44318321069e 0x57c04a8578829f 0x1cfc3a687ed023a))) (q (q (w 0xdfc4de8849108e 0x2560b0818d10ae 0x225c28e837f15c9 0x53c16d80b5012a) (w 0x23c4a281030a9a 0x138c0b0812f0d5a 0x17e444986790d1a 0x12e417a84dd10c6)) (q (w 0x40c0d188a6811f 0xd3c3c782da812b 0x25c428b8103012a 0x4bc431808f12a6) (w 0x138c26e84b902c2 0x19e417a868d1196 0x2b92047c5f91126 0x2562a68c990cba))))))) (q (q (q (q (q (q (w 0x40c4a9894506c2 0x297400283a90a12 0x23c3048351022a 0x138c46588930ce6) (w 0x4bc17a85f909ba 0xa22047c1610372 0x23c079411583b6 0x218a047c04909d2)) (q (w 0x25640ed87bf00a6 0x258c17a868d175e 0x14e44986731196 0x24ac20f82770c91) (w 0xb6c0a681970a7e 0xd443548623098a 0x18440408d6910c6 0x19e402988df0516))) (q (q (w 0x224c4a1895512c6 0x134c26e84e31196 0x2ebc097808f0bf2 0x1240dc82f50d1a) (w 0x126079816109d2 0x2fa2029c2af0685 0x1e2c5fc408f886a 0x476263803a81e7)) (q (w 0x225a097c5ef1991 0x4c20a6c5170a3a 0x4a098c3711c9a 0x23143f4414f893a) (w 0x197c64341518aea 0x746271896e835f 0x217a104c00512a9 0x28346434241865e)))) (q (q (q (w 0x9de27e8ca084e3 0xb22145cb190985 0xcbc332865d04e2 0x6be0d782c8851b) (w 0xb3644b80051131 0x1f52021c0430371 0x19ec21242ef95a6 0x10a17acb030c72)) (q (w 0x2af444443078842 0x1a3417c8e8c861f 0xc3c18bc1b9062b 0xd0e27184e912e2) (w 0x258a1a2c8d318f9 0xadc33e43438686 0x194c66984530976 0x1cfc4d983f31c0a))) (q (q (w 0x18d425587d10f8e 0x40c24484a70b62 0x61c60c85de86a3 0x2244c784a711a6) (w 0x1f544df87dd000a 0x1304271897106a7 0x40c1a188ef0912 0x31cc526435592c6)) (q (w 0xda41b18c2b09ee 0x2d9450a89bf0fe2 0x1cdc39f81d90296 0x2ec482867d040e) (w 0x33441a984530196 0x234c0c3809b163a 0x129c2d884e312e2 0x140448489131e))))) (q (q (q (q (w 0x258c081834311de 0xd144b8420786aa 0x258c103888909ce 0x81c6c8891e840f) (w 0x258c18785c6840f 0x222103c2070372 0x81a187c005033a 0x2a1c0dc420789d2)) (q (w 0x81e26982068687 0xd1615d80e105bd 0x402103c20711a9 0x151406141018476) (w 0xfe01f83fa8187 0xd4e0dc82f915fd 0x27b4002808902ae 0x4041cd4355840e))) (q (q (w 0x1cf43c982c7182a 0x1e244da8a69137e 0x32405c81870f06 0x32a43674101865e) (w 0x305425a876b190e 0x8ec2a589bf1366 0x2dec4d787370e6a 0xf4025812308c2)) (q (w 0xd8c08082eb1b66 0x129c197891906d2 0x2e415781870206 0xd8409c41018192) (w 0x61c2f589190477 0x37921bbc20706aa 0x10b211dc23b1116 0x12f465b87070896)))) (q (q (q (w 0x2bac3f685f50a9e 0x8ec1c68de50f12 0x3342f584a706ee 0x81c1aa8101131a) (w 0xa4c06285b103de 0x338a080c1170582 0xd5408081030a4a 0x8ee1b185908203)) (q (w 0xd4a102c4f90409 0x2bfa080c2070202 0x81c080835385fe 0xd4c2fa88708203) (w 0x821a9cab90a2e 0x6e41978175090a 0x4e454389dd06c2 0x7bc34e835315fe))) (q (q (w 0x1a2c74643538bd6 0x104103435590ee 0xbe40dc832f06a6 0xdde29381ef13ba) (w 0xddc4be80690999 0xdde17c887703de 0x8619781750041 0x38421bbc30306ed)) (q (w 0x74c4ea85cb0c5e 0x1ab457e8aad1066 0xddc26d887a871b 0xd521bbc30310ee) (w 0x81a1aac37709d2 0x363c5d8437795fe 0xeae2738878873f 0x1e54421884d021d)))))) (q (q (q (q (q (w 0xabc2538d250f6e 0xdb4356832f0912 0x16341388ad6821f 0xcbc356810f0b1e) (w 0x1de3e48076821f 0x34942ad8843159d 0x1eac1c683bb1c3e 0x21f42eb8587101e)) (q (w 0x1dc10386ad021e 0x22044388855065e 0x129c34e85b109ce 0xabc43485eb03de) (w 0xd5424483150372 0x81a03bc0490756 0x25541818aff1342 0x1de1aa807710f6))) (q (q (w 0x434087c36b1739 0x2674273895484e3 0x128403b81d1000a 0xd4c103407786aa) (w 0x67218ac9d70607 0xcbc50a86ef18ee 0x129c6a189d71086 0x4ec18185170912)) (q (w 0x221c43c804910e2 0xd5425084e9133a 0xccc18a419d80ee 0x221c28b819d10ce) (w 0x13a4438899d10f2 0xd54250804900ee 0x6763ce8c2280ef 0x251203bc4d300ed)))) (q (q (q (w 0x20d417642098412 0x1862181c4a705d2 0x2054111827d0462 0x10e422b876d1032) (w 0x1b3456786ed09de 0x20f44248afd182a 0xabc25386ad0212 0xcdc4744109865e)) (q (w 0x8c61638223894e 0x2b9213ec5e1040d 0xc562aa837f02d2 0x8a21a9caff04f9) (w 0x35411142298b02 0x12443840c18182 0x1a14103435589d2 0x8142368b00871b))) (q (q (w 0x15b431c872d0772 0x21e41aa89f90d8a 0x162c43c827d0bc6 0x161c581827c840b) (w 0x81643c820510fa 0x6e2084c36d0211 0xbec1a9427d9a26 0xd4e08688a10372)) (q (w 0xd544fc836b02ea 0x2c0c11943ab840a 0x161c1aa836b02ea 0xeac293851712ae) (w 0x2c4103423393f2 0x27e417d8aff0a4e 0x6c447142fb86aa 0x5d417d81b9055e))))) (q (q (q (q (w 0x8cc10289f906d6 0x1de1aa807711be 0xd841b68139040d 0x8ce2f1835513f2) (w 0x1dc102835306a9 0xd544fc81750466 0x426362810880ef 0x226203bc4d300ed)) (q (w 0x1aac2f942058a76 0xbee26988628467 0x267203bc4dd00ee 0x1dc1a9c4e909a6) (w 0x2dac38f407789ba 0x1f9c1be85170d96 0x38c483890d1066 0x40c356856f0a9a))) (q (q (w 0x1e2c32982e286ab 0x1f743c988330e6a 0xdb40818cd30b7e 0x2421342e38912) (w 0x1f6071807c8757 0x334a071c0fb1a55 0x1e2c52f82ed1b0e 0xdb47088849108a)) (q (w 0x21221d7c0770206 0xdb470883af01e6 0x3ce35680770206 0x172c1ef81d30fad) (w 0xdb4079862f0fb6 0x8240448b03040e 0x138c4a2891112aa 0x17742c380770d3a)))) (q (q (q (w 0x30c409e40f389a6 0x313c1b88bef16f2 0x129c3ce878b0e7e 0x120c4f0413d86da) (w 0x1be4053885b06e3 0x18e417a867b06c2 0x40c2f4869d1606 0x7521d7c07712aa)) (q (w 0x10c4424878b17de 0x1ab424484a71c22 0x96441f41d586da 0xe4c3bf8d0d006e) (w 0x26fc6fc8793044a 0x74c1768783136a 0x129c2d8862f0b9a 0x155c2ad836d0d5a))) (q (q (w 0x20ac424403787be 0xb8c01b8e1103aa 0x81c356836d1322 0x17a44b488e1075e) (w 0x1dc4aa81030112 0x387c1e38a66806f 0x176440787ab0ec6 0x1ab44c8855b0aae)) (q (w 0xddc2448089094e 0xdc0f7804705f2 0x24444aa820912ca 0x6e403b85b112d2) (w 0xde27184d301e6 0xd841b682f5040d 0x137401b81ce808f 0xeaa01bc1b91b22)))))))) (q (q (q (q (q (q (w 0x8d410340f3801e 0x7562b78942839f 0x81c26e895109a6 0x1a7417c8aff1082) (w 0x89601b81b900ee 0x1cc42b827b04dd 0x1cb41b085430c86 0x15bc10386390272)) (q (w 0x178c03b8037094e 0x96626989431296 0x195c2a1827b00e5 0xdc03b86390e5a) (w 0xc84088426f8bc6 0x33a406c850907be 0x120c137820700fa 0x254402380a710ae))) (q (q (w 0x134c4a1810304b2 0x6e4346869d11ba 0x178c03b8037030e 0x137402489ed044a) (w 0x1dc2698850808f 0x39ca03ec0370372 0x2604409865b0c7a 0xbe403e8587198a)) (q (w 0x1b1400285e3101a 0x1f602380370372 0x1bb4198813d1091 0x81c1b686ad156a) (w 0xc5c581862f11be 0x61c28b8587198a 0x128403e82fb00ee 0x3664ad8037008e)))) (q (q (q (w 0x1a7406c8a8710a1 0x17a403b80370372 0xe3404d40d989a6 0x1dc28b84890f32) (w 0x11c250807d05f6 0x214a04dc0d9006e 0x35dc39a84eb06e2 0x4e439683610a86)) (q (w 0xd5410382350c72 0x134c487831711b2 0x1f417d809b0bc6 0x1dc02480470942) (w 0x256a01bc0370ada 0x134c4a1404789a6 0x137417d407d89ba 0x92c1ff819e8137))) (q (q (w 0x36635c89fb1af2 0x61c06c850917f5 0xc141b084d3121e 0x1242f1880d0272) (w 0x1f406686870d3a 0x1dc08b82c10526 0x81c2d88531006e 0xa4c271895481b3)) (q (w 0x1dc08b80370582 0x36606c84d30223 0x4760bd85190239 0x32ec10783fd1761) (w 0x2034108861d07ba 0x1d9209cc0370582 0x3fc14e8d850502 0x2b04191812501ee))))) (q (q (q (q (w 0x277c487818719c6 0x374c24982430e92 0x1cf43c989b116a2 0x1e0c3c489b514d2) (w 0x255c06682af094e 0x45c01b82c10526 0x124487419f80ee 0x4e40cf8d1a8423)) (q (w 0x1f406c84d30222 0xdc1608293008e 0x142a06cc077022e 0x122c6e9411181f6) (w 0xdfc4e389288273 0x53a0cfc0fb0aaa 0xf46fa414f857a 0x27340908dd304c6))) (q (q (w 0x1f743c5873f0e3a 0x13045b883370652 0x40c0668489111e 0x25544b48965128a) (w 0x1084108403d855e 0xfca112c9551286 0x26c43ba89b50976 0xfea11ac2af111e)) (q (w 0x25a453984a90866 0x55c24483d909e6 0x26d406682af04d2 0x1df454087751366) (w 0xc1c1084243947a 0x1dc2d8824312aa 0x36404d84d309c6 0x92e01b81b10b16)))) (q (q (q (w 0x16742cd861312fd 0x1c1417587a103f6 0x17c03189b50ffa 0x374c09c87750ef6) (w 0x7ee0d882af094e 0x27b212cc51b1925 0x185449782698092 0x1e8412c83cd0b3e)) (q (w 0xbac38887050446 0x1ff441e8de507b2 0x1dd43bd871d136a 0x25140d882af094e) (w 0x197426e894b09c6 0x198424881fb0192 0x26c125807d0206 0x7ee03b803701b2))) (q (q (w 0x7ec163832f04d1 0x6c406c809b055e 0x81a0fdc24b006e 0x36842a1854d0e5a) (w 0x13744a28037055e 0x92c03e810309c6 0x12fa12cc1fb00ee 0x1dd44d984c10532)) (q (w 0x7660ec8223082a 0x4e606480630271 0x764463818704d1 0x40c0fd82590272) (w 0x92c03e89451296 0x138c03b82af0b62 0xdc06c809b09ba 0x27b418081d68273)))))) (q (q (q (q (w 0x1b1c364832f1682 0x26d438487b30ad6 0x160417487a90f06 0x173c18683e90cda) (w 0x130425f83df08a6 0xabc253869d0b62 0x134c26e84e30bd2 0x74c01b80d90136)) (q (w 0x37d20ebc0770206 0xb2c66c81b50652 0x274c13187530e12 0x1f743c5871d1bca) (w 0xabc25385b103ae 0x4e401b80d90136 0x1eca0ecc0770206 0x4043568db10452))) (q (q (w 0x1f5457588dd108e 0x16c401e8cd302ae 0x138c2f48077055e 0x36404d84d309ba) (w 0xf609c858b006e 0x75c0ec81330fa9 0xdc160803d0096 0x89403b404b8272)) (q (w 0x26c26984dd09c6 0xfa0ebc03701b2 0x13cc09981210a3e 0x40c16080cd0952) (w 0x1534080403f942a 0x2bac01f894511ba 0x36843c187890e7a 0x40c01e804b05d6)))) (q (q (q (w 0xdc15785b103ae 0x26c26e84e300ee 0x9a201ec13901b2 0x251446e81010ade) (w 0x4e401e81d70912 0x26c26e84e300ee 0x74c1cf403d81b2 0x21143c58a5f05d6)) (q (w 0x18bc2a68db11092 0x251c46e8cc50202 0x138c01b82af128a 0xf406c809b09ba) (w 0x244201fc0770206 0x161c11a832f0a02 0xfc0ab88e112ca 0x138c2f480770d3a))) (q (w 0xf401b80d90136 0xd42025c1d7007f 0x25943908587078a 0x90c0ab81a912d2) (w 0xdc34e85b1019a 0x26c27185e900ee 0x75c025803d01b2 0x203)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(2,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,527425932573040667241065750621),(13,38387195256942410758168601),(15,8781713155606768705717),(16,37782510909645567746605080),(19,7674638256168252850309),(22,98967322140813),(24,125359158239381),(25,1445707163271413785),(26,547233879010451197975512285317),(27,16711999540),(29,56497869158021764166160151371535556628),(30,16711999589),(31,136904700518440),(32,572010483352567861),(33,8412152194057900466201),(35,16710983766),(36,2040001),(37,16711999528),(38,572025878662783001),(41,3800484171886341857302),(43,1117016417478754461),(44,9408979014205906002082),(51,3689713644246086500356),(52,1139537711398584407),(57,29319919505389520752607257),(59,16711999512),(61,2988723844902211919876),(62,16710811732),(64,139652338819167),(65,130302598029444),(66,127558852305022),(67,188022998622293),(68,138546787311701),(69,1148544912331382946),(70,4422080338314117699579800034803847),(71,490947339595644932),(74,38386973855493774584840214),(77,16913473660),(78,7637744768020833730696),(83,2398355975300804952081),(84,423374100778622995),(85,12544200348019135275027),(87,619044377583625476291826188443),(88,572025878663045185),(89,124809201172684),(94,15369674915),(95,139103456428220),(96,309517049491786097645614063637),(97,1540284404982276118),(103,11363649242107862032389),(105,68725181423645),(107,1044949476047364105),(108,16980582631),(109,207993875794555023565875363844),(113,153935990169608),(115,7859159753297432559769),(121,981900731069595794),(122,262474421489161483201370275844),(124,3209972179399069605907),(128,16711999573),(130,28226666638434625639966135747261900456676647411756),(131,11400551763843016368132),(132,4686036000755102949417),(133,1540347084392816662),(135,292766964483620886),(136,436884901539848217),(137,869298093987192865),(138,31133308234798268361678868),(140,8701468188776658409987367395074069),(141,38386973855492675073212436),(142,58492928527080002236423593118786592788),(147,851279296895164548),(148,9335151500565344010402),(149,3800484176834949619737),(150,47522051017481406482645613344060481540),(151,129757741850800),(152,1000352270494106844472881258528),(154,572010483352510493),(155,9039904516195933970589),(158,71947041447395284874866505534908137497),(160,18135842811238431282331656),(161,11806335077677747380245),(162,210562315698229),(163,2576140869556192473976843096408108),(165,1445703311289425927),(166,954848891298914397),(167,74357940935334443680751763),(168,309514329740872973494287368224),(172,102770058275970783923052564),(173,1116971875176751113),(174,2150158271677774314969489882955825),(184,9408974512256620175567),(185,85771571437601),(187,154484739457046),(190,1032518465439133596883513319444),(192,28412966809682178847457300),(199,37782068178760806374227988),(204,27808430027330176501858324),(205,1540300897656692758),(206,1950111969327956028),(207,69825498578969),(209,37782141979249549630447638),(210,959372835650035865),(211,16980418723),(213,11363757328498919055401),(215,940927521757171778295085572116),(217,693316547372087957579322564630),(219,126034501659974902866935813),(220,1474612),(221,136900472635432),(223,1139548709803647145),(230,810742502202318980),(231,136904701681790),(232,138555176222816),(234,529902414568618331010683641881),(235,16711999574),(238,89464348038143194538647559),(241,38386973832950486069878801),(245,139105000005820),(246,126455515504774),(248,11363433067675876753413),(250,135255434215631),(252,1148554809681158351),(254,1860056471602470934),(257,10921215611965601529864),(258,9335047914476721061916),(259,139654688727166),(260,1139533865390080096),(261,9408979023550479835298),(262,14093884496543492988990),(264,136903559659584),(266,139102516584605),(267,507587455961990950708201242668),(270,29319845686869884097708052),(271,9335151509363719110844),(275,1148545463832289456),(277,1144041864137384101),(279,134155922612429),(280,51177813401379026006069153740953370628),(281,1130473331968671809),(283,102266259734690),(285,562985691508899862),(286,2576128492272046993798199070875652),(288,4686035992508765741081),(289,4543569267058614036509886622498841),(290,15385147558008279416877),(294,1139536612759666850),(298,32945590051500394952376348),(301,436896997979660308),(304,108202661339683947062591529),(307,136349642924065),(308,16710795328),(309,631425288912419899384035377314),(310,7895909108658213396501),(312,391848905736077344),(315,75567051244920453612658866),(318,9187325323304106098740),(319,16644743264),(322,139103590449316),(323,12987210473002788159575),(324,3468379719917845553172),(325,29319919527919614054105110),(326,4612172452821238980628),(327,1139538264443338916),(329,76473081297118850762317849),(334,1787965337627713540),(341,76473745614125676788785278),(342,127008962683044),(351,102266662445202),(353,626471412470835602005341520032),(358,1139528367697264668),(360,1139547059999383758),(361,1860038328989302806),(363,846777897163456660),(368,71335183677961896652873934),(370,139654620438613),(371,1396172514904227881),(375,1544803399852851260),(379,1945608371646890016),(385,93695662009124756369096708),(391,1531277205459083284),(392,9335151500564068843677),(393,1585388571379556377),(394,572024229395660829),(396,3468379745757778149401),(397,37783433354935644885319712),(398,1130504673687797908),(402,15827729787694776238094),(413,38387305766268417840873500),(414,127557241798831),(415,1860056471401144342),(417,1121531562716110900),(418,9002970478057132163219),(420,4612122914324513988633),(425,139104932757528),(428,851279847053607069),(429,115465033918153988346748953),(431,56826647007790112698964401252586405894),(434,1071984268623061157),(439,8194885793540530675554462311194649),(451,2150190453584401461496005454520324),(452,17047216301),(455,96725429056282854917668884),(457,114859759342613973703311405),(459,9408708761391134351412),(464,69824827531317),(473,80273342496835),(474,3689659573012676001796),(475,8052809885368284702762095335383058),(476,123160269340877),(478,10330568516987066195975),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,1012719580152844817852717539348),(487,1459221259950268420),(490,990909030104211589),(491,9003051565393433100421),(493,3210026236889658556445),(497,16644784337),(499,38388006895683750760792096),(501,981902929958592674),(502,16643784788),(504,1071984270166909094),(505,1022612829947960112727198457881),(507,9408884439714182652111),(512,77078319204407881946759340),(518,391848905736101913),(519,9408947485158948569250),(521,15053020595190753755202),(522,1387164214594281513),(523,923326993851793540),(524,1860043277261791273),(526,932334193106534532),(528,4612122914324849532953),(529,986377388634980484),(532,2213847997219260776468),(534,2515281262251981731508037960089628),(542,130857454641328),(545,1148557009576845505),(546,20771155043293590198915512338150006806),(556,1148544911525945506),(558,140201759989950),(560,26296350424617603303677960),(561,77078245480481431196590214),(562,28412966764657727915630612),(565,16644743254),(568,38387195256953956435664937),(585,11363649242107861958661),(586,14757800630218742456338),(589,76473634987712128990503090),(591,89467041267314542250369062),(593,563003285574426649),(595,67),(601,70126147105804338180038820),(602,1540298698364862486),(603,1031445275242373267),(606,423386198426787893),(616,1860038328989302809),(629,10330613578272711319569),(635,106390084249001693230407705),(636,227055661408321),(643,1139548158973976733),(645,3578961113414436593686),(647,314470018906806646047871598609),(649,15089733919008555704326),(656,15201058422391413899296),(659,136894969708568),(660,15369609380),(665,140203236532443),(666,3210003713942310035476),(676,13134568225872583925796),(681,3210003713942310068249),(688,3837386685926659661849),(693,3210012724991264759828),(695,4686035998007800373273),(699,106389051217826614702506001),(702,1116994422614433833),(708,15436906723),(713,1139547610292125864),(714,423386198090915860),(715,126035128835760413234176053),(716,1927609368179474524),(721,4095636594410358423596),(724,1062977070777794724),(726,436899747228958745),(727,77078356160953570572337314),(729,1062977069368598703),(730,589329584920166268652518318088),(731,76473561146694287958220968),(732,15237483539476121313302),(733,4685936918815998222361),(735,1860034479557951510),(737,1031438677635891369),(738,4611978786491584528416),(739,139654687866976),(742,1071984270166769830),(744,906280312266797303404293373993),(745,2150145887743171632728846970822662),(751,589389830844650403275100592957844497891353),(752,1040471),(762,53332488675393),(763,8449568166842706763911),(767,1932097572630618177),(770,10330613578271906013204),(771,869298092913451057),(774,1540282755446259737),(775,13209409045030117236743),(781,46525129998359798723265975957856714777),(788,10330415394599735599109),(789,841883854657747412419073966085),(790,1135037413527748780),(792,314470321470415540720478142508),(794,6308091860250353609142682482032660),(795,10367642179909597126688),(797,869299194036617249),(802,1261025489527685125),(803,71636972226331059244212378),(817,11437553330685716373529),(823,13134545706772720951337),(824,6936804533563372576901),(839,436899747228794905),(847,3467936037169352932579636176921313463501062169),(850,12544348973407935283220),(851,12618036868861837647879),(855,1540282755445891091),(856,12544348973408069525572),(857,32038674262801896899411984),(858,31133308234798268361678855),(859,136902083264576),(864,8117553797861740028052),(865,7822284264151601283133),(874,1139536614974103716),(879,139104060407996),(881,1540284404713701401),(883,631419546145666184945985667229),(884,8449478080004202184840),(885,462804790350093481308189430282135533568004),(888,17047683159),(890,9334921797192333410464),(895,140203706269886),(896,981897982156251301),(897,11806488217657465602077),(899,188022595969049),(901,1787965337157812228),(902,123709958095008),(903,37783433305411991298613273),(904,1823994134176776196),(905,1842008532686258180),(906,38388006895682650913603616),(907,15385147558008749203476),(908,4612068857384486019092),(909,1540340480477945881),(910,3547445),(912,1121523316177797284),(914,1148554260462125260),(916,574473094822490829554969542788),(917,170427658059801),(919,1261055728781828116),(921,1585336894333091865),(924,3449113),(926,3514649),(927,3547417),(929,210469454010749894714980565017),(930,3514653),(931,3547421),(932,8412679160296561352741),(933,3514655),(934,3547423),(935,12987070831176628543513),(936,32947139744644019507281964),(938,139102986444973),(939,6937277362911205783909408464011289),(941,19647332235236435579551764),(942,3481897),(943,3547433),(944,27808503967456346931142676),(946,1783483730447679532),(947,436899747228958785),(948,1819512527466643500),(951,869298643609600052),(952,314470019017617731374681423894),(953,1176501089039917271056484411686916),(955,695798770473852017415360421908),(956,4612077878327770497053),(960,4612100396326712680473),(962,1261030437330010129),(965,3547447),(966,140204712845519),(968,80273342496875),(972,4685909891720541642777),(974,3547457),(975,1265563178176782358),(977,46733606690841),(978,3318085),(982,13023815693936053395461),(984,28412966877236173258014740),(985,1878068121400131634),(986,14610298737421724516418),(988,954843394345042004),(989,864771401797632064),(990,3468379734760782635015),(993,779210707002597512),(994,1148557009912398008),(997,2941239),(999,15385147574503101579341),(1003,3210116313280856506393),(1007,1143994578694602878),(1008,1148544913673560226),(1009,8560320691626237665413),(1010,963850593599782998),(1013,292754868647698440),(1014,3514721),(1015,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1021,119688342092277903713206338),(1022,3481957),(1023,309514329408786528776199782420),(1025,139101174472756),(1027,38386973864499874327928857),(1028,103064911087296948547690516),(1029,17614360279953616567925542525811761172),(1032,1139511872942481555),(1033,127008962420909),(1037,1031444175261311141),(1041,9298113844446847803421),(1042,139102919237789),(1043,136354073264332),(1046,3481959),(1047,1148554259388358860),(1048,1071984270032773325),(1052,139104933036216),(1056,1139547611432681641),(1063,9408979023552426016954),(1073,138552828133500),(1074,1121476580557750356),(1076,1335320),(1079,15369609392),(1081,1531274456545263635),(1089,1112492474403037348),(1096,9298113844444699992089),(1098,10330469437794794242065),(1104,4611978786491584479254),(1108,14942245541958624911366),(1109,10330613577174004998166),(1110,1261061224729354257),(1111,9408708773487171616928),(1113,1112516666678870180),(1114,1878069771338743868),(1115,77076142272404161106780313),(1116,1031445275242807444),(1118,11363757328498918924313),(1120,1932097572630618137),(1124,9372080965826292457557),(1125,1148554809747972277),(1127,140203303493808),(1130,139654687866964),(1131,1396172512890789910),(1133,4612122915425703575617),(1138,995412629462950021),(1139,38386973855493776128262164),(1144,139652271947872),(1146,810733705035423879),(1148,869298094524833937),(1149,58337681351883070110957725),(1150,14056914437307206254614),(1153,127008962683053),(1155,4686035996358532907030),(1157,4686035998007800348697),(1164,26296534932603932594405401),(1169,3813571725788089097428966604677465285943738412),(1171,76473561164710336339083428),(1174,869299194304897169),(1175,1819512527936544812),(1177,9408839394919600980130),(1178,27808430103891370167140360),(1180,136349240836228),(1182,257506036793998641153001570312),(1184,391859901187923993),(1190,77078356160941475810156706),(1205,13023838211936069525533),(1228,170978420686877),(1229,12618036870511105556559),(1232,69827377684565),(1233,1540282755446382614),(1234,114860497212369227316109380),(1235,1148524020670759074),(1236,314466089898014508338383159316),(1237,3416421),(1238,1139528367697362984),(1239,28412966809682178847457288),(1240,1387155418501259289),(1241,3383639),(1242,3383607),(1244,2287634973514098982932),(1246,210015244755041),(1247,3416445),(1248,37782916796576829731733536),(1249,37783433354953239219109920),(1250,139104865665236),(1251,1589840493758890006),(1252,8052809885368284702762095066890244),(1255,170430141284405),(1256,140204712829133),(1258,3383679),(1260,314474552489432276285918773270),(1265,959370087072440467),(1267,1139536613699035293),(1270,12885590080),(1271,16644251732),(1272,688152),(1274,16644251744),(1275,16912687228),(1276,786456),(1277,1148557009576755388),(1278,16912449560),(1279,12987070831177568526368),(1282,1148557007965921461),(1289,1400648624526098452),(1290,3416405),(1292,11806353092076257116189),(1293,12987070831176427241489),(1295,15348127970173423058976),(1296,16644759636),(1298,1927609368179343420),(1300,1148557009576886460),(1301,106115355779234),(1304,1112492474403037332),(1309,9187541525778134745284),(1311,136905774579798),(1313,1116976830227316788),(1314,139103590645948),(1316,16980549716),(1318,262470492037476332793191841836),(1319,1148557008570138820),(1320,16980549684),(1321,9002857885867424587923),(1326,1139548159443738805),(1329,1148557009710989502),(1330,1441256895997812768),(1332,3416373),(1333,139101979771037),(1335,2793781),(1337,25692699239112873404039188),(1338,14362550358),(1339,1253462),(1344,3514709),(1345,1148554810553598136),(1346,9297843613625530097688),(1349,2535563671855448907461402672087084),(1351,3383655),(1352,1720444883154198590),(1353,1531270607113969684),(1356,1044961022799683748),(1363,631417429234187251788138356884),(1364,1071984268623085677),(1368,1855518784765788192),(1369,4685765761686709780512),(1370,4686035995257544867872),(1374,436896998315434009),(1376,1441221704109391904),(1380,107599010100150317097787460),(1381,1711498158918287452),(1382,1139514621721690274),(1386,130857454665901),(1387,169328817643556),(1388,1878069772278399036),(1390,12618144956902162448454),(1392,1139514621251829917),(1394,38387896215219308503482400),(1396,187473242808405),(1397,3514711),(1398,2810167),(1408,9298230997419579539660),(1413,62870636653085369849487502),(1418,1531305793096949828),(1422,27808430166941764950343700),(1425,8117414155484147056661),(1429,1585381974309830688),(1431,1531291499445788692),(1432,114860497212360430753120276),(1433,1531274456545517588),(1435,9298230997419579277484),(1436,1585336894333091872),(1438,10330613552982870114321),(1443,1711436584052219964),(1444,15385147560759206117436),(1451,29319919473846178935898120),(1452,572010484694687769),(1455,1396172513494769689),(1458,2287567419519688425480),(1463,3210116313278843133972),(1466,227806659927586938473215590408),(1468,1261030437799796743),(1470,170428664692761),(1476,170430141308966),(1481,2398355979149968146454),(1482,11806479192864883712025),(1486,2398355985747843219478),(1487,58337681387915715420618897),(1488,1148557009912316094),(1491,139101979811997),(1496,1121523316177813670),(1497,3468402264857574031380),(1498,869298643609600157),(1500,1585320401255964704),(1505,846777897163235461),(1506,1035945576267300947),(1507,1022420481855627428),(1508,140204511650014),(1509,1022418282630906004),(1510,9408965512751396298927),(1511,130857253478576),(1514,13208364209916567396390),(1515,74357498236005667501834374),(1516,1720444885033402430),(1518,9408947485158747242658),(1523,1261054627055607827),(1525,4685909893919564873760),(1527,170428463259667),(1528,12987079838376621940768),(1529,1148557008100319422),(1531,9408979024651467980990),(1533,3394583749617892139028),(1536,563003285574426689),(1537,1878069770868924493),(1538,9408979024651333779644),(1540,1720545490481061935),(1542,15089828501747556081668),(1543,626468995061981281459553714333),(1544,1288081174836748302),(1545,12987070831176964505632),(1547,208915598762076),(1548,1711436584052072507),(1549,1720444884831576111),(1550,140204712960188),(1554,32039854998555396720312336),(1556,3099395315889445421062),(1557,114859759342597481028755488),(1558,9335174023513095176360),(1561,6896281739058667973788143892611076),(1563,1459212464192790532),(1564,1148545463832150192),(1569,136902083346496),(1571,140203236540631),(1572,1044943978355630216),(1574,115465402853049207104331808),(1576,15384998935374231478297),(1577,1117010913477271645),(1578,1396172513696170031),(1579,421967749342159459622477478531062644752388),(1584,175926222913568),(1587,12544240884268098854917),(1588,38387896273767753061204000),(1589,153933775577108),(1591,9076843046387410395302),(1592,114852565098906733662429217),(1593,14021056788617746849869),(1594,269902968788186869195566759980),(1596,13208945174268498165798),(1598,436899747228983361),(1599,77078356160925530475372706),(1601,981902380337037398),(1606,1035950524204638342),(1607,140204712960220),(1608,139105000005852),(1613,136348636086288),(1615,3579082729299630096406),(1618,309514329740872988338164072470),(1626,28413151353713248545513494),(1629,1121526065091354820),(1631,140204444524728),(1632,9408979022452310376605),(1633,1148557007496159389),(1634,1121527164602982497),(1635,869299194305118383),(1639,1540353673946374166),(1640,4612122917624860639254),(1641,1540278906820018201),(1642,70126147096801536703266948),(1645,18135842874288826065534996),(1648,1261037034668236822),(1649,10330613566177009647636),(1650,12544222866020157857817),(1654,140202632265903),(1656,436899747228958749),(1658,1148545463832297679),(1659,140202833731774),(1672,4685909895569302102041),(1677,170432825565209),(1680,11843246591219194896409),(1683,140204511649982),(1684,8302034753246813757597),(1688,96718677692073663508422681),(1689,1116972981131706408),(1699,3468267136524231065622),(1703,1071986467646464175),(1710,1022438075987951764),(1717,887308094182588581),(1718,1585320401457225760),(1721,1008928926910300366),(1723,1860038328989499417),(1726,1468229559052197894),(1728,1540284404713824278),(1730,19948751844240868136501252),(1734,1387212592636002324),(1737,1261061223655587860),(1738,140203236565207),(1740,1148557009576632508),(1744,3468379744108309430294),(1745,8276094660117651752209828521984032),(1750,40546159957512829663820024801894563925),(1752,14093884498193632993367),(1755,136905774579814),(1769,11363649242107862130708),(1773,8744747577974843482260),(1775,119687567288493311217205314),(1778,1396163717401845785),(1780,140203236565158),(1782,1396172513494868009),(1787,14905541226988472623148),(1800,1720444884832075841),(1806,140203236311206),(1807,119688268305299409180672066),(1809,7121289988698641997972),(1811,1139536614571647133),(1814,1139536614571671721),(1825,9408979010356273127603),(1827,14020088505352482988085),(1832,1139536612960837796),(1839,102266461036706),(1844,1044948926158151815),(1851,15089819494548301324294),(1853,1116978479696093205),(1855,136354475008087),(1861,1824030971037630470),(1868,1148554809747873961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac3c4873d1b25 0xabc1fe8bb103a6 0x1dc0eb8103006e 0x4044a384e3128a) (w 0x31c2099c03d09ba 0x20f41ef811f096a 0x2f5c4d983f30e7a 0xc3ba877d0e3a)) (q (w 0x94c0d481cd0596 0x4cc65d87210c22 0x17a415782c10d3a 0x7bc01b80d90136) (w 0x1dc0eb81030096 0x251c2c384e3128a 0x4ce01e84dd0202 0x1e2c38e823105d5))) (q (q (w 0x1c6c5eb4139855e 0xb0434e81cd0006 0x138c4a281ef0bd2 0x1f7401e89470b0e) (w 0x2e406481a90272 0x1374080894b0266 0x26c02581d70206 0x55e01b807701b2)) (q (w 0x2bc15f827702a5 0x1c045eb86bf0016 0x32ec0fc83d107fa 0x8b4129824f040e) (w 0x4e442481571b62 0xb0434e81a9005a 0x36404d84d30bd2 0x75c081804b03de)))) (q (q (q (w 0x161c34488971296 0x138c4a28cc50c5e 0xf426e8101128e 0x4cc06480b9016a) (w 0x73a005c077006e 0xbac3c588491b62 0x1c841fe8bb103a6 0x251c662862f0016)) (q (w 0x75c0818101128a 0x138c03b8037055e 0xf406c809b09ba 0x25140f982428017) (w 0xfc30282eb0242 0x137427185b10206 0x1cf43ba89b5018a 0xabc00588bd0efa))) (q (q (w 0x1dc01b80d90136 0x1cf4635400b83ae 0xe4a016c8bd0efa 0x1c740828795107a) (w 0x26c428f851114d2 0xdb4356832f094e 0xf61b588a0806f 0xfe06283390ad5)) (q (w 0x6e2025c1630851 0xd3c0dc407785f2 0x40c0bd87708137 0x540dc40af8a9a) (w 0x77c0f085d2802b 0x4062f283f081b3 0x23aa082c62f1551 0x1794113413389c6))))) (q (q (q (q (w 0x54e26e88ea8273 0x1bea076c0ed0371 0x248a0abc6411a9e 0xe6c33282b104ba) (w 0xb241c7850d1a62 0x29a438b89b30f36 0xcbc39b87350e7a 0x1d9c46c41cf830e)) (q (w 0x75e28b84890092 0x1cdc0e7851b0e2d 0x7e615d81b883b3 0x73e0c381cf0249) (w 0x134c46f81d70375 0xbcc0dc41bb91da 0x1f4441e8b3083af 0x7ec3a3814883f7))) (q (q (w 0x6f40dc41fb8a46 0x81e16c81b8837b 0x6e2111c2dd0371 0xd040dc422585b6) (w 0x8a61a681b8844f 0x6e2118c2df0371 0x19c40dc423585ae 0x3c616080f08487)) (q (w 0x6e2074c0e90371 0x3840dc40dd81ba 0x3be07781b881c3 0x6e2125c68d0371) (w 0x1a5c0dc424f8d32 0x96617881b884a7 0x6e20e0c1c10371 0xd1c0dc425d8572)))) (q (q (q (w 0x70e0e181b884c7 0x6e20e3c1c70371 0xb0418441cb8396 0x9de160830484df) (w 0x6e20e6c2c10399 0xd740dc428185aa 0xac61ac81b88533 0x6e215ccbc30371)) (q (w 0x2e7c0dc42bb959a 0xafe5e381b8857b 0x6e2163cbcb0371 0x31fc0dc42d5940a) (w 0xb6645781b885af 0x30b216dca5d0371 0xb0466a42dd8582 0xb8e41281b885bf))) (q (q (w 0x35aa10ac2150371 0x232c0dc42eb8582 0xbce44181b885e3 0x6e217acaa70371) (w 0x1ba40dc42f99c86 0xc0651881b885f7 0x6e2182ca530371 0x20440dc43079d32)) (q (w 0xa4e16082928613 0x6e202cc0590371 0x6940dc430d8fc6 0x1a61608068834b) (w 0x6e218bce230371 0xb0409340e781ce 0xd064f181b8824f 0x23d21a3c6c10371)))))) (q (q (q (q (q (w 0x7c0dc42c18582 0xc7618e81b8803f 0x6e21a6c6f50371 0xd140dc434f8966) (w 0xd461ea81b8868b 0x124a0dcc8130371 0x25221aac3cb1526 0xf21acc94f0016)) (q (w 0xb944af403d821a 0xdc62c383d686bb 0x7ac30e867b1475 0x3240f843778bda) (w 0xd64002895883e3 0x9741318230871b 0xb1e16385aa873f 0xeae27d843b104d))) (q (q (w 0x6be53489bf035d 0x1be21d7c193072d 0xeee35186bf0ace 0x2221e6c8030499) (w 0x19e41114089800a 0x5a459c43d58cd2 0x29a450a815887af 0x187c2f785a482b3)) (q (w 0xcb45ce43d187a2 0x7f439a43d9855e 0x25820fec0b519c6 0x816197832d040a) (w 0x257a1eec4e312bd 0x2c44a143e98092 0xfa61f4890e8163 0xb82102c205121d)))) (q (q (q (w 0x2ce2a080b30c3a 0xb7c1e084750bed 0xf4c05e849901e6 0x15345ab42e18bde) (w 0x14ec29580b28783 0x126424b80f28167 0xfce152886e87e3 0x16a21fcc543081d)) (q (w 0x2ca0e3c621038e 0x293c647864f08ce 0x17bc1e9861d13a2 0x14246ae40b389b2) (w 0x5bc08f868f016a 0xb8624b82e087f7 0x1ab463481051385 0x13e439a83fa820b))) (q (q (w 0x241a1fdc3610206 0x246c4d389950102 0x25b405e836107f6 0xf4c2f781c709b2) (w 0x132426e895f0206 0xbea1fdc4a113e2 0xfe426842fb80de 0x13ac0f18735132a)) (q (w 0x28c0c6808283c7 0x1b42058055013e 0x76c0f188610552 0x27c405e82fb11d6) (w 0x257c26c896d0942 0x16a445981c70992 0xab44c185ef07a6 0x22d202ac4dd0006))))) (q (q (q (q (w 0x338c45187370a3a 0xd3c05a80ed0642 0x16a43088695058e 0x102c1ef844480db) (w 0x61c036830b00de 0x137c081805513da 0x25b449b84a113e2 0x132426e895f09b2)) (q (w 0x20ea02ac5ef07a6 0x1b619086d30bfe 0x1a0400a8939068a 0x3bc03682308147) (w 0x128434a89ed0146 0x184434184c912be 0x25b402a80150b52 0x1a041e984d909ba))) (q (q (w 0x2ba036c5ef1532 0x2f7432b89950c5e 0x228c2a0839d09f6 0x26c6ae8223052a) (w 0x25b41a280e10ede 0x9c43040a38d06 0x76c32b81e304f2 0x23ac3b783a7074a)) (q (w 0xc3407782590462 0x5403680a31272 0x27c434a80bd00aa 0x71c26c896d0942) (w 0x14a41e988b30d8a 0x13244af82ad1306 0x2a64340868309ba 0x239401a40278bde)))) (q (q (q (w 0x1c544ca403586a2 0xc846ae83ab0df2 0x5449c834501c2 0x23aa00ac6810cf6) (w 0x1fc417d873f09d6 0x15342b785791236 0x541fd86fb132a 0x257c4598695017a)) (q (w 0x192c236867b0992 0x27c443081850b52 0x136426e896d0942 0x120c23a8407006a) (w 0x71c54c8681004e 0x257a00ac3d30bde 0x25b426480278a9e 0x6ca01ac4dd09b2))) (q (q (w 0x1fc41ef80558e7e 0x260a036c5750516 0x28e0e981db1bd2 0x17bc0bd851d00d9) (w 0x152057c95f0206 0x24e407987dd07de 0x121c24c83d1097e 0x142445c8d5d068e)) (q (w 0x3b4081869500da 0xd40e580af1146 0x257c00a83d30bde 0x27c426c896d0992) (w 0x27c40b784dd0942 0x128426e84d912da 0x1fc40c28b2a806b 0x120c4308b3d0e7e))))))) (q (q (q (q (q (q (w 0x540e188eb006a 0x25b4264895f0206 0x12844f884d909ba 0x22e407688a2802b) (w 0xfc400a85090a3a 0x25b401a847b08ea 0x1b8200ac4d909ba 0xd634a88b90502)) (q (w 0x11d40f585b30575 0x19ec340803505a2 0x264c30e82850b4a 0xf4c34a80bd002a) (w 0x7aa00ac4dd0bde 0x15d43f8871d1b1a 0x5ec06289950a9a 0x11d4451867b0166))) (q (q (w 0xb4429d85a50352 0xf4c34a861d050a 0x25b425089f10bde 0x132426e895f09b2) (w 0x20ea01ac509002a 0x1563088e471182 0x103c37d84fb0e49 0x5bc4e140af934e)) (q (w 0x2bc4ca86ad0a9a 0x184431080551236 0x14a454c85a90cf6 0x17bc1e980bd1166) (w 0x13644b684a113e2 0x264c28484c912be 0x2be00a84dd006a 0x26cc35380f91d15)))) (q (q (q (w 0x9942d18769039a 0xca419b82a50fce 0x4142ba8ae518d2 0x262449b816f0e2a) (w 0xf8c2a686ad0352 0x2182059c8270892 0x11a40b081850142 0x9241b28251020a)) (q (w 0x14e41f188270166 0x153438788a30a5a 0x38628489950d5a 0x1bf44518361007d) (w 0x19ec1f183ab0a5a 0x169432c88cf0cea 0xf4c34a86210492 0xd44c980af01c2))) (q (q (w 0x25b4264895f002a 0x137425089f109b2 0xce42a9403f8bde 0x14b445180f382f6) (w 0x56c0a041059326 0xfcc43788eb0552 0x15040bd8339018a 0x56e4c9896d1146)) (q (w 0x1bfc2a180fd00d9 0x14e40b788270c7e 0x269c08283e302b6 0xf4c05e80e1007e) (w 0x25b425089f10bde 0x54264895f09b2 0x137401a89930a12 0x54201fc0af0352))))) (q (q (q (q (w 0x27b419781870a9e 0x264c05781a9007e 0x12844f88509006a 0x13744af84d912da) (w 0xfc201ac0150992 0x1a5445c8d5d07a2 0x377a01fc03507a6 0x1fb438585791436)) (q (w 0x5043be805d00c2 0x218401f80b5059e 0x24dc236848308ea 0x61c07c832f1312) (w 0x25b425089f113da 0x132426e895f09b2 0x26cc085406d802a 0x16c3ba88b90816))) (q (q (w 0x10a42308ad7016a 0x257c2f783d30206 0x27c40c380350992 0xcbc26c84dd12da) (w 0x1b425089ed002a 0x260c2dd899480db 0x1b44c98293191e 0x12844f884df13da)) (q (w 0x13744af84d912da 0x6a401a80150992 0x38671685b6815f 0x41605a816f0a69) (w 0x1cf46f28113023d 0xc843ba877d136a 0x40c15781050596 0x21bc17088b9016a)))) (q (q (q (w 0x13644b684a113e2 0xd40d484c912be 0xa940e2801509ba 0x284c6f64105815e) (w 0xea2085c361055e 0x924093811384de 0x73448189830216 0x23ac16f88b9016a)) (q (w 0x17bc01a84df020a 0x540d480af07a6 0xce429a410b89ba 0x1cfc07c89c8824f) (w 0x146c3ee816f0f6a 0x26540598add0a1a 0x102c1ef8c8d081e 0xf44224847503ea))) (q (q (w 0xfc33b8487092e 0x72401588b91aba 0x42c0018017005e 0x3844c9810511d6) (w 0x1a5405e81a9015e 0x12844f885ef07a6 0x13644b68989126e 0x5426484dd12be)) (q (w 0x2ed40894017806a 0xae37d86410c9a 0x25b4250816f13e1 0x228a017c4d909ba) (w 0x2be05a80df024e 0x1c5420584631329 0x3c428e83390052 0xa64af88a30582)))))) (q (q (q (q (q (w 0x452015c9a70055 0xa401589950a9a 0x2d44c1895f015e 0x269c37d402991d6) (w 0x218403283c1132a 0xa423684830c96 0x12844f880bd005e 0x13244af84d912da)) (q (w 0xa144c982ad1166 0x2d42d486210cf6 0x17bc00b8a991aba 0x5426f803507a6) (w 0x104a014c4dd11d6 0x7643ea899b0792 0x6bc146850d0a36 0x27b40c38055065e))) (q (q (w 0x12844f888eb0052 0x13644b68989126e 0x260c00a84c912be 0x13741428993055a) (w 0x357405a85a90c22 0xf4c2f780171532 0x746064029806a 0x266c0e7811f0826)) (q (w 0x143428d81d90faa 0x15419781af051a 0x12844f889ed00da 0x13644b68989126e) (w 0x260c00a84c912be 0x13741428993055a 0x357405a85a90c22 0xf4c2f780171532)))) (q (q (q (w 0x74c0bb402b806a 0x3ac699821b023e 0x14d419c88a3096e 0xac1528103055e) (w 0x257c00a84a113e2 0x137414289930992 0x5c54c8d5d016a 0x7bc01a83d30bde)) (q (w 0x1d5a00ac02f0052 0xe1c16540178e0e 0x6ec475402983e6 0xdac1ed402b91c2) (w 0xd66908702805f 0x2b8202acb150461 0x11ec3118a6b02ae 0x2be26988ea80db))) (q (q (w 0x1b7a059c0d506a9 0x4cc01540bd8532 0xae0a980af135a 0x122406381790ec1) (w 0x2652057c0890a46 0x13644e240d58092 0x133c02489c481bf 0x1bc44af40e189b2)) (q (w 0x3c617e802a81d7 0x250a07cc3210819 0x59c01741058f46 0x42e1ba89ce805f) (w 0x5bc07d837f1371 0x18a438881308227 0x53441188a4822b 0x254c0028962824f))))) (q (q (q (q (w 0x5460bf89c08267 0x54e50a89bf1349 0xb343328c510f29 0xc8414c8ab3072a) (w 0x8ca0adc36d030e 0x7bc2c981eb0a12 0x18742f6892682cf 0x41e0838ad682ff)) (q (w 0x29d443c80cd00f9 0xa5c19e8c82830b 0x22fc36e83110d76 0x127c32c41af94d6) (w 0x1d7c38e86110052 0x112401d87d11012 0x6bc284852f1906 0x49444a88590906))) (q (q (w 0x1754535892512b6 0x1f40c2800b12b2 0xcb444c86870bf2 0x21e40c383210656) (w 0x1ddc271895514ea 0x25642ea818500fa 0x8ac17540298016 0x2c60e817f06ee)) (q (w 0x8144a1417f8d0e 0x29a450a817d0166 0xa406486290e6e 0xc840bf89570baa) (w 0x25540c3800b12b2 0x7bc2fc887909c6 0x502014ca750716 0x452059c0c900c6)))) (q (q (q (w 0x1e7439f875f03ba 0x255c3a4810682fb 0x9b44a1853b05ba 0x2c4ac80c9019a) (w 0xa453a81ef10f2 0x18c45ea83ce820f 0x7dc3d2851514e6 0x12341b382830402)) (q (w 0x4c45f882b30156 0x2cc08a83950736 0x1dd4547814100be 0x29a43ca87ed1502) (w 0xb3c3be873d023e 0x9dc3e240ab830e 0x256c03e80ab12c6 0x25540058959124a))) (q (q (w 0x7bc2fc887909c6 0x41c0148a750716 0x7cc63c864e8157 0x24d4201880503fe) (w 0x12bc2c0894302b2 0x16a42d38509078a 0x6a43a4861d0b26 0x1a1c01481070156)) (q (w 0x25540c3800b12b2 0x29d443c81ef09c6 0x56c0b340298bf2 0x5403e805912c6) (w 0x10c2c98509117e 0x138c4aa8a7510f2 0x256401481db03de 0xcf411b40298016)))))))) (q (q (q (q (q (q (q (w 0x188c3128e5f1906 0x1b7436f86bb0d7a 0xac2fd8687117e 0x137408240ab8052) (w 0x167a059ca7510f2 0x1f343fd87fd078e 0x3fc2a88c33053a 0x1f343fe859e820b)) (q (w 0x7f2083cc670796 0x6a43088107020a 0x2d41b689a90db6 0xc04155867305e6) (w 0x160c05980770686 0x61c343892512b6 0x2564014802b0bf6 0x21e426e89430016))) (q (q (w 0x1424271895514ea 0x320a059c3210156 0x19ec35d81bf07a2 0xc84059895703d6) (w 0x2ce014802b0d0e 0x6fc36a881b1475 0x18742fd867b0d76 0x19d41098840820b)) (q (w 0x10ec7288a3b0b86 0x41e30e85fb087e 0x52467280190769 0x3dc3a28a81024a) (w 0x142c3be873701fe 0x61c1a189b102b2 0xf1401a4115818e 0x45433a8a3f1476)))) (q (q (q (w 0x250c53a887912aa 0x14bc64141158b16 0x41c08a889913ce 0x18740828c910a12) (w 0xa401585fb09c6 0x1d0a082c0b309ba 0x258c1a1836d055e 0x303c36d8a290ce6)) (q (w 0x21e40c38687117e 0x17ec271895514ea 0x13744a180290056 0x2a0401d41078166) (w 0x26c40ac877d0e6e 0x39a43f2403b819a 0xc0412183090062 0x1b5c01d80770686))) (q (q (w 0x14bc6418449020e 0x17ec0c3895b0a7a 0x13744a180290056 0x138c4aa8a7510f2) (w 0x142408289570166 0xf1c1e5823c8063 0xdb401a89a90eb6 0xe4201ac0c7030e)) (q (w 0x361404b8079125e 0x4940a48c670e22 0x3fc07b87451502 0x142c3be87950e6e) (w 0x258c18389b102b2 0xc444c80c7006a 0x61c492895b0a12 0x21e4014802b0bf6))))) (q (q (q (q (w 0x2cc271895514ea 0x13744a1810512ae 0x258c3d183068063 0x24944ad8519006a) (w 0x250c014802b0bf6 0x255453a887909ba 0x4144ab80b309c6 0x22643d182988053)) (q (w 0x250c01880ab0052 0x84453a887909ba 0xc60668cda8053 0xaa01ac74d1091) (w 0x200c112403b8442 0xc7437d407994a2 0x2ce152802a8157 0xc5207fc1c30055))) (q (q (w 0x1ac404441058a3a 0x1e5432f8ad8820f 0x89208ac395173a 0xea2098c66b0cfe) (w 0x5064d38237179a 0x1f74068874d0259 0xd8408680871766 0x28ac0a083a90472)) (q (w 0x209a068c54f1312 0x1bec1dc850308ce 0x8b41c1831f17ba 0x62c43088a301a2) (w 0x253c28b8397075e 0x9f407389f712da 0x29dc25c84a700f2 0xbd40eb81310602)))) (q (q (q (w 0x27ba03cc3170342 0x2184451851d01a2 0xe5c1d789f70316 0x29dc253896d05ae) (w 0xbd40eb81310602 0x1e412e83170342 0x153c4a240798092 0x39e1ae894e81a3)) (q (w 0x29da096c10d120d 0x41445141318bc2 0x49c57241058d5a 0x25c2093c6ad0102) (w 0x26520a0ca770bc2 0x1e603c84e90262 0x195432b85ef0c59 0x26cc3f3857308da))) (q (q (w 0x5842a183b9010e 0x28ac1cb864119da 0x23340a6876f134e 0x26c53b84b912da) (w 0x200c4fb82270452 0x139403c84e90942 0x117401f894e8293 0x269c3208b370cae)) (q (w 0x1e440182290ede 0x21a451582f10292 0xfe03c8227022e 0x18b42d083d50155) (w 0x33b41dc84050caa 0x12e43b789a70c82 0x1e4401822914ee 0xfe0eb803f09ca)))))) (q (q (q (q (q (w 0xfa055c1a51175 0x2ac03c82271456 0x59442d403f8292 0x49a0a4c1731136) (w 0x12e444b895302d2 0x13840968994824f 0x5041b08081024e 0x12e40eb80ab057a)) (q (w 0x200c4fb809b14ee 0x64c01f84e500f2 0x229c28b8cf08157 0x26c4d0848912e2) (w 0x139403c880313ee 0x2ae53b80ab007e 0x229c28e810d1949 0x29dc25c80810262))) (q (q (w 0x200c4fb809b0642 0x2ac0a4803f0282 0xfe03c809b09ca 0x35203cc01512f1) (w 0x65408b8869072e 0x1241728a428103 0x204372803f14ee 0x25b4574830e8103)) (q (w 0x204274803f016a 0xfc2748a4314ee 0x2062fd802a807f 0x15a41fb867b1791) (w 0x49e08682d28157 0x4b637d8a650879 0x1e22098c01512c9 0x153c4e7810d064a)))) (q (q (q (w 0x5264d383ac8283 0x21ea0a6c00b12b1 0x216a0acc17502da 0x21ea0adc84b030e) (w 0x22120b2c1830312 0x24e20b3c8a302f2 0x1374466416989a6 0x5a60b487e482e7)) (q (w 0x5cc0bcc7b90112 0x108c26e882682e7 0x5ce0b98417083a 0x5e20bfc5fd0055) (w 0x1e8c3dc417382e6 0x60e26e835282f3 0x9320adc16502b5 0xe146634165834e))) (q (q (w 0x16600a8058830b 0x1d420c4c4a30111 0x5b463041938c02 0x6863008c74832b) (w 0x22208cc54d0231 0xa6c01541a38346 0x69e0de802a834b 0xaa0d7c2a30055)) (q (w 0x179c01541b38be2 0x6f617f802a8377 0xaa0dfc2590055 0xa4401541c3854e) (w 0x1d603a802a838f 0xaa035c06b0055 0x704015406f80de 0x7260f2802a8383))))) (q (q (q (q (w 0xaa0e5c1e70055 0x71401541cd83d2 0x1c6038802a838b 0xaa0e7c20f0055) (w 0x864015407780ee 0xae10d802a83af 0x4720ecc1ef04ed 0x3c445b40c7818e)) (q (w 0xce428e815081e3 0x5462748938823b 0x18e404283bf0b91 0x1a840dd87df0786) (w 0x5e426e8938810b 0x1243dd81510fe6 0x10ac07a41799272 0x1fc40838cd31826))) (q (q (w 0x2ec06587d10fba 0x122411d87ff0bbe 0x7760c3810319a2 0x16ec3ef8a8300ee) (w 0x1fd402485f90f76 0x5cc3c883b309c6 0x5e412581510fe6 0x24e4432800b0fde)) (q (w 0x306c359415182d2 0x21604287de82d3 0x5ce059817f0075 0x324090801d0595) (w 0x22a44398710803b 0x5e602486b68243 0xabc0678a6f18cd 0x78e0df83a8819f)))) (q (q (q (w 0x8da0f2c5551a21 0x391a0e3c1a5038e 0x13c05041e78a2e 0xdb4095404f814a) (w 0x7342e6401b8036 0x40c02940a187ea 0x4ae2468c56814b 0x2a0a0e6c4e912d9)) (q (w 0x6d42cd40818102 0x153435341e98c2a 0x166c16286d083df 0x198432e89ab137e) (w 0xaec21d815683e7 0x1ae43118d990db2 0x4dc2d741f594a2 0x1a8c2b3852f109e))) (q (q (w 0x5fc31c80a0826f 0x8dc0d3803a8143 0x49a028c1c900a2 0xd8449641c98a9e) (w 0x18f40e5810083ef 0x6ec0e58c6e83fb 0x7fe070890c8397 0x6cc31081a50cb1)) (q (w 0x8062ed8830834b 0x18e461c8ad504d5 0x83e0c888fa840b 0x542028c05103ad) (w 0x26009800f0012 0x30e421e800f88ee 0x18e429981bb0166 0x4dc03680088027))))))) (q (q (q (q (q (q (w 0x1b635186b90f1a 0x169c1e2868300a9 0x54202ac2530b52 0x1e0088007001a) (w 0x28544df8b470d49 0x159c004400d8a2e 0x6bc03a803a8023 0x75c03781ec835f)) (q (w 0x3ec45541ed8076 0x2f3c24181968427 0x1dbc3208b370cae 0x26c401803f05b2) (w 0x73443d42198452 0xfdc23e8008839b 0x158c5e4867b040a 0x2ac004421b8a66))) (q (q (w 0x22055c6390776 0x8863c681f50776 0x212103c25d040d 0x72c67a8237029e) (w 0x3fc129822f06e2 0x1a8437285870372 0x2aa042c0a10376 0x2cc31c81bb087a)) (q (w 0x2160038084829f 0xc0c1ba837b0ec9 0x1e340fa80108373 0x64a008c6a317e6) (w 0x8c0474193886a 0x26fc0068b490da6 0xabc0d540238a2e 0x2d2460c81928357)))) (q (q (q (w 0xcbc4df851703ce 0x88432082ba8327 0x338a0f3c6a3183a 0x129c38888a901ee) (w 0x4be310812e844f 0x18e429982010011 0x8a629580088403 0x8ae07f81b30055)) (q (w 0x1c40d981c50075 0x1c0dd821a838b 0x87e10f828e8437 0x2d64116ca771109) (w 0xbda117c4d30972 0x5d41b58543033a 0xd2c0ab884f08da 0x188c535832115c2))) (q (q (w 0x1ae43c68137104e 0xe2c11789950d46 0x20ba09bc00709a6 0x1c351894d13a2) (w 0x67609b8a2082af 0x67409b84b900f9 0x55c09a8994826f 0x228c28c894f1146)) (q (w 0x4d626981370a12 0x43a010c0211325 0x4de157810f81f6 0x840cec187065e) (w 0x4d44c985170a3a 0x12e40ce85268043 0x22420cec5170042 0x135c443422f8996))))) (q (q (q (q (w 0x4d4010819d045e 0x4d665f89468043 0x2212036c00700d9 0x11c401b419d89aa) (w 0x8be267896c806f 0x2472010c02109a6 0x5e2119c9110a2e 0x25220bcc4b90042)) (q (w 0x21da11ec9850a2e 0x23244a94243950a 0x93602489108493 0x2cf2128ce271235) (w 0x346c07d87890e7a 0xd5c161818d10c2 0x96600386910a12 0x97645180c50225))) (q (q (w 0x246c4b6857d04b2 0x9660bc88850042 0x48c24a80390001 0x13c4056801d02be) (w 0x1ecc534873d0e96 0x160c3c187891a8e 0x5bc68d80fb06fe 0x4a40e589830aaa)) (q (w 0x2fc34884a1126e 0x1aac33983570a12 0x25e400382af0a0e 0x246c28484b904a2) (w 0xb22000c96d0042 0x1e0c6a38a69027e 0xabc68d80fb06fe 0x25b40bd8555018a)))) (q (q (q (w 0x221412c80011146 0x55c4ca400182f2 0x60bc85090002 0x44a78b591109) (w 0x24ca00ec17912da 0x1c3aa8ba7105e 0x1464451801d132a 0x25b42848001129e)) (q (w 0x60bc80211236 0x26e4194837b1499 0x3ec20985130852 0x144c19b8428803b) (w 0x7607d8413003a 0x25b40008c531325 0x29da000c4cf02f2 0x2c72000c0010972))) (q (q (w 0xdd419a89b50256 0xc439a80cf06f6 0x33844bc894f1372 0x1e340f58c0501f6) (w 0x265435186b90416 0x24dc4c4800104ba 0xabc45180c502f6 0xb44c94021800e)) (q (w 0x228c062817b0042 0x22144b68983055e 0x314089896c8043 0x53c4ca88851146) (w 0xd845fb40218042 0x5bc08989b9132a 0x334510402d81f6 0xc45d3802c8063)))))) (q (q (q (q (q (w 0x86442896d0042 0xb629c852d0011 0x253c49a80250241 0x5fc01584c900b6) (w 0x1cac0d481d303c2 0x28544da87690596 0x1cdc39a837b14d2 0x47c4dc8329066e)) (q (w 0x24dc4c480010852 0x3ec0b782af0166 0x1344ca814f1306 0x264c4b688850062) (w 0xdcc08d40218042 0xae088891a804b 0x264c03680251329 0x253c06680258842))) (q (q (w 0x246c0c380010992 0x25b4442802b1146 0x2ccc6e940218042 0x186a018ca69142a) (w 0xde41c0873f066a 0xf5c40387f112d6 0x84a036c17b0aaa 0x2b64bc80310e6e)) (q (w 0x2654351820b183a 0x2624000891b00da 0x34c4c980cd126e 0x253c010888512da) (w 0xaa036c0070992 0x22144b6806d0716 0x19940f8808e8057 0x26fc25484ad0d96)))) (q (q (q (w 0x1b60668a69142a 0x41ab81650159 0x2cbc036408f819a 0x1cdc01880cd142a) (w 0x264c1a483370426 0x84000891b011e 0x13244a780cd12da 0x8601588a3110a)) (q (w 0x841c581870049 0x253c066802b1146 0x25b444280010992 0x20bc31089328003) (w 0x1c2f7886f0cb2 0x9600389a68043 0xac2015c007046d 0x1c5ee4031800e))) (q (q (w 0x22e003808a80db 0x1162047c00705b1 0x1c1f540ad800e 0x33e00386e6817f) (w 0x4a202cc00700b1 0x1c45b40d3800e 0x44e00389328223 0x1f8208dc0070699)) (q (w 0x1c1e64121800e 0x4ae00381488253 0x86209fc00703e9 0x1c1074149800e) (w 0x3c600380f0829f 0x1420abc007038d 0x1c1024051800e 0x6a6003822082f3))))) (q (q (q (q (w 0x79a008c0070021 0xa7c0104007800e 0x13542678000838f 0x9142cb81928003) (w 0xe542e2879503be 0xcbc0ba82af06d6 0xae320802a8327 0x72e4a484211309)) (q (w 0x61c4a8832f021d 0x1e044a241e7855e 0x6269800083d7 0x12a084c1091309) (w 0xc4c4fd404b818a 0x336c39f83210fe2 0x25b4062817b0c0a 0x292466180e11146))) (q (q (w 0x246c4c98089138a 0x44af8103055e 0x1c344d98cce83e3 0xcf44d880570eea) (w 0x40c1d6814f0642 0xabc3bc88a30166 0x257c0bf84d9129e 0x3844c988850002)) (q (w 0x257c0f886f0829f 0x3240db41f18002 0xf8400e8c570c26 0x1c1c35781df03d2) (w 0x16e408586e30c1e 0x26d44d98a8f024e 0x3f439b87351356 0x160c157854f02de)))) (q (q (q (w 0x7cc2378a1e803b 0x12fc28d86131b0a 0x2a3c2dc80170c1e 0x1914091854f1366) (w 0x3f400e811f0172 0x15dc6c2412782de 0x153c00b86a70a36 0x5bc07e86450246)) (q (w 0xcdc0da8ad6802f 0x42c6f2837b18ae 0x1f9c00b87dd0f16 0x191405c81270eea) (w 0x25e40f8801d023e 0xabc55e894f002a 0x5bc07e8989126e 0x44af8983110a))) (q (q (w 0x140c59189b8802f 0x1afc6938bc906c2 0x209c328802d04ae 0x18e44678401019e) (w 0x265445180150116 0x2af402680f3129e 0x5fc442816f01fa 0x1a44c9891b0166)) (q (w 0x5e000895f002e 0x253c00a805312f1 0x5bc07e89830632 0x44af854f110a) (w 0x1942da401d802e 0x23e41d4886106c2 0x540568639019e 0x3cc4a789951146))))))))) (q (q (q (q (q (q (q (q (w 0x246c2be8abd009a 0x179400b888502de 0x257c00e80691326 0xce402540178002) (w 0x1bdc02b8d28803b 0x2cc0a78657119e 0x246c0c8848102fe 0x202a025c01712da)) (q (w 0xe844ca804b00a6 0x228c26c894f019a 0x3f44c48937003a 0x264c442800112be) (w 0x246c00b896d01c2 0xe844a7401d9306 0x74090899509b2 0x5c4b6800112be))) (q (q (w 0x37c73f40179236 0x12e29a895e803b 0x31400b832d0002 0x5c4518167110a) (w 0x257c00e8992809b 0x9e0008026803b 0x74197804b1109 0x221406680170002)) (q (w 0x9c4b684d9129e 0x15fc28487808097 0x5c000801d02c2 0x25b426c894f0902) (w 0x12c4428543004e 0x10b44d9819a803b 0x1cbc04a87350c6e 0x22407e825b06e6)))) (q (q (q (w 0x18cc287404b830e 0x1c2c38887651bee 0x24dc025406180c2 0x5c026813b1312) (w 0x12e000895f110a 0x26544fd832108c9 0x221400b81870096 0x257c0448a49003a)) (q (w 0x44c989c50a76 0x37c4b6404b809a 0x12e00089930096 0x44af826708c9) (w 0x12c197801d110a 0x30c6d1404b802e 0xf944d987f10a26 0x26bc39a873f0c6e))) (q (q (w 0x17403040958246 0x35b4614866e80bb 0x1f743f8880103de 0x3340d885d502fa) (w 0x57a030c1870172 0x1a9c01c87dd0e9a 0xcac191805d1b0a 0x3f41b98041012a)) (q (w 0x24dc034898300c2 0x2e4064801d1312 0x3344a7801512f2 0x44af89950096) (w 0x7600b8885030e 0x265400e82411325 0x2214000895f002e 0x221402580cd07da))))) (q (q (q (q (w 0x14ec07c89fa803b 0x5c000895f1492 0x12c066894f009a 0x221200ec01d110a) (w 0x744c9832f081a 0x5e000895f002e 0x44e2801d89be 0x2cc07840399326)) (q (w 0x145c17789a28083 0x265435684df129e 0x44af80170a9e 0x7465a894e8097) (w 0x12c02088a30a3a 0x5c000895f0a9e 0x265200ec0391236 0x3aa025c51713b2))) (q (q (w 0x544a7404d8002 0x10540d589790046 0x260c46b878314d2 0x18603c894e80bb) (w 0x35cc28186471145 0x474012839d0746 0x1afc4308d271792 0x209c23684830c22)) (q (w 0x22c61c88cf0ca2 0x17844ca8639015a 0x44af805d0bca 0x1224030405d8ada) (w 0x76c3ba8da1082a 0xabc000895f0832 0x228c08e886080c3 0x44423684830c22)))) (q (q (q (w 0x18e40568c390ca2 0x260a034c0170bca 0x174026806900c2 0x246c01c801d004e) (w 0x76000895f021a 0x9e5d980c11b41 0x17613087cb11ad 0x257c1bf81451379)) (q (w 0x1864ca80390002 0x1944467802d1bb5 0x179431c80ad0802 0x25e4086805d1306) (w 0x1044af801501ca 0x17600080170316 0x122428b810d004d 0x153c157805d129e))) (q (q (w 0xcdc45180610082 0xe436283390652 0x257c4c4891b003a 0x9c200ec0170002) (w 0x292429d89fb0642 0x264c4af8005138a 0x134017803d1146 0x74157800112be)) (q (w 0x22200ec01d02ea 0x13c04840279802 0x5a017c07f1616 0x5e00e896d09ca) (w 0x21e200ec4e910ed 0xa44b0403994ea 0x1c403781508053 0x5c0008210807b)))))) (q (q (q (q (q (w 0x254c55e89708083 0x13e0e58966809b 0x136c4aa8187026d 0x250c0148041065e) (w 0x10202ec0170002 0x26e2020c05d0f46 0x9a400b405d8206 0x14d41b0863a80c3)) (q (w 0xd844dc40698ad6 0xc841d883a902c2 0x6f407e80cd00d2 0x1a602080170166) (w 0x1f1c4d980fd1b01 0x1411989110952 0x1a402080cd0912 0x138c00b406180c2))) (q (q (w 0x2512030c06100d3 0x2bac424835b09ba 0x5c33187890f16 0x3302038c04100c2) (w 0xf6448c889f0642 0x261c0c3868706d6 0x44b38985071a 0x10408180170016)) (q (w 0x1afc10b800880f3 0x1bf431f8239131a 0x152c37f806d1742 0xd8c1b485430a8a) (w 0x61c02e818106c2 0x1040818017094e 0x24626e801680db 0xe3c2a18d6d1499)))) (q (q (q (w 0x1e6c3f88a630186 0xd8c1b48a691366 0x1cf439f83e106c2 0x1b402e87370e6a) (w 0x10408184a719c6 0x17600b869b030e 0x97c3b980930245 0xcac19184bd008a)) (q (w 0x43c0a080730e6a 0x2e4068836b09f2 0x254c0c3805d0192 0x2444a8894b128a) (w 0x40c157806100f2 0x2512022c04100e2 0x114362809103ce 0x1844a0806900c2))) (q (q (w 0x5448940458082 0x40c55e8053121a 0x5c0058049122a 0x310a029c0450082) (w 0x14e00b80530092 0x408484dd0719 0x10202ec0170016 0x114029805d0b76)) (q (w 0x1374271820880c3 0x6c098406983a2 0x14c030805d09b6 0x7aa00dc017008a) (w 0x138c4b48945006e 0x17403080690036 0x11400b800100a6 0x137441c804e8037))))) (q (q (q (q (w 0x6c0058db709c6 0x11400b804903b2 0x4d201bc053022e 0x1040268941014a) (w 0x5c02481d90036 0xdc0298117008a 0x6e00b84e30122 0x82201bc47f0011)) (q (w 0x27c2020c00503fe 0x145c0c940458036 0xe4022808913f2 0x21c4005887f0002) (w 0x600b801b0092 0x600084e9002d 0x8a2007c47d001d 0x2cc32b40178a6e))) (q (q (w 0x15940bc8bc88037 0xb2022c20108ee 0x1fc1508155013a 0x1364cc8b7c805b) (w 0x682027c5bf1561 0x7243f34053885e 0xfc48d405d850e 0x9c4a74061910a)) (q (w 0x4030822d002a 0x15ec2a3805280c3 0x542029cc4d0aea 0x404d83050572) (w 0x187414c821e80d3 0x94c28485171326 0x6cc07f8015129e 0x2b2c02a406d8002)))) (q (q (q (w 0x1560008a15137e 0x30240b4846f028d 0x210c56084f71c22 0x1543ca87830fd2) (w 0xcc41f38beb0aa2 0x2ad41b68321064e 0x435680ff030e 0x8d415f8dac80e3)) (q (w 0x246c04d81bf00e7 0x253c12986ad00e2 0x6cc07f8989002a 0x2e4a03cc00100da) (w 0x104c0ae8e7703c2 0xdac5dc823b17f6 0x15d427b844d01f6 0x262450d807f830e))) (q (q (w 0x1b400a8187129e 0x1e44ca80851306 0x54c3c140918002 0x1fc5be842f0856) (w 0x326c0e1822b03a6 0x2144c1809110c2 0x1e44ca806d1312 0x400a894f09ee)) (q (w 0x315c05d86a48123 0x15432f865d18aa 0x8c04283211306 0x6cc07f89890b16) (w 0x253c4df8c19142a 0x26fc6158001002a 0x1fa43d6879d0f16 0x1b40c380910fe2))))))) (q (q (q (q (q (q (w 0x1e44ca8015129e 0xec03780688047 0x3fc12980b3037e 0x265202ac0010366) (w 0x257c003c00703ca 0x246c01180891326 0x544a7806d00aa 0x187405e40238002)) (q (w 0x253c28485171326 0x1b2a034c001002a 0x1fc441e884900a6 0x1ab455a8331027a) (w 0x94c0394053830e 0x1943f5406d8002 0x1840c389950146 0x28544df8c7280df))) (q (q (w 0x2df45dc8783184a 0x1bc039c4f7030e 0x61c27b8575089a 0x1a402989950146) (w 0x162c00a894f1312 0x14e25380610046 0x89c60c8c2b06dd 0x1e7439f89bf16f2)) (q (w 0x61c3f887e90f5a 0x544a7805300df 0x129c01180691312 0x4003405380c2) (w 0x14c044899312be 0x18400a894f00d2 0x145c5228992800f 0x14e00a894f0a12)))) (q (q (q (w 0xdf412a81190b31 0x40c485804b11ce 0x435686e51312 0x26c02987328097) (w 0x44a034c0011236 0x153c236895f038e 0x253c2ba8c130a86 0x1a44ca816f002a)) (q (w 0x264c48d809b00a6 0xb9c4c140698002 0x18bc0d0801f0f9e 0xcec5488bd9041a) (w 0x1b3c4af8611048e 0x162c356804b0d96 0x26c029813b1312 0x544a789931236))) (q (q (w 0x1fa44df87f10f16 0x1c03487e713aa 0x425380610046 0x2d7c0fb8860803f) (w 0x26c6ca8983115a 0x122464f404b8002 0x12c0b7895f0206 0x1e2c39f801f132a)) (q (w 0x544a780690fe2 0x14c03084a70046 0x4003891b0136 0x404d8164803f) (w 0x14a43ae82028047 0x194456882f0e76 0xaa414f88610226 0x7a025c0a304f6))))) (q (q (q (q (w 0x1e003891b0046 0x544a7851903c9 0x3dc00c8c56803f 0x260c1b48363047e) (w 0x28645ca811f024a 0x1e543c187371b2a 0x340fd871912be 0x1644c98333015e)) (q (w 0x5ec4c48015129e 0x7e00f89950002 0x264a011c0010251 0x7c48d8023020a) (w 0x1c73d88a3094e 0x544a78061022e 0x7b40a481848047 0x3fc04280b3037e))) (q (q (w 0x82029c0010bde 0x3ec025821d08da 0x257c08181a28043 0x5ec28c80530042) (w 0x45c73d801f1236 0x129c03080071146 0x544a78023132a 0x47c0cc8176800f)) (q (w 0x1c0c189fc803f 0x7600a801c8043 0xe2011c4e9000d 0x8c43884d318fa) (w 0x1c00e85170092 0x16ec099401d8042 0x254426980590052 0x12400a8359121a)))) (q (q (q (w 0x134c01440218002 0x7400380210112 0x413182068043 0x134c0ea89528047) (w 0x5412980770102 0x18c06d404b8002 0xa2435a87eb0152 0x4ec00081db01a2)) (q (w 0x14e0c3856d002a 0x14c44b86c30099 0x243402581db00fa 0x1c2025c01506b2) (w 0x13628b879912b6 0x71402881f902a1 0x8c05a81570446 0x2bc24488a7163a))) (q (q (w 0x134c02689630206 0x94c07f80770102 0x12402585170bda 0x1ca026c001030e) (w 0x113407d836b014e 0x145c03789ff09ee 0x11c4ac81db030e 0x134024804b0016)) (q (w 0x124025818909a6 0xc8408c8a24808f 0x1534081806d1766 0x134c48f890f0d5a) (w 0x94c07f80770102 0x448b85170bda 0x41c0338572809b 0x1f1c3f380cb0176)))))) (q (q (q (q (q (w 0x153c0e4801f0d6a 0x134c487810302de 0x11c48a804d03b6 0x2c2c5804b0a2e) (w 0x1c00e84a70092 0x22401440078042 0x180c47e8c16803b 0x145c0ed810303ba)) (q (w 0x11e00082248043 0x8d2025c0010461 0x4076404d8002 0x14e00080ee80a3) (w 0x294202cc0010495 0x412740618002 0x19e000825280c7 0xc2034c0011005))) (q (q (w 0x416a40318002 0x1be00080da80db 0x23a021c0010085 0x416d40718002) (w 0x1e600082e280e7 0xbe2047c0010429 0x418440918002 0x25600083408127)) (q (w 0x37204ec0010235 0x404d40a58002 0x29e00080e88137 0x1da05cc001073d) (w 0x407f40778002 0xfe000803e817b 0x702060c001037d 0x40d340c38002)))) (q (q (q (w 0x326000813e818b 0x522066c00103c5 0x400840cf8002 0x34600081a88023) (w 0x27e2000c0010109 0x134c4b64085800e 0x5643f540db800e 0x1d40ad40dd822e)) (q (w 0x75c02d81d316ca 0x25c40ab836d0076 0x2f403b80810046 0x40c2f6811700ce) (w 0xf14624885a8047 0x374252878500b6 0x32c05d86eb0a3e 0xf841f28a150e7a))) (q (q (w 0x1e0c3c4863507be 0x76c1b582ed0fae 0x162c057889b0046 0x259c2f68969094e) (w 0x251424481030016 0x25541268015000e 0x25144b680db003a 0x8e0428007002a)) (q (w 0x29c0a84075899e 0x45c13387ea814f 0x218c27189c481b7 0x138c07340dd802a) (w 0x8c03a86e5002a 0x364315870a81bf 0x197c15a83930eca 0x1f743c58bef05d2))))) (q (q (q (q (w 0x1e4c41987350f8e 0x12240818d771346 0x362072c1e103be 0xba45ce86350662) (w 0x2c72073c1030476 0x3a60ef80d91516 0x13c065861701e9 0x3a4198875b0636)) (q (w 0x122408185590aba 0x394073865f056e 0x13e081823b06d6 0x2d45e780b90055) (w 0xbb45c9863504f6 0x40c033858b009e 0x260c451826706d6 0x265400080af034a))) (q (q (w 0x138c4a7898912be 0x37408b80150902 0x35c2524001817a 0x2ec3858e1f01b6) (w 0x1e0c31a8a150196 0xbb41ef83e107ca 0x1144c1836b0fae 0x265408184890146)) (q (w 0x162c4a7898912be 0x17bc00080dd002a 0x1d406f84e30902 0x60118085094e) (w 0x6c0f6827303ad 0x4ba00dc0c10166 0x138c48d402b853e 0x148c0b18b74809f)))) (q (q (q (w 0x228c73d848900b6 0x257c4a7810d0076 0x138c06080b300aa 0x218c08b80bd0366) (w 0x246a02ac01501c2 0x1cd2033c9150016 0x21842a1878509a2 0x64402b892d0e1a)) (q (w 0x7a02bc1030136 0x228c73d852302c6 0x253c081811700ae 0x2654015802519ee) (w 0x13c02a81db0092 0x10443180850046 0x1c00080df07d2 0x2652003c01500ea))) (q (q (w 0x17bc0248983008a 0x406f800700ce 0x744e240018046 0x5344af400790c6) (w 0x3a41f08b6e802b 0x40c244808901b2 0x228c73d818e803f 0x257c2448007022e)) (q (w 0x27c23c80368047 0xde510895e8057 0x48a01ac0351821 0x1cd42bc83990132) (w 0xdb419f89c70f26 0xd43794041830e 0x104612844f08a2 0x26241b680fb033e)))))))) (q (q (q (q (q (q (w 0x2fac25385150aaa 0x25b40f2836d030e 0x1ce43f680c6806b 0x1e543cb879b142a) (w 0xdc01a819c8083 0x33201ac95f1236 0x13201bc0690166 0x2540a880530186)) (q (w 0x13e05280a6808b 0x2406184750e51 0x2e9c03c803b017e 0x24c01e80b302fe) (w 0xf9a01dc0010182 0x5bc2aa837f18a6 0x264c4b6803f110a 0xea029c03512be))) (q (q (w 0x14c01a895f011e 0x14ac23c808c8077 0xaa00bc0170a6e 0x1b7c13a86bb0106) (w 0x1ac00b80d300e6 0x18402283890006 0xdc05980c100d2 0xc403894e8007)) (q (w 0x2741b081970aaa 0x22144b686e5006e 0x14c45180c1007e 0x2214021803b006a) (w 0x401a803f12da 0x2c200bc4d30007 0x243c001802909ba 0x134c4aa4017802e)))) (q (q (q (w 0xc02480170006 0xf7426780038bc2 0x48a001c5e10006 0x17c45440178f3e) (w 0x221200bc0170f62 0x25e2014c91b007e 0x137c442402b8002 0x253c0ce8006806b)) (q (w 0x24424d4037806a 0x1e3406486f70012 0x1a8c03080d10022 0x26542d885890716) (w 0x4001895f1326 0x16543c981428013 0xdac2a7868f09f2 0x23c451827f0023))) (q (q (w 0x1ba01dc4b9138a 0x165439a80a90c8a 0x40c2a7801109f2 0xec01b4011830e) (w 0x1fa004c9930012 0x1e0c3c48c030fda 0xcc408a40378a2e 0x2df406c803b8c2a)) (q (w 0xdac5fd823b006e 0x129c28b818701f6 0x8b4235894f1312 0x257c117802b0012) (w 0x64226807a806f 0x1d3c2ba823f012e 0x1cdc3f48b95024a 0x262400681fb0082))))) (q (q (q (q (w 0xccc08b8e7b02ce 0x364a788a30a46 0x253c0048c0112d9 0x22142728037006a) (w 0x1a9c5768b888033 0x106008854f03c2 0x6425384d912da 0x3d2022c4a1006e)) (q (w 0x2bac3228be70e0e 0x1e0c3c48c030e7a 0xec00f8b890fae 0xdac0b681030476) (w 0x253c4c484a7003f 0xac0048037008a 0xf7c70e40098032 0x11c0e7804a8033))) (q (q (w 0x19b43418031009e 0x311c0fe80a10202 0x257c00489830c72 0x11ac0068003132a) (w 0x18e44b680d11326 0x260c35089790436 0x8b44af89950012 0x1a006c0010006)) (q (w 0xd6424484b911b6 0xc6004800d006a 0x153c00887bd0b69 0x6ec31c818706d6) (w 0x26540048983094e 0xc250800d0062 0x1cd43de80e2806b 0x462a7801109f2)))) (q (q (q (w 0xc401a818906b1 0x9fc018c009001a 0x221401889f4806b 0x4b42a18032806f) (w 0x99c58081790df2 0x18e4299800f06d6 0x26544c186a10376 0x12e44e2803112da)) (q (w 0x2401a8037022e 0x260018001001a 0x16fc601870706bd 0x1e4c3ca814b1366) (w 0x31f2006c1030912 0x13844a981330492 0x139c4b884d70072 0x20400188890012))) (q (q (w 0x3e004807700b2 0x20400188d50011 0xc6004807700b2 0xc4269818912c5) (w 0x2040018009001e 0x3e004807700b2 0x16404080030b8d 0x26004800f00ee)) (q (w 0x3e01e80c102e5 0x92018c0031329 0x2940cb4033818a 0x31400781af009a) (w 0x5fc06783a9004a 0x3040388029022e 0xc4004891b0166 0x6c01983a8801f)))))) (q (q (q (w 0x3040bf8481019e 0x246c00780130166 0x247a007c0310012 0x3c02c80770102) (w 0x3c02480030012 0x124008891e8013 0x27c4021893f132a 0x23c400080030012)) (q (w 0x4021400f8006 0x129c00840138012 0x4aa008c9f10026 0x16c0c682a9005a) (w 0x40c275812310c2 0x2404d816f00a2 0x74c00c89828037 0x134420c860d0033))) (w 0x153c00d87351366 0xdc00909ba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,127),(2,16979255381),(3,117661972267093),(4,40),(5,2040039),(6,53337808894544325522603205813044772889),(7,17047396436),(8,6510248001),(9,6510264345),(10,14362132566),(11,8214608648503584993561150522335254),(12,1148554251267006503),(13,77076880182689056412065817),(14,136903559970901),(15,2535563674878353792851176858329113),(16,20771297059783058041876378299754946585),(17,74961296977419445133844502),(19,53332153114689),(21,2031716),(23,515045322516465983159952187537),(24,2081016),(28,14362001432),(31,1581209),(32,31133418915286352401014809),(33,1026874047126118425),(36,2040001),(46,5756068751473229094950),(49,2007253),(54,140204712886465),(62,16710811732),(67,188022998622293),(68,8322211925),(69,140203236368577),(77,12953559197),(85,1148545463832207564),(86,140203236270257),(106,17047232638),(144,140203236532417),(149,9408708775685859410080),(156,140203236532400),(172,123155503390753),(184,9408974512256620175567),(202,175926222913561),(220,119695093600579740726640644),(228,227055661408294),(230,15033171992),(238,20771337624602265345217226194257518617),(278,16643702808),(286,9298194957618987671645),(289,9298113859840010592280),(428,14227914836),(475,8052809885368284702762095335383058),(478,10330568516987066195975),(512,77078319204407881946759340),(524,1860043277261791273),(545,1148557009576845505),(595,67),(629,10330613578272711319569),(656,15201058422391413899296),(676,13134568225872583925796),(688,3837386685926659661849),(726,436899747228958745),(744,906280312266797303404293373993),(762,53332488675393),(771,869298092913451057),(774,1540282755446259737),(802,1261025489527685125),(847,3467936037169352932579636176921313463501062169),(881,1540284404713701401),(905,1842008532686258180),(993,779210707002597512),(1014,3514721),(1046,3481959),(1174,869299194304897169),(1182,257506036793998641153001570312),(1237,3416421),(1241,3383639),(1272,688152),(1380,107599010100150317097787460),(1397,3514711),(1455,1396172513494769689),(1458,2287567419519688425480),(1506,1035945576267300947),(1563,1459212464192790532),(1726,1468229559052197894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753632 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x14244c181db00b9 0x18c4c9806d0886 0x1002012c0091236 0x1fda014c0010bca) (w 0xa44c185490832 0x1b1411c8615035a 0xa6000800912f2 0x112c23985d51591)) (q (w 0x15cc3308d7d186e 0x2bac3f6860d097e 0x6e43c187891356 0x40c4c4854f0052) (w 0x1f0443082a913e2 0x1474000800912f2 0x1c4c3d387af004a 0x191408f80b7076e))) (q (q (w 0x40c08b84eb077a 0x246c00d88a302f6 0x244f8800f09ba 0x106400c86e28037) (w 0x244d9854f0392 0x4400d87350033 0x13744f88013094e 0x13744b6400f801e)) (q (w 0x2512007c4d9001e 0x2434271807d0082 0x253c1ac89210092 0x25b2007c9f1001e) (w 0x4600480010086 0x8b2009c4a1001d 0x25b448d80270022 0x96267801b801e)))) (q (q (q (w 0x3409c827b0329 0x26240b6801f1306 0x4007893712f2 0x257c272888506d6) (w 0x360078013000e 0x8a00fc40902e1 0x4c007895f01fa 0x6c012800c8047)) (q (w 0x1a7a006c0311236 0x17542b08b5f07c2 0x3200dc009001e 0x7744b9402589a6) (w 0x25d44b2887d12ae 0x34012801d0016 0x9e000800f0012 0xe40e682430be9))) (q (q (w 0x13a4012801d0d8a 0xa60078013001a 0x3c00480210085 0xdac00d40218002) (w 0x844aa896902b2 0x9400e85d50052 0x3427484a7004e 0x16b2010c00f0012)) (q (w 0x5443f8bc5047a 0x1b14005802112ce 0x342748025003a 0x174200ac013001e) (w 0x5c1bd882d103a 0x153c0b7801b0fb2 0x15841f08103010e 0x3c00480030baa))))) (q (q (q (w 0x24242748871002f 0x244c00e8911122e 0x243c006800b122a 0x40078015004a) (w 0x2c271800c8017 0x42006c03f0017 0x124442895f099e 0x5a00ac00d0016)) (q (w 0xac0448989094e 0x2c0248885002a 0xba00bc00d001e 0x4ac1c287c3003e) (w 0x64424082a9125a 0x600580010136 0x5ac49e860716c9 0x76c000886100ca))) (q (q (w 0x144ca802b0baa 0x64444280150206 0x12400b896d0136 0x3400180090016) (w 0x5425c8023001e 0x340058049110a 0x2c00180d48003 0x1c28b85208007)) (q (w 0x195c2a7816f0032 0x1794055896d0022 0x22c09080ad0c72 0x221400080031306) (w 0x2c009800f0092 0x1a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h100 h108 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753632 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1008,(R u108 (R u100 Z1853 100) 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3934,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1190,(R u120 (R u100 Z2054 100) 120),(R u121 Z2942 121)⟩,⟨⟨Z521,Z4045,Z521,Z521⟩,Z1439,(R u101 Z2313 101),(R Z3262 u128 128)⟩,⟨⟨Z793,Z4149,Z793,Z793⟩,(R u15 Z1573 15),Z2488,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,(R u101 Z1896 101),(R u120 Z2792 120)⟩,⟨⟨Z403,Z3955,Z403,Z403⟩,(R u120 Z1224 120),Z2117,(R u121 Z3036 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4081,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1500,Z2347,Z3347⟩,⟨(R u85 (R u65 Z862 65) 85),Z1637,Z2580,Z3632⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R u120 Z2841 120)⟩,⟨⟨Z469,Z3999,Z469,Z469⟩,Z1288,(R (R Z2194 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z683,Z4102,Z683,Z683⟩,Z1527,Z2379,Z3445⟩,⟨Z923,(R u101 (R u65 Z1703 65) 101),(R Z2618 u59 59),Z3691⟩⟩,⟨⟨⟨Z152,(R Z3915 u60 60),Z152,Z152⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,Z1340,(R u108 Z2265 108),Z3209⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,Z1553,Z2411,Z3517⟩,⟨(R u27 Z956 27),Z1782,Z2677,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1013 u28 28),(R u108 (R u100 Z1864 100) 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u15 Z318 15),Z3939,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1199,(R u57 Z2067 57),(R u121 Z2974 121)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4065,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,(R Z1444 u91 91),Z2329,Z3319⟩,⟨⟨Z797,(R Z4156 u60 60),Z797,Z797⟩,(R (R Z1605 u79 79) u91 91),Z2537,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2796⟩,⟨⟨(R u1 Z411 1),Z3982,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1228 120),(R (R Z2140 u44 44) u58 58),(R Z3100 u128 128)⟩,⟨⟨Z612,Z4085,Z612,Z612⟩,Z1507,Z2359,Z3372⟩,⟨Z883,(R Z1654 u128 128),Z2590,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),Z1958,Z2858⟩,⟨⟨Z473,Z4008,Z473,Z473⟩,(R (R Z1311 u28 28) u58 58),(R u108 (R u100 Z2251 100) 108),Z3168⟩,⟨⟨Z697,Z4117,Z697,Z697⟩,Z1533,(R u15 Z2386 15),Z3460⟩,⟨Z928,Z1730,Z2641,Z3708⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3920,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1154,(R u101 Z2000 101),(R u121 Z2930 121)⟩,⟨⟨Z502,Z4029,Z502,Z502⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u108 (R u100 Z2269 100) 108),Z3231⟩,⟨⟨(R u15 Z781 15),Z4135,(R u15 Z781 15),(R u15 Z781 15)⟩,(R u27 Z1558 27),Z2425,Z3524⟩,⟨Z972,(R Z1788 u36 36),(R u100 Z2681 100),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1020,(R u37 Z1879 37),Z2753⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3946,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u121 Z2978 121)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4070,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u21 Z1455 21),Z2335,Z3325⟩,⟨⟨Z819,Z4161,Z819,Z819⟩,(R Z1627 u28 28),Z2547,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u37 Z1909 37),Z2823⟩,⟨⟨(R u65 Z450 65),Z3988,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),(R u108 Z2156 108),(R u57 Z3112 57)⟩,⟨⟨(R u15 Z622 15),Z4090,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1515,Z2367,Z3412⟩,⟨Z898,(R Z1658 u128 128),Z2594,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u37 Z1962 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z477,Z4014,Z477,Z477⟩,Z1325,(R u108 Z2255 108),(R Z3183 u58 58)⟩,⟨⟨Z721,Z4122,Z721,Z721⟩,Z1539,Z2390,Z3495⟩,⟨Z934,(R u100 Z1750 100),Z2645,Z3715⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3925,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1166 85),(R (R Z2032 u36 36) u56 56),(R u121 Z2934 121)⟩,⟨⟨Z506,Z4035,Z506,Z506⟩,Z1431,(R u37 Z2285 37),(R Z3235 u64 64)⟩,⟨⟨(R u15 Z785 15),Z4140,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1562,(R (R Z2456 u44 44) u64 64),Z3546⟩,⟨Z990,(R u100 Z1799 100),(R u120 Z2686 120),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1037,(R u101 Z1891 101),(R Z2776 u56 56)⟩,⟨⟨Z372,Z3951,Z372,Z372⟩,Z1219,(R u121 Z2100 121),(R u121 Z2982 121)⟩,⟨⟨Z566,Z4074,Z566,Z566⟩,(R u85 Z1484 85),Z2342,Z3333⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1631 u28 28) u64 64),(R Z2562 u58 58),Z3617⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u37 Z1913 37),(R u120 Z2837 120)⟩,⟨⟨Z462,Z3995,Z462,Z462⟩,(R u121 Z1268 121),Z2170,(R u121 Z3132 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4098 u60 60),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1519,Z2373,Z3434⟩,⟨Z904,(R u37 (R u1 Z1677 1) 37),Z2604,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u37 Z1974 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z481,Z4019,Z481,Z481⟩,Z1336,(R u108 (R u100 Z2260 100) 108),(R Z3205 u128 128)⟩,⟨⟨(R u15 Z743 15),Z4126,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1543,(R u15 Z2395 15),Z3509⟩,⟨(R u27 Z944 27),Z1755,(R (R (R Z2672 u36 36) u56 56) u60 60),Z3721⟩⟩,⟨⟨⟨Z261,Z3930,Z261,Z261⟩,(R u85 Z1171 85),(R u120 Z2047 120),(R u121 Z2938 121)⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,Z1435,Z2299,(R Z3258 u128 128)⟩,⟨⟨Z789,(R Z4145 u60 60),Z789,Z789⟩,(R u15 Z1569 15),(R (R Z2460 u44 44) u64 64),Z3566⟩,⟨Z996,Z1817,(R u120 (R u100 Z2690 100) 120),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1010 u28 28),(R u108 (R u100 Z1855 100) 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3935,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u120 (R u100 Z2056 100) 120),(R u121 Z2943 121)⟩,⟨⟨(R u27 Z522 27),(R Z4047 u60 60),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1440,(R u101 Z2317 101),Z3263⟩,⟨⟨Z794,(R Z4151 u60 60),Z794,Z794⟩,Z1583,(R u57 Z2490 57),Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u101 Z1898 101),(R u120 Z2793 120)⟩,⟨⟨Z404,(R Z3958 u60 60),Z404,Z404⟩,Z1225,Z2135,(R u121 Z3037 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4082,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1501,Z2348,Z3351⟩,⟨(R u85 (R u65 Z868 65) 85),Z1638,Z2586,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1081 21),(R u101 Z1939 101),(R u120 Z2842 120)⟩,⟨⟨Z470,Z4000,Z470,Z470⟩,Z1294,(R (R Z2195 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z684,Z4114,Z684,Z684⟩,Z1529,Z2382,Z3449⟩,⟨Z924,(R u101 (R u65 Z1704 65) 101),Z2630,Z3696⟩⟩,⟨⟨⟨Z155,Z3916,Z155,Z155⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,(R u27 Z1352 27),(R u108 (R u100 Z2266 100) 108),(R Z3210 u128 128)⟩,⟨⟨(R u15 Z778 15),Z4132,(R u15 Z778 15),(R u15 Z778 15)⟩,(R u27 Z1554 27),Z2414,Z3519⟩,⟨Z959,Z1784,(R u120 Z2678 120),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1014 u28 28),(R u100 Z1867 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3942,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1205 u56 56),(R u57 Z2070 57),(R u121 Z2975 121)⟩,⟨⟨(R u15 Z530 15),Z4066,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1445 u91 91),Z2330,Z3321⟩,⟨⟨Z815,(R Z4157 u60 60),Z815,Z815⟩,Z1606,Z2541,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2797⟩,⟨⟨(R u1 Z421 1),Z3983,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,(R (R Z2141 u44 44) u58 58),Z3105⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,Z1511,Z2361,Z3380⟩,⟨Z894,(R Z1655 u128 128),Z2591,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R u120 Z2888 120)⟩,⟨⟨Z474,(R Z4011 u60 60),Z474,Z474⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2252 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z701,Z4118,Z701,Z701⟩,Z1536,Z2387,Z3465⟩,⟨Z929,Z1732,Z2642,Z3710⟩⟩,⟨⟨⟨Z173,Z3921,Z173,Z173⟩,(R u85 Z1156 85),Z2009,(R u121 Z2931 121)⟩,⟨⟨Z503,(R Z4031 u60 60),Z503,Z503⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u108 Z2272 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u15 Z782 15),Z4136,(R u15 Z782 15),(R u15 Z782 15)⟩,(R u27 (R u15 Z1559 15) 27),(R Z2430 u79 79),Z3525⟩,⟨(R Z983 u91 91),(R u100 Z1796 100),Z2682,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1026,(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z359,Z3947,Z359,Z359⟩,Z1216,(R u57 Z2083 57),(R u121 Z2979 121)⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4071,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R u21 Z1456 21),Z2336,Z3327⟩,⟨⟨Z820,(R Z4165 u60 60),Z820,Z820⟩,(R (R Z1628 u28 28) u64 64),Z2551,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u37 Z1910 37),Z2824⟩,⟨⟨Z455,Z3989,Z455,Z455⟩,(R u57 Z1245 57),(R u108 Z2158 108),(R u57 Z3117 57)⟩,⟨⟨(R u15 Z631 15),Z4091,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1516,Z2370,Z3417⟩,⟨Z899,Z1659,Z2598,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u120 Z2908 120)⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,Z1328,(R u108 (R u100 Z2257 100) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z722,Z4123,Z722,Z722⟩,Z1540,(R u15 Z2391 15),Z3500⟩,⟨Z936,(R u100 Z1752 100),Z2647,Z3716⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3926,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1168 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2935 121)⟩,⟨⟨Z507,Z4036,Z507,Z507⟩,Z1432,(R u37 Z2287 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u15 Z786 15),Z4141,(R u15 Z786 15),(R u15 Z786 15)⟩,(R u15 Z1563 15),(R Z2457 u44 44),Z3547⟩,⟨Z992,(R u100 Z1800 100),(R u100 Z2687 100),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u101 Z1892 101),(R Z2777 u56 56)⟩,⟨⟨Z375,Z3952,Z375,Z375⟩,(R u120 Z1221 120),(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨⟨(R Z586 u28 28),(R Z4076 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1488 85),Z2343,Z3337⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1632 u28 28) u64 64),(R Z2563 u58 58),Z3618⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u120 Z2838 120)⟩,⟨⟨Z463,Z3996,Z463,Z463⟩,(R u121 Z1271 121),Z2188,(R u121 Z3137 121)⟩,⟨⟨Z671,Z4099,Z671,Z671⟩,Z1521,Z2374,Z3436⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),Z2613,Z3670⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z484,Z4020,Z484,Z484⟩,Z1337,(R u108 Z2261 108),(R Z3206 u128 128)⟩,⟨⟨(R u15 Z747 15),Z4127,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1544,Z2399,Z3510⟩,⟨(R u27 Z945 27),Z1758,(R u120 Z2674 120),Z3722⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3931,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,(R u120 (R u100 Z2049 100) 120),(R u121 Z2939 121)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4042,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,Z1436,(R u101 Z2304 101),(R Z3259 u128 128)⟩,⟨⟨Z790,Z4146,Z790,Z790⟩,(R u27 (R u15 Z1570 15) 27),(R (R Z2461 u44 44) u64 64),Z3568⟩,⟨Z999,(R u100 Z1845 100),(R u120 Z2691 120),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1011 u28 28),(R u108 (R u100 Z1861 100) 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u15 Z305 15),(R Z3937 u60 60),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1194,(R u120 Z2057 120),(R u121 Z2945 121)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4048,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,(R Z1441 u91 91),(R u101 Z2320 101),Z3317⟩,⟨⟨Z795,Z4152,Z795,Z795⟩,Z1588,Z2511,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),(R u101 Z1901 101),(R u120 Z2794 120)⟩,⟨⟨Z405,Z3959,Z405,Z405⟩,(R u120 Z1226 120),(R (R Z2138 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4083,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1503,Z2353,Z3353⟩,⟨(R u85 (R u65 Z873 65) 85),Z1643,Z2588,Z3639⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1083 21),(R u101 Z1940 101),Z2849⟩,⟨⟨Z471,Z4004,Z471,Z471⟩,Z1305,(R u108 Z2201 108),Z3158⟩,⟨⟨Z687,Z4115,Z687,Z687⟩,Z1530,Z2383,Z3456⟩,⟨Z925,Z1712,Z2636,Z3703⟩⟩,⟨⟨⟨Z158,Z3917,Z158,Z158⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z498,Z4027,Z498,Z498⟩,(R u27 Z1358 27),(R u108 (R u100 Z2267 100) 108),Z3211⟩,⟨⟨(R u15 Z779 15),Z4133,(R u15 Z779 15),(R u15 Z779 15)⟩,(R u15 Z1556 15),Z2416,Z3521⟩,⟨Z968,Z1785,(R u120 (R u100 Z2679 100) 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1015 u28 28),(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z3943,Z333,Z333⟩,(R Z1206 u56 56),(R u57 Z2074 57),(R u121 Z2976 121)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4068,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,(R u21 Z1449 21),Z2332,Z3322⟩,⟨⟨Z817,Z4158,Z817,Z817⟩,Z1608,Z2542,Z3598⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2804⟩,⟨⟨(R u1 Z424 1),Z3984,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,(R (R Z2143 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨(R u15 Z619 15),Z4087,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1512,Z2362,Z3388⟩,⟨Z896,(R Z1656 u128 128),Z2592,Z3649⟩⟩,⟨⟨⟨Z113,Z3896,Z113,Z113⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u120 Z2889 120)⟩,⟨⟨Z475,(R Z4012 u60 60),Z475,Z475⟩,(R Z1313 u58 58),(R u108 Z2253 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z710,Z4119,Z710,Z710⟩,Z1537,Z2388,Z3467⟩,⟨Z930,(R Z1734 u36 36),Z2643,Z3712⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3922,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1157 85),Z2011,(R u121 Z2932 121)⟩,⟨⟨Z504,Z4032,Z504,Z504⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2276,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u15 Z783 15),(R Z4138 u60 60),(R u15 Z783 15),(R u15 Z783 15)⟩,(R u27 Z1560 27),Z2435,Z3540⟩,⟨(R Z988 u91 91),(R u100 Z1797 100),(R u120 Z2684 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1030,(R u101 Z1889 101),Z2771⟩,⟨⟨Z360,Z3948,Z360,Z360⟩,(R u120 Z1217 120),Z2086,(R u121 Z2980 121)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4072,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R u85 Z1475 85),Z2340,Z3328⟩,⟨⟨Z822,(R Z4166 u60 60),Z822,Z822⟩,(R (R Z1629 u28 28) u64 64),Z2557,Z3615⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R Z2829 u56 56)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,(R u57 (R u27 Z1248 27) 57),Z2161,(R u57 Z3118 57)⟩,⟨⟨(R Z643 u5 5),Z4093,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1517,Z2371,Z3432⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),Z2600,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z479,Z4016,Z479,Z479⟩,Z1331,(R u108 (R u100 Z2258 100) 108),Z3192⟩,⟨⟨Z723,Z4124,Z723,Z723⟩,Z1541,(R u15 Z2392 15),Z3505⟩,⟨(R u27 Z941 27),(R u100 Z1753 100),Z2651,Z3718⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3927,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1169 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2936 121)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,Z1433,(R u37 Z2290 37),(R Z3237 u59 59)⟩,⟨⟨(R u15 Z787 15),Z4142,(R u15 Z787 15),(R u15 Z787 15)⟩,(R u27 (R u15 Z1565 15) 27),(R (R Z2458 u44 44) u64 64),Z3563⟩,⟨Z993,(R u100 Z1801 100),Z2688,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1039,(R u101 Z1894 101),(R u120 Z2790 120)⟩,⟨⟨Z400,Z3953,Z400,Z400⟩,Z1222,(R u121 Z2109 121),(R u121 Z3027 121)⟩,⟨⟨(R Z587 u44 44),Z4077,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1490 85),Z2345,Z3339⟩,⟨(R u21 (R u1 Z847 1) 21),Z1633,(R Z2565 u58 58),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨⟨Z465,Z3997,Z465,Z465⟩,(R u121 Z1280 121),(R (R Z2191 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z678,Z4100,Z678,Z678⟩,Z1524,Z2375,Z3437⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),(R Z2615 u59 59),Z3689⟩⟩,⟨⟨⟨Z146,Z3911,Z146,Z146⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z491,Z4023,Z491,Z491⟩,Z1338,(R u108 (R u100 Z2263 100) 108),(R Z3207 u128 128)⟩,⟨⟨(R u15 Z748 15),Z4128,(R u15 Z748 15),(R u15 Z748 15)⟩,Z1545,(R u15 Z2400 15),Z3512⟩,⟨Z946,Z1763,Z2675,Z3724⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3932,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1187,(R u120 Z2051 120),(R u121 Z2940 121)⟩,⟨⟨(R u15 Z519 15),Z4043,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1437,(R u101 Z2307 101),(R Z3260 u128 128)⟩,⟨⟨Z791,Z4147,Z791,Z791⟩,(R u27 Z1571 27),(R u108 Z2474 108),Z3569⟩,⟨Z1001,(R u108 (R u100 Z1846 100) 108),(R u120 (R u100 Z2692 100) 120),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1012,(R u108 (R u100 Z1862 100) 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u15 Z308 15),Z3938,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1196,Z2064,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z528 27),Z4049,(R u27 Z528 27),(R u27 Z528 27)⟩,(R Z1443 u91 91),Z2325,Z3318⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,(R (R Z1600 u79 79) u91 91),(R u121 Z2516 121),Z3577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z408 1),Z3960,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1227 120),(R Z2139 u44 44),(R u108 Z3088 108)⟩,⟨⟨(R u108 Z604 108),Z4084,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1504,Z2354,Z3359⟩,⟨(R u85 (R u65 Z875 65) 85),Z1644,Z2589,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u101 Z1941 101),Z2850⟩,⟨⟨Z472,Z4007,Z472,Z472⟩,(R (R Z1310 u28 28) u58 58),Z2222,Z3167⟩,⟨⟨Z690,Z4116,Z690,Z690⟩,Z1532,Z2385,Z3458⟩,⟨Z927,Z1729,Z2639,Z3707⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3918,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1145 21),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z501,Z4028,Z501,Z501⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u108 Z2268 108),Z3227⟩,⟨⟨(R u15 Z780 15),Z4134,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1557,Z2420,Z3522⟩,⟨Z969,(R Z1787 u36 36),(R u120 Z2680 120),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1017,(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z336,Z3944,Z336,Z336⟩,Z1213,(R u57 Z2076 57),(R u121 Z2977 121)⟩,⟨⟨(R u27 Z532 27),Z4069,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u21 Z1452 21),Z2333,Z3323⟩,⟨⟨Z818,Z4160,Z818,Z818⟩,Z1609,Z2545,Z3602⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z2806⟩,⟨⟨(R u65 Z449 65),Z3987,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2154 108),(R u57 Z3111 57)⟩,⟨⟨(R u15 Z621 15),Z4089,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1513,Z2365,Z3395⟩,⟨Z897,(R Z1657 u128 128),Z2593,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3899,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z476,Z4013,Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),(R u108 (R u100 Z2254 100) 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z718,(R Z4121 u60 60),Z718,Z718⟩,Z1538,(R u15 Z2389 15),Z3488⟩,⟨Z932,(R Z1735 u36 36),Z2644,Z3713⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3923,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1159 85),Z2026,(R u121 Z2933 121)⟩,⟨⟨Z505,Z4033,Z505,Z505⟩,(R (R u27 Z1367 27) u59 59),(R u37 Z2278 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u15 Z784 15),Z4139,(R u15 Z784 15),(R u15 Z784 15)⟩,(R u15 Z1561 15),Z2439,Z3545⟩,⟨Z989,(R u100 Z1798 100),(R u120 (R u100 Z2685 100) 120),Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,Z1036,(R u101 Z1890 101),Z2773⟩,⟨⟨Z365,Z3950,Z365,Z365⟩,(R u120 Z1218 120),(R u121 Z2096 121),(R u121 Z2981 121)⟩,⟨⟨Z565,Z4073,Z565,Z565⟩,(R u85 Z1482 85),Z2341,Z3331⟩,⟨⟨(R Z825 u79 79),Z4167,(R Z825 u79 79),(R Z825 u79 79)⟩,(R Z1630 u64 64),Z2560,Z3616⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),(R Z2830 u56 56)⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,(R u57 (R u27 Z1251 27) 57),Z2168,(R u57 Z3124 57)⟩,⟨⟨Z654,(R Z4097 u60 60),Z654,Z654⟩,Z1518,Z2372,Z3433⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),Z2601,Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z480,Z4017,Z480,Z480⟩,Z1335,(R u108 Z2259 108),Z3204⟩,⟨⟨(R u15 Z734 15),Z4125,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1542,Z2394,Z3508⟩,⟨Z943,(R u100 Z1754 100),(R (R Z2669 u56 56) u60 60),Z3719⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3929,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1170 85),(R u120 Z2045 120),(R u121 Z2937 121)⟩,⟨⟨(R u27 Z515 27),Z4040,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1434,(R u37 Z2291 37),Z3257⟩,⟨⟨Z788,Z4143,Z788,Z788⟩,(R u27 Z1566 27),(R Z2459 u64 64),Z3564⟩,⟨Z995,Z1808,(R u100 Z2689 100),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1040,(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨Z402,Z3954,Z402,Z402⟩,(R u120 Z1223 120),Z2112,(R u121 Z3028 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4078,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1496,Z2346,Z3341⟩,⟨(R u21 (R u1 Z849 1) 21),Z1634,(R Z2566 u58 58),Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1079 21),(R u101 Z1936 101),(R u120 Z2840 120)⟩,⟨⟨Z466,Z3998,Z466,Z466⟩,(R Z1282 u91 91),(R (R Z2193 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z681,Z4101,Z681,Z681⟩,Z1525,Z2377,Z3439⟩,⟨Z922,(R u101 (R u65 Z1698 65) 101),(R Z2616 u59 59),Z3690⟩⟩,⟨⟨⟨Z149,Z3913,Z149,Z149⟩,(R u21 Z1132 21),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z492,Z4024,Z492,Z492⟩,Z1339,(R u108 (R u100 Z2264 100) 108),(R Z3208 u128 128)⟩,⟨⟨(R u15 Z749 15),(R Z4130 u60 60),(R u15 Z749 15),(R u15 Z749 15)⟩,Z1546,(R u15 Z2401 15),Z3515⟩,⟨(R u27 Z954 27),Z1765,(R u100 Z2676 100),Z3739⟩⟩,⟨⟨⟨Z287,Z3933,Z287,Z287⟩,Z1188,(R u120 Z2053 120),(R u121 Z2941 121)⟩,⟨⟨(R u27 Z520 27),Z4044,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1438,(R u101 Z2311 101),(R Z3261 u128 128)⟩,⟨⟨Z792,Z4148,Z792,Z792⟩,(R u27 (R u15 Z1572 15) 27),(R Z2485 u128 128),Z3570⟩,⟨Z1005,(R u108 (R u100 Z1849 100) 108),(R u100 Z2693 100),Z3782⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
