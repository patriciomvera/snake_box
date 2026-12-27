import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2753081 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227783764) (lf 155653) (lf 155653)) (lf 10920940892388331929636) (lf 6107619411) (lf 3227941)) (node (lf 11342585993) (lf 11879686313) (lf 123709890928797) (lf 3375445)) (node (lf 99516339626117) (lf 68723570810909) (lf 13208364209916567371814) (lf 3408255)) (node (lf 2214830105) (lf 118761216049288) (lf 141304224522429) (lf 704547))) (node (node (node (lf 2483200005) (lf 15033221216) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 990910679573102740) (lf 3457327)) (node (lf 1187857) (lf 1387141674136010772) (lf 69825364451415) (lf 3375457)) (node (lf 10268893331) (lf 4228309039) (lf 13429720636300764741676) (lf 9664512016)) (node (lf 1008894837687255184) (lf 5436448781) (lf 2105569) (lf 13087604776))) (node (node (node (lf 4764803079) (lf 1032299) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 6376104027) (lf 3506487)) (node (lf 10403094675) (lf 1396149973036613654) (lf 123709890896033) (lf 3424615)) (node (lf 7969714099905612644488) (lf 565315) (lf 17248690353) (lf 125354526933016)) (node (lf 88253503491431971867082756) (lf 7449731143) (lf 3383707) (lf 125356405981236))) (node (node (lf 22541666230281) (lf 7449600047) (lf 68725987057741) (lf 3293509)) (node (lf 46732801187861) (lf 12685107355) (lf 59930162274341) (lf 3424627)) (node (lf 85837127537679366701088780) (lf 15369543813) (lf 17181638840) (lf 125354795368476)) (node (lf 56627600613383) (lf 14027448465) (lf 3375385) (lf 1032246)))) (node (node (node (node (lf 1597573) (lf 14227955796) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 1744981) (lf 3326247)) (node (lf 24740957921293) (lf 3691421747) (lf 139103053717709) (lf 3490133)) (node (lf 6641530511650192507012) (lf 139100906021045) (lf 197919140266084) (lf 83572547584016)) (node (lf 2214797329) (lf 12175328519692063703106) (lf 140754468700348) (lf 15301640227))) (node (node (node (lf 9463472261) (lf 15033417824) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 1540282755446259734) (lf 3277107)) (node (lf 97317584773257) (lf 103915996881045) (lf 15101321435) (lf 3514795)) (node (lf 10330320810210796666888) (lf 69823216672815) (lf 16980484301) (lf 9664708624)) (node (lf 811043) (lf 7315628109) (lf 3227907) (lf 125355600674856))) (node (node (lf 10134560903) (lf 12684992677) (lf 14967087323) (lf 3211583)) (node (lf 29138736029715) (lf 12416622745) (lf 8302034753247350751392) (lf 3228009)) (node (lf 7969822190145161560200) (lf 1614019) (lf 140753461969072) (lf 138548666662936)) (node (lf 125906229469349) (lf 16040730831) (lf 3326217) (lf 138550545711156))) (node (node (lf 92918464454791) (lf 12819226767) (lf 51132995575837) (lf 3342663)) (node (lf 86321931657363) (lf 4094124061) (lf 13134568224772871192612) (lf 3449251)) (node (lf 88521223348365) (lf 1630279) (lf 8523833435) (lf 138548935098396)) (node (lf 88858040197222780681601030) (lf 1712333) (lf 3490073) (lf 1597526)))) (node (node (node (node (lf 1335443) (lf 15033172054) (lf 1335443) (lf 1335443)) (lf 828759099802173604) (lf 1531270608053633044) (lf 3457321)) (node (lf 112710479126669) (lf 3691405331) (lf 9298167940976811344076) (lf 3424599)) (node (lf 47830433718291) (lf 139100905971869) (lf 909419) (lf 92368640737296)) (node (lf 10805813393) (lf 1695939) (lf 1720444884832075870) (lf 1925283))) (node (node (node (lf 11074117765) (lf 138553766936676) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 1777877) (lf 3424565)) (node (lf 7674638256168252850316) (lf 103366241058964) (lf 53332690051105) (lf 3375461)) (node (lf 1261025489527668744) (lf 4094042145) (lf 69826438291535) (lf 92369177608216)) (node (lf 29140078370853) (lf 14832738501) (lf 3318163) (lf 138549740404776))) (node (node (lf 11208417415) (lf 1433647) (lf 68725987057755) (lf 3440961)) (node (lf 46732801122323) (lf 4094124083) (lf 9445746396616225063072) (lf 3342701)) (node (lf 1270064576834265106) (lf 55531042021381) (lf 1007667) (lf 92369446043676)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 3522833) (lf 14227767350))) (node (node (lf 11342520455) (lf 3288703017) (lf 123709890978005) (lf 3260747)) (node (lf 117108525670547) (lf 4094074925) (lf 15369535652) (lf 3391869)) (node (lf 6936696433977169445004) (lf 13893165191) (lf 68727732019293) (lf 12080021539)) (node (lf 1384489) (lf 14027432081) (lf 3244315) (lf 15302418532)))) (node (node (node (node (lf 872488965) (lf 1925206) (lf 872488965) (lf 872488965)) (lf 828759099802157192) (lf 121510330671253) (lf 3244331)) (node (lf 1216014783430647814) (lf 33538661720085) (lf 69825498701915) (lf 3359067)) (node (lf 47832446984211) (lf 1135011022429847708) (lf 1958123) (lf 116557896908816)) (node (lf 15100813457) (lf 1679437) (lf 14093884496544365527102) (lf 1335422))) (node (node (node (lf 7231862348606289805445) (lf 16912449638) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288702989) (lf 15101272217) (lf 3359031)) (node (lf 1543675923) (lf 34638307581975) (lf 1585320401457250336) (lf 3506533)) (node (lf 101715094446217) (lf 1441185969645944864) (lf 16040714415) (lf 13087473688)) (node (lf 55528088969221) (lf 5436465223) (lf 3449251) (lf 13087703092))) (node (node (lf 13745036271623) (lf 4228243495) (lf 68725718605853) (lf 3547567)) (node (lf 46730922074117) (lf 8254906427) (lf 59930162520133) (lf 3342703)) (node (lf 1286173) (lf 15369609413) (lf 1666398938913718322) (lf 13087506460)) (node (lf 30239724216359) (lf 53331750395921) (lf 3178773) (lf 835638))) (node (node (lf 10268778629) (lf 97318524493969) (lf 121510733455517) (lf 3211601)) (node (lf 117108525703317) (lf 8389107757) (lf 57731273252903) (lf 3506557)) (node (lf 12819112087) (lf 972891882010476680) (lf 1711436586065559612) (lf 1335363)) (node (lf 57727112241161) (lf 15101206673) (lf 3440925) (lf 16912449603))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 5839151123) (lf 3309861)) (node (lf 11342651529) (lf 11879686289) (lf 139103322218701) (lf 3391829)) (node (lf 117108525670533) (lf 68723570745373) (lf 13208337187768711561254) (lf 3441023)) (node (lf 53328528777241) (lf 647245) (lf 139104127525053) (lf 1335382))) (node (node (node (lf 4630683653) (lf 15033262176) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 1540282755446358086) (lf 3178801)) (node (lf 44533509398537) (lf 103916265447589) (lf 69825364418639) (lf 3408225)) (node (lf 10268893319) (lf 8523341879) (lf 13429788191944845393964) (lf 9664552976)) (node (lf 303139) (lf 6241755205) (lf 3162371) (lf 116559507521576))) (node (node (node (lf 2617434119) (lf 1925246) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 6376087635) (lf 3522871)) (node (lf 84672462880915) (lf 11437260579116744491030) (lf 141302345474209) (lf 3457383)) (node (lf 7969822190145161576596) (lf 581699) (lf 140753462198480) (lf 10201382936)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 3178761) (lf 12080431156))) (node (node (lf 9739988966106397196292) (lf 91277957943850287122137102) (lf 53332555702301) (lf 3342661)) (node (lf 46732801122309) (lf 104466222637210) (lf 13134568226422340206660) (lf 3506547)) (node (lf 85837127663781805736280084) (lf 125908377247941) (lf 8523849851) (lf 10469818396)) (node (lf 30239724199943) (lf 15101206735) (lf 3408153) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 15772319828) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 51132995510293) (lf 3375401)) (node (lf 42333143965709) (lf 3959857203) (lf 121510330736797) (lf 3539285)) (node (lf 7822122132367603810436) (lf 139100906021021) (lf 197919140266024) (lf 85771570872336)) (node (lf 6509830169) (lf 1695949) (lf 139104060407996) (lf 15302156388))) (node (node (node (lf 10000343173) (lf 15301656676) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 12617996332616565440534) (lf 3309875)) (node (lf 6493974569610265067656) (lf 103366442524836) (lf 15101321423) (lf 3539297)) (node (lf 1261025489527685140) (lf 11732696719070832541742) (lf 16980484269) (lf 85772107743256)) (node (lf 1351843) (lf 14027432133) (lf 3252619) (lf 11275124776))) (node (node (lf 11208302727) (lf 11611185293) (lf 122060556427418) (lf 3350935)) (node (lf 46730922074131) (lf 12416524441) (lf 9445746397716005191840) (lf 3342697)) (node (lf 1270046982634954770) (lf 1630403) (lf 140753327751344) (lf 10201579544)) (node (lf 125905424130181) (lf 14966972615) (lf 3293455) (lf 12080627764))) (node (node (lf 9731907719) (lf 1450033) (lf 68725718556701) (lf 3162443)) (node (lf 99516071190675) (lf 8389107771) (lf 13134568226422339960868) (lf 3187075)) (node (lf 103914654638229) (lf 56630687948871) (lf 8523833403) (lf 10470015004)) (node (lf 88859811084653856798556166) (lf 14027432081) (lf 3522841) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 15301640278) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 12544200348022960848916) (lf 3522857)) (node (lf 918828891648401540) (lf 92484965266054652776169490) (lf 9298167940976811278492) (lf 3473751)) (node (lf 30238247673863) (lf 139100905906333) (lf 876643) (lf 98965710602256)) (node (lf 15100813469) (lf 1794255) (lf 1720444884832075838) (lf 16912449571))) (node (node (node (lf 11074183301) (lf 15301853284) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 14564368537) (lf 3473717)) (node (lf 7674638256168252850312) (lf 846777897163456660) (lf 53332689952801) (lf 3391845)) (node (lf 101715094462601) (lf 1441185969645944864) (lf 69826438291503) (lf 98966247473176)) (node (lf 55528357437477) (lf 15906480325) (lf 3326211) (lf 11275321384))) (node (node (lf 13355901063) (lf 3288719399) (lf 53332555816989) (lf 3473729)) (node (lf 29139004497941) (lf 8254890043) (lf 6913040483) (lf 3211631)) (node (lf 10537361555) (lf 11953868503918561476612) (lf 811091) (lf 98966515908636)) (node (lf 8412526037914533249156) (lf 8781650092566125265038) (lf 3358995) (lf 704566))) (node (node (lf 84122371432581) (lf 3288702993) (lf 139103322218715) (lf 3293515)) (node (lf 117110136283283) (lf 4094074909) (lf 129757741613220) (lf 3416479)) (node (lf 8117288054694580748428) (lf 113263053914246) (lf 68726792364093) (lf 12080930868)) (node (lf 26940786663461) (lf 1843409) (lf 3293467) (lf 835651)))) (node (node (node (node (lf 1409359877) (lf 16912449622) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 120960776315076) (lf 3260715)) (node (lf 9731956871) (lf 1387141674136125476) (lf 53332690001999) (lf 3277149)) (node (lf 47832446984199) (lf 1564735) (lf 1941613) (lf 9664380944)) (node (lf 88521223381137) (lf 5436448837) (lf 2105597) (lf 98967321215016))) (node (node (node (lf 1105927) (lf 1032294) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 15101272217) (lf 3408183)) (node (lf 1812127763) (lf 1396149973036711974) (lf 1585320401323032608) (lf 3539301)) (node (lf 101715631349897) (lf 175926021586976) (lf 131407344681134) (lf 116558433779736)) (node (lf 55528894341157) (lf 6376005711) (lf 3457285) (lf 116560312827956))) (node (node (lf 22541666164743) (lf 3154436111) (lf 53332555767885) (lf 3178821)) (node (lf 46732801155093) (lf 8254873627) (lf 59930162520101) (lf 3482023)) (node (lf 51131384569883) (lf 13758931077) (lf 2105561) (lf 116558702215196)) (node (lf 56628003282983) (lf 1513254010252525584) (lf 3211543) (lf 876598))) (node (node (lf 11342520453) (lf 11879702697) (lf 139103053766813) (lf 3244369)) (node (lf 99516071190661) (lf 8389107741) (lf 61029808365639) (lf 3539325)) (node (lf 999887088542466190) (lf 114362498449544) (lf 14020088513050138345532) (lf 1597603)) (node (lf 57727649128485) (lf 5839167571) (lf 3490077) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 10920940892388331929608) (lf 6107586579) (lf 3211559)) (node (lf 6198790635083801870468) (lf 11879653521) (lf 123709890863261) (lf 3424597)) (node (lf 117110136348821) (lf 95509714816837451367415836) (lf 13208364209366475784230) (lf 3506559)) (node (lf 2214830097) (lf 745549) (lf 140754468831452) (lf 15033172003))) (node (node (node (lf 4630814725) (lf 15772418144) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 1540282755446358038) (lf 3211569)) (node (lf 82209907429036952849072140) (lf 103916265447573) (lf 12913153249393756520526) (lf 3440993)) (node (lf 1253401) (lf 8523341871) (lf 16980484325) (lf 15771762704)) (node (lf 319523) (lf 7315497029) (lf 3187075) (lf 11274993704))) (node (node (node (lf 4764917767) (lf 16912466044) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 8255135771) (lf 3391803)) (node (lf 1220629) (lf 101716973658265) (lf 141302345375905) (lf 3506535)) (node (lf 7969822186296669536392) (lf 680003) (lf 140753462198448) (lf 10201423896)) (node (lf 99517413531813) (lf 14027448519) (lf 3211529) (lf 12080472116))) (node (node (lf 9740061023700435124228) (lf 11879702695) (lf 68725987057693) (lf 3211591)) (node (lf 83417800140907063963435012) (lf 1548349) (lf 13134568226422340206628) (lf 3539315)) (node (lf 85837127663781805736230924) (lf 125908377182341) (lf 8389615707) (lf 10469859356)) (node (lf 56628540203047) (lf 14027448465) (lf 3424537) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 138552693194836) (lf 1335431) (lf 1335431)) (lf 101716168319113) (lf 1531274456545771588) (lf 3408169)) (node (lf 86321394720901) (lf 3557187603) (lf 139103053717661) (lf 3359063)) (node (lf 1237015) (lf 103915996946589) (lf 1925227) (lf 9663963152)) (node (lf 6509830161) (lf 1679555) (lf 1153060608667254972) (lf 835619))) (node (node (node (lf 11074084997) (lf 15301697636) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 15101272277) (lf 3375413)) (node (lf 7674566190327676371080) (lf 103366442524820) (lf 1843297) (lf 3309923)) (node (lf 1261021641035644936) (lf 4228358193) (lf 9298226494919463764140) (lf 10200834072)) (node (lf 1368227) (lf 14832771277) (lf 3260675) (lf 11275165736))) (node (node (lf 13355786375) (lf 15906218149) (lf 1810525) (lf 3375425)) (node (lf 29139004465171) (lf 101716906541208) (lf 9445746397716005126304) (lf 3178861)) (node (lf 1270064574820999186) (lf 1613893) (lf 1007715) (lf 10469269532)) (node (lf 125906229436549) (lf 16040714439) (lf 3326223) (lf 548918))) (node (node (lf 92919001325703) (lf 3288719401) (lf 68725718491165) (lf 3195211)) (node (lf 117108257235091) (lf 33539064504349) (lf 15839568068) (lf 3219847)) (node (lf 121508719763613) (lf 56630687883271) (lf 8255135803) (lf 11274616867)) (node (lf 96218610196615) (lf 15101206733) (lf 3162395) (lf 15033983072)))) (node (node (node (node (lf 873787397950718084) (lf 835670) (lf 873787397950718084) (lf 873787397950718084)) (lf 828755251310133384) (lf 1531274456545656852) (lf 3162411)) (node (lf 918828892453732493) (lf 1482805) (lf 1826911) (lf 3490135)) (node (lf 47830433718279) (lf 851282596235411612) (lf 1007723) (lf 9664118800)) (node (lf 10805780625) (lf 1794243) (lf 1720444884831944766) (lf 16912769148))) (node (node (node (lf 13221666949) (lf 876646) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 14564368537) (lf 3506485)) (node (lf 7674638256168252833928) (lf 34638307680295) (lf 1585320401457348688) (lf 3424613)) (node (lf 119309428007063) (lf 175926021685296) (lf 13503516619794991923246) (lf 10200989720)) (node (lf 29139809902597) (lf 15906611405) (lf 3350935) (lf 12080037940))) (node (node (lf 13356032135) (lf 4228259887) (lf 68725718605909) (lf 3506497)) (node (lf 46731190542357) (lf 4228341811) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 14698127515) (lf 11953940561512599404548) (lf 811059) (lf 10469425180)) (node (lf 8412526040113556504708) (lf 1712209) (lf 3391763) (lf 15033172022))) (node (node (lf 9731907717) (lf 3288670225) (lf 123709890977949) (lf 3342667)) (node (lf 86321931657349) (lf 8389107765) (lf 61029942616135) (lf 3441021)) (node (lf 8117414157133615939732) (lf 14027382921) (lf 1711436586065690716) (lf 442403)) (node (lf 57727112241189) (lf 15101206673) (lf 3326235) (lf 1597542)))) (node (node (node (node (lf 2483101701) (lf 1032278) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 120960776315028) (lf 3309867)) (node (lf 11745239183) (lf 1387141674136125460) (lf 69825498701911) (lf 3211615)) (node (lf 10256632912558071889926) (lf 4228341815) (lf 68726792429645) (lf 123154966773776)) (node (lf 123705863938201) (lf 6241787981) (lf 17249050849) (lf 11274731560))) (node (node (node (lf 1543577607) (lf 16912449643) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 1777817) (lf 3424567)) (node (lf 82814444134824463330082835) (lf 1396149973036711958) (lf 123710025212065) (lf 3359079)) (node (lf 119309428072601) (lf 175925887369248) (lf 17248919761) (lf 10201251864)) (node (lf 55528357404677) (lf 7449747535) (lf 3514795) (lf 12080300084))) (node (node (lf 13745036271621) (lf 7449468967) (lf 68725987057749) (lf 3227973)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 59930430971973) (lf 3359091)) (node (lf 33537319477269) (lf 15369674949) (lf 2105529) (lf 10469687324)) (node (lf 30239321546759) (lf 15101206735) (lf 3277079) (lf 1925174))) (node (node (lf 92919001391241) (lf 11879702673) (lf 123709890928845) (lf 3342673)) (node (lf 117108257235077) (lf 33538661785629) (lf 61029808136231) (lf 3359103)) (node (lf 999903581619568790) (lf 118760544960648) (lf 1711436585126035516) (lf 14227767331)) (node (lf 57727649128457) (lf 6107603027) (lf 3522845) (lf 1032259))))) (node (node (node (node (node (lf 1335429) (lf 14227914836) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 102157552558725185994768402) (lf 3309863)) (node (lf 15944059559941) (lf 797232803100295312) (lf 139103322218653) (lf 3473749)) (node (lf 117110136283269) (lf 103916399665309) (lf 57731273498665) (lf 3539327)) (node (lf 6509830173) (lf 745551) (lf 140754468831420) (lf 15033720928))) (node (node (node (lf 78582687194285503361908741) (lf 138553498501216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1925293) (lf 1540278906820018198) (lf 3227955)) (node (lf 82209907429036952849055752) (lf 101716973625493) (lf 12913288357932669026382) (lf 3490145)) (node (lf 18143619768341) (lf 69823216705591) (lf 15906676941) (lf 138548129792016)) (node (lf 417827) (lf 5167947789) (lf 3195139) (lf 123156577386536))) (node (node (lf 4765048839) (lf 15906250925) (lf 104576584825608357357961242) (lf 3277117)) (node (lf 15944596496403) (lf 12416622761) (lf 9445746397716005191888) (lf 3539303)) (node (lf 7969822190145161576584) (lf 811075) (lf 130857723101360) (lf 15771828248)) (node (lf 99517145063557) (lf 14966989007) (lf 3227913) (lf 15772057652))) (node (node (lf 84122371432583) (lf 16040468655) (lf 68725718556749) (lf 3227975)) (node (lf 83418980732527781374738436) (lf 4094124085) (lf 13134550210374361710628) (lf 3252619)) (node (lf 121506840682651) (lf 8412670172895966150788) (lf 8389615675) (lf 15771861020)) (node (lf 56628540137479) (lf 15101206733) (lf 3473689) (lf 704579)))) (node (node (node (node (lf 1597575) (lf 14228111444) (lf 1597575) (lf 1597575)) (lf 101716705222793) (lf 1531274456545771540) (lf 3424553)) (node (lf 95118293082253) (lf 3959873587) (lf 139103053652125) (lf 3408215)) (node (lf 30238247673875) (lf 139100905971885) (lf 893035) (lf 10939924496)) (node (lf 10805813401) (lf 1794253) (lf 69827243532351) (lf 1335398))) (node (node (node (lf 13221568645) (lf 15772450916) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 15101272277) (lf 3391797)) (node (lf 7674638247921714299016) (lf 101167217803412) (lf 53332690051153) (lf 3342691)) (node (lf 1261025489527685128) (lf 4228358177) (lf 1957999) (lf 10939990040)) (node (lf 1351717) (lf 15906513101) (lf 3293443) (lf 15771959336))) (node (node (lf 13355835527) (lf 12684992653) (lf 53332555817045) (lf 3408193)) (node (lf 46731190509587) (lf 4228358203) (lf 9445746397715736690848) (lf 3309933)) (node (lf 1270064576834273307) (lf 55531042086981) (lf 1007699) (lf 10940022812)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 3457297) (lf 1597494))) (node (node (lf 10268778631) (lf 3288719377) (lf 105181121531399715726917660) (lf 3244363)) (node (lf 99516339626131) (lf 68723570860085) (lf 15839568036) (lf 3375485)) (node (lf 121508719730829) (lf 12027736546106338197510) (lf 2072701) (lf 11275624488)) (node (lf 95668720124038) (lf 123709085556881) (lf 3195163) (lf 15301640259)))) (node (node (node (node (lf 1089541) (lf 876630) (lf 1089541) (lf 1089541)) (lf 828759099802173576) (lf 121510599237781) (lf 3195179)) (node (lf 918828892453707908) (lf 33538661834773) (lf 53332690034775) (lf 3539287)) (node (lf 47832447000599) (lf 1135011022429913260) (lf 1941739) (lf 13087408144)) (node (lf 15100813465) (lf 1053962173398220994) (lf 1720444884026638398) (lf 1032227))) (node (node (node (lf 13221798021) (lf 1925222) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 1843417) (lf 3522869)) (node (lf 1204243) (lf 30239992635415) (lf 1585320401457348640) (lf 3457381)) (node (lf 101715631349909) (lf 175926021685280) (lf 13503584176538449985582) (lf 10201096216)) (node (lf 55528894308389) (lf 1695823) (lf 3416479) (lf 12080144436))) (node (node (lf 1122313) (lf 7449485359) (lf 51133398294557) (lf 3522881)) (node (lf 29138736029701) (lf 4228341787) (lf 1876069) (lf 3309935)) (node (lf 14698111123) (lf 14295867589) (lf 679987) (lf 10469531676)) (node (lf 1368103) (lf 53331750412305) (lf 3490067) (lf 15301640246))) (node (node (lf 92919001325701) (lf 11215841098488869093392) (lf 139103053766869) (lf 3178833)) (node (lf 99516339658901) (lf 4094009373) (lf 61029942616103) (lf 3473789)) (node (lf 8117414157133615890572) (lf 118761216065732) (lf 1711436586065690684) (lf 1335350)) (node (lf 57727649128487) (lf 1712273) (lf 3391773) (lf 1925187)))) (node (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 118761551593620) (lf 3326251)) (node (lf 13892722831) (lf 1387137825643986964) (lf 69825498701903) (lf 3318163)) (node (lf 10256777027746147745798) (lf 8523341883) (lf 68726792429613) (lf 125353990062096)) (node (lf 123705863938193) (lf 7315529805) (lf 17249050849) (lf 11274838056))) (node (node (node (lf 2617319431) (lf 16913358972) (lf 2617319431) (lf 2617319431)) (lf 3020201997) (lf 1794139) (lf 3473719)) (node (lf 10134659219) (lf 1396146124410372118) (lf 123709890961569) (lf 3408231)) (node (lf 6789122479188201341064) (lf 1597507) (lf 17248919729) (lf 123155503644696)) (node (lf 55528894275589) (lf 6375989319) (lf 3547567) (lf 123157382692916))) (node (node (lf 22541666164741) (lf 4228243471) (lf 53332555767837) (lf 3260741)) (node (lf 46731190509573) (lf 12819341499) (lf 57731139018789) (lf 3391859)) (node (lf 51129505521685) (lf 14295801989) (lf 1777849) (lf 123155772080156)) (node (lf 56628540153895) (lf 1712335) (lf 3293463) (lf 16912449590))) (node (node (lf 10268844169) (lf 97318390276241) (lf 139103322218709) (lf 3342675)) (node (lf 117110136316053) (lf 68723570810925) (lf 13208364209916567371846) (lf 3383707)) (node (lf 1318945) (lf 118761216065672) (lf 141304224653533) (lf 14228414548)) (node (lf 10920688686960707141640) (lf 5704933395) (lf 3178789) (lf 1597566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211e1b5849b0845 0x1a962f286e90d49 0x212608081c70565 0x1092425c5630b29) (w 0x92c0b8484d87f6 0x153c20641718492 0x153c2ca484f8aea 0x214e37986b290a3)) (q (w 0x17842e0868d0851 0x36c14e4855825e 0x1a3242cc28910af 0x1bfc31c485b8dfe) (w 0xaf442fc5e110bb 0x36c430c2890256 0x219637986f090c7 0x12dc2ba88678d46))) (q (q (w 0xa434c51d08c2 0xaea435c05b00be 0x70c110832903b2 0x16942d585ff0c32) (w 0x21b600185a30b52 0x1782437c1170255 0x21ce212887190b6 0x21d62ca85510579)) (q (w 0x16e42de87030c82 0xe5a43bc6910d2a 0x109243cc4ab0952 0xfec207487b8aae) (w 0x21fe37f86fc90fb 0x48c00a48818dde 0xd7c20f48838242 0xa72443c107110b)))) (q (q (q (w 0x1494402488981a6 0x65c0a3488b901a 0x223e21887ba911b 0x224621e84310e75) (w 0x224e21e84370e7d 0x10722fbc6f30bed 0x1bfc340489581fe 0x193a44cc68d112f)) (q (w 0x1bb4336489b8de6 0x227e37f86a0913b 0x1b742ac48a18dfa 0x1ba431846dd8b82) (w 0x1b0c36d86929147 0x229e42e862c914b 0x1a8c454c6f30d05 0x227e44f868c9157))) (q (q (w 0x1aa435348ad8846 0x18ba457c6550d4f 0xb6c0a848b19136 0x1ba434242db888a) (w 0x59420985f9088b 0x22ce1ab841a8bf3 0x22d616482cb0f35 0x7140e4882f0465)) (q (w 0xc8c2ca48b78356 0x22ee16385609173 0xdfa45ec6ff0c99 0x1bb42f748bf87e6) (w 0x23062ed811c8bdf 0xaec461c85d0c99 0x3fc3ad48c58676 0x176c08f48c78ea6))))) (q (q (q (q (w 0x23260c7813e8bb7 0x96e12f825b0575 0x5ea465c3570841 0x18e415d417b831e) (w 0x233e1f984d0919b 0xcaa468c289053d 0xcae2a8828b0b22 0x234e3d180ff0f35)) (q (w 0x177a46ac5250b19 0x16f42fd45b18b62 0x1f2c07f880e8bbf 0x187434f86728bf7) (w 0x162246bc2210712 0x16d430f48d985ca 0x2144211461f8442 0x23762aa84e691b7))) (q (q (w 0x50246fc3110b11 0x3e43dd48e1831e 0x1072463c8c701ee 0xeac1bf48e3891a) (w 0x1bcc31743ab86fa 0x123c294858c91cb 0x23a6354863491cf 0x23b614f88eb8d12)) (q (w 0x23c614488ef8822 0x23ce35b86db0d0d 0x12ea47ac4e70822 0xc4415648f79156) (w 0x22f645e86fc91f3 0x22c419e48fb8676 0x23de47b841491fb 0x85247fc6a90d11)))) (q (q (q (w 0x1632480c1ab035a 0x1bfc35e49038a36 0x241e2b48594920b 0x882484c5570821) (w 0x121c46f461d8c3a 0x24361e6853a9217 0xe5a487c3b30a85 0x13441e584490762)) (q (w 0x21442124911899e 0x1e0c3f488829227 0x245e2328164922b 0x220e3f2877f1105) (w 0xafa48cc8c3066d 0x1bd248dc5c10c72 0x1ba437a48a39146 0x228e4518578923b))) (q (q (w 0x50248fc48b1195 0x5fc19e492180fe 0x1fc0a3492384d6 0xaec42e86ee924b) (w 0x249e2b183230af2 0x24a639d82c90f75 0x24ae39a82c90f69 0xaea496c3230575)) (q (w 0x1bc2497c3231232 0x24ce19b89319136 0x24d631786f30c19 0x194249bc0f50291) (w 0x13c249cc60f0dd2 0xfa41c0493b86ba 0x228c14d493d86ae 0x25061808465127f)))))) (q (q (q (q (q (w 0x1b4a4a1c5570539 0x251629a8389113a 0x16f4381869511b5 0xaec31e86410b72) (w 0x1a4246dc323093a 0x108c38189478dd2 0x15442ab88b91293 0x18f246dc49d11b6)) (q (w 0xaec31ec7030dd2 0x1b9c2d4494b8b2a 0x253e0018619129b 0x183a187c30f0465) (w 0xc24187460f8dd2 0xc4a6866e861f 0x146c2bb494d8712 0x16dc378857892a3))) (q (q (w 0x2556433857892a7 0x19ba4abc2890535 0x153427249598dce 0x257624e842292b7) (w 0x2312466c5c11199 0x233435048c58646 0x2586191833a92bf 0xaea4b1c5550575)) (q (w 0xc4c11949658512 0x6dc27343138616 0x25a6450859492cf 0x8622d9c5b50b65) (w 0xb1c0e484ef0a7e 0x10342ab82ba8b6b 0x10342a984e292d7 0x1ace2db86830d66)))) (q (q (q (w 0x1bba4b6c6a70969 0x1aa434a496f90b6 0xab24b9c64112e3 0xcbc425497581de) (w 0x1bbc38184b70af2 0x1a442e085b90d42 0x158c1fd84230d1a 0xc8c4b2468d88ba)) (q (w 0x25de191894a8d23 0x117c4bcc0e1081d 0x219e43384ba92f7 0xcda4bec6ef0af1) (w 0x12da4bfc4b7115e 0x190416048ad915a 0x260e17a88589303 0x108a4c2c2f50539))) (q (q (w 0x24cc2bc498787f6 0x262e45883369313 0x255425b498d853a 0x15241238542931f) (w 0x264644f84b6848f 0x91e2a182470a59 0xcf44c9c9310aed 0x25cc15f499585ea)) (q (w 0x17ae2df85ea932f 0x1bd24ccc0d50ea5 0x15d420a899b888a 0x13bc278851b069a) (w 0x15e42a7840e933b 0x16f437a8689133f 0x16f631886350b72 0x18c62d585a90005))))) (q (q (q (q (w 0x1a262dc8685081d 0x15e414e86f50aae 0x268e17a89a18b7a 0x25aa346c49d0d19) (w 0x17042dc86390d0a 0x268a2dcc6ef0dea 0x146c2a3468581b6 0x268e1d2857492d7)) (q (w 0x190a309c5bf0c25 0x36c46846438b7e 0x16fe2df863691a3 0x15d231bc94f0441) (w 0x16f414e494f8a36 0x36c4d2c5510b7b 0x1174342c68505ea 0x186630c8220934f))) (q (q (w 0x138a4d4c99b081d 0x19bc1c449ab8a9a 0xc3418382328cdf 0x26b6498857c861b) (w 0x10344d7c54f0af1 0x26c62db86830de2 0x23da4d9c59b1089 0x1bcc2f148f788be)) (q (w 0x214c30649b58c5e 0x26e612482ac936f 0x26624ddc8a71259 0x154445c499981b6) (w 0x170431c86fd125a 0x62c25c86a10b83 0x26f6328833a8c73 0x16a62d585a910d5)))) (q (q (q (w 0x16522d5c34d0821 0x217c097486b8aa2 0x22a42f149bf8582 0x270e22d840c9383) (w 0x168e2d285a30005 0x16962db8683081d 0x18b24e2c3f70165 0x1b6c30849c790b6)) (q (w 0x109a2f3c5e70c23 0xfec08b886f10e2 0x272e22f84b69393 0x109a4e6c183096d) (w 0x270409549cf932e 0xcda4e9c40f13a3 0xbec2bc49d585f6 0x2766089812e93af))) (q (q (w 0x19442f2c6e90bc9 0xcec4eec12b13b7 0x12744c8895c93bf 0x278e1fd895c93c3) (w 0xafa341c89b0d05 0x113420e489b8512 0x109a4f3c0c513cb 0x276c09749e98aae)) (q (w 0xc8c4c449db867a 0xbd42bb49eb8ac6 0x27be06b813093db 0xa744f8c5510af1) (w 0x16dc31786f113e7 0x17b637585ec8b6f 0x18be2f488e90539 0x227c25c46f18256))))))) (q (q (q (q (q (q (w 0x12743d948e98852 0x54c06149f58f4a 0x1be431a89f293ef 0xcec45784ba93e7) (w 0x27ee03980ac93f3 0x117c4fec18f0ed1 0x280637f860a93ff 0x1582501c59b0a91)) (q (w 0x50a502c43d0596 0x3842de4a07831e 0x262c14d45bd8602 0xe2444e869c9317) (w 0x27ee04689fa913b 0x522170c2e1062d 0xc5e21e82cb0106 0x109a504c2750679))) (q (q (w 0xb0e1618a0b92e6 0x1274506c5631171 0x1a0e341833a941f 0xb02508c8a70539) (w 0x1082461c33b1186 0x12043b54a13869a 0x3540c089c8942b 0x28663098200942f)) (q (w 0xcf24eec9dd0679 0x16f250dc2fb0302 0x63c18b45bd88d6 0xa7c2aa84e4943b) (w 0x13fc2a68598943f 0x288606a87548b33 0x288e06a846b10f9 0x103a512c09d0165)))) (q (q (q (w 0x1ba43814a2788d6 0x247648e86b49453 0x22642074a2b8aee 0x26a42bc4a2d909a) (w 0x28be2b189a988d6 0x235a518c8a5084d 0x140a519c5310a66 0x12c0a34a358aa6)) (q (w 0x28de2ab842a8097 0x155435486c50a05 0xb0e21382c30d2a 0x120c34ac3e709a1) (w 0x1ad637486b48d8b 0x161a479c8f309c5 0x28a43604a398a36 0x1bf644b86fc9453))) (q (q (w 0x21e63dc87c710f1 0x133a361c6db0d85 0x1214268489787c6 0x1af650086bc9477) (w 0x104a49bc079126d 0x1b6c35b4a0191d6 0x28f62d085608d6f 0x140a51aca35084d)) (q (w 0x14942c34a3f86d2 0x290e07f841e9483 0x1342522c7010b25 0xfcc2a443af875e) (w 0x16ce2d98002948f 0x1402524c09b0165 0x26e41574a4b89a6 0x195e32c86569373))))) (q (q (q (q (w 0xf4a526c5630af1 0xd740e843d3813e 0x165a527c2af083e 0x1ba43604a519452) (w 0x294e23f841c8d83 0x149e293835909d9 0x289a52ac4950995 0xfec5164a5781c2)) (q (w 0x29662b18592945b 0x1d5252dc4370ac1 0x1d8a52ec7df05f6 0x197252fc83905f6) (w 0x25661aa838912b2 0x6ac018824b03a1 0x14ee28c853a94c3 0xd9a1b9c34b06e5))) (q (q (w 0x6b40f743678692 0x7be28b852c835b 0x73a0e8c1ab03a1 0x6ac0e941cf8356) (w 0x7560d581d483a7 0x296a296c5191219 0x143c291490d8b42 0x148628785208a47)) (q (w 0x7aa0f4c1a503d1 0x69c14941eb834a 0x101e1a284068527 0xdba1aac34106a9) (w 0x68c0e0436f8686 0x14de28885368383 0x14d21a9c34106a5 0x144c26a45358a22)))) (q (q (q (w 0x70e0d181c289ab 0x24424fdc19b13f5 0x144451949118692 0xcae144832a9467) (w 0xa436c1a310d9 0x169c00145af8b5e 0xe2d680028b4f 0x2f2013c5bb004d)) (q (w 0x175405e45ad8ba6 0x2f62eb80bc8b77 0x8822e9c6150441 0x186c11045d58c2e) (w 0x98e31082628443 0xa4a2ebc6270525 0x18ac14946158c52 0xb7632282dc8527))) (q (q (w 0xe2230bc66b0711 0x19c41c4461b8cda 0x189e33983888c43 0x101a1c4c6750711) (w 0x1a6422344078cfe 0x18a635784d4888f 0x156226ac6ad09a9 0x1b842ac462b8dbe)) (q (w 0x19ae37285588c8b 0x16b22acc6e30ab1 0x1bfc22345ad8dfe 0x16ee37985ba888f) (w 0x18aa16ec6f305b9 0x1b6c2e7462b8de6 0x9e36d80268b9f 0x1912131c6db04c5)))))) (q (q (q (q (q (w 0x1aa42f446458dd2 0x2f635480bc8bd3 0x17422fec6590bf9 0x1bac2e945d18cb2) (w 0x185e37586168ba7 0x17522d3c6ed0b4d 0x1bb430d45d58dda 0x171e37385c68c37)) (q (w 0x1972300c6e70c01 0x1b9c33346598dce 0x199e37386c88cbb 0x197a2ebc6e70bad) (w 0x1b54001465f8daa 0x88636a82208007 0x172a310c6d50c41 0x1a7c2f945cb8d3e))) (q (q (w 0x198634f86608be7 0x189a2d7c69f0b5d 0x192c2e646278d3e 0x17d632585f48b9b) (w 0x1722304c64b0c11 0xe4400a45c98c96 0xd261a480148723 0x5219fc33f0029)) (q (w 0xe3400a434b8696 0xe561ca8014871b 0x52325c7a10029 0x1f9400a466d8fe2) (w 0x19ce3fd80148ce3 0x5233ac7ff0029 0x1f3c00a467f8fd2 0x1a7e3fa80148d33)))) (q (q (q (w 0x52354c7390029 0x1ee400a46ad8fda 0x1b2638b80148d5f 0xe5a00ac7590029) (w 0x1dec1cb40138026 0x2600483968dab 0x1b52007c00f072d 0x1de419f43978f22)) (q (w 0x18a60d48628867f 0x192a26ac1a909a9 0x1e2c336464b8ede 0x19c63bf86708cdb) (w 0x19d2339c7950ce5 0x1e0c33f46758f32 0x1a663bb86988cff 0x1aa234fc78f0d3d))) (q (q (w 0x1e1c35646a98e5e 0x1abe3b986ae8d5b 0x52364c70f0d91 0x6dc50f40158e9e) (w 0x6dc46e829a8dab 0xa3414586368db7 0xfcc1ae83808dbf 0x26e401681d08dc3)) (q (w 0x214c36d46e3855e 0x190c15e46db91ca 0xaba373c7070dcb 0xd3420f46e98392) (w 0x8ec1d288d68dd7 0x1bb627284e70a1e 0x1d4a379c1c7055d 0x17e237fc2f505f6))))) (q (q (q (q (w 0x2132387c351010e 0x23f414d471790ee 0x1d662b588b88e73 0x15d23bdc65b06a5) (w 0x214c43284e50a9a 0xffc1fe894c8eff 0x4c44e084148f23 0x1ee622f80d50f43)) (q (w 0x154c15981af09cd 0x214c20a840d018a 0x242414e47cf9152 0x26823f2c8e51152) (w 0x78431b47e9934a 0x43c31841db83b6 0x1fc624c89068fdb 0x8123fac1df1495))) (q (q (w 0x162215cc12f0572 0x18da3fdc4b5089a 0x68c10047ff851e 0x17ac15c48dd834a) (w 0x44c2d942b98c26 0x4c409780d90196 0x43c065812a91fb 0x17c02d85b2920f)) (q (w 0x23f648388fd1213 0x1fc4483c8a1096d 0xaf24d0c44f0932 0x187c2d9828f021e) (w 0x6e40d981dd03b2 0xaf24d2c207040a 0x298e0878a1f8522 0x242653189091349)))) (q (q (q (w 0x12da4d2c44f0819 0x299e2278a658932 0x22a443f8851081d 0x214625b86a30d42) (w 0x88618282210c8d 0x4aa182c45314c9 0x1862063c10f018e 0xc7419082b90b52)) (q (w 0x195c19e82f70676 0x17ac063861311ba 0xae60ef8502818f 0x12342d4c1050839) (w 0x299624488b28c8f 0xafa534c5510575 0x3c33a4a6b83ba 0x2d2536c8430012))) (q (q (w 0x2922046c08d00ea 0x23c0554a6f80d6 0x44c3f6408f8136 0x1fb643f88748157) (w 0x21d635586a10c86 0x20f2538c45d0975 0x29ce28785150aee 0x15e253ac5150ae9)) (q (w 0x95c2c94a778ace 0xd042064a7984aa 0x1b342914a7b868a 0x29e253ec50f0c2e) (w 0x29a612a825314d2 0x19da53fc02309d5 0x148a30bc3db0c2e 0x144c27246778476)))))))) (q (q (q (q (q (q (q (w 0xb542eb86189503 0x95412982c085ab 0x2a0e12a82ba8baf 0x80a53ac50f14e9) (w 0x15f2542c1a50346 0xd3c3594a87846e 0xbac53b4a898a3a 0x2a2e022850294ef)) (q (w 0x2a3612b82531495 0x2a3e02f80d90261 0x103c20a834f0f21 0xf0c27f4a9194f6) (w 0x2a2a54ac3bf1527 0x134c2714a8b8086 0x29fe0dc8a7e952f 0x2a661c3838507b5))) (q (q (w 0x2a6e28a85110b21 0x2a7618f856b0b29 0xdea54fc3a909c5 0xef42c84aa187ee) (w 0x2a02551c49f0972 0xc7c19b4a818a1e 0x26ae4d58576954b 0x2762553c0370691)) (q (w 0x8410149d980b6 0x4c007866c9553 0x8ec5434aab8012 0x2ab62f4812a950f) (w 0x2a9a557c54d1545 0xe7c3594aa78356 0x19ec1ed46b38736 0x2ace24f85949563)))) (q (q (q (w 0x124a55ac56b0b25 0xd9a55bc41f0762 0xf940584ab9811a 0x1b3c29043e5813e) (w 0x1b6429a4abb8c4e 0x2af617c86368db3 0x15d425d839f11ad 0x158c22e82f91546)) (q (w 0xbac5524abf94ce 0x9b4138861c954b 0x24007867e9583 0x1652561c8190026) (w 0x2a92562c64d10fe 0x812563ca771262 0x9a564c33b1272 0xe840dc805f14fe))) (q (q (w 0x276425d86310736 0x17ac35a86a714c6 0x1bd437b86f90c86 0x235c28e85750df6) (w 0x9e13682710c32 0x15d4484851d0711 0x194442e88650c1e 0x9c19d864d0c9e)) (q (w 0xc8c2b1849f0932 0x241c45c4027958e 0x26e4527460f804e 0xcda484c88701e6) (w 0x2a7446b4a4f958a 0x1794328833694ff 0x5861d08160953b 0x2b02562c87f0b2d))))) (q (q (q (q (w 0xcdc53182e90b5e 0x2a4434586570c86 0x2b2e06a805f00b6 0x1fb2566ca510fe9) (w 0xcec32687ed90ba 0x1af635e8204959f 0x77c27389b70405 0x247427149b789a6)) (q (w 0x1e82568c39b0aea 0x14745684ad381b2 0x1fd41e0850295a3 0x2b560ef84d30a0e) (w 0x293251fc905147d 0x13742ba49339266 0x22a44328ad7881a 0xcec462864f0aae))) (q (q (w 0x158c19181fd03f2 0x7f6483884a83f3 0x117419181f9004e 0x7e642f8a62804f) (w 0x19bc1c4863111fa 0x2b2c3418a9090bf 0x1a0e02d805f01aa 0x23f6297826b1405)) (q (w 0x1b1a483c563131d 0xbec4c44acb8c86 0x264c19b498988ca 0x127c24c866e9327) (w 0x18c40fc812e95b3 0xa3c4a541f98156 0x2b6430c8adb8ad6 0x44c1a8834f03f2)))) (q (q (q (w 0xd3c42f41f9937e 0x147442f4add86a2 0x1e842dc857501b2 0x44c56e845d0ac6) (w 0x21422dcc9a1137e 0x26923d0c45f01aa 0x2334305485f87fa 0x210c0098a6c934b)) (q (w 0x2b1656286a094db 0x275a56fc6dd0d01 0x1c1c2cb49d788ca 0x22be45784b695c3) (w 0x2b8e2cd831111cd 0x134c0ef86bd0a05 0x179c09746bd8a0e 0x117425b45e7840a))) (q (q (w 0x2b9e1ec84ba95cb 0x1f7a574c465096d 0xb944d84aeb88ba 0x158c30747cf8f9e) (w 0x193442e82bc8c1f 0x262419b855115db 0x3cc1a54aef85f6 0x2bce4d6833c95e3)) (q (w 0xdf257ac9310679 0x1fb21d5c3ab06ce 0x17944de47ed8646 0x26fc09781f7137b) (w 0x117419180270c1e 0x2be61fb837e95ef 0xbc1bb4afb80d6 0xd9c1bb4afd86fe)))))) (q (q (q (q (q (w 0x2b3e1918ace95ff 0xb02580c1df1185 0x3cc20f4b0390ba 0x2c1e0ef8ac8960b) (w 0x12dc455c8ab081d 0x169606a85a49613 0x1d41ad83eb06f1 0x117c46f875486b7)) (q (w 0xb9451c4b0b889a 0x270e45489c29473 0x228625b88a10b21 0xab2586c5630b21) (w 0x2052587c105061a 0x279430788130a0e 0x1f9c3c08431020a 0x158c4c4875d102e))) (q (q (w 0x1f4c0c583231026 0x7e456985ae93cb 0x9b413881f71582 0x16e20fbc3230316) (w 0x2acc5268abf03b2 0x195443f88650d4e 0x7dc19d864d0c9e 0x2b1c307810f0226)) (q (w 0x62c22e8af7004e 0x2002013c3230ac6 0x1e0440e802713ca 0x206c3e988170fce) (w 0xa9420e40279026 0x7de21885610b12 0x200422f88df0eb9 0x16e62cd844d03ee)))) (q (q (q (w 0x7441bb84190561 0x280c2958583079a 0x166c44381f70a96 0xdfa307c3df0862) (w 0x15c28189e586d2 0x9ac0638ac90d8e 0x141c26981df0c1e 0x1d74191881507be)) (q (w 0x11dc246881d1586 0x7c421881f70912 0x166c40988170fce 0x7de18882b0818f) (w 0x7dc0778a6f0cfd 0xfdc0c8808d03a2 0x77456e41f78a56 0x127c34187b903f2))) (q (q (w 0x152c0fb875d0f42 0x9b4138871b07ee 0x1e040f8826b04ea 0x204c2cd88170fce) (w 0x31c40083231342 0x1f4c01385b9103a 0x7d427441f78316 0x10342ab8553118a)) (q (w 0x2b6456e86b3073e 0x12dc25d8631093e 0x1a9c5318a8f13b2 0x217445488530bca) (w 0x193432786510caa 0xc8c4d081f70676 0x16e40638801103a 0x204c40b87e70f02))))) (q (q (q (q (w 0x9e01387d30316 0x1f8a063ca8d0675 0x2a5425c41f594f6 0xd5433086ce83ef) (w 0x23fc20641f98a42 0x138c2a785b98d72 0x183e1cd851d15a2 0x22a428e834f109d)) (q (w 0x79415d468390ca 0x79c15f46b38642 0x18642d780ab0f43 0xee427f47b98c3a) (w 0x14da0fbc1f7077a 0x9cc19e43bd8da6 0x2a560eb8216909f 0x2ace1a880d90829))) (q (q (w 0x158255fc35d03a1 0xa404b4ac78862 0x272a014c0b10166 0x3dc1564097830e) (w 0x225e25588968163 0xdca4e5c62b0e01 0x3ec0a44ad38796 0x48c3254add80f2)) (q (w 0x167c2c24af78242 0x2c4e29285849623 0x164a58ac03703a1 0x15ea58bc9710e0a) (w 0x153c212457b8a3a 0x12dc44f84249633 0x158c4a98700913f 0x1194180884b12a7)))) (q (q (q (w 0x1ce03981489637 0x65458ec123028d 0x4843254b1f80ce 0x1240a44b2195ba) (w 0xd7c55f40498286 0x168c32d8354957f 0x219e433857c8cb7 0x2c8e15789b903a1)) (q (w 0x140a4b4c969096d 0xd7420d48a5914a 0x152a593c42d164b 0x28a42c94b2987e6) (w 0x2cae47984109453 0x125c596c401113d 0x2a1c19e4b2f88a2 0x1ffa599c2f91663))) (q (q (w 0xb0415e8a6303ca 0x2cd61f984ce8fff 0x110e2208443081d 0xa7259bc117084d) (w 0x2ab431a4b398512 0x106c01a841c955b 0x11ac0c089ea9677 0x2cfe22e8a7a967b)) (q (w 0x4aa5a0c0d30255 0x16842654b438316 0x35422f8414968b 0x12741918876968f) (w 0xd141a18b369693 0x25e24e80969697 0x257253dc46b14f5 0xd7c2104b4d90b6))))))) (q (q (q (q (q (q (w 0xfe42664b4f8206 0xbd436e897c96a3 0x25f61a383450512 0xcfe0098009067d) (w 0x2932500ca010539 0xd7420f4b5385f6 0x2d5e070829c96ab 0x5125acc24d039d)) (q (w 0x2afc20f4b5b8106 0x162e246858a96bb 0x1a5a57fcafd15fd 0x127443b46e58dca) (w 0xd141a1811712ba 0x286650c86ba96bf 0x2482485c59d1215 0x3544e44921832a))) (q (q (w 0x1b74316829c96c3 0xd140708a0096c7 0x22a45a34a018682 0x285c3ab4b478c9e) (w 0x21643db8311142f 0xd0c5a586970b7e 0x10bc5294b6585ca 0x10741d8841e96cf)) (q (w 0x2ade55b841c96d3 0xbd45b5caed066d 0x2dbe13a833a96db 0x2dc64b887051419) (w 0x2dce2b189cb1419 0x10aa5bac3230b25 0x251c3f38b77822e 0xd141a18a0d0e06)))) (q (q (q (w 0xd0c5bb4b798ff2 0x14942774b77868a 0x2df60c984ca96f7 0xc8c15e4b7f892a) (w 0x294a5c1c2891703 0x11fc2b08589054a 0x161c15184ee970b 0x2e262928561170f)) (q (w 0xb244858a170e6d 0x131a50bc3430ac2 0x190c4964b8b8956 0x2e143f14b8d8d8e) (w 0x77c46d4a17942e 0x1cdc165879f170b 0x15843fe832316be 0x3e44714b5f8686))) (q (q (w 0xd9c1ef8380971f 0xebe1d7858c9723 0x10725c9c181066d 0xd742104b958902) (w 0x2e660cb84d0972f 0xcfa5cdc1930ead 0x4aa19fc7f7001e 0x12a419f4b9d8302)) (q (w 0x18ac31d433f8956 0x25f62b1897c973f 0xdca5d0c1970991 0xec41c0837700de) (w 0x29ea5d0c38b1742 0x1d5c3f384231132 0x120c24287e30ff2 0x12541a2834308fa))))) (q (q (q (q (w 0x16845cc4a7b9742 0x11f40fa4a7b94f6 0x2d845cd41f5889a 0x232a5ccc17f0686) (w 0x2e643f1812b018a 0x22a40fa84d102fe 0x45c34b868f0bd6 0x1f9c53d873716ee)) (q (w 0x2de43fe41f5892a 0x1cdc24a81f50b3a 0x2d2c3f341f594f6 0x354209868110b6) (w 0x11f424287e30eae 0x7d42d084c7089a 0xd041a28a7b0e6e 0x45c5c141f58f9a))) (q (q (w 0x27ac17d8b9a8827 0x1ff43f38a170ff2 0x25f43fe48cb82fe 0x25f6226847f0ff2) (w 0x1f8c06d89c90fcd 0x5fc1a1873712fa 0x1f8a50bc7cd0f6e 0x1d5c4be82f31402)) (q (w 0xa242268a17033a 0x113446587cd0f6e 0x7d419f84c7099e 0x10dc1f985a10f9a) (w 0xcfe17a857c83eb 0x2d2a3abc2f50535 0x1f8c39b8b3f1132 0x6bc472829a9133)))) (q (q (q (w 0xc6e18d817c9197 0x2dca4bec64315c1 0x1fac1a38345093a 0x1ff43e6828903ea) (w 0x10c444c4a018fce 0x7d43f587cd087a 0x20c37148998fce 0x3fc0a28b55142f)) (q (w 0x10ac39b810d0592 0x1f8c38189471696 0x1ff424e868d141a 0xd0c50087b71132) (w 0x1f9c0fa87eb068a 0x2d7c3f9442b8f9a 0x1f9c0fa87eb0f9a 0x157c15647f38b36))) (q (q (w 0x31406d87b71133 0x1f8c0c589c916ca 0x1fcc21e84310e6e 0x1f341a1842b0ff2) (w 0x7d63f381f50fd6 0xfc61f880910169 0x2352215c9c10259 0xc4452047378622)) (q (w 0x1f8e1ae83768f9b 0x1512279c1af09e5 0x61c19b47f38a72 0x13c45ac84ec9403) (w 0x2b861f9838094f7 0x28f259fc0ed16a9 0x11fc20d4b4b8876 0x2d7e07f82ae96b3)))))) (q (q (q (q (q (w 0x2d960e480eb055d 0x5125b9c083028d 0x92c0e74a17942e 0x2de617a833696ef) (w 0xd9a1bcc07506f1 0x2e661bb8afd0766 0xafa5cdc0db10dd 0x3ec3384ba190f6)) (q (w 0x2e431b4ba381d6 0xaec35982bf063a 0x249c258894a974b 0x2e9e1918563125e) (w 0x278a5d4c1c90555 0x1341b94bab86d6 0x2eb61bb8381079a 0x106601a841906cd))) (q (q (w 0x2ebe1d484410711 0x9245d8c037039d 0x2c4a5d9c4ef09da 0x99410a4bb58b36) (w 0x9740f44bb78432 0xf4a0f4c4ff0a06 0x158c45043d387c2 0x38c2d94bb988ba)) (q (w 0x11744d84bbb81a2 0x3c00986a8977b 0x3a5dfc7470012 0xaf25e0c3dd07ce) (w 0x216c42e811710f6 0xb7e16f82329787 0x15dc01085b3175d 0x2f1614d8579053a)))) (q (q (q (w 0x238236fc6df0539 0x10cc0a448e18246 0x11f44594bc78106 0xa6c120857c9167) (w 0x2f2643288e505fe 0x244a5e5c3b906dd 0x1c325e6c323093a 0x9d402b836915f2)) (q (w 0x1b0c46e82030a06 0x24b4283863f0c22 0x69c0d287970f1a 0x1db43ba81a90346) (w 0x1d5a2afc55f058e 0x512386c1a3034e 0x10c420e4757887a 0x119417d898e91bb))) (q (q (w 0x2f3e1b4842895f3 0x140a54eca9d0255 0x5a40574a319462 0x10d452141698166) (w 0x1bce08386f297a3 0xe025e9c0830431 0x29043c44bd587ee 0x2f5e2ce8a5b0abe)) (q (w 0xa8c2af8b7b0f11 0xa8e2ce8a5b17ae 0x15825ebc117057d 0x265c4264bd9887a) (w 0x10c4396877d022e 0x1e5c3c0849d087a 0x2f6e0d381a50ac2 0x1f3606a87cd0e99))))) (q (q (q (q (w 0x1f343be843116a9 0x19042f4812b018a 0x69c0d28117057e 0x1e24164872d0316) (w 0xa8c3c28bdb0abe 0xa8e2cd87810eea 0x164a2afca510a01 0x18aa3e6c3230c7a)) (q (w 0x29460d481a707f6 0x1e2449d82a716a9 0x15c45f47898a0e 0x1e242818a8506d2) (w 0x29443be842f0f1a 0xa8c3c981a90ac6 0x184431d82c70eda 0x45c15f863f0d86))) (q (q (w 0x24343c082c90e5a 0x1e5c0d381a50eea 0x69c0d28bd68353 0x158c24e85908edb) (w 0x158c24e89768f13 0x1dd40d381a50f2e 0x1e4c0d487850f02 0x117443e41a98546)) (q (w 0x1dc4472870c8547 0x1a443ba470d8352 0x6a43b881a50f2e 0x1582386c70d0c76) (w 0x229c3b6478d8876 0x6a43b881a311a2 0x21f621c88ce8edb 0xdda481c2e51205)))) (q (q (q (w 0x1fec1a6836907aa 0x1e1420688db093a 0x1d342c48487089a 0xa7c14d80e105ca) (w 0x190447288a90d4e 0x10f43cb86910c76 0x1cb40d181a7034a 0xfec0d487710eda)) (q (w 0x166c3ba870d0f26 0x1622396c70d0f26 0x12343a6476d890e 0xa6c17282f30b12) (w 0x1e5c496863b11ca 0x68c0d381a50eea 0x1cb43be81a90ee2 0x284a0d1c70d0f26))) (q (q (w 0x166c0d141a5818a 0x1b1a0d1c70d0f26 0x12342c441a78b7e 0x1c361e384d08353) (w 0x1342396c5690c55 0x25723a6c3f3085a 0x1dc655183b90a9e 0x13423bac8eb081d)) (q (w 0x1e023becb291246 0x1bec2bc41a38346 0xda41be47818ac6 0x1bae06286ea8f0b) (w 0x15142a583c90a75 0x14a41f6854a8793 0xebe24183ae8f27 0x13523cbc3f9099d))))))))) (q (q (q (q (q (q (q (q (w 0xd1c31444d5868e 0x10661d88418868f 0x2cfa314c0ff1745 0x10b437047fb8866) (w 0x248e2878bae8dc3 0x2d7a4bbc2c516c9 0x444844a138592 0x1a0e23386829213)) (q (w 0x2b424c4c1871311 0x37c3874a51873a 0x2a162838acc8e1f 0x183a4dbc507136d) (w 0x141c3fa460f88ce 0x2a262338a888feb 0x2b361be80350755 0x2b46227845b0711))) (q (q (w 0x1cda4b3c4d312cd 0xc440d44737890e 0x2e45458636967f 0xa7c14d8255059e) (w 0x16fc4b282bf0402 0x77c14486430c26 0x8dc14d46378346 0x184c2df86370402)) (q (w 0x80231bc1df0512 0x141c5468261134a 0x16ba4d2c7f503be 0xafc0118a8b0172) (w 0x214c42e829f09ce 0xa24306860b11ca 0x141c0db84d303ea 0xa7a545c1a303be)))) (q (q (q (w 0xa242df86370036 0xffc335463783ea 0x19dc2d783530aca 0x1394376801f074a) (w 0x10431b86bb09ce 0x1b3454582030402 0x7d430e85d30cc2 0x77c283850315aa)) (q (w 0x6dc14489a509a6 0xffe0d187f50a22 0x10162b684050cd5 0x159c1a987910cd5) (w 0xe943378a7d0cb2 0xff43bd46618346 0x15b4202866b0b46 0xe9411d83ff0cc2))) (q (q (w 0x18dc35d84e709ca 0x1fd42888ad503ea 0x140c10180410402 0x68c26981df0a0e) (w 0x10160df829e87fb 0x7860f0805b0405 0x152a31bc1a30cb5 0xa8232dc52b0506)) (q (w 0x1134172840f11d6 0x5da330c5850b0e 0x237a33bca610326 0x216c5d0477b88f6) (w 0xfd426849a590ba 0x4ac438884c94c3 0x15e44cd8a2690e3 0x1402545c5510aae))))) (q (q (q (q (w 0x20bc555496392c6 0xfcc21684c6951b 0x2d7e16280b09557 0x25325b2c1110849) (w 0x2134211811106d6 0x1a74253494d8346 0x41c57844a78c36 0xe2422a840c8d3b)) (q (w 0x2bc60d185b30c6e 0x2e8608c8291057d 0x22a423389a30819 0x8c55e49a390ca) (w 0x22a4207840d0af2 0x39255ec1a310ca 0x3960d185a30bb2 0x1ab2039c0fb00e5))) (q (q (w 0x2e9a5d1c1230242 0x132a5d3c28905ea 0x46c072470d8e1a 0x213a5d7c1170232) (w 0x2bb419a484f8312 0xb7a576c3230512 0x5cc0ba8269049e 0x47a0bdc17d02f6)) (q (w 0x47e15e82bb0086 0xdba0bec35f06f1 0x128c46b42698cd2 0x215a16fc1a30942) (w 0xe7425b43798516 0x68c519439d8972 0x76e0d181da8cd3 0x168a376c1a30dd9)))) (q (q (q (w 0x68c00145a38346 0x169e0d185a68007 0x16ca3c8c1a30f21 0x68c31845b38346) (w 0x16be0d185ae8c63 0x187a30ec1a30c39 0x68c30c461f8346 0x174e0d185d28c33)) (q (w 0x2a422eac1a30ba9 0x68c53f48578346 0x235e0d188d69467 0x2b0216ac1a305a9) (w 0x68c1104a7f8346 0x2ae0d180aa8443 0x1ffa3dcc1a30f71 0x68c5d247ff8346))) (q (q (w 0x1b7e0d186de9523 0x2eea560c1a31789 0x166c40641a38346 0x16bc30381ea974b) (w 0x18725e2c4f71777 0x9cc46b4bd78b5e 0x36c4c64bdb8c2e 0x204c0db87a497bb)) (q (w 0x170e2d185c297bf 0x16bc3014be180ca 0x113c5844be38386 0x45c4384be5892e) (w 0x2400786ac97cf 0x150a5f4c8250026 0x3925f5c52907d2 0x2e4022862b052e)))))) (q (q (q (q (q (w 0x2134011815d09b2 0x10342bc85750846 0x22a44328947081e 0x2ee43c487010e06) (w 0x12741fd81f50ac6 0x1e262d9838889b3 0xd3c05c80450772 0x108c42684b50046)) (q (w 0x251c353840f081a 0x1c0438187051152 0x2efa5f6c49d07f6 0x29fa5f7c48f08f6) (w 0xcdc19e8bf1863a 0x2ba60c38ae897e7 0x241415f85550a01 0xa7a5fbc64317eb))) (q (q (w 0x34c3ad4bf9836e 0x845f14bfb81b6 0x13aa5f1c29b053a 0x169c4604bfd8532) (w 0x88c11583149183 0x2ffe05c80e4862b 0x300624d84970cdd 0x2d5a601c2570a69)) (q (w 0x45c15e4b5785e6 0x19741b74c058512 0x2fc0a44c078cde 0x77c4b24c09828e) (w 0xc9c12183fe9817 0x23941448c0b0536 0x1394305890510ba 0x134c0db860d10a6)))) (q (q (q (w 0x28642724c0d8a0e 0x303660682009433 0x9a249ac935040d 0x162c3b342698b66) (w 0x6bc277458b907e 0xafc2ab8b36981f 0x13bc5d884ec9823 0x10925d8c517044e)) (q (w 0x1440254c138232 0x16841fc85428097 0x8c5d74051904a 0x45c5674c15881a) (w 0x10a2567c49d0316 0x13ba60bc49d1692 0x8c4116882f116e 0xa1439248b78a2e))) (q (q (w 0xbd42c547258312 0x162e28b82e505e6 0x70260cc05306e5 0x90c2724c1b8042) (w 0x2b3c40c423d847a 0x2094135843d0e8e 0x90e42184370fba 0x209260ec8b10669)) (q (w 0x20645678c1f8b42 0x308e1358c218ac2 0x2394612c4050f71 0xbc408781e510ba) (w 0x2314326864f05ce 0x143419d8bdd10c6 0xa2441b826b0fee 0x1f1c417872501b6))))) (q (q (q (q (w 0x308c10482c709de 0x45c40c42098a2e 0x9ac3e3858b15da 0xb1c61047258fba) (w 0xc8c104880b0e4a 0x210c121826b0fba 0x16040b683188413 0x22541058149055a)) (q (w 0x8c41138a1301fe 0x2b02392c2cb0ac2 0x14342b18a0d0946 0x20fa286c2890fee) (w 0x2394432850d0b36 0x193c08c811b10fe 0x162c19a8aed0c9a 0x1f7419187250f8e))) (q (q (w 0xb2c2b0826b1032 0x162e2cd85608a1b 0x8243a387258596 0x68c49148958486) (w 0x15dc52681e70a62 0x25942c988b9053a 0x217443f88e510ca 0xa2419a864d0c9e)) (q (w 0x231617a85630646 0x9ac3fb8895107e 0x210c286880b106e 0x90c10487470fba) (w 0xabc07b83188fef 0x8c411388958556 0x11ac5458ade9247 0x3dc3b382fb144e)))) (q (q (q (w 0x63c18c4767818a 0x82c3b38149055a 0x89c41f85631246 0x134c2cd83fb0462) (w 0x20643fb87c7116e 0xb2c2b0850d1016 0x20dc12182090e8e 0x6dc60642099086)) (q (w 0xdfa105c50703be 0x2b3c1b4874700fe 0x1504412881911b6 0x8c613585610b42) (w 0xfe4412849d0c71 0x157440c854307aa 0x8c416487470487 0x1464417820b0f8e))) (q (q (w 0x89c143826b0a2e 0x1ebc41b81df045a 0x145c28c82428633 0x2ec411882c90e8e) (w 0x1ebc41b81df0632 0x8c61168227050e 0x76e145828d03b5 0x8c610482310fb9)) (q (w 0x1f72121c3f70a85 0x10f43a38819159e 0x1464028823104d6 0x89c10482870a2e) (w 0x169c2ed4051845a 0x89e2e180628413 0x8b61b6811b1469 0x2302028c0511085))))))) (q (q (q (q (q (q (w 0x1541b9423181a2 0xc6621688be850f 0x1512286c9191809 0x151628b851900a2) (w 0x2d2443d86e70b2d 0x170e24e81170646 0x176e20883511299 0x25b231cc59b0a89)) (q (w 0x283420e8705089a 0x20fc21a80ff0fba 0x14431c854707aa 0x206424e85170a32) (w 0x28343ee47679086 0x117425a86a110fe 0xf5441f87671016 0x146402886390a8e))) (q (q (w 0x210c40c849d0a2e 0xa6c0d782108a2f 0x75c0ef85bf0f5e 0x28341448ba70e0e) (w 0x12743ee82f500a2 0x20dc31c883f1032 0x14628b87c71086 0x1f1c0ef8ba71085)) (q (w 0xb2c16487dd0f5e 0x18e441f883700a2 0x252a028c545183e 0x2d2460b887b09fa) (w 0x45c19185c3093a 0x1f7440c8c1f0a2f 0x15144218563106e 0x1443a38639107e)))) (q (q (q (w 0x1466228866880a3 0x10322a2c1af0541 0x3e424945c387f6 0xcf231cc41b083e) (w 0x21ec3734747915e 0x45c373ca0d10ee 0x229c14d47678646 0xa6a3d7c2891816)) (q (w 0xc8c58347c7836e 0x1fde14782ba8fbb 0x202e24f85310b21 0x108a301c6030381) (w 0x174c36648198942 0x20962d78a7e8d9b 0x81e0d98271040d 0x20be0dc835109cd))) (q (q (w 0x18c241bc31f1569 0x16ca41fc61903ba 0x2de2421c111022a 0x11944e648778316) (w 0x10401f8c10915f 0xb5c0a748b7822e 0x13aa2d6c2910b5a 0x213c03241c18382)) (q (w 0xc9418f861c89d7 0x24661fd89a291b7 0x2382017c02f0841 0x1534280406780ce) (w 0x248e2308ae691c3 0x25924e6c11b0c61 0x8b20f9c33503e6 0x984280422d83ce))))) (q (q (q (q (w 0xc2ee425984b2 0x3e4490411f823e 0x17760c68b6e8a03 0x18c24e2c09b1389) (w 0x2a7c2064a3581c6 0x185436e4a9f869e 0x2a4a30ac515043e 0x2c32549c94d06d6)) (q (w 0x2b0625184230782 0x19ba032c18900c9 0xc31886151526 0xe482885b07f6) (w 0x1856310869b08dd 0x2cc1e7809b06e5 0x2f2c21143cf86f6 0x2a4e28f85768c43))) (q (q (w 0x1e22567c34f0819 0x77c3fa8ba10a22 0x2b9e4218ad095bf 0x1cda583c0470405) (w 0xd0431b47378b3e 0x2f761d186369763 0x2562606c01f0c6d 0x109c09683bf003e)) (q (w 0x10441d1884d0886 0xa82221c3fb081e 0x165a608c1b705e6 0x16bc1494c1789fa) (w 0x158c48c83888527 0xa8260fc4a10946 0x192610c2f10376 0xbe454940658082)))) (q (q (q (w 0x308e03786729527 0x1b72613c5250a95 0x16cc5684c2985a6 0x2aa600d8aa89857) (w 0x30b628a85130db9 0x8c60fa80e30461 0x16541e085690711 0x7d446045698b2e)) (q (w 0xa240d8886c9183 0xb3c2ca486d836e 0xee425c4c2f8ad6 0x1a6c32f83549863) (w 0x21f21aac3a308de 0x1154337446f833a 0x121c3b0465f88ce 0x2e4460469b903e))) (q (q (w 0x18642b686dc9867 0x103c5ee84108adb 0x26612f809897bb 0x97e15d82d90db9) (w 0x2c1a16cc48708dd 0xf41014b078082 0x30de2cf82d8986b 0x2c1c21380431869)) (q (w 0xc60188b76960f 0x2f25bbc0570409 0x163c36e40bd8232 0x287e08c8a1e8b1f) (w 0x8ca2c7c2910b1e 0x144488423380a2 0xc4e02883129223 0x91a186c0510619)))))) (q (q (q (q (q (w 0x144187424780a2 0x260288008861f 0x4a007c051001d 0x144587401380a2) (w 0x2f060288bc0961f 0x1b72028c05102f5 0xa3c12f417b851e 0x1b761478c2884bf)) (q (w 0x5ea614c1210ce5 0x24357417b8ace 0x30e6190861c986b 0x1a6261dc3f3098d) (w 0x19ca61ec0090026 0x2f040048c3f8026 0x29b25e0c3e707ba 0x1a7a1f3c3e707ba))) (q (q (w 0x31060048013001e 0x30d6009800f1869 0x310e00480130c95 0x1cd2622c4d309c9) (w 0x2562623c7b501b6 0x154414d4c49874a 0x240078c3e9897 0x2f8c11a8334987f)) (q (w 0xbc430e4c4d8536 0xbec3a84c4f85ce 0x1cfc06d87be98a3 0x312e625857898a7) (w 0xaba62ac1890e15 0x134c2734c578356 0x1cac070873298b3 0x64c2664c5b9332)))) (q (q (q (w 0x1f0406d874098bb 0x4d43c2842698bf 0x65c3af4135821a 0x6543854785831e) (w 0x63c3a84c61831e 0x223621c888c98c7 0x129a632c285042d 0x319e220845d08ce)) (q (w 0x4ba634c19318b5 0xa041194c6b80b2 0x31be1098c6d84f6 0x152c638c267061d) (w 0x14a41f48beb0b0e 0x4c007801498e7 0x9e418940158012 0xfac04880b502ee))) (q (q (w 0x2341b383ce816b 0x2886510873484f3 0x1aa2028c15300a1 0x31d639580ef0202) (w 0xa6a63bc07106f5 0x310a63cc2f10376 0x3c61e4c43801e 0x210c1dc8388987b)) (q (w 0x36425c8a67073a 0xee61a1849d024e 0x254627782e512a1 0x2c82028c12100a1) (w 0x7aa533c1430092 0x3642d941eb84ba 0x25441594b218196 0x146008805092a3))))) (q (q (q (q (w 0x2a7a446c0831119 0x31ee42988a909a6 0x3140708785027d 0x31fe120829a98fb) (w 0x300e2c98c030669 0x165a640ca790669 0x2efa0f5c96503d6 0x134c3964c838952)) (q (w 0x321618682ac8e5b 0x321e3b580d50e95 0x32263af80d50e7d 0x1a9c42683b90845) (w 0x22aa1dcc3fb12e2 0x22ae1fd809708be 0x26a62b182fb1351 0x11a41a7808b0bf1))) (q (q (w 0x17e62a0821688d3 0x2dca3b6c59d0ed9 0x2dc44264c8b887a 0x31447a4b71893a) (w 0x323615582ad035e 0xfec20889c110dd 0x22964528b369383 0x323e13d81ed042d)) (q (w 0x27460c089d1144d 0x1852513c26f0671 0x6044e94c91869e 0x214c54f85689927) (w 0x1a8c2a685b31152 0x2fb44f0859501be 0x22ac04b89a1093a 0x61c22f83fb0646)))) (q (q (q (w 0x12745a4884c8b2b 0x17a44b88442953f 0x325631d86411152 0x2c4a034c069011d) (w 0xc3c5d4408f8b3e 0x325e0e48b7a9753 0x85410c82651751 0x32660e480831753)) (q (w 0x326e0c083231539 0x1a6264ec5eb1685 0x1b433a4c9f8242 0xe2411685b29943) (w 0x26a44194ca3908e 0xe2c5c84ca58ec2 0x154653c3731723 0x71c13d83ab042e))) (q (q (w 0x3dc5af82af061a 0x6b25afc0831202 0xabc1328acd00aa 0x10f40418bd3042a) (w 0x20ec22e89e09953 0xd3447a84d31042 0xfec0cb85410702 0xfec652817f087a)) (q (w 0x13141a68380994b 0x22ac269882711ea 0x1da441888451072 0x285c0a380c5194a) (w 0xdcc02a8053042e 0x71c1d583691722 0x16d45af8ca9035e 0x1024041843d0ac2)))))))) (q (q (q (q (q (q (q (w 0x16e427344c587f6 0x2d7e0cb81488b73 0x2ea60e489011751 0x1314652c43d0b15) (w 0x32ae0238268898b 0x190c42d82c1166e 0x32b608b86bb0d62 0x2cda657c63b0579)) (q (w 0x25c4095812d00ca 0x16e2032c1170bd2 0xe2432f85b9869e 0x32c06c8b210c62) (w 0x3540c089c09963 0x21742c785b29967 0x128c2f0836d0712 0x21bc4e489d30882))) (q (q (w 0x45c1fd818117ce 0x129a65ac3510b1f 0x27244e9836b08ae 0x45c1fd818117ce) (w 0xdb40f382c288af 0xa3c4e58ab4996f 0xd443e749cb8ad6 0x28341e0870104d2)) (q (w 0x46424e845d0d1a 0xf0622e84d90236 0x1c044328a771579 0xf042998563141a) (w 0x127426c81190236 0x1cd40fa83fb16e2 0x1cfc3a4845d0e82 0x13143a5890d098a)))) (q (q (q (w 0x165408d889e8783 0xfec22f80cf030e 0x23e439544d9893a 0x31da3e7c0c509b2) (w 0x31d455ac37107be 0x1dec1568367177e 0xc44424859b15c6 0x32e64558c778e56)) (q (w 0x1d2c3a084090f9e 0x7d439a873f0782 0x212a1e0c90d098a 0x21fc55e8cbb864a) (w 0x1a8408a811105d6 0x2b9444f898f0d46 0x158c22e83fb0316 0x1f7c3ea8abd893a))) (q (q (w 0x6bc1574cbd83ea 0xfec2698cb71962 0x45c38b84a10946 0x32fe4138821018a) (w 0x1c7404083f71449 0x289613d817f0312 0xbac17c846705bd 0x9445128a9d13a6)) (q (w 0x1904531425187f6 0x3232512c5b300ca 0xe242e38a2506a2 0x32361fd84670cbe) (w 0x62438e82851389 0x1c464689d302fe 0x321442480ef0d5a 0x134c65b8251061a))))) (q (q (q (q (w 0x128c3c381f11042 0x1d7c19187170942 0x45c54f83fb1352 0x2a7c413881f197e) (w 0x7d465e81170646 0x1a2128c3c1121a 0x9443f0406984fe 0x18c418e8cb684ff)) (q (w 0x147c28e8c0111ae 0x241465149c58936 0x219c377860f10b6 0x134c22e83fb0afa) (w 0x235c0d785b88c1f 0xb9417582f90566 0x126c59789c50c1e 0x134c1fd845d113e))) (q (q (w 0x16bc3018cb08b73 0x16e410d8321196e 0x36406580c509a6 0x117444f849b165e) (w 0x16e608b818b07f6 0x20ea301c8b7025d 0x9fc0fa81f10b72 0x24341e082511052)) (q (w 0x23a22dcc2511066 0x16e4422460f86d6 0x11744e945b984a2 0x16e4646c845138b) (w 0x94441483fb0316 0xf0413f8117121a 0x31447c8c8884a3 0x31447c8a2084ff)))) (q (q (q (w 0x32c608b8a9e8b73 0x2caa13fc27f0b72 0x32ca65ec34f0752 0x134c65e8615196a) (w 0x207c2b783fb1042 0x2040eb8c64996b 0x624321871d0582 0x32d420789d30d16)) (q (w 0xc8c38b84a30942 0x7d41fd87d5022e 0x18241b481e8996b 0xd341ea8ad106f6) (w 0x1a8420884b903ee 0x1a4c42d88a90d86 0x6f453e41e98d1e 0x25341a888f51656))) (q (q (w 0x127422d81e91756 0x134c0c583fb17ca 0x1c43ec8b09037b 0x21244ba86990076) (w 0x1f5c45587550622 0x15bc0fa81f107f6 0x62c5f3818b093a 0x7a613f8cb5093a)) (q (w 0x31406a88f90ed5 0x18c42d68a2484ff 0x21244ba86750076 0x30042fa85c90622) (w 0x116c1a88ad10ed6 0x2f9424d85e108be 0x2f9c5a189d31382 0x20a408b818b04fe)))))) (q (q (q (q (q (w 0xfec0f488330fc2 0xf0412881f503e2 0x25420f4c4c5121a 0x22a4432840f018a) (w 0x158c24e884b0e02 0x1d2c22e83fb0646 0x72439a87490e7e 0xc341554251921a)) (q (w 0x1ab4038821503da 0x27443af80ef0202 0x209c3ea8787022e 0x1f82080c0c507f6) (w 0x4040fa87df157a 0x9fe0e4890d0dd2 0x9fc08b8a9f1919 0xfec12881010316))) (q (q (w 0x1ba4062890d0392 0x296a080c1e9098a 0x117c4bf42518b3a 0xc8c0c2873f093a) (w 0x1c2437482e518ea 0x72439a874b0556 0xb9464d875e84ff 0x1ba415580c501de)) (q (w 0x1f5441486ad022e 0x3bc3aa430d8392 0x3bc3b543c18d32 0xf0408b8a9f0cea) (w 0x22c043863681df 0x17f44548165082a 0x227c35586a3022a 0x1f8438a849d012e)))) (q (q (q (w 0x117c0c581f507f6 0x2a7424a831a810f 0xb940438117113e 0x2dc06080bf0556) (w 0x56422f810b0342 0xfec204818b01de 0x9fc18686e9018a 0x1c403d808104a2)) (q (w 0x135c0e481011752 0x1aba043c4c503d2 0x3d43a940b78242 0x48c06286af1352) (w 0x65c44683171812 0x30604183fb0f96 0x5fc0c786ff131d 0x2dc42b1810d028e))) (q (q (w 0x1032077c45d093a 0x3bc3e5410191e6 0x10f404180c10f7e 0x30604387c90f6a) (w 0x1ed408b8b710f95 0x1ccc48687bf0f92 0x1ccc65280870182 0x32c43da40c1810e)) (q (w 0x42e3df87cb01df 0x21e04380c1121a 0x23d4208801d0855 0x171c5908a2506a2) (w 0x134c233865f0712 0x3061fd8117196e 0x68617c85730381 0x14d432681e31605))))) (q (q (q (q (w 0x70619185931806 0x251c1608047166d 0x70438387030c86 0x3645908cad0342) (w 0x1c5c25183fb0196 0x6862b181170646 0x4b459b88b706dd 0x1a0432185eb10b6)) (q (w 0xfec0d084110d16 0x45c19187170946 0x164c12e85348343 0x19432087050582) (w 0x1b5c0d083510816 0x189c2e386010cba 0x158c233865f0712 0x1c5c25084a307f6))) (q (q (w 0x26020d0c1170646 0x2d840328a25008e 0xe2430a85c90302 0xfec1a783510816) (w 0x22dc0964065822e 0x36428f87fe8383 0x22a4429841109c6 0x2cdc34b868f0c86)) (q (w 0xfec65b80c106d6 0x78e2698455022e 0x23fc2a686f90ae9 0x14741a7840d0202) (w 0xc3602382c083d3 0x15d218bc9bd025d 0x1bec18dc40d1892 0xd34278436f8d16)))) (q (q (q (w 0xb1c04343c1881a 0x13163b387ca8857 0x1c4c1fa84c9092a 0x2df2264c17f0312) (w 0x10dc2358753089a 0x1efc2d084950f7e 0xfc5dd45358856 0xcec09782c10bae)) (q (w 0x1a5c32685e10c86 0x132429a884d1786 0x36420581e3086e 0x1ccc08b81f50196) (w 0x21c3da81f1116a 0x78e226842b0f7e 0xefc06081a1094d 0x10dc26489c917ce))) (q (q (w 0x1134233845503c6 0x7c445a873303ea 0x1f043df80870f6a 0x168426740c18856) (w 0x5fc0c4871307ea 0x168459a41a1886e 0x78e24a84370326 0x7c404388b518b6)) (q (w 0x1ccc262842b0f7e 0x21c3da81f1116a 0x12540d044c58856 0x30426289d3145a) (w 0x22d4399811707f6 0x1efc04387b503e2 0x1c5c3e540c18856 0x10dc61d41a1822e))))))) (q (q (q (q (q (q (w 0x1ccc3da81a1092a 0x16740f88087116a 0x10ac3df80c10f92 0x2dfc38b41a1889a) (w 0x316c24384370f96 0x13162ce8733022e 0x1d4c389848716a1 0x5fc0c08189092a)) (q (w 0x68426289d3145a 0xfec06087c90b3a 0x7c445a8733022e 0x10ac3df80870f6a) (w 0x68619187ca8183 0x30621587b50182 0x1d4c22681931689 0x1d9c24a843708d6))) (q (q (w 0x23a262c7bf0f96 0x30426287c9089a 0x21c3da88b50e66 0x23e21587bf03e2) (w 0x164c02384fd04d1 0x11e42d887f166e 0x11c37786810635 0x3641b786430582)) (q (w 0x128425183fb0196 0x11e2b181170e2e 0xfd404089e5166d 0x624340871310b6) (w 0xfec02389d3081e 0x121c5be4047822e 0x1d4c4cc8c928637 0x11c3e4859d0636)))) (q (q (q (w 0x10dc3e58717092a 0x1ccc08b81f507f6 0x21c3da81f1116a 0x10ac06084d70f7e) (w 0x10ac3da81a1011e 0x11c54f87ca808f 0x10ac3da8733022e 0x11e0f88087116a)) (q (w 0x25c436187050b31 0x128c29884230d26 0x1284032408786d6 0x23e1a7845680cb) (w 0x30623984831869 0x32021b7c1bf11e1 0x6fc36f83f5864a 0x1a2c2df82a11842))) (q (q (w 0x10443f2864f0e02 0x21644538c048857 0x48c61444578646 0xe041e28372898b) (w 0x14c33943c586fa 0x14d643d829c8993 0x153632b85bf1899 0xa7426a822d0345)) (q (w 0x246436189710c4e 0x12844728c1f0c56 0x18ec31f86410946 0x158c19182bd0e2e) (w 0x135614482f507f6 0x216c2f488ff0885 0x1d52221c62d0c6a 0x48c33a45739352))))) (q (q (q (q (w 0xd8427845999812 0x48c64f45ad8396 0x48c09086748b8f 0xa6c270833e8b93) (w 0xbd44728865177a 0xf6a2fac28908ba 0x12d433e8601831a 0x211c24b81a3096e)) (q (w 0x3441fd8ca3045a 0xefc655460981c6 0xfec213884d057e 0x261c5e584b48c6f) (w 0x25bc426465d9802 0x232c10c46d7949a 0x2bb415e826b0c76 0x1ab4144832300ee))) (q (q (w 0x1b5a374c7d51052 0x18da36bc45d093a 0x1afc3f4860901a2 0xa2431d868f0d46) (w 0x1f840f485f5002e 0xfec36b88330cea 0x484374845d05ea 0xb2c02382f50246)) (q (w 0x18da00bc10d03ea 0x168400b46378512 0x1bd41188688802f 0xfec3468a4d008a) (w 0x15da118c45d05ea 0x2194315829b09b6 0x20c10b44db91ca 0xcd4496826b03ae)))) (q (q (q (w 0xc8c26d864f0c76 0x207c41482890ac6 0x18ae17a83fb0faa 0x20c0a280c50fd1) (w 0x11c16582f5087a 0x11c315868988ba 0x5e00b82cb0b42 0x16f43c2889316e5)) (q (w 0x28a4525462b8512 0x1ffe1df8c668dd3 0x30144268b370646 0x2164316885d10b6) (w 0x1cfc34287d5022e 0xbd42d083fb0fd6 0x1b5a446c017008e 0x1d2a118c2f50462))) (q (q (w 0x1cd42fa8701141e 0x269c3a08047134e 0x5e0238017111a 0xb2c446c18f1915) (w 0x23ce07088aa9197 0x2fc56680f50991 0x2fe041843d143a 0x25ec264c8eb16ad)) (q (w 0x102405f48eb8512 0x11c3ef88eb0ed2 0x23ac3b4888d07f6 0x209c02383fb0fbe) (w 0x2fe16580170b42 0x1784454885b0bb5 0x6f402b81310bc6 0xfec5f281f108b6)))))) (q (q (q (q (q (w 0x36c24e8871022a 0x6f6584818b008e 0xc844728c2111ad 0xe8c1df85db863a) (w 0x2f9c43189d30bc6 0x45c5cd89c11392 0x2f9441887f90fbe 0x62c02383fb01b6)) (q (w 0x5c41380bf0e92 0x135441440178b42 0x5c02384d7021a 0x2fe2d087d503ea) (w 0x11c16581250c55 0xa7408b84428c57 0x2fc3158c530e7e 0x168414a87d50512))) (q (q (w 0x11c17a801709ae 0x2edc0d640bf83ea 0x19d403b81cb042a 0x18ae16581230242) (w 0x5a132c2650359 0x2fc17a86d70c56 0x1b5c3a58047021a 0x11c05f89a705ea)) (q (w 0x8c43f0462b821a 0x10c2a687068463 0x2e9c54f8323141e 0xbd43f480d10512) (w 0x1cd43a586d788ba 0x2fc4d3862b0d12 0x135c02381f103ea 0x2a7c42240bf802e)))) (q (q (q (w 0xb2c446810d0c57 0x209c3ef88eb0ed2 0x2fc1fd80470b42 0x116c01289588d13) (w 0x110c4e9849b11a2 0x45c43889c117ca 0x1d2406d818b0887 0x209c3fc87df0d12)) (q (w 0xfec00b84d7017e 0x235a00bc5a1008e 0x148205fc46708aa 0x136c31d46898d9a) (w 0xbd41fd84d5057a 0x135619182890ac6 0x132614484c914ad 0x136e5268881141d))) (q (q (w 0x169c31886650cb9 0x1afc30486370236 0x7a431d868f0d46 0x38c06883fb0bea) (w 0x7a617a845d0fd2 0x2d2a2fac6210969 0x12145df46098596 0x188626784d10952)) (q (w 0x224c39583f3112e 0x11c1fd87350992 0x45c26a4637895a 0x197621b88ce89ab) (w 0x11c31b8685089a 0x2cd231bc609002e 0x1ffc20746cd886e 0x216c47f8b37109a))))) (q (q (q (q (w 0x1caa3ffc62d0c6a 0x64c14a8c5b1352 0x182402383fb0e96 0x15cc3f048818c6e) (w 0x132426a876a8ae7 0x36c1fd81f50ae6 0x18dc0c980471102 0x15c1b4837a8ae7)) (q (w 0x4b459b83f9069a 0x17a44b887270822 0x18ec32081891152 0x45c1918c0510c6) (w 0x36c1fd88450fbe 0x15cc02386090e92 0x45c1fd87fe86f7 0x1cfc0f487348ae7))) (q (q (w 0x11c0fa8017140a 0x18de502873e83d3 0x1b5c3ffca050e95 0x5c0f886370462) (w 0x7a60f4804703ea 0x1f5426a857310b1 0xbd40f480db134e 0x7a60fa837b008e)) (q (w 0x7a400b8a050e91 0xfec24e81bc802f 0x6f60c5804701b6 0xd3c1df84970bb5) (w 0x27245f388630bc6 0x1f7c08b8b9b1382 0x62c02380db0ff2 0xdec0f48827002e)))) (q (q (q (w 0x8c422187de8463 0x1fe400b80db0316 0xfec1bd81e9104e 0x11ac3954017808e) (w 0x8c6502874083d3 0x1f521bdca5b103d 0xdac3c4444394b6 0x9420844d586da)) (q (w 0x2394454829f17ba 0x53c2f685fe8ae7 0xbc417381c3089e 0x103c00081190b76) (w 0x22a42b9829d053e 0xfec475828911ca 0x1044648840e8003 0x53e47288a916ae))) (q (q (w 0x1044207802506a9 0x23944548b57053e 0xa241fd82bd0c76 0x70e1a8836e804b) (w 0x7ac34084fd1699 0xfec5f6840d0b2e 0x148c5fe833486ab 0x86c129865710a6)) (q (w 0x7ac5dd87070e02 0xd5422d8ad1010e 0x15bc0f883fb0d22 0x68c3688323002e) (w 0x2a7c08d85a70c0a 0x94e02380d101c6 0x10344f1845b0ad1 0x190c45489710e0e)))))))))) (q (q (q (q (w 0xd561fd863b0c82 0x94c3f886fd10bd 0x46c0d1832306aa 0x2572129c047153e) (w 0x21c2b481eb12e6 0x7c41fd838917da 0x1b944264355808e 0x134c0f2856c86df)) (q (w 0x1a8c15d8c790bea 0x22a432185bf10b6 0xaee144868b0d02 0x278c2cb84fd03d5) (w 0x1a44302885b10fe 0x1a040df86430b4e 0xfec20888f10d16 0x2a7c08c811b0646))) (q (q (w 0xaee15d840e83d7 0x1044207835115cd 0x2b9c25b452387f6 0x22a42df86a3080a) (w 0x62c06d85230d16 0xc8c0a78cae8adb 0xa241fd84a30942 0x79c1b689ce8b77)) (q (w 0x1c1454c896c8bb7 0xd544d087f1031a 0xc8c129834f0816 0x16bc30381a30cfa) (w 0x94e02380d101c6 0x30e205ac48f0169 0xc8c0124355863a 0x1dd45ab40258942)))) (q (q (w 0xc4c63687f28bdb 0x1494520830b8616 0x1816513861e8beb 0x1954610837911b6) (w 0x36c2f185e911ca 0x210a1bcc18105e6 0xde4095813100ba 0xfec23483890c4e)) (w 0x128c0c082f301b6 0x3798942 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,567607605341681827318476714830877574725638),(1,2531760464959142639275102505317450561347376994478089879556),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(11,9297920179767735935061),(18,172884047458250079203332477144755171672084),(19,8412530502476195242009),(20,515044718053547161499015979150),(23,8117540287059636330629),(24,98967322140813),(35,6235476935654773530676),(36,7969822190145161560199),(37,7969822193993922060423),(40,67103500276666613709832339),(50,6378295560268980797804414578466098152178256822180159640895513),(51,7969700589106596290695),(52,6383334645811997974663),(57,65288783476248604302254213),(67,38387232159450403762200638),(70,7674638256169058181253),(71,11510507473689501226080700170130559596599202488340),(75,12987079838376353505309),(76,1216014784571498502),(85,14647012062339038109700),(88,846777897163399321),(90,5131957236223072967631589717713032),(91,6641517000300547833908),(94,1062178850868946647605405974547),(95,2535563671855448907461402672087084),(96,9335065932723052249140),(99,886461786031288140784453672992),(114,163423802254450952530827460612),(119,54406347792550033403314201),(128,267426484283635825972804730948),(133,8264952040789266300953),(143,51509329287318229683920247373133037572),(154,846810231062345665898338771026),(167,38091769213435473229577181088898287817836544278548),(176,703177750596666467320108105748),(180,62870636581021727692275848),(184,6383316631413488566420),(189,15237573608719084118071),(190,7969952820925654245509),(208,98960274808884),(209,15089819494550180372486),(210,990910679572062229),(211,2941237),(212,1153060607123488925),(214,11678310534),(222,15438527310425437141451181533648351202508087410713),(224,6937351691901245574964989965533191),(225,30528513261087326856183813),(231,810742502202318980),(232,1026915284316102788),(233,1026919682362613892),(234,1026919682631049348),(237,2150190453584401461496005454520324),(240,89464348038143194538647559),(241,15100780639),(244,5756068766866458976280),(245,1416234810301726839448864548010525579949703188),(247,1135037413527748780),(249,792375319181330021054232731685),(250,67),(251,886471457437845056170932953120),(252,4021840609817492029444),(254,38388006895683750760792096),(259,10920940921525658525704),(260,25994340200031293565616132),(261,38387195256937462955900969),(272,307041168527758110209454997532),(275,19948161548430509430849540),(278,108211478896886720403791879),(280,1153046860274630680),(281,102266259734690),(286,13134550210374361653293),(289,140753462198417),(291,9445868003702574022860),(296,16980385976),(297,15438527285924774355282579727901589455794562310150),(300,13208337187768711503919),(301,1396146124410445839),(303,124833028297934009629335590),(305,128452426897000134244352014),(306,11879637126),(308,30830486412040401280090116),(316,4624914339080907542160826988372104),(319,311735870215873162625745450179505045544984),(323,13826056359),(329,163425616602537183589726994436),(337,12544348973408069525524),(348,108202698242201285109932073),(349,19887856751218137450925598265332196665541274809666216579465222),(353,2109625640725028670359478737354774),(362,262462330902642123870004674578),(364,1153060607928541337),(365,155039394127890),(366,126035017979635242799349786),(367,2576128491667288936085707345477676),(368,1135011022027194523),(386,12987079838376621506589),(389,633901773380000877872617373853),(390,11437301115362016935943),(391,1139514621721690274),(393,1139514621251829917),(394,103915929854108),(395,2287612455515962130440),(396,123709353934984),(397,9445872500154973225117),(405,945882303675396962261567692846),(415,1711436585126035509),(419,224307217989731),(420,887298196832829572),(421,896305396087570564),(425,1459212463857246212),(426,1819512527802261548),(429,972890232742617221),(435,1026937276964839556),(439,28412966877252667945926678),(441,13826056326),(444,172881056715539494448266031467219764060177),(445,1153046861281263712),(452,15053020595190753755202),(454,923326993851793540),(456,932334193106534532),(458,986377388634980484),(459,119860593524899),(462,1585320401457225760),(469,8412688191692588777604),(471,77380587521266241387331744),(476,8701468188776658409987367395074069),(478,1765480330611507246),(480,12544817384603291131986),(482,118760410251398),(484,140753327489198),(487,7674728336957899939976),(489,1071978770998018193),(498,932341890627543180),(499,123709689569406),(504,7563957791726800871560),(506,14094753694022032130095),(510,59488956659663841706005026728650768388),(511,886396201694690895436865437737),(514,11363649242107861958661),(515,15052948535398095282194),(521,11437553330685045284889),(524,125359158239381),(533,1416263395516071665452384538681071099355234310),(545,140749837172790),(546,3449173),(547,124826092304153396034289690),(555,38386604889072259125649433),(567,1153045214430208153),(595,311992929976338370547801489474),(610,1134991228871409788),(612,4612068869479382556701),(618,2150190460839210870385628521054212),(620,172881056776401581562080888890769572864021),(621,38388006895682650913603639),(629,6491024723644824897792068223549444),(633,129757741613093),(640,7969952792885087879313),(646,26296424243129542303285273),(651,38387896242242555199545369),(652,21104030009139818081447655068085469228),(656,1639370194458083372),(657,462801633332184017079218392570527962292244),(659,1876173),(662,16040648878),(666,846844077627690166491336065044),(667,1648386740299874350),(669,16040706222),(674,1387199398966370324),(678,71946493676245762537683182017566621702),(684,1927607717301207090),(687,314470019275912684102266372134),(692,8276168942867201469388755357417534),(694,1182076985717155296462739875082598158614863895),(697,69288037731723697135179020372218626054),(701,114852565098902885036040252),(709,16980312248),(711,11601851326022184015423370215506988869807513960452),(714,1416241617112281756156566641793184340902035462),(716,534845713462633789050758135934),(721,1751936540138848260),(722,15384998935374231478297),(723,1769950938648330244),(724,990910679572979869),(725,1531332180906229780),(726,15369314437),(727,1823994134176776196),(728,3318039),(729,1842008532686258180),(730,1157551010463686792),(731,15385147558008749203476),(732,76471347307679521557626901),(733,11602052036812857837147773500882048111835760214036),(734,562996686222671901),(735,3547445),(736,1860056471401062438),(737,1531274456680013892),(739,84122774044726),(740,84122774044798),(741,3318031),(742,3350799),(743,3481873),(744,3547409),(745,1751958533056086060),(746,1769972931565568044),(747,1396146124343336982),(749,31133049957870936080433159),(750,1441205211233591313),(751,3514653),(754,3449113),(755,257506036793998641153001570312),(756,3514649),(757,3547417),(758,27808430166953311500214292),(759,3219739),(761,3318043),(762,77380587539275689678356637),(763,3416349),(764,9482567807375242477704),(765,689132665060360244),(766,3547421),(768,12396648911232129663009),(769,6937351691901245574968838457573383),(770,8296297841557497733071040762085393),(772,15100879001),(775,255044968012293734397450125334),(776,3481897),(777,3547433),(778,2515281263158786803703400460992540),(779,32039854998555396720312336),(780,1783483730447679532),(781,14499618272979467206722),(782,1819512527466643500),(783,1842030525603495980),(784,5192853996842175082208334248607768),(787,14942340130748496445506),(788,815235655193903188),(789,76166901865148916290740246),(791,1265544484197122068),(792,1787965337157812228),(796,623989487689483388551498858649),(798,3137847),(801,3547447),(802,1896082519909613618),(803,1139529467276206237),(805,756685010740740136),(811,3547457),(812,3252549),(813,1153060606787821713),(814,140752589652128),(815,119688268305299409180672066),(816,633901773379451379886420426772),(819,3252585),(820,314470321470415540720478142508),(821,1945622115810689074),(822,1026900988382969956),(823,14610298737421724516418),(824,954843394345042004),(825,1134987379439861884),(826,80273342496894),(827,564568668108900889777277214868),(831,80273342496854),(833,1878069770868924493),(834,563000536660877337),(836,32947139744644019507281964),(838,4686035998007800537158),(840,1396185707164639270),(842,9445746396616225038496),(844,80273342496822),(845,9335079443514820132892),(846,7859209291242790887558),(847,80273342496870),(850,2892057),(851,3514721),(852,684627416702812184),(854,1008886589873487968),(855,810728206269186100),(857,1396172513025081391),(858,3449189),(859,3481957),(862,31133566412661804285370376),(864,3449191),(865,3481959),(866,9445872500154570481824),(868,657604719426961424),(870,140752589668512),(874,881506399244266231986032812052),(876,1837529677708247086),(877,126034354072493372836585513),(878,15237452002731642806327),(879,51177427936563469212387987540404125700),(880,125909182619784),(881,8412544059460069523593),(883,38388006882169101574660118),(884,314473646274736963223181312038),(885,118761550553109),(886,484579372508127609298420768501293839138852),(888,18135842874288826065534996),(889,959367887847760005),(895,98966516506685),(902,9445746396616225054880),(903,2048751176628746425861783922286597),(907,38386863152510234679238678),(914,139102717812889),(918,126035202631746106753171506),(923,1139536614907093149),(924,2213848007116409045024),(931,3579091739246187642912),(934,1153045214430666912),(939,828746454143238280),(940,1720444882952609847),(947,4686035996358532849689),(950,139103321948317),(952,7748752081750438496603893685411872),(954,1391662868097286164),(957,1153060607526084765),(958,792359005102975345870463696956),(959,126035128867289459990429732),(960,1945624866401779772),(962,88520954478620),(964,262470492037476332790507159556),(966,140752589357209),(968,262468981064678267941168398340),(969,1153060607928934576),(971,9445746397715736297617),(976,11437445226701466550279),(983,31132127521588059002183716),(988,3456759802610970293228846808983953707041439748),(995,11363649245956354228265),(998,1400689311288770615),(999,1551023189037461496182749690156356376185441563844578312213),(1006,314468205850073573737623715848),(1009,1031443076219535558),(1010,15384967400829514850324),(1012,4612100396326377136148),(1014,1860056471401062422),(1016,1720444883154198590),(1018,13208364209366676987945),(1019,1396149973305188390),(1021,125908376821907),(1023,140748830785560),(1029,14093884496543895789647),(1036,12618144953603627565126),(1042,262463237744567271133242507268),(1047,107598235323386772274356229),(1051,210015244632123),(1055,17613609726801645310645872814238875652),(1057,15089828501747556081668),(1059,12618036870511105556559),(1060,6936804533563372576901),(1061,1720444885033271358),(1062,1540282755446382614),(1063,1441184869127495697),(1064,314466089898014508338383159316),(1065,3416421),(1066,28412966809682178847457288),(1067,6896281739058667973788143892611076),(1068,11363577188362450542617),(1069,3383639),(1070,3383607),(1072,18740379584583234373206036),(1073,25691961310803128658108438),(1074,3416445),(1075,37782916796576829731733536),(1076,37783433323428041827393568),(1077,1720444882952634419),(1078,3456788386828252150479121295447848218536230916),(1079,10330568524683647590420),(1080,28412966877236173258014740),(1081,1265563178176757782),(1082,13023973324872827199510),(1083,11806479210458009477145),(1084,1013432525396541492),(1085,1540282755446104086),(1086,1153045214430232729),(1087,3383679),(1089,954847243776589908),(1090,118761551200389),(1091,118761551470725),(1092,11363464594523139842073),(1093,1067469668241670228),(1095,119309091897396),(1096,14563311640),(1097,14563409944),(1098,76169189653278906742243481),(1099,1153045214162182304),(1100,119309629563028),(1101,1396146124611698710),(1102,12950091770787864870978),(1103,29319919527919614859411478),(1104,38387896273767753061204000),(1105,1391681012522254396),(1106,2109625644049759195788039638269977),(1107,2548021),(1108,3416405),(1109,4685909891720541347860),(1110,29319919527919614859722784),(1111,12987070831177568067609),(1112,2629941),(1113,123709555384525),(1114,101715093651496),(1115,103374594950219900188172295),(1116,1720444884831944759),(1117,140751985352873),(1118,3137857),(1119,123709555261576),(1120,1992356458997280194564),(1121,2287643989510319243286),(1122,314474552710761668426156384304),(1123,689132662241525788),(1124,6789108968389319229576),(1125,92919269892246),(1126,1860020734655873062),(1127,1153045214430691488),(1128,11363577185613537116185),(1129,6198795141428650868776),(1130,1153060608197492924),(1131,262470492037476332793191841836),(1132,140754468700221),(1133,1819524075560099884),(1134,14765695124),(1135,1153060607593193629),(1136,13208422760010325221414),(1137,1139529467276009620),(1138,3416373),(1139,1153060606586618013),(1140,29319919505397767626555414),(1141,3579051201351647666205),(1142,1535756613347213332),(1143,25692699239112873404039188),(1145,4685909891720541544477),(1146,257522057164249056065618214932),(1147,29319587432472643843104788),(1149,210560637861920),(1150,139102180466737),(1151,3514709),(1152,101166412488840),(1153,1153060607592603709),(1154,3383655),(1155,38388006895683750760775712),(1156,7969952807730374049939),(1157,139103321890973),(1158,1843384),(1159,1153052360450875589),(1160,77379554463061318557016224),(1161,115465033918152339079282710),(1162,84122774044758),(1163,703187724824897537175839735820),(1164,15385147574503235821645),(1165,1860016886029533206),(1166,3121509),(1167,972894631258988692),(1168,972861642219094161),(1169,12987070831176427241489),(1170,7969822190145161576593),(1171,38388006873147058443141158),(1172,954864831465685016),(1173,101708449873944),(1174,1396185707164614694),(1175,4685743240939793858592),(1176,3121473),(1177,4686035995257343541280),(1178,11400556238304780255240),(1179,7969822190145430036613),(1180,2629929),(1181,15369674916),(1182,118761551667336),(1183,37783433282875301464260644),(1184,37783433305389451108974621),(1185,1387154318989631508),(1186,274854729019115366590001463342),(1187,3449175),(1188,1724930340168548422),(1189,38387896201690914952200230),(1190,31240779577655527425639675988981227375052806209540),(1191,1711498158918287452),(1193,1724948484660625468),(1194,1589839396126556220),(1195,1387141674270367780),(1196,262473514794756239832709087236),(1197,13134635782615975370788),(1198,12618144956902162448454),(1199,1589804757013643302),(1200,1441221703438303264),(1201,886458763938104537795170590758),(1202,1396149973036736550),(1203,107598235332395619655786537),(1204,38387896215219308503482400),(1205,130855843790957),(1207,3121495),(1208,3514711),(1210,846777897163399315),(1211,1031423831812808851),(1212,12544200348022960726045),(1214,1400689310483333182),(1215,3579091739246321958944),(1217,11363757346091440709657),(1218,1387177408264028180),(1219,1540282755446382662),(1220,563017030140674077),(1221,2287666510258040504352),(1222,2287666510258040471572),(1223,37783433305411993916112928),(1224,1544788004811014176),(1225,4612235516959716245536),(1226,4612235516959112167456),(1227,1544764912113598486),(1229,3121493),(1230,69217054268010726790176788),(1231,114860497212360430753120276),(1232,4685909893919564873760),(1233,15385147574503101579341),(1234,15237433991081509568534),(1235,563003285439946777),(1236,4686035991410394767380),(1237,940942028867007175288410374204),(1238,1445724207111176252),(1239,1711436584052219964),(1240,15385147558010427047996),(1241,17248010364),(1242,2531609),(1243,31133566403654604560826376),(1244,101167217877140),(1245,1391682107537244198),(1246,154485544845344),(1247,18740379517029239962648584),(1248,26297272829385728552280084),(1249,15385021453372368724036),(1250,309514329408786528776199782420),(1251,2810165),(1252,26297272838392927807021076),(1253,38387453497858540018556983),(1254,119989097627488584571437060),(1255,26297162157928486757777430),(1257,27808430166941764950343700),(1258,1441220604396306461),(1259,1711436586065600541),(1260,10330424401798990340103),(1261,2213825479221123923976),(1262,2213825479221123923988),(1263,2287612455515962130452),(1264,38386973855493775927328800),(1265,12618144956902162473030),(1267,118761550749717),(1268,1540278906014556182),(1269,4686035995257209282592),(1270,1711436586065690677),(1271,10330415389651463372805),(1272,1711436584052031539),(1273,15790975927630359339028),(1274,92365487071272),(1275,86321730322579),(1276,3579082725449997352992),(1277,7674552683927042113669),(1278,1134995627052072988),(1279,76168267176432291701039189),(1280,1441205211233746973),(1281,139104194527408),(1282,17181253785),(1283,7969822188495894134932),(1284,1441184868859117585),(1285,1400667318371532822),(1286,1720444885033271351),(1287,14093884498192760496183),(1288,1400652473018236948),(1289,117110136406169),(1290,1013431426488451100),(1291,68916741540235552991920276),(1292,267426484283635801780595769380),(1293,1441220603456757785),(1294,92919269892244),(1295,1396163717401862163),(1296,702645110458204181),(1297,12544348967910376710169),(1300,1616862093402554430),(1301,1607853794636169276),(1303,38388006841633956014825492),(1304,257522661627167870579594543126),(1305,63473212927221098099327446318045315116),(1306,119989023840511190087385094),(1307,12617996332615759978518),(1308,140754467790909),(1309,77379554463061318959366301),(1310,15101264056),(1311,15237906878391454023718),(1312,140754468774076),(1313,972894630655205529),(1314,1873567272162672702),(1315,140753462108336),(1316,7674638256168252801159),(1317,13208364209916567396390),(1318,1711437685778513980),(1319,4686022485557973057568),(1320,37783433336941040001228877),(1321,1139534415280119956),(1322,9445746396616224669791),(1324,1720444885033402430),(1325,17181712568),(1326,138548934582326),(1327,138548934918205),(1328,9445746396616224669841),(1329,1396149973036507155),(1330,139102718173389),(1331,534845714237464599089913167912),(1332,14094708658021262041135),(1333,11437229051169969717255),(1334,119860593524862),(1335,936845490254913671),(1336,12987070831176964505632),(1337,208924121587772),(1338,208915598762076),(1339,208915598639163),(1340,1720444884831576111),(1341,1031432078888337540),(1343,1819512527466668073),(1344,1603340298196131876),(1345,11437229051170506792998),(1346,314470019239010186554421731369),(1347,1711436584051941421),(1348,15385147564608570695757),(1349,37782326446705681365180436),(1350,1026940575633997924),(1351,10330559509787811454981),(1352,421967749342159458715783104809592705564676),(1353,1711436586065633325),(1354,828759099801927719),(1355,13134568226422474448964),(1357,210015244607582),(1358,2287666498711490576404),(1359,4685909891720541560854),(1360,108864805675144),(1361,115465402853049207104331808),(1362,1441221708136013856),(1363,108312969494662),(1364,10920940888539839766533),(1365,1153045214564942037),(1366,1391629878721429524),(1367,115465402853036562720612384),(1368,1783469987894755344),(1369,12544240884268098854917),(1370,113812608196743),(1371,76170591758970140203647124),(1372,4624914339080907636745215457599633),(1373,269902968788186869195566759980),(1375,959375034069352613),(1376,115465033918169381509677135),(1377,119860593524822),(1378,1589840494832894014),(1379,17181614264),(1380,31434358922440823179313160),(1381,2941239),(1382,8412688191692588884104),(1383,12544240884268099321933),(1384,123314344747336099095494722),(1385,14966907014),(1386,13208332683068297371689),(1387,7708157486397782161131526119137362),(1388,119688342092277903713206338),(1389,4685896367176019271718),(1390,7969822201690503454853),(1391,32704555890997843541900107150508521062232009785348),(1392,123709555245192),(1393,139101979713693),(1394,12987070831177568526368),(1396,1585335794821480477),(1397,1134960438653132854),(1398,4685743240939995267094),(1399,37782510810560876977037334),(1400,3791296842547965798877896812522907600360095748),(1401,4612172457768705720352),(1402,209460992016416),(1403,756688860172288040),(1404,4612235510914549547037),(1405,118760544542855),(1406,118761216065669),(1407,8412688191693260423366),(1408,31132127499066211769253910),(1409,1860020734655774742),(1410,972894630655205523),(1411,846840451219166216171825692679),(1412,29319919527918515347783700),(1413,77380587323042429324140598),(1414,1720444885033402462),(1415,7859141737249185743005),(1416,139104060448988),(1417,140754468774108),(1418,1026929028479910053),(1419,1544804499364626494),(1420,1540298698834763798),(1421,38388006895683748747452445),(1422,7969822190145161461895),(1423,972878684850626695),(1425,8412544059460069523588),(1426,125908847100117),(1427,125909182677205),(1428,140753327890608),(1430,29319919527921814218211350),(1431,4612122917624860639254),(1432,114859759342597480693211168),(1433,14020966716625668907040),(1434,1153045214564909216),(1435,12617964804669589348377),(1436,1387141674270367764),(1437,120960776315013),(1438,38388006841621861051375641),(1439,1153060607123431581),(1440,10330415389651731947542),(1441,1261061223655587860),(1442,1013431976714764448),(1443,11843246591219194896409),(1444,12655038445049581330454),(1445,15101001881),(1447,990910679572783237),(1449,1711437685778513949),(1450,125908578640020),(1451,1387155418031472669),(1452,1139534415280120004),(1453,7969822195092963901588),(1454,7969952801132431843476),(1455,8302007711854148878472),(1456,26297272838392927807053849),(1457,36875853429412795251048468),(1458,12617996332616565071891),(1459,139103322153108),(1460,118761551667348),(1461,2287666511357552099350),(1462,37781219506949421613187094),(1463,1441185968370745361),(1466,1720444884832075831),(1467,10921089541962830520358),(1468,1441220604396478496),(1469,16980418724),(1472,1396185707164614678),(1473,1396185707164639254),(1474,38387195238940657773371433),(1475,9445872506202756686005),(1476,1153060608197460149),(1477,9445746396616225063119),(1478,1616862088905768998),(1479,1139529467276009625),(1480,8412688191693192757380),(1481,1441185969645789209),(1482,1013428677709635732),(1483,1031445275444158612),(1484,8744783630414852522182),(1485,84628017489329076144701465),(1486,1261023840260243476),(1487,1400686560898859058),(1488,1396163716931960851),(1489,1008890439305035872),(1490,141301472264276),(1491,4686035998005652791334),(1492,9335083926778918805640),(1494,131406136737988),(1495,215421516141055859897210675204),(1496,3689691126247949647876),(1497,1062975418825867432),(1498,16980418780),(1499,828758550046343304),(1500,38388006954232195318456352),(1501,252559716987521837668862312452),(1502,15385147560759206117436),(1503,981897982155882520),(1504,1135030815786934396),(1505,15237433991081979469849),(1506,2251607453362558651177463149805572),(1507,7859141730651176378516),(1508,15385147558008279416877),(1510,115465033918153988346667030),(1511,1540340480276619286),(1512,117111143178393),(1513,828759099802157209),(1514,118760410325128),(1515,262463237744553761983627837444),(1516,17181376665),(1517,2150158271677774314969489413120046),(1519,1026913079789002789),(1520,19948751844240868136501252),(1521,51177306242105847302383458256748167174),(1522,29319808824936074953621524),(1523,28412966877248818111520788),(1524,1008926177124515936),(1525,140754468847821),(1526,63639366426696328461942222926344003650),(1527,9335047910074916995096),(1528,14905446627756126642217),(1529,122113314174699270299787296),(1530,1022632168259496368033604354070),(1531,1072180899670766655730818007062),(1532,11363649242107862130708),(1533,954848886466486293),(1535,163423802254450953630540414980),(1536,119687567288493311217205314),(1538,11437373172956055117849),(1539,262474119257666047147430658054),(1540,7969822190145161552008),(1541,11437445230550093045801),(1542,30225949706249592599814150),(1543,15839567909),(1544,11363649242107258052628),(1545,12617996332616565317651),(1546,462799306899207946952516221462738133770261),(1547,115457101710114251841454119),(1548,13826056343),(1549,10773132750418941878293),(1550,169878707732528),(1552,1387164214124453908),(1553,9297848144166145523836),(1554,1900524953319499691610939065681275752275786290126536212498),(1555,1153060608197394608),(1557,2150175606465360032561454028734468),(1558,227056332455986),(1559,1720444882952626235),(1560,12986944728737727963168),(1561,1992356458997481521156),(1562,981897982156111924),(1563,139103321694361),(1566,119860593524790),(1567,1135026966690889852),(1568,119860593524838),(1569,981897982156013608),(1570,13134568226422474448932),(1571,810731501515096085),(1573,114859316620739711664037924),(1574,435612606965043339685143058709363996901382),(1575,1819512527668027438),(1576,756690507694317608),(1577,8264952076524132671509),(1578,702640708921819161),(1579,101167217795220),(1580,13134550211474074664996),(1581,810733705034899477),(1582,9445746397716005126301),(1583,8412526029114077519893),(1584,88520953921552),(1585,756693258352263196),(1586,828755251309977736),(1588,8301845569623112196117),(1589,10330320810210796642311),(1590,102266461036706),(1591,6862949995027451101320),(1592,9335128965523971645602),(1593,1153060606586560674),(1595,5132014194461644407302931437813784),(1596,1387164214124494893),(1597,126034354081518715711144013),(1598,455608181404255965173260918805),(1599,11363685274753373192237),(1601,8302039249149590962200),(1602,6789217066326053593236),(1603,702645113209921557),(1604,8264843990133075779605),(1605,828755250907390102),(1607,828758550046113927),(1609,27808430166940115682902036),(1610,6308091860250353609142682482032660),(1611,139103590326441),(1612,76473007528172902856016025),(1614,1950111966643273748),(1616,6235688627930359955582),(1619,68916741666346237021962372),(1620,68916593966282964389363865),(1623,1873531533537984534),(1624,4685909891720541560857),(1625,3210116312180875042841),(1627,257522661221316971963724513287),(1628,23112537213837557949527379509325622341044573241364),(1629,1720444885033271343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753081,get4 s2753081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2162234c44d1611 0xdbc19786970b7e 0xa2406d8be7109a 0x26d45cd432f822e) (w 0x181e144818116ae 0x239430f82f110b1 0x178c568831d0642 0x18de24d886313a6)) (q (w 0x274a33ec18b1686 0x5a368c45f0306 0x16ec01246d78b36 0x322a2ddc117004b) (w 0x10f404189370b32 0x16663a5818f0596 0x1b963ea86090e69 0x1bf6629831b0e55))) (q (q (w 0x1bf23f9c43b099d 0x125424e8893140a 0x36c36b8017052a 0x1d7a37ec04701c2) (w 0x1b421d86ad13ee 0x1e1463e814300ee 0x217e07080c50596 0x1cac24381930cb9)) (q (w 0xdbc086885f18a6 0xa5437282890646 0x38406d86d7002e 0x281232ec6fd008e) (w 0x2fbc589485f8dae 0x94c11888818bea 0x1cac39a8a9f0236 0x1b5c00b885f0e5e)))) (q (q (q (w 0x11c06d81f501c2 0xd1a129c65d0dfa 0x17b439543478b66 0x1b342638193089a) (w 0x17b61f983fb092a 0x83c5bd879306cd 0x22fc57e8377041a 0x1cb40a7465d87e6)) (q (w 0xda44c3868f0ae6 0xdbc08d81190cba 0xc8c3a180870bda 0x224c372858b0512) (w 0x11c1fd84090e7e 0x7d412986d70ade 0x2dea0a7c85f002e 0x1a2c3eb85bf0a8a))) (q (q (w 0x1c54179840f06f2 0x131c0cc8755089a 0xfec24a86cd0636 0x280a1bcc43707e6) (w 0xd341c08bad041e 0x108c34788a90822 0x10dc32e836906f2 0x10243ea844307e6)) (q (w 0xcba1bcc1f507f6 0x11c0a783790b76 0x7d412986d70ade 0x281439a414f802e) (w 0x16ee58987d68a8b 0x7d42b787d9037a 0x15140c58b09089a 0x53c24e80170dae))))) (q (q (q (q (w 0x1d0a0dec3fb04a6 0x127419786e5940a 0x2b4415d83888dfb 0x16cc318834f0cca) (w 0xfec0e181eb0b4e 0x46408d8323093a 0x305c4c342bb953e 0x18ec34787010d22)) (q (w 0xfec04382bb0002 0x12740fa825303e2 0x53c54f811b0646 0x6f437e81bd008e) (w 0x53e36b8047029e 0x16220decbed0ad1 0x53c3f046658626 0x1cb6070876a8dfb))) (q (q (w 0x1e4e0a786d70ffd 0xcbc24a84370635 0x19f23ffc6070ed6 0xcbc06d81f507f6) (w 0x1ffc414467d822e 0x1bf43c987ff8cfa 0x1b5c00b8047029e 0x53e0d58b7a802f)) (q (w 0x21b236bc90507f9 0x265c21246fd836a 0x176e08d85da8f27 0x1a0432186dd0df9) (w 0x23b420746dd8d16 0x6d41a386dc8dfb 0x1a2c2df829d053e 0x184c36b43478512)))) (q (q (q (w 0x6dc27286bb0d62 0x97a36bc28909a6 0x155447a425f90ba 0x23940db88d08dbb) (w 0x301442fc63b192a 0x310a436c0db022e 0x12a461e488d88e6 0x16fc35b86d491a3)) (q (w 0xafa36ac68b0d0e 0x217e08b828910be 0x217a0b8c15302e1 0x137c208485f81b6) (w 0x23c621b87d491db 0x1efa47cc43d0e61 0x1dd42024951921a 0x7743c9477581c6))) (q (q (w 0x1b743ba41dd8236 0x6f236ec0e306a2 0x68c1348383070e 0x73427841bd81c6) (w 0x20c48041cd86c2 0xa740ad80bc84d3 0xfec070840f0ae6 0xff205ec8a90512)) (q (w 0x214c30886c3105e 0x6dc269863b0c7e 0x77c42f415b8512 0x217e1f98c26870f) (w 0x16fc3f284df0541 0x25723f2c6970d1e 0x30bc30e49018ad2 0x1a4414d8c7903b2)))))) (q (q (q (q (q (w 0x25c432185bf0e0a 0x1bf40de895d0d2e 0xc8c0db87750b5e 0xfec144849d03ba) (w 0x148a0deca9f0232 0x257454d81f51862 0x216c43f88ff0d4e 0xa84438862d0c6a)) (q (w 0x12741fd81b701b6 0x21fc48045238316 0xa7c2d9862d10b6 0x46414483fb0386) (w 0x70e24e83230e2e 0x146c22686dd0dad 0x6dc28385870b12 0xfec419883b0fc2))) (q (q (w 0x10dc41446dd8b36 0x1b7636e87ca8eeb 0x240606d818b1611 0x2c1c4268c33081d) (w 0x1ae4309885b11fe 0x127448086bb0d62 0x56c605496d87f6 0x25ee191850712e7)) (q (w 0x1f624c0c7350e86 0x1bf436a82890a0e 0x1f6236ac1b7081e 0x6f60fa8835037a) (w 0x134c36b896d09c9 0x1b5407181bd0a0e 0x2e6237ec3fb036e 0x2e14546836907be)))) (q (q (q (w 0x1d843eb843d08f6 0x240437e882b0e82 0x162428d8529089a 0x166c1fd84090b0e) (w 0x25ca37ec8f3093a 0x1db43b149738646 0xb643ea476d9042 0x141c36b89978eaa)) (q (w 0x38407189810eda 0x146c22686d501b6 0x1b562cd85870b12 0x2d5c3b6c8a71815) (w 0x1f5c34d82890646 0x1bf42c486d51056 0x1a6e36e859b07f6 0x11ec36ac3df1869))) (q (q (w 0x1d4c2c385891732 0x10f4297859517d6 0x157c08d811906d2 0x127454f8b850e66) (w 0x1f142cd840901de 0xc8c26985070f6e 0x157e3e087b503be 0xd34366813b15c1)) (q (w 0x113406081010796 0x161c2c4851b1732 0x254421b83f3059a 0x141c269855f0f7e) (w 0x1b7434d87c10f86 0x4ee2cd83fb0812 0x1adc2afc5071889 0xa8433086330a36))))) (q (q (q (q (w 0x13544ae4661836e 0x25b442d845b089e 0x34407183fb0d62 0x1a6e29c8542889f) (w 0x184410046dd87be 0xa6c548863304e2 0x77c0ad80e30bb6 0x21043f086610512)) (q (w 0x6dc0fa859b07f6 0x20ec41982e50a0e 0x31449087208dfb 0x262c08681c3031a) (w 0xc8c54f845b03ba 0x20d43ec81bd0512 0x6dc24e81f507f6 0x30f20dec5231302))) (q (q (w 0x1614247847b0dba 0x113c189855f0a36 0x7d43bb87db0eaa 0x198428381b711e6) (w 0x141c4b983fb05ca 0x148c4c0843d037a 0x24820dec2e50b36 0x6342b9871f018a)) (q (w 0x43408c843d0c76 0x1d042ed8c0b125e 0xa2419181df153e 0x20ac41687d7070e) (w 0x7d417283fb037a 0x1d8c2268978837b 0x65c16c88ff10fa 0x21b414d89810c6a)))) (q (q (q (w 0x1f6441082890646 0x6dc0fa83fb106a 0x26044b98996889f 0x141c33080db01c2) (w 0x2f2227c3fb089e 0x18ec320876111ca 0x1d042ed8c0b05b2 0x207c1c382890646)) (q (w 0x113c415882d0fae 0xfec0fa86fd037a 0x2f609d82e50b36 0x1a8434986c303ed) (w 0x18c4001894d0cde 0xd4447a41bd87f6 0x44422d81bd0372 0x21c45f28b09022a))) (q (q (w 0x6f6269850707f6 0xcdc16cc8bd10d5 0x5a21c3c323125e 0xfdc490827d013a) (w 0xe1c0c6871300fe 0x10f42ca87530626 0x1ccc086811b0232 0xb940778a9f093a)) (q (w 0x1ed43db87c50ee6 0x21f444b80c082d3 0x254421b82cd032e 0x77c3e581690f7e) (w 0x1f043e185070f6a 0x2f62cd813b017a 0x166c2928bb31481 0x5a60c0875e8277))))))) (q (q (q (q (q (q (w 0x211a05ec13b0179 0x15b4189c29d138e 0x1c42227c0db07f6 0xda449088ad031a) (w 0xf7c15d8b99018a 0x113423d8c43076e 0x10242c388e70b12 0x19f439887a90f3e)) (q (w 0xfec47587510f5a 0xaea291ca9f021a 0xc4e14483fb0626 0x1e403789f70c95) (w 0xb9418980c50282 0x27d454f810d0a46 0x23e43a88c630f66 0x19f447587ab0e62))) (q (q (w 0x1eb43cd83fb0f3a 0xc4e3d4859b0f3e 0x21f444b86c51119 0x243421b82cd032e) (w 0x4ec18945238b36 0x2f605e85230f4e 0x1b1438684a91885 0xc4e24381930636)) (q (w 0x2c1a1eec3dd1715 0x18ea291c60d0d1e 0x62c5f3456d8ae6 0x103c4178c2a8b2b) (w 0x214c50f8847045a 0x217442d89051152 0xfec19a864d0c9e 0x16c097466189a6)))) (q (q (q (w 0x132c36288788d27 0x2dda060c8970182 0x21fc54d46dd8c26 0x1fcc24188788dfb) (w 0x65c21d859d09a2 0xb6616c898c8e3f 0x2f4a390c50712cd 0xb2c645486b8596)) (q (w 0x1b362d086cc90db 0x1e4242fc59f10bd 0x7d40724345868a 0x89e0fa822681cb) (w 0x30323c8c1f517fd 0xb1464c488d8686 0x229e62b8c84858b 0x2562473c46b1515))) (q (q (w 0xd0c60343418682 0x13561a184d491e7 0x2f924acc11b196d 0x141c36b49678802) (w 0xc9e19389ca8daf 0xff205ac0810169 0xd0c2b443fd836e 0x4ce09981348687)) (q (w 0x2bc209ac59f0cb9 0x2b5456f4345868a 0x197618889748ad3 0x22324b6c59d158d) (w 0xb1c48640418082 0x1a60c88068911b 0x56a028c0e900a1 0x2a6c1a1415b8a0e))))) (q (q (q (q (w 0x25361fd894c8687 0x15a24b9c1171925 0x2174482836d06a2 0x17844e489c118f6) (w 0x2d0c0c584970bc6 0x45c28383fb0b2a 0x5fc24a8be68ad3 0x1dec1f384d1098e)) (q (w 0x23c6594595890e 0x1dd42ce85950ed6 0x23e42085691052 0xb242b4c9b30ac1) (w 0x23c2cac74b087a 0x2c4a047c56f1066 0x1dd60c589d3089a 0xfcc2a18c710b0d))) (q (q (w 0x14943ba882910be 0x45c3cc856f1366 0x2c2047c08f07f6 0x23c2ca40b18622) (w 0x20ec3d987e10ade 0x237c395408f83ea 0x2c222cac44d08be 0x23c05e477587f6)) (q (w 0x166c23488d4811f 0x6f43eb83fb0622 0x1f6c24e81f50316 0x117c58441bd852a) (w 0xfec0c581bd0eaa 0x5220dec49d0fb2 0x2c43aa44698336 0x6f439a892b1156)))) (q (q (q (w 0xebc61e40b1852a 0x121c0c9877b07ba 0x206400141bd8622 0x1a041a8834f10b6) (w 0x4041b48111022a 0x146c5cc89d3081e 0x10242c48587089a 0x131a001c4d307f6)) (q (w 0x30f2080c3dd11a2 0x40423985830d36 0xfcc6398003061e 0x6043bb81f5052a) (w 0x1f5c2ce81bd0eaa 0x2e1a001c7d70a0e 0xebe52d81bd8a4a 0x2432001c59d0006))) (q (q (w 0x1f5447880031256 0xe14a87d90162 0x128442e830d11e5 0x2f9c1df834f0bc2) (w 0x6045b08cb310de 0x1852058c1170646 0x20bc2c7884d0882 0x214c63d8971081e)) (q (w 0x21c31d86411152 0x77c26985070582 0xfec4108823103e 0x21e08b8a9f0646) (w 0x20d441580b10ec5 0xc6c24a87168163 0x5fc52a430d8646 0xc3608b830c8b1f)))))) (q (q (q (q (q (w 0x60424a87970e15 0x21bc426817f0312 0xb0432085e912e2 0x167418680b103be) (w 0xc8c2b78087086e 0x32541604087822e 0xc8c410882303be 0x2c626b8117153e)) (q (w 0x2c4186c59d075d 0x21e00181f5010e 0x166c058c2c917b1 0xa3c169894a875f) (w 0x6e40d985af0c3a 0x9ac28d86611432 0x14bc2998a030a86 0x2a7c08d8119150a))) (q (q (w 0x77c2cd8323093a 0xf7c39f850709a6 0x1d0c3a28741177e 0x166c571877b075e) (w 0x11cc26342d39216 0x14cc5eb46158952 0xccc525882f047a 0x195c482825f0d6e)) (q (w 0x1a2c340868704ea 0x5fc0cc840f0e12 0x2efc1ee8897089a 0x77c3a281190c2a) (w 0xfec283895909a6 0x16ac1bb423d8646 0xb0c31d83691152 0xfcc639823d0582)))) (q (q (q (w 0x1cac45588930e7e 0xfec3a0850705a6 0x77c397832303ea 0x21c2cd80b10e86) (w 0xe05e808f0006 0x14942cd83110b0d 0x22ac4498b88847b 0x2c4001823d0e56)) (q (w 0x2f404780870b36 0x21e0cb88968007 0x31cc0de836915fd 0xc4c3a8818116c2) (w 0x1e9c21b890d07e6 0x166c3ce8117153e 0x1cc211ec76f0812 0x2f4001823d075e))) (q (q (w 0xd0c4c34003811e 0x46442d887f0b66 0xcd438b864d0236 0x30b433e408f8646) (w 0x1ffc3e5423d8512 0x19f4414425f9082 0x8f2169c8410f96 0x2d0c2f087cb07f6)) (q (w 0xb2c3a58829022e 0x97a11ec7e10006 0xb2c11e874b0b3a 0x1daa11ec7e10006) (w 0xb4c41488eb0b32 0x1f8411e87cb04a2 0x152211ec00307f6 0x10aa169c3df0a72))))) (q (q (q (q (w 0x113c4a6855106a2 0x240422d89670fca 0x62c438811507f6 0x162417285bb093a) (w 0x2404226859b0fb2 0x5c0fa83fb093a 0x16741bc43138fb6 0x1ed43ed83130faa)) (q (w 0x12b42ce84428627 0xc4c2cd85448667 0x19aa189c23d0006 0x9432185150a26) (w 0xfec144832f180a 0x45c54f81f50646 0x178427c8b02804b 0x3040bf886f1392))) (q (q (w 0x167421b80470f86 0x2a7c01287bf0f8a 0x96191856f022e 0x7ac26f83830385) (w 0x46c24e81f50576 0x166c44041c3953e 0x1d0a0f5c7410e5e 0x1a3c4b2895d09f2)) (q (w 0x5c0e180010c76 0xc8c0f883fb0e8a 0x654f811b03ea 0x40e1c59b1409) (w 0x15cc476829e8003 0x1a5c34785bf1152 0x261c1b481348577 0x10241b781190576)))) (q (q (q (w 0x176c3a2801703ea 0x1b942f683fb0512 0xc8c165873f0b3a 0x224c2c580010512) (w 0x8f418980250002 0x70c39940018006 0x8f418980250002 0x2c2c58440018006)) (q (w 0x62c24e83fb0b36 0xb1c19987e10faa 0x941d78734804b 0x237a012c0030002) (w 0x1b444e9876b089a 0x944414856f1366 0xfec08b818b058e 0xb1c1288829004a))) (q (q (w 0x1d2a11ec0030002 0x8f6000823d075e 0xd9c3568ab517d1 0xc4432e88490ef6) (w 0x274c1df80648577 0x6046598b6117ce 0x15bc1bd82bb0ebe 0x7d40f883fb0812)) (q (w 0x1e1c63988230646 0x45c54f82c704a2 0x32e2032cc970b36 0xaee1638409075e) (w 0xb14040807104fd 0xb1c15d8ba9029e 0x224c2c5427f895a 0x9411e806504fe)))))))) (q (q (q (q (q (q (q (w 0x60018001058e 0x1e32001c2cb0e69 0x1b1464140258596 0x121c0c9831b0e1a) (w 0x241430883fc80cb 0x14e42c18542847b 0xfcc30a8bbf07ba 0xaee26a850284ff)) (q (w 0x1782189cacb0a05 0xb6419b432f9236 0x61c0c5872a85b3 0xd0e5d78a9e8667) (w 0x3640fa8a6d187a 0xd0c3b5436f81aa 0x35406c81f50eaa 0x135425084248687))) (q (q (w 0x18ec3208c7b12e2 0x77c28382c30582 0xfec40f88210587 0xde652083231046) (w 0x12740ef8187070d 0x1cc43a587430e56 0xc445108c890686 0xa54062889905ca)) (q (w 0x22942aa89ce86f7 0xdec05e442b822e 0xdc1c0437b8002 0xac429581d1005a) (w 0xdbc1ef8a410b0e 0x3142cd8ae30ef6 0xdbe14a83430622 0xd440dc801b136d)))) (q (q (q (w 0x1d0428384d901ca 0x166c2b08743037a 0x46c05c8745052a 0x1cc43a58735153e) (w 0xde20dec1f506de 0xdbe18887d50b36 0xc5e0308189062d 0x364065811706dd)) (q (w 0x32243d388290faa 0xdec05e81bd0e7e 0xebc05e41bd8002 0x3543a741bd837a) (w 0x19dc158436f8e5e 0x28841bcc4870622 0x406281bd017a 0x10ec3718b5e86f7))) (q (q (w 0x3543a843af8592 0xb0c3b144438e62 0x32c08b87650ec2 0xb0e1fd80d901aa) (w 0x161c0d7851b1431 0x9fc187444f8562 0x6643848275089e 0xfcc30a8bbf112e)) (q (w 0x77c449859d18e6 0x1d043a1850709a6 0x321c19184430586 0xde41d7836f06f6) (w 0x6f42568001018a 0x18f4160427f817a 0x2f418681bc8587 0x179430140bd84fe))))) (q (q (q (q (w 0x1934328885d10b6 0x1d2c06d87ca837b 0xd3c4e1427f8002 0xfec19a808f0c9e) (w 0x1aca047c323093a 0xc36191853312fa 0x534327856b05b9 0x9cc4d083370c32)) (q (w 0x9e21b7c5f1031a 0xfdc0c88081016a 0x23c135836f0e12 0x1024285830d189e) (w 0x316c0ac81f1018a 0x1cbc191849d18be 0xa2405e874504a6 0x16bc31881a30d96))) (q (q (w 0x46c08b873301c6 0x46238a9f0172 0x36c077408f83ea 0x314c047827e816b) (w 0x2d412f408f8002 0x2d62cd8001188e 0x462d81eb0179 0x7ae1b688c081df)) (q (w 0x23c26b80b501dd 0x302047c00118a6 0x36c62d84370326 0x2d6047859d0002) (w 0x167462d843700c9 0x70c000808f016a 0xb1c2dc4065817a 0x23e05e80650002)))) (q (q (q (w 0x10fc27a8bed0b2d 0x1f3c5df818713c2 0x1d1463b85950dca 0x8c4169849d0646) (w 0x31b46448c870686 0xc24188830f0392 0x162c44c8c73055e 0xa541fd84090b36)) (q (w 0x406282c718ae 0x23c0fa80bd00ca 0x2e4460c83aa811f 0xb140a28ca9038e) (w 0xb1c62b843d0106 0x406280bd0812 0xb1c128808f00ca 0x229a000c0bd00ca))) (q (q (w 0xc3c2c4406581ee 0x2d609180b6811f 0xa7a05bc8730255 0xa3408880bd955a) (w 0x100c08880b68183 0xa840df86de816f 0x236c19b40ef9842 0x11dc2448c428463)) (q (w 0x94e07888e284a3 0x108212fc6a50255 0xb9c53f42798066 0x6a4395427f8b5e) (w 0x11dc2448014858b 0x121c3ad4015891a 0xbdc30e42d388fe 0xbf430e430985d2)))))) (q (q (q (q (q (w 0xa2c14e42ed85da 0xa8411a833c85fb 0xbcc162434385e2 0x123433242c585ca) (w 0xde62168b9686df 0xd221bdc47f1555 0xd8c1cb800f0026 0xa6419a436386ca)) (q (w 0xe5e08a869286cb 0x7fa1d7c1171799 0x18f448941ff8362 0xc8c5c18b49087f) (w 0xc7c53f4443893a 0x39a227c33d066e 0x39e0fa85a30bb2 0x109222dc4031825))) (q (q (w 0x13660738c330806 0x2b226fc46311ad 0x46c535409b8136 0x167c23f887c815b) (w 0x1b6c0d282a08a8b 0x155630f86d8834b 0xbb406680dd0b5d 0x165660e87c685db)) (q (w 0x10122ccc2890f8d 0xcbc095440581ba 0xcbe08b828903be 0x1b0c5fc80dd07f9) (w 0x18ec31f88e50c22 0x26d459c45a38512 0x34c37845ab8256 0x216c29a45b98306)))) (q (q (q (w 0x4ac2f185e111ca 0x34c0c1832e8a6b 0x16fc5548bf8865f 0x1b5c2af86bb0c26) (w 0x77c1448507036e 0x176606985348b77 0xa242dd8a390f8d 0x17c621a87248bdb)) (q (w 0x16e614482f30b71 0x273c15f85530625 0x10d416485608627 0x10ac2ab83128aa7) (w 0x10ae08b85aa8627 0x16ae23b848917d1 0xc4e0ef81170625 0x14d2301ca111809))) (q (q (w 0x1db42f64535892a 0x88c13e80288c2b 0x18f6136833a8053 0x3e424684330839) (w 0x18f6192863c8cc3 0x21ba13ec27d0465 0x116c073466b8306 0x10cc03f838088b7)) (q (w 0x234537864a8cef 0x17c4f7408d8322 0x216c3b884b88cfb 0x274014469390fe) (w 0x12dc30084b48053 0xbdc138833c813b 0x109402288f28c03 0xf8462146a58846))))) (q (q (q (q (w 0x8407343e187d6 0x1b164638bc687d7 0x2732368c43316b5 0xfc31846d78232) (w 0x1b7e08b8b408db3 0x1b8e06b80c90b65 0x10a2372c23517c5 0x1c3642d89a509f2)) (q (w 0xdda38bc1ab1275 0x1e82392c381009a 0xd5430c85af0dae 0x3b4650476d863a) (w 0xf7c1f480088edf 0x100e2018b648ee3 0x1dee117822b011d 0xbb65fc82ed0f8d))) (q (q (w 0x1e3617981871315 0x188a3cbc1170885 0x2c62311c2770ba6 0x127408b85171692) (w 0x61c0c6870a8a2f 0xcf445887c68e17 0x1e723d0c18705e6 0x27b23e7c7b30646)) (q (w 0x6dc54086b70dee 0x1bba3f2c5150a1e 0x250c20746fd8dfa 0x1194180898e8fff) (w 0x20fe0ec883e9033 0x19bc32f845901cd 0x209a073c1f50c62 0xd74276465f8b42)))) (q (q (q (w 0x28342588a4c90e3 0x18b42df887f0df6 0x203437088308963 0x79437446e1904e) (w 0x43de46e98652 0x59243ec7bb10e7 0x1aac25d83a105f6 0x4ac2f185eb0bee)) (q (w 0x1052440c18308c6 0x17ac06c8131003e 0x105635188a90d56 0x6e097801b0255) (w 0x21742f28a630b66 0x12e244cc64d0ca2 0x1784350812f0146 0x4ba452c1171786))) (q (q (w 0x298c160801b0db2 0x248c35586430bd6 0x187c452849b0712 0xbe4175826f0c32) (w 0x45c59783370676 0x248c01f87888db3 0xb0424d801b025e 0x2f0c2f286a714c6)) (q (w 0x1934328865510ba 0xfe08b8b2f0db2 0x4ac098803d10ad 0x1fc38946d99566) (w 0x1e409086c8914b 0x5240a1804900fe 0x116e22d84d88d93 0x185a26cc4510711))))))) (q (q (q (q (q (q (w 0x43e848b184de 0x62450448c18fa6 0x180e144860291a3 0xbd43e384b11315) (w 0x12c61918289036e 0x225246ac17f0d99 0x89611781ab044a 0x6dc117c3230f5d)) (q (w 0x1c00886988f5f 0x12c43ca4895801a 0x9a42cd87870c96 0x1c0088bd9121a) (w 0x1b0c1ff4269801a 0x8bc31f827105ce 0x192c0db8c0b0416 0x1c00882690596))) (q (q (w 0x18a2117c323001a 0xb2415782250002 0x8963c181ab001a 0x1abc3cc822f1129) (w 0x44003800d044a 0x79c626422f8f1e 0x16fc3488a1f1816 0x15dc37d86570c86)) (q (w 0x225419185630512 0x1e5417a869f0f32 0x1e2c277851b0a4a 0x1e0c3bc81ab045e) (w 0x1c00682250d5e 0x12920d5c72f0022 0x47a112c531113a 0x47e14480d101c6)))) (q (q (q (w 0x1a52117c0d11469 0x8f4319426988fa 0x2cda11ec2890c5a 0x64c3a744a5938e) (w 0x12c60bf833d05f6 0xd52314c4710995 0xa245b6469585f2 0x32c06c85ae8e5f)) (q (w 0x1de6240841a8e9f 0x1184228849b11ad 0x18e621a86388f0f 0x107a3c5c54f084d) (w 0x3ec33f478f81fa 0x1dc33f489d81d6 0x96406348df80da 0x120440740c789a6))) (q (q (w 0xfec252885884b3 0x1a745aa8246894b 0x1e642d08561059a 0xdc41e6856f086e) (w 0x11c423e83e714da 0x23ae4328c4a8f33 0x23b635586a30b7e 0x239443289f10f8d)) (q (w 0x246e0c68a089203 0x1e1a475c8e511d5 0x12ec25c8255063a 0x107a3c3c33d066e) (w 0xb245918943806e 0x253621a8b55086a 0x71c16485c90da1 0x1f2c40785fb129a))))) (q (q (q (q (w 0x211c06388d68bf7 0x159c51e88290316 0x147c28e854f0aca 0x241437b857d0af2) (w 0x1ac435b865710b6 0x1ff442084e70d76 0x14745ed40c789a6 0x126c2be8a770642)) (q (w 0x2ccc19b833d0f0e 0x195c38686a70dee 0x1aec35886b90d6e 0xb040f388988d73) (w 0x189c1c48355066e 0x45c42e870d0936 0xeec5ed46f78316 0x1e1c53b84b70642))) (q (q (w 0x1bbc3508337067a 0x147c28e86f70c9a 0x62c59786b909d2 0x21140638a3d1052) (w 0x45c2268581069a 0x1f8420e841f05ca 0x21042b0881d055a 0xb1c41d84d30ffa)) (q (w 0x2a1c37b40c79066 0x178c2f0888110ca 0x2e7417d8b2f13ba 0x45c414818b08ca) (w 0x26cc40e87e1147a 0x20ec3fe88410ac2 0x1aac0fb86ec8d73 0x17ac190831d10a6)))) (q (q (q (w 0xbec54e89dd0bc6 0x2cbc0c184d3173a 0x1f8408b87fd0306 0x327436346f7903a) (w 0x45c2d088290dee 0x6bc4d9881d0fc2 0x1dac56386b91076 0x6bc06380c5020a)) (q (w 0x10c40e48833058e 0x17ec3a587cb101e 0x9241548b5c818f 0x15c1bf42a98862) (w 0x91412683c88d73 0x157420f8abf0446 0x203c3e58431054e 0x15a42a889d68793))) (q (q (w 0x217441d81df057e 0x1dac2f185e110ca 0xab406281050256 0x1ecc40787cb022e) (w 0x10c43a5881d0fc2 0x17ec06382a90792 0x1d2c0c5880f0f96 0xf9c35c42a98bf6)) (q (w 0x11c43cc8833136e 0x10745aa8845069a 0x1ecc41d8b67083e 0x24340d782a70fc2) (w 0x31c15488290862 0x31e40787cb0bf6 0x10841bc803703a5 0xcc59381d28553)))))) (q (q (q (q (q (w 0x74a154c42f0552 0xddc57e837986ba 0x11c41f3842f0f32 0xa54154847f108a) (w 0x20ec19787e08553 0x1d2c3d9876b103a 0x226a154c2a91052 0x20ec3f0811703be)) (q (w 0xbd4475863b103a 0x6bc154848d108a 0xaa6226874b0f66 0xcbe20d8b3b06f1) (w 0xcba13cc03704f1 0xaa621882950552 0xcbe21a80fd1285 0x74c0e7824d10e1))) (q (q (w 0x262a0e9c295065e 0x1dc41c0432f85ea 0x74e0e982a886f3 0x17240a3876f0285) (w 0x3f401681488553 0xb2c21a81970552 0x107c01b85c8805b 0x9cc1aa42a9828a)) (q (w 0x250416d81628793 0xd544d985f308ca 0x18d42ef828904e6 0x23943278337067a) (w 0x2e8216dc2f30542 0xcf416d826b152a 0x193c58f87290e16 0xa8431688e510ba)))) (q (q (q (w 0x19d407c876b05e6 0xaa406280ed01fa 0x6bc42087e1103a 0x20a404182cb086a) (w 0x74c1658ac7005a 0x2f606280bc805b 0x216c37d878b0ae9 0x5c2154c62d0b7e)) (q (w 0x1a6034867501e2 0x1a40ea8b271051 0x1ca4217848104f2 0x6040c488290ed6) (w 0x1a614a817f0316 0x169c3b685c509d5 0x6c06488b71776 0x45c15f812b025e))) (q (q (w 0x18b442d885d0512 0xcf412a86350bd2 0x255c472864f066e 0x20743a587fd1082) (w 0x1d2c03481f1035e 0x31c0e987e1005a 0x2f420e4171901e 0x45c2468289035e)) (q (w 0x1dac21887e1103a 0x5c417a82f3108a 0xb43a581d300d2 0xa82016c80f018e) (w 0x23ca034c0d30602 0x31ac13b40bd877e 0x17542d78625022a 0xcf419b82550c3a))))) (q (q (q (q (w 0x1460c78050818f 0x5c60b982e102ed 0x1daa0e9c35f0f1d 0x11e420e427981f2) (w 0x1dac5c7884485b7 0x1072170c2f505e6 0x8d415043bf81e6 0x34c4c643e7846e)) (q (w 0x164a210c2890302 0x21fc0738a0d0786 0x193401080cd0086 0xcbc4c68b6b08da) (w 0xa2449789eb066e 0xbec19184210ac6 0xe2c1c9849289d7 0x15a624e89068abb))) (q (q (w 0x11241e383ad1869 0x1194463841c8bf7 0x1ed235cc409089a 0x21e237bc5631172) (w 0xfb626584d107da 0x1c2e37f89531419 0x12144a881251256 0x1f2424a88790f96)) (q (w 0x11341f9871f0fe6 0x65c21d84ad07da 0x28a43fa43ed8b42 0x193451f837e8e3f) (w 0x9ac3ee833b00ae 0x11dc61a83df1406 0x61c1c382e50b12 0x2e3c54287530a5e)))) (q (q (q (w 0x166c3e5849d14ca 0xfb43df843509a6 0x77c28387c910fa 0x1f220d0c1a1116a) (w 0x6843e0476f90e6 0x1f243e1813b0f7a 0x68616681251256 0x6843b8c59b158d)) (q (w 0x6863b787bb0f92 0x11fc53288791555 0x223c3dd87c90b3a 0x145c39947878ede) (w 0x1f0c3da87cb0be2 0x1eec0d087c90f7a 0x6863c387bf0ede 0x258a3b7c0050211))) (q (q (w 0x1dd23c3c6430d82 0x255425a477588ba 0x2fdc377478b88ba 0x1e1c381478f8df6) (w 0x12ea3c3c5930e0e 0x1143c8425f84be 0x1034211884d0046 0x1a84454885b081e)) (q (w 0xfec24e84b50d46 0x17ec26086cc896b 0x62c01f44c18f7e 0x12743b387b4807f) (w 0x6843e584c10f7a 0x1bde24e86f68bf7 0x1ef4350887f0342 0x12d43de47918976))))))))) (q (q (q (q (q (q (q (q (w 0x61c3a984790f76 0xf543e585fb0f22 0xeb436a84c1089a 0x68437b87ca875b) (w 0x130642388d6896b 0x31449081330d91 0x251c206840f069a 0x28438087031152)) (q (w 0xd02050c43d07f6 0x1b143dd41338046 0x133c1d684ca8bf7 0xbe07e802e8997) (w 0x1dba12ec25d0c39 0xc8c2ee400b8016 0x1b562b188188d8b 0x1bde42988651355))) (q (q (w 0x1dbe3d882cb0e91 0x1d72349c49d0d25 0x2be23c8c73d01a6 0x278c4484799830e) (w 0x1fce4a384fd0fbb 0x2e416882b70525 0x19142bc82990042 0x213422e836d081e)) (q (w 0x7d444884ff07f6 0x2194454849d0ac6 0x1fcc36089470e02 0x13e43ee42998e06) (w 0xadc14b82928fbb 0x15e41a880b905a2 0xdb4273840f0c8a 0xa641fd884d08ba)))) (q (q (q (w 0x1fcc3ee889109fe 0x22a424e856303ea 0x251c380886510a6 0xa6626987030d82) (w 0xa5c1a8815d01c9 0x191420685790172 0x213422e836d081e 0x224428183fb15ca)) (q (w 0x251c38088651152 0x1c1435387030d82 0x117456b40b989a6 0xa6405c889107f6) (w 0x2194454849d0ac6 0xb2c63240b98e02 0x7c1a940e580fa 0xdc434e8b5482bb))) (q (q (w 0xc8c42242978fc6 0x217440d81170582 0x77c13a82050c16 0x1d2439380610a0e) (w 0x1f7c3d885530332 0x130c41c84bf1176 0x18449a8c108533 0xade13a81b701a6)) (q (w 0x141c15b80870e91 0xc8c30140879072 0x1dbc422881b01a6 0xade17985610fbe) (w 0xadc04381990e4d 0x12fc26182990f92 0x11c461f84810ed2 0xe8c5d8408788fa))))) (q (q (q (q (w 0x2e7214cc411081e 0x1cf215bc5eb018a 0x1e921a9c73b0002 0x239a1d1c7a30002) (w 0x13b225fc5bd01c2 0x11f4621436386c6 0xe7c46b44c388e2 0xcf419b857d04aa)) (q (w 0x1b22273cb3314ee 0x8ec2bb44ff9122 0x293211dc2f9066a 0xbec19a85bd9262) (w 0x282c16043358646 0x16aa322c3fb022e 0x10b445945ab88fe 0x1de621787788d3b))) (q (q (w 0x12fa0a7c14f0be9 0x14442aa44bf8602 0xff614483fc8aab 0x30218bc275062d) (w 0x87445840c18192 0x13fe09284fe843b 0x47a10ec21d17b5 0x29d4273411f83ea)) (q (w 0x17d621c837e89cf 0xcfc475851b09e5 0xbd4432834d0816 0x5c412481768817) (w 0x29d409940318062 0x3172099c40d081e 0x213a0b8c4750952 0x2464099417785f2)))) (q (q (q (w 0xa4c61683888267 0x45408881171086 0x143c28a821f13da 0x91a10fc8430712) (w 0x1c844104293921e 0x11042bc44f3903e 0x440247dd8aca 0x168453047e39026)) (q (w 0x62c08b889e8fe7 0x2f241aa897e9033 0x2ebc2d782f50512 0x464454840d0046) (w 0x2c2444f86a30236 0x210e22e83fb15ca 0x2222427ca830401 0xb3c15e48718602))) (q (q (w 0xc8c3c342cf85a2 0x21ce078841c85a3 0x10920c2c18516dd 0x2f608b8b37017a) (w 0x2cda00bc4f9002d 0x13de27c84f7162e 0x29fc5f986950675 0x195c1cb886f0e9e)) (q (w 0x36409643978bd6 0x8ec41f405f80be 0xa441478551056a 0x7d419182bd0582) (w 0xa462548628825b 0x10fa15ac4131035 0xc8c3208971092a 0x1d243e482b5022e)))))) (q (q (q (q (q (w 0x10dc32f8560856b 0xad4422443f895a 0x83449d44f98d9a 0x2aac04388310dc2) (w 0x203442282b50d9a 0x1f7c40d82c70596 0x1ec4256865f087e 0x64c16584f8810f)) (q (w 0x1dbc04386070ed2 0x1f7c16387c91036 0x20e2043c7b1087e 0x2d5c316885d1816) (w 0x30fc26884850ed2 0xa2421d80871782 0x1f7c19182c90f92 0x12a436642b5908a))) (q (q (w 0x65c21d8897056a 0x30fc23e84d0856b 0xad440682911782 0x296c0cb843b112e) (w 0x91a15ac4ad0cbe 0x10fe26b87f50a5e 0xa5c5938471187d 0x18fc361843f1062)) (q (w 0xc8c0ef869d0582 0x197c1f988451072 0x1d242568795022e 0xad448682cd085e) (w 0xa5e40d808703e2 0x10fe1bb83b115fd 0x11f603081890bcd 0x15c24a88d5025d)))) (q (q (q (w 0x17a44b8837f109a 0xb04322864106d2 0x206c19181df022e 0x10dc1f988451072) (w 0x203415a8749010e 0x35c1fe4087852e 0x184431d88e517f2 0xafc14bc63f0d86)) (q (w 0x21e04387de856b 0x5560aa84750895 0x7ce321865703e5 0x37e06f839b0681) (w 0xd063d885071071 0x1b2c42e8c0b0a11 0xc34284444b8646 0x16bc365829b189e))) (q (q (w 0x112c31680d101c6 0xfec14481dd0346 0x7ec1b24475893a 0xc8c225864d08ea) (w 0xfec14481dd0346 0x209c3fc883d093a 0x302a0fdc7c9010e 0xc21b2c2890ada)) (q (w 0xd3453d84f101ea 0xd1c2078411089a 0x4643b4818f06ca 0xc8c22188ab0e92) (w 0xa240ee81fb1962 0xfec3fc883d0f92 0x209c422849d0f62 0xd0441887df010e))))) (q (q (q (q (w 0x1c9c63089248063 0x195c35386c5012e 0x165c21e87070e0a 0xb2441c8b8509ea) (w 0xc8c54f8749021a 0x21c413849d1962 0x1f7c42287b10062 0x80c00f82988063)) (q (w 0x217430888ff1742 0xa7c31686330c6a 0xa242ed81df11de 0x1274422409787f6) (w 0x21c41383fb0f26 0x1acc3b640f583be 0x15cc31d8c0b03bb 0x6c40da83fb0bb6))) (q (q (w 0x20f43fc80f50232 0x302a07ac289036e 0x16bc0d8883d06aa 0xf020d8c7f9036a) (w 0x22a44b8884715a2 0x68c0d8863b0c82 0x6dc41880f501a2 0x1ec43fc883d035e)) (q (w 0x209c3e482890bb6 0x9fa07ac3fb010e 0xa6c14f820101c6 0x18ec31f88e50c22) (w 0x77c01887f9107a 0x1f2414485db0f62 0xd520d1c0f507f6 0x8020d8c83d05e2)))) (q (q (q (w 0x255c319861117e2 0x20f407185af0362 0x7c1fe41b18ff2 0x24143088203012e) (w 0x23bc14f862d0c66 0xc40d18c0b0362 0xa242ed87b103be 0x68e07a83fb0f92)) (q (w 0x2e84068815b012d 0x1ec40ef80f50346 0x25e41c87c90062 0x21c4138cb11089) (w 0x56e03c8c2281eb 0x68e1b6811b1461 0x31407b88ab0ed1 0x2b220d8c087104e))) (q (q (w 0x15c0bf81b584ea 0x24840a281430e4e 0x10f442283230362 0x1ec441c81df0062) (w 0x25c07a87490592 0x21c413862b021a 0x43443640318fbe 0xc404388270886)) (q (w 0x2f643a489b30fbe 0xc40f8876f0e92 0x31445589fc812f 0x21c413810d028a) (w 0xc40f8876f0e92 0x3d44ff889e81eb 0x211424e8083087a 0x21c41383fb012e))))))) (q (q (q (q (q (q (w 0x131204bc7490062 0x1da207ac17f126e 0x10f443680f5030e 0x1d240f8876f02fe) (w 0x25c04388270062 0x21bc31b8be6812f 0x62c06d83fb022e 0x209c3fc883d0fbe)) (q (w 0x1d2204bc097010e 0xc44228cb10106 0x3d63ef8087104e 0x1f7c65881b10e91) (w 0x209c04b81a1108a 0x329c1d541b1810e 0x2edc0e481c7087a 0x1d5a0fdc2c7191e))) (q (q (w 0x117c0c3889f021a 0x6c40fd88a70ed2 0x3d43ef8cb10e92 0x6841638845093a) (w 0x21c4138031012e 0x209a018c40907f6 0x54c55b4097810e 0x56a061c0c302ae)) (q (w 0x3fc0a286d11212 0x3fc44284c481eb 0x3d621982c901ea 0x55e40680311035) (w 0x9d42f340f581ea 0xbe428f8af282b7 0x62c53841b184e2 0x9fe24e876683f7)))) (q (q (q (w 0xa66175828f16d5 0xaf20dec1170379 0xa7e42e885b13d2 0xe221a0ca370579) (w 0x27ac0de889908da 0x5fc3a986ff066e 0x128c25084cb0326 0x45c1918767092a)) (q (w 0x1f1421787b50f96 0xfb439981a10f6e 0x1c1c5ba41bd8b42 0xb04322864309ea) (w 0xc8c08b83fb09ee 0x1ed40d085630f86 0x6f43dd87c5008e 0x2ca2023c3ed0e66))) (q (q (w 0x11c3e541bd841e 0x150c2978836808f 0x264c326851b10fe 0xc7c1758563066e) (w 0x9f6141827c868f 0x11c25682cd12a1 0x64c51d404787da 0xd961e682468507)) (q (w 0xec41da81bd15c1 0x11e02387bc837b 0x27aa19ac46b0669 0x195c36243c188d6) (w 0xe4c24843ed8e0e 0x9fc3e544118716 0x1efc3de81a10f6a 0x2bd4549444b808e))))) (q (q (q (q (w 0x18f2236c2f904e2 0x1a9c3494475917a 0xd02248c64d0caa 0xdfc0a08369021a) (w 0x1b1438983f70336 0x190c4a38753118e 0x1c1c38189890cae 0x158c24e8a0f0646)) (q (w 0x11c3df87b50f96 0x102422587330f7a 0x3e450e41418342 0x1f2c35c849d0e16) (w 0x1efc0a0879b0f6a 0x1ccc3de81a1008e 0x28721a0c0570896 0x1e641b48753159a))) (q (q (w 0x1ccc2b1849d0d1a 0x1ef43dd81a10896 0x135c3e580470f7e 0x2d4465870a898b) (w 0x1ed42d687cb093a 0x112c39984c50f82 0x11c3df81a108ba 0x103205ac7bd0f76)) (q (w 0x46445489190082 0x1a345078a9f0e02 0x1f2c1fd845d0ac6 0x11c3df81a10f6a) (w 0x1061a087bb0f7a 0x89c2d783550bb9 0x8b44178ba10a3e 0x134c28381df09c6)))) (q (q (q (w 0x216c48286b70f86 0x1a0434386570c86 0x1edc3e2840d0d16 0x1efc0d0845d0896) (w 0x1ef43dd83fb008e 0xd0405a879b0082 0x1a343e5404180ae 0xd341be822786d2)) (q (w 0x11c3df81a10082 0x15c1a087bb0f7a 0x231c23440418f6a 0x11742e143418ea6) (w 0xd341ae87bb08d3 0x131602387bf0342 0x131438988a517a9 0x1c0432b88a90d8a))) (q (q (w 0x1efc3e58a0f0e0e 0x24ac3de81a1008e 0x13162258733116a 0x5041be82270f75) (w 0x1ef402387bf0342 0x5cc1278092844f 0x24e1d683e902ea 0xddc1b486bd0f85)) (q (w 0x1abc13a81530126 0x4e4452807f00f2 0x1040c7822700de 0x112c39988b51256) (w 0x283a049c4c50f82 0x22943e5813987da 0x1ef449580470f7e 0x6842258733116a)))))) (q (q (q (q (q (w 0x20bc412820482a7 0x134c283822d1742 0x1be453b87c303be 0x184c42d89050d6e) (w 0x1a0434388ff0c86 0x11741fd840d0d16 0xd340a981410f76 0x1f1426287c10126)) (q (w 0x68402387bf0f6e 0x1ccc45a80410f7a 0x1063a9844b1256 0xd040cd845d0141) (w 0x12d409c8713114a 0x11c3df81a10f6a 0x1f2c3a9844b0e66 0x25aa049c7bd0082))) (q (q (w 0xb8c2ba83cd18da 0x21942b1837f186a 0xeb423c816d02ce 0x107438087cb02f2) (w 0x12d42fd86d10d72 0x2d420480f9123e 0x1dcc049879b0106 0x1ef40d080470f7e)) (q (w 0x1043a9844b0e66 0x1a9c24e8ae88083 0x68425a87050f96 0x1043de80470f7e) (w 0x24e1918a008083 0x42a050c91d152d 0x1ccc3de888f008e 0x12ea020c041087a)))) (q (q (q (w 0x11e23282fb09ce 0x6e214801b09a9 0x11a05ac3210ba5 0x184c427410b830e) (w 0x2b0a0a0c1d90c86 0x2daa0a9c4730906 0x62c5a4849d10f6 0x27b41e18aba82cf)) (q (w 0x21fc37d884b0b26 0x255a0b6c62d0b7e 0x26f20b9c5bf03e6 0x2c720bacb9d0302) (w 0x2acc42b417980de 0x68622e840e8337 0xad20f9c1031109 0xa5c605422783be))) (q (q (w 0x2ac56c422d8512 0x2b4c0268ae0849f 0x1552026c3f31222 0x12743ba42978cd2) (w 0x2074000880e856b 0x9840228bd685c7 0x38c4b482ff05de 0x15a45dc889f01a2)) (q (w 0x127415a89e10ac6 0x25a2022c45d07f6 0x98624e889f0a9e 0x552113c289044d) (w 0x29a413141558952 0xca412d853303ca 0x98e010845a84b7 0xdda0fcc3a503f1))))) (q (q (q (q (w 0xed40f7432986e2 0x133c22484d08683 0x90612082a086e3 0x14621d6c0f50e91) (w 0x313c22743b588c2 0x23b425b43ed8c7a 0x113e2a889ec8897 0x10a222dc0011021)) (q (w 0x2e543aa44299322 0x11ce14e8871018a 0x16321f7c3ef09a1 0xa541664483890e) (w 0x121e17c861e859b 0x1d72227c44f0539 0x69225ac75b0002 0x24020d2c1b711ca))) (q (q (w 0x4a2262c1a5089a 0x9c02041298c5e 0x113428d877c804f 0x193c37d8a4d13da) (w 0x158c1f988e50b7e 0x1e643aa44cb85ea 0x21dc45e884a89eb 0x44d3803089ef)) (q (w 0x17a40e080bc89f3 0x119c22a885d10b6 0x2164342862d0c6a 0xbd41fd811701b6) (w 0x261205ec0010062 0xa8c01841c18512 0x1f7402345098002 0x146607982b0808f)))) (q (q (q (w 0x18ba16bc2d711ad 0x155614486df01a6 0x17a443286551661 0xa622b6c2f90bc6) (w 0x3341044299863a 0x8263c6898d0042 0xd5408d80210b5d 0x2e8414d829d18f2)) (q (w 0x190c2df8965057e 0x30022b9c28903ea 0x10c08f458d845e 0x2a7c60a82a2823f) (w 0x136c38082f51152 0x11741fd81f5141e 0x190c08f8b828547 0xc8c5d38a4d0df6))) (q (q (w 0x116c401411f85ea 0x9b42ca852088b7 0x189c4a286cf0436 0x164c22083a90786) (w 0x29345398577141a 0x158c0b986fb0e0e 0x86e17a828903ea 0x16fc0a080ad05d9)) (q (w 0x6dc14481f50c86 0x506191821a815b 0x50210dc95b13d9 0x61c47b41418ade) (w 0xbb6246875c84db 0x1784321805f0259 0xa7c34b864d0dde 0xfec1918117166e)))))))) (q (q (q (q (q (q (w 0x4b6191826080bf 0x1d72130cc510f61 0x62c09643c385f6 0x67c1f7412d822e) (w 0x27645478bd6833f 0x17ac552863d14c6 0xc8c0fa86570c86 0x110613588c287df)) (q (w 0x148624b84531659 0x165619185631311 0xd122d6c27f1001 0x7ea1a2c0cb01b2) (w 0x10c440045c38d46 0x177656284b68ba7 0x20022f3c2f30841 0x2e0a2fdc811134e))) (q (q (w 0x2d8a314c5630f9a 0x2f41fd85150a26 0x15ea289c28901b6 0x1bec10d451588c2) (w 0xa6c31985bf0d6e 0x1bec11d421b85ea 0x23942df816d0c9e 0x7d442c846708aa)) (q (w 0x5b6191856305ea 0x264c197851b181d 0x31fc2bb432f85ea 0x5c15f457b85fe) (w 0x18b442e8c2d0a26 0xa2417a8859094a 0xfec0008031022e 0x144e1638040802f)))) (q (q (q (w 0x13ac526815f0539 0x14ea0afc2fb0512 0xc641078a470956 0x5ac005831515a6) (w 0x11fc20e85890e9a 0x2b84294836682d7 0x140388b111626 0xf2c0268373097a)) (q (w 0x2434304816b026a 0x1362d084371176 0x3a09ac5631329 0x99c296416b8952) (w 0xd641d982930a96 0x1c457088bf02d6 0x1341f984370b42 0xd242548012809b))) (q (q (w 0x2ca429d83b30452 0xddc57e820f148e 0xfcc0268ad3117e 0x13621b85a1121a) (w 0xf4445f820f148d 0x10dc486804d0796 0x7bc594404d8b42 0x91c29682670446)) (q (w 0xd4a0b5c3f315fe 0x24ca012c59d004a 0x96012808705ea 0x120404384eb0e55) (w 0xc8c226802508fe 0x5fc00184c70082 0x1b3451e83f31176 0x13430487450b42))))) (q (q (q (q (w 0x18243a54003886e 0x10dc57040038006 0x1041638a3c804b 0x5e40e801703df) (w 0x83e0018437101e 0x11c423f836514d9 0x16841f988bf1556 0x83c1ab835d086e)) (q (w 0x5a012c04d004a 0xaba00bc003086e 0x21ca107c2c701e6 0x45c40e42298902) (w 0x1dac17980d30252 0x83c02082890452 0x62400b880f005a 0x20403887290cea))) (q (q (w 0x10dc012805700f6 0x131a00bc7e10006 0x28f41f9816b037a 0x2672012c4370b42) (w 0x131c150844d035e 0x16841f984cb004a 0x134043856305ea 0xc06d8017086e)) (q (w 0x179c18d84b4804b 0x942ce88c10646 0xc00b8437009a 0x1cba012c43703de) (w 0xbcc28641298646 0x45c094809705a6 0x5fc26387d10646 0x1042d086cd07e6)))) (q (q (q (w 0x200421b84ad111a 0x5c001804d004a 0x27ac0c08c54804b 0xa24191898c837b) (w 0xb7c297832a83df 0x17540458a470c92 0x8d40b2871504d6 0x1a406981991436)) (q (w 0x1d5432b85fd10fe 0x1bec37787db0fa6 0x15e44f5832508e6 0x1bfc49983470996) (w 0x5fc1f9856303ea 0x22ec22684810082 0xc2d086cd1556 0x1340128437002e))) (q (q (w 0x1a62ce837a802f 0x12b40128017012e 0xa1c1d54017809a 0x21ac10b81c71722) (w 0x2d2012c083058e 0x12140cf404d863a 0x2d62468b4e8117 0x1cc20cfc5530081)) (q (w 0x8a606288d30cd6 0x139a143c0f9123d 0x9841e042c78fba 0x102169c56f0ea2) (w 0x98417a8315820a 0x645f043198ade 0x4ac09880bb007a 0x17ac2fe891702c6)))))) (q (q (q (q (w 0x1794335879c807b 0x22ba05dc7a50ca2 0x15b446b86ab0936 0xc7411485210bd6) (w 0xcf412a879d022e 0xccc23280bb066e 0x234c08287310ea2 0x1eb43cf80c50632)) (q (w 0x2ee02084090f4a 0x1d44114c431123d 0xcae1cc80bb115e 0x6a1a3c1170f39) (w 0x1a842f5885b0806 0x2cbc3d6832b0d56 0x62c3d58399068e 0x6e3d889f50f4a))) (q (q (w 0x6c398843516d1 0x6e3d883990176 0x44460080190c61 0x4c44578917022a) (w 0x178c35185df0256 0x119406985b713e6 0x1c441f0808c8033 0x2363cf863100ba)) (q (w 0x1c4404881910135 0x300425c83d50146 0x1eb43cf826b011a 0x44401d838f0732) (w 0x211c10f409180ae 0xa842288557003a 0x239443285b7053a 0xbd4326864f10b6)))) (q (q (q (w 0xf9c1458618803b 0x23435585bf053a 0xcf413582550122 0xe3c3d5801d10ee) (w 0xbd40c580190ea2 0xec3cf87ad0732 0x954260401d8222 0x21dc19e85570516)) (q (w 0x195414e834308a2 0x17a447285b710b6 0x62c17a85e30bc2 0x4ac00e8130811b) (w 0x40c078864b011a 0x643a88229018a 0x1eac3d6879f0316 0xb5a00ec2f50732))) (q (q (w 0x95424b849b0472 0xcf4574891702c6 0x193c35185df066e 0xbd423285b713e6) (w 0x10d40628b688123 0x8a204dc01d0e62 0x26c048875101f2 0x1cc41cc87ad0f3e)) (q (w 0x1d4204dc7a5003a 0x10d404d8187050e 0x1ec400d801d0e62 0x2bdc490401b8f4a) (w 0xe2c033837306b6 0x63438881870ea2 0xec12511f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,15100878872),(4,119860593524869),(5,810733705035423879),(7,119860593524871),(9,119860593524883),(10,1139532216055480348),(11,1843369),(12,170158797699022537960076779590949470969881),(13,9298118392581460860968),(14,61963647050390624971063329),(18,68916741666336344101953689),(19,8412152194057900466201),(20,7674764365205163180177),(22,11073994836),(23,8117540287059971874949),(24,138546787311701),(30,4828281492784095973376076154817822656909443088),(31,2535563673064448460006931931799569),(32,1474612),(34,2576175536713696768907899732140064),(35,517287690242321588261049409884606355996701),(36,7969822190145161560199),(37,7969822193993922060423),(38,1751958533391704108),(40,999920074092650643),(47,2576175536713327825010979210862617),(50,828761848916713625),(51,7969700589106596290695),(52,139103322226901),(57,65288783476248604302254213),(67,16913277052),(69,9445746394416463192209),(70,382498151756759435198178235447104275423252),(71,9445872497403442348194),(72,20771337609743962153329681158960816148),(73,11806488217657130016797),(75,16912449632),(76,1216014784571498502),(78,106397868775005747268927564),(80,14056905430107952029764),(85,14647012062339038109700),(86,8782545833105299738314094001070109),(88,17181352089),(90,1139529467276009605),(91,3468379716618840866835),(92,7768700182563646550120300613918744),(93,527413237117688548782646919208),(94,32040297747438610395078681),(95,2535563671855448907461402672087084),(96,3209972179399069605907),(97,76170591749961287453540499),(99,29233154995240032919033185300244865282274670821380),(111,2150183033198901393649530917068821),(114,92919873872017),(115,20771337599837721755763337266649415684),(119,6247244631740855176926266120110086),(122,138550613057660),(128,77379554481080115717046326),(133,7708187255893969360900892949757981),(143,21104029974474172029588657176305664021),(148,4686035974915774218262),(150,4685909894469454848025),(153,4650222659586080175621638772194707298239266894),(154,4686036004052832485408),(156,38388006895679899986894865),(157,139103590318248),(160,4686036000754431860777),(167,9445872502352989462685),(169,1139534415615606870),(170,15101288605),(171,16913170556),(173,257503921063106825663432237064),(174,1459212463857246217),(175,940927521831035338323241902109),(176,703177750596666467320108105748),(179,314466089639624969573263155222),(180,1008892084880678937),(181,77380550641293841391059148),(182,2576175536713807476393939015475225),(184,1153045214363517085),(185,15975159623998408925225),(186,2287612453866694688788),(187,1441220603255398417),(188,972878685320454279),(189,15237573608719084118071),(190,7969952820925654245509),(194,1441185968370720785),(205,6896281739058667973788144228270086),(207,140751783796788),(208,12544348973407935283220),(209,257522661627167870578587910151),(210,8458309563629885174702225714749481),(211,2941237),(212,1153060607123488925),(213,1335320),(214,11678310534),(216,4612140932570307436576),(218,31434358890913976117501960),(222,386280818272580767676025462809),(224,1387177408398270484),(225,16979927193),(230,15369412741),(231,810742502202318980),(232,1026915284316102788),(233,118761551241349),(234,1026919682631049348),(237,2150190453584401461496005454520324),(238,421967749342211455522458759613479662010372),(240,89464348038143194538647559),(241,15100780639),(244,5756068766866458976280),(245,255041944849045820856086970372),(247,4685743240939995136020),(249,118761551274117),(250,67),(251,886471457437845056170932953120),(252,490947339595644932),(253,12987070831176964505625),(254,38388006895683750760792096),(255,89462466222551896017911816),(259,10920940921525658525704),(260,1081703210230344648385720918285160366217551878),(261,38387195256937462955900969),(263,959366237774971027),(269,37782916828106973113630756),(270,262470492148165809932799000625),(272,307041168527758110209454997532),(274,21103746043025966528323443807335579714),(275,31133566345106709893292054),(278,31133566376633007601950745),(279,14647097636781151133702),(280,122113314269300151577575456),(281,102266259734690),(285,14020966716627682312237),(286,93393320049403090404974596),(288,11363685274753373151252),(289,140753462198417),(291,9445868003702574022860),(295,21103644608692608973194863281422131204),(296,9335047913926496157736),(297,1139529467276009619),(300,1013431422730354772),(301,1052364497245899770231578312751),(302,14905469169393964777511),(303,29319845686869884097708052),(304,1134999475543580712),(305,6936816843473492732752789715984390),(306,11879637126),(308,9445746394417000456352),(310,3579051200253008257044),(316,959350843269693468),(318,102266460979345),(319,4686035998007800291353),(321,9445746394416664912029),(328,9445746396066469290144),(329,9445868003702574022853),(331,2576140869556192473976843096408108),(332,562982392705581078),(335,15237402456538739040278),(337,38388006895679902000275484),(340,93394131737687874263891990),(346,38388006895679902000087060),(347,1950140554214055958),(348,108202698242201285109932073),(349,487301963811353673864738312059618219671556),(353,1724912745834659862),(354,77380587467187851822014488),(355,63144820480370397701593158669165887520),(358,101716101103669),(359,1396149423549374486),(360,38387896273771601955577894),(361,415995005992888734312502198304),(362,262462330902642123870004674578),(364,38386863039906499495460884),(365,986407079945412756),(366,126035017979635242799349786),(367,2576128491667288936085707345477676),(368,7969952790684251955253),(369,16980279422),(374,1139532216054497308),(382,1387141674538803220),(386,12987079838376621506589),(388,1819512527667970077),(389,633901773380000877872617373853),(390,4685936917164583174191),(391,1139514621721690274),(393,31435871731111196889522201),(394,117108525670452),(395,279245718563242001),(396,7859069662059672608808),(397,9445872500154973225117),(403,4685968444562810036279),(404,972891882614456455),(407,69215615408429190596673568),(409,85772108308513),(410,4686035991408582983709),(415,1711436585126035509),(416,1135037413527888044),(417,11807303344999421444116),(418,462804790350093481308189430282136003452934),(419,756652568838610967),(420,887298196832829572),(421,896305396087570564),(425,139102449238040),(426,1819512527802261548),(433,1062975420772294862),(435,1026937276964839556),(439,9445872493554681790621),(440,9445746396066469249184),(441,13826056326),(444,981903479177019525),(451,4685896366076239069216),(452,15053020595190753755202),(454,923326993851793540),(456,932334193106534532),(458,986377388634980484),(459,589389830844650403275100561430997838856217),(462,1585320401457225760),(465,139102449369128),(469,8412688191692588777604),(470,138550612819992),(471,115465033918153988346667033),(474,2576175538225075449395465035399212),(476,8701468188776658409987367395074069),(478,1765480330611507246),(479,990910679572979859),(480,38388006841621861051400221),(481,85770296279101),(482,118760410251398),(484,14905446627756126642193),(487,7674728336957899939976),(489,1071978770998018193),(494,1153045214430691535),(496,981899629007347752),(498,932341890627543180),(501,25388807397082652290990086),(502,122113314269300151107788832),(503,71947041447395284874821469538634432537),(504,7563957791726800871560),(506,14094753694022032130095),(510,886454532439467932373360123908),(511,886396201694690895436865437737),(513,1540282755445891091),(514,11363649242107862032389),(515,15052948535398095282194),(517,126038965866607537734197269),(520,1135030266232471759),(521,11437553330685045284889),(522,13023815693936053395461),(524,125359158239381),(528,2287666511357753401369),(532,29319919527919614054105110),(533,26296350433634148407255060),(543,8412710711890688999622),(544,6530426655509198405654),(545,4685909891718528278550),(546,3449173),(547,124826092304153396034289690),(549,309514329740872973494287368224),(551,114859316620748507757060116),(555,38386604889072259125649433),(557,139103255036000),(564,12544348973408069525572),(566,4612235513110284541984),(567,1153045214430208153),(570,1724948479425716256),(574,31433842382079911780335633),(577,9445872506202488275101),(579,15089999660526044921902),(584,11843381705806361255968),(594,26297272838395678129823769),(595,311992929976338370547801489474),(600,11806929606711274610736),(602,139102449270812),(607,68725181423645),(609,8302030245798761267240),(610,8458299659199629899992081759641641),(612,4612068869479382556701),(613,93398965311624514974490677),(618,262474421489161483201370275844),(620,1010196854899879905402200621122),(621,38388006895682650913603639),(623,17614238568165740544017971682778382365),(633,107602810669858705757347881),(634,5755947168027521040438),(635,38388006895683748747452441),(636,436896998315434009),(639,6789122479188066598928),(640,7969952792885087879313),(644,1531277205459083284),(649,12416524340),(650,114852565098902885371584572),(651,4685936918815998140441),(652,959370086870974611),(657,125732122554547016065908743),(659,1876173),(666,552147553871704218008820039700),(667,1648386740299874350),(669,16040706222),(674,1139534415078359193),(678,71946493676245762537683182017566621702),(682,26296350433634148407287833),(684,1927607717301207090),(686,1135030266232430748),(687,13134568225872583925796),(692,38388006895682650913603616),(697,1072088114281993254781722206246),(701,114859316620756203868667949),(709,16980312248),(710,17614238573116594265094239237217361926),(711,9445746396616224137249),(714,572025878662799389),(716,11363649245956488470569),(721,93997782959210404992327709),(722,15384998935374231478297),(723,1769950938648330244),(724,990910679572979869),(725,1139532216055480416),(726,64077754475573353858392089),(727,1823994134176776196),(728,3318039),(729,1842008532686258180),(730,1157551010463686792),(731,15385147558008749203476),(732,3578916077418162888726),(733,3984960646211910934569),(734,1445725307763654716),(735,3547445),(736,1860056471401062438),(737,15348254072611787112473),(739,84122774044726),(740,84122774044798),(741,3318031),(742,3350799),(743,3481873),(744,3547409),(745,14563328084),(746,1769972931565568044),(747,1396146124343336982),(748,232759023736076107085114449942),(749,3800421137435417001991),(750,38387453493361539474243616),(751,3514653),(756,3514649),(757,3547417),(758,762648444786766013192722620457),(759,3219739),(760,139102516486297),(761,3318043),(762,1013424278656458888),(763,3416349),(764,9482567807375242477704),(765,8265096176868130201625),(766,3547421),(768,1441176622521909277),(769,26296424243129542303227924),(770,8296297841557497733071040762085393),(771,3210116305033915244569),(772,15100879001),(775,255044968012293734397450125334),(776,3481897),(777,3547433),(778,633901768472689502878735704105),(779,32039854998555396720312336),(780,1783483730447679532),(781,14499618272979467206722),(782,1819512527466643500),(783,1842030525603495980),(784,5192853996842175082208334248607768),(785,32038674262801896899411984),(787,14942340130748496445506),(788,4686036005152478371862),(792,1787965337157812228),(796,76170591758968490332553369),(801,3547447),(802,26297272838396777641328665),(803,1139529467276206237),(805,756685010740740136),(811,3547457),(812,3252549),(813,1153060606787821713),(814,1139511872942481555),(816,139102516387993),(818,9445872497402972487837),(819,3252585),(820,314470321470415540720478142508),(822,1026900988382969956),(823,14610298737421724516418),(824,954843394345042004),(825,1134987379439861884),(826,80273342496894),(827,959381082993795217),(830,10330415394599735599109),(831,80273342496854),(833,1878069770868924493),(834,563000536660877337),(836,32947139744644019507281964),(838,4686035998007800537158),(840,1396185707164639270),(841,124834577955048838641868832),(844,80273342496822),(845,1153051260939264175),(846,15101239501),(847,80273342496870),(850,6936846558568276579038940627583052),(851,3514721),(852,684627416702812184),(854,1008886589873487968),(857,1396172513025081391),(858,3449189),(859,3481957),(860,65289853261284844677865524),(864,3449191),(865,3481959),(866,11806488217656794357777),(868,7969822190145161560080),(870,15101313184),(874,38388006895683748143300637),(875,14647106643980540108804),(876,56497869158021764166160151371535556628),(877,126034354072493372836585513),(878,15975497418159247663142),(881,15089733919008555704326),(882,419244492735331101101125312557280397508614),(883,38388006882169101574660118),(884,314473646274736963223181254703),(885,118761550553109),(886,484579372508127609298420768501293839138852),(888,18135842874288826065534996),(889,959367887847760005),(891,126035128867289459990233148),(894,209465488793694),(902,124825465155388385798840342),(903,2048751176628746425861783922286597),(907,15369674915),(911,314473646274732458521425010729),(912,13134545706772720951337),(914,118761216049287),(918,702630816807034901),(919,4611965271844411670550),(923,1139536614907093149),(924,2213848007116409045024),(931,3579091739246187642912),(934,1153045214430666912),(940,1720444882952609847),(947,4686035996358532849689),(951,1135008819244761112),(952,16980287672),(956,123709353918621),(957,1153060607593242805),(959,126035128867289459990429732),(960,1945624866401779772),(962,88520954478620),(963,314473646274736963220564008998),(964,262470492037476332790507159556),(965,37783433305411993446514748),(966,3578947602616963858461),(967,115154243070420634778779670),(968,702645110525304853),(971,4685909891718528278553),(972,563017030140936221),(976,30528955852337957577236509),(983,38387195256940211869229097),(988,3456759802610970293228846808983953707041439748),(995,11363649245956354228265),(999,11274805288),(1009,139103523471460),(1010,4612167960768899620905),(1012,4612100396326377136148),(1014,1860056471401062422),(1016,1720444883154198590),(1017,1013430876934242449),(1018,13208364209366676987945),(1019,1396149973305188390),(1021,125908376821907),(1023,102770058275970783923052564),(1029,14093884496543895789647),(1036,29319919527919614859599897),(1057,20771337609746078179427951922915835932),(1059,12618036870511105556559),(1060,6936804533563372576901),(1061,1720444885033271358),(1062,1540282755446382614),(1064,314466089898014508338383159316),(1065,3416421),(1066,28412966809682178847457288),(1067,6896281739058667973788143892611076),(1068,11363577188362450542617),(1069,3383639),(1070,3383607),(1071,139103590686896),(1072,18740379584583234373206036),(1073,25691961310803128658108438),(1074,3416445),(1075,37782916796576829731733536),(1076,37783433323428041827393568),(1079,10330568524683647590420),(1080,11363757328498918924313),(1081,990910679572783251),(1082,13023973324872827199510),(1085,1540282755446104086),(1087,3383679),(1089,954847243776589908),(1091,118761551470725),(1093,1067469668241670228),(1096,14563311640),(1097,14563409944),(1098,1335350),(1099,1153045214162182304),(1102,815235655193903190),(1103,29319919527919614859411478),(1104,38387896273767753061204000),(1105,1391681012522254396),(1108,3416405),(1110,29319919527919614859722784),(1114,101715093651496),(1120,16980279350),(1121,2287643989510319243286),(1122,314474552710761668426156384304),(1123,689132662241525788),(1124,6789108968389319229576),(1126,1860020734655873062),(1127,1153045214430691488),(1128,1441184868859060241),(1129,6198795141428650868776),(1131,262470492037476332793191841836),(1132,140754468700221),(1133,1819524075560099884),(1134,14765695124),(1135,761192459464155222),(1136,13208422760010325221414),(1137,1139529467276009620),(1138,3416373),(1140,29319919505397767626555414),(1141,15385147558008749203492),(1144,14563409974),(1146,257522057164249056065618214932),(1148,119308286230552),(1149,210560637861920),(1150,139102180466737),(1151,3514709),(1152,126035128835757662777286697),(1153,1153060607592603709),(1154,3383655),(1157,139103321890973),(1158,1843384),(1161,115465033918152339079282710),(1162,84122774044758),(1164,15385147574503235821645),(1165,1441205211099373585),(1167,972894631258988692),(1168,972861642219094161),(1169,12987070831176427241489),(1171,38388006873147058443141158),(1172,954864831465685016),(1173,101708449873944),(1174,1396185707164614694),(1175,4685743240939793858592),(1176,3121473),(1179,7969822190145430036613),(1180,2629929),(1181,15369674916),(1182,118761551667336),(1183,37783433282875301464260644),(1187,3449175),(1188,1724930340168548422),(1189,38387896201690914952200230),(1191,1711498158918287452),(1195,1387141674270367780),(1198,12618144956902162448454),(1199,1589804757013643302),(1200,1441221703438303264),(1202,1396149973036736550),(1204,38387896215219308503482400),(1206,139103322153144),(1207,3121495),(1208,3514711),(1209,227807264501402406704572997652),(1210,846777897163399315),(1211,1031423831812808851),(1213,38387195256953955764576297),(1215,3579091739246321958944),(1217,11363757346091440709657),(1220,563017030140674077),(1221,2287666510258040504352),(1222,2287666510258040471572),(1223,37783433305411993916112928),(1225,4612235516959716245536),(1229,3121493),(1231,114860497212360430753120276),(1232,4685909893919564873760),(1233,15385147574503101579341),(1235,563003285439946777),(1236,4686035991410394767380),(1238,1445724207111176252),(1239,1711436584052219964),(1240,15385147558010427047996),(1241,17248010364),(1244,101167217877140),(1245,1391682107537244198),(1247,18740379517029239962648584),(1250,309514329408786528776199782420),(1257,27808430166941764950343700),(1258,1441220604396306461),(1261,2213825479221123923976),(1263,2287612455515962130452),(1267,118761550749717),(1269,4686035995257209282592),(1273,15790975927630359339028),(1274,92365487071272),(1275,86321730322579),(1276,3579082725449997352992),(1277,7674552683927042113669),(1280,1441205211233746973),(1281,139104194527408),(1282,17181253785),(1283,7969822188495894134932),(1286,1720444885033271351),(1289,117110136406169),(1290,1013431426488451100),(1291,68916741540235552991920276),(1294,92919269892244),(1295,1396163717401862163),(1296,702645110458204181),(1297,12544348967910376710169),(1301,1607853794636169276),(1303,38388006841633956014825492),(1305,63473212927221098099327446318045315116),(1310,15101264056),(1311,15237906878391454023718),(1312,140754468774076),(1313,972894630655205529),(1314,1873567272162672702),(1315,140753462108336),(1316,7674638256168252801159),(1318,1711437685778513980),(1319,4686022485557973057568),(1320,37783433336941040001228877),(1321,1139534415280119956),(1324,1720444885033402430),(1325,17181712568),(1326,138548934582326),(1327,138548934918205),(1329,1396149973036507155),(1331,534845714237464599089913167912),(1332,14094708658021262041135),(1334,119860593524862),(1336,12987070831176964505632),(1338,208915598762076),(1339,208915598639163),(1340,1720444884831576111),(1341,1031432078888337540),(1343,1819512527466668073),(1348,15385147564608570695757),(1352,421967749342159458715783104809592705564676),(1358,2287666498711490576404),(1360,108864805675144),(1361,115465402853049207104331808),(1363,108312969494662),(1365,1153045214564942037),(1367,115465402853036562720612384),(1368,1783469987894755344),(1369,12544240884268098854917),(1370,113812608196743),(1372,4624914339080907636745215457599633),(1373,269902968788186869195566759980),(1376,115465033918169381509677135),(1377,119860593524822),(1379,17181614264),(1383,12544240884268099321933),(1385,14966907014),(1388,119688342092277903713206338),(1389,4685896367176019271718),(1390,7969822201690503454853),(1392,123709555245192),(1394,12987070831177568526368),(1396,1585335794821480477),(1397,1134960438653132854),(1398,4685743240939995267094),(1399,37782510810560876977037334),(1403,756688860172288040),(1405,118760544542855),(1406,118761216065669),(1408,31132127499066211769253910),(1410,972894630655205523),(1412,29319919527918515347783700),(1414,1720444885033402462),(1415,7859141737249185743005),(1417,140754468774108),(1418,1026929028479910053),(1421,38388006895683748747452445),(1423,972878684850626695),(1426,125908847100117),(1428,140753327890608),(1431,4612122917624860639254),(1434,1153045214564909216),(1435,12617964804669589348377),(1436,1387141674270367764),(1438,38388006841621861051375641),(1439,1153060607123431581),(1441,1261061223655587860),(1442,1013431976714764448),(1443,11843246591219194896409),(1445,15101001881),(1447,990910679572783237),(1449,1711437685778513949),(1450,125908578640020),(1452,1139534415280120004),(1457,36875853429412795251048468),(1459,139103322153108),(1461,2287666511357552099350),(1466,1720444884832075831),(1468,1441220604396478496),(1469,16980418724),(1472,1396185707164614678),(1474,38387195238940657773371433),(1478,1616862088905768998),(1479,1139529467276009625),(1480,8412688191693192757380),(1481,1441185969645789209),(1484,8744783630414852522182),(1487,1400686560898859058),(1488,1396163716931960851),(1489,1008890439305035872),(1490,141301472264276),(1491,4686035998005652791334),(1494,131406136737988),(1498,16980418780),(1500,38388006954232195318456352),(1502,15385147560759206117436),(1503,981897982155882520),(1506,2251607453362558651177463149805572),(1508,15385147558008279416877),(1511,1540340480276619286),(1512,117111143178393),(1516,17181376665),(1519,1026913079789002789),(1520,19948751844240868136501252),(1524,1008926177124515936),(1530,1022632168259496368033604354070),(1532,11363649242107862130708),(1533,954848886466486293),(1536,119687567288493311217205314),(1540,7969822190145161552008),(1541,11437445230550093045801),(1549,10773132750418941878293),(1552,1387164214124453908),(1554,1900524953319499691610939065681275752275786290126536212498),(1558,227056332455986),(1563,139103321694361),(1568,119860593524838),(1569,981897982156013608),(1580,13134550211474074664996),(1584,88520953921552),(1588,8301845569623112196117),(1590,102266461036706),(1591,6862949995027451101320),(1596,1387164214124494893),(1610,6308091860250353609142682482032660),(1623,1873531533537984534),(1624,4685909891720541560857),(1629,1720444885033271343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63c13085690f65 0x1e8c3d8845d14ce 0x22d400e87a50036 0x176c2c6409b8082) (w 0x1e741fd82891086 0x26c17a84bf0fd2 0x1eac1cc87ad0f3e 0x6c3d187b108ba)) (q (w 0x49447c801d0f4a 0x7ec02c83da803b 0x19e42f586a1025e 0x109c30d869710b6) (w 0x135424d8c010c62 0x2cbc44f80d90196 0x1cc40c5834713a6 0xe643d6879f003a))) (q (q (w 0x1ec422e83fb0f56 0x763d2801b0f46 0x62c04dc86f0f39 0x1e94284868b0bd6) (w 0x44607b80408207 0x11741fd89f51611 0x1fa20b1c0c50f4a 0x3dc020821f85ea)) (q (w 0x1cc40b181870ea2 0x117400e80c50206 0x6e3d8801b0f46 0x9840c3804715d1) (w 0x87c02080f70ea2 0x216c35186f9108e 0x1a0445488ff0cae 0xfec22e85090d16)))) (q (q (q (w 0x3143d587b10f3e 0x12ec1d08164803b 0x16dc4f986a30bbe 0x1d4423281870122) (w 0x1e8c469831901f2 0x1ec43d6879f003a 0x1bea00ec7a5018a 0x1a8c0858923007a)) (q (w 0x642db83850c9e 0x2ea00cc18b08ca 0x640b284bb0742 0x62c3d6879f08ca) (w 0x40c3d183190f4a 0x1aac2f185f7018a 0x11842db40198bd6 0x1d4201ec5e3011a))) (q (q (w 0x2ec08283830032 0x1eb43cf803d0082 0x1e8c18c87a50f56 0x1e9404d80c50206) (w 0x74398818b018a 0x1d9c3ce40198f62 0x1ecc57b8731003b 0x10c40f984950f4a)) (q (w 0x2462188afc808f 0x1aac2f58347025d 0x1bc398818b096e 0x10c41bf849500ae) (w 0x192a04dc3c70796 0x11c048809b0186 0x1e9400c87b10862 0xf2c2568493089a))))) (q (q (q (q (w 0x6c2248c43078e 0x62c0468130808f 0x1594228898e811b 0x6402388dc8123) (w 0x1e64151879c808f 0x1e8c24a87b30ac6 0x11e3d287b1008e 0x1e8c226801911b9)) (q (w 0x27ea04dc7b108ba 0x136c3d940bb87c2 0x1e943ce809b05ea 0x1cc57b40c38f62) (w 0x30c02088b50286 0x1c440bf8019086a 0x1ce0c58731031a 0x1d4432588f900cd))) (q (q (w 0x1c440c58731030e 0x104402880bb031a 0x12b41c9809f00e6 0x61c3a88019008e) (w 0x62c398818d0e22 0x1e7415187b2808f 0x1460c387a30f4a 0x310c028843505b5)) (q (w 0x62c3a88731008e 0x6400d87b1030e 0x14741ec88668033 0x1eac28b87b28037) (w 0x21fc50687b2808f 0x27d43ce84b70d42 0x6600c809b0f62 0x14634586fb133d)))) (q (q (q (w 0x11ac02885fd02c9 0x1ce0e2804080cf 0x10204dc2c90081 0xabc02040bb8556) (w 0x3de15680408187 0x10207fc0ff0081 0xacc02041038562 0x58e4248040820b)) (q (w 0x102084c2950211 0x3cc02040eb81d6 0x3ee07d804081e7 0x1020b2c2a50081) (w 0xa9c0204107820e 0x71e0e38040838b 0x1020f9c3070081 0xa540e741c98392))) (q (q (w 0x75614a81d4839f 0x102114c3110081 0x290c02042398b6a 0xa964dc8040850f) (w 0x102153c30f0081 0x221c02042ab8c8e 0xabe5878040855b 0x102158cadd0081)) (q (w 0x1bcc02042b39216 0xb5e50b80408593 0x102183c9770081 0x284c020430f8e6e) (w 0xc6659f80408623 0x102195c9750081 0x2c402043478cba 0x4ee14a813a8163)))))) (q (q (q (q (q (w 0x1020e6c1cd0081 0x23c02043578ef6 0xd6614a8a7a811f 0x1021adc3bf0081) (w 0x2c14020436597a2 0xe0e14a8c6886f7 0x102005c2950015 0xeb402040f581ea)) (q (w 0xe1644e8040852b 0x102032c0650081 0x16a4020438f8a32 0x83e10780408727) (w 0x1332012c0250081 0xe12020c4c7027a 0x4f60a1814700de 0x7ba1c2c68311ad))) (q (q (w 0x440a439982fe 0x7cc08143a1900e 0xefe1758486875b 0x1ee42038531064d) (w 0x145428f84510712 0x134c2b185770af2 0xf2e2a78798864f 0xf864728865089d)) (q (w 0x2432112c4590449 0x168c34843e78136 0x77c61b875b101e 0x4ec40286090f46) (w 0x27aa203c3e70c12 0xc2208c2e5089a 0x12cc0b040318002 0x239445487fe82c3)))) (q (q (q (w 0xa241798b6a8893 0x5440b084ba889f 0xc2446b85f308c6 0x1fb42eb8a63093e) (w 0x178c2f085f710ba 0x2a745a182f705d2 0x1aac06287e7102e 0x62c15b87070fe2)) (q (w 0x1d740ba83230eba 0x8820a8c323018a 0x175c16785570342 0x1784454885d057a) (w 0x2d0c4ef82370bc6 0x31418a8801153a 0x5860ac818b102e 0x8ac58981d518dd))) (q (q (w 0x75c2cd86650446 0x198439e818b125e 0x2d433f881d00e2 0x20443c18253091a) (w 0x174c3e98289002e 0xc9c40d41759002 0x5d442e88650b66 0x79c0f2810f01ae)) (q (w 0x1d743d2864d0c9e 0xcdc4978b6b131a 0x205c0c58421045a 0xc8c14488150fce) (w 0x2f7c50e875c82eb 0x262c0f38209018a 0x1f9c4978b6b131a 0x1cf41918289102a))))) (q (q (q (q (w 0x19dc1af89148413 0x1c6c07c83f71242 0x8240c3818d0eba 0x207440981750e7a) (w 0x73a0bac8010ba6 0x13b420f8033049a 0xbb440d403389e2 0x2002104c2f505e6)) (q (w 0x27aa110c5d316aa 0x15fc226881b0786 0x2074276841b0fa6 0x6041ae85d30ac2) (w 0x3fc39e83150eba 0x24ea115c8010442 0x2004110822b038a 0x8ae0ef8ba68443))) (q (q (w 0x8de40a87a50fa6 0xbd43ae84831035 0x1c8215bc2e505e6 0x1adc00fc203003e) (w 0x1664319823d0c22 0x77c2dd851b056e 0x2f7c2d087d30a0e 0xc40988150f4a)) (q (w 0x2382001c3e7024a 0xade3c38551171a 0x11342c742bd8646 0x158c493892f1296) (w 0x206c17a881d0646 0x296c04d82890276 0x10ec40a87d303be 0x77c16842cf8f4a)))) (q (q (q (w 0xc2d082ce85a3 0xc1c46f82388007 0xe30480028473 0x75c0c680e50e35) (w 0x20441448ba7065e 0x8e42b183230006 0x117408f821e81cb 0xf0c2de8338823f)) (q (w 0x9ec38d8065031a 0x92032c26b050a 0x394032855b0812 0xc40882cb0646) (w 0xb2448a82d6804b 0xb2c012880101fe 0x2002012c0e50ab6 0x204401286b908ba))) (q (q (w 0x5d2012c0030ab6 0x39401282f5023e 0x28140018811024a 0x70c40d4025903a) (w 0x2072012c7d3004a 0x11941e1817f13d6 0x20440c7875d0fa6 0x24bc40e40658006)) (q (w 0x20540ef82f30512 0x206c2cd80b081cb 0x3943e9406580ca 0x5fc0c7875d00ca) (w 0xff2032c0250f4a 0xa245fc87210046 0x39409d881281cb 0x239442986110d86))))))) (q (q (q (q (q (q (w 0x2074348863b0c7e 0x47e40a87d303be 0xffa0e1c0250f4a 0x21744828965063a) (w 0x16ec2cc851f0c5a 0x102c5de423983be 0xb3e22e821f05ea 0x70c40d82371039)) (q (w 0xe01280031022 0x10f409e82b11229 0xe001809b00ca 0xd2a012c45309bd) (w 0x1961c0837700de 0xd2c1be808306b1 0xd7414387fb0e2e 0x17e209ec43303a6))) (q (q (w 0xa1c0198a050596 0x1c5c3fd81d300ca 0x10cc037837d00aa 0xd8a032c13d06ba) (w 0x2b1a09ec4930a4a 0x24ec29e81c3841a 0xac042835d09da 0xdf41bb83f716aa)) (q (w 0x1522106c06506ba 0x2d52054c4cf0152 0x5c019402b8056 0x166c2a1403386ba) (w 0xf34019855d0a4a 0x8341e2837306ea 0x2c5aa403386ba 0xd7420d80650066)))) (q (q (q (w 0x3c1ef83288017 0x14f40e180848067 0xddc49d84ed07ee 0x2d54078834b06fa) (w 0x11e401980650e2e 0xd740058b250916 0x3c4015837881e3 0xd740058b2508f2)) (q (w 0x2c18a8b548017 0x106c1f9813c8057 0xd2c1c6839106ee 0xd74005837b0e2e) (w 0xfa4392402b8056 0xd7401580338066 0x2b1a015c00b039a 0x24ec27681c50a7a))) (q (q (w 0xac1ca8b550e4a 0x1c5c005837b039a 0x145c41c400b86ba 0x160434d82a68057) (w 0x4f629c854681e3 0x70e0c183010aa9 0x2a0e2c21d0679 0x643d3400b8862)) (q (w 0x16bc3ac861c841b 0xa1e2d08aaa846f 0x66439881bd0f39 0x12041f184cf032e) (w 0x1684143844d0986 0x12041c941bd885e 0x6f413082f5050f 0x6f63d9856f085e))))) (q (q (q (q (w 0x1a60de8069010d 0x1e943d585170f39 0x3740dd8236837b 0x19340f7878d10fe) (w 0x280408c811b061a 0xbcc22782890f52 0x1f3c2cd819f0276 0x27d40de87310f3a)) (q (w 0x1e7c3d681870f66 0x1e9c00c87ab0f4a 0x2e3c16640dd80d2 0x166c18c8431158e) (w 0x37433087508277 0x37603487a70032 0x1e7406e85170e61 0x1e9c3d987a50f56))) (q (q (w 0x11c3d2406980d2 0x16240b28b66808f 0x1e9c4b6847f059a 0x1cc42cd879d008e) (w 0xf1c1e88542808f 0x1a42928b1304a2 0x1d6430c40dd8b36 0x840dd887f0dae)) (q (w 0x1e34227898d0c9a 0xa2417981871402 0x151409b8b668043 0xa2418680210f4e) (w 0x4ec0238751033e 0x2b1c3d987cf0f3a 0x1eb42cd80dd0f52 0x12543d587a50f3e)))) (q (q (q (w 0x57c131402180d2 0x21944a38b390536 0x1c0438181e70b7e 0x158c425894b0e0e) (w 0x10243d687b30f9e 0x1eac03484950f4a 0xa2401087b105ea 0x11e092819f0f3a)) (q (w 0x1a424a87670f65 0x11c39887a50f3a 0x1532023c0210f62 0x1c1c0f38643143e) (w 0xbd41448a0d1296 0x11a034c79d0f9e 0x8400c87a70b42 0x11e0d385048043))) (q (q (w 0x28f43d280690135 0x642b187a70876 0x135c3cf8bb50f62 0x743d240698e62) (w 0x1ecc0348bb50f62 0x78c3d3401d8f56 0x7401083a30032 0x10ec0cb8b4480d3)) (q (w 0x1bd42228a230e62 0x1d44130846b0af2 0x1e9c3d9856300d2 0x1e941d180310032) (w 0x843d1801d092a 0x1a617981ee803b 0xe8a06ecb470125 0xc200cc0190042)))))) (q (q (q (q (q (w 0xbd416341378546 0x2194099413b8776 0x4ce01883fb1152 0x1bec06881e70a99) (w 0x132c5268b39124e 0xb4a0afc2f50512 0x1254366817f0326 0x57c45a87310ece)) (q (w 0x24342d0879d0f9e 0xc421b87ab0f66 0x135c01087a30f3e 0x643d3801d089a) (w 0x138447540198f4a 0x117417a833f177a 0x16840b5401d90ca 0xfcc14180190042))) (q (q (w 0x842d083a3086e 0x6601083a3041a 0x11ac1fd80d512e5 0x28bc3d9415f8062) (w 0xc4000826107f6 0x643a880210f46 0x67c07083e6833f 0x4106815f0e62)) (q (w 0x643a880210f46 0xfb200cc7a50f3a 0x15e2010c67d0b5e 0x2bac3e840e193ce) (w 0x1f8c28383a0833f 0x155c2d2864e834f 0x8a44978337096a 0x6f6191818b05ca)))) (q (q (q (w 0x296a106c59b1481 0x8de2ce81f1059a 0x1e0c2c180f102a5 0x141b3872484a3) (w 0x131c2948b9915a6 0x167421b83f30b0a 0x9ac36e838084c3 0x140c50184190d8e)) (q (w 0x9441b483cd0206 0xfcc1308153087e 0x1f8c0d384d3086e 0xc40a823716f6) (w 0x196c58a8ae0834f 0x1c6c21b885f07e6 0x80c135827500ae 0x6bc2cd81f10402))) (q (q (w 0x10fc51f860a8403 0x77c0d382610402 0x2054409850709a6 0x16220d3c3f3086e) (w 0x69c529847f02ca 0x204c116890d086e 0xc39e859b102a 0xf8c0788a40834f)) (q (w 0x14945da8153046e 0xc3c18323034e 0x620a9c81d0b36 0x1f4c0a981a7802e) (w 0x806166856082a7 0x17ac30981e10041 0x7c408f40218cae 0x20740de820c823f))))) (q (q (q (q (w 0x2ed4226800b0442 0x2044001873d004e 0x47c3e981df02a6 0x144c563411f902a) (w 0x6f608f80190b36 0x166c17282090b11 0x5d440841e1837a 0x7843e9840902a6)) (q (w 0x8362cd8b13037a 0x239432780931039 0x1e443ae82a10443 0x6f40f0820d091a) (w 0x1f4c0a98811035e 0x88440841bd8006 0x26320f0c7d302a6 0xc8c14482090f22))) (q (q (w 0x62c2c5881d0a26 0x1cf43e981531022 0x47c00c848d0006 0x1e440f0829c841b) (w 0xc3e982890412 0x30a0f0c48d0eba 0x83420b81e10a26 0x7860de811f0032)) (q (w 0xb2410881ed0cfd 0x83c1ab808f18da 0x23e2cd87830a26 0x162458982e502e9) (w 0x1f4c0a988110b36 0x6f40f0808f0812 0x1622047c11f0032 0x96c61241758b36)))) (q (q (q (w 0x1a1c32185bf10fe 0x66c144868b0d02 0xc8c4318113021e 0x11ec56183b7103a) (w 0xb9c178875d091e 0x1f9c40b80db05e6 0x20043e988150316 0x2044001873d011e)) (q (w 0xb940ba844d02a6 0x1adc1a784e8821f 0x215c055868715b2 0x13a2055c113093e) (w 0x2acc1a886870d6e 0x2ac0b081508337 0x161c0d7851b0336 0x2ec062832310a2))) (q (q (w 0x43c28980f705c6 0x166c3f3881709a6 0x47c00c87d30316 0x1cf40478801102a) (w 0x11340a988110006 0x204a055c2e502ea 0x166c17280ab1482 0x14941d884ec8157)) (q (w 0x13b41a680dc821f 0xc39e8811103a 0x11ec56141519002 0x43c0a8875d029e) (w 0x54c2cd85251626 0x23c08f80190fa6 0xc2c2c3410f8156 0x47c00c859b0f06)))))))) (q (q (q (q (q (q (q (w 0x178c47f86d8829f 0x36c42c84490c6a 0x106455a867e82a3 0x144c07b8163068e) (w 0xedc0a7858302a2 0x205c247847b1586 0x47c00c87d30316 0xc39e808f1002)) (q (w 0x204c05581531022 0x93a08fc44d021e 0x214454e834f06a2 0x3540c5832301ba) (w 0x47c3ae80d5903a 0x1f4c3f38817089a 0x54c40880030e7a 0x200408788130156))) (q (q (w 0x117c06a40dd811e 0x20043e987e7102e 0x2044001873d011e 0x43c40980ab02a6) (w 0x36c0f7881c81ab 0x5d406a875d0452 0x23c40080ab01ba 0xc39e818b0fa6)) (q (w 0x2e4a047c1531022 0x86400c40ab8cae 0x3760e4801881ab 0x3da087c0eb0185) (w 0x11a4018411f81d6 0x1b60368018829f 0x239443280e11671 0x54603287d681c3)))) (q (q (q (w 0xce23b84190065 0x1cfa0a9c2150031 0x26a20b0c33302d2 0x116c40880f507f6) (w 0x62c38e40f59006 0x63439f41638e12 0x9ac25841698312 0x125429786cd0a92)) (q (w 0x19343838a0d0b26 0xc8c160885d0c86 0x1a7c0ef86750ac6 0x19fc08b83f30b42) (w 0x1ddc0bac3490032 0x66e00b83490356 0x8042c4816514a5 0x167c23f890d002e))) (q (q (w 0x494216819b0f2a 0x1a620cdc3490356 0x6ac018801702ea 0xd2433f819b0ce2) (w 0x5d60d58348802f 0x1a7c33a85171129 0x5c35681750692 0x4b435640178cfe)) (q (w 0x106c5ac8699089a 0x5c33f84310cea 0xc433f41758356 0x19cc0ba819b8ce2) (w 0x168c348867482eb 0x1a64336801503be 0x10d400c83590836 0xe4400b8c410be2))))) (q (q (q (q (w 0x19cc0ba838d072a 0x19d200ac01706ca 0x19d20d7c6990a2e 0x11342d58699025a) (w 0x1aa400b84310836 0x5d41c88673002a 0x58a00ac19b0cfe 0x1a34018416382d2)) (q (w 0x5d615a803082d3 0xc20cdc43303a5 0x246401841bd95ca 0x74e28786888393) (w 0x68a0f0c5330dd1 0x143c55d41a383ce 0x59e19181668403 0xee2104c2f507c1))) (q (q (w 0x114018420d893a 0x83e2b183f4808b 0x3c2054c3f90151 0xb2c00c40f18b06) (w 0x6210cc561042b 0x1cc00c42218502 0x8a6142801880e7 0x6211bc27b0031)) (q (w 0x20400c407d80fa 0x20e04180188103 0x6203bc0770031 0x71c00c407180e2) (w 0x7b60f68018838f 0x620e5c1cb0031 0x144c00c407b80f6 0x846108801884a3)))) (q (q (q (w 0x6210bc2170031 0x7c40e840198426 0x73e0f881ce83a3 0xb32042c1f10109) (w 0xbd401e41f183e2 0x13c412681ce807b 0x20c1be41cf89da 0x9360408aa08427)) (q (w 0x84a12dc2151695 0x4940d580170696 0x8e43364213887a 0x26c34c81cf05ea) (w 0x84c34f8017002a 0x4dc17d84da839f 0x117434c867f026f 0x1ab431c86750ce2))) (q (q (w 0x5c0e785610b42 0xe541c680150ade 0x6ae21e81250356 0x107a0e7c2f513d5) (w 0x1de40d580170212 0x5dc1184109802e 0x10b408442138312 0x6ac0d786a88213)) (q (w 0x19fc08486ad0d3e 0x6be13f86748213 0x36c30183230ce9 0x42433882f50cfe) (w 0x1a6400a81ab0d52 0x21456980a88213 0x9441c08bad06ee 0x5c48683f3086e)))))) (q (q (q (q (q (w 0x5e2d081090356 0x2cdc538839b09a9 0x1a2c34b86ab029e 0x27141cb80cb01b2) (w 0x45c59783fb0532 0x6bc00a40858316 0x1ab200ac1ab0d52 0x19fc34c8015002e)) (q (w 0x5e53c8622802b 0x2a611082370465 0xdfa0d7c45d067d 0xc8c11642318106) (w 0x247c16d8be8845b 0x48400a4233862a 0x16c10242398246 0x1ec038801480b7))) (q (q (w 0x1ee08b822680e3 0x52102c59b0431 0x354604804b0396 0xcbc135817f042e) (w 0xc8c2b18289118a 0x35429f84ee8097 0x3ec0e381048397 0x89e47d8592820b)) (q (w 0x64057824b03a9 0x2bec114804f00aa 0x52027c00507ee 0x12340a48049005e) (w 0x1d7c3c280f904a6 0x7bc17a82f3104e 0x44407a875e805f 0x9940a94049818a)))) (q (q (q (w 0x88406a40af81aa 0xf1401b80ae81eb 0x10f40418215000a 0x1542a0837e800b) (w 0x8540a980d5015e 0xde21e82190106 0x20a4401804b0061 0x20843f580dd00ca)) (q (w 0xdc21e8083042a 0x75402488288097 0x14c10b8145048a 0xeac5c8837300aa) (w 0xdc21e8083042a 0x3fc5d1814480a7 0x5fc062802e8443 0x6b40918179028a))) (q (q (w 0x7541118245042e 0x12c02988290442 0x10f404182150faa 0x122002c005006e) (w 0x193442e8c0b01fe 0x1e140ca871d030a 0xbe1918145028e 0xd442984f30185)) (q (w 0x2a9c31d834d06c2 0x48c09082c1078a 0xc8c017810d1746 0x208441487d503be) (w 0xb5a017c43d000a 0x10f426b820b01d6 0x3ac3c28142806b 0x19440188c5066a))))) (q (q (q (q (w 0x209c5d18035103e 0x9d44148bd90b36 0x1e43ea871d002a 0x1fac017806f00fe) (w 0xbe21e80051042 0x268c07180d101cd 0x7045268ac10bb6 0xc41fd856305ea)) (q (w 0x39440f80651006 0x184436189710e0e 0x190c472885310ca 0x24b431d863f0c82) (w 0x26c14481251046 0x1401787d503be 0xbf2002c8291042 0x13742be402f85de))) (q (q (w 0x29fc1aa87f6806b 0xea40e9403784e2 0xc942998a588093 0xa340ed82ba8097) (w 0x147c22a857116c6 0x1adc47f855f081e 0x18b43198635120a 0x23d4150834f06a2)) (q (w 0xfec2698507036e 0x6ec27240538062 0xbfc28f8a2b0a3e 0x3c009801480df) (w 0x3745bd40098012 0x1b6c37582a0801f 0x6dc36386bf0b7e 0x1e613480088027)))) (q (q (q (w 0xa4403fc4ab0011 0x6162168b3481cb 0x42603680770211 0x220d6c0051021) (w 0xa3c16e409f813e 0x17bc2ea814d0ace 0x520a6c2770c4a 0x1e0088007001a)) (q (w 0x682006c07301e9 0x11744548865135e 0x54c02a80ae8023 0x1ce0d6873e80ab) (w 0x3d60a481210211 0x4865e481f9035d 0x7e20d0c3a503a5 0x445de857d0046))) (q (q (w 0x682008c45d10ca 0x11740d78bbd14ee 0x24fa011c2f510ca 0xbd40b941a185ea) (w 0x6b623b800882e7 0x24f207ec0fd0355 0x27c05941ab8106 0x7da04fc19107e2)) (q (w 0x1aac3638707155e 0x13dc06b824e8167 0xbd419181ef0252 0x38438041d38316) (w 0x7be13c874a83b7 0x1eba0b6c97b02d9 0x1cea0fbc5bb1206 0x228c59c41e983d2))))))) (q (q (q (q (q (q (w 0x122c23c800883f3 0x12dc09d84ba842f 0x17ac43286550d56 0xa9a110c5e30bd2) (w 0x1c1574245800e 0x93e003836e8497 0x3c2130c00704f9 0x1c05440f1800e)) (q (w 0x50c0748108800f 0xb9437840a9828e 0x3840938cae81d3 0x158c0e7832303f2) (w 0x200a084c2f50512 0x5cc3c041278d0a 0x24a0a3c32305ea 0x269c41c417385e6))) (q (q (w 0x50441c41f9900e 0x1b0c1ff87608283 0x18fc17882e705e6 0xc8c0ef8c0b125e) (w 0x5043ec42638512 0xf601e812a84cb 0x9de0c582f30bb1 0xdac42d84a71099)) (q (w 0xbd44c184a50c5a 0x62c01e42798062 0x3242bd814c807b 0x180c12b88e510ca) (w 0xc8c57686290c76 0xbd414481170826 0x3bc024414d8ac6 0x16dc10486550686)))) (q (q (q (w 0x4c42f185e911ca 0x118400d404985ea 0x16437183890263 0x1a4c18281c48413) (w 0x1a9c32784b9073a 0x3bc316863511ca 0xbcc16c8325063e 0x4d4472824081df)) (q (w 0x186410982730c9e 0xbd402e86310b5e 0x23a41eb820880bb 0x164209ac09110aa) (w 0x9742cb41c59292 0x10c2b5887f0b5e 0x19340df81bb019a 0x1a41c3844f149e))) (q (q (w 0x61c17981730f1a 0x3f2021c3230512 0x141c352406981da 0x118c229885b034a) (w 0x193c2488557089a 0x246c3d087470c9a 0xbcc0c3849d04ea 0x11941e588ac819b)) (q (w 0xf2419e40ed830e 0x8a07ec2f516f2 0x1a8c12a8271036e 0x6f44bf87470896) (w 0x8e01882f508ba 0x235c1aa85671311 0x1b5c22741a58c4e 0x23945e4840506aa))))) (q (q (q (q (w 0x300431380fd0c9e 0x119417982890036 0x52207ec49b092e 0x53a0ddcb1f00d2) (w 0x87437a839b088a 0xcf425d831d0276 0x117432786a316f2 0x126c24b803105ea)) (q (w 0x26c400e81208277 0x87c07182f510ca 0x70c41c412188ba 0x10d40dd41bd8e86) (w 0x6ee0ca807d042a 0x20ec03280431055 0x7d441a83a10e86 0x1d2c0dd87288413))) (q (q (w 0x82441c41bb901e 0x1d2403288308413 0x70c2b487e080cb 0x862109c4650602) (w 0xc39e4241887a 0x95e00587d684ab 0x2a212ec08f1035 0x4ba07ac18f01ea)) (q (w 0x118400d822117c2 0x2cbc17a836d09aa 0x14dc02342218316 0x18c43698c7903ce) (w 0xa24600861b11ae 0x190c0ee404789a6 0xaa419f8c790df6 0x77614484610a3a)))) (q (q (q (w 0x5643a581ef01e9 0x54439a41e7842a 0x12840c4814c82a3 0x53608b87670252) (w 0x62640784f91051 0x220a0f7c1f91041 0x63c10a80a9126e 0x10940f584228153)) (q (w 0xdc03181fe83d7 0x18342e2891b1522 0x16bc2d3864f0c76 0xa242ed81df0242) (w 0x3444d382f507f6 0x30b413c403781c6 0x260c08b81f50c5a 0x115423383fb0512))) (q (q (w 0x26ec0e040638d0a 0x73a090c28903be 0x1f4c0c581d308c2 0x73e12e88170fce) (w 0x1c0419b858f1419 0x424070844d0c9e 0x168421787d30646 0xbd42b181cf1022)) (q (w 0x42640e880104ba 0x1f4c4c184cb1039 0x9742fd85a1086e 0x2432084c1090812) (w 0x45c43041cf83e2 0xb940d4816083a7 0x6a6092829d0256 0x31406988e30ebd)))))) (q (q (q (q (q (w 0x21c40a641a98352 0x200c21881a9012e 0x25c438383af1046 0x190432188e50bd2) (w 0x45c14484130c76 0x31407441a98212 0x1dac24688e30b12 0x20a40c584310b72)) (q (w 0x42408b8289108a 0x11a074c1a9101e 0x85c0ee8429076e 0xc8420e8221089a) (w 0x31406b80c91066 0x1cbc14c8b2f0ed6 0x70c01e84310016 0x20ec42088290316))) (q (q (w 0x203c084811703ea 0x62074c1a901d2 0x88c11b81ed03aa 0x94c1278071002a) (w 0x3ba00cc00b016a 0x1d540698277022a 0x10c400587d70032 0x1f6c08481f5093a)) (q (w 0x1f7c3f087d50316 0x17205ac0e90fa2 0x1c54024805d816e 0x107401d804f018a) (w 0x2d3c4398071002a 0xc9418f84310016 0x15a427b8755089a 0x4240fa849d0daa)))) (q (q (q (w 0x1f8417a818b0fb6 0x3a43ea87d1016a 0x2d623f85848093 0x104c2b180e10c75) (w 0x5fc29a40b785ea 0xb94062874d1556 0x42423f858916ce 0x2fec0e940e9810e)) (q (w 0x1254366831b02fe 0x190c4b887071226 0x203c20983230c82 0x12404380e9086e) (w 0x2372074c109022e 0x45606280d3142a 0x5fc072c0e50309 0x2dc34e81150856))) (q (q (w 0x2de17a8109085e 0x42408b8129101d 0x45602480e9016e 0x13440a682590eb5) (w 0xfcc08a817f0302 0x3a405b8809086e 0x40205bc0490212 0x11fc05a852907e6)) (q (w 0xf7403c40b5885e 0x1e6240819302aa 0x16dc32785e3018d 0xbc226828d037e) (w 0x40443882a11842 0xfcc12b869d0996 0x1d5406987db03ea 0x2d404b82f500f2))))) (q (q (q (q (w 0x10bc3f08109095a 0x10bc03c87550302 0xbe02480b70fa2 0x208c303814d00c5) (w 0x420487d503de 0x1260848031134e 0x2d601882f508ad 0x64c05bc8f1119d)) (q (w 0x1a1422680b50eaa 0x269c06d83fb1352 0xbc02481090062 0x30b403180bc816b) (w 0xfec14489830c5a 0xbc3f08031134e 0x25a017c0b50212 0x532031c7df0f2e))) (q (q (w 0x20d441087d9037a 0x166c2d08063024a 0x4a205ac109005e 0x17404640bd822e) (w 0xc9417a856908c2 0x17624e84f7063e 0x1c5402e80c50839 0x1c400a803b009e)) (q (w 0x10c40058b4f10e6 0x84c2b48755089a 0x2f43e887db0faa 0x18c17a804903ea) (w 0x424017859b0b42 0x5343ea404f816a 0x13c0c581811046 0xbc2d0859b00c6)))) (q (q (q (w 0x4d41ed404f8212 0x186c023867911d2 0x2411083b703ba 0xc8448f82db1066) (w 0x35c06484310016 0xa645b5876b018a 0x62c2dc803d165e 0x210417a8289022e)) (q (w 0x203c3f088291076 0x7d4024804f1366 0xbe084802f0b42 0xf6217826901c9) (w 0x9942cd8ac70741 0x2441928a32808f 0x21a403787070166 0x8417a856309ee))) (q (q (w 0x141c26980630182 0x2b1c3eb859b036e 0x8c3ed87d10016 0x7d40c5849d0a2e) (w 0x4940f880470212 0x243422d4021805e 0x207a011c0970ee2 0x24343ea822d0016)) (q (w 0xbc0f88021008e 0x5b40934049824a 0x243441187d51006 0x11c01080230092) (w 0x86017812503e2 0x2c41940479076 0x12403d87e08093 0x11c01780210212))))))))) (q (q (q (q (q (q (q (q (w 0x840c48108808f 0x4940f8890d008e 0xf440f4021805e 0x5f457d8014805f) (w 0x64c3f9404787ee 0xdac0e2404f886e 0x1c8a02ec4a30a62 0x13e4118765009e)) (q (w 0x242023c369008d 0x3e407a4063892e 0xa741f5895680f7 0x1ec3aa408d8512) (w 0x114443f8a328123 0x1f1c0d0851d0c5a 0x95424e81f50436 0x6dc2b182f50042))) (q (q (w 0xed4480868e8167 0x2cc2ab828b12ba 0x9540fa84d300de 0x14cc2b182f50042) (w 0x158c0ed40b58a62 0x1daa05eca0d05ea 0x2f640f389b301fa 0x1243f0818d042a)) (q (w 0x12740dd874b1082 0x8412a889103ea 0x31e00587408183 0x326063820500c9) (w 0x1d2c02180190e55 0x7d4102859b0e8a 0x1ec3b440198042 0x1dbc422883d0086)))) (q (q (q (w 0x3240fa80190e92 0x8143ef40198042 0x6601080190e6a 0x46c38385bf0119) (w 0x10c2218a0d0232 0x7d43a2874b018e 0x1ee17a802104aa 0x35402a85410461)) (q (w 0x86405e802d0106 0x30400c807b042a 0x24203dc0211122 0x1cd42b182150f32) (w 0x30400c807b0fc2 0x1d6a00cc0211122 0x9045d280a91636 0x1cec3e8849d0646))) (q (q (w 0x9544488019101e 0xc7437640198042 0x185439c86b30d76 0xbcc2d180ad0512) (w 0x134c3b587e1030e 0x211433081b70a0e 0x20ec42080491366 0x125c24d849d0e96)) (q (w 0x1ee010825503ea 0x1d242cd81f10ac1 0x19843b140918042 0x2a601088390412) (w 0x29042c4848d0ec1 0x19340b9808d05ca 0x46431d885d11ca 0x2e14221892d06da))))) (q (q (q (q (w 0x8412a82890092 0x2362cd801903be 0x1ebc198848d04c5 0x2b626b820b03ee) (w 0xffc32781870c01 0x4c472831d0ed6 0x17b430a82e1171e 0x166c0468507015a)) (q (w 0x8444880910152 0x1c9a009c01900f6 0x9d408687690a02 0x19410584430086) (w 0x2a40098845107a 0x24403d825503ea 0x4e01088910032 0x314034803b01dd))) (q (q (w 0x3342e387151242 0x19843aa819b030e 0x7d43f087db02a2 0x224400c809100f6) (w 0x1f7c01082550026 0x8ac3a540138026 0x20ea021c0210e86 0x183400f40658282)) (q (w 0x15cc262823d0d76 0x1240db85070b32 0x1940ef822b1082 0x84448825505ea) (w 0x47443d401f8ade 0x2cc1b685b1051a 0x212c40580b511b6 0x158c037820f161a)))) (q (q (q (w 0x8412a82f5093a 0x1f8428387e509a6 0x1314327868f0e02 0xbd43ec81510a0e) (w 0x844488013003e 0x14bc12140138032 0x1b142cb888b0e32 0x190c32687070c2a)) (q (w 0x24b45d2880d10ba 0x203c24e83230456 0x1f440ef828904aa 0x6400988070042) (w 0x16840cb803c8027 0x1d3406283988033 0x8423f82c516ce 0x384522401f8b42))) (q (q (w 0x91c17a85630a5e 0xc8c34e801f012e 0x96c3a5800b07e6 0x84039842f0b42) (w 0x7c00c81ce803f 0x7e010801300e6 0x1cc00f80190e69 0x10200cc0210026)) (q (w 0x158c226894b092a 0x7e1448323028e 0x25c2b083f3101e 0x10ec12d840703be) (w 0x64403873b0fa2 0x8400980730b42 0x11141a6814e8027 0xda40b186f5049a)))))) (q (q (q (q (q (w 0x11740b48045149a 0xbd43a281f500e6 0x8412a80130062 0x3442ed86e48033) (w 0x7044ab8289118a 0x168421b84cb0e6a 0x1d0c1fd81f50032 0x954009803105ea)) (q (w 0x106010874b0042 0x1a3c06880e303d5 0x10c24e82cf043e 0x1d043a183fb08ba) (w 0x4c018874b0082 0x73c039802104aa 0x1882020c0210082 0x1cd40e0872b0706))) (q (q (w 0x5ac265838b097e 0x642d083f3086e 0xc400084090e96 0x135c01082550026) (w 0x300404e40198082 0x266c0d740438cf6 0xc41a7851d029e 0x211c11780428093)) (q (w 0x7434786a30a46 0x6dc1fd845d0092 0x643a280530a0e 0x954009803105ea) (w 0x840fa87430082 0x1040e780728083 0x4ea00cc0210032 0x227c41987e1059e)))) (q (q (q (w 0x5140bf810d008a 0x7d421e80830292 0x31400c821507f6 0x954018845d043e) (w 0x1f6a020c0130042 0x1174020884109b6 0x954009803105ea 0x99441d40418042)) (q (w 0x8412a80130002 0x29344b781ea80a7 0xbd41fd87e1093a 0x117410f80e301a2) (w 0x4c01082550062 0xda032c04100a6 0x14c03281471082 0x1174020821f03ea))) (q (q (w 0x4c01082550062 0x8412a8019000a 0x20ec26d87d8806f 0xbd400c800508ba) (w 0x8412a80130062 0x6341178ab08083 0x1141b6878b043e 0x158c0b4849d00ba)) (q (w 0xbd422e83fb03ea 0x6400280490062 0x8412a8013006e 0x31407a872c808b) (w 0x10f4018845d043e 0x4c00c8005042a 0x112032c02104aa 0x19424e8a4d0dfa))))) (q (q (q (q (w 0x1417a845d0082 0x95400980310032 0x1f9402140418042 0x141c4238523045e) (w 0x87c34786a300a6 0x7d402081b7003a 0x124018845d07f6 0x4c01b8019000a)) (q (w 0x96a00ec02104aa 0xde00c801d00a6 0x344071846701cd 0xa2409081470bb6) (w 0x17400e801904b6 0x4c018856307f6 0x22020c02104aa 0xdc42428043912e))) (q (q (w 0x1d54022c19d08de 0xc421d8041097e 0xdc01082550026 0x6400e85a107e6) (w 0x1324022876a8083 0x4c1fd80310fc2 0xfcc21d802104aa 0x11600c801d0b42)) (q (w 0x1043ed81df003d 0xdc5ec83f3008a 0x8412a80130062 0x6400e825b0b42) (w 0xddc39283728027 0x7624481ac8033 0x52a00fc46109b1 0x10042b284470806)))) (q (q (q (w 0x14ea010c85b092e 0x13f45ba403784ce 0x11663086c88083 0x7a024c0130555) (w 0x3cc0614053877e 0xe7c10040658026 0x1be63084fe80d3 0x2fd203dc013050d)) (q (w 0x4c007408d90ba 0x5403b80ae801f 0x246009810280ef 0xcdc32685511199) (w 0x2760c382fb1312 0x4da054c111140d 0x42056c03108ba 0x2ba43a386a304e2))) (q (q (w 0x2ce17d818708ba 0xfec28480df0819 0x42a05ac03108ba 0x1a2c47f86570df2) (w 0x18c22e84bb016a 0x2d60c3803105f6 0x1a8c32b86010021 0x2cc24d80b50d56)) (q (w 0x46018818705f6 0x12dc25d849900d1 0x253c27740699546 0xf6414b40b390ca) (w 0x7ec5ba8a69002e 0x18ec351870112c2 0x268424f80b30c9e 0xc8c17582f903fa))))))) (q (q (q (q (q (q (w 0x158c06e818b13d6 0x1a42ba40178026 0xfbc35586fb0e0e 0x62c2b189eb05f2) (w 0x1cec5d280b080d3 0xc412a40b38026 0x72a05ac00b0166 0x2f600980dd0106)) (q (w 0x4e42ca88c700dd 0x2c4001880f017a 0x2c3e8873b1252 0x2f4058406f8026) (w 0x1cd2058c01304a2 0x954058874b015a 0x63c11c81428163 0x4c04d843d0222))) (q (q (w 0x2104008876a817b 0x1d52008c0bd015a 0x12743cc85c70152 0x73400887e10ac6) (w 0x135c21e809b0006 0x2d403780b103ea 0x2b43a540118026 0x1bc008873504aa)) (q (w 0x145c1714011816a 0x2c403880d04ba 0x2a6018825c80df 0x23043ef406f80de) (w 0x1be008800b00de 0x2c600981f30175 0x2f600585ad101d 0x11746588817002d)))) (q (q (q (w 0x274c06280c2802f 0x5c40e811707f6 0x2f422e80dd04a2 0x1a200bc0130316) (w 0x1a622e8cb1102e 0x210441d80851039 0x135c05e801700d2 0xc9416a8558802f)) (q (w 0x32c10682f909f6 0x15a40b481fd1772 0x62c2b1849d02ea 0x1f84034c01307f6) (w 0x1f6c3ec819f0fa6 0x7d400580170fa2 0x46037856f0022 0x5e03580750029))) (q (q (w 0x214288878f14e9 0x1ae22e81df022e 0x2c39d89291695 0x4400588030026) (w 0x1d600980c280df 0xc52042c01301ed 0x4c07540bd8026 0x30e00980f28183)) (q (w 0x592063c01301f5 0x4c08340c98026 0x3460098928819b 0xa92069c0131255) (w 0x4c12240d78026 0x37e00982ac81b7 0x92a013c013004d 0x4c15840e18026))))) (q (q (q (q (w 0x39600982b281c7 0xc3a073c01305ad 0x4c18840e98026 0x2ee00980ba81d7) (w 0xd6a077c0130655 0x4c35c40f38026 0x3de009829481eb 0xe4a07cc013071d)) (q (w 0x4c04d40fb8026 0x3f600981108137 0xeb207fc01301fd 0x4c07841038026) (w 0x41e009825081e3 0x47a06ec01301b9 0x4c0e341098026 0x43e009810e8217))) (q (q (w 0x412088c0130465 0x4c00641058026 0x4e0098c1a801b 0x15403983f30be9) (w 0x854087807700da 0x1cfa02ac0dd0022 0x1560088055034e 0x28f203bc01100e5)) (q (w 0x1dc087c4390136 0x64c44b8bbe80ef 0xa429d411582aa 0x5fc5238709112e) (w 0xcd44f5826b04ea 0x45439581e905f6 0x1d2c00583f30a4e 0x1dc39f88930b42)))) (q (q (q (w 0x2d4037801100aa 0x5406081428053 0x1560bc80e30472 0x75c4df808102c5) (w 0xc8c06a821100ae 0x41c0588829000e 0x1e08b812501ba 0x325445489a30689)) (q (w 0xb0402e836d0c76 0x45c191856300be 0x1c41481df07f6 0x7d426b815f0ebe) (w 0x4440188211046 0x200c05488110016 0x1e01480110016 0x3e005800f1019))) (q (q (w 0x217c191826b1601 0x6040078807101e 0x23c25a81170002 0x6005815701d2) (w 0x325445481c90689 0x1914160836d0c76 0x69c003400f822e 0x15240bf844080bf)) (q (w 0x296424a852f0d9a 0xb043218707141a 0x20042d081df022e 0x1be1f98323100e) (w 0x10a007c1df001d 0x10dc2d0819302aa 0x1b341b8807e80ef 0x10dc2d083f302fe)))))) (q (q (q (q (q (w 0xf0c1e0875c80ff 0x13a03bc07f00ee 0x3c2508133089a 0x17418b87670c76) (w 0x45c1fd815f0582 0x158c19181df00ee 0x1d9c0f18762809f 0x149c027881502be)) (q (w 0x7d400584d700de 0xa400380010022 0x225c536400180be 0x57c3b5819302e2) (w 0x10dc40e880f0a4e 0x400583f30b42 0x10a000c0070052 0x26a2003c19302e2))) (q (q (w 0x1a014c7551442 0x23c405b83f3090a 0xa43ea81930b42 0x1f4c3ef810f07f6) (w 0x1f5400587d11182 0x43f080110002 0x1e14180068003 0x2e06282e50109)) (q (w 0x254085835f0071 0x340c781950472 0x20c0d58055028a 0x52006c0ff0866) (w 0x262008c0c3019a 0xa605380a500b2 0x9b400a83d51491 0x4fc06280c1018e)))) (q (q (q (w 0xe6114807d032a 0x12e419d80a3025d 0x1fb443a864d0bc2 0xe12021c18b0646) (w 0x7ec4fc86a304de 0x29a45e2404f8316 0x190c43f85c10676 0x105406581130cae)) (q (w 0x214402186ab0d42 0x62c19184b70bba 0x89c334850a8087 0xf6456c821d0cce) (w 0x27ac17c82eb009e 0xc8c0c589a10ac6 0x19a021c043093e 0x170a027c3030112))) (q (q (w 0x78446b8a8914a2 0x3ea02cc4d30ac6 0x10c405e80850822 0x1cf412e818b020e) (w 0xfc455c405f8006 0x64411483f7079e 0x1c4021871b00cf 0xbac17c80ef00b2)) (q (w 0x7f44f5849f05ca 0x17c400845d1342 0x205c3f381070646 0x974001873d0316) (w 0x1f4c00088151026 0x195c04987d28087 0xf0c2328a4d0df6 0x2044021825d0eba))))) (q (q (q (q (w 0x1cac2ca87348087 0x1840da405981ee 0x17e39f871d02c6 0xadc02f852f07a5) (w 0x77c191881f0a0e 0x147411240618002 0x264c4f582b7070e 0xc8c283856305f6)) (q (w 0x77c15e406f83be 0x2044013873c80ef 0xe00080430006 0x2244021c1070b15) (w 0xaa03ec0a901ee 0x41c001807d0ee2 0x10c28b889080fb 0x2a403e8157100e))) (q (q (w 0x1dc43ef40438006 0x10c3e88043020e 0xf7c09e40438152 0x35c11b82170682) (w 0x405e80e101f6 0x119407a872a80fb 0x345a9872a80ff 0x1274506870110ca)) (q (w 0x15bc03e807f0006 0x2e43a1400d820e 0x283400684350e82 0x10c0008003093a) (w 0x41c218807c801b 0xc13f800c80fb 0x2f3c1d5400d8086 0x1d4073810b021a)))) (q (q (q (w 0x1d6000808301fa 0x1d6a03fc0ad0e75 0x10f403a4089815a 0x251c03f8089020e) (w 0x127450687990e06 0xa03ac0030ac6 0x10c006807504fe 0x15bc03e84f4801b)) (q (w 0x10c0018563093a 0x63c02a4075801a 0x1cd43aa8055887a 0x24e24e85630f32) (w 0x1f443ec819f00d1 0x24c034c56f0fb6 0x3403a8003020e 0x14ac0e8400d8086))) (q (q (w 0x12dc2a8895e8087 0x14c417b802512d2 0x1dc56d83870a66 0x61c19181df0a0e) (w 0x12dc01086a0804b 0x8624e8669076a 0x2b1a03ac4751975 0x1d0403bc59b0136)) (q (w 0x1dc39540958002 0x32401985888133 0x442cd87710067 0x9439a40a38002) (w 0x26403b87450e86 0x127421880950092 0x3400180f703ea 0x11342cd88d8804b)))))))) (q (q (q (q (q (q (w 0x45c096802b02ce 0x161c02180908057 0x107400e83df01e2 0x4200ec00101be) (w 0x166c3b8801d0066 0x4218802b0fbe 0x460068003004a 0x742012c09b0109)) (q (w 0x3ac012824901be 0x9600080ff0862 0x11c15c402b8e6a 0x134c28380bd13ee) (w 0x1d043a180590e12 0x40868431004a 0xc8c38186e70d82 0x12740158139141a))) (q (q (w 0x442b7800d0006 0x7f40298a4e8057 0x8445040338ac6 0x236c30f85f3003e) (w 0x241db8033063e 0x247c16d886908da 0x1f6c3ec8159017a 0x158c0fa84f50fae)) (q (w 0x12740c5807504fe 0xac00184310002 0x1f42008c011001a 0x2a440380b30a2e) (w 0x10f407e80448043 0x4e403f80890136 0xae2b1849d0f32 0x8401580d30125)))) (q (q (q (w 0x36001800d0022 0x34001827f00d1 0x3600880030042 0xc4c02f80c3008d) (w 0x41c28381df003a 0x207c19180230862 0x166c002882100e6 0x400688270006)) (q (w 0xb02008c00d0faa 0x217443f829f0082 0xc0068073022e 0x2c095401d8646) (w 0xc0398117066e 0x582005c00d0646 0x14083800b00fa 0x178432680030ade))) (q (q (w 0x158c0068821003a 0x584097400b8022 0x1841bf811100ae 0xc4c21883f706d2) (w 0x2c0ef850700be 0xc8c24a801d0bc2 0x1cc40f8767022e 0xc0088563000a)) (q (w 0x1f54000800d1042 0x2b3c16f4005801a 0xc441187eb017e 0x14401800307f6) (w 0x2e000800d103e 0x158c1fd8b9f1701 0x45c00288030062 0x46001800d00e6))))) (q (q (q (q (w 0x2c02581e50585 0x1a0411d8011051e 0xc8c02e864d0dde 0x2084269801d0ece) (w 0x207c1fd8073022e 0x1440180310ac6 0x1f540008003001a 0x44094003801a)) (q (w 0x16240648b66800b 0x1f8c4b6800b88fe 0x400188310b3e 0x1d0404d8bd8801b) (w 0x4600080030b42 0x1d8200ec1070ac1 0x1e40bf864d13aa 0x77c160802f10ba))) (q (q (w 0x1684256842f003a 0x45c191882b0006 0x69a010c0010022 0x20141fd805d001e) (w 0x1fbc00183230042 0x444158563105a 0x1f5c000800d000a 0x23c04b40058002)) (q (w 0x1a006c003095a 0xc2d0843707e6 0xf0c59e8800800f 0x1f4c2d0801d085e) (w 0x1ba007c75d0006 0x3c00184ad0302 0x1400680070eba 0x1f4c40a88170fce)))) (q (q (q (w 0x57462c400784aa 0x198c2d781b90406 0x1802006c61f0c3a 0xa007c2071272) (w 0x28c5b34011834e 0x14bc168401d885e 0x7404382470ac6 0x34c3a185070d3a)) (q (w 0x1448683f3004a 0x400880030b42 0x642978292803b 0x5ac2b1838b05a2) (w 0x1d0c1a980310a0e 0xfcc04d80d301a2 0x1c002890d086e 0x400880030b42))) (q (q (w 0x297c055401d803a 0x2dd438f87070ec6 0x24c446840218646 0x6642268715149a) (w 0x8452e803d0202 0x21c12385630a5e 0xfcc03d869d0016 0x442d08005121a)) (q (w 0x4001842f003a 0x60447e88c28043 0x77c15e81170646 0x230407284b50a0e) (w 0x1c00280870742 0xfcc010801d0022 0xdc59440058006 0xe2c00c83b30526)))))) (q (q (q (w 0xfcc002856f02d6 0x8400185a1086e 0x42c05740038002 0x126c1b580ec800b) (w 0x195c0bd8604800f 0x13c028868106aa 0x189c2d980cf0a12 0xfec00d870f0712)) (q (w 0x61c17d806308ba 0xfdc1a683ce8023 0x20c0ca80390452 0x219401a8bbc8033) (w 0xdb40d184270d1e 0x11741fd84d30236 0x97c009877e803b 0x147449183d90d46))) (w 0x13446b801f0bfe 0xc840c582f9077e 0x43 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,127),(2,828737107220537384),(3,4612149942521160130589),(4,14631420108),(5,1153060607929000121),(6,17879000296429769798303904364893020337162874953580063307743238),(7,31435797754967773239549960),(8,11419163618633562418109452420910167938042979033094),(9,1315075283132653589),(10,9798992004),(11,9799082121),(12,455608181404296498119662960669),(13,309515538777373061912037949457),(14,2535556246633507596809622797082631),(15,123315045764145496264917058),(16,6277751591327273896101960017666663027162500476343094324936721),(18,14295441449),(19,1026874047126118425),(20,45199228305374108293393178723526778892),(22,11073994836),(24,8322211925),(31,2535563673064448460006931931799569),(38,1751958533391704108),(42,12349317273),(45,89464347790445215167488007),(49,4612122917624860868640),(50,117110337732755),(51,8412670147053952761896),(53,20771297059783058041876378299083857945),(54,84121834545192),(56,9799016488),(62,138552760573992),(64,9731907624),(65,10268778536),(67,16913277052),(69,9445746394416463192209),(70,124825649627337668176429078),(77,1515673),(78,4612122901679794602013),(79,8043717261627418091656),(80,14056905430107952029764),(84,1015893),(87,828752500517552168),(93,12617973924),(94,14295474325),(109,16980091054),(117,14295531673),(121,120960776315027),(124,117110606168211),(126,10537345173),(129,102815344337044),(130,846777895284154408),(131,1515560),(132,103366442295443),(152,37782658542151550118395921),(169,828753601908244520),(173,257503921063106825663432237064),(174,1459212463857246217),(175,391859900516638745),(176,123155772538913),(181,77380550641293841391059148),(187,1441220603255398417),(210,170158797699029966205144363584085859598365),(216,4612140932570307436576),(246,96218475716648),(250,67),(284,10268893316),(291,9445868003702574022860),(298,704536),(301,15100747816),(303,29319845686869884097708052),(304,12483698833),(332,562982392705581078),(365,986407079945412756),(393,31435871731111196889522201),(426,1819512527802261548),(478,1765480330611507246),(479,1842040974185308206),(498,932341890627543180),(574,31433842382079911780335633),(740,84122774044798),(741,3318031),(742,3350799),(743,3481873),(744,3547409),(746,1769972931565568044),(775,255044968012293734397450125334),(779,32039854998555396720312336),(785,32038674262801896899411984),(801,3547447),(811,3547457),(812,3252549),(823,14610298737421724516418),(846,15101239501),(858,3449189),(891,126035128867289459990233148),(902,124825465155388385798840342),(964,262470492037476332790507159556),(1018,13208364209366676987945),(1036,29319919527919614859599897),(1065,3416421),(1075,37782916796576829731733536),(1124,6789108968389319229576),(1131,262470492037476332793191841836),(1158,1843384),(1167,972894631258988692),(1169,12987070831176427241489),(1238,1445724207111176252),(1247,18740379517029239962648584),(1250,309514329408786528776199782420),(1261,2213825479221123923976),(1399,37782510810560876977037334),(1431,4612122917624860639254),(1488,1396163716931960851),(1494,131406136737988),(1580,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x8e24d83d70c1d 0x193c4ed815d0ded 0x147c0bb82730cb2 0x8409888d70cde) (w 0x13a2010c3210316 0x214c0098029074e 0x1aac351825f0ba2 0x17fc28e892307b2)) (q (w 0x13446b801f0b96 0xbe419683bf06aa 0x13a2009c3210316 0x5742578029047e) (w 0x276c38688530b9e 0x1964326864f0ca6 0x173428f817704e6 0x118400f88d70cde))) (q (q (w 0x8c01f832109a6 0x5da00fc1170316 0x6c46b851f135a 0x8c0108013003e) (w 0x45c269803f0642 0xe6c050401f8316 0x8628e88670afa 0x69430b851f10cd)) (q (w 0x188a011c46505f6 0x1ad419e84e9046a 0xe6c37d86f50cae 0x8c28e88670afa) (w 0x2bbc190846505f6 0x1c5978299003e 0x1e2200fc11709a6 0xfc009801d0036)))) (q (q (q (w 0x36414c8b2f09a6 0x62c08b89c50196 0xfec22e88190936 0x102401680ea8027) (w 0x3f4464401b8006 0x4400c87288047 0x46011876b000e 0x172400a803b00da)) (q (w 0x210408381050212 0x20cc054883b09a6 0x96c414801b101e 0x4200ac0010006) (w 0x742698841020e 0x20cc054801505ca 0x20a400d880f0106 0x4001883b04b6))) (q (q (w 0x8e409180048023 0x41c12a80830022 0xc3a587e103ea 0x2ec0f680da800b) (w 0x19403880af02a6 0x460018845020e 0x20a43b58161003d 0x4940fa890d00fa)) (q (w 0x143f0883b1082 0x20cc01680110ade 0xc083880f103a 0x5605480118002) (w 0x1dac394808100cd 0x7d440e815f0026 0x210400a80110812 0x1f8441d80051066))))) (q (q (q (q (w 0x20a2002c0030002 0x41c008c003121a 0x76404e4005800a 0x1d2a009c0050642) (w 0x203c0028003004a 0x5bc07c40158006 0x2400b83e501e6 0xfdc16d891f013e)) (q (w 0x2f408182610322 0x15c0ad8728802f 0xda41ef837f002e 0x77c189818b0012) (w 0x20ec16d891f0a0e 0xb441980bd0862 0x1400a8027022e 0x11f2004c0010006))) (q (q (w 0x23200bc00504ea 0xc8418e85d5077a 0x4bc4df800f0bc2 0x1ca41fb837f00ae) (w 0xc4c1b4836b002e 0x10c441d850703be 0x45c004876b0306 0x20cc4208015004e)) (q (w 0x1f8400080050006 0x16c00640098006 0x152c147832104d6 0x14745d082bf0582) (w 0x138c32181b30a36 0x1b1c30586b118b2 0x2eb43fa808d069a 0x1a7404382470a5e)))) (q (q (q (w 0x141c26981df0016 0x45c00885a11076 0x1ff442080150fc2 0x20741f9842d1066) (w 0x400280091052 0x26001880f0006 0x840d2400b8812 0x11740d88013000e)) (q (w 0x61c01882fb00c6 0x152003c0050012 0x1c3a5876b0136 0x1ff442080a900d6) (w 0x207441d88330a0e 0x400480050006 0x1e00188290fc2 0x20ca006c0031039))) (q (q (w 0x1ca2007c0030002 0x57c00b876b0116 0x26c0b5874b022e 0x2a42b78437121a) (w 0x3c28381df001a 0x2400180070b42 0x20ec00280010016 0xc3f040018006)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h79 h100 h116 h120 h122 h123 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753081 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4114 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1011 u28 28),(R u57 Z2076 57),Z3491⟩,⟨(R u100 Z186 100),(R u120 Z1221 120),Z2368,Z3707⟩,⟨Z502,Z1519,(R Z2616 u59 59),Z3882⟩,⟨(R u32 Z789 32),(R (R u100 Z1870 100) u116 116),Z3200,(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4134 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2169 u122 122),Z3540⟩,⟨Z353,(R (R Z1314 u28 28) u58 58),Z2394,Z3758⟩,⟨(R u79 Z539 79),(R u32 Z1558 32),(R Z2776 u56 56),(R Z3911 u115 115)⟩,⟨(R Z829 u96 96),(R u37 Z1909 37),(R u124 (R u120 Z3307 120) 124),Z4021⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4160 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u37 Z2278 37),Z3578⟩,⟨(R u65 Z437 65),(R (R Z1366 u28 28) u59 59),Z2476,Z3787⟩,⟨Z613,(R u37 (R u1 Z1666 1) 37),(R u120 Z2905 120),Z3932⟩,⟨Z904,(R u37 Z1970 37),Z3341,Z4042⟩⟩,⟨⟨Z158,(R u21 Z1144 21),Z2343,Z3639⟩,⟨Z478,(R u85 Z1481 85),Z2560,Z3837⟩,⟨Z693,(R u100 Z1754 100),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z3953⟩,⟨Z946,(R u100 Z2044 100),Z3432,(R (R Z4064 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1026,Z2117,Z3506⟩,⟨Z261,(R u57 Z1239 57),Z2372,Z3713⟩,⟨Z506,Z1533,(R (R (R Z2668 u36 36) u56 56) u60 60),Z3895⟩,⟨(R u32 Z794 32),(R u37 (R Z1888 u5 5) 37),(R (R Z3207 u122 122) u125 125),Z4001⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4140 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),(R (R Z2195 u44 44) u59 59),Z3559⟩,⟨Z396,Z1331,(R u79 Z2412 79),Z3763⟩,⟨(R Z586 u28 28),Z1571,(R u120 Z2793 120),(R Z3917 u127 127)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),Z3321,Z4026⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1107 85),(R u101 Z2304 101),Z3608⟩,⟨Z462,(R u124 Z1436 124),Z2483,Z3795⟩,⟨Z617,(R u101 (R u65 Z1692 65) 101),(R u120 (R Z2910 u116 116) 120),Z3938⟩,⟨Z924,(R u101 Z1987 101),Z3359,Z4048⟩⟩,⟨⟨Z173,(R u85 Z1169 85),Z2347,Z3651⟩,⟨Z486,(R u32 Z1503 32),(R Z2566 u58 58),Z3861⟩,⟨Z708,Z1765,(R u57 Z3117 57),Z3959⟩,⟨Z957,(R u120 (R u100 Z2049 100) 120),Z3437,(R Z4084 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u116 116),(R (R Z2141 u44 44) u58 58),Z3512⟩,⟨Z288,(R u57 Z1251 57),Z2376,Z3719⟩,⟨Z516,Z1545,(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨(R u79 Z805 79),(R u101 Z1894 101),(R (R Z3232 u59 59) u64 64),Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u124 (R u100 Z2263 100) 124),Z3566⟩,⟨Z403,(R (R Z1339 u89 89) u122 122),Z2439,Z3775⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 Z1620 32),Z2823,Z3922⟩,⟨Z894,(R u101 Z1936 101),Z3326,Z4032⟩⟩,⟨⟨(R u65 Z128 65),Z1129,Z2332,Z3616⟩,⟨Z469,(R u21 Z1452 21),Z2487,Z3817⟩,⟨(R (R Z644 u5 5) u15 15),Z1732,(R u57 Z2925 57),Z3943⟩,⟨Z932,(R u101 Z1998 101),Z3399,(R Z4054 u91 91)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1193 32),Z2356,Z3666⟩,⟨Z492,(R u32 Z1511 32),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3874⟩,⟨Z718,(R u100 Z1798 100),Z3166,Z3983⟩,⟨Z989,(R u120 Z2053 120),Z3445,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4128 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1041 u116 116),Z2161,Z3521⟩,⟨(R (R Z326 u5 5) u15 15),Z1305,Z2385,Z3733⟩,⟨Z528,(R Z1550 u96 96),(R u101 (R u85 Z2742 85) 101),Z3907⟩,⟨(R u79 Z812 79),Z1905,(R Z3237 u59 59),(R Z4016 u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4152 u115 115),Z87,Z87⟩,(R u21 Z1079 21),(R u100 Z2267 100),Z3572⟩,⟨(R u1 Z408 1),Z1358,(R (R Z2460 u44 44) u64 64),Z3782⟩,⟨Z605,(R (R u32 Z1630 32) u64 64),(R u120 Z2842 120),Z3927⟩,⟨Z899,(R u37 Z1959 37),Z3333,Z4037⟩⟩,⟨⟨Z146,(R u21 Z1140 21),Z2339,Z3620⟩,⟨Z474,(R u21 Z1462 21),Z2547,Z3825⟩,⟨Z671,(R u100 Z1750 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3948⟩,⟨Z941,Z2026,Z3412,(R (R Z4058 u91 91) u115 115)⟩⟩,⟨⟨(R u100 Z182 100),Z1214,Z2362,Z3690⟩,⟨Z498,(R u32 Z1515 32),Z2604,Z3878⟩,⟨(R u79 Z756 79),(R u100 Z1866 100),(R (R Z3181 u58 58) u64 64),Z3991⟩,⟨Z999,(R u120 Z2057 120),Z3454,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1013 u28 28),(R u57 Z2080 57),Z3495⟩,⟨(R u100 Z187 100),(R u120 Z1224 120),Z2369,Z3708⟩,⟨Z503,Z1520,(R Z2618 u59 59),Z3883⟩,⟨Z790,(R u37 Z1873 37),Z3204,(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),Z3545⟩,⟨Z372,Z1325,Z2399,Z3759⟩,⟨(R u79 Z543 79),(R u32 Z1560 32),(R Z2777 u56 56),Z3912⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),Z3317,Z4023⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4161 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u37 Z2287 37),Z3579⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1367 u59 59),Z2477,Z3789⟩,⟨Z614,(R u37 (R u1 Z1672 1) 37),(R u120 (R Z2906 u116 116) 120),(R Z3933 u115 115)⟩,⟨Z906,(R u37 Z1972 37),Z3351,(R Z4043 u115 115)⟩⟩,⟨⟨(R Z163 u36 36),Z1154,Z2344,Z3641⟩,⟨Z479,(R (R Z1496 u89 89) u125 125),(R Z2562 u58 58),Z3840⟩,⟨Z694,Z1755,(R u57 Z3106 57),(R Z3954 u115 115)⟩,⟨Z953,(R u120 Z2045 120),Z3433,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z2135,Z3508⟩,⟨Z262,(R u57 Z1242 57),Z2373,Z3715⟩,⟨Z507,Z1536,(R (R (R Z2672 u36 36) u56 56) u60 60),Z3896⟩,⟨(R u32 Z796 32),(R u101 Z1889 101),(R (R Z3209 u122 122) u125 125),Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4141 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R Z2196 u59 59),Z3560⟩,⟨Z400,(R (R Z1336 u89 89) u122 122),(R u79 Z2417 79),Z3764⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1579 u15 15),(R u120 Z2794 120),Z3918⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z3322,(R Z4027 u115 115)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1108 85),(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨Z463,(R u124 Z1440 124),Z2484,Z3800⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 (R u65 Z1698 65) 101),(R u120 (R Z2911 u116 116) 120),(R Z3939 u127 127)⟩,⟨Z925,(R u101 Z1995 101),Z3388,(R Z4049 u127 127)⟩⟩,⟨⟨(R u100 Z174 100),Z1182,Z2348,Z3661⟩,⟨Z488,(R u32 Z1504 32),(R Z2567 u58 58),Z3866⟩,⟨Z709,Z1782,(R u57 Z3118 57),(R Z3960 u127 127)⟩,⟨Z959,(R u100 Z2050 100),Z3439,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4125 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1038 u116 116),(R Z2142 u58 58),Z3515⟩,⟨(R Z296 u69 69),Z1256,Z2379,Z3721⟩,⟨Z520,Z1546,(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R u79 Z807 79),(R u101 Z1895 101),(R (R Z3233 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2264 100),Z3568⟩,⟨Z404,(R Z1340 u122 122),Z2444,Z3776⟩,⟨Z599,(R u32 (R Z1627 u28 28) 32),Z2824,Z3923⟩,⟨Z896,(R u101 Z1937 101),Z3327,(R Z4033 u127 127)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1130 21),Z2333,Z3617⟩,⟨Z471,(R u21 Z1456 21),(R u57 Z2490 57),Z3820⟩,⟨(R u79 Z645 79),(R Z1734 u36 36),(R u57 Z2926 57),Z3944⟩,⟨Z933,Z2009,Z3401,(R (R Z4055 u91 91) u107 107)⟩⟩,⟨⟨Z178,(R u32 Z1196 32),Z2358,Z3668⟩,⟨Z495,(R u32 Z1512 32),(R (R Z2593 u116 116) u122 122),Z3875⟩,⟨Z719,(R (R Z1817 u107 107) u115 115),Z3178,Z3984⟩,⟨Z990,(R u120 (R u100 Z2054 100) 120),Z3447,(R Z4089 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4131 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R (R Z2164 u105 105) u122 122),Z3522⟩,⟨(R u79 Z331 79),(R (R Z1310 u28 28) u58 58),Z2387,Z3746⟩,⟨Z532,Z1553,Z2753,(R Z3908 u107 107)⟩,⟨Z814,(R u37 Z1906 37),(R u124 (R u120 Z3301 120) 124),Z4017⟩⟩,⟨⟨⟨Z88,(R (R Z4153 u115 115) u127 127),Z88,Z88⟩,(R u21 Z1080 21),(R u124 Z2268 124),Z3574⟩,⟨(R u1 Z417 1),(R (R Z1363 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3783⟩,⟨Z608,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2858 u115 115) u127 127),Z3929⟩,⟨Z901,(R u37 Z1960 37),Z3334,Z4039⟩⟩,⟨⟨Z149,(R u21 Z1141 21),Z2340,Z3632⟩,⟨Z475,(R u21 Z1467 21),Z2548,Z3830⟩,⟨Z681,(R u100 Z1751 100),(R u124 (R u123 Z3084 123) 124),Z3950⟩,⟨Z943,(R (R Z2034 u36 36) u56 56),Z3424,(R Z4059 u91 91)⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z1215 120),Z2365,Z3691⟩,⟨Z499,(R u32 Z1516 32),Z2606,Z3879⟩,⟨(R u79 Z772 79),(R (R u100 Z1867 100) u116 116),(R Z3183 u58 58),Z3992⟩,⟨Z1002,(R u57 Z2067 57),Z3456,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1014 u28 28),(R u57 Z2083 57),Z3500⟩,⟨Z188,(R u120 Z1227 120),Z2370,Z3710⟩,⟨Z504,Z1525,(R Z2620 u59 59),Z3885⟩,⟨(R u32 Z791 32),(R u37 Z1875 37),(R (R Z3205 u122 122) u125 125),Z3999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),(R (R Z2193 u44 44) u59 59),Z3546⟩,⟨Z377,Z1326,(R Z2404 u15 15),Z3760⟩,⟨Z565,(R u32 Z1562 32),(R u120 Z2790 120),Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),Z3318,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4167 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u37 Z2296 37),Z3591⟩,⟨Z459,Z1434,Z2481,Z3791⟩,⟨Z615,(R u37 (R u1 Z1677 1) 37),(R u120 (R Z2907 u116 116) 120),Z3934⟩,⟨Z920,(R u101 Z1985 101),Z3352,Z4044⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1156 85),Z2345,Z3644⟩,⟨Z480,Z1500,(R Z2563 u58 58),Z3841⟩,⟨Z697,Z1758,(R u57 Z3111 57),Z3955⟩,⟨Z954,(R u120 Z2047 120),Z3434,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1029,(R (R Z2138 u44 44) u58 58),Z3509⟩,⟨Z284,(R u57 Z1245 57),Z2374,Z3716⟩,⟨Z512,Z1543,Z2700,Z3898⟩,⟨(R u32 Z797 32),(R u101 Z1890 101),(R Z3210 u122 122),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4142,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u100 Z2260 100),Z3563⟩,⟨Z401,(R (R Z1337 u89 89) u122 122),Z2435,Z3773⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1608 32),Z2804,Z3920⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z3323,Z4028⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1109 85),Z2329,Z3614⟩,⟨Z465,(R (R Z1441 u91 91) u96 96),Z2485,Z3810⟩,⟨(R (R Z640 u5 5) u15 15),Z1712,(R u57 Z2923 57),Z3941⟩,⟨Z929,(R u101 Z1996 101),Z3390,(R Z4051 u91 91)⟩⟩,⟨⟨Z175,(R u32 Z1187 32),Z2349,Z3663⟩,⟨Z489,Z1506,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3868⟩,⟨Z713,Z1785,(R u57 Z3124 57),Z3981⟩,⟨Z968,(R u120 Z2051 120),Z3441,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4126 u107 107) u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u116 116),(R (R Z2143 u44 44) u58 58),Z3517⟩,⟨(R Z297 u69 69),Z1288,Z2382,Z3722⟩,⟨Z521,(R Z1547 u96 96),(R u37 (R u21 Z2720 21) 37),(R Z3902 u91 91)⟩,⟨(R u79 Z808 79),(R u101 Z1898 101),(R (R Z3234 u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u124 Z2265 124),Z3569⟩,⟨Z405,Z1352,(R (R Z2456 u44 44) u64 64),Z3778⟩,⟨Z601,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2829 u56 56),(R Z3924 u91 91)⟩,⟨Z897,(R u101 Z1939 101),Z3328,(R Z4034 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1131 21),Z2335,Z3618⟩,⟨Z472,(R u21 Z1458 21),Z2511,Z3823⟩,⟨(R u79 Z648 79),(R Z1735 u36 36),(R u57 Z2927 57),(R Z3945 u91 91)⟩,⟨Z934,Z2011,Z3403,(R Z4056 u91 91)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1199 32),Z2359,Z3670⟩,⟨Z496,(R u32 Z1513 32),Z2600,Z3876⟩,⟨Z720,(R u100 Z1851 100),(R (R Z3179 u58 58) u64 64),(R Z3985 u91 91)⟩,⟨Z993,(R u100 Z2055 100),Z3449,(R Z4090 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4132 u107 107) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R (R Z2166 u105 105) u122 122),Z3524⟩,⟨(R u79 Z334 79),(R (R Z1311 u28 28) u58 58),Z2388,Z3752⟩,⟨(R Z533 u15 15),(R u32 Z1554 32),Z2770,Z3909⟩,⟨Z816,(R u37 Z1907 37),(R u124 Z3302 124),(R Z4018 u91 91)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4158,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R u124 (R u100 Z2269 100) 124),Z3575⟩,⟨Z429,(R (R Z1364 u28 28) u59 59),Z2465,Z3784⟩,⟨Z610,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u120 Z2899 120),(R Z3930 u107 107)⟩,⟨Z902,(R u37 Z1961 37),Z3337,(R Z4040 u107 107)⟩⟩,⟨⟨Z152,(R u21 Z1142 21),Z2341,Z3635⟩,⟨Z476,Z1470,Z2553,Z3833⟩,⟨Z683,(R u100 Z1752 100),(R u124 (R u123 Z3085 123) 124),(R Z3951 u107 107)⟩,⟨Z944,(R u100 Z2042 100),Z3427,(R Z4060 u91 91)⟩⟩,⟨⟨Z184,(R u120 Z1218 120),Z2366,Z3696⟩,⟨Z500,Z1517,Z2613,Z3880⟩,⟨(R u79 Z773 79),(R (R u100 Z1868 100) u116 116),(R (R Z3184 u58 58) u64 64),Z3995⟩,⟨Z1008,(R u57 Z2070 57),Z3458,(R Z4101 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4117 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1015 u28 28),Z2086,Z3505⟩,⟨Z258,(R Z1229 u96 96),Z2371,Z3712⟩,⟨Z505,Z1532,Z2651,Z3886⟩,⟨(R u32 Z793 32),(R u37 Z1879 37),(R (R Z3206 u122 122) u125 125),Z4000⟩⟩,⟨⟨⟨Z61,Z4139,Z61,Z61⟩,(R u85 Z1064 85),(R (R Z2194 u44 44) u59 59),Z3557⟩,⟨Z379,Z1328,(R Z2406 u15 15),Z3762⟩,⟨Z566,Z1566,(R u120 Z2791 120),Z3916⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1912 37),Z3319,Z4025⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1106 85),Z2299,Z3602⟩,⟨Z460,(R u124 Z1435 124),Z2482,Z3792⟩,⟨Z616,(R u37 (R u1 Z1678 1) 37),(R u120 (R Z2908 u116 116) 120),Z3935⟩,⟨Z923,(R u101 Z1986 101),Z3353,Z4045⟩⟩,⟨⟨Z172,(R u85 Z1159 85),Z2346,Z3645⟩,⟨Z481,(R u32 Z1501 32),(R Z2565 u58 58),Z3854⟩,⟨Z701,Z1763,(R u57 Z3112 57),Z3956⟩,⟨Z956,(R u100 Z2048 100),Z3436,(R Z4083 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4123 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R (R Z2140 u44 44) u58 58),Z3510⟩,⟨Z287,(R u57 Z1248 57),Z2375,Z3718⟩,⟨Z515,Z1544,(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R u79 Z804 79),(R u101 Z1891 101),Z3227,(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4143,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u124 Z2261 124),Z3564⟩,⟨Z402,(R (R Z1338 u89 89) u122 122),Z2437,Z3774⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 Z1609 32),Z2806,Z3921⟩,⟨Z883,(R u101 Z1934 101),Z3325,Z4029⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1110 85),Z2330,Z3615⟩,⟨Z466,(R u21 Z1449 21),Z2486,Z3816⟩,⟨(R (R Z642 u5 5) u15 15),Z1729,(R u57 Z2924 57),Z3942⟩,⟨Z930,(R u101 Z1997 101),Z3395,(R Z4052 u91 91)⟩⟩,⟨⟨(R u100 Z176 100),(R u32 Z1190 32),Z2353,Z3665⟩,⟨Z491,Z1507,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3873⟩,⟨Z717,(R Z1788 u36 36),Z3158,Z3982⟩,⟨(R (R Z988 u91 91) u115 115),Z2052,Z3443,Z4087⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4127 u107 107),Z35,Z35⟩,(R Z1040 u116 116),Z2156,Z3519⟩,⟨(R Z298 u69 69),Z1294,Z2383,Z3724⟩,⟨Z522,(R Z1548 u96 96),(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R u79 Z810 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3236 u59 59) u64 64),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4149 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u124 (R u100 Z2266 100) 124),Z3570⟩,⟨Z406,Z1355,(R (R Z2458 u44 44) u64 64),Z3780⟩,⟨Z603,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2830 u56 56),Z3926⟩,⟨Z898,Z1958,Z3331,Z4036⟩⟩,⟨⟨Z141,(R u21 Z1133 21),Z2336,Z3619⟩,⟨Z473,(R u21 Z1461 21),Z2541,Z3824⟩,⟨(R u79 Z657 79),(R u100 Z1749 100),(R u57 Z2928 57),Z3947⟩,⟨Z936,Z2020,Z3408,(R Z4057 u91 91)⟩⟩,⟨⟨Z181,(R Z1205 u56 56),Z2361,Z3689⟩,⟨Z497,(R u32 Z1514 32),Z2601,Z3877⟩,⟨Z723,(R (R u100 Z1865 100) u116 116),(R (R Z3180 u58 58) u64 64),(R Z3986 u91 91)⟩,⟨Z996,(R u120 (R u100 Z2056 100) 120),Z3452,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),(R (R Z2167 u105 105) u122 122),Z3525⟩,⟨(R u79 Z335 79),(R (R Z1312 u28 28) u58 58),Z2390,Z3756⟩,⟨(R Z534 u15 15),(R u32 Z1557 32),Z2771,Z3910⟩,⟨Z818,(R u37 Z1908 37),(R u120 Z3304 120),Z4020⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4159,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1082 21),Z2276,Z3577⟩,⟨(R u65 Z434 65),(R (R Z1365 u28 28) u59 59),Z2474,Z3786⟩,⟨Z612,Z1659,(R u120 Z2900 120),Z3931⟩,⟨Z903,(R u37 Z1969 37),Z3339,Z4041⟩⟩,⟨⟨Z155,(R u21 Z1143 21),Z2342,Z3637⟩,⟨Z477,(R u85 Z1475 85),Z2557,Z3835⟩,⟨Z684,(R u100 Z1753 100),(R u124 (R u123 Z3088 123) 124),Z3952⟩,⟨Z945,(R u120 (R u100 Z2043 100) 120),Z3428,(R Z4063 u91 91)⟩⟩,⟨⟨(R u100 Z185 100),Z1220,Z2367,Z3706⟩,⟨Z501,Z1518,(R Z2615 u59 59),Z3881⟩,⟨Z777,(R (R u100 Z1869 100) u116 116),Z3198,Z3996⟩,⟨(R Z1010 u28 28),(R u57 Z2074 57),Z3488,(R Z4102 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
