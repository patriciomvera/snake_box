import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133051511095326) (lf 90119) (lf 90119)) (lf 12416524455) (lf 120410282221707) (lf 134156727894226)) (node (node (lf 114910844690577) (lf 13825065027) (lf 114910844690577) (lf 114910844690577)) (lf 7583703087) (lf 120410953392339) (lf 3227941)) (node (lf 50031738724379) (lf 12282388647) (lf 12765570287405265141786) (lf 3359067)) (node (lf 2214797329) (lf 811075) (lf 1612345848116297766) (lf 95667175669776))) (node (node (node (lf 581639) (lf 14631067738) (lf 581639) (lf 581639)) (lf 58827831861259) (lf 5436448781) (lf 206715971502168)) (node (node (lf 1466515) (lf 16241279043) (lf 1466515) (lf 1466515)) (lf 32439150206995) (lf 7852433491) (lf 3522863)) (node (lf 120407060603019) (lf 101717040857240) (lf 14832853205) (lf 3359079)) (node (lf 1400995) (lf 56630151028807) (lf 7584161833) (lf 10200834072))) (node (node (node (lf 352267) (lf 113261375242286) (lf 352267) (lf 352267)) (lf 8633913990596238000266) (lf 114363102478534) (lf 3187075)) (node (node (lf 10671562887) (lf 133055269191766) (lf 10671562887) (lf 10671562887)) (lf 133603213631667) (lf 1540282755513507922) (lf 3309885)) (node (lf 85837127663781805736280084) (lf 103366643826842) (lf 6376054815) (lf 3457393)) (node (lf 56628003282983) (lf 127007486173319) (lf 129758144315562) (lf 86871887822876))) (node (node (node (lf 3154370577) (lf 15369420854) (lf 3154370577) (lf 3154370577)) (lf 15906250925) (lf 114912858284177) (lf 3277077)) (node (node (lf 963870386419810438) (lf 15435956326) (lf 963870386419810438) (lf 963870386419810438)) (lf 12416622771) (lf 729161) (lf 3293511)) (node (lf 10805829787) (lf 12685107373) (lf 8634112179769926238370) (lf 3506553)) (node (lf 127005875364007) (lf 14564335817) (lf 1657386792527921200) (lf 133051376877596)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 129206509461643) (lf 2007157)) (node (node (lf 936845490254913676) (lf 14630469699) (lf 936845490254913676) (lf 936845490254913676)) (lf 7583703081) (lf 133604958691475) (lf 3162407)) (node (lf 50029859659787) (lf 3825655849) (lf 120960977617098) (lf 3244381)) (node (lf 88521357631633) (lf 1859779) (lf 127008828350631) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 15906480331) (lf 1693417238545760312)) (node (node (lf 14161436819) (lf 13825253454) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 7852499029) (lf 3309875)) (node (lf 102815008776331) (lf 33539064487979) (lf 14832853149) (lf 3211625)) (node (lf 1384611) (lf 56630151012359) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 13624254603) (lf 15369355310) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 1712209) (lf 3293443)) (node (node (lf 14429659271) (lf 128657491050586) (lf 14429659271) (lf 14429659271)) (lf 8929043885775664726162) (lf 14564384967) (lf 3473729)) (node (lf 121506572230797) (lf 1548349) (lf 6241787937) (lf 3391859)) (node (lf 56628003266567) (lf 8486466154191170060422) (lf 62129722712109) (lf 100066027552796))) (node (node (node (lf 5301854219) (lf 133053121708086) (lf 5301854219) (lf 5301854219)) (lf 3154468903) (lf 114912656949392) (lf 3244315)) (node (node (lf 10330573028833030774792) (lf 16241279088) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 12685090997) (lf 119311441666201) (lf 3359055)) (node (lf 2214846493) (lf 4094107697) (lf 827491) (lf 3416479)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 64329148555347) (lf 100066161770526)))) (node (node (node (node (lf 1335435) (lf 1597475) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 8634004080183119200394) (lf 13724904574675183108148)) (node (node (lf 5570207763) (lf 1597541) (lf 5570207763) (lf 5570207763)) (lf 97318524493969) (lf 133605361344659) (lf 3162411)) (node (lf 85232590957988797898440714) (lf 3825655833) (lf 120410617757850) (lf 3440993)) (node (lf 88521290481808) (lf 1679561) (lf 127558852591782) (lf 9664503824))) (node (node (node (lf 9740205152083120300038) (lf 917539) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204227498123) (lf 14027432077) (lf 1941725)) (node (node (lf 86321931657363) (lf 13825343566) (lf 86321931657363) (lf 86321931657363)) (lf 92487031319405306755432466) (lf 14295916693) (lf 3424567)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 778331) (lf 3457387)) (node (lf 1482921) (lf 98531217821732469624815622) (lf 1630362445917470762) (lf 117657945423896))) (node (node (node (lf 909820593553113227) (lf 133052584837166) (lf 909820593553113227) (lf 909820593553113227)) (lf 7315267629) (lf 7583965263) (lf 3482023)) (node (node (lf 14429905043) (lf 15436914790) (lf 14429905043) (lf 14429905043)) (lf 4094074931) (lf 5973401685) (lf 3178821)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 1585318752055590944) (lf 3277173)) (node (lf 88859811120682653817520134) (lf 7047028807) (lf 15906726061) (lf 113260167282716))) (node (node (node (lf 5301985287) (lf 117660227125306) (lf 5301985287) (lf 5301985287)) (lf 96768768688294) (lf 63228026200147) (lf 3359007)) (node (lf 119307280490633) (lf 1499191) (lf 1794139) (lf 3162451)) (node (lf 2214846481) (lf 175925887434800) (lf 1876195) (lf 3441023)) (node (lf 3288670247) (lf 50033081278475) (lf 1666395641519816786) (lf 113260301500446)))) (node (node (node (node (lf 873787397950750854) (lf 13825761358) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827026571307) (lf 6241755211) (lf 7852597337)) (node (node (lf 10403094675) (lf 15704342595) (lf 10403094675) (lf 10403094675)) (lf 97318323159184) (lf 8929206034056095482002) (lf 3359023)) (node (lf 120407194837147) (lf 466985) (lf 6241869853) (lf 3539297)) (node (lf 352291) (lf 1876181) (lf 62129454243881) (lf 9664593936))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 5436465223) (lf 16443482301)) (node (node (lf 954862087250813074) (lf 15369683030) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816485367955) (lf 9003002018649834406036) (lf 3359035)) (node (lf 8043618172539944263818) (lf 103916399583387) (lf 6376087639) (lf 3342701)) (node (lf 1876149) (lf 127008023060679) (lf 130307900137643) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 113261912113206) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 7583965257) (lf 3211529)) (node (node (lf 14429905031) (lf 1876080) (lf 14429905031) (lf 14429905031)) (lf 7852204085) (lf 5973401673) (lf 3293509)) (node (lf 8117414157133615890572) (lf 11658617006051033448476) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 100616656707719) (lf 14027399367) (lf 62129722695729) (lf 15369207836))) (node (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 63227757748243) (lf 3490079)) (node (lf 32437673631771) (lf 170427993702438) (lf 50033349713947) (lf 3424599)) (node (lf 2214830105) (lf 1597507) (lf 1892455) (lf 83572547584016)) (node (lf 7046832169) (lf 120410416455883) (lf 134706483716307) (lf 15369224222))))) (node (node (node (node (node (lf 548875) (lf 11677319203) (lf 548875) (lf 548875)) (lf 11342766217) (lf 129206375243915) (lf 134156727894194)) (node (node (lf 792721505079361672) (lf 13826023502) (lf 792721505079361672) (lf 792721505079361672)) (lf 62125695688721) (lf 133605092925651) (lf 3260709)) (node (lf 32437673615379) (lf 101167352135846) (lf 121510733439179) (lf 3391835)) (node (lf 270361) (lf 1630403) (lf 1612345848116068390) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 1876003) (lf 4765048839) (lf 4765048839)) (lf 90067113590792198824411146) (lf 7315628109) (lf 206715971502136)) (node (node (lf 1728659) (lf 16241942642) (lf 1728659) (lf 1728659)) (lf 63225878454323) (lf 6241853525) (lf 3211569)) (node (lf 120409073885339) (lf 101717040758936) (lf 121510733455517) (lf 3424615)) (node (lf 1466531) (lf 56630687899719) (lf 108807456308923179341512744) (lf 10939990040))) (node (node (node (lf 614411) (lf 117659421818926) (lf 614411) (lf 614411)) (lf 8633913991695749628042) (lf 13960339658) (lf 3195139)) (node (node (lf 12282224793) (lf 14630559834) (lf 12282224793) (lf 12282224793)) (lf 133602945163411) (lf 1540282755513507910) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 103366643761306) (lf 6375989279) (lf 3482023)) (node (lf 56628540153895) (lf 127008023044231) (lf 129207784521898) (lf 10469269532))) (node (node (node (lf 5301854225) (lf 126456051843126) (lf 5301854225) (lf 5301854225)) (lf 1433647) (lf 114912791199944) (lf 3424537)) (node (node (lf 48932092846101) (lf 133056342933606) (lf 48932092846101) (lf 48932092846101)) (lf 12685058227) (lf 5973286937) (lf 3342663)) (node (lf 10738720922) (lf 12685107357) (lf 8929260084949279064226) (lf 3539321)) (node (lf 127005338427527) (lf 15638077641) (lf 1657386792527724592) (lf 10603487262)))) (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 129207314768011) (lf 7852679253)) (node (node (lf 936845490254913672) (lf 14631329882) (lf 936845490254913672) (lf 936845490254913672)) (lf 7583703057) (lf 133605361377491) (lf 3211559)) (node (lf 50031738740763) (lf 3825655833) (lf 120960977617050) (lf 3293533)) (node (lf 88521357598865) (lf 630857) (lf 127558852821190) (lf 113259361976336))) (node (node (node (lf 1368199) (lf 15436374118) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 13758980237) (lf 2007277)) (node (node (lf 1220629) (lf 15369617486) (lf 1220629) (lf 1220629)) (lf 63225610002451) (lf 14564368595) (lf 3391797)) (node (lf 120407194820747) (lf 33539064487963) (lf 14832803997) (lf 3359083)) (node (lf 1417379) (lf 56630687883271) (lf 59930565173323) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 126455514972206) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 5436465229) (lf 3326211)) (node (node (lf 14429905049) (lf 14630649946) (lf 14429905049) (lf 14429905049)) (lf 8929061900174174208146) (lf 14430134471) (lf 3506497)) (node (lf 121508719763613) (lf 4094124085) (lf 5973352481) (lf 3424627)) (node (lf 56628540137479) (lf 1646665) (lf 13429720636300764741676) (lf 102265050841116))) (node (node (node (lf 5301985291) (lf 12482797626) (lf 5301985291) (lf 5301985291)) (lf 1360113478899417126) (lf 1728595) (lf 3375389)) (node (lf 10268876937) (lf 16443187381) (lf 119311374647448) (lf 3440975)) (node (lf 2214846493) (lf 4094107681) (lf 860261) (lf 3359103)) (node (lf 8486322021408760414342) (lf 1663051) (lf 64329148555315) (lf 102265185058846)))) (node (node (node (node (lf 1597579) (lf 1335363) (lf 1597579) (lf 1597579)) (lf 8560118009301034123400) (lf 8634058123378647646346) (lf 16443662549)) (node (node (lf 3422773267) (lf 1876163) (lf 3422773267) (lf 3422773267)) (lf 97318457409704) (lf 8043744303020015894674) (lf 3195179)) (node (lf 87421711769747) (lf 3825639449) (lf 1810525) (lf 3473761)) (node (lf 88521156264080) (lf 1745097) (lf 127008761233574) (lf 15369109520))) (node (node (node (lf 84122371432583) (lf 1335408) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 15906611405) (lf 1941693)) (node (node (lf 117108525670547) (lf 133054732320846) (lf 117108525670547) (lf 117108525670547)) (lf 102816619602099) (lf 14832836821) (lf 3473719)) (node (lf 6862900449933387776138) (lf 1414163272302936090) (lf 778327) (lf 3539307)) (node (lf 1876137) (lf 118211393167559) (lf 1630362445917274154) (lf 119856968712216))) (node (node (node (lf 86321394720907) (lf 102266795671606) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 5436465169) (lf 3514795)) (node (node (lf 12282224775) (lf 15704342629) (lf 12282224775) (lf 12282224775)) (lf 7852171315) (lf 5973401673) (lf 3195205)) (node (lf 8117414157133615939732) (lf 33539064438813) (lf 1585318751787155488) (lf 3309941)) (node (lf 100617059377319) (lf 5973352521) (lf 130307900154029) (lf 117658213859356))) (node (node (node (lf 5301985311) (lf 119859250413626) (lf 5301985311) (lf 5301985311)) (lf 11812593834) (lf 63227623530515) (lf 3408159)) (node (lf 7969822190145161560200) (lf 1396146674501828646) (lf 51133398278219) (lf 3293523)) (node (lf 2214846481) (lf 175925887434784) (lf 1908965) (lf 3473791)) (node (lf 3825541159) (lf 58829174300683) (lf 1666395641519816754) (lf 117658348077086)))) (node (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 7315497035) (lf 7852597305)) (node (node (lf 12013707411) (lf 15705071722) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 1744981) (lf 3440943)) (node (lf 102814874558611) (lf 466969) (lf 6241820701) (lf 3162467)) (node (lf 417827) (lf 1026937276964864194) (lf 7047274569) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 102266258800686) (lf 900812294652502150) (lf 900812294652502150)) (lf 6862972516324592599178) (lf 12322848423588720623686) (lf 134156258083004)) (node (node (lf 10671562899) (lf 126458199326806) (lf 10671562899) (lf 10671562899)) (lf 133603213615283) (lf 1761367) (lf 3391803)) (node (lf 8043618172539877081226) (lf 102816351084699) (lf 6376087631) (lf 3285391)) (node (lf 1026919682631073954) (lf 127007083520135) (lf 129207851638955) (lf 128653061865496))) (node (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 5436416017) (lf 3211535)) (node (node (lf 819742003801768070) (lf 16241279077) (lf 819742003801768070) (lf 819742003801768070)) (lf 4094074901) (lf 5973401625) (lf 3342661)) (node (lf 1302559) (lf 103916399665309) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 127005875314855) (lf 14564270279) (lf 62129722499121) (lf 126454307012636))) (node (node (node (lf 5436088337) (lf 128655343566906) (lf 5436088337) (lf 5436088337)) (lf 3288719405) (lf 63228026183699) (lf 3522847)) (node (lf 50029859676187) (lf 101717107957927) (lf 12765570287955625001034) (lf 3473751)) (node (lf 2214830097) (lf 581699) (lf 57731273482311) (lf 86871082516496)) (node (lf 7046897705) (lf 129206509478091) (lf 134706483716275) (lf 126454441230366))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678277678) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 129207314800843) (lf 134156727763122)) (node (node (lf 936836693155217544) (lf 14362001475) (lf 936836693155217544) (lf 936836693155217544)) (lf 7583703085) (lf 133605361361107) (lf 3309861)) (node (lf 50029859659795) (lf 1515577) (lf 121510733373595) (lf 3473755)) (node (lf 270353) (lf 1663171) (lf 1612345298024710182) (lf 102264245534736))) (node (node (node (lf 1122439) (lf 1335397) (lf 1122439) (lf 1122439)) (lf 90068884478223274941366282) (lf 14027432139) (lf 206715971371064)) (node (node (lf 12013756563) (lf 117661569302606) (lf 12013756563) (lf 12013756563)) (lf 63225475784723) (lf 7852466261) (lf 3162419)) (node (lf 102815008776339) (lf 101716906541208) (lf 14832853197) (lf 3457383)) (node (lf 1859747) (lf 56630687948871) (lf 128108608430249) (lf 95667712540696))) (node (node (node (lf 10403029131) (lf 119858445107246) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 13960339654) (lf 3227907)) (node (node (lf 14429708441) (lf 15369715802) (lf 14429708441) (lf 14429708441)) (lf 133603213598867) (lf 1540282755446358086) (lf 3375425)) (node (lf 121506840682651) (lf 846779546229620890) (lf 6241853521) (lf 3506545)) (node (lf 30239724199943) (lf 7896134315035445444742) (lf 1941613) (lf 10940022812))) (node (node (node (lf 5301985297) (lf 128655075131446) (lf 5301985297) (lf 5301985297)) (lf 3288719403) (lf 114912791199888) (lf 3490073)) (node (node (lf 48932092911641) (lf 15704391786) (lf 48932092911641) (lf 48932092911641)) (lf 12148170901) (lf 729113) (lf 3162443)) (node (lf 1318945) (lf 12685058205) (lf 8929278099347788546210) (lf 3187075)) (node (lf 127005875298439) (lf 15638143177) (lf 1657386792259289136) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 12483584058) (lf 1597575) (lf 1597575)) (lf 12416524425) (lf 8634058124478226456770) (lf 7852679221)) (node (node (lf 1204243) (lf 827459) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 120410953375891) (lf 3309863)) (node (lf 50031738707987) (lf 466999) (lf 120960977551514) (lf 3318163)) (node (lf 88521223381137) (lf 11953940565911115726914) (lf 127558852821158) (lf 117657408552976))) (node (node (node (lf 1630343) (lf 15704342563) (lf 1630343) (lf 1630343)) (lf 102815948431499) (lf 14832771277) (lf 2007261)) (node (node (lf 46732801122323) (lf 126457662455886) (lf 46732801122323) (lf 46732801122323)) (lf 63225878437907) (lf 14832804051) (lf 3359031)) (node (lf 120409073901723) (lf 32439015923739) (lf 14832738461) (lf 3391851)) (node (lf 1482915) (lf 98530627489893313900199942) (lf 59930564976683) (lf 13087473688))) (node (node (node (lf 13624369291) (lf 128654538260526) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 5436465225) (lf 3350935)) (node (node (lf 12282224787) (lf 133055537627226) (lf 12282224787) (lf 12282224787)) (lf 1482805) (lf 118761685926086) (lf 3522881)) (node (lf 121506572181645) (lf 4094124077) (lf 1585318752055656528) (lf 3539315)) (node (lf 88858040197222780681601030) (lf 5436416071) (lf 13429734148748914294828) (lf 10469531676))) (node (node (node (lf 3154370567) (lf 13087752250) (lf 3154370567) (lf 3154370567)) (lf 97318524510375) (lf 50033618231379) (lf 3490077)) (node (lf 14563877013) (lf 16443220149) (lf 119311374549144) (lf 3457359)) (node (lf 2214846489) (lf 4094042145) (lf 893029) (lf 3383707)) (node (lf 8486322024707295297670) (lf 50033081294923) (lf 64329148424243) (lf 10603749406)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 1679437) (lf 16443662517)) (node (node (lf 5570256915) (lf 15435874371) (lf 5570256915) (lf 5570256915)) (lf 97318457409680) (lf 8929188018558074372242) (lf 3244331)) (node (lf 87421711769739) (lf 466997) (lf 6241869909) (lf 3490145)) (node (lf 1335331) (lf 1745101) (lf 1908841) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 16241279011) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 8707854109071898132620) (lf 1810621)) (node (node (lf 99516339658901) (lf 119861129461846) (lf 99516339658901) (lf 99516339658901)) (lf 100617462112403) (lf 16443449557) (lf 3506487)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 778319) (lf 3178861)) (node (lf 1482925) (lf 127007486189767) (lf 1630361895557480490) (lf 10201374744))) (node (node (node (lf 112709673787531) (lf 12214362166) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 62127843434513) (lf 3547567)) (node (node (lf 14429708423) (lf 15705350250) (lf 14429708423) (lf 14429708423)) (lf 4094107701) (lf 729175) (lf 3227973)) (node (lf 8117414157133615939724) (lf 4094074909) (lf 1859683) (lf 3342709)) (node (lf 96218610196615) (lf 7047094345) (lf 1067481769849749676) (lf 119857237147676))) (node (node (node (lf 9961593097067841011718) (lf 12483076154) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 11812593830) (lf 63228026216531) (lf 3440927)) (node (lf 1269787) (lf 170428060852274) (lf 51133398278171) (lf 3359063)) (node (lf 270367) (lf 175925887369248) (lf 1941733) (lf 3506559)) (node (lf 3825606697) (lf 99739700883462732043010058) (lf 1666395641519685682) (lf 119857371365406)))) (node (node (node (node (lf 73735) (lf 14362632278) (lf 73735) (lf 73735)) (lf 58827831894059) (lf 6241787981) (lf 7852466233)) (node (node (lf 14161191059) (lf 917571) (lf 14161191059) (lf 14161191059)) (lf 32439284441139) (lf 5973385299) (lf 3457327)) (node (lf 120407060603027) (lf 101717107974297) (lf 6241755165) (lf 3309923)) (node (lf 811043) (lf 1630279) (lf 7047274537) (lf 85772107743256))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 8633913991695816810658) (lf 114912858300615) (lf 3129438)) (node (node (lf 12282175635) (lf 128657222615126) (lf 12282175635) (lf 12282175635)) (lf 133602810945683) (lf 48934106587207) (lf 3522875)) (node (lf 1286173) (lf 846779546229620890) (lf 6376087583) (lf 3375473)) (node (lf 1368103) (lf 127008023109831) (lf 129758144512202) (lf 10201464856))) (node (node (node (lf 918828892453707914) (lf 119858981978166) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 7583965201) (lf 3293455)) (node (node (lf 963857191877623942) (lf 16242221170) (lf 963857191877623942) (lf 963857191877623942)) (lf 7852236853) (lf 729173) (lf 3162439)) (node (lf 2214846491) (lf 12685107381) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 127004935774343) (lf 15638012103) (lf 62129454063665) (lf 128653330300956))) (node (node (node (lf 97316510998665) (lf 12483166266) (lf 97316510998665) (lf 97316510998665)) (lf 3288719401) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 32437539397651) (lf 12416639155) (lf 12765570287955625000986) (lf 3490135)) (node (lf 270365) (lf 614467) (lf 57731273482279) (lf 9663963152)) (node (lf 7046766601) (lf 113813212455051) (lf 134706483585203) (lf 128653464518686))))) (node (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 120410416439435) (lf 133605831098546)) (node (node (lf 936845489248239752) (lf 14362894422) (lf 936845489248239752) (lf 936845489248239752)) (lf 3288670225) (lf 120410819158163) (lf 3326245)) (node (lf 32437673615371) (lf 3825655861) (lf 120410684874907) (lf 3490139)) (node (lf 88521357631641) (lf 1728707) (lf 128108608643271) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 1876131) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 14832738507) (lf 206715166064696)) (node (node (lf 14161240211) (lf 119860592590926) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 5973385237) (lf 3277107)) (node (lf 120407194820755) (lf 1531963) (lf 121510733389981) (lf 3539303)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 128108407095464) (lf 100065759117336))) (node (node (node (lf 11476770955) (lf 11677769774) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 13893189830) (lf 3260675)) (node (node (lf 12282175623) (lf 126458467762266) (lf 12282175623) (lf 12282175623)) (lf 6863008549520194945170) (lf 14564384979) (lf 3440961)) (node (lf 103914386186389) (lf 102816283967642) (lf 6241853473) (lf 3539313)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 62129722712141) (lf 95667980976156))) (node (node (node (lf 3154370571) (lf 12214730806) (lf 3154370571) (lf 3154370571)) (lf 3288719399) (lf 114912791167120) (lf 3522841)) (node (node (lf 10330573028833030774804) (lf 133056611369066) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 16443154611) (lf 119311441764505) (lf 3244363)) (node (lf 18144022470681) (lf 12684992669) (lf 1876069) (lf 3219847)) (node (lf 6715398561535624495238) (lf 15638012041) (lf 1990771) (lf 95668115193886)))) (node (node (node (node (lf 1204363) (lf 548899) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 8043708269824413548682) (lf 7852433461)) (node (node (lf 1812111379) (lf 1876035) (lf 1812111379) (lf 1812111379)) (lf 97318524526737) (lf 133605092909203) (lf 3326247)) (node (lf 50031738707979) (lf 3825655849) (lf 990912328639266970) (lf 3375457)) (node (lf 88521290514584) (lf 1646787) (lf 1044962122311188646) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 15704809578) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 15906513101) (lf 2007229)) (node (node (lf 10182981059645284720658) (lf 128656685744206) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3408183)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 995415378645057692) (lf 3441003)) (node (lf 1417385) (lf 98531217785703672605851654) (lf 1630362445917470794) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 11677859886) (lf 13624500363) (lf 13624500363)) (lf 3288702989) (lf 62127843434569) (lf 3449251)) (node (node (lf 14429708435) (lf 15435874405) (lf 14429708435) (lf 14429708435)) (lf 3825639475) (lf 1777753) (lf 3547567)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 1585318752055656480) (lf 3178869)) (node (lf 88859811084653856798556166) (lf 5973286983) (lf 15906726093) (lf 13087506460))) (node (node (node (lf 5301854215) (lf 113262180548666) (lf 5301854215) (lf 5301854215)) (lf 96768768688294) (lf 63227757764691) (lf 3522845)) (node (lf 14563877001) (lf 9002857885867424759956) (lf 119311240331416) (lf 3490127)) (node (lf 2214846489) (lf 3825606689) (lf 958565) (lf 3408255)) (node (lf 1384489) (lf 58829979639883) (lf 63228563054643) (lf 13087522846)))) (node (node (node (node (lf 1597587) (lf 13825064995) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 5436448843) (lf 1103514964915290292)) (node (node (lf 5570453523) (lf 15436636262) (lf 5570453523) (lf 5570453523)) (lf 97318457376912) (lf 8929206032956583854226) (lf 3309867)) (node (lf 102815008792731) (lf 3825541145) (lf 6241869901) (lf 3514795)) (node (lf 319523) (lf 1876173) (lf 7584161895) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 1695823) (lf 16443613405)) (node (node (lf 117108525703317) (lf 14362124374) (lf 117108525703317) (lf 117108525703317)) (lf 133602945179827) (lf 16443482325) (lf 3522871)) (node (lf 8043618172539944263826) (lf 103916399648939) (lf 778271) (lf 3244397)) (node (lf 1876141) (lf 113812943986823) (lf 130307900334283) (lf 15369175064))) (node (node (node (lf 112710479093899) (lf 13087719478) (lf 112710479093899) (lf 112710479093899)) (lf 12684992683) (lf 7583965261) (lf 3383707)) (node (node (lf 14429905055) (lf 917605) (lf 14429905055) (lf 14429905055)) (lf 3825639445) (lf 5973401625) (lf 3260741)) (node (lf 8117414155484147122316) (lf 4094009373) (lf 63229100089443) (lf 3252619)) (node (lf 127005338443943) (lf 7047159881) (lf 62129722695761) (lf 10469810204))) (node (node (node (lf 9961593105863934033926) (lf 15369453626) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 11745444006) (lf 50033618214931) (lf 3473695)) (node (lf 17044376608787) (lf 170428060852262) (lf 51133398212635) (lf 3408215)) (node (lf 2214830105) (lf 175925618933792) (lf 2007269) (lf 3539327)) (node (lf 3288670217) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 10604027934)))) (node (node (node (node (lf 319495) (lf 14630469667) (lf 319495) (lf 319495)) (lf 58827026554891) (lf 7315529805) (lf 7047159865)) (node (node (lf 1269907) (lf 1597552) (lf 1269907) (lf 1269907)) (lf 63225610018867) (lf 6241820755) (lf 3506479)) (node (lf 102814874558603) (lf 101717107875993) (lf 12839352759550854397980) (lf 3342691)) (node (lf 1368227) (lf 47834058006599) (lf 7584161865) (lf 86871619387416))) (node (node (node (lf 221195) (lf 13087653934) (lf 221195) (lf 221195)) (lf 8633859947400709554314) (lf 114363102478534) (lf 3162371)) (node (node (lf 14429659283) (lf 14362214486) (lf 14429659283) (lf 14429659283)) (lf 102816619585683) (lf 12617996333166656897094) (lf 3277117)) (node (lf 51131384569877) (lf 103366643826858) (lf 6376054863) (lf 3441009)) (node (lf 30239724216359) (lf 118211393151111) (lf 129758144512170) (lf 133051108442136))) (node (node (node (lf 2080514055) (lf 12214640694) (lf 2080514055) (lf 2080514055)) (lf 11879686285) (lf 114912858316945) (lf 3326223)) (node (node (lf 963870386017157254) (lf 128658296356966) (lf 963870386017157254) (lf 963870386017157254)) (lf 93091568025198314593337364) (lf 5973385241) (lf 3211591)) (node (lf 1288081172622204954) (lf 103916399599773) (lf 133606435250403) (lf 3473785)) (node (lf 100617059360903) (lf 13490512009) (lf 1657386792527921232) (lf 10469900316))) (node (node (node (lf 114910844559501) (lf 133053390143546) (lf 114910844559501) (lf 114910844559501)) (lf 3288719377) (lf 102158438002440724053245970) (lf 3195173)) (node (lf 32437539397643) (lf 12416639143) (lf 12765570287955624935450) (lf 3539287)) (node (lf 2214797329) (lf 680003) (lf 1612345848116297798) (lf 10939924496)) (node (lf 11879653543) (lf 129207314784459) (lf 133605898215603) (lf 10604118046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a475c48b0999 0xa043c048ed8ada 0x9442e548ef8516 0x10ea478c5df0bca) (w 0x23d622888f38a6a 0x23c62ef856d11e1 0x23de1bd83810afd 0x1ef443380cb117d)) (q (w 0x188418d830d09aa 0x160247cc6090c46 0xe6a47dc197033a 0x11141fd88fd87c2) (w 0x112422148ff888e 0x110a478c8f11203 0x62481c44707b2 0xecc266848f0192))) (q (q (w 0x241620483fb0736 0x2384483c8ef0bc9 0x24263a087250afe 0x212c485c0610f29) (w 0x1c842bf890d8ff6 0x23bc2f2873d0cae 0x19443af88f9121f 0x1db439048f99212)) (q (w 0xddc2c286c51213 0x187c0ba81c704fe 0x219c3ff884f0f32 0x1db4338491191c2) (w 0x57c48ac6c51227 0x5d40858377122f 0x231c3fd88790a62 0x1a6a48cc61f0b2e)))) (q (q (q (w 0x246248dc7230eba 0x117c47c891111de 0x8dc11c84430892 0x32c05f80c50032) (w 0x17041df83bd073a 0x17e431685090aaa 0xecc1cd83fb0b7a 0x23e631585770c26)) (q (w 0x58c0ab845f0325 0x11c06d80b90886 0x1ee2488c00f0096 0x24762cb891989ca) (w 0x1ef248fc76d0d89 0x248e48e892189ca 0x243a492c10b02bd 0x243e49084430892))) (q (q (w 0x35c06789110031 0x249e22f84429223 0x16f42aa8923121e 0x243e1fd85c11222) (w 0xddc366c6550d99 0xc3414587271247 0x1e9c3bc857f02ea 0x165c27287b90f3e)) (q (w 0x6406889271232 0x2484488890f046e 0x17042de855511f2 0xecc1df839b07f6) (w 0x18ac2bb839d077a 0x1854309862f0c5a 0x243e3ae875a91f3 0xddc31189298d8e))))) (q (q (q (q (w 0x1de40ba830d0516 0x165c272879f0f4e 0x1d6c3ae873e9257 0x24aa497c5e5125b) (w 0x164c222891908c2 0x248401580d901aa 0xfec48280190736 0x123c2fc85bd0812)) (q (w 0x15dc26788f9099a 0x23e6309862b0c12 0x13ba495c28b06ed 0x10fc2fc84cd07c2) (w 0x24c6309862b0b7a 0x1112499c55f0b15 0x23fc266493587c6 0x24e6274839a926f))) (q (q (w 0x17e42de83fb120a 0x184c3158577126e 0x24ee3b68698920b 0x23fa49ec9130eb1) (w 0x1d7438848ff8aee 0x154c4a0c75b127f 0xc340ba86251287 0x232c43387ff0a62)) (q (w 0x5d429b8552928b 0x165c14585e4928f 0x1cfc4a387fb0ef6 0xc6c31449498e22) (w 0x18a63fd879f0b2e 0x21e24a5c5970c41 0xd044a588c70216 0x195c338815f01ea)))) (q (q (q (w 0x5d429b89470e1e 0x2524327875b0c52 0x11242308629928a 0x9406c80d507d2) (w 0x123c2fe801911fe 0x101447c862f0c12 0xfec1cd89350b16 0x24c420485770c26)) (q (w 0x184c2bb8937120a 0x2416489870e91ff 0x24c632b876b0c79 0x24da4a6c76d0eb1) (w 0x184c2bb88ff0bf2 0x112422f862891ff 0x18a628489110886 0xc34327875b0c49))) (q (q (w 0x252a49bc8631292 0x1c3a4a4c949121e 0x24144a3494f8eda 0x25144a4893692a3) (w 0x1c3c3b6876a926f 0x25262a989458c7a 0x15fc4a9c9090eb1 0x1ae24aac5971296)) (q (w 0x31449b46b98eda 0x24de221844908be 0x255e470845d0f29 0x25663ff845d0ef5) (w 0x1a1249bc3bd126d 0x256e0d386d90e1a 0x24c43ac495d871a 0xc344b0c62512bf)))))) (q (q (q (q (q (w 0x182449b862892c7 0x17041df83bd0c5e 0xfec31685090c56 0x18a62bb83b30736) (w 0x161449bc6510e49 0x8e4068801892cb 0x25464a8815e92cf 0x1ffc29881830216)) (q (w 0x25a646587bd10fa 0x24324b5c90b0ff5 0x112422f896912aa 0x34400c82370886) (w 0x18a44b380cb1222 0xef41ce862f0c12 0x16f42aa85c1077e 0xfec31685090c56))) (q (q (w 0x17ec2bb83b30736 0xe6c1fd85bd0bf2 0x15dc47c88ff0766 0x18a630a86130c56) (w 0x23e60d081a50b7d 0xb1c0e382351085 0x257c4a548ff90b6 0xed449a858a921b)) (q (w 0x182448688bb1223 0x101445a8531117e 0xfec1cd88f90c52 0x15dc309862b0b7a) (w 0x195c3ac8622926b 0x259e42d876b061a 0x124a34cc91f0d31 0x16f420286130146)))) (q (q (q (w 0x25a631588f90c52 0x259e16189670c79 0x188c4a6c94d0d59 0x216c47f830d05e6) (w 0x259c00c80c70536 0x181c48888bb0b2e 0x24d427287b112d2 0xfec45a839b0a62)) (q (w 0x16f42df8409080a 0x185430986090aee 0x18ac47c8629117e 0x57c085887091ff) (w 0x193c2e086750472 0x6439181750812 0x30c06385810fe6 0xc143d88303037a))) (q (q (w 0x23e44a5862309ca 0x24d62aa895f0b2e 0x188a4b3c4050a11 0x57a4b4c30d12be) (w 0x21c40858623127a 0xd043f981830636 0x2f404f80cd0f62 0x25a442d89350a62)) (q (w 0x165c4b388b50a62 0x157c2fc85fb1176 0x182431488bf11fe 0x18ac47c862f0c5a) (w 0xe141c485bc8c53 0x18a6315862911ff 0x111a49ac39d088d 0x8142d349698996))))) (q (q (q (q (w 0x162c21f83e312db 0x111a4b7c3bd0b26 0x32c4324971877e 0x188c272830d0f76) (w 0x23c24b9c5971296 0x157438d86410e6a 0x193c390873f0afe 0x25cc3ac875b0cae)) (q (w 0xe741d9839b082a 0x184c2f38609088e 0x234c44d8899105a 0x22f44b788df0b2e) (w 0x234e31488e50aee 0x1112478c48b0a11 0xe6c1d984cd07c2 0x109447e496f87f2))) (q (q (w 0x25de2668975888a 0xef446f895f12e5 0x25bc464853112ee 0x226c30986090aee) (w 0x234c31488bd11ca 0xe6c1fe801892df 0x11124b9c3b3077e 0x1db439e4979884a)) (q (w 0x18f42f2876b12f7 0xa2c46f897d8b2e 0x11841f187970b16 0x25e41cd84450892) (w 0x123c464853112e6 0x15dc469896f0916 0x239444d882f0c26 0x111a469c629117a)))) (q (q (q (w 0x15842fc83bd12ee 0x20bc44d88bd11a6 0x18a630985770c52 0x117c469c4610735) (w 0x195c37a84c292df 0x25de2a9870f12e7 0xe6c22f8797030a 0x226c2bb844907b2)) (q (w 0x110c1ce853309aa 0x25fe3148613088e 0x10ac00c80b102b1 0x1eec0c6839b07fa) (w 0x1e5c3ee83b50782 0x117428c88df0636 0x154c2a7894b0c4a 0x18242bb870f0eb2))) (q (q (w 0x18b44b9889b105e 0x135447286130c5e 0xe744bf86290a66 0x64052860692e7) (w 0xe6c1da83b70ac2 0x2606285840707f2 0x44c016804d0031 0x5f43fe87dd02c6)) (q (w 0x23244b9816502ea 0x184c31685771302 0x25ce4bf889b105e 0xc342c881e510c9) (w 0x1d6c4a5862511be 0x6142a987110c9e 0xe6c23083e30f2e 0x15dc2228449084a))))))) (q (q (q (q (q (q (w 0x25223adc89b0c12 0x11242308797030a 0x15dc1fe84450736 0x27c28549819136) (w 0x260e44d84250826 0xc343dd80bd10c9 0x260c22249858636 0x25cc3ad89810032)) (q (w 0x20bc309862d12fe 0x14cc26a88e51136 0x26144b049738c52 0x18a429984d50c12) (w 0x1d6e3ad844692ff 0x1bf44a586530ec1 0xe741e084bf11be 0x14cc26a86090eb6))) (q (q (w 0x195c38785528eb7 0x110c37a81750892 0xe7409584bf0ffa 0x6420384470a1a) (w 0x11ac4bf84930eb6 0x239426a853312e6 0x184c316882f1136 0xf223adc6290976)) (q (w 0x157c4b9c4471206 0x25fe00384090b7a 0x12ec4bf802d0031 0x19ea47cc62b11f2) (w 0xfec469467b8caa 0x1cda469c447088a 0x172c340897f8eae 0x25fc36a4981834e)))) (q (q (q (w 0x9da2e5c38d0b96 0x71c135497f846a 0x1174497894a9307 0x2522497c5970516) (w 0x135429984450892 0x17e42de4985830a 0x18b431584050a12 0x261647c8984930f)) (q (w 0x17944c4c4490889 0x2636160833e9317 0x1e5429984d51219 0x234c30489850f32) (w 0x184c3ad862911f2 0x24442d348d38aee 0x157c2c58593040a 0x1d6c2bb88f911a6))) (q (q (w 0xa041bb48d38c52 0x232c28c87de91f3 0xfec488839a930b 0x184c2bb855f0b7a) (w 0x16ec4b949118c56 0x2416180a30c0e 0x263c4b18862931f 0x2f4431498f8c12)) (q (w 0x264618d830d0f72 0x12ec29984d5131d 0x182448649119222 0x264e05e87bc931f) (w 0xc344c7899590ce 0x14cc48884d50636 0x263e3ba863c9223 0x266633c89978ca6))))) (q (q (q (q (w 0x18f24cdc34f0fbd 0xe74222499d8a66 0x58a4d0c4bf133f 0x1dac4ce49a3813e) (w 0x135431287590cae 0xd02488c6091222 0x1faa4cec2c5024a 0x11124d2c7e7046a)) (q (w 0x24bc1ce878508c2 0x21e443e84d512aa 0xc6c05d87b8925f 0x14cc26a890d12c2) (w 0x258c43349a78c12 0x14cc4d384d5019a 0x264431249638c12 0x14cc26a895f1296))) (q (q (w 0x269e299815e9323 0x219a4d4c10b02ea 0xc344ca49ab817a 0x195c3ac86250636) (w 0x1ffc26a89a90ce2 0x258c49789911196 0x17ec1fd833f0736 0x16fc2e085550abe)) (q (w 0x18242bb88d31222 0x18ac31486130c5e 0x1d6c47f875b130e 0x25bc21f45fb8c56) (w 0x14c429988b48c53 0x1d6e093850a8ce3 0x111a469c975088d 0x83c18148ff880e)))) (q (q (q (w 0x241a488c1db0b22 0x14dc3fa49078b2e 0x13544a4492f8a62 0x187c2f2496390e2) (w 0x1cf41bb855312eb 0x16424c3c6c50e1e 0xb1400c499183c6 0xef446349958346)) (q (w 0x1d9435249a9916a 0x26b618682f28d4b 0x25ee2ef897b0e41 0x1b124d7c92d0bc1) (w 0x7842c649b18d72 0x26d61b183409367 0x26de3f380c51085 0x26e606180c510b5))) (q (q (w 0x26ee443881d0031 0x1b2c4dec7170e29 0x1bb63a186ec937f 0x1a7c377c7170ddd) (w 0x193e32786b08d3f 0x1fd2358c9050aa1 0x48400c49c18a72 0x1db438049c3823a)) (q (w 0x27163b486ba8e03 0x21b440689c310e5 0x222c41080189387 0x48c08d811f1043) (w 0x203400c49c39386 0x44c08a880d90da 0x198439d8682938f 0x10fa057c0af034e)))))) (q (q (q (q (q (w 0x1dc431e4661877a 0x14941fc850c9393 0x24e627389389397 0x210a4e6c6510d39) (w 0x3c09b49cf8a66 0x150445241378272 0x5c09941398fe2 0x14fc3f949d18026)) (q (w 0x6209cc1390a86 0x4ac00c4543904e 0xe1c2844827824e 0x1db435649d3870a) (w 0x275e494862493ab 0xbdc4ecc9d50d89 0x27763ae86f893b7 0x19d24efc76d0de9))) (q (q (w 0x27c07049e18c9e 0x215c404801893c7 0x27963a187729013 0x1a8234ec63d0d3a) (w 0x277437546a18caa 0x27a6186885a93cf 0x216a4f5c5250735 0x277c38749ed89aa)) (q (w 0x194e329867893df 0x6ea33cc12902c5 0xe3240ec8b9103a 0x193434349f18da2) (w 0xb5c4ad464d834e 0x8cc13b4687871a 0xcfc17d827692b7 0x15dc30142fb8452)))) (q (q (q (w 0x25a428849f38ae2 0xd04025833e93eb 0x27e6298882093ef 0x21c24fdc9bf06e9) (w 0x49441049fd8a66 0x9ba4ffc12d0252 0x8d42e04a01846a 0x28164e286ae9407)) (q (w 0x9d2503c55f0b7d 0x1db43744a0983c2 0x1c0a506c70f1417 0xef42224a0f8ed2) (w 0x284e1d984449423 0x1fca50ac3830791 0x14f445a49c19382 0x14224e0c9c10a82))) (q (q (w 0x7842c84a17880e 0x286e0f082769433 0x111422183c9009e 0xdd448f876a943b) (w 0xd3c3ed491f8c7a 0xd3c43f4a1f90f2 0xe242c94a218fc2 0x165c2c14a238706)) (q (w 0x201441f8018944b 0x220c40c8018944f 0x14cc29b87f29033 0x28ae2ab87fc9453) (w 0x14dc3fc4a2d9002 0x28c629b87e4945f 0x28ce2b885770c01 0x7a251ac23304e5))))) (q (q (q (q (w 0x1c5c3ba41e9833e 0x28de32887408eeb 0x11a251cc4d51085 0x1caa51dc393072a) (w 0x24b4313472b8eda 0xf04222492d8bbe 0xc8c0d88320947b 0xc8e13f83768643)) (q (w 0x1d2a51fc27904e9 0x11c041474b8eba 0x290e1df84449483 0x231a3a6c6550e99) (w 0xcfa522c85d038e 0x292610a8a478536 0x62525c7590c4d 0xd02526c0d5019e))) (q (q (w 0x9ca527c2e105d2 0x1d9431f4a518452 0x69c002867d14a7 0x87e10c821f14ab) (w 0x189252bc60b0c49 0x1da43a44a5989ca 0x296e36283748e93 0x18fe320863f0009)) (q (w 0xbd2320c3d91429 0x1d6414d86570d5a 0x297e016844494bb 0x253617b894d0c4d) (w 0x190622386410885 0xcca530c2550481 0x20e24d8c3731362 0x14d44594a63861a)))) (q (q (q (w 0x299e29a885894cb 0x229a534c12d0a15 0xd1a535c5310a6a 0xfe42234a6d809e) (w 0x29c6154833494df 0x1ec232ac6550d79 0xc4452c46bd8616 0x29ce0e3858494b3)) (q (w 0x158e0d285710ac5 0x111a53ac6510d65 0x1342e14a778812 0x10142234a798096) (w 0x29f629988a494f7 0x29fe29a8671080a 0x189a540c30d06ed 0x19443644a838b2e))) (q (q (w 0x14d429b87f08ca3 0x2a1e4978405150b 0x9ca544c21504ed 0x19443a04a8b846a) (w 0x2a3622e85e48ca3 0x1fa2547c5370f3d 0xaa42fb4a918a6e 0x27ae29089ea9527)) (q (w 0x209c2884a958a12 0x2a5e29a8882904f 0x1fba53ec53514f9 0x28c651880190a6e) (w 0x2a661b989d905e9 0x142a54dc5370fcd 0xecc4f54a9d825e 0x2a8629b87fc953f)))))))) (q (q (q (q (q (q (q (w 0x9ca398c7430e61 0x9ca551c25704ba 0x29d43924aa583fe 0x2a9e154833094eb) (w 0x2062396c7690e59 0x2ec00c4aa98a6a 0x155c2da4aab8182 0x2abe32a832e955b)) (q (w 0x21ca558c53510dd 0x14c44634ab38a62 0x2ade29888c8956b 0x2ae61c283870a21) (w 0x1bc255dc5351159 0x2af636886f18eca 0x1442372c7650dc9 0x9fc3cc4abf880a))) (q (q (w 0x2b061318281109e 0x1cf2561c1bd05ed 0x122c2884ac593be 0x2b263ae8722958f) (w 0xe6a565c3bd088d 0x1d342fb4acd8966 0x1d3617c85570d6e 0xa62567c04b04e5)) (q (w 0x6bc1924ad1836a 0xa5c0d7829495a7 0xa5e50282f4852b 0x110a502c9d50e79) (w 0x8dc13b4ad5809a 0x2b6639885b295af 0x6256dc383088d 0x2b6a3d1c7ad0f46)))) (q (q (q (w 0xaa414b4adb870a 0x294c368429794e2 0x2952368c38d000a 0x62153c29d054e) (w 0x4ac0b141a98352 0x29c62aa860294a7 0xd1a56ec12702c5 0x71c4284adf8582)) (q (w 0xbd417b82a911c6 0xddc36286570d5a 0x210c29c88448caf 0x15862b8856095c3) (w 0x2102571c535115d 0x27ec2a74ae58a6a 0x2b9e22e855293f7 0x1d12574c04d088d))) (q (q (w 0x12dc30047458e2e 0x2bb6242850b15d7 0xdda577c405087d 0x1e0a4ecc2f513b2) (w 0x153a578c83900c2 0x144c482c15f120a 0x122c563850901ea 0x1444213850a95e7)) (q (w 0x2bde160860695eb 0x153a57cc7690ce5 0x283c3b74afb928a 0x2bfe31e84fb15fb) (w 0x2c061f683f10da1 0x2c0e1f183d90b21 0x142c284804d0821 0xb9c2fe8616960b))))) (q (q (q (q (w 0x275e4eb8372960f 0x17da584c12d0681 0x12e2585c5b5065a 0x1882586c4cb0992) (w 0x162c30085950c12 0xa41ef803a961f 0xee57c87028053 0x11de23b846d0da1)) (q (w 0x1c0e1f780fb09fd 0x2be617382ed067d 0x189a588c0f902bd 0x250e2cb84e51286) (w 0x9da589c1891345 0x1dbc31e4aa5954a 0x2c561f584428edf 0x20ea4cbc9970e0d))) (q (q (w 0x1b0c3aa4b178582 0xc540e686110d1e 0x13544a586270632 0x165c423880308da) (w 0x1e9418d86268d1f 0x210c26680cb099e 0x16041ce80230d1e 0x1d743ac87230afe)) (q (w 0x18f43b587710eda 0x15542af884b0b2e 0x11ac2f385fb0c02 0xbc4298884f109a) (w 0x2c662e785bc8d1f 0x1bd44d04b1b87f6 0x250c3ac84490eda 0x165c18d81830c4e)))) (q (q (q (w 0x1c563a287149343 0x11740c28ae7120e 0x1344b947458f02 0x62c0b180c11556) (w 0x25ce1608602920f 0x624555c11702c5 0x2c7e08c8162963b 0x283421d4b218312)) (q (w 0x14643e34a0d8aa6 0x2c961a0883a9647 0x24fe37c893f0a9d 0x2bea593c4510bbd) (w 0x4543e34b298a32 0x2cae0b781790fce 0x154a596c23915bd 0x13942a74b2f889a))) (q (q (w 0x154c228884e9663 0x18f43b5876d0e1e 0x2cd60ff81e89667 0x1bf259bc16f0f49) (w 0x130c3bac63d0eea 0x26664cc89249673 0x146459dc3630f8d 0x2cfe38a85de967b)) (q (w 0x180236dc6db0719 0x2d0e2af8b418c26 0x279631e89e50e49 0x2d1642785970afe) (w 0x189a5a3c0cb0f49 0x213c2cb857f12a6 0x253c3564b499096 0x2d2e26484468d5b)))))) (q (q (q (q (q (w 0x212a3b9c7730c79 0x24042ef4b45968a 0x15fc390876d0e7a 0x212c2e2884f0b2e) (w 0x15545a584cd073a 0x15fa390c6130c02 0xf24223497b92f6 0x24b21e4c83f0e42)) (q (w 0x2cca390c59708a2 0x139c3d2853b0306 0x1532496c4cd099e 0x25ea4a7c76b129e) (w 0x1bf2599c59708a2 0x2ccc42746fd8e2e 0xe9430986010aaa 0x8e44ca4b338b8a))) (q (q (w 0x24b459988429697 0xf24420883f078e 0x1dda1e4c84b108a 0xcd631e83350caa) (w 0xf261e485210a11 0xf242dbc5b71681 0x24b60b281628793 0x1b3c35b4b4d8fce)) (q (w 0x18f417a87770d6f 0x2d4601684cc969f 0x2bea5a9c449087d 0x36441c4b558306) (w 0x21043d287210622 0x2d444b884cf09ce 0x111c1ce897a8e43 0x25ee2cb84430892)))) (q (q (q (w 0x210c4bd8b331081 0x184c30085550e42 0x171442583c9109e 0x110c42043c98b6e) (w 0x177c38a854c8b6f 0x24d649a857e8e43 0xbe24bdc33b0475 0x2d0c1e44b338d6e)) (q (w 0x2d441e384cc8793 0x178a5acc4cf16af 0x12c4bd4b5b88a2 0x2d762e7839a92f7) (w 0xf2641f88490792 0x12fa5afc1750fcd 0x11441d285df158a 0x1d0c37d84c0958b))) (q (q (w 0x11245b0c5df0e82 0x28e456288410886 0x173c1cd84831086 0x20fc424884f0b2e) (w 0x212c1e4846b0b8a 0xb643084b638a62 0xe742ae89551692 0x1c34222871d0ea6)) (q (w 0x116422b838d0db2 0x211c401883d0892 0x21045b0884f1096 0x213c51c8597158a) (w 0x11ac2e285a90bce 0x120c421849b0a62 0x212441f84290736 0x25565b1884b0792))))) (q (q (q (q (w 0x28e42cb8ac50b6d 0x14cc214842f109e 0x122c24288430736 0x20fc4248955108a) (w 0x212c1e4846b0b8a 0x25562cb857e8b6f 0x2b1638889dd0981 0x60c3f380c50f49)) (q (w 0x76c2c64b4982ea 0x170c4bd850c96c3 0xe6c21484330ba6 0xe322e9c55f090a) (w 0x2d2c16346d58daa 0x21245ae497b83b6 0x10241e24b63907e 0x162c2c6802f0032))) (q (q (w 0x6bc12d85a70b86 0xadc1e081e696cb 0x169c0dd858b0b1a 0x16341e0897a96cf) (w 0x25ee0d8855f0b16 0x1db4224870f0a99 0xe7425f86f50886 0x2d9c4bd82050b26)) (q (w 0x14c441f8849100a 0xf125b4c55f0b86 0x2dae2c5858d005e 0x11443908b6d8b2a) (w 0x164a390c83f1082 0x640ee8b6f8782 0x2d9c5b48b718812 0x213c23585c50e42)))) (q (q (q (w 0x180c51c88430a62 0x12242418b65095e 0x16dc2af83c916c6 0x1c864028849107e) (w 0x54438781650aa5 0x12c023876d0892 0x12fc00c86f50886 0x8142c9839d0782)) (q (w 0x2dc42af85c312f6 0x12fa4bdc55f16ce 0x1d041ce87430df6 0x169c10285df0b26) (w 0x21042288b6b0b2a 0x1c8428c87c712f6 0x210c51c860316ca 0x120c25884af095a))) (q (q (w 0x21244028b630912 0xf2423585c5107e 0x14c442785b70abe 0x162c4b685928e43) (w 0x18842218b6c8e83 0x122c2e986030c12 0x12141cd8429085e 0x1bd43b687590abe)) (q (w 0x210c51c8533097e 0x201439088450916 0xe741e4846b107e 0x21242db855f0e82) (w 0x1aec3b4876e8793 0xd022e9c3330b6f 0x102422146bb85da 0x1c8659b87e68deb))))))) (q (q (q (q (q (q (w 0x201400c8a4d017e 0x6143c0496d907e 0x29361fd844292f7 0x2cde26680cb09dd) (w 0x180236cc6d90719 0x15fc5b1c6090aaa 0x1d743ac87231296 0x165c3b587710eda)) (q (w 0x15544f289348e47 0xe6c1e483fb0b7a 0x1dae2988849107e 0x14c442587230c79) (w 0x1c3c4a34723909e 0x13bc06287e71262 0x21045ab8451099e 0x165c41f85310ed6))) (q (q (w 0x2a523b5c84b109e 0x117c3a2493587fe 0x279642583fb0886 0x2104391c3a50e45) (w 0x213c4258a3913ca 0x24d45708843108a 0x21143b58849107e 0x212441f839b126a)) (q (w 0x24d612885ca8ed7 0x279627280bf0f49 0x26da4a7c94f0c79 0x20ea4dbc4bb02ea) (w 0x2b8608580fb1676 0x1c1a55ecabd0719 0x4c428847078e2e 0xcec19a883a9677)))) (q (q (q (w 0x1704288821501ea 0x24344274b658536 0x26242a64b679096 0x2dc25c4b698e1e) (w 0x1d0c37d84c296db 0x213c2cb857f0e4a 0x1c8c42546fb9096 0x1c960ba8afa8e47)) (q (w 0x112418d81831285 0x241c1ce84450f4a 0x201439287e70df6 0x213c3a28843107e) (w 0x1a3c4d046fb9096 0x2cf405b82c70f4a 0x18ec3e3809b05ca 0x1bec28985190972))) (q (q (w 0x213c51c87231082 0x201430086050aaa 0x1dac42583c90b52 0x13c207468f9086) (w 0x1a3a392c5bf0b7a 0xcc2347c76b0c26 0x20ec57083318b6e 0x1bec4838b3d0fce)) (q (w 0xd243a287231082 0xa6c31d884f09da 0x12cc30086050aaa 0x210c34784cf096a) (w 0x1dac1e4883f100a 0xc6c5a345b79096 0xe745a2468f94c6 0x18042aa85b7099a))))) (q (q (q (q (w 0xdca37dc76b0c26 0xc6c0c186271252 0x24e431d87a50692 0x165c37d84cf0966) (w 0x21242db8613109e 0x1dac1ca83c9107e 0x5f450645b79096 0x51c1d284510f8e)) (q (w 0x259c31d83eb1082 0x148425c85090a16 0x28e442583c9109e 0x1dac2db88451086) (w 0x1d7437c84c2828f 0x12e631e83a50ee2 0x51e3b58613028d 0x12cc4b384b91081))) (q (q (w 0x212c4218147099e 0x51e2db88450ed6 0x254225cc96716ad 0x6406a87e702de) (w 0x1e9420580f5014a 0x12cc49c85090a16 0x21045ab8451099e 0x51c1ca8849100a)) (q (w 0x20fc3b585b7108a 0x2d9237cc84f0c0a 0x21141e486f9080a 0x12e237cc6050b6e) (w 0x51c37c84b5096e 0x1dac41f85b7108a 0x10144b88826828f 0x201454d8531108a)))) (q (q (q (w 0x51c57289cf107e 0x18f457e84fc828f 0x16de1d2843a8973 0x8ea37cc3a511e9) (w 0x188237dc33704ae 0x20fc5b58a390b2a 0x1d0e1de84cc8e47 0x2c8a3a2cb43028d)) (q (w 0x29404d854d02ae 0x1c8c1e1801913ca 0x1ba43b6870f0eb2 0x20143a0839d11ea) (w 0x213c228883f1092 0x1bec30086091082 0x211457288050c0e 0xffc21383fb0856))) (q (q (w 0x20fc42487450736 0x157c2de804f07d6 0x51e1e48147140e 0x158a374c30b06ed) (w 0x6942b045638712 0xb2e0d182ca8ac3 0x7b20f3c19f03cd 0xe1c24941ed833e)) (q (w 0x185e2bb86168927 0xf122b2c1a50ac9 0x68c16443c58706 0x125e1c384968593) (w 0x8f211dc1a10475 0x684120423d8342 0x8fe0d0823e8483 0x1252207c385081d)))))) (q (q (q (q (q (w 0xe1c24c4495870e 0x7ae0cf81ea8933 0xb1a1e3c383078d 0x68412142c78346) (w 0x104e1c284128487 0x10422eac5750ba9 0xe142064411870a 0x169e2b985a6881b)) (q (w 0x2c1a37dc1a114c1 0x66411247238aee 0x168e2b585a2844b 0xec2308c56f0c21) (w 0xdf41fb43b186f6 0xfd61be83f487ef 0xac2113c199044d 0x66c15742b18336))) (q (q (w 0x7360cb81cc855f 0x11f22e6c56d0b99 0xdfc23f447d86fe 0x88e0cc822288ff) (w 0x73a0e8c19703a1 0xdec1d741cf832e 0xeb61bd83ac875f 0x15622adc19d0ab5)) (q (w 0x6742ae4559833a 0x14f629e89248abb 0x87a3a2c0131439 0x14cc4bb421f8332) (w 0x1db61be8b008ed7 0x11da3b8c5351419 0x14dc4a8447786fe 0x19263248004900b)))) (q (q (q (w 0x12325c64b0009 0x191400246438c86 0x1632380048c8b 0x69a323c67d034d) (w 0x1a040d3467d8cfe 0x1a0634181a68cff 0xb7a0d3c685034d 0x1b4c1c642df8d56)) (q (w 0xe3636b838c8d07 0xb7a31ec7770c79 0x1d7433142df8ed2 0x199638b86648cc7) (w 0x199a336c7170cd9 0x1b3c33746678d9e 0x1a163b2871a8cdf 0x1a22355c7650db9))) (q (q (w 0x1d9434846898eca 0x1a4e3b386928d23 0x19f2321c7670c85 0x1d9c341467d8ece) (w 0x19163ab86448d07 0x1b5233fc7570cfd 0x1cec00246cf8eae 0x1a0639d8680800b)) (q (w 0x19721c6c73b0719 0x1c34370465d8e1a 0x1b5638686f28da7 0x192236bc70d0e15) (w 0x1c3436c46498e1a 0x197e361865e8db3 0x62325c6c30c95 0x6b400c419f833e))))) (q (q (q (q (w 0x6960d28018835b 0x620cac1950031 0x68c00c41a18342 0x6ae0d580188347) (w 0x62361c8130031 0x1f9400c46dd904a 0x1bce41580188dc3 0x62385c8370031)) (q (w 0x1f1400c470d9066 0x1c6e41780188e2f 0x6ea00cc77f0031 0x440dd400b8016) (w 0x5600a81ba8023 0x156a0ddc8150375 0xe042ac455b8702 0x15761c0855c8ab3))) (q (q (w 0x15622adc5690ab5 0x15a42ae45598ad2 0x150e44985428abb 0x159239dc3890ac1) (w 0x12bc39145658ae2 0x6961c481a48e47 0x1b0a0cac8110329 0x224436e46c386f2)) (q (w 0x6ee44981ba8dbb 0x1bca370c7ef0dc1 0x228c38546f3912e 0x1c3644f870c8e17) (w 0x1c6a38bc7cf0e2d 0x1e2400c471b9136 0x1d1600387448033 0x258a2a0c5411671)))) (q (q (q (w 0xe7421f475793fa 0x16de1f785b68ebb 0x7a23b2c115144d 0x2c0d141e9804e) (w 0xd3c1b947678022 0x166c2ce895c8ed3 0x1dde025823e8b37 0xd1c1a08257047d)) (q (w 0x1f1649886c48eff 0x110a354c6490d51 0x3d40b147cf87f2 0x204e35b82f48fcb) (w 0x181a40ac4ad15d5 0x88a257c603095e 0x27c434b863f021a 0xe7c12584230db2))) (q (q (w 0x13ec2808041074e 0x1c1c21d85af0b6a 0x1dcc4c786ed0e62 0xfbc401883d108e) (w 0x209e08b8340904b 0x58a415c39d0e81 0x3340d2482f822a 0x1f141bb483381a6)) (q (w 0x20ee0548492906f 0x189a483c1f90c99 0x289a492c3771252 0x24a600880150016) (w 0x2224a8c29b14e1 0x364513496384f2 0x11ac285497781a2 0x57a4f2c0f51343))))))))) (q (q (q (q (q (q (q (q (w 0x1db2506c98f0ca6 0xe7421d476d88f6 0x29863668372943b 0x1f9a538c7c506e5) (w 0x28742664aeb82be 0x168a50ec46b09e6 0x14322d1c67d0e52 0x27c5134729825a)) (q (w 0x28343f34afd96a2 0x27c0268a269603 0x2c1e5a885090a16 0x141c2214b238902) (w 0x192c37183ae9673 0xddc32885e4875f 0xe9c02084768ca3 0xfbc41285b511ea))) (q (q (w 0x1cb42288803108e 0x20964c786ef0ede 0x11fa494c8491251 0xfbc27d447f957a) (w 0x2bfe1f78afe957b 0x23d459ec0210761 0x2d1e228894e9687 0x2d96295852d0735)) (q (w 0x2d0c47a857b0bbd 0x1cb4377873d0b5e 0xfbc3b7898f1262 0x13842e283c9109a) (w 0x120c5b64b4389aa 0x193439c4b6b8c26 0x10ec36f8b3c96e3 0x2dce27085450d06)))) (q (q (q (w 0x1e925bac18306e5 0x2dde51c84e5136e 0x2de62288b470aa2 0x210c5bdc4750981) (w 0x154c0c187a5136e 0x17d4168837296fb 0xa240d3860d062a 0x287436c8987050a)) (q (w 0x133c51c84e10a8e 0x2de428b851516fa 0x1bf4377893108a2 0x18f4366898f137a) (w 0x20f440189c90e96 0x11ac2664a1d908e 0x23d427d839d16f3 0x2dfe0f881a696fb))) (q (q (w 0x2e0626680a3092d 0x154250eca1d109d 0x213c2288945136e 0x26de27287a51472) (w 0x10ea5c1c0c50fcd 0x26dc5a34b3d967a 0x2e165a48afa936f 0x130a4dbc9b7109d)) (q (w 0x24cc4264b87874e 0x2dcc1dc83ef1713 0x177c2ca85971096 0x263c3b986ef146e) (w 0x1b7c2a284d51686 0x20f442384e10d06 0x2d0e2e285150a2e 0x2c0627a80c51601))))) (q (q (q (q (w 0x16f25a1cb43109d 0xfbc4268b8b8abe 0x211c4258b7307d6 0x135428a8517107a) (w 0x192c0828b82971b 0xea45808501007e 0x94447683ef11ea 0x2e342cb85df0bca)) (q (w 0x1dcc50786ef146e 0x151c401876f131e 0x13943d286db0a8a 0x211c27086cf0e6e) (w 0x2d0c28a8517107a 0x287451c884f10a2 0xb6430843a9936e 0x2d242a942d98c4e))) (q (q (w 0x11444c789bd1603 0x18025a1c3a9109e 0x18825c1c6130906 0x13cc47a42d985b2) (w 0x20945c44b8d897e 0x1c74428884b0ab6 0xe9441e88470db2 0xe343a882d90b2a)) (q (w 0x1bbc5c6839d073e 0x27244c789dd121e 0x145428b883d108e 0x26dc5a18843109e) (w 0x180a1d4c3a9143a 0x26de15b88258c2a 0x28761a4868f06e5 0x10ea5a1c5f9166d)))) (q (q (q (w 0x69a5c4c41d0832 0xe7c2614b8d8632 0x147c38486cf171f 0x1d3c2ca82d89723) (w 0x212c2ad86850b16 0x10a4208474f8aaa 0x2e56205850c9727 0xdbc2f14b978242)) (q (w 0x211c0be8b910846 0x2e425ccc451107a 0x2e4641e884702fa 0x142c205811d144d) (w 0x20e42c881e50a12 0x130423585ed05ea 0x14745c487c7073a 0x189c2ca8b910a26))) (q (q (w 0x1adc4228b9912c2 0x272448789dd0c7a 0x154c3b98a370dde 0x2e6e228898f137a) (w 0xe74587846b0981 0x2e6c42884c30abe 0x213c4e4890f13ba 0x2c3e1d488431472)) (q (w 0x10642d785e90981 0x2e644b08b910846 0x1dbc39689c913ba 0x26f42a98773146e) (w 0x147a2f4c451131e 0x16ba384c6cf0e12 0x1c2421184190e9e 0xe7441e884702fa)))))) (q (q (q (q (q (w 0x21342f48b8f0986 0x243c4ee884b161e 0x154c3b7872d1392 0x213c228898f137a) (w 0x17a61d488431472 0x210c2f483a50985 0x17a64e489dd1472 0x27742f4849f0981)) (q (w 0x17a64218a391392 0x17cc2f8809708f9 0xffc49c8afc812f 0x20fc284850b0816) (w 0x484513447d9092 0x1d3e284850d091a 0x2bf621d804307ed 0x17a442784511601))) (q (q (w 0x1c82580c98f137a 0x1c864b680d50192 0x25b620580c9144d 0xfdc57e80010761) (w 0x1b3c5b986df0dce 0x151426e84e10d06 0x1f1c064874e8003 0x12344b680010a3a)) (q (w 0x20f442385a908fa 0x211427287a50976 0x31457540018a26 0xfac28680f507ef) (w 0x144c41e884716e6 0x1e942a384dd0976 0x1bbc31e867b09ca 0xa8c111447d931e)))) (q (q (q (w 0x91c2fa8693034e 0x168436f86d30082 0x2cf42d9846b0c32 0x106458285df0bc6) (w 0x213423e84150846 0x211c41f884f0002 0x138425d84371006 0x1cb44e4874b0a8a)) (q (w 0x28dc4c786ef0ede 0x144c2f48b010ee6 0x24d2000c3a9108a 0x165c2ef85e50846) (w 0x211c2d4884f08fb 0x10642d74693907a 0x17245bf46d38846 0x160442785df0bca))) (q (q (w 0x1bc404b860d0c32 0x155c36986d913e2 0x28dc0008693109a 0x1dcc564874b0e5a) (w 0x20f442389c90ede 0xea42f484bb1006 0x2c042a284dd09c2 0x1bc62458b068003)) (q (w 0x133c378800110a1 0x211428985e91602 0x2d1c42740018752 0xee426643a98002) (w 0xdcc4df854e8bd3 0x15445bb83a88e9f 0x1144000898f137a 0x4845634001909e))))) (q (q (q (q (w 0x25b60988b948753 0x164a30bc2e70c2d 0x1632580c1e50776 0xd02583c59307ba) (w 0xd02587c6050c72 0x2b142a74b738c6a 0x2dde0918340958b 0x157c5c584270e49)) (q (w 0xd0c17182c896ff 0x57a5c8c347171f 0xa6c17a46b18d62 0x185415d8602972b) (w 0x2e6e08f83429733 0x2fc5134b9d8472 0x124a5d0c0c9173f 0x12fa5d1c40f001e))) (q (q (w 0x11ac25f4ba5874a 0xe4c1dc8b80974f 0x2eae16089f69753 0xc0a5d6c4110a19) (w 0x148c1cd4baf8582 0x1a541124bb18a4e 0x25142a842258cfe 0x27c25d9c4510d2b)) (q (w 0x58a372cafd0dca 0xbc0f34afd8312 0x23f25dac58d0b16 0x142a47ec4b3085a) (w 0xffc58c4bb7823a 0xd0c05282c89633 0x1a441114bb9867e 0x1d2c2f84bbb8c8e)))) (q (q (q (w 0x16542c54bbd9392 0x2f065a48694977f 0x24a61b283671251 0x2baa3b6c4710ed9) (w 0x11d45d24aeb81ae 0x8bc19f4ba58eea 0x12443034bc38582 0x282c3808b7c978b)) (q (w 0x2f1e216839a96fb 0x20a5e4c2c10681 0x48c0b14bcb80b2 0x180441d8602979b) (w 0x2f3e20284429077 0x162a5e8c6fd0981 0x2cac3904bd3877a 0x259a595c16f169a))) (q (q (w 0x2f444c74b4d8956 0xe6a5eac47517a3 0x96c11d4bd787f6 0xa3433e86a297b3) (w 0x1a8e1f58446851b 0x192a5edc4d70981 0x17dc41c803d0556 0x11ac06587210dc6)) (q (w 0xf3c01184cd075a 0x20f42bf8581073a 0x289a371c8431006 0x1f9c3c083c11626) (w 0x5d40c284450f8e 0x1d940b1472182fa 0x1f9c3c083c11626 0x5d40c284470f8e))))))) (q (q (q (q (q (q (w 0x289a3b2c16502fa 0x101456547818182 0x2f7e0168a1497bb 0x2d325f0cbb10a19) (w 0x1c8c31d4b4d8966 0x13945d087a497c7 0x290c5cf87a497cb 0x1bd45a4854f09ca)) (q (w 0x263c4de80011082 0x11245a48550973f 0x2d264c789bd173e 0x2e7e37a8a43144d) (w 0x10144b38b390a19 0x2f545e788449673 0x210c000884110a2 0x253e224894e97cf))) (q (q (w 0x2d265a48a3917ce 0x2f4c50883e30e81 0x1d925f3c849077a 0x210457d8721080e) (w 0x25042a747218002 0x2f5439088448ecb 0x2f9c4218a39129e 0x20fc2b280011082)) (q (w 0xeb2390c8511692 0x160434180230dbe 0x165c22c84570c16 0x211c4278b4516ce) (w 0x2b244258001107a 0x2c542d7494f9392 0x1b7c22b868297cf 0x178412385b097d3)))) (q (q (q (w 0x1b640f981a70b92 0x182c30686270b02 0x2d9c2cb845908ae 0x200c41e8847109e) (w 0x24c43ac873d0aae 0x1dbc39689c91592 0x253c2a64beb9096 0x1b7a4a7c9310e1e)) (q (w 0x2fa41d64bed8d06 0x160437180230aa2 0x211c4278b450b2e 0x1c3c4258001107a) (w 0x27243a58ac91262 0x1e9426e84e1099e 0x1b8e25d894f09ca 0x1b8c51c8beb0a99))) (q (q (w 0x212c2ab89310e1e 0x21445a4884d0e42 0x1c861c9852e8dc7 0x253e14282890c99) (w 0x70e2ce81c30b01 0xbd22cec4051201 0x12241cd45ed8bda 0xf041da8a27028e)) (q (w 0x28420a3c849107e 0x109c56649018892 0xef44988b68959b 0x2bca5a4c0011082) (w 0x1e9420387e71656 0x2104065897701ae 0x2c5c30249778002 0x1f9c3098b2b0a7a))))) (q (q (q (q (w 0x32c06b8b370f4a 0x2bce1de874307c2 0x11ac1c9882b097d 0x277c2fd86011076) (w 0x442088490e1e 0x157c2d484f11086 0xe540a387409057 0x2c5e2af88490726)) (q (w 0x51c1e483fb0b79 0x112437a8445076a 0x21042af882b0a9a 0x175c5f341478002) (w 0x1a143a8855b05b2 0x115c22c89f1071a 0x1d64396854d0892 0x24c43b7846d0e1e))) (q (q (w 0x211c0a3884d17a2 0x15e442785e7107a 0x51e42180011082 0x142a1c6c5950b21) (w 0x184c2428605014a 0xfe44f5839b144e 0x110c1e083b5080e 0x25142a68449088a)) (q (w 0x20fc5a48147108a 0x1b8c00088411092 0x2d9c5b18b44828f 0x11b437e8ba688db) (w 0x1124222839d131e 0x442089450a9a 0x1b8c0a38b851086 0x28442248bc0828f)))) (q (q (q (w 0x11b600088411472 0x1da415c3fb124d 0x20e401e85830396 0x13340658ba1073a) (w 0x11ac58a84fa80ef 0x115c36d865f00ee 0x211c5e0844908ba 0x13744258597107a)) (q (w 0x263c383884f09c2 0x13943d289c91592 0x442084cf1472 0x2a7c378407788da) (w 0x11b6424883f11d6 0x28e423680771089 0x44208147099e 0x17e45e940778dc6))) (q (q (w 0x248c38c41478e86 0x111c026816288db 0x197e16283468bf3 0x17da157c6a7055d) (w 0x1b643a946a78536 0x2b840858b248dc7 0x1c542a9492781ea 0x2b861ce8988953f)) (q (w 0x16d258ac3c1088d 0x61c0b142218442 0x2cae4c48804964b 0x2eda5a4c1e516dd) (w 0x11844774b638922 0x2da61de8a7691df 0x154a5c2c0a30e85 0x2104498870f1202)))))) (q (q (q (q (q (w 0x2c32480c8430002 0xe6c0598b670c12 0x110c22283fb0766 0x144c424883f173e) (w 0x210403b85190f8e 0x1c3c2a984490002 0x154c5f5884d1262 0x240442189310e1e)) (q (w 0x2f92059c84510a2 0x24061de84470812 0x1cf42a284e108f9 0x2404425884f1262) (w 0x145441e88470b52 0x44208077108a 0xef45d487409203 0x2d12586c4cf1092))) (q (q (w 0x16025b3c84b0aae 0x1aac1d680230b2e 0x213c5b383cf13e2 0x145428b883d108e) (w 0x2b242ab800100ee 0x1594586884b1392 0x210c0598901109a 0x21440008841107e)) (q (w 0xf943a040b3908a 0x2b8425f49018b16 0x263c38786fd0aa6 0x11d400088411262) (w 0x28e442288510166 0x2102059c0b30976 0x79a586c00117ba 0x142c01580f515d6)))) (q (q (q (w 0x29be537839a95d7 0x212441f8aeb0902 0x2c8c5374aeb877a 0x244c3878553099e) (w 0x81422483e315d6 0x15945e985931422 0x212441f83bd161a 0x210405980770a26)) (q (w 0xe742614a6f8002 0x154c2248aeb888a 0x24c44c7870f0dfa 0x2c3642180011082) (w 0x29be5378a3914de 0x16f42a985c5167d 0x2c8e59c84050892 0x2c8c4268beb1291))) (q (q (w 0x4420884f0b2e 0x158c05980770a26 0x2c8e4288a6f1096 0x1d1c07a867b07ed) (w 0x144c20286930a1a 0x2f921fbc0011082 0x155c5a2839d11fe 0x13943d283f7109a)) (q (w 0x21044288a3909c2 0x29bc42580b30002 0x1dc59184a30a8a 0xfde18a864c8167) (w 0x18ec21784290cc1 0x2cdc2ff89111252 0x21241c883950e82 0x23bc2f14693877a))))) (q (q (q (q (w 0x18ec24185c50736 0x19ec51b8a1d15e6 0x154c38c87130d9a 0x20fc3498a110892) (w 0x14643e385131092 0x2cc4278077108a 0x1d02349c0011082 0xf8c0a348ef9686)) (q (w 0x184c4778a1107c2 0x2cc1de88490d26 0xdda0a3c0011082 0x1b142a986270bba) (w 0x272449889bd121e 0x51c5318693931e 0xa6c4934147909e 0x1f9c41c8a0d169e))) (q (q (w 0x1e94062868f0196 0x51e422814709ca 0x2c5c1e484091715 0x157c2fd883b0726) (w 0x175c2d743c98b52 0x1a143a9855b05b2 0x154c22c89f10db2 0x13cc4de890f0e5a)) (q (w 0x2f444c789c90ede 0x210c51c83c9109a 0x20f44238579028e 0x2cc2f380011082) (w 0x1dc42285150a2e 0x257c16c4147909e 0x154c22c86d90ea6 0xb7431143c9928a)))) (q (q (q (w 0x193418a83730d1f 0x1b144c382850512 0x1b6c4e48931121e 0x145428b854509c2) (w 0x212c2cb83c90b2e 0x145c28a884f028e 0x200c41e8847108a 0x51e05985e700ee)) (q (w 0x289c06a8b2b0fcd 0xf2607a83bd013e 0x20e40af893d14b1 0x289c06a89770fce) (w 0x18043038609014a 0x24e43d283c90ac2 0x142c4b383f901ea 0x122c2678509142e))) (q (q (w 0x144c424883f0de2 0x21040a380b300ee 0x1c542f240018002 0x51e22e8ae70167) (w 0x451c80011619 0x2c4c41787808003 0x60c0ba87a50fce 0x211428c87c702ca)) (q (w 0x44bd800100ee 0xf2623a84be80ef 0x5f43e38b2116bd 0x44bd800100ee) (w 0x1de4ca83408003 0xac2378c3b311d5 0x40427e47158d4a 0x1e062ca85e48ea7)))))))) (q (q (q (q (q (q (q (w 0x67a401c55f0e81 0x158241fc02b0146 0x211e11a827503c6 0x2a4429980d510b5) (w 0xa0413a88389093 0x1644431484d84f2 0x28dc2f285950b2e 0x14cc4f685530e26)) (q (w 0x454404471390b6 0x2172427cb1302c6 0x45409587c91652 0x249e228886691df) (w 0x101c42c89299292 0x2bec47785130a1a 0xd8c3e4493d9012 0x6243c1495f8a32))) (q (q (w 0x1c3c28c8ae70f92 0x219c0b1893115f6 0x2024477893d10ba 0x24f620389f491df) (w 0x14cc42e885b0256 0x23bc4bbca670a62 0x11b42a948ef9012 0x244057497b8636)) (q (w 0x93c07184a705ae 0x50c0a084fd03ea 0x19bc380837306ea 0xd3c38c870f0d9a) (w 0x2be49388588123 0x2442a8844915aa 0x214c42e851911de 0x454094812b0f92)))) (q (q (q (w 0x25dc42f880701ea 0x129c34340919012 0x5040fa824f0842 0x30442740e38286) (w 0x1e0c3e487e90f4e 0x6140be81750306 0x44c404414382ca 0x93e389886683eb)) (q (w 0xd1a210c0c50f4d 0xac0d044a7846a 0x20e413982750096 0x19be42b827904fe) (w 0x10864f684e50841 0x1a1e04f81430121 0x157c2e14713800e 0x1a0c32c8030943b))) (q (q (w 0xf5425081fd083a 0x189407485530a9e 0x198c4de84c10c4e 0x1b1c36589df121e) (w 0x215418d83770d8a 0x135c0c1853310be 0x1e9c06a801b10b6 0x27c38988090182)) (q (w 0x7f60a185508063 0x22401280451011 0x219a32cc09f0116 0x213c0158713909a) (w 0x7f2426c5190f92 0x1964224884d128a 0x7f6298816104f2 0x14cc26b81791291))))) (q (q (q (q (w 0x354060885b0f4e 0x2c7c09587c91012 0x196422481fd10ba 0x58404f803104f2) (w 0x85413940318f06 0x196622e886683fb 0x219c18d846d15cd 0x135c29980310cde)) (q (w 0x3043d380d510b6 0x2460b089a30122 0x7d2236ca8310c5 0x5ec3e441f5822a) (w 0x5fc3d380c103ea 0x2022018c0310122 0x14cc42d80cf12ee 0x112422280ae8123))) (q (q (w 0x594389824f005a 0x354016802b02c6 0x8e41a341f58062 0x19be21088ee849f) (w 0xc40b18165001e 0x1d6c42e471383ea 0x153c3e485130a32 0x277c3c1870f0312)) (q (w 0x219c3b584c308ba 0x1e9c42d853309ae 0x202405d80a3019e 0xc40b181650e26) (w 0x1c4e222839d03ea 0x33c3d384d710b5 0x7d4048475b8176 0x11d4202885c8123)))) (q (q (q (w 0x18142c588690aca 0x16543048863088e 0x189c3128943073a 0x243c18d876b0982) (w 0x1c443d3885b13be 0x28c05080cf0e1e 0x219c47785530176 0x215c38984490842)) (q (w 0x7d4018816302ca 0x11444a444218122 0x58c0b289288e27 0x1d6c21088590122) (w 0x59433740918062 0x7d4018809102c6 0x24603988588063 0x7d6272831b0e9d))) (q (q (w 0x108608181070c95 0x1922337c5bb04ed 0xdca3a7c1050212 0x69a3adc34b0626) (w 0x14423b5c27b04fa 0xb8c1a3484d825a 0x2022477c343109f 0x24a643080150022)) (q (w 0xd0a4a2c3190c99 0x2c49449778246 0x12d425586009253 0x9da531c55f1473) (w 0x8dc537caa503d6 0x2c3601887e895e7 0x9da589c9ef128d 0x142237dc2750df6)))))) (q (q (q (q (q (w 0x163258bc50d014e 0x10942094b2183ae 0x4a409288089647 0x16fc214840e9653) (w 0xe4c2764b2b8b86 0x1b8c16c44eb89d6 0x13b6430892885b3 0x54a371c2c50681)) (q (w 0xa2494c3630236 0xa604280890412 0x249614085971249 0x160e31389530b05) (w 0x2660aa809902b1 0x215c40489951789 0x2cde0eb826e92a7 0x2ce61a180a5067d))) (q (q (w 0x2cfe04f8ad51011 0x272c5a1c3b50735 0x2d7e2218a84968b 0x4ca5b3c1bd04ed) (w 0x2a14203813d013e 0x2a6a5cfc327125e 0x85410e8a9b84ee 0x474518802b052e)) (q (w 0x101c07a8b9f0f82 0xfe449c8a8f0622 0x28bc514892f150a 0x2a1c55085370fde) (w 0x249419c8a9a852f 0x234c25a87ff0c76 0x133c3f78a85145e 0x243c54187fe9537)))) (q (q (q (w 0x2a6c2e285af0e5e 0x28c40bc802b077e 0x1fac0918a9d0f82 0xfac2678557052e) (w 0x2a842838505080e 0x24e45478311150e 0x28a44978a8507f2 0xa5e29b87ef145e)) (q (w 0x182452c88130ec5 0x200430386010536 0x2a1c2bc8561052e 0x24e454783110a0e) (w 0x28a44978a8507f2 0xa5e29b87ef145e 0x12d43138a5d0c09 0x164446985650b2a))) (q (q (w 0xef4518802b0b26 0xc4414b87fb013e 0x101c2838939151e 0x28a45178a8707f2) (w 0x14dc3f7892f150a 0xd241ba4297899e 0x9c613c8270896b 0x120454a4505837a)) (q (w 0x28a449787ef0736 0x3645484813945e 0x142c04f82971462 0x101c21e84cd11fa) (w 0xe6c2408a851026 0x24bc51487ef145e 0x204e542845f08c2 0x2d7a52ec09f1461))))) (q (q (q (q (w 0x27ac2854a839026 0x2a1440984449537 0x34406c8a309027 0xecc4094a319452) (w 0x2a42409ca29150a 0x28a426682971462 0xa5e542892f080e 0x142c14b83bf14b9)) (q (w 0xe6c4f58481052f 0x1fbc5148a2f1026 0x24bc541840707f2 0xfac21f4813950a) (w 0x297617382c89463 0x142233fc67f0dcd 0x2a145148a17052e 0x32c5484297925e))) (q (q (w 0x24ac18d830d151e 0xa2c2f287470d9a 0x1ffc22e8597030a 0x1b9e409877b1452) (w 0x1d0c14b852111a5 0x1fec1de87ef145e 0x24bc5148a850dce 0x1b9c56587fa852f)) (q (w 0x2c1a409ca29150a 0x101c2b2839b107e 0x12044098a8707f2 0x24bc51782970916) (w 0x2a1437387fb0fde 0x20fc26642979452 0x16540de894c8dcf 0x1612409c58b0b26)))) (q (q (q (w 0x14dc14b458594ea 0x24be1858a98852f 0x142a514c4811535 0x24ba517c6050c5a) (w 0xd0c1a383490536 0x276618589d8925f 0x68a53ac9db06ed 0x12b45e34a838142)) (q (w 0xf64542c5110a1a 0x1bea543c4470886 0xb4015844714fe 0x2a3e14b800701aa) (w 0x29bc0f581af0481 0xb9c1634a918df6 0x111254cc6070c02 0x2c8e2238aa19646))) (q (q (w 0x2d7e13b804b0df5 0xd3c18589db06e5 0x111c1de8a6e93b7 0x2e7e0b1804d0096) (w 0x58c06a812b1551 0x29f45358297019e 0x2e9e24586069743 0x122c30082e70c0d)) (q (w 0xb9c163860685cf 0x35445242e78916 0x2ede29a82970a66 0x1eba5e0c2331721) (w 0x9d413c80c513b2 0x14cc29a88a5052e 0x29941548ba102ca 0x33c5e08818978f))))))) (q (q (q (q (q (w 0xa5c5e3886f025a 0x29ac2998535114a 0x9da5e3cbb705e2 0x33c5544bd1809e) (w 0x2edc5e38ac717a2 0x14cc29a88a514d6 0x49c5544bc7852e 0x2f4653582970256)) (q (w 0x229414b80cf033d 0x2f1c54b85330a6a 0x1f425eecbb717a2 0x2f960b2818913b6) (w 0xddc5f3c27904e5 0x275402786c517d3 0xc2c29482f70a1a 0x6f45d081650326))) (q (q (w 0x2f7406287af178e 0x14cc4528bb717a2 0x2f945358535052e 0x229406287af10de) (w 0x2f445e381bd0a66 0x14d414b8ba1176e 0x2f1c119892e978f 0x2f445ee80c50f5e)) (q (w 0x14d44528297176e 0x2ede5d081650a66 0xa5c5db80d714cd 0x2ede2998535114a) (w 0x2a1a5e3c1df0df5 0x2f764dd8bd1880e 0x33406988b9110e 0x2edc29980d717cb)))) (q (q (q (w 0x22e45424beb852e 0x111c22183d9127a 0x2edc2998013080e 0x13941da8812950b) (w 0x10141a085651522 0x2a6c288850b0c6a 0x22e45f5885b0d7a 0x1ec405180a1110e)) (q (w 0x2edc54289bb0176 0x28c5178533052e 0x2a1429989bb0142 0x6840cf8276945f) (w 0x2a1451780cf1523 0x28be14b8bb715b6 0xbdc2da857d0bc9 0x22ec4ea872b146e))) (q (q (w 0x24ac58186c50d92 0x1e3445f84690d7a 0x9e40408215117a 0xfac20283f90892) (w 0x111c222827504ee 0xb401580c11092 0x5945f58a2f01aa 0x2edc14b853302c6)) (q (w 0x49c5478a909093 0x2b6c424812d0256 0x29ba424c297176e 0x111422183bd009e) (w 0xaa430388cc9257 0x3143d989d90536 0x1584119887310ba 0x111c2658adb046e))))) (q (q (q (q (w 0x208406b8a6f009e 0xa5c5db80d5019e 0x14cc2988849116a 0x29d2517c27902ca) (w 0x9dc0de8a858616 0x28bc1de8447009e 0x217406287b304f2 0x354067882101ae)) (q (w 0x14c44248533116a 0x28be0b28297176e 0xaa42ab858505f1 0x6c41638607119a) (w 0xef426581eb0ac2 0x2324223839d1352 0x21cc0de8237009e 0x28bc51a827504e6))) (q (q (w 0x208406b885d15b6 0x14cc45a80d5019e 0xa5c5db85311092 0x35c0678821173e) (w 0x2edc42488b501aa 0x158614b85330a62 0x161606a80cf1041 0x29ac1de82970bf2)) (q (w 0x8140f348498ce2 0x29d24d4c58b0b26 0x276c3ea4a2f838e 0x27fc3d9811510e6) (w 0x29d60b180c50b0a 0x31453a81830f65 0x19c414b81c701aa 0x212455a8561108a)))) (q (q (w 0x19c406b82969093 0x29d4424885c94eb 0x5fc51748498a62 0x16f253ac30b04fe) (w 0x1642547c5c317b2 0x33c3d14b9f87ca 0x164a5ecc7b1176f 0xd3c4d84beb877a)) (q (w 0x3d409689fd043a 0x210c14b8163052e 0x101445e81790ac2 0x14cc53e8849088e) (w 0x1363 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(20,7674741838960152158348),(24,12215115830),(29,2842911),(59,73449401725068866288173190),(72,927841582420713503),(75,916177787583101432530488442964),(76,8117414157133615882380),(87,113261912137782),(89,1589832797848731696),(113,212523165492200682788326650029407069528578917757329434),(155,981886983952629915),(156,117661569892447),(161,12214255649),(163,34155991750267352478122001),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(225,1612345298024587305),(230,10846928735012546469894),(231,10847144907794660253702),(232,10847144912192706764806),(243,819750800968704134),(244,1035923583082487945),(245,1035927981128999046),(246,1035927981531652230),(250,423388946534498329),(254,11812593707),(271,2170465435547780508135207559380998),(272,13355924648406880313355),(273,10994520702001000833034),(274,2150183021712667094620374800023562),(275,10994736881380184383498),(285,837765199746654346),(286,1053944579064430763),(287,1053937981860438154),(288,1053944578930204810),(289,1053944579064422538),(295,1058448728715903115),(312,96218677297201),(326,2271877479334687806636249575604240),(330,11879694480),(331,1294431),(339,16616688732438838669006218255830958086),(343,14757656497436332810258),(344,11289920815357093109778),(355,837769598330101906),(356,1089971177462849682),(357,1089973376486105234),(364,7626468292737746201264895734382658),(367,126034796609696959604080660),(371,73450582456316567458594962),(381,6936818046562217615533),(400,12416630936),(401,1441182670238515217),(408,423371354281492506),(410,423370803921633306),(454,127006881923177),(468,8966104026352293486731),(470,12027664488512367419398),(471,2068998919981883390543564107759622),(472,12027736550504451858438),(482,963883583378350214),(483,1035941177416278150),(484,103367400751576146292432966),(506,12175256455500821782538),(507,15089887043596184780834),(518,1053962173398221003),(519,981897982156300426),(520,1053955576194228362),(521,1053962173263995018),(528,123615100291544634567647238),(566,113647513365766309310562358),(571,2028466291749516060052333485178886),(574,61146779980865764650456421484267634754),(575,2312442308819152052944432278290450),(585,981902380739747986),(586,1089988771796639890),(587,1089990970819895442),(588,1089990970954113170),(595,1058448728716075162),(599,133605831123122),(602,175934544412704),(604,423388948615282714),(629,14564376728),(630,819754099772031030),(642,96218676338727),(670,1288079525166710815),(672,48384350666783),(673,125903880405126),(684,194620672491619),(685,194621209362531),(686,194621209395299),(688,1433695),(689,16242229475),(690,133056612294850),(705,3837386686476415598630),(706,981902926938194010),(717,2129908054257763068531062230843426),(718,129207314800721),(721,2271889873848535090615370251567138),(723,15638003880),(731,826976288808761382545797021775),(741,269902968788159846498022473772),(742,1639371844329504812),(745,423371354281426970),(746,130307833036972),(756,1040450275608510665),(758,11437508310083813441591),(764,932353985255563403),(765,134706483552362),(776,1675403390463148084),(779,134706416484531),(788,68916594069877302637379729),(798,3539038),(799,14351864145614343323654),(800,1035945575932575878),(801,14499438098204019736582),(802,14647012050793696149510),(803,14315123789751604543522),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(807,3449143),(808,4169432579003828797472),(809,3514655),(810,3547451),(811,599232498668484575047677509664),(812,100060994387985),(814,3318031),(815,1094477525197996179),(816,1040449725382910154),(817,3449113),(818,3514649),(819,3547417),(822,3514653),(823,1058470720626352294),(824,14631485535),(828,102815075917963),(829,3547423),(830,14499591230488700059682),(831,12212194965348715659298),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,819742553758810166),(836,3186983),(839,1693410638590050357),(840,3186987),(841,508958440845410336),(842,51683221176352),(844,2629935),(846,2482270),(847,2744623),(848,3547439),(849,13893156939),(850,3186995),(851,1666430276136091730),(852,11326598117525976858630),(853,3187015),(854,2892087),(856,3468402261005726638106),(859,3547447),(860,3383611),(861,1103484725191131290),(862,963853888912826423),(865,80273610948675),(870,3547457),(871,14647165200672710262850),(872,2028448957264014187361744988487686),(873,1630361895557636173),(874,3318099),(875,3318109),(876,14942313105852063088706),(877,15052993570294320398402),(878,80273610948709),(880,711649014735487006),(881,1094478076094660755),(882,3724368744495445259213762556098501381221564482),(883,7969961822627082592394),(884,1441182120549810201),(886,3481935),(887,3514703),(888,8966104026902922125513),(889,1035908187906162790),(890,129206576603275),(892,12322934004626561294410),(893,1053944579131490442),(894,3514711),(896,3383643),(897,856686849419560108616812060701),(899,3514715),(900,247616118703174372530829410332),(901,1089951383434608754),(902,80273610948720),(905,508958440845598752),(906,14352080331592878678034),(907,702641815480746012),(909,1053922586415644778),(912,995415378108162204),(913,16443400371),(914,71335294344911141176180930),(916,990912328102273183),(917,3383659),(918,3416427),(920,3481963),(925,15705358563),(928,1040456873416392902),(929,1040450275608510671),(930,64685206127272410331078795),(932,3416435),(933,3449203),(934,34760565381068207904145446),(935,122407096840658888262115334),(937,104575551798932480008347677),(939,963872580207853600),(941,1441184319908610073),(942,114363102478407),(946,1697908742739918880),(947,68915929865480813025755282),(948,1441184320109936669),(949,14905419600110645796898),(950,2332724719933924086383570313297926),(951,3407966),(952,3246987288378746650656),(953,3473502),(954,2809950),(955,1053937981860438171),(959,8633918497494601515146),(960,1657452763560935472),(977,684627416971264024),(994,2629726),(999,120410483581133),(1010,10738720795),(1025,8966176092744169619654),(1026,396360749821452314),(1028,819735405792378934),(1030,837749804301860922),(1033,8523413684427155767351),(1034,133605831188693),(1036,927821796849270862),(1038,963869287847886934),(1040,981864992377716826),(1042,133605830860978),(1043,846779546229530781),(1045,129206509478033),(1047,87971601817739),(1049,124806851977354),(1051,51680804995104),(1053,9003105606939157643476),(1055,116011497218186),(1059,68613698442100704057581703),(1060,14631043167),(1062,986403780672577695),(1063,851283146058317978),(1129,8412692695292820635842),(1141,1094495120471548102),(1142,1639370194860736556),(1143,102816485294234),(1144,1094495670428688586),(1145,1504246261309063238),(1146,1504264403250921542),(1147,196819561537603),(1148,1441214006924009504),(1149,196819561537571),(1150,1026942225639678146),(1151,120410416398475),(1152,1040456873416532166),(1153,13893189833),(1154,3468402265403773149210),(1155,123616539322239865447612450),(1156,3383655),(1157,1035907085977903135),(1158,522479686094930008),(1159,3449209),(1160,1040440377856114857),(1161,3383583),(1162,2629919),(1163,1445707159580172314),(1164,126454038577241),(1165,2941231),(1166,1035911484763086937),(1167,51681073430560),(1168,10201464921),(1169,238048025903136),(1170,4169428079802247929888),(1171,100060994592822),(1172,8117409653533988520083),(1173,64987437582166171482939526),(1174,10671570977),(1175,6899847980170111877145),(1176,3383390),(1177,1094503917638443206),(1178,269902968788159846498022473777),(1179,3481959),(1180,8412692696941886718105),(1181,3383599),(1182,986406529786921099),(1183,1544786355409322016),(1184,3088737),(1185,34155954856774807549378585),(1186,15089887043596721684514),(1187,193519952723999),(1188,51682952740896),(1189,1693417239149863000),(1190,468422743516700710),(1191,15089945614031377539106),(1192,134156726853683),(1193,601707171482019217629267410998),(1194,1612350795918622790),(1195,126453501706321),(1196,86871082934302),(1197,102816082608267),(1198,2028448957264014187371642338213922),(1199,6973711533054328791094),(1200,63777983365176),(1201,936836693155217457),(1202,1914086473058533414),(1203,1058466873409683663),(1204,118211661652170),(1205,1035914785378320431),(1206,1058466873409495179),(1207,8412670175645416308881),(1208,118211393175687),(1209,1099011914909311159),(1210,13577312593941759467568),(1211,986391685037899933),(1212,113813212455110),(1213,3468384246608290906137),(1214,508963389050585136),(1215,129205167055014),(1216,269902968788123804504984715298),(1217,11142297321521979711530),(1218,119857237327965),(1219,15200626075176979005472),(1220,13893156945),(1221,13577735992232330985520),(1222,1094478076094898346),(1223,3506270),(1224,1044962120431952007),(1225,100615179862040),(1226,8965991420966902775942),(1227,2842718),(1228,423388396711575583),(1229,85769423659067),(1230,1094478076094701715),(1231,13960339527),(1232,120960977158227),(1233,10738720915),(1234,8670739917045080899614),(1235,1288077324331507738),(1236,8523413684433464967302),(1237,84122505445430),(1238,170427993702438),(1239,1697919189174255664),(1240,64684836980664020769153049),(1241,1044962122311065775),(1242,102816283861146),(1243,133605830877365),(1244,87421442768950),(1245,963850593868234838),(1246,3514721),(1247,2892097),(1248,119861130018911),(1249,707150362641645626),(1250,3416379),(1251,6862904954082770862138),(1252,3440734),(1253,120410416455834),(1254,3481903),(1255,117659421892654),(1256,878304192523108507),(1257,14765744323),(1258,3383607),(1259,522465939313590304),(1260,247725470517559321),(1261,2176963519570101116953),(1262,3449175),(1263,3383639),(1264,2547999),(1265,963870386419884166),(1266,120960976576539),(1267,2810191),(1268,117659958689849),(1269,1026942225773822146),(1270,117659958714422),(1271,2892119),(1272,14315123807345938333762),(1273,16309330098),(1274,986406529787314330),(1275,103366643826827),(1276,981864992377716831),(1277,3468402265405652336672),(1278,117660227199034),(1279,842260551895662682),(1280,1058448728581857446),(1281,1062978718233223343),(1282,3023159),(1283,1094504467595583658),(1284,127005875372207),(1285,3383631),(1286,51679194243098),(1287,3416411),(1288,127008023118031),(1289,118211460325577),(1290,1035945575462789254),(1291,990912328639307915),(1292,1044962120432017583),(1293,127005875364010),(1294,1094503917571096746),(1295,1035930179346415677),(1296,1089973374874959933),(1297,15503745190),(1298,1612350795918393382),(1299,783706608773414958),(1300,68916852360329179038236826),(1301,8633787858466026315806),(1302,8929278060856559296542),(1303,3800281511003091755040),(1304,114363102445643),(1305,16309330130),(1306,102816149790859),(1307,3481969),(1308,133605831155925),(1309,14295900304),(1310,127007553347719),(1311,11745411121),(1312,6494024117452704669832),(1313,118211460325511),(1314,8486484158686758821927),(1315,103366643761203),(1316,103366642786347),(1317,226506375364664),(1318,129206576603341),(1319,102816753819802),(1320,102816149790893),(1321,120407261962379),(1322,2028404384168011861222355525255174),(1323,1693416687716180024),(1324,206715971100697),(1325,226503422246944),(1326,1103514961828012178),(1327,13960339591),(1328,238048294404128),(1329,1094503917571219669),(1330,133054732320863),(1331,113261912252470),(1332,990912328639144095),(1333,14631419999),(1334,914333540640047243),(1335,1035927981598785670),(1336,51681073496096),(1337,13208332681418425950255),(1338,463901001343246353),(1339,129206509420683),(1340,129207784136843),(1341,129207314800838),(1342,14362984543),(1343,129206979223647),(1344,175925551824928),(1345,106664641511558),(1346,247724370334842905),(1347,8412701699742960730266),(1348,11745411115),(1349,129205167063215),(1350,1657386792259026961),(1351,8670987639222433071242),(1352,873794544776331398),(1353,13651108582383788974135),(1354,8412701701392228221122),(1355,13826023519),(1356,8966135548799832473746),(1357,8412701701392093954202),(1358,990912328639144083),(1359,1661879945452453920),(1360,8634058125027915120778),(1361,12685009069),(1362,11745444009),(1363,11585073225236054728730),(1364,927821796849270879),(1365,102815075917981),(1366,13355960682153647882282),(1367,1950091627960090666),(1368,113262180687930),(1369,119859250454586),(1370,126458467762271),(1371,128657491050591),(1372,14698438810),(1373,126457662455903),(1374,104576031423286146071412815),(1375,1058466323049865370),(1376,9664077871),(1377,170435509944375),(1378,3468402265407464554528),(1379,1094495120404332698),(1380,3449191),(1381,127008023109834),(1382,8412710712439840768194),(1383,96768768565387),(1384,99517681959056),(1385,101716906582168),(1386,114363102093451),(1387,129204361674891),(1388,1914089222441615402),(1389,1695939),(1390,120407261962387),(1391,1094477526070542490),(1392,13892198471),(1393,128656685744223),(1394,113261375381550),(1395,12987016786332369551377),(1396,113812742299787),(1397,12618509808945588797527),(1398,1094498968963555482),(1399,1058466322915647686),(1400,819750799357165599),(1401,8671005642625087791238),(1402,120410617782426),(1403,1094498968359362743),(1404,134702725243050),(1405,51683221241888),(1406,87421711761553),(1407,3948026620722459328591),(1408,1040455772226904199),(1409,127007620407462),(1410,70730278001252019864174786),(1411,127008761258150),(1412,986391685037965471),(1413,7505387856700126030729720984199195),(1414,12214255646),(1415,8966113030801762697370),(1416,10551960980964577107997),(1417,188572150399007),(1418,127007486197895),(1419,120960977551507),(1420,129207784661197),(1421,129207784562893),(1422,102815008792721),(1423,120407261962397),(1424,1044962122311000233),(1425,1053962173465280650),(1426,87421711761561),(1427,1657386792527921231),(1428,6899902026121131114550),(1429,8670987648019868237962),(1430,8966176068551893532811),(1431,12986931214640310984736),(1432,1585318752055197721),(1433,238047958810662),(1434,1035925232752582790),(1435,1040428282691272873),(1436,103366643761299),(1437,986403780672577675),(1438,6775131975356348764950071230414920),(1439,7674777879852000264246),(1440,133605831123154),(1441,69823878752919380542677186),(1442,571997215002192502084949524634),(1443,508958441114107983),(1444,1040455772629557383),(1445,73450914385104509913620614),(1446,1058466323519676623),(1447,51680805052466),(1448,118761685926023),(1449,113813011087441),(1450,51683221241881),(1451,69521204589670402503540930),(1452,69521167673662057521627225),(1453,1657386792527716400),(1454,8744815162209313816770),(1455,1053944579131490459),(1456,1044962122311065769),(1457,1094495670428213395),(1458,1026942224498704541),(1459,11745443879),(1460,1058472920455176331),(1461,73450361081876885873598617),(1462,73752592536779443454320793),(1463,1040455772629418119),(1464,13466573562360965169186),(1465,121508585685146),(1466,175925887434777),(1467,986391685037965469),(1468,118761685827667),(1469,12618090912057635045463),(1470,8377170021389043361204896317169738),(1471,601710194387062244390360170690),(1472,8929206035155875692742),(1473,133605831139541),(1474,1040450275608486035),(1475,12617996333166656872455),(1476,12322848430735546228806),(1477,1094504467595583690),(1478,14905419602859626168354),(1479,73146911988722182323912850),(1480,8929066404872709161106),(1481,1067481768373346442),(1482,170436315250743),(1483,1058466873409249419),(1484,133605830910133),(1485,846779545692643467),(1486,1058449279075721355),(1487,1040450824424702118),(1488,13825736799),(1489,65894353330339971014951115),(1490,34760417766588171598618703),(1491,1094498968963571890),(1492,8929264583050610270409),(1493,1094478076094898315),(1494,70730278001249820706291850),(1495,1094477526137757862),(1496,8412710713539151020189),(1497,508958441114034208),(1498,8560329705972183711912),(1499,7932816107608004935704),(1500,8929070911221921120426),(1501,2028384577127457100133599765872650),(1502,522480785271013458),(1503,127008761233513),(1504,73146911988719982226849931),(1505,8966176069101918019757),(1506,1094498968963268755),(1507,8633913996643820191879),(1508,1094478076094898330),(1509,6494033124652764766344),(1510,986391133470056605),(1511,129207314809039),(1512,8412701699742423531659),(1513,1044962122311327951),(1514,517965640301740119),(1515,71032804572534009650282690),(1516,5866749238458293338136),(1517,1540282755446358041),(1518,4624931672054957028432555614978134),(1519,126458200129735),(1520,68916852301775236653883546),(1521,1062970472500002995),(1522,66196584762710233854459990),(1523,11745443889),(1524,1441248099434954784),(1525,1040455773166624934),(1526,12064621030353373036610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4a35ec5330d79 0x1ec435e89b1163e 0x212414b80c1005a 0x26ec069885b0a66) (w 0x14cc424829714a6 0x20340bc89da8d7b 0x58c58f812d0e2e 0x164c4d8c6f3038e)) (q (w 0x294c0cf81a51012 0x276c1de89b093b7 0x202429980c517b2 0x289c06a8a5301ae) (w 0x26c656d80d514a6 0x2e824edc3b90735 0x158414b86bd1362 0x212414b8add1092))) (q (q (w 0x21261de89a88d7b 0x26c635e8161052d 0xeb256ec6910c8d 0x2a125d0c37b17da) (w 0x2fb60e38a858502 0xc25f7c42d08d1 0x17d25f8c29701ae 0x26c449e45f58e92)) (q (w 0x2fce350826a927b 0x71c35e81651509 0x14c43d94a8597e2 0x2fde298884497eb) (w 0x158449e8bf5150a 0x1e8a49ec297018a 0x35449e8a2717da 0x5942b080cf018a)))) (q (q (q (w 0x24f65f882970d7a 0x2342513c2a905e5 0x2a162b8857317a6 0x2b2c4d484070349) (w 0xc2c32b4bf1877a 0x132c59d88790502 0x212c4318165088e 0x101c56380c50f72)) (q (w 0x158406b8bf10de6 0x1af449e80cf01aa 0x24ba32bc9b1052e 0xa04374484b82ca) (w 0x16d439986cd0dd3 0x5944258ab3043a 0x1af40628bf507d6 0x102455b8555009e))) (q (q (w 0x3544d480cf13f2 0xef414b89b101ae 0x195c55a8acb0ac2 0x14c442e492f927a) (w 0x24bc2b08bf6927b 0xa5c06b8657127a 0x24be29888ca8caf 0x295234cc69904d5)) (q (w 0x164249ec3810ad2 0x195c49749f9877a 0x27d4203870c925f 0x195c49780cf01aa) (w 0x22aa32bc2971362 0xee4475492f8a6a 0x12dc312839b099e 0xbd414d86050c12))))) (q (q (q (q (w 0x299c4978a97061a 0x29ac57a850b01ae 0x1af414b81610cae 0x1ccc39786b7121e) (w 0xb9c2aa873b0b6a 0x87419383eb01ae 0x102c571856115ca 0x2aa435e81610a22)) (q (w 0x29ac14b80cf01aa 0x14d43d7472f8cae 0x2a5c54d8a6a8e67 0xee44d4492f925e) (w 0x16d42ab8abb125e 0xc3417a86b30e62 0x1cbc53285650552 0x15845728a97043a))) (q (q (w 0x2b8c1f580d714ce 0x1af40b085110816 0xa5c06780d51552 0x2ac2397c65714d6) (w 0x1444027872f1096 0x299c35e816114d6 0x33c06a8aa901ae 0x195c14b80c50e66)) (q (w 0x1cce0e3874c8e5f 0x159439989a91575 0xd0c11c873395c6 0x2a5c14d82c905c6) (w 0x1af40b0856115ca 0x35455480d714ce 0x132c2358297019e 0x29ac397848b14ca)))) (q (q (q (w 0x18d4286474d8cae 0xd1c1a0804f1097 0x2aa435e81610e9a 0x29ac14b80cf01aa) (w 0x102c399474d8cae 0x15845728a970a1a 0x35455486bd02c2 0xaa4265846b019e)) (q (w 0x122c532874d1562 0x35c5338a6b0e5e 0x2b8a0b0c657052e 0x26a42de8abb0aae) (w 0x1d242fb85550c62 0x158418682f50d5e 0xaa4265846b01aa 0x122c532874d1562))) (q (q (w 0x140c14b80d714ce 0x195c535872f02c2 0x5842b089ce82c3 0x195e168895c8a07) (w 0x26ea397c5290a19 0x164a399c0d3019a 0x11242f1474d805a 0x29fc543492f8b8a)) (q (w 0x221c45c89b194fa 0x5843388297025a 0x27d60968be4939f 0x95c11f84071095) (w 0x1ec40608bdc9097 0xa6c05089d993b2 0x27d442d884b0682 0x4b444388b902ca)))))) (q (q (q (q (q (w 0x221c45c89d89097 0x12b428649d9825a 0x101c4facb3b092a 0x216c39982c114cb) (w 0xd1c14d80a113b2 0x212e09681651096 0x2766003800f01bd 0x29f435e85611095)) (q (w 0x19c414b8533139e 0x24bc221456182c2 0x87445e8a7f0b82 0x1ae451b8333042a) (w 0xd3c1ba86c50d92 0x59407a81190fa6 0x15844fe867114fa 0x1af428185330502))) (q (q (w 0x19c2425c161052e 0x22ea497c1611362 0x15542be85950b1e 0x9ac2da85e5037a) (w 0x1b2449d872b146e 0xc6c3d846c98d8a 0xddc1a787d3030e 0x112421e86c906ea)) (q (w 0x24bc45e821d02ca 0x27f445c88871096 0x140c29982810ac2 0x29f41f582970d7a) (w 0x121c4dd443d82c2 0x29d445d8a3d168a 0x14a43d8878d0a16 0xd3c3e981870312)))) (q (q (q (w 0x1ccc42d88871172 0xa742e4893c890f 0x7c0df803f0126 0xccc19785b30b6a) (w 0x24ec35c872b04d6 0x216c24383750d8a 0x101c21e84450e66 0x29f40b28a8707d6)) (q (w 0x22f410e881b0ce2 0x22e4443884b125e 0x14cc140856113fa 0x58414b86bd0a06) (w 0x58429988be852f 0x28c3024161852e 0x16fc21485c2852f 0x194039877a853b))) (q (q (w 0x1fc4030878a80cb 0x3e43e8406580ca 0x1f7a21ec86f0fe2 0x121e43e87ff01f2) (w 0x1a5a281caaf0c79 0xd1a111c2230c92 0x443704561825a 0x1fe400a87f90016)) (q (w 0xbee1b082fa8ce3 0xd0a35cc7650c49 0x2c1c1e246bd9546 0x1cae2af85928d93) (w 0xcfa425c55f0b19 0x804137492f85d2 0xd845dc4201840e 0x26c62568492927b))))) (q (q (q (q (w 0x8ac4e7c5d10b7d 0x1af611486bc93fb 0x22c2497c2e1125d 0x9d2533c45308ba) (w 0x13943ce4a6b83be 0x29f627287b294eb 0x29fe0c0845d1285 0x156a54bc5190f95)) (q (w 0xfbc21d4aa98e3e 0x144457a8410955f 0x35406781a09563 0x2ace119812d1572) (w 0x2dea55ac12d0685 0x155c431493f927e 0xfc41f68476956f 0x2aee2aa859287db))) (q (q (w 0x9d2571c35d067d 0x78c13b4ae583aa 0x2f765728670968b 0x170a595c2351655) (w 0xac4bf4be5846a 0x2fd60f1827497e3 0x8a41198bdd0341 0x9d25eec2730fde)) (q (w 0x13c2de4bf78056 0xe442334bf98b7e 0x11442a8446588ca 0x2fee2cb85e088cf) (w 0x279c21d4bfd8502 0xd8c4bb443b897e 0x279e355864692ef 0x2d525ffc04d0265)))) (q (q (q (w 0xfbc3fa4c0182c2 0x30161f784fe9807 0x142a491c2791245 0x8742d84c078246) (w 0xf941ed89329813 0x303637688f49817 0x303e1fd85cf1715 0xcbc3e0834902ad)) (q (w 0x1dbc19a89c50202 0x2d2c02580470fd6 0x1b8420485c3042a 0x12c424487f51382) (w 0xa6c40a87ef090a 0xe6c5a0855f095e 0xef41e083b5181e 0x12262af87f90fde))) (q (q (w 0x13c050802d0dc1 0xe6c2428b409383 0xf1400484929683 0xf0c24786e09697) (w 0xe6c1ff8b4a981f 0x1c9424886e087ff 0x303c1ff83910776 0x13c4e08607095e)) (q (w 0x157c3fc87ef0b72 0x102c37043ff8912 0x27065d187258922 0xeec4e0862b0c01) (w 0x16fc24483930772 0x27062af83ff053a 0x1fe41ff829d1682 0xf125a0c55f0fde))))))) (q (q (q (q (q (q (w 0x2d0420780071706 0xffc14e89c10736 0x12242af87f90fde 0x2d742af8b82853b) (w 0xa745c587f90fde 0xffc01683c487ff 0x9e404343c58912 0x1f9c34e826b00ca)) (q (w 0x170c10a8237008e 0x4e41ef83d9053a 0x2c1c0de83b90912 0x143a032c55f078a) (w 0x180430380a50c6e 0x20fc30341398922 0x19c40eb8a8f058a 0x2e2c12d87ef0c2a))) (q (q (w 0x4e441d855f0b86 0xeec58380650dc2 0x2e2c1e283930772 0x19c2032c55f053a) (w 0x8dc11889a9136e 0x157c2c98205000e 0x8ea09cc0651266 0x2a415d86e103c6)) (q (w 0x6d430a86010c06 0x4e4032855f0b26 0x24ec39e8a8c8273 0x21c3bd828304d6) (w 0x1ffc2d383e307ce 0x95412c822b0fce 0x165410a81390ce2 0x157c2c98205037a)))) (q (q (q (w 0x26a209cc0651266 0x8c62c982630056 0x9e422a80870ef5 0x24c439e85e10bbe) (w 0x1243fa87f10a76 0x78c37087250812 0x180c15b82310fce 0xf8c1f386150c02)) (q (w 0x17443ff85a70ce2 0x24cc2c982050b2a 0x16fc2e285c300ca 0x19c2118c55f0272) (w 0x81415e829d8ba2 0x16fc03289330b26 0x8c6118855f0272 0x8c430186150539))) (q (q (w 0x164c10281390b7e 0x1962af80651266 0x4e60c1830b106d 0x8c62ab89650ee5) (w 0x1e8a14ec3e30b4d 0x13943d842bd89b6 0xf16272879e8777 0xf7e093812b033d)) (q (w 0x1b821ddc4d50775 0xf745ab43ff81a2 0x135c3df4455899a 0x143e39d86068913) (w 0xb2e18180a10595 0x9ca31bc0cb0fe5 0x194400469d846e 0x82c10282748e4b))))) (q (q (q (q (w 0xe4420989028fcf 0x59e0b3815e92cb 0xd041a182331505 0x5d40c2877a9383) (w 0x1b6c033864a951b 0x15961c485649683 0x1cca41fc387107d 0xe14566473381ae)) (q (w 0x1d9e00a8766959b 0x1c0a5a5c53916f5 0x139c5b547038a76 0x16de29d85b696bb) (w 0x2c125b5c537131d 0xdfc23f4b0593a6 0x2dee29d8ba488ff 0x88a495c0071255))) (q (q (w 0x14fc5c342238332 0x166e2b5859a970f 0x103a21dc53f0875 0x2e8e2de85bf009e) (w 0x2d723b3c1bb0ecd 0x14cc5ed4b5d8a56 0xf2629c83c88a67 0x2f02233c53508cd)) (q (w 0x14d45a34539801e 0x2bfe29d8afe968f 0x211a0fac18303e9 0x14fc4984847801a) (w 0x2e961a7891e8a7f 0x4ca12dc25b0ba9 0x142a5e0c0070012 0x94c4ae4bdb8a26)))) (q (q (q (w 0x7f60fe85b0981f 0x2a1a608c5570b01 0x6f413a4c13880a 0x2c8c4b28a14982b) (w 0x163458385a6982f 0xf7e1ef81629833 0x16fc2de804f0475 0x3340698a908477)) (q (w 0x307654183029837 0x238a60fc4051205 0x545484c218b2e 0x1b242c94c238022) (w 0x1c20486408d93 0x309e1f785b4984b 0x4d23b2c7650c4d 0x27c06d4c29813e))) (q (q (w 0x30b604f83409857 0x17c231bc6370f3d 0x540d24c2f88ea 0x30c62b8800b0022) (w 0x67a619c2b30ecd 0x6ec0088c35802a 0x1afe34086be986f 0x2ce41a1804d0269)) (q (w 0x30ee2cb86229873 0x2d4261ec48b0c01 0x48c2864c3f8916 0x2cee2058b3a9883) (w 0x2eba621c09f068d 0x253c36d4c458056 0x312626d8b4a988f 0x310a1ffc0d907fd)))))) (q (q (q (q (q (w 0x17142f04c43857e 0x3136065879e9897 0x9da627c20b1831 0x74c13a4c518602) (w 0x31561f5851098a7 0x143a62bc1e10605 0xb045d781e1107e 0x2f6e2358bda8a1f)) (q (w 0x1ff262cc04f0885 0xaa417a406580ca 0x24bc1008c3098b7 0x317e1ae834098bb) (w 0x2b1a35dc6bb12e5 0xe6a630c04b009e 0x3545ec4a139426 0x34c3d14bd98976))) (q (q (w 0x543d14c63819a 0x1edc00587b70022 0x319e1148b3898cb 0x31a600a800b0341) (w 0x54008800b1031 0x71c42c4c6b9156 0x246c2c04c6d915a 0xad615a83029237)) (q (w 0x231a637c0f90fa9 0x42c6374c718aae 0x214c10e886498df 0x31d62728afa98e7) (w 0x1efa63bc1610f52 0x208263ac16118ea 0x1f0263cc7170a32 0x1f2a63dc1010216)))) (q (q (q (w 0x283c3814c7d81f6 0x5400586f298ff 0x1faa640c8d10022 0x16ca641c78500c2) (w 0x1843fa4c8587d6 0x32265f9863c990f 0x23aa643cc870f1d 0x23aa1eec3dd07ca)) (q (w 0x1152645c3d907c2 0x161c05081a3080e 0x205461f88eb0c0a 0xf741cd8acd096e) (w 0x142c57a8ab9158e 0x8d455243dd8916 0x1604304895088ab 0x193c5648623135a))) (q (q (w 0x9e462544b7921e 0x161e11a82730b7e 0xdd240ac22f139d 0x5b41b949518502) (w 0x2a0c14b49cf8616 0x2fc06481a0852f 0x21410482929897 0xc3441b42098112)) (q (w 0x32361608604906f 0x552569c1b515a5 0xeec4bd4c8f8a26 0x22fa4bdc7b102c2) (w 0x5844984c9197fa 0x16ac2de88bc9927 0x16ae1f585550b8a 0x21c264ac0c30fe5))))) (q (q (q (q (w 0xc6c5ba4c979516 0x5d464a87b09933 0xdd464c89e9192b 0x326e31e86cd06e2) (w 0x326a64ec1151375 0x11c42ae4c9f82c2 0x1a14367851509f6 0x101439a8737116a)) (q (w 0x94c45285bd11da 0x115c22885c50b56 0x1c1c2f285e108b2 0x22143b9898f146e) (w 0x58445e8555116e 0x268c64e816288e3 0x5f43f987d30182 0x303a2d5c16502ea))) (q (q (w 0x32762f285e108ae 0x16ae0c185ab0f61 0x22fc2cb8471193d 0x328e64986c49943) (w 0x26ea4d7c9af0c45 0x16ac5304ca5818e 0x1542653c1610c7a 0x138436d845708fa)) (q (w 0x115c36d4ca989ba 0x252c4a4860b08b2 0x28dc4de890f1952 0x5843b9898f1392) (w 0xdbc4a7871f0aba 0x22dc4428ca7062a 0x157645f8ca11036 0x188c65482dd0c99)))) (q (q (q (w 0x28dc4de890f0c4e 0x5843b9898f1392 0x22142ae836d06d2 0xa142cb881b116e) (w 0x157645f8ca10512 0x328626e84e10db1 0x3212020c041044d 0x32161398443042a)) (q (w 0x13744a584a915f5 0xddc16a8319193a 0x22dc44285ab1936 0x243c31e86cd1036) (w 0x165c2f284591392 0x189a64dc773146e 0x32a61bb8ca78a96 0x1d5264dc1611935))) (q (q (w 0xb743088cab929e 0xdcc313862309ba 0x25242e38ca0995b 0x32863b98a370bbe) (w 0x1144642cc851149 0x69c65084490bb6 0x210c2d58cad062a 0x9e414082850512)) (q (w 0x1cc4366890f1936 0x22143b9863d1392 0x15742ab881b116e 0x1f4a2aec1610b2e) (w 0x5d40be87f31556 0x32be1bb8ca182ca 0x2bdc31789f7107d 0x27a45d789730582)))))))) (q (q (q (q (q (q (q (w 0x32841b94cb1860a 0x15762ae88be9967 0x9aa642c4491909 0x60c64a40418082) (w 0x32d620585c2992b 0x27a2597c4e1165d 0x179c1654cb79412 0x32ee4dc87f29973)) (q (w 0x15425b7c1e316dd 0x313a642c467190a 0x313e50489b303c2 0x32f6135801f03a1) (w 0x32fe08d82b90681 0x157445d8555189d 0x328e65183769983 0x330e2d58cc113d2))) (q (q (w 0x6f44a78a271551 0x9e41b982750696 0x24c441b864f0d8a 0x330442d89e91392) (w 0x157440d88b70b56 0x2aa643888bf02c2 0x327a65dccbb0f61 0x22fc55488430502)) (q (w 0x19342d08470993f 0x1c7c64f834d0696 0x157440d88b70ab2 0x2aa4421828110e2) (w 0x1245414471917e 0xf0422180870606 0x32a4452878d13d2 0x1794224845108ba)))) (q (q (q (w 0x16541058211041e 0x6f42c9858d1832 0x1cf43ac86a104d6 0x874498863d0d8a) (w 0x2aa4421828108e2 0x22ec2aa888710e2 0x21e45f81610aba 0x2f41cd8b011375)) (q (w 0x1ec424d8b1b0dea 0x27a418d86d9114a 0x112422b845908a2 0x324c3628987195e) (w 0x221c45c88b7110a 0x22fc0b088bb0aaa 0x1c7445e80871942 0x210a238c55d0ab2))) (q (q (w 0x11c413c82811516 0x11c604388bf117a 0x327426e860b0c41 0x85456a83429553) (w 0x6f40f2826b1376 0x1a8455485950b1a 0x23043d880bd0c7a 0xc5418c8349114a)) (q (w 0x114465889e90636 0x32bc1ba844908b2 0x1b1439e8759130e 0x221466188431926) (w 0x22ec2aa881b116e 0x21c65081610aba 0x17ac17a4b01917e 0x26b22f5ccad0c46))))) (q (q (q (q (w 0x6f420c84dd0cae 0x163464285b31292 0x16542cf85d90bba 0x1dcc35b87310bd6) (w 0x206c45b88850c7a 0xa142388ca102c2 0x1d64387885b0512 0x1b146598273042a)) (q (w 0x22ec62789e91926 0x21c13c85550aba 0x22fc58082811086 0x5d40c18cba810f) (w 0xd341a5894488e3 0x1576140837511f2 0x17ae2c687e71831 0x22d232bc4dd0db1))) (q (q (w 0x326c45d49458a12 0x58441b4b01989e 0x2c0442d85ab1637 0x326e583839a9603) (w 0x1ec437a80bd1949 0x1124228831b114a 0xbc4238898706ee 0x22a64ec6c502c2)) (q (w 0x327e5da81ff0406 0x22ec2ca84490b1a 0x210c64885e10bc6 0x2fe405d89ba9923) (w 0x1ec40608c910b8a 0x5d40c1878d0fe6 0x27a447c8165030a 0x324c362873d193a)))) (q (q (q (w 0x324645e8b011086 0x327632386891979 0x2bec65e84a91295 0x191c35084dd0d12) (w 0x15741a6863d0db6 0xc6418a8375043a 0xfac4a2455d91f2 0x16bc289846b09e6)) (q (w 0x1cc43a48afb0be2 0x1dbc30f861b0bae 0x32c44608aa90ee6 0x22dc442855d10e2) (w 0xdd40b080871036 0x11c447c8319062a 0x11c44c3845908ae 0x1d6439e86c502c2))) (q (q (w 0xc342d5837688e3 0x324464986c508e2 0x2072238cb011086 0xbee18e831f05f6) (w 0x8cc52f82970349 0x114462e8609114a 0x25ec56986250892 0x1b1c48782fb0776)) (q (w 0x7845d7830506ee 0x11c439d8565110e 0x124454e42fb9942 0xed43a286fa89e7) (w 0x229422481e11312 0x27c3bf45f188a2 0x29b42214689834a 0x2b5c60e474595aa)))))) (q (q (q (q (q (w 0x4540d2494583c2 0x1ec406089a302c6 0x5f40c187f30fa6 0x127c57d497b82ea) (w 0x186c30f86d9177a 0xd3418c8aa9034e 0xddc22b845905aa 0x22142d5898706ea)) (q (w 0x1b14043881b116e 0x2602536c7590e7a 0xc6464a8375069a 0x115c65489e9062a) (w 0x22ec2cb85e50bc2 0x22dc53688c10abe 0x1cf436284711036 0x22f40b08c930eb2))) (q (q (w 0x2f437a81a494db 0x11443d888a5018e 0x261c4f4831b0892 0x29b44388ca1195e) (w 0x324c362847102c2 0x5944bd4a6d917a 0x15742f8884292f7 0x20dc22b845913d2)) (q (w 0x21c44bd898706ee 0x1b1440d88b7110a 0x16a439d8c930eb2 0x15760b08a6d08e2) (w 0xbec16089f70d11 0xc144f48349188a 0x15746508caf06ea 0x16a42b28c930d8a)))) (q (q (q (w 0x160217dc47114da 0x165c0438471982a 0x17c61548b4e8abb 0x2e2430185fb1149) (w 0x13744d686db0536 0x252434a839d037a 0x167c4a7858b0b1a 0x32b41a585950bba)) (q (w 0x1adc376890f06e6 0x18f43b989c90d9a 0x27a42f888c1110a 0x210c2d58c4f10b6) (w 0x206c17d828102c2 0x108c2e54689916e 0x1dcc49b84708b97 0x584238c279010e))) (q (q (w 0x165c17d82811086 0xa04238884292f7 0x1a2445d859705f6 0x282442d447182c2) (w 0xa0442182790be2 0x32dc2af88c105f6 0xbec140884304f2 0x1a244bd88ba8d13)) (q (w 0x325c45e816108e2 0xbec140884304f2 0x24dc2ae4471917a 0x9e40b0855d8ee6) (w 0xa044218c4f1176 0x17642d8468985f6 0xdcc4d68cad0652 0x1adc398890f0be2))))) (q (q (q (q (w 0x1dcc4e485ab0d9a 0x9d40de81610c7a 0x9e4043881b116e 0x216c17d82811086) (w 0x17c6238868913d2 0x176c45ec5190d29 0x4bc2d887d3116a 0xd0410a89bb0236)) (q (w 0xd2414d827313ee 0x1adc3988cb3135a 0x21c31e87730d9a 0x1a244f4885b08e2) (w 0x78c0de85f110e2 0x16ac0b0827904ea 0x17c617d82811086 0x17c445d82790ab9))) (q (q (w 0xbec140884302c2 0x252436986568abb 0x17742cf81a7190a 0xdcc656834b0bb2) (w 0x21c40d88b7110a 0x179c144828504f2 0x16ac2d4855d0aca 0x1b3417d82811086)) (q (w 0x243c3b987310c7a 0x5844c789bd1392 0x210c13c8cb708e2 0x157439d82fb0502) (w 0x7f22f8c4710b52 0x206c45b8cad0bb2 0x15942f38279010e 0x210c2d585a90aba)))) (q (q (q (w 0x18f436682fb0502 0x272448787730e62 0x2eba043c16108e2 0x21c18289e903c2) (w 0x159439d85f110e2 0xbec14088430aba 0x16c2043c4710b52 0x101458b41fd8e62)) (q (w 0x11c6203883e85f7 0x18fa043c087117d 0x5d4538455d820e 0xbc59145ab8a6e) (w 0x9dc53780070be3 0x181c25784928caf 0x41c037863e8d13 0x115c623481b8206))) (q (q (w 0x216e28c87529087 0x110a1a9c3530c8d 0x15724bdc90317de 0x27a6323855d8206) (w 0x140a536c4e10a99 0x1b141b84503843a 0x1b403386489553 0x2fbe05482c69603)) (q (w 0x30562af86131935 0x2a1a60ec55f0d91 0xcba543c5c30096 0x155c2fb4c85843a) (w 0x325605e89ba9923 0x2d8264bc51315f5 0x157c4db4b61841e 0x30562e78c14936f))))))) (q (q (q (q (q (q (w 0x188c31384a50c21 0x2dc65b885cc894b 0x155c3b7872d0b69 0xb8c17483029937) (w 0xb0e1618bc485c7 0x536079814d0109 0xac25e2c30d0f91 0x8cc5cd46a98d52)) (q (w 0x29461478a509737 0x44632286690221 0x19161bd837f0989 0x6f413382750001) (w 0x24c354466984f2 0xa1c1bb46a98336 0x1afe35f8358850f 0x191a650c28f04e5))) (q (q (w 0x1843cc4ca5860e 0x1e2c22887989953 0x3ec4824a6794ce 0x24604887e8920b) (w 0x1e9a656c0731161 0x1eba657c30d0636 0xa446294cb180e6 0x32ce140891e98a7)) (q (w 0x31a60dd801118d1 0x4d265bc0610f35 0x2f5a09ac0150022 0x2d025ebc5bd070a) (w 0x11ec24e841700da 0x283c1e984fd09fe 0x14643b7869515f6 0xd5c326447b81f6)))) (q (q (q (w 0x241628c89049683 0x283437e84f50981 0x237227ac98f15f6 0xc343c14cbb9466) (w 0x330603987fe997b 0x16e602785b91725 0xc0a5adc28116b5 0x2cc2334b93833e)) (q (w 0x144c0ab40b388a2 0x1f7c07d88ca9987 0x331e4df88f8998b 0x146c36d4cc988ce) (w 0xd541b9451d8a3a 0x1b6c1aa864c9997 0x1cc3f54ccd86e6 0x14544ae4ccf90de))) (q (q (w 0xb2e0ed82ca99a3 0x334e2b7856b0c41 0xc5418c834d034d 0x116c191891f0db2) (w 0x1fa41868a7088b7 0x335608286d094e3 0x335e1c483830b15 0x1a54507841709fd)) (q (w 0xd0a20bc5170ede 0x1640aa4cd9845a 0x2fce1408bf299b7 0x33760088c3318bd) (w 0x337e098812f1031 0x212670c10b10a5 0xd9c66d4ce38072 0x339605b815099b7))))) (q (q (q (q (w 0x339e090811d1031 0x13d25c9c1a31725 0xd845e144f582ea 0x20de14088369787) (w 0xcc2674c0530109 0x119c4334ceb8552 0x33be14d8b4e99db 0x29b2678c0bd0dc1)) (q (w 0x1db427e4a6d889a 0x29244d6476d89fe 0xc3426a86269493 0xd7c1ad867099e7) (w 0x33de186885899eb 0x1c32276c30d09d9 0x33e6008800b002a 0x334267dc17d0fa1))) (q (q (w 0x2d1c2d0859f0a2e 0x33f60be8ba499a3 0x230c40f888912b9 0x235c44e895c99ff) (w 0x33442f24d019062 0x80c0f44cd188a2 0x434087864883d3 0xe745df8b26821f)) (q (w 0xe6c2e78bd6977f 0x2f5e23786d08b9f 0x31a2681c5190e05 0x71c6084d0584aa) (w 0x21e461d887c9a0f 0x342e66088b09a13 0x2392686c7670d11 0x2c42687c87d043a)))) (q (q (q (w 0x32a43ff4d1182d6 0x344e0c187bc9953 0x34560ba81830f3d 0x13d645f84f51195) (w 0x343268bc0610ef1 0x2082686c0151862 0x346600a80110016 0x238267cc8d919f1)) (q (w 0x13943d74d1b874a 0x34664628d189a3b 0x248268fc4e50f51 0x153c2a88d1d08a2) (w 0x5cc0c0879e9a43 0x1dec0b787789a47 0x5e43ef4d239a46 0x45c1a14d258f7a))) (q (q (w 0x34a603988ac9a4f 0x10f2695c4a905b1 0x142696c15f00e6 0x344453a4d2f884e) (w 0xa742224d319a3e 0x1e3c08587849a67 0x13ba69ac15f00c2 0x3640d24d37872a)) (q (w 0x11c43304d3981a2 0x1d0414e87431752 0xef45428bd31202 0xb2a14ecc190af2) (w 0x15cc2c542cb8362 0x34ee5b48d3888e3 0x30d269ec2390b85 0x30d600881bb0016)))))) (q (q (q (q (q (w 0x1f42525c9311495 0x261422888a7120a 0x229c28c87d09a7f 0x1f6c48288c69a83) (w 0x35162cb8a4a9a87 0x2b2c469c38511a5 0x2a5c4394d47877a 0x115c22c8d2a952f)) (q (w 0x252457d890d0eb2 0x1c3a695c5971262 0x14fe22885530a7e 0x21a469c8d3088d) (w 0x10145474d498982 0x51e14181469a97 0xa0e588853d0fa9 0x35360ed820b0b19))) (q (q (w 0x2e4a6a7c1a10b85 0x22fa6a8c385080e 0x1c326a9c7bd09ae 0x2f626aac6f31a8a) (w 0x30c6314bd9818a 0xf762b983dc98c7 0x2aba65fc35b197d 0x14c442d4aaf8a76)) (q (w 0x344629b8d1090b7 0x30b26abc189105d 0xacc35d4c2d8142 0x2cbe29a8b2e8d77) (w 0xa5a1ffc0d707fd 0x6645dd42978012 0x172e2b685ca9777 0x2dc260ac5771829)))) (q (q (q (w 0x2ae45f04b718ada 0x14de29b86b097c3 0x2412153c19b054d 0x14c449f46b18a62) (w 0xb6666982d8920b 0x180223dc53108f5 0x5c14b45318abe 0x14d629a8a6c852f)) (q (w 0x1ac249fc53b1809 0x14ec3b646b182d6 0x11ee0b5847a8a77 0x1db606980cd0341) (w 0x125425683951759 0x2fec4654a6d9562 0x30166a8850c975b 0x221215ec2bd1aa9))) (q (q (w 0x74c50046458c8a 0x354615f81a29403 0x21c26acc1e11831 0x14157487189aa) (w 0x16040118ba0800b 0x2fac102829c855f 0x17a41cd420597a6 0x16065d688c6853b)) (q (w 0x22fa2f4c4d51039 0x6f45124bad89aa 0x27dc04f81a09ab7 0x5cc5734d5d8682) (w 0x357e1148c6882e7 0x9ca6b0c04f04e5 0xc6c4924d6398c2 0x1bcc38687a31acb))))) (q (q (q (q (w 0x35a618d87a29acf 0x154a6b5c28104d5 0x60c3d44cc7998e 0xaf66b482bc9adb) (w 0x231c3d9831b1a89 0x5d406187fe9ad3 0x32c26180869adf 0x3346ab86f29ae3)) (q (w 0x35ce3ed87950ff6 0x35ca6bacd570e19 0x5f40c2817512fa 0x14326b9c2810a96) (w 0x13c4b986890c72 0x2cb41a083470e76 0xd0c1b08cdc9aef 0x241628c89049af3))) (q (q (w 0xeea6bdcadb1521 0x8045d74d7d8186 0xd84098813503a6 0x8cc4c6834706ba) (w 0xb046bb4d7f8582 0x27ac23084409aef 0x101c288850d0996 0x11640368cd48883)) (q (w 0x2524506860b0a2e 0x55266ac90d15f6 0xd8c0c68053192e 0x35e41168cdc992f) (w 0x51c18d877899bb 0x331a6bcc597124a 0x35e43dc89570636 0x1ebc53287b29b03)))) (q (q (q (w 0x3c3df853f120a 0x3c6bb453f8f62 0xc6c29f879c9aef 0x101c456453f924a) (w 0x231c22889f51b07 0x1f6c18d8905198e 0x14fc3dc88e31176 0x35c6c08d571aee)) (q (w 0x25aa29fc001001e 0x4c22048bb9af2 0x1ed466a87be8883 0x24163d987ab0f42) (w 0x1ac416089b50f39 0x1ebc22087b3120a 0xc6c3db879f00e6 0x330a4b5c03d124a))) (q (q (w 0x153c1b180530156 0x198c4de8d4301ce 0x22b436386cb0882 0x1fec18d807311f2) (w 0x22ec4b588d10f72 0x18ea055c00f01ba 0x144c1a48bfd0b8a 0x2bec48f873d0c12)) (q (w 0x25ae1408931121a 0x2ae000853f0155 0x1745268d3f0fe1 0x28c0c78a9d0412) (w 0x11442248513019a 0x27ec36589bd0aa6 0xd241b18d8106ea 0x1dfc1a38341045e))))))))) (q (q (q (q (q (q (q (q (w 0xa040558d67057e 0x1ac43d9405d8002 0x1fea055c79f0f3a 0x2ac18d89251a86) (w 0x1ecc23d87be8157 0x1e843d5879f0f3a 0x4c4055418f8f6a 0x2ae0008129023e)) (q (w 0x174055809f1acd 0x2e842bf405d8002 0x2b24036855708ae 0x24c44e487bb130e) (w 0x63c3df8363173a 0x1e7c03987b50502 0x8be1a48cb28157 0x135405582c10682))) (q (q (w 0x35c27084dd09ca 0x139468b40ab8776 0x1edc22080aa8a7f 0x1e7c29f80731a3a) (w 0x2ae27283bb01ae 0x2634489834914b5 0x4c4025815f031e 0x1e7c05580f5023e)) (q (w 0xeec272828101ae 0xecc4e5839a8157 0x34405587a2831f 0x13941dd8919123a) (w 0x1e7202ec00100ba 0x5f40c18d151556 0x1e3a02ec05d02ca 0x2ae3cd878d17aa)))) (q (q (q (w 0x20043f98bd50fe9 0x25243208d3e8f1b 0x8bc1a1804f15f6 0x30c0658d770f1a) (w 0x2ac64b800100ba 0x2ae02e80cb1aee 0x27d4027822f0685 0x42cb81470156)) (q (w 0x1740658d77001e 0x403080aa828f 0x1740a380c30ff6 0x1fec03988ad14ca) (w 0x40658d77028e 0x2ae007805d0186 0x6841608bd51145 0x1c5c1b183430682))) (q (q (w 0x2a0c1a341478d62 0x51c4108ab90342 0x32c05e89bb0dc2 0xd0415f81a0828f) (w 0x2ac0a3422f8686 0x1e32055c05d0186 0x11443f8491d941a 0x244c4de815f0aa6)) (q (w 0xdd461286c50d96 0x263434483490e76 0xa04065891d0582 0x4a4098804b001e) (w 0x2ac07a805d0002 0x2f450686e0923b 0x2ac48e80f50186 0x32c04340ab80ba))))) (q (q (q (q (w 0x2ac26a805d123b 0x29360658c948157 0x240c6b98b470fe1 0x11c0aa851316ca) (w 0xd8c1a1822f009e 0x30c3e087f90fde 0x5f40b2805d0002 0x1f0202ec0ab02ea)) (q (w 0x33c252dc129023e 0x45c38b4a658186 0x46c3704bd5824a 0x17452d8bd50f82) (w 0x176055817d02ea 0x2dd2055c7751891 0xd0c49883490d8a 0x2ac46589f5009e))) (q (q (w 0x3c45f8d7711d2 0x13dc55640ab8636 0x2d5450688e90e5a 0x239410a82c10ede) (w 0xd8c5ce83430682 0x1dd646586b10fbe 0x1e643ba84411959 0x2ac06b87ff00c2)) (q (w 0x1ef446c88e10002 0x32b2055c05d1242 0x13d44fa8775880e 0x30c5d68d770ffe) (w 0x2ac00780010196 0x28c28540ab80ba 0x13d60fa8513130a 0x264a34cc69906e9)))) (q (q (q (w 0x8bc1a4836309ea 0x174055870d002e 0x24840658bac8157 0x1ffc3ef88cb0d62) (w 0x13d6094811f0262 0x2ac27a809f0e19 0x35bc68940ab80ba 0x17602e80ab09eb)) (q (w 0xc6c3da87ab1a55 0x287c65940ab924a 0x36046ab896b0d63 0x17400080d70776) (w 0x179c482879e9327 0x2ae49280ab0636 0x21e43fd8999118d 0x29f44cc879e920b))) (q (q (w 0x241405584e51a3e 0x1e7c2208cb08157 0x22ec492831b0f6e 0x1cc2208d1c924b) (w 0x13943db879f0a7e 0x1fec2208d288a7f 0x14fc45d892511a2 0x44c980dd0156)) (q (w 0x2ae01e800f00ba 0x110626a896b1209 0x143423585131589 0x13544b5453f8a22) (w 0x22ec38988ac9177 0x1354220853f080e 0x2ac06180cb010e 0x1792055c05d0002)))))) (q (q (q (q (q (w 0x15b46074441953e 0x23dc47d8319062a 0x2b2447c8bfd08ae 0x32cc362873d130e) (w 0x165c14089311392 0x14fe4b584dd09c2 0x82401c8b6519b5 0x287c4fd48bb810a)) (q (w 0xe6a492c5130a52 0x118422f8b6519ca 0x22ee02980131176 0x1fc4228897d0ff5) (w 0x2a343e087f91176 0x5f40ba81631a2a 0x2ac0b280010502 0x22ee29f80008157))) (q (q (w 0x21e406689990ff5 0x6343dc496b918e 0x255c47c81530636 0x25243628349143e) (w 0x142c04e89311966 0x2462492c281124a 0x24944abc4d5123a 0x17445d86f312d6)) (q (w 0x6245dc0010156 0x2496370871715fa 0x249406680bd1a29 0x25ae53287a2924b) (w 0x5f40c281751249 0x23e2055c0ab1176 0x145422c86d9171a 0x105c362834d0696)))) (q (q (q (w 0x24c46598afb1292 0x225441480f5118e 0x2ac29f8879119e 0x1ac245dc05d0002) (w 0x2ac29f88bb0242 0x14fc4ab800100ba 0x27c37946b18002 0x1ac400080ab0a7e)) (q (w 0x1ac6061879c8a7f 0x1d746b848bb822a 0x112422886fd0fe2 0x34543fd897d131e) (w 0x23aec04d1176 0xa043ae49259ae6 0x60c0ba817d0002 0x1d76055853f124a))) (q (q (w 0x5d40c1809f12d5 0x2ae055853f0eba 0x355c3cc8ac108b5 0x2bec20e89850a2a) (w 0x235c44e88311292 0x116e46589310d8a 0xbc426a89b91241 0x11ac06b8d488a7f)) (q (w 0x2bec22d85130a16 0x1bf443e80010a7e 0x2664465453f931e 0x174a492c87d0ebb) (w 0x1f7c1a78cfd04ca 0x1434294848712d7 0x14fc3ff89250eea 0x2ac02e887d0002))))) (q (q (q (q (w 0xdcc16b876a8a7f 0xd3c67e81410db2 0x1f7c4c284dd09c2 0x2274418811508b6) (w 0x24c433586c511ae 0x50607a88cb082e 0x50416bca0d0ffd 0x50607a887d0002)) (q (w 0x40a0812112d5 0x2ac29f80f510fa 0x26643ff414180ba 0x116e43e88cb019a) (w 0x2bbc4728d0f1935 0x12fc039839d1162 0x1234248808711d2 0x143428583eb08d6))) (q (q (w 0x252457d84490a26 0x248229fc98f0dfa 0x14fc335c4d5149a 0x1c3422d80cd0ffe) (w 0x40a0870d013e 0x17605588e100ba 0x1e643ff80cd1ae9 0x5f40c281750fbe)) (q (w 0x22b202ec0ab00ba 0x2d2c1ce8d2b088a 0x112466986450986 0x252438987590dfa) (w 0x1302055c931131e 0x1bf42898d691342 0x21c4c78afb0156 0x2ae06b80c30776)))) (q (q (q (w 0x5063898d4115f5 0xd2448f82791469 0x1f6a22dc2330686 0x6f413c8a2519fa) (w 0x13c1ce827704e6 0x50454b8443088a 0x112457d89c91592 0x94c5fd41419292)) (q (w 0x1b6c4a7864d123e 0x243418c83150952 0x165c47b88fb1a8a 0x334c4e48ac90e7a) (w 0x241429fc9310eb2 0x252457d845708b2 0x32c698879e8eeb 0x347c29e8a7c920b))) (q (q (w 0x1292492c0cb0f3e 0x2494043496b9956 0x194c3ba84d509ca 0x360c2864775931e) (w 0x115c22c85130a7e 0x2496389894915f6 0x1eec3df85571615 0xfac205846b0916)) (q (w 0x14a4506850d0a16 0x32c482879f1a3e 0x1d24396898f0ca6 0x21c27289058ede) (w 0x32c48c499389aa 0x249426a80871326 0x32d222dc45b0eea 0x2ac22d4925846e))))))) (q (q (q (q (q (q (w 0x35c04340ab80ba 0x4ac0a084d508b7 0x14fa0a0c129022a 0x252457d845708b2) (w 0x139450686368a7f 0x22b231bc53f09aa 0x264e224845115aa 0x1f6c46385190d2a)) (q (w 0x3d408f81310c6e 0x14741fb85aa9343 0xa2414287db143e 0x1dd434a89870242) (w 0x233c44a88291262 0x138407a86370ff6 0x268431b89931292 0x2ac07a805d0282))) (q (q (w 0x34406587a28157 0x14fc26a84e5010e 0x112457588ac8283 0x263c4a487130dfa) (w 0xc6c4b043f7810e 0x255c06883f68a7f 0x2ae05581410de6 0x8d40a0c2bf068d)) (q (w 0x5f40ba87c087ef 0x13540ba878c8c6f 0x1e360ba87f08eeb 0x11ac4abc5290a15) (w 0x135431b84c10eea 0x1b4c23e4993810e 0x180422b85550a9a 0xe8c23584a105b2)))) (q (q (q (w 0x334c2cb8d710982 0x26862f3860909aa 0x5940b18d151326 0x24c43ac873d0e1e) (w 0x1dbc396898f0dfa 0x165c4e48ac911ee 0x32c04384d5121a 0x264e0b281631a2a)) (q (w 0x264c4dcc1750ff5 0x264e055816502c6 0x27ee0be81830f39 0x1dd250fc0c3022a) (w 0x1cf43878d151342 0x263c37e89310eb2 0x2b2447b876f0e5a 0x135448685971392))) (q (q (w 0x26e468a80cb010e 0x1dd650f86370242 0x1dd404f80c30579 0x1dd439980ab1326) (w 0x1b8215ec0ab1326 0x18dc08d88f782ea 0xaf404f88f69343 0xaf605589930eea)) (q (w 0x11243bac4451161 0x130c4a4839d074a 0x35c37e88bf175a 0x264e15e88e1131e) (w 0x247a50fc0c30f79 0x33741a481d304e2 0x1ef2138c2330686 0x1c246b884a90a7e))))) (q (q (q (q (w 0x2bec4a4841d0872 0x263c37e88d7113a 0x14fe498870f165e 0x14fc27289051759) (w 0x14a428684071162 0x2c4429e84871196 0x263c32987ff02be 0x238446c827110fa)) (q (w 0x1ef45d6814684e3 0xd242d5831b01a2 0x1c3400b87ff045e 0xe943ba4147857a) (w 0x123445f84bf073a 0x11243ae850b08d6 0x1bf457d89490a26 0x21f4386866b131e))) (q (q (w 0x238402e8271028e 0x17615e89930ffe 0x3d415e899305ad 0x17615e84f500ba) (w 0x116424e82cf188d 0xdcc57d84170662 0x33f408088bd10b6 0x24c4362834f0a32)) (q (w 0x19320a3c98f0e0e 0x267c1e44271869a 0xb5e3e28322857b 0xcc60cd819d0bed) (w 0x68a20bc4751921 0x8d41a385c3070a 0xc6414343f787ee 0x12761f58b52850f)))) (q (q (q (w 0x8bc027800f13e9 0xcca27acab9156a 0x274c6a7453f869e 0x12ec09587328cd7) (w 0x29405386068e67 0x6140c18778814b 0x4a40be8bd48ebb 0x18dc08f89a08eeb)) (q (w 0x24160be87168f8b 0x1fe24c9c557184d 0x35c27a49a182ea 0x11e623c8bd689eb) (w 0x1eba54fc2c11221 0x81c6af4aad82da 0xd1a562c27504ee 0xafc3bf4aeb8466))) (q (q (w 0x4c44fa4b53825e 0x100428449f5801e 0xe0c1c2843e96eb 0xe1c1c184cc887f) (w 0x2f5e08f8050971b 0x6a45c980c30649 0x11c44804c0f835a 0xe3c1c1874088e3)) (q (w 0x150e0d28543181e 0x2e1437381a517d5 0x2dd45824901877a 0x2dd614085e0960b) (w 0xb2a5c2cb690ac9 0x101c4fa42cb96c2 0x25762e4895c96c3 0x311e3cc817f0f79)))))) (q (q (q (q (q (w 0x31260cf81a91831 0x276e4758b8d13b5 0x324609281290e19 0x29ba64ac6790e15) (w 0x104c2234c978466 0xe1c00b8a989957 0x27405c4cb18712 0x29c60b08a70996b)) (q (w 0x1fd43f88aff0ff9 0x58408584fc9987 0x33560c28796998f 0x1ff2672c1750fe9) (w 0x5a43ea4cf182ea 0x34a60c187ba9a2f 0x204a698c0c51ad9 0x245c4e74d3f8622))) (q (q (w 0x11ac57f491782c2 0x3506062875c939f 0x11ac14eca330539 0x35266638cc29a87) (w 0x2df26a7cd570e35 0x2af43fe4b7d82c2 0x229c22888ca957b 0x2bfc3a987dc9abf)) (q (w 0x35c54c4d6782c2 0x283c6b34d69819e 0x1ff26b3c1610ede 0x283c63d893f0506) (w 0x5844c786530ede 0x1fc40b8878a9adf 0x26f459887ba8f17 0x2cc60b0898f15fe)))) (q (q (q (w 0x2cc26b8cb550f5d 0x29f45aa4b318a26 0x34a25aac1610f66 0x144c5aa8b3115fe) (w 0x22c40be81469663 0x220440b88a70fa2 0x34826b9c1611152 0x5846bac98f137a)) (q (w 0x232a6bcc0c51aef 0x23d43ef4d819766 0x24fc2668101073a 0x359c50786ef08d6) (w 0x5841f7876f131e 0x359e0628d288203 0x5f43ea41018202 0x35cc6bc81011b07))) (q (q (w 0x229c42d87d08203 0x406289810090b7 0x144c0628d1d1ae1 0x359c2334d7382c2) (w 0x263c57f89bd11ca 0xa7423581610a26 0x359e6b9852d0a56 0x359c5aac0c516a9)) (q (w 0x34826b3c1010a26 0x1eba6b9c161164a 0x3d46b98183018a 0x263c50789bd09fa) (w 0x35ce0b085130ede 0x4046b980c51661 0x359c39d8d6908d6 0x4062898b55064e))))) (q (q (q (q (w 0x22c2598c6371add 0x205c3e8878d028e 0x2cc40b088a91102 0x51c6c088a6828f) (w 0x58408085130c6e 0x2a640508606828f 0x2d5623580cb1663 0xa74065873b1661)) (q (w 0x26f46908d4908d6 0xc9c3b7898f141e 0x331c55e4b3182c2 0x144c5984abd82c2) (w 0x2af2598c52b0a5a 0x144c14e846b132e 0xa760b0852b0a5a 0x283c6a48b551a29))) (q (q (w 0x1cec0b083270ede 0x144c598878d053a 0x2eca0a3c1470202 0x51c45388cb19ca) (w 0x4060b085130202 0x14ba0a3c63116fd 0x2dfc2af84331706 0x1c861c88720853b)) (q (w 0x263c4de80c51a41 0x26624cbc1610a26 0x11443ff499982c2 0x1a544cc8abd8fe2) (w 0x144c6c04b3182c2 0x144c59888a702c2 0x24d42f24b31932e 0x2d1c2cb84dd164e)))) (q (q (q (w 0x1f7c3ed853508a2 0x1d4c42d87d70f9a 0x263c387873d0e0e 0x10546c181611262) (w 0x2d5c23584ad0a5e 0x16a428981470e42 0xdc23a9c1011662 0x355c5ec485b8502)) (q (w 0x2cc43a981831a82 0x24d606488f68ea7 0x9e414080010d3a 0x24c42cb873d0bca) (w 0x2fc0ba87ff157a 0x51c3a98d151372 0x4060b081011662 0x23523a9cc010f5d))) (q (q (w 0x273e4558a33139e 0x2d1c519c17d0fbd 0x2cc60b08afb19f6 0x2d5608084cf0a26) (w 0x30066898b471ae1 0x133c4e78afb1272 0x300457d4cc782c2 0x2362600c161099e)) (q (w 0x300449c88ab168e 0x14b40808513099e 0x2864000410196aa 0x2d1e65783769433) (w 0x18025aac4511a25 0x30061c483870c5a 0x31fc3b741018202 0x1e540e3878298ff)))))))) (q (q (q (q (q (q (q (w 0xaec11487669a43 0x1de5cd80769a93 0xd023a9cd1d0ea5 0x11fa6a4c3431a92) (w 0x16411f447f89ba 0x34c43f54d6780a6 0x2c6114d3182ea 0x35a66ab87a29847)) (q (w 0x164a6b7c3c31321 0xcfa6b8c3c303c6 0x1dc4ca811b0342 0x46c40c40779736) (w 0xa040594d73823e 0x361611981a09b03 0x280a63bcd6d18ed 0x2d5a219c433084e))) (q (q (w 0x12da5abc4ad0966 0x155448d44b7861a 0x6840a58c2c9237 0x52e08b80d502c6) (w 0x361e47081c710cd 0x36260c1830b1991 0x11fa6c5c2371a71 0x5d42a8854f0896)) (q (w 0x24fc04a80c50fd6 0x31dc38787070a6a 0x12ec57f8931131e 0x21bc43d88750a26) (w 0x40443985e702c2 0x13843668ccc88ff 0x1c64142828909ba 0x165c23380b30eca)))) (q (q (q (w 0x202c289841510fa 0x5f4435887510de 0x40414e88790f96 0x2d5c297476582c2) (w 0x11fc390829d0eca 0x1d960808853061a 0x3424498c2dd0d7d 0xa24366890f06e6)) (q (w 0x2cc38c8711050a 0x34c443e859708ce 0x202c289814710f2 0xc3423f887510de) (w 0x1d9409e810110a6 0x1d964e788c488ff 0x18f430386b71729 0x5842898aff08d6))) (q (q (w 0x28360b08a0c939f 0x2c3a5cac0c50ea5 0x283c49f80f519de 0x144c57f846b0ede) (w 0x5f43ee493f82c2 0xc344cb893f18ef 0x11440be8694932f 0x28d45fa8a90999b)) (q (w 0xddc31a899d04f2 0x332438c88450d9a 0x232c228817d0aa2 0x144c18689970faa) (w 0x11fc2898b9502c2 0x1fc407d8a0c932f 0x1f7a4cec8a70fa2 0x283c2288abd0e06))))) (q (q (q (q (w 0x33be0b0876f0d2a 0x239407d84510a6d 0x18dc67787dd0ffa 0xac433489ac99df) (w 0x8cc35281a1011a 0xd54139864717ea 0xdcc13c82850512 0x1c6436686b706ee)) (q (w 0xc346648467108a 0x230c40f87d51196 0x33bc0b086370bce 0x144c4cb8637133a) (w 0x2c32158c47f0202 0x119c38787010e06 0x1f24432817d10ce 0x144c158885d10b2))) (q (q (w 0x2bec2358b588563 0x28ba352c16115fe 0xc3449f4701861a 0x33ec5ca899c8e07) (w 0x250c06287ba908b 0x237c472830d08a2 0x1a960b08cef0d4a 0xd5427084dd19fd)) (q (w 0x1b3448783730c4e 0x1c6438882850512 0x165c18684670166 0x1a943ea88c71196) (w 0x360c3818c768167 0x14bc20a87210166 0xac4422873b1706 0x219a059c51308fe)))) (q (q (q (w 0x211405987c9199a 0x13ba059c1610a26 0x119c3878b7d018a 0x12dc36342b187de) (w 0x165c42c8c6d11f2 0x13be67b88b1115a 0x14d41aa84dd1a01 0x1b1c38883730a9e)) (q (w 0x193c17b46a582c2 0x9f413d86a50e07 0x238418681c70e02 0x13bc20a85130fbe) (w 0x1c061868cc88d4b 0x1a9627785130d4a 0x218c43385971b01 0x144c27786a5108b))) (q (q (w 0x5f4060879c8d4b 0x33c0188d890342 0x1a9431b8cfb1466 0x8e421980010a26) (w 0x2d5c29784270b82 0x2cc318829d0e42 0x2de2059c16108fe 0x232c4728aff198e)) (q (w 0x1da14ec30d1992 0x13bc3a988410192 0x5842898d74884f 0x232c4e788e48867) (w 0x1cec289830d0e02 0x144c3808cc08d4b 0x13a46a14701908a 0x144c0ba8d151986)))))) (q (q (q (q (q (w 0x52404282988ea7 0x352413b8255028a 0x2c0c2d283e717ee 0x51603b81e31ade) (w 0x58414e88371161 0x2d941dc81450002 0xd8c29685130eca 0x5160b0863116fe)) (q (w 0x51442c8bb310cd 0x584059847f0a26 0x1dc3528000828b 0x51421384330192) (w 0x144c23f80b306c6 0x2bfc432414982c2 0x11ac213814910ba 0xd8c289873b0c02))) (q (q (w 0x51431680b308fe 0x13bc0a587008293 0x103c2e08a030002 0x144c0a28149173a) (w 0x2cc23f83630a5a 0x2d920a2c1610c62 0x144c5bf87650ea6 0x2aac318852b0a5a)) (q (w 0x2cc0a2847f02ca 0x11ac0ba8cc28293 0x52e289873b0c02 0x32412ac0bf11ed) (w 0x52c5ce829d9a2a 0x5140b28aab0292 0x2cc23f83630c5a 0x5160b084b88167)))) (q (q (q (w 0x1faa0a4cc030ff9 0x1f2c437887b18fe 0x12cc5be414b82c2 0x21f423382b10e1e) (w 0x1f2c390817d0296 0x21cc43783ef0a26 0x35b20a5c10110f6 0x2df438785510196)) (q (w 0x21e2158c16108a2 0xc6c4a18cc91432 0x13a41f283db0f52 0x34c443e84510562) (w 0x21ec1f7814b16ca 0x144c43b887310de 0x4060b080b30202 0x18b44fb8d3912e5))) (q (q (w 0x2cc08082c10c6a 0x52e06c805c8203 0x58408080b3028e 0x4060b0814a8167) (w 0x1ae2059cc010165 0x3440d0414782c2 0x5840af414b81b2 0xac60b084be82bf)) (q (w 0x153a1f2c1610aa5 0x58427f440f82c2 0x10ce0b084fc884f 0x154223fc16109f5) (w 0x5842a644b382c2 0x12fe0b084c28973 0x1302261c1610989 0x58428044c182c2))))) (q (q (q (q (w 0x13be0b08986898b 0x2b9a27dc16115f5 0x58458844fd82c2 0x14060b08b4e89ff) (w 0x18f2295c16112c1 0x5844e4452d82c2 0x153e0b0876e8a9b 0x1dca2a8c161131d)) (q (w 0x58459e455382c2 0xcd60b083348b4b 0x1b92300c1611711 0x5840fa463d82c2) (w 0x60b0800083eb 0x8c2352c1611291 0x5845de423182c2 0x1b960b08a7e8d73))) (q (q (w 0x2e9209cc1610271 0x58434a470182c2 0x1c860b0890c8d2b 0x140a0b3c16102cd) (w 0x58448f450382c2 0x1d960b088bc8ea7 0x32223b7c1611935 0x584334477382c2)) (q (w 0x174e0b085d28cd3 0x20da420c16119f9 0x584659483782c2 0x22f60b08cea908b) (w 0x3512486c1611a55 0x5846aa491f82c2 0xa0e0b08282927f 0x292a4a1c1611a69)))) (q (q (q (w 0x584696494982c2 0x19160b0864492c3 0x172220c1610881 0x58416b405d82c2) (w 0x2ae0b080aa85af 0x1a4a389c1610e25 0x5844be469382c2 0x5860b0817292fb)) (q (w 0x12fa0b9c2730001 0x9d400049878dfa 0x265e03987ee931f 0x220a4cec9d11571) (w 0x14f463e4997932e 0x30e42e149c982be 0x14c0a849cf846a 0x137c27186da93a3))) (q (q (w 0x138e4df83e489bf 0x9e4501ca090001 0x178a50cc37512a2 0x1c3c39e84b30846) (w 0x145c2594a2f88ae 0x8dc50d4a4b8896 0x2b9e5b2815894ff 0x376003800f01b9)) (q (w 0x25624f80950da1 0x23b2368c1f304d5 0x1b4464e48ed843a 0x39c047815e8da3) (w 0x3046ab870a811f 0x1f843cd8afb8176 0x5f40c288010f7e 0x12e257fc1750306))))))) (q (q (q (q (q (w 0x2c4626a8551137a 0x2cf606080bb0e15 0x2d3e0a888fd01e5 0x93a03fc07f02b1) (w 0x3c4042424f8252 0xc3443440f182b2 0x2aa66498aa896af 0x138a30bc6170c75)) (q (w 0x87419a4b5988a2 0x2df60c487e096f3 0x2bbe1f083db15dd 0x2dfe09780a31561) (w 0x29ba5c4c23318a1 0x1af40084b95846a 0x164a5d2c233154a 0x2042344bb383c2))) (q (q (w 0x2ef623a814488d3 0x1312600c4750989 0xaa443e403b8076 0x14662c80509807) (w 0x27d2636c40715aa 0xcca4fac23f009e 0x221a199c2530496 0x27d411e4c77971a)) (q (w 0x27d60948cdc847b 0x130a63ec4750865 0x27244394c7f88ea 0x10945d142838506) (w 0x1d2c2a649c98b7a 0x326e0b4815e9913 0x1eba48bc16d122d 0x8d45f44cb38636)))) (q (q (q (w 0x330e51b85529983 0x154c6518a3712e9 0x8ae1158ca092eb 0x1632650c16d134d) (w 0x153a663c1bd0aaa 0x3ec0b345f58bea 0x2986530852c9993 0x57a56ccad90aa5)) (q (w 0x17741f24915922a 0x1b14387862706ee 0x333633a8913121e 0x2d0a675c7310aa5) (w 0x25bc221844507f2 0x33be22e84b29687 0x33f629686b705ed 0x168a695c45107c9))) (q (q (w 0x1bbc2a845a383f2 0x2b661f78ad89a5b 0x1dde1a08777067d 0x200423a83ef0989) (w 0x34c63f887f50ffa 0x34d626884d30db5 0x2a0a2dbcd2d0b6d 0x350e4bf84a70056)) (q (w 0xe944c3c9870aa1 0xe403e8ae69a8b 0x93416d8a5480fb 0x23c07381f7003a) (w 0xac200ec0e906ee 0xf6c566408f88ee 0x142a074c443088a 0x1da20fbc50917fe))))) (q (q (q (q (w 0x77c02e42db82d2 0x47c3864a5583c2 0x97467c4acd8236 0x2b9e174826f0402) (w 0x355618e831f19f1 0x1b1400ec01d06e5 0x283401f86650ca6 0x1ffc0b685511926)) (q (w 0x35be46b8831113a 0x34c3868c9115d5 0x8cc1004aeb819a 0xbfc46c8ac48403) (w 0x22fc26d8d6e9aeb 0x256c497814b0eda 0xbfc182889f1aea 0xcfa4adcd550f7a))) (q (q (w 0xbf44ad822915ce 0x256e18182fd85fe 0x9e40b4891506e9 0x3d43ff834904e6) (w 0x256c0ef8acd0fbe 0x256e6288aeb068e 0x256e4ad8c51067d 0x143e11982350a1d)) (q (w 0x22fc26d831b1add 0x31c06c8acd8f7a 0x8cc3b683031506 0xbf64ad82fd113e) (w 0x1c3405e80d11599 0x8cc3b682fd03be 0x1c3217ec95b113e 0x1542181c0d101b2)))) (q (q (q (w 0x33ac2da495b8dfa 0x6ac0d48292959b 0x232c085887c8527 0x93c11c8b8e95cf) (w 0x2cce599852c95d7 0x1dca5c7c2a90669 0x314643f88e7043a 0x2834280855d1949)) (q (w 0x8dc2e142a7854e 0x1bc15342378812 0xddc1a6830900d2 0x329664986c506ea) (w 0xf92543c405150d 0x14a462049ef93de 0x33ae68f8d2a9883 0x349a6b7c4db1ac9))) (q (w 0x31c5264d2786c6 0x35d608d814e949b 0x1fa413c363104d 0xa044c7407f8102) (w 0xd8184f2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,3568508561317665567577733999289327619426951178),(20,7674741838960152158348),(24,12215115830),(29,1292583126337929242),(32,747805852612901954708832616486),(40,7674777890847049482379),(46,15436537990),(50,1094501713648107550),(59,73449401725068867697614982),(62,37886933132852166444306930538917273737),(63,66498631664601462463430801),(67,1753174),(71,465522895143708307142464802077541291606022),(72,927841589400092719),(74,16617236416925606785221221818539524102),(75,916177787583101432530488442964),(76,8117414157133615882380),(82,133605830647955),(85,1035928528602669088),(87,113261912137782),(89,1094496220117393614),(110,117658348617867),(113,212523165492200682788326650029407069528578917757329434),(116,1026942225639669967),(120,4462667441651496664702395689869452),(128,15436800183),(135,122407096840672632358789126),(136,1825580289944514897476308764278790),(154,564566551012904980684949651611),(155,981886983952629915),(156,3691380761),(160,842273747041992851),(161,12214255649),(162,50583642456090),(163,522468140215894048),(164,8634058098081557733406),(165,968380584794873994),(166,4482947375374922190413203466494088),(175,157232310509594),(176,1585329197147217937),(179,1288046537804562457),(185,11812552750),(199,564566854535812134930235277466),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(225,1612345298024587305),(230,10846928735012546469894),(231,10847144907794660253702),(232,10847144912192706764806),(243,819750800968704134),(244,126455515504777),(245,1035927981128999046),(246,1035927981531652230),(250,6174507033),(251,66499000698567076326113426),(254,1914089222441812010),(256,842274846889287819),(258,1089998118585032911),(260,7674629255567074533516),(271,2170465435547780508135207559380998),(272,13355924648406880313355),(273,163425616307353245215308726278),(274,2150183021712667094620374800023562),(275,10994736881380184383498),(277,129204361732241),(279,58639839069354975732777094),(280,517972787932479526),(283,1058470171138973835),(285,8707921672960638042284),(286,73148646149317538956542123),(287,1053937981860438154),(288,1053944578930204810),(289,1053944579064422538),(295,1058448728715944075),(298,7932811604558133379105),(301,130307833036971),(312,123616354679162591376637986),(321,10552519497145680920607),(323,175924612169745),(326,2271877479334687806636249575604240),(329,7158133933400661246086),(330,11879694480),(331,134156727246986),(334,118208104316961),(339,136123914096138964260731154650880609959942),(343,487301631484064890391735115939970007236679),(344,1540279456911474758),(346,828762948898177171),(350,103370832354893808502767703),(353,1094498968963309715),(355,837769598330101906),(356,1089971177462849682),(357,8929264587446643253417),(363,30789479956497),(364,930965367765784113939005112386),(365,1441184320109928477),(367,126034796609696959604080660),(369,103916131229862),(371,73450582456316567458594962),(381,1058466873409659027),(382,102816619552880),(385,118209782038640),(400,12416630936),(401,1441182670238515217),(408,203417369329699),(409,1414190210337841178),(410,32438948806682),(425,960671695881713977011655163933),(454,127006881923177),(468,8966104026352293486731),(470,12027664488512367419398),(471,2068998919981883390543564107759622),(472,12027736550504451858438),(477,14362542169),(482,86871619870750),(483,1035941177416278150),(484,12618090910408166268998),(494,1094502817254269082),(495,8080547694432453124230),(498,193519952724000),(502,2028466291749516073564784185065478),(506,12175256455500821782538),(507,581900129672843494267743715462),(511,118209782038558),(518,1053962173398221003),(519,193520221224992),(520,1053955576194228362),(521,1053962173263995018),(523,111829881547431942942285874),(528,123615100291544634567647238),(531,1558296054712582170),(537,1558296054712647706),(541,26599578134329822517215302),(542,7600896314770914394139),(543,13960339651),(544,4169432583403485921312),(554,129205167055017),(557,12282224726),(562,14027440272),(563,1585329197416046624),(564,941364485729689761),(566,113647513365766309310562358),(568,127008761389254),(571,2028466291749516060052333485178886),(572,19109680895795185690677187267669344262),(573,284756435538732513787516280861),(574,61146779980865764650456421484267634754),(575,1558296054712647754),(579,837756402579406875),(580,1089954680358510679),(585,981902380739747986),(586,1089988771796639890),(587,1089990970819895442),(588,1089990970954113170),(590,113812741693515),(594,13873626945170107203636),(595,1058448728716075162),(599,133605831123122),(601,193520221159456),(602,175934544412704),(603,15533252941954410799142),(604,193520221225040),(607,188022394642502),(608,188022394642514),(609,188022327492678),(610,1558295504352788506),(623,15052993573043099418649),(625,176477522493472),(629,14564376728),(630,819754099772031033),(631,1855545174252716064),(633,1094495670428459155),(634,599229174639565999459586490502),(637,6174736416),(638,1585329197147226129),(639,1288061931168718877),(640,3758546994),(641,481918149437308975),(642,96218676338727),(647,8965959894120512479403),(654,15052993575241854238749),(661,7785349176),(662,432),(664,1099011915513651410),(665,188022327492633),(666,193520221151305),(667,414375148330934298),(668,8929066404873044705419),(669,57491443542417847953778846112267059206),(670,1288079525166710815),(671,1414162721406165018),(672,48384350666783),(673,8523220008206595080326),(678,420),(679,416),(680,428),(681,424),(684,194620672491619),(685,194621209362531),(686,117570471193471488694116358),(688,986391134678106271),(689,16242229475),(690,16242262243),(704,13577839586018541125680),(705,3837386686476415598630),(706,981902926938194010),(707,111229846392176859430133864),(717,259998541189180248672323338274),(718,129207314800721),(721,2271889873848535090615370587144226),(722,827042477460455760500823244872),(723,15638003880),(725,4026990623),(731,3948067152569081397327),(732,130305953980587),(741,32947139713123221101887532),(742,1639371844329504812),(743,71032804635587153480974530),(745,32989308600346),(746,130307833036972),(756,963869287847886937),(757,127008761045158),(758,11437508310083813441591),(760,8634058125025498710151),(762,63779392602162),(764,932353985255563403),(765,134706483552362),(768,1504253408134668358),(776,1675403390463148084),(779,8929287102147990094003),(788,68916594069877302637379729),(795,10604478497),(798,454634856505781752285016908601761049657410),(799,14351864145614343323654),(800,1035945575932575878),(801,14499438098204019736582),(802,22952984643),(803,14315123789751604543522),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(807,3449143),(808,4169432579003828797472),(809,3514655),(810,3547451),(811,70730646931628243549544618),(812,100060994387985),(814,3318031),(815,1094477525197996179),(816,1040449725382910154),(817,3449113),(818,3514649),(819,3547417),(820,401447),(821,581900130890490747562029564038),(822,3514653),(823,1058470720626352294),(824,810742502202261534),(828,102815075917963),(829,3547423),(830,14499591230488700059682),(831,12212194965348715659298),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,819742553758810166),(836,8966135553199758000274),(839,1693410638590050357),(840,3186987),(841,62128313008160),(842,6174670880),(844,2213825487468602114080),(846,129204428857483),(847,2744623),(848,3547439),(849,13893156939),(850,5906235424),(851,1666430276136091730),(852,282270278373146871828672757766),(853,3187015),(854,2892087),(856,824246153452421144),(859,3547447),(860,63779392733266),(861,8966135536155247419546),(862,102816082665626),(863,247606446115881701997610811420),(865,80273610948675),(868,8523413693231168536710),(870,3547457),(871,14647165200672710262850),(872,411078048925822023393198867443441444667426),(873,1630361895557636173),(874,3318099),(875,3318109),(876,14942313105852063088706),(877,15052993570294320398402),(878,80273610948709),(880,711649014735487006),(881,1094478076094660755),(882,508963386499997713),(883,7969961822627082592394),(884,11806425144171730042905),(886,3481935),(887,3514703),(888,8966104026902922125513),(889,1035908187906162790),(890,129206576603275),(892,12322934004626561294410),(893,1053944579131490442),(894,3514711),(896,32438814507037),(897,231450956193830),(899,3514715),(900,247616118703174372530829410332),(901,1089951383434608754),(902,80273610948720),(905,62128313196576),(906,14352080331592878678034),(907,702641815480746012),(909,1053922586415644778),(912,63779258556504),(913,16443400371),(914,1058472916629209118),(916,990912328102273183),(917,1094503917571063974),(918,3416427),(919,120410080518298),(920,3481963),(921,986406528176349339),(925,15705358563),(928,1040456873416392902),(929,1040450275608510671),(930,936862534497353867),(932,3416435),(933,3449203),(934,127008760971399),(935,122407096840658888262115334),(937,4026925088),(939,963872580207853600),(941,1441184319908610073),(942,10201727009),(946,50033148035101),(947,1026919683100868776),(948,1441184320109936669),(949,14905419600110645796898),(950,873798944500736138),(951,517972787932512298),(952,3246987288378746650656),(953,26391433527334),(954,842260551895662625),(955,8633923006042299809964),(959,8633918497494601515146),(960,1657452763560935472),(965,927828394321231905),(966,113260301500449),(977,684627416971264024),(994,842260002139848737),(999,120410483581133),(1010,10738720795),(1011,15637799081),(1025,8966176092744169619654),(1026,396360749821452314),(1028,819735405792378934),(1030,837749804301860922),(1033,8523413684427155767351),(1034,129207784399021),(1036,927821796849270862),(1037,117570950840356346630758427),(1038,963869287847886934),(1040,981864992377716826),(1042,133605830860978),(1043,102816283877533),(1045,129206509478033),(1047,87971601817739),(1049,124806851977354),(1051,62126098341920),(1053,9003105606939157643476),(1055,14161338506),(1056,3959816221),(1057,2292159898610926742703633380810786),(1058,62126433886240),(1059,8375664079363223412871),(1060,69823804979453883109982342),(1061,1094503917638443174),(1062,986403780672577695),(1063,851283146058317978),(1069,1441214007192518703),(1080,117660227149882),(1117,6752224488539927314456),(1118,517946946456313882),(1129,1026940026280861894),(1141,1094495120471548102),(1142,110016271317445334008168491),(1143,102816485294234),(1144,1094495670428688586),(1145,1504246261309063238),(1146,1504264403250921542),(1147,711649014735487009),(1148,1441214006924009504),(1149,196819561537571),(1150,1026942225639678146),(1151,120410416398475),(1152,69823436044572409723961478),(1153,13893189833),(1154,702641815480746017),(1155,123616539322239865447612450),(1156,3383655),(1157,1035907085977903135),(1158,34458555287103332944461856),(1159,3449209),(1160,1040440377856114857),(1161,3383583),(1162,176473763995674),(1163,270246216292581401),(1164,126454038577241),(1165,1364715488643178534),(1166,12282175574),(1167,62129319903288),(1168,10201464921),(1169,238056146141216),(1170,1058470171944280203),(1171,100060994592822),(1172,8117409653533988520083),(1173,7933036814229268979851),(1174,10671570977),(1175,102816753819818),(1176,289708194589033360018655952924),(1177,1094503917638443206),(1178,7932811604558670282785),(1179,3481959),(1180,8412692696941886718105),(1181,3383599),(1182,8929066404873380405418),(1183,8486159875327285461048),(1184,3088737),(1185,86446239720610822038487071),(1186,71032915171921012888821894),(1187,193519952723999),(1188,6980042808),(1189,1693417239149863000),(1190,468422743516700710),(1191,15089945614031377539106),(1192,1441214007192444960),(1193,601707171482019217629267410998),(1194,1612350795918622790),(1195,120410617389210),(1196,86871082934302),(1197,343),(1198,153825742750172195953045889649568328777762),(1199,6973711533054328791094),(1200,708163969013848120570935509023),(1201,936836693155217457),(1202,1053962173465305226),(1203,1058466873409683663),(1204,118211661652170),(1205,7626468295457976923378201808740386),(1206,1058466873409495179),(1207,8412670175645416308881),(1208,118211393175687),(1209,1099011914909311159),(1210,508955691529404448),(1211,120409073991837),(1212,113813212455110),(1213,121509928059024),(1214,62129319837744),(1215,129205167055014),(1216,269902968788123804504984715298),(1217,11142297321521979711530),(1218,119857237327965),(1219,5906292806),(1220,13893156945),(1221,13577735992232330985520),(1222,1094478076094898346),(1223,11812519982),(1224,1044962120431952007),(1225,109412029908202684592807978),(1226,8965991420966902775942),(1227,113262785183791),(1228,50031738748959),(1229,85769423659067),(1230,986395533261389980),(1231,13960339527),(1232,15369224225),(1233,10738720915),(1234,8670739917045080899614),(1235,1288077324331507738),(1236,8523413684433464967302),(1237,84122505445430),(1238,170427993702438),(1239,4280153591239116521520),(1240,995415378779332754),(1241,1044962122311065775),(1242,102816283861146),(1243,1094503917570941109),(1244,126454441230369),(1245,963850593868234838),(1246,3514721),(1247,2892097),(1248,7158183480145334190214),(1249,707150362641645626),(1250,3416379),(1251,6862904954082770862138),(1252,8707921672962785812686),(1253,120410416455834),(1254,3481903),(1255,581900130816564151434351984796),(1256,66496823744058005491163275),(1257,14765744323),(1258,3383607),(1259,522465939313590304),(1260,117659959230603),(1261,601708682971479263127449272524),(1262,3449175),(1263,3383639),(1264,2547999),(1265,963870386419884166),(1266,120960976576539),(1267,12064621012759039246370),(1268,16616688732437931716369072554770653190),(1269,1026942225773822146),(1270,117659958714422),(1271,188572150399008),(1272,14315123807345938333762),(1273,16309330098),(1274,8412557571358463352971),(1275,103366643826827),(1276,1044962121573064870),(1277,10470228001),(1278,129207784300717),(1279,842260551895662682),(1280,8670811988390934077609),(1281,127005875372078),(1282,3023159),(1283,1094504467595583658),(1284,127005875372207),(1285,3383631),(1286,2147737626),(1287,3416411),(1288,127008023118031),(1289,68916704772863042170486978),(1290,1035945575462789254),(1291,990912328639307915),(1292,11806956639300933353504),(1293,127005875364010),(1294,1094503917571096746),(1295,100615985168408),(1296,1089973374874959933),(1297,15503745190),(1298,1612350795918393382),(1299,11437499272096421175334),(1300,68916852360329179038236826),(1301,8633787858466026315806),(1302,8929278060856559296542),(1303,1855545174051389472),(1304,114363102445643),(1305,10469900321),(1306,102816149790859),(1307,3481969),(1308,133605831155925),(1309,14295900304),(1310,127007553347719),(1311,11745411121),(1312,6494024117452704669832),(1313,118211460325511),(1314,8486484158686758821927),(1315,103366643761203),(1316,11437828105237896192038),(1317,1585317101915709472),(1318,100615582728278),(1319,102816753819802),(1320,102816082665617),(1321,120407261962379),(1322,12282355879),(1323,1693416687716180024),(1324,206715971100697),(1325,842258351797813276),(1326,1103514961828012178),(1327,13960339591),(1328,4026990624),(1329,1094503917571219669),(1330,824242853710446622),(1331,13825605713),(1332,990912328639144095),(1333,100617126535303),(1334,599233709255209296722970951818),(1335,1035927981598785670),(1336,819741997626818590),(1337,13208332681418425950255),(1338,85772108242972),(1339,129206509420683),(1340,129207784136843),(1341,129207314800838),(1342,119856968712281),(1343,1058472918307430539),(1344,175925551824928),(1345,106664641511558),(1346,125908511481958),(1347,71032804635591001771622539),(1348,11745411115),(1349,129205167063215),(1350,10604380193),(1351,8670987639222433071242),(1352,873794544776331398),(1353,13651108582383788974135),(1354,8412701701392228221122),(1355,981886983817895994),(1356,8966135548799832473746),(1357,8412701701392093954202),(1358,990912328639144083),(1359,8966158060200966676649),(1360,8634058125027915120778),(1361,12685009069),(1362,11745444009),(1363,11585073225236054728730),(1364,4026990640),(1365,102815075917981),(1366,927825091356794911),(1367,12322906976431257542726),(1368,8634062630277010899082),(1369,8080642281020750913695),(1370,986391685037899935),(1371,8486321992267675230262),(1372,14698438810),(1373,127006881923171),(1374,113260301525022),(1375,1058466323049865370),(1376,9664077871),(1377,170435509944375),(1378,8412557572458780418214),(1379,1094495120404332698),(1380,3449191),(1381,127008023109834),(1382,58830449360938),(1383,96768768565387),(1384,99517681959056),(1385,12416557208),(1386,114363102093451),(1387,129204361674891),(1388,486447589735653418),(1389,1695939),(1390,11031603344631304355874),(1391,1094477526070542490),(1392,13892198471),(1393,102816485359786),(1394,96768768680071),(1395,981886980864598043),(1396,113812742299787),(1397,599234010305928438636254216331),(1398,1094498968963555482),(1399,1058466323519627465),(1400,819750799357165599),(1401,8671005642625087791238),(1402,120410617782426),(1403,1094498968359362743),(1404,134702725243050),(1405,8928940290338106515570),(1406,87421711761553),(1407,16241279009),(1408,14942159963120948469778),(1409,127007620407462),(1410,8634067138824709456011),(1411,127008761258150),(1412,986391685037965471),(1413,7505387856700126030729720984199195),(1414,12214255646),(1415,8966113030801762697370),(1416,6174728272),(1417,188572150399007),(1418,127007486197895),(1419,120960977551507),(1420,129207784661197),(1421,3691380768),(1422,102815008792721),(1423,120407261962397),(1424,1044962122311000233),(1425,1053962173465280650),(1426,87421711761561),(1427,1657386792527921231),(1428,6899902026121131114550),(1429,71032730812578761746538634),(1430,8966176068551893532811),(1431,193519348686880),(1432,113260167397464),(1433,3691397158),(1434,1035925232752582790),(1435,1040428282691272873),(1436,103366643761299),(1437,1058466323049701515),(1438,1089958531266855026),(1439,7674777879852000264246),(1440,123616354679158742280585245),(1441,69823878784447326914625681),(1442,127005338452103),(1443,1441251946517626912),(1444,1040455772629557383),(1445,1540294300586934359),(1446,1058466323519676623),(1447,310372248648528833011484091986929035346056),(1448,118761685926023),(1449,70730240963633838814290058),(1450,83568320176161),(1451,133053121708089),(1452,1445717608699125792),(1453,1657386792527716399),(1454,1094492921246490777),(1455,1053944579131490459),(1456,8929210537655454359691),(1457,1094495670428213395),(1458,1026942224498704541),(1459,11745443879),(1460,1058472920455176331),(1461,3506207),(1462,73752592536779443454320793),(1463,1040455772629491847),(1464,33853944681719847509622818),(1465,121508585685146),(1466,1657386792527921199),(1467,986391685037965469),(1468,481917599077490714),(1469,4243215057748501389391),(1470,8928949298636335759388),(1471,8634062628076712517770),(1472,8929206035155875692742),(1473,133605831139541),(1474,8929264587998345420939),(1475,1540279456911450119),(1476,842273747646144651),(1477,1094504467595583690),(1478,14497276099),(1479,517946396431958042),(1480,8929066404872709161106),(1481,7158165463545855164550),(1482,8671005645374336917638),(1483,1058466873409249419),(1484,133605830910133),(1485,846779546028187787),(1486,1058449279075721355),(1487,1040450824424702118),(1488,247614002861602096447494873094),(1489,8707921672962785788108),(1490,8412557569709665632395),(1491,1094498968963571890),(1492,8929264583050610270409),(1493,1094478076094898315),(1494,14362214489),(1495,1094477526137757862),(1496,8412710713539151020189),(1497,1040455772025577647),(1498,8560329705972183711912),(1499,7932816107608004935704),(1500,8929070911221921120426),(1501,247605539200129040543652315146),(1502,517964540790104090),(1503,111229698818183583326920775),(1504,837756402579759239),(1505,1094503914618151085),(1506,100066027577372),(1507,8633913996643820191879),(1508,1094478076094898330),(1509,6494033124652764766344),(1510,986391133470056605),(1511,129207314809039),(1512,8412701699742423531659),(1513,1044962122311327951),(1514,6899798441129537486876),(1515,7453326872378002735243),(1516,118208171425816),(1517,120406858768467),(1518,56523923687580201645129758),(1519,126458200129735),(1520,8412701696994047139994),(1521,1062970472500002995),(1522,1058470170803527855),(1523,11745443889),(1524,1441248099434954784),(1525,1040455773166624934),(1526,4169428061659701968921),(1527,950361788171845811),(1528,129205167054983),(1529,1950120764212854822),(1530,127005405601927),(1531,11812593799),(1532,129758144512139),(1533,1657386792527913008),(1534,1657386792527913007),(1535,7490215850328657715346),(1536,12765664862997775466522),(1537,837732760126152755),(1538,544759813611972031365770264710),(1539,990912328639144093),(1540,13355929156955920621615),(1541,1094503917571219657),(1542,1914091969341636678),(1543,7158160946752088260742),(1544,13208386729564038815782),(1545,8670996655768946098330),(1546,74055672636498179599646886),(1547,70730646931632093517660294),(1548,127008760987814),(1549,873798944769171594),(1550,73450914551752541345202310),(1551,129207314800841),(1552,1089997561312190569),(1553,8412589094907057373352),(1554,1058472370632253579),(1555,13355924648408021327914),(1556,981871590655615114),(1557,819742004003143814),(1558,12617998483),(1559,13651113095330339184727),(1560,124806650757288),(1561,8412557571359201657000),(1562,1026919682631073959),(1563,8412526040113757872262),(1564,65893947393870761792094364),(1565,1693417239149862968),(1566,1099011914909573335),(1567,1094495120471548039),(1568,120410080764061),(1569,102816619511955),(1570,1094477526137757831),(1571,83572548304929),(1572,8523413682232025497734),(1573,968380583989420170),(1574,968374535802044440),(1575,127008761110703),(1576,73148646000643767215185958),(1577,100617059377297),(1578,120410617364555),(1579,1040432681274720431),(1580,114363102224523),(1581,1396179110363332663),(1582,8375664084311025746090),(1583,102816485359770),(1584,1094495120404078731),(1585,100615985381400),(1586,810742502202212376),(1587,846779546028318867),(1588,1026919682631098536),(1589,927840490828922958),(1590,986402681496109195),(1591,981870484633411611),(1592,8486484121854260568154),(1593,8633913996085943459883),(1594,1089954680358535200),(1595,14497112150),(1596,8043483057952845250653),(1597,711654509138894875),(1598,12765664863547799822362),(1599,1540294300586926150),(1600,1035926881885814886),(1601,837756401773658159),(1602,11585037196439035723823),(1603,981871589849776175),(1604,371),(1605,1094495120404390089),(1606,1099011913835569335),(1607,6936696433977169379421),(1608,842260551895662704),(1609,413),(1610,73146911889631993794707570),(1611,8486344547104015343750),(1612,21475328025),(1613,157232243384346),(1614,411078048925814595148352666896638757109794),(1615,4706091024657320857554778139656337),(1616,1288077324264357913),(1617,3758489632),(1618,2028436574840827119644608366379039),(1619,1693410639932227617),(1620,86871083188271),(1621,8634058125027982229642),(1622,113257214238751),(1623,12215058489),(1624,133603750527158),(1625,113259898847289),(1626,954879131560116373),(1627,1089950282311655455),(1628,6863017558368784269427),(1629,15369650290),(1630,100065222270992),(1631,102816485187731),(1632,11806974655902626807840),(1633,369),(1634,981870488190181403),(1635,127558851780647),(1636,1288079523287638041),(1637,1441182670641168413),(1638,1292595221368340512),(1639,927843788423381039),(1640,500914421481528172206392084370699919392802),(1641,25233760344),(1642,128652524994593),(1643,15571148995),(1644,846779545893945483),(1645,8117346603139205382289),(1646,8412557571358463312011),(1647,8080601748622762098766),(1648,6863008500583537827867),(1649,7674750846159474008204),(1650,119857371365409),(1651,8080601732130087682126),(1652,7674566196924947456136),(1653,106392334999492058396704800),(1654,12987327533606542688288),(1655,1585329197415661585),(1656,128653464518689),(1657,206715166056503),(1658,6973711525362110013470),(1659,113261912113209),(1660,98967590600816),(1661,113260167282721),(1662,3758546982),(1663,539769061058762446553242501160),(1664,33853022344527157685223464),(1665,12765628834200219279389),(1666,1026919682966642856),(1667,108203104088588605979025455),(1668,13872987473606244515896),(1669,113260301778991),(1670,73450656238788712510881960),(1671,1053944574902657067),(1672,157234122448925),(1673,10201464865),(1674,10604445729),(1675,981870486713802783),(1676,981883686357368922),(1677,1035889492785487943),(1678,113259898937422),(1679,102264782659642),(1680,8486322008206566809616),(1681,86871620321313),(1682,85772108431393),(1683,102815747006621),(1684,128653061865505),(1685,1585329197147611168),(1686,335),(1687,8154384211972057038987),(1688,7018312956572696246439134701535258),(1689,128106997792936),(1690,15052993573043837698114),(1691,119310770569368),(1692,124808999657610),(1693,8671010170966411698359),(1694,1058470170803527819),(1695,8523413684427155759129),(1696,118208171474977),(1697,8670843515787281645706),(1698,56630755123279),(1699,8523422702080295076047),(1700,73450656103665879947215002),(1701,71032730817082911062605962),(1702,1040455771018895529),(1703,70728027219216661935603818),(1704,7158178974346951868550),(1705,117657945636953),(1706,833266547921461360),(1707,87421711687819),(1708,1040455771018879144),(1709,1612380483403702342),(1710,7158183480145535656070),(1711,119860592590929),(1712,111612242813067),(1713,8966104026350548803723),(1714,4169428079801643827225),(1715,8633859946850014077069),(1716,48060594291948071934803992),(1717,1360149213027319846),(1718,102264782405665),(1719,4169428079251888013337),(1720,1040455773166362759),(1721,7600900817820719300686),(1722,56826413324833400558870668),(1723,113259898961952),(1724,968387180253380640),(1725,932341339932147846),(1726,117660026396761),(1727,601707774764319385980985639051),(1728,11140997169),(1729,119857237147681),(1730,7158178969948368552070),(1731,1035927977369919527),(1733,8670992149968684703915)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36262bb85750c75 0x1a926c6c3ef1599 0x2f6c2604d8f8306 0x2f6e2a689dd09f6) (w 0x274263fc3a518fd 0x59431b8a8d023e 0x5940418a8c9b23 0x2e165c28bea9b27)) (q (w 0x301600381311809 0x1ffa6cac2350b7d 0x1b3433d88f902be 0x32ae1ca8caa9b2f) (w 0x1a9240dc81b1419 0x29fc6124d998892 0x29fe56d80d71836 0x5424bcc979088d))) (q (q (w 0x25e41cd4c1b81ea 0x366e23582b0984b 0x169a0c0c1810d49 0x367648885911606) (w 0x180c283862f1791 0xb04209873b15ee 0xd8c6144d9f800e 0x1a242dd898d068e)) (q (w 0x111c6ce8d9f14f6 0x364069844512f2 0x2400382c10056 0x2b143bb4c29805a) (w 0x180c30a862f15a6 0x136c4a44ad38582 0x2b4c39d85910b2a 0x1ebc45288ab060a)))) (q (q (q (w 0x24446b788ac9b3b 0x2f24527825718d6 0x244c65080f515be 0x25fc00088f90d8a) (w 0x22943f8816d1b3a 0x31c06c80d30f5e 0x3114182802d0582 0x246c6b54bc99162)) (q (w 0x24bc175821512e6 0x246c5e18c6a9237 0x22c462288ad0b2e 0x77c00081d9037a) (w 0x7666148bc903ca 0x188c10a8bf30ec5 0x1824317898d0b2e 0x22b40ec873b0c06))) (q (q (w 0x6f40ef81e50002 0xc1461488b11792 0x2aa20ecc2c1188a 0x18bc5d541e58692) (w 0x310c12b8c2c9237 0x24bc48d8818925f 0x357457c491b83b2 0x76448d8c6b05da)) (q (w 0x246e0ed82c11106 0x2eac1b0835d18d5 0x246c0ed8c8d107e 0xdd45f380009237) (w 0x57c48986c512a2 0x4a43e887f102d2 0xd1c40c80f51ae6 0x1e2a57cc2c11886))))) (q (q (q (q (w 0x1e2e0b28a4102c6 0x1db405e8aad0fe1 0xa0434c878b1032 0x143c00081e9166a) (w 0xd2457c82150672 0x6f4458888303b2 0x20620f4c91b05fe 0x7a448dc9f7185a)) (q (w 0x275a0f4c1d90582 0x1824452816d09b6 0x1db414b80d10fe2 0x246c1a488831032) (w 0x1d3c45349d78582 0x1fc406e815f18c2 0x12fa556c8171102 0x35c45284db89b6))) (q (q (w 0x7441ce868d155a 0x15e4488891313be 0x1a6439d86c5003e 0x456989510502) (w 0x275c10082390f16 0xc7c103820d0f5e 0xce412b8c6b03de 0xd241748af9042a)) (q (w 0x7a45d783051236 0xb0417888ab1162 0x1b3450c41d183b2 0x323423582b10dfe) (w 0x21c1a484d50c5e 0x6cc569873b1596 0x2ebc5d582e3064a 0x169c2c68a1483d3)))) (q (q (q (w 0x80618f80cb1862 0xc14106c34914c1 0x372174cbaf1756 0x1cec56582e9125a) (w 0x80419281b315a6 0x8e402784471206 0xb8c5d7833904ae 0x8040f442e99756)) (q (w 0x178c2e285c106c2 0x13448182e30502 0x2eac6cb8747073a 0x9dc000812901ea) (w 0x2ebc18282c1068e 0xdcc48a87fe83d3 0x134223863703d2 0xd1c07a811f0252))) (q (q (w 0xd245d7830505d2 0xb043a284491756 0x25444c284b283d3 0xdd413c8acf0002) (w 0x80638786c50892 0x1b2c4de85190965 0x9e4567800085d3 0x1fd4174837512a2)) (q (w 0x244c0af87ff14b6 0x2eac1a486370402 0x4a408f80f50892 0x80616087450262) (w 0x190439d84cb15ed 0x15dc61b42e9888e 0x76c2c486030d76 0x95c027844705d2)))))) (q (q (q (q (q (w 0x7a41008adf165a 0x180a0f4cbab0582 0x2bda100c2c10c5e 0x95e0d081a5070e) (w 0x1902174c98d185a 0x76c11f831f8b76 0x310c69c8baf0a1e 0xa5c176892f1862)) (q (w 0x7a41748201034a 0x8fc2af831e864b 0xbb419282ff158a 0x69414b8c43125e) (w 0xba410085711a72 0x7460ec81d103d2 0x252a0ecc1b51279 0x25bc22241e989aa))) (q (q (w 0x96c0ec85d48403 0xc7e5a9870a85db 0xf92192c4d5081d 0x30145c9450f89aa) (w 0x1aee0078b528d33 0x366a37fc3931451 0x10a42ea4745874a 0x143411487230c76)) (q (w 0x10a61a183410a16 0xba22eacccd02bd 0x255c31b42e99756 0x1e2e1b18b768e8f) (w 0x299214bc00f052d 0x4a45ea4911818e 0x22ee45d8c62922b 0x2c12373cb8d0dcd)))) (q (q (q (w 0x3c5bf491b942e 0x1bfe1cc86fe925f 0x63a49ec15b12c1 0x6ec611418f8706) (w 0x8960cc82248377 0x13d22d1c56b0b45 0xdfc04a44f58252 0x25860948ba4812b)) (q (w 0x2baa23cc37f08f1 0x92c47649d7801e 0x23b60098a868497 0x30c250bc9a7010d) (w 0x34ca514c36106ba 0xf044c88bf50416 0x296e18687e89323 0x1b9a4dfc9bf0649))) (q (q (w 0x2fac1de80071a8e 0x17bc6134a659092 0x3d464745ef898a 0x1032543c4c508fe) (w 0x1cc3c6440d884a 0x2ab626b8770884b 0x4ec09b804502b1 0x2b1618d87a8826f)) (q (w 0x2cda567c36300ed 0x21ba569cb210416 0x2bae3f888a70216 0x181a57cc51903e9) (w 0x1aa2247c48f058a 0xbe417b86a9859e 0x5940aa8636960b 0x2cd614589749643))))) (q (q (q (q (w 0x219a59bc30d10a5 0x30ec3fd4b53861a 0x1dec18886e496ef 0x1fec3f4879f0ffe) (w 0x2dfe4de85508dcb 0x1fac032821d184d 0x1dea5d2c7f10fea 0x2eba3bdc7ff0516)) (q (w 0x74e0e98a01040e 0x22c43d78d1d1ac9 0x36340324a01915a 0x54a032c7f10fea) (w 0x1ab42594137826e 0x2f5638784b29793 0x12e25f3cd1b1161 0xea25aac40f16aa))) (q (q (w 0x29bc00043a98816 0x301647e80e897e7 0x181a611c45110f9 0x142c541809f034a) (w 0x23c42458b510816 0x10641be863c9853 0xc6c3cf441991e6 0x30c606b8c4c8c7b)) (q (w 0x21a071c3d301c5 0xf4e26784d5187e 0x30de14782910ce1 0x18dc5ee83631859) (w 0x1fea5eec1b1186e 0x1fc42d88a2d16de 0x15942a78ad90e5a 0x2c46ba4c438ffa)))) (q (q (q (w 0x31c52d852a989b 0xbbc0798609099e 0x1afc51681c285df 0x310c60c85c90ff6) (w 0x1ffc3fb87e30aca 0x26440324a2d8ffa 0x28b45cc85550e76 0x324c49b86c506e2)) (q (w 0xc1418e87e90aa6 0xcfc10a826d05de 0x1fd413c82cd064e 0x1fa452d850080cb) (w 0x194136c29b0566 0x4f4091811b0dc2 0x19667a80b51736 0x196032826d18bd))) (q (q (w 0x269459c8bf10dc1 0x1f4032832704c6 0x33d45cd87ef0ff2 0x2fdc3704065816a) (w 0x33d40328b9b197e 0x1b840198bca80cb 0x19461b867118ce 0x2f7431b8cf51736)) (q (w 0x2192019c1651a2a 0x155c4aa40659502 0x31ec3e5407d874a 0x9b6637887301f6) (w 0x22ba159c34f0fa1 0x338442e42ef843a 0x1ffc0b487de8ff3 0x28b614085e2934b))))))) (q (q (q (q (q (q (w 0x232445a807d118d 0xabe157857e916b 0x1e72540c34f0ba5 0xf3c36d4b9b8636) (w 0x14b435b8c5a9797 0x27542f684c097bb 0x157c05249df93be 0x302c3738b069887)) (q (w 0x1e72633c55f0772 0x155c43c479d82fa 0x2adc4324c6b90f6 0x31be26a86a4956f) (w 0xe6a63dc21d1305 0x129a577cb4d15de 0x2da44804b4d932a 0x298c605839a991b))) (q (q (w 0x606229818094c7 0x1312605c0d31a29 0x328623a8c8f8216 0x1efa65fccc30bc9) (w 0x19fc1fa4cc3818e 0xfd62b6841b04a6 0x21c0638c0b18dd 0x22da33fca5f0892)) (q (w 0x15a446188db185e 0xb459148b78ade 0x1fd420b87fc985f 0x25f44dc4ccd8ff6) (w 0x5d43ff4ce18502 0x2f1a670cce119eb 0xd41f44bc7800e 0xa042204035876e)))) (q (q (q (w 0xfa60638c0a876f 0x1a22220c92304e9 0x248e1608af70146 0x170c0d2812f0281) (w 0x28c04f8abe8283 0x302e0038c9695ef 0x1420b4c1690e2d 0x14656a83fd00aa)) (q (w 0x1560b281630c6d 0x1e7245dc1831175 0x18dc56ac1830186 0x3044d18716992f) (w 0x59431b81830f3a 0x34ce1408ca29a37 0x1e726a3c95b0985 0x18dc6aec183018a))) (q (q (w 0x9e414081729acb 0x35d606487169adf 0x36360008ac304e9 0x1adc1b882790502) (w 0x1f245e2852d0d9a 0x2b460d88ad09b2f 0x1c48a88ef12c1 0x36043a94d9d8466)) (q (w 0x365c02e8c9703c2 0x1740f54c97800e 0x18cc02683429b3f 0x1ac2319ca07143a) (w 0x2114358c6370306 0x325e64b80011b2e 0xd2c649873d19a1 0x1f543e584d5069a))))) (q (q (q (q (w 0x359452986790fa6 0x1f5c41b81650c6e 0xa0464b87cd0f86 0x25d43524d978f92) (w 0x1ac46d1c2811b43 0x328a6cbc4511b2e 0x36763ec8d9d0c6e 0x1f4c3ea84d519a1)) (q (w 0x18dc6b2873d14a6 0xd2c58d8c9302ca 0x1f5c6ce87cb069a 0x2f143e487cd0f86) (w 0x334664b8d970f8e 0x21c47885170fa9 0x135427085130db6 0x1a544a787e109ba))) (q (q (w 0x13c1a58bdd0d4a 0xdb451a8d6f0f96 0x2f142288cd104f2 0x1f343e187d70f92) (w 0x1f0e6cb87c7192e 0x78413a82791b41 0x1c358845100ba 0x1ac63e18d970f8e)) (q (w 0x328c49b8d5b1b01 0x19045e28d650aa6 0xe7400387db00ba 0x1f0e35887d1088e) (w 0x1f4c3e3c4d5130d 0x111c1ce87c31596 0x17923e1c6b10fa2 0x1743e44c979ade)))) (q (q (q (w 0x6f413b8001038e 0x1124222839d144a 0x154c39e8937192e 0x325e3ed85971926) (w 0x1f1a668c4d5097d 0x28443e98445073a 0x1c0278c970892 0x1ac635887d10f86)) (q (w 0x1ac46b7805509dd 0x1f0c027804d1926 0x2d4404340558fbe 0x1f0e49b85528d63) (w 0x17aa3a6c02b0e99 0x8442d347c783c6 0x80c6cf421187ce 0x13544a44027804e))) (q (q (w 0x2f438b42038b2e 0x1545cd8bc5018e 0x29d405f808687cf 0x35d404347d389aa) (w 0x1f4e26a8a750fa6 0x1f4c34980551a35 0x31c02e405580aa 0x1561f380548fa7)) (q (w 0xf9e26784d50d61 0x23e202ac0550fbd 0x18e41a146b196b2 0x122c2858a99187a) (w 0x26a42658a9896a3 0x2584119884e96b3 0x282c479484f9382 0x2a146124b9b8e1e)))))) (q (q (q (q (q (w 0x1d0c2418c25877a 0x2ecc01686c8992f 0x309c4164d1b83c2 0x26320cec199033a) (w 0x33c385482d86c6 0x27a26adc0d51aae 0x30464a475b8eb6 0x3d450649e98176)) (q (w 0x359621c86a4992b 0x1b6a476c8ed1a95 0x13ec3528515089a 0x15444de8a4b09be) (w 0x9f418b8ca29a97 0x214469988e89aeb 0x365e3df831b15fe 0x228c46e846113d5))) (q (q (w 0x5546b383429b3b 0x5326b3c18d0246 0x13ec4b78039099e 0x359c28985231762) (w 0x536091818d1826 0x191c64d80f70c7d 0x19fc18f40f78612 0x36745e780cb16c2)) (q (w 0x290c33f431f9b2e 0x228c5e786bb0d32 0x1a662248da28a47 0x3dc434831f0a46) (w 0x23740a687e106ae 0x15443298d971146 0x211416a8349060a 0x22cc03680671a66)))) (q (q (q (w 0x20d457f88a100e6 0x1a6207bc85111b6 0x28320a6c85115fe 0x31440f986470aba) (w 0x21fc1a6814d179e 0x34cc42282d501ee 0x228403988b300da 0x236c41a8aff0502)) (q (w 0x266443f40f790a2 0x7cc020414d95fe 0x283218fc697034e 0x27342d4831f0e9e) (w 0x414506431f8aa6 0x1a5e4668aff0a47 0x9ac2f085ad084d 0x7cc0fd851901f6))) (q (q (w 0xc7c47381a706b2 0x273451b85510e0e 0x34cc42282d50aa6 0x2bfc14088a100da) (w 0x1b0442888db106a 0xa4a0a6c14d064e 0x3cc04580350162 0xe6c27d8039099e)) (q (w 0x16c029849b0a2a 0x11642ca82090db6 0x1f8451685e1031a 0x2284122835704a6) (w 0x365c45188dd11b6 0x28bc2a98a37108a 0x34cc18282811926 0x23340a68aff10a2))))) (q (q (q (q (w 0x2c0403680670c96 0x1cc45980f70d2e 0xd641a88511142 0x1a9424d83d713e1) (w 0xd4224896f197e 0x22cc07b86970c7e 0x28bc039806700da 0x228441a82811926)) (q (w 0x214445188dd11b6 0x214465b88e915fe 0x214442288e8806b 0x7ec4ae40f795fe) (w 0x28dc65f8a2d07ae 0x2bec6cb414d8aa6 0x172a0fdc0351002 0x3dc450825309c2))) (q (q (w 0x128c0a642098946 0x11745178cef09fa 0x324c38782d704fe 0x2ec417870a829b) (w 0x7ec4f48a208527 0xd44008d970316 0x304149403581ee 0x53447441fb830e)) (q (w 0x20d447382d705aa 0x2bfc42888db1142 0x3de01a879b01ee 0x1a9439e82091459) (w 0x23a422e8c930d2a 0xd43cd80f70b52 0x1a9201ac85115fe 0x2bfc07bc45d166a)))) (q (q (q (w 0x826474814d8f36 0x2cf44f48d571441 0x1a4a104c2090316 0x2bfc18d829389ca) (w 0x8243df88e9063f 0x23040648c8c8413 0xd6645184cf09aa 0x15021ebcaff0d49)) (q (w 0xf5c2248445073a 0x1354389435986b2 0x2bfc1ac88b307af 0x826104880111d2) (w 0x24e441580f70f35 0x228c46e8991191a 0x8244608aff11d2 0x2fc38540f7806a))) (q (q (w 0x25d413c869d17ea 0x3dc45984510e26 0xd457f82091182 0xc7c3df40f791d2) (w 0x25aa07bc8e901ee 0x82646d883506d2 0xc6418fc41f1301 0x8241bb85e10bca)) (q (w 0x236c41a834d0696 0xd642c3887e86b3 0x1d642d480350b2e 0x2bfc64986c50e7a) (w 0x3dc2b188e311d2 0x2a0c09284a686b3 0x2fc401a88a30e16 0x1c4c47444fd806a)))))))) (q (q (q (q (q (q (q (w 0x366452f45879166 0x35446084890b0e 0x261a2d6cb3d15fe 0x122457f86a515c2) (w 0x16b438580cf1182 0x2df40b14697967a 0x604466879b0a32 0x1a5c459892f09f6)) (q (w 0x49406788c10912 0x13f43df85ad0e16 0x213a0c0caff167a 0x228c01a8129000e) (w 0x2e420c0c18111ba 0x8cc00784a71712 0x200457f8c95006a 0x2bfc64a44fd8302))) (q (q (w 0x23a422487808b5b 0x384605892b17a6 0x324c39e82790aca 0x3c01a823304e6) (w 0x13f627e8181000e 0xc0425ac4b50679 0x9dc64986c509fa 0x8cc57f827304f2)) (q (w 0x60440085ad006a 0x9e4228897489fb 0x22cc2c38a3511d2 0x13f601a8aff09fa) (w 0x9e40158a830969 0x1b1407a827304ee 0xd44518c93141a 0x1a542ed85b2896b)))) (q (q (q (w 0x144428983eb11d2 0x1f8407d88cd153a 0x27041a483630ea6 0x28c2a98a0d0e62) (w 0xd4451870b013e 0x13f425a821511ce 0x161e57f81811002 0x297c459846711d1)) (q (w 0x1c3c57f86950892 0xd2421445ad9926 0x3d42d6851306ea 0x20046498a0d0d8a) (w 0x2fdc13c8aff0302 0x2aba214c0350b0e 0x27c42ad844d0742 0x22cc31f871d159a))) (q (q (w 0x145c3a7851509ee 0x20d44668b23020a 0x1bbc47388db1142 0x16b401f84290aa2) (w 0x161c00d802d141a 0x200427e84b5042a 0x129a0c0caff0302 0x2fc43858a83013e)) (q (w 0xd445184fd0302 0xc6c66188688303 0xc4417b4429861a 0x13f661085e4896b) (w 0x23022c3c17d0ec9 0x12260fd84891ab6 0x1a403785230c95 0x154c3768aaf1796))))) (q (q (q (q (w 0x111c0278b228b5b 0xef451288e28b67 0x22cc2a68ac91182 0x1a5425185170b5a) (w 0x228446d8aff0d4a 0x259234bc39d106a 0x190650a8641009e 0x6f42d984d50d2d)) (q (w 0x16b445984f104ea 0x1f84244880111ce 0x1a5425185170a32 0x228446d8aff0d4a) (w 0xd41398035106a 0x42c1ac85d28b5b 0xd410a823510fe 0x122440085ad04e6))) (q (q (w 0x14643f086a5006a 0x5360a68aff0d2a 0x1804369857b164d 0x206c40043598b8e) (w 0x27c40c080c510fe 0x228441a88e306b2 0x1bb4649873d11b6 0x1a5425185530e62)) (q (w 0x1efc26a88c109c2 0xd6657f86a509ca 0x2bfc277866919f9 0x313c434830d1926) (w 0x239c2b2803506b2 0x69c18a8cca86b3 0xa242e386d90e12 0x13f461085df050a)))) (q (q (q (w 0x23041ac88b3040a 0x228441a84d509c2 0x324c39e86c511b6 0x2bfc35286950946) (w 0x5364738565029a 0x3dc5308a1916ad 0x236c450847d11c6 0x324c39e86c515fe)) (q (w 0x128c0a684e10b52 0x23a457f86a50d2a 0x2c6c065886881ef 0x135446080f704f2) (w 0x2bfc35284e50f7e 0x147c24f84c081ef 0x200406589991182 0x1efc0d381fb0dae))) (q (q (w 0x2c6c18d831910d2 0x21fc510834f069a 0x20d427d841d0302 0x3dc2a689dd11b6) (w 0x2bfc651875305aa 0x135406588c0829b 0x3dc2a28aff18ea 0x21a20a6c14d0303)) (q (w 0x53657f814d1636 0x2bfc0c0869311d1 0x2824214805c8303 0x53413c80350302) (w 0x1a3c2ee8208806b 0xc341b988e90bba 0x243c57f803510d2 0x3dc64986c50a9a)))))) (q (q (q (q (q (w 0x7fc2c84035829a 0x97462e40f78416 0x29841958500829b 0x186c5304181941a) (w 0x315c0a6833e83f7 0x17da0a6c1e104de 0x18fc36782a508e6 0x17345b887350e6e)) (q (w 0x8412881f90bb2 0x30443b983d10086 0x153c3a48553126e 0x7fe2ab8acd0836) (w 0xd2104cd2d155d 0xfb4479425d8e56 0x351426184d30a96 0x154437e86ef074a))) (q (q (w 0x145428b89f0854b 0x1e8c00d82a486b3 0x1e8441781630226 0x59468a879d0f6a) (w 0x3546ab8bb687a3 0x1e741e887b107db 0x1e721e8c75d1a2a 0x10a668a875d07da)) (q (w 0x11ce28b844b0971 0x1e8c015872b0df5 0x1e940b181170226 0x12f4239847700d6) (w 0x1e841ce839f074e 0xd468a81650f6a 0xfc213439f88ea 0xe9e1f888f30a92)))) (q (q (q (w 0x112c2a58b87011d 0x14c21f8c8f3089a 0xfbc3dd8b8b0c56 0xe7c1d383f107d6) (w 0x1bbc37e870713b2 0x1e8464985510e1e 0x1ee4235879d0f6a 0x1ec423a803507a2)) (q (w 0x3346b4439f8852 0x24b468a43a781a6 0xfb426087b087a3 0x15440a286fd0a8e) (w 0xe7c1e880f51a2a 0x1d7468a879d074e 0x25e402d8028828b 0x25bc509402988be))) (q (q (w 0x1ee41d1847c873f 0xd42a3872b097e 0x126c60084270b52 0x25bc1f584130f7a) (w 0xa452f84470892 0x1eb43db87b50f56 0xac01684f102ca 0x3d408987b10f46)) (q (w 0x1c1c6ab8afd07da 0x324c2a8873d0dfa 0x34543ce81450f5e 0x59458f40298eba) (w 0xa43d9879d1a2a 0x5165d380348227 0xaa45c789e50be9 0xe241c28be4874f))))) (q (q (q (q (w 0xfc651d844487a3 0x225a214c6070069 0x194c2a8444d99ae 0x122632f803488e7) (w 0x294301862f0dc5 0x1dec65140a5858a 0x26943a944b994b6 0x3ca25ec87d1336)) (q (w 0x3ce10885a7041e 0x113c2f2836f1291 0x83e649873d0b3e 0x315c50482b7186d) (w 0x113e0c2801886df 0x21e227ec175186d 0x2cca28fc87d12aa 0x151e5c782a904d2))) (q (q (w 0xd22a4c5e71771 0x122c01a457b940e 0xade15b80348917 0xd215dc2bb0069) (w 0x180c01a45ad8c2a 0x180e30280348b9b 0xd22afc55f0069 0x179c2b24605932a)) (q (w 0x17fe2ff80348acb 0x125a164c5e70591 0x184c01a44978bce 0x17ee2fd80348c0f) (w 0xd2241c4830069 0x179c24a4485890a 0x12662f38498892b 0xd2248c4910069)))) (q (q (q (w 0xb0401a45fd8bfa 0xb1616280348583 0x158a309cac70069 0x2bb401a45638bce) (w 0x18ae59680348c2b 0xd232fc5e71701 0x24cc01a46699706 0x1a5e5ae80348d1f)) (q (w 0x2ea2257c4af0069 0x23ac01a46998bce 0x1b0641d80348d77 0xd2367cb0f0069) (w 0x28e401a46d79006 0x1bc637880348e17 0xd238ecb630069 0x179c29c42e785ce))) (q (q (w 0x1cae4a980348a73 0xd2371c6e30069 0x30f401a4735987e 0x1d3e62280348e6f) (w 0xd23b2c9730069 0x2ebc01a477b931a 0x1e6e41280348f03 0xd23ceca990069)) (q (w 0xf7401a47a198c2 0x1e96645803487bb 0xd23d8cb990069 0x26dc01a4297852e) (w 0x1a2634480348f6b 0xd23dfca1d0069 0x305401a44f389e6 0x8162f382048fc3))))))) (q (q (q (q (q (q (w 0xd2298c5310069 0x35fc01a42c38586 0x200e6b180349003 0xb2a27ac5e709e9) (w 0x179c5b042cb8bce 0x2ce05980349037 0xd203bc0770069 0x2eac01a482591e2)) (q (w 0x20ee6a48034906b 0xd2428cbc30069 0x12dc01a486993b6 0x21fe6588034896f) (w 0x8f2450cadf0069 0x179c536423d8bce 0x22ce68680349147 0x297230bc5e70c2d))) (q (q (w 0x212c01a48c18bce 0x23362f38d309097 0xbb246dc5e713ad 0x74401a42ed8bce) (w 0x95e12b803483a3 0x2e42174c2e90069 0x179c5c248dd8bce 0x239e4f9803491c7)) (q (w 0xd20ecc5e703b1 0x2e9401a48e9953e 0x23c6567803491d7 0xd2497cc290069) (w 0xea401a43d387a6 0x123e24780348753 0xd20e9c1d30069 0x20b401a46338c66)))) (q (q (q (w 0x24ce6338034905b 0xd24a9cc430069 0x179c45b495d94c6 0x22de5ac80348bcf) (w 0xd24b5cc970069 0x248c01a4973969a 0x26065a880349247 0xd24c6cc1d0069)) (q (w 0xdbc01a40a5814a 0xdbe4cd887c806b 0x232c464821d1ad5 0x18bc2e6499590e6) (w 0xfbc2f749b79452 0x1b8c6c283428bdf 0xc2c0bb8a608dc7 0x56c1ff8bd91652))) (q (q (w 0x3540948349122a 0x4946c281a3067e 0x2e321ffc12901aa 0x4940d28a6f08e2) (w 0xffc1c1812901aa 0xc2c28049d781ae 0x1c1c39885ee93b7 0xc2c2a885530a02)) (q (w 0x85419d842917b2 0x27fc40c80f513ae 0x4b46bd8b2b0e36 0x2ca41ff8387034a) (w 0x354092812901ae 0xc2c561859287ff 0xe0c2ab8bd90de6 0x237410a81a1159a))))) (q (q (q (q (w 0x69417883ff07de 0x35ec40c854d0c9e 0x2acc46e45ef81aa 0xffc06a85ef1042) (w 0x122c55845ef85e2 0xa6c4ed8bd893af 0x10a41c381a093b7 0xffc2f789db068e)) (q (w 0x25ca2f7c0d5034a 0x1c6c11a83d111ba 0xbc41ff80d50bde 0x35c40445ef819e) (w 0x3542f780cf13b7 0x122c65d884e8bdf 0x35c29c801301aa 0x31924f2c3ff0bde))) (q (q (w 0x1545528d1915f2 0x27941a488f106c2 0x35429c834311de 0xffc06b82330026) (w 0x421ffc5ef018a 0x2bca2f7c291051e 0x35846bd49e5800e 0x32bc65149e99596)) (q (w 0x154c2ab81fc93e7 0x281e45688af03fb 0x1cc456c8c710b61 0x8c443c4a138aa6) (w 0xb742fa4a1590f6 0x14b432a82a3190a 0x26409d81548547 0x4ee2cb8c108133)))) (q (q (q (w 0x6f40f089950001 0x21e468388528beb 0x1164421499590f6 0xa60c180289087) (w 0x287643e871310dd 0x1ef4433830b17b9 0x28961548b789443 0x1c1c4de85350a75)) (q (w 0x144c27d45358aa2 0x1c4c50888588a77 0xe4469b4a358892 0x28e638988668723) (w 0x210c32683570ea5 0x14743498319062a 0x217c1f2886708b2 0x146c2678855100e))) (q (q (w 0x202252ecb7f0f92 0x1e9c06080bb14a6 0x5940b581790fd2 0x1f2428c885d14ba) (w 0x1f240be84fa82d7 0x2d2a0b5c4cf02d6 0xb941a0417992b6 0x48c0a9809d0172)) (q (w 0x301c1b184ab02d6 0x1e9c0b7853b02d6 0xd8c0aa409d899e 0x13a42938be10856) (w 0x48c42b88611272 0x24a2215c09d02d6 0x301c25584950162 0x5ac26784fb0a26)))))) (q (q (q (q (q (w 0x10ac04e81750957 0x133c0bc8086813b 0x16c078442b90ba 0x257c43381610f06) (w 0x1a9427d84490a26 0x24e42a889bd02ea 0x133c42b88610856 0x58642e87e902d6)) (q (w 0x32bc215c69310cd 0x5843d3816f099e 0x21a04ec7e9013a 0x1ae42608555040a) (w 0xd3432686db093e 0x1774431885906ea 0x217c43387211a56 0x1b144298855100e))) (q (q (w 0x154437e8c930e1e 0xf5426784fb083a 0x58630d8319062a 0x210c36d827106e9) (w 0x1884305886708b2 0x10ac18a831902c2 0x214c42a880710be 0x107464987590d8a)) (q (w 0x328a138c4cf09f6 0x186c36d834d120e 0x7ee305860d03f6 0x1c3c0ba8271128d) (w 0x2743f484cf1926 0x10ae0be87ca84e3 0x127e31b83651641 0x149e006801311ed)))) (q (q (q (w 0x6f40e38b070ff5 0xf6e1ed8b9e8a77 0x6b40d8869d03cd 0x17760be87da83cf) (w 0x252c2aa86090e6d 0x21a41ce886312aa 0x11b2390c8610d76 0x1c844ae8939195e)) (q (w 0x2184290852510ce 0x243c387890910ae 0x50c289840f0e22 0xb9c050814488db) (w 0x24e4657814685cf 0x182442b8143099e 0x2bd439d88610e6e 0x1c46245850b0a26))) (q (q (w 0x50c4938b9b0965 0x1aec378839d10b2 0xe6c28983eb0e22 0x1854285861315ea) (w 0x218439d848b10ae 0x32bc2ea88668c2b 0x1aec26787e90286 0x1cac0648a6901ea)) (q (w 0x122c173850b0262 0x1c6433d815e8bab 0x1fa439a84cf081e 0x50c098812d0e56) (w 0x1852388c51305ce 0xb4267858f08da 0x11b61ee87350056 0x11b440487a11301))))) (q (q (q (q (w 0x11b61738145058a 0x11b623680f50e21 0x133c42c89270ee1 0xe743958735077e) (w 0x142c2ea83eb0262 0x50c173846d104a 0x28343f4446d8916 0x142c07a814301aa)) (q (w 0x27c404458f8916 0x2094285804d0b1e 0x21844f5858f8916 0x14a43e445d590ae) (w 0x144c0a18d768c2b 0x17562c785d509d2 0x163c42b88611809 0x14dc3f445d58baa))) (q (q (w 0x202459f812b0892 0x1cec55f8af701ea 0x11b424581430e86 0x175439a858f0a26) (w 0x244c3878cec8e23 0x214c3f487c909fe 0x202459d812b0752 0x163c2898143013e)) (q (w 0x175438888590e6a 0x192c26f43a98916 0x103c225806f00d2 0x244c376870f11e6) (w 0x13fc30a44df8cee 0x1cc41c897310a6 0x2154403885f09be 0xe742c785130286)))) (q (q (q (w 0xfac38886bb10b2 0x1fa405f87a7011a 0x102c23681a5019e 0x1cd442b83a90c26) (w 0xee44f543a98baa 0x175435d846d0e76 0xea442b858f10c2 0x11bc25486b88753)) (q (w 0xf541d1857e88db 0x218c55b846d0e12 0x5ac09e885510be 0x50c35284fb083a) (w 0xe8e2a68ac9099e 0x137e26781431471 0x12ac25481610c41 0x215442f885d0e12))) (q (q (w 0x10742a6890f027a 0x13ac0c6869308b2 0x5ac352845d0f06 0x133c0a1886709f6) (w 0x15344ee80871696 0x133c3528a35099e 0x24c20b0c8670286 0x7e412683d503f6)) (q (w 0x2d1c64c89490a56 0x21c49c87a7195e 0x1a9428b86c502f2 0x133c42e84fb1926) (w 0x50c42a880710be 0x5ac09e886110ae 0x25241ea870883f3 0x215442f8caf14ae))))))))) (q (q (q (q (q (q (q (q (w 0x1534487816b027a 0x133c27d86a5083a 0x215c49c81fb8286 0x12ae0fc84f110c2) (w 0xe8e0b08aef0745 0x6343c1845310b2 0x12ac04384eb04e2 0x13c40b5886110ae)) (q (w 0x133c0a186a503f2 0x218442b83a284e3 0x142a1d1c1f909e2 0x21640b088630e8a) (w 0x215c49c80870746 0x133c27d851310c2 0x4642a689dd0286 0x7ec0fc827102d6))) (q (q (w 0xe440b0c1f909e2 0x133c32c86a483f3 0x7e40c687830286 0x216204ec09d02d6) (w 0x11240b084df0f9e 0x58626781430d4a 0x5840b5c99910b9 0x50c3f4809d10a6)) (q (w 0x1f9c0dd409d8062 0x8545b382f282c3 0x193c5538b8f06d6 0xaa42a789c50a9a) (w 0xb9404d82c883f3 0x21620fdc34102a6 0x2a42138c1431472 0x169c22643918176)))) (q (q (q (w 0x4a429c43a3871e 0x114e4bf8564889b 0xf22255c1a50d91 0x114c62743c98872) (w 0x114c2f5443983c2 0x1a4c67c44538002 0xeec657835d02ca 0x49405d8c2d02c6)) (q (w 0x137c1d1819e89bf 0x15e422981d703c6 0xe8e0008439089a 0x26fc21cc30d06e5) (w 0x114e069805c889b 0x18ea26fc1bd0ee5 0x2f1c02e44eb8a26 0x239c5f78cba89ff))) (q (q (w 0x30c3db457f8372 0xaa40c189a110c2 0x163e00085030ea6 0x15cc2b884df0b19) (w 0x231226fc8d90502 0x18ec29481a7021e 0xd343ec81c10392 0x2de43b983490696)) (q (w 0x137c64085031082 0x15c411d88d5043a 0x208c2ba85670aee 0x239c14d8877111e) (w 0x6e40d980010502 0x1b02087c8d9036e 0x26cc1cc85770202 0x137e2bf85710ae6))))) (q (q (q (q (w 0x20742bfc5e90981 0x15344ee84df0e6e 0x6e465d846b021e 0x6dc2bb81b30ae2) (w 0x80c1828cb8821f 0x6e44d98c8114aa 0x15cc0db81b30ae2 0x1a4a26fc10f11b2)) (q (w 0x1f622eac30d09aa 0x5940be89a1163e 0x137c2ea88608c2b 0x402310c61511b2) (w 0x19662b985711366 0xd3c31d85290fb1 0x19642768a610692 0x15dc30a86211172))) (q (q (w 0x6dc0dc81b30aea 0x210c34a461590ee 0x18ec2898b1b0c43 0x298426e83490696) (w 0x15d42b385770d26 0x13b446c888f1046 0x6dc17881b30372 0x268406280288acf)) (q (w 0x159c32c88608cef 0x231443b88b90cee 0x175446c45678c2a 0x30441783908cb3) (w 0x5f44d080290fb2 0x137c430865902ca 0x159c30a88c51126 0x105c1958bbc8723)))) (q (q (q (w 0x144c2948c81118a 0x1d2c0de863b0b1a 0x15343b987d90692 0x15dc2b888410b1e) (w 0x6cc14085750ae6 0x87446c81b70372 0x40443044178002 0xa042bc8773038e)) (q (w 0x22e4000821d11b2 0x35ac34f8aae89bf 0x22ac0de839d08a2 0x2344542858d0b16) (w 0x15cc2b888c509be 0x22e4000821d11b2 0x14a431d4417882e 0x21042c787d90692))) (q (q (w 0x8ec14088d5082e 0x15dc2b883910002 0x21dc46c81b70aea 0x3143db410f821e) (w 0x2c6a1c8c1831342 0x2ac0f588611b02 0x22ac2248bd31486 0x26f42b984670966)) (q (w 0x6cc1ff867116d6 0x43c2b881b70372 0x2aa20bc39111b2 0x9e42768a6b1366) (w 0x36241a4837514c2 0xe442b984170a26 0x1b140db81b90366 0x105e46c85711926)))))) (q (q (q (q (q (w 0x2f4c27680d90155 0x15cc2b884671156 0x6dc0dc81b31a66 0x4649870f0722) (w 0xd2427588d9082e 0xe4420b8001108a 0xe4646c85750aee 0x44d9867f0155)) (q (w 0x1c4c42288611156 0x1f642f4817d0baa 0x15c431d834906c6 0x23642ba85730aee) (w 0x6dc1c8881d021e 0x144c055c1b30372 0x6cc0dc85e8882f 0x6ce27d8391036e))) (q (q (w 0x2f343ec41b7882e 0x6dc0b2817d1342 0x14bc05541b7821e 0x2ae0db8399072e) (w 0x6ce20b89a10365 0x1e4c0c2845d0d29 0x105c05581b3163a 0x1262055c8d9021e)) (q (w 0x43e21b81d11036 0x13540d9c95b0981 0x6e623581b78fe6 0x30c43ff863d0525) (w 0x6e60dc80cb1a2a 0x250c01dc10b0075 0xdda1c8c78f0f0a 0x1b1410f82650626)))) (q (q (q (w 0x35d42918acd00da 0x1e5c0e885571926 0x101c204878f0722 0x1e1c3bc80190f2a) (w 0x1841f584370f22 0x2c0c4b5431388d6 0xe421cbc57911c6 0xe5c1808061068e)) (q (w 0x2404203804f009a 0xfac23583870626 0x32c22384451a46 0x28c0dc84c701b2) (w 0xee01d853c8627 0x1d4c1a4833d0f0a 0x283c2a743998f1e 0x9b40c88a86882f))) (q (q (w 0x64620b846b098a 0x57c18b805f0eb5 0x14b4366867b06ee 0x230c3d98873069a) (w 0xcf40c88889103e 0x1d4a02fcd230692 0xe64024805f1a46 0x9cc13c82770602)) (q (w 0x2a44203804f009a 0x405180d9070e 0xfac0658d230626 0x17e23581b9088e) (w 0x2a440008d330605 0x28c06c8387060a 0x6e405187a302da 0x21f20c8c0cb01b2))))) (q (q (q (q (w 0xe5c02e42739a66 0x131c06c8387088a 0x1720c8c19105fe 0x120c2b280d9040a) (w 0x17c1c3844512de 0x2e4c05584470812 0x28c1c380d90322 0x27741dd84c080bf)) (q (w 0x17c23580870a9a 0x15344ee857e8323 0x6b40d581a908d6 0x6440638a4d070e) (w 0xe6a0c8c05f0146 0x25e42b28b03090a 0x164c1c38a7b14be 0x1340a842ff8156))) (q (q (w 0xc4e22381518092 0x124c25881650c6e 0x1a2218bc8ff1362 0x286c13b873b0602) (w 0x1024051805f0932 0x14fa180c191009e 0x232443987d5043a 0x19cc4e28a0f098a)) (q (w 0xe4219ec28304da 0xcf40a8818d00c2 0xfac20483010002 0x6e406e831708d6) (w 0x43c24984b11362 0x111c051805f0322 0x43e055862880bf 0x17e0c888ff00bd)))) (q (q (q (w 0x21a0c8c18d13a1 0xc0623581b99a8e 0xc0218bc4c3010d 0x17e02f84cb073a) (w 0x1302180c4d50981 0x6dc26a833d9626 0x3840438a5f0892 0x386235805f0146)) (q (w 0x132c0dbc3870401 0xe4605580e10906 0x2a0c1ccc5fb0b99 0x3242238409034a) (w 0x16a426580a3070e 0x2664643441781c2 0x130e3728d231906 0xc8410988150015))) (q (q (w 0x2ac26187b1052a 0x84c514833e8017 0x16ec2ff82950642 0xe44000800b0986) (w 0x111c015825d004a 0x132c4bc839b07c6 0x36c52183870906 0x384051805f082e)) (q (w 0xb1c1cc400b8156 0x19bc13a85a915a2 0x132c223802b0722 0x36c0058bf101c2) (w 0x2e051805f082e 0x165c39e89890bbd 0x1c342df8c930b8a 0x6b44808c81034a))))))) (q (q (q (q (q (q (w 0x32462581a90356 0x131c26580a3070e 0x29f4352402581c2 0x266462d87e88427) (w 0xa565f88d1f195e 0x4190ccaf1a65 0x248429686b7052a 0x290c22482130d4a)) (q (w 0x28c02f802501b6 0x3452005c0e10016 0x28c070800b126a 0x29ec07084cb14ee) (w 0x382005c0e10996 0x4ec3cb402592d2 0x71c2a68ac900c2 0x4654890b15e2))) (q (q (w 0xb4c04980048427 0x1ae42fb8b0b007e 0x219455b801b141a 0x201c42a88090286) (w 0x153c396854d0e96 0xa5654485b4800b 0x444325851d19dd 0xa5444c879711ca)) (q (w 0x15bc0cd82ab0552 0x324c38786b90bee 0x153c396854d0e96 0x9d413c81388223) (w 0x1ee214ac7bb0337 0x44414a85570336 0x3246918a0d007e 0x4462b28beb0036)))) (q (q (q (w 0x1408881a104ed 0x13c4051846b0426 0xfe41cd83cb07d6 0x20fc5f583870902) (w 0x2c2b28025080e 0x2ac070848b00be 0xe1c24084cb0402 0x1faa002c0ab01c2)) (q (w 0x16d4154821511ba 0x28ac3a5872d0bee 0x1ff43fd854d0a9e 0x20fc5f580050fd2) (w 0x941f58507080e 0x28c235848b0aca 0x1600580e100be 0x14012c4cb1645))) (q (q (w 0x2dda088c00b01c2 0x1ffc649875914b6 0x8062d982768337 0xbe40de81c70002) (w 0x17c0cd42138536 0x1fa410985cc8337 0x1cec265819b0c12 0x17c3fd852d0d6e)) (q (w 0x66e070800b000a 0x302c00081c70275 0x28ac2fb82a90fd6 0x11ac3ff81110336) (w 0x15343a58ac90ffa 0x2c02f87e90ff6 0x20fc5818c248223 0xe1c26584450af2))))) (q (q (q (q (w 0xb3c19687148337 0xbdc17c809306b2 0x1c1c35b84c508fe 0x15542a8852d159a) (w 0xfac1e583e317a6 0xe5c5658c25037a 0x1fd43f687f708d6 0x66c1c384830af2)) (q (w 0x17c3f480050906 0x131c222800b0ffa 0x24e07081110996 0x44404985650409) (w 0x214a049c00b01c2 0x29ba01dc85d0076 0x9b450641118b66 0x14e442481ec8337))) (q (q (w 0x18dc0cd41ed8056 0x111c026819103da 0xac06d84451476 0x28c049805f0dce) (w 0x12b4258800b0aca 0x38426384cb0cbe 0x54431b419b800a 0x644141415182ca)) (q (w 0x151c54b41919286 0xc4c1368d170866 0x2ba40c881650286 0x42a886530e0e) (w 0x11ac00380db0402 0x12b425880a30126 0x1426384cb0cbe 0x17c00580e10336)))) (q (q (q (w 0x132c655865e8323 0x2c0cdc0e1098e 0x66a0c8c0050322 0x23720cdc00b000a) (w 0x111c50680f5009e 0x12b40c8819b1b22 0x17c051865f0962 0x38400284cb098e)) (q (w 0x348458241918126 0x2bc4030806d0f0e 0xc9c01e8c0b0002 0xf62968a0d0d6e) (w 0xd1a0cdc0ab036d 0x13c1f18bd30bfe 0x11142bc844712d6 0x66c01e8ae9070e))) (q (q (w 0x6442418093098e 0xf602f80e10996 0x20cdc0eb19d1 0x154432989430222) (w 0xc3417b4111800e 0x6f401d852d0d6e 0x11ac223839707d6 0x120c1c3896f0222)) (q (w 0x131c01e84450156 0x644049800b000a 0xee02f80e10996 0x644241896f1519) (w 0x2ac01d838701c2 0x124671839a8077 0x111201ec10f07fa 0xee07084cb0076)))))) (q (q (q (q (q (w 0xf6055896f0079 0xec002800b0049 0x296c699400581c2 0xe746a3400b8ffe) (w 0xee26585f8804b 0x124a02fc45b0009 0x24e055838717a2 0x27ec2248c6f00bd)) (q (w 0x38600280c31aae 0x28ec249812b0125 0x1406b80a301c2 0x318c26b8d8e8127) (w 0x1124049805f000a 0x11ac01284448127 0x27ba02fc09300be 0xeec52f84c10892))) (q (q (w 0x28c235808701be 0x2fb4000409380be 0x2f646bd88090de6 0x28c1c3870d1202) (w 0x131c00280d500be 0x38665782f681bf 0x71c6c386e90f71 0xc8443340e181c2)) (q (w 0x1b142a6864f01c2 0x35402f8bf31926 0x11a40b140e1800a 0x2f4c42483e313d2) (w 0x144c5e482f6821f 0x32d45518157061a 0x2b4414c81930062 0x11244f48aa502c6)))) (q (q (q (w 0x2b044f941118906 0x120c1cf81110002 0xe5c0de810f0aca 0x28c1c380e11422) (w 0x37c26380d500be 0x12402780ab000a 0x37c204804d07fa 0xfe424940498126)) (q (w 0x14646774093872a 0x219c3c1885d0f92 0x6a40d688b281bf 0x101420484990356) (w 0x31406080a3070e 0x38605580050092 0x11ac6a3839d07e1 0x124c04381630316))) (q (q (w 0x3140498413009a 0x38405180050092 0x6413f87008127 0x15840b1880d0316) (w 0x35ec28380010342 0x24c20383871506 0x1402480a30182 0x6459287168033)) (q (w 0x30404984070a0e 0x6600280a30092 0x11ac1ce84cb062d 0x6600c84468093) (w 0x641ce84cb0371 0x61c417401988d6 0x141c26288208127 0x11ac07a844707d6))))) (q (q (q (q (w 0x1c1c02481630146 0x640b285510dfa 0x1bf402440e1800a 0x12642af8412821f) (w 0x20fc05182ff0b26 0xb44bc844701aa 0x1312088c00501c2 0x1ee429986f7141e)) (q (w 0x3943d9412b918e 0x193c26084c505ee 0x15442a686fd0e0e 0x58c07a812b038e) (w 0x29ec13b800102ca 0xfac235873b0b76 0x394280412b888e 0x50c25781130536))) (q (q (w 0x14060805f0032 0x1264043846b0366 0x28c00280d50926 0x394283816281cb) (w 0x111c04381110256 0x38401680d50182 0x50c0b28005107e 0x2762070c05f0032)) (q (w 0x640b2805f0076 0x17e201dc00501c2 0x384235802502ca 0x1401d80c5010e) (w 0x59452940058032 0x132427388d28033 0x1426640258156 0x17e24b80b28077)))) (q (q (q (w 0x15e02b8d2f02a9 0x24e2070c0ab0735 0x2ac4f540e58156 0x4ae05587408223) (w 0x520c8c0ab11a5 0x2ac00840158156 0x6ce05588fc8023 0x1b5a0dbc0ab1761)) (q (w 0x2ac5b241b98156 0x806055876683db 0x2a6a109c0ab1529 0x2ac619426d8156) (w 0x4d6055813484ff 0x3372141c0ab18d1 0x2ac0c742958156 0xb3e055883a831f))) (q (q (w 0x6ea169c0ab10d1 0x2ac5a741bb8156 0xc4e055896085ff 0x3a218bc0ab13e9) (w 0x2ac68240e98156 0xe46055896e8643 0x30d21cac0ab0b9d 0x2ac53243978156)) (q (w 0xe6e0558b428733 0x25721cfc0ab1825 0x2ac42743cb8156 0xfc605588ec87c7) (w 0x17ba1fcc0ab1001 0x2ac0b043fd8156 0x58605a814e8157 0x140c31f835106a5)))))))) (q (q (q (q (q (q (w 0x289415480ff01fa 0x2b3207ec1bf038a 0xe041be8001043a 0x143a140ff90d6) (w 0xd4603987ec838b 0x2a4a1a9c0731079 0x2202209c37f0702 0xdf4647441780e6)) (q (w 0xdec539443386fe 0x291c4d644478702 0x2aa41a4826908b7 0x2b343278215061a) (w 0xa041c0837d0a9a 0x3044ff4469913a 0x5d426287ab0fda 0xdf41a080f50272))) (q (q (w 0x1c1c2fb829b06fe 0x15342a888370e96 0x2274140837f0702 0x2274140830d03ca) (w 0xd2452441e5907a 0x1a8435b885b1306 0x71c4aa87270d9a 0x2274140838106f6)) (q (w 0xb744d74481861a 0x6fc42586470b2a 0x2274407888d037a 0x1e1c64f884a892f) (w 0x1784224807b0b2a 0x116c3598a370bc6 0x157c44e828105e2 0x22542bd85c502ca)))) (q (q (q (w 0x1a4424b883d0902 0x9242bd82270b8a 0xa041938003042a 0x120444a830d113a) (w 0xe1a4883d1132 0x212c2ca8ca70bc9 0x243c39e8703037a 0x89e44e869b1276)) (q (w 0x188c30480490a61 0x1e1a024c90f13ba 0x1794224807b0116 0x84410580490e7e) (w 0x9744258c190b2a 0xc113826b037a 0x157c186889d0502 0x226441e8481112a))) (q (q (w 0x1654024400382ca 0x1c0c0de825d1096 0xa0400183710d8e 0x120444a830d113a) (w 0x227441b8899107a 0x77412e4003907a 0x11a40f280028093 0x30342a94003907a)) (q (w 0x111a03dc37d06f6 0x22720f2c8950f86 0x3224209407b80f6 0x846001820b90d6) (w 0x1014113cc1f0425 0x1c2c1cc425d8916 0x19140f2855f038a 0x3fc108895b1132))))) (q (q (q (q (w 0x20f4001807b1102 0xefc0c8400385e2 0xdfc1bd8d468323 0x1534564895483cb) (w 0x225444e838106f6 0x5f45058bd48423 0x14a43e688f508a2 0x9ae1be837b0a26)) (q (w 0x205456983971831 0xdc62af82350f62 0xe664a98491157d 0x18943618609052d) (w 0x7141de84cf11fe 0xdec47a8881168a 0xc186889d06fa 0x243c10a86450422))) (q (q (w 0x153456686ef0dfa 0x22641c0837d0aa2 0x131409888888827 0x129c5a280f50d86) (w 0x111e1bf837d046a 0x2a940ec8ae30021 0x2b3410a8b450d86 0xe041be84471132)) (q (w 0x1544383821105e2 0x32242fb44478006 0xe04223829b08b7 0x1912105c20b06fe) (w 0x14f2223c5510dfa 0x222443587ed02de 0x29ec6a180cf0f56 0x194c0018379004a)))) (q (q (q (w 0xef40e2800f0aa2 0x11a61088447013e 0xef4234856508e1 0x8441058447038a) (w 0x120647a88808417 0x22741be837b0416 0x1b0a105c5510dde 0xc234823716de)) (q (w 0x1204108820b0abe 0x1bbc44e837d06f6 0xc3428042378aa2 0x23c4435832d08d3) (w 0x11fc28c87cd168a 0x8542098889098a 0x82c11b8899159a 0xdf410885510e0e))) (q (q (w 0xc1bf838106f2 0x114426a843a8007 0x22141bf837d06f6 0x246c06886c28417) (w 0x215444e80d904d6 0x8de223848b0006 0x1b0c3d0840b0f7d 0x36411b855f0586)) (q (w 0x1bac5648955112a 0xe041be837b11ea 0x111c44e800310aa 0x144c2248536846f) (w 0x1fb40ba8bcf04d7 0x259c55f80f50e66 0x111c245800310aa 0x31b2161c2371102)))))) (q (q (q (q (q (w 0x4843f6863704d6 0x184c07a8733008a 0x36436184071236 0x8dc44082c301a2) (w 0xc42a84470916 0x11440148aac808b 0x114444837d06f6 0xd4a11bc7ab113a)) (q (w 0x1b0c3f6836307f2 0x36406880d705d2 0x2274105800310aa 0xc0e888548417) (w 0x157c627420b8416 0x215406b844684d7 0x29dc2d942c38006 0x255444a83bd1436))) (q (q (w 0x1fb42198705126e 0x21541c0837b0586 0x227402288890006 0x111c440820b10d6) (w 0x3fe10580fe865b 0x110c44a844912f9 0x3fc44c84091596 0x20f414084471102)) (q (w 0x11c207fc89d065a 0x22540e283bd1a72 0x10cc382893712aa 0x111c07f82c30fda) (w 0x21541c0837b1102 0x227402288890006 0x1c1207fc20b10d6 0xdf41bd8433181a)))) (q (q (q (w 0x82c43580451112 0x8da022c89d01fe 0x3fc06b88850186 0xc42a80450fda) (w 0x3fe1618350808b 0x82e0e281b30cc1 0x84211bcb9d045d 0x36406886c316d2)) (q (w 0x2212196c00310aa 0xdfc1bd832d1a8e 0x227207fc0ff1102 0x11142ca8449076e) (w 0x7141de8bd3099e 0x1fb40ba81e5110a 0x3fc2b282110586 0xb0c3f68417008a))) (q (q (w 0x2fac4718d3881ff 0x1ec44081e5110a 0x11407f883d03c2 0xe108800310aa) (w 0xf441fb812f033d 0x382022c1df124a 0xe0c1da807b87f6 0x2ac1ad82ce81ff)) (q (w 0x5c465140ab8fce 0x18342d141718516 0x12ca0f2c6270c4a 0x2c5c09942118896) (w 0x23bc0dd41338a1a 0xb0e11a84550d7a 0x1302196cd0b0001 0xfc3544351812a))))) (q (q (w 0x1adc4d382f905ee 0x149a1a9c0030cf6 0x14044334379802e 0x61458d437b9a66) (w 0x18821bec8670f32 0x14641b6c00306da 0xdfe14282890d7e 0x944140827d16e1)) (w 0x9ec168864c84fb 0x352c2808a611aea 0xc0c1830b0272 0x703))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,67),(2,1728719),(5,819741996754403358),(8,98967590600843),(10,98967590600851),(12,120407194689569),(14,3568508561317665567577733999289327619426951178),(18,119311441715353),(19,15436406921),(20,10201292833),(24,12215115830),(25,6899870500373311791134),(26,571983915489844507729067917342),(29,118761685901510),(30,524949145873950733104911097995),(32,747805852612901954708832616486),(34,71032730817071915745009831),(36,8671010155020405497970),(40,936862535705043083),(42,1277980),(43,61964384996721368115658891),(46,15436537990),(47,66801195282514881545879698),(50,11806970149549589790752),(59,58639839069350577887559794),(61,8670924591577570017474),(62,108203104115611853010952271),(63,66498631664601462463430801),(67,1753174),(71,465522895143708307142464802077541291606022),(72,927841589400092719),(73,87421711753355),(74,2028471242300489109506482273075206),(75,916177787583101432530488442964),(76,4462669911486872350414054800588938),(78,119309226369078),(82,124257364500594),(85,70426828863060220126118002),(87,113261912137782),(89,995415378846400626),(110,117658348617867),(111,106393515726244408491163680),(112,116561924391106),(113,25942769225122153660669548427196984680334556897306),(114,977399330331181209),(116,121510599196879),(120,4462667441651496664702395689869452),(121,8597155625830064529556),(123,127006882013353),(126,19109822904843713711790809726998298653),(127,8671010162719537586375),(128,15436800183),(135,28791431367),(136,121510733349058),(137,10200817688),(149,127008761249990),(153,66499000662538279307149450),(154,65893098771575330949005467),(155,4462669911486872350414054800654482),(156,3691380761),(157,13208386732862775025702),(160,581898014606079509675604263046),(161,12214255649),(162,1017933926738837618),(163,522468140215894048),(164,8634058098081557733406),(165,968380584794873994),(166,69823841746828046554751146),(168,8117481710027910766625),(175,157232310509594),(176,56826191963904516446953612),(179,1288046537804562457),(180,5756041752418271371295),(181,8043600103708763095071),(184,62126165319697),(185,11812552750),(188,63228026224727),(192,265743168031686687),(199,8080642294766793973914),(200,977399330868158599),(202,80273610948643),(205,62870046285213568278339723),(206,1630431714076123171),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(217,121510599205058),(219,995415927595483293),(220,1058472919448469618),(221,98967791960232),(225,1612345298024587305),(226,127008090284239),(230,10846928735012546469894),(231,10847144907794660253702),(232,102816619053134),(233,8670811988390866919538),(236,842273197487636595),(242,62476048556324865623854287324098953250),(243,581890458081810129848624103558),(244,1693417239149862999),(245,1035927981128999046),(246,121509458231453),(250,6174507033),(251,66499000698567076326113426),(252,6456878372194774949914),(253,544750443698991235197847158899),(254,517973337956999210),(255,156548001685547136136507382776407676731426),(256,98968060395688),(257,62129319895096),(258,1040455773166624883),(260,481935193277063238),(261,8523391175782854901954),(262,12684034080),(263,508955141706686497),(264,1585317651671523360),(265,986403780672684226),(271,2170465435547780508135207559380998),(272,13355924648406880313355),(273,163425616307353245215308726278),(274,262473513392659557448776220682),(275,8670956118424497504450),(277,129204361732241),(279,58639839069354975732777094),(280,517972787932479526),(283,581890458303198084178522620038),(285,8707921672960638042284),(286,70730241085226080816947315),(287,1053937981860438154),(288,1053944578930204810),(289,1053944579064422538),(293,13429720619805338624043),(295,1058448728715944075),(298,7932811604558133379105),(299,56524034345510701504708722),(301,130307833036971),(302,8670956121173276508274),(309,1058472918307430514),(310,986403780538417306),(312,113261912195126),(313,837701420286599200),(318,4021732510230953451554),(319,842273747646120104),(321,98967590625448),(323,175924612169745),(326,2271877479334687806636249575604240),(329,62126165327897),(330,842273746907775115),(331,16375767154),(334,118208104316961),(337,4243233067197262110767),(338,255045874595977980374298140678),(339,136123914096138964260731154650880609959942),(343,59485062437019639940397353020015870024),(344,1540279456911474758),(345,927827290380279867),(346,828762948898177171),(347,100617462112370),(349,102816485367922),(350,103370832354893808502767703),(352,102816619585650),(353,129205167055002),(354,102816350888050),(355,837769598330101906),(356,819754100241612915),(357,8523413677836462268531),(359,6936818041063652671602),(361,69823546729544850863652978),(363,30789479956497),(364,930965367765784113939005112386),(365,1441184320109928477),(367,126034796609696959604080660),(369,103916131229862),(371,8338914727845095194738),(372,846779546564870258),(374,8744810645413869043827),(375,8634004010904221769771),(381,1058466873409659027),(382,102816619552880),(383,34730016632954332886450009156426498184),(384,22951944274),(385,118209782038640),(393,842272098110136459),(395,842273746907816075),(399,269902968788146322503121567778),(400,98967926169768),(401,1441182670238515217),(402,193520221216800),(406,113261375897712),(408,203417369329699),(409,1414190210337841178),(410,32438948806682),(414,396364601467994143),(424,465522895184273126349768142905644115116038),(425,8782565635006407006921444039057414),(428,14315123812294747291714),(438,279804675418565553326421057570),(439,102265051283517),(440,1058472918575865970),(444,13087522849),(445,819685921862836256),(446,100065222721584),(447,2292159900726657557949682746269730),(448,30226503153601754792476697),(454,127006881923177),(456,954878033860771985),(458,8670987644721400709314),(459,98967590600871),(460,8671010166567827824754),(461,8523382166934332653713),(463,1058466322848432282),(465,69823362131476081516896302),(467,66499000275189672045895722),(468,986406528108871734),(470,12027664488512367419398),(471,2068998919981883390543564107759622),(472,12027736550504451858438),(477,14362542169),(482,86871619870750),(483,1035941177416278150),(484,103367400738063698075721807),(485,8671010165468115255410),(488,129205704024239),(489,120405583872089),(491,62128246087712),(493,127008157278374),(494,1049459124130234482),(495,8080547694432453124230),(497,58639802121810438645702790),(498,193519952724000),(499,14093967449),(500,12282028065),(502,7932816110357723619352),(504,8670987648569691291822),(506,2211005499581924213504224828604426),(510,810745251450986635),(511,118210050777247),(518,1053962173599563979),(519,193520221224992),(520,1053955576194228362),(524,55497419007054343473973257905663180870),(528,123615100291544634567647238),(530,927828387811303455),(531,1558296054712582170),(532,124258908258418),(533,102265050841121),(540,175925887426592),(542,7600896314770914394139),(543,13960339651),(544,1950154857059385376),(550,414378998500876320),(551,657604719695413281),(553,15436538015),(557,63228495937586),(562,14027440272),(563,1585329197416046624),(564,450610),(566,517967839459205205),(569,287),(571,2028466291749516060052333485178886),(572,2332724718724998253256490438705158),(573,284756435538732513787516280861),(574,61146779980865764650456421484267634754),(577,118211795902578),(578,120410819158130),(579,837756402579406875),(580,842266599142613106),(581,120410953375858),(583,1017931725836279922),(584,120410684416114),(585,981902380739747986),(586,963886882650996851),(590,113812741693515),(591,8117382630836511277089),(594,13873626945170107203636),(595,1058448728716075162),(597,69823362217041175029825670),(599,124259109585010),(602,170427993604121),(603,15532671977602480005158),(604,819742003263963166),(606,837756402579406896),(607,188022394642502),(608,188022394642514),(610,1558295504352788506),(621,188022327394329),(625,176477522493472),(629,134156257820765),(631,1855545174252716064),(633,990912327095312498),(634,542274563620424977696712343667),(637,6174736416),(638,6641625099887354978337),(639,1053968769125638319),(640,3758546994),(641,481918149437308975),(642,96218676338727),(647,193519885615136),(654,15052993575241854238749),(655,13208904686951492796474),(657,50029926801427),(659,107212988104737),(661,7785349176),(662,432),(664,1099007517198532722),(666,284756435575738609517805649926),(668,6899902034917157068915),(669,68311725110943160459386910),(672,48384350666783),(673,8523220008206595080326),(676,6936818044912748806259),(678,420),(679,416),(680,428),(681,424),(684,194620672491619),(685,194621209362531),(686,117570471193471488694116358),(687,129208120270962),(688,986391134678106271),(689,15436898419),(690,15705333875),(701,1062978720179241074),(704,13577839586018541125680),(705,3837386686476415598630),(706,981902926938194010),(707,6107562013),(717,259998541189180248672323338274),(718,129207314800721),(721,277330306866150144393750085666),(722,827042477460455760500823244872),(723,15638003880),(725,4026990623),(726,16443154546),(729,1053962173465280683),(731,3948067152569081397327),(732,130305953980587),(741,32947139713123221101887532),(742,134155586650226),(745,32989308600346),(746,62128245891104),(750,126454307012641),(755,1666451723256750181),(757,127008761045158),(758,11437508310083813441591),(760,8634058125025498710151),(762,747786514412194790885234630746),(766,134704335839346),(768,1504253408134668358),(769,134154512908402),(770,7158178972145177116786),(771,16443416690),(776,1675403390463148084),(779,8707854111269780349043),(789,8670811988389457387634),(793,8671010148973158686834),(795,10604478497),(798,86871619608606),(799,14351864145614343323654),(800,579425459663930110100767072390),(801,14499438098204019736582),(803,14315123789751604543522),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(807,3449143),(808,4169432579003828797472),(809,3514655),(810,3547451),(811,70730646931628243549544618),(814,3318031),(815,8043753311868605218931),(817,3449113),(818,3514649),(819,3547417),(820,124259244089458),(821,581900130890490747562029564038),(822,3514653),(828,102815075917963),(829,3547423),(830,14499591230488700059682),(831,117661637206151),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,819742553758810166),(836,8338910223695174844530),(839,1058473471284658290),(841,62128313008160),(842,6174670880),(843,968391028410359922),(844,8523377665534265466995),(846,129204428857483),(848,3547439),(849,13893156939),(850,5906235424),(851,1666430276136091730),(853,3187015),(854,2892087),(856,4169360520860035047456),(859,3547447),(861,986407080079966322),(862,102816082665626),(863,247606446115881701997610811420),(868,8523413693231168536710),(870,3547457),(871,8154406739317653454962),(872,411078048925822023393198867443441444667426),(873,1630361895557636173),(874,3318099),(876,14942313105852063088706),(877,15052993570294320398402),(878,80273610948709),(880,711649014735487006),(881,58639839069350577686233202),(886,3481935),(887,3514703),(888,8080646800015688802418),(889,1035908187906162790),(890,129206576603275),(892,12322934004626561294410),(893,1053944579131490442),(894,3514711),(895,986406530189901978),(899,3514715),(900,247616118703174372530829410332),(902,80273610948720),(905,62128313196576),(907,702641815480746012),(909,1053922586415644778),(910,990912325082046578),(913,16443400371),(914,1058472916629209118),(916,990912328102273183),(918,3416427),(919,120410080518298),(920,3481963),(922,986407080079450226),(923,1099002568590942322),(925,15705358563),(931,986403777719517217),(932,3416435),(933,3449203),(934,15503999111),(935,842274297670066290),(937,4026925088),(939,963872580207853600),(942,10201727009),(946,1099002566443196530),(948,1441184320109936669),(949,14905419600110645796898),(950,873798944500736138),(951,517972787932512298),(953,26391433527334),(954,842260551895662625),(955,8633923006042299809964),(957,846779546565165170),(959,8633918497494601515146),(960,842274297670320242),(965,120409074057373),(966,113260301500449),(973,124256962101362),(974,8338874179505261527154),(976,986406527370879090),(977,684627416971264024),(978,986406529921523826),(984,124257364779122),(986,1058472918307479666),(991,1058472919582457970),(994,842260002139848737),(995,127008761045127),(1001,15436538009),(1008,74055451266559894323773554),(1010,10738720795),(1020,8043618185727237677083),(1025,8080642274973436698738),(1026,396360749821452314),(1028,819735405792378934),(1030,837749804301860922),(1033,8523413684427155767351),(1034,129207784399021),(1036,927821796849270862),(1040,981864992377716826),(1042,990912328974811250),(1043,102816283877533),(1045,129206509478033),(1046,842273747042017394),(1047,87971601817739),(1049,124806851977354),(1050,846779546564911218),(1051,62126098341920),(1056,3959816221),(1057,279804675123404140096965189666),(1058,62126433886240),(1059,8375664079363223412871),(1060,69823804979453883109982342),(1061,1058473471284396146),(1062,986403780672577695),(1064,1058448729051603058),(1069,1441214007192518703),(1080,117660227149882),(1087,107214867447922),(1104,842273747041992818),(1105,579422134970316159343226077299),(1114,7261682063566961941832633420562511),(1115,4685796232327918672648607036915826),(1117,824246153385353244),(1118,517946946456313882),(1120,1103481976277581939),(1126,7018293144695921463842028973703194),(1133,71031291804385585078034547),(1134,6899902032168378056819),(1140,8523287577596651708530),(1141,60152252585690010455801581391065767966),(1143,102816485294234),(1144,7158178969947428929650),(1145,1504246261309063238),(1146,1504264403250921542),(1147,711649014735487009),(1148,1441214006924009504),(1149,196819561537571),(1153,13893189833),(1154,702641815480746017),(1158,34458555287103332944461856),(1159,3449209),(1160,100615582728222),(1161,3383583),(1162,842260551895662620),(1163,270246216292581401),(1164,126454038577241),(1165,1053963273782313099),(1166,12282175574),(1167,62129319903288),(1168,10201464921),(1169,8338910223695779127410),(1173,7933036814229268979851),(1174,10671570977),(1175,71032509456158976296632434),(1177,8671010164368401842290),(1179,3481959),(1182,86445796998759650079014943),(1183,8486159875327285461048),(1184,3088737),(1186,71032915171921012888821894),(1188,6980042808),(1189,1693417239149863000),(1190,468422743516700710),(1191,15089945614031377539106),(1192,1441214007192444960),(1194,1612350795918622790),(1195,120410617389210),(1196,86871082934302),(1199,6973711533054328791094),(1201,936836693155217457),(1202,1053962173465305226),(1206,1058466873409495179),(1208,118211393175687),(1209,581890458266250536891381235826),(1210,508955691529404448),(1211,120409073991837),(1213,121509928059024),(1214,62129319837744),(1215,129205167055014),(1218,119857237327965),(1219,5906292806),(1220,13893156945),(1221,13577735992232330985520),(1222,71032915262005098922950770),(1223,11812519982),(1224,127007485976711),(1225,109412029908202684592807978),(1226,7261682063565781206096727329161263),(1227,113262785183791),(1228,50031738748959),(1229,85769423659067),(1230,986395533261389980),(1231,13960339527),(1233,10738720915),(1234,86871888494625),(1235,1288077324331507738),(1236,8523413684433464967302),(1237,84122505445430),(1238,170427993702438),(1240,995415378779332754),(1242,102816283861146),(1243,851283145856974962),(1244,126454441230369),(1245,963850593868234838),(1246,3514721),(1248,7158183480145334190214),(1249,707150362641645626),(1251,6862904954082770862138),(1252,8707921672962785812686),(1253,120410416455834),(1254,3481903),(1255,581900130816564151434351984796),(1257,14765744323),(1258,3383607),(1259,70730241089747271422132338),(1260,117659959230603),(1261,7932816104309470052406),(1262,3449175),(1263,124825907931286051821649975),(1264,2547999),(1265,963870386419884166),(1266,1058472368484507787),(1267,12064621012759039246370),(1270,117659958714422),(1272,14315123807345938333762),(1273,100065759068192),(1275,103366643826827),(1276,1044962121573064870),(1277,10470228001),(1278,129207784300717),(1279,842260551895662682),(1280,8486430098997750652960),(1281,127005875372078),(1282,3023159),(1283,70730646877534465519370282),(1284,127005875372207),(1286,2147737626),(1288,127008023118031),(1289,69521277926230652866912298),(1290,70730646787462470421659686),(1291,1288147143319871514),(1292,11806956639300933353504),(1293,127005875364010),(1294,927843783725760544),(1295,100615985168408),(1296,819738702783578171),(1297,15503745190),(1298,4243233054552609906714),(1299,11437499272096421175334),(1300,124807254859944),(1302,1657386792527724591),(1303,1855545174051389472),(1304,114363102445643),(1305,10469900321),(1307,3481969),(1309,14295900304),(1310,127007553347719),(1311,11745411121),(1312,6494024117452704669832),(1314,8486484158686758821927),(1317,1585317101915709472),(1318,100615582728278),(1319,102816753819802),(1320,102816082665617),(1322,12282355879),(1324,206715971100697),(1325,100066161795102),(1327,13960339591),(1328,4026990624),(1331,13825605713),(1332,990912328639144095),(1333,100617126535303),(1335,1035927981598785670),(1336,819741997626818590),(1338,85772108242972),(1340,129207784136843),(1341,129207314800838),(1342,119856968712281),(1343,1058459724167897247),(1344,32438411829274),(1345,106664641511558),(1349,129205167063215),(1350,10604380193),(1351,8670987639222433071242),(1355,981886983817895994),(1358,990912328639144083),(1360,8634058125027915120778),(1361,12685009069),(1362,11745444009),(1364,4026990640),(1365,102815075917981),(1368,8634062630277010899082),(1370,986391685037899935),(1371,8634112154473641828406),(1372,14698438810),(1373,127006881923171),(1374,113260301525022),(1375,1058466323049865370),(1376,9664077871),(1378,102264782405689),(1380,3449191),(1381,127008023109834),(1382,58830449360938),(1384,12148154512),(1385,1040455770481967273),(1386,100615985528865),(1387,129204361674891),(1389,1695939),(1390,11031603344631304355874),(1394,96768768680071),(1395,981886980864598043),(1397,8043708259925788049435),(1403,129207314800787),(1406,87421711761553),(1408,14942159963120948469778),(1411,127008761258150),(1412,986391685037965471),(1414,12214255646),(1416,6174728272),(1418,127007486197895),(1419,120960977551507),(1420,129207784661197),(1421,3691380768),(1423,120407261962397),(1424,8117414156033902870561),(1425,1053962173465280650),(1426,87421711761561),(1427,1657386792527921231),(1429,71032730812578761746538634),(1431,193519348686880),(1432,113260167397464),(1433,3691397158),(1435,102266795671609),(1436,103366643761299),(1440,123616354679158742280585245),(1442,127005338452103),(1443,1441251946517626912),(1444,1040455772629557383),(1445,1540294300586934359),(1449,12214730809),(1450,1585350637892862031),(1453,1657386792527716399),(1455,1053944579131490459),(1461,3506207),(1462,73752592536779443454320793),(1463,1040455772629491847),(1464,33853944681719847509622818),(1465,121508585685146),(1466,1657386792527921199),(1469,4243215057748501389391),(1471,353),(1478,14497276099),(1479,517946396431958042),(1481,7158165463545855164550),(1482,8671005645374336917638),(1483,1058466873409249419),(1488,247614002861602096447494873094),(1489,8707921672962785788108),(1494,14362214489),(1497,1040455772025577647),(1498,8560329705972183711912),(1501,247605539200129040543652315146),(1502,517964540790104090),(1503,111229698818183583326920775),(1504,837756402579759239),(1506,100066027577372),(1507,1053944579668435079),(1511,129207314809039),(1515,7453326872378002735243),(1516,118208171425816),(1517,986372986695770144),(1518,63225878478903),(1519,126458200129735),(1521,1062970472500002995),(1523,1035941171509780551),(1524,1441248099434954784),(1525,1040455773166624934),(1528,129205167054983),(1530,127005405601927),(1531,11812593799),(1532,129758144512139),(1533,1657386792527913008),(1534,1657386792527913007),(1535,7490215850328657715346),(1537,837732760126152755),(1540,13355929156955920621615),(1541,1035930730847658123),(1543,7158160946752088260742),(1547,70730646931632093517660294),(1548,127008760987814),(1549,8117288054694178029595),(1551,129207314800841),(1553,102260017848378),(1555,13355924648408021327914),(1557,819742004003143814),(1558,12617998483),(1559,1053962173464789127),(1560,118209781153816),(1564,65893947393870761792094364),(1565,1693417239149862968),(1568,120410080764061),(1571,83572548304929),(1572,8523413682232025497734),(1573,968380583989420170),(1574,56826413324833400894414988),(1575,127008761110703),(1577,100617059377297),(1578,120410617364555),(1579,1040432681274720431),(1580,114363102224523),(1581,1396179110363332663),(1583,102816485359770),(1589,8634112156672665083962),(1591,5839126560),(1593,8633913996085943459883),(1595,14497112150),(1596,8043483057952845250653),(1597,91277847448039477437923375),(1598,12765664863547799822362),(1599,12618090917005437362255),(1608,842260551895662704),(1609,413),(1610,10402136095),(1612,21475328025),(1614,411078048925814595148352666896638757109794),(1616,104576326557677776622018591),(1617,3758489632),(1618,2028436574840827119644608366379039),(1622,113257214238751),(1623,12215058489),(1625,113259898847289),(1628,6863017558368784269427),(1630,100065222270992),(1631,62129386946608),(1632,11806974655902626807840),(1634,981870488190181403),(1635,127558851780647),(1636,1288079523287638041),(1638,7505070978810781734718419558088734),(1639,927843788423381039),(1640,22951944262),(1641,25233760344),(1642,128652524994593),(1644,846779545893945483),(1645,8117346603139205382289),(1647,8080601748622762098766),(1648,1035914781082902561),(1650,119857371365409),(1651,8080601732130087682126),(1652,7674566196924947456136),(1653,106392334999492058396704800),(1656,128653464518689),(1657,206715166056503),(1658,10604118049),(1659,113261912113209),(1661,113260167282721),(1662,3758546982),(1663,539769061058762446553242501160),(1664,33853022344527157685223464),(1665,12765628834200219279389),(1667,108203104088588605979025455),(1668,13872987473606244515896),(1669,113260301778991),(1671,1053944574902657067),(1672,157234122448925),(1673,10201464865),(1674,10604445729),(1677,8523413693231168676015),(1678,113259898937422),(1679,102264782659642),(1680,8486322008206566809616),(1682,85772108431393),(1683,102815747006621),(1684,128653061865505),(1685,1585329197147611168),(1689,62126165450784),(1690,15052993573043837698114),(1692,124808999657610),(1693,8671010170966411698359),(1694,1058470170803527819),(1695,8523413684427155759129),(1696,118208171474977),(1698,56630755123279),(1699,5839142982),(1701,123314123359377918959812633),(1702,1040455771018895529),(1703,70728027219216661935603818),(1704,7158178974346951868550),(1705,117657945636953),(1706,833266547921461360),(1707,87421711687819),(1708,1040455771018879144),(1710,118208171573281),(1711,119860592590929),(1714,48383813804064),(1717,1360149213027319846),(1718,102264782405665),(1719,11409432625),(1720,1040455773166362759),(1721,7600900817820719300686),(1724,968387180253380640),(1725,932341339932147846),(1726,117660026396761),(1728,11140997169),(1729,119857237147681),(1730,7158178969948368552070),(1731,1035927977369919527),(1733,8670992149968684703915),(1734,1396212645266645038),(1737,792720405232156705),(1738,1062978719843836079),(1741,1540347076943732806),(1744,62127776071712),(1745,62127776063520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8a1dbc1770ed1 0x24cc0dc417f82fe 0x357a0dcc0070786 0xc8e27d86a50a32) (w 0x1b144a88b5314c1 0x33dc69943f79926 0x20dc01843f99162 0xfe4699807314b6)) (q (w 0x361c5a982f687f7 0x153432783fb10ce 0x193c13382f68827 0x2d4c433854d1636) (w 0x1b41338352882f 0x109a133c52d1946 0x841d74353893a 0x351c269803f020a))) (q (q (w 0xc23a8179141a 0x10ce2d68530875f 0x10ee14d86090b99 0x15141ac83cf0411) (w 0xad465c44478006 0xbd44f0815e856b 0x11c61c886f488ab 0xd241b18cc5122d)) (q (w 0x12065508aca88ff 0x2ac07a816d02bd 0x1644685800114a2 0x18c66487990fbe) (w 0x22c43ff87bd0786 0x354015848108e6 0xf0c00388cb0192 0x4c4386402b8372)))) (q (q (q (w 0xdbc53040ab825e 0x12f413285d282db 0x1ffa239c36f10fa 0x2832240c9a5141a) (w 0x49c3ff80f5134a 0xbf43bf4127823a 0x144c4908146892f 0x1ffa0a3c7bd0622)) (q (w 0x180c304814702de 0x33c05f80a10f7a 0x51e24881270a16 0x219c226895706dd) (w 0x1244093850b0a26 0x28cc4338147117e 0x51e248812712ae 0x142c2898bad09f5))) (q (q (w 0x12440a3812701a2 0xdbc0668cf486df 0x18143674147828e 0x5c004800f028e) (w 0x51e24881270a16 0x9ba1b7cd65130d 0x5c541426f8b76 0x2d52226c009001e)) (q (w 0xafc24b44919aa6 0x121c24042bf801e 0xafc09380cd12ae 0x28c240c127157e) (w 0x49c0518956892f 0x1f7c07e82f88933 0x125c43382a90932 0x20c4000854d0c9e))))) (q (q (q (q (w 0x2afc472814711ae 0xc43e81270146 0x1bec0de8b3281fb 0x49c0518abf001e) (w 0x51c43e82a901fa 0x3f4240886681fb 0x268c67a40fd8146 0xd245a98a6102ca)) (q (w 0x28c55f82bf0682 0x3f622680fd024e 0x124445842bf9a16 0x33c649870f0a26) (w 0x3f415f8a690176 0x42538ab0857f 0x49c07e800f057e 0x2392051c44d0146))) (q (q (w 0x5bc1b741278aae 0x1ffc45887bd1aa6 0x180434a416f917e 0x34d40e7844b074a) (w 0xdbc324864b0d1a 0x1cc506810700de 0x5d400185510dde 0x140432782f903e6)) (q (w 0x235c418808d0a9a 0x21f415480fd1162 0x1ffc45f81470146 0x41e07e816f1356) (w 0x5be083800f0605 0x21f40b780bf1441 0x41e08381470146 0x334083416f8176)))) (q (q (q (w 0x5bc18587bc820f 0x21f462d810710ce 0x51c051854d0c9e 0x103a051c10710ce) (w 0x5fa0a3c9851a4a 0xc2c1db416f8616 0xafe51f800082ff 0x1e64623816f06ee)) (q (w 0xbdc3ef81bd15fa 0x5be3de830b02fe 0x5ba0a3cd53028d 0x324c362809f0176) (w 0x334433852d0d6e 0x13ec413898482df 0x354c0bc86051a26 0x5c00480cf117e))) (q (q (w 0x2ec05188cb001e 0x87a0b7c16f10fa 0xc325417f8006 0xc0e001847c843f) (w 0x1b621dbc0030e11 0xc4f8444d8006 0x120600186da88fb 0x18fa248c0030d05)) (q (w 0xc32144978006 0x108600184208933 0xb62111c0030445 0xc2cd42d98006) (w 0x129e0018b00893b 0x172a259c0030ab9 0xc28e44bd8006 0x11ee001847a8987)))))) (q (q (q (q (q (w 0xa9a263c0031219 0xc00e42a78006 0x13260018ca4803b 0x210a26bc0031a69) (w 0xc07144df8006 0x13b60018d4a81c7 0xd620ffc00303fd 0x4a41f140038006)) (q (w 0x46c38cfc86b3 0xfc0af43e390ce 0x1b3433d8667003a 0x1ef4207830d0e32) (w 0x364064851310ce 0x122c41888d70a16 0x141e0ba8735099e 0x1c3c073813f081d))) (q (q (w 0x59c33a89130cc6 0x39e0ba830b122e 0x1f7c07380c90f79 0x133c28380f50246) (w 0x39e06c88670e6a 0x39e07380d50ffd 0x2ad43de834903e9 0x122c2858513018a)) (q (w 0x2ac051870d0f42 0xff4401413f81ce 0x1e64039800111de 0x22c409f87ff00c6) (w 0x1c3428887a1080e 0x28c24580e70156 0x39e0bd87de8157 0x5d409fc0c50ffd)))) (q (q (q (w 0x2fc459141679a26 0xac3de830b07c6 0x2ac00380c9005a 0xae21b81d110ce) (w 0x27c24789730e75 0x74444f8c0b0e1a 0xf8a0bdc02b086e 0x10dc0e8817b16a6)) (q (w 0x7440b3841682f7 0x30b20fac001086e 0x219c3de80db08fe 0x7d41ff80250ffe) (w 0x744015817b038a 0x1102015c0ab086e 0x193c17b81bd02ce 0x219c5a9854d0a5a))) (q (q (w 0x1cc09f87bc81b7 0x232c41888d70702 0x36c00088670156 0xcb2055c02b1162) (w 0xac05582fd01ae 0x2ae3ba87c48057 0x18ca02fc05f1361 0x13d441a40db8472)) (q (w 0x59e0038358827f 0x351a0bdc3ff0745 0x1428441f588d6 0x240c088432d880e) (w 0xcb62038013065a 0x14b20f5c1af03d5 0xaac17c43598d42 0x11fe2428212880f))))) (q (q (q (q (w 0x69419682fb0cd5 0x110217dcb17065a 0x122c285448583c2 0x123e24782e689eb) (w 0xba2283c6fb0001 0x107404a42e98e9e 0x17b43124095879a 0x29ac000451d861a)) (q (w 0x11ce24384728a5f 0xb7a110c3f30441 0xc5430780ad0542 0x1264248867d0696) (w 0x1c32056c1cd0d16 0xc443d741cd8182 0xe3c1c1812a8543 0xfce2af879c85bf))) (q (q (w 0xcba299c1750fd5 0x193c32a8c5b06d6 0xcbe154854d0a5a 0x1dca121ca8f0485) (w 0x85438685378502 0x164c0de80010a7b 0x6840d283831766 0xe0c0d2812a8a7f)) (q (w 0x7f2095c1a1071e 0x14dc00041ff83fe 0x20243868001038e 0xe0e09586f3042a) (w 0xe3e1d284751a8d 0x21344ed88211376 0xbc456d8819132e 0xe1c0d282430706)))) (q (q (q (w 0x1bcc00081a1070a 0x1be444f43838256 0x20240e3853c8a6f 0x6841c2824304ae) (w 0x4ac3798383034a 0x2b6c44142438002 0x266440643838342 0x264c44d82350a7b)) (q (w 0x68410a85530e62 0x4ac37983830486 0xa6c21445459042 0x3b40a94547866a) (w 0x10a45c6833b066e 0x35122aec3870166 0x6342ae89bb09ae 0x1c5c10f84ed0f5a))) (q (q (w 0xf4438d8d030a46 0x10dc0d286dd032a 0x15444de8a4b0e0e 0x4ac37981a10486) (w 0x208429e88210706 0x1bc03487890a8a 0x135e0d0838300c6 0x7ae12081eb0df5)) (q (w 0xe1c0d282f10f39 0x17442b42418342 0x9060d0812b0482 0x15441f786ef0a6d) (w 0xf441ff871b1376 0x4ac37983830482 0x68426b87ef1042 0x31fc4dd42418486))))))) (q (q (q (q (q (q (w 0x14de2a886fd01ae 0x31410f84ed0f45 0x31fc17c89bb0396 0x2e3c154803f021a) (w 0x8d440685371012 0x1cc432789931136 0x15442a9854d0dfa 0x85426b87ef0482)) (q (w 0x1bcc1c186dd032a 0x68412188210256 0x271c5c7887e821b 0x202449680f5022e) (w 0x72e08681a1042a 0x151c27c854b11e5 0x1bbc23a8257101a 0xe946a285511a8e))) (q (q (w 0x8540e580d71376 0x1bcc1c18387034a 0x4340d088210256 0x682095c10d120a) (w 0x436086812b0a4e 0x274c2898467113d 0x4342938551137a 0x2672095c1a10706)) (q (w 0x1c5a0e5c9d30a52 0x2ae407a81191502 0x4ac426880d042a 0x6840868385070e) (w 0x1ef45f384da821b 0x87e60188668257 0x52c06c80170219 0x906065863c8297)))) (q (q (q (w 0x38a121ca8b0001 0x1a542d587530cda 0x280a071cb6b09f6 0x226bc2790ed6) (w 0x125c00144ed8456 0x13dc4798021079e 0xa32082c069020a 0x26b41a5834d03e2)) (q (w 0x2a320f8c4391636 0x2dc070428d851e 0xbac1708602879f 0xbae4c8800085c3) (w 0xbda253c4a7034d 0x4440fb44f7838e 0x122c35d83b9017e 0x9601281c483ef))) (q (q (w 0x13e606a80c91a29 0x9d413b82070641 0x123408e87468643 0x484397411d8c6e) (w 0x18dc27c811d11ee 0xaa429d8b32891b 0x4065814300e6 0x38401c808307fa)) (q (w 0x2d405b878d0aca 0x484205840109ea 0x14a40298151065a 0x13e40b2811d11ee) (w 0x14cc54686371a2a 0x2f6208ec48d070a 0x47400c811d0306 0x4761c884428033))))) (q (q (q (q (w 0x1612090c4cf0389 0x355c00c80c50052 0x2f72014cd411aba 0x420a8c8bd06d6) (w 0x34521b3c36706ca 0x157a1b5c0290196 0x33c429989c917ba 0x11241ce81430412)) (q (w 0x13e41e38ce50f1a 0x82600c802907b2 0x8221e3c42f08c5 0xdac0a183c7061a) (w 0x13e402e420987b2 0x2aa413c8d9286d7 0x50c09b830d0692 0x3bc06580bf01da))) (q (q (w 0x6cc31b801902ca 0xa468a80e50862 0x3be24184cc81db 0x13342568c1b02a1) (w 0x3be05b80ef02ca 0x33840398abb11d5 0x12c24f41b38f1a 0x413a827707fa)) (q (w 0xc3417b81bd0366 0x18dc02981430892 0x1cc429686b7151a 0x23dc68a80cb0aa6) (w 0x133402f865f09f2 0x824014837901da 0x23dc02980ef0032 0x14cc546863709f2)))) (q (q (q (w 0xde407680cb0286 0x2fc0148d150412 0x2db202fc0291a2a 0x30ec30481ed000a) (w 0x17452d8c930eb2 0x5d431b8d1506f2 0x13e4076c9b919ea 0x11841c880e5038a)) (q (w 0x3454546837908be 0x7aa02fc05f0052 0x29bc076844300f6 0x296c27b80011256) (w 0x1adc0ba805d0286 0x26e402f84f90a5a 0x33a412a407b8052 0x59431b807b0072))) (q (q (w 0xa402f8a8d09f2 0x31ea03dc05f087e 0x50c4158cf112c6 0x429686a106d6) (w 0x16c4dc853302ca 0xde427484e701c2 0x1ec31b805f151a 0xd9400a40ed8052)) (q (w 0x3a401b828d0132 0x23dc07680850112 0x6427c816500a2 0x13a427380e100b6) (w 0x18dc02f8a8d06f2 0xa468a802900f6 0x16e0148d1480a3 0x182c03dc64d0901)))))) (q (q (q (q (q (w 0xaa40e185f30c1a 0x25541d080cb0286 0x23ec2ab85c70b92 0x15b42a68ac90b2e) (w 0x16fc2018c4a8113 0x2661bc85bd1746 0x155c1f780890b5d 0x2642e28b268113)) (q (w 0x158c2cb808919e2 0x1cb4649873d19ca 0x1e344dc854f0e92 0xa4028805b0a66) (w 0x2260148cf50032 0xd9a04cc0eb0109 0x564074c085006e 0x2a3447b80530336))) (q (q (w 0x18dc02f84f902ca 0x2fc00c80b30052 0x146028805b0112 0x714059869903d9) (w 0x14425d8c770032 0x2028c0290c6e 0x3a409b405b89fa 0x14c00c805f02ca)) (q (w 0x18dc27c80bf11ee 0x660288029151a 0x14c02f81650131 0x2a3427c80bf11ee) (w 0x6601486370032 0x2a3431b816501e1 0xde427481ec80a3 0x14c02f80510c6e)))) (q (q (q (w 0x18dc27c80bf11ee 0x3a40148019151a 0x18dc54688f700a6 0xa427c8165017e) (w 0x660148d1500be 0x23dc01c87a519d1 0x48c27a80bf036e 0x18dc68a84f902ca)) (q (w 0xa600c8379151a 0x11c402980b302a9 0xd8c00c8165023e 0xa74546802906f2) (w 0x345434b80190c6e 0x2f5c00c40398c6e 0x2a3431b829d00a6 0x2d41ad814e80a3))) (q (q (w 0x2261b18b2080bf 0xbfc05b83910166 0xdc5208085040e 0xa41bc822d0022) (w 0x47c546805300be 0x6468a8637053a 0x2dc17f409982ca 0x20c20682070722)) (q (w 0x382041c037010a 0x2cc05b803d0766 0xd7c0aa814f00ae 0x26402880830022) (w 0x47c029803900be 0x640b28029053a 0xde454686371a2a 0x23dc08f8cd88053))))) (q (q (q (q (w 0x59402c835f189a 0x18dc68a801909f2 0xd0c00c4039951a 0x18dc1b18018807b) (w 0x6431b811f007a 0x26e46208698807b 0x32c0a18773038e 0x18dc68a801907c2)) (q (w 0x10b404440298052 0xbfc05b802901c2 0x40428279040e 0x854119804f1482) (w 0x17c0088037007a 0x345400c8165023e 0xe41bc8a8d0c6e 0x4668a84f904aa))) (q (q (w 0x2a34008805304a9 0x4627c8d150c6e 0x31400cc1830225 0xc2c67e40118022) (w 0x43798bd9038e 0x6944048d7b1092 0xe04410402981aa 0x65436e8b1f17b2)) (q (w 0x20240148819019e 0x3546ab80cf01ae 0xbda014c0010312 0xc2c09c86b70a0a) (w 0xa406283ed0a5a 0x33c6ab8809021a 0x353a014c0d701aa 0x5f43ee80c10176)))) (q (q (q (w 0xe66788d2919aa 0x2f6a01ec4510d29 0x85c25e405181ea 0x289c2be855880af) (w 0x130c28b86bf012e 0x193436a844d0e3e 0x841184059834e 0x8a4000405f803e)) (q (w 0x21609882948107 0x2044c30514c1 0x113426b40978d7a 0x2d61a686d08133) (w 0x205bc7c70001 0xb0c00040e997d2 0x277428e84c081d7 0x2076c90f0c9e))) (q (q (w 0x10741a840ef86e2 0x1bf41e68021007e 0x15444c38a0d09f6 0x5e440f88c30d4a) (w 0x22a440b809481e3 0x841b784fb0d4a 0x1bf42608a0d007e 0x154437e84bf0aa2)) (q (w 0xfe66080008043 0x73c34580690931 0xaa462d82f9061e 0x356204ac52d0d6e) (w 0x175446541378596 0x41e083870c8273 0xf5c26a8d4511c1 0x296c34987fe82b3)))))))) (q (q (q (q (q (q (q (w 0x22b438988e082fb 0x66e26a8086832b 0x231a0d9c1791195 0x116435241cf82f2) (w 0x8264f68270840f 0xdd210bc8711439 0x217c263422984f2 0x11442db422d90c6)) (q (w 0x18e03181f084ab 0x328a0f8c523092d 0x21c40bc428d8632 0x26644374295810e) (w 0x4860908086853b 0x286a161c0cb1a39 0x2832165c3bd0b66 0x154434a86ef020a))) (q (q (w 0x21f417fc4510e26 0x21cc43a880b10de 0xd466c58a1a861f 0xc5405a435f989e) (w 0x31bc48e8a7c816b 0x232c22883658e26 0xc3e1878999114e 0x2984280829f06fd)) (q (w 0x2cdc43e84dd1636 0x21d44058a1d10a6 0x11a21b3c30f1332 0x21cc42e836b8552) (w 0x13ba187c30f06ce 0x721b3c28b08ba 0x943d48ac51a3e 0x10dc2bc83af010e)))) (q (q (q (w 0x194c332880b10ea 0x42429686cd0aa2 0x714438401d941a 0x2b4465c4109899e) (w 0x418281e11412 0x21f43c2806102e2 0xdc62dd8a1a82e3 0x76187801d10e5)) (q (w 0x21a1d0cd3b0409 0xf1e26784d5038a 0x266400e43cd8d26 0x328c30e80f087b3) (w 0xd446c085f3010e 0x28342aa85650656 0x3fa195c1e1026e 0x33fc46480ff8936))) (q (q (w 0x116410e84450886 0xc643688a2f0892 0x469982811b46 0x28641a6834b0656) (w 0x153c36686a10e92 0xc3c2bc852d1926 0x230c40f801d05e2 0x1a4a00ec3d91196)) (q (w 0xd46084832b966e 0x175418681210d25 0xc3c1ec88cb10ba 0x25200ec175003a) (w 0x266443e409580de 0xbfa187c8cb0243 0xbfe4cc88751016 0x28321ecc26b0001))))) (q (q (q (q (w 0xbfe0ad82ff15d6 0xd966af8365114d 0xd921f0c07307b1 0xb441bf42ff85fe) (w 0x2c6c530850109ba 0x214c40588750e26 0xc3c17f8999166e 0x604439429d853a)) (q (w 0xa741b2c85d061a 0x368a14ec30f05fe 0x7c400142ff9312 0x13ec036806708b2) (w 0x42413580011b46 0xe4cc88751016 0x175c2ad82490b61 0xb6450c86850c9a))) (q (q (w 0x1d64396847d0902 0x115c22c85150d9a 0x324c2a783150632 0x1a4c35284fb0a5a) (w 0x21d4405810910f6 0x48400189990af2 0x1782001c29d003a 0x33fa084c56b0ada)) (q (w 0x1164222844301fe 0xc641a6844908ae 0x34cc4228da3062a 0x3fe465826b0002) (w 0xc141fe82b718ad 0x48624282750df6 0xa040f8c21d0da1 0xd2c09080011a66)))) (q (q (q (w 0x28642fa878f069a 0x324c36686a106ce 0x15e407f88c90a5a 0x207c14e82f1003a) (w 0xc46588731186 0x761a8887c8007 0x1e7207fc003053a 0x266407f4121800a)) (q (w 0xa764f6869281ff 0x60215bc5d5010d 0x3fc1b242d9861a 0xb8c0b040038006) (w 0xff4025805301ba 0x78413a86fb1436 0xe0ba800281bb 0x212c58383cf01e5))) (q (q (w 0x15ea079c3cb0abe 0x35ac1cb82150ba2 0x3fe3da81bd03b6 0xd7c00040f381e6) (w 0x11443898da310e2 0xbd20b0c87d10de 0x2c9c30c805905a2 0x1d241428289097a)) (q (w 0x138426e873d0d6e 0x1a546378b1b14c2 0xcac649852d0a9e 0x214c228880b10ea) (w 0x21bc2d48161166e 0xdc409b405990fa 0x14a428680730002 0xc0ad80f5090e)))))) (q (q (q (q (q (w 0x2e4c06387bc82c3 0xc1418d8529172e 0x1b141ba83771336 0x1640b0815f1226) (w 0xc051815b0396 0x9e40398a0282c3 0x9bc286416182c2 0x3d413c813703c2)) (q (w 0x28344ba80010a26 0x11443898da30d2a 0x116a0b0c00302c2 0x6c210871f0ab2) (w 0x14a45cb846b0e1a 0x56c07a848712ae 0x115405188310b52 0xc10f886716a6))) (q (q (w 0x201c33e40a38af2 0xec411286df074e 0xedc300806900de 0x186453082db0696) (w 0x12f4593856b0c3e 0x1cf437782850512 0x13744ba85130d8a 0x324c2a88c6f09c2)) (q (w 0x11443898da30d2a 0x13c42bc81610146 0x28e02c80030b52 0x2e4c0b0c0c70f5d) (w 0x896182831b056a 0x9be26a82c3010d 0x9bc3498ad70449 0x2832112c8b103c2)))) (q (q (q (w 0x1b41a686470966 0x34cc42283150632 0x9d64ea8c5a84df 0x11ac28583e719cd) (w 0xbd435787490bee 0x191c29486850ab2 0xa14144834b0566 0x9d436283770872)) (q (w 0x216467b82a90d26 0x205c1378001044a 0x72c05188b11152 0xc2d4857902b6) (w 0x4dc000405980b2 0x9d626a836e8147 0xa9a15ac05907c1 0xa14144806900de))) (q (q (w 0x9d404342a78992 0x157c00182b505ce 0x634079427580b2 0xacc3508b190f5e) (w 0x328c3a9852d0636 0xa042af8da314ce 0x220c458826b0002 0x16413a886f0006)) (q (w 0x216417382b681e7 0x157c13a88b101e6 0xe7a02cc00300b2 0xe2410540f381ea) (w 0x307c088420b840a 0x21c5bf832484d7 0x82e20285130416 0x10141058b1505f5))))) (q (q (q (q (w 0xe0a105c00300b2 0x1efc1f88b6f0732 0x1014196820b0abe 0x1660018059086e) (w 0x18da04ac1030129 0x5d402c41038a52 0x6de0db82fa80b3 0xf6437803d10f9)) (q (w 0x56c5068467090d 0x10f415980e28417 0x82c45488170fa2 0xf40ad8c930e1e) (w 0x2543e4420b8a26 0x283449e83310fa2 0x194c266846b1a22 0x2562a6874b0aa2))) (q (q (w 0x40c00185290415 0x1bea105c00302b6 0x368a13aca1b009e 0x21bc43e82b388a2) (w 0x205c13788b0856b 0x415a80731152 0x9be02c8565026e 0xb0e2618355129d)) (q (w 0x55428680530821 0xedc0c689c3082a 0xd246b882c30f96 0x21c425180010f0a) (w 0x33ac1b38b1b0872 0x287401e82b5165e 0x202c437887d10a6 0x1b142b284f110ea)))) (q (q (q (w 0xbd2029cc930e1e 0x193c4338b53043e 0x12c6b741558a9a 0x23d41f581330a1a) (w 0x15e40ad8095073a 0x1c4c26785510dde 0x108c5df86008097 0x15ac2b68b26812b)) (q (w 0x12c09e83b68267 0x1c3c23384a309e2 0x324c39e81330e26 0x13542778087012a) (w 0x2cbc233871308a2 0x1cf438785650006 0x5542a886ef1926 0x316c42c404b80b2))) (q (q (w 0x1534327804b19ee 0x164001826f00a6 0x129a025c1750416 0x67a029c75306ae) (w 0x2d241968beb01a2 0xe6c24d83b6812b 0x28bc22c808d00a6 0x5c43ab8325101a)) (q (w 0x13c443688751016 0xb54649870f010e 0x34cc14088450632 0xc1968b49020e) (w 0x4dc000804b040a 0xac2029c0590aca 0x11141db839d08de 0x28bc224845919a6))))))) (q (q (q (q (q (q (w 0x1c3c637832509aa 0x154437e8c930eb2 0x2114029834f011b 0x4dc08380010502) (w 0xc19684f11692 0x15940258205010e 0x2104046405380b2 0x13c41cd849b09be)) (q (w 0x324c3ac84d519a6 0x1e0c6378449087e 0x219c14e8367062a 0x153426a80ed100e) (w 0x21c029801d1926 0x1642b28003040a 0x252025c1750096 0x297a029c32d1a72))) (q (q (w 0x1e8437d40958892 0x333c00081e11436 0x9d4288413782b6 0x407a846b03c2) (w 0x11440398805067a 0x21f409b808710e2 0xc025805910de 0x14841ed82d2826f)) (q (w 0x69448d85250222 0x34624580d101b2 0x14626a80511419 0x313c0688111810e) (w 0x3460ad81cb03c2 0x246c0d181a50289 0x55624585290e3a 0xa0442280b51a65)))) (q (q (q (w 0x22bc45886a1043a 0x1cc29688a9102e 0xc2bc80d10002 0x4dc02582f100b2) (w 0x168c4a440d182ea 0x347c0aa81f6826f 0x21fc19584cf07a6 0x21bc43e84510eae)) (q (w 0x12c02c800302b6 0xb641d4417181a2 0x63416c8208831b 0x344025800302e2) (w 0x35ac41840d182ea 0x14c0884171832e 0x3440ad81cb0006 0x2f447b40538006))) (q (q (w 0x56c0298d1507d2 0x14e00180d1065a 0x27c40280950349 0x2560e284cf01ea) (w 0x6f420786ad05ed 0xf7427a89f90a26 0xea4267830d012a 0x44419682e7038a)) (q (w 0xc025805301a2 0x17ac000400382ea 0x14e5098a068097 0x193422684c30421) (w 0xdfa04ac355034e 0x10e468484dd0c1a 0x214c59b832b1636 0x1d6414a810101a3))))) (q (q (q (q (w 0x21f44398c930d8a 0x63600188751016 0x31bc26a81791abd 0x11441814197810e) (w 0x219c2338b2f09ba 0x218c42c885f04e2 0x1cf438781970202 0x65e16c80031926)) (q (w 0x137c6508841076d 0xc5430583eb11f6 0x252c22184590b2e 0x10740d981cf0d26) (w 0x31bc26a83250892 0x17406c80870bce 0x1c1c64987590e1e 0x15343a58ac90aa2))) (q (q (w 0x6cc16c816a8367 0x6342d481970006 0x13742708302831b 0xf438981978e7a) (w 0x21bc22888751926 0xc43c85a910fa 0x73e2ce85de8367 0x16f42e28c930e7a)) (q (w 0x21e42cb81b3080a 0xc0c6856310fa 0x5660ac80868367 0x104c433821f00c5) (w 0x20c446b81590202 0x193c64986c51162 0x82031c0030a9a 0x86080808709aa)))) (q (q (q (w 0x233c41482a710c5 0x13741814159915a 0x11443898467165e 0x137c18141f78266) (w 0xd2c26e84e106da 0x33dc58d84390d26 0x23ec0fb88a910b2 0x18c01081590b2e)) (q (w 0x1cf438786c50b52 0x6cc2a68ac91926 0x2eb46cd40218006 0x25c4109839d010e) (w 0x3f43868c1f14f6 0x31ba031c405065a 0x4045e780870892 0x218c0798b8e81fb))) (q (q (w 0x3cc2cb81ce81e7 0x171410a806301fa 0x8420285bd0b86 0x324c2a8873d0dfa) (w 0x56c0e585630366 0x3c2010c003031a 0x17406c80870336 0x34443940638006)) (q (w 0x1b1443a880b10fa 0x5ac068cc930eb2 0xbd2078c00300c6 0x3c4079c2a9061a) (w 0x1534327806301a2 0x351404340638006 0x22c44708101175a 0x4f430583b681e3)))))) (q (q (q (q (q (w 0x11640ca8cd31296 0x31bc26a8bc1083a 0x40404388a3064a 0x174003800901e2) (w 0x324c3ac870f02b6 0x18c27880030042 0xa1404a83b681e3 0x2c6c21c81c309ba)) (q (w 0x214c50e8b2f0da6 0x21e4635886f007a 0x21d4405887b10fa 0x2b24649870f0d8a) (w 0x604433403d8a9a 0x8c056409596a6 0x88436982850512 0x11442338cbf12aa))) (q (q (w 0x217c55b813b165e 0x324c387886510b2 0x2b242cb88fb0e5a 0x2540ac80f30a9a) (w 0x193c0788413007a 0x842a7872d0a9a 0xf603184f10006 0x19c13483f51599)) (q (w 0x4ec42283150632 0x21e4635827317fa 0x1cf4405887b10fa 0xc2a68ac91926) (w 0x9f41468b70815b 0x11ac07a82a30666 0xfac20d85090a1a 0x155c2948acd0b62)))) (q (q (q (w 0x238447284731a1e 0x1cb429686551062 0x20a40f840f18a9e 0xcd207ec8df119e) (w 0x12cc24b824b055a 0x15b432686470e72 0x3f42cb8bfd11f6 0xd34517831900ce)) (q (w 0x21141408d330696 0x2f1c00080ad01e2 0x1cf4178805d0036 0x1a842a68ac91926) (w 0x13c4001815b0a5a 0x279c1d640ad886e 0x1384011828505ba 0x2c6c21c85d51a12))) (q (q (w 0xcac28f813b0386 0x21e46358853166e 0x21d4405887b10fa 0x2b2464987590d8a) (w 0x3cc43140f18a9a 0x2e82079c54d0c9e 0x1a5424d84e10da6 0x11241c886a518de)) (q (w 0xe740118445086e 0x1e0c55b813b12aa 0x153c396886510be 0x2b240798c9306ce) (w 0x25416c80030a9a 0xf421b80ad01e2 0x18c0e580030042 0x13fc000402182b6))))) (q (q (q (q (w 0x86c12885b08047 0x1794129831e807b 0xc5418c836917f6 0xb741bf40638b2e) (w 0x2cdc58d84391a12 0x21c426e810110a6 0x202c43a8ae7098e 0x1d64362887310f2)) (q (w 0x25600180211926 0x131c26a8a4d14f9 0x230c02e80071196 0x42c46382d90ff2) (w 0x2560108003012a 0x144c0c7846710dd 0x21c427a86bb0dfe 0x21d455c84c7099e))) (q (q (w 0x21e4649870f10fa 0x1f42056c0210006 0x13ec23384cf0de2 0x255c13685130fbe) (w 0x1c3c55c848b09ea 0x13545ed40f19926 0x3e407880fd810e 0x8404a80f5015a)) (q (w 0xa2c3284021941a 0x12dc363409588ba 0x1d5425240ad91f2 0x246c0d140f18c9a) (w 0x144c49740f98852 0x42e6958467099e 0x20acc59d0a1d 0x65c34a415b8d3a)))) (q (q (q (w 0xc0a0b5cc930e26 0x820c0c38b083a 0x1364107402182ea 0x2c420c6c011010e) (w 0xa241bb419786a6 0x6ce611886e8337 0x6ea0cdc3090335 0x3e20e5c22b18a6)) (q (w 0x133c289873b0e6a 0x122c38984670216 0x73e0ee839681f3 0x7760de838d1291) (w 0x1a520f8c38905bd 0x81a0c0c4570302 0x118423f420789c2 0x82e20284430722))) (q (q (w 0x1b4155829f02fd 0x83e2a6864f05f2 0xa7c0ff83ab02fd 0xbe450a85990556) (w 0x202c43a81c7132a 0x193c43d885310f2 0x602108c54d1592 0xea0c0cc930e7a)) (q (w 0x39607083b301ca 0x89a109c3110c4d 0x35ea10dc405000a 0x106210fc9a313ca) (w 0x114423383a50266 0x58a110c4d309a2 0x347c50e422794f2 0x145410382ae8457))))))))) (q (q (q (q (q (q (q (q (w 0x22c42ab85970a2e 0x2b2445688a9114e 0x1aac2d242518a9a 0x1fd40a48253888e) (w 0x5263fb85510dde 0x42e0858221010d 0x20940aa80bf17fd 0xf4c289808709ea)) (q (w 0x1c4c34a8c6f078a 0xe141c485c2817f 0x5c0068013021a 0x88613582fa82ab) (w 0x9ae26781c51231 0x1ebc15089df14b1 0x9be55e86a484db 0x2b32109c2130f51))) (q (q (w 0x1d2c2fb846b18aa 0x9ac1dd42718a9a 0x9ce16385cc84d7 0x20d2c1a51891) (w 0x77c0004235846a 0x78e0f1800083bf 0x8fa0eac1d50001 0x9dc000423f84c6)) (q (w 0x8ce119800084ef 0x20f0c1e10001 0xa4400041d783ae 0xa36147800084fb) (w 0x2147caa30001 0x2a94000429195ae 0xa861318bb4852b 0x2151c8470001)))) (q (q (q (w 0x98c3bf42a78a72 0xab613189a88557 0x2157c2631091 0x25fc00042b59656) (w 0xb464e08000858f 0x2169cbf70001 0x2b9400042d99436 0xb7e627800085b7)) (q (w 0x211dc2630475 0xb3c000407780ee 0xb8e6b88000859f 0x8f217acbf50001) (w 0x6ec000423d84c6 0xbee4e780008377 0x2181c9fd0001 0x98c3bb430f8626))) (q (q (w 0xbf617e80008627 0x218fcd950001 0x29fc0004333968a 0xce0198000866b) (w 0x219ec9450001 0x74c000435195a6 0xd4e13188b683a7 0x21afc6570001)) (q (w 0x302c00043659a36 0x59e0b3800086df 0x21b8cbf10001 0xf44000414d829a) (w 0xe26478800086ff 0x201ac0350001 0x3614000438b94aa 0x7e60fc8000871b))))) (q (q (q (q (w 0x21c8cb6f0001 0x279400043998dc6 0xe7e6bd80008737 0x21d3c3ff0001) (w 0x2d7c000417b82f6 0xeb622080008757 0x2022c0450001 0x98c1f143b1972a)) (q (w 0xc86190800084c7 0x20f5c1eb0001 0x9d400041cb8396 0x87e10f800084eb) (w 0x2165c2cb0001 0x3740004225844a 0x37600880868003 0x69a0eec39d03b9))) (q (q (w 0x604226828505ba 0xddc0cd86230872 0x1d6406e84dd09c2 0x324c101891f0d8a) (w 0x1ffc2cb87f70fc6 0x843fd82f114b6 0x3740b541818b52 0x564043416b8406)) (q (w 0x66e56d821a82b3 0x26b40de81c7131d 0x2c6c07986b704f2 0x86e15482f10a5a) (w 0x1b141bb827905a5 0xbc410d80d08767 0x21e4101887c81a3 0x34406e836b0437)))) (q (q (q (w 0xafa068c19b061a 0x1adc5138ca3037a 0xbe20cdc30d0a5a 0x5ac43742bf838e) (w 0x21d443c887d0366 0x3442d4836b061a 0x5ae0628d1e81a3 0x21e410d891f010e)) (q (w 0x6ce1788b3710fa 0x347c1098941081d 0x84e01480c5152e 0x263c0c480270115) (w 0x143c13c8a970892 0x1b344de8377081e 0x21c467987630ec2 0x1e141058213010e))) (q (q (w 0x2cdc56d80d1012a 0x60443c859705e2 0x35b4060821e804f 0x604178802702ca) (w 0xbc459b80ac804f 0x262a04ac1c70b2e 0x160c3af839d146e 0x4406e887119e6)) (q (w 0x9c0e38281012a 0x21e443e8b370b2e 0xe7a013c0d105e2 0x175404380cf01aa) (w 0x5bc1d9839e812b 0xe6c1868c93012a 0x3c204ac18105e2 0x1d6414482850696)))))) (q (q (q (q (q (w 0xc346498b1b14c2 0x87c0608018815b 0x604178809502ca 0xbc441b82628033) (w 0x3c600c8095861a 0x1d4430884a10981 0xd341a581898d02 0x168442d88290417)) (q (w 0x98c2b584d50406 0x252429586fd0d8a 0x1354109c5511926 0x3c418682f101ba) (w 0x6601380d10032 0x1a4c04384e517b1 0x152013c30d0baa 0xe6c01340f1869e))) (q (q (w 0xeca013c18105e2 0x5bc386821b9926 0xbc41cd830d004e 0x2ec49f40278302) (w 0x60c26a81130182 0xe6c013830d01ba 0x104a013c18105e2 0x66013801905e2)) (q (w 0xc3417882130365 0x6406e818109aa 0x1d4a00cc0d1004e 0x6f413b40278692) (w 0x44e21d82f281a3 0x1adc65182791b19 0x15a42f941818a5a 0x1f940fc41838ade)))) (q (q (q (w 0x6de20281b683f3 0x3043c289c715f9 0x6166b6842b030a 0x5f20fcc16503f1) (w 0x13540bc421389aa 0x640cd801c843f 0x31410b401d85e2 0x85e02c87eb0456)) (q (w 0x35404980cf0349 0x740cd82168127 0x296c5ee401d8032 0x1643f582f10337) (w 0x7e40c242178032 0x1faa00ec01d042e 0x21f20fcca5b17ba 0x8ae00e8217906e))) (q (q (w 0xdea142cac106f9 0xaa400e82f1061a 0x3b42a6401d8456 0x3b606e801110e2) (w 0x761868bdd003a 0x347c3d484cb1a7d 0xbc406780c507e6 0x742af80590e4a)) (q (w 0x28142f0422b8032 0x17142ca892105ee 0x1a3c40981bd04f2 0x132c148815b17f2) (w 0x3141f981a5195e 0x2dc178887f019e 0x16400e87250abe 0x62c4ec415b8032))))) (q (q (q (q (w 0x79c11382990513 0x10cc3cd80a90346 0xc0c02581d7072e 0x1c940ad855f016e) (w 0xbc400c887f00b2 0x2a40d4415b803a 0x14c42e68a3d0dea 0x165430484490542)) (q (w 0x33cc31283e510de 0x21c448789bd0d62 0x8ac36386cb010e 0x21fc59b887d11f2) (w 0x742af815b05e2 0x33c1a941a98032 0x4da0dcc55f0372 0x20c45d6827b0696))) (q (q (w 0xc346998b1b14c2 0x31bc1ea8948826f 0x21c6998137175a 0x6e42bc8137861a) (w 0x7402c872502b6 0x6a60d482f10032 0x14b429586b70225 0x6f42ca884a8227)) (q (w 0x6e62af81131292 0xfcc156810f0d69 0x6f405d80c105ee 0x56c2af80590e4a) (w 0x43e1788019003a 0x8ec05d87e104e5 0x43c60c81b1035e 0x157c43f80590e4a)))) (q (q (q (w 0xbc400c801d02b6 0x1641dd81b880b3 0x640d48011061a 0xa43cc4019803a) (w 0x614299401d82da 0xbc401081f880b3 0x22f20adc1b3021f 0x3c607a811901e2)) (q (w 0xcb428381bd05f1 0xaa400c852d0d6e 0x19040628cae8233 0xd7c2d9802d18b6) (w 0x14b435b82f10232 0x7dc46f41198032 0x1cf438788e5115e 0x3c428541859926))) (q (q (w 0x35e4192808681e3 0x17dc23580f08353 0x3c6154854d0e96 0x155c07885130351) (w 0x1c3c178818501e6 0x43c0ad81191926 0x18745ee40f18032 0x324c38782511a56)) (q (w 0xaa42a6874b0be6 0x175417880f30aae 0x2cbc01e8d008363 0x2c6c45881c30c1a) (w 0x1c3c0d486d30362 0x153c3968ac91926 0x155c2f985f70942 0x15343a582f101e6))))))) (q (q (q (q (q (q (w 0x46407881850552 0xf60ad810f0032 0x5940b180f502a1 0x43c01e805901e3) (w 0x43e09388e0807b 0x6401e883711c9 0x31ec1b48a268233 0x3cc1548503038e)) (q (w 0x1a84178815b0232 0x3ce01e852d0d6e 0x64178821110f9 0xc3427b4119807a) (w 0x6429686b711be 0x8741974127807a 0x37408c812702a3 0x60201ec03d01e6))) (q (q (w 0x3ce1b582f1166e 0xf417880030335 0x16407880f300b2 0xc00540f181e6) (w 0xe178803d01e2 0x3c2079c19902e1 0xa040324119842e 0x2c945e2412791ca)) (q (w 0x1b1414088f9168e 0xbc41fb834f1926 0x4dc0148ac082b7 0x3d40ad87df1636) (w 0xfdc1a78127144a 0x324c362857905e2 0xc00c80f1007a 0x2c424a40038232)))) (q (q (q (w 0x14a44ab81530962 0x2c60768002807b 0x2c400c81510071 0x21c2001c00301e2) (w 0x8419587eb02d6 0x16602c82f110fa 0x17246b58cc70b61 0x2b2058c6bf0432)) (q (w 0x1f8c3fb80ad8b2e 0x3c09040ed8ff6 0xb9c06a835f03d6 0x3c600c873b05e2) (w 0x1e543c8877d0159 0x131a056cb1b0516 0xa43ed8a750fae 0xc343b480ad018a))) (q (q (w 0x3b40438c930d8a 0x175400180590042 0x2cbc1438d00815b 0x22c428b85150f32) (w 0x3c46bc80291196 0x1c3c39d800305ce 0xbc45a9816d0ffe 0x10e41a58b1b049a)) (q (w 0x8400c8c930d8a 0x1272076c0ad00b2 0x33cc295841d0952 0x21c5d683250a1e) (w 0x10e4126834b01da 0x20c44708b531636 0x1b1402c82f1015a 0x25464987590e1e))))) (q (q (q (q (w 0x1fec52d8202812b 0x7a42ee40ad81ba 0x1a242e68b1f0c12 0xc18685010536) (w 0x4464987590e76 0x58c04f801901ba 0xbc401080ad02ca 0x20bc0e640ed812a)) (q (w 0x1ffc0b78d1301e3 0x8407681199466 0x1ffa04ac09502ca 0x2fc0a440ad815a) (w 0x328c3f88abd06da 0x81c1e384dd0696 0x29c452d87e30fee 0x6410987fd02fa))) (q (q (w 0x21fc2bc802100b2 0x2fe00182f1012a 0x24c01482930ef1 0x1da41458055056e) (w 0x324c362830d1636 0xbc404a887f00b2 0x602014c0bf0006 0x4da049c2f116a6)) (q (w 0x1ffc04982d7003a 0x164178802916a6 0x7604a85790042 0x6f42d885550225) (w 0x17646b78d81042a 0x2aa2014c54f0e5a 0x154437e80290416 0x33cc26a852b0b42)))) (q (q (q (w 0xbc452d87e30fee 0xe4649875901ba 0x16240cb8b308053 0x360c344851909aa) (w 0xbe408a829b00aa 0x6f40f183df033e 0x268c0b180f50756 0x25443f80590052)) (q (w 0x440b2800305e2 0x1c1c29686b701ba 0x8400c801d0aa2 0x334c0c4852a8053) (w 0x1bf4649875909aa 0x35ac0df830d0aa2 0xd2c29686a1043a 0x1b14186885b069a))) (q (q (w 0x1a8406e80f31926 0x16401480390a5a 0xe00c801d0006 0x46200cc16f01e1) (w 0x8400e81650006 0x760ee84da8007 0x311c3cc801901cd 0xe441cf401982ca)) (q (w 0x12d2014c32d0176 0x14b435b8311003a 0x1d4a00ec5510dfa 0x1cf413c820300c6) (w 0x404649852f010e 0x1fec3f187f700ba 0x8400187e90ffe 0x16419a803080b3)))))) (q (q (q (q (q (w 0x1fa202cc5a90006 0x24e01080030046 0x8c04ac0030061 0xcf202cc0590126) (w 0xf34182863d018e 0xc3f487ff0fde 0x252049c0590042 0x2172049c093066a)) (q (w 0xa740bc8caf0052 0x219c3f4808713da 0x24c2b280a3040a 0xa602c80210006) (w 0x24e1ec80310e49 0x1fa40f0832d0a0d 0xc1401a40a38006 0x21c63783cd12b2))) (q (q (w 0x1fa43ff80a30596 0x8402c80290126 0x28e04a80358006 0x55c1a484e306e9) (w 0x25ec5688a3b0172 0xeec22480810326 0x11c62c816304f2 0x9d44c780d70186)) (q (w 0x33416c85070756 0x24c01a80a303c2 0xc01080590052 0xd61f4805c8053) (w 0x11e01480030286 0x34540e5831d0679 0x78451183e9151a 0x431b4059866a)))) (q (q (q (w 0x1640088165151a 0x58a040c0030286 0x78402c80810756 0xa40b28143008e) (w 0x1cf403140298006 0xfdc023cd331926 0x840018b0c80b3 0x11e023884480c7)) (q (w 0x1ffc3f187f70ff6 0x17403140818042 0xa42d4808101a6 0x18e031803500c6) (w 0x1374021876f0459 0x81c1b3848100ea 0x19340d385c70cba 0xd2c1a6873d16ea))) (q (q (w 0x324c2cb81c90382 0x21941fb82810ee6 0x50c4338c7310c6 0xc429880710be) (w 0x18c0148021086e 0x34cc3e9863c80c7 0x18c01480210ffe 0x34c02e80628103)) (q (w 0x18c01a80630102 0x32fc20f824a806b 0x15642f9861b16ea 0x1934194871f0e72) (w 0x1cf4350874b193a 0x15341a5834d0632 0x21146998c930a5a 0x1c943ff80638502))))) (q (q (q (q (w 0xd42bc80290b52 0xc3fb87e30fd6 0x1a8405a40818042 0xa0429688451a66) (w 0xef417f87fe8127 0x15e404987fe8147 0x1ff410e87f70fc6 0xc01a80290102)) (q (w 0x1fd2040c0210fd6 0x1fbc23081b71696 0x1fd205ac5510dfa 0x1bd43708af7057a) (w 0xfa454683c7016a 0xd439280dd0c6e 0x1fa404085510dfa 0x32fa05ac0210006))) (q (q (w 0xdc2ca808b0892 0xde60c858d1a9a 0x196c65f859f0921 0x47403a84490936) (w 0xfac021841b0886 0xdc2aa8acd1812 0x10dc68a8a8d00f2 0x1cb40b287ef0fee)) (q (w 0x7c0de82810a9e 0x1a8410e87ff1ad6 0x1ff43f580350a5a 0x1fa40408029016a) (w 0x12fa00fc0210006 0x28442228087073a 0x154435286fd0892 0x150a014c035078e)))) (q (q (q (w 0x34c56a80cd105e 0x7c014814302ca 0x88200fc003006a 0x41a014c155080a) (w 0x22ec57e4035865a 0x4f4066882f089e 0xde0b280d315aa 0x10e00180210fd1)) (q (w 0x1d63ff82b30fe1 0x21c38984e51861 0x1fc43ff845118de 0x10e010801f0086) (w 0x3046594079812a 0x1354456805d123e 0x21c00f8883044a 0x206021807901ae))) (q (q (w 0x35c0408d7d0e25 0x8a040c04300f2 0x8e00f856506ca 0x86c18d80c10f79) (w 0x5bc1c582910e1a 0x1e406b80230102 0x35c03c40238086 0xbbc43740818086)) (q (w 0x304500408b803e 0x10c00f8023012b 0x8c159807900ba 0x24c10e8062816b) (w 0xc43788171152 0x2d42bc82b3003e 0xc5404c40238046 0x1f7c0b687530a36)))))))) (q (q (q (q (q (q (w 0x1c3402e8d571336 0xc94533844b01a6 0x2cbc040808718de 0x20c403c8c930e1e) (w 0x10c0b7887d11ae 0x8e011801f1162 0x18e03c84530085 0x135465187131965)) (q (w 0x2040438d810186 0x18c03c804303c2 0x7c2094063803e 0x1e406b804280f3) (w 0x27b4352407980c6 0x1e400f8003015e 0x26606083ba8103 0x17404a84510d4a))) (q (q (w 0x20403c801f00c6 0x2bc6d140798086 0x35c040c01f0006 0x18a04ac04300c6) (w 0x22c04940818102 0x22a440b886f0006 0xd6407f408b803e 0x22c069801f131a)) (q (w 0xf5c02185790046 0x25404380790102 0x355c0b6402380c6 0x34c3de870d0636) (w 0x21c6378a670186 0x219c0b7801f01ae 0x8e02180030046 0x17400180c70285)))) (q (q (q (w 0x8c00181431a2a 0xc48881428087 0xc0a181e10522 0x15a031c0231a2a) (w 0x6f42aa877308da 0xac41ce85910b16 0x1654035807108f2 0xa045ad8cbf0846)) (q (w 0x2c4439e86fd00c6 0x1c946498551031a 0x1fdc3f187eb0b52 0x135400f8abd0fe2) (w 0x202bc02301ba 0x44001814302ca 0xd2c55440018046 0x17242d08c9d062a))) (q (q (w 0xa045ad821d197e 0x154c51b89cd0002 0x18dc55e805719e2 0x1f8c3f580230006) (w 0x7c01087f10fee 0x8c54680430af2 0x50c061875c8003 0x28b200fc0030046)) (q (w 0x303a021c5c50892 0x2b5402bc0cd1aae 0x8c0a1800101a6 0x7c00040638006) (w 0x5dc3de400180c6 0x34c02b87df0186 0x8400087ff0032 0x600180230286))))) (q (q (q (q (w 0x8a00cc5550d4d 0x50c01b800106f2 0xc9c000c0230006 0x7e1d880008007) (w 0x33dc593861f0e25 0x1b1439e803f16a6 0x101431b80011926 0xc7c2e185c512ee)) (q (w 0x8600082350ac6 0x1c4a011c25d02b1 0x2d4c0118cf70216 0x13c44bb8637007e) (w 0x1c3c36282350b52 0x154c3768c930e7a 0xc3401f40238002 0x25dc011863710c6))) (q (q (w 0x324c3628021046a 0x11416340218002 0x8e00080210ac6 0x1dec0e982c1136d) (w 0x411a80210046 0x8e07580008043 0x2b3420d835516e1 0x70c0fe843906ae)) (q (w 0x23843ef88e5021e 0x324c36288671062 0x18ea01bc553126e 0x255c4e5872305da) (w 0x48c1b1878b0a52 0x133c01d403f8002 0xd0430b851309f6 0x3946578a610692)))) (q (q (q (w 0x44e586ff031e 0x18d4002850a8077 0x15e2898324808b 0x18e00080a9153a) (w 0x18c46080570c75 0x1140008341010e 0x1c3c4e582ed0076 0x27ca01dc0011926)) (q (w 0x324169804584f2 0x18e506821280af 0x43402b806b810e 0x8cc01d80f5025e) (w 0x119a01dc0010042 0x2c6c21c8b2f0586 0x16e45f14057915a 0x31043c5852912ae))) (q (q (w 0x1e6000812306c6 0xfac14d8b730a19 0x2060008acd04e2 0x15a455b855700ad) (w 0x2ac423583310102 0x1d2c649870f0d8a 0x28343f840818a9a 0x11446c08cbe8117)) (q (w 0x165c09d81bd0116 0x15a045c553126e 0x22c4318829119e 0x1c3c362808101ea) (w 0x1e402a82151926 0xec0c28079006e 0x411982150042 0x18dc01f80788077)))))) (q (q (q (q (w 0x4ea01dc0210076 0xc34431886501a2 0x324c36280e916a6 0xfe31b8553126e) (w 0x13bc2618807129d 0x324c103830d062a 0xec4bb803e80af 0x201dc0010042)) (q (w 0xaec00040798572 0x22e1ae80008103 0x2049c35b0001 0x8d400040958472) (w 0x2d630280008153 0x205cc1310001 0x48c00040bf825e 0x34609680008193))) (q (q (w 0x2073c1290001 0x47c00040eb8676 0x3c608b800081db 0x207fc1250001) (w 0xcfc00041078236 0x43e1a180008217 0x2089c3450001 0xd8c00041158682)) (q (w 0x4661a38000822f 0x208dc2c10001 0x8cc00040838106 0x47e1628000823b) (w 0x2090c3370001 0xce4000412386c2 0x4a64ff8000824b 0x2096c9f70001)))) (q (q (q (w 0x25b4000412f8c56 0x4de15180008263 0x20a4c95f0001 0x2ce400041518912) (w 0x556153800082a7 0x88a0abc2ab0001 0xad400041598006 0x5ae163800082b7)) (q (w 0x204bc0970001 0x293c000416d92ee 0x5de168800082e3 0x20c0c27f0001) (w 0x1d940004189985a 0x63e61c8000831b 0x20c9c0031775 0x1e0400041978ef6))) (w 0x10600180408333 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(1,59),(2,1728719),(5,819741996754403358),(8,1761313),(10,98967590600851),(12,1666456668710264914),(14,1040379898273128473),(15,1058472368484171822),(16,8671005662967328129070),(17,15771844654),(18,127008023109785),(19,12683968544),(20,129207314800774),(21,118210050277488),(24,12215115830),(25,6899793932026177134622),(26,986402130129633392),(27,579425458335503277431917461536),(28,15704342561),(29,69521315175543856201359406),(30,542282421675042377043832676467),(31,579425458335566351469154033710),(32,91284894117780385517895718),(33,1657454969026912303),(34,100067437641760),(35,34156065577782640965337120),(36,8671010155020405497970),(37,127008760971310),(40,120402361974815),(41,579425459663894030720105799722),(42,1277980),(43,450644330144050226829013024797),(44,450644330365456202704246554656),(45,6641625090540632916001),(46,15436537990),(47,63229100089351),(49,819741999438757914),(50,11806970149549589790752),(53,963870386418876442),(58,927828387811295262),(59,58639839069340680739242030),(60,12148170899),(61,247613398103517349159771635746),(62,108203104115611853010952271),(63,66498631664601462463430801),(64,12148170866),(65,11611234350),(66,986391135013634187),(67,1753174),(68,12415631392),(69,1548469),(70,512541937050830886853809537052),(71,465522895143708307142464802077541291606022),(72,927841589400092719),(73,12685058205),(74,15771984011),(75,11611095086),(76,117658415587417),(78,119309226369078),(81,69823399115028517385142302),(82,124257364500594),(84,15771983918),(85,102814740168737),(86,1035927980456812574),(87,113261912137782),(88,270908147900064373978227993640541306984922784718929948),(89,995415378846400626),(90,873796743262683250),(91,127008760717358),(92,14698111115),(95,14698111123),(100,14698127515),(104,14698143899),(109,1058472918575571058),(110,704545),(111,106393515726244408491163680),(112,116561924391106),(113,247615815364689620277586534426),(114,7933054828629255012505),(115,10671579275),(116,1441245343005392928),(117,12013887643),(118,10537361547),(119,1058472918575366190),(120,10671595675),(121,20267261987),(123,127006882013353),(124,58490697311027862419760154068736663584),(126,120410885799968),(127,10671579283),(128,15436800183),(129,121510733004833),(130,55497297295264956514134079960275738651),(131,10537361555),(132,202317723639856),(133,12617924778),(134,94018043199622),(135,12617859226),(136,120410884800543),(137,103366039781530),(138,12617924762),(139,1548445),(140,11946770586),(141,12282388594),(142,11476754478),(143,12013690994),(144,12685041835),(145,1548461),(146,12684976283),(147,11806970149549589782560),(148,87421577379930),(149,12618608887591527645271),(150,12617924747),(151,1058446528081911922),(152,129207382007947),(153,202317723639887),(154,65893098771575330949005467),(155,1022413883913068590),(156,981834202628939808),(157,13208386732862775025702),(159,66195625441946408410243206),(160,581898014606079509675604263046),(161,12214255649),(162,1017933926738837618),(163,12987489730268505505904),(164,851280391373021238),(165,118209782309002),(166,69823841746828046554710062),(168,93468824330354),(169,12617859219),(170,819739803905843246),(171,1053940179675463727),(172,1697298636805591089158),(173,8670987648019867975726),(175,157232310509594),(176,927842137612599320),(179,873801142718521390),(180,5756041752418271371295),(181,15771942958),(182,14698234013),(183,10671513712),(184,12416622746),(185,11812552750),(187,873801692138749998),(188,63228026224727),(189,8523238029752802369582),(190,819741999505866782),(191,264949393471234821048244518918),(192,100617327837352),(193,203417369485362),(194,1053968770467184672),(196,1540243),(198,134155586691186),(199,8043694750227223527580),(200,977399330868158599),(201,30225064158939170161885194),(202,1035941170838700064),(203,103366375325810),(204,101167352037490),(206,1630431714076123171),(208,873792345753075846),(209,873796743799586950),(210,1040438176349503622),(213,873793445264703622),(214,873797843311214726),(221,98967590600750),(226,127008090284239),(231,1040430481513177223),(232,102816619053134),(233,8670811988390463815726),(234,92919940833326),(235,127004935774254),(236,842273197487636595),(239,100616522227758),(240,127005875298350),(242,62476048556324865623854287324098953250),(246,121509458231453),(248,1892547),(250,14160683078),(253,544750443698991235197847158899),(255,2332742054721878693805620354924578),(256,98968060395688),(258,1040455773166624883),(259,7583899680),(260,117661570089014),(262,12684034080),(263,2332742053813524014039424399884319),(265,819741999438757918),(271,7718264919),(276,175933739204640),(278,69519949756156493655621664),(279,58639839069354975732777094),(280,517972787932479526),(283,581890458303198084178522620038),(286,70730241085224981237751855),(287,1053936882281431087),(288,968374535802265630),(289,129205167063086),(295,1058448728715944075),(297,3724370105957341643801223475814954530979266632),(298,4169446102449443758159),(299,56524034345510701504708722),(301,130307833036971),(305,1035927977369993263),(307,282276625233717865230715060255),(309,113809654857817),(310,8377566159482970529371090621939767),(311,927828390562758686),(315,11409866798),(318,97318121644078),(321,98967590625448),(322,100065222721583),(324,7896026207201227055243),(326,97318390079534),(327,12684992558),(330,11409891374),(331,16375767154),(338,255045874595977980374298140678),(342,8523413684433464639535),(343,69823804979453883109654575),(344,1540279456911474758),(345,62127708954656),(351,1396172513025081391),(353,279804675455404998278110265373),(356,819754100241612915),(359,6936818037214422122542),(361,11812266030),(365,96768365748270),(367,127008761110574),(368,115461137539186),(369,1040455773166034990),(372,846779546632380530),(373,127007485648942),(378,127005405274158),(381,581900130816564151433211117614),(382,102816619036718),(384,22951944274),(391,842272097036230702),(393,8633923006042299793455),(395,842273746907816075),(400,101716906524718),(401,981897974370271261),(402,193520221216800),(406,14698537099),(409,127005002620974),(424,1040455770146414638),(435,226506978885649),(438,279804675418565553326421057570),(439,1035930730847363118),(440,129205166727214),(445,819685921862836256),(446,100065222721584),(447,129205704024110),(448,30226503153601754792476697),(449,770195809891303502),(452,7158178960050280611886),(454,7158178967747667476526),(455,517970588104056911),(456,1040455772629164078),(458,8670987644721400709314),(459,98967590600871),(460,58639839069339031471800366),(464,8671010164368804864115),(465,69823362131476081516896302),(467,118210050646062),(468,986406528108871734),(470,1950149901875003424),(471,284757040001736913736708653087),(477,14362542169),(482,86871619870750),(484,103367400738063698075721807),(507,100059585044512),(508,927841584031326240),(509,927841586380136480),(515,1396179110094749715),(521,1035941176207073312),(523,100063074705440),(530,927828387811303455),(531,1558296054712582170),(532,124258908258418),(540,175925887426592),(553,15436538015),(562,14027440272),(563,1585329197416046624),(564,450610),(571,2028466291749516060052333485178886),(573,34760307072588737579048989),(583,8338914727844826472562),(585,981902380739747986),(597,69823362217041175029825670),(599,124259109585010),(604,819742003263963166),(609,1837523629790265373),(610,1558295504352788506),(611,4206366612195231072288),(629,134156257820765),(630,129204227285038),(631,1855545174252716064),(633,990912327095312498),(634,990912328974418034),(635,1396172513092231215),(637,6174736416),(640,3758546994),(657,50029926801427),(661,7785349176),(662,432),(666,284756435575738609517805649926),(671,8523220014803664846982),(672,48384350666783),(676,6936818044912748806259),(678,420),(679,416),(680,428),(681,424),(687,129208120270962),(688,986391134678106271),(689,15436898419),(690,15705333875),(704,13577839586018541125680),(707,6107562013),(723,15638003880),(729,1053962173465280683),(731,3948067152569081397327),(746,62128245891104),(750,126454307012641),(760,8634058125025498710151),(766,134704335839346),(769,134154512908402),(771,16443416690),(795,10604478497),(798,86871619608606),(807,3449143),(808,4169432579003828797472),(809,3514655),(820,124259244089458),(828,102815075917963),(829,3547423),(831,117661637206151),(835,819742553758810166),(836,8338910223695174844530),(841,62128313008160),(842,6174670880),(848,3547439),(849,13893156939),(850,5906235424),(856,4169360520860035047456),(863,247606446115881701997610811420),(868,8523413693231168536710),(870,3547457),(880,711649014735487006),(887,3514703),(890,129206576603275),(894,3514711),(899,3514715),(902,80273610948720),(905,62128313196576),(913,16443400371),(914,1058472916629209118),(916,990912328102273183),(918,3416427),(920,3481963),(922,986407080079450226),(923,1099002568590942322),(925,15705358563),(932,3416435),(933,3449203),(934,15503999111),(935,842274297670066290),(937,4026925088),(950,873798944500736138),(953,26391433527334),(965,120409074057373),(966,113260301500449),(973,124256962101362),(984,124257364779122),(994,842260002139848737),(1028,819735405792378934),(1034,129207784399021),(1036,927821796849270862),(1043,102816283877533),(1046,842273747042017394),(1049,124806851977354),(1050,846779546564911218),(1051,62126098341920),(1058,62126433886240),(1062,986403780672577695),(1064,1058448729051603058),(1069,1441214007192518703),(1104,842273747041992818),(1105,579422134970316159343226077299),(1114,7261682063566961941832633420562511),(1126,7018293144695921463842028973703194),(1133,71031291804385585078034547),(1134,6899902032168378056819),(1140,8523287577596651708530),(1143,102816485294234),(1148,1441214006924009504),(1159,3449209),(1162,842260551895662620),(1168,10201464921),(1169,8338910223695779127410),(1174,10671570977),(1179,3481959),(1188,6980042808),(1190,468422743516700710),(1194,1612350795918622790),(1195,120410617389210),(1202,1053962173465305226),(1210,508955691529404448),(1214,62129319837744),(1218,119857237327965),(1223,11812519982),(1225,109412029908202684592807978),(1227,113262785183791),(1231,13960339527),(1235,1288077324331507738),(1242,102816283861146),(1244,126454441230369),(1246,3514721),(1253,120410416455834),(1254,3481903),(1257,14765744323),(1259,70730241089747271422132338),(1260,117659959230603),(1262,3449175),(1265,963870386419884166),(1270,117659958714422),(1273,100065759068192),(1277,10470228001),(1280,8486430098997750652960),(1286,2147737626),(1291,1288147143319871514),(1295,100615985168408),(1300,124807254859944),(1303,1855545174051389472),(1304,114363102445643),(1310,127007553347719),(1314,8486484158686758821927),(1317,1585317101915709472),(1325,100066161795102),(1331,13825605713),(1336,819741997626818590),(1340,129207784136843),(1345,106664641511558),(1350,10604380193),(1365,102815075917981),(1368,8634062630277010899082),(1371,8634112154473641828406),(1374,113260301525022),(1376,9664077871),(1381,127008023109834),(1382,58830449360938),(1384,12148154512),(1389,1695939),(1390,11031603344631304355874),(1403,129207314800787),(1411,127008761258150),(1412,986391685037965471),(1421,3691380768),(1425,1053962173465280650),(1431,193519348686880),(1440,123616354679158742280585245),(1443,1441251946517626912),(1444,1040455772629557383),(1449,12214730809),(1469,4243215057748501389391),(1481,7158165463545855164550),(1494,14362214489),(1502,517964540790104090),(1506,100066027577372),(1517,986372986695770144),(1519,126458200129735),(1523,1035941171509780551),(1534,1657386792527913007),(1543,7158160946752088260742),(1547,70730646931632093517660294),(1555,13355924648408021327914),(1557,819742004003143814),(1559,1053962173464789127),(1565,1693417239149862968),(1573,968380583989420170),(1580,114363102224523),(1583,102816485359770),(1591,5839126560),(1596,8043483057952845250653),(1598,12765664863547799822362),(1608,842260551895662704),(1609,413),(1610,10402136095),(1612,21475328025),(1617,3758489632),(1622,113257214238751),(1623,12215058489),(1630,100065222270992),(1638,7505070978810781734718419558088734),(1640,22951944262),(1645,8117346603139205382289),(1647,8080601748622762098766),(1650,119857371365409),(1656,128653464518689),(1658,10604118049),(1659,113261912113209),(1661,113260167282721),(1663,539769061058762446553242501160),(1665,12765628834200219279389),(1667,108203104088588605979025455),(1669,113260301778991),(1674,10604445729),(1680,8486322008206566809616),(1683,102815747006621),(1689,62126165450784),(1694,1058470170803527819),(1704,7158178974346951868550),(1706,833266547921461360),(1711,119860592590929),(1717,1360149213027319846),(1721,7600900817820719300686),(1728,11140997169),(1729,119857237147681),(1744,62127776071712),(1745,62127776063520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577099 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20cdcc5f0001 0x13cc000419f8f62 0x6a600186be834f 0x20d8ccdf0001) (w 0x8bc00041b38f8a 0x6e648a8000836f 0x20decd730001 0x20d4000407780ee)) (q (w 0x7061678000837f 0x20e1cc910001 0x34f400041c99556 0x73645080008397) (w 0x20eec5490001 0x93c00041e385f6 0x7a6187800083cf 0x20f5c7290001))) (q (q (w 0x349c00041f7862e 0x7f6189800083f3 0x2101c2fd0001 0x236c000420b8486) (w 0x85e42680008423 0x20e8c1d10001 0x28a400042198f16 0x87640a80008437)) (q (w 0x2110c2570001 0x209c000422391ba 0x89e5848000844b 0x20ecc1d90001) (w 0x23a400040338066 0x74e0e980008457 0x206dc0db0001 0x59c000422f86de)))) (q (q (q (w 0x5060a0800082cf 0x2119c9230001 0x294000423586e2 0x5360a68000814b) (w 0x211cc8ef0001 0x2144000423b86fe 0x92e2b080008487 0x209fc13f0001)) (q (w 0xe2400040ab8156 0x93e3a78000849b 0x2128c38d0001 0xe6400041fb83f6) (w 0x9761d3800084af 0x20bdc17b0001 0xe8c00042718cf2 0x3be077800084e7))) (q (q (w 0x213acd510001 0xc133427f905a 0x8de11b800084cf 0x2015c02b0001) (w 0x26d4000428785d2 0x604280008517 0x6ea001c0030161 0x9243a94085852a)) (q (w 0x212058c159048e 0x3d404bc239012e 0x17f431d4159934e 0x14a44e5895704b6) (w 0x6ee06481170432 0x44439b862d09e9 0x3ac0a28a168223 0x19ec39d811101ea))))) (q (q (q (q (w 0xb0c1b641118a5a 0x81c58d84dd06aa 0x1fdc0be8a710f82 0x4443f487ff0fc6) (w 0x446010803b0376 0x96e0a280eb13ad 0x14604380510425 0x142148c27d05b5)) (q (w 0xec08e811104b6 0x1cd2088c0210e76 0x51433480b50322 0x5641094145865a) (w 0x514043852d0cf6 0x44401d80210e76 0x22b467b8c3a8223 0x324c387875901f2))) (q (q (w 0xac24787370c12 0xec01080510e76 0xd2421c40518222 0x18dc0dd816c81f3) (w 0xee01080510076 0x3241d281f51561 0x47431b89b90f1a 0xec028802101ba)) (q (w 0x46414d84688077 0x50c01d86370192 0x36433f403b80a2 0x228a088c05d00a3) (w 0x174004811d01b2 0x28341dd826e8013 0x2407a80d9018e 0xeec352400980ba)))) (q (q (q (w 0x74412d8451018e 0x80c39d805d0012 0xec0108111023a 0x1740ef82768013) (w 0x18da004c03b0012 0x4443c641458432 0x80c0a2811b00fa 0x3742a989370072)) (q (w 0x8401d80091372 0x8618080868013 0xd241b98c4b195d 0x14b43668155022a) (w 0x55460b81551506 0x263a01dc0090046 0x4460b41458be2 0x8c0aa81450076))) (q (q (w 0x284128403b8012 0x5641df8bde82b3 0x9e43a98349022a 0x8c01d8b2312ca) (w 0x7ea01dc1550012 0x59431b811703da 0x8c0aa89650076 0x45c01f403b8012)) (q (w 0xee011803b021e 0x4cc228805708cd 0xdcc01b8bc519ee 0x14b43668349022e) (w 0xde649873d0e1e 0x158c0ad821502ee 0xb4c004803b02aa 0x33dc22884ee807f)))))) (q (q (q (q (q (w 0xfc13c837716a6 0xec2968c930d9a 0x26e44c98ce4807f 0x85401f80390f1a) (w 0xec0ad85530e62 0xfe00481550ac6 0x33dc18a80690325 0x29c41ba8373048e)) (q (w 0x7bc31b8183006e 0x541a481170536 0x43c08c822303b2 0x1b343a5803f0472) (w 0xec0ad852d0a9a 0x562b1800902aa 0x38a01bc349021d 0x21743e4814901f6))) (q (q (w 0x10e4538880710be 0x14b43668349022e 0x21c26a85408077 0x2c8c25c839d077e) (w 0xec12b81c10522 0x70201fc0a9045e 0x2a3412681170522 0x2401f40578c6e)) (q (w 0xe5a01fc01500ae 0x68c13b812303aa 0x54411c810f0232 0xfe00a822f007e) (w 0x14b41488cbd0759 0x95c0e0836703aa 0x8202bcc930076 0x1bc597808708ee)))) (q (q (q (w 0x22c401580691496 0x20c446b87ff1196 0x1c3c00a800900ae 0xfc2a886fd1926) (w 0x339412a8cf4802b 0x37401c878d1372 0x2a401f8009002a 0x45c31b803a802b)) (q (w 0x5600a810f0012 0x21a010c1331151 0x5f410983c51896 0x15e0158a16807f) (w 0x8bc07a8a0d007d 0x15c3ff403f802a 0x15041ce85b280af 0x37405684d50152))) (q (q (w 0x1fa01fc009007e 0xbc21384450a26 0x6b456882e50b02 0x54c0ee827904ee) (w 0x1c1c10581e30216 0x324c2a8803b0e7a 0xfac2df85c5045e 0x1be07a85630b86)) (q (w 0x77413b85f10359 0x1bc117803b02a6 0x1be01f80150012 0x13b42248da106f9) (w 0x9dc0178085088a 0x42c13c8081016a 0x24117803b0416 0x9da017c03f00de))))) (q (q (q (q (w 0x1fe08580b50be2 0x24037802f0076 0x212017c03f045e 0x5e4672406f8102) (w 0x21606e84d501ba 0x45c276806f0215 0x512037c637151a 0x2a340d9809300b6)) (q (w 0x1bc004807f0c6e 0x8bc01f802f010a 0x2162017c0150012 0xfe431885d1326) (w 0x188c34a860909d5 0x324c3ac85d90bb6 0x264c458405b8b8a 0x16a037c8e11196))) (q (q (w 0x1bc02dcb1b061a 0x4940c28053007e 0x1cc400a82150152 0xfe01780090aa6) (w 0x1fa2029ca7902b5 0x9e4506806f9636 0xfc07a8173010b 0x165c2ef403f802a)) (q (w 0x1fa43fd8abd00b6 0x324c39e803b141a 0xbc296867b00ae 0x2400a80f5007e) (w 0xe942a08032802b 0x26e43c68a8d09aa 0x56017801501ba 0x1c4c233819d0209)))) (q (q (q (w 0x1bbc649870f08a2 0x842a987310aa2 0x1f42017cc930e7a 0x172019c3230e26) (w 0x158c088815b000e 0x14a003c0150012 0x74c0cb84370436 0x2a400381d1039a)) (q (w 0x52003c0150012 0x40445a403b8222 0x80c2a98937114e 0x14e10f88a4807f) (w 0x264c03485230161 0x154c398810100a6 0x94a02bc05d0036 0xfbc233845109aa))) (q (q (w 0x81c02b88ad032a 0x842a886ef0e1e 0xfc649873d0406 0x1f406c87f28043) (w 0x61401087fb0fe2 0x80c02e8553126e 0x26e403e878c8043 0x80c01080dd0072)) (q (w 0x540048553126e 0x8ca010c03b000e 0x1c39d80210202 0x3f2003c0150012) (w 0x24b4003825d01a2 0x7a004c00701a2 0x30bc60b4015846a 0x2400a801f845e))))))) (q (q (q (q (q (q (w 0x22c2010c00704ba 0x175409c819516f6 0x974043820909aa 0xee00380090042) (w 0x360a00fc25d003d 0x7242ee8cfb071e 0x7c0438165000e 0x2412e80150076)) (q (w 0x3040224009800e 0x1421480b505a6 0x344011873b065a 0x2f9a002c0070012) (w 0x135423582b10baa 0x82419285130a16 0x1c3c068825d010e 0x142a68c9313ba))) (q (q (w 0x1c068892d000e 0xa6c1068114800b 0x560608caf0a02 0x95a00fc25d0411) (w 0x1b14004801501f2 0x1c010801f1926 0x3c463c83248013 0x4aa00ac0ff01ce)) (q (w 0x154437e80c10baa 0x1c3c00f8009002a 0x1412e80871926 0x2aa002c0070042) (w 0x27ec004c1630182 0x1400ac1650392 0x114c0034005800e 0x31e463e4005800a)))) (q (q (q (w 0x39c07880f50252 0x2040cd400781fe 0x860648636803f 0x20c12882910505) (w 0x75c114898e8047 0xec0cd82828077 0x14041852d0d9a 0x21a01dc1150692)) (q (w 0xfe2a886fd19a2 0x11614181d70095 0x14025c0b704a1 0xa2c31b40578aca) (w 0x1a613c82f480b7 0xee08c805b0075 0x11202bc0a900ad 0x20c002805700f2))) (q (q (w 0x11601d80a90aca 0x15e1e180f705a5 0x16e5338c6f010d 0xbac0118057151a) (w 0x2d4040811f0382 0x1408e8121008a 0x18a011c0970076 0x1594102808701ea)) (q (w 0xee00280230152 0x12a022c06900dd 0x8c2b28005017e 0x27c128404b8152) (w 0x8c00282e300af 0x2332031c0a90aca 0x12c0318087134e 0xec2a886530e0e))))) (q (q (q (q (w 0xee054802301ea 0xe4412881070c6d 0x12e0548565000a 0x3d401081751199) (w 0x12c2a8870701ba 0xee05480230076 0x3d402b8a0d0089 0x18da022c0050046)) (q (w 0x12e00282eb00ee 0x41c61385550d11 0x18dc01c8ce50f1a 0x12c2a987310022) (w 0x840758125042a 0x2a401d80450046 0x3d4042820a8073 0x2834370403b8046))) (q (q (w 0x1405f80b90666 0x11601c802301ea 0xec2b2820500d5 0x12e002802301ea) (w 0x340c1918d5f12e9 0x15443838cf716a6 0x68c076805501d2 0x22c032810b02a6)) (q (w 0x5cc1a8839704f2 0x269c04382e304ee 0x1544329856501ea 0x764002852d0d9a) (w 0x15452d80e880ab 0x1b3402280390046 0xee01d804b0a5a 0x1408380ed0349)))) (q (q (q (w 0x12e01c8172808b 0x15619980450c6d 0xec01c8023000a 0x2fc05c81a48077) (w 0x2b2c4f14057800a 0x180a026c333009a 0x69403f80a70c5e 0xccc02b804d016a)) (q (w 0x1401d80ef0072 0x9c085404d8046 0x9f414681350102 0xe40258279008a) (w 0x9e01d802300ae 0x30ac1dc84e90999 0x18ec391860701c2 0x16c23280b3086a))) (q (q (w 0x63c085826104be 0x9dc0eb8397051e 0x134013804b15a2 0x8c0028057008a) (w 0xe419980390076 0x140118055000a 0x5ac2b240238072 0x1401182df03c2)) (q (w 0x6640b88320804f 0x84651403983c2 0xb842d383930926 0xc846c0822b0b22) (w 0xe404f853f005a 0x534182811d0296 0xb7c013811b0332 0x1401181e10406)))))) (q (q (q (q (q (w 0x4dc01680f68043 0x18bc14b4023816e 0xa0c011825104ae 0x84002808302f6) (w 0x9e147810e8047 0x84011825d04e6 0x7a40d2402d800a 0x8c199802d02a2)) (q (w 0x7a011c021000a 0x1401181b502f6 0xccc0d5401f8042 0x3fc07380050106) (w 0x545a340238042 0x30464986c504f2 0x69419980b7026e 0x7c07380ff000a))) (q (q (w 0x8c01340158042 0x8412e82730106 0x59c255401f800a 0x744066843701a6) (w 0x97400a81e1003e 0xfdc002c0050042 0x561a481170c6e 0x424186805910c5)) (q (w 0x1cf414080f31a66 0x16a42a989cd1926 0x1420b801f800a 0x26e414d82be8043) (w 0x542a6864f022a 0x8e0108143000a 0xb22013c34907ed 0x9e01381150142)))) (q (q (q (w 0x40c11e8cdb0c6d 0x9e01381650022 0x291416a847b0351 0x35ac0798d3303e6) (w 0x154c4e6800b108a 0x5940a78636805b 0xe401684168073 0x3c11f824504b2)) (q (w 0xa6c164809b0306 0x1d240138015022a 0x85400280230a9e 0x184546800a801f) (w 0x1456087731a42 0xfda007c215001e 0x3e0078005006e 0x5d43fd8a5b09ed))) (q (q (w 0x50c002854d0c9e 0x102007c00f002b 0xbca011c24915ba 0xf2013c29f060e) (w 0x8c6b5402d822e 0xa0442288f90612 0xda4084820e8047 0x23e418481271ad6)) (q (w 0x1cf436283f7082e 0x71c2a989cd1926 0x238418688f8806f 0xde64986c5006e) (w 0x35ac02f840702fd 0x1ff40e38d070b32 0xdc3fb87fb0ffe 0x154c49b89cd059a))))) (q (q (q (q (w 0x2b3201bc54d0c9e 0x9a41ce84491462 0x24dc09d895512fa 0x219414080910aa6) (w 0xdc4318867156e 0x5400780050042 0x1ffa00acc95001f 0x273432780270046)) (q (w 0x324c2a9854d0d8a 0x71c3fb87e30b52 0x8600280150ff6 0x217c40385a9008d) (w 0x84433800510c6 0x8e0ff82308043 0x71c01182651635 0x1fec3f187f70ffa))) (q (q (w 0x84002800f192a 0x3c00a87e8801f 0x2345a084c2801f 0x368c1928459043e) (w 0xa0442f88070632 0x14699884505aa 0x102c04a85c0802b 0x1441b84168043)) (q (w 0x8c04880048047 0x15444de8014804f 0x9c0e2808710ce 0x3e0078023013a) (w 0x5609886310041 0x582010c0730009 0x6c40db40238636 0x21141a482b30046)))) (q (q (q (w 0x1468580051a66 0x8da00ac00f002a 0x8c1a487d1037a 0x229c699884508f6) (w 0x1403988a9102e 0x146568015001e 0x229a00ac00500ea 0x91400081a908f6)) (q (w 0x640b88a9035e 0x6040ed80cb0d91 0x2f440c800103fa 0xc541a487af018e) (w 0x34cc42283190636 0x2802000c56500e6 0x402e8073018e 0x342c00a8005001e))) (q (q (w 0x60028075000a 0x33fa00ac3af1195 0x28bc19283570a36 0x324c0468319040e) (w 0x8e16a8551137a 0x1702013c1890349 0x102404a86f50086 0x144228349004e)) (q (w 0x3cc00a8c930e7a 0x21c29680290d42 0x10dc00283a10cfe 0x9e000800f0af2) (w 0x14196827502ad 0xa405f81a48053 0xebc0114037865a 0x5469988450502)))))))) (q (q (q (q (q (q (q (w 0x1a840798437010e 0x2d2400280370a5a 0x9c2bc8565040a 0x72a00ac00f0002) (w 0x6240d040238812 0x1442283490216 0xcb401a802784ea 0xde0c48b92806b)) (q (w 0x144007801500b9 0x43200ac00f0002 0x1014196814115ee 0x5405180008073) (w 0x64011403b800a 0x1fd4013812d08ea 0x211401c874b0692 0xec3f9867f0a9a))) (q (q (w 0x400a80050ffe 0x1440134019801e 0x642b180230ffe 0x6600780150002) (w 0x1fcc01a821f0fe9 0x45a480150076 0xd600780190aca 0xcb401480bf0dc1)) (q (w 0xa6c09680368077 0x1fcc33f803b199a 0x211418283490482 0x15343a587ff1a66) (w 0x1400a8019006a 0xb2000c00f0002 0x59431b8d150192 0x12007c0010022)))) (q (q (q (w 0x131200ac001084a 0x5742a887070d46 0x11d4008803f073a 0x3c00080dd19ca) (w 0x5e43fa4015802a 0x406e84d5001e 0x6841114001802a 0x161c22881c2801f)) (q (w 0x39c09481b91032 0x406780d502c6 0x661a48188802b 0x44a016c28902c5) (w 0x232a01ac3830346 0xa201bc985177a 0x1c1c00340298072 0x3c44fd85510182))) (q (q (w 0x2482003c0dd01a2 0x9ec00a81e50316 0x2d4c5978ca31582 0x104c1fc857907f6) (w 0x1d642a889bd0002 0x14b435080f31926 0xb45334015800a 0xfec5d6870d0d4a)) (q (w 0x560008005002a 0x1b1c42c890f04d9 0x32bc5a386b10d8a 0x2ec0b7828109aa) (w 0x21a01cc0050002 0x400a8039019e 0x3545d681e4802b 0x15e4597837704f6))))) (q (q (q (q (w 0x1b343ac883116a6 0xfec20983f9137a 0x542a8852d1926 0x98a00ac001000a) (w 0x32bc15780399a66 0xee10880c50aca 0xd2401d80cf0069 0x10dc000800507ee)) (q (w 0x641fb403b802a 0x3e002832d001e 0x328c06f883716a5 0xb44ec8ac1030e) (w 0x662a889bd04e2 0xd2400c81890069 0x1401d800f07ee 0x3e00a84370002))) (q (q (w 0xd24465829b044d 0x5e41fb8d3306f6 0x30404384d5195e 0x4002800f01aa) (w 0x1a1c41b81c2801f 0xa0406089f2802b 0x13ec06289208033 0x6401b8985010e)) (q (w 0x3d406880f1002a 0x3e0008005001e 0x21141a4813f004d 0x660078001000a) (w 0x1b341a48c99143d 0x5bc386852d027e 0x6600780010032 0x35c1598053114d)))) (q (q (q (w 0x640078001000a 0x2eb41e48c6e804f 0x154437e80d7117e 0x6401388b11196) (w 0x6da00cc00f0002 0x9e00288450692 0x1a942248c59021d 0x35c01380c30776)) (q (w 0x6400288450692 0x22fa013c001001e 0x9c06b88cb043e 0x3c00080190052) (w 0x66007800101a6 0x303c06a80990065 0x3c400780e701fe 0x9e000801901a2))) (q (q (w 0x20c446589850a69 0x3d401388b111ae 0x303c00d80f101a2 0x3c00c80e701fe) (w 0x3fc60780510002 0x4007801901ce 0x40038162801f 0x692000c00f02ca)) (q (w 0x157c06d80a50e9a 0xf1435840078002 0x1400081d100e6 0x3c039863c801f) (w 0x342c00081d1000a 0x742007c0051a2a 0x216200cc0010042 0xfe200dc7af0616)))))) (q (q (q (q (q (w 0x439280050042 0xa66998004804f 0x8400d8d331161 0x1ffa00dcd15000a) (w 0x1fa418580219a66 0x1468a801b0f3e 0x7244fd400f801e 0x1db4125401b82ca)) (q (w 0x232a016c0010236 0x4465140338702 0xac65780050502 0x3445ed40118002) (w 0x1ef446b88310066 0xeec69988b110ce 0x32bc00880870036 0xaa008c00f000a))) (q (q (w 0x34cc43340339a66 0x76c0448198806b 0x63439d800103ee 0x13c1a481eb0c72) (w 0x92c113892d025e 0x46c00780d1005a 0x8ca016c0010022 0x3c0f380d71066)) (q (w 0xb400080110236 0x4406b800e806f 0x324c38781468077 0x76c10d403d9a66) (w 0xf41828199050e 0xdc01d82330e76 0x46c0078005044a 0x6c01680010022)))) (q (q (q (w 0x73c156400f801e 0x8741ca83b5160e 0x142af879b095e 0x46000843703a2) (w 0x2d410083c10091 0x440cf8023043a 0xa2008c0010abe 0x3c21b81d1195e)) (q (w 0x8e000802b0002 0x82014c0350009 0x14043802904ce 0x10dc0e88023195e) (w 0x8668a8001001e 0x8e00080330009 0x21c2bc826b0039 0x840188caf0046))) (q (q (w 0x4007843703a2 0x7434987bc803b 0x744657857904d6 0x760078001086e) (w 0x7465780390009 0x4007843703a2 0x9a007c0210036 0x21a008c01f0022)) (q (w 0x219c5a9801b84ce 0x1400087ff0056 0x93c02e40118022 0x7600780011aaa) (w 0x165c12783050ca1 0x1fec55e828100ba 0x90c003801d0032 0x400881d1086e))))) (q (q (q (q (w 0x460ba8007800a 0x13540e385971299 0x4439287fb14b6 0x50c000800519ea) (w 0x882008c00701ba 0x3c00080bd018e 0x413f8095003b 0x1e00386370022)) (q (w 0x20dc5a9802b0035 0x2022008c001000a 0x11242898a3d034e 0x2441968da309f6) (w 0x1400083a913da 0x3a00dc01110ce 0x267c047401f804a 0x15344ee806d00ce))) (q (q (w 0x115c00f808713da 0x368c22480af08b2 0x217c433801b10ba 0x460028011100e) (w 0x6e4f684c710cd 0x1400088370055 0x21c1868266803f 0x7e0028001003e)) (q (w 0x2ff426e85c900f5 0xc6418a8207045a 0x39401a802b082a 0x3c00086690122) (w 0x219442f88070e76 0x14649873d10c6 0x7c42f88630036 0x2c00880070002)))) (q (q (q (w 0x4600c800b800a 0x40e8843700e9 0x2e0058011000a 0xb74001401182ea) (w 0x33c467a885b0b42 0x1fdc3f18637027a 0x324c362854f0e5a 0x16542958553139a)) (q (w 0x1c0028a5b1292 0x2c06e801109aa 0xe0058011015a 0x9fc08b81bf0039) (w 0x400586370006 0x30400a81628003 0x400780050316 0xc41b82848007))) (q (q (w 0xe00280010062 0x400181650011 0x3c00080c3001e 0x2001c00d0003) (w 0x4c0004005870e 0x2600b8000800f 0x2005c3850001 0x2244000400d9022)) (q (w 0xc004810c801f 0x265c0004011800e 0x560f880008027 0x5e34a81f918f1) (w 0x32428981690d29 0x24001851113a6 0x140058001000e 0x374017815e8033))))))) (q (q (q (w 0x194c00c888b0b6e 0x1c3444184510aa2 0x226c3f78015112e 0x1c00080130476) (w 0x5a009c0090006 0x1c340098451042e 0xc00380111106 0x2c00280010012)) (q (w 0x37403882a48023 0x5444b88830022 0x3400982171116 0x2c0028001001e) (w 0x226c12a8886801b 0x222c006823b04ba 0x5444b8013042e 0x400188830e1a))) (w 0x1400580070012 0xc56d80008007 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h31 h32 h48 h55 h59 h60 h61 h75 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3978,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z998 82),Z1887,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z399,Z4079,Z399,Z399⟩,(R u32 Z1191 32),Z2091,Z3491⟩,⟨Z628,(R u75 Z1381 75),(R Z2302 u61 61),Z3733⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3998,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,(R u34 Z1918 34),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4097,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1241,(R u34 Z2125 34),Z3543⟩,⟨Z653,(R (R Z1443 u96 96) u124 124),(R u126 Z2361 126),Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R u60 Z2665 60),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4022,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1074,(R (R Z2006 u71 71) u111 111),Z3318⟩,⟨⟨(R u75 Z543 75),Z4121,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1274,(R (R Z2193 u11 11) u59 59),Z3603⟩,⟨Z694,(R (R Z1496 u95 95) u125 125),(R u63 Z2401 63),Z3829⟩,⟨Z924,Z1791,(R (R Z2750 u119 119) u125 125),Z3940⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4043,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1115 82),Z2044,Z3417⟩,⟨⟨(R u75 Z564 75),(R Z4154 u120 120),(R u75 Z564 75),(R u75 Z564 75)⟩,(R u82 Z1316 82),(R u60 (R u48 Z2240 48) 60),Z3649⟩,⟨(R u75 Z751 75),(R u126 Z1535 126),Z2537,Z3863⟩,⟨Z961,(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z1894,Z2965⟩,⟨⟨(R Z403 u71 71),Z4083,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u32 Z1200 32),Z2100,Z3498⟩,⟨Z633,(R u32 Z1399 32),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z805,(R u98 (R u65 Z1695 65) 98),Z2636,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4005,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u98 Z1937 98),(R (R u60 Z3097 60) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4106,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,(R u34 Z2134 34),Z3560⟩,⟨Z658,Z1452,(R u126 Z2365 126),Z3794⟩,⟨(R u82 Z901 82),Z1765,Z2700,Z3924⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4027,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),Z2011,Z3325⟩,⟨⟨(R u75 Z547 75),Z4128,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1285,(R u75 Z2205 75),Z3617⟩,⟨Z706,Z1500,(R u48 Z2450 48),Z3835⟩,⟨Z936,Z1796,Z2757,Z3944⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4047,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1141 7),(R (R Z2063 u112 112) u120 120),Z3445⟩,⟨⟨(R Z590 u11 11),(R Z4162 u120 120),(R Z590 u11 11),(R Z590 u11 11)⟩,(R u82 Z1325 82),Z2258,Z3680⟩,⟨(R u32 Z780 32),(R u32 Z1617 32),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z966,Z1850,Z2920,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),Z1901,(R Z2990 u62 62)⟩,⟨⟨(R u1 Z415 1),Z4089,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1214,Z2109,Z3517⟩,⟨Z643,(R u60 Z1404 60),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3910⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4009 u120 120),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1059,(R u98 Z1944 98),(R u128 (R u126 Z3217 126) 128)⟩,⟨⟨Z486,(R Z4110 u120 120),Z486,Z486⟩,Z1260,(R u98 Z2152 98),Z3575⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨(R u82 Z907 82),Z1770,(R (R Z2722 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4031,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1089 18),(R u48 Z2019 48),Z3335⟩,⟨⟨(R u75 Z554 75),Z4142,(R u75 Z554 75),(R u75 Z554 75)⟩,(R u18 Z1293 18),(R u48 Z2224 48),Z3632⟩,⟨Z719,Z1506,(R (R u48 Z2459 48) u64 64),Z3847⟩,⟨Z941,(R u34 Z1802 34),(R u126 Z2788 126),Z3949⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4054,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R Z1178 u71 71) u119 119),Z2070,Z3460⟩,⟨Z606,Z1341,Z2276,Z3697⟩,⟨(R u32 Z785 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨(R u18 Z971 18),Z1867,(R (R Z2933 u59 59) u61 61),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3994,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1027,(R u34 Z1910 34),(R u60 Z3085 60)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1234 u96 96) u120 120),Z2116,Z3536⟩,⟨Z648,(R u60 (R u32 Z1412 32) 60),(R u48 Z2333 48),Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2654,(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,Z1069,(R u7 Z1965 7),(R u126 Z3222 126)⟩,⟨⟨(R Z509 u66 66),Z4117,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1267,Z2166,Z3589⟩,⟨Z668,Z1481,(R u63 Z2394 63),Z3817⟩,⟨(R u82 Z914 82),Z1780,Z2736,Z3934⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,(R u82 Z1108 82),(R u48 Z2028 48),Z3352⟩,⟨⟨(R u75 Z558 75),(R Z4146 u120 120),(R u75 Z558 75),(R u75 Z558 75)⟩,(R u18 Z1303 18),(R u60 Z2231 60),Z3639⟩,⟨Z723,(R Z1525 u62 62),Z2511,Z3858⟩,⟨Z951,(R u98 Z1826 98),Z2872,Z3954⟩⟩,⟨⟨⟨Z353,Z4059,Z353,Z353⟩,Z1182,Z2080,Z3465⟩,⟨Z621,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2294,Z3719⟩,⟨(R u48 Z790 48),Z1659,Z2594,Z3895⟩,⟨(R u18 Z983 18),Z1880,Z2946,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3981,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z999 82),Z1888,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z400 u71 71),Z4080,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1192,Z2093,Z3493⟩,⟨Z630,(R (R Z1389 u95 95) u123 123),Z2307,Z3735⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 (R u65 Z1689 65) 98),(R (R Z2619 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1044,(R u34 Z1922 34),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4098,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1242,(R u34 Z2128 34),Z3546⟩,⟨Z654,(R (R Z1445 u96 96) u124 124),Z2362,Z3787⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,Z2670,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4023,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1075,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3319⟩,⟨⟨(R u75 Z544 75),Z4125,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1277,(R (R Z2195 u11 11) u59 59),Z3613⟩,⟨Z695,(R (R Z1497 u95 95) u125 125),(R u63 Z2402 63),Z3830⟩,⟨Z926,Z1792,(R (R Z2752 u119 119) u125 125),Z3941⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4044,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1129,(R (R Z2058 u112 112) u120 120),Z3434⟩,⟨⟨Z581,Z4155,Z581,Z581⟩,(R u82 Z1319 82),(R u48 Z2241 48),Z3651⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u126 Z1536 126),Z2538,Z3864⟩,⟨Z962,(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),Z1898,(R u60 Z2968 60)⟩,⟨⟨(R Z404 u71 71),Z4084,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u32 Z1202 32),Z2102,Z3500⟩,⟨Z634,(R u32 Z1400 32),(R (R Z2325 u111 111) u125 125),Z3747⟩,⟨Z808,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4006,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1053,(R u98 Z1938 98),(R u128 (R u126 Z3214 126) 128)⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,Z1251,(R u98 Z2145 98),Z3564⟩,⟨Z659,Z1453,(R u126 Z2374 126),Z3801⟩,⟨(R u82 Z902 82),Z1766,Z2706,Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4028,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R u48 Z2013 48),Z3327⟩,⟨⟨(R u75 Z548 75),(R Z4129 u120 120),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1286,(R u75 Z2211 75),Z3618⟩,⟨Z713,(R u32 Z1501 32),(R u48 Z2453 48),Z3837⟩,⟨Z937,Z1799,(R Z2778 u62 62),Z3945⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4051,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3451⟩,⟨(R u75 Z593 75),(R u82 Z1329 82),(R (R Z2272 u112 112) u124 124),Z3683⟩,⟨(R u48 Z781 48),(R u32 Z1618 32),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z967,Z1852,Z2921,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3991,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1021,Z1903,(R u126 Z2997 126)⟩,⟨⟨(R u1 Z423 1),Z4090,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1230 u96 96) u120 120),Z2112,Z3519⟩,⟨Z645,(R u32 Z1406 32),Z2329,Z3761⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨Z172,(R Z4010 u120 120),Z172,Z172⟩,Z1063,(R u98 Z1948 98),(R u128 (R u126 Z3218 126) 128)⟩,⟨⟨Z492,Z4111,Z492,Z492⟩,Z1262,(R u98 Z2154 98),Z3577⟩,⟨Z665,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3809⟩,⟨(R u82 Z909 82),Z1777,(R (R Z2724 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨Z275,Z4034,Z275,Z275⟩,(R u18 Z1094 18),(R u48 Z2020 48),Z3337⟩,⟨⟨(R u75 Z555 75),Z4143,(R u75 Z555 75),(R u75 Z555 75)⟩,(R u18 Z1297 18),(R u48 Z2228 48),Z3633⟩,⟨Z720,Z1508,(R (R u48 Z2460 48) u64 64),Z3848⟩,⟨Z948,(R u34 Z1810 34),Z2789,Z3950⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4055,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2074,Z3462⟩,⟨Z617,(R (R Z1363 u31 31) u59 59),Z2281,Z3704⟩,⟨(R u48 Z786 48),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨(R u18 Z972 18),Z1868,(R (R Z2934 u59 59) u61 61),Z3970⟩⟩⟩,⟨⟨⟨⟨Z88,Z3995,Z88,Z88⟩,Z1032,(R u34 Z1911 34),(R u60 Z3086 60)⟩,⟨⟨(R u65 Z440 65),Z4094,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,Z2117,Z3539⟩,⟨Z650,(R u60 (R u32 Z1413 32) 60),(R u48 Z2342 48),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),(R u60 Z2655 60),Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4018,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1070,(R Z1979 u55 55),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R u75 Z539 75),Z4118,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1268,Z2170,Z3591⟩,⟨Z670,Z1490,(R u63 Z2396 63),Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),Z1782,Z2745,Z3935⟩⟩,⟨⟨⟨Z288,Z4039,Z288,Z288⟩,(R u82 Z1109 82),(R u48 Z2029 48),Z3384⟩,⟨⟨(R u75 Z559 75),Z4147,(R u75 Z559 75),(R u75 Z559 75)⟩,(R u18 Z1305 18),(R u60 Z2233 60),Z3641⟩,⟨Z724,Z1532,Z2512,Z3860⟩,⟨Z952,(R u98 Z1827 98),Z2875,Z3955⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4060,(R u7 Z362 7),(R u7 Z362 7)⟩,(R u32 Z1184 32),Z2083,Z3467⟩,⟨Z622,Z1369,(R Z2297 u61 61),Z3721⟩,⟨(R u32 Z791 32),(R u34 (R u1 Z1663 1) 34),Z2597,Z3897⟩,⟨(R u18 Z985 18),Z1881,Z2947,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3982,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),Z1892,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z401 u71 71),Z4081,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u32 Z1197 32),Z2096,Z3495⟩,⟨Z631,Z1394,Z2311,Z3738⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 (R u65 Z1692 65) 98),(R (R Z2620 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4003,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1046,(R u98 Z1932 98),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4103,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1245,(R u34 Z2131 34),Z3553⟩,⟨Z656,(R (R Z1446 u96 96) u124 124),(R u126 Z2363 126),Z3789⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2683,Z3922⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4024,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3321⟩,⟨⟨(R u75 Z545 75),Z4126,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1280,(R (R Z2196 u11 11) u59 59),Z3614⟩,⟨Z701,(R Z1498 u125 125),(R u48 Z2446 48),Z3831⟩,⟨Z934,Z1794,Z2753,Z3942⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4045,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u7 Z1132 7),(R (R Z2061 u112 112) u120 120),Z3437⟩,⟨⟨Z584,(R Z4158 u120 120),Z584,Z584⟩,(R u82 Z1322 82),(R u60 (R u48 Z2242 48) 60),Z3661⟩,⟨Z777,(R u126 Z1545 126),Z2539,Z3866⟩,⟨Z963,(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1010 82),Z1899,(R u60 Z2969 60)⟩,⟨⟨Z406,Z4087,Z406,Z406⟩,Z1205,Z2103,Z3505⟩,⟨Z637,(R u60 (R u32 Z1401 32) 60),(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z814,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4007,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1057,(R u98 Z1942 98),(R u128 (R u126 Z3215 126) 128)⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,Z1254,(R u98 Z2148 98),Z3572⟩,⟨Z660,Z1464,(R u126 Z2375 126),Z3803⟩,⟨(R u82 Z903 82),Z1768,Z2710,Z3927⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4029,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R u48 Z2016 48),Z3328⟩,⟨⟨(R u75 Z550 75),Z4130,(R u75 Z550 75),(R u75 Z550 75)⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨Z715,(R u32 Z1502 32),(R (R u48 Z2456 48) u64 64),Z3841⟩,⟨Z938,(R u34 Z1800 34),(R Z2779 u62 62),Z3947⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4052,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1156,Z2065,Z3456⟩,⟨(R u75 Z595 75),(R u82 Z1332 82),(R (R Z2274 u112 112) u124 124),Z3684⟩,⟨(R u32 Z783 32),(R u32 Z1620 32),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z969,Z1854,Z2922,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z1905,(R u126 Z2998 126)⟩,⟨⟨(R u1 Z424 1),Z4091,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1232 u96 96) u120 120),Z2114,Z3521⟩,⟨Z646,(R u60 (R u32 Z1407 32) 60),(R u48 Z2330 48),Z3762⟩,⟨Z830,(R u98 Z1739 98),Z2647,Z3912⟩⟩,⟨⟨⟨Z176,Z4011,Z176,Z176⟩,Z1064,Z1955,(R u128 (R u126 Z3219 126) 128)⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,Z1264,(R u98 Z2157 98),Z3578⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3810⟩,⟨(R u82 Z910 82),Z1778,(R (R Z2726 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨Z277,Z4036,Z277,Z277⟩,(R u82 Z1103 82),Z2021,Z3339⟩,⟨⟨(R u75 Z556 75),Z4144,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u18 Z1299 18),(R u60 (R u48 Z2229 48) 60),Z3635⟩,⟨Z721,(R u32 Z1512 32),Z2488,Z3849⟩,⟨Z949,(R u34 Z1811 34),(R Z2802 u120 120),Z3951⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4057,(R u7 Z322 7),(R u7 Z322 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2076,Z3463⟩,⟨Z618,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2283,Z3716⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨(R u18 Z981 18),Z1874,(R (R Z2935 u59 59) u61 61),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3996,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1038,(R u34 Z1916 34),(R u60 Z3087 60)⟩,⟨⟨(R u65 Z441 65),(R Z4095 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1236,(R u34 Z2119 34),Z3540⟩,⟨Z651,Z1423,(R u48 Z2344 48),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R u60 Z2656 60),Z3918⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,Z1071,Z1985,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u75 Z541 75),Z4119,(R u75 Z541 75),(R u75 Z541 75)⟩,Z1271,Z2172,Z3596⟩,⟨Z671,(R Z1494 u95 95),(R u63 Z2398 63),Z3826⟩,⟨Z917,Z1789,(R (R Z2747 u119 119) u125 125),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4040,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),(R u48 Z2031 48),Z3388⟩,⟨⟨(R u75 Z560 75),Z4148,(R u75 Z560 75),(R u75 Z560 75)⟩,(R u18 Z1306 18),(R u60 (R u48 Z2235 48) 60),Z3642⟩,⟨(R u7 Z726 7),(R u126 Z1533 126),Z2513,Z3861⟩,⟨Z953,(R u98 Z1828 98),Z2878,Z3956⟩⟩,⟨⟨⟨Z391,(R Z4061 u120 120),Z391,Z391⟩,(R u32 Z1187 32),Z2086,Z3488⟩,⟨Z624,(R u75 Z1370 75),(R Z2299 u61 61),Z3722⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 (R u1 Z1666 1) 34),Z2598,Z3898⟩,⟨(R u18 Z986 18),Z1882,Z2948,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),Z1893,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z402 u71 71),Z4082,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u32 Z1199 32),Z2097,Z3496⟩,⟨Z632,(R u32 Z1395 32),Z2320,Z3739⟩,⟨Z804,(R u98 (R u65 Z1694 65) 98),Z2623,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,(R u98 Z1936 98),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,(R u34 Z2132 34),Z3559⟩,⟨Z657,Z1447,Z2364,Z3792⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,(R (R Z2699 u120 120) u124 124),Z3923⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3323⟩,⟨⟨(R u75 Z546 75),Z4127,(R u75 Z546 75),(R u75 Z546 75)⟩,Z1282,(R u75 Z2200 75),Z3616⟩,⟨Z703,(R (R Z1499 u95 95) u125 125),(R u48 Z2448 48),Z3832⟩,⟨Z935,Z1795,Z2756,Z3943⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4046 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1135 7),(R (R Z2062 u112 112) u120 120),Z3439⟩,⟨⟨(R Z588 u11 11),Z4159,(R Z588 u11 11),(R Z588 u11 11)⟩,(R u82 Z1323 82),Z2253,Z3665⟩,⟨Z778,(R u126 Z1546 126),Z2541,Z3868⟩,⟨Z964,(R u98 Z1841 98),Z2912,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3989,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),Z1900,(R u60 Z2981 60)⟩,⟨⟨(R u1 Z411 1),Z4088,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1211,Z2106,Z3506⟩,⟨Z638,(R u60 Z1403 60),(R Z2327 u125 125),Z3758⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1730 98),(R Z2644 u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,(R u98 Z1943 98),(R u128 (R u126 Z3216 126) 128)⟩,⟨⟨(R Z483 u2 2),Z4109,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1256,(R u98 Z2151 98),Z3574⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),(R Z2377 u112 112),Z3805⟩,⟨(R u82 Z906 82),Z1769,(R (R Z2721 u55 55) u61 61),Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4030 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1088 18),Z2017,Z3333⟩,⟨⟨(R u75 Z551 75),Z4141,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u18 Z1290 18),Z2223,Z3620⟩,⟨Z718,(R u32 Z1503 32),(R (R u48 Z2458 48) u64 64),Z3842⟩,⟨Z940,(R u34 Z1801 34),(R u126 Z2787 126),Z3948⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4053,(R u7 Z318 7),(R u7 Z318 7)⟩,(R (R Z1177 u95 95) u119 119),Z2067,Z3458⟩,⟨(R u75 Z600 75),Z1337,(R (R Z2275 u112 112) u124 124),Z3686⟩,⟨(R u48 Z784 48),(R u32 Z1623 32),(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z970,Z1866,Z2932,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R u34 Z1906 34),(R Z3015 u124 124)⟩,⟨⟨(R u1 Z426 1),Z4092,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1233 u96 96) u120 120),Z2115,Z3524⟩,⟨Z647,(R u32 Z1411 32),(R u48 Z2331 48),Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R u60 Z2652 60),Z3913⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,Z1065,Z1958,(R u126 Z3220 126)⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,Z1265,(R u98 Z2160 98),Z3579⟩,⟨Z667,Z1478,(R u63 (R u48 Z2392 48) 63),Z3813⟩,⟨(R u82 Z912 82),Z1779,Z2732,Z3933⟩⟩,⟨⟨⟨Z282,Z4037,Z282,Z282⟩,(R u82 Z1107 82),(R u48 Z2025 48),Z3341⟩,⟨⟨(R u75 Z557 75),(R Z4145 u120 120),(R u75 Z557 75),(R u75 Z557 75)⟩,(R u18 Z1302 18),(R u48 Z2230 48),Z3637⟩,⟨Z722,(R u32 Z1514 32),Z2499,Z3854⟩,⟨Z950,(R u34 Z1813 34),Z2871,Z3953⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4058,(R u7 Z323 7),(R u7 Z323 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2077,Z3464⟩,⟨Z619,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2285,Z3718⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨(R u18 Z982 18),Z1877,(R (R Z2938 u59 59) u61 61),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3997,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1039,(R u34 Z1917 34),(R u60 Z3091 60)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z4096 u120 120),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1239,(R u34 Z2122 34),Z3542⟩,⟨Z652,Z1428,(R Z2354 u62 62),Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,(R u60 Z2664 60),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4021,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1072,(R (R Z2005 u111 111) u119 119),Z3317⟩,⟨⟨(R u75 Z542 75),(R Z4120 u120 120),(R u75 Z542 75),(R u75 Z542 75)⟩,Z1273,(R Z2191 u59 59),Z3602⟩,⟨Z690,(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3828⟩,⟨Z922,Z1790,(R (R Z2748 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4042,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u82 Z1114 82),Z2041,Z3390⟩,⟨⟨(R u75 Z562 75),Z4153,(R u75 Z562 75),(R u75 Z562 75)⟩,Z1311,(R u48 Z2236 48),Z3644⟩,⟨(R (R Z747 u11 11) u31 31),Z1534,Z2525,Z3862⟩,⟨Z960,(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z395,Z4062,Z395,Z395⟩,(R u32 Z1190 32),Z2088,Z3489⟩,⟨Z626,(R u75 Z1375 75),(R Z2300 u61 61),Z3724⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨(R u82 Z997 82),Z1886,Z2958,(R Z3977 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
