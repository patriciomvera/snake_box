import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213598867) (lf 123709890863261) (lf 13087473688)) (node (lf 1204243) (lf 1414163272303001642) (lf 7181262891) (lf 12214362166)) (node (lf 120407194820747) (lf 1745091) (lf 16980599027) (lf 123159932829786)) (node (lf 1859747) (lf 14564368595) (lf 3342661) (lf 1859747))) (node (node (lf 13355835527) (lf 16443187381) (lf 123710025212065) (lf 13087506460)) (node (lf 86321931657363) (lf 35738222026805) (lf 925801) (lf 12482953274)) (node (lf 88521357582479) (lf 860233) (lf 139104127525053) (lf 16108003440)) (node (lf 127005875314855) (lf 66526963769431) (lf 3408225) (lf 127005875314855))) (node (node (lf 13624270987) (lf 100617260679318) (lf 1941733) (lf 1597598)) (node (lf 819742003801809042) (lf 139100906021037) (lf 1126034063570518194) (lf 131954281152576)) (node (lf 35736342700049) (lf 893005) (lf 3490073) (lf 138554572243056)) (node (lf 102815948431499) (lf 1794139) (lf 3408249) (lf 102815948431499))) (node (node (lf 10671497359) (lf 101717107875993) (lf 136905372803303) (lf 1335363)) (node (lf 7969822186296669536392) (lf 12953551032) (lf 9298276040563618513108) (lf 16107724912)) (node (lf 106113677893777) (lf 7584096329) (lf 3522871) (lf 106113677893777)) (node (lf 1360014) (lf 68725987057755) (lf 100065222246416) (lf 1360014)))) (node (node (node (lf 1597575) (lf 8929061900174174208146) (lf 8265136760400524181660) (lf 15369175064)) (node (lf 5570256915) (lf 103916399648939) (lf 110016382146554406048989228) (lf 123157516910646)) (node (lf 8043492070650799079562) (lf 1745101) (lf 16846315707) (lf 136354072559706)) (node (lf 1417385) (lf 14832836821) (lf 3162451) (lf 1417385))) (node (node (lf 7305658333200028598407) (lf 1396146674501828646) (lf 123709958062240) (lf 126454307012636)) (node (lf 954862087519248530) (lf 68723570860085) (lf 16175169768) (lf 12483117114)) (node (lf 720663361889681550) (lf 15638143177) (lf 1139548160517701820) (lf 16913309820)) (node (lf 8486322021408760414342) (lf 66526426882073) (lf 3539297) (lf 8486322021408760414342))) (node (node (lf 42333143965709) (lf 35737953558553) (lf 6913024071) (lf 1294437)) (node (lf 1253401) (lf 106115557073053) (lf 2007157) (lf 704579)) (node (lf 88521357631641) (lf 15906480331) (lf 3178789) (lf 88521357631641)) (node (lf 3020251149) (lf 1558295504352788506) (lf 3187075) (lf 3020251149))) (node (node (lf 1171595) (lf 136902151184565) (lf 136904835915945) (lf 1876131)) (node (lf 50031738724379) (lf 1597507) (lf 9298276040562678857908) (lf 16644595832)) (node (lf 123708011454617) (lf 50033618231379) (lf 3506491) (lf 123708011454617)) (node (lf 1466419) (lf 68725987057693) (lf 9664380944) (lf 1466419)))) (node (node (node (lf 1335443) (lf 3825639445) (lf 1843423) (lf 136349643374616)) (node (lf 10403111059) (lf 102816351084699) (lf 1135039063399366828) (lf 12214681654)) (node (lf 121506840682651) (lf 1630279) (lf 68727329235005) (lf 15033253984)) (node (lf 1876141) (lf 9003002018649834406036) (lf 3490135) (lf 1876141))) (node (node (lf 110511187435657) (lf 101717107957927) (lf 1035953273856082082) (lf 136349911810076)) (node (lf 87421443301523) (lf 68723839311901) (lf 64329148424243) (lf 12885450816)) (node (lf 999886538786652302) (lf 1663051) (lf 3162371) (lf 136354877866086)) (node (lf 12416524455) (lf 136904298930377) (lf 3342701) (lf 12416524455))) (node (node (lf 112711552868493) (lf 66524816023605) (lf 127008828350631) (lf 16107421808)) (node (lf 119307817394327) (lf 139100905906333) (lf 139104933028083) (lf 15033172035)) (node (lf 88521357598865) (lf 13624729743) (lf 3162407) (lf 88521357598865)) (node (lf 11611234445) (lf 122610245066907) (lf 3416479) (lf 11611234445))) (node (node (lf 1302671) (lf 136902151184537) (lf 9150634525732254580904) (lf 16107462768)) (node (lf 120407194837147) (lf 811075) (lf 1693419988130136120) (lf 15033172054)) (node (lf 8265006124671490523280) (lf 133604958691475) (lf 3408193) (lf 8265006124671490523280)) (node (lf 92487031301390908245950482) (lf 123709890977949) (lf 136349106503696) (lf 92487031301390908245950482)))) (node (node (node (lf 4764917767) (lf 12148170901) (lf 1826975) (lf 100066027552796)) (node (lf 14161240211) (lf 1126003273486450842) (lf 925799) (lf 138550679928886)) (node (lf 8117414157133615939732) (lf 1035937878814244998) (lf 1711436585126035516) (lf 15436914790)) (node (lf 10847144904496058220550) (lf 1540278906820018198) (lf 3490139) (lf 10847144904496058220550))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 893029) (lf 12215107638)) (node (lf 100615582834823) (lf 139101174472891) (lf 1666395090623021106) (lf 123158187999296)) (node (lf 53328528777241) (lf 14698504331) (lf 3449251) (lf 16643981418)) (node (lf 1400875) (lf 1008925627771322520) (lf 3506547) (lf 1400875))) (node (node (lf 9731956875) (lf 136901614297269) (lf 127008761233574) (lf 12215148598)) (node (lf 119309428072601) (lf 1441187618913452064) (lf 139104664576181) (lf 15436636262)) (node (lf 123705863954577) (lf 14899822734) (lf 3359031) (lf 123705863954577)) (node (lf 15906218125) (lf 9224371956382669815962) (lf 83572547584016) (lf 15906218125))) (node (node (lf 79724123619464) (lf 9150449853405433495704) (lf 59930565173323) (lf 16912449571)) (node (lf 120409073885339) (lf 1859779) (lf 136905574121688) (lf 16107044950)) (node (lf 811043) (lf 1089990970752647314) (lf 3547567) (lf 811043)) (node (lf 133603213615283) (lf 139103053766813) (lf 100065759117336) (lf 133603213615283))))) (node (node (node (node (lf 1138823) (lf 6863008549520194945170) (lf 139103322218653) (lf 10201251864)) (node (lf 1812127763) (lf 1414163272303001626) (lf 1941613) (lf 13087719478)) (node (lf 120409073901723) (lf 1679561) (lf 16980599003) (lf 126458467762266)) (node (lf 10773348927599370633250) (lf 14832804051) (lf 3342663) (lf 10773348927599370633250))) (node (node (lf 11208417415) (lf 16443220149) (lf 123709958095064) (lf 10469687324)) (node (lf 99516071190675) (lf 35738222026797) (lf 7584161841) (lf 119859250413626)) (node (lf 122606352326807) (lf 598025) (lf 1139548161054703836) (lf 16242221170)) (node (lf 12282290311) (lf 53332287348761) (lf 3440993) (lf 12282290311))) (node (node (lf 11476885643) (lf 1515577) (lf 2007269) (lf 1294422)) (node (lf 819738705199775878) (lf 139100906021021) (lf 1126034063570387122) (lf 133053792796736)) (node (lf 53328528744465) (lf 630797) (lf 3522841) (lf 138555109113976)) (node (lf 12550758539) (lf 1558296054712647754) (lf 3424633) (lf 12550758539))) (node (node (lf 1187983) (lf 136901614297257) (lf 132506789404873) (lf 1597603)) (node (lf 7969822190145161576584) (lf 106115490054304) (lf 9298276040563618513076) (lf 16241279043)) (node (lf 123705863938193) (lf 7584096273) (lf 3359035) (lf 123705863938193)) (node (lf 11409866894) (lf 53332555816989) (lf 102264245534736) (lf 11409866894)))) (node (node (node (lf 1204363) (lf 8929061901273685835922) (lf 9298167940976811344028) (lf 10201415704)) (node (lf 10134659219) (lf 138001394393267) (lf 139104396091597) (lf 12214640694)) (node (lf 8043618171440365453450) (lf 1876173) (lf 16846119099) (lf 138553095848026)) (node (lf 1482921) (lf 16443449557) (lf 3359063) (lf 1482921))) (node (node (lf 1122313) (lf 1396146674501828630) (lf 123709823844512) (lf 10469851164)) (node (lf 1237015) (lf 68723570860061) (lf 1974508) (lf 131953878499386)) (node (lf 999887088878043286) (lf 14564270217) (lf 1139544861982818492) (lf 15435907174)) (node (lf 3825606697) (lf 66526963769369) (lf 3162467) (lf 3825606697))) (node (node (lf 86321394720907) (lf 66524816023607) (lf 128108608643271) (lf 1876126)) (node (lf 84628054252200188107210772) (lf 139101174472877) (lf 68727597867123) (lf 1597526)) (node (lf 88521357631633) (lf 15906611405) (lf 3195173) (lf 88521357631633)) (node (lf 3288702989) (lf 122610379350227) (lf 3219847) (lf 3288702989))) (node (node (lf 10671480967) (lf 136901614280857) (lf 136905372803273) (lf 15436374118)) (node (lf 87421711769747) (lf 581699) (lf 2039929) (lf 16912449603)) (node (lf 123708011454609) (lf 63228026216531) (lf 3522875) (lf 123708011454609)) (node (lf 32439284441139) (lf 123709890978005) (lf 123154966773776) (lf 32439284441139)))) (node (node (node (lf 1597587) (lf 7852171285) (lf 15101321375) (lf 138548666662936)) (node (lf 12013723795) (lf 138001260044443) (lf 1080994217999302828) (lf 131953610063926)) (node (lf 121506572230797) (lf 12027736542807803314182) (lf 1711436585663037532) (lf 131956428636256)) (node (lf 1876149) (lf 1540279456911474758) (lf 3539287) (lf 1876149))) (node (node (lf 900812294115631238) (lf 101717107957911) (lf 1089996469384528034) (lf 138548935098396)) (node (lf 100615582834835) (lf 106115557187765) (lf 1666395641519816786) (lf 13087801408)) (node (lf 1318945) (lf 12175328511995280900106) (lf 3187075) (lf 138553901154406)) (node (lf 15637749927) (lf 123709622395033) (lf 3285391) (lf 15637749927))) (node (node (lf 918828891648401546) (lf 66524816023577) (lf 127558852821190) (lf 16241639538)) (node (lf 101715094462601) (lf 9298010295745849426076) (lf 136905641320661) (lf 15033983072)) (node (lf 106113677910169) (lf 14966907023) (lf 3326251) (lf 106113677910169)) (node (lf 15906218155) (lf 120410684874907) (lf 3441021) (lf 15906218155))) (node (node (lf 3288473609) (lf 7084382990303170461848) (lf 9150666052578913616040) (lf 16241680498)) (node (lf 102814874558611) (lf 1630403) (lf 1693419987324829752) (lf 1876054)) (node (lf 319523) (lf 133605361344659) (lf 3440961) (lf 319523)) (node (lf 102816619602099) (lf 139103053766869) (lf 85772107743256) (lf 102816619602099)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 1843297) (lf 102265050841116)) (node (lf 14161436819) (lf 1126003273486385306) (lf 876647) (lf 105565599039546)) (node (lf 8117414157133615939724) (lf 598087) (lf 139105067245805) (lf 868453)) (node (lf 12282306727) (lf 1777753) (lf 3539291) (lf 12282306727))) (node (node (lf 5033385995) (lf 101167352135846) (lf 958565) (lf 12483543098)) (node (lf 100615985488019) (lf 103916399665309) (lf 134706483716275) (lf 15369502784)) (node (lf 35736342732817) (lf 981896882577490058) (lf 3514795) (lf 16912449642)) (node (lf 10994736873683535806474) (lf 1117015867454554264) (lf 3539315) (lf 10994736873683535806474))) (node (node (lf 87420906365063) (lf 106115288719529) (lf 1908841) (lf 12482723875)) (node (lf 6789122479188201341064) (lf 1441187618913386528) (lf 134706483601589) (lf 868419)) (node (lf 123708011454623) (lf 14899789966) (lf 3408183) (lf 123708011454623)) (node (lf 11476983951) (lf 1810525) (lf 85771570872336) (lf 11476983951))) (node (node (lf 87970662170764) (lf 9150449853405299277976) (lf 59930564976683) (lf 16912769148)) (node (lf 102815008776339) (lf 630857) (lf 136905574121656) (lf 16241279062)) (node (lf 1368227) (lf 6241820755) (lf 3178821) (lf 1368227)) (node (lf 102816619585683) (lf 139103322218709) (lf 102264782405656) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 8929061901273753084066) (lf 139103053717661) (lf 119856968712216)) (node (lf 5570224147) (lf 1414163272302936090) (lf 68727060930667) (lf 12214517814)) (node (lf 120409073868947) (lf 1745097) (lf 16980598971) (lf 14630600794)) (node (lf 1417379) (lf 16443416787) (lf 3342667) (lf 1417379))) (node (node (lf 13355901063) (lf 9002857885867424759956) (lf 1013431976714764448) (lf 119857237147676)) (node (lf 99516339626131) (lf 35738222026781) (lf 925745) (lf 123157785346106)) (node (lf 122606352326799) (lf 14564270279) (lf 1139548161054703804) (lf 16643981413)) (node (lf 15503646887) (lf 66526426882121) (lf 3490145) (lf 15503646887))) (node (node (lf 13624369291) (lf 35737953558581) (lf 1892455) (lf 14631026778)) (node (lf 819742003801809030) (lf 106115557138589) (lf 1099011914909499570) (lf 136352327729216)) (node (lf 53330676293657) (lf 7315628109) (lf 3391773) (lf 53330676293657)) (node (lf 837764100167843978) (lf 1558296054712647706) (lf 3449251) (lf 837764100167843978))) (node (node (lf 10671480971) (lf 136901614297241) (lf 132506789404841) (lf 1335382)) (node (lf 1269787) (lf 12953551008) (lf 9150688575524852891828) (lf 16241942642)) (node (lf 106113677861009) (lf 1513271053890715720) (lf 3391803) (lf 106113677861009)) (node (lf 35737416605713) (lf 68725718605853) (lf 105562780467216) (lf 35737416605713)))) (node (node (node (lf 1335435) (lf 1482805) (lf 9298167940976811278492) (lf 131951596797976)) (node (lf 10403094675) (lf 138001394393259) (lf 139104396091565) (lf 15369420854)) (node (lf 85837127663781805736280084) (lf 1876181) (lf 1135045111048782010) (lf 15369764960)) (node (lf 1876137) (lf 14564368533) (lf 3408215) (lf 1876137))) (node (node (lf 84122371432583) (lf 1396146674501730326) (lf 63229100089443) (lf 131951865233436)) (node (lf 47832447000599) (lf 68723839311925) (lf 1974504) (lf 136351925076026)) (node (lf 999887088878043278) (lf 15638012041) (lf 2056415) (lf 131956831289446)) (node (lf 7046832169) (lf 136904298930389) (lf 3260771) (lf 7046832169))) (node (node (lf 95118293082253) (lf 66524279136281) (lf 128108608643239) (lf 15436333158)) (node (lf 84628054252200188107210760) (lf 139101174472861) (lf 112434528969722038816768052) (lf 14630469699)) (node (lf 106113677910173) (lf 14832738445) (lf 3309861) (lf 106113677910173)) (node (lf 7315267629) (lf 121510733439131) (lf 3375485) (lf 7315267629))) (node (node (lf 10671480967) (lf 106115288604825) (lf 136905372803241) (lf 1335402)) (node (lf 87421711769739) (lf 614467) (lf 1693419988130267224) (lf 16913031292)) (node (lf 8264866511433774596240) (lf 102158438020455122562727954) (lf 3350935) (lf 8264866511433774596240)) (node (lf 63225878470707) (lf 123709890977997) (lf 9664544784) (lf 63225878470707)))) (node (node (node (lf 873787397950750854) (lf 12416622771) (lf 1827035) (lf 10604478492)) (node (lf 14161207443) (lf 846779546229620890) (lf 1135037413527748780) (lf 133053121708086)) (node (lf 6936696433977169445004) (lf 15503794375) (lf 1711436585663037500) (lf 136354475212896)) (node (lf 1026919682631073954) (lf 1540279456911474710) (lf 3359067) (lf 1026919682631073954))) (node (node (lf 900812294652502150) (lf 101717107859607) (lf 827491) (lf 1294371)) (node (lf 87421443301511) (lf 106115557187757) (lf 1666395641519816754) (lf 12885606464)) (node (lf 18143888220177) (lf 14698520779) (lf 3326211) (lf 16107044970)) (node (lf 12416524425) (lf 136904298930329) (lf 3359091) (lf 12416524425))) (node (node (lf 918828892453707914) (lf 106115288719541) (lf 127558852821158) (lf 16644292728)) (node (lf 119309428007061) (lf 1581121) (lf 136905641320629) (lf 1876163)) (node (lf 123705863954585) (lf 14899822790) (lf 3162419) (lf 123705863954585)) (node (lf 12684992653) (lf 138003407790235) (lf 3539325) (lf 12684992653))) (node (node (lf 720655664502898824) (lf 9150449853405433594008) (lf 7315742795) (lf 16643981347)) (node (lf 120407060603027) (lf 1663171) (lf 136905641238745) (lf 15435874390)) (node (lf 352291) (lf 981901281160872082) (lf 3506497) (lf 352291)) (node (lf 133602945179827) (lf 121510733455517) (lf 10604445720) (lf 133602945179827)))) (node (node (node (lf 10134610055) (lf 12685090997) (lf 6510321753) (lf 105563585773596)) (node (lf 7748434236364146507923) (lf 1126002723126591642) (lf 1974385) (lf 12482797626)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 139105067180253) (lf 1876074)) (node (lf 11342766215) (lf 53332287348821) (lf 3318163) (lf 11342766215))) (node (node (lf 10403045515) (lf 101167352135830) (lf 1876195) (lf 12886196288)) (node (lf 100615985488007) (lf 139100906021045) (lf 138005018599603) (lf 126456722931776)) (node (lf 53328528777233) (lf 1679437) (lf 3547567) (lf 133057014022256)) (node (lf 12550774955) (lf 1117012018828214424) (lf 3309941) (lf 12550774955))) (node (node (lf 9731956871) (lf 106115288719513) (lf 66528037642343) (lf 12483584058)) (node (lf 7969714099905612644488) (lf 1441187618644951072) (lf 139104933028021) (lf 1597546)) (node (lf 106113677893785) (lf 122059348295822) (lf 3424567) (lf 106113677893785)) (node (lf 1392806) (lf 53332555817045) (lf 10604380176) (lf 1392806))) (node (node (lf 87970662170760) (lf 1531963) (lf 7181459531) (lf 102266795671606)) (node (lf 120407194820755) (lf 11953940565911115726914) (lf 136905573990584) (lf 16643981398)) (node (lf 1400995) (lf 5973385237) (lf 3195205) (lf 1400995)) (node (lf 133603213631667) (lf 123709890928797) (lf 105563317338136) (lf 133603213631667))))) (node (node (node (node (lf 1335431) (lf 8929043885775664726162) (lf 139103053652125) (lf 123155503644696)) (node (lf 3422773267) (lf 1414162721943142426) (lf 68726792478765) (lf 119858981978166)) (node (lf 120409073868939) (lf 1876169) (lf 16846315739) (lf 131956025983066)) (node (lf 1482915) (lf 14295916693) (lf 3211601) (lf 1482915))) (node (node (lf 13356032135) (lf 1499191) (lf 123709958095008) (lf 123155772080156)) (node (lf 99516339658901) (lf 68723839311931) (lf 16175169768) (lf 126456320278586)) (node (lf 122606218076311) (lf 15638012103) (lf 1139548161054572732) (lf 16644874360)) (node (lf 15503515783) (lf 48934106505241) (lf 3514795) (lf 15503515783))) (node (node (lf 13624500363) (lf 35737953558569) (lf 7047274535) (lf 15033679968)) (node (lf 819742003734659206) (lf 139101174472885) (lf 1126033512673722546) (lf 138551351017536)) (node (lf 53330676293649) (lf 14832738507) (lf 3522845) (lf 53330676293649)) (node (lf 1417261) (lf 1558296054712582170) (lf 3506553) (lf 1417261))) (node (node (lf 10671480971) (lf 106115288703129) (lf 136904835915977) (lf 15033720928)) (node (lf 32437539397643) (lf 12953518240) (lf 9298262528114529304756) (lf 16643981379)) (node (lf 123705863905425) (lf 1728595) (lf 3440955) (lf 123705863905425)) (node (lf 62126769446929) (lf 53332555702301) (lf 13087408144) (lf 62126769446929)))) (node (node (node (lf 1597579) (lf 3825639475) (lf 15101321435) (lf 133051108442136)) (node (lf 12013707411) (lf 138001394393243) (lf 132507057627309) (lf 126456051843126)) (node (lf 85837127663781805736280076) (lf 1026937276964864194) (lf 2072701) (lf 126458870415456)) (node (lf 1482925) (lf 16443482325) (lf 3424599) (lf 1482925))) (node (node (lf 92919001391241) (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 133051376877596)) (node (lf 47832446984199) (lf 68723839311917) (lf 1990771) (lf 138550948364346)) (node (lf 999887088878010510) (lf 1044953874296258696) (lf 2048222) (lf 133056342933606)) (node (lf 7046766601) (lf 123709622493337) (lf 3211625) (lf 7046766601))) (node (node (lf 112710479126669) (lf 35737953542169) (lf 128108608413863) (lf 1294442)) (node (lf 101715631349911) (lf 139100905971869) (lf 112434676543674628493180980) (lf 14631329882)) (node (lf 123705863954589) (lf 15906480269) (lf 3326245) (lf 123705863954589)) (node (lf 12684992683) (lf 138003542139083) (lf 3391869) (lf 12684992683))) (node (node (lf 1171591) (lf 136902151184553) (lf 8855486620552901755048) (lf 16107044899)) (node (lf 102815008792731) (lf 680003) (lf 1693419988130267192) (lf 14630469718)) (node (lf 8265006124671624773776) (lf 120410819158163) (lf 3375425) (lf 8265006124671624773776)) (node (lf 92484965266054652776169490) (lf 139103322218715) (lf 131951059927056) (lf 92484965266054652776169490)))) (node (node (node (lf 2617319431) (lf 12685058227) (lf 14967070879) (lf 10940022812)) (node (lf 12013756563) (lf 1126003273486450858) (lf 925803) (lf 136351656640566)) (node (lf 8117288054694580748428) (lf 15503777927) (lf 1711436585662906428) (lf 138553498501216)) (node (lf 1368103) (lf 1540279456911376406) (lf 3391835) (lf 1368103))) (node (node (lf 2885787659) (lf 100617327796375) (lf 860261) (lf 1335454)) (node (lf 100615985504407) (lf 106115557187741) (lf 1666395641519685682) (lf 119859653066816)) (node (lf 35736342732825) (lf 13758980235) (lf 3350935) (lf 16241279082)) (node (lf 15637881001) (lf 1117015867454554312) (lf 3391859) (lf 15637881001))) (node (node (lf 87420906365067) (lf 101717107974297) (lf 127558852591782) (lf 16912728188)) (node (lf 101715631349897) (lf 1441187618913452080) (lf 139104664576213) (lf 15435874371)) (node (lf 106113677910161) (lf 13557612686) (lf 3277107) (lf 106113677910161)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 3383707) (lf 15906349229))) (node (node (lf 720655664502898824) (lf 9150418326558640242840) (lf 7315742763) (lf 16644333688)) (node (lf 102814874558603) (lf 1728707) (lf 136905641107641) (lf 868438)) (node (lf 417827) (lf 1089987672217763986) (lf 3522881) (lf 417827)) (node (lf 102816485367955) (lf 139103053766861) (lf 10939990040) (lf 102816485367955)))) (node (node (node (lf 11208351879) (lf 12416622741) (lf 1585320401323098144) (lf 10469531676)) (node (lf 1220629) (lf 1548349) (lf 925805) (lf 13087752250)) (node (lf 88521357615247) (lf 729161) (lf 139104664527037) (lf 16107044965)) (node (lf 15503532199) (lf 53332287348809) (lf 3375457) (lf 15503532199))) (node (node (lf 11476787339) (lf 101167352037526) (lf 1908965) (lf 1294403)) (node (lf 711652314142883974) (lf 103916399599773) (lf 1126034063570518226) (lf 12885770304)) (node (lf 53330676293661) (lf 761933) (lf 3383707) (lf 136355548954736)) (node (lf 11611234443) (lf 1117015867454455960) (lf 3375481) (lf 11611234443))) (node (node (lf 10671497359) (lf 136902151184567) (lf 108807456308923179341512744) (lf 12886237248)) (node (lf 7969822190145161576596) (lf 106115557171361) (lf 139104664330421) (lf 16107044931)) (node (lf 123705863938201) (lf 6510190609) (lf 3506487) (lf 123705863938201)) (node (lf 1392782) (lf 53332555817037) (lf 10939924496) (lf 1392782))) (node (node (lf 87970662154376) (lf 33539064487963) (lf 7181459499) (lf 105565330604086)) (node (lf 102815008776331) (lf 1679555) (lf 136904768684216) (lf 16912449622)) (node (lf 1466531) (lf 7852499029) (lf 3293509) (lf 1466531)) (node (lf 133602945163411) (lf 139103322218701) (lf 10201096216) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd623a2c03f06b1 0x14f42bb474780c6 0x1d262e285c28aef 0x17142d1474b8ae6) (w 0x16fa2e1c5c30e9b 0x175c2b1474f8bae 0x19441b185dc8ac7 0x15fc2ce854c8ea3)) (q (w 0x1d3c2ac454d8306 0x171e29d85c68e9f 0x18b23a9c03d06b1 0x18b23aac70707c6) (w 0xc441ad4757854a 0x1d6e03881e08eb3 0x1cb624b849b0e59 0x1d760bf82010029))) (q (q (w 0x15523afc159025d 0x60c0f885490b92 0x1526125822883e3 0x1556193844f08e1) (w 0x80a3b0c22109d1 0x158c2b74763842a 0x104c0ad812e8ecb 0x1da620784268ecf)) (q (w 0x6523b5c1a508a9 0xecc214476d84ce 0x173c2e885a08edf 0x1dce038812c8ee3) (w 0x1dd636586650029 0x169229fc53f0b99 0x1dde2ba85a58b4e 0x15c229cc5390ab9)))) (q (q (q (w 0x16522aec5cf0ba2 0x1de62cf85958bae 0x15923bdc53b0ad1 0x1dec2cc45658ba2) (w 0x1df62ca85cc8ef7 0x1bb633d86ed0029 0x197e359865f0029 0x199e33386d30029)) (q (w 0x3b434f865d0029 0xffc213465d81d6 0x10a41d983af061e 0xfec18746d38822) (w 0xb2c17243fb87fe 0x1db6136876c8eff 0x523c0c1a503b9 0x1562334c30f0cd2))) (q (q (w 0x171c27845598bae 0x1e0e3a584f08b8f 0x8b43c2c5590add 0x14ee29d855e8f0f) (w 0x1e2622084430a45 0x162a2e2c5c50b1d 0x1e2e2df858b8bae 0x196634186590029)) (q (w 0x77a2e3c5c70b21 0x92c37e478d837e 0x9023c7c6b50d0a 0xfdc1874791834a) (w 0x1a141d086968f27 0x162c2cf47958d12 0x173e2e885ce8f2f 0x1a2435c824b0e29))))) (q (q (q (q (w 0x1e6e033812c8f33 0x19ec3b6479d81fe 0x1e7e15a82b90e52 0x6523d0c07103bd) (w 0xbf2332c6f30cca 0x5fc14b47a38af6 0x110c29247a582fa 0x1e943b687a78882)) (q (w 0x19ec0ca476d8a0a 0x9b43b6867b8e52 0x14dc2a7476d84ce 0x8442a645378306) (w 0x1a40f1421185fa 0x2c4095454d8386 0x13f23d2c0fb0a9f 0x141429747a989a2))) (q (q (w 0x1eb615a82e08f57 0xa623d7c4430981 0x10c14b47b18572 0x1ddc16d47b38532) (w 0x1ede033865e8f6b 0x3fc3dcc0650261 0x1c420c81308f77 0x1efe2b2855a8f7b)) (q (w 0x13023e0c22f0506 0x140c29747c389a2 0x1f1e208852e8f8b 0x16343e4c5d10b2d) (w 0x1f361b583c48f97 0x1f3e37c84610de9 0x19123e8c48b0955 0x115a3e9c65306d6)))) (q (q (q (w 0xb9a3eac19f08ca 0x1f6612e87d782d2 0x193a3edc2f30631 0x115a3eec651092e) (w 0x6940f147df834a 0xd6418c80470fc3 0x18ca3f1c06906b6 0x78a3f2c2a7054a)) (q (w 0x153400a47e78386 0x1f4a3f4c6410c76 0x11623e9c50b0a12 0x7723f5c2f305f2) (w 0x86405447ed83a6 0x10f422184be8fdf 0x1fce0e181de8fe3 0x6cc25647f580d2))) (q (q (w 0x126c24c87348fef 0x1fee0cd81e08ff3 0x1ff621f844309f5 0x1c023ffc3290959) (w 0x2006313871707ca 0xd6a197c463065d 0x116c2564803862e 0x9d2403c4f3100b)) (q (w 0x9da13ac2790316 0x16d213cc189031e 0x6dc25645d78bae 0xbcc17a83549013) (w 0x20362ae82d89017 0x17442ad480f8a2e 0x16d2409c5b71023 0x874169453f8a7e)))))) (q (q (q (q (q (w 0x20561b186f88b6b 0xd6a40bc4410929 0x87414c4819804a 0x173c2e0481b842a) (w 0x14c240ec4ef0a26 0x132c32a481f8b92 0x16de2e885b69043 0xca411c38d0151)) (q (w 0x92c35f48258656 0x208432b48278e72 0x20a623684ac9043 0x14c629985310001) (w 0xd6a299c33906b1 0x132c25b482b804e 0xa043df822e896f 0x20be3a784f2905b))) (q (q (w 0x92c3084831845a 0xb4c17048338492 0x15aa41ac1890316 0x132c28b453d8a7a) (w 0x20de03883588ad7 0x4ba41cc5630b99 0x54c303483b80da 0x1c541138799049a)) (q (w 0x65c0dc81e2907b 0x132414f8526907f 0x1efe3df82289083 0x17a2421c24b0c79) (w 0x92c3744845902a 0xd8c2f448478d66 0xfce1f987929093 0x1e1616c87850455)))) (q (q (q (w 0xa0a3c9c1cf03bd 0x54c301484b83da 0x2136113878f049a 0xd6a427c25b05c1) (w 0xe3c2944851862a 0x16262e4858890a7 0x194242ac2b90a4d 0x9343624857895a)) (q (w 0x1b4011813090b3 0xf4e1e9813090b7 0x187242ec3ed061d 0xe24187485f8556) (w 0x1ede03687b690c3 0x165a1d8c3b1061d 0x120c25545979022 0x13fc11084e69023))) (q (q (w 0xfac42e486389f2 0x2196285852e90bb 0x132c433c3a909e1 0x21ae038835c90d3) (w 0x17de30085f70029 0x1806173821d05c9 0xbf4000881f0af5 0x207e02b812c8af7)) (q (w 0x10a2436c15b084d 0x21be1818309077a 0x1d9e09680910ecd 0xa0a438c1fd0539) (w 0x3a431148738a7a 0x56409648758dde 0x10f4218487780ae 0x1ed63da841e8863))))) (q (q (q (q (w 0x102e20583090819 0x12fa206c1fd0481 0x5543d24879871e 0x6dc27e487b8826) (w 0xd1c1eb487d89f2 0x7f426343d987b2 0x165c115487f8a12 0x165e1b581ed078a)) (q (w 0xb62440c2b105b1 0xd2c24a47838f06 0x220e0818298892b 0x12b2442c41106a9) (w 0x574171488788c2 0xecc1d7830e9113 0x222e1298806875f 0x14ba1d6c3ad0761))) (q (q (w 0x140429143b18a12 0x223e1f083c6911b 0x107a3a9c0450ea5 0x16e2448c3c50ef2) (w 0x224e2cc84b30b4e 0xccc29a856d0b09 0x54409748958002 0x2266078812c912f)) (q (w 0x8aa29dc53b0b21 0x1d3420f489b83d2 0x119422a458f8b1e 0xb34171474d8342) (w 0x16062c082fc913b 0x16422aec55d0a31 0x59c21445918b4e 0x16a42bb8880913f)))) (q (q (q (w 0x15862bc85609143 0x861ac802106a9 0xa0a451c26509f9 0x6dc17348a58556) (w 0x22a61cd8422914f 0xc661aa80210631 0x133c2bf859d0b79 0x68422a44cf85fa)) (q (w 0x22b618b84589157 0x2232457c46109f1 0x6cc237488d89a2 0x15fe2bf82fc88df) (w 0x12fc263821b09d1 0x22ce20a852e9163 0x107a2ccc5a70b31 0xe2421448a19142))) (q (q (w 0x104421148b5884e 0x22e623084a6916f 0x13f245dc4190a5d 0x23c3f748bd84be) (w 0x10c60c084308fdf 0x1382104c17f0411 0xbdc1ba44e18886 0x139622184e486eb)) (q (w 0x10ca273c44309cd 0x5fc10344338302 0x7160be81c4840f 0xde21bbc2f706ed) (w 0x5ec0d4437985ee 0x82e0bf820a8353 0x138a2aac43f0aa9 0x5fc10244e38886))))))) (q (q (q (q (q (q (w 0x80e0bf8202840b 0x13a23b0c4430ec1 0xbd419d44e98886 0x124e22084928677) (w 0x1242239c43f08e5 0x10fc23844918882 0x1d8e0bf876288e3 0x21aa45fc419106d)) (q (w 0x5d40dd486b8832 0x6ee21b845e82eb 0x1332199c2ed0665 0x5dc0f7445f8876) (w 0x10e621c848883df 0x6621b6c2ef06d9 0xbac189419982e6 0x5e60bc842e8627))) (q (q (w 0x216a197c315065d 0x104c43b442f8832 0x13363cf876c8913 0x1bf23b6c4110851) (w 0x5dc0f8479f909a 0x7c6176889482ef 0x1f8a3f4c6370fd1 0x104c21347e3801e)) (q (w 0x629a8000909b 0xbf20c1c54b0305 0x17442a242fd8afa 0x15062d385408a6b) (w 0x151a2a1c5790a85 0x17242d545458af2 0x152e2e485508a8f 0xbf20c1c5cb0305)))) (q (q (q (w 0x16cc2d642fd8b96 0x15e62ce857e8aa3 0x22a9c56d0aa5 0x5ec00a40018ada) (w 0x61e0c3801482f7 0x520c0c1810029 0x5fc00a417d82fa 0x6160c2801482ff)) (q (w 0x522b6c6610029 0x19ac00a457d8c6e 0x167633980148aff 0x522d3c6710029) (w 0x19dc00a45ab8c2e 0x16ce33680148b5b 0x65200ac5df0029 0x340ca4007800e))) (q (q (w 0x460088194801b 0x5e20cac6630329 0x10c20bcc43505e2 0x10f4219443185f2) (w 0x15560d985548867 0x15b20c0c2f90301 0x1b540ca456d85d2 0x15f6320857c832b)) (q (w 0x16722bfc6d90afd 0x1b842d3459d8dca 0x16ae31085aa8b4f 0x16ca2d6c6e90b59) (w 0x179c00a45b38dba 0x172600187e2802b 0x205c0c484710959 0x22922e8c4ab0b97))))) (q (q (q (q (w 0x140429745df81d2 0x34003817e8bcf 0x188615282d88c2f 0xe5231bc34b0955) (w 0x21e2330c4f10f16 0xe1426346638706 0x10419d466b8982 0xf1a336c35b06aa)) (q (w 0xf9407485190efa 0xb2417246718556 0x19de1d4888a8ce7 0xdd236ac09506e9) (w 0x58c21346d98136 0x1d2c27946dd8802 0xd9c26146e185ba 0x116c0cb84568dcb))) (q (q (w 0x1408546e98622 0x1d2e283852e8217 0x19823bec77d0789 0x1df428b4661815a) (w 0x144a3bec2ab01d2 0x173c1e184b308f2 0x177c25883c488f3 0x2b41ca45138a2e)) (q (w 0x216e00f817a8fc7 0x109a330c24d0cc1 0x210427848778822 0x162c2bb85bf05b2) (w 0x16bc0dd48418b26 0x112425941838306 0x16be02d812e8377 0x12c611584b109e1)))) (q (q (q (w 0xb923bec3e50ef9 0x3a42894879856a 0x88c272451387ca 0x224e44983c2912b) (w 0x225629188950a51 0x229622d819708a9 0x101e2028407061d 0xdb2460c2cd05c9)) (q (w 0x2161c98397010a 0x107a0b0c16105c9 0x107a1b6c5170ee2 0x1152461c2d90eee) (w 0x81a462c459064e 0xa7414d88c7842e 0x232e07b829a9193 0x12b2466c0970479))) (q (q (w 0x97c17048cf88c6 0x234e3b8851891a3 0x114a46ac46b061d 0x9c4173446788ce) (w 0x22bc1c7886291af 0xa9c16c486388c2 0x236e07a83d691b3 0x81a46ec2a705b5)) (q (w 0x237e14b829b012e 0x13f2470c1fb0481 0x149a471c4d504b2 0x7f414c48e583ae) (w 0x13540fc84c291cf 0x23ae026807491d3 0x1b6625f86d90981 0x4b2289c2ab0a25)))))) (q (q (q (q (q (w 0x4b2476c0610296 0xc9418c48ef80c2 0xbec189431986aa 0x20c00081f10b06) (w 0xf0c1e280190076 0x1f8a000c3950726 0x24c14c40198746 0x61b580008077)) (q (w 0x1022041c5c3083d 0x83c0bb41f1860a 0x83e12f82e282ef 0xbee2bc85bd08bd) (w 0xf5a189c34710c1 0x12fa22fc4c3012e 0x11ac256457989a6 0xc0c18483b68b07))) (q (q (w 0x170e022812c8b7b 0xd242e5435d86ba 0x1f8e24784aa8b97 0x218625581d705c9) (w 0xb922e5c5cb0955 0x80414e48f1829a 0x19b419384ac91e7 0x247ac3030a0e)) (q (w 0x107c2cf858b0b2a 0x23de0f484b88003 0x1e1615381ed0f09 0xdce283837311b5) (w 0x225246dc5910b71 0x119a44ac3090916 0x140c4594467862a 0x23ee184849291f3)))) (q (q (q (w 0xe4a47ec36b0729 0x132c3c148ff86d6 0x240e3ae82989203 0xe62482c0bb0255) (w 0xa12483c3c30f96 0x136429349098ef6 0xc3c1a584a69217 0x165e0568596921b)) (q (w 0x139a487c26f09fd 0x244e27d89118716 0xdb248ac3e906d9 0x4ba48bc3e9027a) (w 0x3a41e2491980c2 0xd0c1be82109237 0x43c08681ab0396 0x84607586588397))) (q (q (w 0x4aa1a1c3e91141 0x94c34b437d829e 0x2476021817c9143 0x84248fc1b903bd) (w 0x157446e421181da 0xeac12988c28abb 0x94415682d89243 0x248e03181de855b)) (q (w 0xff620083fd061d 0x93c16c49258846 0x85c14e424f8542 0x3432c42a18536) (w 0x12ca493c68d0022 0x12b434949298996 0x1a42495c691092e 0x1a3a496c693092e))))) (q (q (q (q (w 0x125c24d8693119e 0xaac48b492f8d22 0x7640eb811d0c32 0x1a6440b867d0996) (w 0xe34281850b07aa 0xd24187866d0712 0xe6c34684ab0a5e 0x18c2f08355125e)) (q (w 0x24ac230869706b6 0x126c34784970d26 0x1a2434186950d22 0x2740c782048d2b) (w 0x142c1ea80c5102e 0xebc1c683810a06 0x14bc1a4830f0cda 0x1a3434186950956))) (q (q (w 0x1c424b8693125e 0xd54020806f0cb2 0x117a04ec69106b6 0xe2c1c0866d0a0e) (w 0x12aa102c3090712 0x814187838d8692 0x1040378659013a 0x1a34341835506b6)) (q (w 0x1a4424b8693125e 0x2761a483568083 0x2242102c04703bd 0x106431c445f87c6) (w 0x249a020c0410d2b 0xe0425f4917800e 0x1740f049278716 0x3f405881309257)))) (q (q (q (w 0x24c620a8358925f 0xe041ba493380d2 0x24de10b8526926b 0x18e249cc4770a29) (w 0x113c0f0493b917e 0x10449d8351095a 0x126c34784970d26 0x16fc33b40418d22)) (q (w 0x24ee0a7812c8cef 0xd6a49ec41301de 0xf6c20f493f80e2 0x1b561c086d49283) (w 0x1de620f87790785 0xefa4a1c1f9052d 0x245a1ddc3bb060a 0x9b417343bf8d1a))) (q (q (w 0x251613382e2922f 0x80414c4947858a 0x252e02084289293 0xb0c4a6c0f30231) (w 0x254616282e2929f 0xefa4a9c06303c1 0x25324aac2c9058a 0x6cc0d4494d814a)) (q (w 0x25660ab82e692af 0xa5a4adc19f03b9 0x14a4aec29b012e 0x257e08b811903aa) (w 0x2586133826d077d 0xf5a4b1c13d0c29 0x20c21f9c50307e6 0x114c22c845b032e)))))))) (q (q (q (q (q (q (q (w 0x1e1e3c382dc92cb 0x80a4b3c09302fd 0x25a626384bf0436 0x78a4b5c1a5047d) (w 0x21aa4b6c17d02f6 0xd624b7c2f305ea 0x9243c34205840a 0xd76033835c8f0f)) (q (w 0x4b23dfc7bf0505 0x1ff439349718202 0x25d60f6822892e7 0x4c24bbc4a70e41) (w 0x1dd24bcc0fd012a 0x30a4bdc0bd0176 0x21224bec0030016 0x2f44b3484982ae))) (q (q (w 0xd6a4bfc23f0476 0x11524c0c4ad064e 0xaa4140498388c2 0x1b440141eb83d6) (w 0xbf42c3836480db 0xbf618a83fa8553 0x1f6a1b2c3270fb5 0x3b40964587864a)) (q (w 0x26161f4841e9007 0x1c8c00680070b39 0x40c285829c8b3b 0x261e05a883a8207) (w 0x7724c4c0fd0a9d 0x34003817d02f6 0x216a4c6c1951317 0x216e0ef81dd007a)))) (q (q (q (w 0x81a4c7c36b1121 0x264614d82950a12 0x216a41dc4191075 0x444c6499392ba) (w 0x264e4c9829a931b 0x192c4c68995837a 0x342be49978c82 0x192c008864b000e)) (q (w 0x2c407d81309333 0x26760e984aa9337 0x13c23bec4cb0ef9 0x73c14c499f8106) (w 0x87414b49a1853a 0x26960d881dc9347 0x237a2d7c1510b5d 0xe0c1ba49a78582))) (q (q (w 0x214e42984e49353 0x268a4d5c48d0955 0x214c27149a3842a 0xf841f1863290a7) (w 0x104c0aa812e935b 0x1a941f1861a935f 0x17c03280149363 0x1ac09849b380d6)) (q (w 0x26de1b18734936b 0x1c2a4a4c5091291 0x1c2e4d6862507d2 0x264614a80931321) (w 0x36a2c7c58f11f9 0x78a411c0e31046 0x124a4d6c52f0526 0xbc03e44938696))))) (q (q (q (q (w 0xd3402949b980c6 0xd3626486e480a7 0xb9a372c70b1001 0x264261470b84de) (w 0x149a400c9490a12 0xf344d444938926 0x26f60d381e09377 0x26644dfc19d1255)) (q (w 0x19040de81c302fa 0x17402c817a9383 0x19044e081df03ba 0x142421984549383) (w 0x7401181e09387 0x8ec4e3c967138b 0x69432649c9847e 0xca423749cb8936))) (q (q (w 0x13fa194c4fb09fa 0x139c1c5830508de 0x4cc214446f8652 0x78401f81c489cf) (w 0x6c40c489a5139b 0x274615c82e0939f 0x274e326849b0c9d 0x274a4eac26f13a1)) (q (w 0xf5a4ebc4ad08c2 0x149a07cc0f90a16 0xf8432249d9859e 0x19861d4866093b7) (w 0x1f0a3a3c4110e8d 0x97c11d47c38a02 0x1ab41d485fa93bb 0x1a5c1d485f893bf)))) (q (q (q (w 0x278e209842893c3 0x13fa4f2c1d70955 0xea430349e784be 0xe8c38a49e98742) (w 0x180a308c9e90c22 0xb9a4f5c6f10756 0x4040bd49ed84b6 0x27ac37e49ef81fa)) (q (w 0x14fc28a46118c22 0x1c441d1860a8a7f 0x27ce16582e093e3 0x12ac4fac1d71319) (w 0xfe01f81dc93ef 0x8224fcc9e505a5 0x82611f823b0126 0x782102c0690409))) (q (q (w 0xebc214403f807e 0x824145823a93f7 0x23f446d84b88517 0x6cc0f048db86d6) (w 0x27fe1b2835a93fb 0xd6249fc419127d 0x17b2500c3030676 0x1943f949b7936e)) (q (w 0x10fc1dc84f89407 0xc1e1838443061a 0x1612502c96f02f5 0x51c32345858aa6) (w 0xfc43b44a078bba 0x282620089fa87e3 0x27c0f484c90449 0x173c08682830a2e)))))) (q (q (q (q (q (w 0x27e15585350aca 0x1962086c4df061d 0x109a26fc0b1016a 0xbe42194a0b82b2) (w 0x125622084948867 0x18f24b0c25d12c1 0x5744a34a0d940e 0x283e0b28916928f)) (q (w 0x27aa036c41900d9 0xbd418949e993d2 0x137e05b84de8627 0x23b2497c417125d) (w 0x105c44c48ed8832 0x23ce28488f29133 0x185a4a6c2bb1299 0x105c4bc46178022))) (q (q (w 0x16be05a85ae92f3 0x23d24c4c4171311 0x10641ae48f58a5a 0x1fc63f888b086bb) (w 0xca217dc43b05f5 0x10641ad43298ffa 0x30400280c49163 0x3160ca86168183)) (q (w 0x248230bc2011001 0x13a42604801828a 0x132c2e349218cd6 0x8c09745c791fe) (w 0x1d9e209876693d7 0x263e1f180e9131d 0x255a085c0030215 0x27d2508c027089e)))) (q (q (q (w 0x27d625684ab087e 0xb82509c5a5083d 0x263450ac255058e 0xfc0e981c4942f) (w 0x9541704a1983ba 0x9544c64a1b931a 0xc0c40b4a1d84b6 0x28860cb81e0943f)) (q (w 0x288e21f84410951 0x289626483670989 0x8fa513ca190955 0x287c2384a29803a) (w 0x28ae0d28328943f 0x28b605d81ff0481 0x28be49f8a010fb5 0x11ca518c04310b5))) (q (q (w 0x1ea239c455118a 0x1d2a519c1df03a2 0x2dc0954a35882e 0x22760a6889c946f) (w 0x5ea51cc14d12a1 0x25b24bfc97f0346 0x13ea51dc0bb017a 0x17c3af4a3d8446)) (q (w 0x1bc034857c8ebf 0x20660378818947f 0x25b2520c2ab0ad5 0x442d64a438022) (w 0x29163938007001a 0x28ec3de80bb1199 0x23364b7807112fe 0x1742498c3391261))))) (q (q (q (q (w 0x13122e8c3050612 0xa2411c497f89b6 0x20e04184f28473 0x422523c80904ed) (w 0xd3c02a4a498122 0x1e603180789497 0x29360f0855506b5 0x26324fac2b313e9)) (q (w 0xa5a527c2b50566 0x12342944a518a12 0x287621e8a1c94a7 0x1c9c39184cb0e51) (w 0x1bb4265859c8e4f 0x1c00680110b5a 0x440c047278e4e 0x1ca621e8007001a))) (q (q (w 0x31252ac1a508e5 0x440bd4a5783e6 0x296e0ca800d14b3 0xbd419a83ad0845) (w 0x297e13782e094bb 0xd524f0c9e10d09 0x294218cc31905e6 0x6f40ee4a5183fa)) (q (w 0x298e282852494c3 0x108c323485390a6 0x299e1d488fc94cb 0x124e282849314c5) (w 0x141442988fb09c9 0x28a2272c2210926 0xf43c948fb803e 0x12b2514c297053a)))) (q (q (q (w 0x69411d4a1f943e 0x8fc0d08a5694d3 0xd3428b4a6b847a 0x1dc42b5434d878a) (w 0x11942564771883e 0x12b423289d294db 0xad415989990fba 0x29c6082885a94df)) (q (w 0x244627d891109fd 0x9341d480ad1061 0x29ce0d2875a9063 0x12d253ac1ed0455) (w 0xcc445f453f8a7e 0x29360388a4c94ef 0x182400680110bed 0x16ca304c609000e))) (q (q (w 0x1c74008800d000e 0x25760de895c94f3 0x29ee008800702f9 0x1a9e354849b0d4d) (w 0x262a53ec505052d 0x65427589730022 0x20a417082c70596 0x1104246898c9317)) (q (w 0x262e4c5826f04d2 0x298a53ec2b914f9 0x288c4c64a7f8572 0x2a0e0d4803e9503) (w 0x199a4c5c98b0955 0x2a160068011000e 0x562d5813d0029 0x16ae09e81390bb1))))))) (q (q (q (q (q (q (w 0x7c543c1c503bd 0x3a430a4a898006 0x1c363868a849517 0x3400880070afd) (w 0x442ce4a858e32 0x2a360ab82e48b3b 0x1c4a547c01d0255 0x191a548c711092e)) (q (w 0xed44f14a938832 0x10fc27c43b582aa 0x8c40ee49e38886 0xc043f84a95852e) (w 0x130a180c2f905ee 0x17c0ef4a9783fa 0x242648483c69533 0x2a6e37b84970df1))) (q (q (w 0x6943f64a9d891a 0x2a7e0ec807a8fdb 0x1dd20cec19d03c1 0x22b2550c12d01da) (w 0x7dc14c48ad834e 0x28a60e18a289547 0x6622a7c0eb0a9d 0x1643f941998a96)) (q (w 0x1fce03481de8a97 0x782552c7530ee9 0x68c0f04aa780de 0x21143784aa980de) (w 0x2aae23084fa908b 0x2ab637c87cf0959 0x126c37a4aaf888a 0x125c24d8aac9563)))) (q (q (q (w 0x21d2556c78f0dee 0x1ef249dc0e51276 0xa0c559c0ab01ca 0x7b42ac856314ea) (w 0x21d40a48772956b 0x29dc4474ab781ca 0x2adc14185690b32 0x188a53bc4190dde)) (q (w 0x50409d86030a9e 0x1ac03285e90eea 0x1dd255cc13300be 0x261c3014abb8086) (w 0x2c40758128957b 0x131c3358374957f 0x2b0e45d86429583 0x2440ef89c51575))) (q (q (w 0x2ac655886f69577 0x184423b8ab70509 0xf8420f8519110e 0x1be437782a70de2) (w 0x173c2b78563092e 0x2ade2ba85a50ae2 0xf2428a84511449 0x6e4240847703c6)) (q (w 0x2adc49d828506b6 0x15c42b185950b9e 0x1c437782a70ade 0xb64557878e88a3) (w 0x1ad4153849708a2 0x11ec1e344518dee 0x14b4228447b8a32 0x1bc2228cab10a0e))))) (q (q (q (q (w 0x2aec096493b884e 0x2abe55c8a25825e 0x1a8435a84510266 0x1146561852d0c86) (w 0x2ad616c8ab50add 0x2aee37d8ab7854e 0x2aea53bc2a714ed 0x2ab634286b5155a)) (q (w 0x10c1248abd0ee9 0x65c29c81e314ea 0x24414187c10ace 0x4bc09680ab01ca) (w 0x7b455681331572 0x2b0c29684510df6 0x1a1435a82a70c86 0x113425644518d42))) (q (q (w 0x173c3e4834c8acf 0x2ab61648664869b 0xb9c164826d0cc9 0x2ae60ae894705ca) (w 0x1bda2dac7930b69 0xd8c3784abb892e 0x6e40cb882c957b 0x2ab2416c1df03c2)) (q (w 0x2af42f44aad858a 0x65c05587c0957b 0xb9430089f88f83 0x2aec37c81531572) (w 0x9dc24d87ce93f3 0x74c17086f70952 0x1f3e37c8665039e 0x714227804710d5)))) (q (q (q (w 0x67c3e7818f095a 0x1bd403881df03c2 0x27e437c86f70936 0x11443e7c50f1576) (w 0x29dc35a44518c86 0x221c55849f9946a 0x27e430188010dfa 0x1be435a82a707c2)) (q (w 0x27e651a86ef1576 0x261c3b980971549 0x21d253bc41302aa 0xa0c05580e506fa) (w 0x15bc2ac85630456 0x29dc301824905b2 0x1a144fc86f10826 0x28d435a82a703d2))) (q (q (w 0x3b400d87748457 0x2ac10c812901b6 0x20b40f082030ec6 0x180c2f4805f157e) (w 0x4fc0a281470c46 0x1ad415381e90d0a 0x1144321822b0266 0x104c557401b8d42)) (q (w 0x8ac099801b0de2 0x190c35a84510d42 0x24c04b87bc8037 0x190c228801b0416) (w 0x80e10a82e08037 0x1f3c00d420b842e 0x55c55e401b8c86 0xb3c16886648457)))))) (q (q (q (q (q (w 0x11464d58a9a86fb 0x286424d819f0de9 0x11623b1c4ab0dee 0x2a6a3e7c1e106a6) (w 0x147c25547638ec6 0x255e00f8956905b 0x19924fcc19f1561 0xdf6280837d1216)) (q (w 0x2aaa48dc3e31235 0x1be437a88b90a36 0x146e37b84970936 0x1bfc228876306f9) (w 0x10643b9437d8036 0x1d8e05a883a88a3 0x20ee55f89871541 0x180c0a2884d0de1))) (q (q (w 0x1064038883a909b 0x29de321883b8292 0x16fc1b1888b0df1 0x7840cb89750ab2) (w 0x92437e861100e2 0x7121b1c6f10c06 0x25f40d488b9153a 0x79c098842f0df2)) (q (w 0x15bc14382dd01ca 0x25d42ad85590aca 0x7840dc819713f2 0xd8c0f6807103be) (w 0x1bec0a7814b0bd2 0x29dc301824906fa 0x6c37f86b50c86 0x28921b1c6a10d0a)))) (q (q (q (w 0x10641b1837d80e2 0x20ec42643638c86 0x190c35a83630266 0x6c2f386fe86c7) (w 0x1e3c28d852e9077 0x6c37f8ab50486 0xd8c31182a50c86 0x1a8437d86850d6a)) (q (w 0x1344293451b9076 0x4fc49d478f8a02 0x188c35a851b0266 0xd8e321841906c6) (w 0xd8c255851d0a5d 0xd8e54d801b0dfe 0x140c37d88751095 0x6e43d0451b8a02))) (q (q (w 0x212a426c2851077 0xd8a49dc56f0ac6 0x25d21b1c6430832 0x65c417c45b105e) (w 0x140450c84ad0df6 0x1844293852b0df2 0x54c3cf8221157a 0xb1c30082e1151a)) (q (w 0x2862295c6fd0d42 0x6c37f85230fee 0x14ac1658665105a 0x1a1400d86ff06c6) (w 0x1be4115837c8fef 0x20b60a989168457 0xd8c32187f70455 0x15a41f18a128457))))) (q (q (q (q (w 0x8ac281851b0dde 0x20b430186110272 0xb2c16686650c46 0x14ac37886a1053e) (w 0x6c37f83630c86 0x273c13b422b8d0a 0x8ac17282e102a6 0x1bfc34286430a56)) (q (w 0x772115c3630036 0x21b4321451b939a 0x1d6a115c3630456 0x1be422e86f5033e) (w 0x1d24279845b0952 0x93409c841f0b46 0x188c41686030c22 0xb2c16685210cca))) (q (q (w 0x1bf437883db058e 0x116c256884488bb 0x107c2d1874909e6 0x4cc0a9879f0c22) (w 0x190c22e82e5151a 0x6c37f86850de2 0x8ac1ed86fd06c6 0x190c0ad837c8457)) (q (w 0x190a115c22b06c6 0x8ae115837d8832 0xb2c33288490e15 0x11764c586f9058e) (w 0x2a342f4898b1029 0x8ac378864308ba 0x117600d86ff06c6 0x1992290c5651095)))) (q (q (q (w 0x1804172870b0596 0x1bfc22e864302b6 0x6e11583630036 0x12ac3ff834b061d) (w 0xd2e467830e8457 0x10a21b1c74f14e9 0x1da41f6845d875a 0x1176200845c8a57)) (q (w 0x151c0bc4685884e 0x135e26b85268a8f 0xa12115c3890455 0x123c46a447b88f6) (w 0x5da247c4ab095a 0x5de1428281010e 0x271a377c04d00f5 0x6944b5823b007e))) (q (q (w 0xca410d846e8dff 0x88410e85248e9f 0x1e7e01f89c88ed3 0x6c24d8a730de9) (w 0x22aa37ac6430dee 0xcc41ab47f7836e 0x85c10e823a902b 0x21260cd8208908b)) (q (w 0x1caa436c167084d 0xb62455c72d0ff2 0xdac25b48d58496 0xb6428884f0938f) (w 0x126c2d945118b7e 0x1e7a4e6c57f1393 0x232a4fcc0090346 0x284e29688cb8386))))))))) (q (q (q (q (q (q (q (q (w 0x248a512c06f03c5 0x125c3164923837a 0x126c39c4a738c56 0xbbc1cc47318e62) (w 0x1bc4de4a7785d6 0x2a6e24b873a937b 0x195a54ec1d71171 0x125c3884aa18832)) (q (w 0x2abe24b8706954b 0xca55ac3a1083d 0x14b43d94abd865a 0x11a623484568f67) (w 0x17e255fc3e10b1d 0x17f2450c8331142 0x20a42cc83310b2 0x2b42fa408387c2))) (q (q (w 0x6540068a7a9587 0x110c2208a6294f7 0x2b1626886d894c7 0x2b1e008800d0211) (w 0x14a2564c4ab0e0d 0x2b2e203830f0916 0x1672566c31111fd 0x92c2f0459d8e46)) (q (w 0x5ec11d47238be2 0x1e22567c007001a 0x14b4185830d0812 0xc364ed86568617) (w 0xa72204c03d0211 0x1e262968a7b158e 0x276e1d0824b1185 0x822529c2d114a5)))) (q (q (q (w 0x10dc27642098342 0x118427f4ac78876 0x7060e0829a95a3 0x42208dc04d0235) (w 0x1e22569c003000a 0xafc0e04789818a 0x13c08b41c18a5a 0x45e168811a809f)) (q (w 0x2b3a08dc0a701b5 0xb3c08c42d1818a 0x2cc5604119814e 0x1912567c52d047a) (w 0x18ea56ac4150832 0x105c3434ad78832 0x51c2ed4ad98c72 0x2cc2be4adb827e))) (q (q (w 0x9ac26a84fc95bb 0x92c1d084f295bf 0x3c009857e95c3 0xafc15d89988aff) (w 0x230e1d088c295c7 0x3400380110b4d 0x7b41b584b895cb 0x1cec1f0870495cf)) (q (w 0x2aae26a8aaa95d3 0x2b32575c4d509f5 0x262c39c4acd8736 0xb92576c73b0e6a) (w 0x3145604aef82ca 0x85c11184c095e3 0xacc4a24af38a5a 0x2516163894495eb))))) (q (q (q (q (w 0xb460ca801105a1 0x4224b1c9630bb9 0x1b023d9c2990f66 0x17d257bc60d028a) (w 0x1ca45784af9828a 0x4e430a4af18022 0x1c845724afb8bea 0x29f653d8a7c95cb)) (q (w 0x2bf630181430bd1 0x16ac2f981430bb5 0x176e1658a8c8b57 0x18b257fc3e90c61) (w 0x1d0a580c74107d2 0x50c2fa4aff95fe 0x4e43164b038bba 0x25cc0624b058c1a))) (q (q (w 0x1f0e06287c2960f 0x1ce2584c44f0959 0x125c39f4b0b892e 0x62c1044b0d8e72) (w 0x2c3e145852e8413 0x96c170818b0342 0x6540038a588343 0x26c43514a59801a)) (q (w 0x12ac1a4866c9363 0x2c4e0b282e69623 0x2c5630683a30df1 0x1e6a4f8c9f10ded) (w 0x15c4b84b1781da 0x170e02b85c292e3 0x2ec11a87eb0309 0x2c66030807a846b)))) (q (q (q (w 0x28fa0ecc1d91495 0x142454b4a3f80e2 0x70607b81c09497 0x282a474c50911d1) (w 0x105c4b84a0b8826 0x214e282885292e3 0x8d2526c4191499 0x104422e4235817a)) (q (w 0x6460c8848e88bb 0x1d3a237c7fd08dd 0x1064517448f8ffa 0x1d9e0ad87668e9f) (w 0x8aa3afc4130ebd 0x4fc1a1422b9446 0x2f405d817c8687 0x1b8c47f86c8945f))) (q (q (w 0x74c53d46e385d6 0x29f60628a7c952f 0x166a22fc0e908bd 0x16dc23c487390e6) (w 0xbdc25f44798f92 0x10a445a83bc9637 0x22d64ef86a0877b 0x182a4efca770d91)) (q (w 0x2c3a53bc6f70752 0x96c170818b0336 0x10cc52a88aa961f 0xe843524b0f961e) (w 0x211414546a18d42 0x1bfa145c1a50a5e 0x1cca58ec1a50fd6 0x193a399c73b0936)))))) (q (q (q (q (q (w 0x126c3974b1f9396 0x1c458f472f8e6e 0x74c0ee8b2183be 0x9542558a23131a) (w 0x2c8e587884f05c2 0x2c96511899d1319 0x1fec0ee81210471 0xb7c5118a4f0336)) (q (w 0x4865918b0f14de 0x75c11cca1f0955 0xb7c09088350956 0x146a3fdcb0f1646) (w 0x2c9e4c68a1f8336 0x288c3fd82c50592 0x2c8c16f81210516 0x15542564121961e))) (q (q (w 0x270c45384728517 0x6943f5852f0866 0x191a16fc1211156 0x1e0445547fb92c6) (w 0x180417282d3039e 0x295424c8a8485a7 0x96c50e88a795ca 0x180417282e70592)) (q (w 0xb4e09082df05a6 0xb7e4f686011501 0x48609082d310c2 0x1f72169c3e1083d) (w 0x295425e8241046a 0xfc37f81c504b6 0x14bc0d287eb03ba 0x8d609083b11156)))) (q (q (q (w 0x12b411c81b30a35 0x18a424d862a897b 0x1c0c24d87048c53 0x74c5908a188dff) (w 0x8d41d884bd0956 0x69451344bd8242 0x8d425e83b10e07 0x10b429f41218242)) (q (w 0x6e414242358996 0x62c42444bd83be 0x212616482e08a7f 0x2902430c25512a1) (w 0x974173495187ca 0xfac1f6834a9387 0xfae12d853e8697 0x17721f6c7ab0241))) (q (q (w 0x28762fa8615026a 0x1cfc37c83a10e25 0x1a8635086ac9483 0x1912540c3e30e11) (w 0x28545934a859516 0xfb445589ab1446 0xfac52a43ed8242 0xfb42f387ab0866)) (q (w 0x26ac4c643eb8242 0x12b40d0843f142a 0x4841f683eb0bce 0x6860de8a7a8243) (w 0xfa1f5c9ef0259 0x2be431e43ed8336 0x2b960a185e4942b 0x1ede3db81471365))))) (q (q (q (q (w 0x17ea4d9c1450bed 0x4ba587c69b028a 0x2c8609980b70f6e 0x25b244bc05f112d) (w 0x1840984b2392de 0x2b7605b8adc9653 0x207c572cae50bf9 0x4aa51bc133146e)) (q (w 0x2cae2fb857d15ba 0x187405b81390bf9 0xf409980ed025e 0x3b405b85f2965b) (w 0x129425086e0965f 0x18f409f86148943 0xfe61fc83d68dc3 0x36a595c1451655))) (q (q (w 0x26ca06dc0df104a 0x1ef2412c65f1642 0x14f425e49b38176 0x21c62848870897b) (w 0x16b607d80ff0b59 0x1af635e849b0d7d 0x77a3a2c0470e89 0x1124395405980b2)) (q (w 0x175c23c88ff0966 0x107c2cf85a10b16 0x1cbc1f084cb06d6 0x2ac2224cab10e66) (w 0xd52224c4490742 0x193a1c6c66d071a 0x8144e6849b1366 0x2c844d9864c9643)))) (q (q (q (w 0x772102c205139a 0xe8437a464d8336 0x86e10d89369643 0x28c2224c4490dfd) (w 0x28c600789378016 0x41608281071399 0x18a426587e51229 0x1cbc39986a70d7a)) (q (w 0x41451889cd01ea 0x48422481051642 0xaac3b84105840a 0xe341b284ac820f) (w 0x1f1408243659156 0x1d4c4e6410586ca 0x8f42e8876086cb 0x25c0488099098a))) (q (q (w 0x81445585e706ca 0x131a082c431020a 0x1762102c0970132 0x207c1b2c147028a) (w 0x11260998a37016e 0x4ac2248b2b0cbd 0x2cba224c133120a 0x2cb4097813f028a)) (q (w 0xfe201ec133007a 0xe0418743f98a06 0x41422489d28ba3 0x4f42f244498242) (w 0x17c2eccadb0c3a 0x209404880eb025e 0x1f201ec133007a 0xc43ed45e580c6))))))) (q (q (q (q (q (q (w 0x4cc031835b00fa 0xf420d8a0d142a 0xf608281210892 0x1cc2082c06306b5) (w 0xcd41d64449807a 0x18a62818894875b 0x32398c0711645 0x7d44bf47338f1a)) (q (w 0x14ce03385328f1b 0x8221d6c2f50759 0x203428a42098fee 0x1fde56186428f8b) (w 0x20362f781410c19 0x109240fc1550849 0x3fc2d3442582b6 0x4c4b4482581f6))) (q (q (w 0x122244ac2f905ee 0x87c054491581fe 0x1c12054c0dd01c6 0x216433f40e3955e) (w 0x21665818646843f 0x24224b4c1470bd9 0x182a4bfc0e90556 0x259251bc6bf028a)) (q (w 0x25a43884aaf849a 0x181c0a085ea92d3 0xa9c360436586ca 0x28de51b87109587) (w 0x7c2370c6e10c8d 0x2b9435c41f18606 0x4cc1724adb86ca 0x1d5e3ab86c095cb)))) (q (q (q (w 0x2c0e35484970d55 0x18f42fa81370c29 0x7e40de80c49647 0x240e46589029657) (w 0x2cae14d8b2b0531 0x216a495c1a71255 0x2cb607b80f302fa 0x239c02180f302f9)) (q (w 0x67c2344b2f94a2 0x3cc0be829688d3 0x240e46589030eba 0x5f20e0c1c10019) (w 0xa7c4c94b318386 0x5642144b3385b2 0x185409d85dc966b 0x18b409f8712966f))) (q (q (w 0x1f0e39487c29673 0x10e473804314a1 0x177a59dc6d50479 0x243a41cc9511072) (w 0x11b4137891308da 0x2c6a487c98b0316 0x16441cb491385f2 0x1fde3fb863892a3)) (q (w 0x103c18c8a230759 0x2c6e59d84c4875b 0x24224bfc3e512fd 0x7c0d4490981d2) (w 0xeb442e88b6803f 0x160c20788871016 0x9bc134898c875b 0x7744ab81de84df))))) (q (q (q (q (w 0xae413488de8b07 0xd624abc9d10a0a 0x1e9c0d04a5d94ba 0xae44ea895704d2) (w 0x14144d341a193a2 0x9ce110827292af 0x11624d3c4131669 0x2c05f49d58866)) (q (w 0x2242bd4b358006 0x44c03b408986f6 0x1d2422d8ae08227 0x8ae115842686f7) (w 0x109a2bdc4970e6d 0xcac01a47379412 0x28261a981e08657 0x1ada570c3e10785))) (q (q (w 0x75403f4b3b91fa 0x132c3c5886683ab 0x69422c4a6794ce 0x2cfe12b823c967b) (w 0x149a5a0c49b0e1d 0x275c32a4b43843a 0x340038a42968b 0x2d1e3a281c49487)) (q (w 0xbf640582fd0cd9 0x12fa405c9a311bd 0x2b433f48df8a02 0x228410f49a38bfa) (w 0x2b162808ac4843f 0x8ba3dfc1ed0f7d 0x1c4e64b4983da 0x13745a5c011001a)))) (q (q (q (w 0x129c27c848d1052 0x12345a54b4d9446 0x12ac5a6846d1446 0x14bc20c89d69697) (w 0x6a45138b4f8a0a 0x137427e825908da 0x2d325a8cb4d1696 0x137427e82590b06)) (q (w 0x2d2c0c78b4f038a 0x13764438b510006 0xcce199858502e9 0x268227ec3e50699) (w 0x85c26145858a5a 0xb824d0c52d0446 0xadc0b04b4b8566 0x239e28488e682c3))) (q (q (w 0x2d3602e802d00f9 0x1dd25a7c917149d 0x104c43d85af122a 0x180a43dc6f10c86) (w 0x4cc30047d98fb2 0x122402a807e922b 0x190c209886f036a 0x188c09c86f10e16)) (q (w 0x9b430182e5056e 0x21e448a866505ce 0x1d203fc1330dea 0x3ec02a877500b6) (w 0x104c437807f01fe 0x180c09c86f10c86 0xadc13681b50c46 0x199438582e505ce)))))) (q (q (q (q (q (w 0x4cc37a8879122a 0x4fc43d860280eb 0x1d435a86f5026e 0x1d4476862280eb) (w 0x13e200804e80ff 0x190a03fc07f0c85 0x188c37a807f01de 0x2ae4311407580ea)) (q (w 0x51c09e8afd0d6a 0x1fe03a85e90de2 0x6d609987630c85 0x104c0778a8f1279) (w 0x83e107812081df 0x190c077801b0826 0x4cc0a086b500fe 0x6d430181350c46))) (q (q (w 0x23ea200c0750bd2 0x4bc2008aad04b6 0x104c077801b12f6 0x4d435a86230c86) (w 0xc0da86030282 0x1fc03a85e90266 0x6d609989ec81df 0x2ab431181350fb1)) (q (w 0x1fc03a85e9036a 0x1dd20dac133041e 0x190c30187a50f3a 0x2b9415b8623026a) (w 0x17a409981b50036 0x1fc20880ef00ea 0x190c20987368037 0x50409d86030c46)))) (q (q (q (w 0x17a403f801b0d6a 0x1bcc365813300ea 0x1d610e8a3c8037 0x1fe0de82b51325) (w 0x13fa077c26915d5 0xb820a0c4f904e6 0xf441ba41b584d2 0xa64263866b0132)) (q (w 0x83e28481f915e6 0x7e0ef801f03b9 0x227a134c1550da5 0x9ce43683fb0766) (w 0x214a1d9c1a71449 0x60a1e8c5050ed2 0x221c37e4183835a 0x1cda0d6cabb0df2))) (q (q (w 0x2934321415f82be 0x2aec37c84ad09d6 0x22c20d6cab1035a 0x26ec261440180c2) (w 0x14240c581f91656 0x1bc0ce44898c2e 0xf3404c8374833b 0x15442ab43cd8706)) (q (w 0x146423a83c6898f 0x154613382e088eb 0x155e15f82bb1319 0x16021a3c34706a9) (w 0x222a2c0c39d073e 0x126c34745e98b7e 0x8ac21446038d22 0x1996108812a8457))))) (q (q (q (q (w 0xd641ad83250625 0xc960d288aa8627 0x1b2e07980f70b4d 0x169a369c3250a99) (w 0xc9436981fb154e 0xc943c888aa864b 0x2f450185a6864b 0x2ee32883250176)) (q (w 0x18c189c3130ed9 0xc9620884270822 0x1a6a369c8ff0c89 0x1c42378c6ad0496) (w 0x24e414046f39682 0x286a37ec5650b9e 0x9545a5470b949e 0x6f415a8a948e6f))) (q (q (w 0x29d23bac52d0f5a 0x1e961cb879d8a76 0x1d4a3ecc3a9015a 0xc4ff48538832) (w 0x1c420c8259119a 0xee048803a90db 0x45204bc0970811 0x162c00c440981e6)) (q (w 0x44e08881128033 0x8dc4e487eb0afd 0x8cc4fc81fb02fe 0x8ce50a864683f7) (w 0x1ad21abc33b06ad 0x15340fd457f9676 0x19c3f341fb846e 0x1f9e58a87128a9b)))) (q (q (q (w 0x2442186c30d0c8d 0x123a236c26308da 0x98c236823f14d6 0x7ec0f981fd018a) (w 0x1ff4132830684c7 0x31412d89d088db 0x1dd40f982b914c6 0xa2432689f4891f)) (q (w 0x29e4242823490f7 0x1ca45838a550e32 0x7a4062867b0b3a 0x7cc0fe80bb0c9a) (w 0xb8414f828910f6 0x1c7205dc48f0eea 0x16fc2eb84b5085a 0x11541d5871909e2))) (q (q (w 0x29143938609087e 0x3142ce87290e1a 0x90c118825d04b6 0x7cc0fe81e90176) (w 0x98a05dc48f0eea 0x2ec275825f12e6 0xb4205dc775091e 0x7ce3d687370336)) (q (w 0x13ac12f89dd12e6 0x7cc11d42318176 0x8e445541f38176 0x110453f87ad031a) (w 0x2ec0f98a690886 0x126439040bb8462 0x10fc3b587191446 0x1dd4385418d887a)))))))) (q (q (q (q (q (q (q (w 0x2ee05d818d04b6 0x636296876905c1 0x267a0f9c9f305a1 0x2b940f982430992) (w 0x6340f9825d0c22 0x213c292852907b6 0x1b620c6c52d0f4e 0x14b433184bf0796)) (q (w 0x263420a830a83e7 0xb2c16682c7143e 0x1e7a0c6c0bb031a 0x66c12d853f1226) (w 0xb2c28f82c7131a 0x1c1a118c4410a5a 0x213c50b42358b1e 0x63405d82310882))) (q (q (w 0x1fb424688aa8463 0x19520c6c18d0462 0x6360c682318832 0x256212ec1331385) (w 0x2bec02f82e50b6a 0x976099825d0b56 0x19cc16f8729114d 0x4cc4f6825d10c2)) (q (w 0x14fc180879e84c7 0x96e296819b04b6 0x96e12d84191331 0x2dc1718217167d) (w 0x18ba05bc25502a6 0xa260f481f50bbe 0x185432982ab0699 0x16841b5853d0512)))) (q (q (q (w 0xe8420f88910b52 0x195c545852d0c86 0x6341188947016e 0xa26105823c816f) (w 0x1dc404f89a10df5 0x224415585a106ce 0x27a443a8623083e 0xf0411886431472)) (q (w 0x194a05bc0b704aa 0x27c28983671342 0x14f454586151122 0x173c2cf85950b52) (w 0xb8204fc41f0b42 0x106404f82cb858a 0x95455080b70742 0x634118826304b6))) (q (q (w 0xb2c372409f8176 0x96c12a83c1013e 0x2ec56b80bb031a 0x2de0a982e6813f) (w 0xb9c17081250f25 0x12ac3f689d2824b 0x27e04f84190fba 0x1fb438284971591)) (q (w 0x19cc12e418d8dfe 0x10540c6425b8266 0x2af44f3418d813e 0x1fbc11b839b01c2) (w 0x13242698acf06da 0x12ac515846f0862 0x105403186e502da 0x96c0ee81a50cae))))) (q (q (q (q (w 0xa7c0e781d70f26 0x212417389f9024a 0x2ec12f88d113e6 0x3860c68189031e) (w 0x1bca092c4ab1522 0x38607081250fda 0x95410b8a690de5 0x38405d8a1f0e1a)) (q (w 0x287c386825505c2 0xa22092c0bb01c2 0xe844c2418d84aa 0x49404f8ad4842f) (w 0xc2402a8078813f 0xcac1dc816d166a 0xca445e846b01a2 0x62c070809f00ea))) (q (q (w 0xb144fc818d0246 0x9541708223108a 0x9541738255163a 0x97c23682d080ab) (w 0x27c50f805501c2 0x29ea02ac0bb01c2 0x2aaa04fc1b11036 0x2c6c47140e184b2)) (q (w 0x48e12c81f509aa 0xb9a092c4f51635 0x2b41cb416b82d6 0x4ba11bc3a3031b) (w 0x1c420c87730122 0x96650884ac84ab 0x1dca12dc7930529 0x10644b78157126e)))) (q (q (q (w 0x1eb40cd8a5684bb 0x22aa131c23f047a 0xa26090825f163a 0xb2e389815b0ca1) (w 0x482168c1571231 0x27cc50b42df84be 0x1f6c082816c8617 0x11ac43688bd01a2)) (q (w 0x88c16281a3047a 0xb84422820b00ea 0x48416f8b1d05ce 0xb7c1708a2313ee) (w 0x62c0c48b2680eb 0x2c9a03aca2300ea 0x1432082ca230316 0xeb445e852f024a))) (q (q (w 0x82c11184310472 0x75c082830b131a 0x2c7403a84ad0956 0xa2451182df05c2) (w 0x1d4208805480eb 0x68c39b8a5a80ab 0x98c0fd823b0336 0x48412f87fd0f5a)) (q (w 0x7ec11f407580aa 0x1d420880ba820b 0x1ca43d7405580aa 0x142443881cf013e) (w 0x1d610e81b103fa 0x191430a84fd0cad 0xb6431e40bb8ae2 0xbdc43f40bb8176)))))) (q (q (q (q (q (w 0xec090c17d0302 0x239a092c50914a2 0x7f411e824100ea 0x6260c7895680eb) (w 0x2a5a082c1050475 0x2cdc31e418b8882 0x2e605c8adc8337 0x2152021c5090085)) (q (w 0x134446f41a38a0a 0x88e285888283f7 0x1ee211ec3f70c51 0x1054299425f8832) (w 0xa260a4854e84c7 0x492027c163009d 0x142448140438086 0x58e2848b2e824b))) (q (q (w 0xc9216fc5091655 0x105c1f5416782ce 0xc960ca8a428617 0x1f620c1c4370305) (w 0x1c43a74329849a 0x22617780888657 0x186030841906b1 0xf21a6c0250b0d)) (q (w 0x14140d0403d89d6 0xdb605a89b48343 0xe521d6c155084d 0xf3426143b99082) (w 0x68e15c82990346 0x1ca21e5c3a1133d 0x18e21f5c2c1057a 0x230c32343f79086)))) (q (q (q (w 0xfac29344178c7a 0x10de0748626885b 0xb9221ec2c71215 0x298c53e44438f26) (w 0x271c32a446b8572 0x2794170446d8c8a 0x121658786a488df 0x2652246c21b0189)) (q (w 0x574339448f93ca 0x13d6161812489e3 0x195227ec8e50a45 0x1bc433e43f787ee) (w 0x1b04125873e8a27 0x14b43d945238d26 0x14ce1c584e88a4b 0x14fe3c781d71119))) (q (q (w 0x208a2a7c24b11b1 0x185c292459d82de 0x177e0fc82b30b6b 0x7e4110821d0b69) (w 0x186c15886ae8b6b 0x13644ec46098fca 0x184c2f487408c47 0x21644a387fa8c53)) (q (w 0x1576153855c8c5f 0x40608080fd0cbd 0xdb61b6892f0cbd 0x141c0cb8b490d85) (w 0x3e41eb869b03c2 0x2612078c0f107ea 0x1ad41d182370f2e 0xfcc363893f0622))))) (q (q (q (q (w 0x4cc20c86bb0d66 0xf5e41581e081f3 0xfce03884190202 0xc442c882370d69) (w 0x1874078893f0abe 0xfcc3de80f90156 0x1ae42fe80710832 0x1b435e40f1860a)) (q (w 0x3c41b780f98cbe 0xd6440c83d281e3 0xf5a1e9c0710832 0x21921ebc0710832) (w 0x297436243f38832 0x1bf436084cb0696 0x8bc2ad86bd092e 0x1b0c36381ed0556))) (q (q (w 0x187445d85070a06 0x106435d86b3029e 0x1ef4055845100e2 0x1a6c33f81010d7e) (w 0x157c18889508697 0x1b0c0f6822f127e 0xfd63de80ab0a0e 0xf6418788510d79)) (q (w 0x1ae407883a307ea 0x65c1f9869b0696 0x17f433f86b50eb6 0x197c228836d1366) (w 0x1aec35983d70202 0x197a078c0710832 0x3c4038897907a6 0x14ec1cc40f184c6)))) (q (q (q (w 0x3442284101845e 0xe2448640d18f7a 0x1ae409d85ea84c7 0x130a1a5c5d90c4e) (w 0x136410d89130ba2 0x65433586688437 0x31400387290022 0x72a003c21b001a)) (q (w 0x2d342be400d863e 0x6dc25687dc832b 0x86e09989b88397 0x13c18fc33b0e8d) (w 0x2c1f88299011e 0x4cc1728b2301e6 0x142c36e831e809f 0xb94591804f0a5a))) (q (q (w 0x8ca027c1330016 0xadc57d429985ca 0x266218fc6470466 0xacc15a816b0396) (w 0x2b8c0cf89d282d7 0xc7c0b58b2312a6 0x15f4027829882d7 0x4cc4e9892b0a96)) (q (w 0x86408a404f82d6 0x3dc0e1804b052a 0xacc15a899881ef 0x13a0b5c91705ca) (w 0x69c0f141cb8436 0x192c0b386e08433 0x5ae099804f02d6 0x270402680a10811))))))) (q (q (q (q (q (q (w 0x1942026cae31332 0x253424a84ab092e 0x3dc0ca818f0c9e 0x2b8c099804f009a) (w 0x1792026c1cb02d6 0x190432584070062 0x2844a781948143 0x2b8c28288cb014e)) (q (w 0x17401688ea8143 0x2844cc895d0afa 0x2b8c02685051196 0x4cc02781cb02d6) (w 0x13e155847a809b 0x24941ed86151516 0x14b4320864b0846 0x221c3ee405d8c76))) (q (q (w 0x118413188628143 0x5e426381ee814f 0xf0c259808708fa 0xdac236877d078a) (w 0x94432186550c8a 0x175c2ca8227088a 0xac432a856b0b9a 0x215a043c0550c7a)) (q (w 0x13bc16b845b0946 0x174c2bb8749010e 0xac4410856b0baa 0x195c30a80550c7a) (w 0xec451340878caa 0x193c3ee89cb0822 0xff405080870ca6 0x192c320885d07f6)))) (q (q (q (w 0x173c02e408787b6 0x1f7202ec5630b2a 0x1742b840f78c6e 0x12fc44085090ade) (w 0xe0c1c7844b09ce 0x3dc187866d0712 0x104444384ad07ee 0x195c1fe86150c8a)) (q (w 0x193c16a87dd07f6 0x192c320885d010e 0x21e424a84aa80bb 0x3de284852f0842) (w 0x18dc5138a110cd9 0x217407b8411095a 0x21c325864107f6 0x1763ee805d0c7a))) (q (q (w 0x20e207bc77b1095 0x1f5c2fa416b83da 0x18e412183f7049a 0x120c40e41798caa) (w 0x65625684ab08b6 0x6520e5c36b0cc1 0x29c32a882102f2 0x21c02e86530fba)) (q (w 0x19041fd865707b6 0x207a02ec9d30c96 0xec29240878826 0xa6c04b8296814f) (w 0x29e29680a6812f 0x2d0a0bcc4d110f9 0x17c20f7c52d0442 0x1f0a10dc715028e))))) (q (q (q (q (w 0x1ea40bc89e3043a 0x2443c841798f1e 0x101426b425183fe 0x4fc2fe42638a02) (w 0x1c3214cc5f30c0e 0x97a0ebc21d03ae 0x2c448e425f8ea6 0x225c4778a99130e)) (q (w 0x5e629f817885af 0xc7e09580eb0cbd 0x1afa1b6c2b31285 0x3721c7c6c1092e) (w 0x172c1ac40dd8702 0xf4e1d083928787 0x8fc12081b714ad 0x162c2f4423f887e))) (q (q (w 0xf5e20a874a8483 0x1d206ec38701b9 0x21fc5608099012a 0x59c0cd407583fa) (w 0x2663258b230dc2 0x11ca0b3c41104e5 0x115a0fec455036e 0x15dc2884273865a)) (q (w 0x2362196c5930b16 0x79c35f43878eee 0x246c31541e78bda 0x5660ac88ee87b3) (w 0x22d21f8c1f51581 0x42c09443f382aa 0x160a1fac06b016a 0x6b21fdc1cf153a)))) (q (q (q (w 0x15444c64405815a 0xb92204ca23149e 0x1eb42044421969e 0x1952225c82904e2) (w 0x194c41086470796 0x11e222bc3c10dca 0x193c3e986531042 0x6b2239c5090a1e)) (q (w 0x90c04b850908ae 0x6f43d682b503be 0x10840ae81530266 0x143c22583c11446) (w 0x6dc53782e0856b 0x10840a982b50812 0x20a15ac4ad1446 0xf2c0d640838756))) (q (q (w 0xf84041860f0996 0x195404185f48757 0xadc17082430c8e 0xad4256845b02da) (w 0xad62568a4d0266 0x7c17081bd04dd 0xad44148461149e 0xad62568a2300aa)) (q (w 0x180443c81b71319 0x195215bca2305ce 0x177c1d843ab8756 0x10241d586468813) (w 0x288c137898d0442 0x55c0b0813308b6 0xadc12182b502ca 0x55e1e084ad036e)))))) (q (q (q (q (q (w 0x6f413c84610b05 0xad40b2805502ae 0x27f20abc4ad056e 0x55c1708a4f00c6) (w 0x288c25682b7056a 0x8e40d9803e82af 0x5862c181cf038a 0xa1444784810c9d)) (q (w 0x165431d8a8b0c8e 0x14642ea85cd0a7a 0x1b9414f84ab0906 0x288c237898d058a) (w 0x55c256816114da 0xf0428782e100aa 0x2a0a0b0c4ad149a 0xfec00f81c50006))) (q (q (w 0x12b40b0882908c2 0x5860ab805505c2 0x1184137899d0b05 0x5860b08a2300aa) (w 0x1ec20d9c83b0ca9 0x106409541b78a0a 0x1dbc42e84268473 0x103c29542b5881e)) (q (w 0x1ce03980cc8757 0x8b21fdcb0906b5 0x154c2d84409849a 0x12423b81750872) (w 0x43c28c81c9006e 0x1c41fd872e82eb 0x78439e86530832 0xd6a207c65300e2)))) (q (q (q (w 0xcca12cc1e104b2 0xf1c0e480370092 0x15943e4810f050a 0x15ec20740378a6a) (w 0x43e1d4818c8093 0xfea0c6c4110625 0x8543c841c98832 0xcce0ae89168627)) (q (w 0x23821fdc3210305 0x28441ad440f834a 0x73c3d0443983c2 0x115e0b489fa8897) (w 0x78402a80710c79 0x2044338446f834a 0x120624b860a88f7 0x69408244a38c1a))) (q (q (w 0x17dc0128400820b 0x23bc02f812f0122 0x1e8a200c419162e 0xa62259c3dd07be) (w 0x181c57c82d50802 0x124a14cc13306ca 0xd403c42d589ca 0x1ac3ae81b6806b)) (q (w 0x8845234079823e 0x1fc13780550346 0x264c14882e114c6 0x47e3ee82b90a0a) (w 0x47c0db8aa70eb9 0x14144c981c303b6 0x13640d1411f8572 0x27c0d8829108d6))))) (q (q (q (q (w 0x27e15c8a630a0a 0x27c0f08079023d 0x141403f89930386 0x133415c82e505c2) (w 0xb84282850f00fe 0xdb406240798572 0x78208fc297134a 0x141408f809f147e)) (q (w 0x4c15c82e114c6 0x54c320409f80f2 0x7ec04f805504f2 0xb9403c82f905ee) (w 0xd203cc2b905c2 0x7c40ec816d15a6 0x11ac40d81ef0222 0x141420c84151012))) (q (q (w 0xae417084cd05ca 0x70c1e8852f0a1e 0x684282880b05aa 0xae403c82e100aa) (w 0x62201ac5050f8e 0x15403c8035037a 0x18340568692806b 0x27e28288ba80f3)) (q (w 0xbf2088c41905a1 0x1c2208fc3ef0822 0xe641b586050752 0x1d5411a41a1872e) (w 0x1220d1c71300f2 0xec402441b78a12 0x766208822a8387 0x7c617982f51109)))) (q (q (q (w 0x7ee23883270719 0x402115c5e70091 0x23f40d6410186d6 0x202441a42358736) (w 0xade15b84ac8523 0x77c15cc0710ca9 0xb56479804885a3 0x29408a80531299)) (q (w 0x14e0c780f30576 0x14c0cd84211439 0x47a029c1930266 0x173c23a411f87fe) (w 0xfac4ca419b8f92 0xbf617c852d0e52 0xe5214cc2990bf9 0x141c02443278736))) (q (q (w 0x7d60fa804886cb 0x1220fcc1f90091 0x136c024436d89aa 0xea626c8048871b) (w 0x1221d8c4c10091 0x131402443d18986 0xfbe25784e087d7 0x10ca200c75d0091)) (q (w 0x12ec0244433895e 0x81e257820688d7 0x12223ac5010091 0xdc4024449389a2) (w 0xdde257837686e3 0x14321bcc4af06f1 0x12bc27144bb895e 0x13062698048897f)))))))))) (q (q (q (q (q (q (w 0x122100c2010091 0x1fc402441ff83fe 0x103620680488987 0x122262c6d90091) (w 0x23d402444c7924e 0xdce1b98048899b 0x122268c9490091 0x248402444d38c2e)) (q (w 0x135e51a804889ab 0x122180c3010091 0x23a402444d99496 0x13863d4804889b7) (w 0x122271cacf0091 0x12bc37144e595e6 0x8f6257823c89cf 0x122104c4af0411))) (q (q (w 0x81402445018f1a 0x4960928048840b 0x1220b1c1630091 0x12bc46342df85be) (w 0x142644a80488a0f 0x122286c4af121d 0x2b14024450f95e2 0x83e10780488a23)) (q (w 0x122077c0ef0091 0x38402444898912 0x7ce0f9804881c3 0x122090c1210091) (w 0x12bc46440438086 0x2ee05d80488a57 0x622091c1230091 0x15e40244189895e)))) (q (q (q (w 0x13d627a80488a6b 0x12221ec43d0091 0x16d4024453f8c46 0x1e00380488a97) (w 0x122131c2630091 0x5e402443f187e2 0x946128804882f3 0x12203ac0750091)) (q (w 0xf5c0244553945a 0x12be25789d487af 0x1aaa024cadf0091 0x2a0438a45798eae) (w 0x3a41f2804e8af7 0x16c607687b8809f 0x12f620f84bd0b51 0x15bc2dac55914e9))) (q (q (w 0x149c245810c8b97 0x472086c1930a52 0xf940ca40a5814a 0x3842188122823b) (w 0xd5418187da81c3 0x14b440b83490042 0xe6c532412383a6 0x17042d084ed042e)) (q (w 0x185432183e508e6 0x6dc29686571042 0x62c05280530c8a 0x48c4438a6d0572) (w 0xa3403884ad08b6 0x18c0be82930a16 0x1d141ac8021038a 0x205c17f8349069e))))) (q (q (q (q (w 0x860e9852d092a 0xe8455a879711fd 0x14145a3405387c6 0x74c2968021014b) (w 0x8405284908043 0x38a010c52d03a6 0x141428d40a58a06 0x176c4b08b128247)) (q (w 0x64e26f866482fb 0x16bc4c489710cb1 0x18e456c85f90bc2 0x59e0b385e0832b) (w 0x74e0ad8155043d 0x78215cc0350d31 0xc0e0cf82ff80be 0x4e433f88c10c31))) (q (q (w 0x269a1a4c133028a 0x4d42f086390082 0xd2434484030c32 0xffc22b43498bf2) (w 0x178409e86890822 0xd24341868d02fa 0x4ec0b38688869f 0x59e341868d027e)) (q (w 0x59c33f834f0c71 0x1dfc4b0434f8692 0x18e433f889d07ff 0x1a241a48133028e) (w 0x115e1a786190806 0x1dc094804b09bd 0xc402f811300ef 0x18e43468683080e)))) (q (q (q (w 0xd3c30c84570bc2 0x64a018c1330692 0x15e03e805700b6 0x84408b8119077d) (w 0x1da016c02d005e 0x23ac1df402f80be 0x16c0f7811a80b7 0xbc1088127137e)) (q (w 0x18e4016805700be 0x18e2016c0310266 0x18640b3867f02fa 0x21dc344402d805a) (w 0x4cc30c8139005f 0x15e01685f90062 0x1a2202dc2cd1519 0x19fc0a280779416))) (q (q (w 0xb42fc803100b6 0x17e2016c63900ae 0x21dc344814307fe 0x17840188133113a) (w 0xba02bc639005a 0x4cc02b867f028e 0x15e01685e10062 0x15c30c813d005d)) (q (w 0x4cc018802d0bc2 0x4cc020842a805b 0x18042218324805f 0x2c62018ca0f00be) (w 0x18e44ac896100a2 0x4e42fc813d0bc2 0x4cc30c802f0d12 0x7540698110805f)))))) (q (q (q (q (q (w 0x4cc1738a8d12c2 0x17e409c807680a3 0x21a028c61900a2 0x4f42fc8689075e) (w 0x1a3402885e1026a 0x18e401786190d06 0x4f41e08194805f 0x4cc344840b0272)) (q (w 0xb630c802f005a 0xb2017c4131295 0xb602081330eda 0xbe099802f0c71) (w 0xb433f813f0d12 0x20b431c402d8c32 0xb409982e312aa 0xb24478863880a3))) (q (q (w 0x146016805112c2 0x1d8c108879b0cb1 0xb431c82890266 0xc0c34740578d2a) (w 0x178417289550932 0x19fc09986390286 0x17e40178689028a 0x1a4a02dc02d00ae)) (q (w 0x2554173805b1012 0x19fc016813305ca 0x17e40178689028a 0x53c31c402d80ae) (w 0xbe02084110852 0x12ac508809d102d 0x15e03181e1095a 0x1a9202dc21b0d89)))) (q (q (q (w 0x1de34d861b027e 0x1fca03ec9750c75 0x10dc3804087837e 0x18c40748708813b) (w 0x2864584866c81a7 0x140c282852d0916 0x45e3178a0c8227 0x2662089c1130955)) (q (w 0x12c0bd4119922e 0x46e0f08b4d00f6 0x199a093c9fd0649 0x4a6032806b0f6e) (w 0x19820b3cb150345 0x204c573417b8996 0x9fc25c417d92ea 0x11f42bb85d705b2))) (q (q (w 0x43bc85a90b3e 0xe841b58ab51122 0x1aac22f862c8327 0x1ae0358218832b) (w 0x7562c783db0771 0x17f4363836b02f5 0x164c2bb88d50d6e 0x7be49f83110342)) (q (w 0x68416c829f0445 0x157c2ac85910ade 0x2ac099821f045a 0x4c409681f71336) (w 0x1b142d68a451662 0x1c44b7869705a2 0x8b412484a283ef 0x1041cb85930ac2))))) (q (q (w 0x65c44381410736 0x221c1c74141833e 0x266c09880ab0282 0xc44038841901f6) (w 0x33c27f4141889e 0x3fc4be879b01a2 0x7dc0a087310f76 0x22b420c8311089e)) (q (w 0x1d6c0cf81970866 0x103c59840cf927e 0x2aa43f0854d145e 0x346038896f034a) (w 0xcec112830907dd 0x22fc297850b051a 0x106422a843f024e 0x93c43300e2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,156547503123621811077211596800598703620128),(3,42041906533666034239206867329432748146),(6,3166841946426044110890936057734487742502641690),(8,1026919682631073939),(10,47153494062834282639663137),(12,15237447501882203758617),(13,704545),(15,126456052400296),(16,16846266539),(22,12214255649),(23,123707273224246),(24,8412584580311239827601),(26,16980123835),(27,69288159443515199456957103638206169105),(29,1126003273486229651),(30,8486502173637977514081),(31,1360011),(32,14564114486),(33,6936818045460558168178),(36,1121515066619011186),(38,102814941585441),(39,940939013525403961419945697309),(40,869294793908731937),(41,299616249703454172813558284317),(42,1581239),(43,1135039609463734417),(44,11409694859),(45,9150593972439249518625),(46,123709890822302),(48,13557293201),(53,127005002817671),(54,15503450247),(57,693273020434100506016427982865),(58,9224389970229879824498),(59,8265006138415385100321),(60,8855256894083166822423),(62,93698613920561147794612262),(63,1126006572424061101),(65,309521583664748077784295014425),(66,846853145309220565352855535686),(67,1417355),(68,2028471242300489109506482273075206),(75,619035913036677173053786128527),(76,105563720744993),(78,8265123215508995792923),(79,16980074655),(80,16711999646),(82,139105067204698),(83,552187150915266642607279931543),(84,534854175943384603354314457224),(91,106115221414041),(92,100615582834826),(93,2810234213607137002834234845679015643347943450),(96,100066162573463),(98,1026919683100868776),(103,4685712043942618910490675641213015),(104,127006143864991),(105,9150566931048664883227),(109,455612715245090992391564951686),(110,7859263322892843270280),(112,9187564036076602826866),(113,16107913306),(119,1121523863517569138),(120,120409409445952),(123,12802558334100885135386),(124,864778549428568128),(128,284753715308082447079826571286),(129,986391134678106271),(130,127006143873207),(131,2535600816706162261670368614023197),(133,981886983818403975),(134,626473226634449878832584818869),(135,12618117929805699014681),(136,106113543618705),(137,139105067213031),(139,1008905832937685025),(140,7121253954953552314521),(141,58638805916562365965541518),(142,72842392862799167857557533),(143,1139537714620408029),(144,56524034345510701504708722),(145,139105066647718),(146,7158183480144126066802),(147,23021416394818320230730324909047260684776314585203),(148,8265006123571307733025),(171,8892339555959957332059),(172,1013431972620615825),(175,8412728729586524987545),(176,75264524651116065562009691),(177,58639839069354975934070898),(179,326708295049998853493360253717231220482080),(181,37783396492986988307603485),(186,517276387849255355810583870719605722005521),(187,52174511276858908223245567086349860904),(188,1139547609688113266),(189,37783396492984790827851801),(190,284755831075917288663650066470),(191,873796743799586950),(192,124804368777350),(193,277330306866150144393750085666),(194,873793445264703622),(195,873797843311214726),(196,9334894774494520754291),(197,130304208887976),(198,1026944424930967694),(200,1121528812595069101),(201,11053888564015193289144804968908823925210013253664),(202,4868238865723254535751849076211744),(204,1751956332824813574),(205,126035128862779262621941786),(206,1384583),(208,846825948315481241548315213846),(209,326708295049998853493360253717230616502304),(212,1035927981128999046),(214,86),(217,16643981355),(218,136902151209141),(219,16845856882),(221,13651113095330674655303),(224,68916999808162835058630795),(225,14899699826),(226,102266125508746),(228,1085494514997780622),(229,36574286205931623916429337),(233,9150598470542459920441),(234,23112782398160493931781146104996713171454676697110),(235,8744765601171123798112),(236,132506252230816),(243,864770300876505137),(245,11585118260682304167978),(247,23021416377124467411214261992167154343180929073174),(248,1843395),(249,1099002568859426930),(250,100617462112370),(252,102816485367922),(253,74962293196215708750135464),(254,9150666051479267647654),(255,100617327632498),(256,102816350888050),(257,106115490029747),(258,1126024162059640946),(259,819754100241612915),(260,8523413677836462268531),(261,12953493683),(263,1017936123883069554),(264,6715331001493094449206),(267,106390084357094681826557981),(271,1116998272919207993),(277,16980361330),(280,16644825208),(281,1008911880251703329),(282,1540350377290588182),(283,12618009843414642122777),(284,87971601793174),(286,9335169526510470668403),(287,8597025012095827361942),(288,12655551868601308291097),(295,11806208973589042167833),(296,1040432129639604338),(298,10738720915),(300,132506050805902),(301,6899884019420209823886),(302,106113543577739),(303,122056462221451),(305,1139527816330846322),(308,9335079445720152137881),(311,1121521664494346412),(313,1040442028130091145),(314,1116998273120780440),(316,1116994424628682904),(325,136355616710823),(328,9298244486775166017692),(332,1008911879848075288),(336,1126002723327918234),(340,33853612730416107618893890),(342,11806479223652350337056),(346,8412728727937257570457),(347,132504104689824),(348,869297544634531894),(357,1080970024246444128),(360,16644391032),(361,12987070831177367224352),(362,842266599142613106),(363,8191228155026352578705),(367,8412562077157113938034),(381,297140974714950986839901093940),(382,9335074941020543549608),(383,11141374097),(384,1135044561695432818),(385,127004935708817),(387,136904567423128),(389,66195846712790655993757830),(390,1135030266030702685),(393,1040433231030558870),(396,126458737139914),(399,4503170349348655976490071806230592),(403,1540350375411466262),(404,36574249186331140179812377),(405,1035947771734081670),(406,849264650346164774728439889952),(407,1085494518286459016),(409,106114214764697),(413,119860459298954),(417,4612122915974116999197),(419,122060623421638),(421,1008911880117420065),(422,126458401448087),(427,981896882241519754),(430,108862389870731),(433,13909362977973501091862),(434,16846119026),(438,136905640812658),(440,117112149532786),(441,8191345281052122964082),(442,119860996235410),(443,116562393710707),(444,119860928594035),(445,127248039242166956353658935),(446,1826902),(451,13023964301730452537376),(454,134704470073458),(455,16107700288),(468,139104664068210),(469,9187505493132153733280),(470,1013431976714297497),(471,8412728726838417309849),(472,1126034062429274226),(473,15503540359),(474,136904298455193),(477,136354476007576),(478,9150598492535309729944),(481,76171477306276166877380750),(485,36574286124867380379582496),(486,14832787611),(488,1126034061355532402),(489,12618117935304398225478),(491,1794162),(492,104577839258251313914986555),(501,1099002567986659442),(502,12282306699),(504,75566202636120976365076594),(505,74961702688698230177996858),(506,65893320078456071998611591),(507,1116998272919257145),(508,9335052420824926757018),(509,33853797224860848480419874),(510,8412728729037172129949),(512,7158178972145177116786),(514,3691192343),(515,9335079443521531822237),(516,11437526291493953937430),(517,1135030266232520860),(518,842273746773524594),(523,4543735167950094162212434165039136),(528,1026926830463221913),(530,8302034753247350628511),(534,76473782561665268489609384),(535,91819892490375),(536,1884387),(537,1859699),(540,128108004294798),(542,9335178522163108290674),(545,106114483224718),(548,9150621010532305518689),(549,12684992671),(552,10738720922),(558,75264044999739702894657693),(559,29319808829438023770046493),(563,136904701657289),(564,136904701427881),(565,134705409581170),(566,916150590515489564039867719730),(567,15503646784),(568,1117020816129196200),(570,16980598898),(572,1032479775976032704315389599826),(573,8891893643514170794013),(576,10201473048),(578,8265006138415116664865),(580,73752887707188875505344626),(582,76473782489603823409397928),(583,1126032411014422701),(585,139104933027954),(592,4464621020978478514208),(599,127006881923187),(600,7626953570371634206016490371997718),(601,117269494288334069109948482),(603,13651153631026661179442),(605,1135045109437907059),(606,351604291002770912147912523802),(607,1135043461982355571),(608,136905641074802),(609,76171551124775459412918386),(610,9224471039423299616882),(611,1126024166220931186),(614,138004884168818),(615,2515308503280075497729613917339700),(616,846779544618819698),(617,1098981675721973874),(618,76171551124775457265172594),(619,14698143858),(620,1098993770350174322),(621,1121511768487010418),(622,139104932995288),(624,1139547609419415666),(625,559616303415044578916955267186),(626,1017936124017287282),(627,1540294300586934339),(628,1135043461982617780),(632,106114483200153),(634,9334926302439617380466),(638,1139548161054572717),(640,8338887703498350567538),(643,851280397144834163),(644,1126007121710071922),(646,1121528811319795827),(647,75566276423095621332041842),(648,9335174021863693779058),(649,9150449853955188408377),(653,12483657894),(656,15385102504420222361626),(657,9150666030035837517881),(658,552187150915266642607279931538),(661,75564763627946491797192819),(664,14351864145614343323654),(665,1135043461982658740),(666,9224493557421100908658),(667,15089887040847405711394),(668,3449143),(669,2810167),(670,3547451),(671,9335178522162302787698),(672,3514649),(673,3547417),(674,3547421),(675,213862125977699),(676,11437526296992653131814),(677,552187150878364148909873528946),(679,96718677800160054364004384),(680,106115490029721),(681,824250001945419890),(682,136355079839911),(683,1026924631440031901),(684,3383607),(686,37782916774043986778521632),(688,3547447),(689,3383611),(690,3416379),(691,132506655154343),(693,14020088512500852293692),(694,80273610948675),(699,3547457),(700,8855301948774091194429),(701,9150593986731289845789),(702,86871217619078),(703,103371201222221288081719318),(704,123314123386405015691821122),(705,128108541165738),(706,1004405533187612826),(707,126458401448070),(708,3187027),(709,3383639),(711,284755528881373903497283764246),(712,3514711),(714,3383643),(715,2332704912893443004169322554933273),(716,3514715),(718,304924905965468774488509382595634906923144),(722,3514721),(723,1080944184179867760),(725,702645114417979425),(728,999886538987978891),(729,80273610948714),(730,15237528551280588808214),(731,3416435),(734,136354476007629),(737,8191268687422998847627),(738,3449175),(739,309521584070549424160954171448),(740,122059213955211),(741,11843327641718031310870),(743,3416445),(747,3383667),(756,15201202550773226414105),(768,12953493664),(769,15436529718),(772,1135009371148263485),(776,136354475475033),(784,11806208973589243494429),(788,1020138760306157779444352876609),(814,6862904954082770862138),(815,864771402066083904),(822,122060422086854),(825,106114483224733),(827,15201202550773159305241),(834,75264044999740252650471581),(848,1117015865373171770),(851,15436562490),(862,15436611648),(869,8855279414832968810608),(873,103371201069098900751310918),(874,119861331779735),(880,1008911880251736097),(882,1135030266030686301),(884,127000640020519),(886,1134987379708313724),(887,779210707002597518),(889,15436873824),(890,1523798),(895,15436824666),(897,132506654818487),(913,9150404794861318774800),(916,124806650757288),(918,16108011627),(920,87420973432966),(921,1026919682362425483),(930,14899568779),(931,15101149329),(932,3449209),(934,1085494518957400233),(936,131951999713377),(937,14899437707),(938,8855419025868775497821),(940,14899331143),(941,1360031),(943,123705729663121),(944,1135043461982617785),(945,87971601784967),(946,2629947),(947,1013416029701955726),(949,127558852821175),(950,15101264032),(956,29319845736440270149992480),(960,15503646890),(961,36574286084320138514333728),(962,309519768837001462063827255318),(963,19647073926779507122053142),(964,4624941576783459198285937898668188),(965,3088727),(968,127005875388566),(969,12684992654),(970,1117015865104736310),(972,9150593972441799458873),(973,999887088878043275),(974,12654984380961251581974),(976,1392799),(977,14315123807345938333762),(978,284752808613717738307371589654),(981,16980361403),(982,106115422945453),(986,29319845722916825407553568),(988,999886538786652299),(989,999901932284985483),(990,10671571094),(991,34758831188952601950732314),(992,50478224155869445255217178),(994,37783211994006760236449824),(995,2048225),(997,2842967),(998,12765664863547799822362),(999,127008761438374),(1000,16980517069),(1002,132506654916777),(1005,126457260597382),(1006,1966238),(1007,127558852591799),(1008,127005875323022),(1009,16174915757),(1010,1134992872366907451),(1011,1080987066072694873),(1012,747684409361088570),(1013,15503745190),(1018,1532043),(1019,100066162573335),(1020,1966183),(1021,1008893188419747873),(1023,16175014089),(1024,4464548965583463874585),(1025,8191075032089131860107),(1026,1974377),(1027,1693485959163347000),(1030,8855121781696299016225),(1031,37783211921949166198521888),(1034,13288718411),(1036,14899404935),(1037,1126002723596443802),(1040,1135043456143368307),(1042,8855279415932480438384),(1043,1116998267818156087),(1044,16712081577),(1047,576916632556178036795283791910),(1048,4464580488031405129753),(1049,1116976274834137143),(1051,14899822751),(1053,1302571),(1054,74961665682618988334882871),(1055,9529810983),(1056,6957492967278382196123699555794976),(1058,103916131229862),(1059,1116999922856960055),(1061,11585073225236054728730),(1062,1414217698195759130),(1065,10671579275),(1068,1008893188151312417),(1069,106664037671058),(1071,7084252354570109820987),(1074,14899962043),(1075,13872496542762007986201),(1076,113643639274792352479641625),(1077,13557612703),(1079,9150598492535645274264),(1081,1562782060006227994),(1083,15101296800),(1088,11806479192865420607517),(1090,15101149382),(1091,16712081639),(1092,869298094524833945),(1097,35063091961364546388115530),(1100,986376289995956366),(1101,1396214294534086678),(1104,1116992773347090489),(1105,1121530462130856089),(1106,127008760471591),(1108,123709958094937),(1109,1966310),(1110,15503999111),(1111,1121530463808970968),(1113,2048219),(1114,1116994972370542650),(1115,15101296856),(1116,136905372827879),(1117,2048159),(1119,1654943),(1122,127008761258150),(1127,16175128777),(1129,1589839395187032124),(1130,11806461178467179749408),(1131,136902150979737),(1132,11806479192865622130720),(1133,34760233285634986286137366),(1134,11806479192865622065184),(1136,842273746773524627),(1142,87421711761553),(1147,1666430276136091730),(1148,2072795),(1150,12618090910408166268950),(1151,12618090910408166268998),(1152,309521584070535900715876286496),(1154,8191178615430451511443),(1155,27808651550416138681237526),(1156,27808651491857247890653213),(1163,106114214789273),(1165,12765583798204147130397),(1167,1163307),(1169,12550774929),(1172,13651153631026661310546),(1174,16107618358),(1175,986375739837407374),(1176,14698004619),(1177,14698496139),(1178,119861331779730),(1181,11843327642267988451354),(1183,1622175),(1184,1585388571379564576),(1186,1139516820744831129),(1187,106115020071065),(1193,1360017),(1197,15503540393),(1198,1126003273486409875),(1199,544755278406032920444406988938),(1201,711654512695975969),(1202,571996609764109550677930729494),(1203,873796744135131270),(1204,1008885488482263073),(1205,127005942538390),(1206,873778601589293190),(1207,1597599),(1210,11437499272096421175334),(1211,129757943210096),(1214,100065759912075),(1215,4612095886679368613917),(1216,132506050961550),(1217,1121528813870399654),(1218,12987070831177165439005),(1219,999887088878035079),(1220,986376289995923603),(1221,139104932995265),(1222,125356406571176),(1223,284755528844466903999347687453),(1224,56826413423925238221193367),(1225,1126006572088516778),(1226,1126006572088516781),(1227,9224218816401139630238),(1228,98967590600862),(1229,8191196629278802469006),(1231,36574286124867380446691360),(1233,7084369463005371957271),(1236,121510666330258),(1237,16980517037),(1238,999901932754788494),(1239,1013397337601654926),(1240,8265123232005697019962),(1241,100615985512595),(1243,131951059877985),(1246,1892487),(1250,1237127),(1254,126453636219014),(1255,12483764393),(1257,1884318),(1259,16712081566),(1261,299610809352780439751368302624),(1263,22951780374),(1264,1116992773347287094),(1266,16174784685),(1269,8191106557836413485191),(1271,8080547694432385982598),(1272,123155503726681),(1280,999918977533722762),(1281,12550660235),(1282,752188558744305798),(1283,1008893187613794337),(1284,14966907046),(1286,1008911880251637793),(1288,128106460790951),(1289,1004406083547275403),(1296,1163303),(1299,16174760102),(1300,1126002723126616203),(1304,1269899),(1305,95118494408846),(1307,1008911879848673313),(1309,7158160946752423837834),(1311,1196175),(1312,1117024664016519257),(1316,8043492070650799120522),(1318,16644907167),(1319,1026926830597660840),(1321,9335178533709792256157),(1322,9150666051479267631272),(1324,1026919682631073959),(1327,136902151209129),(1328,12550774950),(1331,309521584070549423609117614102),(1332,127005942538418),(1334,16175128745),(1335,106115557187742),(1336,986394983572783259),(1337,16107405340),(1338,11437499272096421175318),(1339,83571004751961),(1340,98967590600810),(1341,1026919682631098536),(1346,981871590654828571),(1347,102266125271178),(1348,102266125475975),(1352,16107962464),(1353,15034212448),(1357,16912449649),(1359,1067448230181216398),(1360,16913260668),(1361,9224218816401206624403),(1362,15033311328),(1364,1499271),(1367,571996609764109550677863374870),(1369,10670530583),(1370,12987052816778924843040),(1371,393702715667657787947958591520),(1375,309519770017737215563647942678),(1377,8855301915236033339451),(1379,206716307021912),(1381,5132068672589708609348208655040669),(1382,12618550336945597931607),(1384,1121528813870317752),(1386,1826906),(1389,1008911879848984609),(1392,12765709902292852555850),(1393,851283145185804445),(1394,12953550881),(1396,1135026959979126877),(1398,869262905857409130),(1399,106115489800337),(1402,869297544567718041),(1403,8855301930079440609313),(1407,9298275991627162722397),(1408,9298239962829606887517),(1409,16107651130),(1410,8855139800492855271457),(1413,16643981425),(1414,16644964472),(1416,1085489570618368198),(1417,106115221364881),(1418,1080947480969617497),(1419,999887088878067851),(1422,15503655095),(1423,12282290334),(1424,102262702350425),(1426,132503232143528),(1427,1026922981904253100),(1428,999886538786652305),(1430,873801142584434822),(1433,792357190164548257451333845024),(1436,8855446047466539458593),(1438,127008761233591),(1442,16174530680),(1443,122058274341035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c2b0822d1259 0x293425483110342 0x14bc2858021127e 0x9d409381970283) (w 0x2ac275899b043e 0x25bc005800512ce 0x106407d81310116 0x27842e3412780e2)) (q (w 0xc440f786870d32 0xa54081835b053e 0x4cc0558967024e 0x266c12a8131043e) (w 0x1064002800b01f6 0x33c275807112de 0x22b2067c0d1035a 0x280c39841038866))) (q (q (w 0x1e6a067c0cf0206 0x1eec07f897d02a6 0x504183826e81ff 0x78417081970486) (w 0x266c14681ad00e2 0x14bc07d81310156 0x3fc03687310ece 0x1c4067841901a2)) (q (w 0x27e04f807103be 0x33e304885f0d8d 0x10fc4bb84970e39 0xe6c27640d18882) (w 0xf6554803c81ff 0x40e12583a10941 0x2fa093c095147d 0x1b8205fc0951552)))) (q (q (q (w 0xb4c0998a0d0236 0x2c7c12b823a8263 0x195c27e848d0a1e 0x162c2cf83ed0262) (w 0x15432a83a1072a 0x228c06886470c86 0xe1405f80b900d2 0x24d44d4837506f2)) (q (w 0x14b4208841515aa 0x2541b382f70156 0xc142e480b88263 0x506098809506ea) (w 0xd620d0c78b09e5 0x50419c8131024e 0x206205cc0bf0172 0xc142e440bf882a))) (q (q (w 0x25405f80c6824f 0x182434d40bf8172 0xc1ab40cf819e 0x2e4063801d004a) (w 0x25405f83750612 0x2e61bb84d6803b 0x25421183831352 0x2e205fc01d0832)) (q (w 0x25405f89350702 0x24c41ba40b9803a 0xbdc038896d024e 0x7405e8419012a) (w 0x25440c80c2817b 0x2fe05e801d0832 0x49e184833506e9 0x284448384ad01c5))))) (q (q (q (q (w 0x8ac372835b0622 0x78c198841906ce 0x52419d804700ce 0x2e420c80ab025a) (w 0x19c1bc80bd035a 0x2fc093833b008a 0x1cc2022c095003a 0x2fc05a80450672)) (q (w 0x2c5a022c01d012a 0x22fc00e40478292 0x10c41f5401d808a 0x344278898c808b) (w 0x2d6068830e80cf 0x4205cc0d1075d 0x344203401181a2 0x2fe06880c4817b))) (q (q (w 0x293a062c0d11319 0x34422e412781a2 0x50606886848263 0x29ea0f1c0d10f11) (w 0x34439941ef81a2 0x86606882de83ef 0xff20e0c0d10381 0x344287421b81a2)) (q (w 0x896068826e8447 0x57a137c0d10aad 0x344134415f81a2 0x9d6068848884d3) (w 0x296213fc0d1164d 0x344565428981a2 0x1e0688006851b 0x10820c6c0d10319)))) (q (q (q (w 0x34415a42cd81a2 0xb7e06883aa856b 0xc208fc0d1023d 0x2b4204403181a2) (w 0xb9c4e780c481a3 0xbde0a686730c02 0x75e17281d70955 0x9e424d88870e1d)) (q (w 0x1ee213cc0550e22 0x2a240058a310186 0x1c43d081e1038a 0x54c13c80c38832) (w 0x75e02a89cf03ae 0x15441488870351 0x7b426b809c8353 0x156c2b28281050a))) (q (q (w 0x65c0d4883d045a 0x714001803f080a 0x15434487a10372 0x2dc30382e705ee) (w 0x75c170829f0d4a 0xe0eb82e10896 0xfe0ef84430389 0x106403882591521)) (q (w 0x4920ebc64700aa 0xac1974125937a 0x16a42a180cd0fba 0x13cc22d87df0fee) (w 0xc542d187490bea 0x93431c402b93a6 0xac23187df04f3 0x17d43ee89d3062a)))))) (q (q (q (q (q (w 0x13c44a381188057 0xda17bc15d0233 0xf940278a850556 0x19140ab87dc860b) (w 0xc1e282850b0cae 0x29bc52f81b5132d 0x281a0dac63b060e 0x2b8c4cb404d809a)) (q (w 0xbbc1788928860f 0xc3e20c863e8613 0x18fc18ac07104b1 0x19a192c30f044e) (w 0x139a19ac333128e 0xbb457043498736 0x16fc403434f85de 0xbac1d083930b16))) (q (q (w 0x162c33b435785de 0x1b5c24d86da86eb 0xbbc17583d286ef 0xe0624b86da86f3) (w 0x1b7a1c1c4750f8d 0xc9619283818702 0x15b21c2c3650a5d 0x125c36f425184a2)) (q (w 0x86c23d861e8757 0xba41768423119e 0x1f2c1bc421b8dd6 0x70c34e42e9869e) (w 0xba436884110436 0x1b9c1eb86cd0dd6 0x108a10dc6c9110e 0xd5a08fc411023e)))) (q (q (q (w 0x47c3688b1d0486 0x1b2419286810436 0x131210dc8870dce 0x86c26383d709d2) (w 0xd3e0fa879085d3 0x131c26186d505d2 0x86c1eb83250d02 0xe2c3b08b1c85d3)) (q (w 0x7d41a786d507a2 0x3541288114869f 0x7440e781bf01b2 0x25fc394827b0c3e) (w 0xbb434e8aa9139e 0x6e41eb86cd00aa 0x136206ac3250d02 0x2c7406a840d0daa))) (q (q (w 0xba41a78533034a 0x86c1eb83250d02 0x1e0434040d58dd6 0x1c0a06ac0d5064a) (w 0x1a0444380d5036e 0x13f400340d5864a 0xedc2de838b0712 0x12b423184650706)) (q (w 0x86c06a8475110e 0x35626384c4800f 0x1e1c0800706ed 0x25aa08ac419162d) (w 0xe8c37385ff04ca 0x277c1c983790156 0x1a0417782eb0d92 0x23dc53441bf864a))))) (q (q (q (q (w 0xd5c2c682430b6e 0x118437386c9037e 0x10cc3b584970dbe 0x1b4400382ef05e2) (w 0x1b6c192868106ee 0x16441a488b6837f 0xc2444985b907b6 0x1eac36686eb0996)) (q (w 0xbbc17882ed10ca 0x104400386e7037e 0x3fc45b41d1837e 0xf6c219876b08b6) (w 0x175c2df85cd0a2e 0x1ac42658309054e 0x1a0400381bf00aa 0x44c52a40ff864a))) (q (q (w 0x3fc37584330412 0x74434e830f0a5e 0x1a0400386e706ee 0x260c1d540ff864a) (w 0x69400386db0866 0xddc07f83250d02 0x3fe1028108800f 0x6da089c2bb1545)) (q (w 0x67c0f041bf8866 0x67c504846883a3 0x1442104c8291156 0x35210dc52d098e) (w 0x2a6c3a040d58a5a 0xba620c87dc84a3 0x1c1ef83dd099d 0x4de09b862085d7)))) (q (q (q (w 0x235a083c3e9020d 0x3f4328416582ca 0xb640d5817685db 0x5de2bb853d05b6) (w 0x19420d5c50b1165 0x25604a82ed0f7a 0x8da16cc91f0501 0x1be42bc82cb0eb2)) (q (w 0x53456187408597 0x159416c82cb07f2 0x8bc2af855b0b22 0x2c40f0860d032e) (w 0x11443de80710156 0x7b41768095082a 0x25632883d70d56 0x1a4c17689b30ca1))) (q (q (w 0x1cfa04ac1ab012a 0x172c31042cb8282 0xbb605887bc85b3 0xf6c3aa83ad0e25) (w 0xbbe17680eb012a 0x22fc198883b1211 0x209435587070af2 0x3ac3168095000a)) (q (w 0x952176c2ed05de 0x154a176c2ed02a6 0x106417642ef834a 0xb4c115874085db) (w 0x2c5411b858b0b3e 0x24fc09983110df2 0x254383841904aa 0xbbc34982ed0c1a))))))) (q (q (q (q (q (q (w 0x162c1d3839685e3 0x22041b4856f0552 0x1e41f28249120e 0x1be431686c1067a) (w 0x53c0ad83310676 0x95445f83110266 0x1c4c1c18741127e 0x2c177869305e2)) (q (w 0x183404a87070e3e 0xaa6455800705da 0xbbe3aa8b05083d 0x18340a188ed0bdd) (w 0x150c03982dc85e3 0x1b042c982490aee 0x2ac349814d11fa 0x1c1c3de89b308a2))) (q (q (w 0x3ac176860d012a 0xbc437c8b150bde 0x23b417682a901d6 0x100c4af407381d6) (w 0x13ac0bd886f0e82 0x22c165860d0df2 0x1a4c00580130256 0x3ac209814f120a)) (q (w 0x1c1c1b580730e26 0xbb415486f9012a 0x562039c0eb11da 0x2443af408b8826) (w 0x3ec594408b8116 0x10642c781950156 0x1c4c3f38755160a 0x1be41b582ed0116)))) (q (q (q (w 0x1cc04a87070552 0x1540b889048117 0x10640ca81a301f6 0x1be41b587130fce) (w 0x17bc09a80950e0e 0x4ae31682ed0c1a 0x10aa0acc24905b1 0x157c1ed8591064e)) (q (w 0x5c61b58a750b2e 0x8d41e283db0849 0x212c2b485910b32 0x5c412182e3053e) (w 0x3a40ac86c102b6 0x1a4c20985ef026a 0x6f412d413586d6 0x1c4049832b013e))) (q (q (w 0x1e409a86ab0f7a 0x183400580051366 0x25438386f905da 0x1cc045812b0c5a) (w 0x2b409a40938552 0x14f44264135844e 0xf24198883682e3 0x1542bc81710b36)) (q (w 0x209435581350d26 0x4ac209809301ca 0xdac039862d0116 0x25438380050df2) (w 0x1ce15482ed0c1a 0xbba045c249026d 0x109a049c7130fce 0x1cc328412b831a))))) (q (q (q (q (w 0x4de00387a2826b 0xbea0b8c0070a61 0x1c000417b800e 0x68e00385808003) (w 0x12ca006c0070019 0x1c0c94235800e 0x64e09d862c800f 0x1d212dc4750879)) (q (w 0x14142164075836e 0x97e20c825e836f 0x24ca033c33300cd 0x105c32a42a98672) (w 0x92c25842cb87ee 0x4ae208812a85c7 0x254a176c1550569 0xe414142ef834a))) (q (q (w 0x24ec16d40398502 0xb6e30080c48507 0x45420c89eb0e61 0x4cc2d5807104aa) (w 0x8c39842f18192 0x187412a825d0222 0x4460a281390266 0x18040d8822504ed)) (q (w 0x17c02a8a3305ce 0x95408a80f88363 0x4cc17881110362 0x3e63ad81450192) (w 0x18c0cf8a3305b5 0x8cc42c895313a6 0x32420d813301f2 0x4bc4e287308193)))) (q (q (q (w 0x45407cc07104aa 0x51609981118832 0x46642c81330231 0x51408c41b18836) (w 0x214c00a41198836 0x4cc3b1825508a2 0x5608c89630b56 0x4543b182550e61)) (q (w 0x5164c3831e8233 0xa6450681190695 0x32420d8133002a 0x5de0e68176802b) (w 0x16fc06888a509e5 0xe5c2c9858b0ac2 0x2b42198aaf0622 0x25aa0e6c1ad049a))) (q (q (w 0x20fc14342258626 0x1d9446a42558a92 0x65c114425d9096 0x6e417081dd0486) (w 0x15a44258287053e 0x432114c1ed0abe 0x1efa05ec2cf017a 0x7740cb863b150a)) (q (w 0x31412182c9039e 0xa7c166860105ce 0x1540288133122e 0x88410a83d080a3) (w 0x85624b85b2821b 0x13520d8c1b10ff5 0x1120bfc18102fe 0x61c0bf40458982)))))) (q (q (q (q (q (w 0x3b407585b282ff 0x4fc315876311da 0x1afc3278a3712d2 0x29e2076c1330836) (w 0x4fe16282c9122e 0x3b457780ed0266 0x604064860a8303 0x50c444860a8303)) (q (w 0x4fc07681810bda 0x4cc07681430c16 0x29e209fc1810bda 0x4fc13682670ce6) (w 0x6042f681430c16 0x182a09fc0ed0266 0x4f409c85ed0062 0x3b409f862b0c9e))) (q (q (w 0x54c01840ed8266 0x29e209cc9b70063 0x54c48b89451356 0x1d8c15485b2827b) (w 0x1940fb413f82a6 0x2dc1fa82670b66 0x4fc0a98917066a 0x5d4142406584fa)) (q (w 0xcd431582ab01d2 0x16842a2853d0b9e 0x1c1457482d30b52 0x3b424e80651312) (w 0x1cec01885ed02a6 0x1ce2018c139027a 0x54c37b83a111ae 0x54c16640318062)))) (q (q (q (w 0x12aa018c0310d52 0x19600f80218042 0x1e92018c0310c9d 0x2de20e835b0622) (w 0x4e6018841b13e1 0x154455850d00c9 0x4f63d0864e80cb 0x12bc22981db0871)) (q (w 0xb8412187a50622 0x4e409e81c5039e 0x182c37b80ad0552 0x142c35484330062) (w 0x19402a86910a5e 0xf42032c3850a5e 0x16a426485611136 0xe1209fc41f0796))) (q (q (w 0x4e40328739039a 0x15434880310c16 0x12b4010858280cb 0x126439a80550a5e) (w 0x19620a80650e56 0x3bc254818b0279 0x2bb457481610b1e 0x106c24e898b1052)) (q (w 0x2b4032870501da 0x15434880310c16 0x24fc32740ef8e72 0x162c11b81398622) (w 0x1a4407682d30b3e 0x1c14018860b00aa 0x8d209ec6f700ca 0x163c1b088db0a8e))))) (q (q (q (q (w 0x193c45d847503da 0x4f439d80350d52 0x1c6c07787350ff2 0x2b4032870501da) (w 0x1a44018860b0dee 0x111c0cc40ef80aa 0xc8c00b81af046a 0x3340688ab509e6)) (q (w 0x150c2b0859f0b7e 0x2b408785930b16 0x3bc09c8017849a 0x19438280ed0e36) (w 0x1a44018860b0dee 0xc420d89f100aa 0x206c1e684da8063 0x1960f9852d05fa))) (q (q (w 0x192077c4190be9 0x6b2032c4e10926 0x5e209cc0ef0746 0x4e4549406580ca) (w 0xdac0ea41398822 0x162c314413d8a5a 0x94c09c88fd14ce 0x58615389008287)) (q (w 0x11620bac46f0d79 0xe4c1888433163e 0x111400383db1082 0x15431e86350a5a) (w 0x1e4e9864506d6 0x94c00381610cad 0x8c402a863b0c7a 0x1e20c813906fa)))) (q (q (q (w 0x4e4129813d0c89 0x8c41be805502ea 0x12840a1864482f3 0x1b1a0a1c13904a6) (w 0x5e40a186b7157e 0x8c409c837d00aa 0x2c7c47087e882f3 0x2ac0c0caa904fa)) (q (w 0x2a4c20c800702f2 0xdd43694007882a 0x10cc37f89650622 0x6b409e86870e0e) (w 0x4e445081430942 0x23f209ec7f7035a 0x191431d81438f3a 0x20840e541798c72))) (q (q (w 0x18f401a86390c8a 0x1fdc09e827902f2 0x8c400381ad0272 0x1e20a8a930832) (w 0x1e00380c91525 0xb4a09ec2c302c5 0x740864179870e 0x2c744e7827b044a)) (q (w 0x1c4e980550a5a 0x200414f8042821b 0x4f430a83e30302 0x58c30a40439552) (w 0x195c4008343053e 0x94c3228043061a 0x5d4554807505f2 0x1c1188055021a)))))))) (q (q (q (q (q (q (q (w 0x2a4c20a84190272 0x14fc01589408087 0xae09c852d017a 0x18541f182a51001) (w 0xc443ea82230056 0x195c4e989ab002e 0x19440bc86390c92 0x14b428483bb0c76)) (q (w 0x4e40d682310942 0x191402180071142 0x167c1b38018802f 0x66296841f027e) (w 0xbaa00bc419002d 0x2b1c43382130646 0x32c066841f05a6 0x162c2a1859f0b7e))) (q (q (w 0xae05682370b26 0x1f5412d8a530e51 0x274c186861512ca 0xf8c188863d0fba) (w 0x9e431c852d0056 0x6432283db035a 0x1fdc32a82790c72 0x10c0d680070272)) (q (w 0x8b200bc419002e 0x9cc14640cb9442 0x1bc0d383170052 0x14b416184f504c6) (w 0x1be02186388053 0xf8c3ee80290c29 0xac188896505f2 0xf8432b89d3035a)))) (q (q (q (w 0x1bc32281ad0032 0x4e43fb80c10caa 0x10c4508017000e 0xae433f40298832) (w 0xae33f892d02ae 0x125c3a181570e7d 0x1be3628739006a 0x2a82060c4190c79)) (q (w 0x641f080c1006a 0xac056806f049a 0x10c0d680070272 0x2cb2015c029002e) (w 0x1b940938219137a 0x38c37f801914da 0x1adc12680ad006a 0xac36787090d0e))) (q (q (w 0x1c09c80170052 0x10545498043035a 0x8ca00bc0c9000f 0x1c00b841903ae) (w 0x6ec47f40078822 0xf841b584cb0002 0xb4c2cf85d70b16 0x171417183948003)) (q (w 0x3ba00bc7490a72 0x10c403a4007800e 0x106405080068033 0x1c20c89d2800f) (w 0x2142c48136800f 0xae01887108053 0x1fa2018c1030e0d 0x1c0d281810166))))) (q (q (q (q (w 0xdec2d140438c76 0xf8c1888ab508a6 0x3cc089406f80a6 0x284c4cc818700eb) (w 0x1bc30a8ae3132a 0x14b431d80430c72 0x22b456a86430c82 0x10cc20c87dd14da)) (q (w 0xfdc41786388087 0xa2c0cb8b1f08a6 0x10cc3ee80430f9e 0x191c31e86550742) (w 0x412021c4190c86 0x284021406f84ca 0x12c0e240438832 0x18c0ef807b153e))) (q (q (w 0x18f402687dd0956 0x10c09986e1141a 0x128432840438832 0x12e31e865507ee) (w 0x10e20c804313a5 0x1bbc08d800b0389 0x10a026c00703be 0x13c44cc40438822)) (q (w 0x4cc48b81170ff6 0x2c9400f407b800e 0x8a2060c055010b 0xdac542891b0b32) (w 0x18e417b863b0c2a 0x6b420c86470c8a 0x1054003804300aa 0x10c0288ae481df)))) (q (q (q (w 0x11e40004051800e 0x208410b83a10b42 0x195c186836b0caa 0x191417b8615036a) (w 0x1c0d686470c6a 0x10c077803504fa 0x104420a841900a2 0x95c0fa823a8003)) (q (w 0x10e0008007034a 0x21c27181ff1399 0x14600380010862 0x1241b6843101a9) (w 0x7fc059879081df 0x2aa40f08069030a 0x10c000852d0446 0x41600381a50fd6))) (q (q (w 0x1c08282611639 0x2f646780bc820b 0x4360e883530fa9 0x14b408689ab0445) (w 0x3bc00341138002 0xf8c16540ef8002 0x45e323863d054a 0x195c08b80bd0c29)) (q (w 0x10c1fb804b02f2 0xe84320863d0a5a 0x195a021c6470caa 0xfdc02581790226) (w 0x191431e8043020a 0x1bd432a83a10c76 0x132021c9d30c8e 0x4cc04c8a0d00c6)))))) (q (q (q (q (q (w 0x284021c6410086 0x99455480508097 0x82400380ef1332 0x13404287dc809b) (w 0x10c104804b01de 0x146c2b384e48087 0x63c00080070aa2 0x180422180c48097)) (q (w 0x4cc03d891700c6 0x26ac32b404d800e 0x434025804f1332 0x185431d86450c9e) (w 0x173c4e9800705ee 0x16843ee853d0b2a 0xf8c20f85a90b3e 0xbdc32a86150742))) (q (q (w 0x1bd400386470c8a 0x1392025c043009a 0x221c17080c10862 0x59410486470ea2) (w 0x4021804b04e2 0x482021c419000e 0x7843c080b300d2 0x1c0d28aa9081a)) (q (w 0x9d40db404b8002 0x410782bd0752 0xb0404b81de809b 0x14b402681e3037a) (w 0xa7c165404d821a 0x37c02b816e80a3 0x134c1c688cf076e 0x86429280a7011a)))) (q (q (q (w 0x7e40c7810d0096 0x4021804d0a96 0x12c0d68051000e 0x10c02686e50132) (w 0x12c24781e28097 0x14b4086804d0602 0x36a025c0010086 0x12c3ee404d82de)) (q (w 0xaec17c81248097 0x40258043041e 0x10c296810d060e 0x12e20c82e90096) (w 0x784026c0630099 0x13ec00280a3089a 0xdb4135801d126a 0x10c26d820f0092))) (q (q (w 0x1c02580010412 0x19417e821a80a3 0x2ea032c0010412 0x161414b80e5053e) (w 0x13fc27c824308d6 0x6f400080990a5a 0x234026879280d3 0x28a414b8a490212)) (q (w 0x90c27d846b0b0a 0x107c2d485771666 0x298422680690736 0xecc31e809905f2) (w 0x8242968223037a 0x14403286e50002 0x136021804b000e 0x31c05480dd0a69))))) (q (q (q (q (w 0x19600080070a5a 0x4296820505a9 0x167427b80d480d3 0x31c0b7803300ca) (w 0x14b411181bd00d2 0x10c00380010412 0xecc02684671246 0x14b40288223037a)) (q (w 0x824003804300de 0xce20c80010096 0x136c03a89350091 0x12600080070a5a) (w 0x221c1d982150d95 0x257410c81bd0382 0xcc0248223057e 0x12c104852d0086))) (q (q (w 0x10c410740338002 0x400c40498002 0x14b411181bd003e 0x7e02480010033) (w 0xec4255851f09a9 0x6744e6820109a2 0x22ac00087f50a5a 0x7c3fa843101fe)) (q (w 0x10c000852d0092 0x10a025c4190066 0x12c104801f803e 0x12400c404b8066) (w 0x6600080430066 0x643fa819d1399 0x1352026c0430066 0x14009820109ea)))) (q (q (q (w 0x641048431009a 0x12c02480010a5a 0x106432380430066 0x1c1598550800b) (w 0xc0200cc0050086 0x14b43d6807f04e2 0xce01a8001000e 0x9b4589810d0ea1)) (q (w 0xcc29680190446 0x10c0028001000e 0x135200cc00503ae 0xc040ce84010862) (w 0x1fd400f80490412 0xd4000852d0032 0x88a00cc043000a 0x640a9891715ea))) (q (q (w 0x14b402180050066 0x2ad2000c0070002 0x1054000400591a6 0xa9412e40018822) (w 0x66000822a800f 0x7e00083470cd9 0xce0008b111109 0x13b201ac58b021d)) (q (w 0x14542e98749100a 0x132c15384ab0906 0x18c37780568087 0x12e000852e8093) (w 0x2a92026c5370345 0x233c05a40518206 0x407a83f906de 0xd04243804c80af))))))) (q (q (q (q (q (q (w 0x2832026c5d50a32 0x18c12c406585de 0x15e11e805680d3 0x1ed42d4847702ed) (w 0x161538ab5000a 0x1be291824b1615 0x1c4203ac13310ed 0xf203dc70507b2)) (q (w 0x158c12a403d8002 0x41ad40858ab2 0x25e24187c4811b 0x10e00088a90085) (w 0x44c080010785 0x132404b88b88147 0x2b4445782a70486 0xad204bc0410d32))) (q (q (w 0xb1c2a840a782d2 0x2ce09981d88153 0x1a205dc0ed0e21 0x68408740698002) (w 0x1ab42fd88b5049a 0x65c06840bd8dea 0xb7c3ff83bc8183 0x29e00080a70eda)) (q (w 0x7c0c683510631 0x7e000876d084e 0x7da01fc063007d 0xfc17289cf043a) (w 0x3e201fc2e700c6 0x11443a980638002 0x266206ac001018f 0x180417289cf13ca)))) (q (q (q (w 0xb6a06dc7dd05ce 0x376038844303a2 0x31e00080c701b5 0x169a001c0030c8d) (w 0x59c37a40db937a 0x125c03980db0552 0x54c01580550e5a 0x75c06387dd029a)) (q (w 0x66c2d0809281bf 0x29cc07482510556 0x534071875508ea 0x2c0c26b852f02a6) (w 0x37c06384970fba 0xae0eb80010056 0x24e00080550629 0xac4d58b470f41))) (q (q (w 0x11c206fc00113a6 0x1c425682911302 0xf5402540ed8002 0x10bc013810b10d6) (w 0x37c3ad80ed0352 0xac06389d3029a 0x3b6000835481bf 0x4ba077c00106b1)) (q (w 0x409640f58002 0x3fe00085c881f3 0xdca082c0010385 0x44d641098002) (w 0x4360008a008217 0xef2089c0010281 0x42e141178002 0x48600084488237))))) (q (q (q (q (w 0x200a092c0010e89 0x40af412d8002 0x4e600082d6825f 0x96209ec00103f5) (w 0x4023413f8002 0x50600085b0808f 0x2da0a2c0010289 0x201441840018002)) (q (w 0x17d428d81970dea 0x26ac5a280c702ba 0x2a40b640b78056 0x146c034819f0512) (w 0x37c0638055016e 0x30a054c02b1356 0x31c02a80a902a6 0x1912054c02b1356))) (q (q (w 0x14f42ca85cf060a 0x16a42cf85a107ae 0x195430a8985020e 0x19140e683d6816f) (w 0x12b4126845b0106 0x2c8405b815d0bea 0x2a432b80c70caa 0x1a42ee863b01be)) (q (w 0x37c44380550056 0xc01580930056 0x43c30540038056 0x29c00f402b8e72) (w 0x20e4e9815b003f 0x191c099803f0361 0x4cc06a89d2807f 0xa22053c0030127)))) (q (q (q (w 0x17c17f86010886 0x2c411c40a98606 0xfe01f8002816f 0x2a609980a90029) (w 0xfa061c13301a9 0xc05381d70152 0x1c40e4875a8007 0xfe31c892d0c06)) (q (w 0x342001c0550006 0x2a608780a78dd2 0x65c07183110201 0x56c06a40c78156) (w 0x190a06fc7dd0006 0x5a40cb85f51062 0x12b40ec8a2708b6 0x40632a80df0006))) (q (q (w 0x4040ad80dd003d 0x20a00fc00301be 0xc06f801f110e 0xfa001c00303e2) (w 0x462001c00300aa 0x2acc042401f8292 0x3ac05b403f94ea 0xb64559825c80ab)) (q (w 0x20e12586330fca 0x15bc1bf858b0051 0x92c46a89db0f06 0x21602a834a8053) (w 0x1d8c0a280b10cbd 0x2de038812a8163 0x12d206ec7630b4d 0xa0a06fc43b086a)))))) (q (q (q (q (q (w 0x127c2ae40eb894a 0x19744764101894a 0x1dc0a387630bc6 0xc352869b090a) (w 0x4c403a40778266 0x53c08940758266 0x183412481788227 0x1d404c41198fce)) (q (w 0x4ae188881480eb 0x17f44d183a30b1d 0x4e2098c61d003e 0x4bc2fa413982a2) (w 0x3c6078863c828b 0x502018c0310e11 0xc4380414192fa 0x34c15280ea8063))) (q (q (w 0x3ae5908a410c62 0x65422f81030c61 0x6b4018836b01d6 0x189c04e80068063) (w 0x2c2003c0310e2a 0x45a018c0470292 0x1bb204ec133119e 0x524023876300aa)) (q (w 0x268c1b18868808f 0x1adc176821f0bfa 0x1874363816b035a 0x14ec1164055844e) (w 0x3ae07e87bc8163 0x15f203bc0770c75 0x1d4004800f0026 0x182c045862a8013)))) (q (q (q (w 0x1d6001838e801f 0x6b40468acd023d 0x7c0a040fd80e2 0x36c15480070207) (w 0x2c34581805100e6 0x89c45581ad0fba 0x38c0a78898800f 0x2b40ac814314e6)) (q (w 0x6b4125860b14ee 0x5640a08a7280a3 0x4d4306807901b6 0x1c1348051092e) (w 0x1f740d6807112de 0x1d44558227161a 0x3a407b40079606 0x29cc03d82a500a3))) (q (q (w 0x924056814280f3 0x1e400f860b13e2 0x246a03cc1ad06d6 0xc539857900a2) (w 0x36c08180519606 0x1e424b871300e6 0x12c052850306d6 0x1d458181ad0fba)) (q (w 0x3f203cc2271156 0x3a442585690b22 0x44c0528a73054a 0x1e43ee896f0096) (w 0x1d44558b03000e 0x4a40428ada800f 0xd7202fc05f0266 0x3d40f082a9018e))))) (q (q (q (q (w 0x7b43ee807100c6 0x1c099801b1606 0xaa404a80da800f 0x1ee1f4810080f3) (w 0x1c44305801f14e6 0x21655b8249092e 0x7c071836b00a1 0x214389860d00f2)) (q (w 0x1f7455b81ad0492 0xc1c7800704a2 0x1e2028c8ab1606 0x12c25d83b50902) (w 0x2adc037824900a2 0x944581838f0fba 0x1c45582270006 0x2bdc00f865080a3))) (q (q (w 0x2ec24b87131672 0x1f040f04085871e 0x1c422880f501ca 0xe3c15381ed0fba) (w 0x14409982511606 0x32a003c003000e 0x45406e40518156 0x2960038018812b)) (q (w 0x3d2039c0730129 0x4cc001805f00a2 0x2ee0528250812b 0x65c0a581e70f0d) (w 0x182c0f08063015a 0x1ec539801f0206 0x125c0d6864f00e2 0x1d458182270006)))) (q (q (q (w 0x1514026407b8176 0x23741228247001a 0x12f40cd857111b2 0xa9c3168b0101d2) (w 0x462006c71f0cde 0x1e4071800d003e 0x1cd43288071035a 0x29458180bb00f6)) (q (w 0x21454888ab00ea 0x53c088400d8006 0x1c402889ae80f7 0xac05384f280a3) (w 0xae0d68a770c16 0x125c027807901c5 0x1ec53980510056 0x162c2ca85cf0e92))) (q (q (w 0x15c42b985590ac6 0x944586854f0ade 0xc455806f0fba 0x1d40068b03044e) (w 0xcc4030402b814a 0x165401b83c70bda 0x3a4007856f0ae2 0x18342b8808a801f)) (q (w 0xed400784970336 0x38c53980e907ca 0x94426b807b054e 0x29403a8b030fba) (w 0x1e006802b000e 0x3e2f6813b0c55 0x3c015c11b0e8d 0x3424b807b00c6))))))))) (q (q (q (q (q (q (q (w 0x1d43ee80070266 0x17bc0398192801f 0x18a01bc133101a 0x1d400780370056) (w 0x1f740038133001a 0x18744c781ac800f 0x268c0a1400d8062 0x1adc006821f035a)) (q (w 0x1a6c1138b2101e2 0x36001863d0d8a 0xc2c117853b0afd 0x2ac0f081970046) (w 0x6c02f80f50742 0x1a6c0f6800d0266 0x1ae431e86c50d66 0x9a2006c0190006))) (q (q (w 0xc44194400f8d66 0x3c2fe893f035a 0xc31e86c50d36 0x1cc2006c019001a) (w 0x3e154892f137a 0x4ac3bc401b80e2 0x1a8c4d8836b00a6 0x7c30d81ad0036)) (q (w 0x8e03880770d4a 0x107c08182a91361 0x2b400b85a3150e 0x1c401185fb035a) (w 0x1a9403b86a70d42 0x3400389ab044e 0x17a200bc63b0d5a 0x22d40d68311006a)))) (q (q (q (w 0x5c134893f0bf6 0x3434f86ad0c76 0xc8409b4017800e 0x39c3a4817109e6) (w 0x15cc05783e706fe 0xb644ed825d0f06 0x15c30a82a50c42 0xaa44de857d0102)) (q (w 0x18d432083f7000e 0x340d68b210c92 0x89c00b80030caa 0xc615181828057) (w 0xa0416e84f30636 0x15942b785bf0da6 0x156c2ac847f0b22 0x1f40be820d0abe))) (q (q (w 0x48c53681971332 0x1c4d5849d0096 0x126c31a83f703da 0x340d68b210c9e) (w 0x191411380170caa 0x283400189d30056 0xc113864700d2 0x156401f402b800e)) (q (w 0xd6038824b03da 0x89c01bc071027d 0xae015803f800e 0x34c15288730f99) (w 0x6c318857b0e12 0x16d42f44051803e 0x122c05c85f50fee 0x274c08f839b0956))))) (q (q (q (q (w 0xac00b8007001a 0x190432a822707ee 0x3600c803f0006 0x275a00bc1970eb5) (w 0x89c003800d006e 0x2b40588236801b 0x274a015c6a50bf6 0xde0038227006e)) (q (w 0x20cc423813900b5 0x24fa01fc0950496 0xc01f40538622 0x6b41f08130807f) (w 0x2c8407881070d6e 0x1b1c362863d0d72 0xc00682270d36 0xcb4029810e80af))) (q (q (w 0x132c4cf81ad0bf6 0x1a9431d86a10046 0x89c35786ad0a26 0x15c0018037001a) (w 0x184c05680008047 0x6b400f859f156a 0x20c038824b006a 0x638b87430cae)) (q (w 0x1f141a283a50111 0x132c2b58161096e 0xe406f81730366 0x173c4ba884b0502) (w 0x2bc2ac85630bae 0x23643c2856f0ae2 0x20ca01ac2a703da 0xd41fb824b00a2)))) (q (q (q (w 0x341138001035a 0x7b402b8003006e 0x4e42fe40018046 0x18f435c80c9002a) (w 0x35432b40158d66 0x1b82011c133001a 0x4cc01cca0d0092 0x156c07285208093)) (q (w 0x12401f805f01f2 0x1dc00a8023054e 0x1c11380010266 0x782000c003001a) (w 0x187400f85fd0182 0x14f42ca85cf009e 0x16a42cf85a10ac2 0x1c435b81ad05a6))) (q (q (w 0x18f435c8b2101e2 0x1a6c35f86c70d8a 0x60a028c003001a 0x156418e856f055a) (w 0x34401588310f0e 0x7845438197038e 0x17ec0d68103015a 0x1c41a1861b003e)) (q (w 0x144c352863b0d42 0x89c32d86af0d5a 0xdc222800d093a 0xae0288003000e) (w 0x33c4ed801b0dc9 0x1c5c01b8003008e 0xc8c0184047801a 0x15bc06688d5049e)))))) (q (q (q (q (q (w 0x1e1c2af85590a82 0x2b412580d11062 0x6b40238613002e 0x1c5c3a186571642) (w 0x1114006849d0cf2 0xac0288007006e 0xc4451f808c802f 0xc841ed80290212)) (q (w 0x13cc20f81ad067e 0x1d242d286450c2a 0x15cc2ba81790686 0x192432388d91642) (w 0xc11383f70caa 0xac00b82a70002 0x11dc0f5402980a2 0x203c28c835f02f6))) (q (q (w 0xe7c39c85f115fe 0x158c15383a1073a 0x23642b885cf0ade 0xd0c26b86248063) (w 0x2372018c03102f2 0x68c2bb853703ca 0x34a023c2a7009a 0xd7c02384bd001e)) (q (w 0x1c8c392867515fe 0x92c1228247104e 0x89c00f81390062 0x3e4b78071054e) (w 0x18143ad89ef0f79 0xc441cb82370156 0x15bc2c5893f00da 0x87c30888d902f2)))) (q (q (q (w 0xac00b81ad001e 0x3401b800100a2 0xa44b782270006 0x24bc4de817e801f) (w 0x13c38083650552 0x25bc038801f0c4e 0x2a427940318e22 0x1d2401886110c0e)) (q (w 0x158c2c585950b9e 0x15bc2b885730ab2 0x3c3cc871511b2 0xac00b8029035a) (w 0x3401b800100a2 0xd2a000c2270006 0x28140dc812d00b2 0x7840488285034e))) (q (q (w 0x3e407a856501ca 0xa9c01f805f0ab6 0x8c0248077002a 0x3411380010266) (w 0x60018007006e 0x2dc06783f30f05 0x144c31d807b0996 0x89c34d86af0d5a)) (q (w 0x3e0008003001a 0x1d0c32b807b0105 0x4001800d0d8e 0x1740214015801e) (w 0x15200bc6550c7a 0x5c0f886c500f6 0x34467800f002a 0xc00380370002))))) (q (q (q (q (w 0xd40e980b68047 0x5400b8023035a 0x233c0018227001e 0x3e00380370002) (w 0x554256845b0179 0x1c404680b70622 0x5600380010c76 0x6b430a810f0289)) (q (w 0x16542e78311009e 0x191401985630b16 0x23641eb856f0ae2 0x195431e864f0cae) (w 0x1c006822707ee 0x3c00081f10006 0x15543ad400d802a 0x1c038808d095a))) (q (q (w 0x262006c00d001f 0x3c0f8809d025e 0x40018037000e 0xdc0038887001a) (w 0x195401e86468003 0x24b2003c0010c72 0x3ac4b6400d8002 0x25bc03882a91476)) (q (w 0x56043827e801f 0xc00080650059 0x23408687da802f 0x6943ad87dc8047) (w 0x180a006c8ab001a 0x137404b40298002 0x9041cc402b8082 0x24fc3de83110156)))) (q (q (q (w 0x186400f82110bf2 0x7e343836b08be 0x6c34c821f02c1 0x1a243ca801f11f2) (w 0x18e445686970dea 0x3433f867d0056 0x10cc01480010006 0x47c1e784ba8037)) (q (w 0x12c00d80ef116e 0x4020863900e2 0x431c401b8052 0xf8400281ac803f) (w 0xc33f86891642 0x1a5c34c868b0cfa 0xcc423d40058002 0xae01780ef0c32))) (q (q (w 0x1a6401588870009 0x1c426b80190d0e 0x1a44014801b003e 0x1600680010cfa) (w 0x6655485870119 0x6e55481210de5 0x129c025851d116d 0xfb412f813d069a)) (q (w 0x3bc49f87d10676 0x34554800f0036 0x28c4e98071000a 0x6e4e98071001a) (w 0x3c25d801909b9 0x1c400d8aa90096 0x66002800d13a6 0x4200dc3710089))))))) (q (q (q (q (q (w 0x7fc00d81911052 0x12c1b280e10026 0x7428080b48027 0xfc43de8337099a) (w 0x2c00a8a3101de 0x2aa4218800f0046 0x274c4b78071001a 0x32005c0050032)) (q (w 0x2c00281a5144e 0x2e2198982800b 0x30c003864103b1 0x1e0028133001a) (w 0x5c007c05d10ed 0x10cc46280ff00c6 0xb40998007034a 0x1200cc001000a))) (q (q (w 0x694005401b8126 0xb400680190036 0x3a005c001000a 0x1c0998017119e) (w 0x6943ad800d000a 0x4002802d000e 0x5c009857c800f 0x38400a80630012)) (q (w 0x1c554804b06ca 0x14099802d0016 0x60008003001a 0xa3c0004003857a) (w 0x1e1498000800b 0x2004c0fb0001 0xa6c000400b81e6 0x3e2828000801b)))) (q (q (q (w 0x2009c29d0001 0x142c0004015852a 0x660de8000802f 0x200dc7f50001) (w 0x264c000401d820a 0xa60858000803f 0x2015c9910001 0x29c4000402d824e)) (q (w 0xc65968000805f 0x2019c1ab0001 0xec000403584de 0xee03f8000806f) (w 0x201ec52b0001 0x8fc000403f8312 0x10e15080008083 0x2022c09f0001))) (q (q (w 0x6fc0004047856e 0x9401487bc8003 0x6c49f8023004e 0x6e4e9803300e2) (w 0x8e2838203040d 0x42003c0070095 0x256c021803d0076 0x10c05f40118036)) (q (w 0x12a013c00f007e 0x4a014c7dd0042 0x203a013c00f004e 0x195c410861507ca) (w 0xce31e83f70c8a 0x5c14f802d006a 0x256c0138013002a 0x2d2009c0290036))))) (q (q (q (q (w 0x102c1c8832f0fc6 0x35c0b4806701b2 0x23c05f84bf04ee 0x82c17080170136) (w 0x11c0088023005a 0x6c3ee895b004e 0x279405f40118052 0x256c00b800d0086)) (q (w 0x13bc15783fa801b 0x16fc15688d505ba 0x11b42dd85d70aee 0x18f41fb86571042) (w 0x6c22286350c72 0xb440d681e9093a 0x18541588032802b 0x5200bc63d0cae))) (q (q (w 0x9c0098011001a 0xa400d87dd12b6 0x11c0598038801b 0x256c013800d0266) (w 0x743ee801b0052 0x312003c007001b 0xfc007801f0006 0x1852001c01b12b6)) (q (w 0x191432b8821023a 0x1400b82e10486 0x6c1d980310096 0x1f741688003005e) (w 0x216a001c00d000e 0x11c05986e10016 0x3400181330fba 0x2c72001c01d000e)))) (q (q (q (w 0x12a002c1a503fa 0x6c00180050002 0x61c01080368003 0x7bc0208025108a) (w 0x10cc3a68455167a 0x40d28019024a 0x6940ee801b0006 0x28400e801b0006)) (q (w 0x1e4c01540018036 0x612001c0710f7a 0x214c00d801900d6 0x6400180010012) (w 0x6c0008045031e 0x1c43f04003803a 0xc00080450032 0xbcc000c01d0036))) (q (w 0x3b417a80008007 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h40 h55 h59 h61 h87 h88 h95 h103 h107 h117 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1280,Z2370,Z3927⟩,⟨Z406,(R (R Z1469 u31 31) u61 61),(R u55 Z2716 55),Z4036⟩,⟨Z659,(R u98 Z1732 98),(R u127 Z3151 127),Z4124⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2145 98),Z3641,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),Z2465,Z3948⟩,⟨Z486,Z1501,(R u55 (R u40 Z2865 40) 55),(R Z4054 u107 107)⟩,⟨Z755,(R u40 (R u34 Z1811 34) 40),Z3223,Z4146⟩,⟨Z952,Z2229,Z3759,Z952⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),(R Z3968 u15 15)⟩,⟨(R Z561 u107 107),Z1535,(R Z2960 u123 123),Z4075⟩,⟨Z794,(R u40 (R u34 Z1917 34) 40),Z3437,Z4164⟩,⟨Z1057,Z2276,Z3859,Z1057⟩⟩,⟨⟨(R u103 Z335 103),Z1428,Z2678,Z3991⟩,⟨Z615,(R (R (R Z1654 u88 88) u95 95) u128 128),Z3012,Z4096⟩,⟨Z817,(R u40 Z2028 40),Z3579,Z817⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2332,Z3901,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1286,Z2377,Z3933⟩,⟨(R u1 Z424 1),Z1478,Z2776,Z4041⟩,⟨Z666,(R u98 Z1739 98),(R u127 Z3163 127),Z4131⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3697,(R u82 Z906 82)⟩⟩,⟨⟨Z139,(R (R Z1363 u31 31) u59 59),(R (R Z2486 u104 104) u128 128),Z3955⟩,⟨(R Z510 u66 66),Z1507,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z4060 u117 117)⟩,⟨(R Z771 u95 95),(R u98 Z1839 98),(R Z3227 u128 128),Z4152⟩,⟨Z967,Z2233,Z3764,Z967⟩⟩,⟨⟨Z262,Z1400,(R u55 Z2606 55),(R Z3973 u15 15)⟩,⟨Z565,Z1540,Z2965,(R Z4081 u107 107)⟩,⟨Z804,(R u98 Z1937 98),Z3488,Z804⟩,⟨(R u18 Z1082 18),(R (R Z2302 u47 47) u61 61),Z3866,(R u18 Z1082 18)⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z1433,Z2682,Z4004⟩,⟨Z628,Z1659,Z3017,Z4100⟩,⟨Z822,Z2065,Z3595,Z822⟩,⟨Z1235,Z2345,(R Z3907 u107 107),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1302 18),(R u127 (R u103 Z2416 103) 127),Z3938⟩,⟨(R u65 Z443 65),Z1490,(R Z2801 u117 117),(R Z4045 u117 117)⟩,⟨Z701,Z1746,Z3196,(R Z4136 u117 117)⟩,⟨(R u82 Z912 82),Z2166,Z3722,(R u82 Z912 82)⟩⟩,⟨⟨Z185,Z1369,(R Z2537 u117 117),Z3959⟩,⟨Z539,Z1516,Z2922,Z4065⟩,⟨(R Z776 u95 95),Z1852,Z3317,Z4156⟩,⟨(R u82 Z998 82),Z2266,Z3817,(R u82 Z998 82)⟩⟩,⟨⟨Z289,Z1407,Z2636,(R Z3977 u15 15)⟩,⟨Z598,Z1546,Z2992,Z4085⟩,⟨Z808,(R u103 Z1997 103),Z3498,Z808⟩,⟨(R u82 Z1108 82),Z2315,Z3875,(R u82 Z1108 82)⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z1439,Z2697,Z4010⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),(R (R Z3094 u59 59) u64 64),(R Z4115 u107 107)⟩,⟨Z829,Z2100,Z3615,Z829⟩,⟨Z1259,Z2359,Z3916,Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1322 82),(R u127 (R u103 Z2428 103) 127),Z3944⟩,⟨(R u65 Z450 65),(R Z1496 u95 95),(R u63 (R u55 Z2811 55) 63),Z4049⟩,⟨Z720,(R Z1796 u107 107),(R (R Z3201 u61 61) u64 64),Z4142⟩,⟨(R Z940 u23 23),(R (R Z2196 u47 47) u59 59),Z3739,(R Z940 u23 23)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1388 u95 95),(R u34 (R u18 Z2560 18) 34),(R Z3964 u15 15)⟩,⟨Z546,Z1530,(R (R Z2938 u59 59) u61 61),Z4070⟩,⟨Z790,(R u103 Z1893 103),Z3333,(R Z4160 u117 117)⟩,⟨Z1023,(R Z2271 u107 107),Z3840,Z1023⟩⟩,⟨⟨(R u87 Z329 87),Z1424,(R (R Z2646 u119 119) u123 123),Z3984⟩,⟨Z610,(R (R Z1629 u31 31) u64 64),Z2998,Z4092⟩,⟨Z812,(R (R (R u103 Z2008 103) u104 104) u119 119),Z3572,Z812⟩,⟨(R u82 Z1121 82),Z2328,Z3895,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z1445,Z2706,Z4015⟩,⟨Z654,(R u98 (R u65 Z1695 65) 98),(R (R Z3118 u123 123) u128 128),(R Z4120 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2116 u107 107),Z3620,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1268,Z2365,Z3923,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1282,Z2371,(R Z3929 u107 107)⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2753,Z4037⟩,⟨Z660,(R u98 Z1735 98),(R u127 Z3153 127),Z4127⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2148 98),Z3651,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1332 82),(R (R Z2482 u104 104) u128 128),(R Z3950 u107 107)⟩,⟨Z488,Z1502,(R u55 Z2866 55),Z4055⟩,⟨Z757,(R u40 (R u34 Z1812 34) 40),(R Z3224 u128 128),Z4148⟩,⟨(R u87 Z960 87),Z2230,Z3760,(R u87 Z960 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1394,(R u98 (R u82 Z2587 82) 98),(R (R Z3970 u15 15) u107 107)⟩,⟨(R Z562 u107 107),Z1536,(R Z2961 u123 123),Z4076⟩,⟨Z795,(R u40 (R u34 Z1918 34) 40),Z3439,Z4167⟩,⟨(R u87 Z1063 87),(R (R Z2297 u47 47) u61 61),Z3860,(R u87 Z1063 87)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z1429,Z2679,Z3992⟩,⟨Z616,(R (R Z1655 u95 95) u128 128),Z3013,Z4097⟩,⟨Z818,(R u40 Z2031 40),Z3589,Z818⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2333,Z3902,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1287,Z2378,(R Z3935 u117 117)⟩,⟨(R u65 Z434 65),Z1480,Z2793,Z4042⟩,⟨Z669,(R u98 Z1740 98),(R u127 Z3166 127),Z4132⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3716,(R u82 Z907 82)⟩⟩,⟨⟨Z141,(R (R Z1364 u31 31) u59 59),(R (R Z2487 u104 104) u128 128),(R Z3956 u117 117)⟩,⟨Z512,Z1510,(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),Z4061⟩,⟨(R Z773 u95 95),(R u98 Z1840 98),(R Z3229 u128 128),(R Z4153 u117 117)⟩,⟨(R u18 Z981 18),Z2242,Z3765,(R u18 Z981 18)⟩⟩,⟨⟨Z275,Z1401,Z2623,(R Z3974 u15 15)⟩,⟨Z588,Z1541,Z2966,(R Z4082 u107 107)⟩,⟨Z805,(R u98 Z1948 98),Z3489,Z805⟩,⟨(R u18 Z1088 18),Z2303,Z3868,(R u18 Z1088 18)⟩⟩,⟨⟨(R u87 Z343 87),Z1436,Z2690,Z4006⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z3071,Z4101⟩,⟨Z823,Z2076,Z3596,Z823⟩,⟨Z1236,Z2356,Z3909,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1308 18),(R u127 Z2418 127),Z3939⟩,⟨(R u65 Z446 65),Z1493,(R Z2802 u117 117),Z4046⟩,⟨Z706,(R Z1769 u39 39),(R (R Z3198 u61 61) u64 64),Z4137⟩,⟨(R u82 Z914 82),(R (R Z2191 u47 47) u59 59),Z3724,(R u82 Z914 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1370,(R Z2539 u117 117),Z3960⟩,⟨Z541,Z1527,(R (R Z2933 u59 59) u61 61),Z4066⟩,⟨Z777,(R Z1875 u39 39),Z3318,Z4157⟩,⟨(R u82 Z1000 82),Z2267,Z3823,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1413,(R (R Z2641 u119 119) u123 123),(R Z3978 u15 15)⟩,⟨Z599,Z1551,Z2994,Z4086⟩,⟨Z809,(R u103 Z2002 103),Z3525,Z809⟩,⟨(R u82 Z1109 82),Z2320,Z3876,(R u82 Z1109 82)⟩⟩,⟨⟨(R u40 Z372 40),Z1441,Z2699,Z4012⟩,⟨Z650,(R u98 (R u65 Z1689 65) 98),(R (R Z3096 u59 59) u64 64),(R Z4117 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2109,Z3616,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1262,Z2361,Z3918,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),Z2435,Z3945⟩,⟨(R u65 Z452 65),(R Z1497 u95 95),(R u63 (R u55 Z2817 55) 63),Z4050⟩,⟨Z721,(R u40 (R u34 Z1800 34) 40),Z3208,(R Z4143 u117 117)⟩,⟨(R u87 Z948 87),Z2223,Z3741,(R u87 Z948 87)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z3965 u15 15)⟩,⟨Z550,Z1532,Z2947,Z4072⟩,⟨Z791,(R Z1903 u117 117),Z3337,(R Z4161 u117 117)⟩,⟨(R Z1046 u23 23),(R Z2272 u107 107),Z3841,(R Z1046 u23 23)⟩⟩,⟨⟨Z331,Z1425,Z2647,Z3985⟩,⟨Z612,(R (R Z1630 u31 31) u64 64),Z3001,(R Z4093 u117 117)⟩,⟨Z813,(R (R (R u103 Z2009 103) u104 104) u119 119),Z3574,Z813⟩,⟨(R u87 Z1167 87),Z2329,Z3896,(R u87 Z1167 87)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z1446,Z2710,Z4016⟩,⟨Z656,(R u34 Z1719 34),(R (R Z3119 u123 123) u128 128),(R Z4121 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2122 34),Z3632,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1273,Z2367,Z3924,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1283,Z2374,Z3930⟩,⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),Z2755,(R Z4039 u107 107)⟩,⟨Z663,(R u98 Z1736 98),(R u127 Z3154 127),(R Z4128 u117 117)⟩,⟨(R u82 Z902 82),(R u98 Z2151 98),Z3670,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1337,(R Z2484 u128 128),Z3951⟩,⟨Z491,Z1503,(R u55 (R u40 Z2869 40) 55),Z4056⟩,⟨Z759,(R u98 Z1827 98),(R Z3225 u128 128),Z4149⟩,⟨(R u87 Z961 87),Z2231,Z3762,(R u87 Z961 87)⟩⟩,⟨⟨(R u65 Z238 65),Z1395,Z2594,(R Z3971 u15 15)⟩,⟨(R Z563 u107 107),Z1538,(R Z2962 u123 123),Z4077⟩,⟨Z796,(R u34 Z1922 34),Z3452,Z796⟩,⟨(R Z1074 u117 117),(R (R Z2299 u47 47) u61 61),Z3861,(R Z1074 u117 117)⟩⟩,⟨⟨(R u87 Z340 87),Z1430,Z2680,(R Z3996 u107 107)⟩,⟨Z618,(R (R (R Z1656 u88 88) u95 95) u128 128),Z3015,Z4098⟩,⟨Z820,(R u40 (R Z2032 u39 39) 40),Z3591,Z820⟩,⟨Z1196,Z2339,Z3903,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,Z2379,Z3936⟩,⟨(R u65 Z437 65),Z1482,Z2794,Z4043⟩,⟨Z694,(R u98 Z1742 98),(R Z3175 u117 117),Z4134⟩,⟨(R u82 Z909 82),(R u98 Z2158 98),Z3718,(R u82 Z909 82)⟩⟩,⟨⟨Z172,(R (R Z1366 u31 31) u59 59),Z2499,Z3957⟩,⟨Z522,Z1513,(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),Z4063⟩,⟨(R Z774 u95 95),(R u98 Z1841 98),(R u127 Z3255 127),Z4154⟩,⟨(R u18 Z983 18),Z2261,Z3771,(R u18 Z983 18)⟩⟩,⟨⟨Z287,Z1404,Z2624,(R Z3975 u15 15)⟩,⟨Z590,Z1542,Z2989,Z4083⟩,⟨Z806,(R u98 Z1949 98),Z3495,Z806⟩,⟨(R u18 Z1089 18),Z2309,Z3873,(R u18 Z1089 18)⟩⟩,⟨⟨(R u103 Z344 103),Z1437,Z2691,(R Z4008 u117 117)⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),(R (R Z3092 u59 59) u64 64),Z4102⟩,⟨Z825,Z2089,Z3613,Z825⟩,⟨Z1248,Z2357,(R Z3913 u117 117),Z1248⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1316 82),(R u127 (R u103 Z2422 103) 127),(R Z3940 u15 15)⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),(R Z2804 u117 117),Z4047⟩,⟨Z718,(R u103 Z1778 103),(R (R Z3199 u61 61) u64 64),Z4139⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2193 u47 47) u59 59),Z3733,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1375,(R u34 (R u18 Z2551 18) 34),(R Z3961 u15 15)⟩,⟨Z543,Z1528,(R (R Z2934 u59 59) u61 61),(R Z4068 u107 107)⟩,⟨Z788,(R u103 Z1880 103),Z3327,(R Z4158 u117 117)⟩,⟨(R u82 Z1010 82),Z2268,Z3833,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1421,(R (R Z2642 u119 119) u123 123),(R Z3979 u15 15)⟩,⟨Z607,Z1606,Z2995,Z4090⟩,⟨Z810,(R (R (R u103 Z2005 103) u104 104) u119 119),Z3553,Z810⟩,⟨(R u82 Z1119 82),Z2322,Z3879,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z400 u88 88),Z1443,(R u55 Z2703 55),Z4013⟩,⟨Z651,(R u98 (R u65 Z1692 65) 98),Z3111,(R Z4118 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2112 u107 107),Z3618,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1265,Z2362,(R Z3919 u15 15),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1325 82),(R u40 Z2446 40),Z3946⟩,⟨Z455,(R Z1499 u95 95),Z2859,Z4051⟩,⟨Z722,(R u34 Z1802 34),Z3211,(R Z4144 u117 117)⟩,⟨(R u87 Z949 87),Z2224,Z3756,(R u87 Z949 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3966 u15 15)⟩,⟨Z555,Z1533,Z2956,Z4073⟩,⟨Z792,Z1905,Z3339,Z4162⟩,⟨(R u87 Z1051 87),(R Z2273 u107 107),Z3848,(R u87 Z1051 87)⟩⟩,⟨⟨(R u87 Z332 87),Z1426,Z2652,Z3986⟩,⟨Z613,(R (R Z1631 u31 31) u64 64),Z3004,(R Z4094 u117 117)⟩,⟨Z815,(R (R u103 Z2010 103) u119 119),Z3575,Z815⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2330,(R Z3897 u15 15),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z1447,(R u55 Z2712 55),Z4034⟩,⟨Z657,(R u34 (R Z1729 u2 2) 34),(R (R Z3120 u123 123) u128 128),(R Z4122 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2132 34),Z3633,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1274,Z2368,Z3925,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1285,Z2375,Z3931⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),Z2762,Z4040⟩,⟨Z664,(R u98 Z1737 98),(R u127 Z3162 127),Z4129⟩,⟨(R u82 Z903 82),(R u98 Z2152 98),Z3690,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R (R Z2485 u104 104) u128 128),Z3952⟩,⟨Z497,Z1504,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4059⟩,⟨Z763,(R u98 Z1828 98),(R Z3226 u128 128),Z4150⟩,⟨(R u87 Z962 87),Z2232,Z3763,(R u87 Z962 87)⟩⟩,⟨⟨(R u65 Z239 65),Z1399,(R u55 Z2601 55),(R Z3972 u15 15)⟩,⟨(R Z564 u107 107),Z1539,(R Z2964 u123 123),Z4078⟩,⟨Z797,(R u98 Z1936 98),Z3458,Z797⟩,⟨Z1076,(R (R Z2300 u47 47) u61 61),Z3863,Z1076⟩⟩,⟨⟨(R u103 Z341 103),Z1432,Z2681,Z4000⟩,⟨Z626,(R (R (R Z1657 u88 88) u95 95) u128 128),Z3016,Z4099⟩,⟨Z821,Z2064,Z3593,Z821⟩,⟨Z1202,Z2344,Z3905,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1290 18),(R u127 Z2411 127),Z3937⟩,⟨(R u65 Z440 65),Z1483,Z2795,Z4044⟩,⟨Z695,(R u98 (R Z1745 u66 66) 98),Z3177,Z4135⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3719,(R u82 Z910 82)⟩⟩,⟨⟨Z184,(R (R Z1367 u31 31) u59 59),Z2511,Z3958⟩,⟨Z532,Z1515,Z2912,Z4064⟩,⟨(R Z775 u95 95),(R Z1850 u104 104),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4155⟩,⟨(R u18 Z986 18),Z2262,Z3794,(R u18 Z986 18)⟩⟩,⟨⟨Z288,Z1406,Z2630,(R (R Z3976 u15 15) u117 117)⟩,⟨Z597,Z1545,Z2990,Z4084⟩,⟨Z807,(R u98 Z1950 98),Z3496,Z807⟩,⟨(R u82 Z1107 82),Z2310,Z3874,(R u82 Z1107 82)⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z1438,Z2696,Z4009⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),(R (R Z3093 u59 59) u64 64),(R Z4114 u107 107)⟩,⟨Z827,Z2097,Z3614,Z827⟩,⟨Z1256,Z2358,Z3914,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1319 82),(R u127 Z2424 127),Z3942⟩,⟨(R u65 Z449 65),(R Z1495 u95 95),(R u63 (R u55 Z2808 55) 63),Z4048⟩,⟨Z719,(R u103 Z1791 103),(R (R Z3200 u61 61) u64 64),Z4140⟩,⟨Z917,(R (R Z2195 u47 47) u59 59),Z3735,Z917⟩⟩,⟨⟨(R u1 Z200 1),Z1381,(R u34 (R u18 Z2557 18) 34),(R Z3962 u15 15)⟩,⟨Z544,Z1529,(R (R Z2935 u59 59) u61 61),Z4069⟩,⟨Z789,(R u103 Z1882 103),Z3328,(R Z4159 u117 117)⟩,⟨(R u82 Z1011 82),(R Z2270 u107 107),Z3835,(R u82 Z1011 82)⟩⟩,⟨⟨Z328,Z1423,(R (R Z2645 u119 119) u123 123),(R Z3980 u15 15)⟩,⟨Z608,(R (R Z1628 u31 31) u64 64),Z2997,Z4091⟩,⟨Z811,(R (R (R u103 Z2007 103) u104 104) u119 119),Z3559,Z811⟩,⟨(R u82 Z1120 82),Z2325,Z3881,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z401 u104 104),Z1444,(R u55 Z2704 55),Z4014⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),Z3113,(R (R Z4119 u107 107) u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2114 u107 107),Z3619,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1267,Z2363,Z3921,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1328 82),(R (R Z2458 u47 47) u64 64),Z3947⟩,⟨Z459,Z1500,(R u55 (R u40 Z2862 40) 55),Z4052⟩,⟨Z752,(R u40 (R u34 Z1810 34) 40),Z3221,Z4145⟩,⟨(R u87 Z950 87),Z2228,Z3758,(R u87 Z950 87)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3967 u15 15)⟩,⟨(R Z560 u107 107),Z1534,(R Z2959 u123 123),(R Z4074 u117 117)⟩,⟨Z793,(R u40 (R u34 Z1916 34) 40),Z3341,Z4163⟩,⟨(R u87 Z1052 87),(R Z2274 u107 107),Z3858,(R u87 Z1052 87)⟩⟩,⟨⟨(R u87 Z334 87),Z1427,Z2670,Z3988⟩,⟨Z614,Z1644,Z3010,Z4095⟩,⟨Z816,(R u40 Z2026 40),Z3578,Z816⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2331,Z3899,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z1453,(R u55 Z2713 55),Z4035⟩,⟨Z658,(R u98 Z1731 98),(R (R Z3122 u123 123) u128 128),(R Z4123 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2134 34),Z3639,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1277,Z2369,Z3926,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
