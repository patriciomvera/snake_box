import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136353267253326) (lf 155655) (lf 155655)) (lf 58827831894059) (lf 13893189774) (lf 3326245)) (node (lf 43433863536647) (lf 797232803100295312) (lf 14698569931) (lf 3391835)) (node (lf 118209782210711) (lf 3825541145) (lf 136905372803241) (lf 9664225296)) (node (lf 1286289) (lf 98531217785703672605851654) (lf 2007157) (lf 13825761358))) (node (node (node (lf 4764917767) (lf 16241279077) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 102157552558725185994768402) (lf 3277107)) (node (lf 7600842271574581174410) (lf 133603213631667) (lf 6376054815) (lf 3178857)) (node (lf 32437539397643) (lf 1414163272302936090) (lf 129758144512170) (lf 548888)) (node (lf 1417385) (lf 7047028807) (lf 1693419988130136120) (lf 102266258800686))) (node (node (lf 1138699) (lf 25841409253391) (lf 7852433491) (lf 3440961)) (node (lf 5570256915) (lf 16443187381) (lf 57731273482279) (lf 3391859)) (node (lf 102815008776339) (lf 499741) (lf 132507057627309) (lf 10469531676)) (node (lf 127005338443943) (lf 129206509478091) (lf 3195139) (lf 12214640694))) (node (node (lf 42333143965709) (lf 3288719405) (lf 14430126278) (lf 3342667)) (node (lf 17044108140551) (lf 12416639127) (lf 62129454243881) (lf 3473789)) (node (lf 17044242358287) (lf 581699) (lf 64329148555347) (lf 113260301500446)) (node (lf 7046897705) (lf 7315496973) (lf 3375385) (lf 13825065027)))) (node (node (node (node (lf 1204359) (lf 128657222615126) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 62127843434569) (lf 3424553)) (node (lf 113809185431691) (lf 63225610018867) (lf 1794261) (lf 3318163)) (node (lf 48932092846103) (lf 136901614297269) (lf 1117020816129196200) (lf 126453501706256)) (node (lf 417827) (lf 127008023060679) (lf 8121131093) (lf 14631067738))) (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 133605092925651) (lf 3424567)) (node (lf 44531361882121) (lf 8929043885775664726162) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 50029859659795) (lf 846779546229620890) (lf 129207784521898) (lf 827416)) (node (lf 1368103) (lf 15638012103) (lf 16712106168) (lf 119858445107246))) (node (node (lf 2885902347) (lf 1360112928808026126) (lf 2007253) (lf 3547567)) (node (lf 14161207443) (lf 31339772796967) (lf 1612345848116068390) (lf 3252619)) (node (lf 120409073901723) (lf 1532079) (lf 62129722695761) (lf 10469810204)) (node (lf 127005338427527) (lf 129207314800843) (lf 3293443) (lf 133053121708086))) (node (node (lf 17043571204107) (lf 62125695688721) (lf 66526426882133) (lf 3211601)) (node (lf 47832447000599) (lf 12282290327) (lf 66528037642313) (lf 3408255)) (node (lf 1288081172555055118) (lf 630857) (lf 1666395641519816786) (lf 126454441230366)) (node (lf 12416524455) (lf 15906480269) (lf 3522845) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 14630559834) (lf 1335443) (lf 1335443)) (lf 129204227498123) (lf 12396716465226540220488) (lf 3391789)) (node (lf 113811198713999) (lf 63225610002451) (lf 14698520733) (lf 3260771)) (node (lf 10330573028832560988168) (lf 136351858475176) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 1466531) (lf 118211393151111) (lf 134706483601589) (lf 15704809578))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 133604958691475) (lf 3359035)) (node (lf 11879456911) (lf 3557187605) (lf 128658297348258) (lf 3309933)) (node (lf 50031738707987) (lf 4094124061) (lf 7315742797) (lf 16241279000)) (node (lf 56628540153895) (lf 1663051) (lf 25502318700) (lf 131953073193006))) (node (node (lf 10403045515) (lf 11879702695) (lf 52232641470487) (lf 3293509)) (node (lf 1220629) (lf 1396146674501828646) (lf 127558852821190) (lf 3449251)) (node (lf 1286173) (lf 1433759) (lf 1657386792527921200) (lf 133051376877596)) (node (lf 8486322021408760414342) (lf 981897982156300426) (lf 3449251) (lf 117660227125306))) (node (node (lf 25840603766799) (lf 7583703081) (lf 66526426882073) (lf 3342675)) (node (lf 30238650327047) (lf 66524279136309) (lf 108807751456828358694338600) (lf 3539327)) (node (lf 1302683) (lf 1745101) (lf 134706483716307) (lf 136350046027806)) (node (lf 12416524425) (lf 52232104501263) (lf 3473695) (lf 16643981379)))) (node (node (node (node (lf 1543626759) (lf 133055537627226) (lf 1543626759) (lf 1543626759)) (lf 6862972516324592599178) (lf 63228026216531) (lf 3457327)) (node (lf 113810124955783) (lf 92487031319405306755432466) (lf 6376087639) (lf 3408231)) (node (lf 32437673631771) (lf 33539064487963) (lf 130307900334283) (lf 1335320)) (node (lf 10773348927599370633250) (lf 1035941177416278150) (lf 66528306077785) (lf 16241680498))) (node (node (lf 22541666230281) (lf 1433647) (lf 133605361344659) (lf 3522875)) (node (lf 1812127763) (lf 7852236853) (lf 860261) (lf 3457393)) (node (lf 120407060603027) (lf 4094074909) (lf 62129722466349) (lf 10940022812)) (node (lf 56628540137479) (lf 99739700883462732043010058) (lf 208914994790460) (lf 12214362166))) (node (node (lf 13624369291) (lf 11745452175) (lf 12617969311018801217558) (lf 3342663)) (node (lf 1237015) (lf 12416639155) (lf 127008761233574) (lf 3375485)) (node (lf 1286299) (lf 21475328056) (lf 16175169712) (lf 95668115193886)) (node (lf 7046766631) (lf 5436448843) (lf 3383707) (lf 128655343566906))) (node (node (lf 43432789794827) (lf 132503030849705) (lf 1558297154224275482) (lf 3424599)) (node (lf 84023517546404981246148614) (lf 66524279136297) (lf 132506789404841) (lf 10939924496)) (node (lf 87421577519247) (lf 56630151028807) (lf 134156727894194) (lf 12215148598)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 3195173) (lf 126457662455886))))) (node (node (node (node (node (lf 548875) (lf 119861129461846) (lf 548875) (lf 548875)) (lf 58827026554891) (lf 13893157006) (lf 3162407)) (node (lf 43433863667727) (lf 1080961229026328744) (lf 14698569883) (lf 3473755)) (node (lf 118209782145159) (lf 8120639529) (lf 132506789159081) (lf 113259361976336)) (node (lf 10604478608) (lf 118211393167559) (lf 8121131123) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 16643981413) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 102158438002440724053245970) (lf 3309875)) (node (lf 7600842271574581174406) (lf 133602945163411) (lf 6375989279) (lf 3211625)) (node (lf 50029725442059) (lf 1414162721943142426) (lf 1062978719843958954) (lf 13825064984)) (node (lf 1482921) (lf 7047094345) (lf 1693419987324829752) (lf 11677491246))) (node (node (lf 1812062219) (lf 1360113478899417126) (lf 12544308436063486623764) (lf 3473729)) (node (lf 5570453523) (lf 16443220149) (lf 56631493189671) (lf 3424627)) (node (lf 120407194820755) (lf 103916332548252) (lf 130307833036972) (lf 113260167282716)) (node (lf 127005875314855) (lf 113813212455051) (lf 3227907) (lf 126456051843126))) (node (node (lf 95117487743115) (lf 3288719401) (lf 14430126230) (lf 3359055)) (node (lf 30238650343447) (lf 12282388647) (lf 66527500755017) (lf 3539325)) (node (lf 52228882915351) (lf 614467) (lf 64329148555315) (lf 117658348077086)) (node (lf 7046766601) (lf 1679563) (lf 3424537) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 62127843434513) (lf 3162411)) (node (lf 113809185431687) (lf 63225878454323) (lf 1794253) (lf 3514795)) (node (lf 48929945329673) (lf 136901614297257) (lf 1117024664621220008) (lf 128652524994576)) (node (lf 811043) (lf 118210990497927) (lf 8121131061) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 118211795902611) (lf 3473719)) (node (lf 10035389090457605750792) (lf 1482805) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 32437673615371) (lf 1548349) (lf 1941613) (lf 15435874328)) (node (lf 30239724216359) (lf 13490512009) (lf 136905574121656) (lf 11677769774))) (node (node (lf 5033385995) (lf 97318524510375) (lf 1761367) (lf 3178821)) (node (lf 12013756563) (lf 31339772796951) (lf 1612345298024710182) (lf 3375481)) (node (lf 120409073868947) (lf 1532063) (lf 62129722695729) (lf 126454307012636)) (node (lf 127005875298439) (lf 120410416439435) (lf 3326211) (lf 136351656640566))) (node (node (lf 25839664226315) (lf 3288702993) (lf 48934106603545) (lf 3162451)) (node (lf 30238650327059) (lf 828762948696850582) (lf 66528037642281) (lf 3441023)) (node (lf 1288081172555022350) (lf 11953940565911115726914) (lf 1666395641519816754) (lf 128653464518686)) (node (lf 15637749927) (lf 1695823) (lf 3359007) (lf 15704342595)))) (node (node (node (node (lf 89070240874630) (lf 126458467762266) (lf 89070240874630) (lf 89070240874630)) (lf 129205167055019) (lf 1728595) (lf 3359023)) (node (lf 96217938911371) (lf 63225878437907) (lf 1745053) (lf 3309923)) (node (lf 10330573028832560971784) (lf 136351858458792) (lf 1630362445917470762) (lf 10469212184)) (node (lf 1859747) (lf 127007486173319) (lf 134706416484532) (lf 16107044899))) (node (node (node (lf 13356032135) (lf 133057014022256) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 133605361377491) (lf 3391803)) (node (lf 792713258540826760) (lf 4094107701) (lf 133056343859362) (lf 3285391)) (node (lf 50031738707979) (lf 499771) (lf 7315742765) (lf 16643981336)) (node (lf 30239724199943) (lf 50033081294923) (lf 208914994790460) (lf 133052584837166))) (node (node (lf 11476787339) (lf 97318524477583) (lf 47834326425623) (lf 3342661)) (node (lf 15944596496403) (lf 1396146674501828630) (lf 127558852821158) (lf 3539321)) (node (lf 1279055281468424212) (lf 102266796621982) (lf 1657386792527724592) (lf 136349911810076)) (node (lf 1384489) (lf 1053955576194228362) (lf 3482023) (lf 119859250413626))) (node (node (lf 43432789811215) (lf 7583703057) (lf 66526426767385) (lf 3391829)) (node (lf 47830836371463) (lf 3825655849) (lf 108807751488355205353373736) (lf 9663873040)) (node (lf 10671546511) (lf 14228750536) (lf 134706483585203) (lf 11677319203)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 3490079) (lf 117661569302606)))) (node (node (node (node (lf 2617368583) (lf 136354072559706) (lf 2617368583) (lf 2617368583)) (lf 8633913990596238000266) (lf 50033618214931) (lf 3522863)) (node (lf 113811198697607) (lf 133602945179827) (lf 6376087631) (lf 3424615)) (node (lf 50029859676187) (lf 33539064422427) (lf 130307900137643) (lf 11677319192)) (node (lf 1384611) (lf 1035945575462789254) (lf 66528305946681) (lf 16643981347))) (node (node (lf 40133852274697) (lf 26941189349415) (lf 981902380739747986) (lf 3350935)) (node (lf 3422740499) (lf 93091568025198314593337364) (lf 893029) (lf 3482023)) (node (lf 102814874558603) (lf 499765) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 88858040197222780681601030) (lf 99740291179273090748661770) (lf 3129438) (lf 113261912113206))) (node (node (lf 13624500363) (lf 11745419407) (lf 12617996333166656798742) (lf 3244363)) (node (lf 17044108140563) (lf 101717107957927) (lf 1908841) (lf 3391869)) (node (lf 1286285) (lf 21475328048) (lf 16175136944) (lf 100066161770526)) (node (lf 3825606697) (lf 7315497035) (lf 3244303) (lf 131953878499386))) (node (node (lf 43433863536651) (lf 132503030849681) (lf 1558297154224209946) (lf 3490135)) (node (lf 118208171532435) (lf 66524279136281) (lf 136904835915977) (lf 95667175669776)) (node (lf 10671595665) (lf 56630687948871) (lf 134156727763122) (lf 12482723875)) (node (lf 58827026571307) (lf 113813078204559) (lf 3227941) (lf 128656685744206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362124374) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 113813011087502) (lf 3227943)) (node (lf 81605370723237347941498886) (lf 1466419) (lf 14698504347) (lf 3490139)) (node (lf 819742003734659206) (lf 8120639513) (lf 136904835670185) (lf 117657408552976)) (node (lf 319523) (lf 127007486189767) (lf 7852679253) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 102158438020455122562727954) (lf 3391797)) (node (lf 1187857) (lf 133603213598867) (lf 1859683) (lf 3309929)) (node (lf 50031738724379) (lf 12550824107) (lf 129758144315562) (lf 14362001432)) (node (lf 1482925) (lf 7047159881) (lf 16712106216) (lf 113261375242286))) (node (node (lf 2885804043) (lf 1360113478899417102) (lf 1745107) (lf 3506497)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 1612345848116297798) (lf 3473779)) (node (lf 102815008776331) (lf 103916332482716) (lf 131957301805228) (lf 117658213859356)) (node (lf 127004935774343) (lf 129207314784459) (lf 3260675) (lf 128655075131446))) (node (node (lf 918828892453707914) (lf 3288719377) (lf 14430027926) (lf 3457359)) (node (lf 47830836387863) (lf 12282388631) (lf 66527500754985) (lf 3359103)) (node (lf 52228882915343) (lf 680003) (lf 64329148424243) (lf 119857371365406)) (node (lf 89464347826477860678582280) (lf 15906480331) (lf 3244315) (lf 14630469699)))) (node (node (node (node (lf 1204363) (lf 133055269191766) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 62127843418129) (lf 3244331)) (node (lf 96217938927759) (lf 32439284424723) (lf 1794205) (lf 3162467)) (node (lf 10330428896601853558792) (lf 101717040857256) (lf 1925227) (lf 131951059927056)) (node (lf 1368227) (lf 127007083520135) (lf 136905641320661) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 131957099724906) (lf 13355835527) (lf 13355835527)) (lf 90673421238059478307651596) (lf 133605361361107) (lf 3506487)) (node (lf 10035389090457605734408) (lf 3825639475) (lf 106994141370980030466244642) (lf 3457387)) (node (lf 50029859659787) (lf 4094124085) (lf 7584194667) (lf 15704342552)) (node (lf 56628003282983) (lf 15638012041) (lf 16712007864) (lf 126455514972206))) (node (node (lf 5033517067) (lf 11879702699) (lf 48934106587207) (lf 3195205)) (node (lf 14161240211) (lf 31339772698647) (lf 128108608643271) (lf 3408249)) (node (lf 120409073868939) (lf 1499311) (lf 62129722499121) (lf 128653330300956)) (node (lf 6715398561535624495238) (lf 129206509461643) (lf 3350935) (lf 12482797626))) (node (node (lf 17043571204103) (lf 7583703085) (lf 66526426882121) (lf 3277139)) (node (lf 47830836371475) (lf 1515577) (lf 62129453998121) (lf 3473791)) (node (lf 10551960965571011592206) (lf 1679561) (lf 1666395641519685682) (lf 131951999451166)) (node (lf 12416589993) (lf 44535523139655) (lf 3408159) (lf 16107044931)))) (node (node (node (node (lf 1105927) (lf 128657491050586) (lf 1105927) (lf 1105927)) (lf 129204361715851) (lf 50033618231379) (lf 3408175)) (node (lf 113810124955787) (lf 92484965266054652776169490) (lf 1679517) (lf 3342691)) (node (lf 1269787) (lf 1531963) (lf 1630362445917274154) (lf 10603446296)) (node (lf 368681) (lf 127008023044231) (lf 136355885252788) (lf 16107462768))) (node (node (node (lf 1122313) (lf 136355548954736) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 120410953375891) (lf 3473723)) (node (lf 1204243) (lf 7852204085) (lf 133056612294818) (lf 3375473)) (node (lf 85232590957988797898440714) (lf 4094124085) (lf 7584194637) (lf 86871887822876)) (node (lf 56628540203047) (lf 58829979639883) (lf 25502318652) (lf 136351119769646))) (node (node (lf 13624270987) (lf 11879702671) (lf 12617996333166656897094) (lf 3211591)) (node (lf 29139004497941) (lf 1396146674501730326) (lf 1044962122311188646) (lf 3187075)) (node (lf 1279055281468424204) (lf 4094107697) (lf 1657386792259289136) (lf 10603487262)) (node (lf 3288670247) (lf 1053962173263995018) (lf 3514795) (lf 12483076154))) (node (node (lf 43433863553039) (lf 91882494582086001678942224) (lf 1794139) (lf 3359063)) (node (lf 47832447049751) (lf 3825655833) (lf 136905372803303) (lf 85771570872336)) (node (lf 1302679) (lf 1630279) (lf 133605898215603) (lf 11678277678)) (node (lf 15637749897) (lf 12322848423588720623630) (lf 3522847) (lf 119860592590926)))) (node (node (node (node (lf 4764852231) (lf 15435874405) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 63227757748243) (lf 3211569)) (node (lf 113811198828687) (lf 133603213615283) (lf 6376087583) (lf 3457383)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 129207851638955) (lf 12214255640)) (node (lf 1417379) (lf 1646665) (lf 1693419988130267224) (lf 16644333688))) (node (node (lf 92368641532038) (lf 26941189349391) (lf 1089990970819895442) (lf 3375425)) (node (lf 5570224147) (lf 12416622771) (lf 958565) (lf 3539313)) (node (lf 120407060603019) (lf 4094009373) (lf 132507057873101) (lf 100066027552796)) (node (lf 88859811084653856798556166) (lf 99740291233316286277107722) (lf 3162371) (lf 117659958689846))) (node (node (lf 7453250302387237781643) (lf 792729753094504590) (lf 12617996332616565440534) (lf 3260747)) (node (lf 30238247673875) (lf 101717107957911) (lf 66528037642343) (lf 3416479)) (node (lf 1548445) (lf 21475295280) (lf 132506990739632) (lf 102265185058846)) (node (lf 3288670217) (lf 5167996941) (lf 3457297) (lf 133053390143546))) (node (node (lf 25840603750407) (lf 132503030833297) (lf 1558295504352788506) (lf 3539287)) (node (lf 118209782145171) (lf 3825639449) (lf 136904835915945) (lf 100065222246416)) (node (lf 1302685) (lf 56630687883271) (lf 1099011914909499570) (lf 12483584058)) (node (lf 58827831877675) (lf 13893189830) (lf 3260709) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 62127843434573) (lf 3309863)) (node (lf 96216999387275) (lf 32439284441139) (lf 120410617757850) (lf 3539291)) (node (lf 963857191810515078) (lf 66524279021593) (lf 1080992019110232232) (lf 119856431841296)) (node (lf 352291) (lf 113812943986823) (lf 7852679221) (lf 14630469667))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 120410953392339) (lf 3359031)) (node (lf 44531361898509) (lf 6863008549520194945170) (lf 63229100089443) (lf 3342697)) (node (lf 32437673615379) (lf 12550758555) (lf 1062978719843958954) (lf 14630469656)) (node (lf 98967590600866) (lf 7047028745) (lf 136905574121656) (lf 117659421818926))) (node (node (lf 5033287691) (lf 1360113478899384334) (lf 16443416787) (lf 3522881)) (node (lf 12013723795) (lf 1499191) (lf 1612345848116297766) (lf 3539315)) (node (lf 120407194820747) (lf 1532087) (lf 1974385) (lf 119857237147676)) (node (lf 127005875364007) (lf 129206375243915) (lf 3285391) (lf 131953610063926))) (node (node (lf 1171471) (lf 7583703087) (lf 118211594469526) (lf 3490127)) (node (lf 47830433718279) (lf 100617327796375) (lf 57731273269289) (lf 3383707)) (node (lf 1288081172555055126) (lf 811075) (lf 63228563054643) (lf 10604027934)) (node (lf 11879653543) (lf 1941709) (lf 3391773) (lf 827459)))) (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 62127843385361) (lf 3309867)) (node (lf 113810124972175) (lf 63225878470707) (lf 14698586269) (lf 3228003)) (node (lf 10330573028832560988180) (lf 136351858475188) (lf 59930564976683) (lf 133050571571216)) (node (lf 1400995) (lf 127008023109831) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 11208417415) (lf 133056611369066) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 120410819158163) (lf 3522871)) (node (lf 9731956873) (lf 4094074931) (lf 133606435250403) (lf 3244397)) (node (lf 50031738740763) (lf 4094124077) (lf 62129722712109) (lf 16107044888)) (node (lf 30239321546759) (lf 127556839325832) (lf 7852630077) (lf 128654538260526))) (node (node (lf 11476770955) (lf 97318524510351) (lf 52232775720983) (lf 3227973)) (node (lf 14161436819) (lf 30239992635415) (lf 128108608413863) (lf 3424633)) (node (lf 6862900449933387776138) (lf 1499295) (lf 1657386792527921232) (lf 131951865233436)) (node (lf 8486285992611741450374) (lf 129207314768011) (lf 3416479) (lf 113262180548666))) (node (node (lf 25839664226311) (lf 3288670225) (lf 48934106505241) (lf 3293523)) (node (lf 47832446984211) (lf 3825655861) (lf 108807456308923179341512744) (lf 3506559)) (node (lf 10671579279) (lf 1745097) (lf 1666395090623021106) (lf 133051511095326)) (node (lf 15637815465) (lf 43435743043599) (lf 3440927) (lf 16241279043)))) (node (node (node (node (lf 1006706695) (lf 131956025983066) (lf 1006706695) (lf 1006706695)) (lf 129205167022219) (lf 63228026200147) (lf 3440943)) (node (lf 113811198697611) (lf 92487031301390908245950482) (lf 119860996178076) (lf 3359079)) (node (lf 17044376608779) (lf 33539064487979) (lf 1630361895557480490) (lf 286744)) (node (lf 434217) (lf 963883583378350214) (lf 2039929) (lf 16241279011))) (node (node (node (lf 13745036271623) (lf 136355683172466) (lf 13745036271623) (lf 13745036271623)) (lf 15906218125) (lf 133605092909203) (lf 3506491)) (node (lf 1812111379) (lf 4094074901) (lf 827491) (lf 3408241)) (node (lf 102814874558611) (lf 4094124061) (lf 7584194605) (lf 10469269532)) (node (lf 56628003266567) (lf 50033081278475) (lf 25502253116) (lf 102266795671606))) (node (node (lf 11476885643) (lf 11745452199) (lf 12617996333166656897046) (lf 3293511)) (node (lf 46731190542357) (lf 1396146124410372118) (lf 127558852591782) (lf 3219847)) (node (lf 1279055281468375052) (lf 175925887434800) (lf 16175169768) (lf 10940039198)) (node (lf 3825541159) (lf 1679437) (lf 3547567) (lf 126456320278586))) (node (node (lf 25840603750411) (lf 132503030849709) (lf 1558297154224275530) (lf 3408215)) (node (lf 47832446984199) (lf 8120639543) (lf 132506789404873) (lf 86871082516496)) (node (lf 1302671) (lf 47834058006599) (lf 134156727894226) (lf 12214255651)) (node (lf 1400875) (lf 12322848423588720590862) (lf 3178789) (lf 13825253454)))) (node (node (node (node (lf 2617434119) (lf 16107044965) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 63228026183699) (lf 3162419)) (node (lf 6420178585566483398790) (lf 133602810945683) (lf 6376054863) (lf 3539303)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 129758144512202) (lf 12482723864)) (node (lf 1482915) (lf 5973286983) (lf 1693419988130267192) (lf 100067235512366))) (node (node (lf 109962438189190) (lf 26941189316623) (lf 5973385299) (lf 3408193)) (node (lf 3422773267) (lf 16443154611) (lf 1892455) (lf 3359091)) (node (lf 120409073885339) (lf 499757) (lf 132507057873069) (lf 102265050841116)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 3187075) (lf 119858981978166))) (node (node (lf 24740957921293) (lf 1450033) (lf 118211661586583) (lf 3293515)) (node (lf 47830433718291) (lf 12416639143) (lf 62129454243913) (lf 3441021)) (node (lf 1302559) (lf 175925887434800) (lf 1990771) (lf 10603749406)) (node (lf 7046832169) (lf 7315529805) (lf 3211543) (lf 136351925076026))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 12765570287405265141786) (lf 3359067)) (node (lf 118208171532423) (lf 8120639541) (lf 136905372803273) (lf 102264245534736)) (node (lf 1302673) (lf 98530627489893313900199942) (lf 133605831098546) (lf 13825064995)) (node (lf 32438747488267) (lf 113813011087502) (lf 3309861) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bea41cc43308c1 0x131241dc27304ce 0x131a41ec36106ce 0x1a5a41fc1850316) (w 0x1b9c2f546978dce 0x59c421c63d1083 0x1a6c3688616908b 0x211e373863c8c2f)) (q (w 0x27a424c12f02cd 0x175c323484b80a6 0x1912426c35d0c8f 0x19162f9835d0baa) (w 0x1904367c6d10d9d 0x2146139835c909f 0x184a429c4af09a1 0x1b942dd48558dce))) (q (q (w 0x1b9c37248578bb2 0x18c6373863090b3 0x132c42dc5d30d39 0x216642c86ca90bb) (w 0x184a42fc6cb0b3d 0x7ac2854613908e 0x218e014840290c3 0x17d2432c6e70d69)) (q (w 0x6d412148678bae 0x21ae2b8851e90d3 0xd72436c8550d69 0x1bbc2dd486f84ce) (w 0x16ec2eb86f090e3 0x1aec2f845f58bea 0xcc43a748738c32 0x21de1ba840290eb)))) (q (q (q (w 0x91243cc12f02d1 0x1d643ae887b8402 0x644152801290fb 0x187e36a861e90ff) (w 0x22060cc82970bee 0xd5a441c2f705a1 0xb042ca48858666 0x90c3098884910f)) (q (w 0x21ce43981689113 0x18f2445c2bd054d 0x210c0b5488d8c62 0x1e14009488f86b6) (w 0x1de404980129123 0x176436c40938f3e 0x225635d86649127 0x18a2333c68b0ccd))) (q (q (w 0x224c2f545d18ba2 0x1b6c36e863e8bd7 0x1d9244bc35b0c53 0x4f400948998932) (w 0x1b9c33f489b8272 0x18de2ea8636913b 0x17b444fc6dd0c65 0x18de31b86849143)) (q (w 0x1b623c4c7890025 0x1df400948a3913a 0xdac2e686528efb 0xe3c1fe48a58c02) (w 0x22a637585ba914f 0x22ae24d849f1005 0x91c456c5d30c31 0x215436c48af8c86))))) (q (q (q (q (w 0x1d8425087f29163 0x128c24f87629167 0x1b9c31348b39166 0x22d642785a08c4f) (w 0xb5445bc6270c79 0x22ee142831e9173 0xb54316c5d50c59 0x1b4433c48bd8be6)) (q (w 0x19d2460c5ef117f 0x230e36586758dce 0x4a2f7c5d10bdd 0x1aec37647798ef2) (w 0x91c30cc5bb0c32 0x186e2eb861a918b 0x231e3de82f7101d 0x17ca464c6dd0db5))) (q (q (w 0x171c31045d58baa 0x69a2e3c5fd0532 0x192c1b545fd8f0a 0x6642e686008f0b) (w 0x180621a84628b9b 0x1482465c2130a49 0x1a0423c48cd895e 0x22bc1ad45cf8b9e)) (q (w 0x198e3738662919f 0x19dc468c6dd0d01 0x234e1c184028cef 0x201a2f8c8950be1) (w 0x1e9a46ac80b09ea 0x27a46bc7590942 0x236620183fd00aa 0x236e3d284a30eb1)))) (q (q (q (w 0x200a44cc8990ec5 0x226644c84a1093a 0x1b9246ec4191025 0x237e2dd835b108e) (w 0xcc43a548e18682 0xcc43ee48e38fae 0xd0439d48e58ea2 0x23a61a0874c91cf)) (q (w 0x23ae3b8849d1035 0x2002476c4dd0991 0x203a477c7710946 0x5aa478c7710942) (w 0x1dd400946458c8a 0x1e063c0801291e7 0x1dbc47ac4a70ed5 0x23e6215846291ef))) (q (q (w 0x156a0e7c18d039d 0x1d2a47dc1e703d6 0x23f63eb87690232 0x17cc377c68b0ddd) (w 0x23fe2fa816a8be7 0x1aa2480c5d30d71 0xe4c20149038dce 0xcdc1008320920b)) (q (w 0xc440d1830e920f 0xc46132835c861f 0x242613288af06b9 0x1b0a485c86d0aa1) (w 0x219435446c38da2 0x1b9c35f46a98aa2 0x121c1f183d290cb 0x24360f6828087a7)))))) (q (q (q (q (q (w 0x16d4487c62906b1 0x204a489c3411223 0x242248ac7bf036a 0x240c36c4909836a) (w 0x1afa48cc511122f 0x1b2c2d146bf9126 0x3fc07d80129127 0x16c446486cc9237)) (q (w 0x223418f46cd8b3e 0x1b542de491d86b2 0x66400285f7123f 0x248e0fd82031243) (w 0x1b02492c5830ee1 0x97c2ac46c18dba 0x24a61008248924f 0xd6a495c2f71061))) (q (q (w 0xbd4392492d8682 0x914309835a925f 0x24ce13283331263 0x16f62df85bd0009) (w 0x100a2dfc8c90d6d 0x16042d946b78062 0x185636e8614926b 0xc1439246338c66)) (q (w 0xbd417b8732926f 0x223644683209273 0x1ed249dc33306b2 0x1e7a49ec7df0402) (w 0xbec38a493f85ee 0x175e2eb86389283 0x132a4a1c52b0b6d 0x64c2594945836a)))) (q (q (q (w 0x251e31886d88967 0x14a2315c5d30c55 0x16ca4a4c05700b2 0x154294494b8a56) (w 0x1374449494d80a6 0x253e26e85a29127 0x24722e9c5d30c85 0x174c35c491d8662)) (q (w 0x15ba4a8c35d0ba7 0x10d42434953851e 0x22dc16949558296 0x1aec356495786b2) (w 0x18ae315869c8d5b 0xc7a4acc4cb05a2 0x1b74355495b851e 0x257e49b835892bb))) (q (q (w 0x9124b0c5d70639 0x6a426a486d90da 0x185630a86aa89ab 0x19aa355c52b0aad) (w 0x23ca335c64b0daa 0x121a4b1c099013a 0x99438649658792 0x11c42d149678f62)) (q (w 0x8e4133896692d3 0x259e41d896692d7 0x11924b6c52d0b6d 0x11141b9496f8706) (w 0x25ce4b7846312e3 0x154a4bac433090d 0x1b4434d49778a5a 0x242e485824692f3))))) (q (q (q (q (w 0xdca4bdc0510801 0x122c1b9497d8706 0x260604e840092ff 0x14224c1c38307f9) (w 0x26162ab855903de 0x249a4c3c39108cd 0x68418949898a56 0x16b416085928627)) (q (w 0x12244bf498b8b4a 0x263e0bb8400931b 0x2646264862b05a9 0x136c4c9c5810b49) (w 0x265e15e830c932b 0x16942d481f30a0d 0x246648c85b69333 0x14b412288b10b6d))) (q (q (w 0x1c6400948b18402 0x176436c85b68e33 0x1448f864a8bb3 0xec01b864b86d6) (w 0x43c08880d701a6 0xa1c14689208077 0xb0e1618594923f 0x266e400849b1035)) (q (w 0x1eea0cdc19b0025 0x1c9a4cec7bf0936 0x1fca4cfc7230936 0x268645587f50932) (w 0x1c0a452c8a50331 0x1e9a4d1c705093e 0x1ff24d2c7a5093e 0xc7a4d3c80b093e)))) (q (q (q (w 0x12643e949a98bae 0x4943a249ab8fa2 0x126440949ad9006 0x12643d449af900e) (w 0x126439349b18f4e 0xbd438d49b38e4a 0x126440b49b58f3e 0x10cc23149b79016)) (q (w 0x26ee22485769373 0xf241fe49bd885a 0x1eb41bd87a5137f 0x16a24e0c375095e) (w 0xd720f9c5a503e6 0x66245bc2d3116e 0xf8c24345c78b8e 0x128407281669387))) (q (q (w 0x271e36e85ec938b 0x21662dd88590b41 0x234437449c98b06 0x27362dd84771397) (w 0xc1e01c83070221 0x273e1d983b70c95 0x5aa4e8c4af0aed 0xd624e9c2d30bde)) (q (w 0x22d41ac49d58682 0x275e1f38542916b 0x276623b85d90cfd 0x156a4edc52d0a21) (w 0x271c34049dd89ea 0x4bc23d88490d03 0x106c20a864a938f 0x131427081ba882b))))))) (q (q (q (q (q (q (w 0x1bb42dd441b8996 0x1a744efc6bb0c97 0x1a24303841b13c3 0x128c07980050b92) (w 0x117407683b706f6 0xfdc00d84df082a 0x1a6c33284cb098a 0x1bb436886bb0cf2)) (q (w 0xedc1bd84a30dd6 0x136c2ad43b38766 0x168c4f1c25f0837 0x11ea4f2c30506ba) (w 0x275a4f3c3b50236 0x275e2ad85570466 0x27a6342868b10e1 0x119a4f5c11902cd))) (q (q (w 0xac46c49ed871e 0x1644bd49ef8806 0x16ec2f9816880b3 0x100a4bdc0830be7) (w 0x9c42a849f1811e 0x27d6150857893e7 0x15ea4f9c4eb13e5 0x18b433d49f7850a)) (q (w 0x16044fb462d85a6 0x27e629f81a693ef 0x16a40f98999057a 0x115c460816a93f7) (w 0x27fe27c84d293fb 0x1bbc33d4a018386 0x2122377c45b0b76 0x1ba42dd4a038bea)))) (q (q (q (w 0x281e05986fa940b 0x1b6e36d86dd0dd1 0x28262d886e98b76 0x16ca329c65306d5) (w 0x28363738a0b8db2 0x27fa507c4710e35 0x7160d38545038a 0x13124ffc5f502cd)) (q (w 0x1ec426e8a1193c2 0x15ec17284629427 0x27e44cc4a158892 0x222c2d449f983e6) (w 0x285c14e89f8942f 0x285e31485b693f3 0x4c08280950801 0x11242bd8463018e))) (q (q (w 0x1e8250ac775142a 0x277c35c4a198666 0x28541cd83fc8d73 0x16344fd857a93bf) (w 0x1a2c33d49fb8eea 0x1bbe07a86ee8cf7 0x1e8437283330bb1 0x17663ac834b0b76)) (q (w 0x1b6e2dd86db0b6d 0x176250ac21710fd 0x126c295879f0dde 0x1bbe3d687a506f6) (w 0x16ec37283331419 0x14ac2c083470f42 0x28363d487a50936 0x26a2509ca130f59))))) (q (q (q (q (w 0x1d64378812f0666 0x1e844d4c34f0b76 0xa1450ec2a11437 0x1bbc5068a1f8af6) (w 0xe6423087a70936 0x28363d489df0f4a 0x2832510c4a51421 0x1e9c4fd87b5141e)) (q (w 0x277e4ef839908c2 0xc8c4fdc5d70de1 0x251c2db4a0d8b76 0x5343d08337063e) (w 0x45414280cb0026 0x15ec3ba889b0e76 0x14ac4ef84870892 0x31c1e680129137))) (q (q (w 0x277e23084630732 0x26ea511c34b0eb1 0x275244dc89b0a32 0x19243174a258c8e) (w 0x16ec16986f10c5f 0x28a607482fb144f 0x118a515c3370e75 0xff2516c4610062)) (q (w 0x112450f4a2f86ea 0x226c3d48a2d1362 0x100401683fc9463 0x1e9c51886ef1467) (w 0x1bbe44d87a9145a 0x1634507ca0f0f69 0x15ec4fc8a0e9463 0x1e9c00487751462)))) (q (q (q (w 0x287a4fcc89b145a 0x26c437789f91462 0x1ea444d8a2d0f4e 0xe4401484048ddf) (w 0xd2c50c4405930e 0x3d451349878eb2 0x1e7c1a58759127e 0x28741428775054e)) (q (w 0x28b43da87a71362 0x15fc2c8858d050a 0x1ea437785190aee 0xc7a377c89b0012) (w 0x1224377489b866e 0x1bbc25789ba8ddf 0x28b41cc84608ddf 0xff4519839a93f3))) (q (q (w 0x287618585ac941f 0x287e0298a150431 0x1bbc518c3e706e5 0x28d607a81668ddf) (w 0x1c6a51bc4291461 0xf9c4b84a39860a 0x137426246ef8dde 0x28f61d885289477)) (q (w 0x13f426981e90b59 0x13f40e184d2947f 0x163c14d85789483 0x291616c830c9487) (w 0x10ea327c64f06d5 0x16fc2d84a47888a 0x134c01983969493 0x1362526c4d11497)))))) (q (q (q (q (q (w 0x218426c4a4f8726 0x13d42d2486189a2 0xc8c097898694a3 0x127447f4323863a) (w 0x122c3ac87a914a7 0xf04200806702ee 0xdcc23189f901b2 0x295e1e08a0e94ab)) (q (w 0x12544734a5986e6 0x16c42c0899894b7 0x147c25284c50a92 0x1b9c36c837b07c6) (w 0x1bac368869b0dca 0x1bbc3d887ad0b76 0xc8c1a587a08dcb 0x117407a82cf0eb2))) (q (q (w 0x132c26f81b9082a 0x149425281f7098a 0xfcc1d883b70a3e 0x19e434d86650dca) (w 0x192436886bb0c72 0x16ec37886eb0dda 0xf5c3d587730f46 0xdec4d2879f06e6)) (q (w 0x29543d38a590f4a 0xc8e3d686ef0f62 0xc8c31cc48b0f51 0x16042da432386e6) (w 0xfcc25283b28cf3 0x1aec14286650afe 0x1d643d086ed1352 0xd3c1a386e50b76)))) (q (q (q (w 0xdcc3d587730f46 0xdec4d28323058e 0x29543d38a590f4a 0xdcc31c87ad0f62) (w 0xece097847a8647 0x118a328c65106d5 0x1a6e3ba87591236 0x1a6c31c849d0b75)) (q (w 0x131434e86bb0dda 0x1004252837500a6 0xf0428f852507fa 0x1a6e3d687b109ba) (w 0x165234ec4a50aed 0x1b962bb857f057e 0xdcc377869b13f1 0x284234dc3230f6a))) (q (q (w 0x126452c87a506f6 0x1eb43d887b509ba 0x1e9c19186e5094a 0xc8e1b986390d36) (w 0x69c50f858f0af5 0x155c2ac8501045e 0xf0429284011466 0x132c0ec84f28d37)) (q (w 0x8bc10c46e7898a 0x147c2908325078e 0x1e9c1bd8a210afe 0x155c2ac84db13f2) (w 0x1dd434d87a50936 0xc8c1b987ad0dde 0x1a6e19186ef130a 0x15c10c822f0ab1))))) (q (q (q (q (w 0x14943ba89c3064e 0x19ac1b546eb878a 0x1a6c37587a88cd7 0xc8e37783730646) (w 0x2912342c68b0d09 0x15ec0f985a9057a 0x121a15ec3230b1a 0x288c3d0468b829a)) (q (w 0x1bae4fd85ba8d37 0xb4a33fc8470cfd 0x1124191484781ea 0x1e7c1a38a1a9237) (w 0x1a6a4d4c71b1452 0x26a234dc11b024a 0x246c3da857b050a 0xc7a4d4c7a7057a))) (q (q (w 0x14c20046eb8dd6 0x4c508c52513f7 0x28b44fc80c713be 0x1bbc3ba89a908c6) (w 0xa9a4d4c91b0af6 0x53c10c834f034a 0x121c19280570196 0x53e1e4848f0a4a)) (q (w 0xc8c4d484890f51 0x277e4fc89a49353 0x124c39d869b1239 0xd2c1a787a1127e) (w 0x53c3d4849d0eb2 0x15ec14289a913be 0xc8c37787751236 0xf420a7c2bd0f6a)))) (q (q (q (w 0xaf6290851f00b6 0xc8e3d68a3b0f61 0x1dd62dd89cb08f1 0x26ec48dc3e306e5) (w 0x1bbc0a784af0a3e 0x24761c78460829f 0x22d24d4c4f50aad 0x1cc0b449cb860a)) (q (w 0x19941ba83f693bf 0x1bb406c86bb08ca 0xd72332c5bb11fe 0x1cc33246ed85ea) (w 0x286e4b8814e8ccb 0x732258c1930961 0x64c25a41cd831a 0xaa60c882a8896b))) (q (q (w 0x86a10cc18f0431 0x6340e8421b831e 0xa9e0c882a683a3 0x258a445c1911115) (w 0x61c1034963812a 0x13be25c84ee840f 0xeea1dec3630779 0xd8c1dc43bb86c6)) (q (w 0x8260c382088773 0x13ca278c4b909e1 0x62414c44f38972 0xa5e0c482968533) (w 0x6ea14ac1890529 0x12ec29d41bb830a 0x10961b284248a77 0x108a210c3650841)))))))) (q (q (q (q (q (q (q (w 0x61c102442386ca 0x6fe0c281be840b 0xe020dec1850379 0xd841bf438186c2) (w 0x12ae0c584aa86ff 0x12b2254c18b0951 0x127442444ad8316 0x22060c488809093)) (q (w 0x273a491c1871245 0xd9420a49cf86c6 0x71600581c4882b 0x122e4c5c90009) (w 0x170400245cb8b96 0x170e2e180048b83 0x662002c5c50009 0x17e40cc45c58bee))) (q (q (w 0x17e62fd81988bef 0x7920ccc5ff0331 0x184411641e58c12 0xaee31282ba845b) (w 0x110a1b5c64d06d5 0x1bc42dd44438ce6 0x179e36e85e68b77 0xaea116c6dd0459)) (q (w 0x1b7422142bb8dba 0x178e36885e28887 0x17720f2c6d103c9 0x19242f445dd8d76) (w 0x17ee36a868c8bd3 0x182a2ffc6d50c05 0x1b5c2e046038daa 0x17de36b85f68b83)))) (q (q (q (w 0x1a3a1b5c6d706d5 0x1b2430246098d92 0x170e36485c28c0b 0x193a2fcc6c90bf1) (w 0x1acc348460b8d92 0x1896359865c8c23 0x195a002c6b30009 0x1a2432f46498d12)) (q (w 0x193e344866e8c9b 0x19422e4c6890b91 0x18ec2e546518d12 0x6360c680128b97) (w 0x4a0cfc19f0025 0x63c00941938326 0x6460c88012831f 0x4a0cec19d0025))) (q (q (w 0x1e34009463b8eae 0x19763cc80128caf 0x4a32fc7950025 0x1e74009466f8e72) (w 0x1a263c880128ce7 0x69a009c6f90025 0x3c0d3400b8016 0x4600881a6801f)) (q (w 0x12a20d3c3670955 0xd9c25644a986ce 0x69e25b81a68957 0x12aa254c4b70951) (w 0x128451a44ab896e 0x1a3624e89c6895b 0x16943da89850645 0x22a44bc84c509b6))))) (q (q (q (q (w 0x1eb43778579094a 0x15c41f1851e8647 0x53c50d86ef0646 0x296406787a506f6) (w 0x53c4d887a70876 0xc8e50d83710f5a 0x1cec347c69b0ee9 0x286c2098691892a)) (q (w 0x258c20046b3829e 0x1e943ac83c10d77 0x10dc359849b093a 0x1ea41918a1b029e) (w 0xa9a191ca1b0916 0xf8c4b846b38396 0x12bc28f814f0d93 0x10ea191c3230dde))) (q (q (w 0x1b460678191072a 0x8cc0d085090ab5 0x1b564c285098a86 0x222a36bc1251135) (w 0x12c42bb42dd85ba 0xdcc22486dd8646 0x642378c373088a 0x1d6237cc00f0016)) (q (w 0x1004033817314a6 0x36406388f30786 0x1ce62318a2d13f2 0x1d644b183e30801) (w 0x1a4424d849d0f4a 0xd623abc0cf0826 0x1d5c2bc478d8662 0x1ea437883230962)))) (q (q (q (w 0x49439d46dd8dba 0x1d623abc49508f2 0x33c2bc46bb8d76 0xf9c2ac47918876) (w 0x1e6625886e48f2b 0x138e27184e51149 0x1b6442b87391361 0x1bc4258857f0f52)) (q (w 0xd042da47398646 0x160424a873b0e72 0x16d239cc6f10dba 0x18f23cec4951456) (w 0x1a443d4489b90ae 0x191c1ad46918826 0x1a4424e8a22938f 0x10dc35d46918f52))) (q (q (w 0x126c4d8849d0f4a 0x1e7436c889d0eae 0x1ea41f186910f42 0x1ce42c086f10826) (w 0x172431146918dba 0x1b76199831e8d77 0x1ce62d088c308ad 0x1a423abc3bf141d)) (q (w 0x26ea348c6f10916 0x111c2bf46f1888a 0x1a6c23d479d8af2 0x230e1da88710d0a) (w 0x19c4ddc1690eb1 0xec43d084010696 0x1a1444f847b0dae 0x1a6c4388a050baa)))))) (q (q (q (q (q (w 0x287e02a83d49437 0x1e92510c40307fa 0x1ebc3d488c31436 0x1e92461c57b050a) (w 0x230c24d89b1123a 0x111422487a90e76 0x150a461c4890926 0x286e2ab855b0466)) (q (w 0x1ec44ed86ad0c95 0xc8c4614a238f5e 0x1732461c3730d22 0x16345284a29867e) (w 0x1c6c23889e49457 0x1a76209869c946b 0x1b8420589010aa5 0x5fc2db86fb1076))) (q (q (w 0xd042db46e194b6 0x279c44e86d9148b 0x1cec29686e10eb2 0x271c34346e1892a) (w 0x97c34d847b11ce 0x1cec37087b10ab2 0x230c1da83e7092a 0x1d62191c3230f5e)) (q (w 0x19c0bb869b0be6 0xf8c24a84010e76 0x191c51c89d48be7 0x226c1ae46e18dc6) (w 0x294e50b835a938f 0x230c19185f30f49 0x17ce119890c8647 0x286252ac5cb0d29)))) (q (q (q (w 0x26d44e34a19868e 0xd7442785a2936b 0x155c12f84db14b7 0x172c3384a5d8ab2) (w 0x4400588f28ce3 0x104c2bd4a5f801e 0x135a531c28514c3 0x1b6a532c4db0352)) (q (w 0x1b6e3d787b10a5a 0x18e2533c4f513ad 0x119a191c8c30646 0x100c4b180fb086e) (w 0x12743d28759071e 0x18e63d489b10936 0x18e2534c39508cd 0x1a4446183230916))) (q (q (w 0x18e620c868e8647 0x273a347c8c90b69 0xdd41f9441f883e 0x239c37485b48d23) (w 0x11e433b84569187 0x29ae20c847101ca 0x191c51cca3906b1 0x29b647385b50dc6)) (q (w 0xc8c3d98a6f8b06 0x29c61b987b50926 0x276239cc0e90e71 0x1cea4ecc52d076a) (w 0x15942e746398c72 0x1e7c51388c3140a 0x118c06c869b05c2 0xbb439d86390f4e))))) (q (q (q (q (w 0x124c22484450b52 0x1ecc1b984890f52 0xd622e7ca710646 0x14ac2ac46399136) (w 0x118c0ba87588d37 0x11142e789b1093a 0x173e1b984890f52 0xd7a538c89507f1)) (q (w 0x100a1afc6e30c8e 0x1540038a738736 0x11e253bc3d514eb 0x29e62da86d70aca) (w 0x147a53dc84306b1 0x225c2da4a7d8a56 0x160c53fc341112f 0x1a4634884609503))) (q (q (w 0x14a4541c2310a89 0x20ea543c51f150b 0x1b842da483b8302 0x18b2370c5830682) (w 0xbec39c462d851e 0x11c407289fc8e73 0x13bc2e586a69513 0x286650c879e9517)) (q (w 0x2a3629d86510d61 0x13ba547c07302d5 0x21da548c5f70d46 0x3144794a9380ce) (w 0x2a2254ac463145a 0x3944ff4a8980e6 0x2a662c188b4952f 0x229251cc3331471)))) (q (q (q (w 0x272a452c5370a6a 0x17cc2ab49cb8682 0x2a6e17085a88be7 0x118a54ec3c9150d) (w 0x16042d44a9f8826 0x29e2551c2ed1543 0x174c2aa4a79824a 0x46c23c4aa586b6)) (q (w 0x173c24a8a6e954f 0x1c6a537c3230f66 0x2a260c086fb1512 0x155a537ca6f0f69) (w 0x104c2304aa989b6 0xfcc23b8aab86ea 0x108e3358422955b 0x1e7a335c3b51399))) (q (q (w 0x27361a787a1051e 0x2abe28f83b108ed 0x53e0a784af0826 0x10f2558c52d0b61) (w 0x2ace23284610192 0x1342357c6af0a75 0x136c3554ab589ee 0xdbc1c48ab2956f)) (q (w 0x2aee0ba84629573 0x155a55ec36d0579 0x97c1ae4abf8752 0x12bc55e814e9583) (w 0x12bc372414f88ea 0x2b0e257851e957b 0xa52562c3030331 0xf1428f4ac78596))))))) (q (q (q (q (q (q (w 0x11c1de4ac98a7a 0x29a21dec3f707e6 0xdd42324a698206 0x2b362e686a69597) (w 0x2ac2567c38908c1 0x4f44ba4ad18b06 0x8c41b68544827b 0x12bc56185290dde)) (q (w 0x13641d484d28ddf 0x2aa655484c495a7 0x12bc56183e30579 0x2b5e1ca846495ab) (w 0xd7256cc38b06e5 0x2a243ac4adb8c7a 0x28e43da4a8982fa 0x9c418188849473))) (q (q (w 0x2b7e19988de95bb 0x3421d4ae184be 0x191c51c4ae387a2 0x157251cc7a10b76) (w 0x24fc4ea4ae58a56 0x230e24688c2927f 0x1ed43d98ae78b06 0x1064544849695d3)) (q (w 0x1ecc3d38ae90f52 0x29bc1b7836d0f6a 0x2a2607989ce94df 0xd1c2dd8647127d) (w 0x28e43da848d0e76 0x1cc07488fe927f 0x5f437d871b0eb2 0xd1c3cf84970302)))) (q (q (q (w 0xdbc1b68a390f4e 0x28e649f8a6f0646 0x2a22537c0e511fd 0x11e422e84770252) (w 0x2ba642987ac9513 0x2294181827106ad 0x16dc2da858b0b12 0x1bbc2408abc95d7)) (q (w 0x101c29a854e95db 0x160c2468a6c880f 0x2b92536c7b50f66 0x167c2d8825f09b6) (w 0x191c36788c906ba 0xc142dd88a9140a 0x1ed43d985830e36 0x2ae425982bc95df))) (q (q (w 0x239c29584950b9e 0x2b442da85b10f5e 0x2bbc3d88a051192 0xfac3d9858314da) (w 0x275251cca390f6a 0x28641ac4a6d9136 0x16ec47f864701c6 0x13dc50d4a19860a)) (q (w 0x36454f4aef86da 0x1d640398a18953f 0x6040be86fb0e36 0xdb43da893f092e) (w 0x24fe51c832306de 0x1d6250cc4130ad9 0x9cc2aa46658cca 0x7dc18e4a398816))))) (q (q (q (q (w 0x14ac147852115e3 0xd3c2ec87a10f3e 0x227c3ac89870696 0x123c1b945d9940a) (w 0xf9c54144918922 0x81a4c3c51f0a52 0x264a541c5f90c1a 0xe2c232499389f6)) (q (w 0x2bd601981cc95e7 0x13424e6c34b1399 0xb7c57ac4d315ea 0xb7e2698a3f0b5a) (w 0x2bde20e80ed08b9 0xdca57cc53d0a3d 0x11244c54afb89fe 0x2bfe27a8a5115fb))) (q (q (w 0x2c061b784ff1315 0x155a4b8c97113f1 0x13ec4c54b038a7a 0x16d45518358960b) (w 0x12043484aa38666 0x7b452f46918762 0x2c1e199835894bf 0x2ca584c33306b5)) (q (w 0x153c3d84b0b80ca 0x281a586c4db09fe 0x85c033807300ca 0x149c12f816b041e) (w 0x1194295855501b2 0xea41d68b0d0f62 0x149e49f84db09fe 0x2c143d984b30bb1)))) (q (q (q (w 0x1ea4244848b0b9e 0x15342db45d9927e 0x215c36c834111c2 0x1fc2e586608a9b) (w 0x2bdc1fb83bd00f2 0x27ac3d04a0786f6 0x119434880d90a4e 0x101c2a68a070f4e)) (q (w 0x2c0426d83a90f62 0x1cec3b987a31316 0x215c35a84b3091a 0x21c433d86670baa) (w 0x173c58287ad0f66 0x24fc3d484890916 0x812293c5d90a1a 0x262a102c5c50c06))) (q (q (w 0x14b458645d989b6 0x262c58087b10a9a 0x1ad4246873b0f5e 0x122424585cf10ae) (w 0x149e293893f0f52 0x153645486c30ad1 0x15ba503c0730c89 0x143425f84a9139a)) (q (w 0x2c3626d84c8939b 0xc242d44b0f8b4a 0x2c4e11782809623 0x12cc4388685155d) (w 0xdc429e898b09ea 0x106449f8b010b9e 0x173a557c5270f66 0x273258ac36f06e2)))))) (q (q (q (q (q (w 0x2a2432887590d26 0x1e8c3d5840907da 0x273620c84770ee6 0xddc22e801907ed) (w 0x9b42e288a50b7a 0x27342aa854f04e2 0x15bc2c28587017e 0x1eac28f84a50ad2)) (q (w 0x12c20387730f46 0x106423b83b108f2 0x1a1458285cf07ce 0x199c33d88a90d86) (w 0x136c42b86b510e2 0x2abc3d88b151316 0xdde3d98527127e 0x153c2c28409139d))) (q (q (w 0x2e400f8a7d0b62 0x12cc1bd845d0992 0x11dc1d883770f5a 0x19ec342897908f2) (w 0x21c445486b50db2 0x262c3d884db10ae 0x24fc3b987ab155e 0x149c3d98419162a)) (q (w 0x101e259851e86ef 0x173c27a853d07c6 0x133428f49cd8752 0x173c1f383e3139f) (w 0x149c23a8ab30752 0xddc3d38b151316 0x68c2c94a7d927e 0x29f4544c9990a0e)))) (q (q (q (w 0x262c55983a9139a 0x149c23a83770f4e 0x14821bbcb15127e 0x15842d849cd894a) (w 0x215c51186d90cd6 0x14b429383b50f66 0x13d41bb87af0f62 0x158658a893f1316)) (q (w 0xdd41bd8ab30f4d 0x2574288852b1552 0x22a45028a2312f2 0x11d42b087ad094e) (w 0xddc3d783b50f66 0x107a1bbcb150a4e 0x163c5884417882e 0x149e51f8af4883f))) (q (q (w 0xb7a2b0c4390afd 0x9f42ae42df895e 0x29f607181669447 0x27e2554c85b0989) (w 0xdec5744aaf8826 0x14fc52f4ae986ea 0x125a52fc5570ab6 0x1e442bb483b9076)) (q (w 0x1ad441d85548f23 0xdb458a847510ae 0x20ee1bb832309b6 0x1234536ca6d0e75) (w 0x16a4176883b0f52 0x60424b4b11927e 0x1bec0c08a6c962f 0x16a41768b110816))))) (q (q (q (q (w 0x2c5c37d4a6d927e 0x2c5423a883b0816 0x20ee1bb832306da 0x160441d88c30f51) (w 0x5f4332483b94da 0x2c5458b84970df6 0x19961bb832306da 0x1a4c22e80df0b91)) (q (w 0x6c255871b082a 0x1e8c3d584c9098a 0xd7220ac39d0ee6 0xfdc1db84150a96) (w 0x19943d38ae907e6 0x14b43d7814f0f5a 0x25e42d8852b0a6a 0x1b64333867b0d0a))) (q (q (w 0x215c43888a90c7a 0x16042af83eb0f52 0x20ec2d682ed0b4a 0x53e49f83770646) (w 0x1e821dbc8e71221 0x2a540a6873b066e 0x10cc3488487091a 0xabc0778a26882b)) (q (w 0x6c2fc81bb0b96 0x12ac26284cb09c2 0x1bbc30486050f5a 0xec4023865b0cc2) (w 0x2ba41f983f7077a 0x14b43d784150f4e 0x16c42da85350a6e 0x22a436c866712f2)))) (q (q (q (w 0x53c23a885710e2 0x157c3b987a30f56 0xbb42d285810a8e 0x24fc1bb883b0b5a) (w 0x1bec0c083b6829f 0x16942c0814f0816 0x24fc41d85ad05da 0x163c52f8a1a829f)) (q (w 0x1ec427f85a50b5a 0xddc191836d029e 0x17ec2e2414f927e 0xcdc53c41bb8956) (w 0xede29e837286ef 0x26ea20ac38f09a1 0xdca302c06712c6 0x8c410c46098782))) (q (q (w 0x1eb425384c48ccb 0x1a461fe88a706ea 0x9d613a85f70c39 0x18761c8886308c9) (w 0x1bbe045808911e5 0x294a37dc3c9130d 0xa242b5477391ce 0xe0c55947ab8b0e)) (q (w 0x27ec294483b86de 0xff2461c3cd10c7 0xf0457c48f3870a 0x258e2c185b4927f) (w 0x26ee27281b1098d 0x2202536c0f502d5 0xec42004a79855a 0x2ba61ba84c4952b))))))))) (q (q (q (q (q (q (q (q (w 0xff257cc0670801 0xf342004b118752 0x10dc07e8462962f 0x2c6e2c685769633) (w 0x52c2434b1d8852 0xf042004b1f8872 0x2c8e1f285569643 0xdcc592c4ff1435)) (q (w 0x2ca621b8462964f 0x295a16fc4f505bd 0x163c52f4a5786da 0x222a52fc5a50b5a) (w 0x7b42ad4b2b818e 0x229c50f840283db 0x3d44244a1f871e 0xdb41c18a20965b))) (q (q (w 0x14261f28508965f 0x2612591cb231435 0x188414a45098a12 0x2cce14285789663) (w 0x255a59ac4db1435 0x72c5274b37851e 0x72c1c984d69673 0x1194064891c9677)) (q (w 0x79c26b4b3d871e 0x5a40a18758967f 0x181603381150c0a 0x100a5a0c1e70399) (w 0x10dc2304b43870e 0x10644fe4b458706 0x29bc3d349fd81ca 0x224e42b889294df)))) (q (q (q (w 0x19de23b867708b9 0xca24dac9671369 0x155c1e6851b10fe 0x1ecc1a389b51436) (w 0x1a343d086770832 0xea41c387a701ca 0x100c1d883750706 0x173c0a787a50802)) (q (w 0x187446c468d8e36 0x1a340338a6f0706 0x5740be87590e36 0x12342e787a902b2) (w 0x6040a787a5092a 0x1a442ec87b48d1b 0x232428f87af15a2 0x1ec44548a0512f2))) (q (q (w 0x229c2af84b307ce 0x2c54346849707c6 0x101a2ecc14f0f4a 0x53c3d288a70abe) (w 0x1ebc4f08690880f 0x17642ab84db080e 0x1a3424b83e307ce 0x101e0a787a5162a)) (q (w 0x262a2ecc6370641 0x1b6c37087b5139e 0x283c1fe83e70abe 0x2c5424b83e306da) (w 0x1cec473814f0f4a 0x2a02348c68d080e 0x15643da86e184be 0x101c507869115fe))))) (q (q (q (q (w 0x125c1b683e707c6 0x1cec0a787a5162a 0x1ed2203c55f0d1a 0x1204230469195ce) (w 0x1e943d8c38307fa 0x239e24585cf029e 0x1bec36dc3410db5 0x157c346873b0966)) (q (w 0x26d6203814f0f4a 0x157c4da8b050d21 0x101c58a848b0b9e 0x26d62af8b008d23) (w 0x1b7c32386cf1469 0x2afc29585b10dc6 0x273e2c183c907fa 0x13142b4844d0b39))) (q (q (w 0x22a44bc86c30d9e 0x275c3d684db094e 0x160c4e787af15de 0x239c3d389b50f6a) (w 0x101c24585cf0d22 0x125a203c14f0f4a 0xc8c1b6868d162a 0x239c226c4070f66)) (q (w 0x15c430284868b9f 0xea42dd85a510ce 0xf2454e83fd0802 0x1e94191844d06da) (w 0x1b6c20387b3029e 0x284a302c68d0e76 0x2bb454e84a51382 0x1ecc226832306da)))) (q (q (q (w 0x53c3d28b15080e 0x18143da85cf0f4e 0x173e346873b0db6 0xdb427f8a5f164d) (w 0x14ac12f87728c0b 0xff41d48abf0ab6 0x120457787988d23 0x173c30286910792)) (q (w 0x1ecc22683230d1a 0x53c3d28b15080e 0x10cc1c18460829f 0x11362248372880f) (w 0xc822e7c0e313a5 0x18bc16a46058bae 0x162c2c488a48d1b 0x1b6e09284788d23))) (q (q (w 0x151239dc4af10c1 0x6323b9c595034a 0x11923ccc02f0192 0x180c10447ad8722) (w 0x10e424347af8b8a 0x1c724e0c3c911cf 0x1f2a4e7c7cb08e2 0x12bc29449d3860a)) (q (w 0x284e44d888493c3 0x100a51ac3370b6d 0x13ac4524a5f8722 0x285c58444e989d2) (w 0x49c09585ca89d7 0xbfc19d835894df 0xd6415a85b49503 0x98c2e242b58676)))))) (q (q (q (q (q (w 0x22345844ae784c2 0x4b42e4488d8666 0x124c1b94aed8252 0xbf41ac4b05892a) (w 0x98c0cc4b15865a 0x5242434b4784c2 0x4400787788293 0x12541a0873c9693)) (q (w 0x213642686e29697 0x94e01582531681 0x1562065c0cb0af5 0x2c5a44b4184aa) (w 0x2d361a8875a9693 0xd6a5a7c0e50e39 0x296a5a8c5b71312 0x7ac0e84a5b89ba))) (q (q (w 0x2b0c2578a8483a3 0x1de443f8560950b 0xa742c7857896a7 0x1a7634e89da96ab) (w 0x2d5e08d849d02d1 0x25b25acc38506e5 0x251e19b8907128e 0x2d6e1c8808b0805)) (q (w 0x16925aec3410e69 0xa3c2b54afd95fa 0x2a26544898a96bf 0x11922d5c5810b55) (w 0x132a5b0c4610f32 0x144a315c2d50c56 0x15442638b638476 0x2d96480885b0d5a)))) (q (q (q (w 0x21b64bb820110d9 0x255a5b3c2f51211 0xbd445b495785ea 0x22e645c835c916f) (w 0xa9a5b4c0c70321 0x2dae2bf8577057e 0x15fa5b6c4330afd 0x2dbe2198577057e)) (q (w 0x15fa5b8c2211241 0x2dbe2198b6f054e 0x22e2585c1a51615 0x7ac0e64b7385ea) (w 0x1c9a5bac4d109b2 0x29542554b7785ea 0x7fc00c80bb051e 0xb5416884cb0402))) (q (q (w 0x189c34b8243048e 0x6d41ae863d10aa 0x18ce319832094ab 0x29525bcc33106b5) (w 0x145a52ac2f504ca 0x2644824b7b894a 0x14a4332851e96fb 0x185630a85148ccb)) (q (w 0x24ca5bfc38f09b1 0x24bc3de4b818402 0x2e161c483729707 0x14a25c3c38f16e9) (w 0x6b44904b898792 0x129c2b44b8b836e 0x2e3e30185c4971b 0x15b25c8c26716e5))))) (q (q (q (q (w 0x186c121456d8d82 0x2e5614782d09727 0x100a376c2670dd9 0x184c1214b97871e) (w 0xd9c25b89209733 0x2e76199877c9737 0xb425cfc3a908c9 0xc725d0c63d0c4e)) (q (w 0xb426c4ba38476 0x160c2cf402b8056 0x2e9e1328b08974b 0x100a5d4c0d50225) (w 0x134a5d5ca1b0752 0xcd418e4bad89ea 0x3a45b94335850e 0x1c1c4d98265175f))) (q (q (w 0x2ec624c889902fe 0xee25d9c4710e4d 0x19b403585310c4a 0x109449885130a2e) (w 0x129440a84591246 0x135c26984af06ea 0x162c2c484db1032 0x11c42d085a31532)) (q (w 0x19d424c87e51022 0x1904367863d1206 0x1042035c26506ba 0x26aa208c36b0cd2) (w 0x2a842da44598696 0x13d42a889b68c4b 0x189440d466989b6 0x1264455834100d6)))) (q (q (q (w 0xd7431f88c901d2 0x1162035c26505ea 0x3a445b806b051a 0x1d1c38389b304ca) (w 0x6ac4d7817d02fe 0x2ec40d481b50366 0x1efa035c4991132 0x22640358459869e)) (q (w 0x160c40c406b8932 0x19b625786f08c4b 0xe1440c83d506e6 0x1004201828f07c6) (w 0x26bc1a581771356 0x2ec407481b505a6 0x18f431389b31342 0x5fc383826506ba))) (q (q (w 0x226403582ed0932 0x1ae44c849908b2 0x156a1eac0e908b1 0xd3c18744598be6) (w 0x16f429c85c48be7 0xdc06a80d30aa6 0xec088810f081a 0x17ce2f988989157)) (q (w 0x8741d38ba90331 0xc2c353800f09e2 0x1efc2e585c90612 0x22ac07480df01ce) (w 0x12643f287871022 0x37e2cb82ed0082 0x194c030840d0159 0x34c07383a78b96))))))) (q (q (q (q (q (q (w 0x13b4089811101ae 0x1e1c40880df03c6 0xbb402084990fca 0x34c03783a681bf) (w 0x78c0ec810d048e 0x17dc19c815681cf 0x154c05685390216 0x1a8c1b58061081a)) (q (w 0x11bc22780e709e2 0x17cc2cb80df08d6 0x1f943c38811097e 0x5f43a3806b0082) (w 0x179c31e88551366 0x240432085e30c7e 0xbb41ae86430bba 0x12640bf870704ca))) (q (q (w 0x14bc11640619132 0x99419e81fb00be 0x91c00f810c80bf 0x2fc05380a90b96) (w 0xce415d815702a6 0x18f442a85cd01aa 0x19042f1863f0bce 0x22aa053c26506ba)) (q (w 0x35c235844308a2 0x16942c080a70ca6 0x1e1c4088553081a 0x178c4d980410fca) (w 0x17c32189010c82 0x1ac04a8b17102a 0x9941ae863f1342 0x5f43a3817f0e0e)))) (q (q (q (w 0x205429684991132 0x138426f881b162e 0x25403089af09ba 0x26dc24c82ed00d6) (w 0x8e444c817f08b2 0x14b440a405f9342 0x226404a8401079a 0x17c2a880619342)) (q (w 0x1ac11c8459136e 0xbb41ae86431202 0x12640bf870704ca 0x14b42a8405f9132) (w 0x100c1d48a74814f 0x1ac04a84bf0802 0x2a602f89a11132 0x13d43348061136d))) (q (q (w 0x26bc4b4881b00c3 0x240402f84db0152 0xd7432086430d9e 0x9944d9806b05da) (w 0x226424c817f0e0e 0x26dc27f8a7280bf 0x18458b8815014e 0x1b3c48089691036)) (q (w 0x1c1ae86410c86 0x26cc4d0806b012a 0x12640bf870704ca 0xe6a030c4db1132) (w 0xf0c24b40a78752 0x2542d4844907fe 0x1c05389a11132 0x16a2054c89902fa))))) (q (q (q (q (w 0x10041e183730892 0xc1440d80a909f6 0x2684035809500c2 0x17c44c84991366) (w 0x18402f85ac80c3 0x34c01b8a8a80bf 0x43c08888ab06d2 0x12fc1ea83070076)) (q (w 0x12643f287871022 0x2e6a01dc4710082 0x1aac28a851103f6 0x44406a80d3006e) (w 0x10041d883d5021e 0x13742728815136e 0x1e1c01d89af162e 0x268403580950082))) (q (q (w 0x11c4030817d0e8e 0x24042f1863d1206 0x190436789690c86 0x5fc383826506ba) (w 0x126402f881b060a 0x296a01bc8991366 0x26c201dc30508e2 0xde44c803706a2)) (q (w 0x10608f80d302a5 0x155a02fc4a70ad5 0xf94294406189fe 0x20c37b406b8a42) (w 0x1c438140a980ea 0x53a054c0a90ec2 0x38c47f40ad91b6 0x356205855481a7)))) (q (q (q (w 0x191206bc08311fd 0x3d422b40df84ce 0x1d8408c874281cf 0x4643a7410b8f9e) (w 0x1482086c7db0eda 0x265c2d441138a7e 0x125a08fc57903e6 0x99c2a841d982b2)) (q (w 0x8b64b085ba83c7 0x2c32e42bb8666 0x2c3be4307801e 0x10f219cc011001e) (w 0x18ea19ec483088a 0xdae008800b001e 0xd7e1a0835f12d9 0x13621d3cad3072d))) (q (q (w 0x12bc26943d5895e 0x173434a81a68887 0xfd61da83f4889f 0x11dc1ba8a710d05) (w 0x10ae215837288a3 0x1c3a22cc5830ffd 0x129c3e1446f8b06 0x84e10985288907)) (q (w 0x125a26fc58114c1 0x1daa276c36d06de 0x28b4082452f8a5a 0x2e841ab453988c6) (w 0x178e118836a8aab 0x225a2f9c20d0225 0x17de1a6875904ce 0x194e044808b0c75)))))) (q (q (q (q (q (w 0x99c334c4dd0aa1 0x140c47d84d28d47 0x9f413f836a8a07 0xab405d8ac68d57) (w 0x22ae17a8714912f 0x14040f648b78eb6 0x28144ae851283db 0xed423d49618402)) (q (w 0x2acc0048398932f 0xb642d44399887a 0x146408f857905b3 0x6fc0cb8296887b) (w 0x2fc2e486070c46 0x91418e83210036 0x18f442a86310486 0xc820cbc20106ae))) (q (q (w 0x215431882450086 0xd5c0cb863d1357 0x8044d541978402 0x26be10085129357) (w 0x26c62bc84af1331 0x26c42c083330bed 0x17de3b683470eba 0x704153800d0cc9)) (q (w 0x28541b581c38386 0x12bc2bb857f0b1e 0x26de51f836a9363 0x296e1e083e71585) (w 0xdac27c81c309a5 0x14a45428231142a 0xdca0e1c4af1586 0xe1452d8a618de2)))) (q (q (q (w 0x118c1cb4a5b895e 0x8640e08ad314e3 0x16c52d84af06d6 0x2bd41d48a708383) (w 0x31c0e081a1041a 0x24067829f0546 0x1b920e0ca5b095e 0x16c1e883710da2)) (q (w 0x2982368c4af14b6 0x18ec1c686d1078a 0xc9402d84af0382 0xe5c004843a8383) (w 0xe5421b863a8da3 0xdcc1e286d094e3 0xaf421c863a94e7 0x29c4539836d071a))) (q (q (w 0x16c0e0857f0f3a 0x70652d84af0a36 0xaf621c83cf0c75 0xe343728a7595c6) (w 0x1ac52d836f0712 0x1ac53084af0382 0x70a0e0c4af0382 0x1e7421485770b22)) (q (w 0x28c40e1c4af06e2 0x2b0c52d8007072e 0x70c3724a8b8382 0x704257839514e2) (w 0x12bc36886e48387 0x296c54581c30cda 0x15dc2c881c48cdb 0x182a0e2c371085a))))) (q (q (q (q (w 0x115432d846908da 0x1ad43318675077a 0x2cc37b840b0a9e 0x142c37281ef0826) (w 0xf5c56483e90eda 0xac01381c506e6 0x22cc526839709b6 0x14343b3875f0ec6)) (q (w 0x1dc452d876106ea 0x14a456182310a56 0x19b423a84af0382 0x25d402b81c2804f) (w 0x704294866d004e 0x97c0594027895e 0x186412482430152 0x253410a804f0eb2))) (q (q (w 0xeac0e0852903ee 0x6a41c48a5b1166 0x13e257802715a6 0x1ce20e1c4390dc9) (w 0xeae38a81c588e2 0x1d6c0e383470cc9 0x104c38a84710e72 0x70c3c885810dca)) (q (w 0x1d8c459804f0c76 0xdbc1c4838d15a6 0x12bc3b881c1004e 0x8c44db402794b6) (w 0xe3453a8ac30a52 0x163452d84af06da 0x178a027c0270b1e 0x29340358ac309fa)))) (q (q (q (w 0x29c4027837314e6 0x163c2c68a5b095e 0xcc4d8404f804e 0x8c41b584fd09a6) (w 0x70601384af1586 0x2bd401982a30c75 0xf8c0e041c389a6 0x163c2c6837300d6)) (q (w 0x16c20e0c4af004e 0x148442b852b0db2 0x12bc0d081c3041a 0x13ec1c488b3136e) (w 0x163c027857f0382 0x9c52d84af0b02 0x15e414d811e809f 0xa9a0e1c4af0383))) (q (q (w 0x15dc2bc80cf05b2 0xa8408f42d9895e 0x13c2bc81c305b2 0x14a2027c027095e) (w 0x13c1088521087a 0x16b20e1c4af004e 0xdcc27d8ad305b6 0x84403581c30b1a)) (q (w 0x13c14d8a4106d6 0x149a0e1c4af004e 0xdcc27d82d98692 0x163c1538a1500d6) (w 0x3400384af0b1a 0x47c0e18027009e 0x70e01384af0386 0x1ac1b9838914e9)))))))) (q (q (q (q (q (q (q (w 0x13c0038a5b0a52 0x12bc0e1879d0afe 0xe3410889b6871b 0x13c0e185790b1e) (w 0xdca013c4af004e 0x2a12027c53d09ee 0x70e027850b06da 0xa6c2bc879d0b1e)) (q (w 0x8445618b7506d6 0x7ac003805b042a 0x9c42984af09b2 0x33c0e4863a871b) (w 0x2d542bb85790432 0x72410c43d78b1e 0x15e4067829d0c76 0x16440e143e98aee))) (q (q (w 0x146c1b583d707d2 0x12bc26c81eb0462 0x70e1c6802710a6 0x86221ec61f0b89) (w 0x90a234c1c7068e 0x2ec14c861f15ce 0x186c31782d505a2 0x1d5417b859f0da6)) (q (w 0x1d6410c83150ece 0x6a442984db0abe 0x1dc42c082ab03ee 0xf5c1f484690eb6) (w 0x9c26c838d034a 0x22641d5446d895e 0x18ec15e84370ec6 0x11a43ad846d0392)))) (q (q (q (w 0x16042c886e50826 0x6941eb83e90ee2 0xe3401384af09b2 0x2dd215ec1c31586) (w 0x2427d84f50bee 0x111c2b9843b0b2a 0x7ac15e836b041a 0x12bc01384d910a6)) (q (w 0xf5e359863a8757 0x2d841d543e9819e 0x165427d8373078a 0xe341f485790f3a) (w 0xdac10781c31586 0x12bc26c81eb057a 0x2dd20e1c02710a6 0x13641eb80090546))) (q (q (w 0xeac0e1857e8757 0xaf41b5820d041e 0x12bc26c81eb071a 0xa9a0e1c02710a6) (w 0x8360d281c70692 0x1bdc05482691215 0xeac4a683cd0166 0x13640d4885309b6)) (q (w 0x14842958529004e 0xa9e3ac84af0386 0x82417882f9171d 0x90c12382d1008a) (w 0x154435e861b0c5e 0xac05986f704d2 0xc54150875b16ea 0xa141068759054e))))) (q (q (q (q (w 0xdbc1d685950af2 0x1d9c3aa87710a16 0x7ac0d484db0a1a 0x14ac013885309b2) (w 0x8cc10e81a50eda 0x14840358545046e 0x2982106c4af0386 0x9c429820d09f6)) (q (w 0x83625781c300d6 0x214c10686f1009d 0x12bc0e18521004e 0xdac14f879c841b) (w 0x13640f58113009e 0x70c290802710a6 0x1cea153c20d095e 0xdca15ec36f0b1a))) (q (q (w 0xaf437282f189f6 0x9c42980cf0aee 0x83425781c300d6 0x13ec3b9420d854e) (w 0x8342bc879d06e6 0x70c290806b054e 0x9e257802710a6 0x10020e1c2e908c9)) (q (w 0x244200420d8792 0xd0c0d28344854f 0x129c42e864a857b 0x1f7c238871e85d3) (w 0x11841d489f88687 0xe36013876e868b 0x2eaa1d5c0e90e29 0x14042ad43d786da)))) (q (q (q (w 0x11841d485ac87d3 0xd1c1a7875c88d3 0x149e04187ba88db 0x34414285810589) (w 0x23240a9831f0b6a 0x34619b85e7113e 0xda0a9cb4f0f79 0x33419e40378896)) (q (w 0xcf604886ee858b 0xeca2a7c08f0ca5 0x4437c43b3893a 0x39e25080e68bc7) (w 0x2a9a2fbc49b13cd 0x128c4ef460b893a 0x198e24e88788ca7 0x29b2336c4a115ed))) (q (q (w 0x62c5cd46b38942 0x1b4624c8a6a8d7b 0x1d5a211c3650845 0x12ec45246ef86da) (w 0x126624c86768df3 0x1a42274c4b909d1 0x12744fe46778976 0x1ce60c28b8a8d23)) (q (w 0x2a5a271c4b909c5 0x1c05147578942 0x126c33540a18142 0xd7e139835e8147) (w 0x2162e185db0109 0x176e3ce85950af1 0x19ae3ae897b0f41 0x1edc3d0c0e30e3d)))))) (q (q (q (q (q (w 0x19ac4ff834d10bb 0x1f3c08a875d0946 0x4543ab87d10706 0x19ae0bf875d0e3e) (w 0xa9a3abc27b0ab5 0x12bc52548a58792 0x129c263490b90a6 0xcc26781d0929b)) (q (w 0x133e1bd84c88067 0x142a4bdc8c912d9 0x8624d8c4d315a6 0x26de290851f00b6) (w 0x2d0a4efcacd09e1 0x25c31d40998132 0x29242a849e78136 0x1484035854493fb))) (q (q (w 0x20a426e8836942b 0x209426e88309053 0x3c00886729483 0xe9c26c4a498016) (w 0x292e2c1880c874f 0x16d2526c3b50a2d 0xfa52dc60b1146 0x10642b4403f875a)) (q (w 0x29ae238871494c3 0x41a368c11b0da1 0x440c940318062 0x632536c00b001e) (w 0x111c2c94a718022 0x164e2c18832888f 0x1ef2539c5830f95 0x112454449cf939e)))) (q (q (q (w 0x141e588850694eb 0x15da545c4dd0b3d 0x10cc5164a978866 0x1a2e1e7868a9533) (w 0x16fe4b685bf12ed 0xffa028c0510c75 0xa40284aa1870e 0x2a9e13486f680a3)) (q (w 0x16d2563c6e912c5 0x1b6426fc47909be 0x2b8e43888570d0a 0x1daa57bc37b0ec1) (w 0x2c463b78027804e 0x29b25a7c28f05a5 0x732185c3090616 0x2dd41cb83a70a06))) (q (q (w 0x15c02d8974872f 0xe9e1a7871c80af 0xe145c5c1770805 0x12840bb87149737) (w 0x9cc5294ba18e4a 0x1cbc379852d0682 0x1cb45d083d702fe 0xdcc24687130792)) (q (w 0x128438a848b0912 0x14b43964a538e4a 0x14ac2ab85250e5e 0x7dc31f88c90b6e) (w 0xd04132893106b6 0xea4033808f0de6 0x26041fe84010e36 0xdcc246871314a6))))) (q (q (q (q (w 0x128438a848b0912 0x12241b987b10e4a 0x16045c64a538916 0x10041f189729743) (w 0x26cc0bb81751753 0x294c393849d0e2a 0xd041398aa49367 0x12cc294872c94a7)) (q (w 0x10cc24081f70402 0x118c03a89330712 0x5fc0ba86f308ca 0xd441a5871b0e3e) (w 0x12241b984a30e2a 0x1c8c24f87250916 0x258a499c9b3133e 0xd5a4d9c35b0c52))) (q (q (w 0x17d433148af915e 0x91430983568beb 0x44005818e8c27 0x1fe40da87ba954b) (w 0x185e30b82469757 0x198c5d8c1190e8d 0x185443d4bb582d2 0x13d457a46158402)) (q (w 0x2ec60978bb0976f 0x2ee607a80e30e49 0x1cd24c8c1b51321 0x1d825ddc125025e) (w 0x1cfa5dec49b093a 0x3943e84bbf8236 0x54a5e0c71f0eba 0x38c39541539772)))) (q (q (q (w 0x1eea5e2c1b51787 0x195a1fac7c507ea 0x2f1e00780110016 0x16ea183c011060d) (w 0x6d44154b939726 0xea441c4bc98f96 0x6441e583449797 0x20e42bd84cd018e)) (q (w 0xdcc22486f11532 0x270c4dc89751796 0x3d416a4bcd8866 0x90c0228b70979f) (w 0x46453e4bd1848e 0x99c4a886a297a7 0x2f56133835a92a3 0xb5a5ebc2f506b1))) (q (q (w 0xc240824bd9851a 0x182a5edc00d000e 0x1c43224bdd8d02 0x285c4424bdf84ca) (w 0x2f8629689ae942f 0x296a4e3c2f7138d 0xa842bd4a5b8682 0x2f8e06384628543)) (q (w 0x11ea189c1a50625 0x1c40b445d98bb2 0x97c5844be5825e 0x2f9e1fe83a90ab6) (w 0x1d8c44c884110f1 0x2f9c0be88030c7a 0x21e62008067091a 0x1d14275c33709d5))))))) (q (q (q (q (q (q (w 0x97c55f852b10f2 0xff41b983a90ab6 0x14ee358853a90f3 0x822358c33b1451) (w 0x28a61218247008a 0x113e2c1858b089d 0x7245274be78b66 0x91400d81be949f)) (q (w 0x7c0de41bf8486 0x2fae0a9876297d3 0x6fa33bc39f0ced 0x2d7a0dfc5c50bfe) (w 0x100a5afc80d1496 0x22c4824bed80ce 0x28be51784c497df 0x236048808d1165))) (q (q (w 0x22425f8c6ad0a25 0x1e6204dc09b012e 0xf2451947998796 0x2fd631782d097e7) (w 0x2245fbc3cb0801 0x2fee5eb872497f3 0x169a5fec12b0b79 0x100445945a789ea)) (q (w 0x17e62fc86ae97ff 0x1abe392889b17ad 0x1d12600c51b0801 0x23542ad4c038232) (w 0x13342014c059016 0x181630285ba980f 0x2c9a604c3331221 0xdbc43c4c0b8dde)))) (q (q (q (w 0x26c5ff4879941e 0x22cc44c83c90872 0x14f41e085248137 0x15ec04d86ae97ff) (w 0x1604488409b8666 0x24bc199809b181b 0x149204dc7bd1012 0xc7a607c53d078a)) (q (w 0x18c442b8b4f02c6 0x203414783330c4e 0x58c31e835882c7 0xf2444c41638666) (w 0x24bc0b14c119166 0x26c0b1c7630f7a 0x155c5a08c068137 0xccc60685789683))) (q (q (w 0x1ef4497850d0962 0x1abe19986ae980f 0x2d02606c42d12fd 0x15ec2bf85811296) (w 0xd6431f88c9181a 0x25ec31f494b95de 0x252c4058bfb12f7 0xccc35788b31132)) (q (w 0x301c49787bd0a1a 0x2c9a04dc09b0f7a 0x252e37786af8912 0x58a5a0ca4b1221) (w 0x10ea04dc7d10136 0x11ea0b1c57f0f3a 0x26a5fdc5b70a1e 0x234426f409b86a2))))) (q (q (q (q (w 0x54c4ab44df9192 0x26c14287bd0e4a 0x26e3b187d10666 0x26a603c0f10b79) (w 0x17fc2e2409b86a2 0x304e34a84a8981b 0x156a50cc5811431 0x14ac49a4c1589fe)) (q (w 0xd4a49ac8cd023e 0xdd45864c178136 0x132c1d084f29833 0x99c6024c1b898e) (w 0x1bc45ac4c1d84be 0x307e257893f16ea 0x308640788c71681 0x171434984ab1375))) (q (q (w 0x7e400c85bd0b92 0x1a5c12182d503fe 0xa1c14688550c4e 0x1554457863d051e) (w 0x308e0da8333110a 0x3096132817f0e09 0x2df66108b7d183d 0x24332848116d5)) (q (w 0x26c2578397000e 0x1a540ff85ca872f 0x12a418e81b30172 0xa3c5ca8b4f12b6) (w 0x1e0c3f1880d16be 0x2df41cb89a096bf 0x21945af88071426 0x221431e86270c62)))) (q (q (q (w 0x1e0c60b8c251846 0x231c28687e3100a 0x26c3d38333101e 0x176a1cbc7d10f7a) (w 0x6a414289b10346 0x2bd25bec243063a 0x14ac0d0855109b6 0x2df40fb88cd142a)) (q (w 0x2d7c25783971016 0x189c31888651202 0x18f4321880710aa 0x143461288851846) (w 0x1ef43c188050fc6 0x26c1998c170f4e 0xe5e463880f0fa2 0x8040da8c251111))) (q (q (w 0x69c4d748cd9012 0x17242e286930a66 0xcd4147828d0b7a 0x18c448189ab063a) (w 0x222431e81b30356 0x69e1008333110a 0xe5c40488cd184a 0x1e0c40287e3118e)) (q (w 0x26c60b87a70f7a 0xfc41bf43978fa2 0x12ac26384cb09ce 0x172c2e286930cb2) (w 0xb5400c85bd0b92 0xa1c14686270d2e 0x18f40ff81f9051e 0x22144448555115e)))))) (q (q (q (q (q (w 0x24bc0da83331426 0x14343c188050fc6 0x13f42fe4287984a 0x47c269821d0b1e) (w 0x20342e484af0332 0x6cc0d5828f051a 0xcd419080430352 0x1f8c3098889063a)) (q (w 0xccc3de8783100a 0xcd6442863d0c62 0x15aa1f8c4af1269 0x1a540cc84a90b0e) (w 0x6ac05c85cb0b92 0xa3c5ca8b4f0366 0x7e41f8880d12b6 0x232419a81f703fe))) (q (q (w 0x18fc313863110ca 0x20143f188850c7a 0x143419987bd0f06 0x3094143892f100e) (w 0x24bc44442878f7a 0x6d449781a6866b 0x20241008c25066a 0x1f8c60b8397050e)) (q (w 0x1e9c3de8783100a 0x2ff204dc7d10136 0xa1e2e281a7824e 0x8b219ac0eb180d) (w 0xbb4169422d8402 0x1dc2e4439781b2 0x7e412143f180fa 0x15441d184f083f3)))) (q (q (q (w 0x139e11282290aa6 0x1992278c34d0135 0x15561e484fd90c6 0x184e11782330a49) (w 0x202c431c26715bd 0x156c2a08afa9113 0x80418e45418ab2 0xc7405f8a78915f)) (q (w 0xd343d348cd8642 0x23c20049358136 0x284e46683589357 0x18f418186311199) (w 0x65e100835b032e 0x237a57dc4f70ab5 0xec41ff4b5f84ce 0x2ff61a7876296fb))) (q (q (w 0x1d1404d87d10232 0x305e3538c1a980f 0x24dc5a04c1f8b9a 0x14cc4938196926f) (w 0x1e0c40287e30a56 0x1f44199809b058e 0x1b645f389ae832f 0x18c413182610d5a)) (q (w 0xccc190888d0c6a 0x226c4af46358402 0x257e40787d10666 0x2c2431e8697145d) (w 0x2a7413384dd094a 0x201c37788791016 0x26bc25784fc935f 0xd3c60888b31132))))) (q (q (q (q (w 0x8e4407809b0fa2 0x1b9227ec95f126a 0x1bbc43c86f10902 0x1f441a788b31132) (w 0x1a8a4d7c4b10136 0x99c2968b090ba6 0x1f4440389af1016 0x20244af8935101e)) (q (w 0x12343a245d389fa 0x1d8c44c89af8232 0x20140cb8635069e 0x1f442af809b0f06) (w 0x22340b28bfc832f 0x65c40582671262 0x202410085d3097e 0x1f44199809b09fa))) (q (q (w 0x65e4af8935101e 0x24da27ec34f1131 0x1f4440781970666 0x174e0418662832f) (w 0x219c584823d02d1 0xecc2ec86870c8e 0xec41e48803025e 0x18d61998a5710f2)) (q (w 0x18d43f980830be9 0x18d656f87d08beb 0x13fc29e848906e5 0x18d412f855b0ab2) (w 0x65c3e885f51006 0xd3c3b184f10f4e 0xb7c57f45f58136 0x222427881970bea)))) (q (q (q (w 0x17d627887a70fa2 0x16ca31ac48d180d 0x14ac2a88889932a 0x7dc46489010a4a) (w 0x2c24446863f0c86 0x1bbc43c880b04ce 0x250c29248798666 0x18c4464832103ee)) (q (w 0x2c2249bc63d0c7e 0x21e425f8937183a 0x304445988990c6a 0x13c43d385f5069e) (w 0x26c0cb87d10666 0x202c4a185588beb 0x18c412f82670db2 0xccc0978321111a))) (w 0x13c43d3820117fa 0x202404d87d11006 0x6358bea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(19,1094501713648107550),(21,127008760782983),(24,963879732268687506),(25,128106460790951),(27,14630510679),(29,4464621029226292051993),(31,128104380047494),(32,10478160494420411228179),(39,8892398125847945208020),(40,5829869268257387700254),(43,1094495120404078731),(44,13892804747),(47,13651113095330943262770),(48,136905372827849),(53,129207784546474),(66,1582191371073917348503010435743750),(70,963866537256673375),(73,55011991514685236757053486),(76,113812943659143),(77,117660227911766),(80,927837191354318991),(81,58829979664463),(83,1049465171377447046),(84,927828394320977935),(86,113261375897646),(101,1099011913835307155),(104,126037453499358647452672026),(105,423368603623170062),(106,13577312602188029493265),(107,423381798836494358),(111,34155622644226551317708814),(115,12617969311018801094687),(133,7600896314770914394139),(134,8855274911783164182555),(137,1085496717980573866),(143,1121530463943147702),(158,8966104026352293486731),(164,986403780672577695),(167,11677712430),(169,117659958239255),(177,8966135553199758000274),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(203,136353804664918),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(211,117570471193471488694116358),(221,282282369181081190045405478946),(222,10847144907794660253702),(223,411078048925814595148352666896638757109794),(224,1121530463943147701),(225,118210789040295),(226,36574286111353832382849049),(230,819750800968704134),(231,1035923583082487942),(232,1049465169229701254),(236,119860996178075),(241,1657386792527921199),(242,127243279689435022388150280),(246,136905372410025),(249,16712106153),(252,11142099159290017587238),(258,2028384577127457100133599765872650),(259,10994736874783114616842),(260,10994736881380184383498),(262,129207314800782),(265,1058470170803527855),(268,837765199746654346),(269,1053944578930204810),(278,3948026603128125538351),(297,100067437764751),(314,2271877479334687806636249575604240),(323,16616688732437931716369072554770653190),(330,11289668611578937106450),(331,11289920813158069854226),(332,11289920815357093109778),(336,1099011913835569335),(339,113813010899089),(340,1089971177462849682),(346,25503989813),(349,51681006338090),(350,12685099164),(353,136355885252797),(354,16242073755),(364,9187523510829667803318),(366,837771247530205330),(367,9187573055923731357870),(372,4243233078744483151910),(376,1121524415823773900),(387,1089970077414260850),(389,1121521114201645228),(391,16644513974),(392,175925618925585),(393,16644513965),(401,133604085973038),(410,117570471175457090184601610),(412,837768498281513018),(414,932325396946477102),(417,1116994968142667834),(418,1049465171444646094),(431,508965585523286033),(437,810742502202261534),(443,940939013525358918276846411805),(447,12027664488512367419398),(448,12027736546106405347334),(454,1058472916629209118),(459,1396217599444312114),(460,599232500292500700848365093064),(467,10670751768),(469,711616573571579927),(473,1558295503815794719),(475,1085497818096500936),(476,12175256455500821782538),(477,12175328513094859710474),(478,6775141880085588885621298107613254),(489,8634062630277010899082),(490,1094503917571063974),(491,1085496166949920910),(500,136905372336297),(504,122406174417886809864421391),(506,6774904225824438227951665614864398),(514,968389382498762887),(515,1094495120404373705),(520,277328795044833386145847509058),(522,1044962122311327951),(523,2332724719933924086383570313297926),(525,16174678121),(527,136905506611381),(528,12470404365078758055954),(529,282280555275775397087943393298),(530,12470512453668838203410),(533,968389932053233811),(542,11326751249810657181730),(545,1094503917638443174),(547,134706416476340),(550,16443343048),(551,299616854350871959857212489762),(552,60147527923586310206996494),(556,1089984367642452046),(564,1121514518809747640),(566,12281397278),(567,1089950282781990928),(577,8486321992267675230262),(584,14698479773),(588,3357699279667662995478),(596,194620672491619),(597,194621209395299),(598,1288077325875011610),(600,15705358563),(601,16242229475),(602,16242262243),(615,13208337187767973437478),(618,1044962122311188519),(623,126039482614137331131056154),(625,2454431560583041301546289728946210),(627,911232676665532739478851264552),(628,299615645683329272013247643682),(629,59377587716125),(630,14631379100),(631,13282160193960348811304),(632,117660227854422),(633,13282196226605859799080),(638,119861130223711),(641,1085494518957547689),(643,8855486620551492485288),(644,9150670556728431042760),(659,7600878243190485016591),(663,1053929181807484958),(668,968389380820680850),(669,14905473674646081077292),(672,1121528812594921645),(678,522480785271013458),(679,932325396946477086),(682,8670987648569691291822),(688,1094498968963268755),(694,1878064824006098994),(713,1090003059340124272),(723,1121530463808970936),(725,136904768422005),(733,3539038),(734,14351864145614343323654),(735,508965587134152752),(736,14499438098204019736582),(737,14647012050793696149510),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,14942159955973048975366),(741,15089733908562725388294),(742,15089887040847405711394),(743,28411823044005510452027406),(744,3449143),(745,10551947481162623344671),(746,3514655),(747,3547451),(748,28413114401664562478006298),(749,1117026313418735794),(750,3481873),(753,98968060395688),(755,3416349),(756,3547421),(757,3121439),(759,2547999),(760,2744607),(761,1085496717980590253),(762,129206979084374),(763,12765628834200219279389),(764,2271899778577775211286597128749090),(765,3187043),(766,963869287847886934),(767,3186983),(768,120410952876179),(769,3186987),(770,423371354281426970),(772,1058462474557808840),(773,1558295504352436253),(776,3285347),(777,129206173704365),(778,32644945066125572801159182),(779,1616818657659502606),(780,2482270),(781,3547439),(782,14430101639),(783,3186995),(786,1089990964712218714),(787,3383607),(788,3121473),(789,31133455732197912253612054),(790,12654984380961251581974),(791,3547447),(792,3383611),(793,1364623676401860634),(794,119861130248278),(795,2842939),(796,6308724792),(797,711649014735487006),(802,3468240113826888073230),(803,3547457),(804,3318087),(805,3473502),(806,3318091),(807,3318099),(808,14942313105852063088706),(809,1288072926217846801),(811,1035908187906162790),(814,1089951383434608754),(815,1080944184179867760),(817,1288079525166702606),(818,8670987639222433071242),(819,3514703),(820,13577348635934797389872),(821,7416487436222070923322),(822,12618090908207934595091),(823,702641815480746012),(824,12507189738243388162054),(825,1116972981198831736),(826,3383639),(827,2454461274167221095462690596651042),(828,25503375420),(829,3514711),(831,2842945),(832,2842911),(834,3514715),(836,1053922586415644778),(837,1058466323049701515),(838,1950089428668301334),(839,27985346620),(840,34759975017706601956188174),(843,3383655),(845,16174678125),(846,109416789780668749611425866),(849,13577348635934797389871),(852,1634868794391068720),(853,8892141388778314014750),(854,3481963),(855,1121528814071668940),(856,1842027227269890082),(857,1288077325875011598),(859,113809588076679),(860,3022942),(861,11326598117525976858630),(862,29922832695026112912244742),(863,3121523),(864,3416435),(865,3449203),(868,14161633480),(870,544999333834850360),(871,3449209),(872,36574249204354882658869273),(874,9150670556728431050952),(875,1414180314733232157),(877,12765570287405265018909),(878,172627285393434),(880,97314900172829),(882,1117026313418997970),(883,7302553858654636807934968194465862),(884,3121246),(885,423371354281492506),(886,1441214006856900633),(887,1035948325181448397),(888,16309305557),(892,279807395206457740615961870370),(893,1080993118353580239),(908,80273610948632),(924,2089335797133173826439968242941962),(925,74962367014719950362837190),(939,132506721837201),(953,9150688574425945243852),(954,51683154083866),(956,819735405792378934),(958,837749804301860922),(960,927821796849270862),(962,14315123807345938333762),(964,981864992377716826),(966,175925820325917),(968,9003105606939157643476),(970,16174915760),(972,8080624277619236724887),(974,133605831123122),(976,837701420219359255),(981,1666395090622799925),(982,118211392749703),(983,2150183023526277184971203076702218),(984,120410953343177),(1044,9150675058121249792105),(1052,133605361377478),(1053,1089990971021189321),(1054,196819561537603),(1055,196819561537571),(1056,3383583),(1057,2629919),(1058,1445707159513022486),(1059,11437373169657520209951),(1060,1288079525166702614),(1061,6420237140058287759494),(1062,25568935984),(1063,3088705),(1064,175929444204561),(1065,1094503917638443206),(1066,3383599),(1067,3383390),(1068,544999332895195192),(1069,3481959),(1070,837769590141607959),(1071,1855549574715605048),(1072,9150666051479267770566),(1073,62128715685935),(1074,3383667),(1075,3547423),(1076,11142297321521979711530),(1077,9039999100585275711690),(1078,34156102367665457033764878),(1079,175929444204591),(1080,3506270),(1081,1364642366220353550),(1082,1080949679992578107),(1083,13892698183),(1085,11142315338119512449038),(1086,747772005199160331514836926478),(1087,1094477525801844870),(1088,282280554095039643588122443794),(1089,1396182408629731366),(1090,175925820325936),(1091,136355885252793),(1092,1711504754847064124),(1093,837771247731761298),(1094,32438814588954),(1095,3468258128225397555214),(1096,963850593868234838),(1097,4464621029226762141752),(1098,3481935),(1099,1378133375638200343),(1100,119861130018911),(1101,2629726),(1102,3383643),(1103,3416379),(1104,2580767),(1105,3121499),(1106,1058466322848276625),(1107,127008023109834),(1108,3440734),(1109,86865244250142),(1110,3481903),(1111,11585037196439035723823),(1112,34156102277593464486354958),(1113,117661569892447),(1114,544999332492312632),(1115,100066161795102),(1116,252231818924048406),(1117,1414228693312036890),(1118,1292563883072208918),(1119,3449175),(1120,2810143),(1121,129207784562827),(1122,423364756406321166),(1123,1117010367546572857),(1124,3416445),(1125,1062978718233223343),(1126,52174511276858908223245567086349860904),(1127,270242369075724302),(1128,3416411),(1129,118211393167502),(1130,9187528005075795230806),(1131,963865988372881454),(1132,7637843854910089724038),(1133,927837191353917486),(1134,8486484121853924925523),(1135,6308724784),(1136,6308626461),(1137,1035930179346415677),(1138,1089973374874959933),(1139,1094495119531524243),(1140,128653330300989),(1141,1117012564959494239),(1142,13208413754460270542886),(1143,1117005967889727583),(1144,1117010365936238687),(1145,127007486197961),(1146,8633787858466026315806),(1147,8929278060856559296542),(1148,118211795402899),(1149,16174620839),(1150,8486340030308973068315),(1151,51679127060494),(1152,3481969),(1153,3383659),(1154,127007485706375),(1155,11585037195888474431514),(1156,3800281511003024400398),(1157,73450914556265487358607560),(1158,833263249520951440),(1159,25568968760),(1160,7785119800),(1161,7785087005),(1162,8486484158686758821927),(1163,3121515),(1164,486447590205374524),(1165,14228742344),(1166,127008023134415),(1167,16616688732438838669006218255830958086),(1168,2028404384168011861222355525255174),(1169,2170465435547780508135207559380998),(1170,1116979576859156510),(1171,16175169585),(1172,11142315338119445266446),(1173,1117021357562339383),(1174,21475229725),(1175,117653516001335),(1176,270242369075757070),(1177,778264),(1178,117660227125294),(1180,16643465271),(1181,32439351459866),(1182,9150422825756194070571),(1183,1085496717980852429),(1184,711635265403674654),(1185,25503309884),(1186,13208332681418425950255),(1187,4169446078257234681882),(1188,129207784136843),(1189,75264524655622965469823183),(1190,13208386729564038815782),(1191,13872496541113814548536),(1192,4464621031976144928815),(1193,13651108582383788974135),(1194,986406529451647123),(1195,270246217567641622),(1196,31133455732197912253710374),(1197,11585073225236054728730),(1198,3416427),(1200,3984978658963770269743),(1201,208915330392124),(1202,1058466323049865370),(1203,131953073455153),(1204,13872496536164938219545),(1205,131951059410991),(1206,208914793455676),(1207,118211393167510),(1208,1035946125621297352),(1209,118211393192086),(1210,1094495120404332698),(1211,1657386792460615728),(1212,3449191),(1213,176479200436284),(1214,968390482010407111),(1215,14698578120),(1216,113813010899103),(1217,118211393175753),(1218,1117025214578606280),(1219,131957167767754),(1220,16174129201),(1221,136905439903956),(1222,1794248),(1223,13893189791),(1224,31435871654542306642878486),(1225,136904701452405),(1227,12765628835850292420634),(1228,1121530463741853896),(1229,1117012568180719711),(1230,981897980679020598),(1231,119860592631832),(1232,119861130412127),(1233,963883579619401744),(1234,963883581632667694),(1235,1080981572138434655),(1236,136905372827879),(1237,113813010768017),(1238,8043744272225300602907),(1239,8080637721888000565275),(1240,9150666051479267508390),(1241,66528171491376),(1242,136905372541043),(1243,8707921672960638042284),(1244,133605361377430),(1245,13208413748962376736809),(1246,133605831172309),(1247,129207314800838),(1248,8966176086145690189971),(1249,120410617782426),(1250,1288077324264357913),(1251,66526762164272),(1252,544998783139381304),(1253,544999332492058649),(1254,129758144053347),(1255,1117010367546597430),(1256,1099011915513651410),(1257,1116992766971658265),(1258,21475295261),(1259,16175153384),(1260,34156102430733446284959804),(1261,1630365194696540234),(1262,136905372786864),(1263,2434149150677748454006948261855266),(1264,1094503917571096746),(1265,16174096433),(1266,13873392827809613414425),(1267,7637740263321761865758),(1268,2842718),(1269,10551960980964509982742),(1270,1040449725517127830),(1271,7637843854910693818512),(1272,113812742332561),(1273,1657391190910009385),(1274,1099011914909311159),(1275,133604756594739),(1276,1035946125889749192),(1277,113813010866315),(1278,522479686430556208),(1279,51679127093270),(1280,1085494518957400233),(1281,423388396711567382),(1282,3407966),(1283,28412671598735401207119889),(1284,7785513054),(1285,226507180834876),(1286,423370803921633306),(1287,1035945575932575944),(1288,1062978718568890507),(1289,53175488790292735857097501167413706792),(1290,1080993118353195178),(1291,486421749064728624),(1292,1666466566462398514),(1293,132506856521932),(1294,136904768413865),(1295,8634116677871190270156),(1296,1053962173465329862),(1297,1085497268139040913),(1298,29058596893),(1299,423369154989801494),(1300,747805852612901954708832616486),(1301,1121529914053157077),(1302,14430126215),(1304,15906537672),(1305,13893189767),(1306,208914457518109),(1307,1094505016009056456),(1308,1657386792259280913),(1309,13208413754460270772294),(1310,129207784259659),(1311,136904701657257),(1312,9150639029324163661929),(1313,1121529913046130869),(1314,25502253085),(1315,119861130453138),(1316,1116991675178483832),(1317,1089988765688963158),(1318,13355924648408021327914),(1319,1040455772629491847),(1320,136905574195431),(1321,508963937866457105),(1322,2089261520731074994070952180129809),(1324,8671005660219757420744),(1325,522467590057222173),(1326,1085497260689260600),(1327,118211392684167),(1328,13651113095330339184727),(1329,134156726722611),(1330,127006881423399),(1331,136905372811495),(1332,1040449725516931207),(1333,711635267551420446),(1334,124806650757288),(1335,123615100291544634567647238),(1336,6641602578041531351174),(1337,1116992770998689846),(1338,9187582063673077448904),(1339,579425459663930110101102878920),(1340,282280554205729115229634494482),(1341,19260735544),(1342,10551960978765486702617),(1343,7785021469),(1344,21475827765),(1345,2150183021712667094620374800023562),(1346,8966198612941531087050),(1347,1080993118353457354),(1348,9187568551774012473544),(1349,13872496542763753201720),(1350,2271899778577775247328590166507564),(1351,10551960991959626203153),(1352,2271889873848535090615370251567138),(1353,13892116495),(1354,13892698187),(1355,1099011914909573335),(1356,133605361377415),(1357,136905573720215),(1358,8855495625552529318092),(1359,14429085719),(1360,932356187030143111),(1361,208928686153787),(1362,810742502403670154),(1363,5829819707764255350814),(1364,1914087023150121030),(1365,14429085767),(1366,856755460423944311859510370378),(1367,1035946125621264467),(1368,208914994831467),(1369,1089990971021230278),(1370,1085494518957547718),(1371,16174129257),(1372,1089998118048161993),(1373,14430126239),(1374,9150679564477508780242),(1375,132506990485703),(1376,21476286520),(1377,1094504467595583690),(1378,122105972343534686665277474),(1379,66528171769916),(1380,1085496717980950733),(1381,14429634631),(1382,13318999609771288756258),(1383,127008023134409),(1384,1711434386572714091),(1385,127008761258150),(1386,8966180598543021719758),(1387,127008022642823),(1388,968390481809039495),(1389,27649310768),(1390,1441218408795824169),(1391,6308716592),(1392,11879039035),(1393,8965919312239667937306),(1394,132506721845357),(1395,14315123789751940145186),(1396,1612398074985767010),(1397,7708107967586952862378631407042594),(1398,122407096840658888262115334),(1399,132506856513737),(1400,1414224295265525810),(1401,118210990096519),(1402,8560329705972183711912),(1403,7600770183740147687454),(1404,13893189647),(1405,132506654941360),(1406,16712089832),(1407,136905439977703),(1408,136905439977673),(1409,132506923630797),(1410,1638557),(1411,21475319864),(1412,21475319856),(1413,505134246415729269340753707144),(1414,1612416766616059942),(1415,13208990287230585585702),(1416,1040418382992457758),(1417,797232803033186448),(1418,175925820301337),(1419,129206508961931),(1420,133605092679827),(1421,1121529913046376658),(1422,1121529913046393045),(1423,1094495119531794579),(1424,129206509478030),(1425,132506856521931),(1426,1121528814071546057),(1427,1121528814071611596),(1428,133605092409491),(1429,837771247731761303),(1430,10551947485560669921311),(1431,1053962174002225353),(1432,14757656497436332810258),(1433,134156727894067),(1434,132506856292457),(1435,4243021385370190667798),(1436,1040455772629557383),(1437,1044962121035997319),(1438,127008023109779),(1439,1044962120431968425),(1441,113812943519879),(1442,1094492920844198035),(1443,14905419600110645796898),(1444,819754099772031030),(1445,112712156160054),(1446,100067302621214),(1447,11437499272096421175318),(1448,208928686088252),(1449,601707171482019217629267410998),(1450,1121529913046163637),(1451,1288079523287638030),(1452,1040448076048335047),(1453,118211392708743),(1454,86871888076830),(1455,62128715694127),(1456,118210788909194),(1457,109411771653782901061181479),(1458,1052283189531956009201350492207),(1459,3800277003003874123790),(1460,98416425255046),(1461,8966135548799832473746),(1462,1094498968963571890),(1463,73450582456316567458594962),(1464,16616688737389691836617105506075492358),(1465,247724370334785558),(1466,8523413684433464967302),(1467,119852807692343),(1468,175925820260381),(1469,1630427866859126826),(1470,113812742193227),(1471,1040455773166624934),(1472,481917598875918350),(1473,117659958689849),(1474,1040449725651321031),(1475,69823804979453883109982342),(1476,1058470171944542378),(1477,13893157023),(1478,13651113095330943262802),(1479,11031603344631304355874),(1480,4169211884478937636886),(1481,423364756406353958),(1482,11437499272096421175334),(1483,127008023109774),(1484,1445681871819456550),(1485,127007486189727),(1486,837749804301860925),(1487,128107534688406),(1488,13651694059682874056786),(1489,94902890714777104454901799),(1490,1693419988063158328),(1491,175925820252177),(1492,118211392749710),(1493,8486430115490425069607),(1494,1121528813870399654),(1495,391843407372533785),(1496,981870484633411611),(1497,981851245260775511),(1498,86446239585475346231975950),(1499,75264524642109965081100456),(1500,117651435413527),(1501,711654509138894875),(1502,113260301639771),(1503,6862891406993494630427),(1504,963872585442344983),(1505,1035883993079472151),(1506,8485749997727039873047),(1507,1035926881885814886),(1508,9150620988537844391975),(1509,1094502817254269129),(1510,1094502817254269082),(1511,11437373169657520111647),(1512,3367548648892260790728930442054176270729756678),(1513,86441664356074460052430873),(1514,175929444237359),(1515,175925887426585),(1516,11437247068317056942099),(1517,9187311814154826997899),(1518,1292583126337576989),(1519,3468240113277132259345),(1520,13355951674954057474095),(1521,118211594313875),(1522,86441664500191848225300497),(1524,10847144907794660253719),(1525,963870386419318807),(1526,13893156879),(1527,127007485730951),(1528,1914089222441812010),(1529,129207314800775),(1530,1950089428668399654),(1531,120410415939723),(1532,120410415964299),(1533,940939005888312294517569314842),(1534,117660025798686),(1535,1085496716705767594),(1536,1067482318196007054),(1537,7895909072372517560347),(1538,9187442415792154263638),(1540,7785111608),(1541,616566985978863333128791556303),(1542,10884029392041627942946),(1543,1085496717511073962),(1544,1058463573800632415),(1545,224307486441571),(1546,136905372541104),(1547,1010267275345448851108805279782),(1548,1612416773058781222),(1549,891425031574052344718489354278),(1550,9187442375108478771247),(1551,487304290122605574901487157182466651111458),(1554,963857737203458095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80431889af0641 0x1bc42a085fc90f3 0x12fc1f484b11486 0x97c1338c051016) (w 0x26c43c863d1612 0x20240cb87d10666 0x14ac4b048798bea 0x202c6028559094e)) (q (w 0x226c584825f04ce 0x20240cb87d1101a 0x21e45fe49378bea 0x26c31a8935126e) (w 0x252c4b6880a8c6b 0x150243cc8090666 0x26b444649358912 0x24de44c8c2502fa))) (q (q (w 0x59425f8c1d10f5 0x18c4464832110f2 0xccc31e863f10aa 0x1d8c4048201126e) (w 0x1bbc2a141659166 0x30142ac8935097e 0x2c2412f82671016 0x80449b88b302ca)) (q (w 0x13c43d3834f1012 0x1f440cb85f50c6a 0xfc45a341658136 0x13c61518560832f) (w 0x21ea2a1c34f1165 0x1d422b0c2010c66 0xbdc39e45f58b06 0x18d635d82988c67)))) (q (q (q (w 0x4d235dc4f90ab5 0x117209ac5c30bca 0x18d22f2c36106ca 0xffa31ac189017e) (w 0x9bc1ae487986ea 0x1c4447426f85e6 0x24d62b885a8911f 0x251249bc3410e85)) (q (w 0xbbc2e2495f86f6 0x1e403f813492c3 0x15cc2ba811e932b 0x223e132888e8ae7) (w 0x182a4d6c0670d65 0x9fc2ad49af8832 0x149c3ad4a2f8a02 0x24e44e9871c8a4f))) (q (q (w 0x295e3c3813493a7 0xeae22581530755 0x2b02089c20f0225 0x20c0b54b4185da) (w 0x2a925fec0e517cf 0x182428f4aa5801e 0x23160da88c4980b 0x301e13280751261)) (q (w 0x205a60ec3410e9d 0x822610c74f0236 0x24342d64c238092 0x1f9405187ea984b) (w 0x185c2644c2786ca 0x210c4ea4617836a 0x30ae14286ea9853 0x30b63fa81250e85))))) (q (q (q (q (w 0x18142ea823d0cc5 0x4bc199887115be 0x30c618d8244985f 0x1dc43ad82f70c71) (w 0x200c07a87be9867 0x2d5e2ea8b56986b 0x178a1c0c39f0701 0xd043a9439f857e)) (q (w 0x30e609787b6986f 0xfc249ec93d1061 0x177c07c4c3b817e 0x177e13389c681f3) (w 0x1baa61ec27f0d75 0x105c23c4c3f851e 0x6d4267441788f6 0x133e1bd84ca88f3))) (q (q (w 0x1ff2620c0450b91 0x1d4a621c7fb0a5a 0xbdc40046338c66 0x19c1ff4c458f76) (w 0x7bc1178aa4988f 0x312e0da894c9893 0x2f963b08be50e05 0x20944168a8b1061)) (q (w 0x2a9e553876c9517 0x241a626c5e302c5 0x1f7c3a987710232 0x1f6c100882c989f) (w 0x1f3c041875c98a3 0x1bfc08c86f498a7 0x300e60187d098ab 0x31360088a6d1899)))) (q (q (q (w 0x44007800b0f11 0x315e08589fe8023 0x31664f082311585 0x316e391810b1389) (w 0x199262ecc430b6d 0x35c62b4c5f8792 0x221e224888698af 0x1bfa2cac4490b29)) (q (w 0x59c0388707025e 0x40c0c94c6182d6 0x313c4184c6381fa 0x31961c78464989f) (w 0x247455c8799114d 0x1e664d8838f10c2 0x2e007800b14e1 0x229c2ac83e51441))) (q (q (w 0x46c3e94861871e 0x1ae406a491d8e7e 0x21243a346b984d2 0x14b450449b193d6) (w 0x319e0c7852894e3 0x205a439c8730489 0x7d401f4c6992da 0x27604e89e6807f)) (q (w 0xeaa028c17900a1 0x12e44ef4179858e 0x8160c3820483eb 0x113a1d5c4bb1519) (w 0x12ec2fc444f8316 0x277e24f8bfc8bf3 0x139a4f3c7e514ad 0x62448f4195832a)))))) (q (q (q (q (q (w 0x35e25180d689cf 0x265a028c0c500a1 0x12f4227491f8936 0x265e1998a16889f) (w 0x105a2a0c27d0a81 0x8c455244178936 0x295e1ba83ae942f 0x1582546caf70ed1)) (q (w 0x21b257bc07104d2 0x17943f1486d8816 0x31ae092894697fb 0x1942598c0051661) (w 0x2fdc344440f881e 0x19a406a852d1886 0x103420740d589ba 0x14941278400881b))) (q (q (w 0xc7c53186da849f 0x172207c631113a 0x7ac3cc4a638762 0x105620a8b7f18ca) (w 0xc7a134c26910d9 0x1d923ccc3370232 0x1d743b5873518d6 0xdca632c76d10db)) (q (w 0x21f43b54acf959e 0x316e62d876090fb 0x1d92565cacb0989 0x2852635cbbb1762) (w 0x3f4300418f831e 0x31be133824298db 0x165417581a3039d 0x11242bd4595910e)))) (q (q (q (w 0x31c619987dc910f 0xd6a639c089162d 0x25942584b999732 0x31de182831098eb) (w 0x31060cc80191881 0x27ea44dc89b0621 0xc14393405b80b6 0x67c0c885da93f7)) (q (w 0xf944c24c798326 0x31ee51083fd06da 0x319a63ec21f1101 0x25c2004c678792) (w 0x3f44dc4c7f8796 0x23244448b649903 0x14b41ad863f0c86 0x23dc444c2670682))) (q (q (w 0x1da439a876b0eda 0x203425388889907 0x201c3a2880b1012 0x2022641cc830942) (w 0x1d12642c76b0942 0x300c3e8880b128e 0xf740ab4c038942 0x145414b83b90562)) (q (w 0x240c311865b115e 0x17242e185e90bae 0x47409086e30db2 0x251c100852d12da) (w 0x1cd43ae876d066e 0x1234601875f0eaa 0xfac23a80150abe 0x23dc5f041579166))))) (q (q (q (q (w 0x2c2431e890302ae 0x32143b4876d04ce 0x11b45198c110d5e 0xb1c37781650942) (w 0xd3c459834d11ae 0x2f8429686a882af 0x99c4df8c850563 0x1294250876d08da)) (q (w 0x13640b284db09ea 0x55c0e5839309ae 0xd3c459834d11ae 0xe2c4bf4157868e) (w 0x40c2318465084e 0x13f40abc1570717 0x1d9425187f48773 0x17a61a783dd977a))) (q (q (w 0xee408184650722 0xec391415782ae 0x12245a183728773 0x1aa645986ef0cb7) (w 0x135c25284db0561 0x1aa40e5839309b2 0x235c459876d04ce 0x594250846d069a)) (q (w 0x1b521c9c34f190a 0x28cc5a183bf120a 0xd3c0ab88b30726 0x2de4246873482af) (w 0x99443e88550c7a 0x55c033808b0dee 0xd3c1a688d71166 0x2fcc0b284a108da)))) (q (q (q (w 0x24420abc34f1166 0xd1c0ab439385da 0x1aa608187ac82af 0x28b4232842715b1) (w 0x1da425187f88d5f 0x55e1c5815690fb 0xe2e3b684a30ff9 0x251e38a84a30e45)) (q (w 0x1da24bfc15709f9 0xf72516c813093a 0x25fc08181570f5a 0x204c24d87f882af) (w 0x55e1a7815692ff 0x2b6640b849b0ff9 0x18925a1c49b0e0d 0x22c222cc4590936))) (q (q (w 0xccc45746258666 0x2ef6489873e9163 0xf2c20080670c49 0x11b43b6863b04ce) (w 0xd340b288d70942 0x13c40ab8c85068e 0x18962a1834f0962 0x12840c980511381)) (q (w 0xd1c1a6816518be 0x55c083405182ae 0x834028800d012a 0xccc1c940518c4a) (w 0x27c053866b0b5a 0x29642c08595137e 0x1224243857b069e 0x317c0c982a30872))))))) (q (q (q (q (q (q (w 0xf240ab820d068e 0xe4e0288625069a 0x1284176899708d9 0x73c0b2896b05d6) (w 0x15d429585450342 0x14c46b84870a4a 0x1641a388c318e6 0x1441c98097012a)) (q (w 0x55c10683c90dde 0x15fa028c5430c4a 0x118c219805385ca 0x128c3c040598866) (w 0x16b437241a18c76 0x73e2198bcd137a 0x1dca1c9cc091779 0xb84292857b08d2))) (q (q (w 0x15c244837305ca 0x2c642318193079e 0x10cc02c84b10916 0x1e22028c15700a2) (w 0x1db202cc63b093a 0x2bda2a2c817093a 0x1ea43e987071762 0x1d62312c49d102a)) (q (w 0x100a335c7a9093a 0x127438a475980aa 0x117c1fe47738e4e 0x1e2622f87590f03) (w 0x55c07e805907ba 0x14c02884fd0202 0x2706582818280a7 0x1e04230838318e6)))) (q (q (q (w 0xf7402984b1079a 0x4040ab80fd00b2 0x1582029c05109fa 0x1dac3ae8aa71776) (w 0x19ac2a286250eca 0x189624e87d28ac3 0x19ac2b0886d0666 0xd1c03380970112)) (q (w 0xdcc1e18b050802 0x151458c80590852 0x13f4029896f02ae 0x164461846300a2) (w 0x14427e80531632 0x28dc231456182ae 0x12c41e6805b0a4a 0x55c58c80590ac2))) (q (q (w 0x14427e805312de 0x14602885e9069e 0x14e44884a10c75 0x13f640384a10ed1) (w 0x1db22b0c52d12a1 0x15823c0c80b0942 0x1374158486d860a 0xac646b826711e2)) (q (w 0x23dc158848d1905 0x59446b84a108da 0x22640288347069a 0x1bec642878109fa) (w 0x22cc44c80510966 0x25bc21584628563 0x28ec5558b8c8857 0x129c36c869710ca))))) (q (q (q (q (w 0x16cc1a38b9c9123 0x197c29685831122 0xcf251bc1570d12 0x12040c183ff1112) (w 0x2a2433783a908c2 0x19cc244848d15fa 0x1a240d084a7146e 0x55c32e86570cbe)) (q (w 0xac463682b100a2 0x28b4436866a867b 0x205424e876a8cdf 0xd3433789328d13) (w 0x19be19e86890a8a 0xdc43378a8911d5 0x16407e896f0856 0x1440ab833d07ba))) (q (q (w 0x319c0d0433d8562 0x144259815718da 0x19920d0c33d0562 0x10ac1e08347069a) (w 0x6841ee805901fa 0x1442598157067a 0x260c1b941a18562 0x2244568433d8562)) (q (w 0x6841e5833c8857 0x1ffa19ec4890916 0x128c3fd46658946 0x19943b7466f8ed6) (w 0x10ae2c1842a8ccb 0xb843628ba10b51 0x129c1c588db16ca 0x21f433780510cca)))) (q (q (q (w 0x16c435f8b8c8d8b 0x18c105805c8d7f 0x60c5ed8087001e 0x1b1435f85810b52) (w 0x141420982c50902 0x2bf426d8345173e 0x122c1b9848d0a5a 0x10ac47784890342)) (q (w 0xe2c33780510cca 0x3e19e82b110fa 0x261a02ec3050725 0x144259800f079e) (w 0xc143b9400f8342 0x206424e876e80c7 0xac421588ea810f 0x1440438545145a))) (q (q (w 0x2662105c00f0d12 0x20ec10582c594ea 0x14400782b107ba 0x68400783dd1186) (w 0x1c8a007c0510966 0x127c4004051893e 0x2002105c80f0343 0xac624f87f90772)) (q (w 0x1cd2007c34f001d 0x594250846d09d6 0x1234295825f068e 0x283c0538abf0ab6) (w 0x55c02983cb07fa 0x31d2053c899001e 0x24ca19ec4f10872 0x1dbc492839380ba)))))) (q (q (q (q (q (w 0x3142ca43b9891a 0xa8c21c833d0af6 0x29c0ab88f10772 0x22641a381650942) (w 0x14fc3558c24814f 0x107c60a8b2709fe 0xdcc05380611602 0x128444c86ef0912)) (q (w 0xd34007834702ca 0x12243d88372814f 0x16219ec0a70916 0x11b21dcc4610f12) (w 0x1b52275c3470c4a 0x31ec1c1898507ce 0x112454d84628b2b 0x97c4984625888a))) (q (q (w 0xf9c200855900ce 0x16543128b2707c6 0xd3433586890402 0x29c19e84eb0666) (w 0xf3463c46c5801e 0x25bc4c1883b01fa 0x191c03183588ee7 0x261429585b70dc6)) (q (w 0x13ac19988eb0ee6 0x3c053833d02ae 0x60446c44eb8d8a 0x1e261c184ed0ee7) (w 0x1ec62ac80b11095 0xf8c1f38bff0802 0x18943c483731097 0xd3419e86c509d6)))) (q (q (q (w 0xd3c053800f02ae 0x1d0c2c189ca814f 0x127c3ff88010e46 0xcf6459817d02ca) (w 0xcf40b284710341 0x150a028c16500a2 0x17447741a1814e 0x251c2bd84690b02)) (q (w 0x10cc23182e505c2 0x29c1ee81a1068e 0x23bc2c183928343 0x3c0d086651602) (w 0x1234244848b06e6 0xd3c1a380a707ba 0x300c30a846c801f 0xd1c1a688d704ce))) (q (q (w 0x91a053c7810a5a 0x19c05341a184ce 0xff42018c850762 0x12341b98385137e) (w 0x22cc44c848b0912 0x30441fe40a7801e 0x12241b98aef070a 0x22cc44c80a70916)) (q (w 0x25458b40a7801e 0x18fc4648c5c85cb 0x268c182834110a2 0x5f40bf87230e86) (w 0x29a19ec49f134e 0x64c5bf40a7869e 0xe4e1c78b3d16c2 0xe3c02ac40300aa))))) (q (q (q (q (w 0x29c0078157114e 0x1f3c251875c82af 0x1722a1c33309d7 0x19944a38583068e) (w 0x12341b983891072 0x3c477848b0912 0x18561a78157014e 0xe2427d883915f9)) (q (w 0x1854245848906e6 0x1ea2007c0a7001e 0x1c0a053c7a50936 0x3c2f446159686) (w 0x126c3a3400f82ae 0x70c26b41578e86 0x12241b984f70712 0x12843ae45e98916))) (q (q (w 0x128c3dd46258fa2 0x1352251c00f0eb6 0x243c2d944d589b6 0x128c17d89468d8b) (w 0x1e9606c82d28f13 0x1f4617b81b51171 0x1ef2428c0c50a71 0x21b6007875b0942)) (q (w 0x292c2c184a10edd 0x1c1425086f69113 0xd2464188d69123 0xf9412985589173) (w 0x229c5bf8b97143e 0x1d6c24e87be84a7 0x18741c948c3801e 0x1d7246dc8a7079a)))) (q (q (q (w 0x41224ec7d3093a 0xd2424e490f8052 0x272e0da866b128f 0x94e25a82530829) (w 0xbec38a84a10e49 0x1e044a8872590da 0x224448488d692a3 0x29d60bc8bea946f)) (q (w 0x229c50f83c30725 0x14b435f887c8727 0xe2c209858109f6 0x2c0423485a90b5a) (w 0xbb4332878911de 0xb5426a859e9537 0x1b8c36f862f0d9e 0xe2c2328ad101b2))) (q (q (w 0x19bc2518aef0712 0xd1450d44d58b06 0x2cd42cf4aab8916 0x104c5c688650d96) (w 0x122c215838b1556 0x1354337887d0b06 0x1356245848906e6 0xa0c4cb834909d5)) (q (w 0x69403280b304be 0x122c0078183061a 0x4140038029091a 0x10d435f85810b52) (w 0x1414296887d0826 0x13ec1a28b9f075a 0x23bc580898b0716 0x12d4332800f09aa)))))))) (q (q (q (q (q (q (q (w 0x12241b9866f1536 0x12cc4c340658916 0x11a42d6848109f6 0xdcc3c488ef1602) (w 0xbb403284890916 0x94401281cc8507 0x156c26b83af11f6 0x29942cf402589ee)) (q (w 0x219431786cb05aa 0x261c25285690d8e 0x104c24080d9004a 0x3c1c4846108ca) (w 0x97c42685b0839b 0xd1455f855b0a56 0x2b042ad43ad88c2 0x191c367859f09b6))) (q (q (w 0x14ac2d886e30dbe 0x7341d684810a3e 0x122c24483730b06 0xd2405643ad8946) (w 0xdd45a7899109d6 0x1204231846101b2 0x1b4c31784a3130e 0xeb41c584dd0b3e)) (q (w 0x128c0e6887d0966 0x194244848b06e6 0x73633285830506 0xd142598481130d) (w 0x23bc580898b09f6 0x12242458373039a 0x243c1ff406580ca 0x25bc23084350902)))) (q (q (q (w 0x122c00783730706 0x14e2032c0650912 0x118c0078b6d018e 0x21444ba41cd8866) (w 0x118c0078abf0a32 0x20e41c481cd0962 0x10cc244848b06e6 0x27dc2cf428380ca)) (q (w 0x1a5c31786cb05a6 0x1e2426e8a3b0d3e 0x150c48843ad8946 0x18ac0da80ad0692) (w 0x11a42d282ed0b02 0xa0c1c583ad11de 0x118c06c81cd094a 0x21f41ba8bcb0946))) (q (q (w 0x122c1b988390712 0x73603284330912 0x1940e6840706e5 0x1cd2032c4890916) (w 0x19424687450942 0x7343928912839b 0x1c92141c0651112 0x128404d438b80ca)) (q (w 0xec44ed88b911ee 0x1414246800f0a0e 0x13ec27e8b010f02 0x262c1d489bf190a) (w 0x122c1b9828311e2 0xeb603288b30912 0x22e436c8a350c49 0x73424683ad1206))))) (q (q (q (q (w 0x26fc642852d09f6 0x1e04459898b0752 0xdcc14188f11602 0xa0e03284890916) (w 0xea4372848107f9 0x122c5778a1b0962 0x2c451b43ad8912 0x19c2ad84fd04aa)) (q (w 0x26fc10683850752 0xdcc459886d075a 0xe2c14184890916 0x24621ffc06511e2) (w 0x120437284a50682 0x22cc1c283fd0762 0x734244848b06e6 0xffc3c0852d0506))) (q (q (w 0x254446b44a180ca 0x22cc1c3805318fe 0x13f4244848b06e6 0x10e41fe838780ca) (w 0x128425886e50902 0x22cc2448c850a5a 0xffc3c088f10506 0x2c7c31244a180ca)) (q (w 0x7340328387146a 0x32c24343878506 0x149402d80530872 0x167c2c083870a56) (w 0x1a6434b88c90d96 0xdd427e8a3b09ba 0x26fc5198a85094a 0x1e0425083c9153a)))) (q (q (q (w 0xa0c459848b07fe 0x14e03288f10716 0x169416081f10619 0xe1427d83af0b5a) (w 0x289437140cb801e 0x169417685810b62 0x7c602981cd0b5a 0x9cc46b808d1121)) (q (w 0x15dc2c089fd04ce 0x12c41fe84030902 0xea426d82830196 0x2c9c3c0852d03e2) (w 0xdcc0298c851166 0x23603284890916 0x7c617685811225 0x26fc1d485ad0b4a))) (q (q (w 0xdcc0e68053011a 0x122c24480651166 0x229c1f18a1e80a7 0xf7444c80658b2a) (w 0x10ac516408d80a6 0x12d40468545082a 0xf7404388eb0d12 0x26120e6c0531132)) (q (w 0xa0e1f183e7114e 0x272a1c3c3490cd5 0x1b8c31782d5169e 0x261406c852b0b62) (w 0x236c2318063145a 0x22641418373088a 0xf7447585831186 0xf9c602438b80a6)))))) (q (q (q (q (q (w 0xffe02983dd06e2 0x19ac3178b4f128d 0x18c2cf89910da6 0x3641ba80531186) (w 0xdcc222846308c2 0x28b425984dd07fe 0x1514475858311b6 0xf7441d81cd0716)) (q (w 0x73602980871132 0x18c34485610cd5 0x644200809700a6 0x15dc2bc84370d92) (w 0x14b403186cd0b02 0x28b426e84b10d12 0xf740e6861d0726 0x23ac04685451132))) (q (q (w 0xf7444c8b2f00a6 0x6d4335408d80a6 0x2da42008959012e 0x129428c8375050a) (w 0x1bc423184610af6 0x26141b984290892 0x23ac03188c30506 0x23446d8a2d0c3a)) (q (w 0x14c44c83dd039a 0xe2e36489868323 0x21ba1ffc6f10dca 0x6d4263869f0c8e) (w 0x151426e80631186 0x19dc4a7442b80a6 0x20f451d89bb0b6e 0x1a5c46486cf107e)))) (q (q (q (w 0xd6431e863f0c82 0xd2424e83331222 0xffc252842b0cd6 0x28b40c8854509ba) (w 0x23ac461806311b6 0xf740468899039a 0x18741dc406380a6 0x18c1c18b4512de)) (q (w 0x14c1ee8899039a 0x1274123838680c7 0x1b0402f828f0592 0x1a64033825f0c36) (w 0x131420085590d3e 0xdcc1ba83e307ce 0x16a42c084491566 0x129c1ee88c305da))) (q (q (w 0x18c57e84db010e 0x91a02fc0531132 0xdcc03383e7124e 0x118c36484450802) (w 0x186c31782d501b2 0xf740da84c70d3e 0x23602988991186 0x18f406c86971595)) (q (w 0x12741998359166e 0x17c046866b0692 0x28b404384a71186 0xe4c57e84db0d12) (w 0x22641ee80630c3a 0x18741c982c500a6 0x14c44c83dd00c6 0x185c12a866a80bf))))) (q (q (q (q (w 0x15641ba806704be 0xf8c1f383fd0802 0x275c26d8a2d1186 0x22641ee861d0726) (w 0x6d40d0408780a6 0x23602985451186 0x10dc2318b690afd 0x234335809700b2)) (q (w 0x16042d886e30c36 0x15144cc80670a5a 0xdcc1f180870802 0x28b4258805f0de2) (w 0x18c1ee861d0726 0x16602986891132 0xdcc1f183e70a3d 0x1ec4291405f8892))) (q (q (w 0x21e1f183e70802 0x118406c83751321 0x21c1b9844508c6 0x19ac02f85a905da) (w 0x12cc516861d1186 0x136c1ee805911b6 0x14c44c806315fa 0xf9c127855880bf)) (q (w 0x9ec585408787c6 0x340c1830d0122 0x118c2d48105007e 0x21c1b984450892) (w 0x3c57e850100be 0xf7402c861d160a 0x17e029889900c6 0xdd4176828512b1)))) (q (q (q (w 0x11842d4857b094a 0xdcc21484490de2 0x230c33581b51096 0x18c46d8a2d0c3a) (w 0x17c029889907ba 0x2cac2bd408d80b2 0x10a422484630b52 0x234043834906e6)) (q (w 0x18c02c800f00be 0x17e029889907ba 0x6d449980d91721 0x9642b8866b08c6) (w 0xf9c20085250a3e 0x11241b98a8907c6 0x28b402f85451332 0x230c1ee805911b6))) (q (q (w 0x16603180531132 0x2d144b7861d0209 0xf7400780591076 0x1eda029c0531132) (w 0x1f1437e80599702 0x14c0bf800f0126 0x1643cf405f80ce 0x5fc00787c50dfa)) (q (w 0x1bf43cf807500a6 0x14c0bf800f0f76 0x20d403a826880b3 0x20c438887b50fbe) (w 0x126c40a40639002 0x2b64621852d010f 0x24e61387e0811b 0x274a043c0870ff5))))))) (q (q (q (q (q (q (w 0xa244414097801e 0x6862578b328323 0x26ec0d4844312fd 0xe4255850b03ca) (w 0x103437c869303a6 0x13a42d18a5308e6 0x267417b87e10efe 0x12ec3678273001e)) (q (w 0x157c0468ad90a5a 0x7364cd858b0b12 0x28e43f2878709d1 0x16242c581cd0936) (w 0x11f20e6cad91336 0x30b449d84230a1e 0x1fd43fd87cf0082 0x18f444e8911097a))) (q (q (w 0x18fc46485b70bce 0x1060ab834113aa 0x34408e81210b79 0x6bc19182770022) (w 0x66401c81e50356 0x1e1c40a87d30a66 0x1e1432880410936 0x1904049800f133a)) (q (w 0x16dc0468911097a 0xd044ea863f1192 0x13e415e825f02ae 0x155c4c285590696) (w 0x5fc30a830f0896 0x11642c585890b06 0x21c298808d0a56 0x275431f88c90b6e)))) (q (q (q (w 0x1664029893308e6 0x2c140ab83411222 0x266c007899d05ee 0x14ac0468a5d131a) (w 0x275431f88c90b6e 0xbdc58281570682 0x26344cd800f133a 0xe622c89108023)) (q (w 0x14ac56a89850399 0x1a5c46489010b6e 0x18f431f86410c86 0x275448889330c2a) (w 0x267417b805302fe 0x55c1a0899b001e 0xe4008898d160a 0xbdc58281570682))) (q (q (w 0x3c4c6899d1336 0xe6139803a8023 0x68201dc33d00a5 0x22d44ab82b10b02) (w 0xd04074847104e6 0x5fc3a187231346 0xbdc24f805302fa 0x444c689a08083)) (q (w 0x20941af87088023 0x220c0da88270e96 0x16c42968c1c8127 0x274c0be85b51516) (w 0x1f1a08ec00f00a6 0x1f1439e86fd06be 0x16042bc82850126 0x189c46486cf023a))))) (q (q (q (q (w 0xd7431e863f0c82 0x2604258832312ce 0x441f18065114e 0x14c4e9817f02fa) (w 0x12c43784093801e 0x5f40498a1f092e 0x2752049c01100a6 0x486007811d93a6)) (q (w 0x25b437186470239 0x2c1441a87530682 0x3c049883100ca 0xd4402940938022) (w 0x164c1af882e823b 0x6862fa858308de 0x1d2c29684dd0d99 0x24441a08c1d0e9a))) (q (q (w 0x12d403284150342 0x14c4e9817f02fa 0x1960498011001e 0x16dc29582531309) (w 0xd7c31f88351192 0x1c4449c83410242 0x14c0be817f0ea6 0x3c3e580930022)) (q (w 0x2ca2032c0651062 0x686029809381f6 0x44172861d18f2 0x2aec02941af80a6) (w 0x11bc48986f4839b 0xdcc22281cc83cb 0x732129c0110506 0x94c46d84b30716)))) (q (q (q (w 0x460088065035e 0x42032c19d031d 0xd2c04d4011931a 0x3c0088037031f) (w 0x1192008c98d00a6 0x676029838902ea 0x1f843bf8a550f9d 0x1194484837500ea)) (q (w 0xd2c1a88175014e 0x18544d0800f133a 0x2062053c05302fe 0x25fa0d7c7ff0936) (w 0x267c0ce8253814e 0x25e00889a1012e 0x14c04b83831715 0x14c007818f0022))) (q (q (w 0x9cc2df4097806e 0x2094471840b04ab 0x9663fc8709104e 0x35460e85930b69) (w 0x18fc32188c91202 0x5d45cf40d586ba 0x352141c05304d3 0x118c35781e5086a)) (q (w 0x9640318967039e 0xd440b8817502ee 0x5fc0be836d0696 0x12c4007805313a6) (w 0x3c187828313ae 0x18e0088097033a 0x1742db858311c9 0x176029893302fa)))))) (q (q (q (q (q (w 0x232402e89970fbd 0x156c12f835d0c7e 0x12cc28f89870a56 0x5d423189b90902) (w 0x14c4e982830696 0x18c008819d001e 0x64c032405d812e 0x1f4457787f880c7)) (q (w 0x127c01d80e904ca 0xd4404d8059134a 0x5fc4d1800f0696 0x174105801100a6) (w 0x14ac4cb403b9266 0x11c413287cf14ba 0xd4404d89a5093e 0x82c029800f0696))) (q (q (w 0x3c4e9817f1346 0x166029893300ba 0x26c24f80410f75 0x3c02c89a70696) (w 0xec02e80530416 0xec1a580508077 0x1d0a01dc05d00a6 0x1ffa020c745093e)) (q (w 0x14a028c80d093e 0x5cc4b740598696 0xec1c180530806 0xeb404b405d8022) (w 0x66a032c0110076 0x14fc24382810872 0xea455f855b02de 0x26fc10682e51302)))) (q (q (q (w 0x26404b817f0792 0x19400880530076 0x445cd805280cb 0x120420040998076) (w 0xdbc02986e502ee 0xec00880990962 0xe43a540d5812e 0x5f41a08c1d0e8a)) (q (w 0x5f41a086f500a6 0x64a01cc05302fe 0xb94519816f11ce 0x14c1e4820d153a) (w 0x25c01d801106da 0x25b2032c06501aa 0x5dc1eb40d58682 0x4601d801100a6))) (q (q (w 0x164c367882912d1 0x244432085831496 0x3c4e9803906b2 0x5be0bb820c8073) (w 0x20d41a0897b0241 0x4401c87531062 0x25c499809902de 0x14c0be805d0076)) (q (w 0x2b54046401180ca 0x16dc129852b14a2 0x16041ac863f1192 0x26744cf82f51222) (w 0x5f40ab8341001e 0x2eaa01cc01100a6 0xbd45d789111326 0xd0424f82650f76))))) (q (q (q (q (w 0x1044d1809b134a 0x122449983731372 0x5fc0be800f0916 0x14c0ba83510696) (w 0x20e201cc0390022 0x127c3dd403b970a 0x15f202ec00f0f7a 0x163421485a91116)) (q (w 0x4c5b3865680cb 0xc8c033809500be 0x125c1f189810802 0x13b40bf800f00ca) (w 0x684029893302fa 0xe430e83930962 0x24fc4b940138022 0xb94031819302ea))) (q (q (w 0x14c30e80590026 0x1d32009c1a10072 0xd0460e88c91562 0x5f41ae89110c7e) (w 0x4c0c7405980a6 0x4e01b8053001e 0x16b42c082ed00b1 0x12c424083a90aee)) (q (w 0x32c20089670806 0x5fc4c68b2702ee 0x1224245811d02de 0xe4009801100a6) (w 0x11141ba8ab28027 0x25fc4fc84a7098a 0x6bc043808d15fe 0xe64d08afd09b6)))) (q (q (q (w 0x25fc4db84cd08c9 0x29c1a5835102ea 0x3c4ce82f51342 0x69401c80531266) (w 0x7cc2db830d0a56 0x160434b88c90b52 0x2754488863d0c7e 0x55c2768afd0682)) (q (w 0x3c4ce82f502fa 0x263201cc0531266 0x14c01c8afd04d2 0x1be40d88bae80b3) (w 0x1f843bf87f90fe6 0x294c464840b0b6e 0x16142c3863f04e6 0x13ec4888359134e))) (q (q (w 0xd0417a839d1602 0x268c02e8051131a 0x2bf426d80590082 0x14c499817f02fa) (w 0xe600980110072 0x20ec0e686c9131d 0x63c00980530072 0x3e01b8053001e)) (q (w 0x2e2a01bc1b51731 0x4c57e898d0752 0x4401c800f00a6 0x1f6406a87da801f) (w 0x79c1f440118e7e 0x4e5db84f509a6 0xe6515842913f1 0x1060a081450cbd))))))))) (q (q (q (q (q (q (q (q (w 0x952028c333166d 0xd2c3ed40538682 0x176634881480b3 0x119202fc00f1865) (w 0x1fea016c02d0052 0x80442088150ba6 0x1961ad888d0c7a 0x17b4464833316a1)) (q (w 0x1c1a043c8410c7a 0x3c50188ff00e6 0x1d84051876a811b 0xbd450340978eca) (w 0x1c7c37f827301c6 0x25b204cc00f0302 0x20c46240a78666 0x3c3b587c5104a))) (q (q (w 0x476199805e8197 0x194c0a7827b0e0d 0x2ec4199808700ca 0x196007825f0eca) (w 0x3c09283370bb1 0x247c18d896c810f 0x1ab434286d90a2a 0x14b4325887110ae)) (q (w 0xccc02e4121801e 0x4445185f680bb 0x2b8a0a0c7d90e7e 0x125a0a2c00f1856) (w 0x2b5425783e70de2 0x30b419b814482af 0x5c63fa817d0e86 0x104c4ae8b7b16d5)))) (q (q (q (w 0xed410080a3140a 0x5120b9c00f062a 0x5cc3a68125824a 0x3c1a78351029e) (w 0x21c60386f482e7 0x21e19983b50402 0x28920b9c33302e5 0x63e3df85bb05ee)) (q (w 0x5cc3a3881b069e 0x19fc5d34173801e 0x21c3a6870b0db6 0xccc6034087801e) (w 0x21c40a87070402 0x299c0bf89f90826 0x53c0b8809302e6 0x5f400784ed06a2))) (q (q (w 0x15642808b12810f 0xf8c58189850a4a 0x111424b817f07ce 0xd44276815713f2) (w 0x21e043817d0127 0x244431e8581081d 0x5c60078337160e 0x5ce40083050e45)) (q (w 0x160427a8aaf14b5 0xbb40b985a90b5a 0x1d843a18c2d02e2 0x2eec0a241718fea) (w 0x2c1a0b9c0870666 0x1efc2dd82f70c8e 0x2ed20cec00f1036 0x2ec404189071142))))) (q (q (q (q (w 0x1943ca41a1801e 0xd340ce8039092e 0x20543a381a1029e 0x13b40b881730eca) (w 0xd4a01cc00f010e 0x9342d48a6d0612 0x15642808571045e 0x2c0c4c2851f0a4a)) (q (w 0x111424b83e707c6 0x13b401c815713f2 0x211201cc087062a 0x1960078bd701c6) (w 0x2b45f28843174d 0x1c0c03287bb069a 0x4bc19981810e46 0x5c600787f50ec2))) (q (q (w 0x4745828ae11829 0xccc0a24173801e 0xd340b9819d825e 0x1efc071808c82e7) (w 0xd340b987650e4e 0x99456f408d8302 0x137a0b9c00f0dee 0x174c2f6889f1176)) (q (w 0x3c1998173025e 0x23244a18abe82e7 0x2e9c06c863f08ca 0x1d943838333111e) (w 0x60404680ad02e6 0x21c0b8800f160a 0x3c56f40398072 0x2942046c25f010f)))) (q (q (q (w 0x186412440ad8b1e 0xdaa0b8c00f036a 0x156c2ac85010a7e 0x6861f3898482e7) (w 0x6be1f186130f29 0x31720e6c5011439 0xed409041cf8666 0x2c1c1a789d28243)) (q (w 0x79600785bb0c8e 0x7943b681210ed5 0xe450288c9039e 0x3c4ec4121801e) (w 0x4860ce8120839f 0x676582839d15d5 0xe409086e900b9 0xcdc092405d801e))) (q (q (w 0x23240ce87428243 0x16ec50281210c8e 0xccc3bf87e10fee 0x4963fe8801001e) (w 0xeac1ed83df1559 0x1f1c17b8885044e 0x4bc2c4876d069e 0x5142db85b5073a)) (q (w 0x1fb43a78333160a 0x48402e81250a1a 0x232446885bb0c8e 0xe44388667140a) (w 0x6e435e419d801e 0xd3c26284c90e7a 0x2eec29b858b06f2 0x2bac26e81330262)))))) (q (q (q (q (q (w 0x1d2c0a285b70b6a 0x1cdc3a0833315ba 0x17409281570e92 0x23242dd86470242) (w 0xe44548979140a 0x1be2098c00f033a 0x1fa43c58b05073a 0x1a542558a3a8267)) (q (w 0x20f457585cd06f2 0x2b7409984dd107e 0x162456a85370976 0x16dc2da852b0b16) (w 0x16ec323850d0abe 0x22a44bc8a051192 0x1740928333001e 0x496098819d0072))) (q (q (w 0x514097817d0ee1 0x48409287530666 0xbe40d882d4824b 0x19341bc83bc8263) (w 0x162c56a81991026 0xda4204852b0a6e 0x2b7457585b70b6a 0x21c432388c90cce)) (q (w 0x1f9428685bb140a 0xccc3fa87871022 0x17440d8817001e 0x169201cc1250072) (w 0x176249849505e2 0x16a4092c2ed160d 0x16ec32385b50b02 0xccc0078a051192)))) (q (q (q (w 0x134201cc0390267 0x2b3c27d83890ae2 0x17624a805d160a 0x15da0a2c0c705b9) (w 0x1db20cec5a5099a 0x67423041e58a5e 0x82e1da89da833b 0x9626b81c30049)) (q (w 0x2bea117c00f10ad 0x40c579425384f6 0x11940178b7484ab 0x12bc12cc38915a6) (w 0xa0e5dd831e84d3 0x237a158c9d306b9 0x17dc23642dd801e 0x271c31e87b7113a))) (q (q (w 0x3c3ca825f13aa 0x1cfc3ef871f060a 0xb72172c7cf0fb2 0x125c3ca82f184be) (w 0x20c42fb877085f3 0x271c44e88010ea6 0x274c1ae8b4b0c7a 0x1e5412f830f801e)) (q (w 0xb9417c834b068e 0x286a172c4970072 0x1bc423089f9099a 0x13b41728371088a) (w 0x1b94252820a85cb 0x73c36c84131206 0x1cfc3ed83410022 0x18e2008c7cf0fb2))))) (q (q (q (q (w 0x99c18742f9801e 0xd2c4e982f9183a 0x177c61b430f868e 0xc6e0078c1d1696) (w 0xd24191830f092d 0xb9427680390022 0x1d0c051874c8023 0x25742c0869c861f)) (q (w 0xed45028a710146 0x82c48b80d4867b 0x1f3c3ec873f0fb6 0xa841a5853886bf) (w 0x15ec25280c706be 0x111422486f108c6 0x4601c82e50022 0x1eda0d0c1a112e1))) (q (q (w 0xd441a7814f0bbe 0x182a172c00f0072 0x104c172875d13d2 0x1cfc0ab84ed13f2) (w 0x27e2172c00f0072 0xb943ed435f888a 0x55c0d080390fbe 0xac2172c4ed0022)) (q (w 0xd621b4c5bb0c8e 0x16ec323831b13a6 0xc8c0d08347001e 0xf9c1f182e51196) (w 0x440ab835f092e 0xd1c0c7401189da 0xe43e9800f1036 0xcf2008c0110e8e)))) (q (q (q (w 0x182c187418f801e 0x3c04b8a0511a2 0x16a417689d48343 0x191c36c85b50b02) (w 0xd0423b8687113a 0x1f3c3ec873f076a 0x682172c00f0fa6 0x6864fc84130696)) (q (w 0x215c31e8b7713a9 0x3c0d087470f7e 0x27e420982e5068e 0x13b4008803914ce) (w 0x1d0c30587608343 0x1d34305876a85cb 0x3c23b82e5076a 0x1f3c0a0875c85cb))) (q (q (w 0xc3e1a483510283 0x1f6c37f840b00a5 0xd2c3e787d90e7e 0x46c032405382fe) (w 0x1c8c3b087bb126e 0xbd43e3431b8e86 0xd045ea89d50e5e 0x104c2c0819c867b)) (q (w 0x227446482e50b6a 0xd0419e863d0c7e 0x38c17a80de833b 0x1cf43a787130106) (w 0xc6c007819d0e6a 0xc8c0298141068e 0x6842768039061e 0x18a45ea40df8022))))))) (q (q (q (q (q (q (w 0xd0406a83230283 0x1d1c40a88170692 0xe406f819d8fa6 0x281206fc1a109da) (w 0xcf6468830f801e 0x27e4209805305ca 0x13b401c80df033a 0xd0401b40538342)) (q (w 0x21ca01bc7690eb6 0x3c01b80830236 0x1d2c0418170806f 0xc6c01b87350e7a) (w 0x20c0da88ce806f 0x204c3b287bf0682 0xc2c01b87f50e8e 0x184c12685a90646))) (q (q (w 0x1e540fb857104be 0x1b2404985250a3e 0xd7c24b83e713f2 0x44276805302ae) (w 0x1c240da86fc806f 0xdc43589988127 0xd7c364849707ce 0x44029815713f2)) (q (w 0x2f8c29c401189da 0x14e1a487d2806f 0xdca06fc445110d 0x44249849515de) (w 0x9f413f833882af 0x11942098450833b 0x1f620d0c00f08c6 0xd24126c7cf0146)))) (q (q (q (w 0x1b94209803904ff 0xb960ab84b10de2 0x23fc06c8b9f1435 0x25c0c080a9001e) (w 0x12540a78b0502fa 0x1b9420982e50022 0x3c0ab84b10de2 0x12545928b0485cb)) (q (w 0xb9600882e50617 0xa6427282290879 0xaac2cf8a090b6a 0x2ec2bc85db0b02) (w 0x174444182d5050a 0xbdc0da88c90d96 0x1efc50288571152 0x206c1a487a9068e))) (q (q (w 0x1f4c3c388110abe 0xb94185800f1026 0x4401c81570962 0x1eec069872282af) (w 0x113a069c00f0ec2 0x1b6410585b113e6 0x1a0c44e89010d5a 0xed40e78477067e)) (q (w 0x2b3a0e7c00f0a5a 0x104c105c493092a 0x1f643ed87df039e 0x1eea0e7c4bf0f9e) (w 0x3c40087fd0bbe 0xcac0fb832885cb 0x5b41ab8245022a 0x99c31e88ad0baa))))) (q (q (q (q (w 0x192c438808305ee 0x1dac3e2882d10ae 0xd2c17280a31062 0x3c2ba8413029e) (w 0xe2423280d9068e 0x5b61a48b050416 0x5b41a482591609 0x440ab81cf068e)) (q (w 0x124c02e416d8072 0x5060a0896c80bb 0x1db439780e317cd 0x5b20e7c00f0f8e) (w 0x1efa0b6c01100ba 0x3c40d83470bbe 0x1f4c40b83490f52 0x4401c816d00ba))) (q (q (w 0x104c13f416d82ae 0x5b425886f10dca 0x1a8c3fc420b8072 0x9664008c430ffa) (w 0x32e06582671059 0x215c35a82590146 0xd2c1058347029e 0x1bc43728413049a)) (q (w 0xe40ab816d0962 0x23143df420b801e 0x1ea41a3808304ce 0x205c1a583490eca) (w 0x1fd43e9800f1026 0x5b40ab80390416 0x1f3c0c787d88417 0x1e945cf418f8fb6)))) (q (q (q (w 0x16a42d2828505da 0x22a42c085d10af2 0xd1c00787bb1412 0x2f9a126c4b11886) (w 0x1a1c0d0886701b2 0x3c04b84770106 0x104c01b857e812f 0xd2c06583b5012e)) (q (w 0x9342588349029e 0x82c01c818f160a 0x3c008815702da 0x55c01c818f068e) (w 0x14e01c8053012f 0xd2c46280830ec9 0x99c00783470f7e 0x204c01c87d30fea))) (q (q (w 0x25c40b80530f52 0x2a3a029c15702da 0x1c7c37f85d501c6 0x1d743db818110e2) (w 0x3c3e78351069a 0x31da04bc0390022 0x215c38f86ff0c7a 0x4400787df0302)) (q (w 0x3c04b8039029e 0xf9c1f188ca812f 0x55e1a480968197 0x104c2ba8a3d08ed) (w 0x5b60078329006e 0x1bdc37e8bc501ad 0x7dc12489d31136 0x34c46888ad02da)))))) (q (q (q (q (q (w 0x3c0548a050c96 0x7640a7815d0302 0xd1c582834b04d2 0x124c0ab809700a6) (w 0x25e0078011092a 0xda2069c0e30e5d 0x1da20abc00f04ce 0x289c16881b5178a)) (q (w 0x5b600788a90ba2 0x63e22284490541 0x13fc60a8b410b59 0x82c04c87da8417) (w 0x314a126c3510eba 0x1f6c13388c502fa 0x191c126814f0416 0x3c3db87cf0b76))) (q (q (w 0x2c1402e80390fae 0x14fc486420b8022 0x18460a85ad0302 0x24d4234424d89fe) (w 0x261c31e835d05da 0x85c12283d110aa 0xca44b580a903ee 0x12540ae81590302)) (q (w 0x2c14126834b029e 0x44029820b0692 0x15cc01b4159801e 0x25c105834b02b2) (w 0x5761a6824c82b3 0xce40d0821114c5 0x136c2d68a1d05c2 0x60437f80a10d72)))) (q (q (q (w 0x5743ed81d902b6 0x1f3c20f84950926 0x314c58282550efa 0xd3c029834d029e) (w 0x25c0ac8b190022 0x5641a3800f0072 0x209c0da87c6812f 0x1c1c0718bde8143)) (q (w 0x5f40c087650e4e 0x441a487a9001e 0x1efc17b80390fa6 0x56604b881b012e) (w 0x215431e86ed0e4d 0x1d941338083048e 0x9340da834b102e 0x2c141a488130f52))) (q (q (w 0x1fd4029801100ba 0x5643df80390fa6 0xe43e98347012e 0x22f45f34011812e) (w 0x3c4e34039801e 0x176007877480a7 0x444fc835f0731 0x56655c8b04812f)) (q (w 0x5aa0adc00f02cd 0x3c22a415d801e 0x5a6007816882cf 0x11da0b5c00f08f5) (w 0x3c22d41a1801e 0x82e007845c83b3 0x11fa108c00f08ad 0x3c1fb424d801e))))) (q (q (q (q (w 0x96600783f284ab 0x23fa134c00f07f1 0x3c322427f801e 0xb8600788e08543) (w 0x27aa185c00f1391 0x3c513431b801e 0xce600788588647 0x22a21afc00f0b75)) (q (w 0x3c4384369801e 0xde6007864a86e3 0x28320e2c00f0389 0x3c4ff4387801e) (w 0xdde00783768717 0xaea0a7c00f029d 0x3c36d42bb801e 0xba600782e88727))) (q (q (w 0x29f21ccc00f0a99 0x3c1fa43ab801e 0xee60078a08875b 0x2b1a1dec00f1769) (w 0x3c37543dd801e 0xfce0078bd287bf 0x8b21fac00f17f5 0x3c431422d801e)) (q (w 0xfe600784de87ef 0x2312204c00f1725 0x3c302440d801e 0x108e00785e4881f) (w 0x30ba215c00f17bd 0x3c2ef443d801e 0x115600785ce88a3 0x30fa22bc00f16bd)))) (q (q (q (w 0x3c4494459801e 0x117600789b088b7 0x315a237c00f18c1 0x3c5fe4477801e) (w 0x11f6007889a88f7 0x2f9a23fc00f1405 0x2d5c1b8400f801e 0x125619e85f68927)) (q (w 0x20c24dc34d029d 0x283c1f28a76893b 0x263404b43e58ab2 0x127e33d81d8812f) (w 0x12860a98a750eb5 0x128e29f86130ab1 0x82a268c351029d 0x18dc1c944d39182))) (q (q (w 0x56c4248bbe8727 0x137e1d881a089ab 0x572274c795092d 0x1c40ae44eb80e6) (w 0x141654f824c89fb 0xc320acc48d02b1 0x2f5424d42c18582 0x142e42181688a0f)) (q (w 0x23e2287c0890805 0xf2c32e451981fa 0x14be08c81688a47 0x150e003800d020d) (w 0x2dc22a2c1d70485 0x2e4024801f03ae 0x5740b48247048a 0x153615988670c36)))))))) (q (q (q (q (q (q (w 0x8ce4d4823313b9 0x6fa0fac1e103e9 0x15341ad41bf8a8a 0x56a2a2c64706ba) (w 0x2de06d810f016e 0x2baa2a6c86706bd 0xd7c11786470db2 0x232418745618666)) (q (w 0xe1e10083868ae3 0x1cc22b9c34117a9 0x106402e457d81c6 0x162620c824c8b0b) (w 0x9322c9c4a71061 0x26040c145958d02 0x7b60f685ac8b33 0x8a611482230641))) (q (q (w 0x198a2d1c34d0f8d 0x2b6a2cac12f0b2a 0x106410545b1845e 0x16fe117863c8b77) (w 0x117622e84d50fa5 0x8422e7c0e50e45 0x82a2ecc47101ca 0x15b418745df8cf6)) (q (w 0x28e20c80a28adb 0x53a2f2c11b0755 0x210c0ad45f58692 0x184e066819e8c0b) (w 0xb062d282c10b59 0x282a30ac6ad06f1 0x16c230bc52d045e 0x8fc16a4619925e)))) (q (q (q (w 0x18a630c87bc8c4b 0x16c2315c7a704ce 0xefc5ac463784ce 0x171a1dfc4010806) (w 0xb5415786398176 0x191c317835905a2 0x16c41af827104da 0x192e15785c68c8b)) (q (w 0x18ae04d83490c55 0x217a326c1df1521 0x19462cb88c7045e 0x26a32ec66706e1) (w 0xbdc17c46658692 0x19be26d86508cd7 0x156c33bc25f0c51 0x203c525866f0cff))) (q (q (w 0x156a337c62b1016 0x13d433f468184be 0x202c259866f8cde 0x292c32846838c56) (w 0xa4449782d08ca3 0x20413182610d7a 0xaac12184c700f6 0x23542fe81b502e2)) (q (w 0x136c328880f0a02 0x2034315880b0f7a 0x216c1af862f0c36 0x19943d387f306f2) (w 0x26c0fb820f0cfe 0xb42121c62b1016 0xee42db856306aa 0xd7c317822f0db2))))) (q (q (q (q (w 0x23540da84c70c52 0x1ef426d8651101e 0xde442d880d0c56 0x1862343c6650f4e) (w 0x1ef4343855b04be 0x1484295862b1016 0x203a121c6830486 0x136c3288c4b11aa)) (q (w 0x1e9c406862b0f7a 0x19fc332837910b6 0x18ac40582431012 0x18ac33f880a8487) (w 0xb541a584a08c33 0x18ac337880a8cff 0x1a0e4bc83688cdf 0x1a1e40688091896))) (q (q (w 0x1a260b88c2302d1 0xfc457680eb02b5 0x27c43b1868900fa 0xaac5a38ae70c06) (w 0x1564382853f0bfa 0x18a412f826504c2 0x2014328880f0a02 0x26c18a87e30f06)) (q (w 0x26fc40188670a1a 0xde442d84c906ea 0x136c343835f0486 0x201c3de81b50c32) (w 0x202c33287a70cde 0x184431042438c56 0x131c05d82990956 0x162c0da82d105aa)))) (q (q (q (w 0x1b3c2e889790b3e 0x9fc61d83228bfb 0x2a041588b470716 0x6c2c586348563) (w 0xb4c16a859f0086 0x189c367815b02ba 0xac431e86411082 0xd243b187a70942)) (q (w 0x1f8c3c188050696 0x90c2af83150f7a 0x231c40784db0136 0x18bc5c1867e8487) (w 0x26c3de81b506be 0x17d4315824311aa 0x2fd41af409b8136 0x18ac2ad880a8487))) (q (q (w 0x16da04dc6770136 0xf8c1fe42b18ae2 0x186645683788c23 0x11400c81fd1241) (w 0x17541c581690642 0x18a6187889f06e2 0x18ae31e86cb13c9 0x127e1bd849f06e1)) (q (w 0x5c11282b71241 0xd7405b810f03ba 0xac200bc15d0222 0x160c1dc40b78666) (w 0x4462538826821f 0x7a405780230079 0x16b41d784d70806 0xd62011c4fb070a)))))) (q (q (q (q (w 0x40c32f4017802e 0x185428b403d81fa 0x77617b87de815f 0x7a640b812f0fb5) (w 0x1792158c3330c2d 0x18b40ec42b797ba 0x1faa1d7c47101d2 0x135e1b183670a22)) (q (w 0x191c1ac8b0511c9 0x244201838306be 0xd343e482f70692 0x2445cb45e5906e) (w 0x212409785048c2b 0x834158882e8a0b 0x26642c085051032 0xe0c20083b10a8e))) (q (q (w 0xd7c46888670806 0x2442f28615061e 0xd443b783490fba 0x8c428d821a8563) (w 0x74402dc25d00b6 0x100c2ad8559071e 0x20cc13d8b5b0802 0x2441a683490562)) (q (w 0x834053882e83a3 0x1f243b78b2d1032 0x1cc2053c34d06a2 0x1cc210dc33317ae) (w 0x191c10d425d85ea 0xd3c158c7c906be 0xb72282c34b0fba 0x29c40645e598e2)))) (q (q (q (w 0xc8a053c1d10122 0xcb418c85c5066a 0x1fbc095825d06b2 0x14143b787971042) (w 0x6620e8c22f0c7a 0x139c2e4831f065a 0x5a407580f100f2 0xd7c2eb88670716)) (q (w 0x219c05387ff03a2 0x1fbc117835f0db2 0x14143b787971042 0x2062053c34d0f92) (w 0x14143b7812f041a 0x1ecc053870e83a3 0x9c4133827304da 0x16a053c7dd0bca))) (q (q (w 0x156420084030066 0xd3413d80910ab6 0xcc21e814e8067 0x1dbc3ee80a71066) (w 0x1534331405b8a0a 0xbb408c80d08bcb 0x265c3a882bd0c7e 0x97c29584911612)) (q (w 0x30f42ad8557060e 0x12cc1c284cd0946 0x1dbc62f89bf0792 0x2fe401987dd0a0a) (w 0x1a3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600871),(7,1288072927291629590),(8,133605294268622),(9,9187564043226314096814),(11,3568508561317665567577733999289327069268459530),(17,136904701501641),(18,8892375605649576894662),(19,1094501713648107550),(21,127008760782983),(22,14429577351),(24,963879732268687506),(25,1085481322133446801),(27,968389380820852894),(28,23878351220449002249248790),(29,8966158071747718054092),(30,8855405529915917942896),(31,15637487750),(32,8855279415932480438384),(39,8892398125847945208020),(40,517946396499173398),(41,8120623152),(42,8523364149786775699590),(43,1094495120404078731),(44,131952066560058),(45,8929156479062601777243),(46,6107578394),(47,1116992773749702686),(48,136905372827849),(49,1080993112984207494),(50,270246216292581401),(53,129207784546474),(66,1582191371073917348503010435743750),(67,483376),(70,1450043),(73,8486322008206566809616),(75,126458267287752),(76,56220843398669593917972511),(77,14362787926),(78,932341339932188702),(80,8855473083357954695207),(81,517972787127312463),(83,133053390143601),(84,927828394320977935),(86,1121529914053157045),(87,58830449360938),(91,884795),(101,129206375112879),(104,599235825465711951232772481138),(105,1080925486911315991),(106,208914793455645),(107,43433863667734),(111,16309199026),(115,12617969311018801094687),(124,118477903405421912725274630),(133,7600896314770914394139),(134,8855274911783164182555),(135,8121114732),(136,8855473046524315656291),(137,1085496717980688557),(142,1116992773749694494),(143,1121530463943147702),(144,133596770164765),(146,21476352059),(152,11437526317883373985814),(153,2039867),(154,1825580289944514897476308764278790),(158,8966104026352293486731),(160,62129588109359),(162,102266997989527),(164,986403780672577695),(167,1425454),(169,117659958239255),(171,136351656583215),(172,133056410869917),(173,157232243359766),(174,157232243326990),(177,8966135553199758000274),(178,14362820694),(179,1540279456911474758),(180,157232243359758),(181,190221619118106),(182,8486213873437535256623),(183,129207314800799),(184,463901001343385614),(185,75264524660099074420359198),(188,86867257516055),(198,91819019944070),(199,133604958494903),(200,11437526324480443850790),(201,124804368777350),(202,111234457600773039487164461),(203,2028404384168196360188290884845583),(204,14905419600110310195234),(205,92918531571846),(206,8892168412026620747834),(207,99515601338502),(208,190221619183690),(211,117570471193471488694116358),(215,132506923409581),(221,282282369181081190045405478946),(222,10847144907794660253702),(223,411078048925822023393198867443441444667426),(224,1121530463943147701),(225,118210789040295),(226,4464634531228745654297),(230,136905372393641),(231,86447051359343367693131823),(232,73148682988722904401141787),(236,1540279456911376406),(238,1116994966062047287),(241,1657386792527921199),(242,1080992564033462302),(244,8855419042361449373723),(246,136905372795049),(248,16443187229),(249,16712106153),(250,297137347494716231541116469282),(252,11142099159290017587238),(258,247605539200129040543652315146),(259,10994736874783114616842),(260,10994736881380184383498),(261,1540278906820018198),(262,129207314800782),(264,1540279456911474710),(265,1058470170803527855),(268,837765199746654346),(269,1441284929316413495),(276,1414190210337841178),(278,481918149437308975),(279,413),(281,136905372786861),(289,30790016974886),(294,1558295504352788506),(295,8707921662516351344815),(297,1085494517279613073),(298,1504246261309030414),(300,1504246261309063238),(302,133048557838391),(308,1504245711217672206),(311,175925551767569),(314,2271877479334687806636249575604240),(319,2080555022),(321,94906506713487256108621874),(323,16616688732437931716369072554770653190),(330,11289668611578937106450),(331,11289920813158069854226),(332,11289920815357093109778),(336,252227969492369422),(339,113813010899089),(340,1089971177462849682),(344,133053121708091),(346,25503989813),(347,3357676746823233151001),(349,3959832618),(352,136904768405672),(353,136355885252797),(354,1121529364230226120),(364,9187523510829667803318),(366,491568),(367,9187573055923731357870),(368,393245),(370,9150666037732418633775),(372,517972787932479526),(376,1450044),(380,491576),(389,66528171720760),(391,416),(392,175925618925585),(393,16644513965),(397,1288061931101593622),(401,30790016974870),(410,117570471175457090184601610),(412,66528238829624),(414,347),(417,1116994968142667834),(418,1049465171444646094),(431,432),(436,420),(437,810742502202261534),(440,428),(443,114860719424482289627127837),(444,424),(447,12027664488512367419398),(448,12027736552154121953286),(451,481917599077490714),(453,2080587798),(454,1058472916629209118),(457,1418683915904180253),(459,1396217599444312114),(460,63779392733266),(463,134702188298408),(467,10670751768),(469,1288059732078313497),(470,827014676003959742973000204302),(471,299616249334424700353090347033),(473,1558295503815794719),(475,1085497818096500936),(476,950380),(477,12175328513094859710474),(478,10552519480646496935950),(479,1040451924674601102),(489,8634062630277010899082),(490,1094503917571063974),(491,1085496166949920910),(494,8121114684),(495,32989308665882),(498,596757829582484924594896044208),(500,136905372336297),(504,122406174417886809864421391),(505,10551803352778528759833),(506,114860718492223970541395994),(507,7583785007),(508,15385679030045859348506),(511,9150679567226556399816),(514,968389382498762887),(515,1094495120404373705),(516,26391433527334),(518,463901001410535438),(519,32989308600346),(520,277328795044833386145847509058),(522,74962330121229603585056975),(523,7017998479299016757760075512365062),(525,16174678121),(527,136905506611381),(528,12470404365078758055954),(529,188022327369750),(530,12470512453668838203410),(533,252227419736555537),(542,50031738871839),(545,1094503917638443174),(547,134706416476340),(550,16443343048),(551,4464639043075850993704),(552,66528037232687),(554,2066283061724846432270),(555,7583793199),(556,517946946456313882),(557,544997684231733304),(558,10552519497145680912406),(564,1121514518809747640),(566,12281397278),(567,86446239720610822038478870),(571,62266542610603328636444694),(572,108202698242195238399959087),(573,188030850195478),(574,3758481425),(575,50031738740758),(577,8486321992267675230262),(584,14698479773),(585,50029859676174),(586,481935193209561117),(588,3357699279667662995478),(589,1499182),(590,100610615795727),(591,463919145969901590),(592,117659959279639),(593,132506923385005),(596,194620672491619),(597,194621209395299),(598,1288077325875011610),(600,15705358563),(601,16242229475),(602,16242262243),(615,13208332681419566997542),(616,1302574),(617,1292580927314640918),(618,10552375365460568563734),(619,199027308986435),(623,190229135450194),(625,2454431560583041301546289728946210),(627,2028404386284037923462673126735878),(628,1085487371192238236),(629,1288072926217814033),(630,14631379100),(631,13282160193960348811304),(632,1094498968963309715),(633,13282196226605859799080),(638,1288055334031769617),(641,1085494518957547689),(642,16241647730),(643,175934142292028),(644,9150670556728431042760),(645,176473696845838),(647,113812742217867),(652,118211795673235),(657,73148092692946082948235378),(659,7600878300365559554063),(663,1288061931101593614),(668,968389380820680850),(669,14905473674646081077292),(672,1121528812594897041),(673,117658348609675),(674,1072086299601816100144589037582),(678,287),(679,932325396946477086),(682,8670987648569691291822),(688,36574175457902740478844962),(694,63779392602162),(696,381),(697,175929444130845),(702,1089933785677684759),(706,63228026216474),(708,12765664862997775466522),(713,9150638968851158327395),(714,3357676757270472679438),(716,932356185285427344),(721,131953140301878),(723,1121530463808970936),(725,136904768422005),(728,458800),(733,12618090910408099020822),(734,14351864145614343323654),(735,321),(736,14499438098204019736582),(737,14647012050793696149510),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,14942159955973048975366),(741,15089733908562725388294),(742,15089887040847405711394),(743,927789357228875799),(744,3449143),(745,10551947481162623344671),(746,3514655),(747,3547451),(748,12618117929806504124441),(749,1117026313418735794),(750,3481873),(751,1932092074401251350),(753,98968060395688),(754,50031738740750),(755,3416349),(756,1085494518487900343),(757,3121439),(759,2547999),(760,2744607),(761,1085496717980590253),(762,1531950),(763,12765628834200219279389),(764,277331515939561726010775109666),(765,3187043),(766,69953077732025608992357304497590427695),(767,3186983),(768,120410952876179),(769,3186987),(770,176473696845846),(772,1058462474557808840),(773,1558295504352436253),(776,13893214406),(777,950359037580492934),(778,1040449725315539089),(780,303),(781,3547439),(782,14430101639),(783,3186995),(786,93693817303194937204064271),(787,3383607),(788,145657469730896578290034604044681771958290),(789,1855615545748684825),(791,3547447),(792,3383611),(793,1116992773615460380),(794,282270278373146871828672757766),(795,7583760431),(796,2312442300355490579888528234397719),(797,711649014735487006),(802,282284484801080870261500461090),(803,3547457),(804,3318087),(805,2312442301262406305528384630046738),(806,2271889873848535090615370587144226),(807,3318099),(809,1288072926217846801),(811,1035908187906162790),(813,986402131538985095),(814,335),(815,1080944184179867760),(817,1288079525166702606),(819,3514703),(820,13577348635934797389872),(821,8120664119),(822,12618090908207934595091),(824,12507189738243388162054),(825,1116972981198831736),(826,3383639),(828,25503375420),(829,3514711),(832,16175136817),(833,359),(834,3514715),(837,1058466323049701515),(838,1950089428668301334),(839,27985346620),(840,34759975017706601956188174),(845,16174678125),(849,13577348635934797389871),(852,118211393020039),(853,8892141388778314014750),(854,3481963),(856,1842027227269890082),(857,1288077325875011598),(859,113809588076679),(861,132506654736553),(862,29922832695026112912244742),(864,3416435),(865,3449203),(866,63778922659896),(868,14161633480),(871,3449209),(872,36574249204354882658869273),(874,9150670556728431050952),(875,1414180314733232157),(878,172627285393434),(880,97314900172829),(882,1117026313418997970),(883,7302553858654636807934968194465862),(886,1441214006856900633),(887,1035948325181448397),(888,16309305557),(893,1080993118353580239),(908,80273610948632),(924,2089335797133173826439968242941962),(925,74962367014719950362837190),(939,132506721837201),(940,113813078196363),(953,7637843854910089830534),(956,819735405792378934),(958,837749804301860922),(966,175925820325917),(968,9003105606939157643476),(970,16174915760),(972,1414162721943052317),(974,133605831123122),(976,837701420219359255),(981,1666395090622799925),(982,118211392749703),(983,2150183023526277184971203076702218),(1052,133605361377478),(1053,1089990971021189321),(1054,196819561537603),(1056,3383583),(1057,2629919),(1059,11437373169657520209951),(1060,1288079525166702614),(1063,3088705),(1065,1094503917638443206),(1069,3481959),(1070,837769590141607959),(1072,72846414748459278966317232),(1075,3547423),(1076,11142297321521979711530),(1079,175929444204591),(1082,1080949679992578107),(1083,13892698183),(1084,113813010628679),(1085,11142315338119512449038),(1087,1094477525801844870),(1088,282280554095039643588122443794),(1089,1396182408629731366),(1090,175925820325936),(1093,837771247731761298),(1098,3481935),(1099,1378133375638200343),(1102,3383643),(1103,3416379),(1104,2580767),(1106,1058466322848276625),(1107,127008023109834),(1109,86865244250142),(1110,3481903),(1111,11585037196439035723823),(1112,1414189110826254383),(1115,100066161795102),(1119,3449175),(1124,3416445),(1125,1062978718233223343),(1126,52174511276858908223245567086349860904),(1128,3416411),(1129,118211393167502),(1132,7637843854910089724038),(1133,129208120172751),(1134,8486484121853924925523),(1140,128653330300989),(1142,13208413754460270542886),(1145,127007486197961),(1146,8633787858466026315806),(1149,16174620839),(1150,8486340030308973068315),(1152,3481969),(1154,127007485706375),(1157,73450914556265487358607560),(1159,819742003734659215),(1160,7785119800),(1162,8486484158686758821927),(1165,14228742344),(1166,8043618171433854951451),(1167,1558304301049831450),(1169,2170465435547780508135207559380998),(1170,1116979576859156510),(1172,11142315338119445266446),(1173,1117021357562339383),(1174,21475229725),(1176,270242369075757070),(1179,113260167282749),(1180,16643465271),(1182,9150639005139001606187),(1183,1085496717980852429),(1184,711635265403674654),(1186,13208332681418425950255),(1188,129207784136843),(1189,75264524655622965469823183),(1190,13208386729564038815782),(1193,13651108582383788974135),(1194,986406529451647123),(1197,11585073225236054728730),(1198,3416427),(1199,108202661326189092844003375),(1200,117269494108169190139822114),(1201,208915330392124),(1202,1058466323049865370),(1203,131953073455153),(1205,131951059410991),(1206,208914793455676),(1207,118211393167510),(1209,118211393192086),(1210,1094495120404332698),(1211,1657386792460615728),(1212,3449191),(1214,968390482010407111),(1217,118211393175753),(1218,1117025214578606280),(1219,131957167767754),(1220,16174129201),(1222,1794248),(1226,14955417426364607916704153666395979791),(1228,1121530463741853896),(1237,113813010768017),(1238,1288108114348269599),(1239,12765664862997775114269),(1241,66528171491376),(1242,136905372541043),(1243,8707921672960638042284),(1244,133605361377430),(1245,13208413748962376736809),(1246,133605831172309),(1247,129207314800838),(1248,13423067280),(1249,120410617782426),(1250,1288077324264357913),(1254,129758144053347),(1255,1117010367546597430),(1256,1099011915513651410),(1257,16644489273),(1258,21475295261),(1259,16175153384),(1261,1630365194696540234),(1262,136905372786864),(1263,10551929466763308425241),(1264,1094503917571096746),(1265,16174096433),(1267,539769060099315557196938428422),(1270,1040449725517127830),(1271,7637843854910693818512),(1274,1099011914909311159),(1276,1035946125889749192),(1277,119854888337465),(1280,1085494518957400233),(1287,1035945575932575944),(1288,1062978718568890507),(1289,53175488790292735857097501167413706792),(1290,1080993118353195178),(1291,130304208887976),(1292,1666466566462398514),(1294,136904768413865),(1296,1053962173465329862),(1297,1085497268139040913),(1300,747805852612901954708832616486),(1303,136905372278929),(1304,15906537672),(1306,208914457518109),(1308,1657386792259280913),(1309,13208413754460270772294),(1311,136904701657257),(1312,9150639029324163661929),(1313,1121529913046130869),(1314,25502253085),(1315,119861130453138),(1316,1116991675178483832),(1318,13355924648408021327914),(1319,1040455772629491847),(1320,136905574195431),(1323,127556838817863),(1324,8671005660219757420744),(1327,118211392684167),(1328,13651113095330339184727),(1332,1040449725516931207),(1333,711635267551420446),(1334,124806650757288),(1335,123615100291544634567647238),(1337,1116992770998689846),(1340,282280554205729115229634494482),(1341,19260735544),(1343,7785021469),(1344,21475827765),(1345,2150183021712667094620374800023562),(1346,8966198612941531087050),(1347,1080993118353457354),(1350,8486430102296889712670),(1353,13892116495),(1354,13892698187),(1355,1099011914909573335),(1356,133605361377415),(1359,14429085719),(1360,932356187030143111),(1361,208928686153787),(1362,98967590625448),(1363,8855148803289835233310),(1364,1914087023150121030),(1369,1089990971021230278),(1370,1085494518957547718),(1371,16174129257),(1374,9150679564477508780242),(1375,132506990485703),(1377,1094504467595583690),(1378,122105972343534686665277474),(1380,1085496717980950733),(1382,13318999609771288756258),(1385,127008761258150),(1386,8966180598543021719758),(1387,127008022642823),(1394,132506721845357),(1395,14315123789751940145186),(1396,1612398074985767010),(1398,122407096840658888262115334),(1399,132506856513737),(1400,1414224295265525810),(1402,8560329705972183711912),(1404,13893189647),(1407,136905439977703),(1408,136905439977673),(1409,132506923630797),(1410,1638557),(1411,21475319864),(1412,21475319856),(1414,1612416766616059942),(1415,13208990287230585585702),(1416,1040418382992457758),(1418,175925820301337),(1420,133605092679827),(1421,1121529913046376658),(1422,1121529913046393045),(1423,1094495119531794579),(1424,129206509478030),(1425,132506856521931),(1427,1121528814071611596),(1430,10551947485560669921311),(1432,1338782651207984607975840436797446),(1436,1040455772629557383),(1437,1044962121035997319),(1439,1044962120431968425),(1442,1094492920844198035),(1443,14905419600110645796898),(1444,819754099772031030),(1446,100067302621214),(1447,11437499272096421175318),(1449,601707171482019217629267410998),(1450,1121529913046163637),(1453,118211392708743),(1454,86871888076830),(1456,118210788909194),(1457,109411771653782901061181479),(1460,98416425255046),(1461,8966135548799832473746),(1462,1094498968963571890),(1463,73450582456316567458594962),(1465,247724370334785558),(1466,8523413684433464967302),(1468,175925820260381),(1470,113812742193227),(1471,1040455773166624934),(1474,1040449725651321031),(1475,69823804979453883109982342),(1476,1058470171944542378),(1479,11031603344631304355874),(1482,11437499272096421175334),(1483,127008023109774),(1489,94902890714777104454901799),(1490,1693419988063158328),(1491,175925820252177),(1492,118211392749710),(1493,8486430115490425069607),(1494,1121528813870399654),(1496,981870484633411611),(1497,981851245260775511),(1500,117651435413527),(1501,711654509138894875),(1504,963872585442344983),(1505,1035883993079472151),(1506,8485749997727039873047),(1507,1035926881885814886),(1508,9150620988537844391975),(1509,1094502817254269129),(1510,1094502817254269082),(1511,11437373169657520111647),(1512,3367548648892260790728930442054176270729756678),(1514,175929444237359),(1515,175925887426585),(1516,11437247068317056942099),(1524,10847144907794660253719),(1526,13893156879),(1527,127007485730951),(1528,1914089222441812010),(1529,129207314800775),(1531,120410415939723),(1535,1085496716705767594),(1536,1067482318196007054),(1541,616566985978863333128791556303),(1542,10884029392041627942946),(1543,1085496717511073962),(1545,224307486441571),(1546,136905372541104),(1547,1010267275345448851108805279782),(1548,1612416773058781222),(1549,891425031574052344718489354278),(1550,131951865233469),(1551,487304290122605574901487157182466651111458),(1552,8855419025868774957083),(1554,9187523481139364069520),(1556,19260702749),(1560,91276150149420264703877134),(1562,8043744286519219970071),(1564,6863008500583537827867),(1568,16616688715104353277841031299877453839),(1569,1080992567254687822),(1570,1117005969499996217),(1571,113813011087375),(1572,128105185681579),(1573,108203104088588605979025455),(1574,8966099522201434030248),(1575,777501306705948902544131424303),(1576,8855491099955487432747),(1578,6862891436128740794384),(1580,1094503917571096749),(1581,86445796998760756905959502),(1583,71032730817082911062605962),(1585,1022435325195247754),(1586,594281949061048160298243317790),(1589,981871590654828571),(1591,1360149213027319846),(1593,129206508986507),(1596,1117026308049682566),(1598,2312442299146564760276648040136722),(1600,1094495120404177043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c573832d1425 0x5a41308263003e 0x80443d827f0492 0x219c30d822f0c7a) (w 0x156215ec35f0bae 0xec428a852b011a 0x257415e80670802 0x3444178201061e)) (q (w 0xd4c163805b1032 0x20843f78033029e 0x1f74282876f0f2e 0xaf202dc0a71066) (w 0x53c1a98071058e 0xcbc1438168811b 0x219c07882ef05e6 0xd7c13f85b105ba))) (q (q (w 0x100421a852281a3 0x203440c846314be 0x219c06c80f50cc6 0x14143b7835f04fe) (w 0xc7c19685c4857b 0x2582183c161066a 0xc1c1c58323034e 0xc1e1af85d709ce)) (q (w 0xc1c135832f05b9 0x1b4117863d04de 0x20843f782bd00d2 0xaf6282876f0f2e) (w 0x219c07881a702d1 0xcb42e2835f04fe 0x1fbc1ae835904d6 0x14143b787971042)))) (q (q (q (w 0xd343e4825d04de 0x1f2415e80670b7e 0x1fbc417808d069a 0x14143b787971042) (w 0x23602d870f0fba 0x2afc29583330b6d 0xf243a8849107fa 0x198c0b488190232)) (q (w 0x18f442085050ede 0x1f2212ec63f1192 0x1ecc0ad834d0afa 0x974033807103a2) (w 0x14143b7863d1082 0xf3410a852883a3 0x9762a68168842b 0xaf63ee8ba7029d))) (q (q (w 0xaf41a6821b0f91 0x16c387808d03a2 0x16e05388330fba 0x2da046c34d0561) (w 0x74612f85590a56 0x53c041835f0a8a 0x1e5c41087ef011a 0x1ffc41985050ede)) (q (w 0x1e403f8306811b 0xd74068832f05e6 0x346117863d06b6 0x1f74053805b0119) (w 0x236285835a80b7 0xa82053c0e308fd 0x115210dc2f501c6 0x20c13442a185ea))))) (q (q (q (q (w 0xaf617a82d48563 0x25da13bc2770bc5 0xdec2dd43fd84ce 0x133660e835a88ab) (w 0x1492282c2670ff9 0x17c415843c7878e 0x20c3b4450b801e 0x95620582548a47)) (q (w 0x169a0fac3a303e9 0x762184c3090b1e 0x3f423341d981d2 0x236207ec38f086e) (w 0x61c54143a38a1e 0x33e06784628a9b 0xeba2bec4b90c99 0x1c1d143af85f6))) (q (q (w 0x33e06380ce8747 0x23603882650119 0x16ee09a80430d65 0x16d22f8c9410eb5) (w 0x5142bd46178ae2 0x4042148462828b 0x156462485568c5b 0x1efa320c06b0a7a)) (q (w 0x1f7a326c72701c6 0xce2328c71f060a 0x4bc3e7433985f6 0x15fa331c7610fea) (w 0x5a2067c437019e 0x15fa1dec3bd123a 0x18d2332c437054a 0xb5c16a866f855a)))) (q (q (q (w 0x19fe2f887708cef 0x20d20eec1dd0f6d 0x103a343c7c705ee 0x6d412146899776) (w 0x2c1a121c72b0e3a 0x29c391469785ee 0x1d843fa87bb0f9e 0x1db404187fc814f)) (q (w 0xccc1a0873e8d33 0x9de13c82768d3b 0x1a7e1b489790995 0x147e28f8a170a51) (w 0x2c0c52880230899 0xf3c09e444d89ea 0x9e613c83e8827b 0x70628f858f0381))) (q (q (w 0x16dc15a82270b89 0x1abe1ad835903b6 0x12435cc21f0a99 0x1dc235fc31f063a) (w 0x1c52366c715060a 0x1d644c146d38202 0x12c42bf46db8706 0x10de151843701fa)) (q (w 0x1bdc10082651261 0x19c04e854f029e 0xe3c3ac88a68dd3 0x100c1f1897c8dd7) (w 0x153c55346f58802 0x151c632840d0cca 0x97c206454f80ce 0x19c2a7876d0ab2)))))) (q (q (q (q (q (w 0x2722a7c4b10ed2 0x12c42a7814f019e 0x53c0488182813b 0x1a7437440cf960a) (w 0x1dac1a384370eba 0x153e4ea8734886f 0x1db406ac57101a9 0xdaa374cb050e6a)) (q (w 0xc2427a8233143a 0x11b237cc0270dd2 0x18c444e88c906ee 0x1db4283863d0c7e) (w 0x1d9437c876f15fe 0x2c1439a8341131a 0x1c54182854e8c63 0xd044b186e30c8e))) (q (q (w 0x18c631886cc8df3 0x18f42db898906ad 0x1c16187822f1192 0x2c1431885bf0a9d) (w 0x16d42c085a68c63 0x1c1446482ed0cfe 0x1cd41a086e9061e 0x9e0138631160a)) (q (w 0x1a2436c88d107e9 0xfd65dd822f061e 0x1daa2d3c1210eb9 0x1db4582873501aa) (w 0x1dc41a083dc81ab 0x2c1439a80270ede 0x1c465828b5c8dd3 0x31bc13382c906ad)))) (q (q (q (w 0x12940a781f70ade 0xec44c388cb0a4a 0x186c31e875b0342 0x23441bb875d0d82) (w 0x175c4c68765061e 0x1dbc582873506be 0x1b6438885b70a56 0x18c401380d5045e)) (q (w 0xe5c23143578eda 0x10642b2809b0b52 0x16d42c083570826 0x1b6431786e90e22) (w 0x26343b2822f06be 0x18c4013876f0eb6 0x1dc41ee876e86af 0x9e1ab802715fe))) (q (q (w 0x9a0e2c4190389 0x9e58287350682 0x2c1439a86f90ee1 0x160430b43578ede) (w 0x2c1439a8341072f 0x16a417682f88c2f 0x1cd41a083570c2e 0xd043824357960a)) (q (w 0x18c6582873505da 0x14041b981af06d5 0x16a42d6858d0b1e 0x29fa0d7c3570c62) (w 0x16a42c0879504be 0x1bc41b98b050e6a 0x6bc1ab80270962 0x10dc04e875a8b1f))))) (q (q (q (q (w 0x7c43c880110dea 0x1bc41b983e70b1e 0x1cd44c681af0962 0x2761ab8027160a) (w 0x29120d7caa906f1 0x1b6439a89850a56 0x2c14013809d045e 0x6d40678402813b)) (q (w 0x1d6c51d84c706ea 0x1d741a384dd094a 0x2664090877107fe 0x1cd44c687650022) (w 0x216c0138769160a 0x185c04e876d06f2 0x17d43ae40cf86ae 0x1dc4252811e83e3))) (q (q (w 0x19da1ffc8ed0996 0x6d41ff837d08a6 0x1d740c7875b03e2 0x6840b58bbb0246) (w 0x1d7c52c8a0f0762 0x2c1439a898d0eca 0x1da41b886850abe 0x216c1af862f004e)) (q (w 0xd5c04e876d06f2 0x48e06787630c2e 0x68616381b507fd 0x1d6c2d3831508d9) (w 0x1cd44c687650342 0x216c0138769160a 0x185c04e876d06f2 0x63c1b941a186ae)))) (q (q (q (w 0x32e090875d0196 0x8a40b5804d09cd 0x2eec3448283146a 0x6e41a4875d066e) (w 0x32c3ad83ff0362 0x48c54681a1029e 0x1d9c3af80cf0ec6 0x2c1439a898d0eca)) (q (w 0x9c3b483710d0a 0xd7c2eb822f0db2 0x2743b6837910b6 0x27406a861706ae) (w 0x136c01a8a56804f 0x225451c80ab04aa 0x9cc20589010bba 0x46c5dd873e806b))) (q (q (w 0x1d0a026cbb10fa6 0x11c431540ab8662 0x33e100840e8197 0x151206acc390f7d) (w 0x1e4c40f87ed12d6 0x48e4ef872e8243 0x229a0c7ca6b0ee1 0x171202ac61d00aa)) (q (w 0xbbc1798ae703f2 0x7fc03d81708343 0x3be0778bd883e3 0x75e0f081d7098d) (w 0x2b4a0fccc1506e5 0x7fe257838916c2 0x8a63ec84a70fad 0x21a212ac4830f89))))))) (q (q (q (q (q (q (w 0x1a9c27943578402 0xffe333826886fb 0x1c22205c60f0411 0x20c03a876902fe) (w 0x1cac10d876880eb 0x1d401a870902fe 0x1acc3b4421b84ce 0x19c1c1816f0136)) (q (w 0x86c3fc820d137e 0xd1c47e421b8f86 0x210410d843782d2 0x50431e8643104a) (w 0x1da43a583410ae6 0x14fc0588c2488a7 0x13fc030820d0ab6 0x8e42298827164e))) (q (q (w 0xf5c0a0882688a7 0x114a236c20d104a 0x1224236806702ee 0x1d2c1a0848b131a) (w 0x10dc3b44453891a 0xd410d870902fe 0x18f432188251082 0x1d2c1a085730282)) (q (w 0x114c3fc848d00ea 0x14ac0304035931a 0xd6431f88c90b72 0x16b42d282ed0b02) (w 0xd0401a882709fe 0xd6246898d0e96 0x93203ac4db15d1 0x1c42a24141825e)))) (q (q (q (w 0xd043a5421b84ca 0x114e12f85b0886f 0x20444108a611009 0x1db2236c4bd096e) (w 0x16c2241c70d00e2 0x97c204448b92ce 0x86c1af44e783ee 0x2c5414389c48ae7)) (q (w 0x1e4c3b6826304c2 0xb7439787ed103e 0x163e1af864708ae 0x27022d3c67b0421) (w 0x2cec27d834f17de 0x2c1c42188488b73 0x1340c0846e8bbb 0x11be1b8838b0baa))) (q (q (w 0xccc58481d10b1d 0x191c1b885d5002a 0xd340a7816506be 0x2f04237875c802b) (w 0xd3c1a6814f002a 0x1a741ad40158d52 0x22c32d41d1891a 0x16fc0e8408b92ce)) (q (w 0xd342dc86ef0116 0x22e3548347002a 0x540458bf31295 0x562dc86a9068e) (w 0x204a014c0290d6d 0x2842045c769087a 0x1a7417c41d1879a 0x2c5368bac88df))))) (q (q (q (q (w 0x163e07187328017 0x4402ac38f00a9 0x118c0a285a88b73 0x5161b984290b1a) (w 0x128c2ac824f0431 0x93e5ff83c10a7a 0x58a0f6c50103d9 0x29343c7429b8536)) (q (w 0x2da280c1870316 0x1f7c41886178a5a 0x56c03681a68c57 0x2c54143463182ba) (w 0x190e1a4805a850f 0x16a32dc0e3001d 0x16c202dc7c9068e 0x1eca180c2630602))) (q (q (w 0x16a33bc70f08fa 0x1cc433b805b85ea 0x1d442df89d48cef 0x1cc402d86770302) (w 0xe2c05e824c80b7 0x9361b886850252 0x38c1c5831905a5 0x16a33bc35f0c5e)) (q (w 0x11c40ec405b8c86 0x7be0f78b3e83b3 0xe2c17c83190645 0x16ee2dd815a8c87) (w 0x1ade1a686a3029d 0xbe2374c1810de5 0x1bd61a686ef93a6 0xa1438d89d30485)))) (q (q (q (w 0x16c4fa85790692 0x12c439985810b06 0x5f42b987148487 0x1bcc39487210e2e) (w 0x16d41a087130302 0xd2438d822f0db2 0x99437442438486 0xd045e887130af3)) (q (w 0x2ec15780f109ca 0x220c16a859f0b6a 0x186c31786cb0db2 0x1c8438b835f045e) (w 0x274c38a81b50e52 0x1c6c1a3871d0696 0xb72374c7330692 0x171c13086f9867e))) (q (q (w 0x220c16a84e50176 0xd7c1b4862f0bfa 0x1ba42c1858b13a6 0x1c5c1a4871b036a) (w 0x143418a87330e52 0x1cac12183470e3a 0x13964e98b068487 0x1c7c2c5c35f0c8e)) (q (w 0x1b6c38c45c78486 0x31cc0c145fd968a 0xf9c24b86d50c5a 0x1b6c4c28b05131a) (w 0x171c3548b190e32 0x171c1ee805a8b8f 0x90c38f83330e66 0x97c5e5855c8b8f)))))) (q (q (q (q (q (w 0x14ac02d82dd0022 0x171c04b80b707ba 0x90c38f83330e66 0x15760ba87148487) (w 0x4424680a50305 0x30a400740a582be 0x29437987570e36 0x1c4c4dc80d90e46)) (q (w 0x26e42ae8011091a 0x2c042d6801105da 0x296121809709fe 0x60a2aec5fd1601) (w 0x46c30245c7812a 0x3640ba871513aa 0x112423185a905da 0x10341d345fd888a))) (q (q (w 0x171c2cc871b013e 0x97c20080670162 0x17f41b984e907c6 0x263458287270e26) (w 0x90c052861d0aba 0x20e42dc40a58e56 0x263427b80248487 0x118422282431566)) (q (w 0x1564295810e804b 0x16c57f87330dc2 0x2c144c687130b72 0x9605280250712) (w 0x1c7c01283f70e5d 0xd4438d834b014b 0x44244803a8487 0x9cc043403b8dd6)))) (q (q (q (w 0x1c7c19986f4874f 0x11161fb871e87c7 0x2a8c05283e3029d 0x8bc38f863d0db2) (w 0xf8e2a68320814b 0x1cbc1a484570e35 0x2a82274c0a5004a 0xdc4016868509be)) (q (w 0xd1c23081050826 0x441c18b4512de 0x90c2468b050e4e 0x142c2fa402d814a) (w 0xd04016871289bf 0x2bb420b402d89d2 0x91c0d681b70332 0xd2438d82670106))) (q (q (w 0xdc41af86850c36 0x56441d872b0e46 0x1c9c1ce802d00b6 0xcec389848d160a) (w 0x1c5c2748341067e 0x9439787290e42 0x9605282430e2a 0xdd4016c3d500b5)) (q (w 0xa3c5d18b94814b 0x90e14782ba835b 0x1eea1eacb6d00b5 0x1f1a20bc6fd00e6) (w 0x92274c72f01d2 0x1666250855d81c6 0x2df22dcc6a11835 0x15fc02d45c786ea))))) (q (q (q (q (w 0x104c25285670aff 0x445e5898c8acf 0x181656a805a8bfb 0xb7230ec55d1771) (w 0x2a316c7db10ea 0x972005c233015a 0x10f43e740ad8106 0x53a119c0ad0fea)) (q (w 0x2904416427984f2 0x1b7609786dc8dab 0x27421dcc5350771 0x1afa29acabd0b22) (w 0x16460ed828f05de 0x16a219c43300b5 0xa7c02d429d853a 0x15de2bb805a853f))) (q (q (w 0x16a2bdc57b00b5 0x21fc02d44af895e 0x12d62af84b48dc3 0xaa22bac57500b5) (w 0x10a402d42a98abe 0x10b6216805a8853 0x16a218c43100b5 0x163402d44398872)) (q (w 0xa96152805a8b1b 0x16a151c2a300b5 0x157c25946e992ea 0x1bae4de805a8967) (w 0x16a372c6e500b5 0x214c02d46f5957a 0x1bc6378805a8e0b 0x16a387c79d00b5)))) (q (q (q (w 0x157c57f4711963a 0xb7e16f805a8e33 0x16a38dcac300b5 0x1e4402d47259072) (w 0x1cde58c805a8e63 0x16a20fc41f00b5 0x1cec02d4743963e 0x101e203805a8e77)) (q (w 0x16a3a2c55f1075 0x47c02d474796de 0x1d26542805a823f 0x16a3a6cb5500b5) (w 0x176c02d475196a6 0x1d66485805a8bb7 0x16a3b7ca9900b5 0x2dac02d4775952e))) (q (q (w 0x15e02b805a8f03 0x16a3c1cbcd00b5 0x290c02d47859372 0x58e0b1805a8f13) (w 0x16a1fcc3f900b5 0x316402d478f93c2 0x10562af84148f23 0x16a278c4f100b5)) (q (w 0x320402d479598f2 0x46008805a8f2f 0x16a162c55f0589 0x157c223479d989a) (w 0x110e221805a888f 0x16a184c30900b5 0x2c6c02d40fd81fa 0x4f609e805a8f4b)))))))) (q (q (q (q (q (q (q (w 0x16a332c66500b5 0x7fc02d41c18382 0xa6e14d805a83ff 0x562236c55f08d9) (w 0x37c02d41598abe 0xee01d805a81bf 0x16a0a2c14500b5 0x2c02d455f8bfa)) (q (w 0x16e29a805a8017 0xbe229ac8750fb5 0xe4c36b45fd85ea 0x1b5e17a871e8727) (w 0x2fc23d3c9d30b61 0x1e223d4c379094e 0x15b2184c3090962 0x175c14588af0572))) (q (q (w 0x7d42a842b986be 0xbd402841f58aa6 0xe1a2a9c72f0f8e 0xd2c3db4387851e) (w 0x22fc1b44789866e 0x1284033827e8f63 0x1ed608a838a8f67 0x1edc3dec33305f1)) (q (w 0xd2423e879e8f93 0x6044e987c90dfa 0x1f4621585f48f93 0x1e7a3eec3490f6d) (w 0x45412e47ef969a 0xe9c3ee879e84bb 0x1f040c086fd0ae6 0x5f43ad87b90eee)))) (q (q (q (w 0x84c3db47f38f8e 0x1cc1d685e50427 0x1ecc20043ad87d6 0x1d6c1d687bb1306) (w 0x1f721d6c3710cce 0x1efc1d883b38766 0xdc434283b28f67 0x84c3e243b38f3e)) (q (w 0x1eec20b83b50bca 0x19c23586908427 0x260c20084110136 0xecc1ec821307d6) (w 0x1a143cf87b3075a 0x1ddc3e083710ae6 0x151c259875b0f72 0x1efc1ce871d0dfa))) (q (q (w 0x6040be8b05091a 0x56425042138fe6 0x1d6c0c086fd09d6 0xdc42ea87bb0426) (w 0x8c3e4415982fa 0x5660ac8213160a 0x1f1c0c083a70df9 0x123400842138f6e)) (q (w 0x7b427f82c0873b 0x1f241098b05075b 0xd242b9879e8427 0x84c3dc87770f82) (w 0x5f43ad81810dfa 0xece164856a8427 0x2ad21ecc4ff1445 0xcc417c4411957e))))) (q (q (q (q (w 0x11ae1318c1e882f 0x2b2348c2f50e55 0x2fa416847b38236 0x31c3c247c985a6) (w 0x2442063c74707aa 0x16b417685390f12 0x1bac109873d0dca 0x1dd42c084330f06)) (q (w 0xa9606383d5054a 0x31c0a6876f0ea1 0x101c4c6414d854a 0x17b44648a34854b) (w 0x1cf4292831b0a56 0x4f402b87b70eb6 0x3143bc868b028e 0x1e1406c876f090a))) (q (q (w 0x1a3c2f640578866 0xd243db831b066e 0x84c39e850b0f3e 0x3ec2bd875b0b02) (w 0xec41e7819316d2 0x53421980570dd2 0x36439283750ede 0x15e15287bb0f0a)) (q (w 0x53425883891319 0x54c02bc0570e4a 0x3ee3618368818b 0x15b209ec2f706b1) (w 0x15c44b641478832 0x121629687a8829b 0x126a2b8c2230411 0x540c7468b87ee)))) (q (q (q (w 0x1ec4108418f8c76 0x3642a1818f0d1f 0x63e3b180c90826 0x1d543af87670ac1) (w 0x116e3b6845b08e6 0x116a04ec6db0139 0x1d7409987710d9a 0x1543b486d3068e)) (q (w 0x324354863b013a 0x18dc3ed409d831e 0x3645f6827e831f 0xa4083409d813a) (w 0x177c1b840298192 0x27422f8030820f 0xd243e640318192 0x3244878402813b))) (q (q (w 0xa6014845f0062 0xc63b6867f0c6d 0x291a014c1750051 0x6d45b940c98902) (w 0x116e17a85b082eb 0x109222fc375020d 0x41c21f80c10ce2 0x10c03f837b093e)) (q (w 0x16c2212c27f0716 0xd1c3dc4543859a 0x177e32e82b08ac3 0x18ee3f180f508f5) (w 0xd8c0a78201015d 0x135a32ec7cd06ce 0x1434187895d0d36 0xdc403983fe89af)))))) (q (q (q (q (q (w 0xd8c1b083510ebe 0x135e26b827b0e02 0xac4338c34b0ebd 0xd841b8865d0cce) (w 0x1f8426b814f06c6 0x1d7c02a863a89af 0xd2c26b83710cf6 0x1a6e07487208c77)) (q (w 0x197223dc7e308f6 0x211a32ec63b06a2 0xbd45eb89c50632 0x191c433862f0e42) (w 0x108e07a84230cfa 0x18ec3e6865d0ebe 0x197602a87e28c77 0x1d7a26bc4d70c76))) (q (q (w 0x12343f2463b86a2 0x1cc1a487cd0b2a 0xd941b181810e02 0x9ac17783e28b2b) (w 0x2de4137878d0662 0x17b4420889f0c7a 0xd243e681190a5e 0x8e400187e700e6)) (q (w 0xadc4c687e48007 0xc38082530e42 0x135c1b285950e82 0x2c1c2c88b088007) (w 0xd9c4a942538666 0x108c3f1426b86ca 0x27400187e100aa 0xd941b181408007)))) (q (q (q (w 0x3ee07d826a813b 0x5061b183610bbd 0xd941b080f5020d 0x9ac46d87e284d7) (w 0x1f82135c4d70fd6 0xc3d1826b0282 0xdca135c6710007 0x26dc0d286410de2)) (q (w 0xd4413584af0822 0xc3af84d70fd6 0x13e447d844284d7 0x14fc25785db0bc6) (w 0x2bd4378804e856f 0x9ac16f82b70346 0xc3af82c706a2 0x3ec26b87eb095e))) (q (q (w 0x68c1a587cc8347 0x1242001c0030ebe 0x1c020d1c3c91306 0xd84083426b8eae) (w 0x1a6c3f182b786ca 0x1cc13542df8fc6 0x1d040d187e104d2 0x191c04e878d0fca)) (q (w 0x22541b8835f0d0a 0x1d7c1b1836106f2 0xb7c1a487cd06a2 0xd9c1b081af09b6) (w 0x18ea0d1c0030fd2 0x3ec3e641af813a 0x1e8c0da869e81f7 0x1fa41b383610346))))) (q (q (q (q (w 0xbd439041a38006 0x2adc28841a38346 0xde44bc86ad098a 0xd9c1b1836106d2) (w 0x68c3f580030fd2 0x1fb437687208007 0x1e8c117863d0006 0x9a611087ae8347)) (q (w 0x41a135c3eb0021 0xcf404e42df8d36 0x1f3415287e5013b 0xcf60d18349054b) (w 0x18ea1f1c3490345 0x1f8a19ec1a3067a 0xd941b0833d05be 0x3ee1f180fa85bf))) (q (q (w 0x152405b42df85be 0x25e444a84c504b2 0xd8c1b0836906f2 0x1fa416f87e106ce) (w 0xd243e680030fda 0x31c23d42598346 0x1a1433d81af0fca 0xd243e684af06e2)) (q (w 0xb1c0d1825901f6 0xde435689da81f7 0xd9c1b180fb0fd6 0x1ee2001c0030fda) (w 0x1f3207dc003069a 0xc2b041a3868e 0x9661a7875e835f 0xd8408380e50e41)))) (q (q (q (w 0x1ee41a7875f06ca 0x142c3f042df8006 0x1f8c3c282a501b2 0xd1c1a7875f05be) (w 0xc3dc836306c2 0x1e9207dc0fb0f46 0x107c53642a5885a 0x1d7a16fc4a3039a)) (q (w 0xc3dc834f013a 0x3ec3f281af0f9a 0xbe419881a2813b 0x96207dc0030f72) (w 0x50600187b90282 0x11f43a081810e01 0x42439040fb81f6 0xdc433d816701f6))) (q (q (w 0x19741b28361056e 0x3ee3d181410fc2 0x97c1a38b090f99 0x42600187b90ab6) (w 0x1fb451d85a50fe1 0x25e441e84db0212 0xd7c1b485810c8e 0xd941b383610732)) (q (w 0xd3407d87e9013a 0xf42001c0030f72 0xc9428f806b120a 0x15dc2bf8781057e) (w 0x24003870503d6 0xb40e584af0056 0x3ee25786f0813b 0x1ac02784e70ab1))))))) (q (q (q (q (q (q (w 0x10ec0ff83730e76 0x1c140d4809d01f6 0x53c0038009095e 0x246a003c02d0392) (w 0x47c27d81c10b1a 0x1c140f584af000e 0x42003c02d0396 0x2dd4016825b172e)) (q (w 0xf42027c007095e 0x3ec21d409d8806 0x1ac04e800d0f02 0xd2412b825b0f1e) (w 0x1c2578b75005a 0xb8c2bf404f809e 0x1c3a04ec02d095e 0x13c01684af05c6))) (q (q (w 0x4240e1843a8213 0x34027802d013a 0xa8c0d285da813b 0x12bc1a3818d0432) (w 0xb402781c7000e 0x1b242bf4109813a 0x12bc27d81c105c6 0x1c14016810903d6)) (q (w 0xa8c0c64109809e 0x1dcc24b411f8e1e 0x1e3c03583d1069e 0x71c04e811f0212) (w 0x12bc0168007009e 0xb6c2d686f4800f 0x12bc035837315a6 0x1e0416c86f4809f)))) (q (q (q (w 0x340b1843b009e 0xe141d4838907a2 0x12bc035878f06e6 0x13e25786f1000e) (w 0x1c30283850c11 0x27625786f10e36 0x862084c0fb1462 0x2bd40b18347001a)) (q (w 0x1cc40f3824b073e 0xea41c487490ab6 0x1c257836d15a6 0x13c04e82310a36) (w 0xb02003c10901f6 0x5a2027c37309f6 0x56a04ec079025a 0x9cc2d840fb94f6))) (q (q (w 0x196c4218bd68213 0x5062918baa823f 0xb5c5e780430cdd 0x219c31784ad0d66) (w 0x10cc00341638006 0x1f6a0b3c39508ce 0x6363e388350d2e 0xbe20d1c785000d)) (q (w 0x8bc31e8bd50d0e 0x150c3e08544835f 0x35c0418247030a 0xc1bc88ad06be) (w 0x20403d85bc8387 0x12419a41c78006 0x1db20e4c003015a 0x1f6c0e481cb8696))))) (q (q (q (q (w 0x2b9c0e38249062e 0xb4402980bb055e 0x28441a868705aa 0x55c40f87930f8e) (w 0x22b41b485d105ca 0x9fa0abc1af06f2 0x1712069c7c701a6 0xb541688335055e)) (q (w 0x98c069823f00ee 0x6bc02985d104c2 0x1f1c3c9881f06d2 0x34e0018687106a) (w 0x58a0e4cb970135 0xd7c2d8807d047e 0x1e2a0b1c0f504fe 0x79e0c2818b099e))) (q (q (w 0x7ae16985ef02b5 0xb208fc11f0e5d 0xbe0b3802f072a 0x16da0b3c0e30395) (w 0x1db460e81690bd6 0xad41f085f88397 0x30743c981cb02aa 0x76c2f688c90bce)) (q (w 0x18f4266874f13aa 0x89c3b681691082 0x210431e84cd0396 0x14ea0e5c76d02d2) (w 0xf6c023822b0b92 0x5542db80bd0032 0x23240ad860b02d6 0x18fc420889d0bce)))) (q (q (q (w 0xbe20aac0030c7a 0x14d403241ff8a6a 0x8f429742198eda 0xdc4316840f0baa) (w 0x14d43a787db0eda 0x50c0a58115044f 0x4e61a6814f0272 0x87c0ed8c410a5d)) (q (w 0x7fc31685d50516 0xdc41c583df081e 0x1f6c3b6881f0f26 0x52e00185350e9e) (w 0xdc42ea83ab0e5d 0x1f1c0a1876d022a 0xf423141398272 0xd640ed88cc807b))) (q (q (w 0x50e32385d706b6 0x16a40f9829f0619 0xcdc1cb41f38af6 0x10e4246874f03e6) (w 0x1a1c3de41f38fb6 0xe5a0ffc2c70fb6 0x10e4151857b0666 0x1f1c0f981fe8457)) (q (w 0x7cc11587da83e7 0xca4195811e83e7 0x14740a787fd0eda 0x1f1c1a489650696) (w 0x24370857f068e 0x4e421c848703e6 0x7dc057411f801a 0xb0a0ffc4a50652)))))) (q (q (q (q (q (w 0x11241b981ff0046 0x20b41e984b10af6 0x7cc370857f023e 0x244e184870762) (w 0x47e21c8139001a 0x118a0f9c6a709dd 0x38c3b641ff96d2 0x8c607a827e8457)) (q (w 0x92e3b689ad0805 0xe1412542578baa 0x202c3e385d5131a 0xe144df424b8696) (w 0xcdc2eb8af084b3 0x1d3c1f386c70a4a 0x129424883730ade 0x1f6c0068c5f04b2))) (q (q (w 0x12042178413023e 0x12c2d7851484b3 0x8940d581b30d7a 0x1b0443d89290ade) (w 0x15b415c88ad0d5a 0xe1c1168379061e 0x19c12c882d18a2 0x2d420984810802)) (q (w 0x53c08f87db051e 0x12d40048b74853f 0x121c1fd811f12ca 0xd1c3ed42b58272) (w 0xad426c81a91252 0x121c0a7806707f6 0xde445684b5105a 0xad608f813912ca)))) (q (q (q (w 0x1a7445885630b69 0x227c1df87db091e 0x8bc18780af0db2 0xec40a782b518a2) (w 0xd1c08f882d090e 0x52a15bc13912ca 0x314424d414b821a 0x20b441384a7015e)) (q (w 0xae608f813912ca 0xd1c15c834d056d 0xade09c84870762 0x100a15cc49110e9) (w 0x1f6c15a82b9070a 0xa3c416822d053e 0xa7e0a7811f0fb6 0x4e414f825912c9))) (q (q (w 0x96608f87db051e 0x41a14fc27f0ed9 0x202c20980f510ee 0x168c1a8876d086a) (w 0x1f1c07a829f00ce 0x202c1a8876d069a 0x2a4c083429f886a 0x1db420980f504fe)) (q (w 0x1f1c21a880b0696 0x314420442b5868e 0x96425980a118be 0x341a787c712d6) (w 0x47c15a829f029e 0xa7c0a784830573 0x20b430c887a857f 0xae404f42c3829e))))) (q (q (q (q (w 0x244b582c3041a 0x1f6c14f814f001a 0x102204fc2bf056a 0xde44568929032e) (w 0x12340a541978006 0x47c15a80b5069e 0x964088856e8297 0x1b040a587c7051e)) (q (w 0xa7c209882d061e 0x44608f82b50fb6 0xe14248810d0395 0x26fc033808f0966) (w 0x444286820d18be 0x3414f82b5013e 0x27e15b808f823e 0x314404f82430f8d))) (q (q (w 0x23c4b2811f029e 0xd4404fc7db0272 0xbd407180508223 0x1f6c08f872f0297) (w 0x862088c1110eda 0x4442d141cb821a 0x4461a4809f813e 0xba41ba834b04ad)) (q (w 0x202c12588270142 0x27c1a387c7105a 0x25940888371029e 0x86608f8139011e) (w 0x18f43e3832b17ad 0x27c1a3872f045e 0x90c0ff83288487 0x209c25380af03ee)))) (q (q (q (w 0xec40888219170e 0x12d404f8347090e 0x240478965105a 0x23e08f8139001a) (w 0x36423181231015 0xdc42ea876d01ae 0x17d41a5808f0ffa 0x53c091876c813f)) (q (w 0x27c21a880b0692 0x23c3fe83710baa 0x35c24d409f8696 0x48e39780e50223) (w 0x1ff209cc4a71059 0x1db4047880b0246 0x1c3403982a08247 0x1f1c14787fd0302))) (q (q (w 0x48c3e3872f0396 0x47c04f87db011e 0x3401e40738eda 0x124201ec073086a) (w 0xbb417d883508d2 0x38c1f983230e9e 0xdc42ea876d0e5e 0x1f6c01e87c7051e)) (q (w 0x1cc21a811f013e 0x1804405403d869e 0xf42a980d909d2 0xf608f809f0fb6) (w 0x1d3a039c2f50621 0x1cc3c6870d02f6 0x18f41a8814f05ea 0x1cbc1a787c7045e))))))))) (q (q (q (q (q (q (q (q (w 0x23424d405980b2 0x7a402c876d0666 0x1db401e83470fb6 0x1ce0c0870d00b2) (w 0x1c3439782f50fa1 0x1cc3e3861d0302 0x192046c0590eda 0x2343ed81e90cee)) (q (w 0x1cbc03987c705ea 0x1ce02c876d007a 0x1f6c046c43d0935 0xf402c876d102e) (w 0xa3c0f5408f868e 0xe2a04fc7db03d2 0x1643b680731842 0x1643b6861d007a))) (q (q (w 0x16404787c680b3 0x1ce001892280b3 0x12047c0030b85 0xc2e440058006) (w 0x48e00185ca823f 0x17020bdc0030b79 0xc57641cb8006 0x8660018a6e83ff)) (q (w 0x138a121c0030e71 0xc5e8424b8006 0x96600183f084af 0x69a14fc0030669) (w 0xc09a41a78006 0xa860018634826b 0x151215ac0031329 0xc31442b78006)))) (q (q (q (w 0xafe00183068573 0x34200bc003002d 0xc04240d18006 0xb0e0018572810b) (w 0xa1a10dc0030435 0xc59842878006 0xb6e001863085b3 0x1092171c0030b75)) (q (w 0x1a341af40038006 0xc1e3e3814f0142 0x16c4157822504e9 0xd443b684eb17ae) (w 0xb4c18381b50362 0x209c3c9881f05aa 0x18f41b885d50ffa 0xbd41af862f045e))) (q (q (w 0x59e3e381670f8e 0x137c3fe4225868e 0x2634230840706ea 0x1ed421984870762) (w 0xec0b3430d81b2 0x197c4e1872f0796 0x40407f80410292 0xf4219830d0eda)) (q (w 0xe440b3403b8f0a 0x26ac1154041868e 0xf0c17a848b060e 0xd1c1b987c70692) (w 0x10432f822512de 0x118c214846500b2 0x17541a581ce8083 0x1ff41a4814f06e2))))) (q (q (q (q (w 0x1cbc0208055068e 0xbd41a483068083 0x1f1c02080d90e5e 0x42020c055068e) (w 0xca01dc0410076 0x57c02640338692 0x1360af85988083 0xd6a02cc15f08ed)) (q (w 0x186c0b480ff9862 0xdc41af85d50c8e 0x52608c840e8203 0x59e07a84d30959) (w 0x1f143ec86971061 0x12340448182839f 0xb5a044cbf7012a 0x15d453440958522))) (q (q (w 0x1a0c4a642258962 0x14f40e8824e8457 0xdc42b285a683a3 0xbec07483390646) (w 0xbee10f8a78849f 0x277c38f430d83b6 0xcfc18185c48623 0x18f454082dd0b62)) (q (w 0xc443ae4317845e 0x43411343118f9e 0xc74024831e821b 0xf7c165838a844f) (w 0xbd4071809e863b 0xc96022854c813f 0x171204fc09f0e5d 0x29b428f433582f6)))) (q (q (q (w 0xdec1ff8370866f 0xcf6420815a8673 0x3e21a4c2af06b1 0x12bc57a40f98396) (w 0x72e0e5865486a3 0x11621b0c4b10dc9 0x16342bd436398d6 0x11821b3c42906cb)) (q (w 0xdb64b783830052 0xd7a154c2a90651 0x1721c3c267056e 0x86202ec38b153e) (w 0x4a41c5421980fe 0x6c00e82e88723 0x12402580ae872b 0xe7e19985fc872f))) (q (q (w 0x257c16b82850acd 0xcbc0df43a9836a 0x2960d480a4837f 0x181a0d4c39702d1) (w 0xd542c843ab823e 0xf0e01e865e877f 0x227c117863d04a5 0x28c3df4253861e)) (q (w 0x26bc39e40a38f8a 0x94a1e5c2130f7e 0x61412443d387ee 0x84c39e43db830e) (w 0x18f406c833c87c3 0xf8e08e875c867b 0x1edc3e286170f8d 0x31607a80c487cf)))))) (q (q (q (q (q (w 0x50a1f8cc0d0f91 0x8041af83f384c2 0xffe19983fb810e 0xc6615783190541) (w 0x101e25581230d29 0x1e32208c4ff1609 0x2b40a74423860a 0x11cc2be4425869a)) (q (w 0x16c4185859f067e 0x1dec38f865105f2 0x1f7c2c1822f0d96 0x1f7c1af86471502) (w 0x256a216c547097e 0x1ae2217c7cb0666 0xbe414581db0f82 0xa0c16e83630d12))) (q (q (w 0x10e6187889f0d3a 0x3e221dc61d0425 0xa4c28680a3060a 0x10e41b182f90312) (w 0x11fc21d869d0506 0x1fc03c812f015a 0x57c187889f0bca 0x227c0a7834d085e)) (q (w 0x10b4097830f015a 0xc8c03f82a08147 0x1edc30e827f0716 0x191c5408651069a) (w 0xdc42ea809d06be 0x60437f42838fbe 0x20c16183bd085b 0x17543ea8283029e)))) (q (q (q (w 0xc3c4ae850106e2 0x1e32051c0a3000e 0x84c141c73d13a6 0x53c1a6861d0873) (w 0x191c051847f0ba6 0x28e1b8835f0baa 0x1c1a21dc9fb160d 0x20c16183bd0302)) (q (w 0xdc42ea88110f0e 0xbdc32686428893 0x11240a7834d0f7e 0x28e05187d31036) (w 0x7aa0a5c14b0e65 0x19c5cb41eb8c3a 0x2e5c2c281648893 0x116609785e500ce))) (q (q (w 0xe3c43080b113dd 0x1622058cb9716fe 0x53a230c067152a 0x57c331834d0466) (w 0x176438f42338146 0x119e1b8867b0fbe 0x236c0b2841908b2 0x11842f244698466)) (q (w 0xc3c4688467025e 0xd3405881650832 0x57c1198469096a 0x200434b87ba8467) (w 0x77418544618f9e 0x11242f244678fbe 0x39c59683428893 0x1540b284190796))))) (q (q (q (q (w 0x175433d864708c2 0xc3c1b8835f11a2 0x188a119c0a30466 0x32c38f446984b2) (w 0xa8223bc22f08e7 0xc8c034806d055e 0x1b617c827f0716 0x1c8a23dc6111441)) (q (w 0xccc04687bb00ca 0x28c0af87cf0cc6 0xa6c3c8833680cb 0x36257800d079a) (w 0xdcc1c284f70e09 0x343ca82a30e1e 0x280459c893f00aa 0x143c3be400d895e))) (q (q (w 0xc4c140429b96b6 0x318c11282eb03de 0x21841d188d913de 0x3f41a6829b0162) (w 0x194006815f071e 0x11dc0b240b18466 0x2c604687df0162 0x3ea07ec05500c9)) (q (w 0x76207dc0410d3a 0xdd438f80cb0cea 0x1f7c3db800708f6 0x2c40b280650466) (w 0xb412d84028197 0x1e7413b86ba805b 0xdcc218870f00b6 0x24fc2f9802d070a)))) (q (q (q (w 0x12bc52782150f2a 0x1f1410983f4805b 0x274c2ee405b8666 0x5940af805b01ea) (w 0x3f401680cb0162 0x32a016c23300ca 0xb40a780fd087a 0x2c24427859c805b)) (q (w 0x15642ab825f09b6 0x278c2ce405b8b06 0x1b7c32386cf1612 0x16c29585b30dc6) (w 0x5945d985830666 0x16e3e9881b11b6 0x9640d3801f02b9 0x219c5a38ae7032e))) (q (q (w 0x21c06782930516 0x2054100822d06be 0x1e1c1a6814f00b6 0x7e3e983331022) (w 0x16e1af83f3010d 0x20541a683fb029d 0xb1c199801f001a 0x1f4c05187f51022)) (q (w 0xbdc3de400d805a 0x1f4c40d800d0f7e 0x4bc212400d805a 0xb61dd824c803f) (w 0x34032c09f0f8d 0x5841c3849a813f 0x1f3c3ed84250222 0x28e00687d50ef6))))))) (q (q (q (q (q (q (w 0x53c058c1810151 0x191c28380ab069a 0x1ff40af835f0bca 0x7e00680a3003e) (w 0x1bfc30e818109a9 0x1f6c1b881090baa 0xa0a051c7b703ba 0x11fc323861d02b2)) (q (w 0x3400f80a306be 0x1f4c19985068147 0x2ae1af8647102e 0x1efc17b864d169d) (w 0x206c1af862f0156 0x28e00680a30fa6 0xd340a786510c6d 0x234065c00d0fb6))) (q (q (w 0x2343458816811b 0x27c046c00d0196 0xa3c4e981ea813f 0x32e3ef87cb025e) (w 0x59420c80f50931 0x100c5cb83b106ea 0x42437f8091054e 0x1edc0ee8451029e)) (q (w 0x28c046809f0196 0x205a04fc0a308b2 0xebc39340cb8212 0x2e5c201816506ea) (w 0x53c06587070122 0x205c3df82f708a2 0x23404f87d31036 0x59204fc00d0146)))) (q (q (q (w 0x11fc03380f5172e 0x18743e340a38bca 0x7a440b842508fe 0x32e00687fd0fb6) (w 0x1efc17b87bd0fa5 0x7c05540fd9036 0x3c41d5401f801a 0x93432583230f92)) (q (w 0x11441da826d04e2 0x7743ec8053027a 0x191c3ea87df0f6e 0xd7c433809d0c5e) (w 0x276187895d0a02 0x11fc48f861d0f89 0xdc4342809d025e 0x2ae00f80fc813b))) (q (q (w 0x7c055809d014d 0x12fc0af80cb000e 0x12ec2a8401f813e 0x27c003409d8972) (w 0x5943258846814f 0x2441d88b97049a 0x9b413886ff054e 0xbe4084814f0c5e)) (q (w 0x1f6c228835f00a6 0x1dec3ef87b703ba 0x7c04f800d0faa 0x28c3e54091811a) (w 0xcc407682b8813f 0x84c3e2873d08fe 0xbfc18187c10eee 0x1cf2055c12f05ee))))) (q (q (q (q (w 0x2ac0518213082e 0x24404f844902ca 0x246046801f014e 0x53c61a86150e0d) (w 0xbdc22886430212 0x1f4c40d88170f7e 0x3400f808d0122 0x7e14f82da801b)) (q (w 0x81c046c11f0c1d 0x1f2c1e988348123 0x1fc15f409f9046 0x9fc136827100f2) (w 0x1f2c41a807981a2 0x2b9a051c8230f36 0xbe407981a705fe 0x20c06b80ad0202))) (q (q (w 0x2ae0418386814f 0x2da422189490f05 0x68c01783d505ce 0xcf428340cb895e) (w 0x1d4c34e84650232 0x344c6848d0712 0x342f488350fbe 0x123434e83dc81a3)) (q (w 0x34600680d101fb 0x13dc34e82f10ab5 0x35a088c98d091a 0x53c3e7815f1782) (w 0x320ecc0d1069a 0x99c39741118222 0x35c08080e503d7 0x59424e834d029e)))) (q (q (q (w 0x3460ec811101a2 0x764068868b0ff9 0x97c4d940d18222 0x123427b869d0ab6) (w 0x52c3e540e5931a 0x34400680e50fbe 0x27e04f87de81cb 0x39404f80fd0019)) (q (w 0xad204fc50d01a2 0xbdc32140d18522 0x261c06486f481cb 0x13c408884af0912) (w 0x27c257800d0196 0x2b4c128855a8193 0x1baa065c98d09ee 0x32c1a940fd895e))) (q (q (w 0x123434e40cb895e 0x7740ecc2f90297 0x4641c541ef801a 0x28c34e866b0e7a) (w 0x81c0728212840f 0x31406581ef0146 0x32425780c702ca 0x28e0af800d013e)) (q (w 0x19d45e780a50415 0x3114230863d0c4e 0x1bd420980a30f76 0x31c0b280c501fa) (w 0x3404f84af0192 0xf24479898c813f 0x27e006809f0147 0xd340a783dd189d)))))) (q (q (q (q (q (w 0x1a740af835f0bae 0x1f7c49e81be814b 0xacc0a788230f36 0xcc418e878c8193) (w 0x32e117863d0232 0x572053c0a70935 0x1e140b240e581e2 0x35c0b180d9037f)) (q (w 0x7be3e787b703ba 0x50e13082010285 0x81e0c28c6f0f25 0x85613f82190715) (w 0x3404f848d0149 0x5740588058814b 0x1661b885d502be 0x3fc1ed81a715cd))) (q (q (w 0x2bbc4c640ff82d2 0xf0c0a584568433 0x21c19983f28297 0xd7c3ed881f18a2) (w 0x3241828444844b 0x894283826710de 0xd3431e861b029e 0xb1c25f822f06be)) (q (w 0x29608880a5013e 0x1f3a064c69d0dde 0x9fc1c5877b01a2 0x18740a880510646) (w 0x11d4064815913a6 0x190a064c0a5001a 0x414c40d18c3a 0x17fc30f87c9037a)))) (q (q (q (w 0x2a0419f82710b8a 0x7bc029813d0c8a 0x1dec3ef87b703ba 0x32400684bf0faa) (w 0x18f40c683690ba2 0x60528111045e 0x1ddc15680bb0571 0x32c3cc831b0f82)) (q (w 0xb7431981db0232 0xdc42ea869d05f2 0x342064c35f0bae 0x324109862b05ee) (w 0x18f40c681cf0002 0x29404f8111045e 0x84c06487c48003 0x326052809f0f6e))) (q (q (w 0x10540b2834308cd 0x29408884b50002 0xbdc31540cb813e 0x32c32180d18d0e) (w 0x10540b280c901ea 0x405284b50222 0x2fc04240cb813e 0x1b4191801b0086)) (q (w 0x19140b1827f0716 0xfac3ea877b0fb6 0x3d4068864301ea 0x864064805502ca) (w 0x29404f800d0196 0xcc40a440018002 0x6e24d87ca801b 0x2960fe85330a25))))) (q (q (q (q (w 0x49c1458243032d 0x24f4067822d0256 0x20c43cd8823029e 0x171400f82748193) (w 0x1f2c21782ef0256 0x2940648239069a 0x17542eb895d03b6 0xd7c187808705f2)) (q (w 0x5a2052c371094e 0x36c143811f00d2 0x171413a82db01c2 0xf044b940c98332) (w 0x8ac11d87a88197 0x156c2ac84db0a56 0xc9429740cf84be 0x3461b885d5001a))) (q (q (w 0x11400c82930121 0x1e640c3823d043e 0x1754006831b0a5e 0x2461af85d706e2) (w 0x10f4190821f0191 0x175c1b885d5025e 0x21c0ed833306be 0x8bc31e8b15160e)) (q (w 0x324246881a8193 0x21c04887530e66 0x151c411879b0fbe 0x16c44f1859e8123) (w 0x8bc2c186cb0ca2 0xf72064c50d0122 0x24406481118666 0x14ac36240918a1a)))) (q (q (q (w 0x20c419980a48193 0x208c3cd882b0fbe 0x29604885470002 0x10fc1258531021d) (w 0xbe4185859f067e 0x18f43658a810ca2 0x1f64114822f0732 0x4442c1877b0fae)) (q (w 0x2460008091014a 0x208c28682530035 0x6e41a87df07ee 0xccc00d814d1061) (w 0x167a00dc7df106a 0x8bc26e86cb0ca2 0x4442c187d70fb6 0x6e00080910036))) (q (q (w 0x220a048c23d0935 0x58400140a58362 0x234c1b9410f8672 0x52600d826a8223) (w 0x5363e5831d05f1 0x227c36e828507f1 0x4bc19988490bda 0x2c2405d830c82a3)) (q (w 0x18f436e8321160e 0xccc2f68841113e 0x19c5d44159825e 0x54406c815902d2) (w 0x1f7c40d812f1046 0x6c0a48801058e 0xccc40d812f029a 0x3b417d41498fbe)))))))) (q (q (q (q (q (q (q (w 0x103c1ef82f903b6 0x5240b280870716 0xccc097814d058e 0x6c41187df1036) (w 0x5364fd82f88293 0x54602088d31609 0x57406c896f1609 0x546020815100ce)) (q (w 0x542065c0cb0801 0x9ac33183710baa 0x6c212815182be 0x5a403380ca82b3) (w 0xdc41c585d501b2 0x2202065c1510f9e 0x98405d82ad1022 0xf7c17c843d04c6))) (q (q (w 0xd340a780870716 0x32c1998151058e 0x3e2065c01b02b2 0xc143bb80bb008a) (w 0x2c1c34b83df081e 0x5a400c885d0666 0x18f42ea81510716 0x112c065822f06e2)) (q (w 0x2b12065c1490036 0xd340a7863704b2 0xc5a07cc77b0faa 0x7fc0bd819904e2) (w 0x59407c815d01e6 0x18f454083710baa 0x4b4117877b0faa 0x9b437c40f98252)))) (q (q (q (w 0x1f4c23981e901f2 0x10ea07cc22f02ca 0x18f40a480f9025e 0x2f0207cc0cb045e) (w 0x103a0acc38b02be 0x56419980870122 0xdc42ea80f902d2 0x6e415040f98196)) (q (w 0x12b45e78847025a 0x1f5c3e987b703ba 0x31f20acc01b0002 0xe2c1ef840f01da) (w 0x1a5c18180d50f82 0x5641998087160e 0x17542e88a8101f2 0x8bc1b883690c7a))) (q (q (w 0x6c0a480cb02ca 0xdc4342891e8197 0x3e6284840081ab 0x3e43ed852d0d6d) (w 0x19c06a87cf12de 0x5441c5816901b2 0x8bc1b886b50baa 0x1f7c3eb87d30fb2)) (q (w 0x35600d80cb0002 0xccc097814d1035 0x5a4234814e8293 0x62405d82ad052e) (w 0xe2c1ef85d5069a 0xccc0a4837105f2 0x35600d82c701aa 0xce40b08343093d))))) (q (q (q (q (w 0xec4153414d876a 0x9cc10286ff0a2a 0x19a40a7826d04e2 0x11cc0f4852d0d46) (w 0x57c096814d0cc6 0x2a043e987d50d6a 0x536117863d0fbe 0x3e20a8c9c50e3d)) (q (w 0x5340a840f987ae 0x17540b287d70fb2 0x2440b4414d86e2 0xccc0438149081e) (w 0xc3c2ea895d029a 0x32c00080d506e2 0x4c432582d28123 0xa8405285c48197))) (q (q (w 0x4a406580f1053e 0x1e841c540a5825a 0x2a0409e833f014a 0x1f5c3e987b703ba) (w 0x17443ea877b0fbe 0x4117863d06d2 0x18f4272801b0122 0x762048c091045e)) (q (w 0xd0435740a58ca2 0x2e4079817b026a 0x11d408780030096 0xe11786d90c7a) (w 0xc5a052c0a50121 0x1dc12c817b168e 0x32e117863d1502 0xd8206acb4706b5)))) (q (q (q (w 0x1d4c339848f079e 0x9418282f8821f 0x1e143748103021e 0x40e08a84330f2e) (w 0x43e08c848d0ea5 0x16ca07fc0ff0935 0x29a094c4bd0976 0x4a41b4897903ce)) (q (w 0x29e199822f0db2 0x104c108859b0b69 0x83425886eb0dca 0xdc433d827f00ce) (w 0x3fa098c22f0db2 0x1c8c098816101e6 0xbfc1828129014e 0x1b642ea861b021e))) (q (q (w 0xdc41af82f90c7a 0x4640818165045e 0xccc048801b0002 0x19e42bd4001814a) (w 0x227c464831f050a 0x3643c240a78866 0xccc05385ed02b6 0x87c0948880814f)) (q (w 0x76c36c80ed055a 0xbe41c583df081e 0x29c0b28087045e 0xb1c05283330002) (w 0x292000c0910036 0x832000c0010b16 0x4bc393401b80ce 0xce019814e8123)))))) (q (q (q (q (q (w 0x2a052c0870e3d 0xf6c15b400b83da 0x9c41ae40a78c36 0x1fc07240ed85e6) (w 0x14f427f814480ff 0x39613d85590ab6 0x27e2079c25f13b9 0x173c13f40ff884e)) (q (w 0x43e10082ba8207 0x207c05081a11729 0x70c0568267034e 0xd7c30d83690ba2) (w 0x4c61b885d500fe 0x2e1209ac39f0e5d 0x5262318465084e 0x53627b850306a1))) (q (q (w 0xa60148b690afd 0x205c3a784190725 0x536257814c82a3 0x15bc2b584410841) (w 0x35c5d582d682b3 0x65e0c58406831b 0xdfa0d8c4ff076d 0x3d407880eb0396)) (q (w 0xa441448072837b 0x174413f82d700fa 0xab415041cb86d2 0x6d403e82d705aa) (w 0x47c20540438086 0x5c42068049043e 0x73e07580f102c2 0x18bc0ad804302b9)))) (q (q (q (w 0x3140df404390ce 0x11543e740c581b2 0x31520aec7d70fa6 0x57c1c5810b09d6) (w 0x41a085c3710baa 0x3bc0cb80f70752 0x6d41bd895f03e2 0x25e41af862f0a1a)) (q (w 0xddc393410786d2 0x11c4127415f8e26 0x1c7c074815c837f 0x263427f89d682bb) (w 0x79e11c835283b3 0x2dd20f4c23911b1 0x8e45c341ed8472 0x7c6452814e83df))) (q (q (w 0x4a0fec2390aa9 0x8e418340138472 0x53611c814c840b 0x1c52072c0e5029d) (w 0x41f1414f838a 0x5f434e41c5858e 0x71417b821185f2 0x1f7c163858a838b)) (q (w 0x28641a241c5838a 0x9a210cc5ad0b52 0x1f5c2068869008a 0x12dc2b542258ef6) (w 0x3dc0bd4233897a 0x13443ae423981de 0x3b417782248497 0x1f6c0c7826708ae))))) (q (q (q (q (w 0x186c117863d0faa 0x136c2d5418f86be 0xdd420984c90ada 0xb5c06c846508c6) (w 0xda44bc835f0c5e 0x93e1198252844b 0x1434128c3690d86 0x1943b64253851e)) (q (w 0xb1c0fe806587ee 0x96e286818f0966 0x4d2134c3f70ed9 0x9ae0c7813587ee) (w 0x422136c7450589 0x9ce37f871f05ea 0x3d426a82778302 0x1bec3e9826d0136))) (q (q (w 0xdc42ea84b3058e 0x1c7a136c1c50fb6 0xa0634e827b8bfa 0xa0e3e780998132) (w 0x9b63ed875d04da 0x9b2128c28f04a1 0x17f4012425384a6 0x94a136c17d0d3a)) (q (w 0x4c43fe425389a2 0x96c1fb87930eda 0x1434129818f058e 0x3dc113817a8263) (w 0x2c1c0d082d701de 0x1e4c050809b0666 0x18f416383f704da 0x175c317861b045e)))) (q (q (q (w 0x63c147823306be 0x143409883690d86 0x6c13f40ef84a6 0x1fe400e84c88037) (w 0x2dc03c80850a96 0x21c1b48979074e 0x4ac13f86d90252 0x8bc31e8b07063a)) (q (w 0x65c60b40798666 0x209c3fe807f042a 0x219c18e812b00f2 0xb240c4836912f2) (w 0xbbc35f828d0596 0x21c0ed835f0bae 0x1b64094863d160e 0x205a03cc333045e))) (q (q (w 0x9ca042c3f7087a 0x1f6c14187db03e2 0x187413b845c816f 0x2dc3ed835f10ce) (w 0xb2c35f40b78eba 0x4a40ed82ef0036 0x14341998087160e 0x175c11786d90c7a)) (q (w 0x143403c80b706be 0x2dc07781c50b2e 0x1e61cf87148037 0xc7200dc0b70036) (w 0xccc1cf8b070122 0x6c05b822f0c7a 0xb1c0f380b700f2 0x6c13584d08037))))))) (q (w 0x41c395401b8a1a 0xeb40a240918e46 0x2cb445086dc816f 0x104416040ef8e4e) (w 0x9e426880330306 0x3de00d81c5058e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,36389928834352762759538035704551694363),(2,1805962143481282566),(3,129208120197234),(5,136905372786802),(6,32438411845661),(7,1288072927291629590),(8,119861197521010),(9,9187564043226314096687),(10,136903090692231),(11,435608955238972847604334823372807269957642),(13,1080993118621745207),(15,963203790937091817228520792074),(17,136904701501641),(18,1761304),(19,13423067166),(20,8338860649461973041266),(21,127008760782983),(22,817072465820229513076147380234),(23,1058472920454586482),(24,9150666024536668233758),(25,132505043869742),(26,1121522765750124591),(27,968389380820852894),(28,23878351220449002249248790),(29,1080982120619196528),(30,131956093378672),(31,15637487750),(32,981886983817388059),(33,1072090532207288853196399960086),(38,100059249369111),(39,9187518996783203532968),(40,517946396499173398),(41,8120623152),(42,15503909071),(43,986406528108871734),(44,927843780974075926),(45,34458075478080090248962090),(46,118203607146522),(47,1116992773749702686),(48,136905372827849),(49,1080993112984207494),(50,594277112177160066662872342575),(53,129207784546474),(54,34456525933561299570180113),(57,264949393471234821048244518918),(58,1612416773058781282),(60,86865378467870),(63,1288072927828500487),(66,1080983761296154655),(67,483376),(68,14698537099),(69,8486484145493424693295),(70,1346594981489491974),(71,1787947744971800582),(72,4766935771540099784201872790118424),(73,8486322008206566809616),(74,11437499269896189689875),(75,126458267287752),(76,6862697745612448129055),(77,14362787926),(78,202317723639856),(79,1117021915707818015),(80,8855473083357954695207),(81,129208120205519),(82,12482641944),(83,15975330754186642186254),(84,927828394320977935),(85,4169414564054959407135),(86,43433863667738),(87,58830449360938),(88,927828395193393167),(91,75264524570040276683767922),(98,8080511673878683312151),(99,8338914727845095194738),(100,130299913011256),(101,299611714386699474614622478342),(103,8891848616315936186415),(104,2150183023828508648882609380909085),(105,9150666024533581226015),(106,122113314147677672334286882),(107,43433863667734),(111,14295646322),(114,616566986015689249135226929198),(115,12617969311018801094687),(118,175929444196393),(119,65889667168208733423788056),(121,136905372786737),(123,8671005656369720647726),(124,9150670556728431075470),(125,8043618171433720733718),(126,1058472920723660914),(127,8486488680436583743688),(128,265738769448296462),(129,927789357228875790),(132,7583760401),(133,7600896313670597074966),(134,8855274911783164182575),(135,58827831918639),(136,968390482010407054),(137,1085496717980688557),(142,1116992773749694494),(143,1823976541990764550),(144,130875075059018910893596686),(145,1841990940500246534),(146,21476352059),(153,2039867),(154,131945355206703),(156,8855491060922825105507),(158,175929981108279),(160,569514684466311547505743290383),(161,8782565641052585654026326000410671),(162,9187446934790850691186),(163,522480784801194034),(164,1040451924875903126),(165,8855423545962822418479),(166,72846451641938078321229871),(167,391225626700386098492039684126),(168,594277111070053655774618935346),(169,117659958239255),(170,53337545223216151992012019755085152271),(171,9150666050928169631791),(172,916177787546131378791088799762),(173,157232243359766),(174,6937153602761000625204830342168631),(175,940939013525822823124936646680),(177,34457595853725325345546271),(178,14362820694),(179,3210102802481504575514),(180,157232243359758),(181,190221619118106),(182,8486213873437535256623),(183,129207314800799),(184,463901001343385614),(185,75264524660099074420359198),(186,3800277003555106398230),(188,86867257516055),(189,1751918947952836614),(198,6288116491816483679071804720406550),(200,11437526324480443850790),(201,124804368777350),(202,111234457600773039487164461),(203,4206335084793312657414),(204,14905419600110310195234),(205,92918531571846),(206,8892168412026620747834),(207,99515601338502),(208,7870322672225898957079418149060642),(209,1058472920454709362),(211,14351832620417824284678),(212,10552019549200142417931),(214,6369444173129812637842476311650351),(215,1117024661197520943),(216,9187564046525453377748),(221,282282369181081190045405478946),(222,193140409412957761349448032266),(223,544998782669348889),(224,9187537018878160076914),(225,819698566112337951),(226,16644522039),(227,14351922699557398528015),(228,1040445325591035990),(229,19109822904840388723010964683852341270),(230,136905372393641),(231,2150190451166623591223145204506647),(232,1085496716705767610),(235,1612345298024603689),(236,136905372811483),(238,1116994974383554617),(241,1657386792527921199),(242,1080992564033462302),(243,102266796490799),(244,7637843846113057095727),(245,131944684052504),(246,8523413684433464639535),(247,69823804979453883109654575),(249,15053047625036465766440),(250,61146921975065661993044060364001869858),(252,1121528812595151024),(254,8670987648569691291695),(255,14942272545964605792262),(258,72544035498868365467181078),(259,1360219032015683619),(260,10994736881380184383498),(261,1540278906820018198),(262,129207314800782),(264,12483551288),(265,12215099446),(268,916150893189923075179802419250),(269,15975330753636013957137),(274,616559126115843452928707149862),(275,1414163272303001611),(276,8634112156672665083962),(277,517972787999858726),(278,481918149437308975),(279,413),(280,47832447049742),(281,203417369485362),(284,7890624884941170270823672992423946),(289,255045873156951779398740230154),(293,102258474074142),(294,50032745373715),(295,111829881542904151642882094),(296,517972235223752750),(298,8634112154473641828406),(299,411077715827796721407849408258558233034758),(300,14942074387581001416719),(302,10402127886),(308,1080950775947321374),(311,175925551767569),(314,2271877479334687806636249575604240),(317,102258608390199),(319,2080555022),(320,102265050841143),(330,11289668611578937106450),(334,102816485367922),(335,14351814606019314769930),(338,1121520566727778418),(340,465521978768795551508016021619),(344,12322780866295170981919),(347,130869909538296972991258638),(349,3959832618),(350,1396146123604959254),(353,450385803542257681),(364,143617366974359995321851920390),(366,491568),(367,75264524660124914688647282),(368,393245),(369,389297983337219435691907687651816637612038),(370,9150666037732418633775),(372,517972787932479526),(380,491576),(384,3154452505),(388,9187564044872695849074),(389,66528171720760),(391,416),(392,86445796998760752275210287),(396,4206132396422405898246),(398,2213875032562933686298),(401,30790016974870),(410,247603725516224686323537100806),(411,1058456975187476648),(412,463918595677175822),(420,175925618974771),(427,91277847448039477437923375),(431,432),(433,65892287042749350055206967),(434,1121513419297931378),(435,1121514519010885746),(436,420),(437,810742502202261534),(438,14430101705),(440,428),(443,114860719424482289627127837),(444,424),(446,15053083657681976754216),(447,12027664488512367419398),(448,12027736552154121953286),(451,4169414546461900922894),(453,2080587798),(454,1058472916629209118),(456,50029859618835),(458,517972787932028935),(459,58830448975883),(462,118211325698162),(463,3959873561),(468,7261870192064704909931283600498710),(473,111829918476946136319320103),(476,7785553997),(478,10552519497145680912398),(479,6368961373795883984928796530057262),(483,1062978718434410635),(485,104580126996799920915529759),(492,9187564045973415370897),(493,166029410197518),(494,8121114684),(495,32989308665882),(496,12214255644),(498,596757829582484924594896044208),(499,1080992565913108534),(500,136905372336297),(504,421967084667289578646179748031015021772834),(507,7583785007),(510,1657386792460615727),(511,4206339588945447665711),(514,968389382498762887),(516,26391433527334),(518,463901001410535438),(525,16174678121),(527,136901480063090),(529,1441218405171699737),(532,118211795902578),(533,252227419736555537),(534,102265117949968),(536,117112149532786),(537,120410953375858),(539,126454307012669),(540,1441288232414699574),(542,50031738871839),(547,134704335847539),(550,1121528814138876111),(551,4464639043075850993704),(552,66528037232687),(553,1450040),(555,7583793199),(557,3691380761),(558,10552519497145680912406),(559,109407246106646),(565,3991996744684384869592982791661288652735299618),(566,1666451723256750181),(567,12483526712),(572,108202698242195238399959087),(574,3758481425),(577,8855148803294063091727),(578,517976086736068650),(584,14698479773),(585,50029859676174),(586,481935193209561117),(589,1499182),(592,117659959279639),(593,132506923385005),(596,194620672491619),(598,1288077325875011610),(599,129208120270962),(600,15705358563),(601,15436898419),(602,15705333875),(616,1302574),(629,1288072926217814033),(630,14631379100),(633,13282196226605859799080),(638,1288055334031769617),(642,1080977165501472815),(652,118211795673235),(659,7600878300365559554063),(663,1288061931101593614),(668,968389380820680850),(672,1121528812594897041),(673,30239791308823),(679,1441238752646594590),(686,118201191227415),(687,128107534729330),(694,63779392602162),(696,10994750418568285085706),(700,86314951499800),(709,16644489275),(710,136905641074802),(711,1116958681976791063),(713,9150638968851158327395),(728,458800),(732,960749673774033640112840310822),(735,321),(738,14315123789751604543522),(739,113808983547975),(742,15089887040847405711394),(744,3449143),(746,3514655),(747,3547451),(753,98968060395688),(760,819742001720664094),(762,1531950),(763,12765628834200219279389),(765,3187043),(766,4026982425),(769,3186987),(777,950359037580492934),(779,7584178235),(781,3547439),(782,3691241495),(783,3186995),(786,93693817303194937204064271),(791,3547447),(795,7583760431),(796,2312442300355490579888528234397719),(803,3547457),(804,3318087),(805,2312442301262406305528384630046738),(806,981884780364947479),(807,3318099),(809,1288072926217846801),(811,1035908187906162790),(815,1080944184179867760),(818,1017931725836279922),(819,3514703),(822,12618090908207934595091),(829,3514711),(831,1116992773749678110),(832,16175136817),(834,3514715),(839,48384350765078),(840,126450682765367),(844,8855364983772758269967),(846,12483526717),(853,8892141388778314014750),(854,3481963),(856,1842027227269890082),(857,1288077325875011598),(862,29922832695026112912244742),(863,52174349017582079009859655311515041832),(865,3449203),(870,136350045511710),(872,36574249204354882658869273),(874,9150666053128802877545),(875,102258474164279),(877,118211393167499),(880,842271545871089778),(883,7302553858654636807934968194465862),(892,393261),(893,1080993118353580239),(903,124259109585010),(904,1121520566459342962),(908,136905372786803),(914,120410953269362),(923,118209782112370),(929,986399381619105906),(934,1121520564580032626),(940,71032952232058840738758770),(956,819735405792378934),(958,837749804301860922),(962,120410952876146),(970,1116972981198831730),(974,8043744285425212391538),(979,16644489264),(980,517973337956999210),(981,1666395090622799925),(982,118211392749703),(985,409870999954382877),(990,483384),(1015,100059182383134),(1056,3383583),(1069,3481959),(1075,3547423),(1076,11142297321521979711530),(1079,175929444204591),(1084,113813010628679),(1090,175925820325936),(1093,837771247731761298),(1099,1378133375638200343),(1109,86865244250142),(1110,3481903),(1115,100066161795102),(1128,3416411),(1133,129208120172751),(1134,8486484121853924925523),(1140,128653330300989),(1146,8633787858466026315806),(1154,127007485706375),(1162,8486484158686758821927),(1170,1116979576859156510),(1173,1117021357562339383),(1174,21475229725),(1176,270242369075757070),(1179,113260167282749),(1180,16643465271),(1183,1085496717980852429),(1186,13208332681418425950255),(1188,129207784136843),(1194,986406529451647123),(1198,3416427),(1202,1058466323049865370),(1212,3449191),(1222,1794248),(1242,136905372541043),(1245,13208413748962376736809),(1249,120410617782426),(1254,129758144053347),(1255,1117010367546597430),(1257,16644489273),(1258,21475295261),(1259,16175153384),(1261,1630365194696540234),(1262,136905372786864),(1263,10551929466763308425241),(1267,539769060099315557196938428422),(1270,1040449725517127830),(1290,1080993118353195178),(1291,130304208887976),(1300,747805852612901954708832616486),(1303,136905372278929),(1311,136904701657257),(1316,1116991675178483832),(1327,118211392684167),(1337,1116992770998689846),(1344,21475827765),(1347,1080993118353457354),(1350,8486430102296889712670),(1361,208928686153787),(1362,98967590625448),(1380,1085496717980950733),(1382,13318999609771288756258),(1387,127008022642823),(1394,132506721845357),(1395,14315123789751940145186),(1399,132506856513737),(1404,13893189647),(1410,1638557),(1411,21475319864),(1412,21475319856),(1414,1612416766616059942),(1415,13208990287230585585702),(1416,1040418382992457758),(1418,175925820301337),(1424,129206509478030),(1425,132506856521931),(1443,14905419600110645796898),(1444,819754099772031030),(1453,118211392708743),(1457,109411771653782901061181479),(1476,1058470171944542378),(1479,11031603344631304355874),(1482,11437499272096421175334),(1483,127008023109774),(1490,1693419988063158328),(1491,175925820252177),(1504,963872585442344983),(1505,1035883993079472151),(1506,8485749997727039873047),(1507,1035926881885814886),(1508,9150620988537844391975),(1511,11437373169657520111647),(1514,175929444237359),(1526,13893156879),(1527,127007485730951),(1529,129207314800775),(1536,1067482318196007054),(1541,616566985978863333128791556303),(1543,1085496717511073962),(1545,224307486441571),(1546,136905372541104),(1547,1010267275345448851108805279782),(1548,1612416773058781222),(1549,891425031574052344718489354278),(1551,487304290122605574901487157182466651111458),(1552,8855419025868774957083),(1569,1080992567254687822),(1570,1117005969499996217),(1571,113813011087375),(1573,108203104088588605979025455),(1581,86445796998760756905959502),(1591,1360149213027319846),(1593,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc30e82bd0e3d 0x1f5c3ae81b506be 0x4a660a8b04820f 0x21c199825f06c6) (w 0x7f40e2801b020e 0x57a083c0f70966 0x1b642eb8685073e 0xa04117835f06e2)) (q (w 0x12cc0fe810702fa 0x222c2d4410781ee 0xe6c2c680df0012 0x5f42768403092e) (w 0x2dc0f3816f02ee 0xb1c07b810703a2 0xdca05bc1c50036 0x14206fc9b501fe))) (q (q (w 0x1c8a028c2f501d2 0x16e2074c0b7073e 0x49c0d381970592 0xc7403f86bf0256) (w 0x1ca438a82f305de 0xccc583872b0e2e 0x165c2868087073e 0x219c117863d0a8e)) (q (w 0xda44bc835f0bae 0x8e416b40e981d2 0xdd439240f78342 0x25e406384a5128a) (w 0x156a063c2c706d2 0x25a07fc5590362 0xd0413d4107936a 0x3d403f866d05c6)))) (q (q (q (w 0xdc433d835f10ce 0xa0203fc4750ef6 0x1fc3ae812782fa 0x41c04d837b02ba) (w 0x6c16387d70f9e 0x7141b8867b016e 0x1fc147824e80ff 0x4ae28683690d86)) (q (w 0x8bc31e81250431 0x3da092c3690d86 0x2c1c11381870476 0x26c19980870576) (w 0x1fc1478233024a 0x186c31785d70d86 0x8bc1af83690c7a 0x2dc0e282c70256))) (q (q (w 0x1234062810a80ff 0x102062c0e50022 0x12b42758003085a 0x1d74062809b01ea) (w 0x1f543bd82c709a2 0xd7c43387cf0fae 0x71400d807f016e 0x31606380108007)) (q (w 0x16b417684530ab5 0x31404d847909b6 0x1f3c1b489790006 0x71400d80b70fae) (w 0x3a4001c07f058e 0x71403f801b09a2 0x31401a80108037 0x26c1cf80908023))))) (q (q (q (q (w 0x1fc001801b0022 0xe05b81c5058e 0xcb40ea818507e1 0xbe42d88b95065e) (w 0x1b0c119835f0c5e 0x2212008c28f06d2 0x191c31785d7035a 0x8443ae401b8666)) (q (w 0xc04f82c703ba 0x19201ac2c70b16 0x16bc1d94065858e 0x1b0c30181f51452) (w 0xda42e286b50c36 0xbbc179822f06be 0x1f6c31b826708ae 0x12fc286877b0faa))) (q (q (w 0x1fe01a85970006 0x3d436b8b0501f5 0x15404d80a30046 0x2461638003006a) (w 0x3bc38a409f8496 0x28c02a809b00a2 0x27c14782c70006 0x5f43ae405189a2)) (q (w 0x1f6c22b80910d3a 0x28c032409180a2 0x19604880510006 0x5f434e845702a1) (w 0x144048828f00ca 0xc05180550136 0xd4001844d058e 0x1f3c04c875c80a3)))) (q (q (q (w 0x8cc1df40658fb6 0x4416e85d70d86 0x46147835f06d2 0x1434128805100c9) (w 0x14626882c703ce 0xcfc3588c1300fd 0x18f4076805108ae 0x1dec3ea87db045e)) (q (w 0x14600184bf0a1a 0x4d428683330021 0x1c6400184bf00a2 0x13a008c003006a) (w 0x3f451f81c1078a 0xd4027c4af000e 0xe00882c70006 0x2e52008c139104d))) (q (q (w 0x8b40da835706aa 0xa3c0874035851e 0x424216846e80a3 0x81a032c7db0dae) (w 0xcfc0fa407f830e 0x1ad40fa40918a5a 0x115c11782ef067e 0x26622882670c6e)) (q (w 0xe7c39786170e59 0x13ca032c00300ca 0x984434409f959a 0xd439640b783f6) (w 0xbd41af862f0c36 0x219c03481a8806b 0xa44191406986be 0x306c0dc811f053e)))))) (q (q (q (q (q (w 0x1ac40cc85c50d4e 0x18f41ac833b067e 0x3161b48979045e 0xd642d8833b08d5) (w 0xda44bc822f0c7a 0x3961798c1e818f 0x14441280350035 0x9bc03480c48037)) (q (w 0xd6434e81810dfe 0x8bc31e80650a8e 0xc3ec87d50ef6 0x1d7436b80010b2e) (w 0x49c3eb80030452 0x9d400f8714806b 0x89c0c3821f0b8a 0xbcc19982bb010e))) (q (q (w 0x151c3de82ef05ea 0x1941af85d710ce 0x1b0c01a828f0466 0xd200fc4d106d2) (w 0x7c001835f0036 0x187403686fe8037 0x6c1ac869d0302 0x92c36b822f0c7a)) (q (w 0xcec1318638803f 0xd642d882d105aa 0xd7c317822f0c7a 0xdd45868b22806b) (w 0xd2028c4030802 0x7c0da80b70dae 0x1dec3ea87d90fae 0xc1af861b0036)))) (q (q (q (w 0xb1c000811c8037 0x4bc0ec8726803f 0xccc1cf8b07063a 0xc117863d00ca) (w 0x6c03c801b003e 0x1bca00fc4d10007 0xc1cf8ba702fe 0x8bc31e801b003e)) (q (w 0x6e35881f28007 0x97c2d882f50149 0x19400181c513ba 0xc24d875a8007) (w 0x9c415680d0803f 0xb741ef82f9043e 0x143408c8331001a 0x1cf43e387c10f6e))) (q (q (w 0xc3f780030426 0x19624d800307ce 0x19401982130305 0xdca019c4d10006) (w 0x1c4a034c9b50a32 0x10c41b2406d8a5e 0xce24d803280f3 0xc3db83f70f8d)) (q (w 0x11f40c086f6814b 0x1c52062c0010d9a 0xcc06287350846 0x8bc31e875d0ee2) (w 0x10e43db40c58002 0xd3c001822f0c7a 0x79c01940c5818a 0xcc042826881a3))))) (q (q (q (q (w 0x1bfc0c0869c810b 0x99c1af821b05ba 0x1dec3ea87db0eba 0x52a077c03301d3) (w 0x34400a80330112 0x21407740f7818a 0xacc048408581ee 0x12cc49f80688123)) (q (w 0x100403380a680d3 0xd7c2ad8b2304be 0xb7a077c0330faa 0x31401981fd0792) (w 0x119207bc08501a2 0x1b6c1c181930052 0x34400a81450e6e 0x2c8c2004029818a))) (q (q (w 0x2c8c57c893081f7 0x3f627a89dd04be 0x1172084c9b51319 0x1df40348bc10302) (w 0xb0c43386ff18e6 0x543bd87d506be 0x31406880850212 0x4cc06240698066)) (q (w 0xb8439f406980d2 0x3bc27f8b05019e 0x31404287d90fae 0x2052085c03300d2) (w 0x22c21e8087019e 0x1a406280850212 0x275a034c10b0066 0x31403484f5089a)))) (q (q (q (w 0x9f40f44069810a 0x14fc03085590736 0xa40e6841f0f3a 0x34400a81d101ee) (w 0x5604280c50066 0x674020805d07c9 0xb0c27f86ff160a 0x1dec068830901de)) (q (w 0x540ec87d30faa 0x2140198069018a 0x205440881428053 0xd7c21e8333010e) (w 0x76401480330006 0x1a404280c5002a 0x21406280690016 0x97c09487348053))) (q (q (w 0x175c58488d106ee 0x1d9431e86d9061e 0x106084822f06be 0x9a02dc33300b5) (w 0xffc3b5402786da 0xcc0018041002a 0x21401487670eba 0xccc07e4015818a)) (q (w 0x54226876b0402 0xcc06280290eba 0x5fc37e4015810a 0x1cf419882dd04ca) (w 0xcc014c0030f6e 0x541a7801502fa 0xce0528064802b 0x194133808701d1))))))) (q (q (q (q (q (q (w 0x48202ec033069e 0x1db434c810d0302 0x1741a7801506be 0x1b2019c0650066) (w 0x1ef202ec9df0106 0x6000875d0d9a 0x76c156865304e9 0xb741ef8867043e)) (q (w 0xcc41af800d05f2 0x1f043dd873d0232 0x5400187b70eee 0xc10980330a8e) (w 0x5455187ce801b 0x18611786d90c7a 0x5404b89b50739 0x126c00640658066))) (q (q (w 0xcc00a8106801b 0x20c03283bc80d3 0x341b885d500c2 0x1a421940618002) (w 0x16406c846300c2 0x16600a800d0002 0x5462d80b10205 0x402030c3710baa)) (q (w 0x20c02e89df0af2 0xc4403083710baa 0x5400683710baa 0x7c006c05902ca) (w 0xbb42c080c8803f 0x60c2d685a507b2 0x1942af836b0666 0x734034841f012e)))) (q (q (q (w 0x1d6c3ae8033002a 0x1660008003001a 0x43ae80410065 0x6ec2654041801a) (w 0x98c100823b162a 0x21c02d871504c2 0x18f442d801f0082 0x594546822f06f2)) (q (w 0x1d543b3876900b2 0x54001800d0eba 0xcc00087190007 0xcc00180010016) (w 0x2001c4d10003 0xa4000400d82fa 0x41a78003001a 0x20aa001c3150003))) (q (q (w 0x24ac5d2400d890a 0x1b2c3e288310daa 0x3441a4015845e 0x7e14e8000801b) (w 0x2014c20f0001 0x1b840004033842e 0x16609f80008083 0x202dc13b0001)) (q (w 0xca4000405d826e 0x196001820880c3 0x2034c0030529 0x17d4000406d868e) (w 0x21e1a58000810b 0x2045c3270001 0x1d3400040978e86 0x2c60018896814b))))) (q (q (q (q (w 0x279a062c0031451 0x44c00040c98006 0x3463328000819f 0x15c2074c00305b1) (w 0x255400040ef8006 0x3f6001816281ef 0x201dc03b0001 0xc0e740018552)) (q (w 0x40e001864a8203 0xd2021c0030085 0x9542b740038006 0xd607580bb017a) (w 0x2ee12a8a730ad1 0x1f0a083c5931055 0x14c3ad4109890a 0x6f435086e68217))) (q (q (w 0x1740cf410d853e 0x1d4201405b80b6 0x1d6253805d81f6 0x43e3b484850ed5) (w 0x44e109892d0e79 0xf8208cc10b0ee1 0x17dc3dd411b8236 0x1efc10987c50e7a)) (q (w 0x1f1408487c6823b 0x43e087876c8213 0x153a090c5bf0225 0x1282092c7710be2) (w 0x1c8a093c0d90f0a 0xe2a094c9370bfa 0xdc42ea81690032 0x1efc24a873c8033)))) (q (q (q (w 0x4ae3ad87c50f76 0x502097c1570109 0x99c637824510d2 0x12cc37d812e8263) (w 0x9641dc802c825f 0x66403b85830cc2 0x9145e489150b9a 0x31bc19f833b013a)) (q (w 0x1ad40d7807f04ce 0x34c1bc88ad045e 0x4bc018815707d6 0x14340148aa503a6) (w 0x34a014c1f7010a 0x34087810908a2 0x214014800d802a 0x4040b4402983ee))) (q (q (w 0x7840f1402d84fe 0x87429581990203 0x99c04e8521142a 0x14b40808072821f) (w 0x9640878015001a 0xadc000807d016a 0x1fc19582b3013a 0x22b40d7863704ce)) (q (w 0xde41af80310d6a 0xa404284b3045e 0xa6042803101a6 0xc6195828500c1) (w 0x90400080b504ad 0x2e3c062410183ee 0x3ba097c221021f 0xb72077c223171e)))))) (q (q (q (q (q (w 0x7fc0cc413384ae 0xe2c19f81359026 0x21a409885430df6 0x18f407684570812) (w 0xe1c03e863705de 0x8bc35a8267013a 0x4c61bc88ad00fe 0xbbc1c3807d0202)) (q (w 0x1fc076809d0656 0x12cc13384570c6e 0x22b411786b50c7a 0x99c089410186f2) (w 0x8bc31e81010227 0x4de30180648203 0xcfc19d85c5008a 0x115c0768c6f048e))) (q (q (w 0x1da43ad81b504ce 0x22b408087550ece 0x143411783790c7a 0x4e604888248203) (w 0x95c0fb80b50001 0x4e40da88690277 0xadc19582ef00fa 0x18dc03f80ed013a)) (q (w 0x18f41af826708ae 0xde4456822f0d6a 0x19c2e38526827f 0xe1c4ed824105d2) (w 0x1f0c12a81090f8a 0x257409f87770f82 0x311c3b0413f861e 0xfb412383b10283)))) (q (q (q (w 0xff413389db06ea 0x1dac0da88f505d2 0x22b409f87690eb6 0x8bc1bc895d0d6a) (w 0x4062cb8101061e 0x4fe14482ef05a1 0x2d1c16e833f0189 0x93404782590c1a)) (q (w 0x2c8440b8a870762 0x1a6403e80770df6 0x1e4c286802d00ce 0xde4456881f0eda) (w 0x2dc07280c6818b 0x31405bc011105a 0x22b442d85d1027e 0xdc41bc83690baa))) (q (q (w 0x207c3e388270142 0x21425981010f26 0x9fa014c0290b2e 0x12e403940a19786) (w 0xd407882630456 0x175413f840d005a 0x174409f86c306e2 0x29a063c18706d2)) (q (w 0xb2072c2410476 0x22b41b885d507b6 0x62c065402d86f2 0xdd426484cb0972) (w 0xde442d80eb0806 0xb5403e8067036a 0x6d4286802d13a6 0x40604283690ba2))))) (q (q (q (q (w 0x14c573829f05a9 0x31143fb877f027e 0x1dc04183690ba2 0xb40da81010287) (w 0x1be2080c0850a1a 0x132c12c86bd168e 0x100c1d88375049a 0x74c106881b0802)) (q (w 0x1e6c5248801027e 0x20c03b81011046 0x6d4016806700fa 0x12cc067850d010a) (w 0x17441bc885b0052 0xe9400d410186d2 0x74c185859f0037 0x2f1c2c182f7027a))) (q (q (w 0x4043c5881d1056 0x151c117863d0d96 0x4062598029019e 0x4f42cf801b0b41) (w 0x6e17b863d0d96 0x97c365841b0b3d 0x1dc42f8810b045e 0x4060148101124a)) (q (w 0x1efc15889651889 0x130c0ff804b0b3e 0x1ddc0db82430982 0x192025c7cb0f82) (w 0x12c09ec2490092 0x1a42b6856b0826 0x2d1c57386030c3e 0x5a405380b904c2)))) (q (q (q (w 0x1f043bb850d04fe 0xdc433385d506be 0xde4456822f0d96 0x932025c3690d86) (w 0x8343df84010762 0x1f429380cb00d3 0x18f4540804b00ce 0x1d6c3e58a73045e)) (q (w 0x4043bb87c10f86 0x12e40cc4101810a 0x129c625811f1376 0xd4078820303f6) (w 0x9fc1ed8171005a 0x1b0c1bc885b115a 0xda42e881b50322 0x80c0918c16828b))) (q (q (w 0x5c401a80f103be 0xda4361827f081a 0xde442d81b5098e 0x54625c859e8297) (w 0x1b2c01a82f70196 0x160c1b486c3045e 0xb440c4814500fa 0xda42e882f705aa)) (q (w 0x100c4004145836a 0x52c1ba80670106 0x1e6c0838831128a 0xde442d8547028a) (w 0x14c131801a820f 0x1e2c40e882b0b06 0x2141178547020e 0x14cc0238334828b)))))))) (q (q (q (q (q (q (q (w 0x5c43d480af072a 0x74340840c808f 0x136c148804700e6 0x26ec4a2856b0322) (w 0x1dac47a81b51896 0x1d9c3b489250ee2 0xde442d81450eaa 0x2141b486c30ba2)) (q (w 0x3a415783dc803b 0x8417440af8186 0x5a41cb80af036e 0x15ac1b885d504fe) (w 0x149a057c3690d86 0x1f14057806701f2 0x2ec12a87cb14e6 0x743bb87c30eb6))) (q (q (w 0x21408083690d86 0x89404d40c38052 0xb4416b82ed01ea 0x2141b485d1036a) (w 0xdfc0f08bce81d3 0x25142638c1b0742 0xdd45874101836a 0x26c2318465088e)) (q (w 0x2140da80d901ea 0xbcc5738132828b 0x1a9432c8101096e 0x151c12c812302f6) (w 0x22b403b807d0b2e 0xa44286802d0106 0x51416a80e90512 0xda42e8837910b6)))) (q (q (q (w 0x3a40c48085036a 0x1c451787088267 0x4cc5e380a102af 0xa406180cf010a) (w 0x97c0b941338966 0x4ea0aec769081a 0x9941ad84090656 0x22b4117863d027e)) (q (w 0x1bdc1b485d106f2 0x74c3b38755145e 0x4ec03786f68277 0xdac0da815d145e) (w 0x21406781330ed2 0x1be01480c30966 0xf6c01684a70295 0x142099c379115a))) (q (q (w 0x19c0da837910b6 0x1cc0234051810a 0xb5c05f82ad03ae 0xe84086838b05aa) (w 0x1dfc2538c4b05d2 0x1dc02887fb0fee 0x6d4099807d0106 0xde442d85970a8e)) (q (w 0x11e04283690ba2 0x2401f40518142 0x285c11b80010166 0x9f407d8559046a) (w 0x55c3fc8709178e 0x144033808300e2 0x27a000c085008e 0x10340b881df03f6))))) (q (q (q (q (w 0xde442d80748013 0xfe03387690ed6 0x1aac1f78ae50a21 0x2401f80a90ec2) (w 0x251426d83a10f56 0x1da43b588f51896 0x1b0c00087550ece 0xde41b4885b0d5a)) (q (w 0x165c2a3808500de 0x1bf2000c0290186 0x33c5a482c3145e 0xfe3ad87c10eee) (w 0x161c2b580b10691 0x18f43e0821d0486 0x18841b486c3045e 0x163bb81b7000a))) (q (q (w 0x2d241f4825f056d 0xdf2028c7c10eee 0x841d081df0246 0x1be174822b048e) (w 0xe5c037800500a1 0x151c13f8169006a 0x17541af87770b2e 0x1b0c1bc88ad06e2)) (q (w 0x1f1412a87c306d2 0x19c03a8526800b 0xfc3e2800500a3 0x1f0c3ad837910b6) (w 0x12cc04280c30002 0x69450a40018052 0xa62598130800b 0xdc42ea81b50189)))) (q (q (q (w 0x140fb8029104e 0x21400082ab0966 0xfe09b85c48053 0x21bc179812f18dd) (w 0x6d403ac26708ae 0x1d543b387690eda 0x18f400082ab0052 0x2141bc88ad045e)) (q (w 0x93412140298a1a 0xcfc0fb83b118de 0x2c843df8005150e 0x19c03b8527041a) (w 0x1d6c3e38457070e 0xa43bb87c10f86 0x22b400082ab0966 0x6f2002c08506f2))) (q (q (w 0x6f40e540298742 0x80c0c384e10156 0x216c62583a10972 0x27e0da82e906f2) (w 0x3600a800d01a6 0x88404f8077007d 0xbcc63780c7013a 0x99c22b886f00fe)) (q (w 0x22b411786b50c7a 0x2da00ac1b506f2 0x165c00a8793103e 0x22b415581b5001a) (w 0x4e2006c37910b6 0x99c22b886f05ee 0x18f4006878b104e 0x15ba006c22f0d6a)))))) (q (q (q (q (q (w 0x1cc14882d7017a 0x99c637840d072a 0x23d40da8c4b09c2 0x1d9c3b4876d0ed6) (w 0x216c45682ab001a 0xda436185d106f2 0xec443c82e8801b 0x149c08489db01ca)) (q (w 0x9543e2838700ce 0x1f043e1875b0f8e 0x1ab4002800d0eee 0x4042837906be) (w 0x360da8408800b 0xfe1bc88ad0489 0x1fe40ad820d0269 0x6ac2a18067067e))) (q (q (w 0xb740e185d50366 0x2141b88409007e 0x20743c580010556 0x7fc0ac409f8ed2) (w 0x1acc0b480eb059e 0x193c0d9823f04fe 0xda436183710baa 0x96414f80948153)) (q (w 0x1744054824900ee 0x12a41bc8369115a 0x27c5a38ae70bf6 0x143400082ab010a) (w 0x27e3b4881d0f16 0x38c22d823d04fd 0x1da4042809f0e56 0x1240468064813f)))) (q (q (q (w 0x184195835a8093 0x340fb80e9050a 0x186042822f0c7a 0x2362ad8c1917d9) (w 0xdd414886bd1289 0x41558bed01d2 0x984131807700fa 0xde442d850d005a)) (q (w 0x2a6042809f00c2 0x96414f82910319 0x1dfc3fb8b4715ce 0x415580610152) (w 0x1dc04183690ba2 0x214286809f005a 0xcfc411810e80c3 0x16c416e805305e6))) (q (q (w 0x22b40da800d030e 0x2a6042850d06f2 0x200204ac0eb0129 0x132c1ba8bed0286) (w 0x98c13080950d7a 0x20c03b80610152 0x4155802d00fa 0xde442d81b50a1a)) (q (w 0x21404f83690ba2 0x2a645585b080c3 0xbd42fe803102d9 0x1562018c0850e2a) (w 0x37438a40ab9802 0x1d840e3829105ae 0x7dc0b880670156 0x2a412f8ae70062))))) (q (q (q (q (w 0x6d400280010556 0x21404f83690ba2 0xc603087670eaa 0x2b240fc836f0921) (w 0x7fc08b87bf0e7a 0x12cc04281b70486 0x4f43e187c10eee 0x143413f81690172)) (q (w 0xde445683710baa 0x8fc0464061810a 0x98430180610a4e 0x48412f8b4715ce) (w 0x1ddc00280010556 0xde442d875b0f82 0x18604280310f86 0x19c293806904b1))) (q (q (w 0x29cc090804b168e 0x1ddc00082ab00c2 0xc43e1875b0f82 0x1a442d84031810a) (w 0x8fc04a82588097 0xaac0258b470142 0x2141b485d10002 0x12e3b4881d0f16)) (q (w 0x129c032822106b5 0x183432c86a70202 0x1f4041808f0246 0x165c0da8547012a) (w 0x10340548045030e 0x216c117863d001a 0x12c1b485d106f2 0x14018801d010a)))) (q (q (q (w 0x1af420d84c6808b 0x1f403b826304c2 0x151c15580950266 0xda42e8837910b6) (w 0x307a030c25f036a 0x1d9c47a826304c2 0x165c02280610eaa 0x151c00082ab003a)) (q (w 0xc41bc885b000a 0x76042804b036a 0x80c0fd80350485 0x22b401f824704fe) (w 0x1161b486c306f2 0x1f141bc885b00a1 0x1bc13082428097 0x1ddc2a382ab0b2e))) (q (q (w 0x29cc05740518f82 0xe5c02887cb0176 0x9fc0b48045006a 0xdc42ea82ab0096) (w 0xda43618379115a 0x1d6c3e187c10eee 0xc400e87c504aa 0x60008085000a)) (q (w 0x2002cbc302b5 0x23740b3401d84ba 0x9640aa80d48063 0x16c05a874b086e) (w 0xc404d8b5b0cae 0x834201881306ea 0x7403380710e12 0x25242a3850d0556))))))) (q (q (q (q (q (q (w 0x1fe440e878b0966 0x408a8085015a 0xc62c1801a803b 0x20ac01888410009) (w 0x2f1c0e9825d02ae 0x151c3c5881d003a 0x45404284b3019e 0x184c23140058002)) (q (w 0xb4033894914be 0x2141c580d90a1a 0x38c0568723022a 0x7608a80850716) (w 0x62c25b80cb0e65 0x5142018375128a 0x143401680670032 0x3ac071837910b6))) (q (q (w 0x7439180850716 0xe2c07a80e30136 0x45404280ad000a 0x1d92002c4b30002) (w 0x14a45c483b102d6 0x762598001022a 0x5c412f80670155 0x21400e81f7001a)) (q (w 0x37c092400d8ed2 0xf4419c80590136 0x7dc03585290762 0x12cc000894902e2) (w 0x343b0822f0c7a 0x2143b483710d0a 0xea4105401d800a 0x1d843b48a8d02f2)))) (q (q (q (w 0x14a406f83d0805b 0x12cc4a4808b00d6 0xb44148811e806b 0xd408c867f168e) (w 0x1ec040802d0136 0x4fc0068761003a 0x19ec342885b0ba2 0x6d41b8837906d2)) (q (w 0x143aa87670ed2 0x5aa002c001010a 0x83420087bf0762 0x1754342816900ce) (w 0x1d6c05683710f76 0x408a8085000a 0x3b419d80ee800b 0x209c22b80990262))) (q (q (w 0x18f4286878b103a 0x334231400d845e 0x3644a487ad00c6 0x1754256809b0716) (w 0x95a00ec11506e2 0x4fc5ea826701da 0x7434c87f70efe 0x3ac03b800d036a)) (q (w 0x2b41c5801902d2 0x175400081150966 0x22b4117863d06e2 0x141b485d106f2) (w 0x4fc03a400d810a 0x1d9c3b4876d036a 0x18f4286800d0eaa 0x17441bc88ad045e))))) (q (q (q (q (w 0x36042800506d2 0x18f400681130f8d 0x160428005045e 0x3b417782cd04ad) (w 0x4545e1838a801b 0x251401484c68033 0xde442d87930022 0x11c0834011836a)) (q (w 0x404280050032 0x4409f8014803b 0x1dc00c81b5003a 0x454056838b02d2) (w 0x17441b885d50002 0x46042800506d2 0x26ec2b5829100e5 0x1eac0b880090b06))) (q (q (w 0xba41d083690d86 0xde442d8c4b036a 0x17c401082d4802b 0x1d542e88009002a) (w 0xda436187ab0ece 0x312c0da82e90742 0x2a2004c37910b6 0x1d841f78517047a)) (q (w 0x151c00480670806 0xdd41bc88f50d5a 0x1da40da876b05d2 0xec41f781408013) (w 0x1db413389db081a 0x6d417483750012 0x443b4876b11ea 0x21400283790d5a)))) (q (q (q (w 0xec443c84ca8013 0x1f1c08489db0482 0xc3c4ae836912f2 0x19c3e287c304aa) (w 0x5a43dd806700ba 0x9543ad87c3015a 0xda443389790012 0x4002811506be)) (q (w 0x3422b4001810a 0x1fdc3fe850510de 0x12b4075809b172e 0x20c03e80670716) (w 0x1fc433822f0c7a 0x662002c35f0c36 0x722004c6a5032a 0x361af8867095a))) (q (q (w 0x20040a1823f00a5 0xac0f740118106 0x660428015972e 0x7ac00ec543048d) (w 0xd7c13f861b01c6 0x8c404d4021810a 0x19b41c080e68053 0x243248259083a)) (q (w 0x186c35a807f013a 0x8bc17982ef0cf6 0x18dc22b837106be 0x26228807d04ce) (w 0x1e9c015c62f0c49 0x212016c93906be 0x1f043bb87c7070e 0x11606b8084806b)))))) (q (q (q (q (q (w 0x1eaa019c033078d 0x7fc3498b470952 0x7dc4e6856a808f 0x16bc01f82470592) (w 0x99c31b84570a56 0x1b0c1af861b0132 0x1d543b6803f86d2 0x425f80850042)) (q (w 0x186c079801c8097 0x146042835f04fe 0x91c124821f0091 0x924167856e8093) (w 0x270c25281f70826 0xd7c30d8ac9181e 0x2140a483690d86 0x11c40d405381b2))) (q (q (w 0x54401840479046 0x11c02cc2f70b06 0x45402982630d96 0x1b0c0b4801d07b6) (w 0xda407885d50c36 0x9fc1b8835f045e 0x151c28684bf010a 0xc2023c0510052)) (q (w 0x11c000403184c6 0x60439a40478096 0xbd423e89d50dee 0x1c54042835f0c8e) (w 0x462028c0470097 0x8bc3b387550062 0x6fc38a40318ee2 0xb24060856c80a7)))) (q (q (q (w 0x16bc0cc807504b2 0x186c29b82f305de 0x26431b84570c8e 0x12fc34c835f000a) (w 0x1c64041877f0fee 0x4042850d00a2 0x12c02880850022 0x2b9c17789d480a3)) (q (w 0x1dfc621809880b7 0x12fc01080830d32 0x8602880850002 0x98c02c858f04fd) (w 0x8bc36584bf003a 0x186c04283db04fe 0x214009854706be 0x840098011096a))) (q (q (w 0x14404284b50002 0x1db40f280988023 0x214000801d897e 0x8600880510eaa) (w 0x842a380130061 0x21425a8001097e 0x122008c01100a2 0x1294209856f059e)) (q (w 0x1fc04d801913da 0x3ac07a80f102d2 0x175430d86c301b2 0xdc41af836904fe) (w 0xa2010c50d010a 0x8601084b50032 0x19c0008b970021 0x2141f580088053))))) (q (q (q (q (w 0x120c0c08c208013 0x834014809b0012 0x19c25f8085000a 0xc600080110042) (w 0x22401e89050cbd 0x7b420c845e807b 0x120c01e8bef102e 0x1404d81610012)) (q (w 0x19c01884b50032 0x4425f80850042 0x16c17040058002 0x10643c380c902f6) (w 0x11b404d866d0416 0x2fb4106802906ea 0x19ec32386c302c2 0xdc41af8369001a))) (q (q (w 0x1dc03380010022 0x26042804700fa 0x14009802d04fd 0x12d400a809b01ea) (w 0x21400080110012 0x12fc57c803e800b 0x1400080850eaa 0x143b680110792)) (q (w 0x1d416481468013 0x2f5431b833b0b5e 0xd7c30d86470132 0x236c3b180090eca) (w 0x4425f80850eda 0x1400087670eaa 0x28c00840098a1a 0x236c000400d8002)))) (q (q (q (w 0x53c3b840198022 0x643b1844d124a 0x44004800d0eca 0x1dc2004c0050002) (w 0x1d5400e400d80a6 0x21400280090002 0x64009800c8033 0x2425a80150ec6)) (q (w 0x40428011000a 0x14f40198778800b 0x118c56b8149086a 0x1eec06b80d902a6) (w 0x124c39e4009810a 0xd400487bf0426 0x2bbc4c6811c8013 0x2401a83710d0a))) (q (q (w 0x1d6c00080850a4e 0x191c0894009800a 0x214006c7c706be 0x1b4438e4011800a) (w 0x28c3e5873d0f7e 0x15404d844d0426 0x2bbc4c683ca8027 0x4400983710d0a)) (q (w 0x1d6c00480550136 0x60368001000a 0x32a002c0650491 0x180c002400980fa) (w 0xadc1308ae70486 0x207a002c61b07b6 0x4625c84bb03c6 0x24447481810e15))))))))) (q (q (q (q (q (q (w 0x165c31b845704ce 0x4e042822f0d6a 0x3da000c0870001 0x34408240158792) (w 0x6601784af0346 0x7639182f50f75 0xb92010c001009d 0x41c68085008a)) (q (w 0x1c3c00f85e28053 0x5343ac837309f2 0x8401480cf1592 0x12bc00c84a1000e) (w 0x3fa00cc001010a 0x10c1af401f84be 0x84c4ea873c8043 0x24c0c084368053))) (q (q (w 0xd640148039036a 0x3c21588410c7a 0x1cf43d987be801f 0x54c1098057005b) (w 0x4042800f009a 0x1fe40268020801f 0x214000800f0f76 0x984001400f8032)) (q (w 0x1da40da85b1005f 0x3c3aa87670eb6 0x3e00c80850002 0x13409382130059) (w 0x740008085008a 0x1b400788b7001e 0x1eec00e80fc801f 0x12840428001008a)))) (q (q (q (w 0x13406b40198136 0x15c109812a803b 0x1c0c0c08128805b 0x13417a801d0856) (w 0x2140078001005a 0x1d6a007c019004a 0x21c036800f0096 0x6617a8636801f)) (q (w 0x7619f81b50005 0x9600080fd0109 0xd7c35a8011014d 0x154007402d845e) (w 0xce17a80fc8063 0x1db201ac0850002 0xe638a875b0032 0x1cb4397852d0131))) (q (q (w 0xd604280350e2e 0x1c00780231319 0x4c3e340078002 0x1fc01c84fd006a) (w 0x1c1af861b10ce 0x214018809b0942 0x2a003c4bf00da 0x1012003c0070002)) (q (w 0x2fcc031400b8866 0x41e48089012e 0x34429c4013801e 0x8e000806d0866) (w 0x404280210069 0x26c2508039001a 0x21400984b10046 0xcda006c00700da))))) (q (q (q (q (w 0x25c5f9819f0336 0x404483c90946 0xa940118c0a8027 0x400680130962) (w 0x1caa006c007001e 0x21400c80138042 0x90c12b40218002 0x1f403b82fd067e)) (q (w 0x18dc22b83910c36 0x1efc1af827f0602 0x1ddc3e0871d0f86 0x8604282670042) (w 0x444214803706cd 0x403680671642 0x1c5400c875a8047 0x1cbc17a82048033))) (q (q (w 0x5d43b440318f8e 0x99c01087150eb6 0xc604284a10062 0x2f1407582f304ad) (w 0x4403f81210566 0xb435a861b00fa 0x8bc1af863708ae 0x214133806d0042)) (q (w 0x214018803b0032 0x34003800100da 0x1f403b83188023 0x17f413f838b0646) (w 0x4c000808505ea 0x662ae8001010a 0x29438885411691 0x1e400f40218002)))) (q (q (q (w 0x31cc15b87790082 0x28bc01084b10046 0xd7c16186fd16b6 0x21400c87770f82) (w 0x1c008800100da 0x460078027001e 0xcc00080130109 0x4036809b010a)) (q (w 0xbd400e85fc8027 0x1d543b387150ed2 0x1b425080850026 0x46c1c540138002) (w 0x1284009875b0f7e 0x1b4003800d0022 0x219c03b8016800f 0x1c744e7863d0bc2))) (q (q (w 0xd7c13f87770f82 0x26c25080fd045e 0x1c4e9808500aa 0x36000800f00da) (w 0xc2d7844f16c5 0xc3c130801b12ba 0x17c180822f08a2 0x1d6c58887710232)) (q (w 0x343aa87670e2a 0x1c4e98085097e 0x1e52001c00100da 0x2241e480150016) (w 0x9fa005c00f0002 0x2141af85b10056 0x9fc1c88008801b 0x1ddc3e087bf0f96)))))) (q (q (q (w 0x274c042800b001a 0x15a004c06d000e 0x12005c06d009a 0x219c19d8169025a) (w 0x36c065835f05f2 0x1c743e187cb01c2 0x19342ae87770f82 0x21428680090016)) (q (w 0x1b4003800313a6 0x19c07c40058002 0x21431b80d304fe 0x1c5c081400980da) (w 0x38c075816d0e52 0x240148001010a 0xbe431e826104c6 0x214002822f0b62))) (q (q (w 0x1b4003800313a6 0x3040654005801e 0x9fc1c5868f00fa 0x1ddc3e087cb139e) (w 0x1404d84a1004a 0x1b400389d3010a 0x1d54017810a800b 0x1d6c00080850ece)) (w 0x1d6c3b48771036a 0x1c4e98003000a 0x43806d010a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h55 h59 h61 h62 h76 h95 h96 h97 h104 h108 h112 h114 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4112,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3496⟩,⟨Z319,(R Z1229 u96 96),(R u110 Z2307 110),Z3735⟩,⟨Z557,(R u32 Z1411 32),Z2691,Z3904⟩,⟨(R u112 (R u80 Z818 80) 112),Z1769,Z2965,Z3994⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),Z2086,Z3559⟩,⟨Z350,Z1274,(R u63 Z2401 63),Z3793⟩,⟨Z626,(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z3094 u59 59) u64 64),Z4018⟩⟩,⟨⟨Z194,Z1141,(R u34 Z2125 34),Z3616⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2598,Z3835⟩,⟨Z656,(R u62 (R u32 Z1516 32) 62),Z2795,Z3947⟩,⟨Z950,Z1881,Z3319,Z4042⟩⟩,⟨⟨Z262,(R u32 Z1184 32),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3670⟩,⟨Z517,(R u95 Z1373 95),Z2654,Z3877⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2920,Z3969⟩,⟨(R u18 Z985 18),(R u34 Z1924 34),Z3432,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,Z2017,Z3510⟩,⟨Z330,Z1239,(R u112 (R u110 Z2356 110) 112),Z3756⟩,⟨Z575,Z1424,(R Z2697 u114 114),Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R u62 Z2977 62),Z3998⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2093,Z3575⟩,⟨Z366,Z1285,Z2511,Z3801⟩,⟨Z631,(R Z1498 u125 125),(R (R Z2752 u119 119) u125 125),(R Z3932 u76 76)⟩,⟨Z917,(R u98 Z1828 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4024⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1155 u31 31) u55 55),(R u110 (R u98 Z2160 98) 110),Z3620⟩,⟨(R u65 Z447 65),Z1343,(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨Z660,(R u127 (R u95 Z1594 95) 127),Z2871,Z3953⟩,⟨Z962,Z1892,Z3325,Z4047⟩⟩,⟨⟨Z302,Z1192,Z2226,Z3690⟩,⟨Z522,(R u95 Z1384 95),Z2664,Z3882⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1719 34),(R (R Z2933 u59 59) u61 61),Z3975⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3458,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1059,(R Z2032 u48 48),Z3528⟩,⟨Z336,Z1251,(R u110 Z2364 110),Z3771⟩,⟨(R Z590 u16 16),(R (R Z1445 u76 76) u96 96),(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,Z3001,Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2100,Z3589⟩,⟨(R u80 Z387 80),(R u18 Z1296 18),(R (R Z2537 u97 97) u114 114),Z3816⟩,⟨Z637,(R u32 Z1503 32),(R u62 Z2761 62),(R Z3937 u76 76)⟩,⟨Z926,Z1852,(R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64),Z4030⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1160 95),Z2183,Z3639⟩,⟨Z459,(R (R Z1363 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z671,(R u127 (R u95 Z1599 95) 127),(R (R Z2881 u55 55) u64 64),Z3958⟩,⟨Z967,(R Z1900 u97 97),Z3333,Z4054⟩⟩,⟨⟨Z308,(R u32 Z1200 32),Z2233,Z3706⟩,⟨Z529,Z1398,Z2671,Z3886⟩,⟨(R u95 (R u80 Z753 80) 95),(R u98 Z1739 98),Z2946,Z3979⟩,⟨(R u82 Z1010 82),Z1976,Z3464,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4130,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1070,Z2076,Z3540⟩,⟨Z344,Z1260,(R u63 Z2394 63),Z3786⟩,⟨Z621,Z1453,Z2732,(R Z3921 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1795 u97 97),Z3085,Z4012⟩⟩,⟨⟨Z158,Z1129,Z2109,Z3596⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z651,(R u32 Z1512 32),Z2769,Z3942⟩,⟨Z937,Z1874,(R (R u62 (R Z3203 u46 46) 62) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1169 95),(R Z2194 u59 59),Z3651⟩,⟨Z512,(R u95 Z1368 95),(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R u110 (R u80 Z701 80) 110),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3963⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z3341,Z4060⟩⟩,⟨⟨Z315,Z1215,(R (R Z2299 u46 46) u61 61),Z3719⟩,⟨Z536,Z1403,Z2680,Z3899⟩,⟨Z761,Z1752,(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨Z1025,(R Z1984 u55 55),Z3489,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1039,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3498⟩,⟨Z320,(R Z1230 u96 96),(R u110 Z2309 110),Z3738⟩,⟨Z558,(R u32 Z1412 32),Z2692,Z3906⟩,⟨(R (R u80 (R Z824 u76 76) 80) u96 96),Z1777,(R u62 Z2966 62),Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),Z2088,Z3560⟩,⟨Z351,Z1277,(R u63 Z2402 63),Z3794⟩,⟨Z627,(R (R Z1473 u31 31) u61 61),(R Z2749 u119 119),(R Z3928 u76 76)⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R (R Z3096 u59 59) u64 64),Z4020⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1151 u31 31) u55 55),(R Z2140 u46 46),Z3617⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),Z2610,Z3837⟩,⟨Z657,(R (R Z1549 u96 96) u126 126),(R (R Z2804 u114 114) u126 126),Z3949⟩,⟨Z952,Z1882,Z3321,Z4044⟩⟩,⟨⟨Z276,(R u32 Z1187 32),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3680⟩,⟨Z518,(R u95 Z1378 95),Z2655,Z3879⟩,⟨Z737,(R u34 (R u1 Z1666 1) 34),Z2921,Z3970⟩,⟨(R u18 Z986 18),(R u110 (R u98 Z1936 98) 110),Z3434,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,Z2021,Z3517⟩,⟨Z333,Z1242,(R u112 (R u110 Z2357 110) 112),Z3763⟩,⟨Z580,Z1429,(R Z2699 u114 114),Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,(R u62 Z2978 62),Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1095 18),Z2094,Z3577⟩,⟨(R Z378 u16 16),Z1288,Z2512,Z3803⟩,⟨Z632,Z1500,Z2753,(R Z3934 u76 76)⟩,⟨Z922,(R u98 Z1829 98),(R (R Z3121 u108 108) u123 123),Z4026⟩⟩,⟨⟨(R u1 Z212 1),Z1156,Z2170,Z3632⟩,⟨(R u65 Z449 65),Z1344,(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z663,(R u127 (R u95 Z1595 95) 127),Z2872,Z3955⟩,⟨Z963,Z1893,Z3327,Z4048⟩⟩,⟨⟨Z303,(R u32 Z1196 32),Z2227,Z3697⟩,⟨Z524,(R Z1391 u123 123),Z2665,Z3883⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 (R Z1729 u2 2) 34),(R (R Z2934 u59 59) u61 61),Z3976⟩,⟨(R u82 Z1000 82),Z1958,Z3460,Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4127,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1064,Z2064,Z3536⟩,⟨Z340,Z1254,(R u112 (R u110 Z2368 110) 112),Z3773⟩,⟨(R Z591 u16 16),(R (R Z1446 u76 76) u96 96),(R (R Z2722 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1791,(R (R Z3016 u114 114) u126 126),Z4009⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2102,Z3591⟩,⟨(R Z402 u104 104),(R u18 Z1299 18),(R (R Z2538 u97 97) u114 114),Z3823⟩,⟨Z638,(R u62 (R u32 Z1504 32) 62),(R u62 Z2762 62),(R Z3938 u76 76)⟩,⟨Z934,Z1854,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4031⟩⟩,⟨⟨(R u65 Z232 65),Z1161,Z2185,Z3641⟩,⟨Z460,(R (R Z1364 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨(R (R Z694 u16 16) u46 46),(R (R u95 Z1600 95) u96 96),(R (R Z2883 u55 55) u64 64),Z3959⟩,⟨Z970,(R Z1901 u97 97),Z3335,Z4055⟩⟩,⟨⟨Z309,(R u32 Z1202 32),Z2243,Z3708⟩,⟨Z530,(R u32 Z1399 32),Z2673,(R Z3895 u76 76)⟩,⟨(R u80 Z755 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2948,Z3981⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),Z3465,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4131,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1074,Z2077,Z3543⟩,⟨Z345,Z1265,(R u63 Z2396 63),Z3787⟩,⟨Z622,Z1455,Z2736,(R Z3922 u76 76)⟩,⟨(R u82 Z901 82),(R Z1796 u97 97),Z3087,Z4013⟩⟩,⟨⟨Z159,Z1130,(R Z2112 u97 97),Z3613⟩,⟨(R u1 Z420 1),Z1311,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z652,(R u62 (R u32 Z1513 32) 62),Z2776,Z3943⟩,⟨Z938,Z1875,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1172 95),(R Z2195 u59 59),Z3665⟩,⟨Z513,Z1369,Z2647,Z3874⟩,⟨(R u110 (R u80 Z712 80) 110),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3964⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),Z3385,Z4061⟩⟩,⟨⟨Z316,Z1218,(R (R Z2300 u46 46) u61 61),Z3722⟩,⟨Z551,Z1404,Z2681,Z3900⟩,⟨(R u80 Z805 80),Z1763,(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z1027,Z1997,Z3491,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4116,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,(R (R Z2010 u111 111) u119 119),Z3501⟩,⟨Z323,Z1235,(R u110 Z2311 110),Z3739⟩,⟨(R Z559 u76 76),(R u32 Z1413 32),Z2693,Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R u62 Z2971 62),Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),Z2089,Z3564⟩,⟨Z353,Z1280,Z2488,Z3799⟩,⟨Z628,(R u95 Z1484 95),(R (R Z2750 u119 119) u125 125),(R Z3929 u76 76)⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4022⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1153 u31 31) u55 55),(R u110 (R u98 Z2148 98) 110),Z3618⟩,⟨(R u65 Z443 65),Z1337,(R (R Z2615 u55 55) u59 59),Z3839⟩,⟨Z658,(R (R Z1550 u96 96) u126 126),(R (R Z2805 u114 114) u126 126),Z3950⟩,⟨Z953,Z1886,Z3323,Z4045⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1190 32),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3684⟩,⟨Z519,(R u95 Z1379 95),Z2656,Z3880⟩,⟨Z739,(R u34 (R u1 Z1668 1) 34),Z2922,Z3971⟩,⟨Z995,(R u98 Z1937 98),Z3445,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4121,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,Z2027,Z3521⟩,⟨Z334,Z1247,(R u112 (R u110 Z2359 110) 112),Z3765⟩,⟨(R Z586 u16 16),(R (R Z1441 u76 76) u96 96),Z2700,Z3914⟩,⟨(R u82 (R u65 Z859 65) 82),Z1782,Z2994,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1100,Z2096,Z3578⟩,⟨(R Z379 u16 16),(R u18 Z1290 18),Z2513,Z3806⟩,⟨Z633,(R u32 Z1501 32),(R u62 Z2755 62),(R Z3935 u76 76)⟩,⟨Z924,(R u98 Z1841 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4028⟩⟩,⟨⟨(R u1 Z213 1),(R u95 Z1157 95),Z2172,Z3633⟩,⟨(R u65 Z450 65),Z1349,Z2623,Z3859⟩,⟨Z664,(R u127 (R u95 Z1597 95) 127),Z2875,Z3956⟩,⟨Z964,Z1894,Z3328,Z4051⟩⟩,⟨⟨Z305,(R u32 Z1197 32),Z2231,Z3703⟩,⟨Z525,Z1394,Z2666,Z3884⟩,⟨(R Z750 u31 31),(R u98 Z1735 98),(R (R Z2935 u59 59) u61 61),Z3977⟩,⟨(R u82 Z1007 82),Z1959,Z3462,Z4095⟩⟩⟩,⟨⟨⟨⟨Z88,Z4128,Z88,Z88⟩,Z1065,Z2065,Z3538⟩,⟨Z341,Z1256,(R u112 (R u110 Z2370 110) 112),Z3774⟩,⟨Z618,Z1447,(R (R Z2724 u55 55) u61 61),(R Z3919 u76 76)⟩,⟨(R u18 Z890 18),Z1792,(R (R Z3017 u114 114) u126 126),Z4010⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,(R u82 Z1120 82),Z2103,Z3594⟩,⟨Z406,(R u18 Z1303 18),(R (R Z2539 u97 97) u114 114),Z3826⟩,⟨Z643,(R u62 Z1507 62),(R u62 Z2767 62),Z3940⟩,⟨Z935,Z1866,(R (R u62 (R (R Z3200 u46 46) u61 61) 62) u64 64),Z4032⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1163 95),(R Z2191 u59 59),Z3644⟩,⟨Z471,(R (R Z1366 u31 31) u59 59),(R Z2643 u119 119),Z3866⟩,⟨(R (R Z695 u16 16) u46 46),(R u32 Z1617 32),(R (R Z2884 u55 55) u64 64),Z3961⟩,⟨(R u18 Z971 18),(R Z1903 u97 97),Z3337,Z4057⟩⟩,⟨⟨Z310,Z1205,Z2276,Z3716⟩,⟨Z531,(R u32 Z1400 32),Z2678,Z3896⟩,⟨(R u95 (R u80 Z756 80) 95),Z1746,Z2958,Z3982⟩,⟨(R u82 Z1012 82),(R Z1982 u55 55),Z3467,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4141,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2080,Z3546⟩,⟨Z346,Z1268,(R u63 Z2398 63),Z3789⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),Z2745,(R Z3923 u76 76)⟩,⟨(R u82 Z902 82),Z1799,(R (R Z3092 u59 59) u64 64),Z4014⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1132,(R Z2115 u97 97),Z3614⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨Z653,(R u32 Z1514 32),Z2782,Z3944⟩,⟨Z940,Z1877,Z3317,Z4039⟩⟩,⟨⟨Z244,(R Z1178 u119 119),(R Z2196 u59 59),Z3666⟩,⟨Z515,Z1370,Z2652,Z3875⟩,⟨(R u110 (R u80 Z713 80) 110),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2911 u104 104) u128 128),Z3965⟩,⟨(R u18 Z982 18),(R u34 Z1912 34),Z3395,Z4062⟩⟩,⟨⟨Z317,Z1224,(R (R Z2301 u46 46) u61 61),Z3724⟩,⟨Z554,(R u32 Z1406 32),Z2682,Z3901⟩,⟨(R u112 (R u80 Z807 80) 112),Z1766,(R Z2962 u123 123),Z3986⟩,⟨Z1032,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3493,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,Z2014,Z3505⟩,⟨Z329,Z1236,(R (R Z2328 u111 111) u125 125),Z3741⟩,⟨(R Z560 u76 76),Z1414,(R Z2696 u114 114),Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,(R u62 Z2972 62),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2091,Z3572⟩,⟨Z357,Z1282,Z2499,Z3800⟩,⟨Z630,(R u95 Z1487 95),(R Z2751 u125 125),(R Z3930 u76 76)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1815 34),(R (R Z3119 u123 123) u128 128),Z4023⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3619⟩,⟨(R u65 Z446 65),Z1341,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z659,(R u127 (R u95 Z1592 95) 127),Z2859,Z3951⟩,⟨Z961,Z1888,Z3324,Z4046⟩⟩,⟨⟨Z300,(R u32 Z1191 32),(R (R Z2222 u111 111) u123 123),Z3686⟩,⟨Z521,Z1381,Z2657,Z3881⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 (R u1 Z1669 1) 34),Z2932,Z3973⟩,⟨(R u82 Z997 82),(R u110 (R u98 Z1948 98) 110),Z3452,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,Z2030,Z3524⟩,⟨Z335,Z1248,(R u110 Z2362 110),Z3769⟩,⟨(R Z588 u16 16),(R (R Z1443 u76 76) u96 96),Z2710,Z3915⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,Z2995,Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),Z2097,Z3579⟩,⟨(R u80 Z384 80),(R u18 Z1293 18),Z2525,Z3813⟩,⟨Z634,(R u32 Z1502 32),Z2757,(R Z3936 u76 76)⟩,⟨Z925,(R (R Z1850 u104 104) u108 108),(R u62 Z3195 62),Z4029⟩⟩,⟨⟨(R u65 Z226 65),Z1158,Z2177,Z3635⟩,⟨(R u65 Z452 65),Z1355,Z2630,Z3860⟩,⟨Z665,(R u127 (R u95 Z1598 95) 127),(R (R Z2880 u55 55) u64 64),Z3957⟩,⟨Z966,Z1898,Z3331,Z4053⟩⟩,⟨⟨Z306,(R u32 Z1199 32),Z2232,Z3704⟩,⟨Z528,(R u32 Z1395 32),Z2670,Z3885⟩,⟨(R u80 Z752 80),(R u98 Z1736 98),(R (R Z2938 u59 59) u61 61),Z3978⟩,⟨(R u82 Z1009 82),Z1971,Z3463,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4129,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1069,Z2070,Z3539⟩,⟨Z342,Z1259,(R (R u110 Z2380 110) u126 126),Z3784⟩,⟨Z620,Z1452,(R (R Z2726 u55 55) u61 61),(R Z3920 u76 76)⟩,⟨(R u18 Z891 18),(R Z1794 u97 97),Z3071,Z4011⟩⟩,⟨⟨⟨Z146,Z4165,Z146,Z146⟩,(R u82 Z1121 82),Z2106,Z3595⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨Z650,(R u62 Z1510 62),(R u62 Z2768 62),Z3941⟩,⟨Z936,Z1867,(R (R u62 (R (R Z3201 u46 46) u61 61) 62) u64 64),Z4034⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1166 95),(R Z2193 u59 59),Z3649⟩,⟨Z472,(R (R Z1367 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨(R (R Z697 u16 16) u46 46),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3962⟩,⟨(R u18 Z972 18),Z1905,Z3339,Z4059⟩⟩,⟨⟨Z314,Z1212,(R (R Z2297 u46 46) u61 61),Z3718⟩,⟨Z532,(R u32 Z1401 32),Z2679,Z3897⟩,⟨(R u95 (R u80 Z758 80) 95),Z1751,(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z1023,(R Z1983 u55 55),Z3488,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4145,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2083,Z3553⟩,⟨Z347,Z1271,(R u63 Z2399 63),Z3792⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R (R Z3093 u59 59) u64 64),Z4017⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1135,(R u34 Z2119 34),Z3615⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2594,Z3833⟩,⟨Z654,(R u62 (R u32 Z1515 32) 62),Z2783,Z3945⟩,⟨Z941,Z1880,Z3318,Z4040⟩⟩,⟨⟨Z261,Z1182,Z2211,Z3668⟩,⟨Z516,(R u95 Z1372 95),Z2653,Z3876⟩,⟨Z724,(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2912,Z3967⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),Z3424,Z4063⟩⟩,⟨⟨Z318,Z1227,(R Z2302 u61 61),Z3733⟩,⟨Z556,(R u32 Z1407 32),Z2690,Z3902⟩,⟨(R u112 (R u80 Z812 80) 112),Z1768,(R (R Z2964 u123 123) u125 125),Z3993⟩,⟨Z1037,(R (R Z2006 u104 104) u111 111),Z3495,Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
