import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2573428 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906218155) (lf 14564384979) (lf 3309867)) (node (lf 113811198713999) (lf 1499191) (lf 794719) (lf 133051376877596)) (node (lf 119309428007061) (lf 811075) (lf 130307900334251) (lf 16912449603)) (node (lf 417827) (lf 114912858300615) (lf 2040039) (lf 417827))) (node (node (lf 11208302727) (lf 792729753094504590) (lf 123709622509769) (lf 3260771)) (node (lf 6493974569610265067656) (lf 66524279136297) (lf 123709823778976) (lf 15436374118)) (node (lf 10537361547) (lf 127008023109831) (lf 16980484269) (lf 15033213024)) (node (lf 56628540203047) (lf 114912858316945) (lf 16712114361) (lf 56628540203047))) (node (node (lf 1812062219) (lf 1450157) (lf 14832722075) (lf 113259361976336)) (node (lf 12013756563) (lf 67624059232307) (lf 61029808136231) (lf 126455514972206)) (node (lf 2214780943) (lf 14564270217) (lf 15570960560) (lf 136355683172466)) (node (lf 11879653543) (lf 63227757764691) (lf 4722929499900524331068) (lf 11879653543))) (node (node (lf 918828891648401546) (lf 133603213631667) (lf 16980386013) (lf 123155503644696)) (node (lf 47832446984211) (lf 68723570860077) (lf 13282128667113555558440) (lf 12482797626)) (node (lf 53328528777241) (lf 15906480331) (lf 68727597867123) (lf 53328528777241)) (node (lf 129204361732267) (lf 14832804051) (lf 778303) (lf 129204361732267)))) (node (node (node (lf 1204363) (lf 1433647) (lf 972895731106496662) (lf 3309881)) (node (lf 927820697673220230) (lf 279253966913945622) (lf 1843297) (lf 11678277678)) (node (lf 7969822186296669536392) (lf 1745101) (lf 129758144315562) (lf 126457662455886)) (node (lf 1466531) (lf 114363102478534) (lf 1990871) (lf 1466531))) (node (node (lf 13355835527) (lf 1450033) (lf 136903762043033) (lf 3244397)) (node (lf 7674638256168252850312) (lf 101717107974297) (lf 63229100089443) (lf 16241680498)) (node (lf 837755303000948874) (lf 1035941177416278150) (lf 7449960527) (lf 136354475212896)) (node (lf 127005338443943) (lf 15101206735) (lf 136905641238745) (lf 127005338443943))) (node (node (lf 9597722763) (lf 11879653521) (lf 14765670554) (lf 128652524994576)) (node (lf 10182981059645553156114) (lf 67623924949019) (lf 495452590436827174) (lf 138550143057966)) (node (lf 423372451980984342) (lf 129206509478091) (lf 549502933931933746) (lf 423372451980984342)) (node (lf 12416589993) (lf 16309199059) (lf 16980541676) (lf 12416589993))) (node (node (lf 1140973575) (lf 8929043885775664726162) (lf 16980353229) (lf 136349643374616)) (node (lf 118207768879251) (lf 4228309039) (lf 15638257833) (lf 12483076154)) (node (lf 10805813401) (lf 15906611405) (lf 139104933028083) (lf 10805813401)) (node (lf 129204361715851) (lf 16443449557) (lf 8658034785) (lf 129204361715851)))) (node (node (node (lf 1105927) (lf 4058562945784431853582) (lf 66526963769431) (lf 3227973)) (node (lf 97316511015053) (lf 12416639155) (lf 4722803383716721328160) (lf 12483584058)) (node (lf 1946378259) (lf 56630687948871) (lf 68726792233005) (lf 138552290541646)) (node (lf 1482915) (lf 113813011087502) (lf 1761463) (lf 1482915))) (node (node (lf 7305658333200028598407) (lf 11879702701) (lf 136904298930377) (lf 3187075)) (node (lf 3422773267) (lf 101717107875993) (lf 128658297348258) (lf 16912769148)) (node (lf 121506840682651) (lf 7047028807) (lf 7449731119) (lf 16241279077)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 8389615675) (lf 6715398561535624495238))) (node (node (lf 10403045515) (lf 32439284424723) (lf 1810525) (lf 85772107743256)) (node (lf 954848893111279762) (lf 4501284809600976371738) (lf 15638257831) (lf 117659958689846)) (node (lf 1318945) (lf 129206509461643) (lf 16443662547) (lf 1318945)) (node (lf 1400875) (lf 16309182611) (lf 1056879) (lf 1400875))) (node (node (lf 3154239499) (lf 7852204085) (lf 123709890928797) (lf 95667980976156)) (node (lf 118209782145159) (lf 12349472928) (lf 1117020816129196200) (lf 136351925076026)) (node (lf 15100813469) (lf 61028331806791) (lf 139104933028053) (lf 15100813469)) (node (lf 8633859947400709554314) (lf 1761367) (lf 3326211) (lf 8633859947400709554314)))) (node (node (node (lf 4764917767) (lf 97318524510351) (lf 66526963769417) (lf 3162439)) (node (lf 97316510998665) (lf 12282290327) (lf 123709890896033) (lf 14362632278)) (node (lf 3959644171) (lf 127007486189767) (lf 15906726061) (lf 128657222615126)) (node (lf 98967590600866) (lf 53331750412305) (lf 576527280542384216) (lf 98967590600866))) (node (node (lf 92919001391241) (lf 11879702673) (lf 9150593986187843240136) (lf 10939924496)) (node (lf 12013707411) (lf 16711622825) (lf 860261) (lf 113261375242286)) (node (lf 990879889489084556) (lf 13490512009) (lf 15638077617) (lf 138553901154406)) (node (lf 3825541159) (lf 14027399313) (lf 2072701) (lf 3825541159))) (node (node (lf 13624369291) (lf 102816619602099) (lf 53332555702301) (lf 100065759117336)) (node (lf 3691192343) (lf 12550815898) (lf 15503777959) (lf 128655075131446)) (node (lf 2214797329) (lf 6241787981) (lf 16309313715) (lf 2214797329)) (node (lf 58827831894059) (lf 6241820755) (lf 1007711) (lf 58827831894059))) (node (node (lf 96216999387275) (lf 12416622741) (lf 139103053717661) (lf 117658213859356)) (node (lf 3246879176145877778452) (lf 12349472928) (lf 4501501009324950700074) (lf 15033172035)) (node (lf 15100813457) (lf 3468348217263261270030) (lf 1135043461982863572) (lf 15100813457)) (node (lf 4094042157) (lf 423386749323591702) (lf 3195173) (lf 4094042157))))) (node (node (node (node (lf 1138823) (lf 11879686285) (lf 14564384967) (lf 3309875)) (node (lf 113811198697611) (lf 31339772796951) (lf 6376054863) (lf 136349911810076)) (node (lf 6789122479188201341064) (lf 11953940565911115726914) (lf 130307900137643) (lf 117661569302606)) (node (lf 811043) (lf 114912858300559) (lf 2040023) (lf 811043))) (node (node (lf 13355786375) (lf 96768768688270) (lf 136904298930391) (lf 3342691)) (node (lf 7674566190327676371080) (lf 66524279136281) (lf 123709555343520) (lf 15704342563)) (node (lf 12550643867) (lf 118211393151111) (lf 139104127393965) (lf 126458870415456)) (node (lf 88859811084653856798556166) (lf 123709085573321) (lf 16712016089) (lf 88859811084653856798556166))) (node (node (lf 2885804043) (lf 11879686289) (lf 14161633435) (lf 117657408552976)) (node (lf 14161240211) (lf 33539064422427) (lf 495453140528414790) (lf 128654538260526)) (node (lf 1812127759) (lf 15638012041) (lf 129757943038128) (lf 138554706460786)) (node (lf 12416524455) (lf 12470386349580669698066) (lf 4612235521360850026556) (lf 12416524455))) (node (node (lf 918828892453707914) (lf 133603213598867) (lf 15101304989) (lf 126454038577176)) (node (lf 3691175943) (lf 68723570860061) (lf 13282196222757233557544) (lf 113262180548666)) (node (lf 53328528777233) (lf 14832771277) (lf 68727597867093) (lf 53328528777233)) (node (lf 129205167038635) (lf 16443416787) (lf 576527829895462974) (lf 129205167038635)))) (node (node (node (lf 1335435) (lf 61026049810471) (lf 1777753) (lf 3350935)) (node (lf 927837190414786698) (lf 279253966913847318) (lf 4722803383716721393744) (lf 12214255651)) (node (lf 7969822190145161576584) (lf 14228750536) (lf 129207784521898) (lf 128656685744206)) (node (lf 1859747) (lf 936862535504150670) (lf 1990839) (lf 1859747))) (node (node (lf 11208417415) (lf 26941189365777) (lf 136904298930389) (lf 3285391)) (node (lf 7674638256168252833928) (lf 12416639145) (lf 106993846205060452603936802) (lf 16643981347)) (node (lf 1286173) (lf 1035945575462789254) (lf 7449960495) (lf 138553498501216)) (node (lf 100617059360903) (lf 123709085573265) (lf 1121530463204868280) (lf 100617059360903))) (node (node (lf 10403029131) (lf 1450129) (lf 14765605018) (lf 133050571571216)) (node (lf 86321931657363) (lf 4501284810151336230954) (lf 15638257891) (lf 102266795671606)) (node (lf 423372451980984334) (lf 15772262603) (lf 549502933931802674) (lf 423372451980984334)) (node (lf 15637815465) (lf 14295916691) (lf 16980541660) (lf 15637815465))) (node (node (lf 3154255887) (lf 1482805) (lf 14832738461) (lf 138548666662936)) (node (lf 100615582834823) (lf 516151) (lf 16712016073) (lf 126456320278586)) (node (lf 123705863938201) (lf 15906480269) (lf 139104664576213) (lf 123705863938201)) (node (lf 129205167022219) (lf 14564368533) (lf 3162371) (lf 129205167022219)))) (node (node (node (lf 1543626759) (lf 4058562945784431820814) (lf 53332287348761) (lf 3260741)) (node (lf 97317584773263) (lf 101717107859607) (lf 4722803383716452892704) (lf 13825064995)) (node (lf 1946378251) (lf 56630687883271) (lf 13429720636300764741676) (lf 123159664394326)) (node (lf 1417385) (lf 1712209) (lf 1117025763931635894) (lf 1417385))) (node (node (lf 84122371432583) (lf 11879702697) (lf 123709622395033) (lf 3219847)) (node (lf 5570256915) (lf 12416622745) (lf 133056343859362) (lf 100067235512366)) (node (lf 720662262378037388) (lf 14027399367) (lf 15906709713) (lf 128658296356966)) (node (lf 8486322024707362447522) (lf 14027432081) (lf 8255332459) (lf 8486322024707362447522))) (node (node (lf 11476787339) (lf 63225878470707) (lf 68725987057749) (lf 10200834072)) (node (lf 954862087250813074) (lf 102816351084699) (lf 128108608413863) (lf 123157516910646)) (node (lf 2214830105) (lf 15772246155) (lf 16443662515) (lf 2214830105)) (node (lf 32438747504683) (lf 1089988771796639890) (lf 1056863) (lf 32438747504683))) (node (node (lf 3154239495) (lf 12416622771) (lf 139103322218701) (lf 100066027552796)) (node (lf 819738705199775878) (lf 1507504) (lf 1925227) (lf 138550948364346)) (node (lf 10805780625) (lf 44535523106831) (lf 139104933028021) (lf 10805780625)) (node (lf 8633913990596238000266) (lf 48934106587207) (lf 3350935) (lf 8633913990596238000266)))) (node (node (node (lf 4765048839) (lf 97318524477583) (lf 66526963769369) (lf 3162451)) (node (lf 97317584773261) (lf 828762948696850582) (lf 123709622460577) (lf 15033172003)) (node (lf 102814874558611) (lf 113812943986823) (lf 139104127639757) (lf 133055269191766)) (node (lf 1368103) (lf 53331750395921) (lf 576527280542384184) (lf 1368103))) (node (node (lf 110511187435657) (lf 1450159) (lf 9150562459341049888920) (lf 95667175669776)) (node (lf 14161191059) (lf 16711622809) (lf 893029) (lf 117659421818926)) (node (lf 990878240020267148) (lf 14564335817) (lf 15839592656) (lf 133056611369066)) (node (lf 7046766631) (lf 15101206673) (lf 4722929499901061333084) (lf 7046766631))) (node (node (lf 13624500363) (lf 102816485367955) (lf 68725987057693) (lf 102264782405656)) (node (lf 5838675991) (lf 12550750362) (lf 1044962122311188646) (lf 133053121708086)) (node (lf 6509830169) (lf 7315628109) (lf 16309182643) (lf 6509830169)) (node (lf 58827026554891) (lf 7852433491) (lf 1007679) (lf 58827026554891))) (node (node (lf 113809185431691) (lf 16443187381) (lf 139103053652125) (lf 123155772080156)) (node (lf 84122774184073) (lf 581699) (lf 4501501009324950503466) (lf 15435874371)) (node (lf 1008894837687255184) (lf 4058707078566841499662) (lf 1135043461982863540) (lf 1008894837687255184)) (node (lf 7315365933) (lf 423386749323493398) (lf 3309861) (lf 7315365933))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 14430134471) (lf 3211577)) (node (lf 113811198697607) (lf 30239992635415) (lf 778327) (lf 138548935098396)) (node (lf 7969714099905612644488) (lf 1679561) (lf 129758144512202) (lf 123159127523406)) (node (lf 1368227) (lf 114912858267791) (lf 2039991) (lf 1368227))) (node (node (lf 10134610055) (lf 96768768655502) (lf 123709622509721) (lf 3211625)) (node (lf 7674638247921714299016) (lf 11511308765289616048152) (lf 1013430876934635680) (lf 15704809578)) (node (lf 12550627475) (lf 127007486173319) (lf 1135037413930401964) (lf 128657893703776)) (node (lf 100617059377319) (lf 14027448521) (lf 16712016057) (lf 100617059377319))) (node (node (lf 5033287691) (lf 11879653521) (lf 14765670602) (lf 123154966773776)) (node (lf 14161436819) (lf 32439015923739) (lf 495453140528414758) (lf 133052584837166)) (node (lf 279240770828025870) (lf 1663051) (lf 1990771) (lf 138555109113976)) (node (lf 11342766217) (lf 12470512450370236071954) (lf 139104664527069) (lf 11342766217))) (node (node (lf 1171471) (lf 6863008549520194945170) (lf 16980353237) (lf 128653061865496)) (node (lf 5838921751) (lf 4228341815) (lf 16712016103) (lf 117660227125306)) (node (lf 53328528744465) (lf 15906513101) (lf 68727597867061) (lf 53328528744465)) (node (lf 102816082649227) (lf 14295916693) (lf 8658067577) (lf 102816082649227)))) (node (node (node (lf 1335443) (lf 61026049777679) (lf 53332287348821) (lf 3178821)) (node (lf 927837190414786694) (lf 279253416822489110) (lf 3579091739248066953248) (lf 12215148598)) (node (lf 7969822190145161560200) (lf 1630279) (lf 1941613) (lf 133054732320846)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 1892567) (lf 10773348927599370633250))) (node (node (lf 13355901063) (lf 11879702701) (lf 123709622493337) (lf 3277173)) (node (lf 1812127763) (lf 12416639129) (lf 106994141370980030466244642) (lf 16644333688)) (node (lf 3394471143134332141588) (lf 1646665) (lf 7449927759) (lf 15435874405)) (node (lf 127005875364007) (lf 14027448465) (lf 8389615731) (lf 127005875364007))) (node (node (lf 11476770955) (lf 1466419) (lf 120960373571738) (lf 136349106503696)) (node (lf 99516339658901) (lf 4501284810151336230938) (lf 128108608643271) (lf 12214362166)) (node (lf 423372451980951566) (lf 15772278987) (lf 549502383035138098) (lf 423372451980951566)) (node (lf 15637881001) (lf 16309215443) (lf 16980476124) (lf 15637881001))) (node (node (lf 5301739535) (lf 3825639475) (lf 16980353181) (lf 10469269532)) (node (lf 118207768879239) (lf 516143) (lf 16712016041) (lf 128655343566906)) (node (lf 10805813393) (lf 8707854109071898132620) (lf 139104664576181) (lf 10805813393)) (node (lf 6862972516324592599178) (lf 16443482325) (lf 3187075) (lf 6862972516324592599178)))) (node (node (node (lf 2617368583) (lf 4058562945234340462606) (lf 66526426882073) (lf 3293509)) (node (lf 114909770817679) (lf 12416639143) (lf 123709890961617) (lf 13825761358)) (node (lf 3959660571) (lf 98530627489893313900199942) (lf 16980484331) (lf 14362124374)) (node (lf 1482921) (lf 53331750412365) (lf 2039929) (lf 1482921))) (node (node (lf 110510650499207) (lf 97318524493969) (lf 136904298930329) (lf 83572547584016)) (node (lf 5570453523) (lf 16711622837) (lf 133056612294818) (lf 102266258800686)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 15906709681) (lf 133056342933606)) (node (lf 8486285992611741450374) (lf 15101206729) (lf 8255332411) (lf 8486285992611741450374))) (node (node (lf 13624270987) (lf 63225610002451) (lf 53332555767837) (lf 10939990040)) (node (lf 954862087519248530) (lf 102816283967642) (lf 15504007367) (lf 12214640694)) (node (lf 2214830097) (lf 1053955576194228362) (lf 134706483585203) (lf 2214830097)) (node (lf 58827026571307) (lf 1744981) (lf 1056831) (lf 58827026571307))) (node (node (lf 5301723143) (lf 12148170901) (lf 123709890863261) (lf 102265050841116)) (node (lf 963870385950048390) (lf 1507488) (lf 61030211084331) (lf 13825065027)) (node (lf 123705863905425) (lf 61028197523471) (lf 136905641074869) (lf 123705863905425)) (node (lf 3288703019) (lf 48934106488855) (lf 3178773) (lf 3288703019)))) (node (node (node (lf 9597689991) (lf 96218744414351) (lf 123709622509781) (lf 3342675)) (node (lf 114910844559501) (lf 1515577) (lf 123709823844560) (lf 15033720928)) (node (lf 10537361555) (lf 118210990497927) (lf 139104127639725) (lf 136353804124246)) (node (lf 30239724216359) (lf 123709085573325) (lf 576527280542253112) (lf 30239724216359))) (node (node (lf 900812294115631238) (lf 11879702673) (lf 14832787659) (lf 100065222246416)) (node (lf 10403111059) (lf 9150418326558640242840) (lf 958565) (lf 123156980039726)) (node (lf 990879889489035404) (lf 15638077641) (lf 15839592624) (lf 136355146301546)) (node (lf 3825606697) (lf 8265082710607389065360) (lf 4722929499901061333052) (lf 3825606697))) (node (node (lf 95118293082253) (lf 133603213615283) (lf 15101305045) (lf 113259898847256)) (node (lf 47832447000599) (lf 102816283967642) (lf 1908841) (lf 136351656640566)) (node (lf 6509830161) (lf 14027432139) (lf 1099011914909499570) (lf 6509830161)) (node (lf 90068884532266470469812234) (lf 6241853525) (lf 909407) (lf 90068884532266470469812234))) (node (node (lf 96216999387271) (lf 16443154581) (lf 6510338135) (lf 126454307012636)) (node (lf 101715094462613) (lf 614467) (lf 4501501008774590709802) (lf 15704342595)) (node (lf 319523) (lf 4058707078566841466894) (lf 1117027414004367540) (lf 319523)) (node (lf 11879686315) (lf 423386199232135190) (lf 3326245) (lf 11879686315))))) (node (node (node (node (lf 1335431) (lf 15906218125) (lf 14430134423) (lf 3277113)) (node (lf 783705509597364358) (lf 279253966913945638) (lf 778319) (lf 11677319203)) (node (lf 7969822190145161576596) (lf 1745097) (lf 129758144512170) (lf 13825253454)) (node (lf 1400995) (lf 113813078204559) (lf 1990887) (lf 1400995))) (node (node (lf 11208351879) (lf 96218677297294) (lf 119311441666201) (lf 3309929)) (node (lf 7674638256168252850316) (lf 12416639157) (lf 1859683) (lf 16241279011)) (node (lf 12550627467) (lf 963883583378350214) (lf 7449960551) (lf 133055940280416)) (node (lf 96218610196615) (lf 114912858284177) (lf 16711884985) (lf 96218610196615))) (node (node (lf 2885902347) (lf 1450153) (lf 120960373571738) (lf 126453501706256)) (node (lf 1220629) (lf 67623924949035) (lf 495453140528185382) (lf 136351119769646)) (node (lf 423355958903881742) (lf 13893214411) (lf 549502933931933778) (lf 423355958903881742)) (node (lf 15637749927) (lf 14430150867) (lf 139104597410012) (lf 15637749927))) (node (node (lf 1140973579) (lf 8929061901273753084066) (lf 14832803997) (lf 133051108442136)) (node (lf 100615582834835) (lf 516155) (lf 15638257865) (lf 123157785346106)) (node (lf 88521223381137) (lf 14027432077) (lf 112434676543674628493180980) (lf 88521223381137)) (node (lf 129205167055019) (lf 14832836821) (lf 8658067553) (lf 129205167055019)))) (node (node (node (lf 89070240874630) (lf 4058562945784431853606) (lf 53332287348809) (lf 3195205)) (node (lf 1187857) (lf 101717107957927) (lf 4722803383716721393696) (lf 12482723875)) (node (lf 1269787) (lf 47834058006599) (lf 68726792478797) (lf 136353267253326)) (node (lf 1384611) (lf 114363102445710) (lf 1892535) (lf 1384611))) (node (node (lf 13356032135) (lf 97318524526737) (lf 136903762026649) (lf 3252619)) (node (lf 5570224147) (lf 16711622839) (lf 133606435250403) (lf 16912449571)) (node (lf 88521223397517) (lf 5436416071) (lf 7449927727) (lf 15704342629)) (node (lf 127005338427527) (lf 15101206733) (lf 8389615723) (lf 127005338427527))) (node (node (lf 13624254603) (lf 32439284441139) (lf 14094516378) (lf 138548129792016)) (node (lf 117108525703317) (lf 4501284810151336165402) (lf 15638257863) (lf 113261912113206)) (node (lf 423372451578298382) (lf 13893197963) (lf 16443662563) (lf 423372451578298382)) (node (lf 15637749897) (lf 14430134419) (lf 1056891) (lf 15637749897))) (node (node (lf 43433863553039) (lf 4094107701) (lf 139103322218709) (lf 10940022812)) (node (lf 118209782145171) (lf 12416589985) (lf 15638012073) (lf 133053390143546)) (node (lf 123705863938193) (lf 1695823) (lf 134706483601589) (lf 123705863938193)) (node (lf 8633913991695816810658) (lf 14832803989) (lf 3293443) (lf 8633913991695816810658)))) (node (node (node (lf 4764852231) (lf 97318524510375) (lf 66526963769429) (lf 3342661)) (node (lf 114910844559503) (lf 12282388647) (lf 123709890961569) (lf 14362001443)) (node (lf 3959644179) (lf 118211393167559) (lf 15906726093) (lf 126458199326806)) (node (lf 1482925) (lf 53331750412361) (lf 66528306077785) (lf 1482925))) (node (node (lf 110511187370119) (lf 11879702697) (lf 136903761928345) (lf 85771570872336)) (node (lf 10403094675) (lf 12416524441) (lf 827491) (lf 11677491246)) (node (lf 990879889489084564) (lf 15638012103) (lf 15906513073) (lf 136354877866086)) (node (lf 8486322021408760414342) (lf 123709085524113) (lf 8255266875) (lf 8486322021408760414342))) (node (node (lf 11476885643) (lf 92487031319405306755432466) (lf 68725987057741) (lf 95667712540696)) (node (lf 1237015) (lf 12550815914) (lf 15504007335) (lf 126456051843126)) (node (lf 6509830173) (lf 6241755211) (lf 16309313747) (lf 6509830173)) (node (lf 32438747488267) (lf 5973385299) (lf 1007727) (lf 32438747488267))) (node (node (lf 5301985295) (lf 16443154611) (lf 139103322218653) (lf 113260167282716)) (node (lf 1253401) (lf 1441952) (lf 4501501009324950700106) (lf 14362001475)) (node (lf 15100813465) (lf 4058707078566841499718) (lf 139104664330421) (lf 15100813465)) (node (lf 4094009387) (lf 423386749323591750) (lf 3178789) (lf 4094009387)))) (node (node (node (lf 10134560903) (lf 96768768688294) (lf 119311441764505) (lf 3318163)) (node (lf 114910844690577) (lf 66524279136309) (lf 123709823844512) (lf 15435874339)) (node (lf 102814874558603) (lf 127007083520135) (lf 16980484301) (lf 138552827412566)) (node (lf 56628540153895) (lf 14027448525) (lf 576527279736946744) (lf 56628540153895))) (node (node (lf 900812294652502150) (lf 11879686289) (lf 14832787611) (lf 102264245534736)) (node (lf 12013723795) (lf 1531963) (lf 1892455) (lf 11677769774)) (node (lf 2214813711) (lf 15638143177) (lf 15839396016) (lf 138554169589866)) (node (lf 7046897705) (lf 1728595) (lf 4722929499901061201980) (lf 7046897705))) (node (node (lf 774704907479523466) (lf 102816619585683) (lf 15101305037) (lf 117657945423896)) (node (lf 3691175955) (lf 68723570860085) (lf 66527500754985) (lf 138550679928886)) (node (lf 18143888220177) (lf 14832738507) (lf 2007157) (lf 18143888220177)) (node (lf 102816082665643) (lf 14564368595) (lf 909375) (lf 102816082665643))) (node (node (lf 113809185431687) (lf 1098979476296319124) (lf 6510338127) (lf 128653330300956)) (node (lf 101715094446217) (lf 680003) (lf 130307900334283) (lf 16241279043)) (node (lf 352291) (lf 4058707078016750108686) (lf 2040051) (lf 352291)) (node (lf 11611234445) (lf 119311441748167) (lf 3309863) (lf 11611234445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe323a3c33b0615 0x8423a4c3910666 0x684264474b80d6 0x1d3e1d0838c8e9b) (w 0x1112213c4270615 0xd743a34751869a 0xc2a3aac38f0ea7 0x89a1d0c3a1074e)) (q (w 0x684107475783ce 0x1d6e1c984928eb3 0x16623aec29d0b39 0x1d541c8475f89ba) (w 0x1d860ec82108eab 0x1d8e0c48263001d 0xc2a3b2c3ab071d 0xccc1948767873e))) (q (q (w 0x1dae06c814c8ed3 0x17223b6c2eb02b6 0x145429d476f8402 0x12841ef87528ee3) (w 0x1dce2258449093e 0x6623bac5150a09 0xea425147778566 0x1dee34c800e8ef3)) (q (w 0x128a3bec24705f1 0x484007477f876a 0x48c3488781823a 0x1e16358800e8f07) (w 0x3a3c3c69d001d 0xe8c18546918d22 0x128c239846f0f13 0xc841c4478b893e)))) (q (q (q (w 0x1e2622f87888f1b 0xc2c239839d0941 0x1e3e3c58433085a 0x1e46239846f0615) (w 0x1e4e2e6820505ed 0x112a3bbc2b70eed 0x109a3cac469068e 0xe741854427883e)) (q (w 0x1e66242871e8f2f 0x1e6e24384850e05 0x11123cec59d0e51 0x1e7e23084a10ea6) (w 0x3a3d0c0bd01e9 0x8b417b468d8d1a 0x1e96234830a8f47 0x1b4c36884110db9))) (q (q (w 0x181431985f88f4f 0x117418545f9831a 0x1ea62d685be8c0b 0xc0a34cc6990331) (w 0x62416b47ab8c1a 0x6623d6c777030e 0x17cc2fe46b18d62 0xd3c22545f3831a)) (q (w 0x1ebe0fe82d68bfb 0x7943c347b185e6 0x79c10f47b38d7a 0x1ede11d82f28f6b) (w 0x1c423dcc4610891 0x8ec36347bb8752 0x179439447bd8bca 0x17a436e47bf8bce))))) (q (q (q (q (w 0x90417b47c18da6 0x1f1624286ba8f87 0xe3c1c48055010d 0xe241af830a8f8f) (w 0xb9c35a47c98942 0x1ae23e6c2ed0f97 0xd3c22247cf890e 0x1f4e0d682268fa3)) (q (w 0x87a3eac5ad0bc5 0xea4118853f0402 0x1f66243870e8faf 0x3a3edc4850e39) (w 0x14b438b47dd8d12 0x1a5400747df8e06 0x121424087128d2b 0x1f8e24087228fc3))) (q (q (w 0x1c9c3f2c4a90e49 0x120434e47e78902 0x1c8c2f487368fd3 0x20c0f282228fd7) (w 0x1fbe17682128fdb 0x6d23b4c7690a81 0xcf427841b5830a 0x8923f8c53f0a7a)) (q (w 0x19f23f9c1a50466 0xb5a3fac6eb022a 0xcfc2a047f784b2 0x142425a47f98676) (w 0x104436347fb80b2 0x14ac39247fd8d76 0x15842ce47ff8d7a 0x200e192838e9003)))) (q (q (q (w 0x20160c981970579 0x201e1a283bf089d 0x9a2404c4150b39 0x202e16b82db0182) (w 0x1af40d0806b0429 0x177440581d103be 0x1c8c369869d0bc2 0x203e12982cc901b)) (q (w 0x1b9c08a881185c6 0xacc3bb867b101a 0x1a742f085d902d2 0x1522406c7270da6) (w 0x1c8c25488138bb2 0x1ca439585610e4a 0x2034091817a902b 0x102c204408f811e))) (q (q (w 0xe4401584430f3a 0x1e1c0408323044a 0x121c09281f10e0a 0x23c3228173100a) (w 0x1b9c16c82d700ae 0xbbc40a824d04a6 0x163434e829d0ba6 0x1c9c2b085910da6)) (q (w 0x1cac24287130b12 0x8ec0f8408f8e52 0x1a7416c82d700ae 0x934047880505ee) (w 0x163440a82530dce 0x164436985890e4e 0xbda406c4850e26 0x1b9c40687770f5e)))))) (q (q (q (q (q (w 0x1a7440a824d04a6 0x1c9c2c886d30b1a 0x23c24287130b12 0x14f41b28524811f) (w 0x20360e687af8a82 0x102240ac1c30365 0xd1c1c38817884e 0x20661e780e9089e)) (q (w 0x167240dc3bf0a8d 0x94c2a4481d8836 0x20861918390903f 0x23a411c24d0a91) (w 0xf9c204408f8902 0x209e1148210904b 0x1cd2414c393071d 0x1c6a415c58d0b12))) (q (q (w 0x20ae41587170b0e 0x1702416c27305b1 0x76410a482f85c6 0xa1a418c5e10bba) (w 0x160c3f048338bc2 0x18c42f5408f811e 0x63400085f7106b 0x7560ea81db106f)) (q (w 0x8520edc4dd0b35 0x7c416b41d583aa 0x1b9c16c80510f62 0x194047869d1062) (w 0x23e240824d0412 0x23c41cc4810e49 0x20ee1c18540811f 0x23e2f0808f050d)))) (q (q (q (w 0x206433080d90515 0x121c38285e1024a 0x20f640f86e69033 0x21404187871032) (w 0x1c9c24385610e0a 0x120439586bd0e52 0x1f842c185890fce 0x1b9a047c08f0bb2)) (q (w 0x204c126825305b2 0x160c39485611027 0x1f9c24087270e56 0x1b9a40cc7e10b12) (w 0x1e04092867b1022 0x1e1c40c810f0f03 0x121c38280850106 0x120439586bd0e4e))) (q (q (w 0x6843f087e90b12 0x23e2f085d9011e 0x23c3f0858d0fc5 0x20462c0871c811f) (w 0x120436985910fc1 0x440ea408f811e 0x9543738125001e 0x1942f085dd04a6)) (q (w 0x1a7439086f90d36 0x7562ec854900a2 0x17842ec87810f0d 0x75212ac10f0d3a) (w 0x95404286bd0342 0x121c38284a900a2 0x1c94254881283ab 0x1584150829f03aa))))) (q (q (q (q (w 0x1b4c39487230e4e 0x16442c1858d0b12 0x23c39587250fc2 0x7560b482f4811f) (w 0x95639b858d0e39 0x9542c085830e2d 0x15fc2c1871a84ab 0x1d042c4871c8d37)) (q (w 0x162c38d46f98d36 0x162436d47218da2 0x1ea2390c7210b22 0x1204047478185c6) (w 0x17b42f58000811f 0x17b6199832a8bd7 0x204e0f881fd05e5 0xa3415182530df1))) (q (q (w 0x12a427c48198516 0x2076151881c907f 0xb2a420c23b0a81 0xa8c145484384a6) (w 0xe442f6838c908b 0x88c0e882ce8bdb 0x8940fe81f2908f 0x9341444849844e)) (q (w 0x6140c382269097 0x12a427e48499092 0x6ce0c281b2909b 0x213e37881d90d8d) (w 0x208e2ec882305b1 0x1ca42b085d91035 0x206e2c487270b06 0x514113806b0d79)))) (q (q (q (w 0x1e72428c0d70056 0x102c21386610546 0x17842e988510812 0x160c39485910da6) (w 0x1e7624387050646 0x1e72428c1a10515 0x7441d6864502aa 0x15842ee85d909fa)) (q (w 0x162439385830e52 0xc8c1c88345071e 0xe441a384870e0a 0x49c33d87870646) (w 0x208c08781250246 0x1c9c2c187290ac2 0x121c382881b0b12 0x1ca43938561107a))) (q (q (w 0x176439587250da6 0x1f9c2c18591011e 0x1f842c687e30b12 0x1e76151859c811f) (w 0xc2a047c481011d 0xda41c4881b874a 0x113c2258405078e 0x9405e800e9047)) (q (w 0x176412982d0907b 0x68410a48538bc2 0x111422885ba90ab 0x62c2594857880a) (w 0x15c02c850a90b3 0x21761a6839090b7 0x162439485610e4d 0x174c42b485f8b06))))))) (q (q (q (q (q (q (w 0x1434395885f0bb2 0x121c382834d0a0a 0x1634240858910b2 0x111242bc08f0fc2) (w 0xe9418583c7104a 0xe441c4883d06ca 0x216c1a6850510ae 0x162424388590e0a)) (q (w 0x1a7404787e10b1a 0x208c282469d8902 0x16342c48859069a 0x14fc19e83bc9047) (w 0x121c38248258a7a 0x23c34e8823107b 0x154285408f8902 0x23c3f0469d80a6))) (q (q (w 0x215e0d08212811f 0xa1a42dc5150a0d 0x157c2a4485f8342 0x20f6240883c90c3) (w 0x157c2e34863869a 0x219e017822490cb 0xa1a434c1e70445 0x14542e3486b84a6)) (q (w 0x21be240866090db 0x21c636985850e51 0x21ce2c285830da1 0xbd243ac4810da5) (w 0x94c2a64877853a 0x16042bf84b290f3 0x162c2c784b290f7 0x1e9623287a490fb)))) (q (q (q (w 0x21643ba487f888a 0x163404788630b12 0xf3c22748638fc2 0x177442a4881824a) (w 0x12043c348838bc2 0xe2419d8408910b 0x1dba443c30b062e 0x7cc444c1970afa)) (q (w 0x113c222812508ca 0x22361f4857c9117 0x7cc20481970ede 0x16242c18125017a) (w 0x13f4392488f879e 0x1f9c2ee85d90902 0x1624431858d0fc6 0x222c1a288918fc2))) (q (q (w 0x1fa4431808f03a2 0x1f841e785890b06 0x224e09282da9117 0xa22445c8851116) (w 0x225e151889581b2 0x226621380e90811 0x225a44dc2530511 0x1ca439386e704a6)) (q (w 0x684418489d8da6 0x2276240889c9063 0xe1c445889910de 0x164441e85e1068e) (w 0x1f841e785890b06 0x11a4443488b910a 0x113c22280bd08ca 0x23c44283cf1116))))) (q (q (q (q (w 0x1d1a443c83d0fc2 0x11141c4846508d2 0x22762f0889c9117 0x9a40cb81f105b5) (w 0x218c220889d05b2 0x16242c185910fd2 0x9dc2e5489f8fc2 0x202e16b880b1143)) (q (w 0x1734405820103e1 0x16443f488631147 0x109c437889f0b12 0x23c191888b068e) (w 0x221c002883d010a 0x227244fc7e10802 0x227c2c485830b22 0x222c1a3842710de))) (q (q (w 0x221c41e808f0646 0x1af2437c7e10802 0x1c9436986e71062 0x21e437348318902) (w 0x176424086d30e4e 0x143443247e78fce 0x22240f848658a8e 0x202c21f82da9113)) (q (w 0xefc1e387e71112 0x214012886f0812 0x218c04788870646 0x160c2c8883d0fd2) (w 0x1f842c687e30b12 0xefc16d87e690df 0x1440298055089e 0x16242c8886310de)))) (q (q (q (w 0x1f9e3f0858d0fc6 0xd3c21e88891015 0x164420283c70722 0x1af2405c5890b06) (w 0x1ac322486f8902 0x222e2af85ca910f 0x119444ec1250891 0xc5c191830b110a)) (q (w 0x23c1c6838f068e 0x227e3f3883d0fc2 0xe4409283231109 0x1f9c41e87e1089e) (w 0xb6c2328888914b 0x110445148898892 0x160c2c888a51112 0x20f43f3880b0b12))) (q (q (w 0x23c43187e10fd2 0x49c1a7844e9113 0x218c047880b1112 0x1f9c41e87e90fc2) (w 0xc5c3d287d09017 0x22261a78391080a 0xe4422283170f49 0x20c424088869147)) (q (w 0xc2c18b838f074e 0x21bc2c8886308ca 0xd1c405858d0fc6 0x23c3f087e71146) (w 0x76442943a7907a 0x43c24087270dce 0x21d42c483a70892 0x218c41c87e10b22)))))) (q (q (q (q (q (w 0x206a1d3c80b10de 0xf1c1c8838f068e 0x20f43f383a7080a 0x206c1c743a78fc2) (w 0xd1c20283c70fc7 0xc2c18b87e29017 0x80410282228fc7 0x173404748318b9a)) (q (w 0x172c1f484089073 0x89444788850056 0xe0441c85370446 0x202c22488890fd2) (w 0x1f8441e83470fc6 0x23c3f383a710c6 0x20e60e082228fc7 0xc8c42481f3036e))) (q (q (w 0x20c43f1838f113e 0x22242c685910fd2 0x20f43f383a71016 0x1f8e04788630fc2) (w 0x89c0e0802b036d 0x74444848538446 0xe3c3a9840910a6 0x1f8c232830b062e)) (q (w 0x1fa41a283471016 0x20f43f3858d0b22 0xe9e1d3808f0fc2 0xe9c1c884051145) (w 0x23c3f0883d0fce 0xe9e02b8226811f 0x113a3f0c50d09ed 0xf2422247e3880e)))) (q (q (q (w 0x15442e347e788ca 0xc2c2348365088a 0x211433047e78fce 0x202e1f183d28fd3) (w 0xe3a41ec2ab05e5 0x139c29d4853874a 0x17742ec84fc90c7 0x21d61f685cc90df)) (q (w 0x183430dc6310c35 0x21be1a2886e910b 0x1e22443c5610e21 0xea424e478988ba) (w 0x223e1a6844e9113 0xc2a448c4dd0b3d 0x1074210889f868e 0x22961e6844e9147))) (q (q (w 0xc2a453c3210721 0x117c22248a988be 0x22b61f3830a9157 0x13c2457c3170711) (w 0x22c629d853f0396 0xc2a459c3e90615 0xc2a45ac41d0842 0xcd418548b78862)) (q (w 0x22ee45a84089173 0x112245ec0c50891 0x14342dd48bf86be 0x22ea461c53b1183) (w 0x22a2462c35f087a 0x1bc10848c788ba 0x219643284f69193 0x1e5a465c34d0711))))) (q (q (q (q (w 0xea41c443a38746 0x195632a800e8f2f 0xc0c00088350c19 0x93c12888368c1b) (w 0x63e0c7800e906b 0xbdc17a81c90579 0x233e1da830a919b 0x10ec2518363093d)) (q (w 0x127a468c3050612 0x171a469c4a10676 0x120c35d48d587d2 0x15a42e348d78d72) (w 0x11a41a5844a91b3 0x237623085ca91b7 0x1acc46fc06b0c79 0x22fe45f844e91c3))) (q (q (w 0x238e24280db0291 0x23960bc83b10941 0x12ce2c4858d0965 0xd52473c11511c5) (w 0x23a6224844500b2 0x23ae13b85550af9 0x14f2476c3690a49 0xb9c0a448ef848e)) (q (w 0x10cc216830a91e3 0x22de21588b691e7 0x23b2467c3af119d 0x23d62a0853b040a) (w 0x52a47bc27705ad 0x4540a448f980da 0x106c2cf48fb85ce 0x18d40aa865091fb)))) (q (q (q (w 0x29c00e803e91ff 0x20e4113401d8156 0xe3c01387c6814f 0x164028838c9073) (w 0x240e28d85049203 0xd4c28549058692 0x242606e83fa920f 0x1b22485c06d0299)) (q (w 0xfea486c5e50a2a 0x3940a4490f81ca 0xe5c249491185d6 0x245612282f89227) (w 0x123a48bc3990925 0x7040da491988a2 0x24760ab86709237 0x178a48fc45b091d))) (q (q (w 0x185c18149218a5a 0x248e2d885e28c2f 0x1144233891d091d 0x249617586b2923b) (w 0x2252493c1510291 0xe4c248489585d6 0x1e3e0bb878e9253 0x127a495c15d0925)) (q (w 0x1ddc17c492d82ee 0x24be18883768eef 0x1af4498c92d0cad 0x24ce20587fd082a) (w 0x24d61c680290711 0x166a49bc3930915 0xea449a4939853a 0x24f612382f69277)))))))) (q (q (q (q (q (q (q (w 0x247249fc17705e9 0x117435e808f0ffa 0x24762bf8589088a 0x24c620584151261) (w 0x1ff44a0c90f0d65 0x91c17949438d76 0x11744988940928b 0x235c18889430d7a)) (q (w 0x1b1c48e834d0d72 0x162c2c4857f0d76 0x1b1a48ec5870d82 0x243648e890d0afe) (w 0x24761c489350655 0xfea4a0c4230939 0x984359494781b6 0x11124a4c7cd05d6))) (q (q (w 0xc2c4a5c36906c2 0xc441fb490d921a 0x253e0ab8490929b 0xd9424e495188b6) (w 0xf24185495386d2 0x255e1a2837692ab 0x18ec32b824b0eed 0x1a240a8815d02b6)) (q (w 0x1dde3fe848e8d13 0x124a308c6110605 0x24cc4a6495982a2 0xd9448e86b911ae) (w 0x1aec360836106d2 0x24341df89550d8e 0x24362bf85890b0e 0x522499c4510915)))) (q (q (q (w 0xd2448e495b81b2 0x22aa4aec30b0746 0x185418148ab8696 0x257e49b891c8c2b) (w 0x130c26481bb09c5 0x138e44283028377 0x113a442c24b0c75 0x24a429f4961824e)) (q (w 0x258e23285c69253 0x11f43a8845d0d79 0x11bc2e349658d76 0x1b2435e89678ad6) (w 0x1aca4b4c5e50bd2 0x253c338496b81ca 0x25b6188890e929f 0x162c359845d1262))) (q (q (w 0x1aec35c857f0d8e 0x1112498c6c10b12 0xf9c251495792ae 0x11743a8496f8942) (w 0x73417949319262 0x15fc188894292e3 0x162c36085890d76 0xd34228895e9287)) (q (w 0x1ff44a186b90ea2 0x16242bf89310d7a 0x250e46788b09263 0x22c41ae83630889) (w 0x15fc48689310616 0x235c4b2895c9263 0x24c62c48931011e 0x17a44b489430d79))))) (q (q (q (q (w 0x24342bf86c71262 0x1b431d49318b0e 0x12c60c584b09287 0x12d20d8c1850361) (w 0x62413444b58316 0x7b60c381ec84d3 0x7ca0f7c18703dd 0x61c0f841f3830e)) (q (w 0x6de0c281b683e3 0x992133c18904cd 0x61440a42658312 0x21ee0c5887a902b) (w 0x12ca43ec18b10f9 0x12e427044b38316 0x12f625e856689c3 0x95a0eec17f03b9))) (q (q (w 0x12ec28942578302 0xf1617f83c48977 0x68a1e1c2ff0785 0xbec18a41a382fa) (w 0x12ae0c184aa862b 0x1db2256c1830959 0x17a440e45138902 0x1db60c388128acf)) (q (w 0x1fea172c2e51031 0xbac44b47fb8316 0x207617582889027 0x239a44bc47d07f5) (w 0x121c47c48e785ce 0x257e240814892bb 0x5324b2c4131211 0x1f140a649698f9e)))) (q (q (q (w 0x17be2f7800092e7 0x632000c5f10001 0x17ec0c645f18bee 0x17de3078302831b) (w 0x1862181c6130605 0x18cc2fb45fb8c62 0x183e31786108bef 0xc0a308c62b0c41)) (q (w 0x187c2f743038c56 0x184e30f86148bdf 0x3a000c60b0001 0x6440074185830a) (w 0x62e0c5800e8323 0x3a0c3c187001d 0x1a8400741898312 0x1856354800e8c17))) (q (q (w 0x3a30cc66f001d 0x1a94007461f8d5a 0x3e31c800e8c43 0x662003c0070331) (w 0x340cc400b8016 0x66618084aa801b 0x662255c3010959 0x12dc2554199896e)) (q (w 0x12b61f188ea8957 0x1fea315c4851221 0x54c473462f80ae 0x18ce0ae895c8c63) (w 0x253231cc485121d 0x2554498466f8906 0x1a961a585048d43 0x24c448686a10aae)))))) (q (q (q (q (q (w 0x1aa629385e28d43 0x8140c984f10a81 0x1fee45886ad8a4a 0x239e00580070311) (w 0xb62475c05703e1 0x1b44b9490d8186 0x180e2f78602921f 0xfe2488c8e30cad)) (q (w 0x36c1fc493181ca 0x25d61a3891c92ab 0x24460a881771221 0x157406e82a31095) (w 0x1de421683e90cae 0x1acc35084b11222 0x1b1c2c486bb0b16 0x1a8447483c90afe))) (q (q (w 0xf2422482eb021e 0x162c359830b08ba 0x25de28f88b09223 0x1b1c1d785e50d92) (w 0x178a4bcc9110afe 0x1f9c46b86c90b5e 0x1b0c293835d073a 0x162c49285890d42)) (q (w 0x18ec072890e8d43 0x1ae40a8843b02ea 0x1a844ba84a1093a 0xc244bc845f124a) (w 0x15fc35986bb1222 0x1a86360858b0b12 0x178a3f3c0e51039 0x81429248d78a52)))) (q (q (q (w 0x23ea487c53b0a82 0x250c1bd491181b6 0x12824a1c3930776 0x11d41d8897982de) (w 0x25f6000861c92f7 0x2c00680070fb9 0xadc159824112ff 0x23d24c0c2f505ee)) (q (w 0x3940a6498389ca 0x43c1df8448930b 0x261e06d88e307f2 0x204a4c4c35d0889) (w 0x161c350498b849a 0xad415c897e8d43 0x255620a8954931b 0xf8c2e5498f8cae))) (q (q (w 0x264e14e82f29323 0xfda4cac0270309 0x10541888957077e 0xe4c32b85910d76) (w 0x127c24e86b902ee 0x163c36085df1112 0x24bc35c4957924a 0x177c25083930752)) (q (w 0xd14492858f0d82 0x1b40a3492f888a 0x266625484f6932f 0x1d4445886c30a1a) (w 0x18ec06d89970d72 0x24bc0a881790936 0x112432b8345021e 0xf7c21686bb088a))))) (q (q (q (q (w 0x163c3608957083a 0xc2c2ed85df124a 0x1a8436286c70c0a 0x255e2d985e2925f) (w 0x1f724cbc30d10b9 0x266e2218901126a 0xeec31d815111f1 0x222435c8449021e)) (q (w 0x2676302849d093e 0xefc4c7c177131d 0x181424f899d133f 0x1b042968942933b) (w 0xf1c222858d068a 0x127435c899d0d76 0x1b1c302830b1112 0x54c0a44943925e))) (q (q (w 0x564471499d81b6 0x163c3ce86b29343 0x15842f1852d0d82 0x23a443686c90b5a) (w 0x267433849a38d72 0x268c1d484a102e2 0x1aec2248657021e 0x10741ef842d07d2)) (q (w 0xc2c49789430816 0x1a8436286c70c0a 0x250e44487ce925f 0x226644c80ed0fb9) (w 0x24bc4a1841d0f89 0x23e2497c6050616 0x5c431d8671022a 0x53247cc15102f2)))) (q (q (q (w 0x15c42e5494381b6 0x26960878448933b 0x235a4d3c10f0895 0x171a4d4c6c30b66) (w 0xd1422245c78ae2 0x3741fe8377077e 0x14b4188892d0cae 0x10ac24e83930d72)) (q (w 0x161435985810d82 0x18aa496c5830d76 0x222449649ab821e 0xc2c497842b0c0a) (w 0x24b628c853c8c0b 0x1f1246bc8d70d85 0x181649786050b06 0x7524d6c24d05b1))) (q (q (w 0x1d7c29d49af855a 0x26ce1cc848c9363 0xc2a270c1bf09c1 0x235223dc47908f6) (w 0x7ec25d48d587ce 0x12420fdc5bb0f52 0x18a40fd44bb82a2 0x92c17b41fb8c1e)) (q (w 0x5440b2863b0c1f 0xcdc199853a8c53 0x14fc19e853c936b 0x26e61258540936f) (w 0xddc02280130001 0x2bc1e2404586fa 0x18724ddc3f707f6 0xfec05783c5008a))))))) (q (q (q (q (q (q (w 0xd841aa404587ee 0x26f628a85cc815f 0x270622889bf8d92 0x18942cc84e10b39) (w 0x1adc35f84e18bee 0x18962b084570bef 0x14643fe86890925 0x1b143fe8625072e)) (q (w 0x1b0c2c389c10d8e 0x248436085e30a52 0x15841c989b08c4b 0xfec0a083788d13) (w 0xde62b085f68283 0x5022fbc7fd0925 0xefc2fb8445068a 0x1a241bc830f07ee))) (q (q (w 0x115c3fe86bb08a2 0x161c4e086c70d8a 0x1b042f185290d86 0x26fa0a0c6251242) (w 0x14a4361814108a6 0xf0a0a0c4510bc6 0x2d62a48547016a 0x1a92187c56109c1)) (q (w 0x163436043798a2e 0x178c0a085f78a5a 0x17de2fb85e28283 0xd5e1ad835709ed) (w 0xe5418783c107ed 0x122c2968371072e 0x14a436189bf061f 0x178c36386b70d7e)))) (q (q (q (w 0x1dc21adc1410d76 0x1b243d284e7126e 0x14a418786c10d86 0x1b1c35b86bf0a5a) (w 0x178c1ad81410d76 0x14b42c386c0861f 0x17dc2f1830f0d8a 0x12440a88980861f)) (q (w 0x1afc27981fb072a 0x195c20b84190d6e 0x2d20fdc5610836 0x1b0c254850f09c6) (w 0x163436085bb03f6 0x1adc35f86c50ac2 0x162420b84110832 0x1b1c18787fd0282))) (q (q (w 0x26d444c84088283 0x17320fdc5cd0f4a 0xd2c1a981fb087a 0x14542c688590a0a) (w 0x1ff420588d703f7 0x1b1c187841b0cae 0x1ff42c481410d92 0x55c2494141861e)) (q (w 0x114422481230ce2 0xd6e3d285cc861f 0x1eb40ea439789ce 0x55c338879309c7) (w 0x15f227bc49302a2 0xe5c3b8450f84ee 0x1e721cbc3930a2a 0x24cc27b86571116))))) (q (q (q (q (w 0x1b1c2c786b3072e 0x1ad42d686c90ffa 0x1b142d986c30b6a 0x110416c43978282) (w 0x25fc2e6825909ef 0x14fc12482430a0a 0xe4c1cc863b0a2a 0xefc4a6424390b2)) (q (w 0x1b043fe848b061e 0xe5c2c982430d76 0x16d435a85b30d86 0x50436285ad0d92) (w 0xc3e49886b28487 0xe5e2e5855505b1 0xb622aac5870485 0x25b435945f78246))) (q (q (w 0x1ff42aa86c10b16 0x1b0a121c2430d76 0x16b42d986c9137a 0x16240a085558d8a) (w 0xe6444246258486 0x1dc2344c515136e 0x122a352c33b067e 0x1b242d986c30d12)) (q (w 0x1e9422886c50b5a 0x1b142d686c90c4a 0x7ec32b841b0282 0x1b0c12186c70d4a) (w 0x16b436487a50b66 0x162431281410d8a 0x47c16d41418486 0x112c06183d28487)))) (q (q (q (w 0x117c1a588ab0917 0x268c32b46258612 0x233c24e840b0866 0x1b1c1b78689860e) (w 0x1e760a086bd125e 0x114423187810ce1 0x50435e86c70ac2 0x1b1c4c787728f03)) (q (w 0x30c0a086bd0d76 0x1e74442c3bf07a6 0x24bc18385790f02 0x1b140a086bd0c4a) (w 0x233c25047818d92 0x1e063c088d68f3b 0x1ad244cc33f121d 0x23e43ce47818f02))) (q (q (w 0x50435e86a1060e 0xcfc47c84a29267 0xb8c2e0850d0a76 0x11443508307119e) (w 0x1e0449984630ce2 0x1ad436481410d7a 0x1af431286048f03 0x1a2247cc8d70282)) (q (w 0x1af4363836f110a 0xc1c18286c50282 0xed427388c28d13 0x25fc12c8592910b) (w 0x904123844105b2 0x16ec2868505136e 0x1a24228888510b2 0x1b142b081410d7a)))))) (q (q (q (q (q (w 0x23e418385790d8e 0x1a2646b87810d92 0x1b0435983111211 0x10cc32b85870b16) (w 0x221635087818816 0x5dc32b84150c71 0x1b0418888850946 0x1b1c2c586b30b0e)) (q (w 0x1af435083b50d76 0x2432344c6890282 0x23e61e98885818a 0xedc31d806d06f9) (w 0x50435e84a30726 0x161c36083110f02 0x1b1435085d70d76 0x1af436486890b5a))) (q (q (w 0x1b44b446898282 0x5e432b863b01b6 0x1aec344815102ee 0x1a260a086bd06de) (w 0x1e063ce841d093d 0x4bc04d81fd00bd 0x142429f85050c5e 0xd2c28b844b06da)) (q (w 0xed424e405f875e 0x1e0402f892f116a 0xed41d7860480bf 0x139c487409b893a) (w 0x17c46b412f860a 0x1a2436486c50b5a 0x181422f81410d7a 0x1aca02fc1410d7a)))) (q (q (q (w 0x1b40a680d90b22 0x5dc0bc86570c76 0x17c210877f02a2 0x16240a086bd0d12) (w 0xd942e6405f8d12 0x234c250860506db 0x50435e805f08c2 0x1a2628f85cc8c5f)) (q (w 0x50435e860500be 0x50404d86bc91af 0x30c1aa844a9213 0x243647483d30012) (w 0x10cc32b8151130d 0x102c0a086bd11ae 0x18be35d862f1212 0x235c31784210135))) (q (q (w 0x17c23081410d7a 0x1b0202fc1410d7a 0x26e02f89210b02 0x50623584670615) (w 0x1dc2235c24b05f1 0xbd2317c39309d6 0xabc17948d78576 0xefc1a288649213)) (q (w 0x52a432c4490896 0x145c2824921821e 0x10dc217830a925f 0x24ce4d2862a885f) (w 0xaec17c4937877e 0xf9c1b18746929b 0x25b628b853a8e8f 0x1732245c48b0889))))) (q (q (q (q (w 0x18bc4a7498f8a3a 0x18be22887a508da 0x240a4a7c11d0891 0x15cc2e549038696) (w 0x26961a2848a9347 0x17324d8c0630149 0x30413449bf8a36 0x15524e0c2d705b6)) (q (w 0x16cc36186bd0c5e 0x1b1404d85ad0d92 0xc1c4d2455580be 0x1894188860506ee) (w 0x160c48643778d76 0x16041bb86c08c5f 0xe4c2d986c30bae 0x16b43648461093a))) (q (q (w 0x155402f86c50136 0x26a204dc05f0b06 0x26c45b84230c4a 0x26e362805f0aaa) (w 0x18121bbc57312fd 0x25b22aac3070612 0xcec097496d919e 0x26a61b1830a934b)) (q (w 0x17224e1c05d0141 0x15fc04d49c58a42 0xf7c245405f80be 0xcd448e409b8ea2) (w 0xf7c3a849c78712 0x272e032814a9393 0xc2a4e6c3470915 0x15c418549cf8692)))) (q (q (q (w 0xfb41f1875093a3 0x26764ce830a93a7 0xc2a4eac3091399 0x1aa22e3c7a50b8e) (w 0x276636189d78b66 0x272a4edc9b9010d 0x14c4ed49cb821e 0x142c1c6893509d6)) (q (w 0x31416c49db923a 0x7b44eec125089e 0xe3449a80530fba 0xd3428585050402) (w 0x263425d82f493bf 0x14141c9850b0402 0x21ec02f86b9069a 0x27860a0844a8977))) (q (q (w 0x277a4f1c98d0b55 0x21ec02f86b90976 0x160436089d90d7a 0x26fc18544bb8d8a) (w 0x277e029838c937f 0x27224f2c3510a16 0xc641c449c987ce 0x24be1a4892e93cf)) (q (w 0x112c4cdc0c31335 0x1ea24f4c34d0ea2 0x1aa436047a98ac2 0x56c4c0865693d7) (w 0x27b6247898182a2 0x5cc17a49ef8d7a 0x27ce1a6850493e3 0x1b1c2b085bb0a1a))))))))) (q (q (q (q (q (q (q (q (w 0x12cc02f86b90d92 0x106c32b840b03f6 0x1b1425d86c713de 0x7ec36449f58d7a) (w 0x106c32b89f50b5a 0x1b1435e89ef0816 0x13120fdc4bb0d8e 0x27620cfc4df033e)) (q (w 0x1b142c686c103f6 0x137e23685ca83f7 0x12ec0fd87fd13d9 0x5b417a41fb8d7a) (w 0x22b61af88ac8977 0xbd417b823f0f59 0x27be14e828693db 0x27d61e88125089d))) (q (q (w 0xc523a7c3490e9d 0x14ea00dc4c50036 0xd241c4431586c2 0x206e1cf881a93ef) (w 0xc2c1d284eb121d 0x27ee1d288ae93f3 0x27f636185af0d51 0xc2a4ffc0b10bd5)) (q (w 0x280628a86a511aa 0x1ab2501c3470f19 0xc5448746ad86c2 0x1ab635688b0940b) (w 0x172a503c4e911dd 0x15fc3bb447988f2 0x1af40fd89810b12 0x1664198889683f7)))) (q (q (q (w 0xcc635b86bf09c2 0x7ec228875b13d1 0x138602f86b90d7a 0x1414285851903d9) (w 0x1ff42c088590eb7 0x48c09083c709c2 0xe7c1d2844b0616 0x11444f48751069a)) (q (w 0x1af40fd845b0ce2 0x1662338c05f0d72 0x16344f547778ac2 0x1aec36186c90b5a) (w 0x163c4b583309413 0x12fc2c086c70ac2 0x1af40fd845708a6 0x1b1436486711412))) (q (q (w 0x19c436185ad13d6 0x27fa198c6c50d92 0x15340a681490082 0x6ec1f983f50626) (w 0x160436084a90a4e 0x103c3d586130c4e 0xfc419884110ffa 0x1afc33886c31412)) (q (w 0x115c22986870d6e 0x1b142d686bd03f6 0xc4e2c481bb8d92 0x6ea198c3d1129d) (w 0x13844fe43f58b0e 0xfd636483f50d82 0xfd4309c57f0ff9 0x6ee35e81bb0626))))) (q (q (q (q (w 0x163c189c62b0d65 0x1124087858d0d76 0xfd60fd8451077e 0xc3a313c1c10361) (w 0xfd42c686bb0b1e 0xc3c2c087fc861f 0x2762187c6bd0b1a 0x1b1418786c109c2)) (q (w 0x1ae41a6877487eb 0xc3c42c81bb00be 0x165c00d84c28ce3 0x1eac2fd861b016a) (w 0x1aec2c186c70832 0xc4a00dc6b70d7e 0x6c1f887fd0b0a 0x12a41ab8865021e))) (q (q (w 0x19c436185b30a4e 0x6ec02f84510d7a 0xf74362830f0d82 0x162400dc1fb07ea) (w 0x1e544cd8444816b 0x11442e54313868e 0xb5a1abc1bb03f6 0x1ad42ce829d0eda)) (q (w 0x154c3e885e30b6e 0x1ae40fd84510aa2 0x1384361852700be 0x1b1c2af830f0d82) (w 0x6ec00d83570ad2 0x1af400d80b50c26 0xb6200dc6bd1302 0x36c4b940b58ec6)))) (q (q (q (w 0x7ee21186bb0377 0x111a187c1710941 0xe340a883ff1396 0x117c1a384a10712) (w 0x6c2aa83a3116a 0x243a1abc05f0d72 0x181419f83351196 0x195a1eec5550746)) (q (w 0x12840a8843503f6 0xd1c1c6806508be 0xfd622f89cc83f7 0x6c2aa835707ba) (w 0xd5e2a2805f0d72 0x231403280d70299 0xe8c18b838f0712 0x54402f86b90aaa))) (q (q (w 0x138600d845f0c0a 0x27e442c834d13b5 0x26d22cbc5450b02 0xe8c1a683891182) (w 0x17ee2b085ad0aaa 0x130c2a383f30b31 0x1b0426e85270952 0x17ec361812f11ea)) (q (w 0x1aec2cb86c70ac2 0x114422f860509c2 0xe8c1ab84a3093a 0x17c35c801b0aaa) (w 0x250a1abc6c90b5a 0xf7435c43f382a2 0x1b14350830500be 0x128a1eec01b06ae)))))) (q (q (q (q (q (w 0xe8c1ee849d09c2 0x6c02f86b90aaa 0x5dc0dd86568987 0xe3403286bb02a2) (w 0x1aca270c5550746 0xe3c2c58065130a 0x13841a688f5066e 0x1b1435084c30d76)) (q (w 0x1274251815106ae 0x1ae42aa83a307ba 0x122a1abc01b00be 0x1e444df43dd88be) (w 0x13861f986ba8987 0x1944798657116a 0xc4c3028335071e 0xd5c23084a1093a))) (q (q (w 0x17c35c85550746 0x16a42e4401b8036 0x172a02fc7710a2a 0x268c4bf43578b52) (w 0x14ec2a08521048e 0xda42e4435786ae 0xf9c19f85a90616 0x172c28f89d08a8f)) (q (w 0x16aa2cbc4eb0b9a 0x91c4c6897f0ae6 0x166629d85410a42 0xdde2e4824106ed) (w 0x263417945a98a7e 0x13b42d485210a6a 0xfb418545998b32 0x14cc2cb83630b92)))) (q (q (q (w 0x15cc2e44597867a 0x14f447783768b53 0x1284218879086ef 0x17144f145fb8946) (w 0x184e2b685ca8c0b 0x14ea338c56d0b91 0x18ea343c30b06d2 0x18a420589b91366)) (q (w 0x17a436384370cae 0xd5c22887a50a8e 0x179c36485e90d8e 0xc2c1ef88e8886f) (w 0xddc314c51f0a2a 0x10dc19d87470b2e 0x17a42f386c70d92 0x6ea21bc6b90036))) (q (q (w 0x1e7431d815100da 0x117c47286bb0cae 0x22dc21184350856 0xf4a0ddc5e50d8e) (w 0x11841ab46a1818a 0x6c35c81bb0d92 0x173235ac4370d7a 0x1aea314c4610c52)) (q (w 0x108435288e9133e 0x1ad43638629060a 0x6ec36484610942 0x6c35c84370d7a) (w 0x1a9419d86288d4b 0x10dc35e81bb0d92 0x22da0ddc01b0d72 0x7ee2f386bd03f6))))) (q (q (q (q (w 0x160436289990d81 0x143421bc3450afe 0x151c19a853b0712 0x17c1ab86c30f4a) (w 0x7ec36485d10b9e 0x22da02fc1bb0036 0x10dc22241fb873a 0xc2c28686c307be)) (q (w 0x1b241cf85c71402 0x1d1c0fd86bd0bce 0x17442e7805f0676 0x237202fc1bb0036) (w 0xea4189830b07d2 0x4a4224435788c2 0x1db42b6880b11ee 0xd3c002897f11ba))) (q (q (w 0x1f1c102824705de 0xcd43fc853b0f2e 0x5e445a8357067e 0x12844f4831302e2) (w 0x1af436484610752 0x17c36385e90bca 0x1b2202fc01b0376 0x17a42f386c70b32)) (q (w 0x1b1c2c184e08377 0x1b40bb86570bca 0x1b240bc863b0d72 0x118400d81bb0d7a) (w 0x6ec35e849d0946 0x25a2189c05f0036 0x1b42c186bb01b6 0x127c0a881770cae)))) (q (q (q (w 0x233c1dd845d0c76 0x6c36485e70d7a 0xd5e18986b900be 0x173428f85150c5d) (w 0x10de2e585690ae2 0x10dc1bb85210c09 0xd5c189805f0b2e 0x5dc1f9865686af)) (q (w 0x1b24230849f00da 0x18ec35c805f0bca 0x17a435e83130776 0xdde00d83570d8e) (w 0x1aec1e389bd11d1 0x118446783af06ee 0x17a42f286bd0d92 0x6c18983570d8e))) (q (q (w 0xe943d2899c8627 0x179c0dd86c9073e 0x21642c189da8377 0x15fc4fc8581069a) (w 0x1274230845d08be 0x1af41d481bb0d7a 0x118444441bb8376 0x179435e86c906af)) (q (w 0xc4c0dd86c70bd2 0x1b1200dc01b00be 0x256417c405f9292 0xc4e22d85be8377) (w 0x4f21bbc4a70989 0xab449243f38202 0x138648c844a886f 0x151e36c85290d9d))))))) (q (q (q (q (q (q (w 0x8422cbc353069e 0x106c249459983a2 0x12be257850a8b8f 0x1b2a302c25d000d) (w 0x46400046298b62 0x11c4185462f822e 0x2c346465788ea 0x11bc2e646a5801a)) (q (w 0x1afe2b088c08d6b 0x1fe2432c12305b5 0x230629886b30476 0x1504298823b0d65) (w 0x12d410d84da918b 0x1acc36b85870eaa 0x1b643fc852b0a4e 0xcd419f83070ee2))) (q (q (w 0x252646086cf0676 0x86e013821b0c4d 0x189e25a84db0a82 0x26924a7c8cb0d9d) (w 0x1b6429386d71292 0xcd419d88c1129e 0x1b5c2c386269183 0x1b3c1c786d90a4e)) (q (w 0x1122313c6d90a52 0x10e41f383df1242 0x177c369815d0b1a 0x139431e80650bba) (w 0x230429386d70c4e 0x14ac359838f0102 0x252636c85290d9e 0x227a3e4c96f0f91)))) (q (q (q (w 0x227e29486cf1182 0x7cc4acc23b043d 0x227c1ef8449024a 0x13443eb87c9092e) (w 0x1acc042868d1182 0xe3c1c480550a56 0x1b5c31385290d9e 0x189e4a486d90a4e)) (q (w 0x1dda352c0070d49 0x1f2626e85d10816 0x227e50087a50d11 0x14c435987c91081) (w 0x189c44f86df0db6 0x1b5c2c086dd1182 0x189c46586cf0a5a 0x1b5c296894e8f93))) (q (q (w 0x189e3e486270b0e 0x8923e4c9c90615 0x1004245489f80fa 0x14b436b8587088a) (w 0xd743a383091293 0x1d1c222494f8c4e 0x253c18583df0c4e 0x254433949699182)) (q (w 0x136c0d7868d023a 0x17742e8853d09fe 0x15843af823d0b2e 0x11242e885810dba) (w 0x14c4359852d0dae 0xe4c20586d3077a 0x1b6c4b483df06de 0x1b7c29686d70b0e))))) (q (q (q (q (w 0x253c18583e910da 0x165e31387471182 0x196431e810f1341 0x23cc1dd84490da2) (w 0x1d1c2ef8597116a 0x253c18583df0c4e 0x79c16d45979182 0x1d9e4e487668ebf)) (q (w 0x165c36786271182 0x253e29c82248b2f 0x18f24a8c2310445 0x102c2ee83ad1256) (w 0xe4c2e883a90da6 0x165c36c85290d9e 0x13444a745978c4e 0x24ae04183908c4f))) (q (q (w 0xe7c18583df0fa1 0x20c1c687471182 0x29c0db8226929f 0x253e1a7894e92d3) (w 0x230428485170f91 0x1acc29586d906a2 0x1b641a889df129e 0x1d9c4a786b30a56)) (q (w 0x253c359852b0db2 0x21ec45847679182 0x253e497839f0a2e 0xe7c28b84cd0a75) (w 0x165c460894f125e 0x1b444a38658929f 0x177420588b511e6 0x89a4a3c597061a)))) (q (q (q (w 0x253c3e4496b805e 0xf7418547c99182 0xf741e8844487bb 0x251c184834708be) (w 0xc9434683211182 0x1f2436c85270dae 0x16f21eec7670b2e 0xf9c45444f589ea)) (q (w 0x22a648f86de8b7b 0x210426985350441 0x22a446a852103e6 0x112408e867302ae) (w 0x1acc2ee85d10816 0x1b5c192868d0a56 0x1d9c3e486d90a4e 0xe041c383dd0da6))) (q (q (w 0xd1c18583df0b2e 0xc2c1ef889d1182 0xc9434688c1068e 0x1f2436c85270dae) (w 0x1112110c7670b2e 0x884420c44b0186 0x149c36b83250d1a 0x1d9c2cb87c90db2)) (q (w 0x1e944c184388443 0xf7411083e70e8e 0x149c36b83211182 0x8862cb87c90db2) (w 0x1b5a1eec23d0449 0x884367852d0b02 0x88446286ce8873 0x1f260a882f68ecf)))))) (q (q (q (q (q (w 0x17442ce829d0375 0x161c36d85610bba 0x1b7429686d70816 0xfa443686df0872) (w 0x14a436c830b07ce 0x1d9c1de823d0726 0x14c435984891182 0x165c26782210d9e)) (q (w 0x884367852d0dae 0x1b6428b853e8377 0x14c4359823b0a52 0x1d1c1ae8948877b) (w 0x1b3c0dd8309077a 0x8ec29e41bb8442 0x1b5c29886b3099e 0x165c11086cf0a5a))) (q (q (w 0xbc11d8224877b 0x145c45a83270052 0x1acc0dd86d3077a 0x1b3c29485310db2) (w 0x6ee46085970442 0x8861f383df0891 0xef6258855d0b25 0xb5a21cc8d30875)) (q (w 0xe5c224459784ba 0x12821cbc46d0246 0xadc17c47678756 0xacc17a486d848a) (w 0x230611f82f69153 0xe341c7835f1171 0x22e60a9867286bf 0x106c20988730db9)))) (q (q (q (w 0x2316040822490e7 0xcdc48e858309e1 0x13640db48d5899e 0x73c1a1801c928f) (w 0x8142e6401d8156 0x253e0e381b69293 0x25ce03f807b0d19 0x1a924c0c5870db5)) (q (w 0xc2a4c1c2b3056e 0x15f23cac7950632 0x17324ccc55107c6 0x76427c47e18fc2) (w 0x26763d284489337 0xe224cfc8990d59 0x8c43f849a3874a 0x2fc0c449a58326))) (q (q (w 0x112c1f089a89367 0x26fe19989a9889e 0x89a0fbc1f7106d 0xe324e5c187030a) (w 0x142a4dfc391137e 0x90417949cd869a 0x68425484c493a3 0x276e0ec82ca93b3)) (q (w 0x201e27e88070a99 0x25841e983e10895 0x13ee1a284fa93c7 0x1c8a4f4c3e107a5) (w 0xc6c42949eb8342 0xc2c1e4899c90a7 0x243c19b838e93fb 0x26444ce49ff874a))))) (q (q (q (q (w 0xe8a4c8c30708ca 0x2112504c4a308e2 0x7ec250484581ba 0xcaa505c08f093e) (w 0xcd41954a0d866e 0x28462548548941f 0x1902509c4eb0a75 0x53250ac07700d6)) (q (w 0x27ac3694a1780ee 0x1b8c08a867693d7 0x286e28c85069433 0x185202fc2ed00bd) (w 0x1a50ec00b000e 0x1a4250fc233045a 0x1a92510c00b000e 0x61410f4a2385d6))) (q (q (w 0x28960058007030e 0x88c10f80511329 0xb6c09281df132b 0xab45118a2783be) (w 0x10da514c2b70566 0x1b2a21bca2905da 0x10dc514c2eb05ce 0x345104437855a)) (q (w 0xab41168a229443 0x10de21b82b70566 0x10dc511c2ed1249 0x224c4ca4437855a) (w 0x28960068a249457 0x15f2516ca2b05b5 0x1734517c5c907da 0x28ce14882d69463)))) (q (q (q (w 0xb5251ac2311329 0x87a51bc21f051e 0xf3c2044a39852a 0x28f61cc84909477) (w 0x87a519c1e31465 0x263a51fc1c90386 0x15f2517c51d145e 0x1dbc100887590ea)) (q (w 0x290629089a48edf 0xb5a28ec51d0a0d 0x21d42bd4a4384e6 0x21d646785408af7) (w 0x245e2f085d5122d 0x245c35c4a458836 0x14f231dc6bd0c76 0xd9c09e46b98a2a))) (q (q (w 0xd5248bc4750942 0x1a523c44f117e 0xb62524c2b50572 0x1b4a525c82d04d2) (w 0x1c32526c6bd05d2 0xba435d4887910e 0x1bc1be4a4f8da2 0x294e18886ce94a3)) (q (w 0x284054836700c5 0x3412d82d494ab 0x295e10c822d0466 0xbd252cc2eb0d19) (w 0x79c2854a5b9486 0x297e2c383bc94bb 0x12d4530c4db0b25 0x299617586d294c7)))))))) (q (q (q (q (q (q (q (w 0x288a533c2b905f1 0x1eba534c2f70476 0x1572535c21f03ce 0x6bc1124a6d887e) (w 0x29c60d3889e94df 0xec61d883b70615 0x29ce012802b0449 0x112a53ac1e11435)) (q (w 0x7ca53bc3530242 0x28fc53cc22500a6 0x29ee0e481c30326 0x29f618388cf025d) (w 0x5ea53fc4e50a79 0x1941114a8188da 0x2a1602c81289507 0x1502543c8eb1059))) (q (q (w 0x233c24e4a89848e 0x2a3628a85c89517 0x5ea547ca150421 0x1edc5114a91875a) (w 0xc2a549c25904e6 0x48c2244a958772 0x2a661a6838c952f 0x2a6e1d580810719)) (q (w 0x1efc39585e90e89 0x1ff63fe86bc8f7f 0x2a7637884150cb5 0x2a7e32c85910cbd) (w 0x2a8636e84150cb1 0x2a8e20884150cc1 0x2a8c33484130e51 0x1c4c20d865e954b)))) (q (q (q (w 0x2aa6552871d154f 0x2aae39284130cc9 0x2ab633384130e4d 0x2abe1128053043d) (w 0x2ac618288f30efd 0x2ace1d483bb1429 0x2ad60e581c70449 0x1eba4ffc30513fd)) (q (w 0x54c4ad4ab789da 0x2ae615d893e92b7 0xa9c51281df146d 0x112251bc2f30556) (w 0x79c47b4abb88a2 0x91c12086a4957b 0x2b0608a814a957f 0x2b0e11f82450d49))) (q (q (w 0xe8a562c4630ee5 0x128a563c4a1083a 0x4541664ac9916a 0x1b3a566c2e31597) (w 0x157c13f4acf80ee 0xb342df80c7049a 0x31e2d882e3025a 0x1d82096c5770615)) (q (w 0xab44c14ad18a56 0x22a60b488a89307 0x251a569c17310d9 0x2a8c5534947805e) (w 0x235e0b488d69547 0x239a4b1c56b12c5 0xe9450948e7801a 0x1ea62f287a89427))))) (q (q (q (q (w 0x2612498c4851261 0x65c5174985890a 0x266e2db899a945f 0xd7a4b2c47d12c9) (w 0x64c55b435f87ce 0x2ade2f285e2954f 0x25524bac30512e9 0x179c1894955890a)) (q (w 0x2b5624289428627 0x23256bc5e90925 0x2612045c08b0006 0x14ac4cd408d85d6) (w 0x2b663a3835e9337 0x294256dc5ad156d 0xe6623e83110732 0x85c352827b05e5))) (q (q (w 0x85e0d4889303be 0x11f626b855910b1 0x1a12287c5530a1d 0x4a2528c72b02ae) (w 0x26fa56ec003000a 0x134c4a74adf869a 0xa9c1794ae1805e 0x2abc10081f295c7)) (q (w 0x2b8c5124ae5843e 0xaac1538a2495cf 0x2bae182852495d3 0x12aa3d4c2e30f51) (w 0x13743d74aed8c46 0x80448487f095df 0x8940d687f30446 0xaac153897e8fe7)))) (q (q (q (w 0x1c44188873895e3 0x2bd6448853c95e7 0x2bde0d681a50fe1 0x17b2575caeb09e1) (w 0x15c4ca4af980b6 0xb8c2b0831295f7 0x141402d81ec8627 0x2bc417a4afd8a0e)) (q (w 0x2c0624c85ca95ff 0x2c581c00d1395 0x2c161168233143e 0x1c005800d0c3d) (w 0xc1a885ec960f 0x1c6c2b0871e9613 0x2c3622085049617 0xb72587c9bd0a2a))) (q (q (w 0x11f634e805108fa 0x140ef8a3505b5 0x2c4626e88fc946b 0x5ec1d2847b0275) (w 0x147c04a808900c2 0x2e429e8541044a 0xaf452c81cd0386 0xb6c41682d903ca)) (q (w 0x9ec46e447b886e 0x8ec0e68a251627 0x9ec4cc88e8962b 0x28de11d8a36962f) (w 0xa741498ae515e9 0x175448487b70de2 0x3bc37284130476 0x39e17380e70cb6)))))) (q (q (q (q (q (w 0x2ba414981e1043d 0x39c3db80ef8476 0x28dc37380bd146e 0xbca073c2e7017a) (w 0x8ec29f8ae501de 0x2ba43db40ef8532 0x8ec1d480890fe6 0x28dc07380ef02f2)) (q (w 0x2f4004823b14e6 0x2f416c8a2881cf 0x1eda073c0e7017e 0x2f416c40ef886e) (w 0x8ec17b40bf817e 0x2abc0ef86908533 0xb9c5748293043e 0xfa149c23b14e6))) (q (q (w 0xa4c3db403f8686 0x3ca149c29901ce 0x29cc073829301de 0x298a073c2990476) (w 0x172c4cc856b1176 0x15041b288750932 0x171c36940f38a7a 0x1504535839301e6)) (q (w 0x1edc52481cd0dba 0x87c11281e70052 0x17540ca8193034e 0xa640a8823b0bc2) (w 0x3bc32c8a2901ce 0x4c40bd40e785d6 0x29ac2e5882d0932 0x23f2079c27b0a82)))) (q (q (q (w 0x254c29242938baa 0x1b442c687f111ba 0xaf413d840b1542 0x13741498a650b3e) (w 0x8940f3807d01e6 0x196414c85d5043e 0x292415e86dd053a 0x1edc077823b146a)) (q (w 0x3ce1758a2901ce 0x13c41828b150a49 0x1eba21bc23b0fe2 0x8ec21b85411602) (w 0x1e942e545c78f6e 0x15043d783b90bc3 0x14cc18289b08fe7 0x1fc40bd87f309e2))) (q (q (w 0x5b4522863c9177 0x79c2e386d31176 0x6bc01380210446 0x196414c815101e6) (w 0xaf413d86dd0006 0x3bc11d8a351492 0xbac51480e70f6e 0x1ebc23c881a81e7)) (q (w 0x214c27844798a82 0x150423c8a909177 0x6bc0f385c71176 0x1b3c04282250446) (w 0x292415e827b01e6 0x8ec07387b7146a 0x3bc514829905d6 0xeb41d4817a81cf))))) (q (q (q (q (w 0xdae1b5806281e7 0x167a2e3c0810149 0x10dc2c686d11542 0xfc1b585c702f6) (w 0x3cc2a0853f09ba 0xa7407782990baa 0x8ec00682b50dba 0x77c07381e514b2)) (q (w 0xfe1758a290f6e 0x5c423c8b110da5 0xad414e86dd007e 0x175400687b704f6) (w 0x3bc32c82990476 0x79452c81df05d6 0x1eba01fc0e71452 0x1edc0e682b908f6))) (q (q (w 0xa6411d81710236 0x28a40f28a5903be 0x7343db443781ce 0xfc21b80f30a82) (w 0xfe07782990476 0x343db81251059 0xa640bc8089156a 0x11e60738a591452)) (q (w 0x3415a88fd0db9 0xbac2ea829d039a 0x11e436987b709ba 0x39c52c80ef0cb2) (w 0xf2c226447985d6 0xee42e2830b024a 0x15041b2817b0fe6 0x171e51487af0a7a)))) (q (q (q (w 0x8940e18217036d 0x5e424c80890b96 0xd9417983550b8e 0x11e429e85410f5e) (w 0x77c07782990476 0x39c51481e514b2 0xa4a01fc2eb007e 0xad436e847b15de)) (q (w 0x1edc369800d053a 0xfc0b8811b086e 0x8ec0f281df14b2 0x3bc32c8a290532) (w 0xb6a01fc0e705d6 0x2962077ca2900a2 0x28a407782179126 0xfc11d822301ce))) (q (q (w 0x88c23e821e807f 0x28a401f81e70476 0x39c01f81e7042e 0xa543db403f9452) (w 0xe0c28240e7807e 0x163c3f840ef8a7e 0x2ba41558201042f 0x39c10f803f0f6e)) (q (w 0xfe01f85850476 0x288a073c2ed12fd 0xb62149c03f0b0a 0x65c3fb843791d6) (w 0x11ee17687dc88f3 0x1405e81b50535 0xbb43fe863a836b 0xa6c013802f10ba))))))) (q (q (q (q (q (q (w 0x92c149817701d6 0x164417a815105e6 0x163c0da847b08f2 0xb6402b8195054e) (w 0x288c3e687f71526 0x11842e640eb807e 0x155223ec51508f7 0x17542bc855585da)) (q (w 0x9fc2aa80d08b8f 0x48c0bd847d0b8e 0x92c17a82930baa 0x6d423c858b05e6) (w 0x1f34549858f05b2 0xfc5118195054e 0x91c41e40d181d6 0x90412380e681d7))) (q (q (w 0x2bc2068c0d1007e 0x39e01f8a2305da 0x1b0213fc8910a81 0xbb4364455585da) (w 0x18ee06882f28b8f 0x15ee290857b1389 0x1b06148820105ad 0x85a364c3a90a7e)) (q (w 0x288c31d82ab01a2 0x1552068c293007e 0x17c2b0858f1422 0xb5c36185c7049a) (w 0x34410085190a42 0x18ec07382ed0d8e 0xfc3e68a230526 0x5e417a403f8bb6)))) (q (q (q (w 0x1e142b08a1c80bf 0x1c005800d0c3e 0x8b40ef8a3881a3 0x2c006818a81cf) (w 0x74416b4217800e 0x155612c88e68527 0x171e04288670721 0xae431dc23305e5)) (q (w 0x1f3655086d08d87 0xb5c449857f04d1 0x1fce24d89c68fbb 0x23fec1e71459) (w 0x112a088c1130222 0x98416b48678246 0x2246554848e84c3 0x22ee256843f0b95))) (q (q (w 0x9860f18261145d 0x2aea47ecaeb0f5d 0xe0c0444909877e 0x112044c50b0d3a) (w 0xd3448e40458622 0x25fe2d6854892a7 0x19524d8c4870cb9 0x1956003800b001a)) (q (w 0x3400580070c41 0x3400381869453 0x2c0038694945f 0x6843674a35801a) (w 0xb9c1674a378e12 0x291629589d89473 0x2926297852b0e65 0x2b423e5c7cb0035))))) (q (q (q (q (w 0x2a042e54a5985ce 0x14d42d5842f116e 0x92c17a85c90a3e 0x12a44cd442f85e6) (w 0x182c1298a1094c7 0x1a442c285810d4a 0x216c51485b305ae 0x2c0038a1d030e)) (q (w 0x15cc10b88e7001a 0x2514217855f0ad2 0x276a10bc2f30482 0x1ac3f7442f85ce) (w 0x276e3a9848a8ae7 0x1b2a508c5b7059d 0x203a532c2e705d2 0xecc185480f8b6a))) (q (q (w 0x26344cd8a2094d7 0x61c4ac84a905ae 0x28a450e81850c16 0x2c473800d000e) (w 0xad428685150a42 0x16042bf82170572 0x85e10b85a10b92 0x168617481a110d5)) (q (w 0x263632f88950da1 0x1bb24cdc06f0e19 0x197a548c5b50b66 0x1b62549c0e501b2) (w 0x1e1a550c6cb03b2 0x2aee005800d000e 0x4f409b804b00c1 0x186173886a8097)))) (q (q (q (w 0xc01381f30445 0x1b92574c1b710d7 0x1b42575c65b01b6 0x2bbe549865901b6) (w 0x2bd60ac815b0c89 0x3a580c2e70421 0x1c305400f8016 0x178a305c00b001a)) (q (w 0x3450e4b118bd2 0x2c560d087ee943b 0x143427d4b1980d6 0x2c060358b0089f7) (w 0x150258dc52b03b2 0x3943654b1d875a 0x2c7e2c4858b0dca 0x2c8647a84ff0a75))) (q (q (w 0x7da591c0e50515 0x10e109820f0086 0xb320fbc29d05e1 0x78c28e4b2585ce) (w 0x2c9e0d088448a3b 0x188c594c4ab0989 0x2cb6128828c9657 0x1c12056c2e7015a)) (q (w 0x1dc3f74b2f80ee 0xb9c2f14b318a62 0x15e440d87709667 0x24bc26689f6966b) (w 0x2cd428a88630616 0x178a2bcc5791036 0x6843994863811e 0x2b461098ad10db2)))))) (q (q (q (q (q (w 0x2cde298852b0e15 0x19e459cc47511e5 0x8e417b4b3b884a 0x2cfe1f4843a967b) (w 0x2d06188852d06f9 0x3262fa80c901f1 0x3e61738aef0291 0x52a2fac1a70449)) (q (w 0x5c42514b4380d6 0x16aa5a2c797066a 0x17942af871d05de 0x19e417185c10b86) (w 0x26d428685b1168a 0xcd42518a8b08a2 0x1e5c18583370a82 0x2c2c2cd45c3919e))) (q (q (w 0x115c2298616968b 0x244e20c891288a7 0x17ca5a3c1d3041d 0x207a5a4c2a1053e) (w 0x1c7c2d8871b1616 0x1fe03f8802903f 0x24d25a5c34d1081 0xd3c1c64b4d869a)) (q (w 0x2c2c2a44b4f80f6 0x2d4e08c85ea96a3 0x19e25aac34d1275 0x8043d74b57822a) (w 0xeec29f4b5994fe 0x8dc118869896b7 0x2d7e2d88b3296bb 0xea448e83070b85)))) (q (q (q (w 0x145c1a4850896c3 0x2d961a6879a96c7 0xec25b3c3ab0945 0x11c6251849f08e2) (w 0x1dec1e88921089d 0x171c2f680650106 0x149c38c823b069a 0xb9c2c3882b0fbe)) (q (w 0x171e2ee85450dca 0x1dca490c2b70d31 0x19e43b9c46302e2 0x1be25b4c10f022a) (w 0x2dae2a28b5f0bca 0x2daa5b6c16905ed 0x12a5b7c6e50b8e 0x22a417a88d104f2))) (q (q (w 0x25d2025c46302e2 0x23cc3bc48d1873a 0x66c1724b7182ee 0x1940a242e5844e) (w 0xb9c16781d105ca 0x211a172c5b10da2 0x2bbc172484785ce 0x2da44688b710cbe)) (q (w 0x2dbc047879b0b0e 0x2dac37242e58dca 0x8b402582bc96d7 0xbdc17a8b710466) (w 0x5c446887671416 0x23c3cd858708c6 0xb94171867916d6 0x2062025c6e50b8e))))) (w 0x144c03282250336 0x1b44173865f15de 0x5cb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,54408008319304680359378960),(13,95663820357678),(14,70427603630808318149271692),(31,63),(33,10048938883754731715258243558865563937642545037318),(34,155187038290210930435637096831234848866338),(37,601703543487052743029612527648),(47,15101001873),(48,517946396499173414),(63,1040445877024596103),(68,71032730772026571004960902),(69,113261375783055),(70,47832447057934),(71,1835103),(77,73148683047310937955098826),(83,96218677321870),(86,265742617134981139),(87,1067481768373346442),(90,1094477524124123270),(95,12550594707),(99,30575915336141758412534769552011272218),(100,64469342855604394662855955021918552082),(104,76171477310752275358351477),(115,842274847426207917),(117,1499305),(119,8707921672962047344783),(121,941366132379713688),(124,64684246648824315490074650),(136,15089733908563463725062),(150,1139545409590984885),(151,1135035764461666505),(160,14832697501),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,99515601338502),(204,194620672491619),(207,4464607518428148195369),(209,10847144907794660253702),(216,819750800968704134),(217,1035927981531660455),(218,569508035411287266775788642451),(219,1035927981128999046),(221,119309226336310),(234,12349317273),(237,1049409090042626104),(238,10994736881380184383498),(246,837765199746654346),(247,1053944579064430763),(248,1053937981860438154),(249,1053944578930204810),(251,11812470841),(253,1121520016837714127),(267,2072825),(269,100067437764751),(272,14564368538),(289,102815746990219),(298,8053899350),(299,11289920815357093109778),(304,9335169523209788121261),(306,837769598330101906),(307,1089973376620331187),(308,1089971177462849682),(319,7674638238574455750712),(329,12550815787),(332,1433760),(370,529893349432977350734220279867),(385,14794739153262386675778),(391,123709823778973),(393,37783433413509930180632605),(394,127557309145291),(408,133605428011155),(427,139103322177743),(429,16980476104),(431,995414828620832910),(437,1067447680156934282),(438,139102986576077),(443,1022377595532795942),(444,15772434637),(459,139104529899677),(460,33249260505578484384784401),(464,116562259992721),(465,123709286916303),(467,788221204657979531),(472,123709286916241),(478,614092012594657280801826586802),(481,1522263958689046546),(482,1522279351851835410),(494,96218408689806),(505,66498926798986497085350028),(506,8929237559253554290893),(531,119311441690777),(535,4501487472134567903279),(539,8633918497494601662635),(540,614086269680446730454357508248),(553,123315045737123898500644930),(565,12349341841),(568,1013428674152865937),(572,8633918500243850543278),(573,16980476129),(574,16980467937),(581,1089992070465749194),(597,194621209395299),(598,136355885244595),(599,1094503917571096746),(600,15705358563),(601,1859799),(602,16242262243),(605,12349317265),(606,13724936101522781667380),(609,1139539913442230472),(623,16980541597),(624,61056436064227560790884384),(625,102815881207961),(634,316950433490448340107867422763),(635,121509659500722),(637,8744670988740275822634),(647,136355885252787),(649,53330005139470),(654,1139539913509134509),(675,1053955574717079606),(682,842273747646120104),(691,544999333096251417),(697,495422350444249105),(700,74962440810703444455882959),(701,1139547061408399533),(715,133603213615274),(716,6309281903255759478798),(720,4243215040154167599151),(724,139104932954293),(734,123709890961608),(737,4564072063239146298613033425616955),(752,16980541640),(757,14351864145614343323654),(758,8486466158039661658246),(759,14942159955973048975366),(760,14315123789751604543522),(761,15089887040847405711394),(762,792729753027199111),(763,12550815901),(764,11548112178695171801122),(765,1139547610023592096),(766,120960171851915),(769,11326598117525976858630),(770,8965959891370995155079),(773,1035926881885814886),(774,2028448957264014187361744988487686),(775,1310865),(776,3285347),(777,139104530170037),(778,1089951383434608754),(779,15052993570294320398402),(780,702641815480746012),(781,3187027),(783,1116972981198831736),(784,1053922586415644778),(786,1090000317541171405),(787,1049465720797520014),(788,837769594638655542),(789,47832447057946),(791,15089733922307694616582),(792,47832715468825),(793,436892598725197841),(796,48384350666807),(797,12349464745),(810,810742502202212376),(811,123709890822301),(823,463919145969926223),(824,139104530301109),(835,1044956623813607624),(836,16980345037),(838,819735405792378934),(840,837749804301860922),(842,927821796849270862),(844,963869287847886934),(845,16711041110),(846,129207784038539),(848,1089988771796639923),(850,819754099772031030),(852,4722915980854969483326),(854,76171477274750968546287816),(856,1135006073687965820),(858,139104060448981),(860,139103993397424),(863,71633577741666679998275676),(864,1067455928440643757),(865,16711540905),(868,68009715147644254257807533),(892,8053997654),(912,7651115062),(931,14832836817),(932,113813011112078),(933,4058562945784431853585),(934,4058747620858488348719),(935,1058459725644046478),(936,129207381934287),(937,119311240405195),(938,977397681265098894),(939,1058448728514674830),(940,33249260347934903160397866),(941,8670987639222433071242),(942,833236307928842328),(943,129205167055002),(944,33249407921889691860066318),(945,1094477525801844870),(946,1013423728900579470),(947,1013430876330262673),(948,8560325194677115814022),(949,3468267139273010126862),(950,1053943479552794762),(951,9335169527057608974507),(952,139103993397456),(953,15100780698),(954,139103993348298),(955,4722929499351238377560),(956,123709555335328),(957,963850593868234838),(958,12349415584),(959,123709555286176),(960,123709823836320),(961,86322065752122),(962,1134987379708313724),(963,1008886590141939808),(964,123709890896079),(965,1139534415280070816),(966,1040449725382910154),(967,139103322103961),(968,139103322218696),(969,139102986281120),(970,9335092949373081411738),(971,123708951314630),(972,138552827412575),(973,14362984543),(974,123709823811744),(975,9335065930524431892640),(976,963870386218524806),(977,11745468576),(978,16980353224),(979,9150593984536427307062),(980,4612231017210392829981),(981,14315123807345938333762),(982,102816753746073),(983,1135035764528513196),(984,102816686686381),(985,67706745750898610778406958),(986,1058448728581857446),(987,1507503),(988,139103322128538),(989,1135030815182258254),(990,1116990023025008686),(991,138555109933185),(992,1117015865105063990),(993,1417376),(994,117659421892654),(995,7674777888649368436870),(996,1441825),(997,102266259095598),(998,9150548930945954291766),(999,113261375381550),(1000,120960373612683),(1001,1040432130981970062),(1002,4722929496052367867966),(1003,1013423727357304998),(1004,136353267253343),(1005,136353804124255),(1006,1121499123767738538),(1007,1035945575864721494),(1008,76472675207517362363056202),(1009,118211057238167),(1010,8634085096041432768608),(1011,47832514355250),(1012,554643081245540164553937305622),(1013,1117019166458519654),(1014,932347939015483531),(1015,495422350444249102),(1016,1117022465396441256),(1017,69521536640073127620591777),(1018,1035930179346415643),(1019,102816619602090),(1020,14564270256),(1021,76171477274750968546296008),(1022,129205167063215),(1023,1053965469784858720),(1024,4722929499351238246456),(1025,1040445877024571527),(1026,1116994424628682904),(1027,381322408580641962601415589930),(1028,4722911482202070384665),(1029,1103514963975757970),(1030,9298212957179056849065),(1031,4243030393119402549274),(1032,127007955288150),(1033,66524144877593),(1034,1035929631336022183),(1035,7933045819780329840790),(1037,14228791503),(1038,30790016974870),(1039,623994927707669796598669860919),(1040,968387732895285383),(1041,129207046365338),(1042,8707872122370828664976),(1043,6530642832140206948366),(1044,113812742193233),(1045,7651246166),(1046,102816753819802),(1047,38690238463185095320100893),(1048,1139531663749259406),(1049,427872754617172006),(1050,16616688732438838669006218255830958086),(1051,2028404384168011861222355525255174),(1052,7674777888649368625296),(1053,1044948926627971215),(1054,12282364073),(1055,36876480744838482845556778),(1056,14765605011),(1057,36876480528639309231087658),(1058,4464503913093844484121),(1059,53199193063047703353057306),(1060,8633913992245169733770),(1061,806178421918326806),(1062,36876480744837932821069866),(1063,9150422825756194070571),(1064,3800308533151081553942),(1065,113812943519879),(1066,33249260347934903093248014),(1067,33249260347934903160397838),(1068,16242229475),(1069,139103993348266),(1070,129206509420686),(1071,3800308533151081578543),(1072,1103448986633388082),(1073,1008876693463351358),(1074,12550750365),(1075,120959836577949),(1076,1058448728581857422),(1077,70729023428980979902242951),(1078,92919471218833),(1079,914289554805743658),(1080,123153356161078),(1081,819708464468508697),(1082,127558450053296),(1083,1310777),(1084,4501523521823851372599),(1085,2040035),(1086,1859767),(1087,139102315430088),(1088,118211057508499),(1089,3800457151388492054542),(1090,14161502355),(1091,9298248997517256466510),(1092,123709823844559),(1093,16980344949),(1094,1117027414004408500),(1095,129206710821018),(1096,5030592243526353851597226603413536),(1097,12550750355),(1098,30790016974873),(1099,436897548205604886),(1100,9298212974773390639305),(1101,4243030392569445408790),(1102,120960373448851),(1103,792729752825897095),(1104,139102986346675),(1105,1013429227600077003),(1106,133605092835482),(1107,1040449725315760270),(1108,12147990681),(1109,129207717478605),(1110,121510599155912),(1111,968388282987135177),(1112,1117022465396703432),(1113,134704738697416),(1114,123709622509772),(1115,136904298930380),(1116,819740897712545817),(1117,1139547059328016539),(1118,120958292803731),(1119,14094540954),(1120,11611144337),(1121,70125371959712635274821724),(1122,932341891634348177),(1123,15101305032),(1124,33248374904215516744073233),(1125,129206576603334),(1126,1116992775226917016),(1127,15101231313),(1128,1035951623716331725),(1129,123709823721632),(1130,8597119600884155211944),(1131,16711393433),(1132,1139547611231781084),(1133,139103993176218),(1134,16980541665),(1135,819734300642893839),(1136,819750799357165583),(1137,391847254589390873),(1138,123709823754385),(1139,98968060395688),(1140,1053963273178300620),(1141,1053937981860438171),(1142,1135037413930541228),(1143,15839592617),(1144,423370802713542678),(1145,123709622419609),(1146,1135035764528881872),(1147,134702725243050),(1148,1089988771796639931),(1149,423370802713567254),(1150,623996741945458425264772317352),(1151,702645114417455128),(1152,114363102093451),(1153,139103993348301),(1154,1139539913509298381),(1155,129207784259723),(1156,10335526995),(1157,3468343704314966097937),(1158,73148646153821141134328012),(1159,1135035764528775372),(1160,3468379731462717677593),(1161,38690090776634817505730592),(1162,101166412464273),(1163,1013422626838913172),(1164,8154037394664548139040),(1165,1035925232752582790),(1166,8486466158589753508040),(1167,38690238350587407785787421),(1168,7896039728446342111318),(1169,4722929493302514794555),(1170,100067235586094),(1171,725131221214117910),(1172,71333117187691151996190752),(1173,932356186829086859),(1174,129208186962093),(1175,129207784562893),(1176,48384350765111),(1177,990907372581347360),(1178,114363102478471),(1179,990839752347803680),(1180,833236307928842344),(1181,123708951314567),(1182,1384608),(1183,15101001881),(1184,1121520017039089872),(1185,3468379733111985086478),(1186,1507497),(1187,109413622153383),(1188,139102986313901),(1189,15906521293),(1190,136901010129049),(1191,1049465169229701254),(1192,96218878656654),(1193,8671005660219488985288),(1194,66526292623385),(1195,4722884457307113766974),(1196,11745444006),(1197,3468267139272808808473),(1198,355818457570426897),(1199,436883250863095830),(1200,115462278439051),(1201,139104530301141),(1202,436896997308817433),(1203,1139544312227045589),(1204,8486322025257252274310),(1205,896312544523829383),(1206,1058473470882119885),(1207,123709354016928),(1208,15637807273),(1209,7637771781922016583734),(1210,1035945575999725773),(1211,9335169520462418518216),(1212,1013430876397346961),(1213,123708816728209),(1214,12507189738243388162054),(1215,563013732814045234),(1216,127005807755318),(1217,101716369547318),(1218,391847256132943886),(1219,66494388463055062129967129),(1220,120960373629133),(1221,98414411309081),(1222,7896026202248525054002),(1223,139103993299117),(1224,16980287642),(1225,1441849),(1226,792729753094414482),(1227,129206508961863),(1228,136355885244596),(1229,8929151935873978343439),(1230,139102315413658),(1231,623996741834759939279327690955),(1232,391847254186729489),(1233,113813011112134),(1234,1117022465396433069),(1235,14765604891),(1236,114912522731674),(1237,85217990074400),(1238,12550619187),(1239,12282208409),(1240,113259898986520),(1241,98416425255046),(1242,15839338695),(1243,15839338672),(1244,15570960529),(1245,102158438038471720364048454),(1246,16980467932),(1247,113813010727054),(1248,1089973926376145066),(1249,53199119357155448965939336),(1250,16980541613),(1251,8486479672687237652682),(1252,129207180632271),(1253,788210208669253766),(1254,129207784562858),(1255,1058462474557808840),(1256,1507501),(1257,134705946730703),(1258,1089992070465708237),(1259,4722884455657577889854),(1260,34760676079559146520109103),(1261,8929215042904819138769),(1262,13557522579),(1263,936862535503929483),(1264,111064097464474),(1265,73147908202978552159813771),(1266,1058470171206344843),(1267,1040445877025063113),(1268,1089992620221554834),(1269,8486511180284925698087),(1270,102815075868817),(1271,833200019615399974),(1272,12349284497),(1273,129758144512207),(1274,133604220297363),(1275,1058460275534569670),(1276,9298280538113918492876),(1277,118211393175753),(1278,1139544310079357082),(1279,1135035762850996366),(1280,139103993274572),(1281,1040449725382910157),(1282,1135035764528775371),(1283,15839584425),(1284,8302030247448095752349),(1285,1121517267387154527),(1286,1049465171377447046),(1287,1035947225669755014),(1288,3947882487940049616922),(1289,136905037045961),(1290,113259361722383),(1291,3468343704315972812822),(1292,927843788289327131),(1293,129207784284330),(1294,1089970077414260850),(1295,98967926202503),(1296,837768498281513018),(1297,12215238719),(1298,810744701695393960),(1299,102816149790893),(1300,1053941280395296874),(1301,842269899086971035),(1302,102816149790890),(1303,810742502403670154),(1304,1139547061408858292),(1305,1058448729185902765),(1306,927840490828922958),(1307,8486430115490425069607),(1308,549472143847800858),(1309,972895730300797075),(1310,38689205319407381053177873),(1311,101716571013289),(1312,1139547060603052205),(1313,102816753819818),(1314,4243233079294842822703),(1315,1053957775351300234),(1316,128658296397871),(1317,8929066406522781909138),(1318,1008906383766847551),(1319,963870387493060671),(1320,1135030261869674529),(1321,7600878270131204579382),(1322,435806883542358030672054009992),(1323,6899879516919020281999),(1324,481917598943272974),(1325,102816485294240),(1326,1058470170803527855),(1327,614092012926716688527107997874),(1328,614091408057942482793086238886),(1329,4243237584543737667631),(1330,102266795712559),(1331,136901010202784),(1332,12215124031),(1333,116562259935377),(1334,9003105606939358675099),(1335,1040428282691043463),(1336,792729753027223687),(1337,96768768532615),(1338,129207784300717),(1339,129207381500043),(1340,70729023428980979902275750),(1341,1053944579802652841),(1342,1135035764461805769),(1343,136905037242544),(1344,9335061429120404750480),(1345,96768768688143),(1346,914332989407846546),(1347,70729060363004822636822699),(1348,15570960553),(1349,123709823844564),(1350,16980541675),(1351,62264992867876677941059626),(1352,128655343706227),(1353,117657945169943),(1354,116562259968145),(1355,120960373448861),(1356,129206576603278),(1357,1013423729169260689),(1358,9150422813659485626426),(1359,83568655515672),(1360,8633913996085943459883),(1361,1008923974476701785),(1362,1117015863091470423),(1363,1135044010999939241),(1364,1117015867252736089),(1365,8634085116382599127127),(1366,8929233021562488823895),(1367,96768768655499),(1368,123708548317337),(1369,123709084262415),(1370,128104850071694),(1371,4612235524109763330110),(1372,16711950489),(1373,1008905284121591904),(1374,1103511113872875695),(1375,100067639173174),(1376,3468267141472033415182),(1377,819754100107386934),(1378,123705796829338),(1379,8302025744398761451680),(1380,1013428127618662560),(1381,4501284810151336230941),(1382,4612235491670747398173),(1383,927841582420713487),(1384,4746653354682745509547569660157966),(1385,11342651537),(1386,391847254589382670),(1387,4464548966684519170080),(1388,121510599188622),(1389,4612231017211601076286),(1390,102265051635847),(1391,129206509060238),(1392,128106460790951),(1393,12282405040),(1394,8744810635517526139046),(1395,824255500577505448),(1396,4746653355894328173782950527434919),(1397,963872585039691799),(1398,224308023345251),(1399,117659959230487),(1400,833266548055834670),(1401,9298194954321929101383),(1402,123154966257689),(1403,9150648010689123573927),(1404,69521130766643865874161798),(1405,792729752087707787),(1406,8707921672960638042284),(1407,824254400864452654),(1408,4058549434985549742097),(1409,54408119017795615619891334),(1410,98967926202510),(1411,1116991675178483832),(1412,8671005660219421343883),(1413,9298249001915302977622),(1414,1062978719844114587),(1415,139103993348251),(1416,4501550550019692281918),(1417,139103321923765),(1418,4058747597217511890958),(1419,74962440774666399421923513),(1420,4058747597217511890961),(1421,481917598943272977),(1422,127557241798801),(1423,133603145498647),(1424,9298203973072566485195),(1425,391847256200241190),(1426,549472143847866394),(1427,36573806464468972835561497),(1428,106994141388997727846457382),(1429,123314639953795221704990758),(1430,2287662007757119340563),(1431,1008919572671488015),(1432,43433930907686),(1433,576527829895462971),(1434,74962440810703444522991823),(1435,128656685785135),(1436,1013431426757140633),(1437,8302030247994227081244),(1438,11745362065),(1439,9150688561780017922200),(1440,3800452665383265624078),(1441,3468267134874963623953),(1442,623994927707701334441653354552),(1443,33247747701406211737231398),(1444,123617129618052973334986786),(1445,129207381909651),(1446,129206576603271),(1447,114363102011531),(1448,5111766447781267970823187885375538),(1449,117570471193471488425607174),(1450,129207717453959),(1451,963856087936098331),(1452,76171514168240217020301483),(1453,129757473013905),(1454,963869288183488598),(1455,576529479162904635),(1456,4665511346542731838906132050133051),(1457,129206509478058),(1458,129206979223647),(1459,1013428677307007121),(1460,1013427569674379291),(1462,11812446361),(1464,123708951330969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573428,get4 s2573428 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573428 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c5b68acb0cf1 0x1b4412982e50b62 0x1c4c5b482cc85cb 0x16c4173823b05ca) (w 0x1c6c37286d104a6 0x2db414e898c859b 0x1b4438d825305e6 0xb8c33c823b0dca)) (q (w 0x2d72166c6e5059a 0xfd2172cb6d1152 0x12c16643f58612 0x19e4172865e8097) (w 0x19e2166c15702b6 0x5640aa865f1152 0x8e411686430d32 0x12c0a882f70466))) (q (q (w 0x171e2c387168097 0x2b1240ccaa90b39 0x38c2f5498d821e 0xe761ce88f28bd7) (w 0x2b2e2d882e71599 0x1502566c2730f6d 0x15144154b6b9036 0x2dbe2b688dc96db)) (q (w 0x1c725b9c027129d 0xd944794b758afe 0x2de61d1849c96ef 0x1c5a5bdc5b51665) (w 0x148434c4b7d8a4e 0x2e06230808e96ff 0x127a5c1c4eb10e9 0x203a215c79d0856)))) (q (q (q (w 0x10b41d8480f85ce 0x172a5c2c49f0942 0x5dc32f4b878ad2 0x2e2614e82a305ea) (w 0x172a49fc2b3127d 0x1ae453d4b8b84f6 0x222c40c4b8d839a 0x1c7c17282f3053a)) (q (w 0x1c4c38e85e90096 0xbcc15980f885cb 0x17345c68b7e81f3 0xb9433c811501f2) (w 0x1c7c0478713059a 0x8ec17986e50096 0xb965c582f281f3 0x45440cc2e712b5))) (q (q (w 0x197c40c86d096ff 0x5c433c811502ee 0x1b9407c823b05ee 0xaf43a88a7a9033) (w 0x1e6c46e827b1332 0xbdc17981771032 0x3e411d804b0e3e 0x23c228889081f3)) (q (w 0x206638e87130bd2 0x1a6422885211251 0xbcc40c82b3056e 0x8ec025871f059a) (w 0x1c4c2f4808f01f2 0x1c7c07c84610e3a 0x12c38f82170096 0x3e629785e28097))))) (q (q (q (q (w 0x165435d852f04a9 0x20660ba84a2859b 0x2c92448c5810e2d 0xc2a056c251015a) (w 0xda629f87f906d2 0xa2a494c45d119d 0xb9c1434b8f95de 0xb9c421882a9723)) (q (w 0x1c7c37285b10da2 0x210e02586bb0a5e 0x1c6a5c9c34d095d 0x7441058b9300c2) (w 0x1c6437286d11086 0x1c0c29787170a56 0x82e02586bb0a62 0x2e5635d852f0b8d))) (q (q (w 0x188c0cc8b93103d 0x210c0e881d31692 0x1b4434b87150416 0x1c5c29587190dca) (w 0x1aec29887030a5e 0x20aa105c71d0096 0x2bbc151881d04a6 0x14bc36881690cbe)) (q (w 0x12c5ca48438e3a 0x188c0cc881e9727 0x14ac34b87150be6 0x1c7c16f82e10a5e) (w 0x17ce0ce828685bf 0x2e4c38d825305be 0x1aec36886e505ce 0x21dc105871d0096)))) (q (q (q (w 0x82c17186791086 0x1b9402586bb0e3e 0xb7e17382ca8417 0x82a40fc24b1639) (w 0x17ca105c04b059a 0x179c49145f38542 0xb9c047871f0e26 0x50c14648438dca)) (q (w 0x82c4214923842a 0x854142814e8417 0x2d4e08b8b529087 0xc64590883909b5) (w 0x10ec2e1824b09ce 0x128459d847506d2 0x19e40b8896f0946 0xea429787170e3e))) (q (q (w 0x170e35d85310e06 0x20e61718115101d 0xb3438d871f0b86 0x1b4429787170b0e) (w 0x16c451c42cd8d76 0x1c7c372820b16d2 0x12c1668b5e8b87 0x1b9438f871d0bca)) (q (w 0xea42504b218416 0x5c4590879b08c6 0x1b942e182e30cf2 0x2d7a2e1c20b0e3e) (w 0x37c2f54b218bca 0x12bc4688b608bd7 0x2c84257c79b16ca 0x170c0e881d90e32)))))) (q (q (q (q (q (w 0xb3438f86bb0e3a 0x170e372804b0416 0x2d7e10a81a11121 0x1b425b0c2410d31) (w 0x25ec45b48439086 0x1ac381864316ce 0x19e40b8884300ee 0xb9c16882cf05c6)) (q (w 0x22da421cb690b62 0x2d9c5058b9388be 0x118c5054b9582f2 0x1ac5af4a0b82e2) (w 0x210c3cd8b950c86 0x2bba421c6d105ce 0xb9c5afc14f1572 0x1b9410585c316d2))) (q (q (w 0x1d3c45b8b66972b 0x1ac381864302f2 0x2e523a7c06500ee 0x76438c874f095e) (w 0x1aec2e1884303a2 0x12c10582cd0e3e 0x2da416844af8dca 0x94c38f85b105ce)) (q (w 0x1c7a2e1c71b0da2 0x129c4bf48439642 0x2c2c4218b650a16 0x210e38d82530e3e) (w 0x2d7a4bfcb691649 0x16c4173897f0586 0x1b4438d82530e3e 0x744421871d0e9e)))) (q (q (q (w 0x170c0ec87190da2 0x203a161c6bb059a 0x282c5b4867905c6 0x210c38e82c30f36) (w 0x170c0e881d90e32 0x82c16684af0e36 0x12c35d86d10dca 0xad417a420b8e3e)) (q (w 0x4576819e8587 0x1dfa0cfc251106a 0x11d445b4251916e 0xa2a166c4a10946) (w 0x85411481431326 0xb9c16784af841e 0x1ae2167c1a10a5e 0x84c263822909ba))) (q (q (w 0x4e29780130032 0x5c10982290d71 0x12ac26284c909ba 0x4c1458b490c46) (w 0xb3c0eb81d3033e 0x1a5c38a86f70e32 0x660d0852f05ce 0xb9c0ec84af1421)) (q (w 0xa7c0098836833f 0xa1c14681d703a6 0x1c5437b82cb0be6 0x4e0d082e70d2e) (w 0x1c6400982530031 0x14bc0d080ad033e 0x17241f685788027 0x1c6438185150b9a))))) (q (q (q (q (w 0x1aec29585310b0e 0x178c00cc20b0096 0x1b9417380130e2e 0x82c02586bb0da2) (w 0x1c4c38e85e9011e 0x26dc4b18a6a8027 0x8ac32185150a7e 0x91c35c40ad8452)) (q (w 0x1454338419f89ba 0x12f20cfc19f0d32 0x12ac20b86110c5a 0x17a4262859b0b3e) (w 0x67c12086b8853f 0x16e414f419f89ba 0xa7e12781a10e3a 0x1c405680731069))) (q (q (w 0x1c5437b8215041e 0x1c7415082e70d2e 0x67c163829f0342 0x16dc2da87190e36) (w 0x1aec10587130bae 0xa7e36886e50096 0x1aec36881a11721 0x4c14f86e50096)) (q (w 0xa865a48b2a853f 0x1a5c38a820f015a 0x68438d871905ce 0x2b40e982a0815b) (w 0x1c540d0819f053e 0x12c35d86d10d2e 0x1c642eb871d0416 0x4c2da871b0b6e)))) (q (q (q (w 0x1b942da882b0dca 0x4e10582170026 0x2b603980710bdd 0xa7e17381f9168d) (w 0x1514279819f1651 0xb9c588871c833f 0x1b9429782170543 0x23c105804b0d76)) (q (w 0x6415042c78e26 0x23c38982c70e2e 0x15ac2e540198dca 0x6416388908543) (w 0x2d24311819e8033 0x1c540d0829f050e 0x1c6436882e70d2e 0x12c35d882b0e36))) (q (q (w 0x4c16085d70416 0x1b9400c85b50b6e 0x642da871b16ea 0x145429f40138dca) (w 0x644b388ce8033 0x19c434c419f8a2a 0x14540cf8241048e 0xa7e0bc8766833f)) (q (w 0x2e3a160c3e706d1 0x2d82163c6d105ce 0xbd449f82f7056e 0x2a22163c2c702ee) (w 0x233c185869909ce 0x148428f856b0ada 0x1c5c23085cd0b96 0x94c38d82c70342))))))) (q (q (q (q (q (q (w 0x1b443728b890da2 0x4c105804b0d76 0x217c38b42c78e3a 0x2e2436882e70b0e) (w 0x12c35d86d10dca 0xb2e163871d0026 0x216c2e484a710c1 0x7440ec87190a2a)) (q (w 0x1c6c5b482e705a2 0x127c5bb85cc859f 0x15021b4c4610942 0xb3c35d44178752) (w 0x1e6c2988b32859f 0x5dc1b444af8e06 0xb1c16582ce897b 0x4c105804b0dca))) (q (q (w 0xb2e3c8849e858f 0x512167c57f058d 0x516173806b02b2 0x190c0bc83ab0bf5) (w 0x197c57784af028a 0x249a0a2cb691572 0x226c14e82f505ce 0x5142e98ab915de)) (q (w 0x1c6c36882e716d2 0x1aec37282c7059e 0x12e009820b0096 0x1c642da819f0e35) (w 0x82c009804b0b6e 0x15c4df40138dca 0x1422025c50b0d3a 0x2a520a2c1fd040a)))) (q (q (q (w 0x8dc5c6419f8766 0xb1e13d85c88417 0xb3e27383b90a81 0x127a1d9c46312f1) (w 0x2e4c25143b9916e 0x5d45c244af8942 0x131e02e813c82eb 0xa9c15588c10d31)) (q (w 0x1c322bcc2f50026 0x95a2e1c73b0a52 0x1b404642578c06 0x17ee0ef87ae8be7) (w 0x1b6a121c1e50485 0x18ac36e46038c56 0x18b6208891e8c23 0x255a34bc20105b5))) (q (q (w 0x275c39e469d8a56 0x1d3e04282248e2b 0x1d9e17d82ff07f9 0x2c60c080b104ad) (w 0x29a12bc08514dd 0x16b439d48378106 0xc443a648438b5e 0x224631586de90c3)) (q (w 0x89a493c06b0299 0x1940464963810a 0x25e6035863692cf 0x25fe298852f0e11) (w 0x1b7a505c5af0e49 0x2343694a118b5e 0x13b4124854094d7 0x8bc1114249875a))))) (q (q (q (q (w 0x78c50d422f83be 0x286e0058a2e89db 0x1b4a4e7c9cf0a09 0x14bc42b4a2f8c56) (w 0x240f8889290af 0x16cc3864a6f84d2 0x10dc16b4a898e16 0x16c28181f0886f)) (q (w 0x17342568697089a 0x11b409185cb05b2 0x13bc2a0444d90ca 0x16c28180ae8d2f) (w 0x2a562aa8436815f 0x1c563a087150e6d 0x185a576c5ad0e35 0x18aa22ac45908aa))) (q (q (w 0x340074459822a 0x9dc473400d800e 0x193c2d6864a801f 0x119c06781349623) (w 0x2c86066813688cf 0x412427c84f0e79 0x17321f7c3e707de 0x17e41524b2988da)) (q (w 0x2cae0fe8a1a8bf3 0x28a25a3c1570ce9 0x1cea5a4ca210b6e 0x2d7e54886ef0b6e) (w 0x1c625b0c24711cd 0x1cfa5b4c71b0b66 0x209c1794b758b66 0x1cfc10b873c96ef)))) (q (q (q (w 0x2e263d682f2970b 0x2e361888411112d 0x2e3e37885b70e79 0x2e460ab815d0c6d) (w 0x1bb25c9c17305ed 0x4544ae4b958b62 0x16dc2d786f2972f 0x1b2c2db86d89733)) (q (w 0x2e7603b86e29737 0x1d0a5cfc15711f5 0x1bba5d0c5b50b62 0x2e865d086f30b5a) (w 0x52c087859905b5 0x2e960aa867a9747 0x6a5abcb570dc9 0x55c3284ba7807e))) (q (q (w 0x14545034ba982b6 0xbcc125817a9757 0x28640a44bad85ea 0x2ec650d82d6975f) (w 0x5345d9c06b0c7d 0x249e06d8926976b 0x2ed25dbc45b0d05 0x2edc3a24bb595d6)) (q (w 0x238c0358634976f 0x2d0c3214bb98296 0x2eee079853e9687 0x2ef60ae815b0c69) (w 0xbc25dfc2ab0ef9 0x2e525e0c16d047e 0x1ac56a4b959732 0x2f1617686491787)))))) (q (q (q (q (q (w 0x261a3adc34d0eb5 0x24660ad891902b6 0x2eba4c3c16d0c1d 0x24625d7c2ed142e) (w 0x15ea48cc2ed0826 0x145457e457b832e 0x163c2bd885915fb 0x210c5ba8742978f)) (q (w 0xbd40988bac9087 0x286c1538479137a 0x15ec2aa82d705b2 0x2e5439f4b75842e) (w 0x16dc3994b959732 0x26443504b998dd6 0x48c2368a9705b2 0x2f260b688c08d43))) (q (q (w 0x1cfa269c4d30a81 0x3e25e5c6f303b2 0x1c7c38b8bcd8b5a 0xa042c8858f0e42) (w 0x1c725e7c91905da 0x106c5e8c5910b0a 0x11e612c847897a7 0x178a580cb010c99)) (q (w 0x3ac5ba4bd59492 0x13e428685cc96eb 0x123c0ec84a908a2 0x14bc5af86e50e32) (w 0x15ec38b8b7515fa 0x162c2c7872110fa 0x122410482810b22 0x85c48c815b01ee)))) (q (q (q (w 0x13e648c8bd3179e 0x1eba48cc16d026d 0x2dd60c9824709d2 0xbd25e7c2ed0bc5) (w 0x22a40064bd382a2 0x19225ebc15d1722 0x2d5c5a14bd993e2 0x2edc2474b5785da)) (q (w 0x2f6e13a8108976f 0x19ac33185b101f1 0x3e627c82ed0cb6 0x1cd433e83130e6d) (w 0x2f3c29786eb0e72 0x1ac56043139742 0x2b06378864d0d06 0x3e42c581d50625))) (q (q (w 0x19f207cc5850b1e 0x14bc43143139596 0xbb4244858f0cc6 0xab4335865b0b62) (w 0x18d207cc0f909f2 0xbcc25d82290e96 0xaac2bd865490c7 0x14ac0ec8863054e)) (q (w 0x196c2c58bc70cca 0x85c27c82ed0412 0x15ea431c9af01f2 0xaac32a89af8b16) (w 0x122410b8bad054e 0x2b2e27c886301f2 0xab410b89f11581 0xbb407c88631596))))) (q (q (q (q (w 0x3e41048bc690c7 0x3e62c588630b2a 0x163c07c8b5f17a9 0xab45e9858b05da) (w 0x1f5433340f99596 0x1d045e687368fab 0xbb42c585850e8a 0x162c3ea48638b1e)) (q (w 0x198c297866b05da 0x24523eac4f90b1e 0x61c2854ac182e6 0x28742d686b09597) (w 0x8440358b1097ab 0x1fdc57181d10452 0x162c17685e317aa 0xab44f880f913a2))) (q (q (w 0x18b438b47f78faa 0x1fdc29787390cfa 0x1f5415681d510c6 0x1c7a316c5910b1e) (w 0xab44a247f78b5a 0xab45e987d50c5a 0x2c3c23c462d8faa 0x155416b82d91436)) (q (w 0x218e42c89d10fab 0x18b4104858b0b1e 0x2516179824701f2 0xbb42c589570ccd) (w 0xabc13086650a56 0x3e415582a70caa 0x13e44a282ad0c5a 0x163c123886281f3)))) (q (q (q (w 0x2aac38c426185e6 0x1934037870e89f3 0x218e4cd864a8c5b 0xb421b5c20706d5) (w 0x120c5a042d185ce 0x12062408b9e928b 0xe624cdc2170af5 0xbac4ad43998a62)) (q (w 0x11fe23f891292b7 0x20ba430c52d10c1 0x11bc2e5482f8b62 0x6d606081b49227) (w 0x2e0a217c5b7085d 0xba442b4aab860e 0x2c462f4859c90af 0x2b425a0c5310421))) (q (q (w 0x60441a4ad185ce 0x285e2438a16906b 0xb6a5c1c2e90519 0xb9c0634b9f8882) (w 0x248e1768922818f 0x2c8a022c4830089 0xb9c44d448385d6 0x11fe2f4847e9137)) (q (w 0x2b42489c56b1225 0xbb450b4ad19492 0xa445198bb09647 0x28ce1c985408523) (w 0x2ec25eac2011435 0x1a240964bb191ce 0xbd2096c7a50b96 0x3ac55d4bdd854e)))))))) (q (q (q (q (q (q (q (w 0x2f862bd847917bf 0x19ea5f1c06f1289 0x36c08a866102d2 0x3e45e6872a97cb) (w 0x3e4393858f0e46 0x249c3284bcd85da 0x2f0c33349278c6e 0x2f0c3314be78c96)) (q (w 0xbb4297858f0c8e 0x193c5e1866a97d3 0xbb45f48bcf0b5a 0x1c5a5e7c2ed17ce) (w 0x16b42f1852f0b1e 0xbb45e7871f0e36 0x5445e6817902ee 0x105431a4bcd8b16))) (q (q (w 0xa9c1484bcf8c9a 0x1b9a130c2610556 0x19ec148c11517c2 0x52c06d866102d2) (w 0x238a5f0c151029a 0x5b4330867b0522 0x2f84035864502e6 0x54407c82090e26)) (q (w 0x8045b0883c8523 0x28c416d82d917aa 0x43c5dc8b42907b 0x5441048479107a) (w 0x2f34148817702f2 0x4545da483d85da 0x2d5c493cbb9124e 0x5c40bc8177107a)))) (q (q (q (w 0x2f3417681510522 0x20f6350817a8523 0xab417982291745 0x3e4322806b107a) (w 0x20f65e682ed02a2 0x194382899707f5 0x198406d814d1646 0x20f44cbc1731552)) (q (w 0x1c4c14882ed02a2 0x2f940a5483d81f2 0x19125a1c151029a 0x1b9c5a1806b132e) (w 0x54407c8713107a 0x98241ec29105da 0xa465e682910412 0x196a493c2ed124d))) (q (q (w 0x249c5ab49978b6a 0x5c40bc81770522 0x1c8a148c151107a 0x984524483d8b1e) (w 0x1c62130c2090b1e 0x2f1c2958665178a 0x20f40bc817704c2 0x3e410482910a5e)) (q (w 0x196a130cbcd02a2 0x982148c6650b6e 0x10ea130c5850b16 0x28e241ec4a312de) (w 0x2a74372492785c6 0x2c1c404869892df 0xa9c120865501a2 0x2efc17a82f7053a))))) (q (q (q (q (w 0x20260ac863681a3 0x128254ec1530d09 0xab417a49db93b6 0x2d5e47984a29687) (w 0x202647f81531011 0x23fe24f842d0f39 0x9845a1826101a1 0x22342e540d18b0a)) (q (w 0x2aec2308b43893e 0x2f745df87c301f2 0x3462c2826101a2 0x1992130c7670ded) (w 0x1e4a3b3c719082a 0x1184250479388c2 0x3462c580d096c3 0x1b9a5d1c07d02f5))) (q (q (w 0x198a5dac6e50822 0x9fa5dcc717082a 0xa9c512822f012a 0x5ec5d6823b053a) (w 0x2aa407580d1174e 0x8bc5db8728845f 0x2e9a117c1511552 0xb5213fc2ad0f6e)) (q (w 0x8bc0d5828f0f06 0x1fc45128201043e 0x2e9c3db823b054e 0x34413f80eb057e) (w 0x1cfc4eb8738845f 0x1cec2938734851f 0x1cfc2938738855b 0x1e0e5be871885ab)))) (q (q (q (w 0x178c156880105a9 0x250c33442d59742 0x19401f82d50e3a 0x289410085190446) (w 0x8ec14e82a70fe2 0x54411787cb0f6e 0x34413f8aa901d6 0x23f43f8422f8b1e)) (q (w 0xb56296871084ff 0x1edc57180e71449 0x2692073c23b01d6 0x23f610f82010b1e) (w 0x2e842f188010559 0xa3e14787429287 0x250c3b386a91771 0x6b428c828f0e2a))) (q (q (w 0xa7451288fd15ee 0x5dc07587b715c6 0x6c0738ba10476 0x8be11780d1007e) (w 0x2b52147ca0d0a81 0x193c335871100da 0x2e9432246a98e3e 0x54c33e47159722)) (q (w 0x1f0c14c8afe91fb 0x19f2117c0d1045e 0x1c5c37586631222 0x8be2c5822e9223) (w 0x250e39584110e3d 0x269637685270dd5 0x2bde33e85270cfd 0x19ea57fc06b0c91)))))) (q (q (q (q (q (w 0x8641c64b7d82a6 0x16441174b918a12 0x2e962b08548845f 0x1a021e6c3cd0889) (w 0x1c225d3c66702a6 0xb5439c4bad8a52 0x21642bd87d485ab 0x1f56117858b01d6)) (q (w 0x3ac11d8a4115cd 0x1f5611787d515cf 0x1d2a5dbc7910b99 0x16440684bb983b2) (w 0x87a068c7d50f96 0x16d439347d594f2 0x19456f4a798dce 0x1bc25e6c10f178b))) (q (q (w 0x2ed43784be18b6a 0x2f961df8954976b 0x25bc5c785b70ecd 0x25be11982f88ecf) (w 0x2f9e37385b70e49 0x3425f4c19b1091 0x2962068c22f15ce 0x11dc5a1422f80de)) (q (w 0xbdc29b85cc9687 0x3425f5c4770942 0x16c11140d18b1e 0x241e0f4890697db) (w 0x1b8a0b3c1670265 0x11b42244bef8b6a 0x2fce1a685ec97e3 0xc2a4efc05b13bd)))) (q (q (q (w 0x15ec57e497792ee 0xc241cf897697eb 0x1a5e40d869697ef 0x2fe6375852d0dc5) (w 0x2fee19a83390211 0x1c7a5d6cbad0e65 0x16cc3334aed95da 0x16cc3994bfd8cca)) (q (w 0x206c1c44bff8e6a 0x149c296870a9803 0x246c2a04bad975a 0x3040da829b038e) (w 0x1442f641b5817a 0x16c4388491b80b2 0x30165ce80771807 0x2a62603c347088d))) (q (q (w 0xd144264c09875a 0x2d3e1d68b4e909b 0x1c62605c3c90745 0x14dc17b4c0d890a) (w 0x2fae0b88bea981f 0x24ea608c463061d 0x1b9425481d910de 0x303424287210e2e)) (q (w 0x1f142c78281011e 0x1e6c001875b0f36 0x274c46e486f90fa 0x2145aa88489827) (w 0xc047886f0356 0x2e043f0486f8f36 0x24ec1a285d90bba 0x1b222eec08f0f36))))) (q (q (q (q (w 0x11e400389d10482 0x17743fd8a0509de 0x121439087170952 0x1614140893b0752) (w 0x163c4688c0d10de 0x1a2eec08f0f36 0x8dc3fd87e1825a 0x8940ef83a910a6)) (q (w 0x17740d5808512c6 0x1614047858f11a2 0x1e6c5aa886f0f36 0x22d404741ab811e) (w 0x1fee24387088bbb 0x21be04783a31269 0x1a520d5c5910355 0x121c3884b81890e))) (q (q (w 0x305e242877a982b 0x2b9260cc4850e2d 0x49c4f14c1b852a 0x11741e949e38012) (w 0xf4e047844f0896 0x2aba60ec4870e19 0x223446e4c1f8336 0xd842454c21832e)) (q (w 0x162c1e943618612 0x6ac60b834f1202 0x6d21e9c08f0752 0x25dc2788221039a) (w 0x1f1c0498b1d0ff2 0x22dc5078ae7071e 0x6ac23088890942 0xf4c04783a912ea)))) (q (q (q (w 0x1fcc5b2899e836b 0x23c1d48975116e 0x16f45b288988443 0x25d43bc84a1138e) (w 0x21a2dec08f0752 0x117418589ff02f2 0x25d42de82211112 0x21d23f9c08f0752)) (q (w 0x232c0438a0d0126 0xea40d587f317e6 0x222422e83d30012 0x23c0da85bd0442) (w 0x1edc60d8bba87a7 0x25d45b880e70476 0x88444484630752 0xf4c04781b50b7a))) (q (q (w 0x283410c887481cf 0x2d945f988cb0a16 0x11741e9887d01ce 0x6d42de82211112) (w 0x39e04783a90356 0x6ae20e842112ed 0x39a0dac3a90846 0xcfc50240e78b22)) (q (w 0xf4e4e3834d0d5a 0x163c2c880e70f35 0xd3c480844a81cf 0x22661e7889c8fe7) (w 0x11124cfc4870dc5 0x22d258ec8e906a6 0x1214372436d86da 0x39c24386ce8dcb))))))) (q (q (q (q (q (q (w 0x1a244008c14890f 0x22d42058c1d0ba6 0x127421289b10546 0x1e6c04789410fb2) (w 0x26244744801890e 0x262614e889a9283 0x23c15181771361 0xf1c46749b1890e)) (q (w 0x23c40089411777 0x100445548018f36 0x2f42044941916a 0xca63cd83291702) (w 0x23c15f817115b9 0x20ce41984869703 0x26c4419824d05ad 0x140c51587cf0342))) (q (q (w 0x220a419c4870a6e 0x7440f387cf1566 0x2e044cf88330a0e 0x1fec24383b50652) (w 0x1114224849f093a 0x2eec04788ab163a 0x2504047849d0f36 0x16342c187d9011e)) (q (w 0xca6400879b0966 0x17721dac0d91135 0xffc1c44487868e 0x12741948487088a) (w 0x121436845dd811e 0x174c3bb47cf81ce 0x1ddc242882a8eef 0x88448784bf09ba)))) (q (q (q (w 0x22dc3ed87990816 0x23c25085dd07ea 0x121400942218652 0xca45b2809a8eef) (w 0x139c27487e08137 0x200c192802709b6 0x308425a80e70b26 0xfd445b809b0442)) (q (w 0x88619485dd011e 0x88460b889d0eed 0xca42ee87f301ce 0xe3c10d8a608443) (w 0x10ec19f83350ff2 0x26c25a822107be 0xfd407388f3116e 0x127404783290bba))) (q (q (w 0xca404783a9011e 0x8861e383a28137 0x172a194c34f13c5 0x162404d45dd93a6) (w 0xf4c2c3809a8eef 0x305a3edc7770f36 0x1e6c3f98841126a 0x23c1d487da8fc3)) (q (w 0x1e6c44487770f36 0xb5a3edc777011e 0x296437282470c0a 0x1e6c3e287c703e2) (w 0x19411d8229181a 0x1fe43aa89490126 0x1fcc2508977066a 0x26c3bb879b0b0e))))) (q (q (q (q (w 0xa8404787db093a 0xe8a302c7db0136 0x1ddc3cd86051226 0x15fc04d808f0fb6) (w 0x302c3f046058136 0x1ddc3cd8b650ea2 0x26e04d808f0c0a 0x26c4302c5830fb1)) (q (w 0x26c22f88b50946 0x174c4614755811e 0x76c04d84510bb2 0x118460a85610ba6) (w 0x1d5460e809b011e 0x1edc04341db8c0a 0x121c1c4460582f2 0x9fa1c4c1db0806))) (q (q (w 0x39c302880505de 0x100e04d808f08c2 0x16342c184a316e2 0x11844658a0509de) (w 0x10f4204838f004a 0x27ec1a78389062e 0x26c22e845f0616 0x24a42c481db011e)) (q (w 0x19e20edc09b011e 0x26c0478463090a 0x232c53e438983b6 0x118407385930632) (w 0x117c185879b0f12 0x76c047809b08ba 0x121e10c8086890b 0x21bc4f2850b0126)))) (q (q (q (w 0x27e4555834d1532 0x1174185878908c2 0x121445b877910f6 0x76c3cd809b08be) (w 0xaf43b64485811e 0x1d8c12e8b71010a 0x157c372855d05b6 0x17642e985bb105e)) (q (w 0xe243cc845101ce 0x27fc24285870962 0xd3c220843d09de 0x118447a83370f2e) (w 0x117422f830b0f12 0x76c3cd808f0136 0xb6c12e8b2a81cf 0x1e6417186e505b2))) (q (q (w 0x26c047846103b6 0x1b921c4c4850712 0x1f1412e888303b2 0x100c120823b000e) (w 0x303460c87cf16e2 0x15741a789ff00ca 0x14fc1c485bf0abe 0x13bc22080e70a1a)) (q (w 0x174c2de879908a2 0xcdc3cb843d0bb2 0xc2c3c4846111ea 0x1e6c047845d08be) (w 0x161c258809b03b6 0x121c28540e7890a 0x8ec043438993ca 0xe242ab844f1202)))))) (q (q (q (q (q (w 0x21bc54c87690126 0x117c18588cb066e 0xd344e3877908ba 0x1e24242858701ce) (w 0x23c0ed879b0136 0x24e21e838a811f 0x23e242857f011d 0x296204dc41d0985)) (q (w 0x105432e40e780ca 0xe2e16c8bf483b7 0x28c054820300c5 0x100e0f289688407) (w 0x34a1b2c36511b1 0x9e406a40bb8176 0x178a069c1050216 0x2b9429f40d5811e))) (q (q (w 0x1b2c42b86ea820b 0x2ef457a866084f3 0x1216047848e882b 0x299a243c08f1479) (w 0x261c31e448f848e 0x1f0c1618aba8987 0xedc25142c3891e 0x16f60478b328b77)) (q (w 0x1242166c1710599 0xadc4b74491811e 0xede1db88188ba7 0xb3a0a4c08f0291) (w 0x14544db45d9847a 0x181604788f08bc7 0x1b9638285e90e1d 0x1d5655d85e9160d)))) (q (q (q (w 0x19fa3b4c2470482 0x17a439244818902 0xafc3e581d9109e 0x5e42dd4777811e) (w 0x1e6606c81488b77 0x1e423cdc16d1679 0x68431e47c58842 0x77c47347cf8c8e)) (q (w 0x90c05a47d984ba 0xb6c3ec82d8816b 0x1f6e0d7889e8fb3 0x17d20a5c08f0295) (w 0x179c38847e1846e 0x7445a047f38e0a 0x46c0c382d68ff7 0x2d612180b50ec6))) (q (q (w 0x61a08dc1690579 0x8a4547480183ca 0x2066047895a9007 0x52a417c0fd0265) (w 0x23c3b5483380ee 0x21be4ae863c8ed7 0x1edc11d8a270f59 0x227e1238b2a9107)) (q (w 0x1cf2443c8870e1d 0x532461c70f0a52 0x23c1fb414d811e 0x124e047849287ef) (w 0x53a0a3c08f028d 0x23c246414f811e 0xfee04783fa891b 0xfe21fec08f07f9))))) (q (q (q (q (w 0x23c1bd43f9811e 0xdf6047837c86f7 0x2b6a1bfc08f06fd 0x23c47d48d9811e) (w 0x23ee0478ab691e3 0x2dea480c08f1375 0x23c00d4913811e 0x24d604789d68037)) (q (w 0x255a4a4c08f15ad 0x23c3e54957811e 0x256e0478b7e8f97 0x242a34ec08f0d39) (w 0x23c07c490b811e 0x2446047891081f3 0x2eba48fc08f123d 0x23c130496f811e))) (q (q (w 0x34604780d084c3 0x352047c08f09c1 0x85c3a144e18a4e 0x2c6436249778bce) (w 0x8a4125823b0c96 0x161436d85d11556 0xc524cfc5810e6a 0xc561d488b70b46)) (q (w 0xc544d8c8c71111 0x160c2c0899f123a 0x175456a43158752 0x192c03681770cce) (w 0x54418a870d02f2 0x2574325469b8d36 0x12be34d84ae933f 0x1be42c089450e69)))) (q (q (q (w 0xe4c18a870d0b2a 0x4540a5469b895e 0x192c036869a8df3 0xc5438684af0776) (w 0x12be11d801a862b 0x2e0a34dc30d07f5 0xefc1fc49bb8342 0x274e577814c938f)) (q (w 0x51628c81450a7d 0x150a18ac57f0629 0x23b60c981c911da 0x5324ebc31107f9) (w 0x1f9c32c4a058baa 0x1a62530c65f147b 0xe4c3058a35128a 0x222424e8575142a))) (q (q (w 0x15d612082471516 0xe22533ca151409 0x299c1a68a991276 0x16ac2ba849911ea) (w 0x5442c0887b042e 0x1edc00d82f302f2 0x160c17a8aef0baa 0x12722bac5851572)) (q (w 0x15d42758539118e 0xd141bd457585e6 0x22da49dc4450b57 0x126c24b853b06c2) (w 0x15142ba85a305ea 0x5321b0c583062a 0x2bbc0a885d51566 0x169417785410576))))))))) (q (q (q (q (q (q (q (q (w 0x6da24dc5830b0a 0x15d64ac8223004e 0x2f542ba849b0035 0x16142ea82ef0a7a) (w 0x169415a82b90b02 0x1dfc463449b86c2 0xd842d3849b0856 0x126e18883fa86c3)) (q (w 0x168e15c82b51449 0x256610f8b730445 0x190a533c06b0299 0x2f5429e4a7d80d6) (w 0x2702547c5a51382 0x2702555c2f3056a 0x168c1794ab7832e 0x2aac56bc1df1573))) (q (q (w 0xdf6186837c9557 0x2b6e03681590299 0x127a57ac8c7093d 0x43c0a44b1d88c6) (w 0x2d06032814c9667 0x128a5b2c4630d01 0xe4c2484b718582 0x2dee1c9849296e7)) (q (w 0x18361ec80b30c19 0x28725bfc53101a9 0x3340508bc1048a 0x287207dc0fb01fa) (w 0x91408680fd8566 0x28409e8747047e 0x12ea051c0fb0146 0x1741228a1d0566)))) (q (q (q (w 0xadc07e4b818d02 0x2e045d7c2f101fb 0x9400f80a300ba 0x199c05e81210c2a) (w 0x27c200fc6810c96 0x28e340805d01fa 0x1a0405180fb0265 0x287406681328147)) (q (w 0x3ee5d78091048a 0x3ec02e882f1781 0x192c340801f0146 0x56c0ae81570cce) (w 0x245450e401f82a2 0x22a450e40a3819a 0x28c07e81030072 0x192c3408bc901fa))) (q (q (w 0x7c0a8815d02ae 0x7c0ad8666803f 0xe604e813c803f 0x28e1768077029d) (w 0xeec07dc2c10941 0x544099c4710496 0x192a238c01f0e4e 0x11c6333847102b2)) (q (w 0x2e9a417c58501a1 0x231c250447188e2 0x192c0aa8680922b 0x3f40a8823f122e) (w 0x40400f872711e6 0x2f4c0a882f708e2 0x192c0aa8b649703 0x2e0424f82f7047e))))) (q (q (q (q (w 0x1c9c0a88bd301fa 0x2bea00fc471003e 0xcd446544718012 0x25dc3a0433b8676) (w 0x20c0c449778bd2 0xe4c4a44afb92c6 0x14542f18bb696cb 0x1aa62ea86a89703)) (q (w 0x2c0a312c5450c49 0xdaa581c00b000e 0x13e1c680a5009e 0xdae3228b1b0e49) (w 0x7cc001808315f1 0x290c4e04af983de 0x7c402d89e29637 0xf7c50088e893c7))) (q (q (w 0x157443e8a5e974f 0x2ebe230890c94bf 0x127a239c4730d11 0xb2a5dbc47702de) (w 0x145447442cb8efe 0x1184545477f8a3e 0x13ae27585409777 0xdea0f7c9e303dd)) (q (w 0x1ac0a549e38726 0x9e65688278977b 0xd6a568c5270e49 0x8c45134bd38a2a) (w 0x302e014875697e7 0x30362f2899b0e3d 0x28b260ac3ad0a7d 0x30660f38c178476)))) (q (q (q (w 0x15e260dca7d0295 0x48c416457982a2 0xacc32f81530cf2 0x15e60a8857905ea) (w 0x15e434c824505ed 0x1c4a2bcc1511182 0x30762bc864302ba 0x12841b383f303a9)) (q (w 0x30740a888f31676 0x30740a88b1d0256 0x7565bf87028257 0x190c09581550cf1) (w 0x56432f412b8af2 0x4ae2bc86430256 0xd9e558865711fd 0x15021f9c0650295))) (q (q (w 0x4ac248457989d2 0xa601483269677 0x352193caef142d 0x4ac4e94b7f8b5e) (w 0x306e0878c1a93a7 0x9a260ec5ad01a9 0x10cc1db4c21818a 0x308e0ba8791076f)) (q (w 0x30960a4810f1059 0x24823b7c76f1635 0x4ac19349218566 0x309e52780d4864f) (w 0xbca4b1c1af12c5 0xe1426d4c29856e 0x6a4615c2250a82 0x2d7634c8b5d09d2)))))) (q (q (q (q (q (w 0x216a616c8f70b91 0xb1c5184c2f83ce 0x1c5c3c1883e9863 0x1e0e5b487190e36) (w 0x30bc5b4803f01a9 0x1e4427384169867 0x1c4c5518484986b 0x9ec2e58451186a)) (q (w 0x30cc294870316ba 0x744618850d0f06 0x8ec44182f3145a 0x30bc38c812b1336) (w 0x2e2a3c1c5950026 0x8ec1798b5d186a 0x2a8c48587029547 0xbdc0bc86430256))) (q (q (w 0x20fc38b4aa38476 0x744577850d1546 0x1c4c1798a2d1862 0x17a4606823b1106) (w 0x1c6438d85d10baa 0x16540098c2f16d2 0xccc01447838f06 0x6a42bc822509b6)) (q (w 0x85c38e402989d2 0x12fc12a47838f06 0x4c29a8a2c9107 0x141c29b8a2c9547) (w 0x8ec551854103ce 0x2a8e00981e70a0e 0x1eda5aecc170025 0x5ac1b349399272)))) (q (q (q (w 0x1ebc26e893886cf 0x2a8c5ae81df0476 0x4c44185e51616 0x164a441c7830e3e) (w 0xdea49cc8830b2a 0xe0c1a287030fbe 0x1504032850b0726 0x15d44ac8223154e)) (q (w 0xdec11d8ad686f7 0x4c49c871d0476 0x12d21bdc8830f06 0xdee009837b1832) (w 0x4ac40d895d0e05 0x132e265853a8f07 0xb64321810f0f06 0xfb417982770496))) (q (q (w 0x17342e48c311462 0x293c0098515042e 0x1e0e42c84b506f6 0x1c72265c4cb10b1) (w 0xb5c2c0824d16a2 0x2164253871b0a02 0x4c3c18aed096a 0x2aa41518b108fbf)) (q (w 0x116c33c88a90cbe 0x75232fc5950e26 0x197c24848838752 0x2c2c2f288830e26) (w 0xe4c576871f0256 0x1b443ef84cb1022 0x21641bd86bb149e 0x281c34c44cb8f06))))) (q (q (q (q (w 0x132c4e081e30a02 0x132e00984b510b2 0xdec35d8a4f03a9 0x116c433867883ab) (w 0x4ac60d465f88a2 0x1f7e1bd8c268f07 0xea438983931675 0xd340ea481183aa)) (q (w 0x1aec3ef852b0e32 0x197c38f486786f6 0x219c28285151022 0x1c4c3ef852b0e32) (w 0x1aec00981d50752 0x190a0eac4cb06f6 0x11840cf8713090e 0x1c0c4de845108ca))) (q (q (w 0x2bb428a8505069a 0x132c09581d516d2 0x110413b838a83ab 0x1a642e685a90b92) (w 0x1dc40f185050396 0x2bb442d85150032 0x35400984cb06f6 0x14c40ea8a4f03c7)) (q (w 0xe2e1bd86bb0e06 0x293c1c58b6901a9 0xdec35d87030a62 0x73454382bc8717) (w 0x150417987ad1636 0x1f7a243c99b042e 0xe3a2d4c71b0b66 0xe3232fc4db0436)))) (q (q (q (w 0x1dec44985030712 0x1c621c4c65f064a 0xdec52785a903c6 0x27941c445a983aa) (w 0x150429d84cb103e 0x14ac38b87190026 0xdec35d85a90a5e 0x3521c4c38b03aa)) (q (w 0x1c645b485a98a56 0x1c7426e8b448ee3 0xe24179829d09ca 0x1dec28a84868ef7) (w 0x7541bd80130a7e 0x1f7e2bb85c88ef7 0xe243bd853513e5 0x1c62408c4cb0716))) (q (q (w 0x1f7c57688110b52 0x1dec12085350d32 0x13a41bd86bb149e 0x273c3b847df8712) (w 0x1aec527877b0a6a 0x139c1c584cb06f6 0x1c621c5c7df0712 0x78c297871b13b2)) (q (w 0x13741c587170a5e 0x293c36881d50712 0x1c4a0eac37b0d76 0x17942f3871d06c2) (w 0x20b428a88ea83c7 0x274a1c4c2c71486 0x24fc1c4805f14fa 0x266c1bd86bb149e))))))) (q (q (q (q (q (q (w 0x85c38e85e90e26 0x75400981e30e3e 0x2402b8a4a80bf 0x145412381f105e6) (w 0x17c51886991382 0x78c38f82171336 0x17e009837b03aa 0x4ac3898aa91291)) (q (w 0x126415041d58e3a 0x15041c981d510ea 0x73415b82f7042e 0x17c34c824705e6) (w 0x9042c387f083ab 0x85c02f81930a42 0x145421f8a5e83c7 0x15b416c85c90b96))) (q (q (w 0x85c0f181d504ba 0x16a20eac01300be 0x161c13f41e38b5e 0x28b40e685a303ce) (w 0x293c11d87b717e6 0xa860ea801300be 0xa1c126829310a9 0x161c38b81a10a5e)) (q (w 0x2fcc32186bb00d6 0x17c368892102e6 0xa4e14e80130542 0xa4c5778c250579) (w 0x4c09582f705e6 0x17a149c9710542 0x1d62149c2930afe 0x7442e3837b8a5e)))) (q (q (q (w 0x90434c825d05ae 0xa84009805f0da2 0x12bc14981cb0452 0x20aa0e5c2a10526) (w 0x97416b81d106f6 0x1b4412382410d32 0x8a4009805f0a8a 0xa4e11d86bb149e)) (q (w 0xa74150c9f115dd 0xa1e3688287051a 0xbca1c5c17715dd 0x93417481a113de) (w 0x285a24cc6d10526 0xa0e174812b0506 0xc9c49081730f85 0x1c0c141828b0542))) (q (q (w 0xba40e5881f050e 0xb62141c6d10342 0xba400982830f06 0xeec4dc42838da2) (w 0x2db424c8282850f 0x17ec516405f80be 0x7540e58c190507 0x4c02f86bb0526)) (q (w 0x17e15987b68027 0x1f020e5c47d0dbd 0x1b742f286df08c2 0x10dc52c86ca83ab) (w 0x8a411d88e10d66 0xfa4185850f0ff2 0x1b643e0829f1112 0x7542e5851f0a42))))) (q (q (q (q (w 0xa4e36e85e50dbe 0x18f403787610d95 0x92c45086b3086e 0x1b641148abf0476) (w 0x2c5c17942a18a42 0x172c14986cf0542 0x17542e8851f03aa 0x11ec36e85e50dbe)) (q (w 0x1b742f286df0f82 0x1f0436e85e50396 0x756470814c8397 0xa4e31e8b970ce5) (w 0xa860a8817902e2 0x12c445884ff1239 0x185a193c4b310f6 0x2caa24cc40d081e))) (q (q (w 0x12be17b82f50392 0x1b7a265c5e7123d 0x22d444445c7842e 0xbe40a8814a8bf7) (w 0x12d426d461785ce 0x15b42c946438b0e 0x1aee29680d48d33 0x128425183351159)) (q (w 0x2b6a368c38d071e 0x26a381c5d501b6 0x12b416c409b8842 0x1c5e23085cb0892) (w 0x1d662228a850891 0x20ba14bc29705b9 0x7c04647618baa 0xe5c35047718db6)))) (q (q (q (w 0x1a862a982d8872f 0x1efc29082410fe1 0x1dee2c3857f0326 0xbda3c1c99b0f7d) (w 0xb8c33d82f30236 0x163c2c08193032e 0x1af452681e28237 0x8c43ff41e38e4a)) (q (w 0x28c45d2872a8fbf 0xa042c2824d10e2 0x15140cb89c105ae 0x20463c189128ff3) (w 0x8140fe87f90dce 0x1c8a433c7df0a8a 0x16542c0887106f6 0x1fe437381d910ce))) (q (q (w 0x7f410282290e4a 0x1c9c3bd80d48ff3 0x29323fcc7df0ff2 0x352433c5d5105e) (w 0x1c8a3efc8670fbe 0x1e0c39385810952 0x1c943fc87df0ef6 0x17223efc8670d7a)) (q (w 0x1c9c39582d70aa6 0x16dc2d985af0dce 0x1fe411687de8ff3 0x816392820503fa) (w 0x1f7e29e85a505e5 0x8042ba8a630d79 0x160439187df0a1a 0x204435ec1930b0a)))))) (q (q (q (q (q (w 0x1f7e2a28725040a 0x158408d84f505bd 0x15ec369872b04a6 0x1f7c29387230b1e) (w 0x1c9435e87290f06 0xbca08dc545040a 0x16140c98197151e 0x219c06a42df8a8a)) (q (w 0x1b9c16f878309eb 0x149c2a282050236 0xa5a35ec7250e46 0x1af410f85751456) (w 0x81408d86e70326 0xa5c2c789c0852f 0x46c3738545032e 0x1cac2c781e2852f))) (q (q (w 0x77c3f885451462 0xb7c3c182970402 0x65c2a2811b0dce 0x13d208dc2050326) (w 0x16f437341e38a4e 0x64c0f1857503be 0x149c2c5877b040a 0x46c39385870e46)) (q (w 0x14843f8411b8e4a 0x15fc2c381e38326 0x16cc2d787270e56 0x46e39282050236) (w 0x1932102c31f09b5 0x23a214bc6350546 0x12744a5850301e6 0x11842e682d7088a)))) (q (q (q (w 0x172428082d681e7 0x161c2a785590962 0xc7e23689bc85bf 0x2e8227ac4110909) (w 0x163438d454f88c2 0x1af629585bc8ab3 0x15623c1c5810e81 0x7a428547df81ca)) (q (w 0x3941fe47f986a2 0x179418a87409023 0x206c3d285dc90cf 0xd3402545dd874a) (w 0xbac41786da8097 0x5dc33348718baa 0x91c50e48838e4e 0xdc08448b18482))) (q (q (w 0xc7e18f8b5e806f 0x1d5a475c34d0e91 0x24860f382230382 0x24e617a8273095d) (w 0x2aa01cc09f0071 0x1d1c160409f82e6 0xb06176814c8157 0x198a4a5c23111cd)) (q (w 0x1c8a4b8c72302b6 0x24241fc47e58fca 0x16b43334909890a 0x5bc1dc49cf8cd6) (w 0x5ea1dcc65712f6 0x79c2834657889a 0x2bc42f480f893a7 0xaac1538abb160e))))) (q (q (q (q (w 0x1bac2d8873893b3 0x1bc44278b0093cb 0x1f2c07c85e90ba2 0x27bc1b586e693df) (w 0x2b8c10b82290496 0x17a4373436b8f96 0x1fca3bbc84f0eee 0x286a372c6e5042e)) (q (w 0x18fa3f9c1c3105a 0xbac0a749f394ce 0x293656b82229497 0xe7c60084d5064d) (w 0xc14184892f0692 0xc9e001891a860b 0x1f4e02b87d31235 0x246e16b8b9f1141))) (q (q (w 0x1d241c6853706b5 0x19445e18678925f 0x285437c46518c6e 0x2d0a33cc1710cee) (w 0x1ac2527c17117ba 0x194252ccb070bca 0x2f3c53e46518df2 0xd343564a7d80d6)) (q (w 0xea41c6838f0636 0xd344ff4a858f7e 0xe3c1c68a850656 0x1d0a542c7bf0752) (w 0x1944575486790ce 0x5dc0b88651829a 0x19400d815102f2 0xf4c3bc4a878f7e)))) (q (q (q (w 0x1efc1d48a85150e 0x16442c2858f105e 0x1efc41743d3807e 0x19a45e1871c950b) (w 0x27bc55d4a878c9a 0x19321b5c21706d6 0xdaa4f7c6450bd2 0x2fd44ec82f30452)) (q (w 0x162c0b6887d1336 0xbd21b5c0eb042e 0x85c1b587c313b2 0x1f0c5ee875486d7) (w 0x216a547c217177e 0x85c0e8884f10fa 0x85c2c58bc690fb 0x3442e88b769547))) (q (q (w 0x21343f54ad7842e 0x17442e7858f125e 0x19410b80d10e7a 0x25dc2f482f315ae) (w 0x21f410b80d10b16 0x344551801b0bd2 0x1912426c21713b2 0x185c330806b02e6)) (q (w 0x164438981150c62 0x85c0688a8f048e 0x1d2c32246318dce 0x2aec57182290496) (w 0x2764426867b0c62 0xfc1b585d10036 0x85c0688aa30eee 0xf4c2c5899b07a6)))))))) (q (q (q (q (q (q (q (w 0xcdc2c784f086d7 0xa7c3e34631871e 0x1e5a389c461070e 0x1c318871311aa) (w 0x85c20b853f0a42 0x18c615582a70752 0xea431882ef16c1 0x1c4e1d48b608c63)) (q (w 0x16443a5cb3f0b95 0x1e3c3c88889042e 0x1440587588f2f 0x108419a87c70b96) (w 0xd5c0bc83a9092e 0xdac52787130f2e 0xd5e1e9858b042e 0x6c0a881790cf1))) (q (q (w 0xdae1ab86e3007e 0x2efc3e18bdd1469 0x1c3a1b5c35706d6 0x125e06883d38bca) (w 0xdac38286e501f1 0x3e601f801b06ae 0x163c0f143578f6e 0xaac24b8a250e22)) (q (w 0x8ec1ab82a7055e 0xa543eb41e381f2 0x8ec15382ab144a 0xa544d787be852b) (w 0xabc15580d1144a 0x1edc14ac23b054e 0x28c207cc0f903c6 0x1db20f1c58b0d82)))) (q (q (q (w 0x15c15387b7161e 0x155416b82d91436 0x163c4cd80eb10b2 0xabe2c280f9150a) (w 0x1945598a991429 0xb5c11481d10422 0x3ac2aa801b05e6 0x5e42c280d10ba2)) (q (w 0xfc07c89d1055e 0xd5c0758a9486af 0xd5e3db80f913a2 0x125c51a81e30e21) (w 0xa9c2c280f9052a 0x18c451a41e38556 0xaac15382af1336 0x1b220f1c35703c6))) (q (q (w 0xaac1538a5905de 0x125c388429581a2 0xabc1ab81e3052a 0x296207cc58501f2) (w 0x1c4c51a41e397ba 0x1f0c0f18bdd151e 0x161406880f9177e 0x11a44ea40f98b16)) (q (w 0xa565de864a83c7 0x69411b874f031d 0x15dc1f18a1d113a 0xabe04288528557) (w 0xc2c16c81250c2a 0x119415543578a1e 0xaae19481e306ae 0x1a2447483e31219))))) (q (q (q (q (w 0x8f4087899e8653 0x171428789b705b2 0xca41b5c3ed0f4a 0x164452082ab1512) (w 0x210c00f85db0b1e 0x176c1b542ab96be 0x2ff21b5cb5f1086 0x185434080371032)) (q (w 0xc2c02b810f0246 0x9ec47b827d05b2 0xf8c2038401079e 0x23a41948999095a) (w 0x7c544836b0d12 0xaac36d8b5f1086 0xd5c4ef88f6806f 0x2c0a13ec57d1036))) (q (q (w 0x185404288310fc2 0x15dc1f1889d0fa2 0x9f2155c68904fa 0xdc15583ed08d2) (w 0x210c10b8b5f1086 0x9f610b8842806f 0xde42180370b95 0x9f43a084f516d1)) (q (w 0xdc230872708a2 0xaae2e7801f1086 0x9a416c810f12b9 0x192c544835513ba) (w 0x7942a0819f1036 0x28744e0823709de 0x11943d284690bb6 0x2d7c01b857b003e)))) (q (q (q (w 0xb621abc84304fa 0xc74204843f159a 0x2d7c01b87a50556 0x185453983571086) (w 0x28b40f280ab13ba 0x622155cb5f006e 0xd5416c825b055e 0x28b40f282ab0882)) (q (w 0x2d7c01b87a508d2 0xaae11d83571086 0xaac14084f50e41 0x11442308727003e) (w 0x173c13e8741006e 0x173c41740379086 0xb64450826884fb 0x7c2155c449110a))) (q (q (w 0xaae15581270af6 0x172c21b82771381 0x1184155c2ab156e 0x9f401b884316be) (w 0xdc13e82aa855f 0x2dca155c84316be 0x2f6a1abc01f0b9e 0x36433384370712)) (q (w 0xd0c50e8a1701ae 0x2d7c1ab854109de 0x1b6c2ed80370036 0xabc393801f04fa) (w 0x15ec3d280ab08a2 0x121a157c8430556 0x2d7c1578a89074a 0xaac3d2827d006e)))))) (q (q (q (q (q (w 0xaae42182171086 0x1ac157c24b0c95 0xaac2ed801b0687 0x2c544154357806e) (w 0x176c00d85d70ee2 0xd5c01b82ab0452 0xde2e7882f0db6 0xaae1aa805b05b5)) (q (w 0xaac1d287950cbd 0x164c47c84e7089e 0x22d454542ab896a 0xdae093861486af) (w 0xdaa1abc46106ad 0x15c42f0436b824a 0xf1c1ab4401860e 0xc1c1e3899c86af))) (q (q (w 0xfa41b689da890f 0x205a1f4c49f16c2 0x3943328013063a 0x52436c80d701b2) (w 0x112221fc7a5087e 0x2e8a24bc2d91842 0xadc3f083e301e6 0x1b0c179857d111a)) (q (w 0xb4c31081f1143e 0x125c0928123024e 0x2704257820117aa 0x10da079c5cb0b9a) (w 0x65c13b827b0f6e 0x9f442185cb01e6 0x3ce5af80370b66 0x49c3108469087d)))) (q (q (q (w 0x43c2ed827d024a 0x11b433f8b5f02ae 0x210c07984610e4a 0x2ffa21fc0370b66) (w 0xaac00d858d06f6 0xbcc1148acd042e 0xb6c16c882d03a2 0x9f436c85db087e)) (q (w 0x11943d2846916be 0xdc2d9884301e6 0x2f5444f8696806f 0xaac5098a308557) (w 0x9a400489dd06aa 0x11943d2846905b2 0x9f44e0884301e6 0xde21f8b5f006e))) (q (q (w 0x1922079c4111621 0xda13ec63f0b6e 0x24c400942ab8b16 0x1d4c3cf83cd077e) (w 0x127c2058b9b006e 0x297a21fcb9508c2 0xdc2b583c9083a 0x127c155843f172a)) (q (w 0x22da21fcb9508c2 0x118424f843f06ca 0xda1b2cb95006e 0x57413e443f8afe) (w 0x12b62e58b94892f 0x12b42af875d05e1 0x14dc2c480130822 0x2f9c0a880370b9e))))) (q (q (q (q (w 0x10fc5ca85cd171e 0x12b60a883650556 0x13be33a85b70cfd 0x55c277846d0959) (w 0x5441b28be7172a 0x27c07f813c86cb 0x2d2411f82071782 0x17342e5856d10da)) (q (w 0x5445ca846d006e 0x81e24b815709de 0x81e103815b0521 0xd941038b6117cd) (w 0x2022103c151172a 0x48c1598437167a 0xb6416b84af03fa 0x81c0a882f505ee))) (q (q (w 0x8fe492801a840f 0x1a22148c30912d9 0xba41bd436588d2 0x11a617386f886f7) (w 0x1f7224bc5e901a1 0xbb410844ad8b0a 0x15c6297885489df 0x23b22bdc2eb0291)) (q (w 0xbb453345b3839a 0xe260cb83888bc3 0x52a318c0510fa5 0xbac50b42ed85da) (w 0x183617f860c8cf3 0xa2344c5e9123d 0x14b40224029846e 0x1a5e3d2893a808b)))) (q (q (q (w 0x15c224bc595092d 0xc31842e985d2 0xdb624a836c8ae3 0x4a318c1970edd) (w 0xdc31586c18b12 0x1b64364c2070556 0x1b7a37cc10f0556 0xaac37c85af0d92)) (q (w 0xacc00346c9821e 0x284436c46f9856e 0x1b2416c8b948e43 0x1d3e03b801a8d93) (w 0x15723a9ca670c91 0x2142fa46a18d42 0x1d76505872a8eb3 0x1db639e85af0e89))) (q (q (w 0x1dbe37e85b70dc1 0x92c00d8b1904f9 0x2e6417b82290476 0xdc2eb85db0b0e) (w 0x10da13ec2ab1736 0xb5c17b81fd0476 0xb7c536427d84fa 0x11123cac2d90b96)) (q (w 0x21d40bd4445815e 0x11143ac88c5016a 0xbcc3d681c3039a 0x8045ea84370466) (w 0x15b416b827d0b9a 0x1b243ca85510ad6 0x11840bd40b5806e 0x2c443d945518262))))))) (q (q (q (q (q (w 0x5e455281250c3e 0x70c112855100fa 0x8cc179829d0f5a 0x15c21b8a1b0412) (w 0x15a42b6855f05ae 0x2d413e80370f2a 0x184205ac6c905b2 0x5dc08d855181e6)) (q (w 0x64c3d882bd053a 0x157c2b68569016a 0xdc16c810f0f2a 0x9f436482070556) (w 0x10fc27a8b8e816b 0x173c228846117ce 0x46e05a86c9040e 0x81c20889371261))) (q (q (w 0x10fc5c782ab1736 0x24ca2b4c0b50236 0x2d45cd811b040e 0x5dc3b389c70556) (w 0x39421f856917ce 0xaac13e80b51736 0x104449840b587e2 0x81e18d838e8237)) (q (w 0x9f64548169095d 0xdc15580b50d81 0xaae0b8849e816b 0xdbc23083290b95) (w 0x1184474835701f2 0xc6e1b280f906de 0x2432194c52117bd 0xca41f1856d0b22)))) (q (q (q (w 0x172c28a877f0a3e 0x17a407c836f0b9a 0x2b9a194ca8501a2 0x2f421f1ca850b1e) (w 0x1b1c2c787370732 0x193407c872907c6 0x1a0c03b84688733 0x3e4378839902da)) (q (w 0x2a140688a8f02a2 0x2c3a0b6c3e30d8e 0x162c23c82d910b2 0x3ac4d78b070aaa) (w 0x2a142c783e302da 0x2a8c3bb821082db 0x1bc11485d1057e 0x2a14571824b0c8a))) (q (q (w 0x17a41f1801b01f2 0xe6606885d502da 0x162c28a88591619 0x1b9c12c847905b2) (w 0x163c54283290732 0x5b406885e907c6 0x2a144d78bde8653 0xca40b680d10bd2)) (q (w 0xa9c1208a5882db 0x1fc2153c2f505ee 0x179435443298402 0x5440bb81790b22) (w 0xdbc07582a70733 0x5b423080d101f2 0x19340af8a8681d7 0x2ac33487bd0496))))) (q (q (q (w 0x16442ea84a31562 0x231c23186830e8a 0x1184075845d119e 0x19320afc16d01a2) (w 0x5dc0bc86690e06 0x3e40758bd102be 0x2f42075c16d01a2 0x5dc33480f90e06)) (q (w 0x5b40bc864d01a2 0x1c7438180f882bf 0x12841dd864d0f02 0x1e7424f842d0cd2) (w 0x5b407580d102be 0xdbc1cc849e82bf 0x1c0c33542a781f2 0x1e043ce871f085a))) (q (w 0xf8c1dd864e87c7 0x179415383990942 0x34407c836f02be 0x26f2068c0eb02da) (w 0x34418d80d101d6 0x2e9a068c58b02da 0x3ae5b0879d075e 0x3e632785e50c99)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,810742502202146832),(7,134702188298408),(9,14362787926),(12,139103993200816),(13,11677450286),(14,70427603630808318149271692),(15,16241279009),(20,8523413693231168610473),(27,16242262139),(28,8117508742071639507089),(31,63),(33,10048938883754731715258243558865563937642545037318),(34,2312449737063961360003637638086690),(37,129207784562827),(39,586846450401634976841080094856),(47,12148138137),(48,517946396499173414),(63,1040445877024596103),(68,71032730772026571004960902),(69,113261375783055),(70,47832447057934),(71,7453178230496528367648),(73,8154411254464099434638),(77,1139539913442271447),(79,7674638252319962136712),(81,43433863626774),(83,96218677321870),(85,14832836784),(86,14942159963120948363279),(87,130305953980587),(88,282270278373146871828672757766),(90,15704932475),(93,954879131560116373),(95,12550594707),(99,3732411540056366993715972156923930),(100,64469342855604394662855955021918552082),(104,2031799),(105,534854175943384603354314457224),(106,70376932360254),(115,644073574545883183),(117,9335065932174034845856),(119,8707921672962047344783),(121,544999333096513592),(124,1135043455203942416),(125,1013429227130060960),(126,1089972826193207410),(130,8634013077484957196454),(136,15089733908563463725062),(141,544988887064920119),(149,14362001441),(150,16980181173),(151,1135035764461666505),(153,123705796829329),(160,14832697501),(162,129206576562349),(163,17593931055118),(164,34087008157718),(165,34087008157710),(166,34087008124942),(167,34086605471758),(179,5792971277609987088524),(186,123709823328401),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,99515601338502),(204,194620672491619),(207,14228791441),(209,10847144907794660253702),(213,76473708711637479155491024),(216,819750800968704134),(217,1035927981531660455),(218,9335088452920950841551),(219,1035927981128999046),(221,119309226336310),(229,136351656714294),(234,55012544907955713199046678),(237,7600743172038122463310),(238,10994736881380184383498),(241,1139543760994689229),(246,837765199746654346),(247,8929278091647650201771),(248,1053937981860438154),(249,1053944578930204810),(251,11812470841),(253,1121520016837714127),(257,515044717463179285298995609736),(258,8560329705973458714759),(259,936862535436583047),(261,1139512972722692265),(267,2072825),(269,100067437764751),(272,1013428127820030159),(279,3947959048583220944913),(287,12215238702),(289,102816082534539),(292,136903090577553),(296,1121520015965233312),(298,8053899350),(299,1040445325188653191),(304,14361845782),(306,837769598330101906),(307,1089973376620331187),(308,1089971177462849682),(316,70730646787499302584705038),(318,11476902041),(319,76171477274750966398550184),(321,9298212983018318332079),(323,15571099793),(327,8486466158589216424070),(328,129208187363533),(329,450657327719861502288828219424),(330,73145325262422738955665434),(331,9150269686871960772624),(332,1433760),(335,123709823770769),(336,68008792693288696231190582),(341,123709823844509),(342,1089999768120082543),(343,133052786163728),(352,25840670916622),(353,136904231354464),(355,139104060121269),(357,139103322177696),(358,136904298856605),(359,127007083331729),(360,549471593488007194),(362,1135033563760001135),(367,139104530227387),(370,139102986346672),(372,463901001343385614),(374,25840670949390),(385,14794739153262386675778),(386,15772278989),(391,123709823778973),(393,8486204904174585864242),(394,136904298209394),(399,1139543759115231355),(403,1035945575932190859),(404,9150620985242867294376),(408,133605428011155),(413,129207180583113),(417,1089968424253513743),(427,1139534415212994764),(429,16980476104),(431,995414828620832910),(432,16711950465),(434,2072781),(435,15100780697),(436,139103321718937),(437,1089973924563828850),(438,1139534415347245265),(443,1022377595532795942),(444,15772434637),(445,463901001410535466),(446,896276804355612686),(447,495439394686681102),(452,1139513522478555310),(453,1013427576117665815),(459,139102583742621),(462,1013429227197423769),(464,116562259992721),(465,123709286916303),(467,788221204657979531),(472,123709286916241),(473,123709018054801),(474,517946396499173401),(475,123708548259985),(476,1121520015696437393),(478,614092012594657280801826586802),(481,1522263958689046546),(482,1522279351851835410),(486,133605428486346),(489,1117005965943611470),(494,96218408689806),(500,9335156016261747146912),(503,8154420235271450837128),(505,78619242397722),(506,1089994819244777677),(507,48384350765126),(508,48384350765078),(509,48384350666774),(510,47834259308566),(512,16980582613),(513,69520134529876093897367686),(522,123155504037921),(523,127558450012336),(531,119311441690777),(533,136904298954912),(535,481918149437308975),(539,1053945129088696492),(540,614086269680446730454357508248),(543,16712024187),(546,1067474072060412075),(550,1139547057717362845),(553,123315045737123898500644930),(554,123314123386407213708361757),(556,391845606865502237),(563,7859033637662647066764),(564,32437740740622),(565,12349341841),(568,96768768565387),(569,16980385997),(573,16980476129),(574,16980467937),(575,544988886527975456),(576,8633778846318566268950),(577,47832514355238),(578,576514084792107040),(579,139102651064474),(581,1089992070465749194),(582,436899747296051232),(583,16711491744),(584,576514084792041504),(585,576514084523606048),(587,12281913441),(588,123314123386405015691821122),(589,463919145969901590),(597,194621209395299),(598,136901748490410),(600,15705358563),(601,1859799),(602,16242262243),(605,12349317265),(606,16980385945),(609,100066094661648),(611,8117346603139205333137),(613,563003285641101341),(617,1040445876487979175),(623,16980541597),(624,576527829694210110),(625,102815881207961),(629,136903157948592),(630,129207784399021),(631,495422350444281870),(634,4722911471757045719072),(635,121509659500722),(636,8634085150470546735193),(637,8744670988740275822634),(647,136355885252787),(649,53330005139470),(654,1139539913509134509),(675,1053955574717079606),(679,1089994819714367611),(680,614073269890422604074399825946),(684,133056410042454),(691,544999333096251417),(696,7896138809287613046923),(697,495422350444249105),(698,8486322025807343861928),(700,127007553093801),(701,30238717460502),(715,133603213615274),(716,6309281903255759478798),(720,4243215040154167599151),(721,1121498023853416620),(724,576527829693874223),(725,914291202865094670),(729,9298212976972413739177),(733,123709555286161),(734,70376932360251),(737,1089999766509469807),(739,136901412487222),(745,96218610139289),(748,127007083323537),(750,139103993209039),(752,25840670916625),(753,139103993143472),(757,14351864157160289263626),(758,8486466158039661658246),(759,14942159955973048975366),(760,14315123789751604543522),(761,391856601981779985),(762,792729753027199111),(763,12550815901),(764,297135834677144667480610062360),(765,1013430876867518668),(766,120960171851915),(769,8929043849485605928986),(770,32437740716054),(773,1035926881885814886),(774,2028471242300489109506482273075206),(775,1310865),(776,9150404781668655431706),(777,139104530170037),(778,1089951383434608754),(779,828759092419051534),(780,702641815480746012),(781,3187027),(783,1116972981198831736),(784,1053922586415644778),(786,1058469621853167731),(787,1049465720797520014),(788,837769594638655542),(789,47832447057946),(790,9150512881256066572303),(791,15089733922307694616582),(792,76473708765659781815255213),(793,436892598725197841),(796,48384350666807),(797,12349464745),(801,1053969871657287846),(808,4340896216029787055908354122842126),(810,810742502202212376),(811,626472621544202139928303435920),(815,574474002033364376239985836209),(823,463919145969926223),(824,139104530301109),(828,355814610286411798),(835,1044956623813607624),(836,4612231007314519523357),(838,819735405792378934),(840,837749804301860922),(842,927821796849270862),(843,76472306623916657294827534),(844,76473708779194222143520949),(845,109407313256470),(846,576523981403177007),(848,8966135548799899549850),(850,819754099772031030),(854,76171477274750968546287816),(856,1135006073687965820),(858,139104060448981),(860,139103993397424),(861,576527829425578046),(862,576527829693849647),(863,71633577741666679998275676),(865,16711540905),(872,1013424279260496014),(882,123159127793742),(892,101716369547399),(905,139103322103968),(906,123155772473377),(907,1139547060267606170),(912,1135035761172635702),(931,14832836817),(932,113813011112078),(933,76473708666597084633825432),(934,4058747620858488348719),(935,95662813724687),(936,129207381934287),(937,70727473587164683587289110),(938,9150593965844059193473),(939,1058448728514674830),(940,932341891634372743),(941,8670987641971212140682),(942,1135035763991208032),(943,129205167055002),(944,1499199),(945,1094477525801844870),(946,1013423728900579470),(948,1117015864971239553),(949,279253415614423054),(950,1135043461243691128),(951,128655343706179),(952,1089971173032910862),(953,15100780698),(954,139103993348298),(955,74962034901242087692312619),(956,123709555335328),(957,133605696577665),(958,12349415584),(960,123709823836320),(961,133056410091634),(962,1134987379708313724),(963,1008886590141939808),(964,123709890896079),(965,1139534415280070816),(966,1040449725382910154),(967,139103322103961),(968,139103322218696),(969,139103321825440),(970,1139544862452310194),(972,279253415614431257),(973,11745337489),(976,963870386218524806),(977,11745468576),(978,16980353224),(979,9150593984536427307062),(980,4612231017210392829981),(981,14315123807345938333762),(982,102816753746073),(983,1135035764528513196),(986,1058448728581857446),(987,1507503),(988,139103322128538),(989,1135030815182258254),(991,138555109933185),(992,1117015865105063990),(993,1417376),(994,1139534415615697111),(996,1441825),(997,12483674158),(998,9150548930945954291766),(999,8486322008206566809616),(1002,8633913992795529773222),(1004,1094477525533655194),(1005,1040428282691068039),(1007,1089998111067529239),(1009,118211057238167),(1010,8634112177563386011744),(1011,47832514355250),(1012,554643081245540164553937305622),(1013,1117019166458519654),(1014,932347939015483531),(1015,495422350444249102),(1016,1117022465396441256),(1017,6899915544067912818842),(1018,1035930179346415643),(1019,1135024762096869462),(1020,1058470171138973835),(1021,6309142291667310993422),(1022,129205167063215),(1023,1053965469784858720),(1024,842269349062525062),(1025,62266210506134319320653866),(1026,1116994424628682904),(1027,381322408580641962601415589930),(1028,85772108693537),(1029,1103514963975757970),(1030,9298212957179056849065),(1031,517946946456313882),(1032,47834259308599),(1033,66524144877593),(1034,1035929631336022183),(1036,30238516133913),(1037,14228791503),(1038,30790016974870),(1039,15570952337),(1040,968387732895285383),(1041,129207046365338),(1042,8707872122370828664976),(1043,6530642832140206948366),(1044,113812742193233),(1045,7651246166),(1046,102816753819802),(1049,355818458577109018),(1050,2028404386284037923462673126735878),(1051,932341341543014539),(1052,563013179299782685),(1053,1044948926627971215),(1054,74961702814824861019668632),(1055,36876480744838482845556778),(1056,14765605011),(1058,4464503913093844484121),(1059,53199193063047703353057306),(1060,8633913992245169733770),(1061,806178421918326806),(1063,9150639005139001606187),(1064,3800308533151081553942),(1065,113812943519879),(1066,33249260347934903093248014),(1067,463901001410535438),(1068,16242229475),(1069,139103993348266),(1070,129206509420686),(1071,3800308533151081578543),(1072,3800470679781707800623),(1073,8929151952371149299727),(1074,12550750365),(1075,1135040162104877170),(1076,1058448728581857422),(1077,70729023428980979902242951),(1079,55011437810577314846867482),(1080,16241279039),(1081,819708464468508697),(1083,1310777),(1084,4501523521823851372599),(1085,2040035),(1087,139102315430088),(1088,118211057508499),(1089,1089959628160892952),(1091,9298276038911934242894),(1092,123709823844559),(1093,16980344949),(1094,1117027414004408500),(1095,129206710821018),(1096,9297978736457355100186),(1097,12550750355),(1098,30790016974873),(1099,436897548205604886),(1100,120960708993171),(1101,517946396499173398),(1102,120960373448851),(1103,12081045675),(1104,139102986346675),(1105,1013429227600077003),(1106,133605092835482),(1107,1040449725315760270),(1108,12147990681),(1109,129207717478605),(1110,121510599155912),(1111,968388282987135177),(1112,133052988006514),(1113,134704738697416),(1114,123709622509772),(1115,136904298930380),(1116,819740897712545817),(1117,1139547059328016539),(1118,120958292803731),(1119,14094540954),(1120,11611144337),(1121,1117021364273741935),(1123,15101305032),(1124,33248374904215516744073233),(1125,129206576603334),(1126,1116992775226917016),(1127,15101231313),(1128,1035951623716331725),(1129,123709823721632),(1131,16711393433),(1132,563016481593212990),(1133,139103993176218),(1134,16980541665),(1135,819734300642893839),(1136,819750799357165583),(1137,391847254589390873),(1138,123709823754385),(1139,98968060395688),(1140,1053963273178300620),(1141,129206509445262),(1143,15839592617),(1144,32437740740630),(1145,123709622419609),(1146,1135035764528881872),(1149,563017031751680062),(1150,1035913683047555097),(1151,123709823385753),(1152,12470512452569527910470),(1153,139103993348301),(1154,1139539913509298381),(1155,129207784300683),(1156,46548366858543641076695062),(1157,355818457570394129),(1159,1135035764528775372),(1160,69521130672060028032958496),(1161,70376462598203),(1162,123709018407072),(1163,1013422626838913172),(1164,990878240020267153),(1165,1139522318705795242),(1166,8486466158589753508040),(1168,1058448728514699406),(1169,33247489406456233065758747),(1171,4612235490020338933786),(1172,15101305041),(1173,932356186829086859),(1174,129208186962093),(1176,48384350765111),(1178,576523981403512894),(1180,12013887648),(1182,1384608),(1183,15100977305),(1184,129207717535959),(1185,9298167937122211668057),(1186,463918595744325646),(1187,109413622153383),(1188,544988887132012576),(1189,810746351097077928),(1190,136901010129049),(1191,1049465169229701254),(1192,96218878656654),(1193,8671005660219488985288),(1194,66526292623385),(1195,576523981604872254),(1196,8597218666330316988586),(1197,32439284244505),(1198,355818457570426897),(1199,436883250863095830),(1200,115462278439051),(1201,1040445325121503367),(1202,436896997308817433),(1203,78620920307744),(1204,8486322025257252274310),(1205,896312544523829383),(1207,7600896313664087523350),(1208,1035951069798907937),(1209,7637771781922016583734),(1210,1035945575999725773),(1211,133049564938337),(1212,702640709861343247),(1213,123708816728209),(1214,12507189738243388162054),(1215,126457662529583),(1216,127005807755318),(1217,101716369547318),(1218,391847256132943886),(1219,1286289),(1220,833229156942012438),(1221,98414411309081),(1222,123705796829211),(1223,139103993299117),(1224,16980287642),(1225,1441849),(1226,792729753094414482),(1227,837753101829955608),(1228,136355885244596),(1229,16980525229),(1232,391847254186729489),(1233,113813011112134),(1234,1053968769125048378),(1235,14765604891),(1236,114912522731674),(1237,85217990074400),(1238,12550619187),(1240,123709555335368),(1241,98416425255046),(1242,15839338695),(1243,15839338672),(1244,15570960529),(1245,463901001544753174),(1246,16980467932),(1247,113813010727054),(1248,1089973926376145066),(1249,53199119357155448965939336),(1250,16980541613),(1251,116004383023126),(1252,129207180632271),(1253,788210208669253766),(1254,129207784562858),(1255,1135040157205880856),(1256,1507501),(1257,1062978719843836079),(1259,463918595878543382),(1262,13557522579),(1263,114363102224523),(1264,111064097464474),(1265,941312800562167822),(1266,1135033562417815654),(1267,1040445877025063113),(1268,1089992620221554834),(1269,8486511180284925698087),(1270,102815075868817),(1271,1117015862554927120),(1272,12349284497),(1273,56220363553628550863257622),(1274,133604220297363),(1275,1058460275534569670),(1276,9298280538113918492876),(1277,118211393175753),(1278,1139544310079357082),(1279,1135035762850996366),(1280,139103993274572),(1281,1040449725382910157),(1282,70920647655438),(1283,15839584425),(1284,8302030247448095752349),(1286,1049465171377447046),(1287,1035947225669755014),(1290,113259361722383),(1292,927843788289327131),(1293,98967590625448),(1294,1089970077414260850),(1296,837768498281513018),(1297,12215238719),(1298,810744701695393960),(1299,102816149790893),(1300,1053941280395296874),(1301,842269899086971035),(1302,102816149790890),(1303,8264961052936457420826),(1304,1139547061408858292),(1305,15570698321),(1307,8486430115490425069607),(1308,549472143847800858),(1309,972895730300797075),(1310,6715299437806151417880),(1311,101716571013289),(1313,102816753819818),(1314,4243233079294842822703),(1315,1053957775351300234),(1316,128658296397871),(1317,30238314774542),(1318,1121499123365044366),(1320,1135030261869674529),(1321,7600878270131204579382),(1322,435806883542358030672054009992),(1323,6899879516919020281999),(1324,9298276004824792498305),(1325,102816485294240),(1326,1058470170803527855),(1328,7896026202246511738904),(1329,4243237584543737667631),(1330,102266795712559),(1331,279249017567887377),(1332,12215124031),(1333,8264961052936457420814),(1335,599233708074473546525510582444),(1336,792729753027223687),(1338,129207784300717),(1339,129207381500043),(1340,1089994267609227360),(1341,1053944579802652841),(1342,74961296707196870690463759),(1343,136905037242544),(1344,9335061429120404750480),(1345,96768768688143),(1350,16980541675),(1352,128655343706227),(1353,117657945169943),(1355,120960373448861),(1356,129206576603278),(1357,1013423729169260689),(1358,1134992876326101017),(1359,83568655515672),(1360,8633913996085943459883),(1363,1135044010999939241),(1364,1117015867252736089),(1365,9187568522633732817071),(1366,8929233021562488823895),(1367,96768768655499),(1368,123708548317337),(1370,128104850071694),(1371,1089973926376087722),(1372,136901010251948),(1373,1008905284121591904),(1374,1103511113872875695),(1375,100067639173174),(1376,101166412406929),(1377,819754100107386934),(1378,123705796829338),(1379,8302025744398761451680),(1380,1013428127618662560),(1381,8670987639219748421766),(1382,12148170927),(1383,927841582420713487),(1384,1053965465556934752),(1385,11342651537),(1386,391847254589382670),(1388,121510599188622),(1389,355818457100632081),(1390,102265051635847),(1391,129206509060238),(1392,128106460790951),(1394,8744810635517526139046),(1396,4746653355894328173782950527434919),(1399,117659959230487),(1401,9298194954321929101383),(1402,123709555277984),(1403,1053968767111782428),(1404,70730646913613845308473515),(1405,62568515887658852229988495),(1406,9335110971466762797228),(1407,1053921484755820559),(1409,810744151738220686),(1410,98967926202510),(1411,1116991675178483832),(1412,8671005660219421343883),(1416,544999333096521784),(1417,139103321923765),(1421,1089973926577488042),(1422,123709554950301),(1423,133603145498647),(1424,8117382631936224346265),(1425,43433863675926),(1426,549472143847866394),(1427,36573806464468972835561497),(1428,16980476061),(1430,2287662007757119340563),(1431,1008919572671488015),(1432,43433930907686),(1433,85216312164374),(1434,74962440810703444522991823),(1435,128656685785135),(1436,1013431426757140633),(1438,11745362065),(1439,9150688561780017922200),(1440,78619242397718),(1443,837755299107913761),(1445,129207381909651),(1446,129206576603271),(1447,13892722827),(1449,14351864159359312551942),(1450,129207717453959),(1451,1013424279059169433),(1452,76171514168240217020301483),(1453,129757473013905),(1457,129206509478058),(1458,941318849084194848),(1459,1013428677307007121),(1461,127557577597104),(1463,139104530210997),(1464,1013431426153316512),(1466,138554170466473),(1468,1013430876934668495),(1469,941322697374892064),(1470,1008892084880678937),(1471,576529479163011134),(1472,139103993340080),(1473,247725470450499606),(1474,128651182932074),(1475,139104933011676),(1476,102816149766297),(1478,4464575989931483717654),(1480,71335294263840300300902575),(1481,11812413585),(1482,138554170097787),(1485,1053944579600900150),(1486,927843781712404495),(1488,138554706968699),(1492,85772108308513),(1493,139103993389225),(1494,128658297176175),(1495,626470808524578758238228037836),(1496,102816418201768),(1497,837748699420811279),(1498,9150593984536695742522),(1499,1139534415279661201),(1500,33249407921889691860066321),(1501,139103322177748),(1502,279249017567920145),(1504,101166680875153),(1506,129206509060111),(1508,11611119761),(1509,9298212957725321977899),(1510,129206508019727),(1513,16980467912),(1514,130304208887976),(1515,6346436650215787995169),(1516,1053943478142976016),(1520,1116994970424639603),(1521,3800421136337515962385),(1522,116006597615641),(1523,1053965470590263392),(1524,8633913992243559088167),(1525,16980385949),(1526,914327493124669579),(1527,927843786075037774),(1528,139102315061402),(1529,12550791341),(1530,76473708765686172845818030),(1531,9335169520462351409352),(1532,1035941176476033082),(1533,7416487435122425118868),(1536,116562125734086),(1537,1135020364050055227),(1538,9298086856935688495119),(1539,990907380635639962),(1540,129206508986510),(1541,8670866033785418596487),(1543,15906513056),(1544,15101198493),(1545,1139539913442238671),(1546,129756265054353),(1548,15772115119),(1550,576529479498580030),(1551,96768768434215),(1553,139103321661585),(1556,11812544665),(1557,70126220951337872997605542),(1558,1139540460647653546),(1559,1139539913509134511),(1560,1139547061408858297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573428 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57e37885e50de5 0x1b9a068c58501a1 0x19820b6c72b0b62 0x239a153cba916fa) (w 0x5cc01e431b9142 0x1e8a083c109020e 0x43c419439982d2 0xf8e0f08574875f)) (q (w 0x15ea216c0d90581 0x9b4058447981b2 0x2c8a257c28d0516 0x1eb431d455581b2) (w 0x8dc4a545698326 0x1c3c29687368ad7 0x89e57d82268c77 0x1aa622589e9089d))) (q (q (w 0x1054360c8a90e29 0x1b2607286d68d8f 0x1c0e36585b50db5 0x2e8218fc31f1741) (w 0x18a436f4767842e 0xf9c3a386868c53 0x1a1e068801287cf 0x1dfe33585b10cb5)) (q (w 0x1d9a3cbcc030dc5 0x294c36447678afe 0xfde1fc83f71262 0x231a364c1231589) (w 0x23323cec175076e 0xdc06a479f81a2 0x5d41db88ac8f63 0x24523d9ca9b16ce)))) (q (q (q (w 0x234c45947bd876e 0x2b223e3c477176e 0x19723e8c97b0776 0x21bc36747d38a5a) (w 0x19423ebc14901ca 0x91c2bc46519012 0x1f860e182f28fbb 0x2cb2148c2911169)) (q (w 0x97405a40e181c2 0x6e42624817806e 0x206c27541bf837e 0x7641bd44eb8616) (w 0x272419d830a905f 0x20c6259850a8677 0xba407782190035 0x3be03281d10a06))) (q (q (w 0x13220eec60103b9 0x2d92264c1a10a5e 0x5043a846018822 0xc1c56f83c915ba) (w 0x210e20889488ea3 0x13c6278833f0ef1 0xd461a889df0a11 0x21362f485e71709)) (q (w 0x100e00180830805 0x6da1dbc3b715e9 0x21b601081c5092e 0xe76250839d093d) (w 0x7b2437c1d105a1 0x145c0a2853f1722 0x5161cf8b630692 0x28920f6ca650f95))))) (q (q (q (q (w 0x2114394434980be 0x256243ac6d30cc2 0x1a45a943298652 0x21f6173814d0292) (w 0x2b223e8c16f0fa1 0x13da442c7811252 0x3f417a44f784ee 0x231643880d49167)) (q (w 0x53246ac0d90bc1 0x22c44c948ed90e2 0x217c39a48f784b6 0x21c447b881d0fbe) (w 0x1b1412680d10db6 0x21c41a1814c903b 0xbd4179815101b2 0x9a413986db0d8a))) (q (q (w 0x132a1a1c0d1103a 0x7c47648f78822 0x23e6297882a91db 0x8440ce822b0be1) (w 0xb6c2f581d1042a 0x39447c814b0226 0x1cc437f86a711da 0x7c06886db10e2)) (q (w 0x5a4325806b0d02 0xd0c33382f502e6 0x9a4139826b0d8a 0x199a089c0d1103a) (w 0x21c40a480d913e2 0x7c08780d10db6 0x9cc3628871052a 0x43c068881d04d2)))) (q (q (q (w 0x22ca089c01f0226 0x2ef20cec1731182 0x674325422b82aa 0x8ae36288710456) (w 0x1a04454827d1381 0x20aa115c0d10456 0x34436d877105d2 0xb740e8864b00d6)) (q (w 0x8ac08786c5033a 0x21c4599419d8226 0x1b6c06c811305b2 0x674333801f01a2) (w 0x676035876a8227 0x1b6a115c8b105f1 0x9ae03b80d10a26 0x8aa14ac4690d01))) (q (q (w 0x5a43e188a901fa 0x199c00f84690d02 0x44c377807704d6 0x231c47f422b8d8a) (w 0xfa446e426b9562 0x144e5d0854f0687 0x3521a1c4610685 0x144c298834310ce)) (q (w 0x44c115872710e2 0x94446343438d8a 0xa52128c42b08be 0xd0c0bc817110c6) (w 0xdbc1158727003e 0x8ae08986ef0d8a 0x67214ac04b0eb5 0x34436d86c510e2)))))) (q (q (q (q (q (w 0x118414f4343803e 0x25dc39388670857 0x256c4c386808a27 0xd0c32580d10db6) (w 0xbda1a1c1130dde 0x135442e88cb012e 0x25e0b9829510b2 0x21c436285a90e75)) (q (w 0x199c04b80370a26 0x44c115870d0686 0x76403582e8812f 0x1cd442c82950e76) (w 0x1bbc06886db0d8a 0x192c115870d0226 0x26144154113812e 0x1b6c362887100d6))) (q (q (w 0x25c325801f01a2 0x1d0204bc113097e 0x231a089c82b0822 0x1de2115c34d13f6) (w 0x2dc425040fb81f6 0x144e4bb88c48687 0x13a40d482371855 0xac01287568353)) (q (w 0x25dc43387268a9f 0x170c0d48a1c8bd7 0x25c0f381df096a 0x1a9e26b8a748be3) (w 0x4541718847012d 0x1bbc3a18ba10d02 0x256c22d88828d8b 0x2c1417786db018e)))) (q (q (q (w 0x54408a809701a2 0x1a042f587430d8a 0x19423440c78dde 0x1bbc3408151018e) (w 0xbbe269838e818f 0xfca269c1770739 0xd7c25143f390e2 0x1b161d486d08bd7)) (q (w 0x1b4643887df0291 0xbda398c23b012d 0x11e433340c7818e 0x34436d827d08f3) (w 0xafc06383f30446 0x31e39880970b72 0x11e213ec5e317a5 0x1b6c04b87b701fa))) (q (q (w 0x31c3a1899b01a2 0x64c0e387d4818f 0x8940cd84ae81fb 0x534032804100d2) (w 0x1a643880970dfe 0x17c412b825b0c29 0xb6c0e3c2d9055a 0x11e604b87ed0ffa)) (q (w 0x18ca257c4110f05 0x160408945b990e2 0x13945ac4113897e 0x17c60b485d289cb) (w 0x1bfe1128ae1071d 0x1ff401b827d1741 0x1d0e2898097006e 0xdc0f380d11381))))) (q (q (q (q (w 0x180a3adc513012e 0x43c00f875b04b2 0xdc3af81e705ae 0x16e212cc513012e) (w 0x25c01b875f021e 0x2141c845b98a26 0xaba301c34d0646 0x1c6c301870d0b72)) (q (w 0x25c3af836b04b2 0x9663a18513006e 0x7c157c115018d 0x96418f86810dde) (w 0x1bfc2a042598a26 0x144e353821e86d7 0x50427383a50a85 0x7cc10081ff0276))) (q (q (w 0x95c30a80cb08f2 0x25c12c85c3055a 0x9640e385c28277 0xabc37741c7812e) (w 0x7c09d8681038e 0x1f7c25788968277 0xe4436d871b061a 0x20c02d81ad0b1a)) (q (w 0x170c04b813b155e 0x2dea02dc259055a 0x1b6a09dc977003e 0xe3c0d6830d12ca) (w 0x199c2e18097044a 0x4ec5a08259055a 0x7c4388aad01b6 0x16c41586670912)))) (q (q (q (w 0x16e12c873b0a4e 0x88c03287710ab1 0xab404b821f035a 0x14f202dc05b04b2) (w 0x134442e808f015e 0x194112822309b2 0x20ac36d80e5029a 0x25c438858f0226)) (q (w 0x12fc02d8977003e 0x1c3456f805a815f 0x96405787350a5a 0x9c4a7883a8227) (w 0x4ee3da886914ba 0x3bc1c189590a81 0xc1c275859281df 0x45434089e11046))) (q (q (w 0x1bbc08980ef018e 0x25c43886db0276 0x1c341828859003e 0x96405787350a5a) (w 0x125c3a0405b80b6 0x1bba02dc05b0b0a 0x7c04b8869018e 0x43c00f82ad07e6)) (q (w 0x1b6a04bc25900b6 0x43c00f858f0da2 0x16e398809700b6 0x144a04bc3191345) (w 0x1a2057c1e10462 0x7c4388149022a 0x1a04333864b01b2 0x1c9c0b8817702f2))))))) (q (q (q (q (q (q (w 0x1cc417b873100b6 0x16e0bb8b56803f 0x2562034c23b04f9 0x34436d40c78a6a) (w 0xffc455401f803e 0x3be32e88b513ee 0x10843c888a30799 0x16bc47d41138cba)) (q (w 0x149c01f81130cd6 0x108c33486630cca 0x2fdc46c866a8227 0x7c33186690a4e) (w 0x22d421184210226 0x280c332865d007e 0x107432e83a3116a 0x107432e83a301de))) (q (q (w 0xbac3b0865881df 0x3be077852901aa 0x233c211858d0355 0x16bc0774113883a) (w 0x19ac2f289410cca 0x3be21186690226 0x198c332852716fd 0x44e33586690bca)) (q (w 0xfc408982eb153d 0x16244e780d48227 0xbac334866b0bca 0x274a09dc5910cb2) (w 0x12cc228801f0d7e 0x6c32e88890b12 0x4ec2eb852f0a5a 0x44c2c8865905d6)))) (q (q (q (w 0x19a42f2866301de 0x8ac44441138cd6 0x1aec32e413b81de 0x198c33485e50276) (w 0x196c3bf866b05ce 0x1384332413b8226 0x19a433585e50276 0x196c173877f0cc6)) (q (w 0x44e2c685830226 0x1a5a09dc0ef1776 0xe4c183806d078e 0x198c444865d0a5a) (w 0x11bc24e83bb0c6a 0x163407781130276 0x44e452801e81df 0x2bd209dc10f0e2d))) (q (q (w 0x7a0d5c1790b76 0x161c00f41ad8b12 0x7862bf801e838f 0x8ae2f482170cd1) (w 0x198a12bc1510c1d 0x8ac33542598fa6 0x1634014422b8bce 0x6a625a82bd0352)) (q (w 0x19417b8151028d 0x16240688aef021e 0xab601f8ad4828f 0x1624009824d147a) (w 0xbcc14e82f702a2 0x1940a382d901a2 0x2ec42b68794828f 0xabe3f981c305a6))))) (q (q (q (q (w 0x28b415781470449 0x1b3a0a3c2f317e6 0x51a157c63d00da 0x8ec1798bf30f5a) (w 0x5ec167812c860b 0x9ec2e5813111ba 0x1eb417b81a9105a 0x3445558b1b03ce)) (q (w 0x164c182823b05e6 0xc14068823b1556 0xe940ef8ab6874b 0x1982182c0d1060a) (w 0x5dc3c9422b8456 0x85c40289d0874b 0x28ba1d2c0d1074a 0x57439443cd8aa2))) (q (q (w 0x1f9c36943f38c9a 0x1076470814a87ff 0x5441d283cd0025 0x34415d829d0f86) (w 0x93407983fe879b 0x4c1e6810f05b2 0xe96068829d074a 0xe961d2855f1389)) (q (w 0x1b7432680e514cd 0x6c00982bb074a 0x54418280d11446 0x10721d2c7c302e6) (w 0xb6c08780d10c56 0x5cc1d282f303fa 0x4c51187c302a2 0xaf21d2c30501a2)))) (q (q (q (w 0x27440c981970afe 0xe96068899b074a 0x4c4708ad50cb1 0x3441828a2302a2) (w 0x1ac14b828a879b 0x227a14bc1a1029a 0xb5c5c08a8d0d32 0xa8c44a824d086e)) (q (w 0xf3414b87370cc6 0x8fc0a88217074a 0x34457783051446 0xbd41c488cc847f) (w 0x85c18280d1047e 0x9cc3ca8592847f 0xa5e17a88cd04f6 0x85c068823f02f2))) (q (q (w 0x85c0688296847f 0x15b412e8794852f 0xffe4f58874879b 0x1b4a20ec0d115dd) (w 0x6c39489eb0fd2 0x34411f8217007e 0x2ec220ec41d060a 0x207c17981cd0712)) (q (w 0x1144246446f8496 0x15042a983930b96 0xbcc13e81cd086e 0x164c1e68bb1048e) (w 0x5441d2830501a2 0x85c5548297083a 0x5940ea423f847e 0xfc32c83050c7a)))))) (q (q (q (q (q (w 0xe94367846f01a2 0x1c4a0b2c0d1060a 0x178435941d582a2 0x75418280d10c7a) (w 0x34436781650da6 0x1b3c0b286d30856 0x5960688aef01a2 0x2bbc3698ba91645)) (q (w 0x9ec2e5839708c2 0x59410b82f5119a 0x75618280d10d66 0x7540a88aef1645) (w 0xc1406886b302ca 0xa74425843682cb 0x140434d84da83ab 0x7542c38b1b1862))) (q (q (w 0x91417981c3039a 0x246a0eac0d11446 0x13dc2e442458a06 0xbca122c2450b9a) (w 0x7545d8824b0712 0x4c0bc8aa915de 0x34410b83a5060a 0x195a0eac165047e)) (q (w 0x75610b81d5060a 0x118418d429788fa 0xa5c21b81d5032a 0x10dc5378305074a) (w 0xc140688587052e 0x18aa0eac23f074a 0x594009844d054e 0x344466882d021e)))) (q (q (q (w 0xc140ea82f5042e 0x34458988cc82cb 0x59410b81d505ea 0x75659b821282cb) (w 0x8fe28a82450a09 0x135c4298a1503aa 0x2ec40d981b1025a 0x6c0cd821b0382)) (q (w 0xbcc11480d11446 0xe943d682f502e6 0x4b20d8c165060a 0xf9c08341d5840a) (w 0x136c0ea87a117f6 0x228413a8c2d0a6a 0x164c11f843705a6 0x85c1238bb1079a))) (q (q (w 0x1eb40d882f301a2 0x41e0b28305074a 0x9146008a1505d9 0x17342e48a3107da) (w 0x5440688a230036 0xe943d682f502e6 0x135428a8165060a 0xb7c25a887b10b2)) (q (w 0x7ba083c10f020e 0x227c1e68277151a 0xbcc08382db05b2 0xc141d281650f5a) (w 0x1b645dc86ca820f 0x5960f687cb0c7a 0x5240a681151765 0x7560a689790363))))) (q (q (q (q (w 0x1dda0f7c5e10c6d 0x85c326421b842e 0x1f2c2f086450bd2 0x7bc0f681b0847f) (w 0x8a4068816501ca 0x30445e41658f96 0x2d423088a104ca 0x21341b087248363)) (q (w 0x3441da86d883db 0xb2c3e2878083df 0xb2c23080ea848b 0xa8c0f740eb8e26) (w 0x19fa0f7c0d10db2 0x34436c817112b6 0x1cca14bc84d0e4a 0x4c06e858710a2))) (q (q (w 0x7bc00f8297048a 0x34436c85d50546 0x19920f7c84d0e4a 0x17945e581ef097a) (w 0x82437681ed109e 0x19920f6c84d0e4a 0x43c33f81771032 0x41c16d8beb048a)) (q (w 0x213439280d10db2 0x17941b0873c83df 0x7440f681ef0e7e 0x41a0f6c84d0e4a) (w 0x179c5e541ef8b06 0x764104821b0dce 0x117c3c0421b83da 0x16cc17c4245916a)))) (q (q (q (w 0x1f0c52d8a59048e 0x169c17a4297892a 0xa5e0e880eb052e 0x1c3c31689450e6d) (w 0x1eec5f187388597 0xeec07c82cb0bca 0x73420b84a10726 0x1f0c52c8b75048e)) (q (w 0x182a165c0d10026 0x1a942c080dd10a2 0x3442ea87c30caa 0xa7416582b9086a) (w 0x914009829714b6 0xbd40e880eb01a2 0xa5e1e98710848b 0xb2e2518929093d))) (q (q (w 0x160c0094245848a 0x914128815e85bf 0x9160f681d901d6 0xbb655d85e70d61) (w 0xbdc52181c91761 0x91410d87c305ea 0x5e44f941c983a2 0x7b40ec85d50436)) (q (w 0x1ce2122c1c902a2 0x19a21c4c7230bce 0x5dc1cbc66b0bca 0x5dc07743a58f7e) (w 0x175459982da876b 0x179c32243cd82a2 0x7241e6824487a7 0xf4c327424583a2)))))))) (q (q (q (q (q (q (q (w 0x3441b081ca879b 0x1f042f385c68397 0x72e06881cb0da6 0xf21e9c5830f7d) (w 0x10240848bfb0046 0x4c428f817b084e 0xc6c45d8c2d04ea 0xbcc123824b1762)) (q (w 0x85c16d82d713a2 0x161c42f87ea8047 0x934011829d1636 0xed41e982d7042e) (w 0x4c06c80d70baa 0x7240e5824501ca 0x196a011c0d103a2 0x364011821b02ee))) (q (q (w 0x7640e481cb048a 0x1374522402383da 0x4c64268724807b 0x34436985e70dbd) (w 0x16041c4837b0393 0x83a0e5c2290f7e 0x7b611485d50ba2 0x7b40d0858d0fd5)) (q (w 0x8c0e582170f82 0x3943e041ed81a2 0x3440f6801301a2 0x7b601181cb042e) (w 0x8fa10dc5d50519 0x9cc10482f502a2 0x85c3aa824b020e 0x91c12080230396)))) (q (q (q (w 0x6843f5858d03da 0x85c3e081ed0436 0x93401180d10396 0x1941c78a148397) (w 0x3c46e81ca83db 0x182a007c2470482 0x2afc52c858106f6 0x8a401180d104e6)) (q (w 0x1b7210dc241048e 0x36411fc6df0bca 0xd841d280f90bc2 0xbd4122c0d102a2) (w 0x92c0e5800f0436 0x72e06c80ee801f 0x29ba01ec03d0fd5 0x9cc06882670c62))) (q (q (w 0x16243f380128437 0x34410b87c10436 0xbcc14e824d0412 0x7bc10d431b801e) (w 0x7be13980d104ce 0x1b2a10dc58914c1 0x1754150895d0276 0x3440bc863d02a2)) (q (w 0x86c44a86cf0277 0xc5415e81cd082e 0xc6c0bb81ef0a8a 0xbdc179829d04e6) (w 0x3c126820901a2 0xe9444a823e83df 0x99e1b0821b81a2 0xaec11588950391))))) (q (q (q (q (w 0xbcc14e82670f7e 0x9340f7800f05ee 0x17542e88214801f 0x3640778aee83df) (w 0x8fe068823e84cf 0xc5637385e90de1 0xc6e37385e70de5 0x14f418d8bd50959)) (q (w 0xa7415a85a50b42 0x15fc55382f3003e 0xb421d2c7bf0392 0xb462e885cf1246) (w 0xe941dac22906f5 0x16041c481c90046 0x174442a43a58f7e 0x179439b43d38baa))) (q (q (w 0xea407d441d8e72 0x10ae0bc824481f7 0xe32226c3a505ee 0x914128446f8752) (w 0x11e6226824b074a 0x123639f85e50e79 0x8242268241086d 0x17444644495801e)) (q (w 0x3e401182290baa 0x125e23c844d0496 0x1de425080e706bd 0x57c24b82970752) (w 0x91423c848d092a 0xe9422682290496 0xd7e50a842c81cf 0xb021d2c46101cd)))) (q (q (q (w 0x2bbc19a81ed83da 0x147c2e588b5167e 0xa7c44481510a76 0x344389878f0752) (w 0x1972216c0e7042e 0x5440bb817906be 0xd7e06886cf0942 0x5440bb88d50cb9)) (q (w 0x190407580d10d9e 0x10b41afc35f0776 0xd7a216c0e7074a 0x6d21afc0e7074a) (w 0xcfc3a588890b1a 0x10b41af878f1112 0x6d60738217074a 0x1d5418585770b95))) (q (q (w 0xd7e10b85210a3e 0x184c2a084b50cbd 0xd7c3aa84e70632 0x3443ee85cd0a42) (w 0x21543f543a5842e 0x17542e883a5085b 0x39c10b87c10046 0xe960da86e501a2)) (q (w 0x8c2ea85d10859 0x1ac216c0d10f82 0x6d4073821713de 0x185c1c089a6889b) (w 0x1f9c0cd829d09b6 0x39418a82531706 0x14cc2c68013020e 0x7c25a85cd0a6e)))))) (q (q (q (q (q (w 0xe9422680d10f82 0x39c10b89ef00d6 0x11342c381b50dca 0x39c12582e4874b) (w 0x194027444d874a 0x8ac0a880d90582 0x73c56082f90976 0x14842268755039a)) (q (w 0x92c40f8c15075a 0x39c10b87c1074a 0x13e0da86e501a2 0x73e2b689c70779) (w 0x139c18c865f0a81 0x34423287a51036 0x1fac0d082d08457 0x85c3e082530456))) (q (q (w 0x10da160c6e501a2 0x12d416083151336 0x3c01182090a8a 0x6d40738217009e) (w 0xb462c481068583 0xbd44f8815102c9 0x1d5415988a905e6 0x17442c4877b0026)) (q (w 0x596168821701a2 0x4c5778aa9039d 0x161c2c481650eaa 0x34400782090ef6) (w 0x7c0da80e7042e 0xf845b541658582 0x171417983bd039a 0x736123821701a2)))) (q (q (q (w 0x206c1f683e10779 0x16242c381cd0a7e 0x736123821701a2 0x1f044778a070079) (w 0x1faa01ec21701a2 0x10dc18a8a630456 0x85c098803d0a1a 0x73425a801f0326)) (q (w 0x6d4372804f02ca 0xf6104800f01ce 0xd6a027c83f0fd5 0x1f843214165936e) (w 0xe4c2e8837c836b 0x1fac2748579036a 0x8c123807707a6 0x39c10b87c1007a))) (q (q (w 0x1e941af41b581a2 0x66c0f741cd86b6 0x1f041e987eb0c86 0x8c0e6833301a2) (w 0xcf407381b5042e 0x73e07381b5039a 0x7be07382170859 0x174427388270a81)) (q (w 0x7bc0e780230baa 0x6d40e680e6839f 0x6d601e8077039e 0xbdc17981770579) (w 0x73e10b81cd81a2 0x28a4006822f1441 0x92c1688b6f001b 0x6d423d85210452))))) (q (q (q (q (w 0x6d20f7c0e7007a 0x7bc0e680e716de 0x7be07381b5042e 0x73e07381cf0369) (w 0x39c23082e501cd 0x2eba0e7c1cf036a 0x237424e88b50aee 0x14dc21b800d08c2)) (q (w 0x147c0e782290496 0x39c00782090a42 0x7bc0da803d06de 0x73e0bc860e801b) (w 0x15f4163880305e5 0x17542e886b50b92 0xf41b782170046 0x7bc07381b5039e))) (q (q (w 0x3bc328400d801a 0x85c09d40238aaa 0x39c0da803d05ee 0x1552073c00d048e) (w 0x10dc01140ef82b2 0x1dc104800f0326 0x5440b8817902ee 0x6d400680e7127a)) (q (w 0x2352006c5d5007a 0x9cc179400f82b2 0x92c00780f88047 0x1b1414b400f847e) (w 0x3e4109806500de 0x174417b82290496 0x3e201ec3610baa 0xf40a88179033a)))) (q (q (q (w 0xd842ea823f072e 0x39e23e800c807b 0x3bc3dd403d807a 0xe5c11f85e50a7e) (w 0x3be1b081cf01f2 0x3e1b0800f072d 0x3ba09dc2450941 0x1eec09d400f801e)) (q (w 0x92c5ad40ef80de 0xa5c3dd85ea8277 0x92c1dd8342833b 0x67403780f9036b) (w 0x3e20cec06506c2 0x67425083bb01de 0x2812077c3610856 0x8fc0a8821b050a))) (q (q (w 0x14cc29a8342833b 0x128c19a883c839f 0x136c2c682f70a6e 0x94c16b815e83df) (w 0x374144823f049a 0x3442ea8ac90026 0xd841cb8213847e 0x7bc2808c0f003e)) (q (w 0x3bc0ce8587039e 0x1794151800f0a2e 0x10741cb800d0336 0xd8401e823f0342) (w 0x303c109400f81ce 0xd84073839710ee 0x1daa077c00d0a2e 0xe5c2ea80ef02a2))))))) (q (q (q (q (q (q (w 0x3be1b080e7047e 0x13fc23782870c59 0x3bc032842b03de 0x68420e800d0336) (w 0x39c1b0803d047e 0x2c6c17940ef801e 0x5c4341895b02be 0x3440778535039e)) (q (w 0x39c0078397047e 0x7ba077c54506c2 0x3bc280842b039e 0x68420e800d0336) (w 0x39c1b0803d047e 0x8fc0d0841d038e 0x3be0738361007a 0x10ac17b85391079))) (q (q (w 0x68420e84e70b1a 0x141a0afc361047e 0x17442cc419d8ff6 0x14220e7c2290baa) (w 0xa5c31681cf0b56 0x14f429d83930752 0x3c077813b02be 0x341b085d101ce)) (q (w 0x1634083400f807a 0x39e4c482f8807b 0x3c077c17704d5 0x4ee120892c801f) (w 0x57e15c82b505d9 0x8a412585730799 0xe240d085d105e6 0x85c0e4815f0b02)))) (q (q (q (w 0x73e4e8815f801e 0x7a0f7c5d106ed 0x13b42bf831b00c2 0x6840e7829d03de) (w 0x4ec53f84dd0712 0x7240af82410a32 0x4ee007800d042e 0x4ec3df8bd30019)) (q (w 0xf418a415f801e 0x1f042e7854904a6 0x7c546855f01a2 0x9f412087550ce2) (w 0x343df85151756 0x6720e4c00f0276 0x1b9403b81c9094e 0x19c40af84e7166a))) (q (q (w 0x8a412083ed0eaa 0x2eac2e6827d151a 0x343df85150baa 0x9f20afc00f0276) (w 0x1fac06887c1076a 0x1efc42d81d102be 0x676006800f0276 0x216413e86710ed1)) (q (w 0x1efc28a815f033a 0x36006800f0276 0x3400d823b02c9 0x1764540400f8baa) (w 0x17c11d82f70f4a 0x6c00785210eaa 0x9ec2e585d5001a 0x3c29087550f6e))))) (q (q (q (q (w 0x4ee2ea800d0036 0x6c0688ae915c9 0x7a0afc5d5001a 0x7440af82d1107e) (w 0x173c09d87eb0aea 0x9f409880d10ba2 0x1754006801b0476 0x4ee00785210a1a)) (q (w 0x74400f81a9009d 0x82c2b48a3f05a2 0x3c286813b032a 0x8ec3db827d0262) (w 0x6c06885d10b9e 0x23a2007c5d5001a 0x2664184849d0752 0xb442be888d0f6a))) (q (q (w 0x172c13d81cd0386 0x3400d82f3001e 0x82c0e6404f8baa 0x1754006801b05e6) (w 0xbcc589804f001e 0x8ec0078461001e 0x3e2ea800d0036 0x3a027c1cb1525)) (q (w 0xa6400d400f842e 0xdaa098c5d5001a 0x19403682970752 0x3c11d87bf01a2) (w 0x5342ea800d0036 0x4c40a8817901f2 0x3c11f87bf009e 0x3c3df80ef0baa)))) (q (q (q (w 0x25443d808881f3 0x25642ba8541154e 0x9c07c800f01a2 0x6c11d8223043e) (w 0x3e42c085d5001a 0x3400d823b05ee 0x169429e400f8baa 0x1b0c15a8bd5004f)) (q (w 0x3400d823b0f6e 0x3600780f90baa 0xdc270400f81aa 0x342c4803f0e7a) (w 0xc8c042873710ba 0x256293800e8113 0x19a439487b30c99 0x5440a9815702aa))) (q (q (w 0x1c7430880d58d06 0x187c2c6811f0ae2 0x184207cc10f12c6 0x1cf208fc10f01a2) (w 0x7c42c893514ba 0xfc02c84030b16 0x1c7202cc00d0e6e 0x16430f8089023e)) (q (w 0x295c10f405981f2 0x20dc042861f024a 0x22fc2134089814e 0x36438e86690212) (w 0xa3405c80c501ca 0xfc16e824d1366 0x4940e2819b147e 0x20dc05380850c3e)))))) (q (q (q (q (q (w 0x22604481a50dba 0x193202cc89300b1 0x40c33481590472 0x90c30f802b0042) (w 0x9d402c815101aa 0x26540448b0704e6 0x224c16d82d7044e 0x34436e402b97e6)) (q (w 0x1d8c01b405985d6 0x2260048005016a 0xf4406ac957003d 0x1cf40048125148e) (w 0x3460c88c300b2 0x1f403c861e81f3 0x554364868280f3 0x47e326815107e6))) (q (q (w 0x1ec2098c1710d91 0x306446180590b12 0x35439e413b801a 0x3460c88c300b2) (w 0x3942c586dc81ab 0x4ec38e80d51216 0x3e403c864d023e 0x286a03cc70f00b2)) (q (w 0x97c14d82b10552 0x39406d86dd0cd2 0x138439b40d581ae 0x1cf406a871d0b1a) (w 0xac10e81df00b2 0x20c042861f0112 0x2260068c1900f2 0x86404487c90299)))) (q (q (q (w 0x19402c80790056 0x19942d7866a8057 0x1c442d7870a80b3 0x2262d7873280f3) (w 0x1e603c831115e6 0x253206ac1510f45 0xdd444b40f98472 0x177c06d8413029a)) (q (w 0x47e00685bc81b7 0x1be3e7806f146d 0x307209dc00d1225 0x92c50a415f801a) (w 0x6562c5801e82cb 0x7a0cec25d003d 0x157400f41a58ade 0x70e2a2857c8353))) (q (q (w 0x12d20e2c763003d 0x155c00f41c98a8a 0x7362a282688397 0x12120e7c00d0925) (w 0x342ce41ef801a 0x84e006859e8417 0x7a10cc00d0b35 0xf4400f421b8792)) (q (w 0x8ae2ad801e844f 0x1242117c00d0b81 0x342df423f801a 0x9162a285928487) (w 0x202a12ec263003d 0x151442c425f8a8a 0x9a62a2888c84c7 0x7a142c5450915))))) (q (q (q (q (w 0xcc400f428993ea 0xa6e4fe801e852f 0x7a154c00d1269 0x2e1c00f42b1963e) (w 0xb062a283f4857b 0x2e82163c00d0d39 0x15144cd42d18a8a 0xb962a28a7885bb)) (q (w 0x23a176c54517e9 0x1f6400f408f801a 0xc662a28886862b 0x242218dc00d09e9) (w 0x15140f14331801a 0xcd62a283e883c7 0x273a01bc545006d 0x1a8400f433d8a8a))) (q (q (w 0xd7e2a286a886b7 0x1c0a1b0c613003d 0x3435e436f8a8a 0xc7e2a2831e86eb) (w 0x16a21bec597003d 0x1d4400f400d801a 0x7e0a3801e8713 0x3a0a3c1931019)) (q (w 0x158410c4397806e 0x1b8c29486ec874b 0x177c295801a877b 0xf360bb804e8793) (w 0x7ba1e8c0651051 0x55c33f43d388a2 0xfb6263898287d3 0x1b7a1f9c16103dd)))) (q (q (q (w 0x6ec00743f591b2 0x19641f986d2883b 0x102c22884290846 0x102c1e943f38ce6) (w 0x18f21e9c7c50da6 0x5840b1865913da 0x1f1436983d302a2 0x6ec1f986dd07ea)) (q (w 0x205c00743d38ce6 0x6ec2e58269157a 0xfc1e981bb07ea 0x6ec46c43f38dba) (w 0xfce2c183f28853 0x6ec45a847307e9 0xfd62c186dd007e 0x5440b1860f0c79))) (q (q (w 0x1b74339840b0d12 0x146c291843682c7 0x65c50084368857 0x173413482770856) (w 0x1b4c0b186df0b96 0xf4c1f9858307ea 0x6ec09d4163807e 0x1ea20b1c1630d96)) (q (w 0x4ec365426988b6 0xfce611863c87a7 0x6ec007810706dd 0x1b7a0b1c163007e) (w 0x6ec01f816302be 0x58e01f842882bf 0x2b6c0878c070d9d 0xefc1dc863d1342))))))))) (q (q (q (q (q (q (q (q (w 0x2bbc23a865907f2 0x22dc21884350026 0xfc0b186dd0846 0xaba0b1c15f0816) (w 0xee445b814d03c6 0x57c0b186df0862 0x18f40ac803f0846 0x108c21883b915de)) (q (w 0x23720f1c65902be 0x43c0a48151066a 0xfc4aa83bf0892 0x196423b801315de) (w 0x58c36f81e30dba 0xdb418741e382be 0x58c36f81e308ee 0x5ac1b441e382be))) (q (q (w 0x57c0b186df03c6 0x78e534800e82c7 0x48c36f88db1401 0x57c18f85ad006e) (w 0xc3e46084e282bf 0x57e0af8a690839 0xcd61c98451047d 0x19cc32c830f0c79)) (q (w 0x5440ab815b02ba 0xda65e48982861f 0x5841b6c46d0ce5 0x58423086d282c3) (w 0xfcc36941618cb2 0x5841dcc15702aa 0x2cdc007416186da 0x263c4e189731736)))) (q (q (q (w 0x260c56180ff0196 0xbd435982b307da 0x544534830f0f36 0xc3e61186d302c2) (w 0xc3e18783b90ce5 0xdb618788b90cb1 0x1b4c4bd87c70b95 0xc3c32c836d02b6)) (q (w 0x245a187c16102a2 0x127c17a88f30202 0x5640ae86590da6 0xc3c31e816102a2) (w 0x4040aa86728203 0x1b4a080c30f0c7a 0x5d431e416182ae 0x55c0aa86590da6))) (q (q (w 0x19ca0bac67302a6 0x1d1c1db416182c2 0x19640aa863d02a2 0x18f40ba87bd02a6) (w 0x19cc0a9865902aa 0x2b0a0aac15102c2 0x2b0a0b0c1551152 0x5840544175819a)) (q (w 0x544178416182a2 0xe204ec09d061f 0x5540a8810d0e8e 0x58404e80a102ea) (w 0x55201cc15502a2 0x244178409d82ce 0x9434680bd013a 0x24601c81510206))))) (q (q (q (q (w 0x14407a815f0225 0x94048800900aa 0xe40a8810d0206 0xc3c0ba81548073) (w 0x18a400740398072 0x5541b480388123 0xec0a081548073 0x2b0c178409d8072)) (q (w 0x5540a880cd01fe 0x2644c182f08143 0x28404e813d00ba 0xe60aa81510072) (w 0x1b4a04cc9810dad 0xe431e815d06ce 0x5440f1403982aa 0x4c4314409d8376))) (q (q (w 0x2c740aa8101013a 0x1b4a04ec15102aa 0xe432c809d02b6 0x2765f280128073) (w 0x2cfa050c16f0265 0x5c42e5878b11a6 0x24601f809108c6 0x118c0488be5152d)) (q (w 0x24632c86dd0026 0x118c0b88ac70555 0x2bba048c09101ff 0x6ec15541018b1a) (w 0xab2048c09108c6 0x29a2081c0130072 0x282424f413382e2 0x556296800e827b)))) (q (q (q (w 0x57e0b181711639 0x5c416681fb0279 0x58e0af81e082c3 0x59e1ce8b390279) (w 0x246048816f82d6 0x26344ae416382c6 0x18f436781330072 0x1962099c1630142)) (q (w 0xfc4099816b0206 0x40e0b180a1055e 0x40c009815f0359 0x148412089b68207) (w 0x4ce29085cd0f4a 0x15d20b1c4dd0425 0x8ba0b5c19303be 0xec04f41758a22))) (q (q (w 0xee125819f0616 0x27e004806308ca 0x92c28f83630a7d 0x67c04f82a6833f) (w 0x27e23681330e2a 0x43637c80330219 0x2e15982b70015 0x55c30c41e385e2)) (q (w 0x9452a41fb8f0e 0x7ec019803b07de 0x4cc15381e300c6 0x54438a824b033e) (w 0x3a012c46d013e 0x1184012403b85d6 0x67e4788672813f 0xe4081879d0525)))))) (q (q (q (q (q (w 0x186c48041e385ce 0x210c23f83950f56 0x1b3436a86dd0f4e 0x12240d680130072) (w 0xc6c1ec866e83f7 0xe436e87a703f6 0x78424481ad0026 0x1b4a0fdc1c70dae)) (q (w 0x2bbc36581fb03c6 0xc4404c41e3835a 0x2660d6801303c6 0x1a320f1c33b006d) (w 0x7320fdc11d0242 0xb6409b82750172 0x84e02d88088173 0x1272117cad10e45))) (q (q (w 0xf2457f40938126 0x56c32d42758036 0x61c0c5850a8527 0x360068648854f) (w 0x24e1e383a30125 0x2d45ca88a104c9 0xb3602a8bec8567 0x2892173c2b70ef9)) (q (w 0x1bc10842f18732 0xa12037c97f041e 0x2e52108c3090696 0xec3694285902e) (w 0x254391403b81a2 0x13945a08950812b 0xaec33080d9012a 0x1b4c17587250b46)))) (q (q (q (w 0x8ec14c815101a2 0x2563db82170eba 0x15ec08a84df0cf5 0x17c13d866101b2) (w 0x5443738a7b1576 0x1b4c09982990f6e 0x1634182427b81a2 0x1f6c400430f84f6)) (q (w 0x20b42fb812502f6 0x28b455d834904e6 0xc3c0a38299144e 0x6b20bdc7b70476) (w 0x21d400982190ac2 0x1f5426e805f0336 0x1b4c17587af1576 0xa7404a872901a2))) (q (q (w 0x8ec18781470e56 0x6b210cc17b0f6e 0x11640094273901e 0xb8c08a86d304e6) (w 0x86440283990cf6 0xc3c395817b0dce 0x34404a829902a2 0x80413f417b8f6e)) (q (w 0x29ec13d87f10aea 0x1edc04a823b01a2 0x51c13f421982f6 0x1eb41cb801e828f) (w 0x149c10c816b028e 0x2543db817b0e46 0x1b4c17587250476 0x25f41e2401f81a2))))) (q (q (q (q (w 0x126c1fe83d70166 0x52402080750622 0x3941304075829a 0x2a0c1bf40958dee) (w 0xbec3b784fd03a2 0x14a4279830105fa 0x17c445482f08167 0x47409b417b8476)) (q (w 0x163404a411d8282 0xc042da88788433 0x6b404a426185fe 0x1bd2130c261012b) (w 0x1c042d6834d02aa 0x9843708a5d185e 0x86404a82630df6 0x25426486b6812b))) (q (q (w 0x86437d830105f6 0x9863a686b6812b 0xc1204ac2eb0129 0x16bc01b8701035a) (w 0x86437d82eb02aa 0x8ec05980950dfa 0x1a059c0950dfa 0x15ac09980850bea)) (q (w 0xdc40b8701038a 0x25437e85af016a 0x2cc37a82810806 0x1bf4293800f0432) (w 0xfc10c86fb012a 0x2cc3b7800e8167 0x25437e8527007e 0x149c13082190df6)))) (q (q (q (w 0x86437d80950dfa 0x1b3204ac30105f6 0x198204ac09501a2 0x118c25240b38f32) (w 0x10244a38c0a8433 0x29744ca8443046e 0x2214528426183ce 0x1d7c01b427382a2)) (q (w 0xd341d7871084f7 0x3b4130801a8503 0x9cc3358281084e 0x1b7c2ed84b31032) (w 0x1a14087834b0b22 0xb4409287850246 0xb6c2d6803706a6 0x98601b883105a2))) (q (q (w 0x1ce2139c15b03dd 0x1b7c140c1a10b1a 0x176c0f3801b0b22 0xb4413080370b5a) (w 0x208403b871085d7 0x175c175821500ca 0x176c0f3801b03a2 0x7ac2d68881030e)) (q (w 0xbae130803705a2 0x1c4403b82810429 0x7442c886df0bae 0xb4413081e70036) (w 0xdc175834d0bb6 0x4c454e42618b5a 0x1ae455a87f08263 0x2fbc036863f047a))))))) (q (q (q (q (q (q (w 0x16342598775069a 0x19413085b50a2a 0x4a211ec0370ece 0x98a140c44b1082) (w 0x2e741a68295114e 0x16d401b85db0036 0x98211ec23d00ca 0xbca175c037137a)) (q (w 0xc440a81b30382 0x706032827b0367 0x19450a81650149 0x24840db40a580c6) (w 0x296052801b0eae 0x10243a383410382 0x16441a680650bb6 0x11b421e87a50882))) (q (q (w 0x1634131851d05d6 0xdc1a58261047a 0xce419980a482cb 0x11b43d28165063a) (w 0x98c2c8851d05d6 0x19413085db0b1a 0xdc1a6834b047a 0x29740d78262814b)) (q (w 0x6ca0b2c7571396 0x29444081650b22 0xbc01b8065047a 0x21fa010c58d0042) (w 0x21fa017c405063a 0xc401a830b078e 0x16341318903005e 0x208450a82610042)))) (q (q (q (w 0x29444081650036 0x176c01b8065047a 0x8f40528881054e 0x22041534021806e) (w 0x1a543ab874e805f 0x80a018c065030a 0x2fc01840358682 0xdc2ed802f069a)) (q (w 0x106c139402f8042 0x265c22882e50063 0x2f407484490f72 0x1d9c5f08691079e) (w 0xbc052c2610b6a 0x22840e6402f8042 0x84078800505ae 0x20c2002c261005e))) (q (q (w 0x1601b80050882 0x118404f895f165d 0x153c00d80d704c2 0xbc016885d0bb6) (w 0xdc08780650042 0x17342038444813f 0x21741308005013e 0xdc010802f005a)) (q (w 0xec424e400580ca 0xb6c28187e2813f 0x2f601b80050042 0x160c2e4850f05b1) (w 0x2f41308005090e 0x2540888818800b 0x25422a8030817b 0x118404d809e8063))))) (q (q (q (q (w 0xcb405e80310dce 0x236c036830b0c7e 0x265c5f78675090e 0x1ba418f8add06de) (w 0x143b38be10d1e 0x3c401680ed10ba 0xdc010802f0022 0x1603282610b6a)) (q (w 0x8f40f5812705b5 0x44a002c037000a 0x64c1f14021869a 0xc8431c8012805b) (w 0x11439c402f861a 0x102c0e3839307aa 0x127c25087110616 0xa7c47282d111a6))) (q (q (w 0x1cac327813108c6 0x544357815b02b2 0xc654e80950e3e 0x56439587d10c9d) (w 0xc60188a9d02b6 0x394022c58d0025 0x27e01f81548137 0x2eb4007c03f001d)) (q (w 0x3a61898738817b 0x3a076c17301f1 0xfc15440f18a5e 0x8441e5830a81f3) (w 0xfea098c1410892 0x55607281cf06e2 0x5220b2c03f164d 0xfc1074149807e)))) (q (q (q (w 0x64e01f8214830b 0x52a0a6c03f0299 0xfc0a7414b807e 0x6ce01f828a829f) (w 0x238a0e0c03f0519 0xfc46c41eb807e 0x83e01f86328407 0x17ba10ac03f12bd)) (q (w 0x254000423d812a 0x9ce04a83028003 0x257213dc0950f55 0xfc00d428b807e) (w 0xa3604a862e8037 0x2112088c0950221 0x25402142a7807e 0x2542294043807e))) (q (q (w 0x2b604a80ac8553 0x2d4a175c0951069 0xfc16342f1812a 0xbee04a8454858f) (w 0x242a058c0950161 0xfc5de42fd807e 0xc0604a849885ff 0x1f5a150c03f0541)) (q (w 0xfc0704303807e 0xc1604a887c81c3 0x20ca0eac03f03a9 0xfc1ff430d807e) (w 0x1be01f806e861f 0x9d2188c03f0ea5 0xfc0064275807e 0x25401f8074801b)))))) (q (q (q (q (q (w 0xfe01f80b280eb 0xe2a04ac10f0291 0x149c00740b381a2 0xc7606884c28627) (w 0x1f52150c0d10541 0xc9c1af432190d6 0x6541a7800907e2 0xcce524800e864f)) (q (w 0x163c19385910d0d 0xd061a789be864f 0x229c001805712d1 0x26fc1938083069e) (w 0x26fa1a4c083069e 0x17b449584d9074e 0xd3c00180830692 0xd2601b800e8107))) (q (q (w 0x42c00582410a81 0xc9c07a8151082a 0xce41c28a0f141a 0x1ec001832b0012) (w 0x34c404400b8682 0x86400540d382a2 0x283c183833901a6 0x54403d83850656)) (q (w 0xc9c001800901ea 0x119c600400b8682 0x12403d84150e2a 0x2c1a781510682) (w 0x5841f284388017 0x118c22381350556 0xd04024834f02ce 0x16a024c00b02a2)))) (q (q (q (w 0x2024269878908be 0xd0403d800b0092 0x2c1af81c68017 0xcca005c34f0012) (w 0xc7c2c68263052a 0x20c00d871505b6 0x44c1a0805300f6 0x84a024c34f0016)) (q (w 0x14e231878908be 0x14c22382210941 0xd3c0a8800b0092 0x532005c34100f6) (w 0x532024c43315de 0x2c02484a30166 0x1e24193834100ca 0x12a024c5fd118e))) (q (q (w 0x22bc02440538396 0xd3c2fe88c70f12 0x1ee52483488093 0x20c00d82630096) (w 0x2ce2c6834f0226 0x8a440d828f1801 0x20c00d800304f2 0xc9c059834100ca)) (q (w 0xd3c227844b07c2 0x2cc004835f038e 0x2cc08340d3869e 0x1e9c0f740d381a6) (w 0x206c4ba89f9011a 0x124005834100ca 0xf8422880b30026 0xd3c22780d30896))))) (q (q (q (q (w 0xd040328a6b064e 0x2cc00980490016 0x241af81c7064e 0x113c029834f0166) (w 0xd3c059800906be 0x126035814e8017 0x15c1a788311611 0x191a029c00b00a2)) (q (w 0x6b417f864901f2 0x2d3c23787150bda 0x484087834f0006 0x6c029800b00a2) (w 0x11bc38a40538106 0x144090834f169e 0x71c02940578016 0x1e9412f85ca8167))) (q (q (w 0x229c3a4800910fe 0x2cc028834f00a6 0x249c36f40d38016 0x2a8433986cb01eb) (w 0x2a44069862b0036 0x49c090810f0106 0x229c00980b300ae 0x2c028834f00a6)) (q (w 0x13540254057864e 0x144029839100ae 0x2b2a005c34f0016 0x2c0c5800b1696) (w 0x1d9c007404b9082 0x5341b983fa80a3 0x145c1a8814480a7 0x43c0a54057873e)))) (q (q (q (w 0xcbc1ac860c8107 0x34e08782148167 0x52a07cc9a31239 0x1f41ee410b80ca) (w 0x1fd42968a1880fb 0x1c3c151865c8227 0x2d341a6804a8243 0x1f0c1738bd68097)) (q (w 0x4d6244841502a2 0x94c0cd80e50381 0x59e2c68686828b 0x204a0e5c5ad001d) (w 0x80c379421384a6 0x91c3c684f08407 0x108421183e7115a 0xea43bc87810686))) (q (q (w 0x74c0eb82ea8433 0x7020ebcb251472 0x118c404422193d6 0x10543c08257082a) (w 0xb2a12bc15104ae 0x97e12b842502a2 0x9e61258b9304ad 0x702147c3e90e49)) (q (w 0x9e436042cb8336 0x2aea12bc25704be 0x91c12082eb826a 0x97c13c82570f92) (w 0x91e0dc81c08483 0x2f244548ad31451 0x5740ad86490cca 0xaca12bc489051e)))))))) (q (q (q (q (q (q (w 0x51c179425f852e 0x51e11d858d17e6 0x1cfc0a388390dd9 0x19fc2c180d10db2) (w 0x30a40db414782f6 0x4cc11d87d50642 0x1634524801b028e 0x4cc5c480d10692)) (q (w 0x292400d823b028e 0x6a0a3c3490b1a 0x51c0d6427981e2 0x1c6412b862a828f) (w 0xa3e06886d9028e 0x172c06782170385 0x19fc0b48b21026e 0x1bb4147810f022a))) (q (q (w 0x70c23684808387 0x1bb40a3871901ca 0x9ca0e1c0d10db2 0x17e430382e102ea) (w 0x9c41214175854a 0xfe20bac17504de 0x7ba121c3c1081a 0x51c38c8257081e)) (q (w 0x9cc123817484e7 0x70c39f824301ee 0x39401b86ed04a6 0x34436c81470e32) (w 0x1c6418d86a30e5e 0x94c3f38257028e 0x1c6406886d90dda 0x3b400d40f7828e)))) (q (q (q (w 0xa3418280730c92 0x1a8c207830104f6 0x1c6407282570e5e 0x3b606886d9028e) (w 0x73c19780170c19 0x95c076862a82eb 0x104439e80d10db2 0x1bb412181470e32)) (q (w 0x1c6406886d901ca 0x1cfc07b8457028e 0x5d41fd40ed8386 0x3b431581191262) (w 0x51c38c80e504ae 0x1b64376872f0d46 0x1cfc07b845701a2 0x1c6412b808d0386))) (q (q (w 0x3b606886d9028e 0x70207bc39b17b1 0x3940468015802a 0x235c33f8111135a) (w 0x95c35184110e7a 0x3b438c80d10db2 0x7bc147810f028e 0x1584079411184ae)) (q (w 0x1c6414e82bb0e7a 0x51c07681070e7e 0x5d612b81ee81e7 0x5d418080f7047d) (w 0x95c397811101e6 0x2e2079c1470e32 0x114422d867f02d2 0x1cfc147810f01e6))))) (q (q (q (q (w 0x51c06880ed020e 0x28a42f881f08173 0xb6c09c81ff009a 0x5a42fb8123033a) (w 0x174c1cc8a28809b 0xa340a440ed82d2 0xc2c008832d0552 0x1c2c1a783470c42)) (q (w 0x3b400d8b230896 0x4dc06680cf0196 0x39412b872f0d46 0x34436c81470e32) (w 0x19fc02686ed02d2 0x25405c845108b6 0x51c38c80e504ae 0xcc2008c0d10db2))) (q (q (w 0x95c147804d821e 0x104406886d901ca 0x1cfc05c82bd0e7a 0x51c38c84510022) (w 0x1cf405c81e08023 0x2e60a387190822 0x4605c801102e9 0x1cf4244858309f1)) (q (w 0x2e600886650836 0x5340328be90381 0x11c4166835e819b 0x126c399823b038e) (w 0x2c38580090172 0x44332871901ba 0xd22067c0d10db2 0x16340d680dd975a)))) (q (q (q (w 0x2ae2067c00b019e 0x9c3db40ed97e6 0x3b42ba81f30402 0x160411d8217154e) (w 0x1502013c0cf01a2 0x9c39e823b16ca 0xa8c0b182570172 0x1b6400886650e7a)) (q (w 0x9e05c802701a2 0x256407e832915f1 0x3c2c08a488173 0x33e013801b087e) (w 0x1cf2076c0d90429 0x34436c80cf0ace 0x322079c0110cca 0x95c351807305e2))) (q (q (w 0x106c15180270036 0x1b6406c80cf0e7a 0x45c008866501a2 0x1cfc07985650ac6) (w 0x33c39e80ed029a 0x199406886d901b2 0x2462064c2570022 0x2fc423689910176)) (q (w 0x3b408783110192 0x19fc013801b04ae 0x199406886d901b2 0x262c2fb40bb8022) (w 0x34436c80bb0dda 0x4433280cf0e7a 0x71c52440bb8cfe 0x9c00d800f1136)))))) (q (q (q (q (q (w 0x1994067873d0546 0x32606886d90022 0x7c4007800b166d 0x324376812305b6) (w 0x2ec0cb80270036 0x11b41b040278cfe 0x9a064c037050a 0x19fc05d80c901b2)) (q (w 0x4433280d10db2 0x1cfc228888a804f 0xa8c588802708b6 0x1994067873d0836) (w 0x7bc06886d90022 0x1994067873d0836 0x612008c2570022 0x6a013c1bd0372))) (q (q (w 0x77c00d40bb97e6 0x33e15187e68193 0x73a076c4c1054d 0x1d7c00d405380a6) (w 0x2c8c034801a81e7 0x1c1c34980b281ef 0x5c02981ef039e 0xfe40a4814d0082)) (q (w 0x5e24d870507f6 0x5c38480530e45 0x2ce2658672802f 0xb6068822d0059) (w 0x17fa07eca5d0035 0x1b62088c1a3047a 0x8c40b541238a4e 0x5fc0be81928273)))) (q (q (q (w 0x39404c86ce828f 0x1cdc03a870e8133 0x5e00b84110d56 0x58e25580010c45) (w 0x53a0b5c2230035 0x16345da417580ca 0x57e0af867282ff 0x193a0c2c3750035)) (q (w 0xbea0c9c71105fa 0x1e9402541978832 0x34c04741a38bba 0x77e04b89b08387) (w 0x7ce2308c1316f1 0x7fe463878913cd 0xeb404b81410095 0xefc08d4201869a))) (q (q (w 0xd942c688e90d0e 0xe7c4b3838c8237 0x6b43434215868e 0x104402681488463) (w 0x90e16281c0809b 0x3a123c3b30cfd 0x48c36b4273934a 0x9ee31586868247)) (q (w 0x1a1a0f9c33b03e5 0x178c14d4285811a 0x394118428f91b6 0x3944eb870e8463) (w 0xa6e08186d2852f 0x1a1c04c85dd1531 0x6b413d42a9835a 0x11441c9804a84f7))))) (q (q (q (q (w 0x11ba159c31b1086 0xaf61d489ff0d5a 0x68c2ee89b501f1 0x3e61a681ad0a2a) (w 0x2b7c11380850c3d 0x262162c00b111e 0x1d12166c075032a 0x9f2170c6f10b62)) (q (w 0x7f642d8afd03fa 0x2092178c13b0dc5 0x44217dc5151206 0x2e52088c1b902fa) (w 0x43c3b9417d8362 0x6e60a4896f0363 0x194a180c01f0035 0x59a182c66d02f6))) (q (q (w 0x3dc01b416781ca 0xbc40b3800f05a2 0x445f340f7838e 0x45c08881c085e3) (w 0xf4a088c2531136 0x3de0e380d101ee 0xc460a683d1039d 0x5dc1ce87890bd5)) (q (w 0x66c37882a70cb6 0x7c066884904a6 0x524032810f15be 0x7ca18dc00b029a) (w 0xb4417280370582 0xb9618d868683e7 0x5fc188c02f0621 0x43c56f80cd04a6)))) (q (q (q (w 0x2c0a6814900ca 0x3dc06882e50912 0x29f20bfc1670b1a 0x102c0d5877902ee) (w 0xbc3b2800c85cb 0x43c56f803b05ca 0x5340a4806500d6 0x59c2c680f701a2)) (q (w 0x3dc0f9817f0036 0x1824152400d8b1a 0x10bc01380ad04de 0x226c08b81d90d56) (w 0x2ed4208841304a6 0x4418884890d0e 0x524032810f15be 0x163407b80d1029a))) (q (q (w 0x340bf801b02ce 0x5dc3bc400d80a2 0x3406883d2804f 0x19cc026829a801b) (w 0x1b2c3438149022a 0x340e3402f8dba 0x2bbc0bd8672801b 0x3440a684690077)) (w 0x3436c83c900a3 0x1b7434382b301a2 0xf781a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(2,118205755318287),(3,98967590600839),(5,1695883),(6,127006076157984),(7,999534),(8,15704342625),(9,14362787926),(10,247725468772589575),(11,5030607101831132010506663707803670),(12,139103993200816),(13,1425454),(14,70427603630808318149271692),(15,128657894269024),(16,1058464123824849010),(17,12148170928),(18,139103255109665),(19,123709555335321),(20,8523413693231168610473),(21,1116995523670302840),(22,129208052736173),(23,74961296860340146393055254),(24,1134975284072947737),(26,4401797928711388312316342732701834),(27,15704481907),(28,12214255649),(29,7896026214890761060375),(30,16980435131),(31,8264825944945488822298),(33,149740858032515981467977709750960246636550),(34,15503638614),(36,25840268263441),(37,129207381917903),(38,544988887064510486),(39,123705259122711),(40,7895994625921695088654),(41,3579064714900919287830),(43,129206509478074),(44,1135035759159369752),(45,123709018439833),(47,12148138137),(48,517946396499173414),(52,16980467887),(55,69520835506133846121111594),(58,34458186280152716219252758),(60,76170960747889306324623431),(61,128658296430639),(62,96218408689799),(63,1040445877024596103),(65,10402136078),(68,1053968765031506022),(69,113261375783055),(70,47832447057934),(71,909811793634459680),(72,9150598484287764537398),(73,68010047315152665858064526),(74,10402136086),(75,127007486197961),(76,7600896327962235428887),(77,127005807271959),(78,963886330948821017),(79,8188125263),(80,15100780689),(81,43433863626774),(82,64986625673201157122515059),(83,96218677321870),(85,14832836784),(86,1823983689890152463),(87,129208119845037),(88,34456525915544701768908806),(89,55011880739619910470516768),(90,15704932475),(92,41210814530129225988651082743379525807),(93,12550774830),(94,128658297176186),(95,12550594707),(99,8744806156107557232810),(100,102815948431406),(102,579412159893152001696259637270),(103,544983387359035417),(104,183),(105,85218660974614),(106,11745468449),(109,4095614081361433067545),(110,128658297176179),(112,391845606865551379),(115,6493974553112019918870),(116,9298194926832661782578),(117,16980385952),(118,36574101684445491195469849),(119,1843353),(120,8188125231),(121,129205166882862),(122,623976790425895420229385953306),(123,41210753635851741183819442423379263502),(124,1139539913777733746),(125,123708951101600),(126,1058470170803527726),(127,123709488226461),(128,127005808066583),(129,123707273224246),(130,8634013077484957196454),(131,16980295867),(133,9596829722),(134,65288340659811394471993479),(136,2332729662021641504674329439322118),(137,8486430117694683340827),(141,626468390562236542135330152503),(142,900807896941625491),(143,8188182587),(144,9150512885651294593079),(145,1053968768856612918),(149,14362001441),(150,16980181173),(151,1135035764461666505),(152,71032288009629259174928499),(153,2072749),(154,9664471073),(156,1035930730847658157),(157,7718420539),(158,1013428677307007133),(160,14832697501),(162,752164365528424503),(163,60476293931022),(164,2147696662),(165,2147696654),(166,2147663886),(167,1745010702),(170,33551270559020860517572640),(175,1013409979434450972),(176,136904298848413),(177,34458297014635613919461382),(178,4464575984431777832985),(181,96768432914478),(182,1135030263882932320),(183,123708950945945),(186,9596780566),(189,11745337497),(190,1053966020346560635),(194,95665699774523),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,99515601338502),(201,9298086833846011297814),(202,1499250),(203,123314898163171308824371229),(204,194620672491619),(206,102816485367922),(207,6715317436811363745814),(209,139103993192648),(210,134704470073458),(212,1099002567986659442),(213,15101264017),(214,1761394),(216,15100780571),(217,30790016876566),(218,15100805265),(219,1035927981128999046),(220,8301962676950272311318),(221,119309226336310),(223,495452590436720681),(224,30239925518358),(225,909780456948629526),(226,842271545871089778),(227,1892466),(228,15705333875),(229,8389550190),(230,819754100241612915),(231,53332220182560),(234,6862891436129814577174),(235,2474701577789425125520500542619654),(237,7600743172038122463310),(238,14905446625006609326090),(239,1040455223477919946),(240,2039922),(241,977394932284088435),(245,47830903504921),(246,7674737326557384409110),(247,53332488683552),(248,1053937981860438154),(251,11812470841),(253,819741454247182390),(254,1139539913509126318),(255,1040455223813464266),(256,1058472919917895825),(257,9297996749208476827706),(258,8560329705973458714759),(259,936862535436583047),(261,66528238829624),(263,53331615760401),(264,1058466873074098291),(265,544998780790300697),(266,932357828646461472),(267,2072825),(268,123709488226464),(269,14295916658),(272,569520124632220564321810636822),(275,14161174642),(277,14161436786),(279,1053968771675185248),(280,7650861079),(286,1823976541990764550),(287,53332488618016),(288,1761313),(289,2176963522319282823190),(290,1117019165787865203),(291,8634089650771169460252),(292,136903090577553),(296,16711950496),(298,8053899350),(299,128649974784033),(300,1035941174194331672),(302,102816350888050),(303,70730277852617835709161586),(304,138552894513267),(305,15436898419),(306,837769598330101906),(307,1013409981917487127),(308,4612231017210728374301),(309,15100805273),(313,1053968769125138490),(314,1053937979980898319),(316,11677941863),(317,62675854032922),(318,16980467888),(319,76171477274750966398550184),(320,990902981179441290),(321,9298212983018318332079),(322,117651435421710),(323,15571099793),(324,111063224967282),(325,43432856993809),(326,1842004685469474822),(327,1139539910153420914),(328,1058473470882160855),(329,837753100084658209),(330,1058470171139063982),(331,74961001415153963139481655),(332,1433760),(335,123709823770769),(336,1013398432146481206),(339,544983387358937113),(340,76473228898109534568857623),(341,123709823844509),(342,47830903496718),(343,927841588460568591),(344,102262232268823),(345,8670902026293318705184),(350,76171477274750969687171214),(352,1013427577795747955),(353,136904231354464),(354,74962071718162992789913714),(355,7718395951),(357,91812912316438),(358,510087515442510320916517634080),(359,127007083331729),(360,138550948356211),(362,1135033563760001135),(366,16979959923),(367,16711598166),(368,1135043458022465656),(371,11342708889),(372,463901001343385614),(373,8264952087524081270817),(374,76473708734156024967446643),(375,8523332624587571912846),(376,1053965470590263402),(381,76473229078276613703336080),(382,43432856961041),(383,25840670949393),(384,128657893621806),(385,7600878292671192629274),(386,96209616470040),(390,43433863675930),(391,614087780985137541250898649135),(393,8188158055),(394,842269348861263986),(396,9298276019114752237646),(398,10536534032),(399,102265118482547),(409,128658296487983),(410,121510061416480),(413,129207180583116),(414,1134990677236408344),(420,15704416366),(427,1139534415212994764),(429,8338874180054748971122),(432,139102986346610),(437,7674777879853409886350),(443,1022377595532795942),(444,15772434637),(445,463901001410535466),(446,102816485294194),(452,71032251147682251260616818),(464,116562259992721),(465,123709286916303),(466,563016481593163832),(474,797193762584780842),(478,1053955574985515066),(481,1522263958689046546),(484,11677851755),(486,123705863102487),(494,96218408689806),(507,8486430115491096485970),(508,48384350765078),(512,16980582613),(513,8486434621845811880075),(523,127558450012336),(563,7859033637662647066764),(564,32437740740622),(565,12349341841),(569,16980385997),(577,47832514355238),(583,16711491744),(589,463919145969901590),(600,15705358563),(605,12349317265),(613,563003285641101341),(629,1121512869341003952),(630,129207784399021),(631,495422350444281870),(637,8744670988740275822634),(675,1053955574717079606),(682,355814610286411801),(693,98968060436655),(721,1121498023853416620),(733,123709555286161),(745,96218610139289),(750,139103993209039),(761,391856601981779985),(763,12550815901),(765,1013430876867518668),(768,941318849084186656),(769,1058464123825021063),(770,32437740716054),(773,1035926881885814886),(775,1310865),(786,1058469621853167731),(787,1049465720797520014),(788,1135009372893569078),(789,47832447057946),(797,1117019165250486383),(810,810742502202212376),(828,355814610286411798),(835,1753174),(840,837749804301860922),(856,1135006073687965820),(867,123157450194977),(906,123155772473377),(912,1135035761172635702),(940,932341891634372743),(947,16711630971),(950,1135043461243691128),(953,15100780698),(954,139103993348298),(956,123709555335328),(964,123709890896079),(971,1135020368278282318),(974,15100747921),(975,136351522750616),(977,11745468576),(978,16980353224),(979,9150593984536427307062),(987,1507503),(988,139103322128538),(993,1417376),(998,9150548930945954291766),(999,8486322008206566809616),(1010,8634112177563386011744),(1015,495422350444249102),(1016,1117022465396441256),(1018,1035930179346415643),(1019,1135024762096869462),(1020,1058470171138973835),(1023,1053965469784858720),(1024,842269349062525062),(1027,381322408580641962601415589930),(1028,85772108693537),(1032,47834259308599),(1037,14228791503),(1039,15570952337),(1041,129207046365338),(1046,102816753819802),(1047,3948067134974747607087),(1054,74961702814824861019668632),(1057,544988887064903712),(1060,8633913992245169733770),(1065,113812943519879),(1067,463901001410535438),(1069,139103993348266),(1070,129206509420686),(1072,3800470679781707800623),(1074,12550750365),(1078,1035919732711039073),(1079,770182610449481754),(1081,819708464468508697),(1087,139102315430088),(1088,118211057508499),(1090,123709488201888),(1095,129206710821018),(1096,9297978736457355100186),(1100,120960708993171),(1101,517946396499173398),(1102,120960373448851),(1103,12081045675),(1105,1013429227600077003),(1108,12147990681),(1123,15101305032),(1125,129206576603334),(1128,1035951623716331725),(1129,123709823721632),(1135,819734300642893839),(1136,819750799357165583),(1139,98968060395688),(1140,1053963273178300620),(1141,129206509445262),(1144,32437740740630),(1146,1135035764528881872),(1147,4612231007314452414493),(1150,1035913683047555097),(1154,1139539913509298381),(1155,129207784300683),(1159,1135035764528775372),(1160,69521130672060028032958496),(1162,123709018407072),(1180,12013887648),(1183,15100977305),(1185,9298167937122211668057),(1190,136901010129049),(1193,8671005660219488985288),(1196,8597218666330316988586),(1200,115462278439051),(1202,436896997308817433),(1204,8486322025257252274310),(1205,896312544523829383),(1208,1035951069798907937),(1210,1035945575999725773),(1215,126457662529583),(1217,101716369547318),(1220,833229156942012438),(1223,139103993299117),(1236,114912522731674),(1237,85217990074400),(1241,98416425255046),(1242,15839338695),(1244,15570960529),(1245,463901001544753174),(1247,113813010727054),(1254,129207784562858),(1257,1062978719843836079),(1262,13557522579),(1264,111064097464474),(1265,941312800562167822),(1266,1135033562417815654),(1269,8486511180284925698087),(1272,12349284497),(1276,9298280538113918492876),(1290,113259361722383),(1292,927843788289327131),(1293,98967590625448),(1296,837768498281513018),(1298,810744701695393960),(1301,842269899086971035),(1305,15570698321),(1307,8486430115490425069607),(1309,972895730300797075),(1315,1053957775351300234),(1317,30238314774542),(1318,1121499123365044366),(1336,792729753027223687),(1338,129207784300717),(1339,129207381500043),(1350,16980541675),(1355,120960373448861),(1356,129206576603278),(1364,1117015867252736089),(1372,136901010251948),(1378,123705796829338),(1382,12148170927),(1383,927841582420713487),(1385,11342651537),(1388,121510599188622),(1391,129206509060238),(1399,117659959230487),(1403,1053968767111782428),(1404,70730646913613845308473515),(1409,810744151738220686),(1425,43433863675926),(1426,549472143847866394),(1428,16980476061),(1431,1008919572671488015),(1432,43433930907686),(1435,128656685785135),(1438,11745362065),(1443,837755299107913761),(1450,129207717453959),(1458,941318849084194848),(1459,1013428677307007121),(1466,138554170466473),(1473,247725470450499606),(1478,4464575989931483717654),(1481,11812413585),(1482,138554170097787),(1494,128658297176175),(1498,9150593984536695742522),(1504,101166680875153),(1506,129206509060111),(1510,129206508019727),(1522,116006597615641),(1532,1035941176476033082),(1538,9298086856935688495119),(1540,129206508986510),(1544,15101198493),(1546,129756265054353),(1548,15772115119),(1551,96768768434215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573428 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xf2411d860106d5 0x1b7a0b3c0d10db2 0x30c339887f04d2 0x23ac19281fb0252) (w 0x59c1a6885d15be 0x34436e80f700ca 0x30e343800b001a 0x51442440f7850a)) (q (w 0x2c00883c9028b 0x34c56f4167801a 0x39407b806502ce 0x67a061c6870186) (w 0x1b4c01380910202 0x1ffa013c0d10376 0x2340134091803e 0x34e00680c30d0e))) (q (q (w 0xf2413a83a9048d 0x39400588f1028a 0x1940068091004e 0x24606980c30d0e) (w 0x23403289ab15bd 0x3406180270122 0xbba013c1c70d0e 0x234032884916ca)) (q (w 0x344365800b0822 0x3437683c90476 0x66c153865a8123 0xea407d810502ee) (w 0xf2411d80910dce 0x344365800d0dda 0xcec15582808123 0xacc373862503fe)))) (q (q (q (w 0x1a1c0058091069a 0x163401386f1038e 0x1941658224804f 0x8ec129808d0123) (w 0x151c59b801b01ca 0x9c00683bd01a2 0x23410681c08187 0x14c436780e504a6)) (q (w 0x45410740d381a2 0x260c4f886730c7a 0x19ca07bc0d102f6 0x9f418e86df04d2) (w 0x8ec07b8aef05fa 0x34436786dd015e 0x3de08c8110815f 0x12fc04680150c56))) (q (q (w 0x9c06980e504a6 0x34c00d80af001a 0x1a1c0618027001a 0x1b2c5da8154815f) (w 0x34424480af0dc6 0x2be3438027001a 0x14c415780510035 0x6ec36786d30356)) (q (w 0x84c32e405181a2 0x14c4387870501de 0x94c00a80f68187 0x30c046862b01ca) (w 0x30e0ed870e802b 0x56343801500a1 0x89431f84d1050d 0x8ec046806500da))))) (q (q (q (q (w 0x1b2c37385310036 0x34405780150dc6 0x1a1c013800d097e 0x362c081c70b1a) (w 0x544312833b0ef1 0x1b1c17540158482 0xbe41198239045a 0x8e4512402782a2)) (q (w 0x1e8c45485d305d6 0x95c3ff405182a2 0x133446540af8792 0x122069c3ad103e) (w 0x4d44f08645021e 0xa5404b80d30e2a 0x90409580e5069a 0x2bc00d80d10072))) (q (q (w 0x39a024c00d0276 0x12438281350496 0x90409580e502a2 0x6c29880d10072) (w 0x9a024c00d0276 0xe407280491312 0x34120812b01a2 0x1a44065811c8093)) (q (w 0xb3c00583ad00fe 0x46c101407f8496 0xb3c0a085810de2 0x57431f807f0496) (w 0xa4c068803902a2 0x3402486e7168e 0x119c02e810c812f 0xc2c34883df07ca)))) (q (q (q (w 0x29dc10881310892 0x1b8c051810f012e 0x3940a8814100fe 0xb3c14980510036) (w 0x2d1c0ae863f0496 0x90409580490dce 0x176068800d0072 0x2bc29882010dc5)) (q (w 0x14431f801b00ba 0x1b9c5a3829302ba 0x2452024c00d0092 0x3ac00a83a9025e) (w 0x30c105401582a2 0x3bc38783190242 0x39a02ec0eb04a2 0x1fe298801b0476))) (q (q (w 0x4ac0a8801500b9 0x1fc06880390482 0xe407281510276 0x34120812b01a2) (w 0x28433a40158092 0x196c0ac81530c7e 0x3400a804901de 0x562db82f0801b)) (q (w 0x4ac07282c91705 0x340e340498482 0x1760be800e801b 0x1b5a008c0110e49) (w 0x13ec225407f8626 0x6ca04bc46d1652 0x68411480a183ee 0x25ac4b440a3905e)))))) (q (q (q (q (q (w 0xf6c1e140af8722 0x1952061c54d0a92 0xaec15c82b501aa 0x2b7c3824027804e) (w 0xacc3cb40cb80ca 0x1d9c4f282e1171a 0x2c8c51b81c081a7 0x39e0c1816281ab)) (q (w 0x4fc0d0824305d1 0x3de120812b01ca 0x182a021c1f90085 0x11b41b0898f15a6) (w 0x344b889e50cfa 0xc2c1c4832a81f7 0x198a080c8eb10ba 0x30c25487f502f6))) (q (q (w 0x364182828d0c3a 0x94c00680e501c6 0x702086c117022a 0x8ec08680cd183e) (w 0x43600880cd84a6 0x2bdc0e78197047d 0x5ec1c980010e6e 0x198c1b580670b06)) (q (w 0x2eb4396869f0c8e 0x52c032811f0a4e 0x37c07180d90d0e 0x44086860501ca) (w 0x1fc00680d10476 0x6008800d01a2 0x191c384823105f9 0x6cc14e87b680cf)))) (q (q (q (w 0x194112810d8336 0x4118823b029a 0x784577802e8223 0x45433981ad02f6) (w 0x28cc421402f81a2 0x1a1c0f086dd0172 0x34068823b035a 0x18f4017828b0d9e)) (q (w 0x606880010222 0x47c5d683ad06d5 0x8ec066814b00ca 0x34403f800d01a2) (w 0x4341ee407f801a 0xdaa05cc14d00ca 0x2e2040c3ad0102 0x2e4c57740b98462))) (q (q (w 0x52411d80d1035a 0x403f80b9005e 0x600881850022 0x962017c0910299) (w 0x1fe006811302f6 0x106c2b082a30415 0x24455c863a8123 0x8ec17d807f05aa)) (q (w 0x2e60068263005a 0x91422583e109d5 0x2e4411834d111e 0x43c11d80d106f2) (w 0x18ea05cc00d04c6 0x1a42d182d50122 0x204089807f0976 0xb411d80d10172))))) (q (q (q (q (w 0x206007800d0002 0x36c38480ed12c9 0x1fe006807f0c76 0x1fc048c2b30589) (w 0x2040f081ad0d0e 0x1fe000810f001e 0x52c032886f0445 0x1fc040c23b04a6)) (q (w 0x1b3a03fc07f04f6 0xd3436740b9813e 0x3436b809f011e 0x5ec32c8873021e) (w 0x406881150ce6 0x3d4339409f80fe 0x27340fd877503a2 0x344411834d0c06))) (q (q (w 0x1b5c00080d10172 0x344131809f00fe 0x260c3db40b9801a 0x34410b8244819b) (w 0x3440668aee81b7 0xb405c8149019b 0x27c006807f0002 0x3401680cc8173)) (q (w 0x27c05c81ad0292 0x25fa03fc00100fe 0x7ba04fc01b052a 0x152c1e183d707b2) (w 0x74c0de818d04e2 0x684174885700c2 0x187406184b70332 0x51c146823d0c46)))) (q (q (q (w 0x46412980e30286 0xa5406a40b9822e 0x39405c40c38036 0x6c279809f0186) (w 0x182a05cc25304c6 0x5a445482e70f86 0x47c297866301d2 0x7f400d80d904a6)) (q (w 0x34000807f04c6 0x406880b90292 0x5a05cc00d00fe 0x1a1c0068adf03c2) (w 0x6b4087814d00ca 0x52400080b90462 0x1b5a000c0b90462 0x400d801781e2))) (q (q (w 0x6068800d00fe 0x1fe008801f0309 0x5ec33080d9005d 0x2e606886d30476) (w 0x19ec05c809f001d 0x94c0068263022a 0x403f80d10da6 0x34404086d2813f)) (q (w 0x11aa040c09f0002 0x19ec322829d02d2 0xfc17182ff00c2 0x7f44f5872b164a) (w 0x1fc04f80810036 0x344369826304a6 0x149201fc00d0002 0x8a410a8c151782))))))) (q (q (q (q (q (q (w 0x20bc04b8645053a 0x1ac0ec89eb0906 0x53400d8687165e 0x8bc008801f035a) (w 0x45433d800d0e46 0x1b4c087803f0462 0x223a030c0d10002 0x1a1c24d870517ca)) (q (w 0x6b433087291552 0x34391817b03c2 0x1fe06886d30462 0x6c59180cb0299) (w 0x19ec118806100fe 0x344369810f022a 0x1b4a030c03f0002 0x18400080d104f6))) (q (q (w 0x54414c4001807e 0x40088185007f 0x232c19b895280c3 0x25fc040c3ad103e) (w 0x6c120800f026a 0x340008061007e 0x28dc12580a080c3 0xcaa04bc0d1142a)) (q (w 0xe3c05483370066 0x191c12583ad103e 0xce120815112e2 0x12e40c6804303ad) (w 0x93c0df84c5015a 0x7040d980e70302 0x25c01981a101c2 0x19403b807300e2)))) (q (q (q (w 0x4ac07281511496 0xce06880390482 0x4400f80a30035 0x90409580e502a2) (w 0x4639180d10072 0x34403f82c30489 0x3dc00d401f801a 0x43c08a867b003e)) (q (w 0x344120803902a2 0x403080110e46 0x1ac019401f801a 0x14bc1108a4b04a6) (w 0x13cc00f803f0036 0x39403087230022 0x4120812b0072 0xea000c00d01a2))) (q (q (w 0x14a008c0d101ca 0xa3c17087971286 0x8ec00a85b10ece 0x1a1c08a8011021e) (w 0x24400085b5035a 0x1a1c00a8767021e 0x4600085b5035a 0x39436e82b30131)) (q (w 0x6b4343876701a2 0x3403480d2803f 0x522019c1ad0d0e 0x542da8011003e) (w 0x26434340118002 0x10e068803b835a 0x1a1c07280f90c51 0x340688043035a))))) (q (q (q (q (w 0x27944dd86288087 0x19cc4308a1880a7 0x7f459484a70fea 0x6b434380530a2a) (w 0x14e00d800d01a2 0xb82030c10f0041 0x1a1c3b382b301f2 0xb24021805300c2)) (q (w 0x10e2da800d022a 0x53a00fc5b5003d 0x7c0a44053980a 0x400a80110086) (w 0x53c04582a88023 0x6c13e8b2f0496 0x2ca433d811500d2 0x3440b6851501f2))) (q (q (w 0x400a85b5001a 0x7c01f8010803f 0x26ec07d87ce8087 0x16d400682c90092) (w 0x55c0ae8001002a 0xe4120812b01ca 0x6c068801f0022 0x942e640498086)) (q (w 0x4ac07280530a2a 0x7c00880390482 0x54021801b01a2 0x402021c0490002) (w 0x10c02b85b502ea 0x4ac01c80e50092 0x5400f80110482 0x600680d10002)))) (q (q (q (w 0x46000800d04e5 0x7040d9826d0161 0x5602081a100e6 0x77200fc0010561) (w 0x215c02381f5047a 0x37c071814305d2 0x52c08788228083 0x6c020830c8087)) (q (w 0x2fe402180108083 0x34436580e50d0e 0x10e000800d001e 0x2dc0db82b70211) (w 0x34441186030252 0x1bc4436817b001a 0x206c0f4841f0b06 0x1941b58223044a))) (q (q (w 0x364343865b0086 0x1b9c36580d701ca 0x6c5fc823b0022 0x34375800f0a5e) (w 0x532021c00101a2 0x10c023c149179a 0x4006800f17f2 0x14413c40118022)) (q (w 0x1bac0088b470526 0x4600086e7001a 0x1a440f183171475 0xa0430189050f4a) (w 0xc7c16887f9069a 0x1a1c0d6804384c6 0x1b2c00680d701ca 0x126008800101a2)))))) (q (q (q (q (q (w 0x1a1c02186030149 0x1bc413187f90566 0x25401040438ece 0x12402182b30d0e) (w 0x443b386f10dce 0xa52010c00d0002 0xddc14a404384c6 0x52400a814c8093)) (q (w 0x1bac00d8043002b 0x15e5c686e280a7 0x340108043003d 0x1b2c006802100a6) (w 0x1fc200fc00101a2 0xbb411d82fb15a6 0x1d9c13182d10a2a 0x3406c865b0562))) (q (q (w 0x7c00880d10d96 0x278c00c40218002 0x1dd411d8005068a 0x98c16882ed01b6) (w 0x6637187670bae 0x6401080330dcd 0x340008011003e 0x6433c801a8033)) (q (w 0x1b2c00f86e30042 0x12200cc00101a2 0x6842eb881f09ba 0x15c06886cb0036) (w 0xa4c02880e50c7e 0x904095815d168e 0x1b2c00686eb0032 0x1d9c37886e701a2)))) (q (q (q (w 0x23a00cc0010022 0x9942a080c10706 0x8ec56689590446 0x5400d401f81a2) (w 0x1b9c3758af9003e 0x2ed45ca8133016a 0x6b434380e50ece 0x3400c8011006e)) (q (w 0x15c06880010d96 0x1d9c37886e70dd6 0xdc0d6868701ca 0x1b2c00680190022) (w 0x97a00fc0d10002 0xdc00f8b47004a 0x1b9c0088019172a 0x1de2000c0d10002))) (q (q (w 0x13c1e68687084a 0x1b2c008c00101ca 0x7e023801981a2 0x174c016893f1441) (w 0x1b2c02783cd001a 0x13cc020800101a2 0x1b2c00686eb0d1e 0x5e459e402181a2)) (q (w 0x2c8c17e801b0c7e 0x400f86e30042 0x2bbc3c4805a803f 0x40c0d6828111a2) (w 0x2c00680d10022 0xbf431b40218002 0xa7417a81710cee 0x94c017889b0472))))) (q (q (q (q (w 0x4540af8149022a 0x3440dc81490036 0x19b403a40258002 0x2b14033802d8cee) (w 0x43c00081770f3a 0x2442017c00d0292 0x1a1c0178773005a 0x5240878115035a)) (q (w 0xb60128001001a 0x1b3c0d682cd0d0d 0x9401686d70d16 0x82012c00d01a2) (w 0x86068803b069a 0xcdc043823b082d 0x117c463833b0b76 0x2d5454c88cb0096))) (q (q (w 0x26e2016c3a90016 0x18c1dd8179003a 0x29d448387730c7e 0x6c087806d0476) (w 0x13c2aa8149029a 0x3bc365865b0dc6 0xde40688001005a 0x1b3a00ec00d04c6)) (q (w 0x2bbc02788850542 0x7401280ef01a2 0xb4006826306f2 0x9400f401d8002) (w 0x4016801d0042 0x7e3db801a803b 0x343bc88d10675 0x7412081510002)))) (q (q (q (w 0x9601f801c8043 0x285440481b11495 0x3bc012801b036a 0x4ac07281510002) (w 0x34400e80390482 0x43c09b401d8042 0x234c21d83eb0292 0x58409e80ff0022)) (q (w 0x40c0b8846302de 0x231a010c0d10002 0x2d9c14f845f006a 0x75403281790756) (w 0x840058001029a 0x20f419f88f48043 0x1de412880eb0942 0x961d480ef0432))) (q (q (w 0x105c1b5821d12b1 0x34068823b020a 0xbe00083a9003a 0x4433988e108d1) (w 0xea460880210032 0xbc00d802502f2 0x202400080d1003a 0xea4608802502f2)) (q (w 0x4600080ef003a 0x2eb400080d100b9 0x6006801d0022 0x68c28a89b51195) (w 0xa6400d400d8bba 0x6611c801a8023 0x6a00ec1e70035 0x6bc00d4021810a)))))))) (q (q (q (q (q (q (q (w 0xce0d3801a805f 0x6a01ac21f0035 0x8dc00d403b844a 0x10611d801a807f) (w 0x6a021c20903e1 0x8d400d404783ca 0x12e053801a8093 0x6a027c6270035)) (q (w 0x2b3400d40519456 0x15e18a801a80a7 0x6a02dcb030035 0x17c00d405d8b46) (w 0x18660c801a80bf 0x6a031c9d30035 0xa0c00d40298052 0x1a6526801a80cf))) (q (q (w 0x6a036c7590035 0x29c400d40718ad6 0x1d6201801a80e7 0x6a03fc0c70035) (w 0xdac00d402b8056 0x21e400801a810b 0x6a045c1390035 0x2bc00d407d80fa)) (q (w 0x6e013801a811f 0x77a013c9ab0025 0x1634312834d0676 0x2561ab88e88123) (w 0x25e40d897513f1 0x204cc21b0891 0x6b4083409f857e 0x140a540a18002)))) (q (q (q (w 0x3f4010818a8147 0x1d41a6808f0512 0x98c0ca8001003a 0x1d6000834d01fa) (w 0x6a047c8650001 0xb6c000401b82b6 0x29e12d8000814b 0x2054c19d0001)) (q (w 0x714000401d803a 0x2be0938000815b 0x2058c1250001 0xb5c00040b785a6) (w 0x30616c80008173 0x2061c0c90001 0x9740004047808e 0x32644e8000818f))) (q (q (w 0x2065c9610001 0x20b400040cd952e 0x2fe05f800081a7 0x206ac9dd0001) (w 0x15c000405180a2 0x35e079800080af 0x2030c0610001 0x19c000406380c6)) (q (w 0x2ee05d800080cf 0x206cc8990001 0x13b4000406980d2 0x37e1ad800081b7) (w 0x2070c37d0001 0x41c00040e38bee 0xae015800081cf 0x2043c0870001))))) (q (q (q (q (w 0xf4000408b8116 0x64408000807b 0x16a00ac09f0029 0x89c06f404b8096) (w 0x19ca02dc087015a 0x27e36e86df11ee 0xfda024c04900e5 0x6c18040738816)) (q (w 0x37e05a800e8037 0xf1c1c783350891 0xfc03640e98646 0xc2c0748244807f) (w 0x8442989bf068e 0x104414b873680db 0x3a600983f70f4e 0x1c096804104fd))) (q (q (w 0x22c010803f10a6 0x2c40c380eb817a 0x7405a80470182 0x214c4ba830a81db) (w 0x6a2079c0211036 0x3cc003821b034a 0x212003c1ad007e 0x2ac20483870702)) (q (w 0x3245238071048a 0x26cc06280a701aa 0x3b405b8047010e 0x3b405b806d003a) (w 0x1f94117880680db 0xd22042c0370e4a 0x2140368bad003a 0x2dc126801d03a2)))) (q (q (q (w 0x17cc322406d81da 0x4c07486d30e0a 0xfc52381ad077e 0x1b405680570092) (w 0x7402380ed016e 0x1260208050807f 0x12a02bc03f01ae 0x3ac0c4404b8216)) (q (w 0x29405780b10172 0x15e02b803f006e 0x63c02a822b0195 0x239c01a816b0066) (w 0x2e405480c700e2 0xce045803f00ae 0xcc008c1510021 0x26a41c180688067))) (q (q (w 0xc2429280410a7e 0x22c10b8097060e 0xd601980610b06 0x4c007862b0245) (w 0x78403080370b06 0x6c01a810f0066 0x78200dc0610066 0x6c5d680330692)) (q (w 0x37a00dc0d100c2 0x17400f4033816e 0x2fc20440358082 0x36445188c7062e) (w 0x91400d83cf0002 0x24a000c0a5010e 0x1ee412288a30646 0x844df82bd0042)))))) (q (q (q (q (q (w 0x600d80750002 0x4052801d01b9 0xe8c103830a8003 0x15622e8098807f) (w 0x16c4688021007d 0x1d405284b1035a 0x2e00d80550016 0x12c4052804700b5)) (q (w 0x127201fc00101ae 0x112c1aa835d00e6 0x11e52383bf08c2 0x2f403c88110e41) (w 0x6b4009801b008e 0xfc0018a47077e 0x6000800b01ae 0xe3a001c0230399))) (q (q (w 0x21a005c0210646 0xea4122800b0162 0xdc05e80010036 0xa4424e400b803a) (w 0x110403f8537048a 0x6c285806300a2 0x17ec04a402384c6 0x6c2308473048a)) (q (w 0xfe000800b0046 0xaf402580210321 0x2bc087801b0116 0x400580230162) (w 0x8c01b80bd007e 0x21a005c0010016 0x2dc06180b1000e 0x1d4258800b0002)))) (q (q (q (w 0x38405d804a800f 0x1c0058001021e 0x740248000800f 0x6c5d680328037) (w 0x40288001000e 0x6c00c83028037 0x2c08781ad0026 0x60088001000e)) (q (w 0x344000808b0069 0x286c02980c08003 0x30c000803d16ea 0x13c1c74007803a) (w 0xbc192802109b6 0x6604f86d28017 0x81200dc4cf071d 0x1c052402189ce))) (q (q (w 0xac1d28192800f 0xec14e8aef09ba 0x10400f805f00ce 0xa450d812d00fa) (w 0x84061800b0b1a 0x1c0588087005e 0x44000801d0392 0x1a005c001038e)) (q (w 0x42c7800b0092 0x10a000c0010b02 0x227c0e6827d0012 0x1e05280c105ba) (w 0x4007882312fd 0x260008333048a 0x1ac438882490c9d 0x4607880008017))))) (q (q (q (q (w 0x191a00ec08d05bd 0x1dc03587090492 0x4008860b003a 0xccc131800901b6) (w 0x2600080170002 0x44305848f0489 0x9040a8826301b6 0x2600083330012)) (q (w 0x23403b806b0015 0x1c13087f7048a 0xdc13180db0b5a 0x1c36f400b8002) (w 0x2c00485ad0002 0xb9c19e400b8012 0x16b400380310d62 0xdc06d800b02a2))) (q (q (w 0x1e13180010012 0x952004c8230489 0x1ac0048595011a 0x92c037837b0c8e) (w 0x74405380030452 0x1c00080a50182 0x260e883b48007 0xccc0008003002d)) (q (w 0x9dc06040038002 0x34c179400b951a 0x2e00587388023 0x2cc43f78bc50e21) (w 0x16b401b85d70002 0x6842eb87ee802f 0x14073401d8002 0x40d08017003a)))) (q (q (q (w 0xc01b85ad0016 0x44003400b800e 0x13ba005c00b0452 0x340e88229159e) (w 0x175c000885b04fa 0xdc2d6800b0dbe 0xbd2001c2630006 0xc0a8800701a6)) (q (w 0x1ac60486468007 0xc34384808300ca 0x3c4001810f0002 0x22443fb40078002) (w 0x43c00385ad04c2 0x9c001400b8006 0xc003810f0146 0x4615986dc801b))) (q (q (w 0xe841d584010da6 0x2b3c46f8a990026 0x1c0a58065000a 0x43c000800b001a) (w 0x253413f40038006 0x5cc12582e70f86 0x4001807a800b 0x1e31580448007)) (q (w 0x532005c03d0005 0x5e001800d8136 0x1c4200ec5810005 0x403b800b0396) (w 0x2e4c32e401f802e 0x1634009824b054e 0x74387801f041a 0x5c50a800300ee))))))) (q (q (q (q (q (w 0x43c56f40178002 0x5c0068065000e 0x6c40f40078006 0x134322400d875a) (w 0x194035800d0c9a 0x133c0f6400d829a 0xb04012890f02f2 0x2c2c0800d0752)) (q (w 0x1c2c6801301ca 0x1e0008003002e 0x1b3c29881cb0dbd 0x2e00580070002) (w 0x163400985810021 0x1b62006c0910da6 0x1c005800d058e 0xe06880010006))) (q (q (w 0x1e0a8860f0e29 0x2e0718939011d 0x1c13581b51011 0xe00181510016) (w 0xc0d6400783c2 0x4600181c6801b 0x28200bc0150e11 0x2c8c00b401b8006)) (q (w 0x196200bc0010006 0x5a00ecacf055a 0x44068800d15de 0x40068013003a) (w 0x22439c401781a2 0xc3c1a681c2803b 0x4c00880170002 0x1c55480d115de)))) (q (q (q (w 0x934067401f801a 0x7c3b680b500b2 0x6c068800d0026 0x8600b802d000e) (w 0x1db402c81650039 0x400680130042 0x1c00d801101a2 0x400f8332803b)) (q (w 0xa9a00fc01d0022 0x1cdc007814d041a 0x4400380010cc6 0x6b40098267003a) (w 0x3e0688003003e 0x4600180150001 0x34400f8267001e 0x3340d6809c801f))) (q (q (w 0x7bc26584510ce6 0x2b640d540158836 0x43c03288df0892 0xfe40f5814d077e) (w 0x6b40098aef0f9a 0x1b7436f80150da6 0x6c003800f0cb2 0x3440018001002e)) (q (w 0x5647e8662801f 0x3c0a880070f3d 0xbdc00480e0802f 0x3c01c81510006) (w 0x5400b800101a2 0x71c00781510016 0x39400840098006 0x1cda007c6d30e46))))) (q (q (q (w 0x46072804d0022 0x5600481730c1d 0x2e00481690015 0x400a8a150119) (w 0x64068800d0026 0x1c00680130036 0x2c38a800b01a2 0x2040024001802a)) (q (w 0x6b40e3801b0012 0x2ca000c0030002 0x78400d86df0f4e 0x1600181ad01a2) (w 0x4c0f081c70021 0x140688003035a 0x2c00087150016 0x2c0008715001e))) (w 0xc0d68013038e 0x480ef01a2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h79 h94 h95 h96 h97 h109 h111 h114 h120 h123 h125 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u56 := (R u120 Z2859 120)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573428 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1109 82),(R u123 Z2199 123),Z3524⟩,⟨Z336,Z1341,(R u63 (R u15 Z2392 15) 63),Z3958⟩,⟨Z607,(R u34 (R u1 Z1669 1) 34),Z2733,Z4101⟩,⟨(R u18 (R u1 Z838 1) 18),Z1985,(R u127 (R u123 Z3049 123) 127),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1178 u119 119),Z2254,Z3771⟩,⟨Z400,Z1403,(R (R Z2485 u111 111) u128 128),Z4006⟩,⟨(R u109 Z653 109),Z1789,(R u120 Z2794 120),Z4133⟩,⟨Z935,Z2041,(R u123 Z3101 123),Z935⟩⟩,⟨⟨(R u1 Z205 1),(R u120 (R u96 Z1223 96) 120),(R u109 Z2311 109),Z3906⟩,⟨(R u65 Z449 65),Z1454,Z2613,Z4028⟩,⟨(R u15 Z729 15),(R u98 Z1840 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4165⟩,⟨(R u82 Z997 82),Z2067,(R Z3201 u190 190),(R u82 Z997 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1274,(R u109 Z2358 109),Z3931⟩,⟨Z528,Z1509,(R Z2670 u56 56),Z4051⟩,⟨Z790,(R u98 Z1937 98),Z2966,Z790⟩,⟨Z1053,(R u98 Z2148 98),(R u63 Z3246 63),Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1129,(R Z2218 u111 111),Z3586⟩,⟨(R Z348 u79 79),(R (R Z1364 u59 59) u155 155),Z2435,Z3982⟩,⟨Z615,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z4108⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,Z2259,Z3813⟩,⟨Z404,Z1423,Z2499,Z4012⟩,⟨(R Z665 u79 79),(R Z1795 u97 97),(R u63 Z2820 63),Z4139⟩,⟨Z950,(R u120 Z2045 120),Z3111,Z950⟩⟩,⟨⟨(R u65 Z221 65),(R u120 Z1227 120),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3913⟩,⟨(R Z484 u2 2),Z1466,(R (R Z2620 u59 59) u179 179),Z4033⟩,⟨(R (R u15 Z747 15) u143 143),Z1881,(R (R Z2934 u59 59) u185 185),(R (R u15 Z747 15) u143 143)⟩,⟨(R u82 Z1007 82),(R u109 Z2096 109),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨(R u15 Z305 15),Z1285,(R u109 Z2363 109),Z3938⟩,⟨Z542,(R u63 Z1571 63),(R u120 Z2680 120),Z4057⟩,⟨(R u96 Z815 96),(R u98 Z1948 98),Z2992,(R u96 Z815 96)⟩,⟨Z1065,(R u98 Z2157 98),(R u63 Z3270 63),Z1065⟩⟩⟩,⟨⟨⟨Z88,(R Z1153 u151 151),Z2229,Z3635⟩,⟨Z382,(R u123 Z1371 123),(R Z2459 u176 176),Z3986⟩,⟨(R u15 Z619 15),Z1763,Z2773,Z4113⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),(R u82 Z903 82)⟩⟩,⟨⟨Z139,(R u120 Z1212 120),Z2266,Z3866⟩,⟨(R u1 Z423 1),Z1428,(R (R Z2537 u97 97) u114 114),Z4016⟩,⟨Z701,(R u34 Z1802 34),(R u63 Z2826 63),Z4147⟩,⟨Z964,Z2052,(R u63 Z3128 63),Z964⟩⟩,⟨⟨(R u65 Z231 65),Z1247,Z2329,Z3918⟩,⟨(R Z507 u66 66),(R Z1473 u157 157),(R u123 Z2629 123),Z4039⟩,⟨Z777,Z1894,(R u123 Z2941 123),Z777⟩,⟨Z1023,(R u109 Z2109 109),(R u63 Z3234 63),Z1023⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1303 18),Z2368,Z3943⟩,⟨Z558,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z2697 u114 114),Z4063⟩,⟨(R u96 Z819 96),Z1964,Z3003,(R u96 Z819 96)⟩,⟨Z1072,Z2170,Z3327,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1158,Z2240,Z3642⟩,⟨Z391,(R u123 Z1387 123),Z2476,Z3996⟩,⟨(R u15 Z632 15),Z1778,(R u120 Z2783 120),Z4119⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2020,(R (R Z3092 u59 59) u188 188),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z184,(R u96 Z1216 96),Z2270,Z3899⟩,⟨(R u65 Z440 65),(R u96 Z1438 96),(R u34 (R u18 Z2557 18) 34),Z4022⟩,⟨(R Z721 u94 94),(R u98 Z1829 98),(R u120 Z2904 120),Z4157⟩,⟨(R u18 Z972 18),(R u120 Z2056 120),Z3177,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1262,Z2344,Z3923⟩,⟨(R u15 Z518 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u123 Z2640 123),Z4045⟩,⟨(R u15 Z782 15),(R u34 Z1916 34),(R u123 Z2953 123),(R u15 Z782 15)⟩,⟨Z1038,(R u34 Z2122 34),(R u63 Z3239 63),Z1038⟩⟩,⟨⟨Z329,(R u82 Z1328 82),Z2374,Z3950⟩,⟨(R Z588 u140 140),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z2722 u181 181),Z4085⟩,⟨(R u96 Z823 96),(R Z1980 u167 167),(R Z3012 u114 114),(R u96 Z823 96)⟩,⟨(R u18 Z1087 18),(R (R Z2193 u59 59) u171 171),Z3489,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1114 82),(R u123 Z2204 123),Z3560⟩,⟨Z342,Z1344,(R u63 Z2399 63),Z3959⟩,⟨Z612,(R u34 (R Z1729 u2 2) 34),Z2736,Z4103⟩,⟨(R u18 (R u1 Z840 1) 18),Z1988,(R u127 (R u123 Z3050 123) 127),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1179 u95 95) u119 119),Z2255,Z3774⟩,⟨Z401,Z1404,(R (R Z2486 u111 111) u128 128),Z4007⟩,⟨(R u109 Z654 109),Z1790,Z2799,Z4135⟩,⟨Z940,Z2042,(R u123 Z3105 123),Z940⟩⟩,⟨⟨(R u1 Z206 1),(R u120 Z1224 120),(R u109 Z2320 109),Z3907⟩,⟨(R u65 Z450 65),Z1455,(R (R Z2615 u59 59) u179 179),Z4029⟩,⟨(R u15 Z735 15),(R u98 Z1841 98),(R (R u120 Z2911 120) u128 128),Z4166⟩,⟨(R u82 Z998 82),(R Z2086 u45 45),(R Z3202 u190 190),(R u82 Z998 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1280,(R u109 Z2359 109),Z3934⟩,⟨(R u15 Z529 15),Z1510,(R Z2673 u56 56),Z4053⟩,⟨Z792,(R u98 Z1942 98),Z2977,Z792⟩,⟨Z1058,(R u98 Z2151 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1142,Z2223,Z3613⟩,⟨(R Z350 u79 79),(R (R Z1366 u59 59) u155 155),(R Z2456 u176 176),Z3983⟩,⟨Z616,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2752 u119 119) u125 125),Z4109⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2006 u111 111),(R u127 (R u123 Z3057 123) 127),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1185,Z2261,Z3823⟩,⟨Z405,(R u96 Z1425 96),Z2511,Z4013⟩,⟨Z671,(R Z1796 u97 97),(R u63 Z2821 63),Z4140⟩,⟨Z960,Z2046,(R Z3123 u128 128),Z960⟩⟩,⟨⟨(R u65 Z225 65),(R u120 (R u96 Z1228 96) 120),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3915⟩,⟨Z486,(R Z1469 u157 157),(R u123 Z2622 123),Z4034⟩,⟨(R (R u15 Z748 15) u143 143),(R u109 Z1886 109),(R (R Z2935 u59 59) u185 185),(R (R u15 Z748 15) u143 143)⟩,⟨(R u82 Z1009 82),(R u109 Z2097 109),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1288,(R u109 Z2364 109),Z3939⟩,⟨Z546,(R u63 (R u15 Z1572 15) 63),(R u120 Z2690 120),Z4059⟩,⟨Z816,(R u98 Z1950 98),Z2997,Z816⟩,⟨Z1069,(R u98 Z2158 98),Z3317,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1154 u151 151),Z2230,Z3637⟩,⟨Z387,Z1375,(R Z2460 u176 176),Z3993⟩,⟨(R u15 Z620 15),Z1766,(R Z2776 u56 56),Z4115⟩,⟨(R u82 Z906 82),Z2011,(R u123 Z3068 123),(R u82 Z906 82)⟩⟩,⟨⟨Z172,(R u96 Z1213 96),Z2267,Z3868⟩,⟨(R u1 Z424 1),(R u96 Z1432 96),(R (R Z2538 u97 97) u114 114),Z4017⟩,⟨(R Z718 u94 94),(R u98 Z1826 98),(R u120 Z2897 120),Z4153⟩,⟨Z965,(R u120 Z2053 120),(R u63 Z3135 63),Z965⟩⟩,⟨⟨(R u65 Z232 65),Z1248,Z2341,Z3920⟩,⟨(R Z509 u66 66),Z1490,Z2630,Z4041⟩,⟨(R u15 Z778 15),(R u109 Z1898 109),(R u123 Z2942 123),(R u15 Z778 15)⟩,⟨Z1025,(R Z2114 u97 97),(R u63 Z3235 63),Z1025⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1316 82),Z2369,Z3944⟩,⟨(R Z559 u79 79),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2700,Z4064⟩,⟨(R u96 Z820 96),Z1965,Z3004,(R u96 Z820 96)⟩,⟨Z1074,Z2172,Z3328,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1161,Z2242,Z3697⟩,⟨Z393,(R Z1388 u95 95),Z2479,Z3999⟩,⟨Z650,Z1779,Z2787,Z4121⟩,⟨Z917,Z2026,(R (R Z3093 u59 59) u188 188),Z917⟩⟩,⟨⟨Z185,(R u120 (R u96 Z1217 96) 120),Z2273,Z3900⟩,⟨(R u65 Z441 65),(R u96 Z1439 96),(R u34 (R u18 Z2560 18) 34),Z4023⟩,⟨(R Z722 u94 94),(R u98 Z1836 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4159⟩,⟨(R u18 Z974 18),(R u120 Z2057 120),(R Z3198 u190 190),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1267,Z2345,Z3924⟩,⟨(R u15 Z519 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2643 u119 119),Z4047⟩,⟨(R u15 Z784 15),(R u34 Z1922 34),(R u123 Z2954 123),(R u15 Z784 15)⟩,⟨Z1039,(R u34 Z2125 34),(R u63 Z3240 63),Z1039⟩⟩,⟨⟨Z330,(R u82 Z1329 82),Z2375,Z3952⟩,⟨Z593,(R u34 (R u1 Z1663 1) 34),(R Z2724 u181 181),Z4091⟩,⟨(R Z825 u79 79),(R Z1982 u167 167),(R Z3013 u114 114),(R Z825 u79 79)⟩,⟨(R u18 Z1094 18),(R (R Z2195 u59 59) u171 171),Z3495,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1115 82),(R u123 Z2210 123),Z3582⟩,⟨Z345,Z1355,(R u63 (R u15 Z2401 15) 63),Z3960⟩,⟨Z613,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z4105⟩,⟨(R u82 (R u65 Z859 65) 82),Z1991,(R u127 (R u123 Z3051 123) 127),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1180 u95 95) u119 119),Z2256,Z3794⟩,⟨Z402,(R Z1420 u32 32),(R Z2487 u128 128),Z4008⟩,⟨(R u109 Z663 109),Z1791,(R Z2804 u114 114),Z4136⟩,⟨Z948,(R u120 Z2043 120),(R u123 Z3106 123),Z948⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1225 96),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3909⟩,⟨(R u65 Z452 65),Z1464,(R (R Z2616 u59 59) u179 179),Z4031⟩,⟨(R (R u15 Z745 15) u143 143),Z1852,Z2912,Z4167⟩,⟨(R u82 Z999 82),(R Z2089 u45 45),Z3220,(R u82 Z999 82)⟩⟩,⟨⟨Z300,Z1282,(R u109 Z2361 109),Z3935⟩,⟨(R u15 Z531 15),(R u63 Z1566 63),(R u120 Z2678 120),Z4054⟩,⟨Z795,(R u98 Z1943 98),Z2978,Z795⟩,⟨Z1063,(R u98 Z2152 98),(R u63 Z3265 63),Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1148,Z2224,Z3632⟩,⟨(R Z351 u79 79),(R (R Z1367 u59 59) u155 155),(R Z2457 u176 176),Z3984⟩,⟨Z617,Z1746,Z2753,Z4111⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1210 96),Z2262,Z3847⟩,⟨(R u1 Z417 1),(R u96 Z1426 96),Z2513,Z4014⟩,⟨(R Z694 u142 142),Z1799,(R u63 Z2823 63),Z4141⟩,⟨Z961,(R u120 Z2047 120),(R u63 Z3125 63),Z961⟩⟩,⟨⟨(R u65 Z226 65),Z1235,(R (R u109 Z2327 109) u125 125),Z3916⟩,⟨Z497,(R Z1470 u157 157),Z2623,Z4036⟩,⟨(R (R u15 Z749 15) u143 143),(R u109 Z1892 109),(R (R Z2938 u59 59) u185 185),(R (R u15 Z749 15) u143 143)⟩,⟨(R u82 Z1011 82),(R u109 Z2102 109),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R u15 Z309 15),(R u18 Z1290 18),(R u109 Z2365 109),Z3941⟩,⟨Z547,(R u63 (R u15 Z1573 15) 63),(R u120 Z2691 120),Z4060⟩,⟨(R u96 Z817 96),Z1955,Z2998,(R u96 Z817 96)⟩,⟨Z1070,(R u98 Z2160 98),Z3318,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1155 u151 151),Z2233,Z3639⟩,⟨Z388,(R u123 Z1376 123),Z2472,Z3994⟩,⟨(R u15 Z621 15),Z1768,(R u120 Z2781 120),Z4116⟩,⟨(R u82 Z907 82),Z2013,Z3071,(R u82 Z907 82)⟩⟩,⟨⟨Z174,Z1214,Z2268,Z3895⟩,⟨(R u1 Z426 1),(R u96 Z1433 96),(R (R Z2539 u97 97) u114 114),Z4018⟩,⟨Z719,(R u98 Z1827 98),(R u120 Z2898 120),Z4155⟩,⟨Z966,(R u120 Z2054 120),(R u63 Z3137 63),Z966⟩⟩,⟨⟨(R u65 Z233 65),Z1251,Z2342,Z3921⟩,⟨(R Z510 u66 66),(R (R Z1494 u94 94) u95 95),(R u123 Z2634 123),Z4042⟩,⟨(R u15 Z779 15),(R Z1901 u97 97),Z2948,(R u15 Z779 15)⟩,⟨Z1027,Z2117,(R u63 Z3236 63),Z1027⟩⟩,⟨⟨(R u15 Z318 15),(R u82 Z1322 82),Z2370,Z3945⟩,⟨(R Z564 u79 79),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2704,Z4079⟩,⟨Z821,Z1977,Z3007,Z821⟩,⟨(R u18 Z1077 18),Z2179,Z3412,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1167,Z2250,Z3706⟩,⟨Z395,Z1394,(R (R Z2482 u111 111) u128 128),Z4000⟩,⟨(R u109 Z651 109),Z1781,Z2788,Z4122⟩,⟨Z922,Z2039,(R (R Z3094 u59 59) u188 188),Z922⟩⟩,⟨⟨(R Z190 u66 66),(R u120 Z1218 120),(R u109 Z2307 109),Z3901⟩,⟨(R u65 Z443 65),Z1444,(R u34 (R u18 Z2561 18) 34),Z4025⟩,⟨(R Z723 u94 94),(R u98 Z1837 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4160⟩,⟨(R u18 Z981 18),Z2059,(R Z3199 u190 190),(R u18 Z981 18)⟩⟩,⟨⟨Z287,Z1268,(R u109 Z2356 109),Z3928⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),Z2647,Z4048⟩,⟨(R u15 Z786 15),(R u98 Z1932 98),(R Z2963 u125 125),(R u15 Z786 15)⟩,⟨Z1048,(R u34 Z2128 34),(R u63 Z3244 63),Z1048⟩⟩,⟨⟨Z332,(R u82 Z1334 82),(R u63 Z2388 63),Z3955⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R Z2726 u181 181),Z4093⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1983 u167 167),(R Z3015 u114 114),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R (R Z2196 u59 59) u171 171),Z3496,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1121 82),(R u123 Z2212 123),Z3585⟩,⟨(R Z347 u79 79),(R (R Z1363 u59 59) u155 155),(R u63 (R u15 Z2402 15) 63),Z3981⟩,⟨Z614,(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),Z4106⟩,⟨(R u82 (R u65 Z862 65) 82),Z1997,(R u127 (R u123 Z3055 123) 127),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1181 u95 95) u119 119),Z2258,Z3799⟩,⟨Z403,(R u96 Z1421 96),Z2488,Z4011⟩,⟨(R u109 Z664 109),(R Z1794 u97 97),(R u63 Z2817 63),Z4138⟩,⟨Z949,Z2044,(R u123 Z3107 123),Z949⟩⟩,⟨⟨(R u1 Z211 1),(R u120 (R u96 Z1226 96) 120),(R (R u109 Z2324 109) u111 111),Z3912⟩,⟨Z459,Z1465,(R (R Z2619 u59 59) u179 179),Z4032⟩,⟨(R (R u15 Z746 15) u143 143),(R u109 Z1880 109),(R (R Z2933 u59 59) u185 185),(R (R u15 Z746 15) u143 143)⟩,⟨(R u82 Z1000 82),(R u109 Z2091 109),(R (R Z3224 u125 125) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨(R u15 Z302 15),Z1283,(R u109 Z2362 109),Z3937⟩,⟨Z541,(R u63 (R u15 Z1569 15) 63),(R u120 Z2679 120),Z4056⟩,⟨Z814,(R u98 Z1944 98),Z2990,Z814⟩,⟨Z1064,(R u98 Z2154 98),(R u63 Z3267 63),Z1064⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1151 u151 151),Z2228,Z3633⟩,⟨Z353,Z1369,(R Z2458 u176 176),Z3985⟩,⟨Z618,Z1751,Z2761,Z4112⟩,⟨(R u82 Z901 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1211,Z2265,Z3854⟩,⟨(R u1 Z421 1),(R u96 Z1427 96),Z2525,Z4015⟩,⟨Z699,(R u34 Z1800 34),(R u63 Z2824 63),Z4143⟩,⟨Z962,(R u120 Z2051 120),(R u63 Z3126 63),Z962⟩⟩,⟨⟨(R u65 Z227 65),Z1236,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3917⟩,⟨Z498,(R Z1471 u157 157),(R u123 Z2628 123),Z4038⟩,⟨(R (R u15 Z750 15) u143 143),(R u109 Z1893 109),(R u123 Z2940 123),(R (R u15 Z750 15) u143 143)⟩,⟨(R u82 Z1012 82),(R u109 Z2103 109),(R u63 Z3232 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z310,(R u18 Z1299 18),Z2367,Z3942⟩,⟨Z554,(R u96 Z1649 96),(R u120 Z2692 120),Z4062⟩,⟨Z818,Z1958,Z3001,Z818⟩,⟨Z1071,(R u98 Z2161 98),Z3325,Z1071⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1156,Z2235,Z3641⟩,⟨Z389,(R u123 Z1382 123),Z2474,Z3995⟩,⟨(R u15 Z630 15),Z1777,(R u120 Z2782 120),Z4118⟩,⟨(R u82 Z910 82),Z2016,Z3085,(R u82 Z910 82)⟩⟩,⟨⟨Z176,(R u120 Z1215 120),Z2269,Z3896⟩,⟨(R u65 Z437 65),(R u96 Z1437 96),(R u34 (R u18 Z2551 18) 34),Z4020⟩,⟨(R Z720 u94 94),(R u98 Z1828 98),(R u120 Z2901 120),Z4156⟩,⟨Z967,Z2055,(R u63 Z3139 63),Z967⟩⟩,⟨⟨(R u65 Z237 65),Z1260,Z2343,Z3922⟩,⟨Z512,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u123 Z2635 123),Z4044⟩,⟨(R u15 Z781 15),(R u34 Z1910 34),(R u123 Z2952 123),(R u15 Z781 15)⟩,⟨Z1037,(R u34 Z2119 34),(R u63 Z3238 63),Z1037⟩⟩,⟨⟨(R u15 Z320 15),(R u82 Z1323 82),Z2371,Z3949⟩,⟨Z565,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R Z2721 u181 181),Z4081⟩,⟨(R u96 Z822 96),(R Z1979 u167 167),Z3010,(R u96 Z822 96)⟩,⟨(R u18 Z1081 18),(R (R Z2191 u59 59) u171 171),Z3488,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1177 u95 95) u119 119),Z2253,Z3756⟩,⟨Z399,Z1398,(R (R Z2484 u111 111) u128 128),Z4005⟩,⟨Z652,Z1782,(R u120 Z2793 120),Z4123⟩,⟨Z926,(R u120 Z2040 120),(R (R Z3096 u59 59) u188 188),Z926⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1222 96),(R u109 Z2309 109),Z3902⟩,⟨(R u65 Z446 65),Z1447,Z2594,Z4026⟩,⟨(R u15 Z726 15),(R u98 Z1839 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4161⟩,⟨(R u18 Z985 18),Z2064,(R Z3200 u190 190),(R u18 Z985 18)⟩⟩,⟨⟨(R Z294 u66 66),Z1273,(R u109 Z2357 109),Z3929⟩,⟨(R u15 Z524 15),Z1507,Z2656,Z4049⟩,⟨Z788,(R u98 Z1936 98),Z2965,Z788⟩,⟨Z1051,(R u98 Z2145 98),(R u63 Z3245 63),Z1051⟩⟩,⟨⟨Z333,(R Z1337 u94 94),(R u63 Z2390 63),Z3956⟩,⟨Z605,(R u34 (R u1 Z1668 1) 34),Z2732,Z4097⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1984 u167 167),(R u127 (R u123 Z3045 123) 127),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1108 82),Z2198,Z3505,(R u82 Z1108 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
