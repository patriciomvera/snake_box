import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s1779120 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68725718605901) (lf 136353804124246) (lf 141838208024582)) (node (lf 1812127759) (lf 64329148424243) (lf 1812127759) (lf 1812127759)) (node (lf 3691405331) (lf 3309861) (lf 3691405331) (lf 3691405331)) (node (lf 126457663250566) (lf 3187075) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 1122438) (lf 14497218720) (lf 133056342933606) (lf 1122438)) (node (lf 30239724199943) (lf 13872528070710125199448) (lf 30239724199943) (lf 30239724199943)) (node (lf 101167352037526) (lf 3440955) (lf 101167352037526) (lf 101167352037526)) (node (lf 12322848423588720623686) (lf 119856431841296) (lf 12322848423588720623686) (lf 12322848423588720623686))) (node (node (lf 7674638247921714299016) (lf 66527500755017) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4094009387) (lf 14020102025498824900700) (lf 4094009387) (lf 4094009387)) (node (lf 172627352502298) (lf 3473751) (lf 172627352502298) (lf 172627352502298)) (node (lf 63228026200147) (lf 136349911810076) (lf 63228026200147) (lf 63228026200147))) (node (node (lf 5838921751) (lf 68726792478765) (lf 5838921751) (lf 5838921751)) (node (lf 62125695688745) (lf 3350935) (lf 62125695688745) (lf 62125695688745)) (node (lf 11806492703664302850080) (lf 3359083) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 118211594469526) (lf 133053792796736) (lf 118211594469526) (lf 118211594469526)))) (node (node (node (lf 2617319431) (lf 16980353181) (lf 128657491050586) (lf 2617319431)) (node (lf 1288081172219478030) (lf 1666395641519685682) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 16241811602) (lf 3440943) (lf 16241811602) (lf 16241811602)) (node (lf 1663051) (lf 3416479) (lf 1663051) (lf 1663051))) (node (node (lf 3154255887) (lf 194621209395299) (lf 133056611369066) (lf 3154255887)) (node (lf 127005875364007) (lf 2040024) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543159) (lf 3375425) (lf 4362543159) (lf 4362543159)) (node (lf 114363102478478) (lf 131951059927056) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 12013723795) (lf 13282196226605859799080) (lf 12013723795) (lf 12013723795)) (node (lf 1360113478899417126) (lf 16980345020) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 4362575901) (lf 3490139) (lf 4362575901) (lf 4362575901)) (node (lf 133055538421906) (lf 117659958689846) (lf 133055538421906) (lf 133055538421906))) (node (node (lf 5972877321) (lf 70926084186217) (lf 5972877321) (lf 5972877321)) (node (lf 62126769446957) (lf 3547567) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115490054320) (lf 3408241) (lf 106115490054320) (lf 106115490054320)) (node (lf 8120901705) (lf 126457662455886) (lf 8120901705) (lf 8120901705)))) (node (node (node (lf 4765048839) (lf 6376054863) (lf 1884262) (lf 4765048839)) (node (lf 532513) (lf 68727329415253) (lf 532513) (lf 532513)) (node (lf 1499191) (lf 3162419) (lf 1499191) (lf 1499191)) (node (lf 5436448843) (lf 3408255) (lf 5436448843) (lf 5436448843))) (node (node (lf 3154239495) (lf 1612345848116068390) (lf 136355548954736) (lf 3154239495)) (node (lf 126456052375686) (lf 2072795) (lf 126456052375686) (lf 126456052375686)) (node (lf 66524816023593) (lf 3195205) (lf 66524816023593) (lf 66524816023593)) (node (lf 62127843434513) (lf 113260167282716) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 1237015) (lf 1630362445917470794) (lf 1237015) (lf 1237015)) (node (lf 96768768688294) (lf 8658067569) (lf 96768768688294) (lf 96768768688294)) (node (lf 4094009373) (lf 3309923) (lf 4094009373) (lf 4094009373)) (node (lf 12617996333166656897094) (lf 136351656640566) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 221203) (lf 13577380161132188794928) (lf 221203) (lf 221203)) (node (lf 106114751783057) (lf 3424531) (lf 106114751783057) (lf 106114751783057)) (node (lf 178126521466952) (lf 3359091) (lf 178126521466952) (lf 178126521466952)) (node (lf 12765570287955625000986) (lf 136353267253326) (lf 12765570287955625000986) (lf 12765570287955625000986)))) (node (node (node (lf 13355835527) (lf 14564335777) (lf 2031736) (lf 13355835527)) (node (lf 160532187676712) (lf 13724936103172250435636) (lf 160532187676712) (lf 160532187676712)) (node (lf 1396146124410372118) (lf 3473719) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7315628109) (lf 3539327) (lf 7315628109) (lf 7315628109))) (node (node (lf 113811198697607) (lf 15503769766) (lf 138555109113976) (lf 113811198697607)) (node (lf 7181017131) (lf 138554707362010) (lf 7181017131) (lf 7181017131)) (node (lf 16644513974) (lf 3440975) (lf 16644513974) (lf 16644513974)) (node (lf 132505178595473) (lf 126454307012636) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 712727) (lf 15772237994) (lf 712727) (lf 712727)) (node (lf 1450033) (lf 8657969217) (lf 1450033) (lf 1450033)) (node (lf 16912982172) (lf 3424615) (lf 16912982172) (lf 16912982172)) (node (lf 119311441649815) (lf 119859653066816) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 120407060603019) (lf 16174940336) (lf 120407060603019) (lf 120407060603019)) (node (lf 131954281685166) (lf 3473695) (lf 131954281685166) (lf 131954281685166)) (node (lf 127008023109831) (lf 3375481) (lf 127008023109831) (lf 127008023109831)) (node (lf 14698569931) (lf 126458199326806) (lf 14698569931) (lf 14698569931))))) (node (node (node (node (lf 1138823) (lf 68725718605853) (lf 138552827412566) (lf 1138823)) (node (lf 1288081172622163990) (lf 63228563054643) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 7717969971) (lf 3326245) (lf 7717969971) (lf 7717969971)) (node (lf 5436416071) (lf 3219847) (lf 5436416071) (lf 5436416071))) (node (node (lf 2885902347) (lf 63229100089443) (lf 136354877866086) (lf 2885902347)) (node (lf 56628540203047) (lf 13872528070710125199416) (lf 56628540203047) (lf 56628540203047)) (node (lf 100617260679318) (lf 3473723) (lf 100617260679318) (lf 100617260679318)) (node (lf 12322848423588720590862) (lf 1179664) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 1812127763) (lf 66527500754985) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 14020102025498824900668) (lf 1433647) (lf 1433647)) (node (lf 172627352436762) (lf 3490135) (lf 172627352436762) (lf 172627352436762)) (node (lf 63228026216531) (lf 138548935098396) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 118209782145171) (lf 68727060930637) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622097) (lf 3449251) (lf 35737416622097) (lf 35737416622097)) (node (lf 106115557171377) (lf 3391851) (lf 106115557171377) (lf 106115557171377)) (node (lf 1777753) (lf 136352327729216) (lf 1777753) (lf 1777753)))) (node (node (node (lf 2617368583) (lf 6376087639) (lf 131956025983066) (lf 2617368583)) (node (lf 1318945) (lf 1666395090623021106) (lf 1318945) (lf 1318945)) (node (lf 3825639475) (lf 3457327) (lf 3825639475) (lf 3825639475)) (node (lf 58829979639883) (lf 3441021) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 5301739535) (lf 1892455) (lf 136355146301546) (lf 5301739535)) (node (lf 127005875298439) (lf 2039992) (lf 127005875298439) (lf 127005875298439)) (node (lf 3825655849) (lf 3473729) (lf 3825655849) (lf 3825655849)) (node (lf 114363102445710) (lf 133050571571216) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 14161207443) (lf 1925227) (lf 14161207443) (lf 14161207443)) (node (lf 1360113478899417102) (lf 1056863) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 8389140541) (lf 3318163) (lf 8389140541) (lf 8389140541)) (node (lf 6241820755) (lf 119858981978166) (lf 6241820755) (lf 6241820755))) (node (node (lf 237595) (lf 70926084153393) (lf 237595) (lf 237595)) (node (lf 62125695672337) (lf 3383707) (lf 62125695672337) (lf 62125695672337)) (node (lf 106115490054304) (lf 3441009) (lf 106115490054304) (lf 106115490054304)) (node (lf 16711885015) (lf 128656685744206) (lf 16711885015) (lf 16711885015)))) (node (node (node (lf 13355786375) (lf 778327) (lf 1917034) (lf 13355786375)) (node (lf 4362346513) (lf 68727329415221) (lf 4362346513) (lf 4362346513)) (node (lf 1396146674501828646) (lf 3359031) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 6241755211) (lf 3441023) (lf 6241755211) (lf 6241755211))) (node (node (lf 5301985295) (lf 1612345298024710182) (lf 138554572243056) (lf 5301985295)) (node (lf 3825541159) (lf 1990891) (lf 3825541159) (lf 3825541159)) (node (lf 8120705081) (lf 3293509) (lf 8120705081) (lf 8120705081)) (node (lf 62127843385361) (lf 117658213859356) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 188435) (lf 1630362445917470762) (lf 188435) (lf 188435)) (node (lf 96768768688270) (lf 8658067521) (lf 96768768688270) (lf 96768768688270)) (node (lf 8389107757) (lf 3342691) (lf 8389107757) (lf 8389107757)) (node (lf 12617996333166656897046) (lf 138550679928886) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 221195) (lf 13577380161131920359472) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 3359007) (lf 132504104607919) (lf 132504104607919)) (node (lf 1630279) (lf 3391859) (lf 1630279) (lf 1630279)) (node (lf 12765570287955624935450) (lf 138552290541646) (lf 12765570287955624935450) (lf 12765570287955624935450)))) (node (node (node (lf 11208417415) (lf 14765719760) (lf 2064508) (lf 11208417415)) (node (lf 1368103) (lf 2039929) (lf 1368103) (lf 1368103)) (node (lf 100617327796375) (lf 3506487) (lf 100617327796375) (lf 100617327796375)) (node (lf 44535523106831) (lf 85771570872336) (lf 44535523106831) (lf 44535523106831))) (node (node (lf 44533509398543) (lf 66528037642343) (lf 44533509398543) (lf 44533509398543)) (node (lf 7181033515) (lf 2072701) (lf 7181033515) (lf 7181033515)) (node (lf 16644571321) (lf 3457359) (lf 16644571321) (lf 16644571321)) (node (lf 16174948497) (lf 128653330300956) (lf 16174948497) (lf 16174948497))) (node (node (lf 5838921751) (lf 68727060930667) (lf 5838921751) (lf 5838921751)) (node (lf 26941189365777) (lf 3162371) (lf 26941189365777) (lf 26941189365777)) (node (lf 11806492703664571351088) (lf 3457383) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 118761685926086) (lf 1572928) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 1286173) (lf 16174940336) (lf 1286173) (lf 1286173)) (node (lf 1466419) (lf 3490079) (lf 1466419) (lf 1466419)) (node (lf 118211393151111) (lf 3424633) (lf 118211393151111) (lf 118211393151111)) (node (lf 990912328639266970) (lf 128657222615126) (lf 990912328639266970) (lf 990912328639266970))))) (node (node (node (node (lf 1204359) (lf 16980353243) (lf 1785946) (lf 1204359)) (node (lf 1288081172622163982) (lf 1666395641519816786) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 7717937171) (lf 3326247) (lf 7717937171) (lf 7717937171)) (node (lf 5973286983) (lf 3375485) (lf 5973286983) (lf 5973286983))) (node (node (lf 13624254603) (lf 194620672491619) (lf 138553901154406) (lf 13624254603)) (node (lf 10847144912192706764806) (lf 13872528070710125068344) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1515577) (lf 3506491) (lf 1515577) (lf 1515577)) (node (lf 12322848423038629232654) (lf 126453501706256) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 3422773267) (lf 66528037642313) (lf 3422773267) (lf 3422773267)) (node (lf 26941189349415) (lf 14020102025498824769596) (lf 26941189349415) (lf 26941189349415)) (node (lf 172626681348122) (lf 3539287) (lf 172626681348122) (lf 172626681348122)) (node (lf 63228026183699) (lf 1425454) (lf 63228026183699) (lf 63228026183699))) (node (node (lf 118209782145159) (lf 68727060930605) (lf 118209782145159) (lf 118209782145159)) (node (lf 62126769446959) (lf 3482023) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115557171361) (lf 3457387) (lf 106115557171361) (lf 106115557171361)) (node (lf 8120901719) (lf 119860592590926) (lf 8120901719) (lf 8120901719)))) (node (node (node (lf 4764852231) (lf 6376087631) (lf 133055537627226) (lf 4764852231)) (node (lf 270365) (lf 16309174450) (lf 270365) (lf 270365)) (node (lf 7852171315) (lf 3506479) (lf 7852171315) (lf 7852171315)) (node (lf 129207314800843) (lf 3359103) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 43433863553039) (lf 1612345848116297798) (lf 138554169589866) (lf 43433863553039)) (node (lf 100067236438150) (lf 2072819) (lf 100067236438150) (lf 100067236438150)) (node (lf 8120639543) (lf 3522881) (lf 8120639543) (lf 8120639543)) (node (lf 113813011087502) (lf 136349106503696) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 14161436819) (lf 59930564976683) (lf 14161436819) (lf 14161436819)) (node (lf 1360113478899384334) (lf 25636634718) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 4094074909) (lf 3514795) (lf 4094074909) (lf 4094074909)) (node (lf 7852433491) (lf 1490998) (lf 7852433491) (lf 7852433491))) (node (node (lf 6107144219) (lf 13577380161132188991568) (lf 6107144219) (lf 6107144219)) (node (lf 62126769446953) (lf 3457297) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115489988768) (lf 3457393) (lf 106115489988768) (lf 106115489988768)) (node (lf 16644776150) (lf 131955220676686) (lf 16644776150) (lf 16644776150)))) (node (node (node (lf 10134610055) (lf 778319) (lf 1966192) (lf 10134610055)) (node (lf 12953329821) (lf 68727597867093) (lf 12953329821) (lf 12953329821)) (node (lf 1396146674501828630) (lf 3408183) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 7315497035) (lf 3473791) (lf 7315497035) (lf 7315497035))) (node (node (lf 113811198713999) (lf 1892550) (lf 136355683172466) (lf 113811198713999)) (node (lf 7046832169) (lf 1990875) (lf 7046832169) (lf 7046832169)) (node (lf 8120639529) (lf 3342661) (lf 8120639529) (lf 8120639529)) (node (lf 16174948559) (lf 119857237147676) (lf 16174948559) (lf 16174948559))) (node (node (lf 188423) (lf 1630362445917274154) (lf 188423) (lf 188423)) (node (lf 96768768655502) (lf 8658034801) (lf 96768768655502) (lf 96768768655502)) (node (lf 8389107741) (lf 3359079) (lf 8389107741) (lf 8389107741)) (node (lf 12617996333166656798742) (lf 113262583201856) (lf 12617996333166656798742) (lf 12617996333166656798742))) (node (node (lf 745499) (lf 1974480) (lf 745499) (lf 745499)) (node (lf 132504104607889) (lf 3408159) (lf 132504104607889) (lf 132504104607889)) (node (lf 56630687948871) (lf 3424627) (lf 56630687948871) (lf 56630687948871)) (node (lf 12765570287405265141786) (lf 119861129461846) (lf 12765570287405265141786) (lf 12765570287405265141786)))) (node (node (node (lf 13355901063) (lf 14765719712) (lf 128658296356966) (lf 13355901063)) (node (lf 30239724216359) (lf 66528306077753) (lf 30239724216359) (lf 30239724216359)) (node (lf 101167352135846) (lf 3522871) (lf 101167352135846) (lf 101167352135846)) (node (lf 52232104534087) (lf 113259361976336) (lf 52232104534087) (lf 52232104534087))) (node (node (lf 82208726765350394861289480) (lf 62129454243913) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7181000715) (lf 70926889558125) (lf 7181000715) (lf 7181000715)) (node (lf 4093992987) (lf 3408215) (lf 4093992987) (lf 4093992987)) (node (lf 131955422773392) (lf 131951865233436) (lf 131955422773392) (lf 131955422773392))) (node (node (lf 3691175955) (lf 62129722712141) (lf 3691175955) (lf 3691175955)) (node (lf 62125695688749) (lf 3187075) (lf 62125695688749) (lf 62125695688749)) (node (lf 11806492703664571351072) (lf 3309929) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 118761685926038) (lf 128655746220096) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 51131384569883) (lf 16174940336) (lf 51131384569883) (lf 51131384569883)) (node (lf 3691421747) (lf 3522847) (lf 3691421747) (lf 3691421747)) (node (lf 127008023044231) (lf 3449251) (lf 127008023044231) (lf 127008023044231)) (node (lf 1810525) (lf 131955757547606) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 9799024774) (lf 14832853149) (lf 126458467762266) (lf 9799024774)) (node (lf 1288081172622131214) (lf 1666395641519816754) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 11289920813158069854226) (lf 3408175) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7047028807) (lf 3391869) (lf 7047028807) (lf 7047028807))) (node (node (lf 1171471) (lf 194621209362531) (lf 131957099724906) (lf 1171471)) (node (lf 100617059360903) (lf 13872528070709319761976) (lf 100617059360903) (lf 100617059360903)) (node (lf 3825655861) (lf 3522875) (lf 3825655861) (lf 3825655861)) (node (lf 114363102478534) (lf 128652524994576) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 82814444134824463330082835) (lf 66528037642281) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189316623) (lf 14020102025498287898684) (lf 26941189316623) (lf 26941189316623)) (node (lf 1548349) (lf 3391835) (lf 1548349) (lf 1548349)) (node (lf 133605092909203) (lf 136351119769646) (lf 133605092909203) (lf 133605092909203))) (node (node (lf 5972959255) (lf 1974385) (lf 5972959255) (lf 5972959255)) (node (lf 62125695688721) (lf 3514795) (lf 62125695688721) (lf 62125695688721)) (node (lf 106115288670369) (lf 3375473) (lf 106115288670369) (lf 106115288670369)) (node (lf 8120901717) (lf 1687630) (lf 8120901717) (lf 8120901717)))) (node (node (node (lf 2617434119) (lf 778331) (lf 136354072559706) (lf 2617434119)) (node (lf 270353) (lf 68727597867123) (lf 270353) (lf 270353)) (node (lf 4094107701) (lf 3522863) (lf 4094107701) (lf 4094107701)) (node (lf 128657491845258) (lf 3383707) (lf 128657491845258) (lf 128657491845258))) (node (node (lf 3154239499) (lf 1612345848116297766) (lf 133057014022256) (lf 3154239499)) (node (lf 126455515504774) (lf 2072811) (lf 126455515504774) (lf 126455515504774)) (node (lf 66524816023605) (lf 3547567) (lf 66524816023605) (lf 66524816023605)) (node (lf 1712209) (lf 138548129792016) (lf 1712209) (lf 1712209))) (node (node (lf 1946329107) (lf 58830516477995) (lf 1946329107) (lf 1946329107)) (node (lf 1360112928808026126) (lf 8658067577) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 8389107765) (lf 3162467) (lf 8389107765) (lf 8389107765)) (node (lf 1761367) (lf 131953610063926) (lf 1761367) (lf 1761367))) (node (node (lf 6107144219) (lf 13577380161132188991536) (lf 6107144219) (lf 6107144219)) (node (lf 62126769446929) (lf 3522833) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115221553312) (lf 3482023) (lf 106115221553312) (lf 106115221553312)) (node (lf 1794139) (lf 133054732320846) (lf 1794139) (lf 1794139)))) (node (node (node (lf 11208351879) (lf 14832836817) (lf 1982578) (lf 11208351879)) (node (lf 12953329809) (lf 68727597867061) (lf 12953329809) (lf 12953329809)) (node (lf 1396146674501730326) (lf 3424567) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 6241787981) (lf 3506559) (lf 6241787981) (lf 6241787981))) (node (node (lf 113811198697611) (lf 1892518) (lf 138554706460786) (lf 113811198697611)) (node (lf 1400875) (lf 1925339) (lf 1400875) (lf 1400875)) (node (lf 136902151184567) (lf 3211591) (lf 136902151184567) (lf 136902151184567)) (node (lf 14027448465) (lf 1277980) (lf 14027448465) (lf 14027448465))) (node (node (lf 450583) (lf 1630361895557480490) (lf 450583) (lf 450583)) (node (lf 96218677297294) (lf 8658034753) (lf 96218677297294) (lf 96218677297294)) (node (lf 139101174472861) (lf 3408231) (lf 139101174472861) (lf 139101174472861)) (node (lf 12617996332616565440534) (lf 117660629778496) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 120407060603027) (lf 1974448) (lf 120407060603027) (lf 120407060603027)) (node (lf 105564995960976) (lf 3440927) (lf 105564995960976) (lf 105564995960976)) (node (lf 12027664488512367419398) (lf 3342709) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 121510733439179) (lf 1753174) (lf 121510733439179) (lf 121510733439179)))) (node (node (node (lf 13356032135) (lf 14765654176) (lf 131956831289446) (lf 13356032135)) (node (lf 56628540153895) (lf 70926621024313) (lf 56628540153895) (lf 56628540153895)) (node (lf 101167352135830) (lf 3391803) (lf 101167352135830) (lf 101167352135830)) (node (lf 43435743043599) (lf 117657408552976) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 82209907429036952849072136) (lf 62129454243881) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 15704875146) (lf 68727329235005) (lf 15704875146) (lf 15704875146)) (node (lf 172627352502314) (lf 3424599) (lf 172627352502314) (lf 172627352502314)) (node (lf 1728595) (lf 133051376877596) (lf 1728595) (lf 1728595))) (node (node (lf 3691175943) (lf 68726792478797) (lf 3691175943) (lf 3691175943)) (node (lf 26941189333009) (lf 3293443) (lf 26941189333009) (lf 26941189333009)) (node (lf 11806492703664571285536) (lf 3342697) (lf 11806492703664571285536) (lf 11806492703664571285536)) (node (lf 118761685827734) (lf 131954281152576) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 51131384569869) (lf 1990771) (lf 51131384569869) (lf 51131384569869)) (node (lf 7717953587) (lf 3178789) (lf 7717953587) (lf 7717953587)) (node (lf 117661570228358) (lf 3473785) (lf 117661570228358) (lf 117661570228358)) (node (lf 68725718605909) (lf 133055269191766) (lf 68725718605909) (lf 68725718605909))))))
set_option maxRecDepth 65536 in
private def p1779120 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbca21dc38f06a9 0xdf418442f3871e 0xe3c194443d86b2 0x110603a8082887f) (w 0xdea196c2e90659 0xdf41b5444386fa 0x8ec150436b86f6 0xbac1c682cc86f7)) (q (w 0x11161c7837885d7 0xde2223c38f0719 0x8ec1bd822d0876 0xd6e172835a8893) (w 0xb34223c44706f1 0xc4a226c37b0897 0xe3c1b34313888a 0xbf2227c38d088b))) (q (q (w 0x114604282fd85d2 0xb32229c0a30191 0xbec1738455872e 0xc2c1b782f888af) (w 0x116e028811e88b3 0x32a22ec0750109 0x5e41d2445f8176 0xe041884461873e)) (q (w 0x41e04c810705fe 0xb0a188c14b02b5 0x118e1678297029e 0xd56136844506a9) (w 0x882054c0a9046d 0xdbc19d4445836a 0xb8e17183168677 0xbd418bc389063d)))) (q (q (q (w 0x119e0ac816a88cb 0x5c4234c2e10669 0xe4c166446b8606 0x11b6172830a8727) (w 0xcfa18dc2e70635 0xb8c17b433f86fa 0xc2c1b7839488df 0xba41874471859a)) (q (w 0xce2239c0cd061f 0xe241c34475867e 0xb9e17382fa88ef 0xb8604c82e10605) (w 0x6aa181c389068d 0x6d41f3447982f2 0xb5416c83e288f7 0xb9417c808687c7))) (q (q (w 0x84c1fb430b8616 0x84c10783f488fb 0x57c21f838c87eb 0x8ec118438d859a) (w 0xfc610a83f0887f 0xee2185c30b0199 0xd341cb447f80d6 0x21a17dc2fb072f)) (q (w 0xb941b6448188ae 0xde41c783608907 0x55405d814286c3 0xdd61be8374890b) (w 0xa9a1b8c38f06e1 0xe0416d438f86f2 0x121e04c800105fe 0xde2244c38906e5))))) (q (q (q (q (w 0x2ec067448b86e2 0xb7416d8000891b 0xb7618b835685b7 0xc1a1abc47706d1) (w 0x123e18f83698712 0xc9a1e3c0bb078d 0xa3c16242e985d2 0xe3e11d838e864f)) (q (w 0xcaa248c23b054d 0xdca172c36d05ca 0xdbc1b2432b86d2 0x5021b6c32306cb) (w 0xdb40a143738206 0xd8a1b6c0bb04aa 0x125618a84938712 0x4fa24bc16704f5))) (q (q (w 0xda41b1449985d2 0xda60da821a86c7 0xb1a248c2cb0921 0x3ec08f449b84b6) (w 0x127e12d8270893b 0x7821acc37d06b1 0x3ec09144a182f6 0x12960f282a48947)) (q (w 0x262253c0af0245 0x164041446b88d6 0xe2417a44a98426 0xb3422382a48957) (w 0xe42223c28f054b 0x96c12844ad8606 0x4e0098020895f 0x7cc22084ab068d)))) (q (q (q (w 0x1b40f9402180ea 0x1ac04143478316 0xb3417d80848957 0xc6e18d834285f7) (w 0x115c04144b1822a 0xb341cb83428967 0xe4416641d583aa 0xe1c1c483908687)) (q (w 0xe461608387859a 0x86a19ac33502e1 0xd541164397835e 0x75603081d486ab) (w 0xb340a282e90731 0xdec1b5826c896b 0xc76197831c86d7 0x12de16681150732))) (q (q (w 0x760ed801d03b9 0x660d48019034d 0x12840bd80150359 0x12e60aa8140802b) (w 0xb3225dc12502dd 0x6d400c4395872a 0x740c081da8033 0x12f60f181da803b)) (q (w 0x47408f801b015d 0x113e22782cc8037 0x5fa25fc23b0459 0x5fe11a8237003e) (w 0xc7e18f83890685 0x1d40a243898286 0x130e03a81f28983 0xc12199c33302e1)))))) (q (q (q (q (q (w 0xd22182c17108d2 0x18408a4349869a 0xc7e18f8140869b 0x7c2234c14702d1) (w 0x1bc256c2cd095a 0x131e0ba81a0898b 0x212264c09b045d 0xb541bd44cb8056)) (q (w 0x1106107844086f7 0x1102224c2d50891 0xb7c00044cd811e 0x11e17880468003) (w 0x26216fc2ff0131 0xcc40b840998602 0xb361cc82cc82e3 0xbb2023c37d008d))) (q (q (w 0xcbc17742ed86de 0xbc61c0834e85df 0x20b8c38302e1 0xd2c19940018696) (w 0xc06169831085ff 0x752010c20f0041 0x5cc0d341d58426 0xcbe0c584c68623)) (q (w 0xd0a198c06f0971 0x90c23543338606 0x12c25342418482 0x113c1384243800a) (w 0xd2e07d831e84e3 0xb0a1a7c44f04d9 0x494234435786ae 0x9c612d827086df)))) (q (q (q (w 0xdf606c814702d9 0x12ea1c0c12502d5 0xa040f8438381b2 0x116a162c2c50662) (w 0xbfc1ae433181f6 0xd7601582fa85ff 0x88c1bd8361095d 0x98c2354361851e)) (q (w 0x364139426384ca 0xa9c092829d02de 0xde4150836706f2 0xe6602c848084cb) (w 0xb16101806f0589 0x90a1abc35704d9 0x113e0e48243809a 0x8da0f0c17303c1))) (q (q (w 0x96c160445b8136 0x76c02581c888d3 0x3d40b6404b83be 0x6640c98250894f) (w 0x66614784688327 0x1312128c06d03e1 0x7c05644698386 0x48a056c237046a)) (q (w 0x52c0af44af8212 0xe4c1ba82848973 0x12ee03a81f086eb 0x72041c0570105) (w 0x62418844c5837e 0xb160aa82c48623 0xcda263c1790469 0x3b4170417182e2))))) (q (q (q (q (w 0x112c15340e981d2 0xcde0e181d281db 0x4721c7c2eb071d 0x4cc1e8444b81f6) (w 0xb96172849e899f 0x6b2022c045020d 0x2c406b4037806e 0x35e05f80d6820f)) (q (w 0x2120d6c1b7043d 0x332268c06d041e 0x452269c30f0136 0x122c14244d58206) (w 0x314129448b86f6 0xd6c1b2826f045e 0x121a062c2cb0906 0xb9425c40c18182))) (q (q (w 0x2ec06442e581de 0x123e24781428973 0x9520bec17d0471 0x2bc257436386c6) (w 0xa16111828489af 0x5da26cc2ab0831 0x1224144417182e2 0xa2618780c882ef)) (q (w 0x104226dc1030225 0x26c22544dd898e 0xc3c17480c9027e 0x3f40a7813e8897) (w 0x128e04d84a289bf 0xa1a270c25b0585 0xa41ce44e38446 0x5d40d144e58066)))) (q (q (q (w 0x11c623880ce89cf 0xec2274c06103a5 0x1ac1de44eb80d6 0x126624c82cc89db) (w 0xf7211cc1730471 0x59c06a43dd855e 0x13c6053812289df 0x13ce1d7828f0755)) (q (w 0x68227ac23b04dd 0x7ca0d0c1d108ea 0x140c041d18316 0xd3a025c1c90096) (w 0x94a0c0c2d104b6 0xd40d4434f8176 0x70c1284035836e 0x474024810884a3))) (q (q (w 0x6ec27240498242 0x2340414475836a 0xf2602c83c88107 0x127a261c20f0985) (w 0xb3c193449f85a2 0x126e168849a864f 0xcda109c21309d1 0x194278420b8416)) (q (w 0xd1e1068346866f 0x132a197c20d065d 0x83c22e44cb842a 0xb9616c82e488bb) (w 0x111a226c2d50899 0x8440d04447859e 0x99616a82648343 0xd20ccc2d50331))))))) (q (q (q (q (q (q (w 0x88c1174035831a 0x42400280ae831b 0x5d40d040058092 0x109411d8438815f) (w 0x13a609b84188343 0x106a0d9c1b304c5 0x13c620c8417051e 0x13de219828f085d)) (q (w 0x113227cc1e50415 0xe1c19344fb83ca 0x123c0654327859e 0x76c0fb81a6870f) (w 0x7de13f82b8834f 0x117415cc06b0769 0xd8c22f44fd810a 0xcac06443638176))) (q (q (w 0xa6c26c432b850e 0x140603a82b889ff 0x13fc281c16304ed 0x141610b827489ff) (w 0x13fe27f82a90592 0x28c1a784950225 0xbfa24ac1030446 0x2d41248195039a)) (q (w 0x95c1458287030e 0x1254064822f0466 0xd6c23682230176 0xc54244831906ca) (w 0x2d605181030226 0x34604d80b701a1 0xc00b80bf01a5 0x136c2378082802f)))) (q (q (q (w 0x8540d140bf80ea 0x5e00b80b081a7 0xd1a058c0570791 0x10141db83070606) (w 0x82423d84750196 0x116422e419583fa 0x65217fc0cb0347 0x104c05d80d90562)) (q (w 0x9dc07983c5055e 0x65628182c904ea 0x8ba18ac2e30671 0x11b41ac8395053e) (w 0xa74117429f8612 0xb8c1ac828709b6 0x32418383090912 0x2ec08182230146))) (q (q (w 0x10341e5840f080e 0xa7c25c43098812 0xc5c260429f8146 0xf1c08180c9060e) (w 0xa7e0518223053e 0x108a18cc12d0855 0x4b421a4339825a 0xa7e18c8339053e)) (q (w 0xe6c1d280a3017d 0x2ec17f80290756 0xe1a05fc08b012a 0x9d405d807508ea) (w 0x2fc0b5814705ff 0x3cc1e2829f01ea 0xab40ca827701b2 0xf3420984ff055e))))) (q (q (q (q (w 0x2b41e28309041e 0xab415782b109fe 0x2fe13b80f301b2 0x117c14fc47504e9) (w 0x1d40a2832308da 0x36415784130176 0x3ec13b80f3078a 0x65413b80f30036)) (q (w 0xa7c0d180cc8613 0xf1411b809b0116 0x68e13b80d901e6 0x5ac0a382ff0825) (w 0x3cc1e282af0346 0xc240ca827701b2 0x55c15c81428347 0x3ec00d429f828e))) (q (q (w 0x1ac1f28145098e 0x13f41da83f5042a 0xa7c0b5808b012a 0xc1c186831705ce) (w 0xe8405d802908be 0xac41e281a30812 0x3d406c8195055e 0x2fe05f827701e6)) (q (w 0x9ea0cac2890599 0xb441ca41a38372 0xa2603081168373 0x10c2041c06b0105) (w 0xd3a14fc2d905ae 0xa404242b984b6 0x122184c07505ff 0xd44113430d84fe)))) (q (q (q (w 0x32c00580a48633 0xa7416140a58192 0x4c020429d84de 0xe601c80d68027) (w 0x9e2020c06b0765 0x90411740d78376 0xb1c12681f284f3 0x49404a816a8673)) (q (w 0xd4624181b8868f 0xa6202fc05f05b5 0x40c18f41cd839a 0x8cc0c382488533) (w 0x3d40d14187845e 0x1c408084b48347 0x33c040811880e3 0x28404e84868493))) (q (q (w 0x4fc03981530492 0xc3c26f8071096a 0x1c616682e9063a 0x126202ec05d00bd) (w 0x734145405f8176 0xddc1128073850e 0x28616f82e105e2 0x6018802f0001)) (q (w 0x502017c0970359 0xcc22e40318662 0x7360288120835b 0x89605d848f08bd) (w 0x33e0438459019d 0x26c06380d50789 0x133a063c0d9004e 0x26c11c41298252)))))) (q (q (q (q (q (w 0x14426981208473 0x1342090c481059a 0x1dc003424985ce 0x26c0ca407780f2) (w 0xa1e05d84c080f3 0x21216dc0a30319 0xc241d3433180d6 0xe1e03584848613)) (q (w 0x13b4073806b0735 0xc2618484088743 0x12021d2c06b0965 0xbfc1cf43c789ca) (w 0x1064223841685ff 0x2ec21643c98836 0x12bc00f84d68797 0x7e0ee81df0486))) (q (q (w 0xaaa121c45709f9 0x2ec03c4137826e 0xcc6014833080f3 0x138a002c0050035) (w 0x6e217842709ee 0x108420e828f09c1 0xbea1f2c41f084a 0x11041da42fb80d6)) (q (w 0x12740a243f58956 0xfd405d808100a2 0x96c1c8440789fa 0x102601481208723) (w 0x13d2108c21109cd 0x8541ae440d85aa 0x74610681d086bb 0x107a106c2d104e1)))) (q (q (q (w 0x6ca00dc4310036 0x9cc14b8295026a 0x4d615082a704de 0x6ce1cd80290731) (w 0x96c0cc807d0585 0x12a403581b280fb 0xbfa0d9c2cd05fa 0xecc22a82e700d6)) (q (w 0x9ce02c84aa84e3 0x6ca14bc1fd072d 0x9c404b80950116 0x6ce04b80950116) (w 0x10a40dc846d08bd 0xc9a138c437085e 0x13e2153c1550406 0x23c1cd42ff80b2))) (q (q (w 0xcfc17f8404811f 0x105c1fb84190726 0xe5e04683c285ff 0x4941e481e507ed) (w 0x7b410e439982d6 0x51c19381fd03db 0xe660d983990836 0x1062207c08d0955)) (q (w 0x81c0f643998732 0xffc02c840f077e 0xb9c17f81b30732 0x23404741ed88aa) (w 0x117c15b8412811f 0x364103821f08ea 0x7b609b81ec85ff 0xe2405d82af0825))))) (q (q (q (q (w 0xedc158840500de 0xeda1ccc14702ae 0x107616483ff8412 0xeda210c2b10809) (w 0x814104840508d2 0xe6420b82c903fa 0xc120f6c1ed07ee 0x127c12a80a50322)) (q (w 0x104a052c25b0176 0x91414a80a50566 0x11b41b282470476 0x6e407682a50906) (w 0x10641fb841503ca 0x4940f681110836 0x64612d840c814b 0x292122c1b10421))) (q (q (w 0x6cc0b6816b01b2 0x117c01483a2848f 0x364209839508da 0x91c15984a702da) (w 0x104a123c1ed0366 0xb3422583058176 0x58c1ccc0d9028e 0x115e0f682b3048e)) (q (w 0x6cc22b80a502dd 0x50c2318044814b 0x104c12d805f0176 0xd0c18b82eb070a) (w 0x50c086804488b3 0x10b41e584a500be 0x37420c84590806 0x51c13f811101c2)))) (q (q (q (w 0xc5c1758379024a 0x91c0d9816f0686 0x115c052841503da 0x5ba022c1ed0566) (w 0xacc12381b30732 0x9dc022405f83da 0x116123805f02c6 0x11202fc1e507f5)) (q (w 0x122a022c1ed055a 0x64420840a58446 0x6ce02c83a4821b 0x7b61fe82730779) (w 0x91e0f281550765 0xf141ccc0f304ed 0x13ea1d9c045074b 0x104420a841909e2))) (q (q (w 0x1141e280a907ee 0xeda1e5c045074a 0x22c04a83f70366 0x60414b849a8367) (w 0x91e0f18247052f 0xfe61fc82730771 0x100620082730781 0xeec09a803b0301)) (q (w 0x16413984810736 0xb9c175837906ce 0xec042445788aa 0xe7c0208181026a) (w 0xde41b3845707f6 0x8ec22a82e705d6 0x100c13983c28083 0x104123805e826b)))))))) (q (q (q (q (q (q (q (w 0x7b409a84010476 0xb9c04a809707f2 0xacc1758455070a 0xf1405483cb0116) (w 0x4342094041808a 0x602086c16f01b2 0x78c02f8221035e 0x494208823b071e)) (q (w 0x106c1758367021a 0x1041e582b30832 0x1141e280a9082a 0x132408e40418766) (w 0x10541c8841280bf 0x8740fe84f10836 0x104c0c88414821b 0x104209ac0d90822))) (q (q (w 0x105427882a30476 0x10541a881348323 0x7b620c81358836 0x46c02681e10461) (w 0x13602481090136 0x66c0c1829502e1 0x126c0c082c3032e 0x1204209800d04b6)) (q (w 0x474028809b0462 0x73c11d804d023e 0xe4c1ac82eb070a 0x26c13c400d828e) (w 0x3fc1ba811d0396 0x97c130822301f6 0x109c00d83270586 0xf94006842f09ee)))) (q (q (q (w 0xe4c1c2848906b2 0x360a382eb0686 0xe4c1ac804d00bd 0x10b421281a10446) (w 0x11aa00dc4370866 0x26c117823f047a 0xa440c980b90092 0xb0c16382530526)) (q (w 0x88c1c2835b06ca 0x10ac17581b904b6 0x3421a84310846 0x5a404581470036) (w 0x360f6804102de 0x49417583790321 0x34274800d0037 0x17e028840e801b))) (q (q (w 0x56201dc03b08b9 0x3640b78169012a 0xc2084c25b081a 0xba417e840f00d6) (w 0x2541e1411b859a 0x5bc0b481470236 0x2541dd411d826a 0x5bc0b481470236)) (q (w 0xd9c08e8109026a 0x112a084c41105d6 0xc4207411b8176 0x4761dc847f0063) (w 0xbf41de84ed0061 0x51c04a82cd05d2 0x42409a816f02d2 0xed401d839a8063))))) (q (q (q (q (w 0xa5c04b809502aa 0x8840f181810116 0x78c0d7826f056a 0x60424182fd070a) (w 0x6e416682eb071e 0xc4092800d04b6 0x104420d84130476 0xfd2006c419082a)) (q (w 0xadc026811f00a2 0x6e41ad808b0476 0x472018c2cd05fa 0xba401883b902aa) (w 0x3402082cd05fa 0x80c15b840a8063 0xef40aa83bd064e 0x342338031085e))) (q (q (w 0x47a018c00d0566 0xbf41ac804d00be 0x10941e182cd0726 0xc421981a10566) (w 0xacc00d800d0082 0x7f410e4031801a 0x104422681e3064e 0x5ac0a3841709e2)) (q (w 0x105400d8031012a 0x106400682b30836 0x13cc03e839a801b 0x48200dc3ab074e) (w 0x139416684510742 0xc604584c7012e 0xee26384e50485 0xf1400680310081)))) (q (q (q (w 0x111c034803e8063 0x13ac00d82710362 0xbbc1c280850742 0x139416682eb05fa) (w 0x1ac1ae401b878e 0x6c1e183f3075e 0xadc01d401b898e 0xc409280970036)) (q (w 0x22c0068041078a 0x6e20a800d0152 0xc60aa806b0281 0x22c04b82b50075) (w 0x104006801b078a 0x89200dc00d0152 0xf9c0aa806b0066 0xee06c83b70826))) (q (q (w 0xf1401d815902d9 0x3401dc41b098e 0x101201fc0410036 0x1361db8417054e) (w 0xfcc04680330485 0xadc263804d0786 0x3402083c5007e 0xfc159803a807f)) (q (w 0x2a400d800d0082 0x78c086401b801a 0x25400d403b8792 0x36403c84128037) (w 0xea01fc16f0092 0xf1400d803f024a 0xb3401984728077 0x36404d84c707ce)))))) (q (q (q (q (q (w 0x22202fc16f0092 0xcc17e81ad00ce 0xa9403a83e7059a 0x4942788405098e) (w 0x10401d82b700be 0xee00d83c5001a 0x62c1b6837d06c5 0x101412d803300ea)) (q (w 0x105420d841307ce 0xec15984c7056a 0x3402083c50036 0x332006c00d0152) (w 0x3420c401b88b6 0xdd422284c4801b 0x13c420881e30446 0x4941e48413082e))) (q (q (w 0x21c23a827a8077 0x17c028801e80bf 0x1154173844703c6 0xe1c214401f878a) (w 0x4940b3801f077e 0xf1416682e9000a 0xeba00fc08b012a 0x25c00f83c30662)) (q (w 0xf1422a82e7012a 0x254026401f8116 0x104006801f056e 0xebc014824280bf) (w 0xadc04a809700be 0x34020808b003e 0xe1c209401f878a 0xb3417483c5076e)))) (q (q (q (w 0x17c15b804c80bf 0xebc0d183f2809b 0xe5c04280290066 0xb9c02683c300d6) (w 0xfa026c00d08aa 0xee00680410076 0x78c222844f0039 0xf1401d82b70792)) (q (w 0x7c0208005024a 0x139200fc419001a 0xee013847508f2 0x48406c815902d1) (w 0xfc0b38276807f 0x10404b803b0116 0x2541e2800d003e 0x17e07a80d6807f))) (q (q (w 0xd2a034c2ff04ed 0x1e60b5811f028e 0x1e40928067088d 0xb9c22e808900a2) (w 0xea033c07508aa 0x1a4202403b80be 0xec1668067061e 0xfc02684170836)) (q (w 0x1064020800d003e 0x11d424b401f878a 0xba418484fd080e 0x22c22a82cd05ce) (w 0xacc15a800d012e 0xee04a801f078a 0x6ac11081d90245 0x9c23a84e50136))))) (q (q (q (q (w 0x5b406c845f032a 0xe2407d8147094e 0x2ec0068075050e 0x10416682e9061e) (w 0xfc15a8404807f 0xacc1e2803b0826 0x360068399003e 0xa1c0f882810545)) (q (w 0x105c20285010476 0x105420984110832 0xb240fe82050412 0xe4c1a482e90886) (w 0x4940b18455059a 0x161e2800d000a 0x15412e819f02e1 0x95c0f381e9010a))) (q (q (w 0x1ac207834f097e 0xedc05d8223071e 0x104c2088419082e 0x124c22a82e7082a) (w 0x7e1c983590686 0x73c0b48125012a 0x22c00283c5008a 0x2ec1d083888077)) (q (w 0x39c204403f8236 0x25c01f8427074e 0x51c0b28157059a 0xf14006808b0076) (w 0xedc046801e8077 0x5b40b78157024a 0x73c00680050076 0x3415783c5008a)))) (q (q (q (w 0xcc04682fa800b 0x1200fc3e7076e 0x1012002c00d055a 0xedc0fe820504a2) (w 0x5ac0d78157043e 0xbac092834904ca 0x8ec20b838f08aa 0x10440f283f7055a)) (q (w 0x6cc20a83f70832 0x128c119403b801a 0x77c0df81730516 0x26c0c6403f83ba) (w 0x1060248413082e 0x10fc04d81cd07e9 0xd6409280408093 0xabc11d8393071e))) (q (q (w 0xab420c8411001a 0x26c277404d801a 0x77c0b9843f0092 0x90c1fa802700a2) (w 0x1154173808b0562 0x78c04a839306b2 0x34002803b009a 0xd64028803e800b)) (q (w 0xd0c1c984b30912 0x10ac1e0822300d6 0xabc2088005086a 0x254045800d0076) (w 0x34156804d03c6 0x18c10281c8800b 0x78c0ef81db043a 0x49425f80ed02e6))))))) (q (q (q (q (q (q (w 0x104c20b80410446 0xab41c983590476 0xabc00284110832 0x1620a800d0076) (w 0x1600280bf0019 0x7c10481570591 0x141e28045098e 0x1600280a9001a)) (q (w 0x11f4006c1eb0551 0x96c062837e803f 0x13c411d837b0446 0x104c20b84150836) (w 0x78c1e284190822 0x5ec0ef82b5003e 0xe201dc47d00ca 0xe001803b014e))) (q (q (w 0xfa201cc21507cd 0xc01c403b842a 0x8541f640038562 0x12840fc8018807f) (w 0xc01c847d00ca 0xc055817c8007 0x1012001c2b708fa 0xe0018019841e)) (q (w 0x62020c21507e5 0x6fc25e4045856a 0x12fc14282a102e6 0xe2c21d83710886) (w 0x8ec11182cb070a 0x1064026c1990093 0x105c209841b09e2 0xb0202ac41500a3)))) (q (q (q (w 0xb2c27884190092 0x17e20d825b082e 0xfaa031c21507dd 0x6fc1424065842a) (w 0xfc414780a480cf 0x132034c1e303d6 0x19c0ed404d851e 0x1e6158841a80cf)) (q (w 0x88c1b083110891 0x1f620b841309e2 0x78c15882b700f2 0x13c412d836a80f3) (w 0x8ec16584130836 0xadc03c81af014b 0x105420c81e30562 0xd5a03cc0450822))) (q (q (w 0x2541db40a78596 0xb9405383db02aa 0x13c41d1823b04b6 0x22c20a84130836) (w 0x86c0d781b7014f 0xadc1588079043a 0x7f402a4079808a 0x106202ac2b1056e)) (q (w 0x11f4022805500f2 0x5541d840558822 0x6740c481fb00ee 0x1a42248361037e) (w 0x1a6147822303c6 0xd9c0b9837100cd 0x86c0d7826d06aa 0x1240fe82c300d2))))) (q (q (q (q (w 0x88c147804d04b6 0x18c02083f10476 0x15401d803f00ca 0x11400182cb08fa) (w 0x6400f82b1056e 0x7e0da82748007 0x11f426380390006 0x1f420a40038072)) (q (w 0x131c0f182b10822 0x7ac15b803904ea 0x124201dc1eb0832 0x4b402b81150626) (w 0x109421c84330206 0xc20b803b07a6 0x9d426381e30562 0x11f4001c1eb0072))) (q (q (w 0x105405284188077 0x78c0f584c70822 0xec23e81b5035e 0xee15b82b10072) (w 0x87415880a70821 0x131c10d81b7035e 0xe401d8369056e 0x11f401d82a90832)) (q (w 0xee00c82b50032 0xfe209805f0821 0x69a020c1eb0831 0xaa401f404582f2) (w 0x9d402282b7082a 0xe4001820503fa 0x142001c2b50076 0x105415484dd056e)))) (q (q (q (w 0x6d410b820503fa 0xad4001803b0072 0xbac001c01908fa 0x74416783328033) (w 0xaa4209841900ea 0xacc0fe840507ce 0xe6156841b0006 0x12ea01dc0570799)) (q (w 0xc22a403f8006 0x12604883da808b 0x9540e8813d0935 0xbac1b28349070a) (w 0x96c16881b908aa 0x104c20d818b0006 0x7f420a840507ce 0xe415982ad0a0a))) (q (q (w 0xc05184708073 0xf8c14f83de809b 0x15606c827680a3 0x132a02fc0750281) (w 0xc1c940638126 0x19e00184ac80cb 0x7601c804b0039 0x21201cc003010d)) (q (w 0xc044404b8006 0x1de00181f280d3 0x74a03cc00303ad 0xc0fa407d8006) (w 0x21e00181a4810b 0xc2a044c0030901 0xc25b40a58006 0x2ae00182cc814f)))))) (q (q (q (q (q (w 0xe52062c0030685 0xc25a40ed8006 0x42600182c481eb 0x1132086c0030301) (w 0xc18f411b8006 0x20e0018082823b 0x83208fc0030671 0xc1c641218006)) (q (w 0x1c600180708247 0xa62096c0030711 0xc06741358006 0x4f600183f4819f) (w 0x112001c0030009 0x28c05240058492 0x45418a80d282af 0xf34016817500b6))) (q (q (w 0xe8c20883f707ce 0x1f2016c1af0376 0x86424b41158962 0x104c197840482b3) (w 0x6bc0da841107ce 0xcec1558159043e 0x78c058807d0682 0xad41fb82b3026e)) (q (w 0xb41d240b183d6 0x4940ac821f036a 0xa3415580fb03d6 0x2c609b80b1037e) (w 0x56410f81b502fd 0x2c60f580b10556 0x56620d82d307b5 0x105c15482ad0162)))) (q (q (q (w 0x2c428282a88163 0x45602d81148163 0x40c0bf802d0789 0x7ac07981b5024a) (w 0x9d41558137079a 0xb605882a904ee 0x59e20a82d10835 0x5ae066823901a5)) (q (w 0x8c00780b30181 0x12c06680cb0086 0x43c17e830f0072 0x3e196816102be) (w 0x114173807500d1 0x1a417e80aa8047 0x12e19680aa8087 0x19a034c0bb01e9))) (q (q (w 0x70c04240c18386 0xf6c16c84148197 0x10bc16c83e0821f 0x43e00f810e82bf) (w 0x58620c82d707b5 0x56208ac1c30229 0xb642054171855a 0xff20bcc2b107b2)) (q (w 0xcaa0bdc3d705b2 0x2ba0bec0a30206 0x1014208818b0386 0xabc158817f0826) (w 0x2c40f583f707ce 0x78c087815902c2 0x1d404240af835e 0x9d20c0c33d0606))))) (q (q (q (q (w 0x60403e40af815e 0x5c40af81c303c6 0x1440f5817b0316 0x7ac0bd8059015e) (w 0x2bc0bc80af00a2 0xb641f6405182b2 0x109a03ec10f07aa 0x1440ac82d9055e)) (q (w 0x1441ee80af00fa 0x1460ac80af00fa 0xe8a03ec08100f1 0x144154402b8056) (w 0x12c0ae405182c2 0x20604884a88097 0x212057c1770189 0x5cc01b410f8316))) (q (q (w 0x56609c8168806f 0xc20afc10301e9 0x586081808308ca 0x34a0b8c1b707cd) (w 0x3c40b740d38362 0x4dc0014177812e 0x105416a841882f3 0x1cc0a6805e82f7)) (q (w 0x5e202fc489062e 0xb3c20d407382f6 0xb402841798832 0x60604a821c805b) (w 0xeb2001c1790005 0x105a0c1c3af059e 0x2fc001418b855a 0xef2001c13700e6)))) (q (q (q (w 0x43a039c3c305a2 0x15c067410f80ea 0x46418d8078819f 0x23604683b6826f) (w 0xdca0c8c02b07cd 0xbd418b84d506de 0x3a0c9c2f705c6 0x3e05580e30052)) (q (w 0x117c22980010631 0x13411341958176 0xb7c04c82f10002 0xae40ca80dd01c2) (w 0x51c1c040018176 0x2661598416809b 0x4fa06ec2b5082d 0x1c2068c4db01a2))) (q (q (w 0x40400040718176 0xc3c1b2810301fa 0x605580ed00e2 0x1c61d782d10751) (w 0xc1e982d1079d 0x39c0ab40e180a2 0x4060148433084a 0x55e229843d05b5)) (q (w 0x6561e982cf07a1 0x65e21282d1083d 0x65602880030329 0xb8c229838309b5) (w 0x4fc191832108da 0x66605180510206 0x66e02880030271 0x66c05881990799))))))))) (q (q (q (q (q (q (q (w 0x5940a383050006 0xa4067416580a2 0xb40ca81830146 0x5940b740cf8116) (w 0x33e18280cf00a2 0xc0b2c0ad0821 0x30c06780510307 0xb409c40cf81ae)) (q (w 0x33c028800302d2 0x1440618182819f 0x35c05183cc81af 0xf3206bc0510006) (w 0x5f20b4c0510006 0x88c129841b057a 0x32418384930162 0x35c0b484130822))) (q (q (w 0x3640618003015a 0x5e41828051019e 0x2c405f80508163 0x63416e813e8163) (w 0xc0ac40bf8206 0xa403840c980a2 0x2d409282aa819f 0xc1c249825304d2)) (q (w 0xa6c229822302ae 0xab420b8165016b 0x30c028800301b2 0x30c05640d7860a) (w 0x20a09fc0510006 0x1ac0a2832505ce 0xe6c07380b48107 0x4fc04183bd0772)))) (q (q (q (w 0x25c05883050206 0x14406b816d012a 0x5a420982ad082e 0x2d413580be8107) (w 0x104c20a84110146 0x20c0a380b1060a 0x14400180ad02d2 0x2c40bd818b0186)) (q (w 0x45a041c0b102ce 0x4da04ec09d0256 0x101402d81750386 0xacc20b82b70146) (w 0x10441f383f70106 0x20c15984170206 0x7c0288003079a 0x7410e405b827e))) (q (q (w 0x4fc02d81eb088a 0xabc0b38083056e 0xabc041401d8106 0x49c0a880a080b7) (w 0x40c0b084d506e6 0xacc15b84170a02 0x1cc115829b0496 0x1224171809d00ae)) (q (w 0xe417a82f7062e 0x20c02d80cf00ae 0x14404a80970116 0x8a2039c01d005a) (w 0xd4c1af81870206 0x46408b810b05c2 0x37c06d82e306b2 0xe416880a505ee))))) (q (q (q (q (w 0x65c02b81010146 0x20c1258071019e 0xb4039829b00b6 0x740458051012e) (w 0x13c0e28046803b 0xe60358053020a 0x11e0a680ff0281 0x20c00e82af01c1)) (q (w 0x16c0bc401d805a 0x3cc0bd401d803a 0x14400e83c50192 0x76c230839c805b) (w 0x6fc043803d03d6 0x24008807f07ee 0x8406580850016 0x17c111824f090e))) (q (q (w 0xa6c01c82e106ee 0xbe419d82ed0606 0x2f41b98151008e 0x1b417a8317028a) (w 0xb8c08c84d50166 0x1ec0f7813d05ee 0x2603d808f0206 0x78c0f5820b07ed)) (q (w 0x36415d80088017 0x15c156841701e2 0x14400e83c5005a 0xedc10481808013) (w 0x13341d1401180a2 0x44005834505fa 0x105c07880570012 0x741e2802d055a)))) (q (q (q (w 0x260b4841300a2 0x22c02b81930881 0x5b41568075082e 0x10840b480510012) (w 0x58c1554009855e 0x741e280f302f6 0xfda004c0510012 0x78c0f58125022a)) (q (w 0xac415482ab080a 0x2e15684170206 0x24005827702f5 0x260288003079a) (w 0x59c028801d0749 0x2e05580098012 0x98c14e4011863a 0x240ad812f0262))) (q (q (w 0x11200ec33501d2 0xa3420b40218012 0xe600482a2805b 0x57201ec1c7082d) (w 0x2404440458012 0x13e00480a6808f 0x62028c00903a9 0x2403240198012)) (q (w 0x16e00480c480a7 0x3d202fc00901d9 0x2408440658012 0x1b613f84f080d7) (w 0x47a038c0090239 0x2409140738012 0x1fe004812c80f7 0x19a041c0090269)))))) (q (q (q (q (q (w 0x2406040678012 0x226004815e810f 0x10a002c0090009 0x2405740438012) (w 0x12e004804a811f 0x3a034c00900d1 0x24011400f8012 0x600480008047)) (q (w 0x80c0aa80730285 0x8ec0c6400980de 0x1d4081806880df 0x82404640698826) (w 0x23608180d080e7 0x20c04382bf011d 0xaa2047c1030386 0x106a04ec4190082))) (q (q (w 0x51c0a58149083a 0x9f40dd83a28143 0x39420a80d901c6 0x29e1798440814b) (w 0x29c19480a10089 0x4941fb809100b2 0x10141ed82ab001a 0x841738080808b)) (q (w 0x10141ed83f700ea 0x8b401b800680b3 0xf9c2318241066e 0x8040ff8189078a) (w 0x43c05c824f049a 0x106c03380850176 0x62c0df803d0826 0x11dc07d802d0132)))) (q (q (q (w 0x1c403f83590606 0x1e03a805300b6 0x18c1d181bb04e9 0xde1ed801f07ce) (w 0xa0c00e8185097d 0x1dc100811b0382 0x62420d806d010a 0x10441ed8259055e)) (q (w 0x4ec186401d8832 0x74209806f0136 0x14c1ac8037082a 0x120c02d84770606) (w 0xb9c00c832900be 0x1c03880ff0042 0x104403f80b70832 0x101403a83db0142))) (q (q (w 0x3da003c059008a 0x7613a82770376 0xf6c1d18093001d 0x5c4019816a801f) (w 0xf6c05281af001e 0x6a007c0a9078a 0x3e4009401b8066 0x70c03e80ca8027)) (q (w 0x4c012818f0132 0xa40d483a30312 0x26c0b980cd004e 0x131c11b823507ee) (w 0xcec007801b07ce 0x17c19f830308da 0x29400e805300b6 0xf6c00380a9078a))))) (q (q (q (q (w 0xec08b4007880a 0xf341ed800d0252 0x4941558128801f 0xa2400783f68027) (w 0xf341ed80130022 0x1c01d400f800e 0xc0406380428023 0x4c202801100ea)) (q (w 0x64194800f07b6 0x20a007c41b000e 0xf6c1e680a100ea 0x3c0c58405000e) (w 0x1064099804a800f 0x3e1ed80a1001a 0x44400980a10095 0xd41f3401187b6))) (q (q (w 0x1bc21f841302ea 0x26c07783a309b2 0xd6402a830d082a 0x12c029807b024a) (w 0xf3400380a90822 0xfdc1ed80a10022 0x29403d400f801e 0xf6c050800f078a)) (q (w 0x1e024800701ba 0x1a007c4bf0831 0x41e640118732 0xadc20984150006) (w 0x232000c007003e 0x5bc0b68125028e 0x87c0d7812101b2 0xc41db8207012a)))) (q (q (q (w 0x40c005831d05d2 0x104c00083c501ba 0x105400183cd056e 0xb7a000c007003e) (w 0xfdc02e84dd013e 0x13c0a9814f017a 0x1c40328113069a 0xc005831d079a)) (q (w 0x42028075000e 0x137412080408027 0x43409083f701d6 0xe8c0f181af0426) (w 0x804017821d043e 0x6fc01f81fd03fe 0xf3407d80fd005a 0xedc04a8053067e))) (q (q (w 0xc0c00084050012 0xba400c838500b6 0xc00f84150016 0x134009401b800e) (w 0xedc04a801b00e2 0xaec03a800903ee 0xe141258001080a 0xc0c00582e90032)) (q (w 0xe2004c00700b6 0x1b41db8147068e 0xf3404c806b0106 0xe141bc84190576) (w 0x8ec00380030032 0xfdc00684dd013a 0x16c04782e90606 0x105400183cd0016))))))) (q (q (q (q (w 0x1d40038099003e 0x420280090826 0x131c00a81068003 0x6240df83f7004e) (w 0xfc0438073000a 0xb240fe83ff0986 0x2241e28147016e 0xc0c0c580690106)) (q (w 0x101403a82af00b6 0xf34000841b0562 0x8a000c0070006 0xf9c01983cd00ae) (w 0x1c00183c50002 0x1415b8404800b 0xf34051848c800b 0xf14005830f0066))) (q (q (w 0x41f380070006 0xc0b280050826 0x4e40bb4005800e 0xcec06983a30013) (w 0x8d402f841502e6 0xf9c00380030022 0x4e00680050002 0x8840f1801904c9)) (q (w 0x1c1d181bd0362 0x41f3800d0832 0xc11d800904ce 0x3420c8007000a) (w 0x12004c0130822 0x15c02340118022 0xc1e680090116 0x260088415000e)))) (q (q (q (w 0xc09c81770055 0xf9c0068007000a 0x5fa004c0090002 0x142006c0090002) (w 0xe8c04b822103c6 0xf340088415048a 0x104410881af02ea 0xcec1f383f7001a)) (q (w 0x24003800300be 0x5c06a40138002 0x1400180f10132 0x4c013800d000e) (w 0x4c00083e70056 0x4c0008190802b 0xa0c154800e8027 0x1441a6807903c6))) (q (w 0x4c0bb812500c2 0x5d40088415002a 0xcfc1ac800d0822 0xfdc0058053063a) (w 0x41f380050012 0x38003079a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779120 : (runProg 5 (evenMask 217) (s1779120,get4 s1779120 0) p1779120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h29 h31 h55 h59 h61 h76 h79 h95 h97 h112 h114 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R u114 (R Z3933 u76 76) 114)
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have good : Claims4 f s1779120 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2337,Z4122,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z735 15),Z2922,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u29 Z1247 29),Z3495,(R u29 Z1247 29),(R u29 Z1247 29)⟩,⟨(R (R Z1795 u97 97) u100 100),Z3866,(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4155,(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,⟨Z934,(R Z3092 u59 59),Z934,Z934⟩,⟨(R (R Z1392 u95 95) u123 123),Z3593,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z1979 u55 55),Z3908,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩,⟨⟨Z402,Z2655,Z402,Z402⟩,⟨(R u18 Z1081 18),(R Z3198 u61 61),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z3721,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,⟨Z2070,Z3959,Z2070,Z2070⟩⟩,⟨⟨(R u15 Z531 15),Z2762,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1189,Z3328,Z1189,Z1189⟩,⟨(R Z1631 u31 31),Z3801,(R Z1631 u31 31),(R Z1631 u31 31)⟩,⟨(R (R Z2222 u111 111) u123 123),Z4076,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u112 Z2371 112),Z4128,(R u1 Z91 1)⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z2935 u59 59) u61 61),(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u93 93),Z3539,(R (R (R Z1286 u81 81) u90 90) u93 93),(R (R (R Z1286 u81 81) u90 90) u93 93)⟩,⟨Z1852,Z3875,Z1852,Z1852⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4159,(R u15 Z308 15)⟩,⟨Z961,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z961,Z961⟩,⟨(R u12 Z1400 12),Z3614,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2008 u111 111) u119 119),Z3914,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2673 u50 50),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z3229 u118 118) u122 122) u128 128),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u29 Z1503 29),Z3739,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2115 u97 97) u106 106),Z4039,(R (R Z2115 u97 97) u106 106),(R (R Z2115 u97 97) u106 106)⟩⟩,⟨⟨(R u12 Z574 12),Z2870,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1197,Z3339,Z1197,Z1197⟩,⟨(R (R Z1654 u95 95) u128 128),Z3827,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u12 Z2243 12),Z4108,(R u12 Z2243 12),(R u12 Z2243 12)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z2399 63),(R u114 Z4142 114),(R u1 Z104 1)⟩,⟨(R u15 (R u12 Z783 12) 15),Z2971,(R u15 (R u12 Z783 12) 15),(R u15 (R u12 Z783 12) 15)⟩,⟨Z1341,Z3553,Z1341,Z1341⟩,⟨(R u34 Z1906 34),Z3882,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z2619 u55 55) u59 59),Z4163,(R u15 Z317 15)⟩,⟨(R (R Z967 u81 81) u84 84),(R u127 (R u125 Z3153 125) 127),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1412,Z3633,Z1412,Z1412⟩,⟨Z2021,Z3949,Z2021,Z2021⟩⟩,⟨⟨Z512,(R (R Z2721 u55 55) u61 61),Z512,Z512⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z3266 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u29 Z1508 29),Z3773,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2191 u59 59),Z4048,(R Z2191 u59 59),(R Z2191 u59 59)⟩⟩,⟨⟨(R u29 (R u15 Z630 15) 29),(R Z2883 u55 55),(R u29 (R u15 Z630 15) 29),(R u29 (R u15 Z630 15) 29)⟩,⟨Z1216,Z3405,Z1216,Z1216⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3833,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R Z2299 u61 61),Z4112,(R Z2299 u61 61),(R Z2299 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u112 Z2479 112),(R u114 Z4150 114),(R u65 Z127 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2991 u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3577,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u34 Z1922 34),Z3886,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z345,(R (R (R Z2646 u113 113) u119 119) u123 123),Z4167,Z345⟩,⟨(R u29 Z1032 29),(R u125 (R Z3175 u93 93) 125),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3683,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2047,Z3955,Z2047,Z2047⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R (R Z2749 u113 113) u118 118) u119 119),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1182,(R u63 Z3273 63),Z1182,Z1182⟩,⟨(R (R (R Z1551 u86 86) u90 90) u93 93),Z3787,(R (R (R Z1551 u86 86) u90 90) u93 93),(R (R (R Z1551 u86 86) u90 90) u93 93)⟩,⟨Z2205,Z4069,Z2205,Z2205⟩⟩,⟨⟨Z653,(R (R (R Z2909 u118 118) u119 119) u128 128),Z653,Z653⟩,⟨(R (R Z1230 u84 84) u86 86),Z3464,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z1789,Z3858,Z1789,Z1789⟩,⟨(R u125 Z2319 125),Z4118,(R u125 Z2319 125),(R u125 Z2319 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2339,Z4123,(R u65 Z24 65)⟩,⟨(R (R u15 Z747 15) u31 31),Z2932,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,⟨(R u29 Z1248 29),Z3496,(R u29 Z1248 29),(R u29 Z1248 29)⟩,⟨(R u34 Z1800 34),Z3868,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R u1 Z211 1),Z2499,Z4156,(R u1 Z211 1)⟩,⟨Z935,(R Z3093 u59 59),Z935,Z935⟩,⟨(R (R Z1393 u95 95) u123 123),Z3594,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z1983 u55 55),(R u114 Z3911 114),(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨(R u1 Z417 1),Z2656,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1129,(R Z3199 u61 61),Z1129,Z1129⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3722,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩,⟨Z2076,Z3960,Z2076,Z2076⟩⟩,⟨⟨Z554,Z2767,Z554,Z554⟩,⟨Z1190,Z3333,Z1190,Z1190⟩,⟨Z1643,Z3803,Z1643,Z1643⟩,⟨Z2223,Z4077,Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z2394 63),Z4129,(R u1 Z100 1)⟩,⟨Z777,(R (R Z2938 u59 59) u61 61),Z777,Z777⟩,⟨(R u18 Z1290 18),Z3540,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1866,Z3876,Z1866,Z1866⟩⟩,⟨⟨(R u15 Z309 15),Z2594,Z4160,(R u15 Z309 15)⟩,⟨Z963,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z963,Z963⟩,⟨(R u12 Z1402 12),Z3617,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2009 u111 111) u119 119),Z3915,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z447 65),Z2700,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z3235 63),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u29 Z1504 29),Z3756,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u34 Z2122 34),Z4040,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨(R u29 (R u15 Z621 15) 29),Z2877,(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,⟨Z1198,Z3341,Z1198,Z1198⟩,⟨(R (R Z1655 u95 95) u128 128),Z3828,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u112 Z2255 112),Z4109,(R u112 Z2255 112),(R u112 Z2255 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 (R u15 Z2401 15) 63),(R u114 Z4144 114),(R u65 Z118 65)⟩,⟨(R u15 Z785 15),Z2972,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3572,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 Z1910 34),Z3883,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z2620 u55 55) u59 59),Z4164,(R u15 Z320 15)⟩,⟨(R u18 Z972 18),(R u127 (R u125 Z3161 125) 127),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u12 Z1413 12),Z3639,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2030,Z3950,Z2030,Z2030⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z2722 u55 55) u61 61),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z3268 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u29 Z1509 29),Z3774,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2193 u59 59),Z4049,(R Z2193 u59 59),(R Z2193 u59 59)⟩⟩,⟨⟨(R u29 (R u15 Z632 15) 29),(R Z2884 u55 55),(R u29 (R u15 Z632 15) 29),(R u29 (R u15 Z632 15) 29)⟩,⟨Z1217,Z3460,Z1217,Z1217⟩,⟨Z1746,Z3835,Z1746,Z1746⟩,⟨(R Z2300 u61 61),Z4113,(R Z2300 u61 61),(R Z2300 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u114 Z4152 114),(R u65 Z128 65)⟩,⟨Z917,Z3071,Z917,Z917⟩,⟨Z1381,Z3578,Z1381,Z1381⟩,⟨Z1965,Z3896,Z1965,Z1965⟩⟩,⟨⟨Z363,Z2652,Z363,Z363⟩,⟨(R u29 Z1038 29),Z3177,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3684,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2057 112),Z3956,(R u112 Z2057 112),(R u112 Z2057 112)⟩⟩,⟨⟨(R u12 Z522 12),Z2755,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1185,Z3317,Z1185,Z1185⟩,⟨(R Z1628 u31 31),Z3789,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R (R Z2217 u111 111) u123 123),(R u114 Z4072 114),(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨Z671,(R (R (R Z2910 u116 116) u119 119) u128 128),Z671,Z671⟩,⟨Z1235,Z3465,Z1235,Z1235⟩,⟨Z1790,Z3860,Z1790,Z1790⟩,⟨(R Z2324 u111 111),Z4119,(R Z2324 u111 111),(R Z2324 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z2358 112),(R u114 Z4126 114),(R u65 Z25 65)⟩,⟨(R (R u15 Z748 15) u31 31),(R (R Z2933 u59 59) u61 61),(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,⟨(R u29 Z1254 29),Z3506,(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨(R u34 Z1801 34),Z3873,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4157,(R u65 Z227 65)⟩,⟨(R Z941 u17 17),(R Z3094 u59 59),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1394,Z3595,Z1394,Z1394⟩,⟨(R Z1984 u55 55),Z3912,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨(R u1 Z423 1),Z2664,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1130,(R Z3200 u61 61),Z1130,Z1130⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z3724,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨Z2083,(R u114 Z4027 114),Z2083,Z2083⟩⟩,⟨⟨Z558,Z2768,Z558,Z558⟩,⟨Z1191,Z3335,Z1191,Z1191⟩,⟨Z1644,Z3806,Z1644,Z1644⟩,⟨(R u12 Z2233 12),Z4104,(R u12 Z2233 12),(R u12 Z2233 12)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z2396 63),Z4130,(R u1 Z101 1)⟩,⟨(R u15 (R u12 Z778 12) 15),(R (R (R Z2962 u113 113) u122 122) u123 123),(R u15 (R u12 Z778 12) 15),(R u15 (R u12 Z778 12) 15)⟩,⟨(R u18 Z1297 18),Z3542,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1892,Z3880,Z1892,Z1892⟩⟩,⟨⟨Z310,(R (R Z2615 u55 55) u59 59),Z4161,Z310⟩,⟨(R (R Z964 u81 81) u84 84),(R u127 (R u125 Z3151 125) 127),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u12 Z1404 12),Z3619,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2010 u111 111) u119 119),Z3916,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z452 65),Z2710,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u29 Z1506 29),Z3763,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u34 Z2125 34),(R u114 Z4043 114),(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨(R u15 Z622 15),(R Z2880 u55 55),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1200,Z3395,Z1200,Z1200⟩,⟨(R (R Z1656 u95 95) u128 128),Z3829,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R (R (R Z2273 u76 76) u100 100) u106 106),Z4110,(R (R (R Z2273 u76 76) u100 100) u106 106),(R (R (R Z2273 u76 76) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 (R u15 Z2402 15) 63),(R u114 Z4146 114),(R u65 Z125 65)⟩,⟨(R u112 Z819 112),Z2977,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3574,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u34 Z1911 34),Z3884,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z336,(R (R (R (R Z2641 u113 113) u116 116) u119 119) u123 123),Z4165,Z336⟩,⟨(R u18 Z983 18),(R u127 (R u125 Z3162 125) 127),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u12 Z1414 12),Z3641,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u112 Z2045 112),Z3951,(R u112 Z2045 112),(R u112 Z2045 112)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z2724 u55 55) u61 61),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z3269 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u29 Z1510 29),Z3784,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2195 u59 59),Z4067,(R Z2195 u59 59),(R Z2195 u59 59)⟩⟩,⟨⟨(R u29 (R u15 Z634 15) 29),(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128),(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,⟨Z1228,Z3462,Z1228,Z1228⟩,⟨Z1763,Z3837,Z1763,Z1763⟩,⟨(R Z2302 u61 61),Z4114,(R Z2302 u61 61),(R Z2302 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4153,(R u65 Z129 65)⟩,⟨Z922,Z3086,Z922,Z922⟩,⟨(R (R Z1389 u95 95) u123 123),Z3579,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1969,Z3906,Z1969,Z1969⟩⟩,⟨⟨Z374,Z2653,Z374,Z374⟩,⟨(R u29 Z1043 29),Z3188,(R u29 Z1043 29),(R u29 Z1043 29)⟩,⟨(R u29 Z1455 29),Z3718,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R (R Z2060 u100 100) u102 102),Z3957,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩⟩,⟨⟨(R u15 Z524 15),Z2756,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1186,Z3318,Z1186,Z1186⟩,⟨(R Z1629 u31 31),Z3799,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R (R Z2219 u111 111) u123 123),Z4074,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨Z681,(R (R (R Z2911 u116 116) u118 118) u128 128),Z681,Z681⟩,⟨(R u29 Z1236 29),Z3467,(R u29 Z1236 29),(R u29 Z1236 29)⟩,⟨Z1792,Z3861,Z1792,Z1792⟩,⟨Z2329,Z4120,Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u112 Z2359 112),Z4127,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R u15 Z749 15) u31 31),(R (R Z2934 u59 59) u61 61),(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,⟨(R Z1259 u17 17),Z3538,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u34 Z1802 34),Z3874,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z300,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4158,Z300⟩,⟨Z960,(R Z3096 u59 59),Z960,Z960⟩,⟨(R u12 Z1397 12),Z3596,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3913,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z429,Z2665,Z429,Z429⟩,⟨Z1135,(R Z3201 u61 61),Z1135,Z1135⟩,⟨Z1500,Z3735,Z1500,Z1500⟩,⟨Z2106,Z4032,Z2106,Z2106⟩⟩,⟨⟨(R u12 Z572 12),Z2859,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1192,Z3337,Z1192,Z1192⟩,⟨Z1649,Z3826,Z1649,Z1649⟩,⟨(R u12 Z2239 12),(R u114 Z4107 114),(R u12 Z2239 12),(R u12 Z2239 12)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 (R u15 Z2398 15) 63),Z4131,(R u1 Z102 1)⟩,⟨(R u15 (R u12 Z782 12) 15),Z2966,(R u15 (R u12 Z782 12) 15),(R u15 (R u12 Z782 12) 15)⟩,⟨(R u18 Z1299 18),Z3543,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z1903 u97 97) u102 102),Z3881,(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z2616 u55 55) u59 59),Z4162,(R u15 Z314 15)⟩,⟨(R (R Z966 u81 81) u84 84),(R u127 (R u125 Z3152 125) 127),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1407,Z3620,Z1407,Z1407⟩,⟨Z2011,Z3917,Z2011,Z2011⟩⟩,⟨⟨(R u12 Z460 12),Z2719,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z3265 63),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u29 Z1507 29),Z3765,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2170,Z4046,Z2170,Z2170⟩⟩,⟨⟨(R u29 Z628 29),(R Z2881 u55 55),(R u29 Z628 29),(R u29 Z628 29)⟩,⟨Z1202,Z3399,Z1202,Z1202⟩,⟨(R (R Z1657 u95 95) u128 128),Z3830,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2276,Z4111,Z2276,Z2276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u112 Z2472 112),(R u114 Z4148 114),(R u65 Z126 65)⟩,⟨(R u112 Z823 112),Z2978,(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3575,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u34 Z1916 34),Z3885,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z342,(R (R (R (R Z2642 u113 113) u116 116) u119 119) u123 123),Z4166,Z342⟩,⟨Z1023,(R u127 (R u125 Z3164 125) 127),Z1023,Z1023⟩,⟨Z1427,Z3644,Z1427,Z1427⟩,⟨(R u112 Z2046 112),(R u114 Z3954 114),(R u112 Z2046 112),(R u112 Z2046 112)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z2726 u55 55) u61 61),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z3271 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1542,Z3786,Z1542,Z1542⟩,⟨(R Z2196 u59 59),Z4068,(R Z2196 u59 59),(R Z2196 u59 59)⟩⟩,⟨⟨Z651,(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128),Z651,Z651⟩,⟨(R (R Z1229 u84 84) u86 86),Z3463,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z1768 u33 33),Z3849,(R Z1768 u33 33),(R Z1768 u33 33)⟩,⟨Z2307,(R u114 Z4117 114),Z2307,Z2307⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4154,(R u65 Z130 65)⟩,⟨Z926,Z3089,Z926,Z926⟩,⟨(R (R Z1390 u95 95) u123 123),Z3591,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1971,Z3907,Z1971,Z1971⟩⟩,⟨⟨Z378,Z2654,Z378,Z378⟩,⟨(R (R (R Z1074 u81 81) u86 86) u93 93),Z3196,(R (R (R Z1074 u81 81) u86 86) u93 93),(R (R (R Z1074 u81 81) u86 86) u93 93)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z3719,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,⟨Z2064,Z3958,Z2064,Z2064⟩⟩,⟨⟨(R u15 Z529 15),Z2761,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1188,Z3325,Z1188,Z1188⟩,⟨(R Z1630 u31 31),Z3800,(R Z1630 u31 31),(R Z1630 u31 31)⟩,⟨(R (R Z2221 u111 111) u123 123),Z4075,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨Z691,Z2912,Z691,Z691⟩,⟨(R u29 Z1242 29),Z3488,(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨(R (R Z1794 u97 97) u100 100),Z3862,(R (R Z1794 u97 97) u100 100),(R (R Z1794 u97 97) u100 100)⟩,⟨Z2335,Z4121,Z2335,Z2335⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779120 ok1779120)
